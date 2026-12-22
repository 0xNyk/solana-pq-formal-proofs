/-
  SolanaPQ/QDayCutover.lean
  Formal verification of the SIMD-0782 Q-Day Cutover and Two-Stage Recovery State Machine
  (snapshot model for apfitzge/agave PR #23 and solana-program/pq-key-registry #67).

  Safety invariants proved:
    1. No unauthorized recovery before Q-Day cutover.
    2. No Ed25519 spend after Q-Day cutover (including across arbitrary reachable paths).
    3. Recovery strictly requires a valid pre-cutover PQ registry commitment and Stage 1 proof.
    4. The model excludes PDAs from direct authority recovery.
    5. No double-recovery or replay: once recovered, recovery can never fire again.
    6. Cutover and recovery completion are irreversible across all reachable transitions.
-/

namespace SolanaPQ.QDayCutover

/-- Both layouts use version 1. Only the current layout records an update slot.
    This check assumes a decoded account. Historical accounts rely on the
    snapshot provider for provenance. -/
def fitsSnapshot (bytes : Nat) (updated : Option UInt64) (snapshot : UInt64) : Bool :=
  match updated with
  | none => bytes == 114
  | some slot => bytes == 74 && decide (slot ≤ snapshot)

theorem historical_layout (bytes : Nat) (snapshot : UInt64) :
    fitsSnapshot bytes none snapshot = true ↔ bytes = 114 := by
  simp [fitsSnapshot]

theorem current_layout (bytes : Nat) (slot snapshot : UInt64) :
    fitsSnapshot bytes (some slot) snapshot = true ↔ bytes = 74 ∧ slot ≤ snapshot := by
  simp [fitsSnapshot]

theorem snapshot_includes_boundary (slot : UInt64) :
    fitsSnapshot 74 (some slot) slot = true := by
  exact (current_layout _ _ _).mpr ⟨rfl, UInt64.le_refl _⟩

inductive CutoverPhase where
  | preCutover
  | postCutover
  deriving Repr, DecidableEq

/-- The model trusts registry metadata from the frozen lookup, outside the witness. -/
structure WalletState where
  snapshotSlot : UInt64
  registryBytes : Nat
  updatedSlot : Option UInt64
  phase : CutoverPhase
  isPda : Bool
  hasPreCutoverCommitment : Bool
  recovered : Bool
  deriving Repr, DecidableEq

/-- Stage 1 stateless cryptographic verification + Stage 2 snapshot-frozen root match. -/
structure RecoveryProof where
  merkleDepthValid : Bool
  canonicalKeySet : Bool
  pqSigValid : Bool
  rootMatchesCommitment : Bool
  deriving Repr, DecidableEq

def RecoveryProof.isValid (p : RecoveryProof) : Bool :=
  p.merkleDepthValid && p.canonicalKeySet && p.pqSigValid && p.rootMatchesCommitment

inductive Action where
  | ed25519Spend
  | activateCutover
  | recoverAuthority (proof : RecoveryProof)
  deriving Repr, DecidableEq

/-- Deterministic transition function of the Q-Day cutover and recovery state machine. -/
def step (s : WalletState) (a : Action) : Option WalletState :=
  match a with
  | .ed25519Spend =>
      match s.phase with
      | .preCutover => some s
      | .postCutover => none
  | .activateCutover =>
      some { s with phase := .postCutover }
  | .recoverAuthority proof =>
      if s.phase == .postCutover &&
         !s.isPda &&
         s.hasPreCutoverCommitment &&
         !s.recovered &&
         (proof.isValid && fitsSnapshot s.registryBytes s.updatedSlot s.snapshotSlot) then
        some { s with recovered := true }
      else
        none

/-- Multi-step reachability relation over valid state machine transitions. -/
inductive Reachable : WalletState -> WalletState -> Prop where
  | refl (s : WalletState) : Reachable s s
  | step {s1 s2 s3 : WalletState} (a : Action) :
      step s1 a = some s2 -> Reachable s2 s3 -> Reachable s1 s3

/-- Safety 1: No unauthorized recovery before Q-Day cutover. -/
theorem no_recovery_before_cutover (s : WalletState) (p : RecoveryProof)
    (h : s.phase = .preCutover) :
    step s (.recoverAuthority p) = none := by
  simp [step, h]

/-- Safety 2: No Ed25519 spend after Q-Day cutover. -/
theorem no_ed25519_spend_after_cutover (s : WalletState)
    (h : s.phase = .postCutover) :
    step s .ed25519Spend = none := by
  simp [step, h]

/-- Safety 3: Recovery requires a valid pre-cutover PQ registry commitment. -/
theorem recovery_requires_precutover_commitment (s s' : WalletState) (p : RecoveryProof)
    (h : step s (.recoverAuthority p) = some s') :
    s.hasPreCutoverCommitment = true := by
  simp only [step] at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true] at hcond
    exact hcond.1.1.2
  · cases h

/-- Safety 4: Recovery requires Stage 1 proof validity and Stage 2 root match. -/
theorem recovery_requires_valid_proof (s s' : WalletState) (p : RecoveryProof)
    (h : step s (.recoverAuthority p) = some s') :
    p.merkleDepthValid = true ∧
    p.canonicalKeySet = true ∧
    p.pqSigValid = true ∧
    p.rootMatchesCommitment = true := by
  simp only [step] at h
  split at h
  · rename_i hcond
    simp only [RecoveryProof.isValid, Bool.and_eq_true] at hcond
    obtain ⟨⟨⟨depth, keys⟩, sig⟩, root⟩ := hcond.2.1
    exact ⟨depth, keys, sig, root⟩
  · cases h

/-- A grant requires a compatible account length and slot. The model assumes
    prior version, owner, address and wallet checks by the snapshot reader. -/
theorem recovery_respects_snapshot (s s' : WalletState) (p : RecoveryProof)
    (h : step s (.recoverAuthority p) = some s') :
    match s.updatedSlot with
    | none => s.registryBytes = 114
    | some slot => s.registryBytes = 74 ∧ slot ≤ s.snapshotSlot := by
  simp only [step] at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true] at hcond
    have fits := hcond.2.2
    cases hs : s.updatedSlot <;> simp [hs, fitsSnapshot] at fits <;> exact fits
  · cases h

theorem future_update_rejected (s : WalletState) (p : RecoveryProof) (slot : UInt64)
    (recorded : s.updatedSlot = some slot) (future : s.snapshotSlot < slot) :
    step s (.recoverAuthority p) = none := by
  have tooLate : ¬ slot ≤ s.snapshotSlot := UInt64.not_le.mpr future
  simp [step, fitsSnapshot, recorded, tooLate]

/-- Safety 5: Off-curve PDAs never undergo direct Q-Day authority recovery. -/
theorem recovery_rejects_pda (s : WalletState) (p : RecoveryProof)
    (h : s.isPda = true) :
    step s (.recoverAuthority p) = none := by
  simp [step, h]

/-- Safety 6: No double-recovery or replay once recovery has completed. -/
theorem no_double_recovery (s : WalletState) (p : RecoveryProof)
    (h : s.recovered = true) :
    step s (.recoverAuthority p) = none := by
  simp [step, h]

/-- One-shot completion: a successful recovery sets recovered = true and blocks all replays. -/
theorem recovery_is_one_shot (s s' : WalletState) (p : RecoveryProof)
    (h : step s (.recoverAuthority p) = some s') :
    s'.recovered = true ∧ ∀ p2, step s' (.recoverAuthority p2) = none := by
  simp only [step] at h
  split at h
  · cases h
    refine ⟨rfl, fun p2 => ?_⟩
    simp [step]
  · cases h

private theorem step_preserves_postCutover {s1 s2 : WalletState} {a : Action}
    (hp : s1.phase = .postCutover) (hstep : step s1 a = some s2) :
    s2.phase = .postCutover := by
  cases a with
  | ed25519Spend =>
      simp [step, hp] at hstep
  | activateCutover =>
      simp [step] at hstep
      cases hstep
      rfl
  | recoverAuthority p =>
      simp only [step] at hstep
      split at hstep
      · cases hstep
        exact hp
      · cases hstep

private theorem step_preserves_recovered {s1 s2 : WalletState} {a : Action}
    (hr : s1.recovered = true) (hstep : step s1 a = some s2) :
    s2.recovered = true := by
  cases a with
  | ed25519Spend =>
      simp only [step] at hstep
      cases hs : s1.phase with
      | preCutover =>
          simp [hs] at hstep
          cases hstep
          exact hr
      | postCutover =>
          simp [hs] at hstep
  | activateCutover =>
      simp [step] at hstep
      cases hstep
      exact hr
  | recoverAuthority p =>
      simp [step, hr] at hstep

/-- Irreversibility: once Q-Day cutover is active, no transition can return to preCutover. -/
theorem cutover_is_irreversible {s1 s2 : WalletState}
    (hp : s1.phase = .postCutover) (hreach : Reachable s1 s2) :
    s2.phase = .postCutover := by
  induction hreach with
  | refl _ => exact hp
  | step _ hstep _ ih => exact ih (step_preserves_postCutover hp hstep)

/-- Permanence: once recovered, no reachable state can clear the recovered flag. -/
theorem recovered_is_permanent {s1 s2 : WalletState}
    (hr : s1.recovered = true) (hreach : Reachable s1 s2) :
    s2.recovered = true := by
  induction hreach with
  | refl _ => exact hr
  | step _ hstep _ ih => exact ih (step_preserves_recovered hr hstep)

/-- Global post-cutover freeze: Ed25519 spend is impossible in any state reachable after cutover. -/
theorem no_ed25519_spend_ever_after_cutover {s1 s2 : WalletState}
    (hp : s1.phase = .postCutover) (hreach : Reachable s1 s2) :
    step s2 .ed25519Spend = none :=
  no_ed25519_spend_after_cutover s2 (cutover_is_irreversible hp hreach)

end SolanaPQ.QDayCutover
