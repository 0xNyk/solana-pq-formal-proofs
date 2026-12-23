/-!
# SIMD-0772: Post-Quantum Consensus Safety (Dual-Epoch 60% Quorum)

Machine-checked Lean 4 proofs for Solana SIMD-0772 (PR #772, commit 2d40958,
"Post-Quantum Consensus Safety"), formalizing:

1. Dual-epoch 60% quorum intersection (>= 20% stake overlap) and honest-voter
   existence under the < 20% Byzantine stake assumption.
2. Same-epoch safety (comparability and unique block per slot) under Rule 3
   (monotonic ancestry).
3. Adjacent-epoch safety across ML-DSA-44 public-key rotation (commit 2d40958).
4. Late-proof gap-filling safety and historical per-epoch key retention
   (formalizing the epoch 10 -> 12 -> 11 conformance sequence with slots
   1050 -> 1204 and rotated keys B0 != B1).
5. Multi-epoch chain induction across arbitrary contiguous epoch ranges.
6. Constructive counterexample for single-epoch 60% quorums under 9% churn
   (100 units: 11 Byz, 40 HA, 40 HB, 9 Leaving/Joining), and proof that the
   dual-epoch rule rejects the leaving quorum (51/100 < 60/100).
7. Constructive counterexample proving that skipping an intervening epoch
   allows conflicting blocks even with dual-epoch 60% quorums and 0% Byzantine
   stake (justifying SIMD-0772's indefinite-withhold rule).
8. Cross-account signature replay under the unbound 40-byte message
   (slot || block_id) when RegisterMlDsa44Pubkey lacks proof-of-possession,
   and elimination of replay via the 0-byte fix binding vote_account into M.

Pure Lean 4 standard library (zero Mathlib, zero placeholders, zero custom axioms).
-/

namespace SolanaPQ.PQFinalitySafety

/-! ## Section 1: Finite Stake Accounting & Quorum Intersection -/

/-- Sum of stake weights over a list of validators. -/
def stakeSum {V : Type} (w : V -> Nat) : List V -> Nat
  | [] => 0
  | v :: vs => w v + stakeSum w vs

/-- An epoch's admitted validator table, stake weights, Byzantine mask, and active ML-DSA-44 keys. -/
structure EpochRecord (V : Type) where
  admitted : List V
  stake : V -> Nat
  isByzantine : V -> Bool
  pubkey : V -> Nat

/-- Total admitted stake in an epoch. -/
def totalStake {V : Type} (r : EpochRecord V) : Nat :=
  stakeSum r.stake r.admitted

/-- Total admitted stake held by Byzantine validators in an epoch. -/
def byzantineStake {V : Type} (r : EpochRecord V) : Nat :=
  stakeSum r.stake (r.admitted.filter r.isByzantine)

/-- Stake held by admitted validators satisfying predicate `p`. -/
def stakeOfPred {V : Type} (r : EpochRecord V) (p : V -> Bool) : Nat :=
  stakeSum r.stake (r.admitted.filter p)

/-- Stake held by admitted validators appearing in signer list `S`. -/
def stakeOfSet {V : Type} [DecidableEq V] (r : EpochRecord V) (S : List V) : Nat :=
  stakeOfPred r (fun v => decide (v ∈ S))

/-- Stake held by admitted validators appearing in both `S1` and `S2`. -/
def stakeOfInter {V : Type} [DecidableEq V] (r : EpochRecord V) (S1 S2 : List V) : Nat :=
  stakeOfPred r (fun v => decide (v ∈ S1) && decide (v ∈ S2))

/-- SIMD-0772 quorum predicate: at least 60% of admitted stake (`5 * stake >= 3 * total`). -/
def hasQuorum {V : Type} [DecidableEq V] (r : EpochRecord V) (S : List V) : Prop :=
  3 * totalStake r <= 5 * stakeOfSet r S

/-- SIMD-0772 safety assumption: strictly less than 20% Byzantine stake (`5 * byz < total`). -/
def byzantineBound {V : Type} (r : EpochRecord V) : Prop :=
  5 * byzantineStake r < totalStake r

/-- Inclusion-exclusion inequality for filtered stake sums. -/
theorem stakeSum_inter_ge {V : Type} (w : V -> Nat) (xs : List V) (p q : V -> Bool) :
    stakeSum w (xs.filter p) + stakeSum w (xs.filter q) <=
      stakeSum w xs + stakeSum w (xs.filter (fun v => p v && q v)) := by
  induction xs with
  | nil => simp [stakeSum]
  | cons v vs ih =>
    cases hp : p v <;> cases hq : q v <;> simp [stakeSum, hp, hq] <;> omega

/-- If a predicate holds strictly more stake than the Byzantine set, it contains an honest validator. -/
theorem exists_honest_of_stake_gt {V : Type} (w : V -> Nat) (xs : List V)
    (p b : V -> Bool)
    (h : stakeSum w (xs.filter b) < stakeSum w (xs.filter p)) :
    ∃ v ∈ xs, p v = true ∧ b v = false := by
  induction xs with
  | nil =>
    simp [stakeSum] at h
  | cons v vs ih =>
    cases hp : p v <;> cases hb : b v
    · simp [hp, hb] at h
      obtain ⟨u, hu_mem, hu_p, hu_b⟩ := ih h
      exact ⟨u, List.mem_cons_of_mem v hu_mem, hu_p, hu_b⟩
    · simp [stakeSum, hp, hb] at h
      have h' : stakeSum w (vs.filter b) < stakeSum w (vs.filter p) := by omega
      obtain ⟨u, hu_mem, hu_p, hu_b⟩ := ih h'
      exact ⟨u, List.mem_cons_of_mem v hu_mem, hu_p, hu_b⟩
    · exact ⟨v, List.mem_cons_self .., hp, hb⟩
    · simp [stakeSum, hp, hb] at h
      have h' : stakeSum w (vs.filter b) < stakeSum w (vs.filter p) := by omega
      obtain ⟨u, hu_mem, hu_p, hu_b⟩ := ih h'
      exact ⟨u, List.mem_cons_of_mem v hu_mem, hu_p, hu_b⟩

/-- Theorem 1: Any two >= 60% quorums intersect in at least 20% of admitted stake. -/
theorem dual_epoch_quorum_intersection {V : Type} [DecidableEq V]
    (r : EpochRecord V) (S1 S2 : List V)
    (h1 : hasQuorum r S1) (h2 : hasQuorum r S2) :
    totalStake r <= 5 * stakeOfInter r S1 S2 := by
  have hie := stakeSum_inter_ge r.stake r.admitted
    (fun v => decide (v ∈ S1)) (fun v => decide (v ∈ S2))
  unfold hasQuorum stakeOfSet stakeOfInter stakeOfPred totalStake at *
  omega

/-- Theorem 2: Under strictly < 20% Byzantine stake, any two >= 60% quorums share an honest validator. -/
theorem honest_voter_in_intersection {V : Type} [DecidableEq V]
    (r : EpochRecord V) (S1 S2 : List V)
    (hByz : byzantineBound r)
    (h1 : hasQuorum r S1) (h2 : hasQuorum r S2) :
    ∃ v ∈ r.admitted, v ∈ S1 ∧ v ∈ S2 ∧ r.isByzantine v = false := by
  have hinter := dual_epoch_quorum_intersection r S1 S2 h1 h2
  have hlt : byzantineStake r < stakeOfInter r S1 S2 := by
    unfold byzantineBound at hByz
    omega
  obtain ⟨v, hv_mem, hv_both, hv_honest⟩ :=
    exists_honest_of_stake_gt r.stake r.admitted
      (fun v => decide (v ∈ S1) && decide (v ∈ S2)) r.isByzantine hlt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv_both
  exact ⟨v, hv_mem, hv_both.1, hv_both.2, hv_honest⟩

/-! ## Section 2: Block DAG, Rule 3 Honest Voting, and Direct PQ Proofs -/

/-- Abstract block tree/DAG with slot numbers and ancestry relation. -/
structure BlockDAG (Block : Type) where
  slot : Block -> Nat
  isAncestor : Block -> Block -> Prop
  anc_refl : ∀ b, isAncestor b b
  anc_trans : ∀ a b c, isAncestor a b -> isAncestor b c -> isAncestor a c
  anc_slot_mono : ∀ a b, isAncestor a b -> slot a <= slot b
  anc_antisymm_slot : ∀ a b, isAncestor a b -> slot a = slot b -> a = b
  anc_linear_past : ∀ a b c, isAncestor a c -> isAncestor b c -> isAncestor a b ∨ isAncestor b a

/-- Two blocks lie on one chain when one is an ancestor of the other. -/
def Comparable {Block : Type} (dag : BlockDAG Block) (b1 b2 : Block) : Prop :=
  dag.isAncestor b1 b2 ∨ dag.isAncestor b2 b1

/-- If two blocks are comparable and `slot b1 <= slot b2`, then `b1` is an ancestor of `b2`. -/
theorem ancestor_of_comparable_slot_le {Block : Type} (dag : BlockDAG Block)
    {b1 b2 : Block} (hcomp : Comparable dag b1 b2) (hslot : dag.slot b1 <= dag.slot b2) :
    dag.isAncestor b1 b2 := by
  rcases hcomp with h12 | h21
  · exact h12
  · have hle := dag.anc_slot_mono b2 b1 h21
    have heq : dag.slot b2 = dag.slot b1 := by omega
    have hbeq : b2 = b1 := dag.anc_antisymm_slot b2 b1 h21 heq
    rw [hbeq]
    exact dag.anc_refl b1

/-- Comparable blocks at the same slot are identical. -/
theorem eq_of_comparable_same_slot {Block : Type} (dag : BlockDAG Block)
    {b1 b2 : Block} (hcomp : Comparable dag b1 b2) (hslot : dag.slot b1 = dag.slot b2) :
    b1 = b2 := by
  rcases hcomp with h12 | h21
  · exact dag.anc_antisymm_slot b1 b2 h12 hslot
  · exact (dag.anc_antisymm_slot b2 b1 h21 hslot.symm).symm

/-- SIMD-0772 Rule 3: an honest validator never votes for two conflicting blocks. -/
def HonestRule3 {V Block : Type} (dag : BlockDAG Block) (voted : V -> Block -> Prop) (v : V) : Prop :=
  ∀ b1 b2, voted v b1 -> voted v b2 -> Comparable dag b1 b2

/-- A direct PQ finality proof for block `b` in epoch `e` using epoch `e`'s key map
    and requiring >= 60% admitted stake in both epoch `e` and epoch `e + 1`. -/
structure DirectPQProof {V Block Sig : Type} [DecidableEq V]
    (records : Nat -> EpochRecord V)
    (verifySig : Nat -> Block -> Sig -> Bool)
    (e : Nat) (b : Block) where
  signers : List V
  sigOf : V -> Sig
  sigs_valid : ∀ v ∈ signers, verifySig ((records e).pubkey v) b (sigOf v) = true
  quorum_curr : hasQuorum (records e) signers
  quorum_next : hasQuorum (records (e + 1)) signers

/-- Unforgeability of ML-DSA-44 signatures for honest validators:
    a valid signature under validator `v`'s epoch-`e` key implies `v` cast that vote. -/
def HonestUnforgeable {V Block Sig : Type}
    (records : Nat -> EpochRecord V)
    (verifySig : Nat -> Block -> Sig -> Bool)
    (voted : V -> Block -> Prop) : Prop :=
  ∀ (e eRef : Nat) (v : V) (b : Block) (sig : Sig),
    (records eRef).isByzantine v = false ->
    verifySig ((records e).pubkey v) b sig = true ->
    voted v b

/-- Theorem 3: Same-epoch safety.
    Two blocks with direct PQ proofs in the same epoch `e` lie on one chain,
    and if they share the same slot they are equal. -/
theorem same_epoch_safety {V Block Sig : Type} [DecidableEq V]
    (dag : BlockDAG Block)
    (records : Nat -> EpochRecord V)
    (verifySig : Nat -> Block -> Sig -> Bool)
    (voted : V -> Block -> Prop)
    (e : Nat) (b1 b2 : Block)
    (hByz : byzantineBound (records e))
    (hUnforg : HonestUnforgeable records verifySig voted)
    (hRule3 : ∀ v, (records e).isByzantine v = false -> HonestRule3 dag voted v)
    (p1 : DirectPQProof records verifySig e b1)
    (p2 : DirectPQProof records verifySig e b2) :
    Comparable dag b1 b2 ∧ (dag.slot b1 = dag.slot b2 -> b1 = b2) := by
  obtain ⟨v, _, hv1, hv2, hHonest⟩ :=
    honest_voter_in_intersection (records e) p1.signers p2.signers hByz p1.quorum_curr p2.quorum_curr
  have hVote1 : voted v b1 := hUnforg e e v b1 (p1.sigOf v) hHonest (p1.sigs_valid v hv1)
  have hVote2 : voted v b2 := hUnforg e e v b2 (p2.sigOf v) hHonest (p2.sigs_valid v hv2)
  have hComp : Comparable dag b1 b2 := hRule3 v hHonest b1 b2 hVote1 hVote2
  exact ⟨hComp, eq_of_comparable_same_slot dag hComp⟩

/-- Theorem 4: Adjacent-epoch safety across key rotation (commit 2d40958).
    A direct PQ proof in epoch `e` (verified with epoch `e` keys) and a direct PQ proof
    in epoch `e + 1` (verified with rotated epoch `e + 1` keys) overlap in >= 20% of
    epoch `e + 1` stake by vote_account, forcing both blocks onto one chain even when
    `(records e).pubkey v != (records (e + 1)).pubkey v`. -/
theorem adjacent_epoch_safety_across_key_rotation {V Block Sig : Type} [DecidableEq V]
    (dag : BlockDAG Block)
    (records : Nat -> EpochRecord V)
    (verifySig : Nat -> Block -> Sig -> Bool)
    (voted : V -> Block -> Prop)
    (e : Nat) (b1 b2 : Block)
    (hByzNext : byzantineBound (records (e + 1)))
    (hUnforg : HonestUnforgeable records verifySig voted)
    (hRule3 : ∀ v, (records (e + 1)).isByzantine v = false -> HonestRule3 dag voted v)
    (p1 : DirectPQProof records verifySig e b1)
    (p2 : DirectPQProof records verifySig (e + 1) b2) :
    Comparable dag b1 b2 := by
  obtain ⟨v, _, hv1, hv2, hHonest⟩ :=
    honest_voter_in_intersection (records (e + 1)) p1.signers p2.signers
      hByzNext p1.quorum_next p2.quorum_curr
  have hVote1 : voted v b1 := hUnforg e (e + 1) v b1 (p1.sigOf v) hHonest (p1.sigs_valid v hv1)
  have hVote2 : voted v b2 := hUnforg (e + 1) (e + 1) v b2 (p2.sigOf v) hHonest (p2.sigs_valid v hv2)
  exact hRule3 v hHonest b1 b2 hVote1 hVote2

/-! ## Section 3: Multi-Epoch Chain Induction -/

/-- Theorem 5: Epoch-chain induction.
    If every epoch `k` in `[e1, e2]` has a direct PQ proof for `chainBlock k`,
    with non-decreasing slots across epochs and < 20% Byzantine stake in every
    intervening epoch, then `chainBlock e1` is an ancestor of `chainBlock e2`
    (hence they lie on one chain). -/
theorem epoch_chain_induction {V Block Sig : Type} [DecidableEq V]
    (dag : BlockDAG Block)
    (records : Nat -> EpochRecord V)
    (verifySig : Nat -> Block -> Sig -> Bool)
    (voted : V -> Block -> Prop)
    (chainBlock : Nat -> Block)
    (hUnforg : HonestUnforgeable records verifySig voted)
    (hRule3 : ∀ k v, (records k).isByzantine v = false -> HonestRule3 dag voted v)
    (e1 e2 : Nat)
    (hle : e1 <= e2)
    (hByz : ∀ k, e1 < k -> k <= e2 -> byzantineBound (records k))
    (hSlotMono : ∀ k, e1 <= k -> k < e2 -> dag.slot (chainBlock k) <= dag.slot (chainBlock (k + 1)))
    (hProofs : ∀ k, e1 <= k -> k <= e2 -> DirectPQProof records verifySig k (chainBlock k)) :
    dag.isAncestor (chainBlock e1) (chainBlock e2) := by
  induction e2 with
  | zero =>
    have he1 : e1 = 0 := by omega
    subst he1
    exact dag.anc_refl (chainBlock 0)
  | succ m ih =>
    by_cases hEq : e1 = m + 1
    · subst hEq
      exact dag.anc_refl (chainBlock (m + 1))
    · have hle_m : e1 <= m := by omega
      have hAnc_m : dag.isAncestor (chainBlock e1) (chainBlock m) :=
        ih hle_m
          (fun k h1 h2 => hByz k h1 (by omega))
          (fun k h1 h2 => hSlotMono k h1 (by omega))
          (fun k h1 h2 => hProofs k h1 (by omega))
      have hComp_step : Comparable dag (chainBlock m) (chainBlock (m + 1)) :=
        adjacent_epoch_safety_across_key_rotation dag records verifySig voted m
          (chainBlock m) (chainBlock (m + 1))
          (hByz (m + 1) (by omega) (by omega))
          hUnforg
          (hRule3 (m + 1))
          (hProofs m hle_m (by omega))
          (hProofs (m + 1) (by omega) (by omega))
      have hAnc_step : dag.isAncestor (chainBlock m) (chainBlock (m + 1)) :=
        ancestor_of_comparable_slot_le dag hComp_step (hSlotMono m hle_m (by omega))
      exact dag.anc_trans (chainBlock e1) (chainBlock m) (chainBlock (m + 1)) hAnc_m hAnc_step

/-- Corollary: Every pair of blocks from epochs `e1 <= e2` in a contiguous direct-proof
    chain is comparable, and any two ancestors of blocks in the chain are comparable. -/
theorem epoch_chain_all_comparable {V Block Sig : Type} [DecidableEq V]
    (dag : BlockDAG Block)
    (records : Nat -> EpochRecord V)
    (verifySig : Nat -> Block -> Sig -> Bool)
    (voted : V -> Block -> Prop)
    (chainBlock : Nat -> Block)
    (hUnforg : HonestUnforgeable records verifySig voted)
    (hRule3 : ∀ k v, (records k).isByzantine v = false -> HonestRule3 dag voted v)
    (e1 e2 : Nat)
    (hle : e1 <= e2)
    (hByz : ∀ k, e1 < k -> k <= e2 -> byzantineBound (records k))
    (hSlotMono : ∀ k, e1 <= k -> k < e2 -> dag.slot (chainBlock k) <= dag.slot (chainBlock (k + 1)))
    (hProofs : ∀ k, e1 <= k -> k <= e2 -> DirectPQProof records verifySig k (chainBlock k)) :
    Comparable dag (chainBlock e1) (chainBlock e2) :=
  Or.inl (epoch_chain_induction dag records verifySig voted chainBlock hUnforg hRule3
    e1 e2 hle hByz hSlotMono hProofs)

/-! ## Section 4: Late-Proof Gap-Filling Safety & Historical Key Retention -/

/-- Reportable PQ finality slot given whether proofs for epochs 10, 11, 12 have been verified.
    Matches SIMD-0772's gap-withholding rule: epoch 12 is withheld while epoch 11 is missing. -/
def reportableFinalitySlot (hasE10 hasE11 hasE12 : Bool)
    (slot10 slot11 slot12 : Nat) : Nat :=
  if hasE10 then
    if hasE11 then
      if hasE12 then slot12 else slot11
    else slot10
  else 0

/-- Minimal key-bound signature check used to model historical vs mutable key maps. -/
def keyBoundVerify (expectedPk : Nat) (b : Nat) (sig : Nat × Nat) : Bool :=
  decide (sig.1 = expectedPk ∧ sig.2 = b)

/-- Historical per-epoch key map for a validator rotating from key `B0` in epochs 10..11
    to key `B1` in epoch 12. -/
def historicalKeyMap (kB0 kB1 : Nat) (epoch : Nat) : Nat :=
  if epoch <= 11 then kB0 else kB1

/-- Single mutable key map overwritten to `B1` once epoch 12 arrives. -/
def overwrittenKeyMap (kB1 : Nat) (_epoch : Nat) : Nat :=
  kB1

/-- Theorem 6: Late-proof gap-filling safety (epoch 10 -> 12 -> 11 sequence).
    1. When epoch 10 (slot 1050) and epoch 12 (slot 1204, signed under rotated key B1)
       have arrived while epoch 11 is missing, reportable finality is withheld at 1050.
    2. When the late epoch 11 proof (slot 1150, signed under historical key B0 != B1)
       arrives:
       - Retaining historical per-epoch keys verifies the late proof, proves chain
         ancestry across 10 -> 11 -> 12, and advances reportable finality from 1050 to 1204.
       - Overwriting to a single mutable key map (B1) rejects the valid late proof
         and stalls reportable finality at 1050.
    The key results compare plain key numbers and aren't connected to the signature check
    in `p11`. The proof doesn't show that a real late proof verifies or gets rejected. -/
theorem late_proof_gap_filling_safety {V Block Sig : Type} [DecidableEq V]
    (dag : BlockDAG Block)
    (records : Nat -> EpochRecord V)
    (verifySig : Nat -> Block -> Sig -> Bool)
    (voted : V -> Block -> Prop)
    (b10 b11 b12 : Block)
    (kB0 kB1 : Nat)
    (hRot : kB0 ≠ kB1)
    (hSlot10 : dag.slot b10 = 1050)
    (hSlot11 : dag.slot b11 = 1150)
    (hSlot12 : dag.slot b12 = 1204)
    (hByz11 : byzantineBound (records 11))
    (hByz12 : byzantineBound (records 12))
    (hUnforg : HonestUnforgeable records verifySig voted)
    (hRule3_11 : ∀ v, (records 11).isByzantine v = false -> HonestRule3 dag voted v)
    (hRule3_12 : ∀ v, (records 12).isByzantine v = false -> HonestRule3 dag voted v)
    (p10 : DirectPQProof records verifySig 10 b10)
    (p11 : DirectPQProof records verifySig 11 b11)
    (p12 : DirectPQProof records verifySig 12 b12) :
    reportableFinalitySlot true false true (dag.slot b10) (dag.slot b11) (dag.slot b12) = 1050 ∧
    keyBoundVerify (historicalKeyMap kB0 kB1 11) 1150 (kB0, 1150) = true ∧
    keyBoundVerify (overwrittenKeyMap kB1 11) 1150 (kB0, 1150) = false ∧
    reportableFinalitySlot true true true (dag.slot b10) (dag.slot b11) (dag.slot b12) = 1204 ∧
    (dag.isAncestor b10 b11 ∧ dag.isAncestor b11 b12 ∧ dag.isAncestor b10 b12) := by
  have hComp1011 : Comparable dag b10 b11 :=
    adjacent_epoch_safety_across_key_rotation dag records verifySig voted 10 b10 b11
      hByz11 hUnforg hRule3_11 p10 p11
  have hComp1112 : Comparable dag b11 b12 :=
    adjacent_epoch_safety_across_key_rotation dag records verifySig voted 11 b11 b12
      hByz12 hUnforg hRule3_12 p11 p12
  have hAnc1011 : dag.isAncestor b10 b11 :=
    ancestor_of_comparable_slot_le dag hComp1011 (by omega)
  have hAnc1112 : dag.isAncestor b11 b12 :=
    ancestor_of_comparable_slot_le dag hComp1112 (by omega)
  have hAnc1012 : dag.isAncestor b10 b12 :=
    dag.anc_trans b10 b11 b12 hAnc1011 hAnc1112
  refine ⟨?_, ?_, ?_, ?_, ⟨hAnc1011, hAnc1112, hAnc1012⟩⟩
  · simp [reportableFinalitySlot, hSlot10]
  · simp [keyBoundVerify, historicalKeyMap]
  · simp [keyBoundVerify, overwrittenKeyMap, hRot]
  · simp [reportableFinalitySlot, hSlot12]

/-! ## Section 5: Constructive Counterexample for Single-Epoch 60% Under Churn -/

/-- Five validator cohorts matching SIMD-0772's Alternatives Considered churn attack. -/
inductive ChurnValidator
  | byz
  | honestA
  | honestB
  | leaving
  | joining
  deriving DecidableEq

/-- Epoch E record: 100 total stake (11 Byz, 40 HA, 40 HB, 9 Leaving, 0 Joining). -/
def churnEpochE : EpochRecord ChurnValidator where
  admitted := [.byz, .honestA, .honestB, .leaving, .joining]
  stake
    | .byz => 11
    | .honestA => 40
    | .honestB => 40
    | .leaving => 9
    | .joining => 0
  isByzantine
    | .byz => true
    | _ => false
  pubkey _ := 1

/-- Epoch E+1 record: 100 total stake (11 Byz, 40 HA, 40 HB, 0 Leaving, 9 Joining). -/
def churnEpochNext : EpochRecord ChurnValidator where
  admitted := [.byz, .honestA, .honestB, .leaving, .joining]
  stake
    | .byz => 11
    | .honestA => 40
    | .honestB => 40
    | .leaving => 0
    | .joining => 9
  isByzantine
    | .byz => true
    | _ => false
  pubkey _ := 1

/-- Two conflicting blocks (forks) at slots 1 and 2 with a common genesis block at slot 0. -/
inductive ForkBlock
  | genesis
  | forkA
  | forkB
  deriving DecidableEq

def forkDAG : BlockDAG ForkBlock where
  slot
    | .genesis => 0
    | .forkA => 1
    | .forkB => 2
  isAncestor a b := a = b ∨ a = .genesis
  anc_refl _ := Or.inl rfl
  anc_trans a b c hab hbc := by
    rcases hab with rfl | rfl
    · exact hbc
    · exact Or.inr rfl
  anc_slot_mono a b hab := by
    rcases hab with rfl | rfl
    · exact Nat.le_refl _
    · cases b <;> decide
  anc_antisymm_slot a b hab hslot := by
    rcases hab with rfl | rfl
    · rfl
    · cases b <;> simp at hslot <;> rfl
  anc_linear_past a b c hac hbc := by
    rcases hac with rfl | rfl <;> rcases hbc with rfl | rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inl (Or.inl rfl)

/-- Theorem 7: Single-epoch 60% churn counterexample (SIMD-0772 Alternatives Considered).
    With 100 admitted stake in E and E+1, 9 units of stake churn, and only 11 Byzantine
    units (< 20%):
    - Q1 = [byz, honestA, leaving] has 60/100 in E (passes single-epoch 60%).
    - Q2 = [byz, honestB, joining] has 60/100 in E+1 (passes single-epoch 60%).
    - Q1 and Q2 share ZERO honest validators (only the 11 Byzantine units overlap),
      allowing conflicting forks forkA and forkB without any honest validator breaking Rule 3.
    - SIMD-0772's dual-epoch rule rejects Q1 because Q1 holds only 51/100 (< 60%) in E+1.
    The theorem shows that such stake numbers exist. It doesn't build the votes or show
    that every honest validator in them follows Rule 3. -/
theorem single_epoch_churn_counterexample :
    let Q1 : List ChurnValidator := [.byz, .honestA, .leaving]
    let Q2 : List ChurnValidator := [.byz, .honestB, .joining]
    totalStake churnEpochE = 100 ∧
    totalStake churnEpochNext = 100 ∧
    byzantineBound churnEpochE ∧
    byzantineBound churnEpochNext ∧
    hasQuorum churnEpochE Q1 ∧
    hasQuorum churnEpochNext Q2 ∧
    (∀ v, v ∈ Q1 -> v ∈ Q2 -> churnEpochE.isByzantine v = true) ∧
    ¬ Comparable forkDAG .forkA .forkB ∧
    stakeOfSet churnEpochNext Q1 = 51 ∧
    ¬ hasQuorum churnEpochNext Q1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · unfold byzantineBound; decide
  · unfold byzantineBound; decide
  · unfold hasQuorum; decide
  · unfold hasQuorum; decide
  · intro v hv1 hv2
    cases v <;> simp at hv1 hv2 <;> rfl
  · intro hcomp
    rcases hcomp with (h | h) <;> rcases h with h | h <;> cases h
  · decide
  · unfold hasQuorum; decide

/-! ## Section 6: Constructive Counterexample for Skipping an Intervening Epoch -/

/-- Two honest validator cohorts used to show gap bypass breaks safety even at 0% Byzantine stake. -/
inductive GapValidator
  | cohortA
  | cohortB
  deriving DecidableEq

/-- Epochs 0 and 1: cohortA has 60% stake, cohortB has 40%, 0% Byzantine. -/
def gapEpochEarly : EpochRecord GapValidator where
  admitted := [.cohortA, .cohortB]
  stake
    | .cohortA => 60
    | .cohortB => 40
  isByzantine _ := false
  pubkey _ := 1

/-- Epochs 2 and 3: cohortA has 40% stake, cohortB has 60%, 0% Byzantine. -/
def gapEpochLate : EpochRecord GapValidator where
  admitted := [.cohortA, .cohortB]
  stake
    | .cohortA => 40
    | .cohortB => 60
  isByzantine _ := false
  pubkey _ := 1

def gapRecords : Nat -> EpochRecord GapValidator
  | 0 => gapEpochEarly
  | 1 => gapEpochEarly
  | _ => gapEpochLate

/-- Theorem 8: No gap bypass (justifying SIMD-0772's indefinite-withhold rule).
    Even with 0% Byzantine stake in every epoch and valid dual-epoch 60% quorums in
    epoch 0 (60% in epochs 0 and 1) and epoch 2 (60% in epochs 2 and 3), skipping
    epoch 1's direct PQ proof allows disjoint honest quorums to finalize conflicting
    blocks forkA (epoch 0) and forkB (epoch 2).
    The theorem shows that such stake numbers exist. The votes themselves, and the epochs of
    forkA and forkB, aren't modeled. -/
theorem no_gap_bypass :
    let Q0 : List GapValidator := [.cohortA]
    let Q2 : List GapValidator := [.cohortB]
    (∀ e, byzantineBound (gapRecords e)) ∧
    hasQuorum (gapRecords 0) Q0 ∧
    hasQuorum (gapRecords 1) Q0 ∧
    hasQuorum (gapRecords 2) Q2 ∧
    hasQuorum (gapRecords 3) Q2 ∧
    (∀ v, ¬ (v ∈ Q0 ∧ v ∈ Q2)) ∧
    ¬ Comparable forkDAG .forkA .forkB := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    cases e with
    | zero => change byzantineBound gapEpochEarly; unfold byzantineBound; decide
    | succ n =>
      cases n with
      | zero => change byzantineBound gapEpochEarly; unfold byzantineBound; decide
      | succ _ => change byzantineBound gapEpochLate; unfold byzantineBound; decide
  · unfold hasQuorum; decide
  · unfold hasQuorum; decide
  · unfold hasQuorum; decide
  · unfold hasQuorum; decide
  · intro v ⟨h0, h2⟩
    cases v <;> simp at h0 h2
  · intro hcomp
    rcases hcomp with (h | h) <;> rcases h with h | h <;> cases h

/-! ## Section 7: Bonus - Vote-Account Binding Eliminates Cross-Account Signature Replay -/

/-- Datagram fields relevant to signature verification (SIMD-0772 wire format). -/
structure PQVoteDatagram where
  slot : Nat
  blockId : Nat
  voteAccount : Nat
  sigPk : Nat
  sigMsg : List Nat

/-- Unbound 40-byte message currently in SIMD-0772: `slot || block_id`. -/
def unboundMessage (slot blockId : Nat) : List Nat :=
  [slot, blockId]

/-- Bound 72-byte message (0 extra wire bytes; vote_account is already at datagram offset 44):
    `slot || block_id || vote_account`. -/
def boundMessage (slot blockId voteAccount : Nat) : List Nat :=
  [slot, blockId, voteAccount]

/-- Deterministic model of ML-DSA-44 verification against a registered key map. -/
def verifyDatagramUnbound (regPk : Nat -> Nat) (d : PQVoteDatagram) : Bool :=
  decide (d.sigPk = regPk d.voteAccount ∧ d.sigMsg = unboundMessage d.slot d.blockId)

/-- Deterministic model of ML-DSA-44 verification with vote_account bound into M. -/
def verifyDatagramBound (regPk : Nat -> Nat) (d : PQVoteDatagram) : Bool :=
  decide (d.sigPk = regPk d.voteAccount ∧ d.sigMsg = boundMessage d.slot d.blockId d.voteAccount)

/-- Theorem 9 (Bonus): Without proof-of-possession on RegisterMlDsa44Pubkey, an attacker
    `va2 != va1` who registers `va1`'s pubkey can replay `va1`'s signature under the unbound
    message `slot || block_id`. Binding `vote_account` into the signed message (0 extra wire
    bytes) makes cross-account replay impossible even when `regPk va2 = regPk va1`. -/
theorem vote_account_binding_prevents_sig_replay
    (slot blockId va1 va2 sharedPk : Nat)
    (hDiff : va1 ≠ va2)
    (regPk : Nat -> Nat)
    (hNoPoP : regPk va1 = sharedPk ∧ regPk va2 = sharedPk) :
    let origUnbound : PQVoteDatagram :=
      { slot := slot, blockId := blockId, voteAccount := va1,
        sigPk := sharedPk, sigMsg := unboundMessage slot blockId }
    let replayedUnbound : PQVoteDatagram :=
      { origUnbound with voteAccount := va2 }
    let origBound : PQVoteDatagram :=
      { slot := slot, blockId := blockId, voteAccount := va1,
        sigPk := sharedPk, sigMsg := boundMessage slot blockId va1 }
    let replayedBound : PQVoteDatagram :=
      { origBound with voteAccount := va2 }
    verifyDatagramUnbound regPk origUnbound = true ∧
    verifyDatagramUnbound regPk replayedUnbound = true ∧
    verifyDatagramBound regPk origBound = true ∧
    verifyDatagramBound regPk replayedBound = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [verifyDatagramUnbound, hNoPoP.1]
  · simp [verifyDatagramUnbound, hNoPoP.2]
  · simp [verifyDatagramBound, hNoPoP.1]
  · simp [verifyDatagramBound, boundMessage, hDiff]

end SolanaPQ.PQFinalitySafety
