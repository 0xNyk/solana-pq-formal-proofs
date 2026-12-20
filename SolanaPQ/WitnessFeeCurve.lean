/-
  SolanaPQ/WitnessFeeCurve.lean
  Formal verification of the SIMD-0781 Section 4.2 Congestion-Aware Convex Witness Market
  and its deterministic integer implementation in apfitzge/agave PR #22 (fee/src/lib.rs).

  Parameters (200ms Solana slots):
    - Base witness fee above 65 B Ed25519 baseline: 50 lamports / byte
    - Target slot witness utilization: 5,000 bps (50.0%)
    - Maximum utilization cap: 10,000 bps (100.0%)
    - Quadratic surge coefficient: k = 20
    - Maximum surge multiplier: 1 + k = 21x
-/

namespace SolanaPQ.WitnessFeeCurve

def baseLamportsPerByte : Nat := 50
def targetUtilizationBps : Nat := 5000
def bpsDenominator : Nat := 10000
def congestionCurveK : Nat := 20
def maxMultiplier : Nat := 1 + congestionCurveK
def targetSq : Nat := targetUtilizationBps * targetUtilizationBps

def clampedUtilization (uBps : Nat) : Nat :=
  min uBps bpsDenominator

def baseFee (excessBytes : Nat) : Nat :=
  excessBytes * baseLamportsPerByte

def multiplierNum (uBps : Nat) : Nat :=
  if clampedUtilization uBps <= targetUtilizationBps then
    targetSq
  else
    targetSq +
      congestionCurveK *
        (clampedUtilization uBps - targetUtilizationBps) *
        (clampedUtilization uBps - targetUtilizationBps)

def convexWitnessFeeNumerator (excessBytes uBps : Nat) : Nat :=
  baseFee excessBytes * multiplierNum uBps + targetSq / 2

/-- Exact integer formula from apfitzge/agave PR #22 (calculate_convex_witness_fee). -/
def convexWitnessFee (excessBytes uBps : Nat) : Nat :=
  if excessBytes = 0 then
    0
  else if clampedUtilization uBps <= targetUtilizationBps then
    baseFee excessBytes
  else
    convexWitnessFeeNumerator excessBytes uBps / targetSq

theorem convexWitnessFee_zero_bytes (uBps : Nat) :
    convexWitnessFee 0 uBps = 0 := by
  simp [convexWitnessFee]

/-- Exact 1x multiplier for all slot witness utilizations at or below 50% (5,000 bps). -/
theorem convexWitnessFee_below_target (excessBytes uBps : Nat)
    (h : uBps <= targetUtilizationBps) :
    convexWitnessFee excessBytes uBps = baseFee excessBytes := by
  unfold convexWitnessFee clampedUtilization
  have hmin : min uBps bpsDenominator <= targetUtilizationBps := by omega
  by_cases hb : excessBytes = 0
  · subst hb; simp [baseFee]
  · simp [hb, hmin]

theorem multiplierNum_ge_targetSq (uBps : Nat) :
    targetSq <= multiplierNum uBps := by
  unfold multiplierNum
  split
  · exact Nat.le_refl _
  · exact Nat.le_add_right _ _

theorem multiplierNum_le_max (uBps : Nat) :
    multiplierNum uBps <= maxMultiplier * targetSq := by
  unfold multiplierNum maxMultiplier congestionCurveK targetSq targetUtilizationBps
    clampedUtilization bpsDenominator
  split
  · omega
  · have hle : min uBps 10000 - 5000 <= 5000 := by omega
    have hsq : (min uBps 10000 - 5000) * (min uBps 10000 - 5000) <= 5000 * 5000 :=
      Nat.mul_le_mul hle hle
    have hmul : 20 * (min uBps 10000 - 5000) * (min uBps 10000 - 5000) <= 20 * (5000 * 5000) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left 20 hsq
    omega

theorem multiplierNum_at_saturation (uBps : Nat) (h : bpsDenominator <= uBps) :
    multiplierNum uBps = maxMultiplier * targetSq := by
  unfold multiplierNum clampedUtilization
  have hmin : min uBps bpsDenominator = bpsDenominator := Nat.min_eq_right h
  rw [hmin]
  decide

theorem multiplierNum_mono {u1 u2 : Nat} (h : u1 <= u2) :
    multiplierNum u1 <= multiplierNum u2 := by
  unfold multiplierNum clampedUtilization
  have hmin : min u1 bpsDenominator <= min u2 bpsDenominator := by omega
  split <;> split
  · exact Nat.le_refl _
  · exact Nat.le_add_right _ _
  · omega
  · have hsub : min u1 bpsDenominator - targetUtilizationBps <=
        min u2 bpsDenominator - targetUtilizationBps := by omega
    have hsq :
        (min u1 bpsDenominator - targetUtilizationBps) *
          (min u1 bpsDenominator - targetUtilizationBps) <=
        (min u2 bpsDenominator - targetUtilizationBps) *
          (min u2 bpsDenominator - targetUtilizationBps) :=
      Nat.mul_le_mul hsub hsub
    have hmul :
        congestionCurveK * (min u1 bpsDenominator - targetUtilizationBps) *
          (min u1 bpsDenominator - targetUtilizationBps) <=
        congestionCurveK * (min u2 bpsDenominator - targetUtilizationBps) *
          (min u2 bpsDenominator - targetUtilizationBps) := by
      rw [Nat.mul_assoc, Nat.mul_assoc]
      exact Nat.mul_le_mul_left congestionCurveK hsq
    exact Nat.add_le_add_left hmul targetSq

/-- Unified closed-form equivalence: the below-target branch equals the general rounded formula. -/
theorem convexWitnessFee_eq_div (excessBytes uBps : Nat) :
    convexWitnessFee excessBytes uBps =
      convexWitnessFeeNumerator excessBytes uBps / targetSq := by
  unfold convexWitnessFee convexWitnessFeeNumerator
  by_cases hb : excessBytes = 0
  · subst hb
    simp [baseFee, targetSq, targetUtilizationBps]
  · simp only [hb, ↓reduceIte]
    split
    · rename_i hu
      have hm : multiplierNum uBps = targetSq := by
        unfold multiplierNum
        simp [hu]
      rw [hm]
      have hpos : 0 < targetSq := by decide
      have hlt : targetSq / 2 < targetSq := by decide
      rw [Nat.mul_comm (baseFee excessBytes) targetSq, Nat.mul_add_div hpos]
      have hzero : (targetSq / 2) / targetSq = 0 := Nat.div_eq_of_lt hlt
      omega
    · rfl

/-- Monotonicity in slot witness utilization: higher utilization never lowers the fee. -/
theorem convexWitnessFee_mono_utilization (excessBytes : Nat) {u1 u2 : Nat} (h : u1 <= u2) :
    convexWitnessFee excessBytes u1 <= convexWitnessFee excessBytes u2 := by
  rw [convexWitnessFee_eq_div, convexWitnessFee_eq_div]
  unfold convexWitnessFeeNumerator
  apply Nat.div_le_div_right
  apply Nat.add_le_add_right
  exact Nat.mul_le_mul_left (baseFee excessBytes) (multiplierNum_mono h)

/-- Monotonicity in excess witness bytes: larger witness never pays less. -/
theorem convexWitnessFee_mono_bytes {b1 b2 : Nat} (uBps : Nat) (h : b1 <= b2) :
    convexWitnessFee b1 uBps <= convexWitnessFee b2 uBps := by
  rw [convexWitnessFee_eq_div, convexWitnessFee_eq_div]
  unfold convexWitnessFeeNumerator baseFee
  apply Nat.div_le_div_right
  apply Nat.add_le_add_right
  exact Nat.mul_le_mul_right (multiplierNum uBps) (Nat.mul_le_mul_right baseLamportsPerByte h)

/-- Exact 21x upper bound across all utilizations. -/
theorem convexWitnessFee_le_21x (excessBytes uBps : Nat) :
    convexWitnessFee excessBytes uBps <= maxMultiplier * baseFee excessBytes := by
  rw [convexWitnessFee_eq_div]
  unfold convexWitnessFeeNumerator
  have hm := multiplierNum_le_max uBps
  have h1 : baseFee excessBytes * multiplierNum uBps + targetSq / 2 <=
      baseFee excessBytes * (maxMultiplier * targetSq) + targetSq / 2 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ hm) _
  have hdiv :
      (baseFee excessBytes * multiplierNum uBps + targetSq / 2) / targetSq <=
      (baseFee excessBytes * (maxMultiplier * targetSq) + targetSq / 2) / targetSq :=
    Nat.div_le_div_right h1
  have hpos : 0 < targetSq := by decide
  have hlt : targetSq / 2 < targetSq := by decide
  have hzero : (targetSq / 2) / targetSq = 0 := Nat.div_eq_of_lt hlt
  have hrew : baseFee excessBytes * (maxMultiplier * targetSq) =
      targetSq * (maxMultiplier * baseFee excessBytes) := by
    rw [Nat.mul_comm maxMultiplier targetSq]
    rw [← Nat.mul_assoc]
    rw [Nat.mul_comm (baseFee excessBytes) targetSq]
    rw [Nat.mul_assoc]
    rw [Nat.mul_comm (baseFee excessBytes) maxMultiplier]
  rw [hrew, Nat.mul_add_div hpos, hzero, Nat.add_zero] at hdiv
  exact hdiv

/-- Exact 21x saturation at or above 100% slot witness utilization (10,000 bps). -/
theorem convexWitnessFee_at_saturation (excessBytes uBps : Nat) (h : bpsDenominator <= uBps) :
    convexWitnessFee excessBytes uBps = maxMultiplier * baseFee excessBytes := by
  rw [convexWitnessFee_eq_div]
  unfold convexWitnessFeeNumerator
  rw [multiplierNum_at_saturation uBps h]
  have hpos : 0 < targetSq := by decide
  have hlt : targetSq / 2 < targetSq := by decide
  have hzero : (targetSq / 2) / targetSq = 0 := Nat.div_eq_of_lt hlt
  have hrew : baseFee excessBytes * (maxMultiplier * targetSq) =
      targetSq * (maxMultiplier * baseFee excessBytes) := by
    rw [Nat.mul_comm maxMultiplier targetSq]
    rw [← Nat.mul_assoc]
    rw [Nat.mul_comm (baseFee excessBytes) targetSq]
    rw [Nat.mul_assoc]
    rw [Nat.mul_comm (baseFee excessBytes) maxMultiplier]
  rw [hrew, Nat.mul_add_div hpos, hzero, Nat.add_zero]

/-- Zero u128 intermediate overflow for ALL u64 excess_witness_bytes and ANY utilization. -/
theorem convexWitnessFee_u128_no_overflow (excessBytes uBps : Nat) (hb : excessBytes < 2 ^ 64) :
    convexWitnessFeeNumerator excessBytes uBps < 2 ^ 128 := by
  unfold convexWitnessFeeNumerator baseFee
  have hm := multiplierNum_le_max uBps
  have hmax : maxMultiplier * targetSq = 525000000 := by decide
  have hhalf : targetSq / 2 = 12500000 := by decide
  have hbase : baseLamportsPerByte = 50 := rfl
  rw [hmax] at hm
  rw [hhalf, hbase]
  have h1 : excessBytes * 50 * multiplierNum uBps <= excessBytes * 50 * 525000000 :=
    Nat.mul_le_mul_left _ hm
  omega

/-- Zero u64 output overflow for any transaction or block up to 10^15 bytes (1 petabyte). -/
theorem convexWitnessFee_u64_no_overflow (excessBytes uBps : Nat) (hb : excessBytes <= 10 ^ 15) :
    convexWitnessFee excessBytes uBps < 2 ^ 64 := by
  have h21 := convexWitnessFee_le_21x excessBytes uBps
  unfold maxMultiplier congestionCurveK baseFee baseLamportsPerByte at h21
  omega

/-- Concrete verified fee points for ML-DSA-44 (3,669 B excess) and FN-DSA-512 (1,500 B excess). -/
theorem convexWitnessFee_verified_points :
    convexWitnessFee 3669 5000 = 183450 ∧
    convexWitnessFee 3669 10000 = 3852450 ∧
    convexWitnessFee 1500 5000 = 75000 ∧
    convexWitnessFee 1500 10000 = 1575000 := by
  decide

end SolanaPQ.WitnessFeeCurve
