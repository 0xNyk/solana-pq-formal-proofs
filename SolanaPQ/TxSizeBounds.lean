/-
  SolanaPQ/TxSizeBounds.lean
  Formal verification of SIMD-0784 (Increase TxV1/TxV2 Size Limit to 12,288 Bytes)
  against SIMD-0385 (TxV1 wire format), SIMD-0742 (8,192 B limit), and
  SIMD-0759 (ML-DSA-44 typed transaction signatures).
-/

namespace SolanaPQ.TxSizeBounds

def legacyAndV0Limit : Nat := 1232
def v1BaselineLimit : Nat := 4096
def simd0742Limit : Nat := 8192
def simd0784Limit : Nat := 12288

/-- Fixed TxV1/TxV2 header: VersionByte (1) + LegacyHeader (3) + ConfigMask (4)
    + LifetimeSpecifier (32) + NumInstructions (1) + NumAddresses (1) = 42 bytes. -/
def txV2FixedHeaderBytes : Nat := 1 + 3 + 4 + 32 + 1 + 1
def addressBytes : Nat := 32

/-- ML-DSA-44 (SIMD-0759 scheme 0x01) inline typed signature components. -/
def mldsa44SchemeByte : Nat := 1
def mldsa44BumpByte : Nat := 1
def mldsa44PubkeyBytes : Nat := 1312
def mldsa44SigBytes : Nat := 2420

def mldsa44TypedSigBytes : Nat :=
  mldsa44SchemeByte + mldsa44BumpByte + mldsa44PubkeyBytes + mldsa44SigBytes

def mldsa44TotalPerSignerBytes : Nat :=
  mldsa44TypedSigBytes + addressBytes

def typedSigsBytes (numSigners : Nat) : Nat :=
  numSigners * mldsa44TypedSigBytes

def minMessageBytes (numSigners : Nat) : Nat :=
  txV2FixedHeaderBytes + numSigners * addressBytes

def minTxV2Bytes (numSigners : Nat) : Nat :=
  minMessageBytes numSigners + typedSigsBytes numSigners

theorem constants_exact :
    txV2FixedHeaderBytes = 42 ∧
    mldsa44TypedSigBytes = 3734 ∧
    mldsa44TotalPerSignerBytes = 3766 := by
  decide

/-- 3 ML-DSA-44 signers strictly exceed 8,192 B by 3,010 B before message bytes. -/
theorem three_mldsa44_exceeds_8kib :
    typedSigsBytes 3 > simd0742Limit ∧
    typedSigsBytes 3 - simd0742Limit = 3010 := by
  decide

/-- 3 ML-DSA-44 signers strictly fit inside 12,288 B with 1,086 B message budget
    and 948 B remaining after fixed header and 3 signer addresses. -/
theorem three_mldsa44_fits_12kib :
    minTxV2Bytes 3 < simd0784Limit ∧
    simd0784Limit - typedSigsBytes 3 = 1086 ∧
    simd0784Limit - minTxV2Bytes 3 = 948 := by
  decide

/-- 2 ML-DSA-44 signers leave only 724 B (< 1 KiB) for the message at 8,192 B
    (618 B after fixed header and 2 signer addresses). -/
theorem two_mldsa44_8kib_budget :
    simd0742Limit - typedSigsBytes 2 = 724 ∧
    simd0742Limit - typedSigsBytes 2 < 1024 ∧
    simd0742Limit - minTxV2Bytes 2 = 618 := by
  decide

/-- 2 ML-DSA-44 signers leave 4,820 B (> 4 KiB) for the message at 12,288 B
    (4,714 B after fixed header and 2 signer addresses). -/
theorem two_mldsa44_12kib_budget :
    simd0784Limit - typedSigsBytes 2 = 4820 ∧
    simd0784Limit - typedSigsBytes 2 > 4096 ∧
    simd0784Limit - minTxV2Bytes 2 = 4714 := by
  decide

/-- 1 ML-DSA-44 signer with 128 inline accounts (SIMD-0743 lock limit) + 408 B config/ix
    consumes 8,280 B: fails 8,192 B, fits 12,288 B with 4,008 B headroom. -/
theorem one_mldsa44_128_accounts_bounds :
    let txBytes := txV2FixedHeaderBytes + 128 * addressBytes + 408 + typedSigsBytes 1
    txBytes = 8280 ∧ txBytes > simd0742Limit ∧ txBytes < simd0784Limit := by
  decide

/-- Exact maximum ML-DSA-44 signer capacity under 8,192 B is 2. -/
theorem max_mldsa44_signers_under_8kib (n : Nat) :
    typedSigsBytes n <= simd0742Limit <-> n <= 2 := by
  unfold typedSigsBytes mldsa44TypedSigBytes mldsa44SchemeByte mldsa44BumpByte
    mldsa44PubkeyBytes mldsa44SigBytes simd0742Limit
  omega

/-- Exact maximum ML-DSA-44 signer capacity under 12,288 B is 3. -/
theorem max_mldsa44_signers_under_12kib (n : Nat) :
    typedSigsBytes n <= simd0784Limit <-> n <= 3 := by
  unfold typedSigsBytes mldsa44TypedSigBytes mldsa44SchemeByte mldsa44BumpByte
    mldsa44PubkeyBytes mldsa44SigBytes simd0784Limit
  omega

/-- 4 ML-DSA-44 signers exceed 12,288 B by 2,648 B. -/
theorem four_mldsa44_exceeds_12kib :
    typedSigsBytes 4 > simd0784Limit ∧
    typedSigsBytes 4 - simd0784Limit = 2648 := by
  decide

end SolanaPQ.TxSizeBounds
