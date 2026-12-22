# Solana Post-Quantum Formal Proofs (Lean 4)

Machine-checked Lean 4 proofs for Solana post-quantum (PQ) protocol proposals across 200ms slots:

- **SIMD-0781 (Section 4.2) + `apfitzge/agave #22`**: Congestion-Aware Convex Witness Market
- **SIMD-0781 (Section 5.1) + `0xNyk/solana-pq-pubkey-dedup`**: Slot-Scoped PQ Pubkey Deduplication
- **SIMD-0782 + `apfitzge/agave #23`**: Q-Day Cutover and Two-Stage Recovery State Machine
- **SIMD-0784**: 12 KiB (12,288 B) TxV1/TxV2 Transaction Size Limit
- **SIMD-0772 (PR #772, commit `2d40958`)**: Post-Quantum Consensus Safety (Dual-Epoch 60% Quorum, Key Rotation, Gap-Filling, and Cross-Account Replay)

All proofs use pure Lean 4 standard library (`leanprover/lean4:v4.36.0`, zero external dependencies, zero `sorry`, zero custom `axiom`, zero compiler warnings).

## Quick Verification

```bash
lake build
```

Verify zero `sorry` and zero custom `axiom`:

```bash
rg "\bsorry\b|\baxiom\b" SolanaPQ/ SolanaPQ.lean
```

## Proved Modules & Theorems

### 1. `SolanaPQ/WitnessFeeCurve.lean` (SIMD-0781 Section 4.2 / `agave #22`)

Formalizes the deterministic integer witness fee curve (`base = 50 lam/B` above the 65 B Ed25519 baseline, `U_target = 5,000 bps (50%)`, `k = 20`, `21x` cap):

- `convexWitnessFee_zero_bytes`: Zero excess witness bytes always pays 0 lamports.
- `convexWitnessFee_below_target`: Exact `1x` base fee for all utilizations `u <= 5,000 bps`.
- `convexWitnessFee_eq_div`: Closed-form equivalence between the below-target branch and the rounded integer formula.
- `convexWitnessFee_mono_utilization`: Monotonicity in slot witness utilization (`u1 <= u2 -> fee u1 <= fee u2`).
- `convexWitnessFee_mono_bytes`: Monotonicity in excess witness bytes (`b1 <= b2 -> fee b1 <= fee b2`).
- `convexWitnessFee_le_21x`: Exact `21x` upper bound across all utilizations.
- `convexWitnessFee_at_saturation`: Exact `21x` saturation for all `u >= 10,000 bps`.
- `convexWitnessFee_u128_no_overflow`: Intermediate `u128` numerator strictly `< 2^128` for all `u64` byte inputs.
- `convexWitnessFee_u64_no_overflow`: Final `u64` fee strictly `< 2^64` for all inputs up to `10^15` bytes.
- `convexWitnessFee_verified_points`: Concrete verified points for ML-DSA-44 (3,669 B excess) and FN-DSA-512 (1,500 B excess).

### 2. `SolanaPQ/PubkeyDedup.lean` (SIMD-0781 Section 5.1 / `solana-pq-pubkey-dedup`)

Formalizes the slot-scoped append-only pubkey table with `u16` index cap (65,535 unique pubkeys):

- `encodeSlot_roundtrip`: Exact round-trip soundness (`decodeSlot st = some xs`) for every encoded slot.
- `encodeSlot_succeeds_of_length_le`: Completeness and round-trip for any slot with `<= 65,535` signers.
- `encodeSlot_deterministic`: Identical entry order yields identical table and index stream.
- `encodeSlot_length_invariants`: Preserves exact signer count and bounds unique table length.
- `dedup_no_bloat_iff`: Exact necessary and sufficient condition for deduplication to save or match raw pubkey bytes (`total * 2 <= (total - unique) * pkSize`).
- `mldsa44_dedup_saves_at_1pct_repeat`: Strict byte savings for ML-DSA-44 (1,312 B pubkey) whenever at least 1% of signers repeat.
- `fndsa512_dedup_saves_at_1pct_repeat`: Strict byte savings for FN-DSA-512 (897 B pubkey) whenever at least 1% of signers repeat.

### 3. `SolanaPQ/QDayCutover.lean` (SIMD-0782 / `agave #23`)

The model follows [Agave prototype #23](https://github.com/apfitzge/agave/pull/23) and the [merged registry layout](https://github.com/solana-program/pq-key-registry/blob/c9fedb9979a0d928b78c2cc9db03fadb90734958/interface/src/state.rs#L8-L26). It assumes the validator supplies a frozen account and a trusted snapshot slot. The proof checks length and slot compatibility on decoded fields. It assumes the version, owner, address and wallet checks passed. Snapshot selection, byte decoding and enforcement in a running validator remain outside the proof.

- `recovery_respects_snapshot` covers both version 1 layouts. Current 74-byte records require an update slot at or before the snapshot. Historical 114-byte records lack an update slot and depend on the snapshot provider for provenance.
- `future_update_rejected` rules out a grant for a later update. `snapshot_includes_boundary` proves that an update at the snapshot slot passes the slot check.

- `no_recovery_before_cutover`: Recovery cannot execute before Q-Day cutover.
- `no_ed25519_spend_after_cutover`: Ed25519 spend is rejected once cutover is active.
- `recovery_requires_precutover_commitment`: Recovery requires a valid snapshot-frozen pre-cutover registry commitment.
- `recovery_requires_valid_proof`: Recovery requires valid Stage 1 Merkle depth, canonical key set, PQ signature, and Stage 2 root match.
- `recovery_rejects_pda`: The model excludes PDAs from direct authority recovery.
- `no_double_recovery` & `recovery_is_one_shot`: Recovery sets `recovered = true` and blocks all subsequent replays.
- `cutover_is_irreversible`, `recovered_is_permanent`, `no_ed25519_spend_ever_after_cutover`: Global safety across arbitrary multi-step reachable paths.

### 4. `SolanaPQ/TxSizeBounds.lean` (SIMD-0784 12 KiB Limit)

Formalizes exact TxV1/TxV2 header and SIMD-0759 ML-DSA-44 typed signature byte bounds (3,734 B per typed signature, 42 B fixed header, 32 B per inline address):

- `constants_exact`: Verifies 42 B header, 3,734 B ML-DSA-44 typed signature, and 3,766 B total per signer.
- `three_mldsa44_exceeds_8kib`: 3 ML-DSA-44 signers exceed 8,192 B by 3,010 B before message bytes.
- `three_mldsa44_fits_12kib`: 3 ML-DSA-44 signers fit inside 12,288 B with 1,086 B message budget (948 B after header and 3 signer addresses).
- `two_mldsa44_8kib_budget`: 2 ML-DSA-44 signers leave only 724 B (`< 1,024 B`) at 8,192 B (618 B after header and 2 addresses).
- `two_mldsa44_12kib_budget`: 2 ML-DSA-44 signers leave 4,820 B (`> 4,096 B`) at 12,288 B (4,714 B after header and 2 addresses).
- `one_mldsa44_128_accounts_bounds`: 1 ML-DSA-44 signer with 128 inline accounts (8,280 B) fails 8,192 B and fits 12,288 B.
- `max_mldsa44_signers_under_8kib` & `max_mldsa44_signers_under_12kib`: Exact signer capacity is 2 under 8 KiB and 3 under 12 KiB.
- `four_mldsa44_exceeds_12kib`: 4 ML-DSA-44 signers exceed 12,288 B by 2,648 B.

### 5. `SolanaPQ/PQFinalitySafety.lean` (SIMD-0772 / PR #772, commit `2d40958`)

Formalizes SIMD-0772's dual-epoch 60% ML-DSA-44 consensus finality safety model, key-rotation and late-proof conformance behavior, constructive counterexamples, and the 0-byte vote-account binding fix (14 theorems total, including 5 helper lemmas and 9 headline theorems):

- `stakeSum_inter_ge` & `exists_honest_of_stake_gt`: Inclusion-exclusion stake accounting over finite admitted validator lists and honest-voter existence when quorum stake exceeds Byzantine stake.
- `dual_epoch_quorum_intersection`: Any two `>= 60%` quorums intersect in at least `20%` of admitted stake.
- `honest_voter_in_intersection`: Under strictly `< 20%` Byzantine stake, any two `>= 60%` quorums share at least one honest validator.
- `ancestor_of_comparable_slot_le` & `eq_of_comparable_same_slot`: Monotonic slot ordering and uniqueness per slot on comparable blocks.
- `same_epoch_safety`: Two blocks with direct PQ proofs in the same epoch lie on one chain and are equal if they share the same slot.
- `adjacent_epoch_safety_across_key_rotation`: Direct PQ proofs in epochs `e` and `e + 1` lie on one chain via their epoch `e + 1` stake overlap, even when validators rotate ML-DSA-44 public keys between `e` and `e + 1` (commit `2d40958`).
- `epoch_chain_induction` & `epoch_chain_all_comparable`: Contiguous direct PQ proofs across `[e1, e2]` establish ancestry and chain comparability across the entire epoch range.
- `late_proof_gap_filling_safety`: Formalizes the epoch `10 -> 12 -> 11` late-proof conformance sequence (slots `1050 -> 1204`, rotated keys `B0 != B1`): retaining historical per-epoch key maps verifies the late epoch 11 proof and advances reportable finality to `1204`, while overwriting with a single mutable key map rejects the valid late proof and stalls finality at `1050`.
- `single_epoch_churn_counterexample`: Constructive 100-unit witness (11 Byzantine, 40 HA, 40 HB, 9 Leaving/Joining) proving single-epoch 60% quorums allow 0 honest overlap and conflicting forks, while the dual-epoch rule rejects the leaving quorum (`51/100 < 60/100`).
- `no_gap_bypass`: Constructive counterexample proving that skipping an intervening epoch `e + 1` allows disjoint dual-epoch 60% quorums to finalize conflicting blocks even at `0%` Byzantine stake.
- `vote_account_binding_prevents_sig_replay`: Proves that omitting `vote_account` from the signed message `M` allows cross-account signature replay when `RegisterMlDsa44Pubkey` lacks proof-of-possession, and that binding `vote_account` into `M` (0 extra wire bytes) eliminates replay.

## License

MIT OR Apache-2.0
