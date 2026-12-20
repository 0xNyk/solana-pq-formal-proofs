/-
  SolanaPQ/PubkeyDedup.lean
  Formal verification of Slot-Scoped PQ Pubkey Deduplication
  (SIMD-0781 Section 5.1 and 0xNyk/solana-pq-pubkey-dedup).

  Properties proved (200ms Solana slots):
    1. Round-trip soundness: decodeSlot (encodeSlot xs) = some xs for any slot
       with at most 65,535 unique pubkeys (u16 index cap).
    2. Determinism: identical entry order yields identical table and index stream.
    3. Exact byte-savings characterization and no-bloat bounds for
       ML-DSA-44 (1,312 B pubkey) and FN-DSA-512 (897 B pubkey) with 2 B u16 indices.
-/

namespace SolanaPQ.PubkeyDedup

def maxTableEntriesU16 : Nat := 65535
def maxTableEntriesDoS : Nat := 4096
def indexByteSize : Nat := 2
def mldsa44PubkeyBytes : Nat := 1312
def fndsa512PubkeyBytes : Nat := 897

structure SlotDedupTable (K : Type _) where
  table : List K
  indices : List Nat
  deriving Repr, DecidableEq

/-- Returns the first index of key k in table, if present. -/
def findKeyIndex [BEq K] : List K -> K -> Option Nat
  | [], _ => none
  | x :: xs, k =>
      if x == k then
        some 0
      else
        (findKeyIndex xs k).map (· + 1)

theorem findKeyIndex_sound [BEq K] [LawfulBEq K] :
    ∀ (table : List K) (k : K) (i : Nat),
      findKeyIndex table k = some i -> table[i]? = some k
  | [], _, _, h => by simp [findKeyIndex] at h
  | x :: xs, k, i, h => by
      simp only [findKeyIndex] at h
      split at h
      · rename_i hxk
        have hi : i = 0 := by simpa using h.symm
        subst hi
        have heq : x = k := beq_iff_eq.mp hxk
        simp [heq]
      · cases hrec : findKeyIndex xs k with
        | none => simp [hrec] at h
        | some j =>
            simp [hrec] at h
            subst h
            simpa using findKeyIndex_sound xs k j hrec

theorem findKeyIndex_lt_length [BEq K] :
    ∀ (table : List K) (k : K) (i : Nat),
      findKeyIndex table k = some i -> i < table.length
  | [], _, _, h => by simp [findKeyIndex] at h
  | x :: xs, k, i, h => by
      simp only [findKeyIndex] at h
      split at h
      · have hi : i = 0 := by simpa using h.symm
        subst hi
        simp
      · cases hrec : findKeyIndex xs k with
        | none => simp [hrec] at h
        | some j =>
            simp [hrec] at h
            subst h
            have hlt := findKeyIndex_lt_length xs k j hrec
            simp only [List.length_cons]
            omega

/-- Append-only insertion: returns existing index or appends at table.length. -/
def insertKey [BEq K] (table : List K) (k : K) : List K × Nat :=
  match findKeyIndex table k with
  | some idx => (table, idx)
  | none => (table ++ [k], table.length)

/-- Step-by-step slot encoder maintaining append-only table and reverse index stream. -/
def encodeSlotAux [BEq K] (table : List K) (revIndices : List Nat) :
    List K -> List K × List Nat
  | [] => (table, revIndices.reverse)
  | k :: rest =>
      let (table', idx) := insertKey table k
      encodeSlotAux table' (idx :: revIndices) rest

/-- Bounded slot encoder enforcing the u16 index cap (65,535 unique pubkeys). -/
def encodeSlot [BEq K] (xs : List K) : Option (SlotDedupTable K) :=
  let (table, indices) := encodeSlotAux [] [] xs
  if table.length <= maxTableEntriesU16 then
    some { table := table, indices := indices }
  else
    none

/-- Slot decoder resolving every u16 table index back into the original pubkey stream. -/
def decodeSlot {K : Type _} (st : SlotDedupTable K) : Option (List K) :=
  st.indices.mapM (fun idx => st.table[idx]?)

private theorem getElem?_append_left {α : Type _} (l1 l2 : List α) {i : Nat} (h : i < l1.length) :
    (l1 ++ l2)[i]? = l1[i]? := by
  simp [List.getElem?_append_left h]

private theorem mapM_append_preserve {α : Type _} (table ext : List α) (idxs : List Nat) (out : List α)
    (hbound : ∀ i ∈ idxs, i < table.length)
    (hmap : idxs.mapM (fun idx => table[idx]?) = some out) :
    idxs.mapM (fun idx => (table ++ ext)[idx]?) = some out := by
  induction idxs generalizing out with
  | nil => simpa using hmap
  | cons idx rest ih =>
      have hi : idx < table.length := hbound idx (by simp)
      have hrest : ∀ j ∈ rest, j < table.length := fun j hj => hbound j (by simp [hj])
      simp only [List.mapM_cons, bind, Option.bind] at hmap ⊢
      rw [getElem?_append_left table ext hi]
      cases hget : table[idx]? with
      | none => simp [hget] at hmap
      | some v =>
          simp only [hget] at hmap ⊢
          cases hrec : rest.mapM (fun i => table[i]?) with
          | none => simp [hrec] at hmap
          | some vs =>
              simp only [hrec] at hmap
              rw [ih vs hrest hrec]
              simpa using hmap

private theorem encodeSlotAux_spec {K : Type _} [BEq K] [LawfulBEq K] :
    ∀ (rest table : List K) (revIndices : List Nat) (prefixVals : List K),
      (∀ i ∈ revIndices, i < table.length) ->
      revIndices.reverse.mapM (fun idx => table[idx]?) = some prefixVals ->
      let res := encodeSlotAux table revIndices rest
      res.2.mapM (fun idx => res.1[idx]?) = some (prefixVals ++ rest) ∧
      res.1.length <= table.length + rest.length ∧
      res.2.length = revIndices.length + rest.length
  | [], table, revIndices, prefixVals, _, hmap => by
      simp [encodeSlotAux, hmap]
  | k :: rest, table, revIndices, prefixVals, hbound, hmap => by
      simp only [encodeSlotAux]
      unfold insertKey
      cases hfind : findKeyIndex table k with
      | some idx =>
          have hlt : idx < table.length := findKeyIndex_lt_length table k idx hfind
          have hget : table[idx]? = some k := findKeyIndex_sound table k idx hfind
          have hbound' : ∀ i ∈ (idx :: revIndices), i < table.length := by
            intro i hi
            simp only [List.mem_cons] at hi
            rcases hi with rfl | hmem
            · exact hlt
            · exact hbound i hmem
          have hmap' : (idx :: revIndices).reverse.mapM (fun i => table[i]?) =
              some (prefixVals ++ [k]) := by
            rw [List.reverse_cons, List.mapM_append, hmap]
            simp [hget]
          have hih := encodeSlotAux_spec rest table (idx :: revIndices)
            (prefixVals ++ [k]) hbound' hmap'
          refine ⟨?_, ?_, ?_⟩
          · simpa [List.append_assoc] using hih.1
          · have h2 := hih.2.1; simp only [List.length_cons]; omega
          · have h3 := hih.2.2; simp only [List.length_cons] at h3 ⊢; omega
      | none =>
          let table' := table ++ [k]
          let idx := table.length
          have hlen' : table'.length = table.length + 1 := by simp [table']
          have hbound' : ∀ i ∈ (idx :: revIndices), i < table'.length := by
            intro i hi
            simp only [List.mem_cons] at hi
            rcases hi with rfl | hmem
            · omega
            · have := hbound i hmem; omega
          have hget : table'[idx]? = some k := by
            simp [table', idx]
          have hmapPrev : revIndices.reverse.mapM (fun i => table'[i]?) = some prefixVals := by
            apply mapM_append_preserve table [k] revIndices.reverse prefixVals
            · intro i hi
              exact hbound i (List.mem_reverse.mp hi)
            · exact hmap
          have hmap' : (idx :: revIndices).reverse.mapM (fun i => table'[i]?) =
              some (prefixVals ++ [k]) := by
            rw [List.reverse_cons, List.mapM_append, hmapPrev]
            simp [hget]
          have hih := encodeSlotAux_spec rest table' (idx :: revIndices)
            (prefixVals ++ [k]) hbound' hmap'
          refine ⟨?_, ?_, ?_⟩
          · simpa [List.append_assoc] using hih.1
          · have h2 := hih.2.1; simp only [table', idx, List.length_append, List.length_cons, List.length_nil] at h2 ⊢; omega
          · have h3 := hih.2.2; simp only [table', idx, List.length_cons] at h3 ⊢; omega

/-- Round-trip soundness: every successfully encoded slot decodes back to the exact input stream. -/
theorem encodeSlot_roundtrip {K : Type _} [BEq K] [LawfulBEq K] (xs : List K) (st : SlotDedupTable K)
    (h : encodeSlot xs = some st) :
    decodeSlot st = some xs := by
  have hspec := encodeSlotAux_spec xs [] [] [] (by simp) (by simp)
  by_cases hcap : (encodeSlotAux [] [] xs).1.length <= maxTableEntriesU16
  · simp only [encodeSlot, hcap, ↓reduceIte, Option.some.injEq] at h
    subst h
    simpa [decodeSlot] using hspec.1
  · simp only [encodeSlot, hcap, ↓reduceIte] at h
    cases h

/-- Bounded slot completeness: any slot with at most 65,535 signers encodes and round-trips. -/
theorem encodeSlot_succeeds_of_length_le {K : Type _} [BEq K] [LawfulBEq K] (xs : List K)
    (hlen : xs.length <= maxTableEntriesU16) :
    ∃ st, encodeSlot xs = some st ∧ decodeSlot st = some xs := by
  have hspec := encodeSlotAux_spec xs [] [] [] (by simp) (by simp)
  have htab : (encodeSlotAux [] [] xs).1.length <= maxTableEntriesU16 := by
    have h2 := hspec.2.1
    simp at h2
    omega
  refine ⟨{ table := (encodeSlotAux [] [] xs).1, indices := (encodeSlotAux [] [] xs).2 }, ?_, ?_⟩
  · simp [encodeSlot, htab]
  · simpa [decodeSlot] using hspec.1

/-- Determinism: identical entry order yields identical table and index stream. -/
theorem encodeSlot_deterministic {K : Type _} [BEq K] (xs ys : List K) (h : xs = ys) :
    encodeSlot xs = encodeSlot ys := by
  rw [h]

/-- Exact index count and unique-table upper bound. -/
theorem encodeSlot_length_invariants {K : Type _} [BEq K] [LawfulBEq K] (xs : List K)
    (st : SlotDedupTable K) (h : encodeSlot xs = some st) :
    st.indices.length = xs.length ∧ st.table.length <= xs.length := by
  have hspec := encodeSlotAux_spec xs [] [] [] (by simp) (by simp)
  by_cases hcap : (encodeSlotAux [] [] xs).1.length <= maxTableEntriesU16
  · simp only [encodeSlot, hcap, ↓reduceIte, Option.some.injEq] at h
    subst h
    refine ⟨by simpa using hspec.2.2, by simpa using hspec.2.1⟩
  · simp only [encodeSlot, hcap, ↓reduceIte] at h
    cases h

/-- Raw serialized pubkey bytes without slot-scoped deduplication. -/
def rawPubkeyBytes (total pkSize : Nat) : Nat :=
  total * pkSize

/-- Deduplicated pubkey bytes: unique table entries plus 2-byte u16 index per signer. -/
def dedupPubkeyBytes (unique total pkSize : Nat) : Nat :=
  unique * pkSize + total * indexByteSize

/-- Exact necessary and sufficient condition for deduplication to save or match raw bytes. -/
theorem dedup_no_bloat_iff (unique total pkSize : Nat) (h : unique <= total) :
    dedupPubkeyBytes unique total pkSize <= rawPubkeyBytes total pkSize <->
    total * indexByteSize <= (total - unique) * pkSize := by
  unfold dedupPubkeyBytes rawPubkeyBytes
  have hsplit : total * pkSize = unique * pkSize + (total - unique) * pkSize := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' h]
  rw [hsplit]
  omega

/-- ML-DSA-44 (1,312 B pubkey): whenever at least 1% of signers repeat, dedup strictly saves bytes. -/
theorem mldsa44_dedup_saves_at_1pct_repeat (unique total : Nat)
    (ht : 100 <= total) (hrep : 100 * unique <= 99 * total) :
    dedupPubkeyBytes unique total mldsa44PubkeyBytes <
      rawPubkeyBytes total mldsa44PubkeyBytes := by
  unfold dedupPubkeyBytes rawPubkeyBytes mldsa44PubkeyBytes indexByteSize
  omega

/-- FN-DSA-512 (897 B pubkey): whenever at least 1% of signers repeat, dedup strictly saves bytes. -/
theorem fndsa512_dedup_saves_at_1pct_repeat (unique total : Nat)
    (ht : 100 <= total) (hrep : 100 * unique <= 99 * total) :
    dedupPubkeyBytes unique total fndsa512PubkeyBytes <
      rawPubkeyBytes total fndsa512PubkeyBytes := by
  unfold dedupPubkeyBytes rawPubkeyBytes fndsa512PubkeyBytes indexByteSize
  omega

end SolanaPQ.PubkeyDedup
