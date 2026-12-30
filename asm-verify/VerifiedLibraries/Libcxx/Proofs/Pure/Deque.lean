/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.Pure

/-!
# Pure Layout & Ring-Index Model for LLVM `libc++` `std::__1::deque<T>`

ISA-free pure functional and layout model of LLVM `libc++` ABI v1 (`_LIBCPP_ABI_VERSION = 1`,
64-bit little-endian) `std::__1::deque<T>`:
- 48-byte object header: 32-byte `__map_` (`std::__split_buffer<T*>`: `__first_`, `__begin_`,
  `__end_`, `__end_cap_`) followed by 8-byte `__start_` and 8-byte `__size_`.
- Element-size-dependent block capacity `dequeBlockCap elemSize` (`4096 / elemSize` for
  `elemSize < 256`, else `16`) and block allocation size `dequeBlockBytes elemSize`.
- Ring-index invariant `DequeLayoutWf` and transition lemmas for empty construction, map
  reallocation/recentering, `push_back`, `pop_back`, `push_front`, and `pop_front`.
- Per-block slice (`dequeBlockLead`, `dequeBlockOff`, `dequeBlockTake`, `dequeBlockSlice`) and
  recursive block-chunking (`dequeBlockChunks`) algebra for element lookup, in-place mutation,
  and front/back push/pop framing.

Imports **only** `ProofLib.Pure` (`pure-import-boundary`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.Pure

/-! ## 1. ABI Layout Constants & Block Capacity (`_LIBCPP_ABI_VERSION = 1`) -/

/-- Byte offset of the embedded `__map_` (`std::__split_buffer<T*>`) field. -/
@[expose] def DEQUE_MAP_OFFSET : Nat := 0
/-- Byte offset of `__map_.__first_` (start of allocated map pointer buffer). -/
@[expose] def DEQUE_MAP_FIRST_OFFSET : Nat := 0
/-- Byte offset of `__map_.__begin_` (pointer to first active block pointer in map). -/
@[expose] def DEQUE_MAP_BEGIN_OFFSET : Nat := 8
/-- Byte offset of `__map_.__end_` (one-past-last active block pointer in map). -/
@[expose] def DEQUE_MAP_END_OFFSET : Nat := 16
/-- Byte offset of `__map_.__end_cap_` (one-past-end of allocated map pointer buffer). -/
@[expose] def DEQUE_MAP_END_CAP_OFFSET : Nat := 24
/-- Byte offset of `__start_` (element offset of logical index 0 within the active blocks). -/
@[expose] def DEQUE_START_OFFSET : Nat := 32
/-- Byte offset of `__size_` (number of live elements in the deque). -/
@[expose] def DEQUE_SIZE_OFFSET : Nat := 40
/-- Total size in bytes of `std::__1::deque<T>` (`sizeof = 48`). -/
@[expose] def DEQUE_OBJ_SIZE : Nat := 48

/-- Number of `T` elements per fixed-size block (`__deque_block_size<T>::value`). -/
@[expose] def dequeBlockCap (elemSize : Nat) : Nat :=
  if elemSize < 256 then 4096 / elemSize else 16

/-- Allocation size in bytes of one deque block (`elemSize * dequeBlockCap elemSize`). -/
@[expose] def dequeBlockBytes (elemSize : Nat) : Nat :=
  elemSize * dequeBlockCap elemSize

theorem dequeBlockCap_ge_16 {elemSize : Nat} (hpos : 0 < elemSize) :
    16 ≤ dequeBlockCap elemSize := by
  unfold dequeBlockCap
  split
  · rw [Nat.le_div_iff_mul_le hpos]; omega
  · omega

theorem dequeBlockCap_pos {elemSize : Nat} (hpos : 0 < elemSize) :
    0 < dequeBlockCap elemSize := by
  have := dequeBlockCap_ge_16 hpos; omega

theorem dequeBlockBytes_le_4096 {elemSize : Nat} (hlt : elemSize < 256) :
    dequeBlockBytes elemSize ≤ 4096 := by
  unfold dequeBlockBytes dequeBlockCap
  simp only [hlt, ↓reduceIte]
  exact Nat.mul_div_le 4096 elemSize

theorem dequeBlockBytes_pos {elemSize : Nat} (hpos : 0 < elemSize) :
    0 < dequeBlockBytes elemSize :=
  Nat.mul_pos hpos (dequeBlockCap_pos hpos)

/-! ## 2. Pure Layout Invariant & Ring-Index Arithmetic -/

/-- Well-formedness of a `libc++` deque's map/block geometry:
    - `B` is the positive per-block element capacity,
    - `frontSpare + numBlocks ≤ mapCap` bounds the active block range inside the map buffer,
    - `startIdx + len ≤ B * numBlocks` bounds live elements inside the allocated blocks,
    - `startIdx = 0` when `numBlocks = 0`, and `startIdx < 2 * B` when `numBlocks > 0`
      (matching `libc++`'s invariant that at most one leading spare block is retained). -/
@[expose] def DequeLayoutWf (B mapCap frontSpare numBlocks startIdx len : Nat) : Prop :=
  0 < B ∧
  frontSpare + numBlocks ≤ mapCap ∧
  startIdx + len ≤ B * numBlocks ∧
  (numBlocks = 0 → startIdx = 0) ∧
  (numBlocks > 0 → startIdx < 2 * B)

/-- Block index within `__map_.__begin_ .. __map_.__end_` holding logical element `i`. -/
@[expose] def dequeBlockIdx (B startIdx i : Nat) : Nat := (startIdx + i) / B

/-- Slot index within block `dequeBlockIdx B startIdx i` holding logical element `i`. -/
@[expose] def dequeSlotIdx (B startIdx i : Nat) : Nat := (startIdx + i) % B

theorem dequeBlockIdx_lt_of_add_lt {B numBlocks startIdx i : Nat}
    (hlt : startIdx + i < B * numBlocks) :
    dequeBlockIdx B startIdx i < numBlocks := by
  have hB : 0 < B := by cases B <;> simp_all
  unfold dequeBlockIdx
  rw [Nat.div_lt_iff_lt_mul hB, Nat.mul_comm]
  exact hlt

theorem dequeBlockIdx_lt {B numBlocks startIdx len i : Nat}
    (hbound : startIdx + len ≤ B * numBlocks) (hi : i < len) :
    dequeBlockIdx B startIdx i < numBlocks :=
  dequeBlockIdx_lt_of_add_lt (by omega)

theorem dequeSlotIdx_lt {B startIdx i : Nat} (hB : 0 < B) :
    dequeSlotIdx B startIdx i < B :=
  Nat.mod_lt (startIdx + i) hB

theorem dequeBlockIdx_mul_add_slot (B startIdx i : Nat) :
    dequeBlockIdx B startIdx i * B + dequeSlotIdx B startIdx i = startIdx + i := by
  unfold dequeBlockIdx dequeSlotIdx; rw [Nat.mul_comm]; exact Nat.div_add_mod (startIdx + i) B

theorem deque_has_back_spare {B numBlocks startIdx len : Nat}
    (hspare : startIdx + len < B * numBlocks) :
    dequeBlockIdx B startIdx len < numBlocks :=
  dequeBlockIdx_lt_of_add_lt hspare

theorem deque_back_spare_block_eq {B numBlocks startIdx len : Nat}
    (hlo : B * (numBlocks - 1) ≤ startIdx + len)
    (hhi : startIdx + len < B * numBlocks) :
    dequeBlockIdx B startIdx len = numBlocks - 1 := by
  have hB : 0 < B := by cases B <;> simp_all
  have hlt := deque_has_back_spare hhi
  have hge : numBlocks - 1 ≤ dequeBlockIdx B startIdx len := by
    unfold dequeBlockIdx; rw [Nat.le_div_iff_mul_le hB, Nat.mul_comm]; exact hlo
  omega

theorem deque_back_spare_slot_eq {B numBlocks startIdx len : Nat}
    (hlo : B * (numBlocks - 1) ≤ startIdx + len)
    (hhi : startIdx + len < B * numBlocks) :
    dequeSlotIdx B startIdx len = startIdx + len - B * (numBlocks - 1) := by
  have hdm := dequeBlockIdx_mul_add_slot B startIdx len
  rw [deque_back_spare_block_eq hlo hhi, Nat.mul_comm] at hdm
  omega

/-! ### `DequeLayoutWf` Corollaries & Transition Lemmas -/

theorem deque_empty_wf {B : Nat} (hB : 0 < B) : DequeLayoutWf B 0 0 0 0 0 :=
  ⟨hB, by omega, by simp, fun _ => rfl, fun h => by omega⟩

theorem DequeLayoutWf.blockCap_pos {B mapCap frontSpare numBlocks startIdx len : Nat}
    (hwf : DequeLayoutWf B mapCap frontSpare numBlocks startIdx len) : 0 < B := hwf.1

theorem DequeLayoutWf.len_eq_zero_of_numBlocks_zero
    {B mapCap frontSpare numBlocks startIdx len : Nat}
    (hwf : DequeLayoutWf B mapCap frontSpare numBlocks startIdx len) (h0 : numBlocks = 0) :
    len = 0 := by
  have hle := hwf.2.2.1; rw [h0, Nat.mul_zero] at hle; omega

theorem DequeLayoutWf.startIdx_lt_two_mul
    {B mapCap frontSpare numBlocks startIdx len : Nat}
    (hwf : DequeLayoutWf B mapCap frontSpare numBlocks startIdx len) : startIdx < 2 * B := by
  rcases hwf with ⟨hB, _, _, hz, hpos⟩
  by_cases h0 : numBlocks = 0
  · rw [hz h0]; omega
  · exact hpos (by omega)

theorem DequeLayoutWf.numBlocks_pos_of_len_pos
    {B mapCap frontSpare numBlocks startIdx len : Nat}
    (hwf : DequeLayoutWf B mapCap frontSpare numBlocks startIdx len) (hlen : 0 < len) :
    0 < numBlocks := by
  by_cases h0 : numBlocks = 0
  · have := hwf.len_eq_zero_of_numBlocks_zero h0; omega
  · omega

theorem DequeLayoutWf.blockIdx_lt
    {B mapCap frontSpare numBlocks startIdx len i : Nat}
    (hwf : DequeLayoutWf B mapCap frontSpare numBlocks startIdx len) (hi : i < len) :
    dequeBlockIdx B startIdx i < numBlocks :=
  dequeBlockIdx_lt hwf.2.2.1 hi

theorem DequeLayoutWf.slotIdx_lt
    {B mapCap frontSpare numBlocks startIdx len i : Nat}
    (hwf : DequeLayoutWf B mapCap frontSpare numBlocks startIdx len) :
    dequeSlotIdx B startIdx i < B :=
  dequeSlotIdx_lt hwf.1

theorem deque_remap_wf
    {B mapCap mapCap' frontSpare frontSpare' numBlocks startIdx len : Nat}
    (hwf : DequeLayoutWf B mapCap frontSpare numBlocks startIdx len)
    (hcap : frontSpare' + numBlocks ≤ mapCap') :
    DequeLayoutWf B mapCap' frontSpare' numBlocks startIdx len :=
  ⟨hwf.1, hcap, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2⟩

theorem deque_pop_front_keep_wf
    {B mapCap frontSpare numBlocks startIdx len : Nat}
    (hwf : DequeLayoutWf B mapCap frontSpare numBlocks startIdx len)
    (hlen : 0 < len) (hlt : startIdx + 1 < 2 * B) :
    DequeLayoutWf B mapCap frontSpare numBlocks (startIdx + 1) (len - 1) := by
  have hnb := hwf.numBlocks_pos_of_len_pos hlen
  rcases hwf with ⟨hB, hcap, hbound, _, _⟩
  exact ⟨hB, hcap, by omega, fun h0 => by omega, fun _ => hlt⟩

theorem deque_pop_front_drop_wf
    {B mapCap frontSpare numBlocks startIdx len : Nat}
    (hwf : DequeLayoutWf B mapCap frontSpare numBlocks startIdx len)
    (hlen : 0 < len) (heq : startIdx + 1 = 2 * B) :
    2 ≤ numBlocks ∧
    DequeLayoutWf B mapCap (frontSpare + 1) (numBlocks - 1) B (len - 1) := by
  rcases hwf with ⟨hB, hcap, hbound, _, _⟩
  have hge2 : 2 ≤ numBlocks := by
    cases numBlocks with
    | zero => simp at hbound; omega
    | succ k => cases k with | zero => simp at hbound; omega | succ _ => omega
  have hmul : B * (numBlocks - 1) + B = B * numBlocks := by
    have h1 : numBlocks - 1 + 1 = numBlocks := by omega
    calc B * (numBlocks - 1) + B
        = B * (numBlocks - 1 + 1) := (Nat.mul_succ B (numBlocks - 1)).symm
      _ = B * numBlocks := by rw [h1]
  exact ⟨hge2, hB, by omega, by omega, fun h0 => by omega, fun _ => by omega⟩

theorem deque_pop_front_step
    {B mapCap frontSpare numBlocks startIdx len : Nat}
    (hwf : DequeLayoutWf B mapCap frontSpare numBlocks startIdx len) (hlen : 0 < len) :
    if startIdx + 1 < 2 * B then
      DequeLayoutWf B mapCap frontSpare numBlocks (startIdx + 1) (len - 1)
    else
      2 ≤ numBlocks ∧
      DequeLayoutWf B mapCap (frontSpare + 1) (numBlocks - 1) B (len - 1) := by
  split
  · exact deque_pop_front_keep_wf hwf hlen ‹_›
  · have := hwf.startIdx_lt_two_mul
    exact deque_pop_front_drop_wf hwf hlen (by omega)

theorem deque_push_back_step
    {B mapCap frontSpare numBlocks startIdx len : Nat}
    (hwf : DequeLayoutWf B mapCap frontSpare numBlocks startIdx len)
    (hspare : startIdx + len < B * numBlocks) :
    DequeLayoutWf B mapCap frontSpare numBlocks startIdx (len + 1) :=
  ⟨hwf.1, hwf.2.1, by omega, hwf.2.2.2.1, hwf.2.2.2.2⟩

theorem deque_append_block_wf
    {B mapCap frontSpare numBlocks startIdx len : Nat}
    (hwf : DequeLayoutWf B mapCap frontSpare numBlocks startIdx len)
    (hcap : frontSpare + numBlocks + 1 ≤ mapCap) :
    DequeLayoutWf B mapCap frontSpare (numBlocks + 1) startIdx len ∧
    startIdx + len < B * (numBlocks + 1) := by
  have hlt2 := hwf.startIdx_lt_two_mul
  rcases hwf with ⟨hB, _, hbound, _, _⟩
  have hmul : B * (numBlocks + 1) = B * numBlocks + B := Nat.mul_succ B numBlocks
  exact ⟨⟨hB, by omega, by omega, fun h0 => by omega, fun _ => hlt2⟩, by omega⟩

theorem deque_push_back_grow_wf
    {B mapCap frontSpare numBlocks startIdx len : Nat}
    (hwf : DequeLayoutWf B mapCap frontSpare numBlocks startIdx len)
    (hcap : frontSpare + numBlocks + 1 ≤ mapCap) :
    DequeLayoutWf B mapCap frontSpare (numBlocks + 1) startIdx (len + 1) :=
  let ⟨hwf', hspare⟩ := deque_append_block_wf hwf hcap
  deque_push_back_step hwf' hspare

theorem deque_push_front_step
    {B mapCap frontSpare numBlocks startIdx len : Nat}
    (hwf : DequeLayoutWf B mapCap frontSpare numBlocks startIdx len) (hpos : 0 < startIdx) :
    DequeLayoutWf B mapCap frontSpare numBlocks (startIdx - 1) (len + 1) := by
  rcases hwf with ⟨hB, hcap, hbound, hz, hlt⟩
  have hnb : 0 < numBlocks := by
    by_cases h0 : numBlocks = 0
    · have := hz h0; omega
    · omega
  exact ⟨hB, hcap, by omega, fun h0 => by omega, fun _ => by have := hlt hnb; omega⟩

theorem deque_prepend_block_wf
    {B mapCap frontSpare numBlocks len : Nat}
    (hwf : DequeLayoutWf B mapCap frontSpare numBlocks 0 len) (hspare : 0 < frontSpare) :
    DequeLayoutWf B mapCap (frontSpare - 1) (numBlocks + 1) B len := by
  rcases hwf with ⟨hB, hcap, hbound, _, _⟩
  have hmul : B * (numBlocks + 1) = B * numBlocks + B := Nat.mul_succ B numBlocks
  exact ⟨hB, by omega, by omega, fun h0 => by omega, fun _ => by omega⟩

theorem deque_push_front_grow_wf
    {B mapCap frontSpare numBlocks len : Nat}
    (hwf : DequeLayoutWf B mapCap frontSpare numBlocks 0 len) (hspare : 0 < frontSpare) :
    DequeLayoutWf B mapCap (frontSpare - 1) (numBlocks + 1) (B - 1) (len + 1) :=
  deque_push_front_step (deque_prepend_block_wf hwf hspare) hwf.1

theorem deque_pop_back_step
    {B mapCap frontSpare numBlocks startIdx len : Nat}
    (hwf : DequeLayoutWf B mapCap frontSpare numBlocks startIdx len) (hlen : 0 < len) :
    DequeLayoutWf B mapCap frontSpare numBlocks startIdx (len - 1) := by
  rcases hwf with ⟨hB, hcap, hbound, hz, hlt⟩
  exact ⟨hB, hcap, by omega, hz, hlt⟩

theorem deque_pop_back_drop_wf
    {B mapCap frontSpare numBlocks startIdx len : Nat}
    (hwf : DequeLayoutWf B mapCap frontSpare numBlocks startIdx len)
    (hnb : 0 < numBlocks) (htrail : startIdx + len ≤ B * (numBlocks - 1)) :
    DequeLayoutWf B mapCap frontSpare (numBlocks - 1) startIdx len := by
  rcases hwf with ⟨hB, hcap, _, _, hlt⟩
  refine ⟨hB, by omega, htrail, fun h0 => ?_, fun _ => hlt hnb⟩
  rw [h0, Nat.mul_zero] at htrail; omega

theorem deque_pop_back_step_drop
    {B mapCap frontSpare numBlocks startIdx len : Nat}
    (hwf : DequeLayoutWf B mapCap frontSpare numBlocks startIdx len)
    (hlen : 0 < len) (htrail : startIdx + (len - 1) ≤ B * (numBlocks - 1)) :
    DequeLayoutWf B mapCap frontSpare (numBlocks - 1) startIdx (len - 1) :=
  deque_pop_back_drop_wf (deque_pop_back_step hwf hlen) (hwf.numBlocks_pos_of_len_pos hlen) htrail

/-- Rotating an empty leading block (`B ≤ startIdx`) from the front of `__map_` to the back
    preserves `DequeLayoutWf` (at any remapped `(mapCap', frontSpare')` with room for `numBlocks`)
    and guarantees at least one back spare slot (`(startIdx - B) + len < B * numBlocks`). -/
theorem deque_rotate_front_block_wf
    {B mapCap mapCap' frontSpare frontSpare' numBlocks startIdx len : Nat}
    (hwf : DequeLayoutWf B mapCap frontSpare numBlocks startIdx len)
    (hge : B ≤ startIdx) (hcap : frontSpare' + numBlocks ≤ mapCap') :
    0 < numBlocks ∧
    DequeLayoutWf B mapCap' frontSpare' numBlocks (startIdx - B) len ∧
    (startIdx - B) + len < B * numBlocks := by
  have hlt2 := hwf.startIdx_lt_two_mul
  rcases hwf with ⟨hB, _, hbound, hz, _⟩
  have hnb : 0 < numBlocks := by
    by_cases h0 : numBlocks = 0
    · have := hz h0; omega
    · omega
  exact ⟨hnb, ⟨hB, hcap, by omega, fun h0 => by omega, fun _ => by omega⟩, by omega⟩

/-- Shift-distance bounds for `std::__split_buffer<T*>` recentering (`shift = (spare + 1) / 2`). -/
theorem splitBuf_shift_bounds {spare : Nat} (hpos : 0 < spare) :
    1 ≤ (spare + 1) / 2 ∧ (spare + 1) / 2 ≤ spare := by
  omega

/-- Shift-left capacity bounds for `std::__split_buffer<T*>::emplace_back` when the map buffer
    has `0 < frontSpare` and `frontSpare + numBlocks ≤ mapCap`. -/
theorem splitBuf_shift_left_bounds {mapCap frontSpare numBlocks : Nat}
    (hpos : 0 < frontSpare) (hle : frontSpare + numBlocks ≤ mapCap) :
    let shift := (frontSpare + 1) / 2
    1 ≤ shift ∧ shift ≤ frontSpare ∧ (frontSpare - shift) + numBlocks < mapCap := by
  omega

/-- Shift-right capacity bounds for `std::__split_buffer<T*>::emplace_front` when the map buffer
    has `frontSpare + numBlocks < mapCap`. -/
theorem splitBuf_shift_right_bounds {mapCap frontSpare numBlocks : Nat}
    (hlt : frontSpare + numBlocks < mapCap) :
    let backSpare := mapCap - frontSpare - numBlocks
    let shift := (backSpare + 1) / 2
    1 ≤ shift ∧ shift ≤ backSpare ∧ 0 < frontSpare + shift ∧
      frontSpare + shift + numBlocks ≤ mapCap := by
  omega

/-- Growth-capacity bounds for `newCap = if mapCap = 0 then 1 else 2 * mapCap` used by
    `std::__split_buffer<T*>::emplace_{back,front}` and `std::deque<T>::__add_back_capacity`:
    strictly exceeds `mapCap` and leaves room for `emplace_back` (`newCap / 4 + mapCap < newCap`)
    and `emplace_front` (`0 < (newCap + 3) / 4` and `(newCap + 3) / 4 + mapCap ≤ newCap`). -/
theorem splitBuf_grow_cap_bounds (mapCap : Nat) :
    let newCap := if mapCap = 0 then 1 else 2 * mapCap
    0 < newCap ∧
    mapCap < newCap ∧
    newCap / 4 + mapCap < newCap ∧
    0 < (newCap + 3) / 4 ∧
    (newCap + 3) / 4 + mapCap ≤ newCap := by
  split <;> omega

/-! ## 3. Per-Block Slice & Chunking Algebra -/

/-- Number of leading uninitialized slots in block `k` (`0 .. B`). -/
@[expose] def dequeBlockLead (B startIdx k : Nat) : Nat := min B (startIdx - k * B)

/-- Logical start index in the deque element list for block `k`. -/
@[expose] def dequeBlockOff (B startIdx k : Nat) : Nat := k * B - startIdx

/-- Number of live elements stored in block `k` for a deque of length `len`. -/
@[expose] def dequeBlockTake (B startIdx k len : Nat) : Nat :=
  min (B - dequeBlockLead B startIdx k) (len - dequeBlockOff B startIdx k)

/-- Active element slice stored in block `k`. -/
@[expose] def dequeBlockSlice {α : Type _} (B startIdx k : Nat) (xs : List α) : List α :=
  (xs.drop (dequeBlockOff B startIdx k)).take (B - dequeBlockLead B startIdx k)

/-- Recursive partition of `xs` into `nBlocks` per-block `(leadUninit, slice)` pairs,
    matching the recursive block-ownership layout of `std::__1::deque<T>`. -/
def dequeBlockChunks {α : Type _} (B : Nat) :
    (startIdx nBlocks : Nat) → List α → List (Nat × List α)
  | _, 0, _ => []
  | startIdx, n + 1, xs =>
    if B ≤ startIdx then
      (B, []) :: dequeBlockChunks B (startIdx - B) n xs
    else
      (startIdx, xs.take (B - startIdx)) :: dequeBlockChunks B 0 n (xs.drop (B - startIdx))

@[simp] theorem dequeBlockChunks_zero {α : Type _} (B startIdx : Nat) (xs : List α) :
    dequeBlockChunks B startIdx 0 xs = [] := by
  conv => lhs; unfold dequeBlockChunks

@[simp] theorem dequeBlockChunks_succ {α : Type _} (B startIdx n : Nat) (xs : List α) :
    dequeBlockChunks B startIdx (n + 1) xs =
      if B ≤ startIdx then
        (B, []) :: dequeBlockChunks B (startIdx - B) n xs
      else
        (startIdx, xs.take (B - startIdx)) :: dequeBlockChunks B 0 n (xs.drop (B - startIdx)) := by
  conv => lhs; unfold dequeBlockChunks

@[simp] theorem dequeBlockChunks_length {α : Type _} (B : Nat) :
    ∀ (startIdx nBlocks : Nat) (xs : List α),
      (dequeBlockChunks B startIdx nBlocks xs).length = nBlocks
  | _, 0, _ => by simp
  | startIdx, n + 1, xs => by
    simp only [dequeBlockChunks_succ]
    split <;> simp [dequeBlockChunks_length]

theorem dequeBlockSlice_length {α : Type _} (B startIdx k : Nat) (xs : List α) :
    (dequeBlockSlice B startIdx k xs).length = dequeBlockTake B startIdx k xs.length := by
  simp [dequeBlockSlice, dequeBlockTake]

theorem dequeBlockLead_add_take_le (B startIdx k len : Nat) :
    dequeBlockLead B startIdx k + dequeBlockTake B startIdx k len ≤ B := by
  have h1 : dequeBlockLead B startIdx k ≤ B := Nat.min_le_left _ _
  have h2 : dequeBlockTake B startIdx k len ≤ B - dequeBlockLead B startIdx k := Nat.min_le_left _ _
  omega

theorem dequeBlockLead_add_slice_length_le {α : Type _} (B startIdx k : Nat) (xs : List α) :
    dequeBlockLead B startIdx k + (dequeBlockSlice B startIdx k xs).length ≤ B := by
  rw [dequeBlockSlice_length]; exact dequeBlockLead_add_take_le B startIdx k xs.length

theorem dequeBlockChunks_getElem? {α : Type _} (B : Nat) :
    ∀ (startIdx nBlocks : Nat) (xs : List α) {k : Nat},
      k < nBlocks →
      (dequeBlockChunks B startIdx nBlocks xs)[k]? =
        some (dequeBlockLead B startIdx k, dequeBlockSlice B startIdx k xs)
  | _, 0, _, _, hk => by omega
  | startIdx, n + 1, xs, 0, _ => by
    simp only [dequeBlockChunks_succ]
    split
    · rename_i hge
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · unfold dequeBlockLead; simp [Nat.min_eq_left hge]
      · simp [dequeBlockSlice, dequeBlockLead, Nat.min_eq_left hge]
    · rename_i hlt
      have hle : startIdx ≤ B := by omega
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · unfold dequeBlockLead; simp [Nat.min_eq_right hle]
      · simp [dequeBlockSlice, dequeBlockOff, dequeBlockLead, Nat.min_eq_right hle]
  | startIdx, n + 1, xs, k + 1, hk => by
    have hmul : (k + 1) * B = k * B + B := Nat.succ_mul k B
    simp only [dequeBlockChunks_succ]
    split
    · rename_i hge
      simp only [List.getElem?_cons_succ]
      rw [dequeBlockChunks_getElem? B (startIdx - B) n xs (by omega)]
      have hsub : startIdx - B - k * B = startIdx - (k + 1) * B := by rw [hmul]; omega
      have hoff : k * B - (startIdx - B) = (k + 1) * B - startIdx := by rw [hmul]; omega
      simp [dequeBlockLead, dequeBlockSlice, dequeBlockOff, hsub, hoff]
    · rename_i hlt
      simp only [List.getElem?_cons_succ]
      rw [dequeBlockChunks_getElem? B 0 n (xs.drop (B - startIdx)) (by omega)]
      have hle : startIdx ≤ (k + 1) * B := by rw [hmul]; omega
      have hoff : B - startIdx + k * B = (k + 1) * B - startIdx := by rw [hmul]; omega
      simp [dequeBlockLead, dequeBlockSlice, dequeBlockOff, Nat.sub_eq_zero_of_le hle,
        List.drop_drop, hoff]

theorem dequeBlockChunks_flatMap {α : Type _} (B : Nat) :
    ∀ (startIdx nBlocks : Nat) (xs : List α),
      startIdx + xs.length ≤ B * nBlocks →
      (dequeBlockChunks B startIdx nBlocks xs).flatMap Prod.snd = xs
  | startIdx, 0, xs, hbound => by
    simp only [Nat.mul_zero] at hbound
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; simp
  | startIdx, n + 1, xs, hbound => by
    have hmul : B * (n + 1) = B * n + B := Nat.mul_succ B n
    simp only [dequeBlockChunks_succ]
    split
    · rename_i hge
      simp only [List.flatMap_cons, List.nil_append]
      exact dequeBlockChunks_flatMap B (startIdx - B) n xs (by omega)
    · rename_i hlt
      simp only [List.flatMap_cons]
      have hdrop : 0 + (xs.drop (B - startIdx)).length ≤ B * n := by
        simp only [List.length_drop]; omega
      rw [dequeBlockChunks_flatMap B 0 n (xs.drop (B - startIdx)) hdrop, List.take_append_drop]

/-! ### Element Lookup & In-Place Update Lemmas -/

private theorem getElem?_take_of_ge {α : Type _} {xs : List α} {n j : Nat} (h : n ≤ j) :
    (xs.take n)[j]? = none :=
  List.getElem?_eq_none (by simp only [List.length_take]; omega)

private theorem div_mul_add_mod_eq (n B : Nat) : n / B * B + n % B = n := by
  rw [Nat.mul_comm]; exact Nat.div_add_mod n B

private theorem mul_add_le_of_lt {a b B : Nat} (h : a < b) : a * B + B ≤ b * B := by
  have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt h)
  rwa [Nat.succ_mul] at this

theorem dequeBlockLead_at_idx {B startIdx i : Nat} (hB : 0 < B) :
    dequeBlockLead B startIdx (dequeBlockIdx B startIdx i) =
      startIdx - dequeBlockIdx B startIdx i * B := by
  have hdm := dequeBlockIdx_mul_add_slot B startIdx i
  have hlt := dequeSlotIdx_lt (startIdx := startIdx) (i := i) hB
  unfold dequeBlockLead
  exact Nat.min_eq_right (by omega)

theorem dequeBlockLead_le_slot {B startIdx i : Nat} (hB : 0 < B) :
    dequeBlockLead B startIdx (dequeBlockIdx B startIdx i) ≤ dequeSlotIdx B startIdx i := by
  have hdm := dequeBlockIdx_mul_add_slot B startIdx i
  rw [dequeBlockLead_at_idx hB]; omega

theorem dequeBlockOff_add_local_eq {B startIdx i : Nat} (hB : 0 < B) :
    dequeBlockOff B startIdx (dequeBlockIdx B startIdx i) +
      (dequeSlotIdx B startIdx i - dequeBlockLead B startIdx (dequeBlockIdx B startIdx i)) = i := by
  have hdm := dequeBlockIdx_mul_add_slot B startIdx i
  rw [dequeBlockLead_at_idx hB]; unfold dequeBlockOff; omega

theorem dequeBlockSlice_getElem?_at_idx {α : Type _} {B startIdx i : Nat}
    (hB : 0 < B) (xs : List α) :
    (dequeBlockSlice B startIdx (dequeBlockIdx B startIdx i) xs)[
      dequeSlotIdx B startIdx i - dequeBlockLead B startIdx (dequeBlockIdx B startIdx i)]? =
      xs[i]? := by
  have hlt_slot := dequeSlotIdx_lt (startIdx := startIdx) (i := i) hB
  have hlead_le := dequeBlockLead_le_slot (startIdx := startIdx) (i := i) hB
  have hlocal_lt : dequeSlotIdx B startIdx i - dequeBlockLead B startIdx (dequeBlockIdx B startIdx i) <
      B - dequeBlockLead B startIdx (dequeBlockIdx B startIdx i) := by omega
  unfold dequeBlockSlice
  rw [List.getElem?_take_of_lt hlocal_lt, List.getElem?_drop, dequeBlockOff_add_local_eq hB]

theorem dequeBlockSlice_set_ne {α : Type _} {B startIdx i k : Nat}
    (hB : 0 < B) (hne : k ≠ dequeBlockIdx B startIdx i) (xs : List α) (v : α) :
    dequeBlockSlice B startIdx k (xs.set i v) = dequeBlockSlice B startIdx k xs := by
  have hdm := dequeBlockIdx_mul_add_slot B startIdx i
  have hlt := dequeSlotIdx_lt (startIdx := startIdx) (i := i) hB
  unfold dequeBlockSlice dequeBlockOff dequeBlockLead
  apply List.ext_getElem?; intro j
  by_cases hj : j < B - min B (startIdx - k * B)
  · rw [List.getElem?_take_of_lt hj, List.getElem?_take_of_lt hj,
        List.getElem?_drop, List.getElem?_drop, List.getElem?_set]
    have hidx_ne : i ≠ k * B - startIdx + j := by
      by_cases hlt_k : k < dequeBlockIdx B startIdx i
      · have := mul_add_le_of_lt (B := B) hlt_k
        have := Nat.min_le_right B (startIdx - k * B); omega
      · have := mul_add_le_of_lt (B := B) (show dequeBlockIdx B startIdx i < k by omega); omega
    simp [hidx_ne]
  · rw [getElem?_take_of_ge (Nat.not_lt.mp hj), getElem?_take_of_ge (Nat.not_lt.mp hj)]

theorem dequeBlockSlice_set_eq {α : Type _} {B startIdx i : Nat}
    (hB : 0 < B) (xs : List α) (v : α) :
    dequeBlockSlice B startIdx (dequeBlockIdx B startIdx i) (xs.set i v) =
      (dequeBlockSlice B startIdx (dequeBlockIdx B startIdx i) xs).set
        (dequeSlotIdx B startIdx i - dequeBlockLead B startIdx (dequeBlockIdx B startIdx i)) v := by
  have hlt_slot := dequeSlotIdx_lt (startIdx := startIdx) (i := i) hB
  have hlead_le := dequeBlockLead_le_slot (startIdx := startIdx) (i := i) hB
  have hoff := dequeBlockOff_add_local_eq (B := B) (startIdx := startIdx) (i := i) hB
  unfold dequeBlockSlice
  apply List.ext_getElem?; intro j
  by_cases hj : j < B - dequeBlockLead B startIdx (dequeBlockIdx B startIdx i)
  · rw [List.getElem?_take_of_lt hj, List.getElem?_drop, List.getElem?_set,
        List.getElem?_set, List.getElem?_take_of_lt hj, List.getElem?_drop]
    by_cases heq : j = dequeSlotIdx B startIdx i - dequeBlockLead B startIdx (dequeBlockIdx B startIdx i)
    · subst heq; rw [hoff]
      have hlen_iff : (dequeSlotIdx B startIdx i - dequeBlockLead B startIdx (dequeBlockIdx B startIdx i) <
          ((xs.drop (dequeBlockOff B startIdx (dequeBlockIdx B startIdx i))).take
            (B - dequeBlockLead B startIdx (dequeBlockIdx B startIdx i))).length) ↔ i < xs.length := by
        simp only [List.length_take, List.length_drop, Nat.lt_min]; omega
      simp only [↓reduceIte, hlen_iff]
    · have hne1 : i ≠ dequeBlockOff B startIdx (dequeBlockIdx B startIdx i) + j := by omega
      have hne2 : dequeSlotIdx B startIdx i - dequeBlockLead B startIdx (dequeBlockIdx B startIdx i) ≠ j :=
        Ne.symm heq
      simp [hne1, hne2]
  · have hge := Nat.not_lt.mp hj
    rw [getElem?_take_of_ge hge,
        List.getElem?_eq_none (by simp only [List.length_set, List.length_take]; omega)]

/-! ### Back-Slot (`push_back` / `pop_back`) & Front-Slot (`pop_front` / `push_front`) Chunk Lemmas -/

theorem dequeBlockLead_add_slice_eq_slot_back {α : Type _} {B startIdx : Nat}
    (hB : 0 < B) (xs : List α) :
    dequeBlockLead B startIdx (dequeBlockIdx B startIdx xs.length) +
      (dequeBlockSlice B startIdx (dequeBlockIdx B startIdx xs.length) xs).length =
      dequeSlotIdx B startIdx xs.length := by
  have hdm := dequeBlockIdx_mul_add_slot B startIdx xs.length
  have hlt := dequeSlotIdx_lt (startIdx := startIdx) (i := xs.length) hB
  rw [dequeBlockSlice_length]; unfold dequeBlockTake dequeBlockOff
  rw [dequeBlockLead_at_idx hB]
  rw [Nat.min_eq_right (by omega)]; omega

theorem dequeBlockSlice_append_singleton_ne {α : Type _} {B startIdx k : Nat}
    (hB : 0 < B) (xs : List α) (x : α)
    (hne : k ≠ dequeBlockIdx B startIdx xs.length) :
    dequeBlockSlice B startIdx k (xs ++ [x]) = dequeBlockSlice B startIdx k xs := by
  have hdm := dequeBlockIdx_mul_add_slot B startIdx xs.length
  have hlt := dequeSlotIdx_lt (startIdx := startIdx) (i := xs.length) hB
  unfold dequeBlockSlice dequeBlockOff dequeBlockLead
  apply List.ext_getElem?; intro j
  by_cases hj : j < B - min B (startIdx - k * B)
  · rw [List.getElem?_take_of_lt hj, List.getElem?_take_of_lt hj,
        List.getElem?_drop, List.getElem?_drop]
    by_cases hlt_k : k < dequeBlockIdx B startIdx xs.length
    · have := mul_add_le_of_lt (B := B) hlt_k
      have := Nat.min_le_right B (startIdx - k * B)
      exact List.getElem?_append_left (by omega)
    · have := mul_add_le_of_lt (B := B) (show dequeBlockIdx B startIdx xs.length < k by omega)
      rw [List.getElem?_eq_none (by simp only [List.length_append, List.length_singleton]; omega),
          List.getElem?_eq_none (by omega)]
  · rw [getElem?_take_of_ge (Nat.not_lt.mp hj), getElem?_take_of_ge (Nat.not_lt.mp hj)]

theorem dequeBlockSlice_append_singleton_eq {α : Type _} {B startIdx : Nat}
    (hB : 0 < B) (xs : List α) (x : α) :
    dequeBlockSlice B startIdx (dequeBlockIdx B startIdx xs.length) (xs ++ [x]) =
      dequeBlockSlice B startIdx (dequeBlockIdx B startIdx xs.length) xs ++ [x] := by
  have hdm := dequeBlockIdx_mul_add_slot B startIdx xs.length
  have hlt := dequeSlotIdx_lt (startIdx := startIdx) (i := xs.length) hB
  have hlead := dequeBlockLead_at_idx (startIdx := startIdx) (i := xs.length) hB
  have hoff_le : dequeBlockOff B startIdx (dequeBlockIdx B startIdx xs.length) ≤ xs.length := by
    unfold dequeBlockOff; omega
  have hcap_ge :
      (xs.drop (dequeBlockOff B startIdx (dequeBlockIdx B startIdx xs.length)) ++ [x]).length ≤
        B - dequeBlockLead B startIdx (dequeBlockIdx B startIdx xs.length) := by
    simp only [List.length_append, List.length_drop, List.length_singleton]
    rw [hlead]; unfold dequeBlockOff; omega
  unfold dequeBlockSlice
  rw [List.drop_append_of_le_length hoff_le, List.take_of_length_le hcap_ge,
      List.take_of_length_le (by simp only [List.length_append, List.length_singleton] at hcap_ge; omega)]

theorem dequeBlockChunks_append_empty {α : Type _} {B : Nat} (hB : 0 < B) :
    ∀ (startIdx nBlocks : Nat) (xs : List α),
      startIdx + xs.length ≤ B * nBlocks →
      dequeBlockChunks B startIdx (nBlocks + 1) xs =
        dequeBlockChunks B startIdx nBlocks xs ++ [(0, [])]
  | startIdx, 0, xs, hbound => by
    simp only [Nat.mul_zero] at hbound
    have h0 : startIdx = 0 := by omega
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h0; subst hnil
    simp [dequeBlockChunks_succ, show ¬(B ≤ 0) by omega]
  | startIdx, n + 1, xs, hbound => by
    have hmul : B * (n + 1) = B * n + B := Nat.mul_succ B n
    conv => lhs; rw [dequeBlockChunks_succ]
    conv => rhs; rw [dequeBlockChunks_succ]
    split
    · rename_i hge
      rw [dequeBlockChunks_append_empty hB (startIdx - B) n xs (by omega), List.cons_append]
    · rename_i hlt
      have hdrop : 0 + (xs.drop (B - startIdx)).length ≤ B * n := by
        simp only [List.length_drop]; omega
      rw [dequeBlockChunks_append_empty hB 0 n (xs.drop (B - startIdx)) hdrop, List.cons_append]

theorem dequeBlockLead_pop_front_ne {B startIdx k : Nat} (hB : 0 < B)
    (hne : k ≠ startIdx / B) :
    dequeBlockLead B (startIdx + 1) k = dequeBlockLead B startIdx k := by
  have hdm := div_mul_add_mod_eq startIdx B
  have hlt := Nat.mod_lt startIdx hB
  unfold dequeBlockLead
  by_cases hlt_k : k < startIdx / B
  · have := mul_add_le_of_lt (B := B) hlt_k
    rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
  · have := mul_add_le_of_lt (B := B) (show startIdx / B < k by omega)
    rw [Nat.sub_eq_zero_of_le (by omega), Nat.sub_eq_zero_of_le (by omega)]

theorem dequeBlockLead_pop_front_eq {B startIdx : Nat} (hB : 0 < B) :
    dequeBlockLead B (startIdx + 1) (startIdx / B) =
      dequeBlockLead B startIdx (startIdx / B) + 1 := by
  have hdm := div_mul_add_mod_eq startIdx B
  have hlt := Nat.mod_lt startIdx hB
  unfold dequeBlockLead
  rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]; omega

theorem dequeBlockSlice_pop_front_ne {α : Type _} {B startIdx k : Nat} (hB : 0 < B)
    (hne : k ≠ startIdx / B) (x : α) (xs : List α) :
    dequeBlockSlice B (startIdx + 1) k xs = dequeBlockSlice B startIdx k (x :: xs) := by
  have hdm := div_mul_add_mod_eq startIdx B
  have hlt := Nat.mod_lt startIdx hB
  unfold dequeBlockSlice
  rw [dequeBlockLead_pop_front_ne hB hne]
  by_cases hlt_k : k < startIdx / B
  · have := mul_add_le_of_lt (B := B) hlt_k
    have hlead : dequeBlockLead B startIdx k = B := Nat.min_eq_left (by omega)
    simp [hlead]
  · have := mul_add_le_of_lt (B := B) (show startIdx / B < k by omega)
    have hoff : dequeBlockOff B startIdx k = dequeBlockOff B (startIdx + 1) k + 1 := by
      unfold dequeBlockOff; omega
    rw [hoff, List.drop_succ_cons]

theorem dequeBlockSlice_pop_front_eq {α : Type _} {B startIdx : Nat} (hB : 0 < B)
    (x : α) (xs : List α) :
    dequeBlockSlice B startIdx (startIdx / B) (x :: xs) =
      x :: dequeBlockSlice B (startIdx + 1) (startIdx / B) xs := by
  have hdm := div_mul_add_mod_eq startIdx B
  have hlt := Nat.mod_lt startIdx hB
  have hoff1 : dequeBlockOff B startIdx (startIdx / B) = 0 := by unfold dequeBlockOff; omega
  have hoff2 : dequeBlockOff B (startIdx + 1) (startIdx / B) = 0 := by unfold dequeBlockOff; omega
  have hlead_lt : dequeBlockLead B startIdx (startIdx / B) < B := by
    unfold dequeBlockLead; rw [Nat.min_eq_right (by omega)]; omega
  have hcap : B - dequeBlockLead B startIdx (startIdx / B) =
      (B - dequeBlockLead B (startIdx + 1) (startIdx / B)) + 1 := by
    rw [dequeBlockLead_pop_front_eq hB]; omega
  unfold dequeBlockSlice
  rw [hoff1, hoff2, List.drop_zero, List.drop_zero, hcap, List.take_succ_cons]

theorem dequeBlockChunks_drop_front_block {α : Type _} {B startIdx n : Nat}
    (hge : B ≤ startIdx) (xs : List α) :
    dequeBlockChunks B startIdx (n + 1) xs =
      (B, []) :: dequeBlockChunks B (startIdx - B) n xs := by
  simp [dequeBlockChunks_succ, hge]

theorem dequeBlockChunks_prepend_front_block {α : Type _} {B n : Nat}
    (hB : 0 < B) (x : α) (xs : List α) :
    dequeBlockChunks B (B - 1) (n + 1) (x :: xs) =
      (B - 1, [x]) :: dequeBlockChunks B 0 n xs := by
  have hlt : ¬(B ≤ B - 1) := by omega
  have hsub : B - (B - 1) = 1 := by omega
  simp [dequeBlockChunks_succ, hlt, hsub]

end VerifiedLibraries.Libcxx.Pure
