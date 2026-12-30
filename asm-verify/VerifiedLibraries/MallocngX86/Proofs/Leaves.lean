/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.MallocngX86.Proofs.Spec
public import VerifiedLibraries.MallocngX86.Proofs.HeapInv
import ProofLib.X86.Lowering.Placement
import ProofLib.X86.SymExec.StepShapes
import ProofLib.X86.Sep.Tactics

/-!
# Verified x86-64 `mallocng` Leaf Proofs (`VerifiedLibraries.MallocngX86.Proofs.Leaves`)

Proves the initial x86-64 `mallocng` leaf theorems on `ProofLib.X86`:
1. **Inlined `meta.h` pure + spatial leaves** (`size_to_class`, `get_slot_index`, `get_meta`,
   `get_stride`, `get_nominal_size`, `queue`, `dequeue`) tied directly to `MallocngX86Atoms`
   `.rodata` tables and `HeapInv` (`MetaSlot`, `GroupAt`, `SlotAt`, `MetaAreaAt`);
2. **Compiled machine-code `FnSpecAt` proofs** against `MallocngX86Atoms`:
   - 5-byte `jmp rel32` trampoline lifters for `free`, `realloc`, `malloc`, and `__libc_malloc`;
   - weak `allzerop` (`__malloc_allzerop` in `calloc.lo`);
   - `__libc_free(NULL)` and `free(NULL)` fast paths;
   - `malloc_usable_size(NULL)` fast path;
   - `posix_memalign` invalid-alignment (`align ≤ 7 → EINVAL`) fast path.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MallocngX86

open AtomSep (Dfrac VaGranularity)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.Mallocng
open scoped X86.SepNotation

/-! ## 1. Inlined `meta.h` Pure & Spatial Leaves (`size_to_class`, `get_slot_index`, `get_meta`, `get_stride`, `get_nominal_size`) -/

/-- `size_to_class`: for every slotted request `n < MMAP_THRESHOLD`, `Pure.sizeToClass n < 48`
    and `n + 4 ≤ sizeClassStride (sizeToClass n)`. -/
theorem size_to_class_x86_bounds {n : Nat} (hn : n < Pure.MMAP_THRESHOLD) :
    Pure.sizeToClass n < 48 ∧ n + 4 ≤ Pure.sizeClassStride (Pure.sizeToClass n) :=
  ⟨Pure.sizeToClass_lt_48 hn, Pure.sizeToClass_stride_ge hn⟩

/-- `size_to_class` `.rodata` table lookup: reading the 16-bit unit count at `2 * sc` from
    `malloc_size_classesAtom.bytes` and scaling by `16` recovers `Pure.sizeClassStride sc`. -/
theorem size_to_class_rodata_stride {sc : Nat} (hsc : sc < 48) :
    (AsmCore.word16OfBytesLE malloc_size_classesAtom.bytes (2 * sc)).toNat * Pure.UNIT =
      Pure.sizeClassStride sc := by
  rw [malloc_size_classesAtom_bytes_eq]
  have hw := Pure.word16_sizeClassBytes hsc
  change (Arm64.word16OfBytesLE Pure.sizeClassBytes (2 * sc)).toNat * Pure.UNIT =
    Pure.sizeClassStride sc
  rw [hw, BitVec.toNat_ofNat]
  have hle := Pure.sizeClassUnits_le hsc
  rw [Nat.mod_eq_of_lt (by omega)]
  rfl

/-- `debruijn32` `.rodata` lookup (`malloc.lo` and `realloc.lo`): recovers bit index `k < 32`
    from `((1 <<< k) * 0x076be629) >>> 27`. -/
theorem debruijn32_rodata_ctz {k : Nat} (hk : k < 32) :
    debruijn32_3108Atom.bytes.getD (((((1#32 : BitVec 32) <<< k) * 0x076be629#32) >>> 27).toNat) 0xff#8 =
      BitVec.ofNat 8 k ∧
    debruijn32_3475Atom.bytes.getD (((((1#32 : BitVec 32) <<< k) * 0x076be629#32) >>> 27).toNat) 0xff#8 =
      BitVec.ofNat 8 k := by
  rw [debruijn32_3108Atom_bytes_eq, debruijn32_3475Atom_bytes_eq]
  exact ⟨Pure.debruijn32_ctz hk, Pure.debruijn32_ctz hk⟩

/-- `get_slot_index`: masking byte `p[-3]` (`Pure.ibHdrByte idx remSlack`) with `0x1f` recovers
    slot index `idx` for any `idx < 32`. -/
theorem get_slot_index_of_ibHdr {idx remSlack : Nat} (hidx : idx < 32) :
    (Pure.ibHdrByte idx remSlack &&& 0x1f#8).toNat = idx :=
  Pure.ibHdrByte_idx hidx

private theorem bv64_add_sub_cancel (a b : BitVec 64) : a + b - b = a := by
  bv_omega

/-- `get_meta` group-base recovery: subtracting `16 * totalOff + 16` from user pointer
    `p = g.slotAddr idx + 16 * offUnits` recovers `g.groupAddr` whenever `g.stride % 16 = 0`. -/
theorem get_meta_groupAddr_recover {g : Pure.GroupDesc} {idx offUnits : Nat}
    (hstr : g.stride % 16 = 0) :
    let p := g.slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits)
    let totalOffUnits := idx * (g.stride / 16) + offUnits
    p - BitVec.ofNat 64 (16 * totalOffUnits) - 16#64 = g.groupAddr := by
  intro p totalOffUnits
  have hmul : 16 * (g.stride / 16) = g.stride := by omega
  have h1 : 16 * totalOffUnits = idx * g.stride + Pure.UNIT * offUnits := by
    dsimp only [totalOffUnits, Pure.UNIT]
    rw [Nat.mul_add, Nat.mul_left_comm, hmul]
  dsimp only [p, Pure.GroupDesc.slotAddr, Pure.UNIT] at h1 ⊢
  rw [h1, BitVec.add_assoc, ← BitVec.ofNat_add]
  have h2 : 16 + idx * g.stride + 16 * offUnits =
      (idx * g.stride + 16 * offUnits) + 16 := by omega
  rw [h2, BitVec.ofNat_add, ← BitVec.add_assoc]
  have hswap : g.groupAddr + BitVec.ofNat 64 (idx * g.stride + 16 * offUnits) + 16#64 =
      g.groupAddr + 16#64 + BitVec.ofNat 64 (idx * g.stride + 16 * offUnits) := by
    rw [BitVec.add_assoc, BitVec.add_comm _ 16#64, ← BitVec.add_assoc]
  rw [hswap, bv64_add_sub_cancel, bv64_add_sub_cancel]

private theorem pageMask64_getLsbD (i : Fin 64) :
    (0xfffffffffffff000#64).getLsbD i.val = decide (12 ≤ i.val) := by
  revert i; decide +kernel

/-- `get_meta` `meta_area` page-base recovery: masking any in-page `metaAddr = base + off`
    (`off < 4096`, `base % 4096 = 0`) with `-4096` (`0xfffffffffffff000#64`) recovers `base`. -/
theorem get_meta_page_mask {base : BitVec 64} {off : Nat}
    (halign : base.toNat % 4096 = 0) (hoff : off < 4096) (hnoWrap : base.toNat + off < 2 ^ 64) :
    (base + BitVec.ofNat 64 off) &&& 0xfffffffffffff000#64 = base := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and]
  have hoff_lt64 : off < 2 ^ 64 := by omega
  have hsum : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_lt64, Nat.mod_eq_of_lt hnoWrap]
  rw [pageMask64_getLsbD ⟨i, hi⟩]
  by_cases hlt : i < 12
  · have hf : decide (12 ≤ i) = false := decide_eq_false (by omega)
    have hbase0 : base.getLsbD i = false := by
      rw [BitVec.getLsbD]
      have hdvd : 2 ^ 12 ∣ base.toNat := Nat.dvd_of_mod_eq_zero halign
      have hsucc : 2 ^ (i + 1) ∣ base.toNat :=
        Nat.dvd_trans (Nat.pow_dvd_pow 2 hlt) hdvd
      rcases hsucc with ⟨k, hk⟩
      have hdiv : base.toNat / 2 ^ i = 2 * k := by
        rw [hk, Nat.pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos i)]
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    rw [hf, Bool.and_false, hbase0]
  · have ht : decide (12 ≤ i) = true := decide_eq_true (by omega)
    rw [ht, Bool.and_true, BitVec.getLsbD, BitVec.getLsbD, hsum]
    have hdiv_eq : (base.toNat + off) / 2 ^ i = base.toNat / 2 ^ i := by
      have hpow_i : 2 ^ 12 ∣ 2 ^ i := Nat.pow_dvd_pow 2 (Nat.le_of_not_lt hlt)
      have hrem_mul : 2 ^ 12 ∣ base.toNat % 2 ^ i :=
        (Nat.dvd_mod_iff hpow_i).mpr (Nat.dvd_of_mod_eq_zero halign)
      have hrem_lt : base.toNat % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
      rcases hrem_mul with ⟨r, hr⟩
      rcases hpow_i with ⟨p, hp⟩
      have hrp : r < p := by
        rw [hr, hp] at hrem_lt
        exact Nat.lt_of_mul_lt_mul_left hrem_lt
      have hrem_div : base.toNat % 2 ^ i + off < 2 ^ i := by
        rw [hr, hp]
        have hstep : 2 ^ 12 * (r + 1) ≤ 2 ^ 12 * p := Nat.mul_le_mul_left (2 ^ 12) hrp
        rw [Nat.mul_add, Nat.mul_one] at hstep
        omega
      have hsplit : base.toNat = 2 ^ i * (base.toNat / 2 ^ i) + base.toNat % 2 ^ i :=
        (Nat.div_add_mod base.toNat (2 ^ i)).symm
      calc
        (base.toNat + off) / 2 ^ i
            = (2 ^ i * (base.toNat / 2 ^ i) + (base.toNat % 2 ^ i + off)) / 2 ^ i := by
                rw [← Nat.add_assoc, ← hsplit]
        _ = base.toNat / 2 ^ i + (base.toNat % 2 ^ i + off) / 2 ^ i :=
              Nat.mul_add_div (Nat.two_pow_pos i) _ _
        _ = base.toNat / 2 ^ i + 0 := by rw [Nat.div_eq_of_lt hrem_div]
        _ = base.toNat / 2 ^ i := Nat.add_zero _
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv_eq]

/-- `get_stride`: computing the slot stride from the packed `meta + 0x20` flags matches
    `g.stride = Pure.groupStride g.sc g.lastIdx g.mapPages` across both slotted and `mmap` regimes. -/
theorem get_stride_of_metaFlags (g : Pure.GroupDesc) :
    (if g.sc < 48 then
       if g.lastIdx == 0 && 0 < g.mapPages then g.mapPages * 4096 - 16
       else Pure.sizeClassStride g.sc
     else g.mapPages * 4096 - 16) = g.stride :=
  rfl

/-- `get_nominal_size`: for a live slot `p = g.slotAddr idx + 16 * offUnits` with
    `slack = g.stride - 16 * offUnits - req - 4` and `16 * offUnits + req + 4 ≤ g.stride`,
    extracting `reserved = (if slack < 5 then slack else 5)` from `p[-3] >>> 5` (and falling back
    to the 32-bit footer `slack` at `slotEnd[-4]` when `reserved = 5`) recovers `req` exactly:
    `slotEnd - slack - p = req`. -/
theorem get_nominal_size_exact {g : Pure.GroupDesc} {idx offUnits req : Nat}
    (hidx : idx < 32) (hfit : Pure.UNIT * offUnits + req + Pure.IB ≤ g.stride)
    (hreq64 : req < 2 ^ 64) :
    let p := g.slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits)
    let slack := g.stride - Pure.UNIT * offUnits - req - Pure.IB
    let remSlack := if slack < 5 then slack else 5
    (Pure.ibHdrByte idx remSlack >>> 5).toNat = remSlack ∧
    (g.slotEndAddr idx - BitVec.ofNat 64 slack - p).toNat = req := by
  intro p slack remSlack
  refine ⟨?_, ?_⟩
  · rw [Pure.ibHdrByte_shr5 hidx]
    unfold Pure.ibHdrTag5
    dsimp only [remSlack]
    by_cases h5 : slack < 5
    · by_cases h0 : slack = 0
      · simp [h0]
      · have hle4 : slack ≤ 4 := by omega
        simp [h5, h0, hle4]
    · simp [h5]
  · have hdist : (g.slotEndAddr idx - BitVec.ofNat 64 slack - p) = BitVec.ofNat 64 req := by
      dsimp only [p, Pure.GroupDesc.slotAddr, Pure.GroupDesc.slotEndAddr, Pure.UNIT, Pure.IB, slack]
      dsimp only [Pure.UNIT, Pure.IB] at hfit
      have harith : 12 + (idx + 1) * g.stride =
          (16 + idx * g.stride) + (16 * offUnits) +
          (g.stride - 16 * offUnits - req - 4) + req := by
        have hmul : (idx + 1) * g.stride = idx * g.stride + g.stride := Nat.succ_mul idx g.stride
        omega
      rw [harith]
      simp only [BitVec.ofNat_add]
      generalize g.groupAddr = ga
      generalize (16#64 + BitVec.ofNat 64 (idx * g.stride)) = s0
      generalize BitVec.ofNat 64 (16 * offUnits) = s1
      generalize BitVec.ofNat 64 (g.stride - 16 * offUnits - req - 4) = s2
      generalize BitVec.ofNat 64 req = s3
      have h1 : ga + (s0 + s1 + s2 + s3) = ((ga + s0 + s1) + s3) + s2 := by
        rw [← BitVec.add_assoc ga, ← BitVec.add_assoc ga, ← BitVec.add_assoc ga,
            BitVec.add_assoc (ga + s0 + s1) s2 s3, BitVec.add_comm s2 s3, ← BitVec.add_assoc]
      rw [h1, bv64_add_sub_cancel, BitVec.add_comm (ga + s0 + s1) s3, bv64_add_sub_cancel]
    rw [hdist, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hreq64]

/-! ## 2. Circular Doubly-Linked Ring Spatial Leaves (`queue`, `dequeue`) -/

/-- `queue` onto an empty ring (`*phead = 0#64`): rewriting `m.prev := m`, `m.next := m`,
    and `*phead := m` produces a singleton self-linked `MetaSlot` and updated head pointer. -/
theorem queue_empty_metaSlot (phead : BitVec 64) (m : Pure.GroupDesc) :
    (X86.ptsToU64 phead .full m.metaAddr ∗
      X86.ptsToU64 (m.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full m.metaAddr ∗
      X86.ptsToU64 (m.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full m.metaAddr ∗
      X86.ptsToU64 (m.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full m.groupAddr ∗
      X86.ptsToU32 (m.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full m.availMask ∗
      X86.ptsToU32 (m.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full m.freedMask ∗
      X86.ptsToU64 (m.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
        (Pure.packMetaFlags m.lastIdx m.freeable m.sc m.mapPages)) =
    (X86.ptsToU64 phead .full m.metaAddr ∗
      MetaSlot { m with prevMeta := m.metaAddr, nextMeta := m.metaAddr }) := by
  unfold MetaSlot
  sep_perm

/-- `queue` onto a non-empty ring (`head`, `tail`): linking `m` between `tail` and `head`
    re-packs all three `MetaSlot`s (`m`, `head`, `tail`) with exact circular pointers. -/
theorem queue_nonempty_metaSlot (m head tail : Pure.GroupDesc) :
    ((X86.ptsToU64 (m.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full tail.metaAddr ∗
      X86.ptsToU64 (m.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full head.metaAddr) ∗
     (X86.ptsToU64 (m.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full m.groupAddr ∗
      X86.ptsToU32 (m.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full m.availMask ∗
      X86.ptsToU32 (m.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full m.freedMask ∗
      X86.ptsToU64 (m.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
        (Pure.packMetaFlags m.lastIdx m.freeable m.sc m.mapPages))) ∗
    ((X86.ptsToU64 (head.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full m.metaAddr ∗
      X86.ptsToU64 (head.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full head.nextMeta) ∗
     (X86.ptsToU64 (head.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full head.groupAddr ∗
      X86.ptsToU32 (head.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full head.availMask ∗
      X86.ptsToU32 (head.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full head.freedMask ∗
      X86.ptsToU64 (head.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
        (Pure.packMetaFlags head.lastIdx head.freeable head.sc head.mapPages))) ∗
    ((X86.ptsToU64 (tail.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full tail.prevMeta ∗
      X86.ptsToU64 (tail.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full m.metaAddr) ∗
     (X86.ptsToU64 (tail.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full tail.groupAddr ∗
      X86.ptsToU32 (tail.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full tail.availMask ∗
      X86.ptsToU32 (tail.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full tail.freedMask ∗
      X86.ptsToU64 (tail.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
        (Pure.packMetaFlags tail.lastIdx tail.freeable tail.sc tail.mapPages))) =
    (MetaSlot { m with prevMeta := tail.metaAddr, nextMeta := head.metaAddr } ∗
     MetaSlot { head with prevMeta := m.metaAddr } ∗
     MetaSlot { tail with nextMeta := m.metaAddr }) := by
  rw [metaSlot_update_links m tail.metaAddr head.metaAddr,
      metaSlot_update_links head m.metaAddr head.nextMeta,
      metaSlot_update_links tail tail.prevMeta m.metaAddr]

/-- `dequeue` of a singleton ring (`m.next = m.metaAddr`): sets `*phead := 0#64` and clears
    `m.prev := 0#64`, `m.next := 0#64`. -/
theorem dequeue_singleton_metaSlot (phead : BitVec 64) (m : Pure.GroupDesc) :
    (X86.ptsToU64 phead .full 0#64 ∗
      ((X86.ptsToU64 (m.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full 0#64 ∗
        X86.ptsToU64 (m.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full 0#64) ∗
       (X86.ptsToU64 (m.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full m.groupAddr ∗
        X86.ptsToU32 (m.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full m.availMask ∗
        X86.ptsToU32 (m.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full m.freedMask ∗
        X86.ptsToU64 (m.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
          (Pure.packMetaFlags m.lastIdx m.freeable m.sc m.mapPages)))) =
    (X86.ptsToU64 phead .full 0#64 ∗
      MetaSlot { m with prevMeta := 0#64, nextMeta := 0#64 }) := by
  rw [metaSlot_update_links m 0#64 0#64]

/-- `dequeue` of `m` from a 2-node ring `(m, h)`: relinks `h` into a self-loop, updates
    `*phead := h.metaAddr`, and detaches `m` with `prev = next = 0#64`. -/
theorem dequeue_two_metaSlot (phead : BitVec 64) (m h : Pure.GroupDesc) :
    (X86.ptsToU64 phead .full h.metaAddr ∗
      ((X86.ptsToU64 (m.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full 0#64 ∗
        X86.ptsToU64 (m.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full 0#64) ∗
       (X86.ptsToU64 (m.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full m.groupAddr ∗
        X86.ptsToU32 (m.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full m.availMask ∗
        X86.ptsToU32 (m.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full m.freedMask ∗
        X86.ptsToU64 (m.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
          (Pure.packMetaFlags m.lastIdx m.freeable m.sc m.mapPages))) ∗
      ((X86.ptsToU64 (h.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full h.metaAddr ∗
        X86.ptsToU64 (h.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full h.metaAddr) ∗
       (X86.ptsToU64 (h.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full h.groupAddr ∗
        X86.ptsToU32 (h.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full h.availMask ∗
        X86.ptsToU32 (h.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full h.freedMask ∗
        X86.ptsToU64 (h.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
          (Pure.packMetaFlags h.lastIdx h.freeable h.sc h.mapPages)))) =
    (X86.ptsToU64 phead .full h.metaAddr ∗
      MetaSlot { m with prevMeta := 0#64, nextMeta := 0#64 } ∗
      MetaSlot { h with prevMeta := h.metaAddr, nextMeta := h.metaAddr }) := by
  rw [metaSlot_update_links m 0#64 0#64, metaSlot_update_links h h.metaAddr h.metaAddr]

/-! ## 3. Private Machine-Stepping Combinators for Compiled x86-64 Leaves -/

private theorem bv64_add_ofNat (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem sysvPreserved_of_same_calleeSaved {rb rb' : X86Regs}
    (hrsp : rb'.readReg64 .rsp = rb.readReg64 .rsp + 8#64) (hdf : rb'.rflags.df = rb.rflags.df)
    (hrbx : rb'.readReg64 .rbx = rb.readReg64 .rbx) (hrbp : rb'.readReg64 .rbp = rb.readReg64 .rbp)
    (hr12 : rb'.readReg64 .r12 = rb.readReg64 .r12) (hr13 : rb'.readReg64 .r13 = rb.readReg64 .r13)
    (hr14 : rb'.readReg64 .r14 = rb.readReg64 .r14) (hr15 : rb'.readReg64 .r15 = rb.readReg64 .r15) :
    SysvPreserved sysv6Cc rb rb' := by
  refine ⟨hrsp, hdf, fun loc hmem => ?_⟩
  simp only [sysv6Cc, mkX86Cc, x86PreservedLocs, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [x86LocEnv, hrbx, hrbp, hr12, hr13, hr14, hr15]

private theorem agreeExcept_af_preserves {rb rb' : X86Regs}
    (h : X86Regs.agreeExcept 0#16 { af := true } rb rb') :
    rb'.regs = rb.regs ∧ rb'.xmms = rb.xmms ∧ rb'.mxcsr = rb.mxcsr ∧
    rb'.rflags.df = rb.rflags.df ∧ rb'.rflags.zf = rb.rflags.zf ∧ rb'.rflags.cf = rb.rflags.cf := by
  rcases h with ⟨hregs, hxmms, ⟨hcf, _, _, hzf, _, _, hdf⟩, hmx, _⟩
  refine ⟨?_, hxmms, hmx, hdf.symm, (hzf rfl).symm, (hcf rfl).symm⟩
  apply RegFile.ext
  all_goals first
    | exact (hregs .rax rfl).symm | exact (hregs .rcx rfl).symm | exact (hregs .rdx rfl).symm
    | exact (hregs .rbx rfl).symm | exact (hregs .rsp rfl).symm | exact (hregs .rbp rfl).symm
    | exact (hregs .rsi rfl).symm | exact (hregs .rdi rfl).symm | exact (hregs .r8 rfl).symm
    | exact (hregs .r9 rfl).symm | exact (hregs .r10 rfl).symm | exact (hregs .r11 rfl).symm
    | exact (hregs .r12 rfl).symm | exact (hregs .r13 rfl).symm | exact (hregs .r14 rfl).symm
    | exact (hregs .r15 rfl).symm

private theorem finish_fnSpec_post {rb rb' : X86Regs} {pc' retAddr : BitVec 64} {cap : Nat}
    {PostFn : X86Regs → X86.SepProp} {Drop P : X86.SepProp}
    (hpres : SysvPreserved sysv6Cc rb rb')
    (hsplit : P ⊢ (⌜pc' = retAddr⌝ ∗ X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) cap ∗ PostFn rb') ∗ Drop) :
    P ⊢ (⌜pc' = retAddr⌝ ∗
      ∃ₛ rbOut : X86Regs,
        ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
        X86.regsOwn rbOut ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ PostFn rbOut) := by
  refine X86.Entails.trans hsplit ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  refine X86.sepConj_mono_right _ ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
  refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
  exact X86.sepConj_mono_left _ (X86.pure_intro hpres)

private theorem reaches_of_codeAtomLoaded {cfg : RunCfg} {pc : BitVec 64}
    {atom : CodeAtom} {pl : LinkPlacement} {R : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : ∀ slice : List (BitVec 8), codeAtomRealizesSlice atom pl slice = true →
      X86.Reaches cfg pc (X86.codeAt (pl.atomAddr atom.id) slice ∗ R) post) :
    X86.Reaches cfg pc (CodeAtomLoaded atom pl ∗ R) post := by
  have hsub : CodeAtomLoaded atom pl ⊢
      (∃ₛ slice, ⌜codeAtomRealizesSlice atom pl slice = true⌝ ∗
        X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 0) ((slice.drop 0).take atom.bytes.length)) :=
    codeAtomLoaded_subslice (off := 0) (len := atom.bytes.length) (Nat.le_of_eq (Nat.zero_add _))
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hsub) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun slice => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜codeAtomRealizesSlice atom pl slice = true⌝ ∗
        (X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 0) ((slice.drop 0).take atom.bytes.length) ∗ R))) ?_
  refine X86.reaches_pure_elim fun hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have htake : (slice.drop 0).take atom.bytes.length = slice := by
    rw [List.drop_zero, ← hb.1, List.take_length]
  have haddr : pl.atomAddr atom.id + BitVec.ofNat 64 0 = pl.atomAddr atom.id := BitVec.add_zero _
  rw [htake, haddr]
  exact h slice hreal

private theorem step_with_code {cfg : RunCfg} {pc nextPc : BitVec 64} {C P Q R : X86.SepProp}
    [X86.SepPersistent C] (hcode : C ⊢ P)
    (hstep : X86.Reaches cfg pc (P ∗ R) (fun pc' => ⌜pc' = nextPc⌝ ∗ Q)) :
    X86.Reaches cfg pc (C ∗ R) (fun pc' => ⌜pc' = nextPc⌝ ∗ C ∗ Q) := by
  have hdup : C ⊢ (C ∗ P) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup C)) (X86.sepConj_mono_right _ hcode)
  refine X86.Reaches.conseq (X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm))
    (fun _ => by sep_perm) (X86.Reaches.frame C hstep)

private theorem step_bind {cfg : RunCfg} {pc nextPc : BitVec 64} {C P Q R F Pre : X86.SepProp}
    {post : BitVec 64 → X86.SepProp} [X86.SepPersistent C] (hcode : C ⊢ P)
    (hstep : X86.Reaches cfg pc (P ∗ R) (fun pc' => ⌜pc' = nextPc⌝ ∗ Q))
    (hpre : Pre ⊢ (C ∗ R ∗ F)) (hcont : X86.Reaches cfg nextPc (C ∗ Q ∗ F) post) :
    X86.Reaches cfg pc Pre post :=
  X86.Reaches.bind_at (X86.Reaches.conseq (X86.Entails.trans hpre (by sep_perm))
    (fun _ => by sep_perm) (X86.Reaches.frame F (step_with_code hcode hstep))) hcont

private theorem bv32_append_eq_word32OfBytesLE (b0 b1 b2 b3 : BitVec 8) :
    b3 ++ b2 ++ b1 ++ b0 = X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 := by
  unfold X86.Obj.word32OfBytesLE
  simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]

private theorem decode_jmpRel_5 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xe9#8, b0, b1, b2, b3] =
      some (.jmpRel ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64), 5) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

private theorem step_jmp_rel {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {rb : X86Regs} (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length)
    (hle15 : bs.length ≤ 15) (hdec : X86.decode bs = some (.jmpRel disp, bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length + disp⌝ ∗ X86.regsOwn rb) :=
  X86.Reaches.step_pure_det hext hpos hle15 hdec fun _ hst hrip hrb => by
    subst hrip; subst hrb; exact ⟨hst, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_jcc_rel {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {cc : CondCode} {rb : X86Regs} (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length)
    (hle15 : bs.length ≤ 15) (hdec : X86.decode bs = some (.jccRel cc disp, bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = if evalCond cc rb.rflags then pc + BitVec.ofNat 64 bs.length + disp
                         else pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn rb) :=
  X86.Reaches.step_pure_det hext hpos hle15 hdec fun _ hst hrip hrb => by
    subst hrip; subst hrb; exact ⟨hst, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_xor_eax_eax {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) :
    let rb' := { rb.writeReg64 .rax 0#64 with rflags := (computeLogicFlags .D32 0#64 rb.rflags.df).1 }
    X86.Reaches cfg pc (X86.codeAt pc [0x31#8, 0xc0#8] ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
        ∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 { af := true } rb' rbFinal⌝ ∗ X86.regsOwn rbFinal) := by
  intro rb'
  refine X86.Reaches.step_pure hext (by decide) (by decide)
    (inst := .alu .xor .D32 (.reg .rax) (.reg .rax)) (by decide) fun _ hst hrip hrb => ?_
  subst hrip; subst hrb; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [rb', execInstPure, execInstWithSvc, evalAlu, readOperand, readRmOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize, CpuState.writeReg32, CpuState.setRFlags,
    CpuState.setRip, opSizeMask, X86Regs.ofState, X86Regs.writeReg64]

private theorem step_test_rdi_rdi {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) :
    let rb' := { rb with rflags := (computeLogicFlags .Q64 (rb.readReg64 .rdi) rb.rflags.df).1 }
    X86.Reaches cfg pc (X86.codeAt pc [0x48#8, 0x85#8, 0xff#8] ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + 3#64⌝ ∗
        ∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 { af := true } rb' rbFinal⌝ ∗ X86.regsOwn rbFinal) := by
  intro rb'
  refine X86.Reaches.step_pure hext (by decide) (by decide)
    (inst := .test .Q64 (.reg .rdi) (.reg .rdi)) (by decide) fun s hst hrip hrb => ?_
  subst hrip; subst hrb; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hand : (s.regs.get .rdi &&& 18446744073709551615#64) = s.regs.get .rdi := by
    rw [show (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
  simp [rb', execInstPure, execInstWithSvc, evalTest, readOperand, readRmOperand,
    CpuState.readRegSize, CpuState.readReg64, CpuState.setRFlags, CpuState.setRip,
    opSizeMask, X86Regs.ofState, X86Regs.readReg64, hand]

private theorem step_mov_reg64_reg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs} (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.reg src), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (rb.readReg64 src))) :=
  X86.Reaches.step_pure_det hext hpos hle15 hdec fun _ hst hrip hrb => by
    subst hrip; subst hrb
    refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [execInstPure, execInstWithSvc, EvalResult.pure, readOperand, writeRmOperand,
      CpuState.writeRegSize, CpuState.readRegSize, X86Regs.ofState, X86Regs.writeReg64,
      X86Regs.readReg64, CpuState.readReg64, CpuState.writeReg64, CpuState.setRip]

private theorem step_mov_eax_imm32 {cfg : RunCfg} {pc : BitVec 64} {imm : BitVec 64}
    {bs : List (BitVec 8)} {rb : X86Regs} (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.reg .rax) (.imm imm), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg32 .rax (imm.truncate 32))) :=
  X86.Reaches.step_pure_det hext hpos hle15 hdec fun _ hst hrip hrb => by
    subst hrip; subst hrb
    refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hmask : BitVec.setWidth 64 (BitVec.setWidth 32 imm) &&&
        BitVec.setWidth 64 (BitVec.setWidth 32 (opSizeMask .D32)) =
        BitVec.setWidth 64 (BitVec.setWidth 32 imm) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
      by_cases h32 : i < 32
      · have h1 : (opSizeMask .D32).getLsbD i = true := by
          have : i < 32 := h32
          revert i this; decide +kernel
        simp [h32, h1]
      · simp [h32]
    simp [execInstPure, execInstWithSvc, EvalResult.pure, readOperand, writeRmOperand,
      CpuState.writeRegSize, CpuState.writeReg32, X86Regs.ofState, X86Regs.writeReg32,
      CpuState.setRip, hmask]

private theorem step_cmp_rsi_imm7 {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) :
    let rb' := { rb with rflags := (computeSub .Q64 (rb.readReg64 .rsi) 7#64 false rb.rflags.df).2 }
    X86.Reaches cfg pc (X86.codeAt pc [0x48#8, 0x83#8, 0xfe#8, 0x07#8] ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ X86.regsOwn rb') := by
  intro rb'
  refine X86.Reaches.step_pure_det hext (by decide) (by decide)
    (inst := .alu .cmp .Q64 (.reg .rsi) (.imm 7#64)) (by decide) fun _ hst hrip hrb => ?_
  subst hrip; subst hrb; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [rb', execInstPure, execInstWithSvc, evalAlu, readOperand, readRmOperand,
    CpuState.readRegSize, CpuState.readReg64, CpuState.setRFlags, CpuState.setRip,
    opSizeMask, X86Regs.ofState, X86Regs.readReg64]

private theorem evalCond_be_of_cmp_le7 {x : BitVec 64} (hle : x ≤ 7#64) :
    evalCond .be (computeSub .Q64 x 7#64 false false).2 = true := by
  have hlt8 : x.toNat < 8 := by
    have : x.toNat ≤ 7 := hle
    omega
  have hfin : x = BitVec.ofNat 64 (⟨x.toNat, hlt8⟩ : Fin 8).val :=
    BitVec.eq_of_toNat_eq (by simp)
  rw [hfin]
  generalize (⟨x.toNat, hlt8⟩ : Fin 8) = k
  revert k; decide +kernel

private theorem extract_plt32_5 {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {op : BitVec 8} {sym : String} {isWeak : Bool}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hbytes : atom.bytes = [op, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
    (hrel : atom.relocs = [{ offset := 1, kind := .plt32, target := .sym sym isWeak, addend := -4 }])
    (hdef : pl.isUndefWeakTarget (.sym sym isWeak) = false) :
    ∃ b0 b1 b2 b3 : BitVec 8,
      (X86.codeAt (pl.atomAddr atom.id) slice ⊢ X86.codeAt (pl.atomAddr atom.id) [op, b0, b1, b2, b3]) ∧
      pl.atomAddr atom.id + 5#64 + (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 =
        pl.symAddr sym := by
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen5 : slice.length = 5 := by rw [hb.1, hbytes]; rfl
  have hbyte0 : slice.getD 0 0#8 = op := by
    have h := codeAtomRealizesSlice_byte_outside hreal (i := 0) (by
      rw [hrel]; intro r hr; simp at hr; subst hr
      simp [relocSpanStart, relocSpanEnd, relocWidth, X86.Obj.RelocKind.isGotPcRel])
    rw [h, hbytes]; rfl
  have hrelInfo := codeAtomRealizesSlice_pc32_plt32 hreal
    (r := { offset := 1, kind := .plt32, target := .sym sym isWeak, addend := -4 })
    (by rw [hrel]; simp) (Or.inr rfl)
    (by intro r1 hr1; rw [hrel] at hr1; simp at hr1; subst hr1; simp)
  rcases hslice : slice with _ | ⟨s0, _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩⟩
  · simp [hslice] at hlen5
  · simp [hslice] at hlen5
  · simp [hslice] at hlen5
  · simp [hslice] at hlen5
  · simp [hslice] at hlen5
  · cases rest with
    | cons _ _ => simp [hslice] at hlen5
    | nil =>
      have hs0 : s0 = op := by simpa [hslice] using hbyte0
      rw [hs0]
      refine ⟨b0, b1, b2, b3, X86.Entails.rfl, ?_⟩
      have haddr := hrelInfo.2.2.2 5
      simp only [LinkPlacement.codeTargetBase, hdef, Bool.false_eq_true, ↓reduceIte,
        LinkPlacement.targetBase, hslice, hs0] at haddr
      have hw : X86.Obj.word32OfBytesLE [op, b0, b1, b2, b3] 1 =
          X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 := rfl
      rw [hw] at haddr
      simpa [show (-4 : Int) + ((5 : Int) - (1 : Int)) = 0 by omega] using haddr

/-! ## 4. Machine-Code `FnSpecAt` Proofs Against `MallocngX86Atoms` -/

/-- Lift any `FnSpecAt` contract for `pl.symAddr targetSym` across a 5-byte `jmp targetSym`
    trampoline atom (`[0xe9, 0, 0, 0, 0]` with `R_X86_64_PLT32` at offset `1`). -/
theorem tail_jmp_rel32_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {atom : CodeAtom} {targetSym : String} {isWeak : Bool} {spec : FnSpec}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hbytes : atom.bytes = [0xe9#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
    (hrel : atom.relocs = [{ offset := 1, kind := .plt32, target := .sym targetSym isWeak, addend := -4 }])
    (hdef : pl.isUndefWeakTarget (.sym targetSym isWeak) = false)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hcallee : FnSpecAt cfg (pl.symAddr targetSym) ctx spec) :
    FnSpecAt cfg (pl.atomAddr atom.id) ctx spec := by
  intro rb retAddr cap hsp hdf hcap
  have hext : cfg.prog.externAt? (pl.atomAddr atom.id) = none := by rw [hprog]; rfl
  have hdup : ctx ⊢ (CodeAtomLoaded atom pl ∗ ctx) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ hcode)
  refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  obtain ⟨b0, b1, b2, b3, hcode5, htgt⟩ := extract_plt32_5 hreal hbytes hrel hdef
  have hstep := step_jmp_rel (cfg := cfg) (pc := pl.atomAddr atom.id)
    (disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
    (bs := [0xe9#8, b0, b1, b2, b3]) (rb := rb) hext (by simp) (by simp) (decode_jmpRel_5 b0 b1 b2 b3)
  rw [show BitVec.ofNat 64 ([0xe9#8, b0, b1, b2, b3] : List (BitVec 8)).length = 5#64 from rfl, htgt] at hstep
  refine X86.Reaches.trans
    (X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ hcode5) (by sep_perm))
      (X86.Reaches.frame
        (ctx ∗ tlsRes spec.tls ∗ x86V4Arch.ditInv spec.lm ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗ spec.spec.pre (readCallConvArgs spec.cc rb)) hstep))
    fun pc1 => ?_
  rw [X86.sepConj_assoc]; refine X86.reaches_pure_elim fun hpc1 => ?_; rw [hpc1]
  exact X86.Reaches.mono_pre (by sep_perm) (hcallee rb retAddr cap hsp hdf hcap)

/-- `free` (`freeAtom`) delegates any `FnSpecAt` contract from `pl.symAddr "__libc_free"`. -/
theorem free_of_libc_free_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {spec : FnSpec}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcallee : FnSpecAt cfg (pl.symAddr "__libc_free") ctx spec) :
    FnSpecAt cfg (pl.atomAddr freeAtomId) ctx spec :=
  tail_jmp_rel32_fnSpecAt (isWeak := false) hprog (by decide +kernel) (by decide +kernel) rfl hcode hcallee

/-- `realloc` (`reallocAtom`) delegates any `FnSpecAt` contract from `pl.symAddr "__libc_realloc"`. -/
theorem realloc_of_libc_realloc_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {spec : FnSpec}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded reallocAtom pl)
    (hcallee : FnSpecAt cfg (pl.symAddr "__libc_realloc") ctx spec) :
    FnSpecAt cfg (pl.atomAddr reallocAtomId) ctx spec :=
  tail_jmp_rel32_fnSpecAt (isWeak := false) hprog (by decide +kernel) (by decide +kernel) rfl hcode hcallee

/-- `malloc` (`mallocAtom`) delegates any `FnSpecAt` contract from `pl.symAddr "__libc_malloc_impl"`. -/
theorem malloc_of_libc_malloc_impl_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {spec : FnSpec}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hdef : pl.isUndefWeakTarget (.sym "__libc_malloc_impl" true) = false)
    (hcode : ctx ⊢ CodeAtomLoaded mallocAtom pl)
    (hcallee : FnSpecAt cfg (pl.symAddr "__libc_malloc_impl") ctx spec) :
    FnSpecAt cfg (pl.atomAddr mallocAtomId) ctx spec :=
  tail_jmp_rel32_fnSpecAt hprog (by decide +kernel) (by decide +kernel) hdef hcode hcallee

/-- `__libc_malloc` (`libc_mallocAtom`) delegates any `FnSpecAt` contract from `pl.symAddr "__libc_malloc_impl"`. -/
theorem libc_malloc_of_libc_malloc_impl_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {spec : FnSpec}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hdef : pl.isUndefWeakTarget (.sym "__libc_malloc_impl" true) = false)
    (hcode : ctx ⊢ CodeAtomLoaded libc_mallocAtom pl)
    (hcallee : FnSpecAt cfg (pl.symAddr "__libc_malloc_impl") ctx spec) :
    FnSpecAt cfg (pl.atomAddr libc_mallocAtomId) ctx spec :=
  tail_jmp_rel32_fnSpecAt hprog (by decide +kernel) (by decide +kernel) hdef hcode hcallee

/-- Weak `allzerop` (`mallocng_calloc_malloc_allzeropAtom`, `xorl %eax, %eax; retq`) returns `0#64`. -/
theorem weak_allzerop_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (hprog : cfg.prog = X86.Program.pureMem) (sn : Nat := 0) :
    FnSpecAt cfg (pl.atomAddr mallocng_calloc_malloc_allzeropAtomId)
      (CodeAtomLoaded mallocng_calloc_malloc_allzeropAtom pl) (weakAllzeropFnSpec sn) := by
  intro rb retAddr cap _ hdf _
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr mallocng_calloc_malloc_allzeropAtomId
  let rsp := rb.readReg64 .rsp
  dsimp only [weakAllzeropFnSpec]
  have hcodeAll : CodeAtomLoaded mallocng_calloc_malloc_allzeropAtom pl ⊢
      X86.codeAt base [0x31#8, 0xc0#8, 0xc3#8] := by
    have hb : mallocng_calloc_malloc_allzeropAtom.bytes = [0x31#8, 0xc0#8, 0xc3#8] := by decide +kernel
    have hr : mallocng_calloc_malloc_allzeropAtom.relocs = [] := by decide +kernel
    rw [← hb]; exact codeAtomLoaded_bytes_noReloc hr
  have hc0 : X86.codeAt base [0x31#8, 0xc0#8, 0xc3#8] ⊢ X86.codeAt base [0x31#8, 0xc0#8] := by
    simpa using ProofLib.X86.Lowering.codeAt_subslice (base := base) (bs := [0x31#8, 0xc0#8, 0xc3#8])
      (off := 0) (len := 2) (by decide) (by decide)
  have hc2 : X86.codeAt base [0x31#8, 0xc0#8, 0xc3#8] ⊢ X86.codeAt (base + 2#64) [0xc3#8] := by
    simpa using ProofLib.X86.Lowering.codeAt_subslice (base := base) (bs := [0x31#8, 0xc0#8, 0xc3#8])
      (off := 2) (len := 1) (by decide) (by decide)
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hcodeAll) ?_
  refine step_bind hc0 (step_xor_eax_eax (cfg := cfg) (pc := base) (rb := rb) (hext _))
    (by sep_perm) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∃ₛ rbFinal : X86Regs,
        ⌜X86Regs.agreeExcept 0#16 { af := true }
          { rb.writeReg64 .rax 0#64 with rflags := (computeLogicFlags .D32 0#64 rb.rflags.df).1 } rbFinal⌝ ∗
        X86.regsOwn rbFinal) ∗
        (X86.codeAt base [0x31#8, 0xc0#8, 0xc3#8] ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗ X86.emp))) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb1 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜X86Regs.agreeExcept 0#16 { af := true }
        { rb.writeReg64 .rax 0#64 with rflags := (computeLogicFlags .D32 0#64 rb.rflags.df).1 } rb1⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hag => ?_
  have hp1 := agreeExcept_af_preserves hag
  have hrsp1 : rb1.readReg64 .rsp = rsp := by
    simp [X86Regs.readReg64, hp1.1, rsp, X86Regs.writeReg64, RegFile.get, RegFile.set]
  have hret := step_ret (cfg := cfg) (pc := base + 2#64) (retAddr := retAddr) (rb := rb1) (q := .full) (hext _)
  rw [hrsp1] at hret
  refine X86.Reaches.conseq (by dsimp only [rsp, X86.retSlot]; sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame (X86.stackBytes rsp cap ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗ X86.emp)
      (step_with_code hc2 hret))
  have hpres : SysvPreserved sysv6Cc rb (rb1.writeReg64 .rsp (rsp + 8#64)) := by
    refine sysvPreserved_of_same_calleeSaved rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [show (rb1.writeReg64 .rsp (rsp + 8#64)).rflags.df = rb1.rflags.df from rfl, hp1.2.2.2.1]; rfl
    all_goals simp [X86Regs.readReg64, X86Regs.writeReg64, hp1.1, RegFile.get, RegFile.set]
  have hrets : readCallConvRets sysv6Cc (rb1.writeReg64 .rsp (rsp + 8#64)) = [.int .w64 0#64] := by
    simp [readCallConvRets, sysv6Cc, mkX86Cc, x86LocEnv, X86Regs.writeReg64, X86Regs.readReg64,
      hp1.1, RegFile.get, RegFile.set]
  exact finish_fnSpec_post (PostFn := fun rbOut => ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 0#64]⌝)
    hpres (by
      refine X86.Entails.trans (by dsimp only [rsp, X86.retSlot]; sep_perm :
        _ ⊢ (⌜pc' = retAddr⌝ ∗ X86.regsOwn (rb1.writeReg64 .rsp (rsp + 8#64)) ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap) ∗
          (X86.codeAt base [0x31#8, 0xc0#8, 0xc3#8] ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗ X86.emp)) ?_
      refine X86.sepConj_mono_left _ ?_
      refine X86.Entails.trans (X86.pure_sepConj_intro_right hrets X86.Entails.rfl) (by sep_perm))

/-- Verified `__libc_free(NULL)` fast path on `libc_freeAtom` (`testq %rdi,%rdi; je +0x2b0; retq`). -/
theorem libc_free_null_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (hprog : cfg.prog = X86.Program.pureMem) (sn : Nat := 0) :
    FnSpecAt cfg (pl.atomAddr libc_freeAtomId)
      (CodeAtomLoaded libc_freeAtom pl) (freeNullFnSpec sn) := by
  intro rb retAddr cap _ hdf _
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr libc_freeAtomId
  let rsp := rb.readReg64 .rsp
  dsimp only [freeNullFnSpec, readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜rb.readReg64 .rdi = 0#64⌝ ∗
        (CodeAtomLoaded libc_freeAtom pl ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗
          X86.regsOwn rb ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap))) ?_
  refine X86.reaches_pure_elim fun hrdi => ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x48#8, 0x85#8, 0xff#8] := by
    have h := codeAt_atom_slice_of_noReloc hreal (off := 0) (len := 3) (by decide +kernel) (by decide +kernel)
    rw [BitVec.add_zero] at h
    have hb : (libc_freeAtom.bytes.drop 0).take 3 = [0x48#8, 0x85#8, 0xff#8] := by decide +kernel
    rwa [hb] at h
  have hc3 : X86.codeAt base slice ⊢ X86.codeAt (base + 3#64) [0x0f#8, 0x84#8, 0xb0#8, 0x02#8, 0x00#8, 0x00#8] := by
    have h := codeAt_atom_slice_of_noReloc hreal (off := 3) (len := 6) (by decide +kernel) (by decide +kernel)
    have hb : (libc_freeAtom.bytes.drop 3).take 6 = [0x0f#8, 0x84#8, 0xb0#8, 0x02#8, 0x00#8, 0x00#8] := by decide +kernel
    rwa [hb] at h
  have hcRet : X86.codeAt base slice ⊢ X86.codeAt (base + 0x2b9#64) [0xc3#8] := by
    have h := codeAt_atom_slice_of_noReloc hreal (off := 0x2b9) (len := 1) (by decide +kernel) (by decide +kernel)
    have hb : (libc_freeAtom.bytes.drop 0x2b9).take 1 = [0xc3#8] := by decide +kernel
    rwa [hb] at h
  refine step_bind hc0 (step_test_rdi_rdi (cfg := cfg) (pc := base) (rb := rb) (hext _))
    (by sep_perm) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∃ₛ rbFinal : X86Regs,
        ⌜X86Regs.agreeExcept 0#16 { af := true }
          { rb with rflags := (computeLogicFlags .Q64 (rb.readReg64 .rdi) rb.rflags.df).1 } rbFinal⌝ ∗
        X86.regsOwn rbFinal) ∗
        (X86.codeAt base slice ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗
          X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap))) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb1 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜X86Regs.agreeExcept 0#16 { af := true }
        { rb with rflags := (computeLogicFlags .Q64 (rb.readReg64 .rdi) rb.rflags.df).1 } rb1⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hag => ?_
  have hp1 := agreeExcept_af_preserves hag
  have hzf1 : rb1.rflags.zf = true := by
    rw [hp1.2.2.2.2.1, hrdi]; rfl
  have hjcc := step_jcc_rel (cfg := cfg) (pc := base + 3#64) (disp := 0x2b0#64)
    (bs := [0x0f#8, 0x84#8, 0xb0#8, 0x02#8, 0x00#8, 0x00#8]) (cc := .e) (rb := rb1)
    (hext _) (by decide) (by decide) (by decide)
  have hcond : evalCond .e rb1.rflags = true := hzf1
  simp only [hcond, ↓reduceIte] at hjcc
  rw [show BitVec.ofNat 64 ([0x0f#8, 0x84#8, 0xb0#8, 0x02#8, 0x00#8, 0x00#8] : List (BitVec 8)).length = 6#64 from rfl,
    show base + 3#64 + 6#64 + 0x2b0#64 = base + 0x2b9#64 by bv_omega] at hjcc
  refine step_bind hc3 hjcc (by sep_perm) ?_
  have hrsp1 : rb1.readReg64 .rsp = rsp := by simp [X86Regs.readReg64, hp1.1, rsp]
  have hret := step_ret (cfg := cfg) (pc := base + 0x2b9#64) (retAddr := retAddr) (rb := rb1) (q := .full) (hext _)
  rw [hrsp1] at hret
  refine X86.Reaches.conseq (by dsimp only [rsp, X86.retSlot]; sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame (X86.stackBytes rsp cap ∗ tlsRes none ∗ x86V4Arch.ditInv .erased)
      (step_with_code hcRet hret))
  have hpres : SysvPreserved sysv6Cc rb (rb1.writeReg64 .rsp (rsp + 8#64)) := by
    refine sysvPreserved_of_same_calleeSaved rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [show (rb1.writeReg64 .rsp (rsp + 8#64)).rflags.df = rb1.rflags.df from rfl, hp1.2.2.2.1]; rfl
    all_goals simp [X86Regs.readReg64, X86Regs.writeReg64, hp1.1, RegFile.get, RegFile.set]
  exact finish_fnSpec_post (PostFn := fun _ => X86.emp) hpres
    (by dsimp only [rsp, X86.retSlot]; sep_perm :
      _ ⊢ (⌜pc' = retAddr⌝ ∗ X86.regsOwn (rb1.writeReg64 .rsp (rsp + 8#64)) ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗ X86.emp) ∗
        (X86.codeAt base slice ∗ tlsRes none ∗ x86V4Arch.ditInv .erased))

/-- Verified `free(NULL)` fast path (`freeAtom` tail-jumping into `libc_freeAtom`). -/
theorem free_null_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hsym : pl.symAddr "__libc_free" = pl.atomAddr libc_freeAtomId) (sn : Nat := 0) :
    FnSpecAt cfg (pl.atomAddr freeAtomId)
      (CodeAtomLoaded freeAtom pl ∗ CodeAtomLoaded libc_freeAtom pl) (freeNullFnSpec sn) := by
  refine free_of_libc_free_fnSpecAt hprog (X86.sepConj_elim_left _ _) ?_
  rw [hsym]
  exact FnSpecAt.mono_ctx (X86.sepConj_elim_right _ _) (libc_free_null_fnSpecAt hprog sn)

/-- Verified `malloc_usable_size(NULL) = 0` fast path on `malloc_usable_sizeAtom`
    (`xorl %eax,%eax; testq %rdi,%rdi; je +0x1bd; retq`). -/
theorem malloc_usable_size_null_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (hprog : cfg.prog = X86.Program.pureMem) (sn : Nat := 0) :
    FnSpecAt cfg (pl.atomAddr malloc_usable_sizeAtomId)
      (CodeAtomLoaded malloc_usable_sizeAtom pl) (mallocUsableSizeNullFnSpec sn) := by
  intro rb retAddr cap _ hdf _
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr malloc_usable_sizeAtomId
  let rsp := rb.readReg64 .rsp
  dsimp only [mallocUsableSizeNullFnSpec, readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜rb.readReg64 .rdi = 0#64⌝ ∗
        (CodeAtomLoaded malloc_usable_sizeAtom pl ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗
          X86.regsOwn rb ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap))) ?_
  refine X86.reaches_pure_elim fun hrdi => ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x31#8, 0xc0#8] := by
    have h := codeAt_atom_slice_of_noReloc hreal (off := 0) (len := 2) (by decide +kernel) (by decide +kernel)
    rw [BitVec.add_zero] at h
    have hb : (malloc_usable_sizeAtom.bytes.drop 0).take 2 = [0x31#8, 0xc0#8] := by decide +kernel
    rwa [hb] at h
  have hc2 : X86.codeAt base slice ⊢ X86.codeAt (base + 2#64) [0x48#8, 0x85#8, 0xff#8] := by
    have h := codeAt_atom_slice_of_noReloc hreal (off := 2) (len := 3) (by decide +kernel) (by decide +kernel)
    have hb : (malloc_usable_sizeAtom.bytes.drop 2).take 3 = [0x48#8, 0x85#8, 0xff#8] := by decide +kernel
    rwa [hb] at h
  have hc5 : X86.codeAt base slice ⊢ X86.codeAt (base + 5#64) [0x0f#8, 0x84#8, 0xbd#8, 0x01#8, 0x00#8, 0x00#8] := by
    have h := codeAt_atom_slice_of_noReloc hreal (off := 5) (len := 6) (by decide +kernel) (by decide +kernel)
    have hb : (malloc_usable_sizeAtom.bytes.drop 5).take 6 = [0x0f#8, 0x84#8, 0xbd#8, 0x01#8, 0x00#8, 0x00#8] := by decide +kernel
    rwa [hb] at h
  have hcRet : X86.codeAt base slice ⊢ X86.codeAt (base + 0x1c8#64) [0xc3#8] := by
    have h := codeAt_atom_slice_of_noReloc hreal (off := 0x1c8) (len := 1) (by decide +kernel) (by decide +kernel)
    have hb : (malloc_usable_sizeAtom.bytes.drop 0x1c8).take 1 = [0xc3#8] := by decide +kernel
    rwa [hb] at h
  refine step_bind hc0 (step_xor_eax_eax (cfg := cfg) (pc := base) (rb := rb) (hext _))
    (by sep_perm) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∃ₛ rbFinal : X86Regs,
        ⌜X86Regs.agreeExcept 0#16 { af := true }
          { rb.writeReg64 .rax 0#64 with rflags := (computeLogicFlags .D32 0#64 rb.rflags.df).1 } rbFinal⌝ ∗
        X86.regsOwn rbFinal) ∗
        (X86.codeAt base slice ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗
          X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap))) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb1 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜X86Regs.agreeExcept 0#16 { af := true }
        { rb.writeReg64 .rax 0#64 with rflags := (computeLogicFlags .D32 0#64 rb.rflags.df).1 } rb1⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hag1 => ?_
  have hp1 := agreeExcept_af_preserves hag1
  have hrdi1 : rb1.readReg64 .rdi = 0#64 := by
    have hEq : rb1.readReg64 .rdi = rb.readReg64 .rdi := by
      simp [X86Regs.readReg64, hp1.1, X86Regs.writeReg64, RegFile.get, RegFile.set]
    rw [hEq, hrdi]
  have hdf1 : rb1.rflags.df = rb.rflags.df := by rw [hp1.2.2.2.1]; rfl
  refine step_bind hc2 (step_test_rdi_rdi (cfg := cfg) (pc := base + 2#64) (rb := rb1) (hext _))
    (by sep_perm) ?_
  rw [show base + 2#64 + 3#64 = base + 5#64 by bv_omega]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∃ₛ rbFinal : X86Regs,
        ⌜X86Regs.agreeExcept 0#16 { af := true }
          { rb1 with rflags := (computeLogicFlags .Q64 (rb1.readReg64 .rdi) rb1.rflags.df).1 } rbFinal⌝ ∗
        X86.regsOwn rbFinal) ∗
        (X86.codeAt base slice ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗
          X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap))) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb2 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜X86Regs.agreeExcept 0#16 { af := true }
        { rb1 with rflags := (computeLogicFlags .Q64 (rb1.readReg64 .rdi) rb1.rflags.df).1 } rb2⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hag2 => ?_
  have hp2 := agreeExcept_af_preserves hag2
  have hzf2 : rb2.rflags.zf = true := by rw [hp2.2.2.2.2.1, hrdi1]; rfl
  have hjcc := step_jcc_rel (cfg := cfg) (pc := base + 5#64) (disp := 0x1bd#64)
    (bs := [0x0f#8, 0x84#8, 0xbd#8, 0x01#8, 0x00#8, 0x00#8]) (cc := .e) (rb := rb2)
    (hext _) (by decide) (by decide) (by decide)
  have hcond2 : evalCond .e rb2.rflags = true := hzf2
  simp only [hcond2, ↓reduceIte] at hjcc
  rw [show BitVec.ofNat 64 ([0x0f#8, 0x84#8, 0xbd#8, 0x01#8, 0x00#8, 0x00#8] : List (BitVec 8)).length = 6#64 from rfl,
    show base + 5#64 + 6#64 + 0x1bd#64 = base + 0x1c8#64 by bv_omega] at hjcc
  refine step_bind hc5 hjcc (by sep_perm) ?_
  have hrsp2 : rb2.readReg64 .rsp = rsp := by
    simp [X86Regs.readReg64, hp2.1, hp1.1, X86Regs.writeReg64, rsp, RegFile.get, RegFile.set]
  have hret := step_ret (cfg := cfg) (pc := base + 0x1c8#64) (retAddr := retAddr) (rb := rb2) (q := .full) (hext _)
  rw [hrsp2] at hret
  refine X86.Reaches.conseq (by dsimp only [rsp, X86.retSlot]; sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame (X86.stackBytes rsp cap ∗ tlsRes none ∗ x86V4Arch.ditInv .erased)
      (step_with_code hcRet hret))
  have hpres : SysvPreserved sysv6Cc rb (rb2.writeReg64 .rsp (rsp + 8#64)) := by
    refine sysvPreserved_of_same_calleeSaved rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [show (rb2.writeReg64 .rsp (rsp + 8#64)).rflags.df = rb2.rflags.df from rfl,
        hp2.2.2.2.1, show (computeLogicFlags .Q64 (rb1.readReg64 .rdi) rb1.rflags.df).1.df = rb1.rflags.df from rfl, hdf1]
    all_goals simp [X86Regs.readReg64, X86Regs.writeReg64, hp2.1, hp1.1, RegFile.get, RegFile.set]
  have hrets : readCallConvRets sysv6Cc (rb2.writeReg64 .rsp (rsp + 8#64)) = [.int .w64 0#64] := by
    simp [readCallConvRets, sysv6Cc, mkX86Cc, x86LocEnv, X86Regs.writeReg64, X86Regs.readReg64,
      hp2.1, hp1.1, RegFile.get, RegFile.set]
  exact finish_fnSpec_post (PostFn := fun rbOut => ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 0#64]⌝)
    hpres (by
      refine X86.Entails.trans (by dsimp only [rsp, X86.retSlot]; sep_perm :
        _ ⊢ (⌜pc' = retAddr⌝ ∗ X86.regsOwn (rb2.writeReg64 .rsp (rsp + 8#64)) ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap) ∗
          (X86.codeAt base slice ∗ tlsRes none ∗ x86V4Arch.ditInv .erased)) ?_
      refine X86.sepConj_mono_left _ ?_
      refine X86.Entails.trans (X86.pure_sepConj_intro_right hrets X86.Entails.rfl) (by sep_perm))

/-- Verified `posix_memalign(res, align, len)` fast path for invalid alignment (`align ≤ 7`):
    returns `EINVAL = 22#64` without invoking `aligned_alloc` or touching `*res`. -/
theorem posix_memalign_bad_align_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (hprog : cfg.prog = X86.Program.pureMem) (sn : Nat := 16) (hsn : 8 ≤ sn := by omega) :
    FnSpecAt cfg (pl.atomAddr posix_memalignAtomId)
      (CodeAtomLoaded posix_memalignAtom pl) (posixMemalignBadAlignFnSpec sn) := by
  intro rb retAddr cap _ hdf hcap
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr posix_memalignAtomId
  let rsp := rb.readReg64 .rsp
  dsimp only [posixMemalignBadAlignFnSpec, readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜rb.readReg64 .rsi ≤ 7#64⌝ ∗
        (X86.stackBytes rsp cap ∗
          CodeAtomLoaded posix_memalignAtom pl ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗
          X86.regsOwn rb ∗ X86.retSlot rsp retAddr))) ?_
  refine X86.reaches_pure_elim fun hle7 => ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _
    (X86.extract_pers (X86.stackBytes_length_le rsp cap))) ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun hcap264 => ?_
  have h8cap : 8 ≤ cap := Nat.le_trans hsn hcap
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _
    (by rw [X86.stackBytes_split_eq h8cap hcap264]; exact X86.Entails.rfl)) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (CodeAtomLoaded posix_memalignAtom pl ∗
        (X86.stackBytes (rsp - 8#64) (cap - 8) ∗ X86.ptsToUninit (rsp - 8#64) 8 ∗
          tlsRes none ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗ X86.retSlot rsp retAddr))) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hcPush : X86.codeAt base slice ⊢ X86.codeAt base [0x53#8] := by
    have h := codeAt_atom_slice_of_noReloc hreal (off := 0) (len := 1) (by decide +kernel) (by decide +kernel)
    rw [BitVec.add_zero] at h
    have hb : (posix_memalignAtom.bytes.drop 0).take 1 = [0x53#8] := by decide +kernel
    rwa [hb] at h
  have hcMovImm : X86.codeAt base slice ⊢ X86.codeAt (base + 1#64) [0xb8#8, 0x16#8, 0x00#8, 0x00#8, 0x00#8] := by
    have h := codeAt_atom_slice_of_noReloc hreal (off := 1) (len := 5) (by decide +kernel) (by decide +kernel)
    have hb : (posix_memalignAtom.bytes.drop 1).take 5 = [0xb8#8, 0x16#8, 0x00#8, 0x00#8, 0x00#8] := by decide +kernel
    rwa [hb] at h
  have hcMovRbx : X86.codeAt base slice ⊢ X86.codeAt (base + 6#64) [0x48#8, 0x89#8, 0xfb#8] := by
    have h := codeAt_atom_slice_of_noReloc hreal (off := 6) (len := 3) (by decide +kernel) (by decide +kernel)
    have hb : (posix_memalignAtom.bytes.drop 6).take 3 = [0x48#8, 0x89#8, 0xfb#8] := by decide +kernel
    rwa [hb] at h
  have hcMovRdi : X86.codeAt base slice ⊢ X86.codeAt (base + 9#64) [0x48#8, 0x89#8, 0xf7#8] := by
    have h := codeAt_atom_slice_of_noReloc hreal (off := 9) (len := 3) (by decide +kernel) (by decide +kernel)
    have hb : (posix_memalignAtom.bytes.drop 9).take 3 = [0x48#8, 0x89#8, 0xf7#8] := by decide +kernel
    rwa [hb] at h
  have hcCmp : X86.codeAt base slice ⊢ X86.codeAt (base + 12#64) [0x48#8, 0x83#8, 0xfe#8, 0x07#8] := by
    have h := codeAt_atom_slice_of_noReloc hreal (off := 12) (len := 4) (by decide +kernel) (by decide +kernel)
    have hb : (posix_memalignAtom.bytes.drop 12).take 4 = [0x48#8, 0x83#8, 0xfe#8, 0x07#8] := by decide +kernel
    rwa [hb] at h
  have hcJbe : X86.codeAt base slice ⊢ X86.codeAt (base + 16#64) [0x76#8, 0x12#8] := by
    have h := codeAt_atom_slice_of_noReloc hreal (off := 16) (len := 2) (by decide +kernel) (by decide +kernel)
    have hb : (posix_memalignAtom.bytes.drop 16).take 2 = [0x76#8, 0x12#8] := by decide +kernel
    rwa [hb] at h
  have hcPop : X86.codeAt base slice ⊢ X86.codeAt (base + 0x24#64) [0x5b#8] := by
    have h := codeAt_atom_slice_of_noReloc hreal (off := 0x24) (len := 1) (by decide +kernel) (by decide +kernel)
    have hb : (posix_memalignAtom.bytes.drop 0x24).take 1 = [0x5b#8] := by decide +kernel
    rwa [hb] at h
  have hcRet : X86.codeAt base slice ⊢ X86.codeAt (base + 0x25#64) [0xc3#8] := by
    have h := codeAt_atom_slice_of_noReloc hreal (off := 0x25) (len := 1) (by decide +kernel) (by decide +kernel)
    have hb : (posix_memalignAtom.bytes.drop 0x25).take 1 = [0xc3#8] := by decide +kernel
    rwa [hb] at h
  -- Step 1: pushq %rbx
  let rbx0 := rb.readReg64 .rbx
  have hpush := step_push_reg64 (cfg := cfg) (pc := base) (bs := [0x53#8]) (src := .rbx)
    (rb := rb) (hext _) (by decide) (by decide) (by decide)
  let rb1 := rb.writeReg64 .rsp (rsp - 8#64)
  refine step_bind hcPush (by simpa [rb1, rsp, rbx0] using hpush) (by sep_perm) ?_
  -- Step 2: movl $0x16, %eax
  let rb2 := rb1.writeReg32 .rax 0x16#32
  have hmovImm := step_mov_eax_imm32 (cfg := cfg) (pc := base + 1#64) (imm := 0x16#64)
    (bs := [0xb8#8, 0x16#8, 0x00#8, 0x00#8, 0x00#8]) (rb := rb1) (hext _) (by decide) (by decide) (by decide)
  refine step_bind hcMovImm (by simpa [rb2, show base + 1#64 + 5#64 = base + 6#64 by bv_omega] using hmovImm) (by sep_perm) ?_
  -- Step 3: movq %rdi, %rbx
  let rb3 := rb2.writeReg64 .rbx (rb2.readReg64 .rdi)
  have hmovRbx := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 6#64)
    (bs := [0x48#8, 0x89#8, 0xfb#8]) (dst := .rbx) (src := .rdi) (rb := rb2) (hext _)
    (by decide) (by decide) (by decide)
  refine step_bind hcMovRbx (by simpa [rb3, show base + 6#64 + 3#64 = base + 9#64 by bv_omega] using hmovRbx) (by sep_perm) ?_
  -- Step 4: movq %rsi, %rdi
  let rb4 := rb3.writeReg64 .rdi (rb3.readReg64 .rsi)
  have hmovRdi := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 9#64)
    (bs := [0x48#8, 0x89#8, 0xf7#8]) (dst := .rdi) (src := .rsi) (rb := rb3) (hext _)
    (by decide) (by decide) (by decide)
  refine step_bind hcMovRdi (by simpa [rb4, show base + 9#64 + 3#64 = base + 12#64 by bv_omega] using hmovRdi) (by sep_perm) ?_
  -- Step 5: cmpq $7, %rsi
  have hrsi4 : rb4.readReg64 .rsi = rb.readReg64 .rsi := rfl
  have hdf4 : rb4.rflags.df = false := hdf
  let rb5 := { rb4 with rflags := (computeSub .Q64 (rb.readReg64 .rsi) 7#64 false false).2 }
  have hcmp := step_cmp_rsi_imm7 (cfg := cfg) (pc := base + 12#64) (rb := rb4) (hext _)
  rw [hrsi4, hdf4, show base + 12#64 + 4#64 = base + 16#64 by bv_omega] at hcmp
  refine step_bind hcCmp hcmp (by sep_perm) ?_
  -- Step 6: jbe +0x12 (taken to +0x24 since rsi ≤ 7)
  have hjbe := step_jcc_rel (cfg := cfg) (pc := base + 16#64) (disp := 0x12#64)
    (bs := [0x76#8, 0x12#8]) (cc := .be) (rb := rb5) (hext _) (by decide) (by decide) (by decide)
  have hcondBe : evalCond .be rb5.rflags = true := evalCond_be_of_cmp_le7 hle7
  simp only [hcondBe, ↓reduceIte] at hjbe
  rw [show BitVec.ofNat 64 ([0x76#8, 0x12#8] : List (BitVec 8)).length = 2#64 from rfl,
    show base + 16#64 + 2#64 + 0x12#64 = base + 0x24#64 by bv_omega] at hjbe
  refine step_bind hcJbe hjbe (by sep_perm) ?_
  -- Step 7: popq %rbx
  have hrsp5 : rb5.readReg64 .rsp = rsp - 8#64 := rfl
  let rb6 := (rb5.writeReg64 .rsp rsp).writeReg64 .rbx rbx0
  have hpop := step_pop_reg64 (cfg := cfg) (pc := base + 0x24#64) (bs := [0x5b#8])
    (dst := .rbx) (rb := rb5) (q := .full) (v := rbx0) (hext _) (by decide) (by decide) (by decide)
  dsimp only at hpop
  rw [hrsp5, show rsp - 8#64 + 8#64 = rsp by bv_omega,
    show BitVec.ofNat 64 ([0x5b#8] : List (BitVec 8)).length = 1#64 from rfl,
    show base + 0x24#64 + 1#64 = base + 0x25#64 by bv_omega] at hpop
  refine step_bind hcPop hpop (by sep_perm) ?_
  -- Reclaim pushed stack slot back into `stackBytes rsp cap`
  refine X86.Reaches.bupd_left
    (X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.stackBytes (rsp - 8#64) (cap - 8) ∗ X86.ptsToU64 (rsp - 8#64) .full rbx0) ∗ _)
      (X86.Entails.trans (X86.sepConj_mono_left _
        (X86.retSlot_pop_join (rsp := rsp) (retAddr := rbx0) h8cap hcap264)) (X86.bupd_frame_r _ _))) ?_
  -- Step 8: retq
  have hrsp6 : rb6.readReg64 .rsp = rsp := rfl
  have hret := step_ret (cfg := cfg) (pc := base + 0x25#64) (retAddr := retAddr) (rb := rb6) (q := .full) (hext _)
  rw [hrsp6] at hret
  refine X86.Reaches.conseq (by dsimp only [rsp, X86.retSlot]; sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame (X86.stackBytes rsp cap ∗ tlsRes none ∗ x86V4Arch.ditInv .erased)
      (step_with_code hcRet hret))
  have hpres : SysvPreserved sysv6Cc rb (rb6.writeReg64 .rsp (rsp + 8#64)) := by
    refine sysvPreserved_of_same_calleeSaved rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hdf]; rfl
    · simp [rb6, rbx0, X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set]
    all_goals rfl
  have hrets : readCallConvRets sysv6Cc (rb6.writeReg64 .rsp (rsp + 8#64)) = [.int .w64 EINVAL] := by
    simp [readCallConvRets, sysv6Cc, mkX86Cc, x86LocEnv, rb6, rb5, rb4, rb3, rb2, rb1, EINVAL,
      X86Regs.writeReg64, X86Regs.writeReg32, X86Regs.readReg64, RegFile.get, RegFile.set]
  exact finish_fnSpec_post (PostFn := fun rbOut => ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 EINVAL]⌝)
    hpres (by
      refine X86.Entails.trans (by dsimp only [rsp, X86.retSlot]; sep_perm :
        _ ⊢ (⌜pc' = retAddr⌝ ∗ X86.regsOwn (rb6.writeReg64 .rsp (rsp + 8#64)) ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap) ∗
          (X86.codeAt base slice ∗ tlsRes none ∗ x86V4Arch.ditInv .erased)) ?_
      refine X86.sepConj_mono_left _ ?_
      refine X86.Entails.trans (X86.pure_sepConj_intro_right hrets X86.Entails.rfl) (by sep_perm))

end VerifiedLibraries.MallocngX86
