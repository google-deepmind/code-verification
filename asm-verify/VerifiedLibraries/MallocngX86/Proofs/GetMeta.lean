/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MallocngX86.Proofs.HeapInv
public import VerifiedLibraries.MallocngX86.Proofs.HeapOps
import ProofLib.X86.Sep.Tactics

/-!
# Shared `get_meta` Pure & Spatial Helpers (`VerifiedLibraries.MallocngX86.Proofs.GetMeta`)

Collects reusable pure arithmetic and `X86.SepProp` focusing lemmas shared by all x86-64
`mallocng` functions that inline `get_meta(p)` (`__malloc_allzerop`, `malloc_usable_size`,
`aligned_alloc`, `__libc_free`, `__libc_realloc`):
1. `UserAllocFacts`: complete pure invariant facts extracted from `Pure.MallocngStateInv`
   for a live `.userAlloc aid req offUnits` slot;
2. `packMetaFlags` byte/halfword/word extraction lemmas (`movzbl`, `movzwl`, `mov` at `meta + 0x20`);
3. In-band header byte splitting (`ptsTo_ibHeaderBytes_split`), `activeSlotPrefixSep` focus,
   slot end-canary extraction (`groupAt_focus_slot_and_end_canary`), and simultaneous
   `(MetaSlot, GroupAt, MetaAreaAt, secret)` focusing out of `MallocngHeapInv`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MallocngX86

open AtomSep (Dfrac VaGranularity)
open X86 X86.ObjLink
open VerifiedLibraries.Mallocng
open scoped X86.SepNotation

/-! ## 1. `packMetaFlags` & Byte-Slice Extraction Helpers -/

/-- Exact `0#64` / `1#64` return value computed by strong `__malloc_allzerop` for a live block in `g`. -/
@[expose] def allzeropGroupResult (g : Pure.GroupDesc) : BitVec 64 :=
  if g.sc = Pure.MMAP_SC ∨
      (g.lastIdx = 0 ∧ 0 < g.mapPages ∧ g.mapPages * 4096 - 16 < Pure.sizeClassStride g.sc) then
    1#64
  else
    0#64

theorem allzeropGroupResult_zero_or_one (g : Pure.GroupDesc) :
    allzeropGroupResult g = 0#64 ∨ allzeropGroupResult g = 1#64 := by
  unfold allzeropGroupResult; split <;> simp

private theorem testBit_lt_of_bound {n k i : Nat} (hn : n < 2 ^ k) (hi : k ≤ i) :
    n.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hi))

/-- Low 8 bits of `packMetaFlags` masked with `0x1f` equal `lastIdx`. -/
theorem packMetaFlags_lastIdx {lastIdx sc mapPages : Nat} {freeable : Bool}
    (hlast : lastIdx < 32) :
    (Pure.packMetaFlags lastIdx freeable sc mapPages).truncate 8 &&& 0x1f#8 =
      BitVec.ofNat 8 lastIdx := by
  unfold Pure.packMetaFlags
  apply BitVec.eq_of_getLsbD_eq
  intro i hi8
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
  by_cases hi5 : i < 5
  · have h31 : (31 : Nat).testBit i = true :=
      (by decide : ∀ j : Fin 5, (31 : Nat).testBit j.val = true) ⟨i, hi5⟩
    have hfr : (if freeable then 32#64 else 0#64).getLsbD i = false := by
      cases freeable
      · simp
      · simp only [↓reduceIte, BitVec.getLsbD_ofNat, show i < 64 by omega, decide_true, Bool.true_and]
        exact (by decide : ∀ j : Fin 5, (32 : Nat).testBit j.val = false) ⟨i, hi5⟩
    have hmod : lastIdx % 32 = lastIdx := Nat.mod_eq_of_lt hlast
    rw [hfr, h31, hmod]
    simp [hi8, show i < 64 by omega, show i < 6 by omega, show i < 12 by omega]
  · have h31 : (31 : Nat).testBit i = false := testBit_lt_of_bound (k := 5) (by decide) (by omega)
    have hl : lastIdx.testBit i = false := testBit_lt_of_bound (k := 5) (by omega) (by omega)
    rw [h31, hl]; simp

/-- `(packMetaFlags.truncate 16 >>> 6) &&& 0x3f` equals `sc` when `sc < 64`. -/
theorem packMetaFlags_sc {lastIdx sc mapPages : Nat} {freeable : Bool}
    (_hlast : lastIdx < 32) (hsc : sc < 64) :
    (((Pure.packMetaFlags lastIdx freeable sc mapPages).truncate 16) >>> 6) &&& 0x3f#16 =
      BitVec.ofNat 16 sc := by
  unfold Pure.packMetaFlags
  apply BitVec.eq_of_getLsbD_eq
  intro i hi16
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
  by_cases hi6 : i < 6
  · have h63 : (63 : Nat).testBit i = true :=
      (by decide : ∀ j : Fin 6, (63 : Nat).testBit j.val = true) ⟨i, hi6⟩
    have hl : (lastIdx % 32).testBit (6 + i) = false :=
      testBit_lt_of_bound (k := 5) (Nat.mod_lt _ (by decide)) (by omega)
    have hfr : (if freeable then 32#64 else 0#64).getLsbD (6 + i) = false := by
      cases freeable
      · simp
      · simp only [↓reduceIte, BitVec.getLsbD_ofNat, show 6 + i < 64 by omega, decide_true, Bool.true_and]
        exact testBit_lt_of_bound (k := 6) (by decide) (by omega)
    have hmod : sc % 64 = sc := Nat.mod_eq_of_lt hsc
    rw [hfr, h63, hl, hmod]
    simp [hi16, show 6 + i < 16 by omega, show 6 + i < 64 by omega,
      show ¬(6 + i < 6) by omega, show 6 + i < 12 by omega, show 6 + i - 6 = i by omega,
      show i < 64 by omega]
  · have h63 : (63 : Nat).testBit i = false := testBit_lt_of_bound (k := 6) (by decide) (by omega)
    have hs : sc.testBit i = false := testBit_lt_of_bound (k := 6) (by omega) (by omega)
    rw [h63, hs]; simp

/-- `packMetaFlags &&& 0xfffffffffffff000#64` equals `BitVec.ofNat 64 (mapPages * 4096)`. -/
theorem packMetaFlags_mapBytes {lastIdx sc mapPages : Nat} {freeable : Bool} :
    Pure.packMetaFlags lastIdx freeable sc mapPages &&& 0xfffffffffffff000#64 =
      BitVec.ofNat 64 (mapPages * 4096) := by
  unfold Pure.packMetaFlags
  apply BitVec.eq_of_getLsbD_eq
  intro i hi64
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
  by_cases hi12 : i < 12
  · have hmask : (0xfffffffffffff000 : Nat).testBit i = false :=
      (by decide : ∀ j : Fin 12, (0xfffffffffffff000 : Nat).testBit j.val = false) ⟨i, hi12⟩
    have hmul : (mapPages * 4096).testBit i = false := by
      rw [show (4096 : Nat) = 2 ^ 12 by decide, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      simp [show ¬(12 ≤ i) by omega]
    rw [hmask, hmul]; simp
  · have hmask : (0xfffffffffffff000 : Nat).testBit i = true :=
      (by decide : ∀ j : Fin 64, 12 ≤ j.val → (0xfffffffffffff000 : Nat).testBit j.val = true)
        ⟨i, hi64⟩ (by dsimp; omega)
    have hl : (lastIdx % 32).testBit i = false :=
      testBit_lt_of_bound (k := 5) (Nat.mod_lt _ (by decide)) (by omega)
    have hfr : (if freeable then 32#64 else 0#64).getLsbD i = false := by
      cases freeable
      · simp
      · simp only [↓reduceIte, BitVec.getLsbD_ofNat, hi64, decide_true, Bool.true_and]
        exact testBit_lt_of_bound (k := 6) (by decide) (by omega)
    have hsc_b : (sc % 64).testBit (i - 6) = false :=
      testBit_lt_of_bound (k := 6) (Nat.mod_lt _ (by decide)) (by omega)
    have hmul : (mapPages * 4096).testBit i = mapPages.testBit (i - 12) := by
      rw [show (4096 : Nat) = 2 ^ 12 by decide, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      simp [show 12 ≤ i by omega]
    rw [hfr, hmask, hl, hsc_b, hmul]
    simp [hi64, hi12, show ¬(i < 6) by omega, show i - 12 < 64 by omega]

/-- Low 8 bits of `leBytes64 v` equal `[v.truncate 8]`. -/
theorem ptsToU64_split_lo8 (addr : BitVec 64) (q : Dfrac) (v : BitVec 64) :
    X86.ptsToU64 addr q v =
      (X86.ptsToU8 addr q (v.truncate 8) ∗
       X86.ptsTo (addr + 1#64) q ((AsmCore.leBytes64 v).drop 1)) := by
  unfold X86.ptsToU64 X86.ptsToU8
  have h0 : BitVec.extractLsb' 0 8 v = v.truncate 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i
    simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  have hhd : AsmCore.leBytes64 v = [v.truncate 8] ++ (AsmCore.leBytes64 v).drop 1 := by
    simp [AsmCore.leBytes64, h0]
  rw [hhd, X86.ptsTo_append (by simp [AsmCore.leBytes64])]
  rfl

/-- Low 16 bits of `leBytes64 v` equal `leBytes16 (v.truncate 16)`. -/
theorem ptsToU64_split_lo16 (addr : BitVec 64) (q : Dfrac) (v : BitVec 64) :
    X86.ptsToU64 addr q v =
      (X86.ptsToU16 addr q (v.truncate 16) ∗
       X86.ptsTo (addr + 2#64) q ((AsmCore.leBytes64 v).drop 2)) := by
  unfold X86.ptsToU64 X86.ptsToU16
  have h0 : BitVec.extractLsb' 0 8 (v.truncate 16) = BitVec.extractLsb' 0 8 v := by
    apply BitVec.eq_of_getLsbD_eq; intro i
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
    by_cases hi : i < 8 <;> simp [hi, show i < 8 → i < 16 by omega]
  have h1 : BitVec.extractLsb' 8 8 (v.truncate 16) = BitVec.extractLsb' 8 8 v := by
    apply BitVec.eq_of_getLsbD_eq; intro i
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
    by_cases hi : i < 8 <;> simp [hi, show i < 8 → 8 + i < 16 by omega]
  have hhd : AsmCore.leBytes64 v =
      AsmCore.leBytes16 (v.truncate 16) ++ (AsmCore.leBytes64 v).drop 2 := by
    simp [AsmCore.leBytes64, AsmCore.leBytes16, h0, h1]
  rw [hhd, X86.ptsTo_append (by simp [AsmCore.leBytes64, AsmCore.leBytes16])]
  rfl

/-- Split the 4-byte in-band header `Pure.ibHeaderBytes idx remSlack offset16` at `p - 4` into
    `u8` at `p - 4` (`0#8`), `u8` at `p - 3` (`ibHdrByte`), and `u16` at `p - 2` (`offset16`). -/
theorem ptsTo_ibHeaderBytes_split (p : BitVec 64) (idx remSlack offset16 : Nat) :
    X86.ptsTo (p - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) =
      (X86.ptsToU8 (p - 4#64) .full 0#8 ∗
       X86.ptsToU8 (p - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
       X86.ptsToU16 (p - 2#64) .full (BitVec.ofNat 16 offset16)) := by
  unfold Pure.ibHeaderBytes X86.ptsToU8 X86.ptsToU16
  have h1 : ([0#8, Pure.ibHdrByte idx remSlack] ++ Arm64.leBytes16 (BitVec.ofNat 16 offset16)) =
      [0#8] ++ ([Pure.ibHdrByte idx remSlack] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offset16)) := rfl
  rw [h1, X86.ptsTo_append (by simp [AsmCore.leBytes16])]
  rw [X86.ptsTo_append (by simp [AsmCore.leBytes16])]
  have ha1 : (p - 4#64) + BitVec.ofNat 64 [0#8].length = p - 3#64 := by
    simp only [List.length_cons, List.length_nil]; bv_omega
  have ha2 : (p - 3#64) + BitVec.ofNat 64 [Pure.ibHdrByte idx remSlack].length = p - 2#64 := by
    simp only [List.length_cons, List.length_nil]; bv_omega
  rw [ha1, ha2]

/-- Extract `X86.ptsTo (p - 4#64) .full (Pure.ibHeaderBytes idx remSlack (baseOffUnits + offUnits))`
    from `activeSlotPrefixSep slot idx remSlack baseOffUnits offUnits`, returning an exact
    re-assembly frame. -/
theorem activeSlotPrefixSep_focus_ibHdr (slot : BitVec 64) (idx remSlack baseOffUnits offUnits : Nat) :
    let p := slot + BitVec.ofNat 64 (Pure.UNIT * offUnits)
    activeSlotPrefixSep slot idx remSlack baseOffUnits offUnits =
      (X86.ptsTo (p - 4#64) .full (Pure.ibHeaderBytes idx remSlack (baseOffUnits + offUnits)) ∗
       if offUnits == 0 then X86.emp
       else X86.ptsTo (slot - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
            X86.ptsToUninit slot (Pure.UNIT * offUnits - 4)) := by
  intro p
  unfold activeSlotPrefixSep
  by_cases h0 : offUnits = 0
  · subst h0
    have hp : p = slot := by simp [p, Pure.UNIT]
    simp only [beq_self_eq_true, ↓reduceIte, hp, X86.sepConj_emp]
  · have hne : (offUnits == 0) = false := beq_false_of_ne h0
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    sep_perm

private theorem ptsTo_cons_zero (addr : BitVec 64) (rest : List (BitVec 8))
    (hbound : 1 + rest.length ≤ 2 ^ 64) :
    X86.ptsTo addr .full (0#8 :: rest) =
      (X86.ptsToU8 addr .full 0#8 ∗ X86.ptsTo (addr + 1#64) .full rest) := by
  have hsp : (0#8 :: rest) = [0#8] ++ rest := rfl
  rw [hsp, X86.ptsTo_append (by simp; omega)]
  rfl

/-- Every `SlotAt g idx sl` exposes `X86.ptsToU8 (g.slotAddr idx - 4#64) .full 0#8` as its leading
    canary byte (used as the end-canary for slot `idx - 1` when `idx > 0`). -/
theorem slotAt_focus_lead_zero (g : Pure.GroupDesc) (idx : Nat) (sl : Pure.SlotStatus) :
    ∃ F : X86.SepProp,
      SlotAt g idx sl = (X86.ptsToU8 (g.slotAddr idx - 4#64) .full 0#8 ∗ F) := by
  cases sl with
  | free hdr =>
    cases hdr with
    | none =>
      exact ⟨X86.ptsToUninit (g.slotAddr idx - 3#64) (g.stride - 1), rfl⟩
    | some pair =>
      rcases pair with ⟨b3, off16⟩
      unfold SlotAt; dsimp only
      rw [show ([0#8, b3] ++ AsmCore.leBytes16 off16) = 0#8 :: (b3 :: AsmCore.leBytes16 off16) from rfl,
        ptsTo_cons_zero _ _ (by simp [AsmCore.leBytes16])]
      exact ⟨X86.ptsTo (g.slotAddr idx - 4#64 + 1#64) .full (b3 :: AsmCore.leBytes16 off16) ∗
             X86.ptsToUninit (g.slotAddr idx) (g.stride - 4), by sep_perm⟩
  | userAlloc aid req offUnits =>
    unfold SlotAt activeSlotPrefixSep; dsimp only
    by_cases h0 : offUnits = 0
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte]
      unfold Pure.ibHeaderBytes
      rw [show ([0#8, Pure.ibHdrByte idx ((g.stride - Pure.IB) - (Pure.UNIT * 0 + req))] ++
            Arm64.leBytes16 (BitVec.ofNat 16 (idx * (g.stride / 16) + 0))) =
            0#8 :: (Pure.ibHdrByte idx ((g.stride - Pure.IB) - (Pure.UNIT * 0 + req)) ::
            Arm64.leBytes16 (BitVec.ofNat 16 (idx * (g.stride / 16) + 0))) from rfl,
        ptsTo_cons_zero _ _ (by simp [Arm64.leBytes16, AsmCore.leBytes16])]
      exact ⟨_, by rw [X86.sepConj_assoc]⟩
    · have hne : (offUnits == 0) = false := beq_false_of_ne h0
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [show ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) =
            0#8 :: (0xe0#8 :: AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) from rfl,
        ptsTo_cons_zero _ _ (by simp [AsmCore.leBytes16])]
      exact ⟨_, by rw [X86.sepConj_assoc, X86.sepConj_assoc, X86.sepConj_assoc]⟩
  | nestedGroup cgid preq offUnits =>
    unfold SlotAt nestedSlotPrefixSep; dsimp only
    by_cases h0 : offUnits = 0
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [show ([0#8, BitVec.ofNat 8 (idx % 32) ||| 0xc0#8] ++
            AsmCore.leBytes16 (BitVec.ofNat 16 (idx * (g.stride / 16) + 0))) =
            0#8 :: ((BitVec.ofNat 8 (idx % 32) ||| 0xc0#8) ::
            AsmCore.leBytes16 (BitVec.ofNat 16 (idx * (g.stride / 16) + 0))) from rfl,
        ptsTo_cons_zero _ _ (by simp [AsmCore.leBytes16])]
      exact ⟨_, by rw [X86.sepConj_assoc]⟩
    · have hne : (offUnits == 0) = false := beq_false_of_ne h0
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [show ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) =
            0#8 :: (0xe0#8 :: AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) from rfl,
        ptsTo_cons_zero _ _ (by simp [AsmCore.leBytes16])]
      exact ⟨_, by rw [X86.sepConj_assoc, X86.sepConj_assoc, X86.sepConj_assoc]⟩

private theorem activeSlotSuffixSep_focus_lead_zero (pEnd slotEnd : BitVec 64) {remSlack : Nat}
    (hpos : 0 < remSlack) (hend : pEnd + BitVec.ofNat 64 remSlack = slotEnd) :
    ∃ F : X86.SepProp,
      activeSlotSuffixSep pEnd slotEnd remSlack = (X86.ptsToU8 pEnd .full 0#8 ∗ F) := by
  unfold activeSlotSuffixSep
  have hne0 : (remSlack == 0) = false := beq_false_of_ne (by omega)
  simp only [hne0, Bool.false_eq_true, ↓reduceIte]
  by_cases h4 : remSlack ≤ 4
  · simp only [h4, ↓reduceIte]; exact ⟨_, rfl⟩
  · simp only [h4, ↓reduceIte]
    by_cases h5 : remSlack = 5
    · subst h5
      simp only [beq_self_eq_true, ↓reduceIte]
      have haddr : slotEnd - 5#64 = pEnd := by rw [← hend]; bv_omega
      rw [haddr, show ([0#8] ++ AsmCore.leBytes32 5#32) = 0#8 :: AsmCore.leBytes32 5#32 from rfl,
        ptsTo_cons_zero _ _ (by simp [AsmCore.leBytes32])]
      exact ⟨_, rfl⟩
    · have hne5 : (remSlack == 5) = false := beq_false_of_ne h5
      simp only [hne5, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl⟩

private theorem mem_eraseAt_of_ne {α : Type} {xs : List α} {i j : Nat}
    (hi : i < xs.length) (hne : i ≠ j) :
    xs[i]'hi ∈ (xs.take j ++ xs.drop (j + 1)) := by
  by_cases hlt : i < j
  · refine List.mem_append_left _ ?_
    have ht : i < (xs.take j).length := by simp [List.length_take]; omega
    have hg : (xs.take j)[i]'ht = xs[i]'hi := by simp [List.getElem_take]
    rw [← hg]; exact List.getElem_mem ht
  · refine List.mem_append_right _ ?_
    have hd : i - (j + 1) < (xs.drop (j + 1)).length := by simp [List.length_drop]; omega
    have hg : (xs.drop (j + 1))[i - (j + 1)]'hd = xs[i]'hi := by
      simp [List.getElem_drop, show j + 1 + (i - (j + 1)) = i by omega]
    rw [← hg]; exact List.getElem_mem hd

private theorem nodup_map_getElem_inj {α β : Type} {f : α → β} {xs : List α}
    (hnd : (xs.map f).Nodup) {i j : Nat} (hi : i < xs.length) (hj : j < xs.length)
    (heq : f (xs[i]'hi) = f (xs[j]'hj)) : i = j := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases i <;> cases j
    · rfl
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
      exact False.elim (hnd.1 (heq ▸ List.mem_map_of_mem (List.getElem_mem (Nat.lt_of_succ_lt_succ hj))))
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
      exact False.elim (hnd.1 (heq.symm ▸ List.mem_map_of_mem (List.getElem_mem (Nat.lt_of_succ_lt_succ hi))))
    · exact congrArg Nat.succ (ih hnd.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

private theorem bv64_add_ofNat_add (a : BitVec 64) (m n : Nat) :
    (a + BitVec.ofNat 64 m) + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem slotEndCanary_aux {vm : X86VmResources} {vg : VaGranularity} (fuel : Nat)
    {st : Pure.MallocngState} (hinv : Pure.MallocngStateInv st) :
    ∀ {g : Pure.GroupDesc} {idx : Nat} (gs : List Pure.GroupDesc),
      g ∈ st.groups → 48 - g.sc ≤ fuel → idx < g.slots.length →
      (∀ h ∈ st.groups, g.sc < h.sc → h ∈ gs) →
      ∃ Rest : X86.SepProp,
        (sepList (fun p : Pure.SlotStatus × Nat => SlotAt g p.2 p.1)
           (g.slots.zipIdx.take idx ++ g.slots.zipIdx.drop (idx + 1)) ∗
         (if 0 < g.mapPages then
            X86.ptsToU8 (g.slotEndAddr g.lastIdx) .full 0#8 ∗
            X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + (g.lastIdx + 1) * g.stride))
              (g.physBytes - (13 + (g.lastIdx + 1) * g.stride)) ∗
            vm.anonRange g.groupAddr g.physBytes ∗
            vm.vmaTokenAt vg g.groupAddr g.physBytes
          else if 12 + (g.lastIdx + 1) * g.stride < g.nestedBytes then
            X86.ptsToU8 (g.slotEndAddr g.lastIdx) .full 0#8 ∗
            X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + (g.lastIdx + 1) * g.stride))
              (g.nestedBytes - (13 + (g.lastIdx + 1) * g.stride))
          else X86.emp) ∗
         sepList (GroupAt vm vg) gs) =
        (X86.ptsToU8 (g.slotEndAddr idx) .full 0#8 ∗ Rest) := by
  induction fuel with
  | zero =>
    intro g idx gs hg_mem hfuel hidx _hgs
    have hgw := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g hg_mem
    rcases hgw.2.2.2.2.2.2.2.2.1 with hsc48 | hsc63
    · omega
    · have ⟨hlast0, hmap_pos, _⟩ := hgw.2.2.2.2.2.2.2.2.2.1 hsc63
      have hsl_len := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have h0 : idx = 0 := by omega
      subst h0
      simp only [hmap_pos, ↓reduceIte, hlast0]
      exact ⟨_, by sep_perm⟩
  | succ fuel ih =>
    intro g idx gs hg_mem hfuel hidx hgs
    have hgw := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g hg_mem
    have hsl_len := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases hnext : idx + 1 < g.slots.length
    · have hz_next : idx + 1 < g.slots.zipIdx.length := by simp [hnext]
      have hmem_er := mem_eraseAt_of_ne hz_next (by omega : idx + 1 ≠ idx)
      rw [show g.slots.zipIdx[idx + 1]'hz_next = (g.slots[idx + 1]'hnext, idx + 1) by
        simp [List.getElem_zipIdx]] at hmem_er
      obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmem_er
      rw [sepList_extract (fun p : Pure.SlotStatus × Nat => SlotAt g p.2 p.1)
            (g.slots.zipIdx.take idx ++ g.slots.zipIdx.drop (idx + 1)) k hk, hkeq]
      dsimp only
      obtain ⟨RestSlot, hsl0⟩ := slotAt_focus_lead_zero g (idx + 1) (g.slots[idx + 1]'hnext)
      have haddr : g.slotAddr (idx + 1) - 4#64 = g.slotEndAddr idx := by
        unfold Pure.GroupDesc.slotAddr Pure.GroupDesc.slotEndAddr
        have hmul : (idx + 1) * g.stride = idx * g.stride + g.stride := by
          rw [Nat.add_mul, Nat.one_mul]
        rw [hmul, BitVec.ofNat_add]; bv_omega
      rw [hsl0, haddr]
      exact ⟨_, by sep_perm⟩
    · have hlast_eq : idx = g.lastIdx := by omega
      subst hlast_eq
      by_cases hmap : 0 < g.mapPages
      · simp only [hmap, ↓reduceIte]; exact ⟨_, by sep_perm⟩
      · have hmap0 : g.mapPages = 0 := by omega
        by_cases htail : 12 + (g.lastIdx + 1) * g.stride < g.nestedBytes
        · simp only [hmap, ↓reduceIte, htail]; exact ⟨_, by sep_perm⟩
        · have hnb_eq : g.nestedBytes = 12 + (g.lastIdx + 1) * g.stride := by
            have := (hgw.2.2.2.2.2.2.2.2.2.2.2.2.1 hmap0).2.1; omega
          cases hps : g.parentSlot with
          | none => have := hgw.2.2.2.2.2.2.2.2.2.2.1.mp hps; omega
          | some pair =>
            rcases pair with ⟨pid, pidx⟩
            obtain ⟨pg, hpg_mem, _hpid, hpidx, preq, poff, hpslot⟩ :=
              hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g hg_mem pid pidx hps
            have hpgw := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pg hpg_mem
            have hpw_idx := hpgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 pidx hpidx
            rw [hpslot] at hpw_idx
            obtain ⟨_, _, _, hp_fit, cg, hcg_mem, hcg_id, hcg_sc, _, _, _, hcg_addr, hpreq⟩ := hpw_idx
            obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem hg_mem
            obtain ⟨i2, hi2, hcg_eq⟩ := List.getElem_of_mem hcg_mem
            have hi_eq := nodup_map_getElem_inj
              hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hi2 hi1 (by rw [hcg_eq, hcg_id])
            subst hi_eq; subst hcg_eq
            let g := st.groups[i2]'hi2
            obtain ⟨pPos, hpPos, hpPos_eq⟩ := List.getElem_of_mem (hgs pg hpg_mem hcg_sc)
            rw [sepList_extract (GroupAt vm vg) gs pPos hpPos, hpPos_eq,
              groupAt_extract_slot hpidx, hpslot]
            have hpEnd_eq : pg.slotAddr pidx + BitVec.ofNat 64 (Pure.UNIT * poff + preq) =
                g.slotEndAddr g.lastIdx := by
              unfold Pure.GroupDesc.slotEndAddr Pure.UNIT
              rw [hcg_addr, hpreq, hnb_eq, ← bv64_add_ofNat_add]
            let premSlack := (pg.stride - Pure.IB) - (Pure.UNIT * poff + preq)
            have hm_pg : (pidx + 1) * pg.stride = pidx * pg.stride + pg.stride := by
              rw [Nat.add_mul, Nat.one_mul]
            by_cases hrem : 0 < premSlack
            · have hpEnd_slack : (pg.slotAddr pidx + BitVec.ofNat 64 (Pure.UNIT * poff + preq)) +
                  BitVec.ofNat 64 premSlack = pg.slotEndAddr pidx := by
                unfold Pure.GroupDesc.slotAddr Pure.GroupDesc.slotEndAddr Pure.UNIT
                rw [bv64_add_ofNat_add, bv64_add_ofNat_add]; congr 2
                dsimp only [premSlack, Pure.IB, Pure.UNIT] at *; omega
              obtain ⟨RestSuf, hsuf0⟩ :=
                activeSlotSuffixSep_focus_lead_zero _ (pg.slotEndAddr pidx) hrem hpEnd_slack
              have hsl_pg : SlotAt pg pidx (.nestedGroup g.groupId preq poff) =
                  (nestedSlotPrefixSep (pg.slotAddr pidx) pidx (pidx * (pg.stride / 16)) poff ∗
                   activeSlotSuffixSep (pg.slotAddr pidx + BitVec.ofNat 64 (Pure.UNIT * poff + preq))
                     (pg.slotEndAddr pidx) premSlack) := rfl
              rw [hsl_pg, hsuf0, hpEnd_eq]
              exact ⟨_, by sep_perm⟩
            · have hslEnd_eq : g.slotEndAddr g.lastIdx = pg.slotEndAddr pidx := by
                rw [← hpEnd_eq]; unfold Pure.GroupDesc.slotAddr Pure.GroupDesc.slotEndAddr Pure.UNIT
                rw [bv64_add_ofNat_add]; congr 2
                dsimp only [premSlack, Pure.IB, Pure.UNIT] at *; omega
              have hgs' : ∀ h ∈ st.groups, pg.sc < h.sc → h ∈ (gs.take pPos ++ gs.drop (pPos + 1)) :=
                fun h hh_mem hh_sc => by
                  obtain ⟨kh, hkh, rfl⟩ := List.getElem_of_mem (hgs h hh_mem (by omega))
                  exact mem_eraseAt_of_ne hkh (by intro hkeq; subst hkeq; rw [hpPos_eq] at hh_sc; omega)
              obtain ⟨RestIH, hih⟩ := ih (gs.take pPos ++ gs.drop (pPos + 1)) hpg_mem (by omega) hpidx hgs'
              have hReorder :
                  (sepList (fun p : Pure.SlotStatus × Nat => SlotAt g p.2 p.1)
                     (g.slots.zipIdx.take g.lastIdx ++ g.slots.zipIdx.drop (g.lastIdx + 1)) ∗
                   (if 0 < g.mapPages then
                      X86.ptsToU8 (g.slotEndAddr g.lastIdx) .full 0#8 ∗
                      X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + (g.lastIdx + 1) * g.stride))
                        (g.physBytes - (13 + (g.lastIdx + 1) * g.stride)) ∗
                      vm.anonRange g.groupAddr g.physBytes ∗
                      vm.vmaTokenAt vg g.groupAddr g.physBytes
                    else if 12 + (g.lastIdx + 1) * g.stride < g.nestedBytes then
                      X86.ptsToU8 (g.slotEndAddr g.lastIdx) .full 0#8 ∗
                      X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + (g.lastIdx + 1) * g.stride))
                        (g.nestedBytes - (13 + (g.lastIdx + 1) * g.stride))
                    else X86.emp) ∗
                   ((SlotAt pg pidx (.nestedGroup g.groupId preq poff) ∗
                     (X86.ptsToU64 pg.groupAddr .full pg.metaAddr ∗
                      GroupActiveIdxAt pg ∗
                      X86.ptsToUninit (pg.groupAddr + 9#64) 3 ∗
                      sepList (fun p : Pure.SlotStatus × Nat => SlotAt pg p.2 p.1)
                        (pg.slots.zipIdx.take pidx ++ pg.slots.zipIdx.drop (pidx + 1)) ∗
                      (if 0 < pg.mapPages then
                         X86.ptsToU8 (pg.slotEndAddr pg.lastIdx) .full 0#8 ∗
                         X86.ptsToUninit (pg.groupAddr + BitVec.ofNat 64 (13 + (pg.lastIdx + 1) * pg.stride))
                           (pg.physBytes - (13 + (pg.lastIdx + 1) * pg.stride)) ∗
                         vm.anonRange pg.groupAddr pg.physBytes ∗
                         vm.vmaTokenAt vg pg.groupAddr pg.physBytes
                       else if 12 + (pg.lastIdx + 1) * pg.stride < pg.nestedBytes then
                         X86.ptsToU8 (pg.slotEndAddr pg.lastIdx) .full 0#8 ∗
                         X86.ptsToUninit (pg.groupAddr + BitVec.ofNat 64 (13 + (pg.lastIdx + 1) * pg.stride))
                           (pg.nestedBytes - (13 + (pg.lastIdx + 1) * pg.stride))
                       else X86.emp))) ∗
                    sepList (GroupAt vm vg) (gs.take pPos ++ gs.drop (pPos + 1)))) =
                  ((sepList (fun p : Pure.SlotStatus × Nat => SlotAt pg p.2 p.1)
                      (pg.slots.zipIdx.take pidx ++ pg.slots.zipIdx.drop (pidx + 1)) ∗
                    (if 0 < pg.mapPages then
                       X86.ptsToU8 (pg.slotEndAddr pg.lastIdx) .full 0#8 ∗
                       X86.ptsToUninit (pg.groupAddr + BitVec.ofNat 64 (13 + (pg.lastIdx + 1) * pg.stride))
                         (pg.physBytes - (13 + (pg.lastIdx + 1) * pg.stride)) ∗
                       vm.anonRange pg.groupAddr pg.physBytes ∗
                       vm.vmaTokenAt vg pg.groupAddr pg.physBytes
                     else if 12 + (pg.lastIdx + 1) * pg.stride < pg.nestedBytes then
                       X86.ptsToU8 (pg.slotEndAddr pg.lastIdx) .full 0#8 ∗
                       X86.ptsToUninit (pg.groupAddr + BitVec.ofNat 64 (13 + (pg.lastIdx + 1) * pg.stride))
                         (pg.nestedBytes - (13 + (pg.lastIdx + 1) * pg.stride))
                     else X86.emp) ∗
                    sepList (GroupAt vm vg) (gs.take pPos ++ gs.drop (pPos + 1))) ∗
                   (sepList (fun p : Pure.SlotStatus × Nat => SlotAt g p.2 p.1)
                      (g.slots.zipIdx.take g.lastIdx ++ g.slots.zipIdx.drop (g.lastIdx + 1)) ∗
                    (if 0 < g.mapPages then
                       X86.ptsToU8 (g.slotEndAddr g.lastIdx) .full 0#8 ∗
                       X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + (g.lastIdx + 1) * g.stride))
                         (g.physBytes - (13 + (g.lastIdx + 1) * g.stride)) ∗
                       vm.anonRange g.groupAddr g.physBytes ∗
                       vm.vmaTokenAt vg g.groupAddr g.physBytes
                     else if 12 + (g.lastIdx + 1) * g.stride < g.nestedBytes then
                       X86.ptsToU8 (g.slotEndAddr g.lastIdx) .full 0#8 ∗
                       X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + (g.lastIdx + 1) * g.stride))
                         (g.nestedBytes - (13 + (g.lastIdx + 1) * g.stride))
                     else X86.emp) ∗
                    SlotAt pg pidx (.nestedGroup g.groupId preq poff) ∗
                    X86.ptsToU64 pg.groupAddr .full pg.metaAddr ∗
                    GroupActiveIdxAt pg ∗
                    X86.ptsToUninit (pg.groupAddr + 9#64) 3)) := by
                sep_perm
              rw [hReorder, hih, ← hslEnd_eq]
              exact ⟨_, by sep_perm⟩

/-- Extract the end-canary byte `X86.ptsToU8 (g.slotEndAddr idx) .full 0#8` for slot `idx` of
    `g := st.groups[gPos]` from the remaining slots + tail of `g` and all other live groups
    `st.groups.take gPos ++ st.groups.drop (gPos + 1)` (handling exact-fit nested groups by
    walking up the nesting chain in `st.groups`). -/
theorem slotEndCanary_extract {vm : X86VmResources} {vg : VaGranularity}
    {st : Pure.MallocngState} {gPos idx : Nat}
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length) :
    let g := st.groups[gPos]'hgPos
    ∃ Rest : X86.SepProp,
      (sepList (fun p : Pure.SlotStatus × Nat => SlotAt g p.2 p.1)
         (g.slots.zipIdx.take idx ++ g.slots.zipIdx.drop (idx + 1)) ∗
       (if 0 < g.mapPages then
          X86.ptsToU8 (g.slotEndAddr g.lastIdx) .full 0#8 ∗
          X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + (g.lastIdx + 1) * g.stride))
            (g.physBytes - (13 + (g.lastIdx + 1) * g.stride)) ∗
          vm.anonRange g.groupAddr g.physBytes ∗
          vm.vmaTokenAt vg g.groupAddr g.physBytes
        else if 12 + (g.lastIdx + 1) * g.stride < g.nestedBytes then
          X86.ptsToU8 (g.slotEndAddr g.lastIdx) .full 0#8 ∗
          X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + (g.lastIdx + 1) * g.stride))
            (g.nestedBytes - (13 + (g.lastIdx + 1) * g.stride))
        else X86.emp) ∗
       sepList (GroupAt vm vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1))) =
      (X86.ptsToU8 (g.slotEndAddr idx) .full 0#8 ∗ Rest) := by
  refine slotEndCanary_aux (48 - (st.groups[gPos]'hgPos).sc) hinv
    (st.groups.take gPos ++ st.groups.drop (gPos + 1))
    (List.getElem_mem hgPos) (Nat.le_refl _) hidx fun h hh_mem hh_sc => ?_
  obtain ⟨kh, hkh, rfl⟩ := List.getElem_of_mem hh_mem
  exact mem_eraseAt_of_ne hkh (by intro hkeq; subst hkeq; omega)

/-! ## 2. Pure `UserAllocFacts` & Simultaneous `MallocngHeapInv` Focusing -/

/-- Bundled pure `get_meta` arithmetic & invariant consequences (`Prop`) for a live
    `.userAlloc aid req offUnits` slot at `(gPos, idx)` with meta-area index `ai`. -/
structure UserAllocFacts (st : Pure.MallocngState) (gPos idx aid req offUnits ai : Nat) : Prop where
  hgPos : gPos < st.groups.length
  hidx : idx < (st.groups[gPos]'hgPos).slots.length
  hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc aid req offUnits
  gWf : Pure.GroupWf st (st.groups[gPos]'hgPos)
  hai : ai < st.metaAreas.length
  hma_align : (st.metaAreas[ai]'hai).base.toNat % 4096 = 0
  hma_carved : (st.metaAreas[ai]'hai).carvedSlots ≤ Pure.META_AREA_NSLOTS
  hmeta_mask : (st.groups[gPos]'hgPos).metaAddr &&& 0xfffffffffffff000#64 =
    (st.metaAreas[ai]'hai).base
  hgroup_align : (st.groups[gPos]'hgPos).groupAddr.toNat % 16 = 0
  hstride_mod16 : (st.groups[gPos]'hgPos).stride % 16 = 0
  hstride_lt : (st.groups[gPos]'hgPos).sc < 48 → (st.groups[gPos]'hgPos).stride < 2 ^ 31
  hlast_lt : (st.groups[gPos]'hgPos).lastIdx < 32
  hslots_len : (st.groups[gPos]'hgPos).slots.length = (st.groups[gPos]'hgPos).lastIdx + 1
  hidx_le : idx ≤ (st.groups[gPos]'hgPos).lastIdx
  hidx_lt32 : idx < 32
  havail_false : (st.groups[gPos]'hgPos).availMask.getLsbD idx = false
  hfreed_false : (st.groups[gPos]'hgPos).freedMask.getLsbD idx = false
  hsc_cases : (st.groups[gPos]'hgPos).sc < 48 ∨ (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC
  hmmap_shape : (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC →
    (st.groups[gPos]'hgPos).lastIdx = 0 ∧ 0 < (st.groups[gPos]'hgPos).mapPages ∧
    (st.groups[gPos]'hgPos).parentSlot = none
  hoff_mmap : (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC → offUnits ≤ 255
  hoff_slotted : (st.groups[gPos]'hgPos).sc < 48 → offUnits < Pure.sizeClassUnits (st.groups[gPos]'hgPos).sc
  hfit : 16 * offUnits + req + 4 ≤ (st.groups[gPos]'hgPos).stride
  htotalOff_le : idx * ((st.groups[gPos]'hgPos).stride / 16) + offUnits ≤ 0xffff
  hmap_bound : 0 < (st.groups[gPos]'hgPos).mapPages →
    16 + ((st.groups[gPos]'hgPos).lastIdx + 1) * (st.groups[gPos]'hgPos).stride ≤
      (st.groups[gPos]'hgPos).mapPages * 4096 ∧
    (st.groups[gPos]'hgPos).mapPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT

private theorem page_mask_add_lt4096 (base : BitVec 64) (off : Nat)
    (halign : base.toNat % 4096 = 0) (hoff : off < 4096) :
    (base + BitVec.ofNat 64 off) &&& 0xfffffffffffff000#64 = base := by
  have hmod : base.toNat + off < 2 ^ 64 := by
    have hlt := base.isLt; omega
  apply BitVec.eq_of_toNat_eq
  have hadd : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt hmod]
  simp only [BitVec.toNat_and, hadd, BitVec.toNat_ofNat]
  have hand : ∀ x : Nat, x < 2 ^ 64 → (x &&& 0xfffffffffffff000) = (x / 4096) * 4096 := by
    intro x hx
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi12 : i < 12
    · have hmask : (0xfffffffffffff000 : Nat).testBit i = false := by
        match i, hi12 with
        | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
        | 4, _ => decide | 5, _ => decide | 6, _ => decide | 7, _ => decide
        | 8, _ => decide | 9, _ => decide | 10, _ => decide | 11, _ => decide
      have hr : ((x / 4096) * 4096).testBit i = false := by
        rw [show (4096 : Nat) = 2 ^ 12 by decide, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
        simp [show ¬(12 ≤ i) by omega]
      rw [hmask, Bool.and_false, hr]
    · by_cases hi64 : i < 64
      · have hmask : (0xfffffffffffff000 : Nat).testBit i = true := by
          have hEq : (0xfffffffffffff000 : Nat) = (2 ^ 52 - 1) <<< 12 := by decide
          rw [hEq, Nat.testBit_shiftLeft]
          simp only [show 12 ≤ i by omega, decide_true, Bool.true_and]
          rw [Nat.testBit_two_pow_sub_one]
          exact decide_eq_true (by omega)
        rw [hmask, Bool.and_true]
        rw [show (4096 : Nat) = 2 ^ 12 by decide, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
        simp only [show 12 ≤ i by omega, decide_true, Bool.true_and]
        rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, show 12 + (i - 12) = i by omega]
      · have hmask : (0xfffffffffffff000 : Nat).testBit i = false :=
          testBit_lt_of_bound (k := 64) (by decide) (by omega)
        have hr : ((x / 4096) * 4096).testBit i = false :=
          testBit_lt_of_bound (k := 64) (by omega) (by omega)
        rw [hmask, Bool.and_false, hr]
  rw [hand (base.toNat + off) hmod]
  have hdiv : (base.toNat + off) / 4096 = base.toNat / 4096 := by omega
  rw [hdiv]; omega

private theorem groupDesc_stride_mod16 {st : Pure.MallocngState} {g : Pure.GroupDesc}
    (hg : Pure.GroupWf st g) : g.stride % 16 = 0 := by
  unfold Pure.GroupDesc.stride Pure.groupStride
  rcases hg with ⟨_, _, _, _, _, _, _, _, hsc_cases, hmmap, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  by_cases h48 : g.sc < 48
  · simp only [h48, ↓reduceIte]
    by_cases h2 : (g.lastIdx == 0 && decide (0 < g.mapPages)) = true
    · simp only [h2, ↓reduceIte]
      have hmp : 0 < g.mapPages := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; exact h2.2
      omega
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      unfold Pure.sizeClassStride Pure.UNIT; omega
  · simp only [h48, ↓reduceIte]
    have h63 : g.sc = Pure.MMAP_SC := by rcases hsc_cases with h | h; exact absurd h h48; exact h
    have hmp := (hmmap h63).2.1
    omega

/-- Extract all pure `UserAllocFacts` for a live `.userAlloc` slot from `Pure.MallocngStateInv st`. -/
theorem extract_userAllocFacts {st : Pure.MallocngState} {gPos idx aid req offUnits : Nat}
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc aid req offUnits) :
    ∃ ai, UserAllocFacts st gPos idx aid req offUnits ai := by
  let g := st.groups[gPos]'hgPos
  have hgMem : g ∈ st.groups := List.getElem_mem hgPos
  have hinv_body := hinv
  rcases hinv_body with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hMaAll,
    _, _, _, _, _, hGrpAll, _, _, _, _⟩
  have gWf : Pure.GroupWf st g := hGrpAll g hgMem
  have hstride_lt : g.sc < 48 → g.stride < 2 ^ 31 := hinv.stride_lt_2pow31 g hgMem
  have hstride_mod16 : g.stride % 16 = 0 := groupDesc_stride_mod16 gWf
  rcases gWf with ⟨_, _, ⟨ma, hmaMem, k, hk, hmeta_eq⟩, _, hgrpAlign, hlast_lt, _, _, hsc_cases,
    hmmap_shape, _, hmp_pos, _, _, htot_or, _, hslots_len, _, _, _, _, _, _, hslot_all⟩
  obtain ⟨ai, hai, hma_eq⟩ := List.mem_iff_getElem.mp hmaMem
  have hma_props := hMaAll ma hmaMem
  rcases hma_props with ⟨_, hma_align, _, _, hma_carved⟩
  have hslot_spec := hslot_all idx hidx
  rw [hsl] at hslot_spec
  rcases hslot_spec with ⟨hbitFalse, _, ⟨hoff_mmap, hoff_slotted⟩, hfit, _, _⟩
  have hbitOr : (g.availMask ||| g.freedMask).getLsbD idx = false := by
    cases h1 : (g.availMask ||| g.freedMask).getLsbD idx <;> simp [h1] at hbitFalse ⊢
  have havail_false : g.availMask.getLsbD idx = false := by
    rw [BitVec.getLsbD_or] at hbitOr
    cases h1 : g.availMask.getLsbD idx <;> simp [h1] at hbitOr ⊢
  have hfreed_false : g.freedMask.getLsbD idx = false := by
    rw [BitVec.getLsbD_or] at hbitOr
    cases h1 : g.freedMask.getLsbD idx <;> simp [h1] at hbitOr ⊢
  have hidx_g : idx < g.slots.length := hidx
  have hidx_le : idx ≤ g.lastIdx := by omega
  have hidx_lt32 : idx < 32 := by omega
  have hmeta_mask : g.metaAddr &&& 0xfffffffffffff000#64 = ma.base := by
    rw [hmeta_eq]
    exact page_mask_add_lt4096 ma.base (24 + 40 * k) hma_align (by
      unfold Pure.META_AREA_NSLOTS at hma_carved; omega)
  have htotalOff_le : idx * (g.stride / 16) + offUnits ≤ 0xffff := by
    rcases htot_or with hmul | hlast0
    · have h16 : 16 * (idx * (g.stride / 16) + offUnits) < (g.lastIdx + 1) * g.stride := by
        have hmul_eq : 16 * (g.stride / 16) = g.stride := by omega
        have : 16 * (idx * (g.stride / 16) + offUnits) = idx * g.stride + 16 * offUnits := by
          rw [Nat.mul_add, Nat.mul_left_comm, hmul_eq]
        rw [this]
        have h1 : idx * g.stride + g.stride = (idx + 1) * g.stride := by rw [Nat.add_mul, Nat.one_mul]
        have h2 : (idx + 1) * g.stride ≤ (g.lastIdx + 1) * g.stride :=
          Nat.mul_le_mul_right g.stride (by omega)
        omega
      omega
    · have hidx0 : idx = 0 := by omega
      subst hidx0
      rcases hsc_cases with hsc48 | hsc63
      · have hu := Pure.sizeClassUnits_le hsc48
        have hoff := hoff_slotted hsc48
        omega
      · have hoff := hoff_mmap hsc63
        omega
  have hmap_bound : 0 < g.mapPages →
      16 + (g.lastIdx + 1) * g.stride ≤ g.mapPages * 4096 ∧
      g.mapPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT := fun hmp => by
    rcases hmp_pos hmp with ⟨_, _, _, h1, h2⟩
    exact ⟨h1, by omega⟩
  exact ⟨ai,
    { hgPos := hgPos
      hidx := hidx
      hsl := hsl
      gWf := hGrpAll g hgMem
      hai := hai
      hma_align := by simpa [hma_eq] using hma_align
      hma_carved := by simpa [hma_eq] using hma_carved
      hmeta_mask := by simpa [hma_eq] using hmeta_mask
      hgroup_align := hgrpAlign
      hstride_mod16 := hstride_mod16
      hstride_lt := hstride_lt
      hlast_lt := hlast_lt
      hslots_len := hslots_len
      hidx_le := hidx_le
      hidx_lt32 := hidx_lt32
      havail_false := havail_false
      hfreed_false := hfreed_false
      hsc_cases := hsc_cases
      hmmap_shape := hmmap_shape
      hoff_mmap := hoff_mmap
      hoff_slotted := hoff_slotted
      hfit := hfit
      htotalOff_le := htotalOff_le
      hmap_bound := hmap_bound }⟩

/-- User pointer `ptr = g.slotAddr idx + 16 * offUnits` is 16-byte aligned (`ptr &&& 0xf = 0`). -/
theorem userAllocFacts_ptr_align16 {st : Pure.MallocngState} {gPos idx aid req offUnits ai : Nat}
    (uf : UserAllocFacts st gPos idx aid req offUnits ai) :
    let g := st.groups[gPos]'uf.hgPos
    let ptr := g.slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits)
    ptr.toNat % 16 = 0 ∧ (ptr &&& 0xf#64) = 0#64 := by
  intro g ptr
  have hmod : ptr.toNat % 16 = 0 := by
    unfold ptr Pure.GroupDesc.slotAddr Pure.UNIT
    have h1 : g.groupAddr.toNat % 16 = 0 := uf.hgroup_align
    have h2 : g.stride % 16 = 0 := uf.hstride_mod16
    have hdvd : 16 ∣ 2 ^ 64 := by decide
    have hmod_pow : ∀ x : Nat, x % 2 ^ 64 % 16 = x % 16 := fun x =>
      Nat.mod_mod_of_dvd x hdvd
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [hmod_pow, Nat.add_mod, hmod_pow, Nat.add_mod, hmod_pow]
    have hm1 : (idx * g.stride) % 16 = 0 := by rw [Nat.mul_mod, h2, Nat.mul_zero]
    have hm2 : (16 * offUnits) % 16 = 0 := Nat.mul_mod_right 16 offUnits
    have hm3 : (16 + idx * g.stride) % 16 = 0 := by omega
    have hm4 : (g.groupAddr.toNat + (16 + idx * g.stride) % 2 ^ 64) % 16 = 0 := by
      rw [Nat.add_mod, hmod_pow, h1, hm3]
    rw [hm4, hm2]
  refine ⟨hmod, ?_⟩
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.and_two_pow_sub_one_eq_mod ptr.toNat 4]
  exact hmod

/-- Simultaneous focus of `MetaSlot g`, `GroupAt vm vg g`, `MetaAreaAt vm vg st.secret ma`,
    and `X86.ptsToU64 (ctxAddr) .full st.secret` from `MallocngHeapInv`, with an exact
    equality frame so read-only and read-write proofs restore `MallocngHeapInv` in one step. -/
theorem mallocngHeapInv_focus_getMeta {vm : X86VmResources} {vg : VaGranularity}
    {pl : LinkPlacement} {physAvail slotsAvail : Nat} {st : Pure.MallocngState}
    {gi ai : Nat} (hgi : gi < st.groups.length) (hai : ai < st.metaAreas.length) :
    let g := st.groups[gi]'hgi
    let ma := st.metaAreas[ai]'hai
    ∃ F : X86.SepProp,
      MallocngHeapInv vm vg pl physAvail slotsAvail st =
        (⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗
         X86.ptsToU64 (pl.atomAddr malloc_contextAtomId) .full st.secret ∗
         MetaSlot g ∗
         GroupAt vm vg g ∗
         X86.ptsToU64 ma.base .full st.secret ∗
         F) := by
  intro g ma
  unfold MallocngHeapInv AllocCtx MetaAreaAt
  rw [sepList_extract MetaSlot st.groups gi hgi,
    sepList_extract (GroupAt vm vg) st.groups gi hgi,
    sepList_extract (fun a => X86.ptsToU64 a.base .full st.secret ∗
      (if a.next == 0#64 then X86.ptsToUninit (a.base + 8#64) 8 else X86.ptsToU64 (a.base + 8#64) .full a.next) ∗
      X86.ptsToU32 (a.base + 16#64) .full (BitVec.ofNat 32 Pure.META_AREA_NSLOTS) ∗
      X86.ptsToUninit (a.base + 20#64) 4 ∗
      X86.ptsToUninit
        (a.base + BitVec.ofNat 64 (Pure.META_AREA_HDR_BYTES + Pure.META_STRIDE_BYTES * a.carvedSlots))
        (Pure.META_STRIDE_BYTES * (Pure.META_AREA_NSLOTS - a.carvedSlots)) ∗
      X86.ptsToUninit
        (a.base + BitVec.ofNat 64 (Pure.META_AREA_HDR_BYTES + Pure.META_STRIDE_BYTES * Pure.META_AREA_NSLOTS))
        Pure.META_AREA_TAIL_BYTES) st.metaAreas ai hai]
  have hctx0 : pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_SECRET =
      pl.atomAddr malloc_contextAtomId := by
    unfold Pure.CTX_OFF_SECRET; bv_omega
  rw [hctx0]
  refine ⟨X86.ptsToU32 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full
      (BitVec.ofNat 32 st.initDone) ∗
    X86.ptsToU32 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full
      (BitVec.ofNat 32 st.mmapCounter) ∗
    X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full
      (freeMetaHead st) ∗
    X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full
      st.availMeta ∗
    X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full
      (BitVec.ofNat 64 st.availMetaCount) ∗
    X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full
      (BitVec.ofNat 64 st.availMetaAreas) ∗
    X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full
      (BitVec.ofNat 64 st.metaAllocShift) ∗
    X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full
      st.metaAreaHead ∗
    X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full
      st.metaAreaTail ∗
    X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full
      st.availMetaAreaBrk ∗
    u64ArrayAt (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE)
      ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) ∗
    u64ArrayAt (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS)
      st.usageByClass ∗
    X86.ptsTo (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full
      st.unmapSeq ∗
    X86.ptsTo (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full
      st.bounces ∗
    X86.ptsToU8 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
    X86.ptsToUninit (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
    X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full
      st.ctxBrk ∗
    X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
    sepList MetaSlot (st.groups.take gi ++ st.groups.drop (gi + 1)) ∗
    sepList (GroupAt vm vg) (st.groups.take gi ++ st.groups.drop (gi + 1)) ∗
    (if ma.next == 0#64 then X86.ptsToUninit (ma.base + 8#64) 8 else X86.ptsToU64 (ma.base + 8#64) .full ma.next) ∗
    X86.ptsToU32 (ma.base + 16#64) .full (BitVec.ofNat 32 Pure.META_AREA_NSLOTS) ∗
    X86.ptsToUninit (ma.base + 20#64) 4 ∗
    X86.ptsToUninit
      (ma.base + BitVec.ofNat 64 (Pure.META_AREA_HDR_BYTES + Pure.META_STRIDE_BYTES * ma.carvedSlots))
      (Pure.META_STRIDE_BYTES * (Pure.META_AREA_NSLOTS - ma.carvedSlots)) ∗
    X86.ptsToUninit
      (ma.base + BitVec.ofNat 64 (Pure.META_AREA_HDR_BYTES + Pure.META_STRIDE_BYTES * Pure.META_AREA_NSLOTS))
      Pure.META_AREA_TAIL_BYTES ∗
    sepList (fun a => X86.ptsToU64 a.base .full st.secret ∗
      (if a.next == 0#64 then X86.ptsToUninit (a.base + 8#64) 8 else X86.ptsToU64 (a.base + 8#64) .full a.next) ∗
      X86.ptsToU32 (a.base + 16#64) .full (BitVec.ofNat 32 Pure.META_AREA_NSLOTS) ∗
      X86.ptsToUninit (a.base + 20#64) 4 ∗
      X86.ptsToUninit
        (a.base + BitVec.ofNat 64 (Pure.META_AREA_HDR_BYTES + Pure.META_STRIDE_BYTES * a.carvedSlots))
        (Pure.META_STRIDE_BYTES * (Pure.META_AREA_NSLOTS - a.carvedSlots)) ∗
      X86.ptsToUninit
        (a.base + BitVec.ofNat 64 (Pure.META_AREA_HDR_BYTES + Pure.META_STRIDE_BYTES * Pure.META_AREA_NSLOTS))
        Pure.META_AREA_TAIL_BYTES) (st.metaAreas.take ai ++ st.metaAreas.drop (ai + 1)) ∗
    FreeMetaRingSep st.freeMetaRing ∗
    X86.brkOwn st.brkStart st.brkCur ∗
    SlabPool vm vg physAvail slotsAvail, ?_⟩
  sep_perm

/-- Simultaneous focus of `MetaSlot g`, `g->mem` header pointer, `SlotAt g idx`, the slot
    end-canary `X86.ptsToU8 (g.slotEndAddr idx) .full 0#8`, `MetaAreaAt` secret, and
    `ctx.secret` out of `MallocngHeapInv` (handling exact-fit nested groups via
    `slotEndCanary_extract`). -/
theorem mallocngHeapInv_focus_getMeta_slot_canary {vm : X86VmResources} {vg : VaGranularity}
    {pl : LinkPlacement} {physAvail slotsAvail : Nat} {st : Pure.MallocngState}
    {gi ai idx : Nat} (hInv : Pure.MallocngStateInv st)
    (hgi : gi < st.groups.length) (hai : ai < st.metaAreas.length)
    (hidx : idx < (st.groups[gi]'hgi).slots.length) :
    let g := st.groups[gi]'hgi
    let ma := st.metaAreas[ai]'hai
    ∃ F : X86.SepProp,
      MallocngHeapInv vm vg pl physAvail slotsAvail st =
        (⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗
         X86.ptsToU64 (pl.atomAddr malloc_contextAtomId) .full st.secret ∗
         MetaSlot g ∗
         X86.ptsToU64 g.groupAddr .full g.metaAddr ∗
         SlotAt g idx (g.slots[idx]'hidx) ∗
         X86.ptsToU8 (g.slotEndAddr idx) .full 0#8 ∗
         X86.ptsToU64 ma.base .full st.secret ∗
         F) := by
  intro g ma
  unfold MallocngHeapInv AllocCtx MetaAreaAt
  rw [sepList_extract MetaSlot st.groups gi hgi,
    sepList_extract (GroupAt vm vg) st.groups gi hgi,
    groupAt_extract_slot (vm := vm) (vg := vg) hidx,
    sepList_extract (fun a => X86.ptsToU64 a.base .full st.secret ∗
      (if a.next == 0#64 then X86.ptsToUninit (a.base + 8#64) 8 else X86.ptsToU64 (a.base + 8#64) .full a.next) ∗
      X86.ptsToU32 (a.base + 16#64) .full (BitVec.ofNat 32 Pure.META_AREA_NSLOTS) ∗
      X86.ptsToUninit (a.base + 20#64) 4 ∗
      X86.ptsToUninit
        (a.base + BitVec.ofNat 64 (Pure.META_AREA_HDR_BYTES + Pure.META_STRIDE_BYTES * a.carvedSlots))
        (Pure.META_STRIDE_BYTES * (Pure.META_AREA_NSLOTS - a.carvedSlots)) ∗
      X86.ptsToUninit
        (a.base + BitVec.ofNat 64 (Pure.META_AREA_HDR_BYTES + Pure.META_STRIDE_BYTES * Pure.META_AREA_NSLOTS))
        Pure.META_AREA_TAIL_BYTES) st.metaAreas ai hai]
  obtain ⟨RestCan, hCan⟩ := slotEndCanary_extract (vm := vm) (vg := vg) hInv hgi hidx
  have hctx0 : pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_SECRET =
      pl.atomAddr malloc_contextAtomId := by
    unfold Pure.CTX_OFF_SECRET; bv_omega
  rw [hctx0]
  have hGrpCan :
      ((SlotAt g idx (g.slots[idx]'hidx) ∗
        (X86.ptsToU64 g.groupAddr .full g.metaAddr ∗
         GroupActiveIdxAt g ∗
         X86.ptsToUninit (g.groupAddr + 9#64) 3 ∗
         sepList (fun p : Pure.SlotStatus × Nat => SlotAt g p.2 p.1)
           (g.slots.zipIdx.take idx ++ g.slots.zipIdx.drop (idx + 1)) ∗
         (if 0 < g.mapPages then
            X86.ptsToU8 (g.slotEndAddr g.lastIdx) .full 0#8 ∗
            X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + (g.lastIdx + 1) * g.stride))
              (g.physBytes - (13 + (g.lastIdx + 1) * g.stride)) ∗
            vm.anonRange g.groupAddr g.physBytes ∗
            vm.vmaTokenAt vg g.groupAddr g.physBytes
          else if 12 + (g.lastIdx + 1) * g.stride < g.nestedBytes then
            X86.ptsToU8 (g.slotEndAddr g.lastIdx) .full 0#8 ∗
            X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + (g.lastIdx + 1) * g.stride))
              (g.nestedBytes - (13 + (g.lastIdx + 1) * g.stride))
          else X86.emp))) ∗
       sepList (GroupAt vm vg) (st.groups.take gi ++ st.groups.drop (gi + 1))) =
      (X86.ptsToU64 g.groupAddr .full g.metaAddr ∗
       SlotAt g idx (g.slots[idx]'hidx) ∗
       X86.ptsToU8 (g.slotEndAddr idx) .full 0#8 ∗
       GroupActiveIdxAt g ∗
       X86.ptsToUninit (g.groupAddr + 9#64) 3 ∗
       RestCan) := by
    have h1 :
        ((SlotAt g idx (g.slots[idx]'hidx) ∗
          (X86.ptsToU64 g.groupAddr .full g.metaAddr ∗
           GroupActiveIdxAt g ∗
           X86.ptsToUninit (g.groupAddr + 9#64) 3 ∗
           sepList (fun p : Pure.SlotStatus × Nat => SlotAt g p.2 p.1)
             (g.slots.zipIdx.take idx ++ g.slots.zipIdx.drop (idx + 1)) ∗
           (if 0 < g.mapPages then
              X86.ptsToU8 (g.slotEndAddr g.lastIdx) .full 0#8 ∗
              X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + (g.lastIdx + 1) * g.stride))
                (g.physBytes - (13 + (g.lastIdx + 1) * g.stride)) ∗
              vm.anonRange g.groupAddr g.physBytes ∗
              vm.vmaTokenAt vg g.groupAddr g.physBytes
            else if 12 + (g.lastIdx + 1) * g.stride < g.nestedBytes then
              X86.ptsToU8 (g.slotEndAddr g.lastIdx) .full 0#8 ∗
              X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + (g.lastIdx + 1) * g.stride))
                (g.nestedBytes - (13 + (g.lastIdx + 1) * g.stride))
            else X86.emp))) ∗
         sepList (GroupAt vm vg) (st.groups.take gi ++ st.groups.drop (gi + 1))) =
        ((sepList (fun p : Pure.SlotStatus × Nat => SlotAt g p.2 p.1)
            (g.slots.zipIdx.take idx ++ g.slots.zipIdx.drop (idx + 1)) ∗
          (if 0 < g.mapPages then
             X86.ptsToU8 (g.slotEndAddr g.lastIdx) .full 0#8 ∗
             X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + (g.lastIdx + 1) * g.stride))
               (g.physBytes - (13 + (g.lastIdx + 1) * g.stride)) ∗
             vm.anonRange g.groupAddr g.physBytes ∗
             vm.vmaTokenAt vg g.groupAddr g.physBytes
           else if 12 + (g.lastIdx + 1) * g.stride < g.nestedBytes then
             X86.ptsToU8 (g.slotEndAddr g.lastIdx) .full 0#8 ∗
             X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + (g.lastIdx + 1) * g.stride))
               (g.nestedBytes - (13 + (g.lastIdx + 1) * g.stride))
           else X86.emp) ∗
          sepList (GroupAt vm vg) (st.groups.take gi ++ st.groups.drop (gi + 1))) ∗
         X86.ptsToU64 g.groupAddr .full g.metaAddr ∗
         SlotAt g idx (g.slots[idx]'hidx) ∗
         GroupActiveIdxAt g ∗
         X86.ptsToUninit (g.groupAddr + 9#64) 3) := by sep_perm
    rw [h1, hCan]; sep_perm
  rw [hGrpCan]
  refine ⟨X86.ptsToU32 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full
      (BitVec.ofNat 32 st.initDone) ∗
    X86.ptsToU32 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full
      (BitVec.ofNat 32 st.mmapCounter) ∗
    X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full
      (freeMetaHead st) ∗
    X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full
      st.availMeta ∗
    X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full
      (BitVec.ofNat 64 st.availMetaCount) ∗
    X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full
      (BitVec.ofNat 64 st.availMetaAreas) ∗
    X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full
      (BitVec.ofNat 64 st.metaAllocShift) ∗
    X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full
      st.metaAreaHead ∗
    X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full
      st.metaAreaTail ∗
    X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full
      st.availMetaAreaBrk ∗
    u64ArrayAt (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE)
      ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) ∗
    u64ArrayAt (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS)
      st.usageByClass ∗
    X86.ptsTo (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full
      st.unmapSeq ∗
    X86.ptsTo (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full
      st.bounces ∗
    X86.ptsToU8 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
    X86.ptsToUninit (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
    X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full
      st.ctxBrk ∗
    X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
    sepList MetaSlot (st.groups.take gi ++ st.groups.drop (gi + 1)) ∗
    GroupActiveIdxAt g ∗
    X86.ptsToUninit (g.groupAddr + 9#64) 3 ∗
    RestCan ∗
    (if ma.next == 0#64 then X86.ptsToUninit (ma.base + 8#64) 8 else X86.ptsToU64 (ma.base + 8#64) .full ma.next) ∗
    X86.ptsToU32 (ma.base + 16#64) .full (BitVec.ofNat 32 Pure.META_AREA_NSLOTS) ∗
    X86.ptsToUninit (ma.base + 20#64) 4 ∗
    X86.ptsToUninit
      (ma.base + BitVec.ofNat 64 (Pure.META_AREA_HDR_BYTES + Pure.META_STRIDE_BYTES * ma.carvedSlots))
      (Pure.META_STRIDE_BYTES * (Pure.META_AREA_NSLOTS - ma.carvedSlots)) ∗
    X86.ptsToUninit
      (ma.base + BitVec.ofNat 64 (Pure.META_AREA_HDR_BYTES + Pure.META_STRIDE_BYTES * Pure.META_AREA_NSLOTS))
      Pure.META_AREA_TAIL_BYTES ∗
    sepList (fun a => X86.ptsToU64 a.base .full st.secret ∗
      (if a.next == 0#64 then X86.ptsToUninit (a.base + 8#64) 8 else X86.ptsToU64 (a.base + 8#64) .full a.next) ∗
      X86.ptsToU32 (a.base + 16#64) .full (BitVec.ofNat 32 Pure.META_AREA_NSLOTS) ∗
      X86.ptsToUninit (a.base + 20#64) 4 ∗
      X86.ptsToUninit
        (a.base + BitVec.ofNat 64 (Pure.META_AREA_HDR_BYTES + Pure.META_STRIDE_BYTES * a.carvedSlots))
        (Pure.META_STRIDE_BYTES * (Pure.META_AREA_NSLOTS - a.carvedSlots)) ∗
      X86.ptsToUninit
        (a.base + BitVec.ofNat 64 (Pure.META_AREA_HDR_BYTES + Pure.META_STRIDE_BYTES * Pure.META_AREA_NSLOTS))
        Pure.META_AREA_TAIL_BYTES) (st.metaAreas.take ai ++ st.metaAreas.drop (ai + 1)) ∗
    FreeMetaRingSep st.freeMetaRing ∗
    X86.brkOwn st.brkStart st.brkCur ∗
    SlabPool vm vg physAvail slotsAvail, ?_⟩
  sep_perm

end VerifiedLibraries.MallocngX86
