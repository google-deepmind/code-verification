/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.WP.Refinement
public import ProofLib.X86.V4.Arch
public import VerifiedLibraries.MallocngX86.Proofs.ReallocBase

import ProofLib.X86.Sep.Tactics
import VerifiedLibraries.MallocngX86.Proofs.HeapOps
import VerifiedLibraries.MallocngX86.Proofs.V5Helpers

/-!
# x86-64 `__libc_realloc` `mremap` Pure & Separation-Logic Helpers (`ReallocMremap`)

Pure bitvector and separation-logic packing/unpacking helpers for the `sc = 63`
`mremap` grow path (`mmap63ContigBytes`, `mmap63_pack_unpack_eq`, `mmap63_post_mremap_split`,
`mmap63_restore_heap`, `packMetaFlags_mmap_*`, and `wpBlockTerm_frame_bupd`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86.Realloc

open _root_.X86 (X86_USER_VA_LIMIT)
open _root_.X86.ObjLink (LinkPlacement)
open AtomSep (Dfrac VaGranularity)
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.Core.V5
open VerifiedLibraries.Mallocng
open VerifiedLibraries.MallocngX86
open scoped X86.SepNotation

/-- `AllocCtx` is invariant under `Pure.mremapResizeState` (an `sc = 63` group is never in any active ring). -/
public theorem allocCtx_mremapResize_eq (ctxAddr : BitVec 64) (st : Pure.MallocngState)
    (gPos aid newReq offUnits newPages : Nat) (newGroupAddr : BitVec 64)
    (hgPos : gPos < st.groups.length)
    (_hInv : Pure.MallocngStateInv st)
    (_hSc63 : (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC) :
    AllocCtx ctxAddr (Pure.mremapResizeState st gPos newGroupAddr newPages aid newReq offUnits) =
      AllocCtx ctxAddr st := by
  let g := st.groups[gPos]'hgPos
  let g' := Pure.mremapResizeGroup g newGroupAddr newPages aid newReq offUnits
  have hSt : Pure.mremapResizeState st gPos newGroupAddr newPages aid newReq offUnits =
      { st with groups := st.groups.set gPos g' } := by
    simp [Pure.mremapResizeState, hgPos, g, g']
  rw [hSt]
  have hHead : ∀ sc, activeRingHead { st with groups := st.groups.set gPos g' } sc = activeRingHead st sc := by
    intro sc; unfold activeRingHead; dsimp only
    cases (st.activeRings.getD sc []).head? with
    | none => rfl
    | some gid =>
      have hFind : ∀ (l : List Pure.GroupDesc) (k : Nat) (g0 : Pure.GroupDesc),
          l[k]? = some g0 →
          ((l.set k (Pure.mremapResizeGroup g0 newGroupAddr newPages aid newReq offUnits)).find?
            (fun (x : Pure.GroupDesc) => x.groupId == gid)).map (·.metaAddr) =
          (l.find? (fun (x : Pure.GroupDesc) => x.groupId == gid)).map (·.metaAddr) := by
        intro l; induction l with
        | nil => intro k _ hk; simp at hk
        | cons hd tl ih =>
          intro k g0 hk
          cases k with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
            simp only [List.set_cons_zero, List.find?_cons, Pure.mremapResizeGroup]
            cases hd.groupId == gid <;> rfl
          | succ k' =>
            simp only [List.getElem?_cons_succ] at hk
            simp only [List.set_cons_succ, List.find?_cons]
            cases hd.groupId == gid
            · exact ih k' g0 hk
            · rfl
      have hF : ((st.groups.set gPos g').find? (fun x => x.groupId == gid)).map (·.metaAddr) =
          (st.groups.find? (fun x => x.groupId == gid)).map (·.metaAddr) :=
        hFind st.groups gPos g (List.getElem?_eq_getElem hgPos)
      dsimp only [activeRingHead]
      cases h1 : ((st.groups.set gPos g').find? (fun x => x.groupId == gid)) with
      | none =>
        cases h2 : (st.groups.find? (fun x => x.groupId == gid)) with
        | none => rfl
        | some gx => simp [h1, h2] at hF
      | some gx1 =>
        cases h2 : (st.groups.find? (fun x => x.groupId == gid)) with
        | none => simp [h1, h2] at hF
        | some gx2 =>
          simp only [h1, h2, Option.map_some, Option.some.injEq] at hF
          exact hF
  have hMap :
      List.map (activeRingHead { st with groups := st.groups.set gPos g' }) (List.range 48) =
      List.map (activeRingHead st) (List.range 48) :=
    List.map_congr_left fun sc _ => hHead sc
  unfold AllocCtx freeMetaHead Pure.NUM_SIZE_CLASSES; dsimp only; rw [hMap]

/-- Packing/unpacking an `sc = 63` `GroupAt` + caller payload (`bs ++ bsTail`) into a single
    contiguous byte slice `ptsTo gAddr .full fullBs ∗ ptsToUninit (gAddr + used) (oldLen - used)`
    for `__mremap`, and reconstructing `GroupAt` + payload on `MAP_FAILED` or success. -/
@[expose] public def mmap63ContigBytes (g : Pure.GroupDesc) (oldReq offUnits : Nat)
    (pad3 offPad sufMid bs bsTail : List (BitVec 8)) : List (BitVec 8) :=
  let oldRem := (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq)
  let hdr := AsmCore.leBytes64 g.metaAddr ++ [BitVec.ofNat 8 g.activeIdx] ++ pad3
  let pfx :=
    if offUnits == 0 then Pure.ibHeaderBytes 0 oldRem offUnits
    else ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ++ offPad ++
         Pure.ibHeaderBytes 0 oldRem offUnits
  let suf :=
    if oldRem == 0 then []
    else if oldRem ≤ 4 then [0#8] ++ sufMid
    else if oldRem == 5 then [0#8] ++ AsmCore.leBytes32 5#32
    else [0#8] ++ sufMid ++ ([0#8] ++ AsmCore.leBytes32 (BitVec.ofNat 32 oldRem))
  hdr ++ pfx ++ bs ++ bsTail ++ suf ++ [0#8]

public theorem mmap63ContigBytes_len (g : Pure.GroupDesc) (oldReq offUnits : Nat)
    (pad3 offPad sufMid bs bsTail : List (BitVec 8))
    (hFit : 16 * offUnits + oldReq + 4 ≤ g.stride)
    (hBsLen : bs.length ≤ oldReq) (hTailLen : bsTail.length = oldReq - bs.length)
    (hPad3 : pad3.length = 3)
    (hOffPad : offPad.length = if offUnits == 0 then 0 else Pure.UNIT * offUnits - 4)
    (hSufMid : sufMid.length =
      let r := (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq)
      if r == 0 then 0 else if r ≤ 4 then r - 1 else if r == 5 then 0 else r - 6) :
    (mmap63ContigBytes g oldReq offUnits pad3 offPad sufMid bs bsTail).length = 13 + g.stride := by
  unfold mmap63ContigBytes Pure.ibHeaderBytes Pure.IB Pure.UNIT at *
  simp only [List.length_append, List.length_cons, List.length_nil, AsmCore.leBytes64, AsmCore.leBytes32,
    AsmCore.leBytes16] at *
  split <;> split <;> (try split) <;> (try split) <;> simp_all <;> omega

public theorem mmap63_pack_unpack_eq (vg : VaGranularity) (g : Pure.GroupDesc)
    (oldAid oldReq offUnits : Nat) (ptr : BitVec 64)
    (pad3 offPad sufMid bs bsTail : List (BitVec 8))
    (_hLast0 : g.lastIdx = 0) (_hMpPos : 0 < g.mapPages)
    (hSlLen : g.slots.length = 1)
    (hSl0 : g.slots[0]'(by omega) = .userAlloc oldAid oldReq offUnits)
    (hPEq : ptr = g.slotAddr 0 + BitVec.ofNat 64 (Pure.UNIT * offUnits))
    (hFit : 16 * offUnits + oldReq + 4 ≤ g.stride)
    (hStrEq : 16 + g.stride ≤ g.mapPages * 4096)
    (hVa : g.groupAddr.toNat + g.mapPages * 4096 ≤ X86_USER_VA_LIMIT.toNat)
    (hBsLen : bs.length ≤ oldReq) (hTailLen : bsTail.length = oldReq - bs.length)
    (hPad3 : pad3.length = 3)
    (hOffPad : offPad.length = if offUnits == 0 then 0 else Pure.UNIT * offUnits - 4)
    (hSufMid : sufMid.length =
      let r := (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq)
      if r == 0 then 0 else if r ≤ 4 then r - 1 else if r == 5 then 0 else r - 6) :
    let fullBs := mmap63ContigBytes g oldReq offUnits pad3 offPad sufMid bs bsTail
    (X86.ptsTo g.groupAddr .full fullBs ∗
     X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + g.stride)) (g.mapPages * 4096 - (13 + g.stride)) ∗
     x86VmResources.anonRange g.groupAddr (g.mapPages * 4096) ∗
     X86.vmaTokenAt vg g.groupAddr (g.mapPages * 4096)) =
    (X86.ptsToU64 g.groupAddr .full g.metaAddr ∗
     X86.ptsToU8 (g.groupAddr + 8#64) .full (BitVec.ofNat 8 g.activeIdx) ∗
     X86.ptsTo (g.groupAddr + 9#64) .full pad3 ∗
     (if offUnits == 0 then
        X86.ptsTo (g.slotAddr 0 - 4#64) .full (Pure.ibHeaderBytes 0 ((g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq)) offUnits)
      else
        X86.ptsTo (g.slotAddr 0 - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
        X86.ptsTo (g.slotAddr 0) .full offPad ∗
        X86.ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes 0 ((g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq)) offUnits)) ∗
     X86.ptsTo ptr .full bs ∗
     X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
     (let r := (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq)
      let pEnd := ptr + BitVec.ofNat 64 oldReq
      let slotEnd := g.slotEndAddr 0
      if r == 0 then X86.emp
      else if r ≤ 4 then X86.ptsToU8 pEnd .full 0#8 ∗ X86.ptsTo (pEnd + 1#64) .full sufMid
      else if r == 5 then X86.ptsTo (slotEnd - 5#64) .full ([0#8] ++ AsmCore.leBytes32 5#32)
      else X86.ptsToU8 pEnd .full 0#8 ∗ X86.ptsTo (pEnd + 1#64) .full sufMid ∗
           X86.ptsTo (slotEnd - 5#64) .full ([0#8] ++ AsmCore.leBytes32 (BitVec.ofNat 32 r))) ∗
     X86.ptsToU8 (g.slotEndAddr 0) .full 0#8 ∗
     X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + g.stride)) (g.mapPages * 4096 - (13 + g.stride)) ∗
     x86VmResources.anonRange g.groupAddr (g.mapPages * 4096) ∗
     X86.vmaTokenAt vg g.groupAddr (g.mapPages * 4096)) := by
  intro fullBs
  have hVaLim : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
  have hFullLen := mmap63ContigBytes_len g oldReq offUnits pad3 offPad sufMid bs bsTail
    hFit hBsLen hTailLen hPad3 hOffPad hSufMid
  -- Split `fullBs` piece by piece via `X86.ptsTo_append`
  have hS0 : g.slotAddr 0 - 4#64 = g.groupAddr + 12#64 := by
    unfold Pure.GroupDesc.slotAddr; bv_omega
  have hS0' : g.slotAddr 0 = g.groupAddr + 16#64 := by
    unfold Pure.GroupDesc.slotAddr; bv_omega
  have hEnd0 : g.slotEndAddr 0 = g.groupAddr + BitVec.ofNat 64 (12 + g.stride) := by
    unfold Pure.GroupDesc.slotEndAddr; simp
  have hPSub4 : ptr - 4#64 = g.groupAddr + BitVec.ofNat 64 (12 + 16 * offUnits) := by
    rw [hPEq]; unfold Pure.GroupDesc.slotAddr Pure.UNIT
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; bv_omega
  have hPAddr : ptr = g.groupAddr + BitVec.ofNat 64 (16 + 16 * offUnits) := by
    rw [hPEq]; unfold Pure.GroupDesc.slotAddr Pure.UNIT
    simp only [Nat.zero_mul, Nat.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hEndOff : ptr + BitVec.ofNat 64 oldReq = g.groupAddr + BitVec.ofNat 64 (16 + 16 * offUnits + oldReq) := by
    rw [hPAddr, BitVec.add_assoc, ← BitVec.ofNat_add]
  let r := (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq)
  have hEnd5 : g.slotEndAddr 0 - 5#64 = g.groupAddr + BitVec.ofNat 64 (12 + g.stride - 5) := by
    rw [hEnd0]; bv_omega
  dsimp only [fullBs, mmap63ContigBytes]
  have hLenFull : ∀ (l1 l2 : List (BitVec 8)), l1.length + l2.length ≤ 13 + g.stride →
      l1.length + l2.length ≤ 2 ^ 64 := fun _ _ h => by omega
  have hFL := hFullLen
  dsimp only [mmap63ContigBytes] at hFL
  simp only [List.length_append, List.length_cons, List.length_nil] at hFL
  conv =>
    lhs
    rw [X86.ptsTo_append (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
    rw [X86.ptsTo_append (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
    rw [X86.ptsTo_append (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
    rw [X86.ptsTo_append (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
    rw [X86.ptsTo_append (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
    rw [X86.ptsTo_append (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
    rw [X86.ptsTo_append (by simp only [List.length_cons, List.length_nil]; omega)]
  unfold X86.ptsToU64 X86.ptsToU8
  have hLen8 : (AsmCore.leBytes64 g.metaAddr).length = 8 := rfl
  have hLen1 : ([BitVec.ofNat 8 g.activeIdx] : List (BitVec 8)).length = 1 := rfl
  have hLen4 : (Pure.ibHeaderBytes 0 r offUnits).length = 4 := rfl
  have hLenOut : ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)).length = 4 := rfl
  have hLen5 : ([0#8] ++ AsmCore.leBytes32 (BitVec.ofNat 32 r)).length = 5 := rfl
  have hLen5c : ([0#8] ++ AsmCore.leBytes32 5#32).length = 5 := rfl
  have hPfxLen :
      (if (offUnits == 0) = true then Pure.ibHeaderBytes 0 r offUnits
       else ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ++ offPad ++
            Pure.ibHeaderBytes 0 r offUnits).length = 4 + 16 * offUnits := by
    by_cases h : offUnits = 0
    · subst h; simp [hLen4]
    · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte, List.length_append,
        hLenOut, hLen4] at hOffPad ⊢
      rw [hOffPad]; unfold Pure.UNIT; omega
  have hSufMid' : sufMid.length =
      if (r == 0) = true then 0 else if r ≤ 4 then r - 1 else if (r == 5) = true then 0 else r - 6 := hSufMid
  have hSufLen :
      (if (r == 0) = true then ([] : List (BitVec 8))
       else if r ≤ 4 then [0#8] ++ sufMid
       else if (r == 5) = true then [0#8] ++ AsmCore.leBytes32 5#32
       else [0#8] ++ sufMid ++ ([0#8] ++ AsmCore.leBytes32 (BitVec.ofNat 32 r))).length = r := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · by_cases hr4 : r ≤ 4
      · simp only [beq_false_of_ne hr0, Bool.false_eq_true, ↓reduceIte, hr4] at hSufMid' ⊢
        simp [hSufMid']; omega
      · by_cases hr5 : r = 5
        · simp [hr5]
        · simp only [beq_false_of_ne hr0, Bool.false_eq_true, ↓reduceIte, hr4,
            beq_false_of_ne hr5] at hSufMid' ⊢
          simp [hSufMid']; omega
  -- Prove the `pfx` piece equality once, independent of `r`
  have hPfxEq :
      X86.ptsTo (g.groupAddr + 12#64) .full
        (if (offUnits == 0) = true then Pure.ibHeaderBytes 0 r offUnits
         else ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ++ offPad ++
              Pure.ibHeaderBytes 0 r offUnits) =
      (if (offUnits == 0) = true then
         X86.ptsTo (g.slotAddr 0 - 4#64) .full (Pure.ibHeaderBytes 0 r offUnits)
       else
         X86.ptsTo (g.slotAddr 0 - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
         X86.ptsTo (g.slotAddr 0) .full offPad ∗
         X86.ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes 0 r offUnits)) := by
    by_cases h : offUnits = 0
    · subst h; simp only [beq_self_eq_true, ↓reduceIte, hS0]
    · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte] at hOffPad ⊢
      rw [X86.ptsTo_append (by simp [hOffPad, hLen4, Pure.UNIT]; omega),
          X86.ptsTo_append (by simp [hOffPad, Pure.UNIT]; omega)]
      simp only [List.length_append, hLenOut, hOffPad, Pure.UNIT, hS0', hPSub4,
        BitVec.add_assoc, ← BitVec.ofNat_add]
      have ha1 : g.groupAddr + BitVec.ofNat 64 (12 + 4) = g.groupAddr + 16#64 := rfl
      have ha2 : g.groupAddr + BitVec.ofNat 64 (12 + (4 + (16 * offUnits - 4))) =
          g.groupAddr + BitVec.ofNat 64 (12 + 16 * offUnits) := by
        congr 1; apply congrArg (BitVec.ofNat 64); omega
      rw [ha1, ha2]; sep_perm
  -- Prove the `suf` piece equality once, independent of `offUnits`
  have hSufEq :
      X86.ptsTo (g.groupAddr + BitVec.ofNat 64 (16 + 16 * offUnits + oldReq)) .full
        (if (r == 0) = true then ([] : List (BitVec 8))
         else if r ≤ 4 then [0#8] ++ sufMid
         else if (r == 5) = true then [0#8] ++ AsmCore.leBytes32 5#32
         else [0#8] ++ sufMid ++ ([0#8] ++ AsmCore.leBytes32 (BitVec.ofNat 32 r))) =
      (if (r == 0) = true then X86.emp
       else if r ≤ 4 then
         X86.ptsTo (ptr + BitVec.ofNat 64 oldReq) .full [0#8] ∗
         X86.ptsTo (ptr + BitVec.ofNat 64 oldReq + 1#64) .full sufMid
       else if (r == 5) = true then
         X86.ptsTo (g.slotEndAddr 0 - 5#64) .full ([0#8] ++ AsmCore.leBytes32 5#32)
       else
         X86.ptsTo (ptr + BitVec.ofNat 64 oldReq) .full [0#8] ∗
         X86.ptsTo (ptr + BitVec.ofNat 64 oldReq + 1#64) .full sufMid ∗
         X86.ptsTo (g.slotEndAddr 0 - 5#64) .full ([0#8] ++ AsmCore.leBytes32 (BitVec.ofNat 32 r))) := by
    by_cases hr0 : r = 0
    · simp [hr0, X86.ptsTo_nil]
    · by_cases hr4 : r ≤ 4
      · simp only [beq_false_of_ne hr0, Bool.false_eq_true, ↓reduceIte, hr4] at hSufMid' ⊢
        rw [X86.ptsTo_append (by simp [hSufMid']; dsimp only [r, Pure.IB, Pure.UNIT] at hr4 ⊢; omega)]
        simp only [List.length_cons, List.length_nil, hEndOff, BitVec.add_assoc, ← BitVec.ofNat_add]
      · by_cases hr5 : r = 5
        · simp only [beq_false_of_ne hr0, Bool.false_eq_true, ↓reduceIte, hr4,
            show (r == 5) = true by simp [hr5], hEnd5]
          congr 2; apply congrArg (BitVec.ofNat 64); dsimp only [r, Pure.IB, Pure.UNIT] at hr5; omega
        · simp only [beq_false_of_ne hr0, Bool.false_eq_true, ↓reduceIte, hr4,
            beq_false_of_ne hr5] at hSufMid' ⊢
          rw [X86.ptsTo_append (by simp [hSufMid']; dsimp only [r, Pure.IB, Pure.UNIT] at hr4 hr5 ⊢; omega),
              X86.ptsTo_append (by simp [hSufMid']; dsimp only [r, Pure.IB, Pure.UNIT] at hr4 hr5 ⊢; omega)]
          simp only [List.length_append, List.length_cons, List.length_nil, hSufMid', hEndOff, hEnd5,
            BitVec.add_assoc, ← BitVec.ofNat_add]
          have hs1 : g.groupAddr + BitVec.ofNat 64 (16 + 16 * offUnits + oldReq + (1 + (r - 6))) =
              g.groupAddr + BitVec.ofNat 64 (12 + g.stride - 5) := by
            congr 1; apply congrArg (BitVec.ofNat 64); dsimp only [r, Pure.IB, Pure.UNIT] at hr4 hr5 ⊢; omega
          rw [hs1]; sep_perm
  -- Now combine all 8 pieces using `hPfxLen`, `hSufLen`, `hPfxEq`, `hSufEq`!
  conv =>
    lhs
    simp only [show g.stride - Pure.IB - (Pure.UNIT * offUnits + oldReq) = r from rfl,
      List.length_append, hLen8, hLen1, hPad3, hPfxLen, hTailLen, hSufLen,
      BitVec.add_assoc, ← BitVec.ofNat_add]
  change _ = _
  rw [show g.stride - Pure.IB - (Pure.UNIT * offUnits + oldReq) = r from rfl]
  have ha9 : g.groupAddr + BitVec.ofNat 64 (8 + 1) = g.groupAddr + 9#64 := rfl
  have ha12 : g.groupAddr + BitVec.ofNat 64 (8 + 1 + 3) = g.groupAddr + 12#64 := rfl
  have haPtr : g.groupAddr + BitVec.ofNat 64 (8 + 1 + 3 + (4 + 16 * offUnits)) = ptr := by
    rw [hPAddr]; congr 1; apply congrArg (BitVec.ofNat 64); omega
  have haTail : g.groupAddr + BitVec.ofNat 64 (8 + 1 + 3 + (4 + 16 * offUnits) + bs.length) =
      ptr + BitVec.ofNat 64 bs.length := by
    rw [hPAddr, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1; apply congrArg (BitVec.ofNat 64); omega
  have haSuf : g.groupAddr + BitVec.ofNat 64 (8 + 1 + 3 + (4 + 16 * offUnits) + bs.length + (oldReq - bs.length)) =
      g.groupAddr + BitVec.ofNat 64 (16 + 16 * offUnits + oldReq) := by
    congr 1; apply congrArg (BitVec.ofNat 64); omega
  have haEnd : g.groupAddr + BitVec.ofNat 64 (8 + 1 + 3 + (4 + 16 * offUnits) + bs.length + (oldReq - bs.length) + r) =
      g.slotEndAddr 0 := by
    rw [hEnd0]; congr 1; apply congrArg (BitVec.ofNat 64); dsimp only [r, Pure.IB, Pure.UNIT]; omega
  rw [ha9, ha12, haPtr, haTail, haSuf, haEnd, hPfxEq, hSufEq]; sep_perm

/-- Frame a resource `F` on the left of `wpBlockTerm` on `x86V4Arch`, combining with a `|==>`
    postcondition via `hF`. -/
public theorem wpBlockTerm_frame_bupd
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {P Q : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect X86.X86DivW) → Prop}
    (F : X86.SepProp)
    (hF : ∀ rets, (F ∗ P rets) ⊢ |==> Q rets)
    (blkId : BlockId) (args : List Val) :
    (F ∗ wpBlockTerm x86V4Arch .erased envCtx cfg fn ab
        (fun vs => |==> P vs) (fun vs => |==> P vs) onExit blkId args) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg fn ab
        (fun vs => |==> Q vs) (fun vs => |==> Q vs) onExit blkId args := by
  let Φ : BlockId → List Val → X86.SepProp := fun b vs =>
    F -∗ wpBlockTerm x86V4Arch .erased envCtx cfg fn ab
      (fun rs => |==> Q rs) (fun rs => |==> Q rs) onExit b vs
  have hPost : ∀ rs, (F ∗ |==> P rs) ⊢ |==> Q rs := fun rs =>
    X86.Entails.trans (X86.bupd_frame_l F (P rs))
      (X86.Entails.trans (X86.bupd_mono (hF rs)) (X86.bupd_idemp _))
  have hInd : wpBlockTerm x86V4Arch .erased envCtx cfg fn ab
        (fun vs => |==> P vs) (fun vs => |==> P vs) onExit blkId args ⊢ Φ blkId args := by
    refine wpBlockTerm_ind x86V4Arch .erased envCtx cfg fn ab
      (fun vs => |==> P vs) (fun vs => |==> P vs) onExit Φ (fun b vs => ?_) blkId args
    refine X86.sepImp_intro (X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_comm _ _)) ?_)
    refine X86.Entails.trans ?_ (wpBlockTerm_unfold x86V4Arch .erased envCtx cfg fn ab
      (fun rs => |==> Q rs) (fun rs => |==> Q rs) onExit b vs)
    cases hBlk : fn.blocks[b]? with
    | none =>
      simp only [wpBlockStep, hBlk]
      exact X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_comm _ _))
        (X86.pure_sepConj_elim_left False.elim)
    | some blk =>
      simp only [wpBlockStep, hBlk]
      change (F ∗ (X86.emp ∗ _)) ⊢ (X86.emp ∗ _)
      rw [X86.emp_sepConj, X86.emp_sepConj]
      have hSys : ProofLib.Core.V5.SyscallFrameHyp x86V4Arch .erased cfg onExit :=
        x86V4ArchWith_syscallFrame (fun ev => ⌜ev.preservesCT⌝) .erased cfg onExit
      refine X86.Entails.trans
        (wpOps_frame_l x86V4Arch .erased envCtx cfg ab onExit hSys F blk.ops vs.reverse _) ?_
      refine wpOps_mono x86V4Arch .erased envCtx cfg ab (fun _ _ h => h) blk.ops vs.reverse fun env' => ?_
      refine X86.Entails.trans
        (wpTerm_frame_l x86V4Arch .erased envCtx b Φ (fun rs => |==> P rs) (fun rs => |==> P rs)
          F blk.term env') ?_
      exact wpTerm_mono x86V4Arch .erased envCtx b
        (fun _ _ => X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_comm _ _))
          (X86.sepImp_elim X86.Entails.rfl))
        hPost hPost blk.term env'
  exact X86.Entails.trans (X86.sepConj_mono_right _ hInd)
    (X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_comm _ _))
      (X86.sepImp_elim X86.Entails.rfl))

/-- Unpack a post-`mremap` (or unchanged-size) `sc = 63` buffer into header + prefix + `bs` +
    caller uninit tail + new slack uninit + new sentinel uninit + 3 trailing page bytes. -/
public theorem mmap63_post_mremap_split (g : Pure.GroupDesc)
    (oldReq newReq offUnits newPages : Nat) (newBase : BitVec 64)
    (pad3 offPad sufMid bs bsTail : List (BitVec 8))
    (hFit : 16 * offUnits + oldReq + 4 ≤ g.stride)
    (hGrow : oldReq ≤ newReq)
    (hOldLenLe : 13 + g.stride ≤ newPages * 4096)
    (hNewFit : 16 + 16 * offUnits + newReq + 4 ≤ newPages * 4096)
    (hNewVa : newBase.toNat + newPages * 4096 ≤ X86_USER_VA_LIMIT.toNat)
    (hBsLen : bs.length ≤ oldReq) (hTailLen : bsTail.length = oldReq - bs.length)
    (hPad3 : pad3.length = 3)
    (hOffPad : offPad.length = if offUnits == 0 then 0 else Pure.UNIT * offUnits - 4)
    (hSufMid : sufMid.length =
      let r := (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq)
      if r == 0 then 0 else if r ≤ 4 then r - 1 else if r == 5 then 0 else r - 6) :
    let fullBs := mmap63ContigBytes g oldReq offUnits pad3 offPad sufMid bs bsTail
    let newLen := newPages * 4096
    let newStride := newLen - 16
    let newPtr := newBase + BitVec.ofNat 64 (16 + 16 * offUnits)
    let newSlotEnd := newBase + BitVec.ofNat 64 (newLen - 4)
    let newRem := (newStride - Pure.IB) - (Pure.UNIT * offUnits + newReq)
    let oldRem := (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq)
    (X86.ptsTo newBase .full (fullBs.take newLen) ∗
     X86.ptsToUninit (newBase + BitVec.ofNat 64 (min fullBs.length newLen))
       (newLen - min fullBs.length newLen)) ⊢
      |==>
        (X86.ptsToU64 newBase .full g.metaAddr ∗
         X86.ptsToU8 (newBase + 8#64) .full (BitVec.ofNat 8 g.activeIdx) ∗
         X86.ptsTo (newBase + 9#64) .full pad3 ∗
         (if offUnits == 0 then
            X86.ptsTo (newBase + 12#64) .full (Pure.ibHeaderBytes 0 oldRem offUnits)
          else
            X86.ptsTo (newBase + 12#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
            X86.ptsTo (newBase + 16#64) .full offPad ∗
            X86.ptsTo (newPtr - 4#64) .full (Pure.ibHeaderBytes 0 oldRem offUnits)) ∗
         X86.ptsTo newPtr .full bs ∗
         X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
         X86.ptsToUninit (newPtr + BitVec.ofNat 64 newReq) newRem ∗
         X86.ptsToUninit newSlotEnd 1 ∗
         X86.ptsToUninit (newSlotEnd + 1#64) 3) := by
  intro fullBs newLen newStride newPtr newSlotEnd newRem oldRem
  have hVaLim : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
  have hFullLen : fullBs.length = 13 + g.stride :=
    mmap63ContigBytes_len g oldReq offUnits pad3 offPad sufMid bs bsTail
      hFit hBsLen hTailLen hPad3 hOffPad hSufMid
  have hTake : fullBs.take newLen = fullBs := List.take_of_length_le (by rw [hFullLen]; omega)
  have hMin : min fullBs.length newLen = 13 + g.stride := by rw [hFullLen]; omega
  rw [hTake, hMin]
  -- Split `fullBs` at `hdr ++ pfx ++ bs` vs `tailRest = bsTail ++ suf ++ [0#8]`
  have hFL := hFullLen
  dsimp only [fullBs, mmap63ContigBytes] at hFL ⊢
  simp only [List.length_append, List.length_cons, List.length_nil] at hFL
  have hLen8 : (AsmCore.leBytes64 g.metaAddr).length = 8 := rfl
  have hLen1 : ([BitVec.ofNat 8 g.activeIdx] : List (BitVec 8)).length = 1 := rfl
  have hLen4 : (Pure.ibHeaderBytes 0 oldRem offUnits).length = 4 := rfl
  have hLenOut : ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)).length = 4 := rfl
  have hPfxLen :
      (if (offUnits == 0) = true then Pure.ibHeaderBytes 0 oldRem offUnits
       else ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ++ offPad ++
            Pure.ibHeaderBytes 0 oldRem offUnits).length = 4 + 16 * offUnits := by
    by_cases h : offUnits = 0
    · subst h; simp [hLen4]
    · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte, List.length_append,
        hLenOut, hLen4] at hOffPad ⊢
      rw [hOffPad]; unfold Pure.UNIT; omega
  have hPfxEq :
      X86.ptsTo (newBase + 12#64) .full
        (if (offUnits == 0) = true then Pure.ibHeaderBytes 0 oldRem offUnits
         else ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ++ offPad ++
              Pure.ibHeaderBytes 0 oldRem offUnits) =
      (if (offUnits == 0) = true then
         X86.ptsTo (newBase + 12#64) .full (Pure.ibHeaderBytes 0 oldRem offUnits)
       else
         X86.ptsTo (newBase + 12#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
         X86.ptsTo (newBase + 16#64) .full offPad ∗
         X86.ptsTo (newPtr - 4#64) .full (Pure.ibHeaderBytes 0 oldRem offUnits)) := by
    by_cases h : offUnits = 0
    · subst h; simp
    · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte] at hOffPad ⊢
      rw [X86.ptsTo_append (by simp [hOffPad, hLen4, Pure.UNIT]; omega),
          X86.ptsTo_append (by simp [hOffPad, Pure.UNIT]; omega)]
      simp only [List.length_append, hLenOut, hOffPad, Pure.UNIT,
        BitVec.add_assoc, ← BitVec.ofNat_add]
      have ha1 : newBase + BitVec.ofNat 64 (12 + 4) = newBase + 16#64 := rfl
      have ha2 : newBase + BitVec.ofNat 64 (12 + (4 + (16 * offUnits - 4))) = newPtr - 4#64 := by
        dsimp only [newPtr]; bv_omega
      rw [ha1, ha2]; sep_perm
  -- Split `fullBs` into `hdr(8,1,3)`, `pfx`, `bs`, and `bsTail ++ suf ++ [0#8]`
  have hAssoc :
      (((AsmCore.leBytes64 g.metaAddr ++ [BitVec.ofNat 8 g.activeIdx] ++ pad3 ++
         (if (offUnits == 0) = true then Pure.ibHeaderBytes 0 oldRem offUnits
          else ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ++ offPad ++
               Pure.ibHeaderBytes 0 oldRem offUnits)) ++ bs) ++ bsTail ++
       (if (oldRem == 0) = true then []
        else if oldRem ≤ 4 then [0#8] ++ sufMid
        else if (oldRem == 5) = true then [0#8] ++ AsmCore.leBytes32 5#32
        else [0#8] ++ sufMid ++ ([0#8] ++ AsmCore.leBytes32 (BitVec.ofNat 32 oldRem))) ++ [0#8]) =
      (AsmCore.leBytes64 g.metaAddr ++ [BitVec.ofNat 8 g.activeIdx] ++ pad3 ++
       (if (offUnits == 0) = true then Pure.ibHeaderBytes 0 oldRem offUnits
        else ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ++ offPad ++
             Pure.ibHeaderBytes 0 oldRem offUnits) ++ bs) ++
      (bsTail ++
       (if (oldRem == 0) = true then []
        else if oldRem ≤ 4 then [0#8] ++ sufMid
        else if (oldRem == 5) = true then [0#8] ++ AsmCore.leBytes32 5#32
        else [0#8] ++ sufMid ++ ([0#8] ++ AsmCore.leBytes32 (BitVec.ofNat 32 oldRem))) ++ [0#8]) := by
    simp only [List.append_assoc]
  rw [show g.stride - Pure.IB - (Pure.UNIT * offUnits + oldReq) = oldRem from rfl] at hFL ⊢
  rw [hAssoc]
  let tailBs :=
    bsTail ++
      (if (oldRem == 0) = true then []
       else if oldRem ≤ 4 then [0#8] ++ sufMid
       else if (oldRem == 5) = true then [0#8] ++ AsmCore.leBytes32 5#32
       else [0#8] ++ sufMid ++ ([0#8] ++ AsmCore.leBytes32 (BitVec.ofNat 32 oldRem))) ++ [0#8]
  change (X86.ptsTo newBase .full (_ ++ tailBs) ∗ _) ⊢ _
  have hPreLen :
      (AsmCore.leBytes64 g.metaAddr ++ [BitVec.ofNat 8 g.activeIdx] ++ pad3 ++
       (if (offUnits == 0) = true then Pure.ibHeaderBytes 0 oldRem offUnits
        else ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ++ offPad ++
             Pure.ibHeaderBytes 0 oldRem offUnits) ++ bs).length = 16 + 16 * offUnits + bs.length := by
    simp only [List.length_append, hLen8, hLen1, hPad3, hPfxLen]; omega
  have hTailBsLen : tailBs.length = (13 + g.stride) - (16 + 16 * offUnits + bs.length) := by
    have h1 := hFullLen
    dsimp only [fullBs, mmap63ContigBytes] at h1
    rw [show g.stride - Pure.IB - (Pure.UNIT * offUnits + oldReq) = oldRem from rfl, hAssoc,
      List.length_append] at h1
    change _ + tailBs.length = 13 + g.stride at h1
    rw [hPreLen] at h1; omega
  rw [X86.ptsTo_append (by rw [hPreLen, hTailBsLen]; omega)]
  rw [X86.ptsTo_append (by simp only [List.length_append, hLen8, hLen1, hPad3, hPfxLen]; omega)]
  rw [X86.ptsTo_append (by simp only [List.length_append, hLen8, hLen1, hPad3, hPfxLen]; omega)]
  rw [X86.ptsTo_append (by simp only [List.length_append, hLen8, hLen1, hPad3]; omega)]
  rw [X86.ptsTo_append (by simp only [hLen8, hLen1]; omega)]
  rw [hPreLen]
  simp only [List.length_append, hLen8, hLen1, hPad3, hPfxLen]
  have ha9 : newBase + BitVec.ofNat 64 (8 + 1) = newBase + 9#64 := rfl
  have ha12 : newBase + BitVec.ofNat 64 (8 + 1 + 3) = newBase + 12#64 := rfl
  have haPtr : newBase + BitVec.ofNat 64 (8 + 1 + 3 + (4 + 16 * offUnits)) = newPtr := by
    dsimp only [newPtr]; congr 1; apply congrArg (BitVec.ofNat 64); omega
  have haTail : newBase + BitVec.ofNat 64 (16 + 16 * offUnits + bs.length) =
      newPtr + BitVec.ofNat 64 bs.length := by
    dsimp only [newPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ha9, ha12, haPtr, haTail, hPfxEq]
  -- Convert `tailBs` to `ptsToUninit` via `bupd`, merge with trailing `ptsToUninit`, and split into 4 pieces
  have hTailU :
      (X86.ptsTo (newPtr + BitVec.ofNat 64 bs.length) .full tailBs ∗
       X86.ptsToUninit (newBase + BitVec.ofNat 64 (13 + g.stride)) (newLen - (13 + g.stride))) ⊢
        |==>
          (X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
           X86.ptsToUninit (newPtr + BitVec.ofNat 64 newReq) newRem ∗
           X86.ptsToUninit newSlotEnd 1 ∗
           X86.ptsToUninit (newSlotEnd + 1#64) 3) := by
    refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.ptsTo_to_uninit _ _)) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
    rw [hTailBsLen]
    have hJoinAddr :
        newPtr + BitVec.ofNat 64 bs.length +
          BitVec.ofNat 64 (13 + g.stride - (16 + 16 * offUnits + bs.length)) =
        newBase + BitVec.ofNat 64 (13 + g.stride) := by
      dsimp only [newPtr]; rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      congr 1; apply congrArg (BitVec.ofNat 64); omega
    rw [← hJoinAddr]
    have hM := (X86.ptsToUninit_add (addr := newPtr + BitVec.ofNat 64 bs.length)
      (n := 13 + g.stride - (16 + 16 * offUnits + bs.length)) (m := newLen - (13 + g.stride)) (by omega)).symm
    rw [hM]
    have hTot : 13 + g.stride - (16 + 16 * offUnits + bs.length) + (newLen - (13 + g.stride)) =
        (newReq - bs.length) + (newRem + (1 + 3)) := by
      dsimp only [newRem, newStride, newLen, Pure.IB, Pure.UNIT]; omega
    rw [hTot]
    rw [X86.ptsToUninit_add (n := newReq - bs.length) (m := newRem + (1 + 3)) (by dsimp only [newRem, newStride, newLen, Pure.IB, Pure.UNIT]; omega)]
    rw [X86.ptsToUninit_add (n := newRem) (m := 1 + 3) (by dsimp only [newRem, newStride, newLen, Pure.IB, Pure.UNIT]; omega)]
    rw [X86.ptsToUninit_add (n := 1) (m := 3) (by omega)]
    have haR1 : newPtr + BitVec.ofNat 64 bs.length + BitVec.ofNat 64 (newReq - bs.length) =
        newPtr + BitVec.ofNat 64 newReq := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1; apply congrArg (BitVec.ofNat 64); omega
    have haR2 : newPtr + BitVec.ofNat 64 newReq + BitVec.ofNat 64 newRem = newSlotEnd := by
      dsimp only [newPtr, newRem, newStride, newSlotEnd, newLen, Pure.IB, Pure.UNIT]
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      congr 1; apply congrArg (BitVec.ofNat 64); omega
    rw [haR1, haR2]; sep_perm
  unfold X86.ptsToU64 X86.ptsToU8
  refine X86.Entails.trans (X86.Entails.of_eq (by sep_perm :
    _ = ((X86.ptsTo newBase .full (AsmCore.leBytes64 g.metaAddr) ∗
          X86.ptsTo (newBase + 8#64) .full [BitVec.ofNat 8 g.activeIdx] ∗
          X86.ptsTo (newBase + 9#64) .full pad3 ∗
          (if (offUnits == 0) = true then
             X86.ptsTo (newBase + 12#64) .full (Pure.ibHeaderBytes 0 oldRem offUnits)
           else
             X86.ptsTo (newBase + 12#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
             X86.ptsTo (newBase + 16#64) .full offPad ∗
             X86.ptsTo (newPtr - 4#64) .full (Pure.ibHeaderBytes 0 oldRem offUnits)) ∗
          X86.ptsTo newPtr .full bs) ∗
         (X86.ptsTo (newPtr + BitVec.ofNat 64 bs.length) .full tailBs ∗
          X86.ptsToUninit (newBase + BitVec.ofNat 64 (13 + g.stride)) (newLen - (13 + g.stride)))))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ hTailU) ?_
  refine X86.Entails.trans (X86.bupd_frame_l _ _) (X86.bupd_mono (X86.Entails.of_eq (by sep_perm)))


public theorem or12_mod64_eq (a b : Nat) (ha : a < 2 ^ 12) :
    (a ||| (((b % 2 ^ 64) <<< 12) % 2 ^ 64)) = (a + b * 4096) % 2 ^ 64 := by
  rw [Nat.add_comm a (b * 4096), show b * 4096 = 2 ^ 12 * b by omega]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_mul_add _ ha]
  by_cases h64 : i < 64
  · by_cases hi : i < 12
    · have hge : ¬(12 ≤ i) := by omega
      simp [h64, hi, hge]
    · have hge : 12 ≤ i := by omega
      have hlt : a < 2 ^ i := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) hge)
      have hsub : i - 12 < 64 := by omega
      simp [h64, hi, hge, hsub, Nat.testBit_lt_two_pow hlt]
  · have hlt : a < 2 ^ i := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega))
    simp [h64, Nat.testBit_lt_two_pow hlt]

public theorem bv_and_f000_eq (x : BitVec 64) :
    (x &&& 0xfffffffffffff000#64) = BitVec.ofNat 64 ((x.toNat / 4096) * 4096) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hM : (0xfffffffffffff000#64).getLsbD i = decide (12 ≤ i) := by
    have hAll : ∀ j : Fin 64, (0xfffffffffffff000#64).getLsbD j.1 = decide (12 ≤ j.1) := by decide
    exact hAll ⟨i, hi⟩
  rw [BitVec.getLsbD_and, hM, BitVec.getLsbD_ofNat,
    show (x.toNat / 4096) * 4096 = (x.toNat / 2 ^ 12) * 2 ^ 12 from rfl,
    Nat.testBit_mul_two_pow]
  by_cases h12 : 12 ≤ i
  · simp only [h12, decide_true, Bool.and_true, Bool.true_and, Nat.testBit_div_two_pow,
      show i - 12 + 12 = i by omega, hi]
    rfl
  · simp [h12]

public theorem packMetaFlags_mmap_val (fb : Bool) (mp : Nat) :
    Pure.packMetaFlags 0 fb 63 mp =
    BitVec.ofNat 64 ((if fb then 32 else 0) + 63 * 64 + mp * 4096) := by
  unfold Pure.packMetaFlags
  apply BitVec.eq_of_toNat_eq
  cases fb
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_or, BitVec.toNat_ofNat,
      BitVec.toNat_shiftLeft, Nat.zero_add]
    rw [show (0 % 32 % 2 ^ 64 ||| 0 % 2 ^ 64 ||| (63 % 64 % 2 ^ 64) <<< 6 % 2 ^ 64) = 63 * 64 by decide]
    exact or12_mod64_eq (63 * 64) mp (by decide)
  · simp only [↓reduceIte, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft]
    rw [show (0 % 32 % 2 ^ 64 ||| 32 % 2 ^ 64 ||| (63 % 64 % 2 ^ 64) <<< 6 % 2 ^ 64) = 32 + 63 * 64 by decide]
    exact or12_mod64_eq (32 + 63 * 64) mp (by decide)

public theorem packMetaFlags_mmap_and_f000 (fb : Bool) (mp : Nat) (hLt : mp * 4096 + 4096 < 2 ^ 64) :
    (Pure.packMetaFlags 0 fb 63 mp &&& 0xfffffffffffff000#64) = BitVec.ofNat 64 (mp * 4096) := by
  rw [packMetaFlags_mmap_val, bv_and_f000_eq]
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
  have hLt' : 4096 + mp * 4096 < 2 ^ 64 := by rw [Nat.add_comm]; exact hLt
  have h1 : 63 * 64 + mp * 4096 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (by decide : 63 * 64 ≤ 4096) _) hLt'
  have h2 : 32 + 63 * 64 + mp * 4096 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (by decide : 32 + 63 * 64 ≤ 4096) _) hLt'
  have h3 : mp * 4096 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hLt
  cases fb
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rw [Nat.mod_eq_of_lt h1, Nat.add_mul_div_right _ _ (by decide : 0 < 4096),
      show (63 * 64) / 4096 = 0 by decide, Nat.zero_add]
  · simp only [↓reduceIte]
    rw [Nat.mod_eq_of_lt h2, Nat.add_mul_div_right _ _ (by decide : 0 < 4096),
      show (32 + 63 * 64) / 4096 = 0 by decide, Nat.zero_add]

public theorem mmap_rawNew_and_f000 (offUnits newReq : Nat) (hLt : 16 * offUnits + newReq + 0x1013 < 2 ^ 64) :
    (BitVec.ofNat 64 (16 * offUnits + newReq + 0x1013) &&& 0xfffffffffffff000#64) =
    BitVec.ofNat 64 (Pure.mmapAllocPageBytes newReq (16 * offUnits)) := by
  rw [bv_and_f000_eq]
  unfold Pure.mmapAllocPageBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hLt]
  have hEq : 16 * offUnits + newReq + 0x1013 = newReq + 16 * offUnits + 20 + (4096 - 1) := by omega
  rw [hEq, Nat.mul_comm]

public theorem packMetaFlags_mmap_update (fb : Bool) (oldMp newMp : Nat)
    (hOldLt : oldMp * 4096 + 4096 < 2 ^ 64) (hNewLt : newMp * 4096 + 4096 < 2 ^ 64) :
    (BitVec.ofNat 64 (newMp * 4096) |||
     BitVec.zeroExtend 64 (BitVec.truncate 32 (Pure.packMetaFlags 0 fb 63 oldMp) &&& 0xfff#32)) =
    Pure.packMetaFlags 0 fb 63 newMp := by
  rw [packMetaFlags_mmap_val fb oldMp, packMetaFlags_mmap_val fb newMp]
  have hLo : ∀ (a b : Nat), a < 4096 → a + b * 4096 < 2 ^ 64 →
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (a + b * 4096)) &&& 0xfff#32) =
      BitVec.ofNat 64 a := by
    intro a b ha hab
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
    have h4095 : (4095 : Nat) % 2 ^ 32 = 2 ^ 12 - 1 := by decide
    rw [Nat.mod_eq_of_lt hab, h4095, Nat.and_two_pow_sub_one_eq_mod]
    have hM : ((a + b * 4096) % 2 ^ 32) % 2 ^ 12 = a := by
      have h1 : (a + b * 4096) % 2 ^ 12 = a := by
        rw [show b * 4096 = 2 ^ 12 * b by omega, Nat.add_comm, Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt ha
      have h2 : ((a + b * 4096) % 2 ^ 32) % 2 ^ 12 = (a + b * 4096) % 2 ^ 12 := by
        rw [show (2 ^ 32 : Nat) = 2 ^ 12 * 2 ^ 20 by decide, Nat.mod_mul_right_mod]
      rw [h2, h1]
    rw [hM]
  have hOrMod : ∀ (a b : Nat), a < 4096 → b * 4096 < 2 ^ 64 →
      (BitVec.ofNat 64 (b * 4096) ||| BitVec.ofNat 64 a) = BitVec.ofNat 64 (a + b * 4096) := by
    intro a b ha hb
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb,
      Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]
    rw [Nat.or_comm]
    have hEqB : b * 4096 = ((b % 2 ^ 64) <<< 12) % 2 ^ 64 := by
      rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
      exact (Nat.mod_eq_of_lt (by omega : b * 2 ^ 12 < 2 ^ 64)).symm
    conv => lhs; rw [hEqB]
    exact or12_mod64_eq a b ha
  have hNewLt' : newMp * 4096 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hNewLt
  have hOldLt' : 4096 + oldMp * 4096 < 2 ^ 64 := by rw [Nat.add_comm]; exact hOldLt
  cases fb
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    have h1 : 63 * 64 + oldMp * 4096 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right (by decide : 63 * 64 ≤ 4096) _) hOldLt'
    rw [hLo (63 * 64) oldMp (by decide) h1]
    exact hOrMod (63 * 64) newMp (by decide) hNewLt'
  · simp only [↓reduceIte]
    have h1 : 32 + 63 * 64 + oldMp * 4096 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right (by decide : 32 + 63 * 64 ≤ 4096) _) hOldLt'
    rw [hLo (32 + 63 * 64) oldMp (by decide) h1]
    exact hOrMod (32 + 63 * 64) newMp (by decide) hNewLt'

public theorem ibHeaderBytes_split3 (newPtr : BitVec 64) (remV offUnits : Nat) :
    X86.ptsTo (newPtr - 4#64) .full (Pure.ibHeaderBytes 0 remV offUnits) =
    (X86.ptsTo (newPtr - 4#64) .full [0#8] ∗
     X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [Pure.ibHdrByte 0 remV] ∗
     X86.ptsTo (newPtr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 offUnits))) := by
  unfold Pure.ibHeaderBytes
  have h1 : ([0#8, Pure.ibHdrByte 0 remV] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) =
      [0#8] ++ ([Pure.ibHdrByte 0 remV] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) := rfl
  rw [h1, X86.ptsTo_append (by simp [AsmCore.leBytes16]), X86.ptsTo_append (by simp [AsmCore.leBytes16])]
  simp only [List.length_cons, List.length_nil, Nat.zero_add]
  have ha1 : newPtr - 4#64 + 1#64 = newPtr + 0xfffffffffffffffd#64 := by bv_omega
  have ha2 : newPtr + 0xfffffffffffffffd#64 + 1#64 = newPtr - 2#64 := by bv_omega
  rw [ha1, ha2]

public theorem ibHdrByte_lo_zero (r : Nat) :
    (Pure.ibHdrByte 0 r &&& 0x1f#8) = BitVec.ofNat 8 0 := by
  unfold Pure.ibHdrByte Pure.ibHdrTag5
  by_cases h0 : r = 0
  · subst h0; decide
  · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h4 : r ≤ 4
    · simp only [h4, ↓reduceIte]
      have hAll : ∀ k : Fin 5, (BitVec.ofNat 8 (0 % 32 ||| k.1 <<< 5) &&& 0x1f#8) = 0#8 := by decide
      exact hAll ⟨r, Nat.lt_succ_of_le h4⟩
    · simp only [h4, ↓reduceIte]; decide

public theorem ibHdrByte_clear_hi (r : Nat) :
    BitVec.truncate 8 ((BitVec.zeroExtend 32 (Pure.ibHdrByte 0 r) &&& 0x1f#32) +
      BitVec.truncate 32 0#64) = Pure.ibHdrByte 0 0 := by
  unfold Pure.ibHdrByte Pure.ibHdrTag5
  by_cases h0 : r = 0
  · subst h0; decide
  · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h4 : r ≤ 4
    · simp only [h4, ↓reduceIte]
      have hAll : ∀ k : Fin 5,
          BitVec.truncate 8 ((BitVec.zeroExtend 32 (BitVec.ofNat 8 (0 % 32 ||| k.1 <<< 5)) &&& 0x1f#32) +
            BitVec.truncate 32 0#64) = BitVec.ofNat 8 (0 % 32 ||| 0 <<< 5) := by decide
      exact hAll ⟨r, Nat.lt_succ_of_le h4⟩
    · simp only [h4, ↓reduceIte]; decide

public theorem pageAlignUp_mul4096 (k : Nat) :
    AsmCore.pageAlignUp (k * 4096) = k * 4096 := by
  unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE
  rw [Nat.mul_comm k 4096, Nat.mul_add_div (by decide : 0 < 4096),
    show (4096 - 1) / 4096 = 0 by decide, Nat.add_zero, Nat.mul_comm]

public abbrev mmap63RestHeap (vg : VaGranularity) (pl : LinkPlacement)
    (st : Pure.MallocngState) (gPos : Nat) : X86.SepProp :=
  AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
  X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
  sepList MetaSlot (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
  sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
  sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
  FreeMetaRingSep st.freeMetaRing ∗
  X86.brkOwn st.brkStart st.brkCur ∗
  (if 0 < st.availMetaAreas then X86.protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) else X86.emp)


/-- Re-pack an unpacked `sc = 63` mmap group + split `SlabPool` back into
    `|==> MallocngHeapInv` (used when `__mremap` returns `MAP_FAILED`). -/
public theorem mmap63_restore_heap
    {vg : VaGranularity} {pl : LinkPlacement}
    {ptr : BitVec 64} {oldReq newReq physAvail slotsAvail : Nat}
    {st : Pure.MallocngState} {gPos oldAid offUnits : Nat}
    {pad3 offPad sufMid : List (BitVec 8)}
    (hgPos : gPos < st.groups.length)
    (hInv : Pure.MallocngStateInv st)
    (hVa : X86VaBounds st)
    (hPEq : ptr = (st.groups[gPos]'hgPos).slotAddr 0 + BitVec.ofNat 64 (Pure.UNIT * offUnits))
    (hLast0 : (st.groups[gPos]'hgPos).lastIdx = 0)
    (hMpPos : 0 < (st.groups[gPos]'hgPos).mapPages)
    (hSlEq : (st.groups[gPos]'hgPos).slots = [.userAlloc oldAid oldReq offUnits])
    (hOldLeNew : (st.groups[gPos]'hgPos).mapPages * 4096 ≤ Pure.mmapAllocPageBytes newReq (16 * offUnits))
    (hDiffPhysLe : Pure.mmapAllocPageBytes newReq (16 * offUnits) - (st.groups[gPos]'hgPos).mapPages * 4096 ≤ physAvail)
    (hSlotsGe2 : 2 ≤ slotsAvail)
    (hP3 : pad3.length = 3)
    (hOP : offPad.length = (if offUnits == 0 then 0 else Pure.UNIT * offUnits - 4))
    (hSM : sufMid.length = (let oldRem := ((st.groups[gPos]'hgPos).stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq);
      if oldRem == 0 then 0 else if oldRem ≤ 4 then oldRem - 1 else if oldRem == 5 then 0 else oldRem - 6)) :
    let g := st.groups[gPos]'hgPos
    let oldLen := g.mapPages * 4096
    let newLen := Pure.mmapAllocPageBytes newReq (16 * offUnits)
    let oldRem := (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq)
    (X86.ptsToU64 g.groupAddr .full g.metaAddr ∗
     X86.ptsToU8 (g.groupAddr + 8#64) .full (BitVec.ofNat 8 g.activeIdx) ∗
     X86.ptsTo (g.groupAddr + 9#64) .full pad3 ∗
     (if (offUnits == 0) = true then
        X86.ptsTo (g.slotAddr 0 - 4#64) .full (Pure.ibHeaderBytes 0 oldRem offUnits)
      else
        X86.ptsTo (g.slotAddr 0 - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
        X86.ptsTo (g.slotAddr 0) .full offPad ∗
        X86.ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes 0 oldRem offUnits)) ∗
     (if (oldRem == 0) = true then X86.emp
      else if oldRem ≤ 4 then
        X86.ptsToU8 (ptr + BitVec.ofNat 64 oldReq) .full 0#8 ∗
        X86.ptsTo (ptr + BitVec.ofNat 64 oldReq + 1#64) .full sufMid
      else if (oldRem == 5) = true then
        X86.ptsTo (g.slotEndAddr 0 - 5#64) .full ([0#8] ++ AsmCore.leBytes32 5#32)
      else
        X86.ptsToU8 (ptr + BitVec.ofNat 64 oldReq) .full 0#8 ∗
        X86.ptsTo (ptr + BitVec.ofNat 64 oldReq + 1#64) .full sufMid ∗
        X86.ptsTo (g.slotEndAddr 0 - 5#64) .full ([0#8] ++ AsmCore.leBytes32 (BitVec.ofNat 32 oldRem))) ∗
     X86.ptsToU8 (g.slotEndAddr 0) .full 0#8 ∗
     X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + g.stride)) (oldLen - (13 + g.stride)) ∗
     x86VmResources.anonRange g.groupAddr oldLen ∗
     X86.vmaTokenAt vg g.groupAddr oldLen ∗
     X86.ptsToU64 (g.metaAddr + 0#64) .full g.prevMeta ∗
     X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
     X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
     X86.ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
     X86.ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
     X86.ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
     X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
     sepList MetaSlot (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
     sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
     sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
     FreeMetaRingSep st.freeMetaRing ∗
     X86.brkOwn st.brkStart st.brkCur ∗
     SlabPool x86VmResources vg (physAvail - (newLen - oldLen)) (slotsAvail - 2) ∗
     X86.physMemOwn (newLen - oldLen) ∗
     X86.vaSlotsAt vg 2) ⊢
    |==> MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st := by
  intro g oldLen newLen oldRem
  have hMetaSplit := sepList_extract MetaSlot st.groups gPos hgPos
  have hGrpSplit := sepList_extract (GroupAt x86VmResources vg) st.groups gPos hgPos
  have hSlabRestore :
      (SlabPool x86VmResources vg (physAvail - (newLen - oldLen)) (slotsAvail - 2) ∗
       X86.physMemOwn (newLen - oldLen) ∗
       X86.vaSlotsAt vg 2) ⊢
      SlabPool x86VmResources vg physAvail slotsAvail := by
    have hP : (physAvail - (newLen - oldLen)) + (newLen - oldLen) = physAvail := by
      dsimp only [newLen, oldLen, g] at *; omega
    have hS : (slotsAvail - 2) + 2 = slotsAvail := by omega
    conv => rhs; rw [← hP, ← hS]
    refine X86.Entails.trans (by unfold VaSlots x86VmResources; sep_perm :
      _ ⊢ (x86VmResources.physMem (newLen - oldLen) ∗
           (VaSlots x86VmResources vg 2 ∗
            SlabPool x86VmResources vg (physAvail - (newLen - oldLen)) (slotsAvail - 2)))) ?_
    exact X86.Entails.trans (X86.sepConj_mono_right _ slabPool_credit_slots) slabPool_credit_phys
  have hP3U : X86.ptsTo (g.groupAddr + 9#64) .full pad3 ⊢ |==> X86.ptsToUninit (g.groupAddr + 9#64) 3 := by
    rw [← hP3]; exact X86.ptsTo_to_uninit _ _
  have hOPU :
      (if (offUnits == 0) = true then
         X86.ptsTo (g.slotAddr 0 - 4#64) .full (Pure.ibHeaderBytes 0 oldRem offUnits)
       else
         X86.ptsTo (g.slotAddr 0 - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
         X86.ptsTo (g.slotAddr 0) .full offPad ∗
         X86.ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes 0 oldRem offUnits)) ⊢
      |==> activeSlotPrefixSep (g.slotAddr 0) 0 oldRem 0 offUnits := by
    unfold activeSlotPrefixSep
    simp only [Nat.zero_add]
    by_cases h : offUnits = 0
    · subst h; simp only [beq_self_eq_true, ↓reduceIte]; exact X86.bupd_intro _
    · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte] at hOP ⊢
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (g.slotAddr 0) .full offPad ∗
             (X86.ptsTo (g.slotAddr 0 - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
              X86.ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes 0 oldRem offUnits)))) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.ptsTo_to_uninit _ _)) ?_
      rw [hOP]
      exact X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono (X86.Entails.of_eq (by
        have hP : g.slotAddr 0 + BitVec.ofNat 64 (Pure.UNIT * offUnits) = ptr := hPEq.symm
        rw [hP]; sep_perm)))
  have hSMU :
      (if (oldRem == 0) = true then X86.emp
       else if oldRem ≤ 4 then
         X86.ptsToU8 (ptr + BitVec.ofNat 64 oldReq) .full 0#8 ∗
         X86.ptsTo (ptr + BitVec.ofNat 64 oldReq + 1#64) .full sufMid
       else if (oldRem == 5) = true then
         X86.ptsTo (g.slotEndAddr 0 - 5#64) .full ([0#8] ++ AsmCore.leBytes32 5#32)
       else
         X86.ptsToU8 (ptr + BitVec.ofNat 64 oldReq) .full 0#8 ∗
         X86.ptsTo (ptr + BitVec.ofNat 64 oldReq + 1#64) .full sufMid ∗
         X86.ptsTo (g.slotEndAddr 0 - 5#64) .full ([0#8] ++ AsmCore.leBytes32 (BitVec.ofNat 32 oldRem))) ⊢
      |==> activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr 0) oldRem := by
    unfold activeSlotSuffixSep
    by_cases hr0 : oldRem = 0
    · simp only [hr0, beq_self_eq_true, ↓reduceIte]; exact X86.bupd_intro _
    · have hne0 : (oldRem == 0) = false := beq_false_of_ne hr0
      by_cases hr4 : oldRem ≤ 4
      · have hSM' : sufMid.length = oldRem - 1 := by
          have h1 := hSM
          change sufMid.length = (if (oldRem == 0) = true then 0 else if oldRem ≤ 4 then oldRem - 1 else if (oldRem == 5) = true then 0 else oldRem - 6) at h1
          simp only [hne0, Bool.false_eq_true, ↓reduceIte, hr4] at h1; exact h1
        simp only [hne0, Bool.false_eq_true, ↓reduceIte, hr4]
        refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.ptsTo_to_uninit _ _)) ?_
        rw [hSM']; exact X86.bupd_frame_l _ _
      · by_cases hr5 : oldRem = 5
        · simp only [hne0, Bool.false_eq_true, ↓reduceIte, hr4, show (oldRem == 5) = true by simp [hr5]]
          exact X86.bupd_intro _
        · have hSM' : sufMid.length = oldRem - 6 := by
            have h1 := hSM
            change sufMid.length = (if (oldRem == 0) = true then 0 else if oldRem ≤ 4 then oldRem - 1 else if (oldRem == 5) = true then 0 else oldRem - 6) at h1
            simp only [hne0, Bool.false_eq_true, ↓reduceIte, hr4, beq_false_of_ne hr5] at h1; exact h1
          simp only [hne0, Bool.false_eq_true, ↓reduceIte, hr4, beq_false_of_ne hr5]
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ (X86.ptsTo (ptr + BitVec.ofNat 64 oldReq + 1#64) .full sufMid ∗
                 (X86.ptsToU8 (ptr + BitVec.ofNat 64 oldReq) .full 0#8 ∗
                  X86.ptsTo (g.slotEndAddr 0 - 5#64) .full ([0#8] ++ AsmCore.leBytes32 (BitVec.ofNat 32 oldRem))))) ?_
          refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.ptsTo_to_uninit _ _)) ?_
          rw [hSM']
          exact X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono (X86.Entails.of_eq (by sep_perm)))
  refine X86.Entails.trans (X86.Entails.of_eq (by sep_perm :
    _ = (X86.ptsTo (g.groupAddr + 9#64) .full pad3 ∗
         (if (offUnits == 0) = true then
            X86.ptsTo (g.slotAddr 0 - 4#64) .full (Pure.ibHeaderBytes 0 oldRem offUnits)
          else
            X86.ptsTo (g.slotAddr 0 - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
            X86.ptsTo (g.slotAddr 0) .full offPad ∗
            X86.ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes 0 oldRem offUnits)) ∗
         (if (oldRem == 0) = true then X86.emp
          else if oldRem ≤ 4 then
            X86.ptsToU8 (ptr + BitVec.ofNat 64 oldReq) .full 0#8 ∗
            X86.ptsTo (ptr + BitVec.ofNat 64 oldReq + 1#64) .full sufMid
          else if (oldRem == 5) = true then
            X86.ptsTo (g.slotEndAddr 0 - 5#64) .full ([0#8] ++ AsmCore.leBytes32 5#32)
          else
            X86.ptsToU8 (ptr + BitVec.ofNat 64 oldReq) .full 0#8 ∗
            X86.ptsTo (ptr + BitVec.ofNat 64 oldReq + 1#64) .full sufMid ∗
            X86.ptsTo (g.slotEndAddr 0 - 5#64) .full ([0#8] ++ AsmCore.leBytes32 (BitVec.ofNat 32 oldRem))) ∗
         (SlabPool x86VmResources vg (physAvail - (newLen - oldLen)) (slotsAvail - 2) ∗
          X86.physMemOwn (newLen - oldLen) ∗
          X86.vaSlotsAt vg 2) ∗ _))) ?_
  refine X86.Entails.trans (X86.sepConj_mono hP3U (X86.sepConj_mono hOPU (X86.sepConj_mono hSMU (X86.sepConj_mono_left _ hSlabRestore)))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.bupd_frame_r _ _))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_sepConj _ _)) ?_
  refine X86.Entails.trans (X86.bupd_sepConj _ _) (X86.bupd_mono ?_)
  unfold MallocngHeapInv
  rw [hMetaSplit, hGrpSplit]
  have hMetaG :
      (X86.ptsToU64 (g.metaAddr + 0#64) .full g.prevMeta ∗
       X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
       X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
       X86.ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
       X86.ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
       X86.ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages)) =
      MetaSlot g := by
    unfold MetaSlot
    simp only [Pure.META_OFF_PREV, Pure.META_OFF_NEXT, Pure.META_OFF_MEM,
      Pure.META_OFF_AVAIL_MASK, Pure.META_OFF_FREED_MASK, Pure.META_OFF_FLAGS]
  have hGrpG :
      (X86.ptsToU64 g.groupAddr .full g.metaAddr ∗
       X86.ptsToU8 (g.groupAddr + 8#64) .full (BitVec.ofNat 8 g.activeIdx) ∗
       X86.ptsToUninit (g.groupAddr + 9#64) 3 ∗
       activeSlotPrefixSep (g.slotAddr 0) 0 oldRem 0 offUnits ∗
       activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr 0) oldRem ∗
       X86.ptsToU8 (g.slotEndAddr 0) .full 0#8 ∗
       X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + g.stride)) (oldLen - (13 + g.stride)) ∗
       x86VmResources.anonRange g.groupAddr oldLen ∗
       X86.vmaTokenAt vg g.groupAddr oldLen) =
      GroupAt x86VmResources vg g := by
    unfold GroupAt GroupActiveIdxAt SlotAt x86VmResources
    dsimp only
    rw [hSlEq, hLast0]; simp only [show 0 < g.mapPages by omega, ↓reduceIte]
    have hGPhys : g.physBytes = oldLen := rfl
    rw [hGPhys]
    simp only [List.zipIdx_cons, List.zipIdx_nil, Nat.zero_add,
      sepList_cons, sepList_nil, X86.sepConj_emp, Nat.one_mul, Nat.zero_mul]
    have hPEnd0 : g.slotAddr 0 + BitVec.ofNat 64 (Pure.UNIT * offUnits + oldReq) =
        ptr + BitVec.ofNat 64 oldReq := by
      rw [hPEq, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hPEnd0]
    dsimp only [oldRem, oldLen]
    sep_perm
  refine X86.pure_sepConj_intro_left ⟨hInv, hVa⟩ (X86.Entails.of_eq (by
    change _ = (AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
      X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
      (MetaSlot g ∗ sepList MetaSlot (st.groups.take gPos ++ st.groups.drop (gPos + 1))) ∗
      (GroupAt x86VmResources vg g ∗ sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1))) ∗
      sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
      FreeMetaRingSep st.freeMetaRing ∗
      X86.brkOwn st.brkStart st.brkCur ∗
      SlabPool x86VmResources vg physAvail slotsAvail)
    rw [← hMetaG, ← hGrpG]
    sep_perm))

/-- Materialize `X86.ptsToUninit` in the precondition of a `FnSpecAt` into an arbitrary
    quantified byte list `bs` of length `len`. -/
public theorem fnSpecAt_materialize_uninit {cfg : X86.RunCfg} {pc : BitVec 64} {ctx : X86.SepProp}
    {cc : CallConv X86Loc} {sn : Nat} {tls : Option (BitVec 64)} {ccId : CallConvId}
    {addr : BitVec 64} {len : Nat}
    {preRest : List Val → X86.SepProp} {post : List Val → List Val → X86.SepProp}
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      FnSpecAt cfg pc ctx
        { cc := cc, stackNeed := sn, tls := tls
          spec := { cc := ccId, pre := fun args => X86.ptsTo addr .full bs ∗ preRest args, post := post } }) :
    FnSpecAt cfg pc ctx
      { cc := cc, stackNeed := sn, tls := tls
        spec := { cc := ccId, pre := fun args => X86.ptsToUninit addr len ∗ preRest args, post := post } } := by
  intro rb retAddr cap hsp hdf hcap
  dsimp only
  refine X86.Reaches.mono_pre (P' := X86.ptsToUninit addr len ∗
      (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
       X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
       preRest (readCallConvArgs cc rb))) (by sep_perm) ?_
  refine X86.Reaches.materialize_uninit addr len fun bs hbs => ?_
  have h1 := h bs hbs rb retAddr cap hsp hdf hcap
  dsimp only at h1
  exact X86.Reaches.mono_pre (by sep_perm) h1

/-- Materialized `sc = 63` mmap group spatial predicate (before packing with payload `bs`/`bsTail`). -/
@[expose] public def mmap63MatGroup (vg : VaGranularity) (g : Pure.GroupDesc)
    (oldReq offUnits : Nat) (ptr : BitVec 64)
    (pad3 offPad sufMid : List (BitVec 8)) : X86.SepProp :=
  let r := (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq)
  let pEnd := ptr + BitVec.ofNat 64 oldReq
  let slotEnd := g.slotEndAddr 0
  X86.ptsToU64 g.groupAddr .full g.metaAddr ∗
  X86.ptsToU8 (g.groupAddr + 8#64) .full (BitVec.ofNat 8 g.activeIdx) ∗
  X86.ptsTo (g.groupAddr + 9#64) .full pad3 ∗
  (if offUnits == 0 then
     X86.ptsTo (g.slotAddr 0 - 4#64) .full (Pure.ibHeaderBytes 0 r offUnits)
   else
     X86.ptsTo (g.slotAddr 0 - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
     X86.ptsTo (g.slotAddr 0) .full offPad ∗
     X86.ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes 0 r offUnits)) ∗
  (if r == 0 then X86.emp
   else if r ≤ 4 then X86.ptsToU8 pEnd .full 0#8 ∗ X86.ptsTo (pEnd + 1#64) .full sufMid
   else if r == 5 then X86.ptsTo (slotEnd - 5#64) .full ([0#8] ++ AsmCore.leBytes32 5#32)
   else X86.ptsToU8 pEnd .full 0#8 ∗ X86.ptsTo (pEnd + 1#64) .full sufMid ∗
        X86.ptsTo (slotEnd - 5#64) .full ([0#8] ++ AsmCore.leBytes32 (BitVec.ofNat 32 r))) ∗
  X86.ptsToU8 slotEnd .full 0#8 ∗
  X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + g.stride)) (g.mapPages * 4096 - (13 + g.stride)) ∗
  x86VmResources.anonRange g.groupAddr (g.mapPages * 4096) ∗
  X86.vmaTokenAt vg g.groupAddr (g.mapPages * 4096)

/-- Re-abstract a materialized `mmap63MatGroup` back into `|==> GroupAt x86VmResources vg g`. -/
public theorem mmap63MatGroup_to_groupAt (vg : VaGranularity) (g : Pure.GroupDesc)
    (oldAid oldReq offUnits : Nat) (ptr : BitVec 64)
    (pad3 offPad sufMid : List (BitVec 8))
    (hLast0 : g.lastIdx = 0) (hMpPos : 0 < g.mapPages)
    (hSlLen : g.slots.length = 1)
    (hSl0 : g.slots[0]'(by omega) = .userAlloc oldAid oldReq offUnits)
    (hPEq : ptr = g.slotAddr 0 + BitVec.ofNat 64 (Pure.UNIT * offUnits))
    (hP3 : pad3.length = 3)
    (hOP : offPad.length = if offUnits == 0 then 0 else Pure.UNIT * offUnits - 4)
    (hSM : sufMid.length =
      let r := (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq)
      if r == 0 then 0 else if r ≤ 4 then r - 1 else if r == 5 then 0 else r - 6) :
    mmap63MatGroup vg g oldReq offUnits ptr pad3 offPad sufMid ⊢
      |==> GroupAt x86VmResources vg g := by
  let oldRem := (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq)
  have hSlEq : g.slots = [.userAlloc oldAid oldReq offUnits] := by
    cases hL : g.slots with
    | nil => simp [hL] at hSlLen
    | cons x xs =>
      cases xs with
      | nil =>
        have h0 : g.slots[0]'(by omega) = x := by simp [hL]
        rw [hSl0] at h0; subst h0; rfl
      | cons _ _ => simp [hL] at hSlLen
  have hPEnd0 : g.slotAddr 0 + BitVec.ofNat 64 (Pure.UNIT * offUnits + oldReq) =
      ptr + BitVec.ofNat 64 oldReq := by
    rw [hPEq, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hPadU : X86.ptsTo (g.groupAddr + 9#64) .full pad3 ⊢ |==> X86.ptsToUninit (g.groupAddr + 9#64) 3 := by
    simpa [hP3] using X86.ptsTo_to_uninit (g.groupAddr + 9#64) pad3
  have hPfxU :
      (if offUnits == 0 then
         X86.ptsTo (g.slotAddr 0 - 4#64) .full (Pure.ibHeaderBytes 0 oldRem offUnits)
       else
         X86.ptsTo (g.slotAddr 0 - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
         X86.ptsTo (g.slotAddr 0) .full offPad ∗
         X86.ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes 0 oldRem offUnits)) ⊢
      |==> activeSlotPrefixSep (g.slotAddr 0) 0 oldRem 0 offUnits := by
    unfold activeSlotPrefixSep
    by_cases hOff0 : offUnits = 0
    · subst hOff0; simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_add]
      exact X86.bupd_intro _
    · have hOffF : (offUnits == 0) = false := beq_false_of_ne hOff0
      simp only [hOffF, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      rw [← hPEq]
      have hOP' : offPad.length = Pure.UNIT * offUnits - 4 := by simpa [hOffF] using hOP
      have hU : X86.ptsTo (g.slotAddr 0) .full offPad ⊢
          |==> X86.ptsToUninit (g.slotAddr 0) (Pure.UNIT * offUnits - 4) := by
        simpa [hOP'] using X86.ptsTo_to_uninit (g.slotAddr 0) offPad
      refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hU)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_frame_r _ _)) ?_
      refine X86.Entails.trans (X86.bupd_frame_l _ _) (X86.bupd_mono (by sep_perm))
  have hSufU :
      (if oldRem == 0 then X86.emp
       else if oldRem ≤ 4 then
         X86.ptsToU8 (ptr + BitVec.ofNat 64 oldReq) .full 0#8 ∗
         X86.ptsTo (ptr + BitVec.ofNat 64 oldReq + 1#64) .full sufMid
       else if oldRem == 5 then
         X86.ptsTo (g.slotEndAddr 0 - 5#64) .full ([0#8] ++ AsmCore.leBytes32 5#32)
       else
         X86.ptsToU8 (ptr + BitVec.ofNat 64 oldReq) .full 0#8 ∗
         X86.ptsTo (ptr + BitVec.ofNat 64 oldReq + 1#64) .full sufMid ∗
         X86.ptsTo (g.slotEndAddr 0 - 5#64) .full ([0#8] ++ AsmCore.leBytes32 (BitVec.ofNat 32 oldRem))) ⊢
      |==> activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr 0) oldRem := by
    unfold activeSlotSuffixSep
    by_cases hR0 : oldRem = 0
    · simp only [hR0, beq_self_eq_true, ↓reduceIte]; exact X86.bupd_intro _
    · have hR0F : (oldRem == 0) = false := beq_false_of_ne hR0
      simp only [hR0F, Bool.false_eq_true, ↓reduceIte]
      by_cases hR4 : oldRem ≤ 4
      · simp only [hR4, ↓reduceIte]
        have hSM' : sufMid.length = oldRem - 1 := by simpa [oldRem, hR0F, hR4] using hSM
        have hU : X86.ptsTo (ptr + BitVec.ofNat 64 oldReq + 1#64) .full sufMid ⊢
            |==> X86.ptsToUninit (ptr + BitVec.ofNat 64 oldReq + 1#64) (oldRem - 1) := by
          simpa [hSM'] using X86.ptsTo_to_uninit (ptr + BitVec.ofNat 64 oldReq + 1#64) sufMid
        refine X86.Entails.trans (X86.sepConj_mono_right _ hU) ?_
        exact X86.Entails.trans (X86.bupd_frame_l _ _) (X86.bupd_mono X86.Entails.rfl)
      · simp only [hR4, ↓reduceIte]
        by_cases hR5 : oldRem = 5
        · simp only [hR5, beq_self_eq_true, ↓reduceIte]; exact X86.bupd_intro _
        · have hR5F : (oldRem == 5) = false := beq_false_of_ne hR5
          simp only [hR5F, Bool.false_eq_true, ↓reduceIte]
          have hSM' : sufMid.length = oldRem - 6 := by simpa [oldRem, hR0F, hR4, hR5F] using hSM
          have hU : X86.ptsTo (ptr + BitVec.ofNat 64 oldReq + 1#64) .full sufMid ⊢
              |==> X86.ptsToUninit (ptr + BitVec.ofNat 64 oldReq + 1#64) (oldRem - 6) := by
            simpa [hSM'] using X86.ptsTo_to_uninit (ptr + BitVec.ofNat 64 oldReq + 1#64) sufMid
          refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hU)) ?_
          refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_frame_r _ _)) ?_
          refine X86.Entails.trans (X86.bupd_frame_l _ _) (X86.bupd_mono (by sep_perm))
  unfold mmap63MatGroup
  dsimp only
  refine X86.Entails.trans (by
    dsimp only [oldRem]; sep_perm :
    _ ⊢ (X86.ptsTo (g.groupAddr + 9#64) .full pad3 ∗
         (if offUnits == 0 then
            X86.ptsTo (g.slotAddr 0 - 4#64) .full (Pure.ibHeaderBytes 0 oldRem offUnits)
          else
            X86.ptsTo (g.slotAddr 0 - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
            X86.ptsTo (g.slotAddr 0) .full offPad ∗
            X86.ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes 0 oldRem offUnits)) ∗
         (if oldRem == 0 then X86.emp
          else if oldRem ≤ 4 then
            X86.ptsToU8 (ptr + BitVec.ofNat 64 oldReq) .full 0#8 ∗
            X86.ptsTo (ptr + BitVec.ofNat 64 oldReq + 1#64) .full sufMid
          else if oldRem == 5 then
            X86.ptsTo (g.slotEndAddr 0 - 5#64) .full ([0#8] ++ AsmCore.leBytes32 5#32)
          else
            X86.ptsToU8 (ptr + BitVec.ofNat 64 oldReq) .full 0#8 ∗
            X86.ptsTo (ptr + BitVec.ofNat 64 oldReq + 1#64) .full sufMid ∗
            X86.ptsTo (g.slotEndAddr 0 - 5#64) .full ([0#8] ++ AsmCore.leBytes32 (BitVec.ofNat 32 oldRem))) ∗
         (X86.ptsToU64 g.groupAddr .full g.metaAddr ∗
          X86.ptsToU8 (g.groupAddr + 8#64) .full (BitVec.ofNat 8 g.activeIdx) ∗
          X86.ptsToU8 (g.slotEndAddr 0) .full 0#8 ∗
          X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + g.stride)) (g.mapPages * 4096 - (13 + g.stride)) ∗
          x86VmResources.anonRange g.groupAddr (g.mapPages * 4096) ∗
          X86.vmaTokenAt vg g.groupAddr (g.mapPages * 4096)))) ?_
  refine X86.Entails.trans (X86.sepConj_mono hPadU (X86.sepConj_mono hPfxU (X86.sepConj_mono_left _ hSufU))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.bupd_frame_r _ _))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_sepConj _ _)) ?_
  refine X86.Entails.trans (X86.bupd_sepConj _ _) (X86.bupd_mono (X86.Entails.of_eq ?_))
  unfold GroupAt GroupActiveIdxAt SlotAt x86VmResources
  dsimp only
  rw [hSlEq, hLast0]; simp only [hMpPos, ↓reduceIte]
  have hGPhys : g.physBytes = g.mapPages * 4096 := rfl
  rw [hGPhys]
  simp only [List.zipIdx_cons, List.zipIdx_nil, Nat.zero_add,
    sepList_cons, sepList_nil, X86.sepConj_emp, Nat.one_mul, Nat.zero_mul]
  rw [hPEnd0]
  dsimp only [oldRem]
  sep_perm

/-- Materialize an `sc = 63` `GroupAt` inside a `FnSpecAt` precondition into `mmap63MatGroup`. -/
public theorem fnSpecAt_materialize_mmap63Group {cfg : X86.RunCfg} {pc : BitVec 64} {ctx : X86.SepProp}
    {cc : CallConv X86Loc} {sn : Nat} {tls : Option (BitVec 64)} {ccId : CallConvId}
    {vg : VaGranularity} {g : Pure.GroupDesc} {oldAid oldReq offUnits : Nat} {ptr : BitVec 64}
    {preRest : List Val → X86.SepProp} {post : List Val → List Val → X86.SepProp}
    (hLast0 : g.lastIdx = 0) (hMpPos : 0 < g.mapPages)
    (hSlLen : g.slots.length = 1)
    (hSl0 : g.slots[0]'(by omega) = .userAlloc oldAid oldReq offUnits)
    (hPEq : ptr = g.slotAddr 0 + BitVec.ofNat 64 (Pure.UNIT * offUnits))
    (h : ∀ (pad3 offPad sufMid : List (BitVec 8)),
      pad3.length = 3 →
      offPad.length = (if offUnits == 0 then 0 else Pure.UNIT * offUnits - 4) →
      sufMid.length = (let r := (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq);
        if r == 0 then 0 else if r ≤ 4 then r - 1 else if r == 5 then 0 else r - 6) →
      FnSpecAt cfg pc ctx
        { cc := cc, stackNeed := sn, tls := tls
          spec :=
            { cc := ccId
              pre := fun args => mmap63MatGroup vg g oldReq offUnits ptr pad3 offPad sufMid ∗ preRest args
              post := post } }) :
    FnSpecAt cfg pc ctx
      { cc := cc, stackNeed := sn, tls := tls
        spec := { cc := ccId, pre := fun args => GroupAt x86VmResources vg g ∗ preRest args, post := post } } := by
  let oldRem := (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq)
  have hSlEq : g.slots = [.userAlloc oldAid oldReq offUnits] := by
    cases hL : g.slots with
    | nil => simp [hL] at hSlLen
    | cons x xs =>
      cases xs with
      | nil =>
        have h0 : g.slots[0]'(by omega) = x := by simp [hL]
        rw [hSl0] at h0; subst h0; rfl
      | cons _ _ => simp [hL] at hSlLen
  have hPEnd0 : g.slotAddr 0 + BitVec.ofNat 64 (Pure.UNIT * offUnits + oldReq) =
      ptr + BitVec.ofNat 64 oldReq := by
    rw [hPEq, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hGrpOpen : GroupAt x86VmResources vg g =
      (X86.ptsToUninit (g.groupAddr + 9#64) 3 ∗
       activeSlotPrefixSep (g.slotAddr 0) 0 oldRem 0 offUnits ∗
       activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr 0) oldRem ∗
       X86.ptsToU64 g.groupAddr .full g.metaAddr ∗
       X86.ptsToU8 (g.groupAddr + 8#64) .full (BitVec.ofNat 8 g.activeIdx) ∗
       X86.ptsToU8 (g.slotEndAddr 0) .full 0#8 ∗
       X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + g.stride)) (g.mapPages * 4096 - (13 + g.stride)) ∗
       x86VmResources.anonRange g.groupAddr (g.mapPages * 4096) ∗
       X86.vmaTokenAt vg g.groupAddr (g.mapPages * 4096)) := by
    unfold GroupAt GroupActiveIdxAt SlotAt x86VmResources
    dsimp only
    rw [hSlEq, hLast0]; simp only [show 0 < g.mapPages by omega, ↓reduceIte]
    have hGPhys : g.physBytes = g.mapPages * 4096 := rfl
    rw [hGPhys]
    simp only [List.zipIdx_cons, List.zipIdx_nil, Nat.zero_add,
      sepList_cons, sepList_nil, X86.sepConj_emp, Nat.one_mul, Nat.zero_mul]
    rw [hPEnd0]
    dsimp only [oldRem]
    sep_perm
  intro rb retAddr cap hsp hdf hcap
  dsimp only
  rw [hGrpOpen]
  refine X86.Reaches.mono_pre (P' := X86.ptsToUninit (g.groupAddr + 9#64) 3 ∗
      (activeSlotPrefixSep (g.slotAddr 0) 0 oldRem 0 offUnits ∗
       activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr 0) oldRem ∗
       X86.ptsToU64 g.groupAddr .full g.metaAddr ∗
       X86.ptsToU8 (g.groupAddr + 8#64) .full (BitVec.ofNat 8 g.activeIdx) ∗
       X86.ptsToU8 (g.slotEndAddr 0) .full 0#8 ∗
       X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + g.stride)) (g.mapPages * 4096 - (13 + g.stride)) ∗
       x86VmResources.anonRange g.groupAddr (g.mapPages * 4096) ∗
       X86.vmaTokenAt vg g.groupAddr (g.mapPages * 4096) ∗
       ctx ∗ ProofLib.X86.ABI.tlsRes tls ∗ x86V4Arch.ditInv .erased ∗
       X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
       X86.stackBytes (rb.readReg64 .rsp) cap ∗
       preRest (ProofLib.X86.ABI.readCallConvArgs cc rb))) (by sep_perm) ?_
  refine X86.Reaches.materialize_uninit (g.groupAddr + 9#64) 3 fun pad3 hP3 => ?_
  -- Materialize `offPad`
  let postFn : BitVec 64 → X86.SepProp := fun pc' => ⌜pc' = retAddr⌝ ∗
    ∃ₛ rb', ⌜ProofLib.X86.ABI.SysvPreserved cc rb rb'⌝ ∗
      X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) cap ∗
      post (ProofLib.X86.ABI.readCallConvArgs cc rb) (ProofLib.X86.ABI.readCallConvRets cc rb')
  have hAfterOff : ∀ (offPad : List (BitVec 8))
      (hOP : offPad.length = if offUnits == 0 then 0 else Pure.UNIT * offUnits - 4),
      X86.Reaches cfg pc
        (activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr 0) oldRem ∗
         (if offUnits == 0 then
            X86.ptsTo (g.slotAddr 0 - 4#64) .full (Pure.ibHeaderBytes 0 oldRem offUnits)
          else
            X86.ptsTo (g.slotAddr 0 - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
            X86.ptsTo (g.slotAddr 0) .full offPad ∗
            X86.ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes 0 oldRem offUnits)) ∗
         X86.ptsTo (g.groupAddr + 9#64) .full pad3 ∗
         X86.ptsToU64 g.groupAddr .full g.metaAddr ∗
         X86.ptsToU8 (g.groupAddr + 8#64) .full (BitVec.ofNat 8 g.activeIdx) ∗
         X86.ptsToU8 (g.slotEndAddr 0) .full 0#8 ∗
         X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + g.stride)) (g.mapPages * 4096 - (13 + g.stride)) ∗
         x86VmResources.anonRange g.groupAddr (g.mapPages * 4096) ∗
         X86.vmaTokenAt vg g.groupAddr (g.mapPages * 4096) ∗
         ctx ∗ ProofLib.X86.ABI.tlsRes tls ∗ x86V4Arch.ditInv .erased ∗
         X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
         X86.stackBytes (rb.readReg64 .rsp) cap ∗
         preRest (ProofLib.X86.ABI.readCallConvArgs cc rb))
        postFn := by
    intro offPad hOP
    have hDone : ∀ (sufMid : List (BitVec 8))
        (hSM : sufMid.length = if oldRem == 0 then 0 else if oldRem ≤ 4 then oldRem - 1 else if oldRem == 5 then 0 else oldRem - 6),
        X86.Reaches cfg pc
          ((if oldRem == 0 then X86.emp
            else if oldRem ≤ 4 then
              X86.ptsToU8 (ptr + BitVec.ofNat 64 oldReq) .full 0#8 ∗
              X86.ptsTo (ptr + BitVec.ofNat 64 oldReq + 1#64) .full sufMid
            else if oldRem == 5 then
              X86.ptsTo (g.slotEndAddr 0 - 5#64) .full ([0#8] ++ AsmCore.leBytes32 5#32)
            else
              X86.ptsToU8 (ptr + BitVec.ofNat 64 oldReq) .full 0#8 ∗
              X86.ptsTo (ptr + BitVec.ofNat 64 oldReq + 1#64) .full sufMid ∗
              X86.ptsTo (g.slotEndAddr 0 - 5#64) .full ([0#8] ++ AsmCore.leBytes32 (BitVec.ofNat 32 oldRem))) ∗
           (if offUnits == 0 then
              X86.ptsTo (g.slotAddr 0 - 4#64) .full (Pure.ibHeaderBytes 0 oldRem offUnits)
            else
              X86.ptsTo (g.slotAddr 0 - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
              X86.ptsTo (g.slotAddr 0) .full offPad ∗
              X86.ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes 0 oldRem offUnits)) ∗
           X86.ptsTo (g.groupAddr + 9#64) .full pad3 ∗
           X86.ptsToU64 g.groupAddr .full g.metaAddr ∗
           X86.ptsToU8 (g.groupAddr + 8#64) .full (BitVec.ofNat 8 g.activeIdx) ∗
           X86.ptsToU8 (g.slotEndAddr 0) .full 0#8 ∗
           X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + g.stride)) (g.mapPages * 4096 - (13 + g.stride)) ∗
           x86VmResources.anonRange g.groupAddr (g.mapPages * 4096) ∗
           X86.vmaTokenAt vg g.groupAddr (g.mapPages * 4096) ∗
           ctx ∗ ProofLib.X86.ABI.tlsRes tls ∗ x86V4Arch.ditInv .erased ∗
           X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
           X86.stackBytes (rb.readReg64 .rsp) cap ∗
           preRest (ProofLib.X86.ABI.readCallConvArgs cc rb))
          postFn := by
      intro sufMid hSM
      have h1 := h pad3 offPad sufMid hP3 hOP hSM rb retAddr cap hsp hdf hcap
      dsimp only [mmap63MatGroup, oldRem] at h1 ⊢
      exact X86.Reaches.mono_pre (by sep_perm) h1
    unfold activeSlotSuffixSep
    by_cases hR0 : oldRem = 0
    · have hD := hDone [] (by simp [hR0])
      simp only [hR0, beq_self_eq_true, ↓reduceIte] at hD ⊢
      exact hD
    · have hR0F : (oldRem == 0) = false := beq_false_of_ne hR0
      simp only [hR0F, Bool.false_eq_true, ↓reduceIte]
      by_cases hR4 : oldRem ≤ 4
      · simp only [hR4, ↓reduceIte]
        refine X86.Reaches.mono_pre (P' := X86.ptsToUninit (ptr + BitVec.ofNat 64 oldReq + 1#64) (oldRem - 1) ∗ _) (by sep_perm) ?_
        refine X86.Reaches.materialize_uninit (ptr + BitVec.ofNat 64 oldReq + 1#64) (oldRem - 1) fun sufMid hSM => ?_
        have hD := hDone sufMid (by simpa [hR0F, hR4] using hSM)
        simp only [hR0F, Bool.false_eq_true, ↓reduceIte, hR4] at hD
        exact X86.Reaches.mono_pre (by sep_perm) hD
      · simp only [hR4, ↓reduceIte]
        by_cases hR5 : oldRem = 5
        · have hD := hDone [] (by simp [hR5])
          simp only [hR5, beq_self_eq_true, ↓reduceIte] at hD ⊢
          exact hD
        · have hR5F : (oldRem == 5) = false := beq_false_of_ne hR5
          simp only [hR5F, Bool.false_eq_true, ↓reduceIte]
          refine X86.Reaches.mono_pre (P' := X86.ptsToUninit (ptr + BitVec.ofNat 64 oldReq + 1#64) (oldRem - 6) ∗ _) (by sep_perm) ?_
          refine X86.Reaches.materialize_uninit (ptr + BitVec.ofNat 64 oldReq + 1#64) (oldRem - 6) fun sufMid hSM => ?_
          have hD := hDone sufMid (by simpa [hR0F, hR4, hR5F] using hSM)
          simp only [hR0F, hR5F, Bool.false_eq_true, ↓reduceIte, hR4] at hD
          exact X86.Reaches.mono_pre (by sep_perm) hD
  unfold activeSlotPrefixSep
  by_cases hOff0 : offUnits = 0
  · subst hOff0; simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_add]
    have hA := hAfterOff [] rfl
    simp only [beq_self_eq_true, ↓reduceIte] at hA
    exact X86.Reaches.mono_pre (by sep_perm) hA
  · have hOffF : (offUnits == 0) = false := beq_false_of_ne hOff0
    simp only [hOffF, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rw [← hPEq]
    refine X86.Reaches.mono_pre (P' := X86.ptsToUninit (g.slotAddr 0) (Pure.UNIT * offUnits - 4) ∗ _) (by sep_perm) ?_
    refine X86.Reaches.materialize_uninit (g.slotAddr 0) (Pure.UNIT * offUnits - 4) fun offPad hOP => ?_
    have hA := hAfterOff offPad (by simpa [hOffF] using hOP)
    simp only [hOffF, Bool.false_eq_true, ↓reduceIte] at hA
    exact X86.Reaches.mono_pre (by sep_perm) hA

end VerifiedLibraries.MallocngX86.Realloc
