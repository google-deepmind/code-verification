/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MallocngX86.Proofs.AllocSlotCertEnv

import ProofLib.X86.Lowering.Cert
import ProofLib.X86.Sep.Tactics
import ProofLib.Core.V4.Tactics.ErasedStep
import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotPure
import VerifiedLibraries.MallocngX86.Proofs.HeapOps
import VerifiedLibraries.MallocngX86.Proofs.GetMeta
import VerifiedLibraries.MallocngX86.Proofs.V5Helpers
import VerifiedLibraries.MallocngX86.Proofs.NontrivialFreeHelpers
import VerifiedLibraries.MallocngX86.Proofs.AllocSlotBase
import VerifiedLibraries.MallocngX86.Proofs.AllocSlotActive
import VerifiedLibraries.MallocngX86.Proofs.AllocSlotMmap
import VerifiedLibraries.MallocngX86.Proofs.AllocSlotNested
import VerifiedLibraries.MallocngX86.Generated.X86.AllocSlotCert

/-!
# Nested-Group V5 WP Proofs for x86-64 `alloc_slot` (`AllocSlotNestedWp`)

Proves the recursive nested-group allocation path (`B89..B95`, `B99..B115` -> `as_b89_wp`) of
`alloc_slot` in parallel with `AllocSlotTryAvailWp` and `AllocSlotRootMmapWp`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86.AllocSlot

open _root_.X86 (X86_USER_VA_LIMIT)
open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep (Dfrac VaGranularity)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.Mallocng
open VerifiedLibraries.MallocngX86
open VerifiedLibraries.MallocngX86.AllocMetaSlow
open VerifiedLibraries.MallocngX86.NontrivialFree
open VerifiedLibraries.MallocngX86.Generated.X86.AllocSlotCert
open scoped X86.SepNotation

/-! ## 5. Nested-Group Path (`B89..B95`, `B99..B115`) -/

/-- `B114 -> B83 -> B85 -> B87 -> B116 -> B36`: finalize a freshly carved nested child group
    (`childG.mapPages = 0`) and pack into `AllocSlotStrongPost`. Keeps `pIdx : Nat` abstract
    until the final `nested_finalize_pack` rewrite to avoid `ctz32Pure` blowup. -/
private theorem as_b114_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail physRem slotsRem pPos pIdx pOff cnt parentReq : Nat}
    {st0 st3 : Pure.MallocngState} {m oldFlags : BitVec 64} {A : X86.SepProp}
    (hInv3 : Pure.MallocngStateInv st3) (hVa3 : X86VaBounds st3)
    (hpPos : pPos < st3.groups.length)
    (hsc : sc < 48) (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hScLtP : sc < (st3.groups[pPos]'hpPos).sc)
    (hpSc48 : (st3.groups[pPos]'hpPos).sc < 48)
    (hpMaskNe : (st3.groups[pPos]'hpPos).availMask ≠ 0#32)
    (hpIdxEq : pIdx = Pure.ctz32Pure (st3.groups[pPos]'hpPos).availMask)
    (hRing0 : st3.activeRings[sc]? = some [])
    (hCm : CarvedMetaOk st3 m)
    (hMetaVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hCnt2 : 2 ≤ cnt) (hCnt32 : cnt ≤ 32)
    (hpOffLe : pOff ≤ 255)
    (hpFit : 16 * pOff + parentReq + 4 ≤ (st3.groups[pPos]'hpPos).stride)
    (hcSmall : cnt * Pure.sizeClassStride sc ≤ 0xfffff)
    (hcFit : 12 + cnt * Pure.sizeClassStride sc ≤ parentReq)
    (hTbl3 : st3.allocTable = st0.allocTable)
    (hLow3 : ∀ k, k < sc → st3.activeRings[k]? = st0.activeRings[k]?)
    (hMono3 : Pure.AllocSlotMetaMono st0 st3)
    (hModePost :
      let pg := st3.groups[pPos]'hpPos
      let st3u := { st3 with
        usageByClass := st3.usageByClass.set sc
          (st3.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cnt) }
      let pg' : Pure.GroupDesc := { pg with
        availMask := Pure.popLowestBit32 pg.availMask
        slots := pg.slots.set pIdx (.nestedGroup st3u.nextGroupId parentReq pOff) }
      let childG := Pure.mkNestedChildGroup st3u pg pIdx pOff m sc (cnt - 1) parentReq
      AllocSlotModePost mode sc req physAvail slotsAvail physRem slotsRem st3u.groups.length st0
        (Pure.insertNestedGroupState st3u pPos pg' sc childG))
    (hA : A ⊢ |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab) :
    let pg := st3.groups[pPos]'hpPos
    let pg' : Pure.GroupDesc := { pg with
      availMask := Pure.popLowestBit32 pg.availMask
      slots := pg.slots.set pIdx (.nestedGroup st3.nextGroupId parentReq pOff) }
    let childG := Pure.mkNestedChildGroup st3 pg pIdx pOff m sc (cnt - 1) parentReq
    (A ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st3 ∗
     sepList (MetaAreaAt x86VmResources vg st3.secret) st3.metaAreas ∗
     FreeMetaRingSep st3.freeMetaRing ∗
     sepList MetaSlot (st3.groups.set pPos pg') ∗
     sepList (GroupAt x86VmResources vg) (st3.groups.set pPos pg') ∗
     X86.brkOwn st3.brkStart st3.brkCur ∗
     SlabPool x86VmResources vg physRem slotsRem ∗
     AllocatorExtraInv physRem st3 ∗
     X86.ptsToU64 m .full 0#64 ∗
     X86.ptsToU64 (m + 8#64) .full 0#64 ∗
     X86.ptsToUninit (m + 16#64) 16 ∗
     X86.ptsToU64 (m + 32#64) .full (oldFlags &&& 0xfff#64) ∗
     X86.ptsToUninit childG.groupAddr 8 ∗
     X86.ptsToUninit (childG.groupAddr + 8#64) 1 ∗
     X86.ptsToUninit (childG.groupAddr + 9#64) 3 ∗
     sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt childG p.2 p.1) childG.slots.zipIdx ∗
     (if 12 + cnt * childG.stride < parentReq then
        X86.ptsTo (childG.slotEndAddr (cnt - 1)) .full [0#8] ∗
        X86.ptsToUninit (childG.groupAddr + BitVec.ofNat 64 (13 + cnt * childG.stride))
          (parentReq - (13 + cnt * childG.stride))
      else X86.emp)) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 114
        [.int .w64 (BitVec.ofNat 64 cnt), .int .w64 (BitVec.ofNat 64 cnt),
         .int .w64 m, .int .w64 childG.groupAddr,
         .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  intro pg pg' childG
  have hLast : cnt - 1 < 32 := by omega
  have hCntSub1 : (cnt - 1) + 1 = cnt := by omega
  have hLast64 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 cnt + 0xffffffffffffffff#64)) =
      BitVec.ofNat 64 (cnt - 1) := by
    have hfin : ∀ c : Fin 33, 2 ≤ c.val →
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.val + 0xffffffffffffffff#64)) =
          BitVec.ofNat 64 (c.val - 1) := by decide
    exact hfin ⟨cnt, by omega⟩ hCnt2
  alloc_slot_enter
  repeat wp_erased_pure
  wp_erased_term
  rw [hLast64, show BitVec.ofNat 64 cnt = BitVec.ofNat 64 ((cnt - 1) + 1) by rw [hCntSub1]]
  let oldUsage := st3.usageByClass.getD sc 0#64
  let st3u : Pure.MallocngState :=
    { st3 with usageByClass := st3.usageByClass.set sc (oldUsage + BitVec.ofNat 64 cnt) }
  obtain ⟨hInv3u, hVa3u, hHead3u⟩ :=
    updateUsageMmap_preserves hInv3 hVa3 st3.mmapCounter hInv3.2.1 sc (oldUsage + BitVec.ofNat 64 cnt)
  have hSt3uEq : st3u = { st3 with mmapCounter := st3.mmapCounter, usageByClass := st3.usageByClass.set sc (oldUsage + BitVec.ofNat 64 cnt) } := rfl
  rw [← hSt3uEq] at hInv3u hVa3u hHead3u
  have hHead3u0 : activeRingHead st3u sc = 0#64 :=
    (hHead3u sc).trans ((activeRingHead_eq_zero_iff hInv3 hsc).mpr hRing0)
  obtain ⟨hHeadSc, hHeadNe⟩ :=
    activeRingHead_insertNested (st3 := st3u) (pPos := pPos) (pg' := pg') (childG := childG)
      hInv3u hpPos hsc rfl rfl rfl
  have hULen : st3.usageByClass.length = 48 := hInv3.2.2.2.2.1
  have hscU : sc < st3.usageByClass.length := by omega
  obtain ⟨Fu', hUOld', hUNew'⟩ := u64ArrayAt_focus_update
    (pl.atomAddr malloc_contextAtomId + 464#64) st3.usageByClass hscU
  have hGetEq : st3.usageByClass[sc]'hscU = oldUsage := by
    dsimp only [oldUsage]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hscU, Option.getD_some]
  rw [hGetEq] at hUOld'
  obtain ⟨Fa', hAOld', hANew'⟩ := u64ArrayAt_focus_update
    (pl.atomAddr malloc_contextAtomId + 80#64)
    ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st3)) (by simp [Pure.NUM_SIZE_CLASSES]; exact hsc)
  have hGetAct : ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st3))[sc]'(by
      simp [Pure.NUM_SIZE_CLASSES]; exact hsc) = 0#64 := by
    simp [List.getElem_map, List.getElem_range]
    exact (activeRingHead_eq_zero_iff hInv3 hsc).mpr hRing0
  rw [hGetAct] at hAOld'
  have hActSetEq : ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st3)).set sc m =
      (List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead (Pure.insertNestedGroupState st3u pPos pg' sc childG)) := by
    apply List.ext_getElem (by simp)
    intro k hk1 _
    have hk48 : k < 48 := by simpa [Pure.NUM_SIZE_CLASSES] using hk1
    by_cases hks : k = sc
    · subst hks; rw [List.getElem_set_self, List.getElem_map, List.getElem_range, hHeadSc]; rfl
    · simp [List.getElem_set_ne (Ne.symm hks), List.getElem_map, List.getElem_range, hHeadNe k hk48 hks]
      exact hHead3u k
  have hCtxSplit2 :
      ∃ Fua : X86.SepProp,
        AllocCtx (pl.atomAddr malloc_contextAtomId) st3 =
          (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * sc)) .full
              (AsmCore.leBytes64 oldUsage) ∗
           X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
              (AsmCore.leBytes64 0#64) ∗ Fua) ∧
        (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * sc)) .full
            (AsmCore.leBytes64 (oldUsage + BitVec.ofNat 64 ((cnt - 1) + 1))) ∗
         X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
            (AsmCore.leBytes64 m) ∗ Fua) =
          AllocCtx (pl.atomAddr malloc_contextAtomId) (Pure.insertNestedGroupState st3u pPos pg' sc childG) := by
    unfold AllocCtx
    have h464 : pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS =
        pl.atomAddr malloc_contextAtomId + 464#64 := rfl
    have h80 : pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE =
        pl.atomAddr malloc_contextAtomId + 80#64 := rfl
    refine ⟨X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st3.secret ∗
        X86.ptsToU32 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st3.initDone) ∗
        X86.ptsToU32 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full (BitVec.ofNat 32 st3.mmapCounter) ∗
        X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st3) ∗
        X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st3.availMeta ∗
        X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full (BitVec.ofNat 64 st3.availMetaCount) ∗
        X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full (BitVec.ofNat 64 st3.availMetaAreas) ∗
        X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full (BitVec.ofNat 64 st3.metaAllocShift) ∗
        X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st3.metaAreaHead ∗
        X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full st3.metaAreaTail ∗
        X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full st3.availMetaAreaBrk ∗
        Fa' ∗ Fu' ∗
        X86.ptsTo (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st3.unmapSeq ∗
        X86.ptsTo (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st3.bounces ∗
        X86.ptsToU8 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st3.seq ∗
        X86.ptsToUninit (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
        X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full st3.ctxBrk, ?_, ?_⟩
    · rw [h80, h464, hAOld', hUOld']; unfold X86.ptsToU64; sep_perm
    · rw [h80, h464, hCntSub1]
      change _ = (_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗
        u64ArrayAt (pl.atomAddr malloc_contextAtomId + 80#64)
          ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead (Pure.insertNestedGroupState st3u pPos pg' sc childG))) ∗
        u64ArrayAt (pl.atomAddr malloc_contextAtomId + 464#64) (st3.usageByClass.set sc (oldUsage + BitVec.ofNat 64 cnt)) ∗
        _ ∗ _ ∗ _ ∗ _ ∗ _)
      rw [← hActSetEq, ← hANew' m, ← hUNew' (oldUsage + BitVec.ofNat 64 cnt)]
      unfold X86.ptsToU64; sep_perm
  obtain ⟨Fua, hUao, hUan⟩ := hCtxSplit2
  have hM16Split : X86.ptsToUninit (m + 16#64) 16 =
      (X86.ptsToUninit (m + 16#64) 8 ∗ X86.ptsToUninit (m + 24#64) 4 ∗ X86.ptsToUninit (m + 28#64) 4) := by
    have h1 : X86.ptsToUninit (m + 16#64) (8 + 8) =
        (X86.ptsToUninit (m + 16#64) 8 ∗ X86.ptsToUninit (m + 16#64 + 8#64) 8) :=
      X86.ptsToUninit_add (by decide)
    have h2 : X86.ptsToUninit (m + 24#64) (4 + 4) =
        (X86.ptsToUninit (m + 24#64) 4 ∗ X86.ptsToUninit (m + 24#64 + 4#64) 4) :=
      X86.ptsToUninit_add (by decide)
    change X86.ptsToUninit (m + 16#64) (8 + 8) = _
    rw [h1, BitVec.add_assoc, show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl]
    change (X86.ptsToUninit (m + 16#64) 8 ∗ X86.ptsToUninit (m + 24#64) (4 + 4)) = _
    rw [h2, BitVec.add_assoc, show (24#64 : BitVec 64) + 4#64 = 28#64 from rfl]
  have hNewFields : childG.sc = sc ∧ childG.lastIdx = cnt - 1 ∧ childG.activeIdx = cnt - 1 ∧
      childG.freeable = true ∧ childG.prevMeta = childG.metaAddr ∧ childG.nextMeta = childG.metaAddr ∧
      childG.availMask = Pure.fullSlotMask32 (cnt - 1) ∧
      childG.freedMask = (Pure.fullSlotMask32 (cnt - 1) &&& ~~~Pure.fullSlotMask32 (cnt - 1)) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by
      dsimp only [childG, Pure.mkNestedChildGroup]; exact (BitVec.and_not_self _).symm⟩
  have hFlagsFinal :
      let flagsIn := oldFlags &&& 0xfff#64
      let lo16 := (((BitVec.ofNat 32 sc &&& 0x3f#32) <<< 6#32) |||
          ((BitVec.ofNat 32 (cnt - 1) &&& 0x1f#32) ||| 0x20#32) |||
          ((flagsIn.truncate 16 &&& 0xf000#16).zeroExtend 32)).truncate 16
      (flagsIn &&& 0xffffffffffff0000#64) ||| lo16.zeroExtend 64 =
        Pure.packMetaFlags (cnt - 1) true sc childG.mapPages := by
    dsimp only [childG, Pure.mkNestedChildGroup]
    exact packMetaFlags_nested_eq hLast hsc oldFlags
  have hChildMap0 : childG.mapPages = 0 := rfl
  have hB83 := as_b83_wp (vg := vg) (pl := pl) (envCtx := envCtx) (cfg := cfg) (ab := ab)
    (onExit := onExit) (mode := mode) (sc := sc) (req := req)
    (physAvail := physAvail) (slotsAvail := slotsAvail) (activeIdx := cnt - 1) (lastIdx := cnt - 1)
    (st0 := st0) (newG := childG) (oldUsage := oldUsage) (flagsIn := oldFlags &&& 0xfff#64)
    (oldActOpt := none) (A := A)
    (F := Fua ∗
          sepList (MetaAreaAt x86VmResources vg st3.secret) st3.metaAreas ∗
          FreeMetaRingSep st3.freeMetaRing ∗
          sepList MetaSlot (st3.groups.set pPos pg') ∗
          sepList (GroupAt x86VmResources vg) (st3.groups.set pPos pg') ∗
          X86.ptsToUninit (childG.groupAddr + 9#64) 3 ∗
          sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt childG p.2 p.1) childG.slots.zipIdx ∗
          (if 12 + cnt * childG.stride < parentReq then
             X86.ptsTo (childG.slotEndAddr (cnt - 1)) .full [0#8] ∗
             X86.ptsToUninit (childG.groupAddr + BitVec.ofNat 64 (13 + cnt * childG.stride))
               (parentReq - (13 + cnt * childG.stride))
           else X86.emp) ∗
          X86.brkOwn st3.brkStart st3.brkCur ∗
          SlabPool x86VmResources vg physRem slotsRem ∗
          AllocatorExtraInv physRem st3)
    hsc hLast (Nat.le_refl _) hNewFields hFlagsFinal (fun hPos => by rw [hChildMap0] at hPos; omega)
    hA ?_
  · refine X86.Entails.trans ?_ hB83
    rw [hUao, hM16Split]
    dsimp only [as_optU8]
    have hCmEq : childG.metaAddr = m := rfl
    rw [hCmEq]; sep_perm
  · dsimp only
    have hGrpPack :
        (X86.ptsToU64 childG.groupAddr .full childG.metaAddr ∗
         GroupActiveIdxAt childG ∗
         X86.ptsToUninit (childG.groupAddr + 9#64) 3 ∗
         sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt childG p.2 p.1) childG.slots.zipIdx ∗
         (if 12 + cnt * childG.stride < parentReq then
            X86.ptsTo (childG.slotEndAddr (cnt - 1)) .full [0#8] ∗
            X86.ptsToUninit (childG.groupAddr + BitVec.ofNat 64 (13 + cnt * childG.stride))
              (parentReq - (13 + cnt * childG.stride))
          else X86.emp)) =
        GroupAt x86VmResources vg childG := by
      have hNb : childG.nestedBytes = parentReq := rfl
      have hLi : childG.lastIdx = cnt - 1 := rfl
      by_cases hLt : 12 + cnt * childG.stride < parentReq
      · simp only [hLt, ↓reduceIte]
        have hLt' : 12 + (childG.lastIdx + 1) * childG.stride < childG.nestedBytes := by
          rw [hLi, hCntSub1, hNb]; exact hLt
        have hG := nested_groupAt_of_parts_lt (vg := vg) childG rfl hLt'
        dsimp only at hG
        rw [hLi, hCntSub1, hNb] at hG
        unfold X86.ptsToU64; exact hG
      · simp only [hLt, ↓reduceIte, X86.sepConj_emp]
        have hNotLt' : ¬ (12 + (childG.lastIdx + 1) * childG.stride < childG.nestedBytes) := by
          rw [hLi, hCntSub1, hNb]; exact hLt
        have hG := nested_groupAt_of_parts_eq (vg := vg) childG rfl hNotLt'
        unfold X86.ptsToU64; exact hG
    have hCm3u : CarvedMetaOk st3u m := hCm
    have hIdx3u' : Pure.ctz32Pure (st3u.groups[pPos]'hpPos).availMask = pIdx := hpIdxEq.symm
    have hModePost' :
        let pg0 := st3u.groups[pPos]'hpPos
        let pIdx0 := Pure.ctz32Pure pg0.availMask
        let pg0' : Pure.GroupDesc := { pg0 with
          availMask := Pure.popLowestBit32 pg0.availMask
          slots := pg0.slots.set pIdx0 (.nestedGroup st3u.nextGroupId parentReq pOff) }
        let childG0 := Pure.mkNestedChildGroup st3u pg0 pIdx0 pOff m sc (cnt - 1) parentReq
        AllocSlotModePost mode sc req physAvail slotsAvail physRem slotsRem st3u.groups.length st0
          (Pure.insertNestedGroupState st3u pPos pg0' sc childG0) := by
      dsimp only; rw [hIdx3u']
      dsimp only [st3u] at hModePost ⊢
      exact hModePost
    have hFinal := nested_mode_finalize_pack (vg := vg) (pl := pl) (mode := mode)
      (sc := sc) (req := req) (physAvail := physAvail) (slotsAvail := slotsAvail)
      (physRem := physRem) (slotsRem := slotsRem) (pPos := pPos) (pOff := pOff)
      (lastIdx := cnt - 1) (parentReq := parentReq) (st0 := st0) (st3 := st3u)
      (childMeta := m) (vUnused := childG.groupAddr)
      hInv3u hVa3u hpPos hsc hReqLt hReqFit hScLtP hpSc48 hpMaskNe hRing0 hCm3u hMetaVa
      hLast hpOffLe hpFit (by rw [hCntSub1]; exact hcSmall) (by rw [hCntSub1]; exact hcFit)
      hTbl3 hLow3 hMono3 hModePost'
    dsimp only at hFinal
    have hPg3u : st3u.groups[pPos]'hpPos = pg := rfl
    have hIdx3u : Pure.ctz32Pure (st3u.groups[pPos]'hpPos).availMask = pIdx := hpIdxEq.symm
    have hPg'Eq : ({ st3u.groups[pPos]'hpPos with
        availMask := Pure.popLowestBit32 (st3u.groups[pPos]'hpPos).availMask,
        slots := (st3u.groups[pPos]'hpPos).slots.set
          (Pure.ctz32Pure (st3u.groups[pPos]'hpPos).availMask)
          (.nestedGroup st3u.nextGroupId parentReq pOff) } : Pure.GroupDesc) = pg' := by
      rw [hIdx3u]
    have hChildEq : Pure.mkNestedChildGroup st3u (st3u.groups[pPos]'hpPos)
        (Pure.ctz32Pure (st3u.groups[pPos]'hpPos).availMask) pOff m sc (cnt - 1) parentReq = childG := by
      rw [hIdx3u]; rfl
    rw [hPg'Eq, hChildEq] at hFinal
    refine X86.Entails.trans ?_ hFinal
    have hCtxDone : (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * sc)) .full
        (AsmCore.leBytes64 (oldUsage + BitVec.ofNat 64 ((cnt - 1) + 1))) ∗
      X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
        (AsmCore.leBytes64 childG.metaAddr) ∗ Fua) =
      AllocCtx (pl.atomAddr malloc_contextAtomId) (Pure.insertNestedGroupState st3u pPos pg' sc childG) := hUan
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo (pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * sc)) .full
              (AsmCore.leBytes64 (oldUsage + BitVec.ofNat 64 ((cnt - 1) + 1))) ∗
            X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
              (AsmCore.leBytes64 childG.metaAddr) ∗ Fua) ∗
           (X86.ptsToU64 childG.groupAddr .full childG.metaAddr ∗
            GroupActiveIdxAt childG ∗
            X86.ptsToUninit (childG.groupAddr + 9#64) 3 ∗
            sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt childG p.2 p.1) childG.slots.zipIdx ∗
            (if 12 + cnt * childG.stride < parentReq then
               X86.ptsTo (childG.slotEndAddr (cnt - 1)) .full [0#8] ∗
               X86.ptsToUninit (childG.groupAddr + BitVec.ofNat 64 (13 + cnt * childG.stride))
                 (parentReq - (13 + cnt * childG.stride))
             else X86.emp)) ∗ _)) ?_
    rw [hCtxDone, hGrpPack]
    have hSt3uF : st3u.secret = st3.secret ∧ st3u.metaAreas = st3.metaAreas ∧
        st3u.freeMetaRing = st3.freeMetaRing ∧ st3u.groups = st3.groups ∧
        st3u.brkStart = st3.brkStart ∧ st3u.brkCur = st3.brkCur ∧
        AllocatorExtraInv physRem st3u = AllocatorExtraInv physRem st3 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hSt3uF.1, hSt3uF.2.1, hSt3uF.2.2.1, hSt3uF.2.2.2.1, hSt3uF.2.2.2.2.1, hSt3uF.2.2.2.2.2.1,
      hSt3uF.2.2.2.2.2.2]
    sep_perm

/-- `B113` child-slot canary loop (`i = 0 .. cnt`): zeroes the leading canary byte of all `cnt`
    slots and the end canary at `childAddr + 12 + cnt * stride` (borrowing from the parent group
    via `nested_endCanary_exact_borrow` when `12 + cnt * stride = parentReq`), then exits to `B114`. -/
private theorem as_b113_loop_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail physRem slotsRem pPos pIdx pOff cnt parentReq : Nat}
    {st0 st3 : Pure.MallocngState} {m oldFlags : BitVec 64} {A : X86.SepProp}
    (hInv3 : Pure.MallocngStateInv st3) (hVa3 : X86VaBounds st3)
    (hpPos : pPos < st3.groups.length)
    (hpIdxLt : pIdx < (st3.groups[pPos]'hpPos).slots.length)
    (hsc : sc < 48) (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hScLtP : sc < (st3.groups[pPos]'hpPos).sc)
    (hpSc48 : (st3.groups[pPos]'hpPos).sc < 48)
    (hpMaskNe : (st3.groups[pPos]'hpPos).availMask ≠ 0#32)
    (hpIdxEq : pIdx = Pure.ctz32Pure (st3.groups[pPos]'hpPos).availMask)
    (hRing0 : st3.activeRings[sc]? = some [])
    (hCm : CarvedMetaOk st3 m)
    (hMetaVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hCnt2 : 2 ≤ cnt) (hCnt32 : cnt ≤ 32)
    (hpOffLe : pOff ≤ 255)
    (hpFit : 16 * pOff + parentReq + 4 ≤ (st3.groups[pPos]'hpPos).stride)
    (hcSmall : cnt * Pure.sizeClassStride sc ≤ 0xfffff)
    (hcFit : 12 + cnt * Pure.sizeClassStride sc ≤ parentReq)
    (hTbl3 : st3.allocTable = st0.allocTable)
    (hLow3 : ∀ k, k < sc → st3.activeRings[k]? = st0.activeRings[k]?)
    (hMono3 : Pure.AllocSlotMetaMono st0 st3)
    (hModePost :
      let pg := st3.groups[pPos]'hpPos
      let st3u := { st3 with
        usageByClass := st3.usageByClass.set sc
          (st3.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cnt) }
      let pg' : Pure.GroupDesc := { pg with
        availMask := Pure.popLowestBit32 pg.availMask
        slots := pg.slots.set pIdx (.nestedGroup st3u.nextGroupId parentReq pOff) }
      let childG := Pure.mkNestedChildGroup st3u pg pIdx pOff m sc (cnt - 1) parentReq
      AllocSlotModePost mode sc req physAvail slotsAvail physRem slotsRem st3u.groups.length st0
        (Pure.insertNestedGroupState st3u pPos pg' sc childG))
    (hA : A ⊢ |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab) :
    ∀ (rem i : Nat), i + rem = cnt →
      let pg := st3.groups[pPos]'hpPos
      let pg' : Pure.GroupDesc := { pg with
        availMask := Pure.popLowestBit32 pg.availMask
        slots := pg.slots.set pIdx (.nestedGroup st3.nextGroupId parentReq pOff) }
      let childG := Pure.mkNestedChildGroup st3 pg pIdx pOff m sc (cnt - 1) parentReq
      (A ∗
       AllocCtx (pl.atomAddr malloc_contextAtomId) st3 ∗
       sepList (MetaAreaAt x86VmResources vg st3.secret) st3.metaAreas ∗
       FreeMetaRingSep st3.freeMetaRing ∗
       sepList MetaSlot (st3.groups.set pPos pg') ∗
       sepList (GroupAt x86VmResources vg) (st3.groups.set pPos pg') ∗
       X86.brkOwn st3.brkStart st3.brkCur ∗
       SlabPool x86VmResources vg physRem slotsRem ∗
       AllocatorExtraInv physRem st3 ∗
       X86.ptsToU64 m .full 0#64 ∗
       X86.ptsToU64 (m + 8#64) .full 0#64 ∗
       X86.ptsToUninit (m + 16#64) 16 ∗
       X86.ptsToU64 (m + 32#64) .full (oldFlags &&& 0xfff#64) ∗
       X86.ptsToUninit childG.groupAddr 8 ∗
       X86.ptsToUninit (childG.groupAddr + 8#64) 1 ∗
       X86.ptsToUninit (childG.groupAddr + 9#64) 3 ∗
       sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt childG p.2 p.1)
         ((List.replicate i (.free none)).zipIdx) ∗
       X86.ptsToUninit (childG.groupAddr + BitVec.ofNat 64 (12 + i * childG.stride)) (rem * childG.stride) ∗
       X86.ptsToUninit (childG.groupAddr + BitVec.ofNat 64 (12 + cnt * childG.stride))
         (parentReq - (12 + cnt * childG.stride))) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
          (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
          (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
          onExit 113
          [.int .w64 (BitVec.ofNat 64 i), .int .w64 (BitVec.ofNat 64 cnt),
           .int .w64 (childG.groupAddr + BitVec.ofNat 64 (12 + i * childG.stride)),
           .int .w64 (BitVec.ofNat 64 cnt), .int .w64 m, .int .w64 childG.groupAddr,
           .int .w64 (BitVec.ofNat 64 (cnt + 1)),
           .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
           .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
           .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  have hChildStr : ∀ (pg : Pure.GroupDesc),
      (Pure.mkNestedChildGroup st3 pg pIdx pOff m sc (cnt - 1) parentReq).stride = Pure.sizeClassStride sc := by
    intro pg; unfold Pure.GroupDesc.stride Pure.groupStride Pure.mkNestedChildGroup; simp [hsc]
  have hStrBounds := Pure.sizeClassStride_bounds hsc
  intro rem
  induction rem with
  | zero =>
    intro i hSum pg pg' childG
    have hiEq : i = cnt := by omega
    subst i
    have hCS : childG.stride = Pure.sizeClassStride sc := hChildStr pg
    have hNextI : BitVec.truncate 32 (BitVec.ofNat 64 cnt) + 1#32 = BitVec.ofNat 32 (cnt + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : cnt < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : cnt + 1 < 2 ^ 32)]
    have hTrCnt1 : BitVec.truncate 32 (BitVec.ofNat 64 (cnt + 1)) = BitVec.ofNat 32 (cnt + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : cnt + 1 < 2 ^ 32)]
    have hSlotsEq : childG.slots = List.replicate cnt (.free none) := by
      dsimp only [childG, Pure.mkNestedChildGroup]; congr 1; omega
    have hZeroUn : X86.ptsToUninit (childG.groupAddr + BitVec.ofNat 64 (12 + cnt * childG.stride))
        (0 * childG.stride) = X86.emp := by
      simp [X86.ptsToUninit_zero]
    rw [hZeroUn, X86.emp_sepConj]
    by_cases hLt : 12 + cnt * childG.stride < parentReq
    · -- Strict interior: split 1-byte end canary from `parentReq - (12 + cnt * childG.stride)`
      have hTailSplit :
          X86.ptsToUninit (childG.groupAddr + BitVec.ofNat 64 (12 + cnt * childG.stride))
            (parentReq - (12 + cnt * childG.stride)) =
          (X86.ptsToUninit (childG.groupAddr + BitVec.ofNat 64 (12 + cnt * childG.stride)) 1 ∗
           X86.ptsToUninit (childG.groupAddr + BitVec.ofNat 64 (13 + cnt * childG.stride))
             (parentReq - (13 + cnt * childG.stride))) := by
        have hS : parentReq - (12 + cnt * childG.stride) = 1 + (parentReq - (13 + cnt * childG.stride)) := by omega
        have hLim : 1 + (parentReq - (13 + cnt * childG.stride)) ≤ 2 ^ 64 := by
          have hpFit' : 16 * pOff + parentReq + 4 ≤ pg.stride := hpFit
          have hPgVa := hVa3.2.1 pg (List.getElem_mem hpPos)
          have hLim64 := X86_USER_VA_LIMIT.isLt
          have : pg.stride ≤ X86_USER_VA_LIMIT.toNat := by
            have hB := hPgVa.2
            by_cases hMp : 0 < pg.mapPages
            · simp only [hMp, ↓reduceIte] at hB
              have hWf := hInv3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pg (List.getElem_mem hpPos)
              have hFit := (hWf.2.2.2.2.2.2.2.2.2.2.2.1 hMp).2.2.2.1
              have hPhys : pg.physBytes = pg.mapPages * 4096 := rfl
              have hGe : pg.stride ≤ (pg.lastIdx + 1) * pg.stride :=
                Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
              omega
            · simp only [hMp, ↓reduceIte] at hB
              have hGe : pg.stride ≤ (pg.lastIdx + 1) * pg.stride :=
                Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
              omega
          omega
        conv => lhs; rw [hS]
        rw [X86.ptsToUninit_add hLim, BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
          ← BitVec.ofNat_add, show 12 + cnt * childG.stride + 1 = 13 + cnt * childG.stride by omega]
      have hEndCanEq : childG.slotEndAddr (cnt - 1) =
          childG.groupAddr + BitVec.ofNat 64 (12 + cnt * childG.stride) := by
        unfold Pure.GroupDesc.slotEndAddr
        congr 2; rw [show (cnt - 1) + 1 = cnt by omega]
      alloc_slot_enter
      repeat wp_erased_pure
      refine X86.Entails.trans (by rw [hTailSplit]; sep_perm :
        _ ⊢ (X86.ptsToUninit (childG.groupAddr + BitVec.ofNat 64 (12 + cnt * childG.stride)) 1 ∗ _)) ?_
      refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w8)
        (a := childG.groupAddr + BitVec.ofNat 64 (12 + cnt * childG.stride))
        (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
      simp only [envGet, List.getD, List.getElem?_cons_zero, 
        Option.getD_some, 
        ProofLib.V4.Tactics.val_encodeLE_w8]
      repeat wp_erased_pure
      wp_erased_term
      rw [hNextI, hTrCnt1]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      refine X86.Entails.trans ?_
        (as_b114_wp (oldFlags := oldFlags) hInv3 hVa3 hpPos hsc hReqLt hReqFit hScLtP hpSc48 hpMaskNe hpIdxEq hRing0
          hCm hMetaVa hCnt2 hCnt32 hpOffLe hpFit hcSmall hcFit hTbl3 hLow3 hMono3 hModePost hA)
      change (X86.ptsTo (childG.groupAddr + BitVec.ofNat 64 (12 + cnt * childG.stride)) .full [0#8] ∗ _) ⊢ _
      dsimp only [pg, childG] at hCS hLt hSlotsEq hEndCanEq ⊢
      rw [hCS] at hLt hEndCanEq
      simp only [hCS, hLt, ↓reduceIte, hSlotsEq, hEndCanEq]; sep_perm
    · -- Exact fit (`12 + cnt * childG.stride = parentReq`): borrow end canary from parent group
      have hEqPar : 12 + cnt * childG.stride = parentReq := by rw [hCS] at hLt ⊢; omega
      have hTailZero : X86.ptsToUninit (childG.groupAddr + BitVec.ofNat 64 (12 + cnt * childG.stride))
          (parentReq - (12 + cnt * childG.stride)) = X86.emp := by
        rw [hEqPar, Nat.sub_self, X86.ptsToUninit_zero]
      rw [hTailZero, X86.sepConj_emp]
      obtain ⟨RestCan, hCan⟩ :=
        nested_endCanary_exact_borrow (vg := vg) (cgid := st3.nextGroupId) hInv3 hpPos hpIdxLt hpFit
      have hAddrEq : childG.groupAddr + BitVec.ofNat 64 (12 + cnt * childG.stride) =
          pg.slotAddr pIdx + BitVec.ofNat 64 (16 * pOff) + BitVec.ofNat 64 parentReq := by
        rw [hEqPar]; rfl
      alloc_slot_enter
      repeat wp_erased_pure
      refine X86.Entails.trans (by rw [hCan, ← hAddrEq]; unfold X86.ptsToU8; sep_perm :
        _ ⊢ (X86.ptsTo (childG.groupAddr + BitVec.ofNat 64 (12 + cnt * childG.stride)) .full [0#8] ∗ _)) ?_
      refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w8)
        (a := childG.groupAddr + BitVec.ofNat 64 (12 + cnt * childG.stride))
        (by simp [envGet, List.getD, Option.getD_some, Val.as64])
        (by simp [MemW.bytes]) ?_
      simp only [envGet, List.getD, List.getElem?_cons_zero, 
        Option.getD_some, 
        ProofLib.V4.Tactics.val_encodeLE_w8]
      repeat wp_erased_pure
      wp_erased_term
      rw [hNextI, hTrCnt1]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      refine X86.Entails.trans ?_
        (as_b114_wp (oldFlags := oldFlags) hInv3 hVa3 hpPos hsc hReqLt hReqFit hScLtP hpSc48 hpMaskNe hpIdxEq hRing0
          hCm hMetaVa hCnt2 hCnt32 hpOffLe hpFit hcSmall hcFit hTbl3 hLow3 hMono3 hModePost hA)
      change (X86.ptsTo (childG.groupAddr + BitVec.ofNat 64 (12 + cnt * childG.stride)) .full [0#8] ∗ _) ⊢ _
      dsimp only [pg, childG] at hCS hLt hSlotsEq hAddrEq ⊢
      rw [hCS] at hLt hAddrEq
      simp only [hCS, hLt, ↓reduceIte, X86.sepConj_emp, hSlotsEq]
      rw [hCan, ← hAddrEq]; unfold X86.ptsToU8; sep_perm
  | succ k ih =>
    intro i hSum pg pg' childG
    have hCS : childG.stride = Pure.sizeClassStride sc := hChildStr pg
    have hSplit := nested_slot_uninit_split childG (i := i) (rem := k)
      (by rw [hCS]; omega)
      (by
        rw [hCS]
        have : (k + 1) * Pure.sizeClassStride sc ≤ cnt * Pure.sizeClassStride sc :=
          Nat.mul_le_mul_right _ (by omega)
        omega)
    dsimp only at hSplit
    have hNextI : BitVec.truncate 32 (BitVec.ofNat 64 i) + 1#32 = BitVec.ofNat 32 (i + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : i < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 32)]
    have hNextI64 : BitVec.zeroExtend 64 (BitVec.ofNat 32 (i + 1)) = BitVec.ofNat 64 (i + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]
    have hTrCnt1 : BitVec.truncate 32 (BitVec.ofNat 64 (cnt + 1)) = BitVec.ofNat 32 (cnt + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : cnt + 1 < 2 ^ 32)]
    have hNe : (BitVec.ofNat 32 (i + 1) != BitVec.ofNat 32 (cnt + 1)) = true := by
      rw [bne_iff_ne]; intro hEq
      have := congrArg BitVec.toNat hEq
      simp [Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : cnt + 1 < 2 ^ 32)] at this
      omega
    have hNextPtr :
        (childG.groupAddr + BitVec.ofNat 64 (12 + i * childG.stride)) +
          BitVec.ofNat 64 (Pure.sizeClassStride sc) =
        childG.groupAddr + BitVec.ofNat 64 (12 + (i + 1) * childG.stride) := by
      rw [← hCS, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2; rw [Nat.add_mul, Nat.one_mul]; omega
    have hZipStep :
        (List.replicate (i + 1) (Pure.SlotStatus.free none)).zipIdx =
          (List.replicate i (.free none)).zipIdx ++ [(.free none, i)] := by
      rw [List.replicate_succ', List.zipIdx_append, List.length_replicate, Nat.zero_add]
      rfl
    alloc_slot_enter
    repeat wp_erased_pure
    refine X86.Entails.trans (by rw [hSplit]; sep_perm :
      _ ⊢ (X86.ptsToUninit (childG.groupAddr + BitVec.ofNat 64 (12 + i * childG.stride)) 1 ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w8)
      (a := childG.groupAddr + BitVec.ofNat 64 (12 + i * childG.stride))
      (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
    simp only [envGet, List.getD, List.getElem?_cons_zero, 
      Option.getD_some, 
      ProofLib.V4.Tactics.val_encodeLE_w8]
    repeat wp_erased_pure
    wp_erased_term
    rw [hNextI, hNextI64, hTrCnt1, hNe, hNextPtr]
    simp only [↓reduceIte]
    refine X86.Entails.trans ?_ (ih (i + 1) (by omega))
    rw [hZipStep, sepList_append, sepList_cons, sepList_nil, X86.sepConj_emp,
      ← nested_slot_pack_free childG i]
    sep_perm

/-- `B112 -> B113`: finish in-band header write, clear high flags bits on `m + 32` via atomic `and`,
    tag `childAddr - 3` with `0xc0` (`nested_b112_hdr_byte`), pack the parent slot as `.nestedGroup`,
    split the carved child buffer, and enter the `B113` canary loop. -/
private theorem as_b112_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail physRem slotsRem pPos pIdx pOff cnt parentReq : Nat}
    {st0 st3 : Pure.MallocngState} {m oldFlags remOff64 : BitVec 64} {A : X86.SepProp}
    (hInv3 : Pure.MallocngStateInv st3) (hVa3 : X86VaBounds st3)
    (hpPos : pPos < st3.groups.length)
    (hpIdxLt : pIdx < (st3.groups[pPos]'hpPos).slots.length)
    (hpIdx32 : pIdx < 32)
    (hsc : sc < 48) (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hScLtP : sc < (st3.groups[pPos]'hpPos).sc)
    (hpSc48 : (st3.groups[pPos]'hpPos).sc < 48)
    (hpMaskNe : (st3.groups[pPos]'hpPos).availMask ≠ 0#32)
    (hpIdxEq : pIdx = Pure.ctz32Pure (st3.groups[pPos]'hpPos).availMask)
    (hRing0 : st3.activeRings[sc]? = some [])
    (hCm : CarvedMetaOk st3 m)
    (hMetaVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hCnt2 : 2 ≤ cnt) (hCnt32 : cnt ≤ 32)
    (hpOffLe : pOff ≤ 255)
    (hpFit : 16 * pOff + parentReq + 4 ≤ (st3.groups[pPos]'hpPos).stride)
    (hcSmall : cnt * Pure.sizeClassStride sc ≤ 0xfffff)
    (hcFit : 12 + cnt * Pure.sizeClassStride sc ≤ parentReq)
    (hTbl3 : st3.allocTable = st0.allocTable)
    (hLow3 : ∀ k, k < sc → st3.activeRings[k]? = st0.activeRings[k]?)
    (hMono3 : Pure.AllocSlotMetaMono st0 st3)
    (hModePost :
      let pg := st3.groups[pPos]'hpPos
      let st3u := { st3 with
        usageByClass := st3.usageByClass.set sc
          (st3.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cnt) }
      let pg' : Pure.GroupDesc := { pg with
        availMask := Pure.popLowestBit32 pg.availMask
        slots := pg.slots.set pIdx (.nestedGroup st3u.nextGroupId parentReq pOff) }
      let childG := Pure.mkNestedChildGroup st3u pg pIdx pOff m sc (cnt - 1) parentReq
      AllocSlotModePost mode sc req physAvail slotsAvail physRem slotsRem st3u.groups.length st0
        (Pure.insertNestedGroupState st3u pPos pg' sc childG))
    (hA : A ⊢ |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab)
    (hIbEq :
      let remSlack := ((st3.groups[pPos]'hpPos).stride - Pure.IB) - (Pure.UNIT * pOff + parentReq)
      (((BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 8 pIdx))) &&& 0x1f#32) +
        BitVec.truncate 32 remOff64).truncate 8 = Pure.ibHdrByte pIdx remSlack) :
    let pg := st3.groups[pPos]'hpPos
    let pg' : Pure.GroupDesc := { pg with
      availMask := Pure.popLowestBit32 pg.availMask
      slots := pg.slots.set pIdx (.nestedGroup st3.nextGroupId parentReq pOff) }
    let slot := pg.slotAddr pIdx
    let childAddr := slot + BitVec.ofNat 64 (16 * pOff)
    let totalOff := pIdx * (pg.stride / 16) + pOff
    let remSlack := (pg.stride - Pure.IB) - (Pure.UNIT * pOff + parentReq)
    (A ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st3 ∗
     sepList (MetaAreaAt x86VmResources vg st3.secret) st3.metaAreas ∗
     FreeMetaRingSep st3.freeMetaRing ∗
     sepList MetaSlot (st3.groups.set pPos pg') ∗
     (X86.ptsToU64 pg.groupAddr .full pg.metaAddr ∗
      GroupActiveIdxAt pg ∗
      X86.ptsToUninit (pg.groupAddr + 9#64) 3 ∗
      sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt pg p.2 p.1)
        (pg.slots.zipIdx.take pIdx ++ pg.slots.zipIdx.drop (pIdx + 1)) ∗
      (if 0 < pg.mapPages then
         X86.ptsToU8 (pg.slotEndAddr pg.lastIdx) .full 0#8 ∗
         X86.ptsToUninit (pg.groupAddr + BitVec.ofNat 64 (13 + (pg.lastIdx + 1) * pg.stride))
           (pg.physBytes - (13 + (pg.lastIdx + 1) * pg.stride)) ∗
         x86VmResources.anonRange pg.groupAddr pg.physBytes ∗
         x86VmResources.vmaTokenAt vg pg.groupAddr pg.physBytes
       else if 12 + (pg.lastIdx + 1) * pg.stride < pg.nestedBytes then
         X86.ptsToU8 (pg.slotEndAddr pg.lastIdx) .full 0#8 ∗
         X86.ptsToUninit (pg.groupAddr + BitVec.ofNat 64 (13 + (pg.lastIdx + 1) * pg.stride))
           (pg.nestedBytes - (13 + (pg.lastIdx + 1) * pg.stride))
       else X86.emp)) ∗
     sepList (GroupAt x86VmResources vg) (st3.groups.take pPos ++ st3.groups.drop (pPos + 1)) ∗
     (if pOff == 0 then X86.emp
      else X86.ptsTo (slot - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 pOff)) ∗
           X86.ptsToUninit slot (Pure.UNIT * pOff - 4)) ∗
     X86.ptsTo (childAddr - 4#64) .full [0#8] ∗
     X86.ptsTo (childAddr - 3#64) .full [BitVec.ofNat 8 pIdx] ∗
     X86.ptsTo (childAddr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
     X86.ptsToUninit childAddr parentReq ∗
     activeSlotSuffixSep (childAddr + BitVec.ofNat 64 parentReq) (pg.slotEndAddr pIdx) remSlack ∗
     X86.brkOwn st3.brkStart st3.brkCur ∗
     SlabPool x86VmResources vg physRem slotsRem ∗
     AllocatorExtraInv physRem st3 ∗
     X86.ptsToU64 m .full 0#64 ∗
     X86.ptsToU64 (m + 8#64) .full 0#64 ∗
     X86.ptsToUninit (m + 16#64) 16 ∗
     X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 112
        [.int .w64 (BitVec.ofNat 64 cnt),
         .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 8 pIdx)),
         .int .w64 (BitVec.ofNat 64 cnt),
         .int .w64 m, .int .w64 childAddr, .int .w64 remOff64,
         .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  intro pg pg' slot childAddr totalOff remSlack
  have ha3 : childAddr + 0xfffffffffffffffd#64 = childAddr - 3#64 := by rw [BitVec.sub_eq_add_neg]; rfl
  have hCnt1_64 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 cnt + 1#64)) =
      BitVec.ofNat 64 (cnt + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : cnt < 2 ^ 64), Nat.mod_eq_of_lt (by omega : cnt + 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : cnt + 1 < 2 ^ 32)]
  alloc_slot_enter
  repeat wp_erased_pure
  -- 1. `ST.w8 [childAddr - 3] := Pure.ibHdrByte pIdx remSlack`
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (childAddr - 3#64) .full [BitVec.ofNat 8 pIdx] ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w8)
    (a := childAddr - 3#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64, ha3])
    (by simp [MemW.bytes]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, 
    Option.getD_some, 
    ProofLib.V4.Tactics.val_encodeLE_w8, hIbEq]
  repeat wp_erased_pure
  -- 2. `RMW.and.w64 [m + 32], 0xfff#64`
  refine X86.Entails.trans (by unfold X86.ptsToU64; sep_perm :
    _ ⊢ (X86.ptsTo (m + 32#64) .full (AsmCore.leBytes64 oldFlags) ∗ _)) ?_
  refine as_rmw_and64 (a := m + 32#64) (oldV := oldFlags) (maskV := 0xfff#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [envGet, List.getD, Option.getD_some]) ?_
  repeat wp_erased_pure
  -- 3. `LD.w8 [childAddr - 3]` (`= Pure.ibHdrByte pIdx remSlack`)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (childAddr - 3#64) .full [Pure.ibHdrByte pIdx remSlack] ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
    (a := childAddr - 3#64) (dq := .full) (bs := [Pure.ibHdrByte pIdx remSlack])
    (by simp [envGet, List.getD, Option.getD_some, Val.as64, ha3])
    (by simp [MemW.bytes]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
  repeat wp_erased_pure
  -- 4. `ST.w8 [childAddr - 3] := (pIdx % 32) ||| 0xc0#8`
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w8)
    (a := childAddr - 3#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64, ha3])
    (by simp [MemW.bytes]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, 
    Option.getD_some, 
    ProofLib.V4.Tactics.val_encodeLE_w8, nested_b112_hdr_byte hpIdx32]
  repeat wp_erased_pure
  wp_erased_term
  rw [hCnt1_64]
  let childG := Pure.mkNestedChildGroup st3 pg pIdx pOff m sc (cnt - 1) parentReq
  have hChildAddrEq : childG.groupAddr = childAddr := rfl
  have hChildStr : childG.stride = Pure.sizeClassStride sc := by
    unfold Pure.GroupDesc.stride Pure.groupStride childG Pure.mkNestedChildGroup; simp [hsc]
  have hPtr0 : childAddr + 12#64 = childG.groupAddr + BitVec.ofNat 64 (12 + 0 * childG.stride) := by
    rw [hChildAddrEq]; simp
  rw [hPtr0, ← hChildAddrEq]
  have hPrefixPack := nested_pack_prefix slot pIdx (pIdx * (pg.stride / 16)) pOff
  dsimp only [Pure.UNIT] at hPrefixPack
  have hSlotPack :
      (nestedSlotPrefixSep slot pIdx (pIdx * (pg.stride / 16)) pOff ∗
       activeSlotSuffixSep (childAddr + BitVec.ofNat 64 parentReq) (pg.slotEndAddr pIdx) remSlack) =
      SlotAt pg pIdx (.nestedGroup st3.nextGroupId parentReq pOff) := by
    unfold SlotAt; dsimp only [slot, remSlack, Pure.UNIT, Pure.IB]
    have hEndEq : pg.slotAddr pIdx + BitVec.ofNat 64 (16 * pOff + parentReq) =
        childAddr + BitVec.ofNat 64 parentReq := by
      dsimp only [childAddr, slot]; rw [BitVec.ofNat_add, BitVec.add_assoc]
    rw [hEndEq]
  have hGrpSet := sepList_groupAt_set_nested (vg := vg) (pOff := pOff) (parentReq := parentReq)
    (cgid := st3.nextGroupId) hpPos hpIdxLt
  dsimp only at hGrpSet
  have hReq64 : parentReq ≤ 2 ^ 64 := by
    have hpFit' : 16 * pOff + parentReq + 4 ≤ pg.stride := hpFit
    have hPgVa := hVa3.2.1 pg (List.getElem_mem hpPos)
    have hLim64 := X86_USER_VA_LIMIT.isLt
    have : pg.stride ≤ X86_USER_VA_LIMIT.toNat := by
      have hB := hPgVa.2
      by_cases hMp : 0 < pg.mapPages
      · simp only [hMp, ↓reduceIte] at hB
        have hWf := hInv3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pg (List.getElem_mem hpPos)
        have hFit := (hWf.2.2.2.2.2.2.2.2.2.2.2.1 hMp).2.2.2.1
        have hPhys : pg.physBytes = pg.mapPages * 4096 := rfl
        have hGe : pg.stride ≤ (pg.lastIdx + 1) * pg.stride := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        omega
      · simp only [hMp, ↓reduceIte] at hB
        have hGe : pg.stride ≤ (pg.lastIdx + 1) * pg.stride := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        omega
    omega
  have hBodySplit := nested_child_body_split childAddr (cnt := cnt) (stride := childG.stride)
    (parentReq := parentReq) (by rw [hChildStr]; exact hcFit) hReq64
  refine X86.Entails.trans ?_
    (as_b113_loop_wp (oldFlags := oldFlags) hInv3 hVa3 hpPos hpIdxLt hsc hReqLt hReqFit hScLtP hpSc48 hpMaskNe hpIdxEq
      hRing0 hCm hMetaVa hCnt2 hCnt32 hpOffLe hpFit hcSmall hcFit hTbl3 hLow3 hMono3 hModePost hA
      cnt 0 (Nat.zero_add cnt))
  refine X86.Entails.trans (by
    sep_perm :
    _ ⊢ (((if pOff == 0 then X86.emp
           else X86.ptsTo (slot - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 pOff)) ∗
                X86.ptsToUninit slot (Pure.UNIT * pOff - 4)) ∗
          X86.ptsTo (childAddr - 4#64) .full [0#8] ∗
          X86.ptsTo (childAddr - 3#64) .full [BitVec.ofNat 8 (pIdx % 32) ||| 0xc0#8] ∗
          X86.ptsTo (childAddr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff))) ∗ _)) ?_
  dsimp only [Pure.UNIT, totalOff]
  rw [hPrefixPack]
  refine X86.Entails.trans (by
    sep_perm :
    _ ⊢ ((nestedSlotPrefixSep slot pIdx (pIdx * (pg.stride / 16)) pOff ∗
          activeSlotSuffixSep (childAddr + BitVec.ofNat 64 parentReq) (pg.slotEndAddr pIdx) remSlack) ∗ _)) ?_
  rw [hSlotPack]
  refine X86.Entails.trans (by
    sep_perm :
    _ ⊢ ((SlotAt pg pIdx (.nestedGroup st3.nextGroupId parentReq pOff) ∗
          (X86.ptsToU64 pg.groupAddr .full pg.metaAddr ∗
           GroupActiveIdxAt pg ∗
           X86.ptsToUninit (pg.groupAddr + 9#64) 3 ∗
           sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt pg p.2 p.1)
             (pg.slots.zipIdx.take pIdx ++ pg.slots.zipIdx.drop (pIdx + 1)) ∗
           (if 0 < pg.mapPages then
              X86.ptsToU8 (pg.slotEndAddr pg.lastIdx) .full 0#8 ∗
              X86.ptsToUninit (pg.groupAddr + BitVec.ofNat 64 (13 + (pg.lastIdx + 1) * pg.stride))
                (pg.physBytes - (13 + (pg.lastIdx + 1) * pg.stride)) ∗
              x86VmResources.anonRange pg.groupAddr pg.physBytes ∗
              x86VmResources.vmaTokenAt vg pg.groupAddr pg.physBytes
            else if 12 + (pg.lastIdx + 1) * pg.stride < pg.nestedBytes then
              X86.ptsToU8 (pg.slotEndAddr pg.lastIdx) .full 0#8 ∗
              X86.ptsToUninit (pg.groupAddr + BitVec.ofNat 64 (13 + (pg.lastIdx + 1) * pg.stride))
                (pg.nestedBytes - (13 + (pg.lastIdx + 1) * pg.stride))
            else X86.emp)) ∗
          sepList (GroupAt x86VmResources vg) (st3.groups.take pPos ++ st3.groups.drop (pPos + 1))) ∗ _)) ?_
  rw [← hChildAddrEq] at hBodySplit
  rw [hGrpSet, hBodySplit]
  simp only [List.replicate_zero, List.zipIdx_nil, sepList_nil, X86.emp_sepConj]
  unfold X86.ptsToU64; sep_perm

/-- `B109 -> (B112 | B110 -> (B115 -> B112 | B111 -> B112))`: write inner in-band header
    (`childAddr - 3`, `childAddr - 2`), read `parentReq32` from `ab 0`, write `activeSlotSuffixSep`
    tail bytes (`0`, `1..4`, `5`, `≥ 6`), and enter `B112`. -/
private theorem as_b109_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail physRem slotsRem pPos pIdx pOff cnt parentReq : Nat}
    {st0 st3 : Pure.MallocngState} {m pIdx64 oldFlags : BitVec 64} {A : X86.SepProp}
    {b3Opt : Option (BitVec 8)} {w16Opt : Option (BitVec 16)}
    (hInv3 : Pure.MallocngStateInv st3) (hVa3 : X86VaBounds st3)
    (hpPos : pPos < st3.groups.length)
    (hpIdxLt : pIdx < (st3.groups[pPos]'hpPos).slots.length)
    (hpIdx32 : pIdx < 32)
    (hpIdxTr : pIdx64.truncate 32 = BitVec.ofNat 32 pIdx)
    (hsc : sc < 48) (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hScLtP : sc < (st3.groups[pPos]'hpPos).sc)
    (hpSc48 : (st3.groups[pPos]'hpPos).sc < 48)
    (hpMaskNe : (st3.groups[pPos]'hpPos).availMask ≠ 0#32)
    (hpIdxEq : pIdx = Pure.ctz32Pure (st3.groups[pPos]'hpPos).availMask)
    (hRing0 : st3.activeRings[sc]? = some [])
    (hCm : CarvedMetaOk st3 m)
    (hMetaVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hCnt2 : 2 ≤ cnt) (hCnt32 : cnt ≤ 32)
    (hpOffLe : pOff ≤ 255)
    (hParReqLt : parentReq < 4096)
    (hpFit : 16 * pOff + parentReq + 4 ≤ (st3.groups[pPos]'hpPos).stride)
    (hcSmall : cnt * Pure.sizeClassStride sc ≤ 0xfffff)
    (hcFit : 12 + cnt * Pure.sizeClassStride sc ≤ parentReq)
    (hTbl3 : st3.allocTable = st0.allocTable)
    (hLow3 : ∀ k, k < sc → st3.activeRings[k]? = st0.activeRings[k]?)
    (hMono3 : Pure.AllocSlotMetaMono st0 st3)
    (hModePost :
      let pg := st3.groups[pPos]'hpPos
      let st3u := { st3 with
        usageByClass := st3.usageByClass.set sc
          (st3.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cnt) }
      let pg' : Pure.GroupDesc := { pg with
        availMask := Pure.popLowestBit32 pg.availMask
        slots := pg.slots.set pIdx (.nestedGroup st3u.nextGroupId parentReq pOff) }
      let childG := Pure.mkNestedChildGroup st3u pg pIdx pOff m sc (cnt - 1) parentReq
      AllocSlotModePost mode sc req physAvail slotsAvail physRem slotsRem st3u.groups.length st0
        (Pure.insertNestedGroupState st3u pPos pg' sc childG))
    (hA : (X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (BitVec.ofNat 32 parentReq)) ∗ A) ⊢
      |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab) :
    let pg := st3.groups[pPos]'hpPos
    let pg' : Pure.GroupDesc := { pg with
      availMask := Pure.popLowestBit32 pg.availMask
      slots := pg.slots.set pIdx (.nestedGroup st3.nextGroupId parentReq pOff) }
    let slot := pg.slotAddr pIdx
    let childAddr := slot + BitVec.ofNat 64 (16 * pOff)
    let remSlack := (pg.stride - Pure.IB) - (Pure.UNIT * pOff + parentReq)
    (X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (BitVec.ofNat 32 parentReq)) ∗ A ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st3 ∗
     sepList (MetaAreaAt x86VmResources vg st3.secret) st3.metaAreas ∗
     FreeMetaRingSep st3.freeMetaRing ∗
     sepList MetaSlot (st3.groups.set pPos pg') ∗
     (X86.ptsToU64 pg.groupAddr .full pg.metaAddr ∗
      GroupActiveIdxAt pg ∗
      X86.ptsToUninit (pg.groupAddr + 9#64) 3 ∗
      sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt pg p.2 p.1)
        (pg.slots.zipIdx.take pIdx ++ pg.slots.zipIdx.drop (pIdx + 1)) ∗
      (if 0 < pg.mapPages then
         X86.ptsToU8 (pg.slotEndAddr pg.lastIdx) .full 0#8 ∗
         X86.ptsToUninit (pg.groupAddr + BitVec.ofNat 64 (13 + (pg.lastIdx + 1) * pg.stride))
           (pg.physBytes - (13 + (pg.lastIdx + 1) * pg.stride)) ∗
         x86VmResources.anonRange pg.groupAddr pg.physBytes ∗
         x86VmResources.vmaTokenAt vg pg.groupAddr pg.physBytes
       else if 12 + (pg.lastIdx + 1) * pg.stride < pg.nestedBytes then
         X86.ptsToU8 (pg.slotEndAddr pg.lastIdx) .full 0#8 ∗
         X86.ptsToUninit (pg.groupAddr + BitVec.ofNat 64 (13 + (pg.lastIdx + 1) * pg.stride))
           (pg.nestedBytes - (13 + (pg.lastIdx + 1) * pg.stride))
       else X86.emp)) ∗
     sepList (GroupAt x86VmResources vg) (st3.groups.take pPos ++ st3.groups.drop (pPos + 1)) ∗
     (if pOff == 0 then X86.emp
      else X86.ptsTo (slot - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 pOff)) ∗
           X86.ptsToUninit slot (Pure.UNIT * pOff - 4)) ∗
     X86.ptsTo (childAddr - 4#64) .full [0#8] ∗
     as_optU8 (childAddr - 3#64) b3Opt ∗
     as_optU16 (childAddr - 2#64) w16Opt ∗
     X86.ptsToUninit childAddr parentReq ∗
     X86.ptsToUninit (childAddr + BitVec.ofNat 64 parentReq) remSlack ∗
     X86.brkOwn st3.brkStart st3.brkCur ∗
     SlabPool x86VmResources vg physRem slotsRem ∗
     AllocatorExtraInv physRem st3 ∗
     X86.ptsToU64 m .full 0#64 ∗
     X86.ptsToU64 (m + 8#64) .full 0#64 ∗
     X86.ptsToUninit (m + 16#64) 16 ∗
     X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 109
        [.int .w64 pIdx64, .int .w64 (BitVec.ofNat 64 cnt), .int .w64 (BitVec.ofNat 64 cnt),
         .int .w64 m, .int .w64 childAddr, .int .w64 pg.metaAddr,
         .int .w64 (pg.slotEndAddr pIdx),
         .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  intro pg pg' slot childAddr remSlack
  have hPgWf : Pure.GroupWf st3 pg :=
    hInv3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pg (List.getElem_mem hpPos)
  have hPgSc48 : pg.sc < 48 := hpSc48
  have hPgStr16 : pg.stride % 16 = 0 := by
    unfold Pure.GroupDesc.stride Pure.groupStride Pure.sizeClassStride Pure.UNIT
    by_cases hCond : (pg.lastIdx == 0 && decide (0 < pg.mapPages)) = true
    · simp only [hCond, hPgSc48, ↓reduceIte]
      have hMpPos : 0 < pg.mapPages := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond; exact hCond.2
      have h16 : 16 ≤ pg.mapPages * 4096 := by omega
      omega
    · simp only [hCond, Bool.false_eq_true, ↓reduceIte, hPgSc48]
      exact Nat.mul_mod_left _ 16
  have hPgStrLt : pg.stride < 2 ^ 31 :=
    hInv3.stride_lt_2pow31 pg (List.getElem_mem hpPos) hpSc48
  have hpFit' : 16 * pOff + parentReq + 4 ≤ pg.stride := hpFit
  have hpIdxTr8 : pIdx64.truncate 8 = BitVec.ofNat 8 pIdx := by
    have h1 : pIdx64.truncate 8 = (pIdx64.truncate 32).truncate 8 := by
      simp only [BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32)]
    rw [h1, hpIdxTr]
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : pIdx < 2 ^ 8)]
  have hpIdxZext : BitVec.zeroExtend 64 (pIdx64.truncate 32) =
      BitVec.zeroExtend 64 (BitVec.ofNat 8 pIdx) := by
    rw [hpIdxTr]; apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : pIdx < 2 ^ 32), Nat.mod_eq_of_lt (by omega : pIdx < 2 ^ 8)]
  have hTotalOff :
      BitVec.truncate 16 (((childAddr - pg.groupAddr) - 0x10#64) >>> 4) =
      BitVec.ofNat 16 (pIdx * (pg.stride / 16) + pOff) := by
    have hDiff : (childAddr - pg.groupAddr) - 0x10#64 =
        BitVec.ofNat 64 (pIdx * pg.stride + 16 * pOff) := by
      dsimp only [childAddr, slot, Pure.GroupDesc.slotAddr]
      rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc pg.groupAddr, BitVec.add_comm pg.groupAddr,
          BitVec.add_sub_cancel, BitVec.add_assoc (BitVec.ofNat 64 16), BitVec.add_comm (BitVec.ofNat 64 16),
          BitVec.add_sub_cancel]
    rw [hDiff]
    have hBnd : pIdx * pg.stride + 16 * pOff < 2 ^ 64 := by
      have : pIdx * pg.stride < 32 * 2 ^ 31 := Nat.mul_lt_mul_of_lt_of_lt hpIdx32 hPgStrLt
      omega
    have hDiv : (pIdx * pg.stride + 16 * pOff) / 16 = pIdx * (pg.stride / 16) + pOff := by
      have hMul : pg.stride = 16 * (pg.stride / 16) := by omega
      conv => lhs; arg 1; arg 1; arg 2; rw [hMul]
      rw [← Nat.mul_assoc, Nat.mul_comm pIdx 16, Nat.mul_assoc, ← Nat.mul_add]
      omega
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hBnd, Nat.shiftRight_eq_div_pow, show 2 ^ 4 = 16 from rfl, hDiv]
  have hDiffEnd : BitVec.truncate 32 (pg.slotEndAddr pIdx - childAddr) =
      BitVec.ofNat 32 (pg.stride - 4 - 16 * pOff) := by
    have hEq64 : pg.slotEndAddr pIdx - childAddr = BitVec.ofNat 64 (pg.stride - 4 - 16 * pOff) := by
      dsimp only [childAddr, slot, Pure.GroupDesc.slotAddr, Pure.GroupDesc.slotEndAddr]
      have hMul : (pIdx + 1) * pg.stride = pIdx * pg.stride + pg.stride := by rw [Nat.add_mul, Nat.one_mul]
      have h12 : 12 + (pIdx + 1) * pg.stride = (16 + pIdx * pg.stride) + 16 * pOff + (pg.stride - 4 - 16 * pOff) := by omega
      rw [h12, BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc pg.groupAddr,
          ← BitVec.add_assoc pg.groupAddr, BitVec.add_comm _ (BitVec.ofNat 64 (pg.stride - 4 - 16 * pOff)),
          BitVec.add_sub_cancel]
    rw [hEq64]; apply BitVec.eq_of_toNat_eq
    simp [
      Nat.mod_eq_of_lt (by omega : pg.stride - 4 - 16 * pOff < 2 ^ 32)]
  have hRem32 : BitVec.ofNat 32 (pg.stride - 4 - 16 * pOff) - BitVec.ofNat 32 parentReq =
      BitVec.ofNat 32 remSlack := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by
      simp [Nat.mod_eq_of_lt (by omega : pg.stride - 4 - 16 * pOff < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : parentReq < 2 ^ 32)]; omega)]
    simp [remSlack, Pure.IB, Pure.UNIT,
      Nat.mod_eq_of_lt (by omega : pg.stride - 4 - 16 * pOff < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : parentReq < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : (pg.stride - 4) - (16 * pOff + parentReq) < 2 ^ 32)]
    omega
  have hRemEq0 : (BitVec.ofNat 32 (pg.stride - 4 - 16 * pOff) == BitVec.ofNat 32 parentReq) =
      decide (remSlack = 0) := by
    by_cases h0 : remSlack = 0
    · have hE : pg.stride - 4 - 16 * pOff = parentReq := by dsimp only [remSlack, Pure.IB, Pure.UNIT] at h0; omega
      simp [h0, hE]
    · have hNe : pg.stride - 4 - 16 * pOff ≠ parentReq := by dsimp only [remSlack, Pure.IB, Pure.UNIT] at h0; omega
      simp only [h0, decide_false]
      refine beq_false_of_ne fun hBv => hNe ?_
      have := congrArg BitVec.toNat hBv
      simp [Nat.mod_eq_of_lt (by omega : pg.stride - 4 - 16 * pOff < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : parentReq < 2 ^ 32)] at this
      exact this
  -- Extract `pg'.metaAddr + 16 -> pg.groupAddr` from `sepList MetaSlot (st3.groups.set pPos pg')`
  have hpPos' : pPos < (st3.groups.set pPos pg').length := by simp [hpPos]
  have hMetaEx := sepList_extract MetaSlot (st3.groups.set pPos pg') pPos hpPos'
  have hGetPg' : (st3.groups.set pPos pg')[pPos]'hpPos' = pg' := by simp
  rw [hGetPg'] at hMetaEx
  have hMetaMemOpen : MetaSlot pg' =
      (X86.ptsTo (pg.metaAddr + 16#64) .full (AsmCore.leBytes64 pg.groupAddr) ∗
       (X86.ptsToU64 (pg'.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full pg'.prevMeta ∗
        X86.ptsToU64 (pg'.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full pg'.nextMeta ∗
        X86.ptsToU32 (pg'.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full pg'.availMask ∗
        X86.ptsToU32 (pg'.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full pg'.freedMask ∗
        X86.ptsToU64 (pg'.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
          (Pure.packMetaFlags pg'.lastIdx pg'.freeable pg'.sc pg'.mapPages))) := by
    unfold MetaSlot X86.ptsToU64
    change _ = (X86.ptsTo (pg'.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full (AsmCore.leBytes64 pg'.groupAddr) ∗ _)
    sep_perm
  have ha3 : childAddr + 0xfffffffffffffffd#64 = childAddr - 3#64 := by rw [BitVec.sub_eq_add_neg]; rfl
  have ha2 : childAddr + 0xfffffffffffffffe#64 = childAddr - 2#64 := by rw [BitVec.sub_eq_add_neg]; rfl
  alloc_slot_enter
  repeat wp_erased_pure
  -- 1. `LD.w64 [pg.metaAddr + 16]` (`= pg.groupAddr`)
  refine X86.Entails.trans (by rw [hMetaEx, hMetaMemOpen]; sep_perm :
    _ ⊢ (X86.ptsTo (pg.metaAddr + 16#64) .full (AsmCore.leBytes64 pg.groupAddr) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := pg.metaAddr + 16#64) (dq := .full) (bs := AsmCore.leBytes64 pg.groupAddr)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  -- Repack `sepList MetaSlot (st3.groups.set pPos pg')` immediately
  refine X86.Entails.trans (by
    change (X86.ptsTo (pg.metaAddr + 16#64) .full (AsmCore.leBytes64 pg.groupAddr) ∗ _) ⊢ _
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo (pg.metaAddr + 16#64) .full (AsmCore.leBytes64 pg.groupAddr) ∗
            (X86.ptsToU64 (pg'.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full pg'.prevMeta ∗
             X86.ptsToU64 (pg'.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full pg'.nextMeta ∗
             X86.ptsToU32 (pg'.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full pg'.availMask ∗
             X86.ptsToU32 (pg'.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full pg'.freedMask ∗
             X86.ptsToU64 (pg'.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
               (Pure.packMetaFlags pg'.lastIdx pg'.freeable pg'.sc pg'.mapPages))) ∗ _)) ?_
    rw [← hMetaMemOpen]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((MetaSlot pg' ∗
            sepList MetaSlot ((st3.groups.set pPos pg').take pPos ++ (st3.groups.set pPos pg').drop (pPos + 1))) ∗ _)) ?_
    rw [← hMetaEx]; exact X86.Entails.rfl :
    _ ⊢ (sepList MetaSlot (st3.groups.set pPos pg') ∗ _)) ?_
  repeat wp_erased_pure
  -- 2. `ST.w8 [childAddr - 3] := BitVec.ofNat 8 pIdx`
  refine X86.Entails.trans (by sep_perm : _ ⊢ (as_optU8 (childAddr - 3#64) b3Opt ∗ _)) ?_
  refine as_wpOps_store_optU8 (a := childAddr - 3#64) (old := b3Opt) (b := BitVec.ofNat 8 pIdx)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64, ha3])
    (by simp [envGet, List.getD, Option.getD_some, ProofLib.V4.Tactics.val_encodeLE_w8, hpIdxTr8]) ?_
  repeat wp_erased_pure
  -- 3. `ST.w16 [childAddr - 2] := totalOff`
  refine X86.Entails.trans (by sep_perm : _ ⊢ (as_optU16 (childAddr - 2#64) w16Opt ∗ _)) ?_
  refine as_wpOps_store_optU16 (a := childAddr - 2#64) (old := w16Opt)
    (w := BitVec.ofNat 16 (pIdx * (pg.stride / 16) + pOff))
    (by simp [envGet, List.getD, Option.getD_some, Val.as64, ha2])
    (by simp [envGet, List.getD, Option.getD_some, ProofLib.V4.Tactics.val_encodeLE_w16, hTotalOff]) ?_
  repeat wp_erased_pure
  -- 4. `LD.w32 [ab 0]` (`= BitVec.ofNat 32 parentReq`)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (BitVec.ofNat 32 parentReq)) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
    (a := ab 0) (dq := .full) (bs := AsmCore.leBytes32 (BitVec.ofNat 32 parentReq))
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
  repeat wp_erased_pure
  wp_erased_term
  rw [hDiffEnd, hRemEq0, hRem32, hpIdxZext]
  have hB3Mod : BitVec.ofNat 8 (pIdx % 32) = BitVec.ofNat 8 pIdx := by rw [Nat.mod_eq_of_lt hpIdx32]
  have hB3And : (BitVec.ofNat 8 (pIdx % 32) &&& 0x1f#8) = BitVec.ofNat 8 pIdx := by
    rw [hB3Mod]; have hfin : ∀ i : Fin 32, (BitVec.ofNat 8 i.val &&& 0x1f#8) = BitVec.ofNat 8 i.val := by decide
    exact hfin ⟨pIdx, hpIdx32⟩
  by_cases hRem0 : remSlack = 0
  · -- `remSlack = 0`: branch directly to `B112` with `remOff = 0#64`
    simp only [hRem0, decide_true, ↓reduceIte]
    have hSuf0 : X86.ptsToUninit (childAddr + BitVec.ofNat 64 parentReq) remSlack =
        activeSlotSuffixSep (childAddr + BitVec.ofNat 64 parentReq) (pg.slotEndAddr pIdx) remSlack := by
      unfold activeSlotSuffixSep; simp [hRem0, X86.ptsToUninit_zero]
    have hIb0 : (((BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 8 pIdx))) &&& 0x1f#32) +
        BitVec.truncate 32 0#64).truncate 8 = Pure.ibHdrByte pIdx remSlack := by
      rw [hRem0]
      have hEq : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 8 pIdx)) =
          (BitVec.ofNat 8 (pIdx % 32) &&& 0x1f#8).zeroExtend 32 := by
        rw [hB3And, BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
            BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
      rw [hEq]; exact enframe_b112_ibByte_zero pIdx hpIdx32
    refine X86.Entails.trans ?_
      (as_b112_wp (oldFlags := oldFlags) (A := X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (BitVec.ofNat 32 parentReq)) ∗ A)
        hInv3 hVa3 hpPos hpIdxLt hpIdx32 hsc hReqLt hReqFit hScLtP hpSc48 hpMaskNe hpIdxEq hRing0
        hCm hMetaVa hCnt2 hCnt32 hpOffLe hpFit hcSmall hcFit hTbl3 hLow3 hMono3 hModePost hA hIb0)
    rw [hRem0] at hSuf0
    have hRemEq : (st3.groups[pPos]'hpPos).stride - Pure.IB - (Pure.UNIT * pOff + parentReq) = 0 := hRem0
    rw [hRemEq, hSuf0]; sep_perm
  · -- `0 < remSlack`: enter `B110`
    simp only [hRem0, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hEndSum : (childAddr + BitVec.ofNat 64 parentReq) + BitVec.ofNat 64 remSlack = pg.slotEndAddr pIdx := by
      dsimp only [childAddr, slot, remSlack, Pure.GroupDesc.slotAddr, Pure.GroupDesc.slotEndAddr, Pure.UNIT, Pure.IB]
      have hNat : 16 + pIdx * pg.stride + (16 * pOff + (parentReq + ((pg.stride - 4) - (16 * pOff + parentReq)))) =
          12 + (pIdx + 1) * pg.stride := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
        ← BitVec.ofNat_add, ← BitVec.ofNat_add, hNat]
    have hNegRemAddr : pg.slotEndAddr pIdx +
        BitVec.signExtend 64 (0#32 - BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 remSlack))) =
        childAddr + BitVec.ofNat 64 parentReq := by
      have hTr : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 remSlack)) = BitVec.ofNat 32 remSlack := by
        simp only [BitVec.truncate_eq_setWidth,
          BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
      have hSext : BitVec.signExtend 64 (0#32 - BitVec.ofNat 32 remSlack) = 0#64 - BitVec.ofNat 64 remSlack := by
        have hLt31 : remSlack < 2 ^ 31 := by dsimp only [remSlack, Pure.IB, Pure.UNIT]; omega
        have hPos : 0 < remSlack := Nat.pos_of_ne_zero hRem0
        have hNeg32 : (0#32 - BitVec.ofNat 32 remSlack).toNat = 2 ^ 32 - remSlack := by
          rw [BitVec.toNat_sub]; simp [Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 32)]; omega
        have hToInt : (0#32 - BitVec.ofNat 32 remSlack).toInt = -(remSlack : Int) := by
          rw [BitVec.toInt_eq_toNat_cond, hNeg32]
          have hGe : ¬ (2 * (2 ^ 32 - remSlack) < 2 ^ 32) := by omega
          simp only [hGe, ↓reduceIte]; omega
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.signExtend, hToInt, BitVec.toNat_ofInt, BitVec.toNat_sub]
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 64)]
        omega
      rw [hTr, hSext, ← hEndSum, BitVec.sub_eq_add_neg, BitVec.zero_add,
          BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero]
    have hSle4 : (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 remSlack))).sle 4#32 =
        decide (remSlack ≤ 4) := by
      have hTr : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 remSlack)) = BitVec.ofNat 32 remSlack := by
        simp only [BitVec.truncate_eq_setWidth,
          BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
      have hLt31 : remSlack < 2 ^ 31 := by dsimp only [remSlack, Pure.IB, Pure.UNIT]; omega
      rw [hTr, BitVec.sle_eq_decide, bv32_toInt_ofNat hLt31, show (4#32 : BitVec 32).toInt = 4 from rfl]
      simp only [decide_eq_decide]; omega
    have hRemNe0B : (remSlack == 0) = false := beq_false_of_ne hRem0
    by_cases hLe4 : remSlack ≤ 4
    · -- `1 ≤ remSlack ≤ 4`: `B110 -> B115 -> B112`
      have hSplit1 : X86.ptsToUninit (childAddr + BitVec.ofNat 64 parentReq) remSlack =
          (X86.ptsToUninit (childAddr + BitVec.ofNat 64 parentReq) 1 ∗
           X86.ptsToUninit (childAddr + BitVec.ofNat 64 parentReq + 1#64) (remSlack - 1)) := by
        have hS : remSlack = 1 + (remSlack - 1) := by omega
        conv => lhs; rw [hS]
        exact X86.ptsToUninit_add (by omega)
      alloc_slot_enter; repeat wp_erased_pure
      refine X86.Entails.trans (by rw [hSplit1]; sep_perm :
        _ ⊢ (X86.ptsToUninit (childAddr + BitVec.ofNat 64 parentReq) 1 ∗ _)) ?_
      refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w8)
        (a := childAddr + BitVec.ofNat 64 parentReq)
        (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
              Option.getD_some, Val.as64]; exact hNegRemAddr) ?_
      simp only [envGet, List.getD, List.getElem?_cons_zero, 
        Option.getD_some, 
        ProofLib.V4.Tactics.val_encodeLE_w8]
      repeat wp_erased_pure; wp_erased_term
      rw [hSle4]; simp only [hLe4, decide_true, ↓reduceIte]
      -- `B115`: load `childAddr - 3` (`= BitVec.ofNat 8 pIdx`), shift `remSlack << 5` -> `B112`
      alloc_slot_enter; repeat wp_erased_pure
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (childAddr - 3#64) .full [BitVec.ofNat 8 pIdx] ∗ _)) ?_
      refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
        (a := childAddr - 3#64) (dq := .full) (bs := [BitVec.ofNat 8 pIdx])
        (by simp [envGet, List.getD, Option.getD_some, Val.as64, ha3])
        (by simp [MemW.bytes]) ?_
      simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
      repeat wp_erased_pure; wp_erased_term
      have hSufSmall :
          (X86.ptsTo (childAddr + BitVec.ofNat 64 parentReq) .full [0#8] ∗
           X86.ptsToUninit (childAddr + BitVec.ofNat 64 parentReq + 1#64) (remSlack - 1)) =
          activeSlotSuffixSep (childAddr + BitVec.ofNat 64 parentReq) (pg.slotEndAddr pIdx) remSlack := by
        unfold activeSlotSuffixSep X86.ptsToU8; simp [hRemNe0B, hLe4]
      have hIbSmall :
          (((BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 8 pIdx))) &&& 0x1f#32) +
            BitVec.truncate 32
              (BitVec.zeroExtend 64
                (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 remSlack)) <<< 5))).truncate 8 =
          Pure.ibHdrByte pIdx remSlack := by
        have hEq1 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 8 pIdx)) =
            (BitVec.ofNat 8 (pIdx % 32) &&& 0x1f#8).zeroExtend 32 := by
          rw [hB3And, BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
              BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
        have hEq2 : BitVec.truncate 32
            (BitVec.zeroExtend 64
              (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 remSlack)) <<< 5)) =
            BitVec.ofNat 32 remSlack <<< 5 := by
          simp only [BitVec.truncate_eq_setWidth,
            BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
        rw [hEq1, hEq2]
        exact enframe_b112_ibByte_small pIdx remSlack hpIdx32 (by omega) hLe4
      refine X86.Entails.trans ?_
        (as_b112_wp (oldFlags := oldFlags) (A := X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (BitVec.ofNat 32 parentReq)) ∗ A)
          hInv3 hVa3 hpPos hpIdxLt hpIdx32 hsc hReqLt hReqFit hScLtP hpSc48 hpMaskNe hpIdxEq hRing0
          hCm hMetaVa hCnt2 hCnt32 hpOffLe hpFit hcSmall hcFit hTbl3 hLow3 hMono3 hModePost hA hIbSmall)
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsTo (childAddr + BitVec.ofNat 64 parentReq) .full [0#8] ∗
              X86.ptsToUninit (childAddr + BitVec.ofNat 64 parentReq + 1#64) (remSlack - 1)) ∗ _)) ?_
      rw [hSufSmall]; sep_perm
    · -- `5 ≤ remSlack`: `B110 -> B111 -> B112`
      have hGe5 : 5 ≤ remSlack := by omega
      have hIbLarge :
          (((BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 8 pIdx))) &&& 0x1f#32) +
            BitVec.truncate 32 0x00000000ffffffa0#64).truncate 8 =
          Pure.ibHdrByte pIdx remSlack := by
        have hEq1 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 8 pIdx)) =
            (BitVec.ofNat 8 (pIdx % 32) &&& 0x1f#8).zeroExtend 32 := by
          rw [hB3And, BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
              BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
        have hEq2 : BitVec.truncate 32 0x00000000ffffffa0#64 = 0xffffffa0#32 := rfl
        rw [hEq1, hEq2]; exact enframe_b112_ibByte_large pIdx remSlack hpIdx32 hGe5
      have hRemTr : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 remSlack)) =
          BitVec.ofNat 32 remSlack := by
        simp only [BitVec.truncate_eq_setWidth,
          BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
      by_cases hEq5 : remSlack = 5
      · -- `remSlack = 5`: `B110` writes `[slotEnd - 5] := 0`, `B111` writes `[slotEnd - 4] := 5`, `[slotEnd - 5] := 0`
        have hSuf5 := enframe_split_suffix_eq5 (childAddr + BitVec.ofNat 64 parentReq)
          (pg.slotEndAddr pIdx) (by rw [← hEq5]; exact hEndSum)
        have hA5 : childAddr + BitVec.ofNat 64 parentReq = pg.slotEndAddr pIdx + 0xfffffffffffffffb#64 := by
          rw [← hEndSum, hEq5, BitVec.add_assoc (childAddr + BitVec.ofNat 64 parentReq),
              show (BitVec.ofNat 64 5 : BitVec 64) + 0xfffffffffffffffb#64 = 0#64 from rfl, BitVec.add_zero]
        alloc_slot_enter; repeat wp_erased_pure
        refine X86.Entails.trans (by rw [hEq5, hSuf5]; sep_perm :
          _ ⊢ (X86.ptsToUninit (pg.slotEndAddr pIdx + 0xfffffffffffffffb#64) 1 ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w8)
          (a := pg.slotEndAddr pIdx + 0xfffffffffffffffb#64)
          (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                Option.getD_some, Val.as64]; rw [hNegRemAddr, hA5]) ?_
        simp only [envGet, List.getD, List.getElem?_cons_zero, 
          Option.getD_some, 
          ProofLib.V4.Tactics.val_encodeLE_w8]
        repeat wp_erased_pure; wp_erased_term
        rw [hSle4]; simp only [hLe4, decide_false, Bool.false_eq_true, ↓reduceIte]
        -- `B111`
        alloc_slot_enter; repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsToUninit (pg.slotEndAddr pIdx + 0xfffffffffffffffc#64) 4 ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w32)
          (a := pg.slotEndAddr pIdx + 0xfffffffffffffffc#64)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
        simp only [envGet, List.getD, List.getElem?_cons_zero, 
          Option.getD_some, 
          ProofLib.V4.Tactics.val_encodeLE_w32, hRemTr]
        repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (pg.slotEndAddr pIdx + 0xfffffffffffffffb#64) .full [0#8] ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w8)
          (a := pg.slotEndAddr pIdx + 0xfffffffffffffffb#64)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64])
          (by simp [MemW.bytes]) ?_
        simp only [envGet, List.getD, List.getElem?_cons_zero, 
          Option.getD_some, 
          ProofLib.V4.Tactics.val_encodeLE_w8]
        repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (childAddr - 3#64) .full [BitVec.ofNat 8 pIdx] ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
          (a := childAddr - 3#64) (dq := .full) (bs := [BitVec.ofNat 8 pIdx])
          (by simp [envGet, List.getD, Option.getD_some, Val.as64, ha3])
          (by simp [MemW.bytes]) ?_
        simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
        repeat wp_erased_pure; wp_erased_term
        have hSuf5Pack :
            (X86.ptsTo (pg.slotEndAddr pIdx + 0xfffffffffffffffb#64) .full [0#8] ∗
             X86.ptsTo (pg.slotEndAddr pIdx + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 remSlack))) =
            activeSlotSuffixSep (childAddr + BitVec.ofNat 64 parentReq) (pg.slotEndAddr pIdx) remSlack := by
          rw [enframe_pack_footer5 (pg.slotEndAddr pIdx) remSlack]
          unfold activeSlotSuffixSep; simp [hEq5]
        refine X86.Entails.trans ?_
          (as_b112_wp (oldFlags := oldFlags) (A := X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (BitVec.ofNat 32 parentReq)) ∗ A)
            hInv3 hVa3 hpPos hpIdxLt hpIdx32 hsc hReqLt hReqFit hScLtP hpSc48 hpMaskNe hpIdxEq hRing0
            hCm hMetaVa hCnt2 hCnt32 hpOffLe hpFit hcSmall hcFit hTbl3 hLow3 hMono3 hModePost hA hIbLarge)
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.ptsTo (pg.slotEndAddr pIdx + 0xfffffffffffffffb#64) .full [0#8] ∗
                X86.ptsTo (pg.slotEndAddr pIdx + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 remSlack))) ∗ _)) ?_
        rw [hSuf5Pack]; sep_perm
      · -- `6 ≤ remSlack`: `enframe_split_suffix_ge6`
        have hGe6 : 6 ≤ remSlack := by omega
        have hSuf6 := enframe_split_suffix_ge6 (childAddr + BitVec.ofNat 64 parentReq)
          (pg.slotEndAddr pIdx) remSlack hGe6 hEndSum (by dsimp only [remSlack]; omega)
        alloc_slot_enter; repeat wp_erased_pure
        refine X86.Entails.trans (by rw [hSuf6]; sep_perm :
          _ ⊢ (X86.ptsToUninit (childAddr + BitVec.ofNat 64 parentReq) 1 ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w8)
          (a := childAddr + BitVec.ofNat 64 parentReq)
          (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                Option.getD_some, Val.as64]; exact hNegRemAddr) ?_
        simp only [envGet, List.getD, List.getElem?_cons_zero, 
          Option.getD_some, 
          ProofLib.V4.Tactics.val_encodeLE_w8]
        repeat wp_erased_pure; wp_erased_term
        rw [hSle4]; simp only [hLe4, decide_false, Bool.false_eq_true, ↓reduceIte]
        -- `B111`
        alloc_slot_enter; repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsToUninit (pg.slotEndAddr pIdx + 0xfffffffffffffffc#64) 4 ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w32)
          (a := pg.slotEndAddr pIdx + 0xfffffffffffffffc#64)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
        simp only [envGet, List.getD, List.getElem?_cons_zero, 
          Option.getD_some, 
          ProofLib.V4.Tactics.val_encodeLE_w32, hRemTr]
        repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsToUninit (pg.slotEndAddr pIdx + 0xfffffffffffffffb#64) 1 ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w8)
          (a := pg.slotEndAddr pIdx + 0xfffffffffffffffb#64)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
        simp only [envGet, List.getD, List.getElem?_cons_zero, 
          Option.getD_some, 
          ProofLib.V4.Tactics.val_encodeLE_w8]
        repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (childAddr - 3#64) .full [BitVec.ofNat 8 pIdx] ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
          (a := childAddr - 3#64) (dq := .full) (bs := [BitVec.ofNat 8 pIdx])
          (by simp [envGet, List.getD, Option.getD_some, Val.as64, ha3])
          (by simp [MemW.bytes]) ?_
        simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
        repeat wp_erased_pure; wp_erased_term
        have hSuf6Pack :
            (X86.ptsTo (childAddr + BitVec.ofNat 64 parentReq) .full [0#8] ∗
             X86.ptsToUninit (childAddr + BitVec.ofNat 64 parentReq + 1#64) (remSlack - 6) ∗
             X86.ptsTo (pg.slotEndAddr pIdx + 0xfffffffffffffffb#64) .full [0#8] ∗
             X86.ptsTo (pg.slotEndAddr pIdx + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 remSlack))) =
            activeSlotSuffixSep (childAddr + BitVec.ofNat 64 parentReq) (pg.slotEndAddr pIdx) remSlack := by
          have hF5 := enframe_pack_footer5 (pg.slotEndAddr pIdx) remSlack
          unfold activeSlotSuffixSep X86.ptsToU8
          simp only [hRemNe0B, hLe4, show (remSlack == 5) = false from beq_false_of_ne hEq5,
            Bool.false_eq_true, ↓reduceIte]
          rw [← hF5]
        refine X86.Entails.trans ?_
          (as_b112_wp (oldFlags := oldFlags) (A := X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (BitVec.ofNat 32 parentReq)) ∗ A)
            hInv3 hVa3 hpPos hpIdxLt hpIdx32 hsc hReqLt hReqFit hScLtP hpSc48 hpMaskNe hpIdxEq hRing0
            hCm hMetaVa hCnt2 hCnt32 hpOffLe hpFit hcSmall hcFit hTbl3 hLow3 hMono3 hModePost hA hIbLarge)
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.ptsTo (childAddr + BitVec.ofNat 64 parentReq) .full [0#8] ∗
                X86.ptsToUninit (childAddr + BitVec.ofNat 64 parentReq + 1#64) (remSlack - 6) ∗
                X86.ptsTo (pg.slotEndAddr pIdx + 0xfffffffffffffffb#64) .full [0#8] ∗
                X86.ptsTo (pg.slotEndAddr pIdx + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 remSlack))) ∗ _)) ?_
        rw [hSuf6Pack]; sep_perm

/-- `B100 -> (B101 ->) B102 -> B104 -> (B105 ->) B107 -> (B108 ->) B109`: read cycling offset
    from the parent's free slot, clamp to `maxSlack / 16` via `enframe_cycling_reduce_bv`, write
    optional outer `0xe0` prefix in `B108`, and enter `B109`. -/
private theorem as_b100_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail physRem slotsRem pPos pIdx cnt parentReq : Nat}
    {st0 st3 : Pure.MallocngState} {m pIdx64 oldFlags mmapCtr64 : BitVec 64} {A : X86.SepProp}
    (hInv3 : Pure.MallocngStateInv st3) (hVa3 : X86VaBounds st3)
    (hpPos : pPos < st3.groups.length)
    (hpIdxLt : pIdx < (st3.groups[pPos]'hpPos).slots.length)
    (hpIdx32 : pIdx < 32)
    (hpIdxTr : pIdx64.truncate 32 = BitVec.ofNat 32 pIdx)
    (hsc : sc < 48) (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hScLtP : sc < (st3.groups[pPos]'hpPos).sc)
    (hpSc48 : (st3.groups[pPos]'hpPos).sc < 48)
    (hpMaskNe : (st3.groups[pPos]'hpPos).availMask ≠ 0#32)
    (hpIdxEq : pIdx = Pure.ctz32Pure (st3.groups[pPos]'hpPos).availMask)
    (hRing0 : st3.activeRings[sc]? = some [])
    (hCm : CarvedMetaOk st3 m)
    (hMetaVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hCnt2 : 2 ≤ cnt) (hCnt32 : cnt ≤ 32)
    (hParReqLt : parentReq < 4096)
    (hParFit0 : parentReq + 4 ≤ (st3.groups[pPos]'hpPos).stride)
    (hStrideEq : (st3.groups[pPos]'hpPos).stride = parentReq + 4)
    (hcSmall : cnt * Pure.sizeClassStride sc ≤ 0xfffff)
    (hcFit : 12 + cnt * Pure.sizeClassStride sc ≤ parentReq)
    (hTbl3 : st3.allocTable = st0.allocTable)
    (hLow3 : ∀ k, k < sc → st3.activeRings[k]? = st0.activeRings[k]?)
    (hMono3 : Pure.AllocSlotMetaMono st0 st3)
    (hModePost :
      let pg := st3.groups[pPos]'hpPos
      let st3u := { st3 with
        usageByClass := st3.usageByClass.set sc
          (st3.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cnt) }
      let pg' : Pure.GroupDesc := { pg with
        availMask := Pure.popLowestBit32 pg.availMask
        slots := pg.slots.set pIdx (.nestedGroup st3u.nextGroupId parentReq 0) }
      let childG := Pure.mkNestedChildGroup st3u pg pIdx 0 m sc (cnt - 1) parentReq
      AllocSlotModePost mode sc req physAvail slotsAvail physRem slotsRem st3u.groups.length st0
        (Pure.insertNestedGroupState st3u pPos pg' sc childG))
    (hA : (X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (BitVec.ofNat 32 parentReq)) ∗ A) ⊢
      |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab) :
    let pg := st3.groups[pPos]'hpPos
    let pgPop : Pure.GroupDesc := { pg with availMask := Pure.popLowestBit32 pg.availMask }
    (X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (BitVec.ofNat 32 parentReq)) ∗ A ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st3 ∗
     sepList (MetaAreaAt x86VmResources vg st3.secret) st3.metaAreas ∗
     FreeMetaRingSep st3.freeMetaRing ∗
     sepList MetaSlot (st3.groups.set pPos pgPop) ∗
     sepList (GroupAt x86VmResources vg) st3.groups ∗
     X86.brkOwn st3.brkStart st3.brkCur ∗
     SlabPool x86VmResources vg physRem slotsRem ∗
     AllocatorExtraInv physRem st3 ∗
     X86.ptsToU64 m .full 0#64 ∗
     X86.ptsToU64 (m + 8#64) .full 0#64 ∗
     X86.ptsToUninit (m + 16#64) 16 ∗
     X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 100
        [.int .w64 pIdx64, .int .w64 (BitVec.ofNat 64 cnt), .int .w64 mmapCtr64,
         .int .w64 (BitVec.ofNat 64 cnt), .int .w64 m, .int .w64 pg.metaAddr,
         .int .w64 (BitVec.ofNat 64 parentReq), .int .w64 (BitVec.ofNat 64 pg.stride),
         .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  intro pg pgPop
  have hPgWf : Pure.GroupWf st3 pg :=
    hInv3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pg (List.getElem_mem hpPos)
  have hPgStrLt : pg.stride < 2 ^ 31 :=
    hInv3.stride_lt_2pow31 pg (List.getElem_mem hpPos) hpSc48
  have hParFit0' : parentReq + 4 ≤ pg.stride := hParFit0
  have hAvailBit : pg.availMask.getLsbD pIdx = true := by
    rw [hpIdxEq]
    exact (Pure.lsb_eq_shiftLeft_ctz32 hpMaskNe).2
  have hSlotFree : ∃ hdr3, pg.slots[pIdx]'hpIdxLt = .free hdr3 := by
    have hSlotWf := hPgWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 pIdx hpIdxLt
    dsimp only at hSlotWf
    cases hS : pg.slots[pIdx]'hpIdxLt with
    | free hdr3 => exact ⟨hdr3, rfl⟩
    | userAlloc aid req off =>
      rw [hS] at hSlotWf; dsimp only at hSlotWf
      simp only [BitVec.getLsbD_or, hAvailBit, Bool.true_or] at hSlotWf
      cases hSlotWf.1
    | nestedGroup cgid preq off =>
      rw [hS] at hSlotWf; dsimp only at hSlotWf
      simp only [BitVec.getLsbD_or, hAvailBit, Bool.true_or] at hSlotWf
      cases hSlotWf.1
  obtain ⟨hdr3, hSlotEq⟩ := hSlotFree
  have hGrpEx := sepList_extract (GroupAt x86VmResources vg) st3.groups pPos hpPos
  have hSlotEx := groupAt_extract_slot (vm := x86VmResources) (vg := vg) (g := pg) hpIdxLt
  rw [hSlotEq] at hSlotEx
  have hFreeSplit := as_slot_free_split pg pIdx hdr3 (by omega) (by omega)
  -- `MetaSlot` of `pgPop` is identical to `MetaSlot` of `pg'` (`slots` doesn't appear in `MetaSlot`)
  have hpPos' : pPos < (st3.groups.set pPos pgPop).length := by simp [hpPos]
  have hMetaEx := sepList_extract MetaSlot (st3.groups.set pPos pgPop) pPos hpPos'
  have hGetPop : (st3.groups.set pPos pgPop)[pPos]'hpPos' = pgPop := by simp
  rw [hGetPop] at hMetaEx
  have hMetaMemOpen : MetaSlot pgPop =
      (X86.ptsTo (pg.metaAddr + 16#64) .full (AsmCore.leBytes64 pg.groupAddr) ∗
       (X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full pgPop.prevMeta ∗
        X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full pgPop.nextMeta ∗
        X86.ptsToU32 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full pgPop.availMask ∗
        X86.ptsToU32 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full pgPop.freedMask ∗
        X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
          (Pure.packMetaFlags pgPop.lastIdx pgPop.freeable pgPop.sc pgPop.mapPages))) := by
    unfold MetaSlot X86.ptsToU64
    change _ = (X86.ptsTo (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full (AsmCore.leBytes64 pgPop.groupAddr) ∗ _)
    sep_perm
  have hpIdxSext : BitVec.signExtend 64 (pIdx64.truncate 32) = BitVec.ofNat 64 pIdx := by
    rw [hpIdxTr]
    have hfin : ∀ i : Fin 32, BitVec.signExtend 64 (BitVec.ofNat 32 i.val) = BitVec.ofNat 64 i.val := by decide
    exact hfin ⟨pIdx, hpIdx32⟩
  let maxSlack := pg.stride - parentReq - 4
  have hMaxSlack64 : (BitVec.ofNat 64 pg.stride - BitVec.ofNat 64 parentReq) + 0xfffffffffffffffc#64 =
      BitVec.ofNat 64 maxSlack := by
    apply BitVec.eq_of_toNat_eq
    have hSub : BitVec.ofNat 64 pg.stride - BitVec.ofNat 64 parentReq = BitVec.ofNat 64 (pg.stride - parentReq) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by simp [Nat.mod_eq_of_lt (by omega : pg.stride < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : parentReq < 2 ^ 64)]; omega)]
      simp [Nat.mod_eq_of_lt (by omega : pg.stride < 2 ^ 64), Nat.mod_eq_of_lt (by omega : parentReq < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : pg.stride - parentReq < 2 ^ 64)]
    rw [hSub, show (0xfffffffffffffffc#64 : BitVec 64) = 0#64 - 4#64 from rfl]
    have h4 : BitVec.ofNat 64 (pg.stride - parentReq) + (0#64 - 4#64) =
        BitVec.ofNat 64 (pg.stride - parentReq) - BitVec.ofNat 64 4 := by
      rw [BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.sub_eq_add_neg]
    rw [h4, BitVec.toNat_sub_of_le (by simp [Nat.mod_eq_of_lt (by omega : pg.stride - parentReq < 2 ^ 64)]; omega)]
    simp [maxSlack, Nat.mod_eq_of_lt (by omega : pg.stride - parentReq < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : pg.stride - parentReq - 4 < 2 ^ 64)]
  have hMaxSlackU : BitVec.ofNat 64 maxSlack >>> 4 =
      BitVec.ofNat 64 (maxSlack / 16) := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : maxSlack < 2 ^ 64), Nat.mod_eq_of_lt (by omega : maxSlack / 16 < 2 ^ 64),
      Nat.shiftRight_eq_div_pow]
  have hSlotAddrEq : pg.groupAddr + (BitVec.signExtend 64 (pIdx64.truncate 32) * BitVec.ofNat 64 pg.stride) + 0x10#64 =
      pg.slotAddr pIdx := by
    rw [hpIdxSext]; unfold Pure.GroupDesc.slotAddr
    rw [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_assoc, BitVec.add_comm _ 0x10#64]
  have hSlotEndEq' : pg.slotAddr pIdx + BitVec.ofNat 64 pg.stride + 0xfffffffffffffffc#64 =
      pg.slotEndAddr pIdx := by
    unfold Pure.GroupDesc.slotAddr Pure.GroupDesc.slotEndAddr
    have hEq : (12 + (pIdx + 1) * pg.stride) + 4 = (16 + pIdx * pg.stride) + pg.stride := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hBv : BitVec.ofNat 64 (12 + (pIdx + 1) * pg.stride) + 4#64 =
        BitVec.ofNat 64 (16 + pIdx * pg.stride) + BitVec.ofNat 64 pg.stride := by
      rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, hEq]
    have hSub : BitVec.ofNat 64 (16 + pIdx * pg.stride) + BitVec.ofNat 64 pg.stride + 0xfffffffffffffffc#64 =
        BitVec.ofNat 64 (12 + (pIdx + 1) * pg.stride) := by
      rw [← hBv, BitVec.add_assoc, show (4#64 : BitVec 64) + 0xfffffffffffffffc#64 = 0#64 from rfl, BitVec.add_zero]
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 (16 + pIdx * pg.stride)), hSub]
  -- Shared continuation from `B102` for any `off8 : BitVec 8` and materialized `b3` + `w16Opt`
  have hFromB102 : ∀ (off8 : BitVec 8) (b3 : BitVec 8) (w16Opt : Option (BitVec 16)),
      (X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (BitVec.ofNat 32 parentReq)) ∗ A ∗
       AllocCtx (pl.atomAddr malloc_contextAtomId) st3 ∗
       sepList (MetaAreaAt x86VmResources vg st3.secret) st3.metaAreas ∗
       FreeMetaRingSep st3.freeMetaRing ∗
       sepList MetaSlot (st3.groups.set pPos pgPop) ∗
       (X86.ptsToU64 pg.groupAddr .full pg.metaAddr ∗
        GroupActiveIdxAt pg ∗
        X86.ptsToUninit (pg.groupAddr + 9#64) 3 ∗
        sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt pg p.2 p.1)
          (pg.slots.zipIdx.take pIdx ++ pg.slots.zipIdx.drop (pIdx + 1)) ∗
        (if 0 < pg.mapPages then
           X86.ptsToU8 (pg.slotEndAddr pg.lastIdx) .full 0#8 ∗
           X86.ptsToUninit (pg.groupAddr + BitVec.ofNat 64 (13 + (pg.lastIdx + 1) * pg.stride))
             (pg.physBytes - (13 + (pg.lastIdx + 1) * pg.stride)) ∗
           x86VmResources.anonRange pg.groupAddr pg.physBytes ∗
           x86VmResources.vmaTokenAt vg pg.groupAddr pg.physBytes
         else if 12 + (pg.lastIdx + 1) * pg.stride < pg.nestedBytes then
           X86.ptsToU8 (pg.slotEndAddr pg.lastIdx) .full 0#8 ∗
           X86.ptsToUninit (pg.groupAddr + BitVec.ofNat 64 (13 + (pg.lastIdx + 1) * pg.stride))
             (pg.nestedBytes - (13 + (pg.lastIdx + 1) * pg.stride))
         else X86.emp)) ∗
       sepList (GroupAt x86VmResources vg) (st3.groups.take pPos ++ st3.groups.drop (pPos + 1)) ∗
       X86.ptsTo (pg.slotAddr pIdx + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo (pg.slotAddr pIdx + 0xfffffffffffffffd#64) .full [b3] ∗
       as_optU16 (pg.slotAddr pIdx + 0xfffffffffffffffe#64) w16Opt ∗
       X86.ptsToUninit (pg.slotAddr pIdx) (pg.stride - 4) ∗
       X86.brkOwn st3.brkStart st3.brkCur ∗
       SlabPool x86VmResources vg physRem slotsRem ∗
       AllocatorExtraInv physRem st3 ∗
       X86.ptsToU64 m .full 0#64 ∗
       X86.ptsToU64 (m + 8#64) .full 0#64 ∗
       X86.ptsToUninit (m + 16#64) 16 ∗
       X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
          (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
          (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
          onExit 102
          [.int .w64 pIdx64, .int .w64 (BitVec.ofNat 64 cnt),
           .int .w64 (BitVec.zeroExtend 64 off8),
           .int .w64 (BitVec.ofNat 64 cnt), .int .w64 m, .int .w64 (pg.slotAddr pIdx),
           .int .w64 pg.metaAddr, .int .w64 (BitVec.ofNat 64 maxSlack),
           .int .w64 (BitVec.ofNat 64 (maxSlack / 16)),
           .int .w64 (pg.slotEndAddr pIdx),
           .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
           .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
           .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
    intro off8 b3 w16Opt
    -- Shared continuation from `B107` for any clamped `pOff ≤ min 255 (maxSlack / 16)`
    have hFromB107 : ∀ (pOff : Nat), pOff ≤ 255 → pOff ≤ maxSlack / 16 →
        (X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (BitVec.ofNat 32 parentReq)) ∗ A ∗
         AllocCtx (pl.atomAddr malloc_contextAtomId) st3 ∗
         sepList (MetaAreaAt x86VmResources vg st3.secret) st3.metaAreas ∗
         FreeMetaRingSep st3.freeMetaRing ∗
         sepList MetaSlot (st3.groups.set pPos pgPop) ∗
         (X86.ptsToU64 pg.groupAddr .full pg.metaAddr ∗
          GroupActiveIdxAt pg ∗
          X86.ptsToUninit (pg.groupAddr + 9#64) 3 ∗
          sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt pg p.2 p.1)
            (pg.slots.zipIdx.take pIdx ++ pg.slots.zipIdx.drop (pIdx + 1)) ∗
          (if 0 < pg.mapPages then
             X86.ptsToU8 (pg.slotEndAddr pg.lastIdx) .full 0#8 ∗
             X86.ptsToUninit (pg.groupAddr + BitVec.ofNat 64 (13 + (pg.lastIdx + 1) * pg.stride))
               (pg.physBytes - (13 + (pg.lastIdx + 1) * pg.stride)) ∗
             x86VmResources.anonRange pg.groupAddr pg.physBytes ∗
             x86VmResources.vmaTokenAt vg pg.groupAddr pg.physBytes
           else if 12 + (pg.lastIdx + 1) * pg.stride < pg.nestedBytes then
             X86.ptsToU8 (pg.slotEndAddr pg.lastIdx) .full 0#8 ∗
             X86.ptsToUninit (pg.groupAddr + BitVec.ofNat 64 (13 + (pg.lastIdx + 1) * pg.stride))
               (pg.nestedBytes - (13 + (pg.lastIdx + 1) * pg.stride))
           else X86.emp)) ∗
         sepList (GroupAt x86VmResources vg) (st3.groups.take pPos ++ st3.groups.drop (pPos + 1)) ∗
         X86.ptsTo (pg.slotAddr pIdx + 0xfffffffffffffffc#64) .full [0#8] ∗
         X86.ptsTo (pg.slotAddr pIdx + 0xfffffffffffffffd#64) .full [b3] ∗
         as_optU16 (pg.slotAddr pIdx + 0xfffffffffffffffe#64) w16Opt ∗
         X86.ptsToUninit (pg.slotAddr pIdx) (pg.stride - 4) ∗
         X86.brkOwn st3.brkStart st3.brkCur ∗
         SlabPool x86VmResources vg physRem slotsRem ∗
         AllocatorExtraInv physRem st3 ∗
         X86.ptsToU64 m .full 0#64 ∗
         X86.ptsToU64 (m + 8#64) .full 0#64 ∗
         X86.ptsToUninit (m + 16#64) 16 ∗
         X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
          wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
              (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
              (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
              onExit 107
              [.int .w64 pIdx64, .int .w64 (BitVec.ofNat 64 cnt),
               .int .w64 (BitVec.ofNat 64 pOff),
               .int .w64 (BitVec.ofNat 64 cnt), .int .w64 m, .int .w64 (pg.slotAddr pIdx),
               .int .w64 pg.metaAddr, .int .w64 (pg.slotEndAddr pIdx),
               .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
               .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
               .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
      intro pOff hpOffLe hpOffMax
      have hpFit : 16 * pOff + parentReq + 4 ≤ pg.stride := by dsimp only [maxSlack] at hpOffMax; omega
      have hMetaSetEq : sepList MetaSlot (st3.groups.set pPos pgPop) =
          sepList MetaSlot (st3.groups.set pPos
            { pg with availMask := Pure.popLowestBit32 pg.availMask,
                      slots := pg.slots.set pIdx (.nestedGroup st3.nextGroupId parentReq pOff) }) := by
        have hEq1 : MetaSlot pgPop = MetaSlot { pg with
            availMask := Pure.popLowestBit32 pg.availMask,
            slots := pg.slots.set pIdx (.nestedGroup st3.nextGroupId parentReq pOff) } := rfl
        rw [← sepList_set MetaSlot st3.groups pPos hpPos pgPop, hEq1, sepList_set MetaSlot st3.groups pPos hpPos]
      have hTrOff : (BitVec.truncate 32 (BitVec.ofNat 64 pOff) &&& BitVec.truncate 32 (BitVec.ofNat 64 pOff) == 0#32) =
          decide (pOff = 0) := by
        have hTr : BitVec.truncate 32 (BitVec.ofNat 64 pOff) = BitVec.ofNat 32 pOff := by
          apply BitVec.eq_of_toNat_eq
          simp [Nat.mod_eq_of_lt (by omega : pOff < 2 ^ 32)]
        rw [hTr, BitVec.and_self]
        by_cases h0 : pOff = 0
        · simp [h0]
        · simp only [h0, decide_false]
          refine beq_false_of_ne fun h => h0 ?_
          have := congrArg BitVec.toNat h
          simp [Nat.mod_eq_of_lt (by omega : pOff < 2 ^ 32)] at this; exact this
      alloc_slot_enter; repeat wp_erased_pure; wp_erased_term
      rw [hTrOff]
      by_cases h0 : pOff = 0
      · subst h0
        simp only [decide_true, ↓reduceIte]
        have hZero := enframe_split_uninit_zero (pg.slotAddr pIdx) pg.stride parentReq hParFit0 (by omega)
        have hAddr0 : pg.slotAddr pIdx + BitVec.ofNat 64 (16 * 0) = pg.slotAddr pIdx := by simp
        have ha4 : pg.slotAddr pIdx + 0xfffffffffffffffc#64 = pg.slotAddr pIdx - 4#64 := by rw [BitVec.sub_eq_add_neg]; rfl
        have ha3 : pg.slotAddr pIdx + 0xfffffffffffffffd#64 = pg.slotAddr pIdx - 3#64 := by rw [BitVec.sub_eq_add_neg]; rfl
        have ha2 : pg.slotAddr pIdx + 0xfffffffffffffffe#64 = pg.slotAddr pIdx - 2#64 := by rw [BitVec.sub_eq_add_neg]; rfl
        rw [← hAddr0]
        refine X86.Entails.trans ?_
          (as_b109_wp (oldFlags := oldFlags) (pOff := 0) (b3Opt := some b3) (w16Opt := w16Opt)
            hInv3 hVa3 hpPos hpIdxLt hpIdx32 hpIdxTr hsc hReqLt hReqFit hScLtP hpSc48 hpMaskNe
            hpIdxEq hRing0 hCm hMetaVa hCnt2 hCnt32 (by omega) hParReqLt hpFit hcSmall hcFit
            hTbl3 hLow3 hMono3 hModePost hA)
        dsimp only [as_optU8, Pure.UNIT, Pure.IB]
        simp only [beq_self_eq_true, ↓reduceIte, X86.emp_sepConj, hAddr0, Nat.mul_zero, Nat.zero_add,
          BitVec.add_zero]
        rw [hZero, ha4, ha3, ha2, hMetaSetEq]; sep_perm
      · exfalso
        have hMs0 : maxSlack = 0 := by dsimp only [maxSlack, pg]; omega
        omega
    -- `B102`: load `slot - 4` (`= 0#8`) -> `B104`
    alloc_slot_enter; repeat wp_erased_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (pg.slotAddr pIdx + 0xfffffffffffffffc#64) .full [0#8] ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
      (a := pg.slotAddr pIdx + 0xfffffffffffffffc#64) (dq := .full) (bs := [0#8])
      (by simp [envGet, List.getD, Option.getD_some, Val.as64])
      (by simp [MemW.bytes]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
    repeat wp_erased_pure; wp_erased_term
    simp only [beq_self_eq_true, ↓reduceIte]
    -- `B104`: compare `(maxSlack / 16).uge off8`
    alloc_slot_enter; repeat wp_erased_pure; wp_erased_term
    have hOffSext : BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 off8)) =
        BitVec.ofNat 64 off8.toNat := by
      apply BitVec.eq_of_toNat_eq
      have h8 : off8.toNat < 256 := off8.isLt
      have hTr : BitVec.truncate 32 (BitVec.zeroExtend 64 off8) = BitVec.ofNat 32 off8.toNat := by
        apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : off8.toNat < 2 ^ 32)]
      rw [hTr]
      have hfin : ∀ o : Fin 256, (BitVec.signExtend 64 (BitVec.ofNat 32 o.val)).toNat =
          (BitVec.ofNat 64 o.val).toNat := by decide +kernel
      exact hfin ⟨off8.toNat, h8⟩
    have hUge : (BitVec.ofNat 64 off8.toNat).ule (BitVec.ofNat 64 (maxSlack / 16)) =
        decide (off8.toNat ≤ maxSlack / 16) := by
      rw [BitVec.ule_eq_decide]
      simp [Nat.mod_eq_of_lt (by omega : maxSlack / 16 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : off8.toNat < 2 ^ 64)]
    rw [hOffSext, hUge]
    by_cases hLeMax : off8.toNat ≤ maxSlack / 16
    · simp only [hLeMax, decide_true, ↓reduceIte]
      have hZext : BitVec.zeroExtend 64 off8 = BitVec.ofNat 64 off8.toNat := by
        apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : off8.toNat < 2 ^ 64)]
      rw [hZext]
      refine X86.Entails.trans ?_ (hFromB107 off8.toNat (by have := off8.isLt; omega) hLeMax)
      change (X86.ptsTo (pg.slotAddr pIdx + 0xfffffffffffffffc#64) .full [0#8] ∗ _) ⊢ _; sep_perm
    · simp only [hLeMax, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- `B105`: reduce `off8` via `enframe_cycling_reduce_bv` -> `B107`
      have hRed := enframe_cycling_reduce_bv maxSlack off8 (by omega) (by omega)
      dsimp only at hRed
      obtain ⟨hResNat, hResLe, hResSext⟩ := hRed
      alloc_slot_enter; repeat wp_erased_pure; wp_erased_term
      have hOff32Eq : BitVec.truncate 32 (BitVec.zeroExtend 64 off8) = BitVec.zeroExtend 32 off8 := by
        simp only [BitVec.truncate_eq_setWidth,
          BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
      have hAddComm : ∀ a b : BitVec 32, (~~~a) + b = b + (~~~a) := fun a b => BitVec.add_comm _ _
      simp only [hOff32Eq, hAddComm]
      let m0 : BitVec 64 := BitVec.ofNat 64 maxSlack >>> 5 ||| BitVec.ofNat 64 (maxSlack / 16)
      let m1 : BitVec 64 := m0 >>> 2 ||| m0
      have hm1 : m0 ||| (m0 >>> 2) = m1 := BitVec.or_comm _ _
      have hm2 : m1 ||| (m1 >>> 4) = (m1 >>> 4) ||| m1 := BitVec.or_comm _ _
      rw [show (BitVec.ofNat 64 maxSlack >>> 5 ||| BitVec.ofNat 64 (maxSlack / 16)) |||
            (BitVec.ofNat 64 maxSlack >>> 5 ||| BitVec.ofNat 64 (maxSlack / 16)) >>> 2 = m1 from hm1, hm2]
      have hUgeTrue : (BitVec.ofNat 64 (Pure.reduceCyclingOff maxSlack off8)).ule
          (BitVec.ofNat 64 (maxSlack / 16)) = true := by
        rw [BitVec.ule_eq_decide]
        have hLt64 : Pure.reduceCyclingOff maxSlack off8 < 2 ^ 64 := by omega
        simp [Nat.mod_eq_of_lt (by omega : maxSlack / 16 < 2 ^ 64), Nat.mod_eq_of_lt hLt64]
        omega
      have hZextRes : ∀ r : BitVec 32, r.toNat = Pure.reduceCyclingOff maxSlack off8 →
          BitVec.zeroExtend 64 r = BitVec.ofNat 64 (Pure.reduceCyclingOff maxSlack off8) := by
        intro r hr; apply BitVec.eq_of_toNat_eq
        simp [hr, Nat.mod_eq_of_lt (by omega : Pure.reduceCyclingOff maxSlack off8 < 2 ^ 64)]
      rw [hResSext, hUgeTrue, hZextRes _ hResNat]
      simp only [↓reduceIte]
      have hOffLt256 : off8.toNat < 256 := off8.isLt
      refine X86.Entails.trans ?_ (hFromB107 (Pure.reduceCyclingOff maxSlack off8) (by omega) (by omega))
      change (X86.ptsTo (pg.slotAddr pIdx + 0xfffffffffffffffc#64) .full [0#8] ∗ _) ⊢ _; sep_perm
  -- `B100`: load `pg.groupAddr` from `pg.metaAddr + 16`, load `slot - 3` (`b3`) via `as_wpOps_load_optU8`
  alloc_slot_enter
  repeat wp_erased_pure
  refine X86.Entails.trans (by rw [hMetaEx, hMetaMemOpen]; sep_perm :
    _ ⊢ (X86.ptsTo (pg.metaAddr + 16#64) .full (AsmCore.leBytes64 pg.groupAddr) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := pg.metaAddr + 16#64) (dq := .full) (bs := AsmCore.leBytes64 pg.groupAddr)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  -- Repack `sepList MetaSlot` immediately
  refine X86.Entails.trans (by
    change (X86.ptsTo (pg.metaAddr + 16#64) .full (AsmCore.leBytes64 pg.groupAddr) ∗ _) ⊢ _
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo (pg.metaAddr + 16#64) .full (AsmCore.leBytes64 pg.groupAddr) ∗
            (X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full pgPop.prevMeta ∗
             X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full pgPop.nextMeta ∗
             X86.ptsToU32 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full pgPop.availMask ∗
             X86.ptsToU32 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full pgPop.freedMask ∗
             X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
               (Pure.packMetaFlags pgPop.lastIdx pgPop.freeable pgPop.sc pgPop.mapPages))) ∗ _)) ?_
    rw [← hMetaMemOpen]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((MetaSlot pgPop ∗
            sepList MetaSlot ((st3.groups.set pPos pgPop).take pPos ++ (st3.groups.set pPos pgPop).drop (pPos + 1))) ∗ _)) ?_
    rw [← hMetaEx]; exact X86.Entails.rfl :
    _ ⊢ (sepList MetaSlot (st3.groups.set pPos pgPop) ∗ _)) ?_
  repeat wp_erased_pure
  -- Load `slot - 3` (`b3`)
  refine X86.Entails.trans (by rw [hGrpEx, hSlotEx, hFreeSplit]; sep_perm :
    _ ⊢ (as_optU8 (pg.slotAddr pIdx + 0xfffffffffffffffd#64) (hdr3.map Prod.fst) ∗ _)) ?_
  refine as_wpOps_load_optU8 (a := pg.slotAddr pIdx + 0xfffffffffffffffd#64) (old := hdr3.map Prod.fst)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64, hSlotAddrEq]) fun b3 _ => ?_
  repeat wp_erased_pure
  wp_erased_term
  rw [hSlotAddrEq, hMaxSlack64, hMaxSlackU, hSlotEndEq']
  by_cases hb3 : b3 = 0#8
  · simp only [hb3, beq_self_eq_true, ↓reduceIte]
    refine X86.Entails.trans ?_ (hFromB102 (mmapCtr64.truncate 8) 0#8 (hdr3.map Prod.snd))
    sep_perm
  · have hb3F : (b3 == 0#8) = false := beq_false_of_ne hb3
    simp only [hb3F, Bool.false_eq_true, ↓reduceIte]
    -- `B101`: load `slot - 2` (`w16`) via `as_wpOps_load_optU16`, compute `(w16 + 1).truncate 8` -> `B102`
    alloc_slot_enter; repeat wp_erased_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (as_optU16 (pg.slotAddr pIdx + 0xfffffffffffffffe#64) (hdr3.map Prod.snd) ∗ _)) ?_
    refine as_wpOps_load_optU16 (a := pg.slotAddr pIdx + 0xfffffffffffffffe#64) (old := hdr3.map Prod.snd)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64]) fun w16 => ?_
    repeat wp_erased_pure; wp_erased_term
    refine X86.Entails.trans ?_ (hFromB102 ((w16.zeroExtend 32 + 1#32).truncate 8) b3 (some w16))
    dsimp only [as_optU16]; sep_perm

/-- `B92 -> (B99 | B93 -> (B99 | B94)) -> B100`: load `ctx.mmap_counter`, `ctx.active[pSc]`,
    `size_classes[pSc]` (`parentReq = sizeClassStride pSc - 4`), spill `parentReq` to `ab 0`,
    compute `pg.stride` from `pg.flags`, and enter `B100`. -/
private theorem as_b92_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc pSc req physAvail slotsAvail physRem slotsRem pPos pIdx cnt : Nat}
    {st0 st3 : Pure.MallocngState} {m pIdx64 oldFlags : BitVec 64} {ab0Old : BitVec 32}
    {A : X86.SepProp}
    (hEnv : AllocSlotSymEnv pl envCtx)
    (hInv3 : Pure.MallocngStateInv st3) (hVa3 : X86VaBounds st3)
    (hpPos : pPos < st3.groups.length)
    (hpIdxLt : pIdx < (st3.groups[pPos]'hpPos).slots.length)
    (hpIdx32 : pIdx < 32)
    (hpIdxTr : pIdx64.truncate 32 = BitVec.ofNat 32 pIdx)
    (hsc : sc < 48) (hpScLe23 : pSc ≤ 23) (hScLtP : sc < pSc)
    (hPgSc : (st3.groups[pPos]'hpPos).sc = pSc)
    (hPgHead : activeRingHead st3 pSc = (st3.groups[pPos]'hpPos).metaAddr)
    (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hpMaskNe : (st3.groups[pPos]'hpPos).availMask ≠ 0#32)
    (hpIdxEq : pIdx = Pure.ctz32Pure (st3.groups[pPos]'hpPos).availMask)
    (hRing0 : st3.activeRings[sc]? = some [])
    (hCm : CarvedMetaOk st3 m)
    (hMetaVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hCnt2 : 2 ≤ cnt) (hCnt32 : cnt ≤ 32)
    (hPgStrideGe : Pure.sizeClassStride pSc ≤ (st3.groups[pPos]'hpPos).stride)
    (hcSmall : cnt * Pure.sizeClassStride sc ≤ 0xfffff)
    (hcFit : 12 + cnt * Pure.sizeClassStride sc ≤ Pure.sizeClassStride pSc - 4)
    (hTbl3 : st3.allocTable = st0.allocTable)
    (hLow3 : ∀ k, k < sc → st3.activeRings[k]? = st0.activeRings[k]?)
    (hMono3 : Pure.AllocSlotMetaMono st0 st3)
    (hModePost :
      let pg := st3.groups[pPos]'hpPos
      let parentReq := Pure.sizeClassStride pSc - 4
      let st3u := { st3 with
        usageByClass := st3.usageByClass.set sc
          (st3.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cnt) }
      let pg' : Pure.GroupDesc := { pg with
        availMask := Pure.popLowestBit32 pg.availMask
        slots := pg.slots.set pIdx (.nestedGroup st3u.nextGroupId parentReq 0) }
      let childG := Pure.mkNestedChildGroup st3u pg pIdx 0 m sc (cnt - 1) parentReq
      AllocSlotModePost mode sc req physAvail slotsAvail physRem slotsRem st3u.groups.length st0
        (Pure.insertNestedGroupState st3u pPos pg' sc childG))
    (hA : ∀ v : BitVec 32, (X86.ptsTo (ab 0) .full (AsmCore.leBytes32 v) ∗ A) ⊢
      |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab) :
    let pg := st3.groups[pPos]'hpPos
    let pgPop : Pure.GroupDesc := { pg with availMask := Pure.popLowestBit32 pg.availMask }
    (AllocSlotROData pl ∗
     X86.ptsTo (ab 0) .full (AsmCore.leBytes32 ab0Old) ∗ A ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st3 ∗
     sepList (MetaAreaAt x86VmResources vg st3.secret) st3.metaAreas ∗
     FreeMetaRingSep st3.freeMetaRing ∗
     sepList MetaSlot (st3.groups.set pPos pgPop) ∗
     sepList (GroupAt x86VmResources vg) st3.groups ∗
     X86.brkOwn st3.brkStart st3.brkCur ∗
     SlabPool x86VmResources vg physRem slotsRem ∗
     AllocatorExtraInv physRem st3 ∗
     X86.ptsToU64 m .full 0#64 ∗
     X86.ptsToU64 (m + 8#64) .full 0#64 ∗
     X86.ptsToUninit (m + 16#64) 16 ∗
     X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 92
        [.int .w64 pIdx64, .int .w64 (BitVec.ofNat 64 cnt), .int .w64 (BitVec.ofNat 64 pSc),
         .int .w64 (BitVec.ofNat 64 cnt), .int .w64 m,
         .int .w64 (pl.atomAddr malloc_size_classesAtomId),
         .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  intro pg pgPop
  have hpSc48 : pSc < 48 := by omega
  have hPgSc48 : pg.sc < 48 := by rw [hPgSc]; exact hpSc48
  have hScLtPg : sc < pg.sc := by rw [hPgSc]; exact hScLtP
  have hPgWf : Pure.GroupWf st3 pg :=
    hInv3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pg (List.getElem_mem hpPos)
  rcases hPgWf with ⟨_, _, _, _, _, hPgLast32, _, _, _, _, _, hPgMpPos, _, _, _, _, _, _, _, _, _, _, _, _⟩
  let parentReq := Pure.sizeClassStride pSc - 4
  have hParReqLt : parentReq < 4096 := by
    have hfin : ∀ s : Fin 24, Pure.sizeClassStride s.val ≤ 2048 := by decide
    have hLe2048 : Pure.sizeClassStride pSc ≤ 2048 := hfin ⟨pSc, by omega⟩
    dsimp only [parentReq]; omega
  have hParFit0 : parentReq + 4 ≤ pg.stride := by
    have hGe16 : 16 ≤ Pure.sizeClassStride pSc := (Pure.sizeClassStride_bounds hpSc48).1
    have hGeStr : Pure.sizeClassStride pSc ≤ pg.stride := hPgStrideGe
    dsimp only [parentReq]; omega
  obtain ⟨hPar32, hPar64⟩ := nested_b92_parentReq_eq hpScLe23
  have hpScSext : BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 pSc)) = BitVec.ofNat 64 pSc := by
    have hfin : ∀ s : Fin 24, BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 s.val)) =
        BitVec.ofNat 64 s.val := by decide
    exact hfin ⟨pSc, by omega⟩
  have hActAddr : pl.atomAddr malloc_contextAtomId +
      (BitVec.ofNat 64 pSc <<< 3) + 0x50#64 =
      pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * pSc) := by
    have hSh : BitVec.ofNat 64 pSc <<< 3 = BitVec.ofNat 64 (8 * pSc) := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : pSc < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 * pSc < 2 ^ 64)]; omega
    rw [hSh, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (8 * pSc)) 0x50#64, ← BitVec.add_assoc]
  have hScAddr : pl.atomAddr malloc_size_classesAtomId +
      (BitVec.ofNat 64 pSc <<< 1) =
      pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * pSc) := by
    have hSh : BitVec.ofNat 64 pSc <<< 1 = BitVec.ofNat 64 (2 * pSc) := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : pSc < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 2 * pSc < 2 ^ 64)]; omega
    rw [hSh]
  -- Extract `ctx.mmapCounter` and `ctx.active[pSc]` from `AllocCtx st3`
  obtain ⟨Fmc, hMcOld, _⟩ := allocCtx_focus_mmapCounter (pl.atomAddr malloc_contextAtomId) st3
  obtain ⟨Fact, hActOld, _⟩ := u64ArrayAt_focus_update
    (pl.atomAddr malloc_contextAtomId + 80#64)
    ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st3))
    (by simp [Pure.NUM_SIZE_CLASSES]; exact hpSc48)
  have hGetAct : ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st3))[pSc]'(by
      simp [Pure.NUM_SIZE_CLASSES]; exact hpSc48) = pg.metaAddr := by
    simp [List.getElem_map, List.getElem_range, hPgHead, pg]
  rw [hGetAct] at hActOld
  have hCtxActOpen : ∃ Fca : X86.SepProp,
      AllocCtx (pl.atomAddr malloc_contextAtomId) st3 =
        (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * pSc)) .full
            (AsmCore.leBytes64 pg.metaAddr) ∗ Fca) := by
    unfold AllocCtx
    have h80 : pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE =
        pl.atomAddr malloc_contextAtomId + 80#64 := rfl
    rw [h80, hActOld]; unfold X86.ptsToU64; exact ⟨_, by sep_perm⟩
  obtain ⟨Fca, hActCtxOpen⟩ := hCtxActOpen
  -- Open `pgPop.flags` (`pg.metaAddr + 32`) from `sepList MetaSlot (st3.groups.set pPos pgPop)`
  have hpPos' : pPos < (st3.groups.set pPos pgPop).length := by simp [hpPos]
  have hMetaEx := sepList_extract MetaSlot (st3.groups.set pPos pgPop) pPos hpPos'
  have hGetPop : (st3.groups.set pPos pgPop)[pPos]'hpPos' = pgPop := by simp
  rw [hGetPop] at hMetaEx
  let pgFlags := Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages
  have hMetaFlagsOpen : MetaSlot pgPop =
      (X86.ptsToU64 (pg.metaAddr + 32#64) .full pgFlags ∗
       (X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full pgPop.prevMeta ∗
        X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full pgPop.nextMeta ∗
        X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full pgPop.groupAddr ∗
        X86.ptsToU32 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full pgPop.availMask ∗
        X86.ptsToU32 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full pgPop.freedMask)) := by
    unfold MetaSlot; change _ = (X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full _ ∗ _)
    sep_perm
  -- Shared `B99` handler (when `pg.stride = Pure.sizeClassStride pg.sc`)
  have hB99 : (pg.stride = Pure.sizeClassStride pSc) →
      (AllocSlotROData pl ∗
       X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (BitVec.ofNat 32 parentReq)) ∗ A ∗
       AllocCtx (pl.atomAddr malloc_contextAtomId) st3 ∗
       sepList (MetaAreaAt x86VmResources vg st3.secret) st3.metaAreas ∗
       FreeMetaRingSep st3.freeMetaRing ∗
       sepList MetaSlot (st3.groups.set pPos pgPop) ∗
       sepList (GroupAt x86VmResources vg) st3.groups ∗
       X86.brkOwn st3.brkStart st3.brkCur ∗
       SlabPool x86VmResources vg physRem slotsRem ∗
       AllocatorExtraInv physRem st3 ∗
       X86.ptsToU64 m .full 0#64 ∗
       X86.ptsToU64 (m + 8#64) .full 0#64 ∗
       X86.ptsToUninit (m + 16#64) 16 ∗
       X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
          (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
          (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
          onExit 99
          [.int .w64 pIdx64, .int .w64 (BitVec.ofNat 64 cnt),
           .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 st3.mmapCounter)),
           .int .w64 (BitVec.ofNat 64 cnt), .int .w64 m, .int .w64 pg.metaAddr,
           .int .w64 (pl.atomAddr malloc_size_classesAtomId),
           .int .w64 (BitVec.ofNat 64 parentReq),
           .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
           .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
           .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
    intro hStrEq
    have hLo16Sc := packMetaFlags_lo16_sc (freeable := pg.freeable) (sc := pg.sc) (mapPages := pg.mapPages) hPgLast32 hPgSc48
    rw [hPgSc] at hLo16Sc
    have hStride64 : BitVec.signExtend 64
        ((BitVec.zeroExtend 32 (BitVec.ofNat 16 (Pure.sizeClassUnits pSc))) <<< 4) =
        BitVec.ofNat 64 pg.stride := by
      rw [hStrEq]
      have hfin : ∀ s : Fin 24,
          BitVec.signExtend 64
            ((BitVec.zeroExtend 32 (BitVec.ofNat 16 (Pure.sizeClassUnits s.val))) <<< 4) =
          BitVec.ofNat 64 (Pure.sizeClassStride s.val) := by decide
      exact hfin ⟨pSc, by omega⟩
    alloc_slot_enter; repeat wp_erased_pure
    -- Load `u16` at `pg.metaAddr + 32`
    refine X86.Entails.trans (by
      rw [hMetaEx, hMetaFlagsOpen, ptsToU64_split_lo16 (pg.metaAddr + 32#64) pgFlags]; sep_perm :
      _ ⊢ (X86.ptsTo (pg.metaAddr + 32#64) .full (AsmCore.leBytes16 (pgFlags.truncate 16)) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
      (a := pg.metaAddr + 32#64) (dq := .full) (bs := AsmCore.leBytes16 (pgFlags.truncate 16))
      (by simp [envGet, List.getD, Option.getD_some, Val.as64])
      (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w16]
    -- Repack `sepList MetaSlot` immediately
    refine X86.Entails.trans (by
      change (X86.ptsTo (pg.metaAddr + 32#64) .full (AsmCore.leBytes16 (pgFlags.truncate 16)) ∗ _) ⊢ _
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsTo (pg.metaAddr + 32#64) .full (AsmCore.leBytes16 (pgFlags.truncate 16)) ∗
              X86.ptsTo (pg.metaAddr + 32#64 + 2#64) .full ((AsmCore.leBytes64 pgFlags).drop 2)) ∗ _)) ?_
      rw [← ptsToU64_split_lo16 (pg.metaAddr + 32#64) pgFlags]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsToU64 (pg.metaAddr + 32#64) .full pgFlags ∗
              (X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full pgPop.prevMeta ∗
               X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full pgPop.nextMeta ∗
               X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full pgPop.groupAddr ∗
               X86.ptsToU32 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full pgPop.availMask ∗
               X86.ptsToU32 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full pgPop.freedMask)) ∗ _)) ?_
      rw [← hMetaFlagsOpen]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((MetaSlot pgPop ∗
              sepList MetaSlot ((st3.groups.set pPos pgPop).take pPos ++ (st3.groups.set pPos pgPop).drop (pPos + 1))) ∗ _)) ?_
      rw [← hMetaEx]; sep_perm :
      _ ⊢ (AllocSlotROData pl ∗ _)) ?_
    repeat wp_erased_pure
    -- Load `size_classes[pSc]`
    refine X86.Entails.trans (X86.sepConj_mono_left _ (rodata_dup_sc pl hpSc48)) ?_
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * pSc)) .discarded
             (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits pSc))) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
      (a := pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * pSc))
      (dq := .discarded) (bs := AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits pSc)))
      (by have hLo16Sc' : (((bvInsertBits 0 16 (BitVec.zeroExtend 64 (pgFlags.truncate 16))
              (BitVec.zeroExtend 64 (pgFlags.truncate 16 >>> 6))).truncate 32) &&& 0x3f#32) =
              BitVec.ofNat 32 pSc := by dsimp only [pgFlags]; rw [hPgSc]; exact hLo16Sc
          have hZextPsc : BitVec.zeroExtend 64 (BitVec.ofNat 32 pSc) = BitVec.ofNat 64 pSc := by
            apply BitVec.eq_of_toNat_eq
            simp [Nat.mod_eq_of_lt (by omega : pSc < 2 ^ 32), Nat.mod_eq_of_lt (by omega : pSc < 2 ^ 64)]
          dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.as64]
          rw [hLo16Sc', hZextPsc, hScAddr])
      (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w16]
    repeat wp_erased_pure; wp_erased_term
    rw [hStride64]
    refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ (AllocSlotROData pl ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
    refine X86.Entails.trans ?_
      (as_b100_wp (oldFlags := oldFlags) hInv3 hVa3 hpPos hpIdxLt hpIdx32 hpIdxTr hsc hReqLt hReqFit hScLtPg
        hPgSc48 hpMaskNe hpIdxEq hRing0 hCm hMetaVa hCnt2 hCnt32 hParReqLt hParFit0
        (by
          have hS := group_stride_eq_of_sc_le_23 hInv3 (List.getElem_mem hpPos) (by rw [hPgSc]; exact hpScLe23)
          rw [hPgSc] at hS; dsimp only [parentReq]
          have h16 : 16 ≤ Pure.sizeClassStride pSc := (Pure.sizeClassStride_bounds (by omega)).1
          omega)
        hcSmall hcFit hTbl3 hLow3 hMono3 hModePost (hA (BitVec.ofNat 32 parentReq)))
    sep_perm
  -- `B92` body
  alloc_slot_enter; repeat wp_erased_pure
  -- 1. `LD.w32 [ctx + 12]` (`mmapCounter`)
  refine X86.Entails.trans (by rw [hMcOld]; sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 12#64) .full
           (AsmCore.leBytes32 (BitVec.ofNat 32 st3.mmapCounter)) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
    (a := pl.atomAddr malloc_contextAtomId + 12#64) (dq := .full)
    (bs := AsmCore.leBytes32 (BitVec.ofNat 32 st3.mmapCounter))
    (by simp [envGet, List.getD, Option.getD_some, Val.as64, hEnv.sym10])
    (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
  -- Repack `AllocCtx st3`, then open `ctx.active[pSc]`
  refine X86.Entails.trans (by
    change (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 12#64) .full
      (AsmCore.leBytes32 (BitVec.ofNat 32 st3.mmapCounter)) ∗ _) ⊢ _
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo (pl.atomAddr malloc_contextAtomId + 12#64) .full
              (AsmCore.leBytes32 (BitVec.ofNat 32 st3.mmapCounter)) ∗ Fmc) ∗ _)) ?_
    rw [← hMcOld, hActCtxOpen]; sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * pSc)) .full
           (AsmCore.leBytes64 pg.metaAddr) ∗ _)) ?_
  repeat wp_erased_pure
  -- 2. `LD.w64 [ctx.active[pSc]]` (`= pg.metaAddr`)
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * pSc)) (dq := .full)
    (bs := AsmCore.leBytes64 pg.metaAddr)
    (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.as64]; rw [hpScSext, hActAddr])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  -- Repack `AllocCtx st3`
  refine X86.Entails.trans (by
    change (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * pSc)) .full
      (AsmCore.leBytes64 pg.metaAddr) ∗ _) ⊢ _
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * pSc)) .full
              (AsmCore.leBytes64 pg.metaAddr) ∗ Fca) ∗ _)) ?_
    rw [← hActCtxOpen]; sep_perm : _ ⊢ (AllocSlotROData pl ∗ _)) ?_
  repeat wp_erased_pure
  -- 3. `LD.w16 [size_classes[pSc]]`
  refine X86.Entails.trans (X86.sepConj_mono_left _ (rodata_dup_sc pl hpSc48)) ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * pSc)) .discarded
           (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits pSc))) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
    (a := pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * pSc)) (dq := .discarded)
    (bs := AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits pSc)))
    (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.as64]; rw [hpScSext, hScAddr])
    (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w16]
  refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
  repeat wp_erased_pure
  -- 4. `ST.w32 [ab 0] := parentReq32`
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (ab 0) .full (AsmCore.leBytes32 ab0Old) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w32)
    (a := ab 0)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, 
    ProofLib.V4.Tactics.val_encodeLE_w32, hPar32]
  repeat wp_erased_pure
  -- 5. `LD.w8 [pg.metaAddr + 32]` (low byte of `pgFlags`)
  refine X86.Entails.trans (by
    rw [hMetaEx, hMetaFlagsOpen, ptsToU64_split_lo8 (pg.metaAddr + 32#64) pgFlags]; sep_perm :
    _ ⊢ (X86.ptsTo (pg.metaAddr + 32#64) .full [pgFlags.truncate 8] ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
    (a := pg.metaAddr + 32#64) (dq := .full) (bs := [pgFlags.truncate 8])
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
  -- Repack `sepList MetaSlot` immediately
  refine X86.Entails.trans (by
    change (X86.ptsTo (pg.metaAddr + 32#64) .full [pgFlags.truncate 8] ∗ _) ⊢ _
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo (pg.metaAddr + 32#64) .full [pgFlags.truncate 8] ∗
            X86.ptsTo (pg.metaAddr + 32#64 + 1#64) .full ((AsmCore.leBytes64 pgFlags).drop 1)) ∗ _)) ?_
    rw [← ptsToU64_split_lo8 (pg.metaAddr + 32#64) pgFlags]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsToU64 (pg.metaAddr + 32#64) .full pgFlags ∗
            (X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full pgPop.prevMeta ∗
             X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full pgPop.nextMeta ∗
             X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full pgPop.groupAddr ∗
             X86.ptsToU32 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full pgPop.availMask ∗
             X86.ptsToU32 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full pgPop.freedMask)) ∗ _)) ?_
    rw [← hMetaFlagsOpen]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((MetaSlot pgPop ∗
            sepList MetaSlot ((st3.groups.set pPos pgPop).take pPos ++ (st3.groups.set pPos pgPop).drop (pPos + 1))) ∗ _)) ?_
    rw [← hMetaEx]; exact X86.Entails.rfl :
    _ ⊢ (sepList MetaSlot (st3.groups.set pPos pgPop) ∗ _)) ?_
  repeat wp_erased_pure; wp_erased_term
  have hPar64' : BitVec.signExtend 64 (BitVec.ofNat 32 (Pure.sizeClassStride pSc - 4)) =
      BitVec.ofNat 64 parentReq := by
    dsimp only [parentReq]; rw [← hPar32]; exact hPar64
  rw [hPar64']
  have hLo8 := (packMetaFlags_lo8_parts (freeable := pg.freeable) (sc := pg.sc) (mapPages := pg.mapPages) hPgLast32).1
  have hLo8_8 : BitVec.truncate 8 (Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages) &&& 0x1f#8 =
      BitVec.ofNat 8 pg.lastIdx := by
    have h1 := congrArg (BitVec.truncate 8) hLo8
    have hL : ∀ x : BitVec 8, BitVec.truncate 8 (BitVec.zeroExtend 32 x &&& 0x1f#32) = x &&& 0x1f#8 := by decide +kernel
    have hR : BitVec.truncate 8 (BitVec.ofNat 32 pg.lastIdx) = BitVec.ofNat 8 pg.lastIdx := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : pg.lastIdx < 2 ^ 8)]
    rw [hL, hR] at h1; exact h1
  dsimp only [pgFlags]
  rw [hLo8_8]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * pSc)) .discarded
            (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits pSc))) ∗
          AllocSlotROData pl) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
  by_cases hL0 : pg.lastIdx = 0
  · simp only [hL0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    -- `B93`: load full `u64` at `pg.metaAddr + 32`, mask `0xfffffffffffff000#64`
    alloc_slot_enter; repeat wp_erased_pure
    refine X86.Entails.trans (by rw [hMetaEx, hMetaFlagsOpen]; unfold X86.ptsToU64; sep_perm :
      _ ⊢ (X86.ptsTo (pg.metaAddr + 32#64) .full (AsmCore.leBytes64 pgFlags) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
      (a := pg.metaAddr + 32#64) (dq := .full) (bs := AsmCore.leBytes64 pgFlags)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64])
      (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
    -- Repack `sepList MetaSlot`
    refine X86.Entails.trans (by
      change (X86.ptsTo (pg.metaAddr + 32#64) .full (AsmCore.leBytes64 pgFlags) ∗ _) ⊢ _
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsTo (pg.metaAddr + 32#64) .full (AsmCore.leBytes64 pgFlags) ∗
              (X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full pgPop.prevMeta ∗
               X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full pgPop.nextMeta ∗
               X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full pgPop.groupAddr ∗
               X86.ptsToU32 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full pgPop.availMask ∗
               X86.ptsToU32 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full pgPop.freedMask)) ∗ _)) ?_
      have hMFO := hMetaFlagsOpen
      unfold X86.ptsToU64 at hMFO ⊢
      rw [← hMFO]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((MetaSlot pgPop ∗
              sepList MetaSlot ((st3.groups.set pPos pgPop).take pPos ++ (st3.groups.set pPos pgPop).drop (pPos + 1))) ∗ _)) ?_
      rw [← hMetaEx]; exact X86.Entails.rfl :
      _ ⊢ (sepList MetaSlot (st3.groups.set pPos pgPop) ∗ _)) ?_
    repeat wp_erased_pure; wp_erased_term
    have hHiMask : pgFlags &&& 0xfffffffffffff000#64 = BitVec.ofNat 64 (pg.mapPages * 4096) := by
      dsimp only [pgFlags, Pure.packMetaFlags]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
      by_cases h12 : i < 12
      · have hm : Nat.testBit 18446744073709547520 i = false :=
          (by decide : ∀ j : Fin 12, Nat.testBit 18446744073709547520 j.val = false) ⟨i, h12⟩
        have h4096 : (pg.mapPages * 4096).testBit i = false := by
          have hEq : pg.mapPages * 4096 = pg.mapPages <<< 12 := by rw [Nat.shiftLeft_eq]
          rw [hEq, Nat.testBit_shiftLeft]; simp [show ¬ (12 ≤ i) by omega]
        rw [hm, Bool.and_false, h4096]
      · have hm : Nat.testBit 18446744073709547520 i = true :=
          (by decide : ∀ j : Fin 64, ¬ (j.val < 12) → Nat.testBit 18446744073709547520 j.val = true) ⟨i, hi⟩ h12
        have hl0 : (pg.lastIdx % 32).testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0 < 32))
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ i)))
        have hfr0 : ((if pg.freeable then 32#64 else 0#64) : BitVec 64).getLsbD i = false := by
          cases pg.freeable
          · simp
          · exact (by decide : ∀ j : Fin 64, ¬ (j.val < 12) → (32#64 : BitVec 64).getLsbD j.val = false) ⟨i, hi⟩ h12
        have hsc0 : (pg.sc % 64).testBit (i - 6) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0 < 64))
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ i - 6)))
        have hSh : (pg.mapPages * 4096).testBit i = pg.mapPages.testBit (i - 12) := by
          have hEq : pg.mapPages * 4096 = pg.mapPages <<< 12 := by rw [Nat.shiftLeft_eq]
          rw [hEq, Nat.testBit_shiftLeft]; simp [show 12 ≤ i by omega]
        simp only [hm, hl0, hfr0, hsc0, hSh, show ¬ (i < 6) by omega, show ¬ (i < 12) by omega,
          show i - 12 < 64 by omega, decide_true, decide_false, Bool.not_false,
          Bool.false_or, Bool.and_true, Bool.true_and, Bool.and_false]
    rw [hHiMask]
    by_cases hMp0 : pg.mapPages = 0
    · simp only [hMp0, Nat.zero_mul, beq_self_eq_true, ↓reduceIte]
      have hStrEq : pg.stride = Pure.sizeClassStride pSc := by
        unfold Pure.GroupDesc.stride Pure.groupStride
        rw [hPgSc, hMp0]; simp [hpSc48]
      refine X86.Entails.trans ?_ (hB99 hStrEq); sep_perm
    · have hMpPos : 0 < pg.mapPages := by omega
      have hPgVa := (hVa3.2.1 pg (List.getElem_mem hpPos)).2
      simp only [hMpPos, ↓reduceIte] at hPgVa
      have hPhysEq : pg.physBytes = pg.mapPages * 4096 := rfl
      have hLim64 := X86_USER_VA_LIMIT.isLt
      have hMpLt : pg.mapPages * 4096 < 2 ^ 64 := by omega
      have hNe0 : (BitVec.ofNat 64 (pg.mapPages * 4096) == 0#64) = false := by
        refine beq_false_of_ne fun h => hMp0 ?_
        have := congrArg BitVec.toNat h
        simp [Nat.mod_eq_of_lt (by omega : pg.mapPages * 4096 < 2 ^ 64)] at this; omega
      simp only [hNe0, Bool.false_eq_true, ↓reduceIte]
      -- `B94`: `(pgFlags &&& ~0xfff) - 16 = pg.stride` -> `B100`
      alloc_slot_enter; repeat wp_erased_pure; wp_erased_term
      have hStr94 : (pgFlags &&& 0xfffffffffffff000#64) - 0x10#64 = BitVec.ofNat 64 pg.stride := by
        rw [hHiMask]
        have hPgStr : pg.stride = pg.mapPages * 4096 - 16 := by
          unfold Pure.GroupDesc.stride Pure.groupStride
          rw [hPgSc, hL0]; simp [hpSc48, hMpPos]
        rw [hPgStr]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (by simp [Nat.mod_eq_of_lt (by omega : pg.mapPages * 4096 < 2 ^ 64)]; omega)]
        simp [Nat.mod_eq_of_lt (by omega : pg.mapPages * 4096 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : pg.mapPages * 4096 - 16 < 2 ^ 64)]
      rw [hStr94]
      refine X86.Entails.trans (by sep_perm : _ ⊢ (AllocSlotROData pl ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
      refine X86.Entails.trans ?_
        (as_b100_wp (oldFlags := oldFlags) hInv3 hVa3 hpPos hpIdxLt hpIdx32 hpIdxTr hsc hReqLt hReqFit hScLtPg
          hPgSc48 hpMaskNe hpIdxEq hRing0 hCm hMetaVa hCnt2 hCnt32 hParReqLt hParFit0
          (by
            have hS := group_stride_eq_of_sc_le_23 hInv3 (List.getElem_mem hpPos) (by rw [hPgSc]; exact hpScLe23)
            rw [hPgSc] at hS; dsimp only [parentReq]
            have h16 : 16 ≤ Pure.sizeClassStride pSc := (Pure.sizeClassStride_bounds (by omega)).1
            omega)
          hcSmall hcFit hTbl3 hLow3 hMono3 hModePost (hA (BitVec.ofNat 32 parentReq)))
      sep_perm
  · have hNe0 : (BitVec.ofNat 8 pg.lastIdx != 0#8) = true := by
      rw [bne_iff_ne]; intro h; apply hL0
      have := congrArg BitVec.toNat h
      simp [Nat.mod_eq_of_lt (by omega : pg.lastIdx < 256)] at this; exact this
    simp only [hNe0, ↓reduceIte]
    have hStrEq : pg.stride = Pure.sizeClassStride pSc := by
      unfold Pure.GroupDesc.stride Pure.groupStride
      rw [hPgSc]; simp [hpSc48, hL0]
    refine X86.Entails.trans ?_ (hB99 hStrEq); sep_perm


/-- `B89 -> (B95 | B90) -> B91 -> B92`: compute `pSc = sizeToClass (cnt * stride + 12)`,
    spill `cnt` and `pSc`, invoke recursive `alloc_slot(pSc, preq)` via `hRecCall` (`call 11 10`),
    verify `ret0 ≥ 0`, and enter `B92`. -/
public theorem as_b89_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail phys1 slots1 cnt : Nat}
    {st0 st1 : Pure.MallocngState} {m oldFlags : BitVec 64}
    (hEnv : AllocSlotSymEnv pl envCtx)
    (hRecCall : ∀ (mode' : AllocSlotMode) (pSc preq physR slotsR : Nat) (stR : Pure.MallocngState),
      AllocSlotMode.sameFamily mode mode' →
      pSc < 48 → preq < Pure.MMAP_THRESHOLD → preq + 4 ≤ Pure.sizeClassStride pSc →
      Pure.allocSlotMaxDepth pSc < Pure.allocSlotMaxDepth sc →
      AllocSlotModePre vg mode' pSc preq physR slotsR stR →
      x86V4Arch.hasCall envCtx 11 ccSysv6Ret2
        { cc := ccSysv6Ret2
          pre := fun args =>
            |==> (match args with
              | .int .w64 aSc :: .int .w64 aReq :: _ =>
                ⌜aSc.truncate 32 = BitVec.ofNat 32 pSc ∧ aReq = BitVec.ofNat 64 preq⌝ ∗
                UnlockedHeapInv x86VmResources vg pl physR slotsR stR ∗
                AllocatorExtraInv physR stR
              | _ => ⌜False⌝)
          post := fun _ rets => AllocSlotModeStrongPost vg pl mode' pSc preq physR slotsR stR rets })
    (hsc : sc < 48) (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hCnt2 : 2 ≤ cnt) (hCnt32 : cnt ≤ 32)
    (hCntEq : cnt = Pure.exactAllocSlotCnt sc (st0.usageByClass.getD sc 0#64).toNat)
    (hFit : cnt * Pure.sizeClassStride sc + 16 ≤ 2048)
    (_hInv1 : Pure.MallocngStateInv st1) (_hVa1 : X86VaBounds st1)
    (hRing1 : st1.activeRings[sc]? = some [])
    (hCm1 : CarvedMetaOk st1 m)
    (hMetaVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hNestedFn : NestedModeStepFn vg mode sc req physAvail slotsAvail phys1 slots1 st0 st1 m)
    (hTbl1 : st1.allocTable = st0.allocTable)
    (hLow1 : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?)
    (hMono1 : Pure.AllocSlotMetaMono st0 st1) :
    (AllocSlotROData pl ∗
     X86.ptsToU64 (ab 0) .full (BitVec.ofNat 64 req) ∗
     X86.ptsToUninit (ab 0 + 8#64) 8 ∗
     X86.ptsToUninit (ab 0 + 16#64) 8 ∗
     UnlockedHeapInv x86VmResources vg pl phys1 slots1 st1 ∗
     AllocatorExtraInv phys1 st1 ∗
     X86.ptsToU64 m .full 0#64 ∗
     X86.ptsToU64 (m + 8#64) .full 0#64 ∗
     X86.ptsToUninit (m + 16#64) 16 ∗
     X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 89
        [.int .w64 (BitVec.ofNat 64 cnt),
         .int .w64 (BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc)),
         .int .w64 (BitVec.ofNat 64 cnt), .int .w64 m,
         .int .w64 (pl.atomAddr malloc_size_classesAtomId),
         .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  let prod := cnt * Pure.sizeClassStride sc
  let preq := prod + 12
  let pSc := Pure.sizeToClass preq
  have hBounds := nested_preq_bounds hsc hCnt2 hCnt32 hFit
  dsimp only at hBounds
  obtain ⟨hMod16, hProdLe, hPreqLt, hScLtP, hpSc23, hDepLt, hPreqFit, _, _, _, hcFit⟩ := hBounds
  have hpSc23' : pSc ≤ 23 := hpSc23
  obtain ⟨hUleEq, hQEq⟩ := nested_b89_ule_eq hMod16 hProdLe
  obtain ⟨mode', hFamRec, hPreRec, hPostRec⟩ := hNestedFn cnt hCnt2 hCntEq hFit
  have hPreq64 : BitVec.ofNat 64 prod + 0xc#64 = BitVec.ofNat 64 preq := by
    rw [BitVec.ofNat_add]
  have hProdSh4 : BitVec.ofNat 64 prod >>> 4 = BitVec.ofNat 64 (prod / 16) := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : prod < 2 ^ 64), Nat.mod_eq_of_lt (by omega : prod / 16 < 2 ^ 64),
      Nat.shiftRight_eq_div_pow]
  -- Shared `B91` handler for any `vJunk : Val`
  have hB91 : ∀ vJunk : Val,
      (AllocSlotROData pl ∗
       X86.ptsToU64 (ab 0) .full (BitVec.ofNat 64 req) ∗
       X86.ptsToUninit (ab 0 + 8#64) 8 ∗
       X86.ptsToUninit (ab 0 + 16#64) 8 ∗
       UnlockedHeapInv x86VmResources vg pl phys1 slots1 st1 ∗
       AllocatorExtraInv phys1 st1 ∗
       X86.ptsToU64 m .full 0#64 ∗
       X86.ptsToU64 (m + 8#64) .full 0#64 ∗
       X86.ptsToUninit (m + 16#64) 16 ∗
       X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
          (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
          (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
          onExit 91
          [.int .w64 (BitVec.ofNat 64 cnt), .int .w64 (BitVec.ofNat 64 pSc),
           .int .w64 (BitVec.ofNat 64 cnt), .int .w64 m,
           .int .w64 (BitVec.ofNat 64 preq),
           .int .w64 (pl.atomAddr malloc_size_classesAtomId), vJunk,
           .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
           .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
           .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
    intro vJunk
    have hpScTr : BitVec.truncate 32 (BitVec.ofNat 64 pSc) = BitVec.ofNat 32 pSc := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : pSc < 2 ^ 32)]
    have hpScZ64 : BitVec.zeroExtend 64 (BitVec.ofNat 32 pSc) = BitVec.ofNat 64 pSc := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : pSc < 2 ^ 32), Nat.mod_eq_of_lt (by omega : pSc < 2 ^ 64)]
    -- Split `X86.ptsToU64 (ab 0) .full req` into `lo32` (`ab 0`) + `hi32` (`ab 0 + 4`)
    have hAb0Split : X86.ptsToU64 (ab 0) .full (BitVec.ofNat 64 req) =
        (X86.ptsTo (ab 0) .full ((AsmCore.leBytes64 (BitVec.ofNat 64 req)).take 4) ∗
         X86.ptsTo (ab 0 + 4#64) .full ((AsmCore.leBytes64 (BitVec.ofNat 64 req)).drop 4)) := by
      unfold X86.ptsToU64
      have hApp : AsmCore.leBytes64 (BitVec.ofNat 64 req) =
          (AsmCore.leBytes64 (BitVec.ofNat 64 req)).take 4 ++
          (AsmCore.leBytes64 (BitVec.ofNat 64 req)).drop 4 := (List.take_append_drop 4 _).symm
      conv => lhs; rw [hApp]
      rw [X86.ptsTo_append (by simp [AsmCore.leBytes64])]
      simp [AsmCore.leBytes64]
    have hRecSpec := hRecCall mode' pSc preq phys1 slots1 st1 hFamRec (by omega) hPreqLt hPreqFit hDepLt hPreRec
    alloc_slot_enter; repeat wp_erased_pure
    -- 1. `ST.w64 [ab 0 + 8] := cnt`
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsToUninit (ab 0 + 8#64) 8 ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w64)
      (a := ab 0 + 8#64)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
    simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, 
      ProofLib.V4.Tactics.val_encodeLE_w64]
    repeat wp_erased_pure
    -- 2. `ST.w32 [ab 0] := pSc`
    refine X86.Entails.trans (by rw [hAb0Split]; sep_perm :
      _ ⊢ (X86.ptsTo (ab 0) .full ((AsmCore.leBytes64 (BitVec.ofNat 64 req)).take 4) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w32)
      (a := ab 0)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64])
      (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
    simp only [envGet, List.getD, List.getElem?_cons_zero, 
      Option.getD_some, 
      ProofLib.V4.Tactics.val_encodeLE_w32, hpScTr]
    repeat wp_erased_pure
    -- 3. `call 11 10`: recursive `alloc_slot(pSc, preq)`
    refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit hRecSpec
      (F := AllocSlotROData pl ∗
            X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (BitVec.ofNat 32 pSc)) ∗
            X86.ptsTo (ab 0 + 4#64) .full ((AsmCore.leBytes64 (BitVec.ofNat 64 req)).drop 4) ∗
            X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 cnt)) ∗
            X86.ptsToUninit (ab 0 + 16#64) 8 ∗
            X86.ptsToU64 m .full 0#64 ∗
            X86.ptsToU64 (m + 8#64) .full 0#64 ∗
            X86.ptsToUninit (m + 16#64) 16 ∗
            X86.ptsToU64 (m + 32#64) .full oldFlags) ?_ ?_
    · change (X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (BitVec.ofNat 32 pSc)) ∗ _) ⊢ _
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((UnlockedHeapInv x86VmResources vg pl phys1 slots1 st1 ∗ AllocatorExtraInv phys1 st1) ∗
             (AllocSlotROData pl ∗
              X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (BitVec.ofNat 32 pSc)) ∗
              X86.ptsTo (ab 0 + 4#64) .full ((AsmCore.leBytes64 (BitVec.ofNat 64 req)).drop 4) ∗
              X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 cnt)) ∗
              X86.ptsToUninit (ab 0 + 16#64) 8 ∗
              X86.ptsToU64 m .full 0#64 ∗
              X86.ptsToU64 (m + 8#64) .full 0#64 ∗
              X86.ptsToUninit (m + 16#64) 16 ∗
              X86.ptsToU64 (m + 32#64) .full oldFlags))) ?_
      change ((UnlockedHeapInv x86VmResources vg pl phys1 slots1 st1 ∗ AllocatorExtraInv phys1 st1) ∗ _) ⊢
        (X86.sepConj _ _)
      refine X86.sepConj_mono_left _ ?_
      refine X86.Entails.trans ?_ (X86.bupd_intro _)
      dsimp only [envGetList, envGet, List.map, List.getD, Option.getD_some]
      exact X86.pure_sepConj_intro_left ⟨by rw [hpScZ64, hpScTr], rfl⟩ X86.Entails.rfl
    · intro retsR
      rcases retsR with _ | ⟨r0, _ | ⟨r1, _ | _⟩⟩
      · dsimp only [AllocSlotModeStrongPost]; change (X86.sepConj ⌜False⌝ _) ⊢ _; exact X86.pure_sepConj_elim_left False.elim
      · cases r0 with
        | int w0 _ => cases w0 <;> (dsimp only [AllocSlotModeStrongPost]; change (X86.sepConj ⌜False⌝ _) ⊢ _; exact X86.pure_sepConj_elim_left False.elim)
        | _ => dsimp only [AllocSlotModeStrongPost]; change (X86.sepConj ⌜False⌝ _) ⊢ _; exact X86.pure_sepConj_elim_left False.elim
      · cases r0 with
        | int w0 pIdx64 =>
          cases w0 with
          | w64 =>
            dsimp only [AllocSlotModeStrongPost]
            change ((∃ₛ _st', _) ∗ _) ⊢ _
            rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun st3 => ?_
            rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun pPos => ?_
            rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun physRem => ?_
            rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun slotsRem => ?_
            rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun hpPos => ?_
            rw [X86.sepConj_assoc]
            refine X86.pure_sepConj_elim_left
              fun ⟨hpIdxTr, hOk3, hHead3, hTbl31, hLow31, hMono31, hBudRec⟩ => ?_
            -- Extract `CarvedMetaOk st3 m` before unpacking `PostPopUnlockedHeap`
            refine X86.Entails.trans (by sep_perm :
              _ ⊢ ((X86.ptsToU64 m .full 0#64 ∗
                    PostPopUnlockedHeap vg pl physRem slotsRem st3 pPos hpPos) ∗ _)) ?_
            refine X86.Entails.trans (X86.sepConj_mono_left _
              (carvedMetaOk_of_postPop hCm1 hMono31)) ?_
            rw [X86.sepConj_assoc]
            refine X86.pure_sepConj_elim_left fun hCm3 => ?_
            unfold PostPopUnlockedHeap; dsimp only
            refine X86.Entails.trans (by sep_perm :
              _ ⊢ (⌜X86VaBounds st3⌝ ∗ _)) ?_
            refine X86.pure_sepConj_elim_left fun hVa3 => ?_
            -- Reload `pSc` from `ab 0` and `cnt` from `ab 0 + 8`
            repeat wp_erased_pure
            refine X86.Entails.trans (by sep_perm :
              _ ⊢ (X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (BitVec.ofNat 32 pSc)) ∗ _)) ?_
            refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
              (a := ab 0) (dq := .full) (bs := AsmCore.leBytes32 (BitVec.ofNat 32 pSc))
              (by simp [envGet, List.getD, Option.getD_some, Val.as64])
              (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
            simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
            repeat wp_erased_pure
            refine X86.Entails.trans (by sep_perm :
              _ ⊢ (X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 cnt)) ∗ _)) ?_
            refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
              (a := ab 0 + 8#64) (dq := .full) (bs := AsmCore.leBytes64 (BitVec.ofNat 64 cnt))
              (by simp [envGet, List.getD, Option.getD_some, Val.as64])
              (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
            simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
            repeat wp_erased_pure; wp_erased_term
            -- Generalize `Pure.ctz32Pure pg.availMask` into free `pIdx : Nat`!
            have ⟨hInv3, _, hPgSc, hpMaskNe, _⟩ := Pure.AllocSlotPostOk.inv_of_le24 (by omega) hOk3
            have hPgWf : Pure.GroupWf st3 (st3.groups[pPos]'hpPos) :=
              hInv3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem hpPos)
            rcases hPgWf with ⟨_, _, _, _, _, hpLast32, hpActLe, _, _, _, _, _, _, _, _, _, hPgSlotsLen,
              hpDisj, hpAvBnd, _, _, _, _, _⟩
            generalize hpIdxEq : Pure.ctz32Pure (st3.groups[pPos]'hpPos).availMask = pIdx at hpIdxTr
            have hpIdxLe : pIdx ≤ (st3.groups[pPos]'hpPos).lastIdx := by
              rw [← hpIdxEq]
              exact (Pure.popLowestBit32_props hpMaskNe hpActLe hpLast32 hpAvBnd hpDisj).2.1
            have hpIdx32 : pIdx < 32 := by omega
            have hpIdxLt : pIdx < (st3.groups[pPos]'hpPos).slots.length := by rw [hPgSlotsLen]; omega
            have hSltFalse : ((pIdx64.truncate 32 &&& pIdx64.truncate 32).slt 0#32) = false := by
              rw [BitVec.and_self, hpIdxTr]
              have hfin : ∀ i : Fin 32, (BitVec.ofNat 32 i.val).slt 0#32 = false := by decide
              exact hfin ⟨pIdx, hpIdx32⟩
            rw [hSltFalse, hpScZ64]
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hPgStrideGe : Pure.sizeClassStride pSc ≤ (st3.groups[pPos]'hpPos).stride :=
              group_stride_ge_of_mask_ne hInv3 (List.getElem_mem hpPos) (by omega) hPgSc (Or.inl hpMaskNe)
            have hRing3 : st3.activeRings[sc]? = some [] := (hLow31 sc hScLtP).trans hRing1
            have hScLtP' : sc < pSc := hScLtP
            have hLow3 : ∀ k, k < sc → st3.activeRings[k]? = st0.activeRings[k]? := fun k hk =>
              (hLow31 k (by omega)).trans (hLow1 k hk)
            have hA92 : ∀ v : BitVec 32,
                (X86.ptsTo (ab 0) .full (AsmCore.leBytes32 v) ∗
                 (X86.ptsTo (ab 0 + 4#64) .full ((AsmCore.leBytes64 (BitVec.ofNat 64 req)).drop 4) ∗
                  X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 cnt)) ∗
                  X86.ptsToUninit (ab 0 + 16#64) 8)) ⊢
                |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab := fun v => by
              have hDrop : X86.ptsTo (ab 0 + 4#64) .full ((AsmCore.leBytes64 (BitVec.ofNat 64 req)).drop 4) ⊢
                  |==> X86.ptsToUninit (ab 0 + 4#64) 4 := by
                simpa [AsmCore.leBytes64] using X86.ptsTo_to_uninit (ab 0 + 4#64)
                  ((AsmCore.leBytes64 (BitVec.ofNat 64 req)).drop 4)
              refine X86.Entails.trans (by sep_perm :
                _ ⊢ (X86.ptsTo (ab 0 + 4#64) .full ((AsmCore.leBytes64 (BitVec.ofNat 64 req)).drop 4) ∗
                     (X86.ptsTo (ab 0) .full (AsmCore.leBytes32 v) ∗
                      X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 cnt)) ∗
                      X86.ptsToUninit (ab 0 + 16#64) 8))) ?_
              refine X86.Entails.trans (X86.sepConj_mono_left _ hDrop) ?_
              refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
              refine X86.Entails.trans (X86.bupd_mono ?_) (X86.bupd_idemp _)
              refine X86.Entails.trans (by sep_perm :
                _ ⊢ (X86.ptsTo (ab 0) .full (AsmCore.leBytes32 v) ∗
                     X86.ptsToUninit (ab 0 + 4#64) 4 ∗
                     X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 cnt)) ∗
                     X86.ptsToUninit (ab 0 + 16#64) 8)) ?_
              exact alloca_reclaim_u32_u64 ab v (BitVec.ofNat 64 cnt)
            rw [hEnv.sym2]
            have hPostNested := hPostRec st3 pPos physRem slotsRem hpPos hInv3 hOk3 hRing3 hBudRec
            dsimp only at hPostNested
            rw [hpIdxEq] at hPostNested
            refine X86.Entails.trans ?_
              (as_b92_wp (oldFlags := oldFlags) (ab0Old := BitVec.ofNat 32 pSc) hEnv hInv3 hVa3 hpPos hpIdxLt hpIdx32 hpIdxTr hsc hpSc23 hScLtP hPgSc
                hHead3 hReqLt hReqFit hpMaskNe hpIdxEq.symm hRing3 hCm3 hMetaVa hCnt2 hCnt32
                hPgStrideGe (by omega) hcFit (hTbl31.trans hTbl1) hLow3
                (Pure.AllocSlotMetaMono.trans hMono1 hMono31) hPostNested hA92)
            sep_perm
          | _ => dsimp only [AllocSlotModeStrongPost]; change (X86.sepConj ⌜False⌝ _) ⊢ _; exact X86.pure_sepConj_elim_left False.elim
        | _ => dsimp only [AllocSlotModeStrongPost]; change (X86.sepConj ⌜False⌝ _) ⊢ _; exact X86.pure_sepConj_elim_left False.elim
      · cases r0 with
        | int w0 _ => cases w0 <;> (dsimp only [AllocSlotModeStrongPost]; change (X86.sepConj ⌜False⌝ _) ⊢ _; exact X86.pure_sepConj_elim_left False.elim)
        | _ => dsimp only [AllocSlotModeStrongPost]; change (X86.sepConj ⌜False⌝ _) ⊢ _; exact X86.pure_sepConj_elim_left False.elim
  -- `B89`: compare `prod.ule 0x90#64`
  alloc_slot_enter; repeat wp_erased_pure; wp_erased_term
  rw [hUleEq, hPreq64, hProdSh4]
  by_cases hLe144 : cnt * Pure.sizeClassStride sc ≤ 144
  · simp only [hLe144, decide_true, ↓reduceIte]
    -- `B95`: direct `pSc = prod / 16` -> `B91`
    have hpScDirect : pSc = prod / 16 := nested_b95_sizeToClass_eq hMod16 hLe144
    have hZextQ : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (prod / 16))) =
        BitVec.ofNat 64 pSc := by
      rw [hpScDirect]; dsimp only [prod]; apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : cnt * Pure.sizeClassStride sc / 16 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : cnt * Pure.sizeClassStride sc / 16 < 2 ^ 32)]
    alloc_slot_enter; repeat wp_erased_pure
    refine ProofLib.V4.Tactics.wpOps_undef_erased (A := x86V4Arch) fun v _ => ?_
    wp_erased_term
    rw [hZextQ]
    exact hB91 v
  · simp only [hLe144, decide_false, Bool.false_eq_true, ↓reduceIte]
    -- `B90`: 8-bit smear + `debruijn32` + 2 `size_classes` refinements -> `B91`
    have hGt144 : 144 < prod := by omega
    have hSm := nested_b90_smear_eq hMod16 hGt144 hProdLe
    dsimp only at hSm
    obtain ⟨hDbLt, hIdx1Lt, hIdx2Lt, _, hRes64⟩ := hSm
    let q := prod / 16
    let d32 : BitVec 32 := BitVec.ofNat 32 (q + 1)
    let a0 : BitVec 32 := (d32 >>> 2) ||| (d32 >>> 1)
    let a1 : BitVec 32 := (a0 >>> 2) ||| a0
    let a2 : BitVec 32 := (a1 >>> 4) ||| a1
    let p2 : BitVec 32 := (~~~a2) &&& (BitVec.zeroExtend 64 a2 + 1#64).truncate 32
    let dbIdx := ((p2 * 0x076be629#32) >>> 27).toNat
    let k := (Pure.debruijn32Bytes.getD dbIdx 0#8).signExtend 32
    let base32 := (k - 1#32) <<< 2
    let idx1 := (base32 + 1#32).signExtend 64
    let u1 := Pure.sizeClassUnits idx1.toNat
    let step1 := if BitVec.ofNat 32 (q + 1) > BitVec.ofNat 32 u1 then base32 + 2#32 else base32
    let idx2 := step1.signExtend 64
    let u2 := Pure.sizeClassUnits idx2.toNat
    have hqLt : q + 1 < 65536 := by dsimp only [q, prod]; omega
    have hDbLt' : dbIdx < 32 := hDbLt
    have hIdx1Lt' : idx1.toNat < 48 := hIdx1Lt
    have hIdx2Lt' : idx2.toNat < 48 := hIdx2Lt
    have hQ1 : BitVec.ofNat 64 (prod / 16) + 1#64 = BitVec.ofNat 64 (q + 1) := by
      dsimp only [q]; rw [BitVec.ofNat_add]
    have hD32Eq : BitVec.truncate 32 (BitVec.ofNat 64 (q + 1)) = d32 := by
      apply BitVec.eq_of_toNat_eq
      simp [d32, Nat.mod_eq_of_lt (by omega : q + 1 < 2 ^ 32)]
    have hDbOff : BitVec.zeroExtend 64 ((p2 * 0x076be629#32) >>> 27) =
        BitVec.ofNat 64 dbIdx := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : dbIdx < 2 ^ 64)]
    have hBase32Eq : BitVec.truncate 32 ((BitVec.zeroExtend 64 k <<< 2) + 0xfffffffffffffffc#64) =
        base32 := by
      have hfin : ∀ b : BitVec 8,
          BitVec.truncate 32 ((BitVec.zeroExtend 64 (b.signExtend 32) <<< 2) + 0xfffffffffffffffc#64) =
            (b.signExtend 32 - 1#32) <<< 2 := by decide +kernel
      exact hfin (Pure.debruijn32Bytes.getD dbIdx 0#8)
    have hIdx1Addr : (idx1 <<< 1) = BitVec.ofNat 64 (2 * idx1.toNat) := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : 2 * idx1.toNat < 2 ^ 64)]; omega
    have hIdx2Addr : (idx2 <<< 1) = BitVec.ofNat 64 (2 * idx2.toNat) := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : 2 * idx2.toNat < 2 ^ 64)]; omega
    have hAdd1 : BitVec.truncate 32 (BitVec.zeroExtend 64 base32 + 1#64) = base32 + 1#32 := by
      simp only [BitVec.truncate_eq_setWidth,
        BitVec.setWidth_add _ _ (by decide : 32 ≤ 64),
        BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]; rfl
    have hAdd2 : BitVec.truncate 32 (BitVec.zeroExtend 64 base32 + 2#64) = base32 + 2#32 := by
      simp only [BitVec.truncate_eq_setWidth,
        BitVec.setWidth_add _ _ (by decide : 32 ≤ 64),
        BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]; rfl
    have hUgt1 : (BitVec.zeroExtend 64 (BitVec.ofNat 16 u1)).ult (BitVec.ofNat 64 (q + 1)) =
        decide (BitVec.ofNat 32 (q + 1) > BitVec.ofNat 32 u1) := by
      have hu1Lt : u1 < 65536 := by
        have hfin : ∀ s : Fin 48, Pure.sizeClassUnits s.val < 65536 := by decide
        exact hfin ⟨idx1.toNat, hIdx1Lt'⟩
      rw [BitVec.ult_eq_decide, BitVec.zeroExtend_eq_setWidth]
      simp only [GT.gt, BitVec.lt_def, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : u1 < 2 ^ 16), Nat.mod_eq_of_lt (by omega : u1 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : u1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : q + 1 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : q + 1 < 2 ^ 64)]
    have hUlt2 : (BitVec.zeroExtend 64 (BitVec.ofNat 16 u2)).ult (BitVec.ofNat 64 (q + 1)) =
        decide (BitVec.ofNat 32 (q + 1) > BitVec.ofNat 32 u2) := by
      have hu2Lt : u2 < 65536 := by
        have hfin : ∀ s : Fin 48, Pure.sizeClassUnits s.val < 65536 := by decide
        exact hfin ⟨idx2.toNat, hIdx2Lt'⟩
      rw [BitVec.ult_eq_decide, BitVec.zeroExtend_eq_setWidth]
      simp only [GT.gt, BitVec.lt_def, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : u2 < 2 ^ 16), Nat.mod_eq_of_lt (by omega : u2 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : u2 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : q + 1 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : q + 1 < 2 ^ 64)]
    alloc_slot_enter; repeat wp_erased_pure
    -- 1. `LD.w8 [debruijn32 + dbIdx]`
    refine X86.Entails.trans (X86.sepConj_mono_left _ (rodata_dup_db pl hDbLt)) ?_
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (pl.atomAddr debruijn32_3108AtomId + BitVec.ofNat 64 dbIdx) .discarded
             [Pure.debruijn32Bytes.getD dbIdx 0#8] ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
      (a := pl.atomAddr debruijn32_3108AtomId + BitVec.ofNat 64 dbIdx) (dq := .discarded)
      (bs := [Pure.debruijn32Bytes.getD dbIdx 0#8])
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.as64]
          rw [hEnv.sym5, hQ1, hD32Eq]
          have ha0 : (d32 >>> 2) ||| (d32 >>> 1) = a0 := rfl
          have ha1 : a0 ||| (a0 >>> 2) = a1 := BitVec.or_comm _ _
          have ha2 : a1 ||| (a1 >>> 4) = a2 := BitVec.or_comm _ _
          have hp2 : (~~~a2) &&& (BitVec.zeroExtend 64 a2 + 1#64).truncate 32 = p2 := rfl
          rw [ha0, ha1, ha2, hp2, hDbOff])
      (by simp [MemW.bytes]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
    refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
    repeat wp_erased_pure
    -- 2. `LD.w16 [size_classes + 2 * idx1]`
    refine X86.Entails.trans (by sep_perm : _ ⊢ (AllocSlotROData pl ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ (rodata_dup_sc pl hIdx1Lt)) ?_
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * idx1.toNat)) .discarded
             (AsmCore.leBytes16 (BitVec.ofNat 16 u1)) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
      (a := pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * idx1.toNat)) (dq := .discarded)
      (bs := AsmCore.leBytes16 (BitVec.ofNat 16 u1))
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.as64]
          rw [← List.getD_eq_getElem?_getD, hBase32Eq, hAdd1, hIdx1Addr])
      (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w16]
    refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
    repeat wp_erased_pure
    -- 3. `LD.w16 [size_classes + 2 * idx2]`
    refine X86.Entails.trans (by sep_perm : _ ⊢ (AllocSlotROData pl ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ (rodata_dup_sc pl hIdx2Lt)) ?_
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * idx2.toNat)) .discarded
             (AsmCore.leBytes16 (BitVec.ofNat 16 u2)) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
      (a := pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * idx2.toNat)) (dq := .discarded)
      (bs := AsmCore.leBytes16 (BitVec.ofNat 16 u2))
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.as64]
          rw [← List.getD_eq_getElem?_getD, hQ1, hBase32Eq, hAdd2, hUgt1]
          have hStepEq : (if decide (BitVec.ofNat 32 (q + 1) > BitVec.ofNat 32 u1) = true
              then base32 + 2#32 else base32) = step1 := by simp [step1]
          rw [hStepEq, hIdx2Addr])
      (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w16]
    refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
    repeat wp_erased_pure; wp_erased_term
    have hFinal64 :
        BitVec.zeroExtend 64
          ((if (BitVec.zeroExtend 64 (BitVec.ofNat 16 u1)).ult (BitVec.ofNat 64 (q + 1))
            then BitVec.truncate 32 (BitVec.zeroExtend 64
              (BitVec.truncate 32 ((BitVec.zeroExtend 64 k <<< 2) + 0xfffffffffffffffc#64)) + 2#64)
            else BitVec.truncate 32 ((BitVec.zeroExtend 64 k <<< 2) + 0xfffffffffffffffc#64)) +
           0#32 +
           BitVec.ofNat W.w32.bits
             (if (BitVec.zeroExtend 64 (BitVec.ofNat 16 u2)).ult (BitVec.ofNat 64 (q + 1)) then 1 else 0)) =
        BitVec.ofNat 64 pSc := by
      rw [hBase32Eq, hAdd2, hUgt1, hUlt2]
      have hS1 : (if decide (BitVec.ofNat 32 (q + 1) > BitVec.ofNat 32 u1) = true
          then base32 + 2#32 else base32) = step1 := by simp [step1]
      rw [hS1, BitVec.add_zero]
      have hAdc : (step1 + BitVec.ofNat W.w32.bits
            (if decide (BitVec.ofNat 32 (q + 1) > BitVec.ofNat 32 u2) = true then 1 else 0)) =
          (if BitVec.ofNat 32 (q + 1) > BitVec.ofNat 32 u2 then step1 + 1#32 else step1) := by
        by_cases h : BitVec.ofNat 32 (q + 1) > BitVec.ofNat 32 u2 <;> simp [h]
      rw [hAdc]; exact hRes64
    rw [hQ1]
    dsimp only [evalAdc]
    rw [hFinal64]
    refine X86.Entails.trans ?_ (hB91 _)
    sep_perm



end VerifiedLibraries.MallocngX86.AllocSlot
