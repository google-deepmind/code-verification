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
import VerifiedLibraries.MallocngX86.Generated.X86.AllocSlotCert

/-!
# Active-Ring `try_avail` V5 WP Proofs for x86-64 `alloc_slot` (`AllocSlotTryAvailWp`)

Proves the active-ring path (`B1..B19`, `B25..B33` -> `as_b1_wp`) of `alloc_slot` in parallel
with the root-`mmap` and nested-group WP paths.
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

/-- `B35 -> B36`: `a_ctz_32` via `debruijn32` lookup for `first = mask &&& (0 - mask)` (`mask ≠ 0`). -/
public theorem as_b35_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail physRem slotsRem gPos : Nat}
    {st0 st' : Pure.MallocngState} {A : X86.SepProp}
    (hEnv : AllocSlotSymEnv pl envCtx)
    (hgPos : gPos < st'.groups.length)
    (hNe : (st'.groups[gPos]'hgPos).availMask ≠ 0#32)
    (hOk : Pure.AllocSlotPostOk sc req st' gPos)
    (hHead : activeRingHead st' sc = (st'.groups[gPos]'hgPos).metaAddr)
    (hTbl : st'.allocTable = st0.allocTable)
    (hLow : ∀ k, k < sc → st'.activeRings[k]? = st0.activeRings[k]?)
    (hMono : Pure.AllocSlotMetaMono st0 st')
    (hModePost : AllocSlotModePost mode sc req physAvail slotsAvail physRem slotsRem gPos st0 st')
    (hA : A ⊢ |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab) :
    let mask := (st'.groups[gPos]'hgPos).availMask
    let first := mask &&& (0#32 - mask)
    (AllocSlotROData pl ∗ A ∗ PostPopUnlockedHeap vg pl physRem slotsRem st' gPos hgPos) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 35 [.int .w64 (BitVec.zeroExtend 64 first)] := by
  intro mask first
  obtain ⟨hDbLt, hDbVal, _, _⟩ := debruijn32_ctz_lookup hNe
  have hFirstId : (0#32 - first) &&& first = first := by
    have hD := ctz32_double_lsb_and_sub hNe
    dsimp only at hD
    have hC : first = mask &&& (0#32 - mask) := rfl
    rw [hC, BitVec.and_comm mask (0#32 - mask)]
    exact hD.1
  let dbIdx := ((first * 0x076be629#32) >>> 27).toNat
  have hDbIdxEq :
      ((((0#32 - ((0#32 - mask) &&& mask)) &&& ((0#32 - mask) &&& mask)) * 0x076be629#32) >>> 27).toNat =
        dbIdx := by
    have hC : (0#32 - mask) &&& mask = first := BitVec.and_comm (0#32 - mask) mask
    rw [hC, hFirstId]
  rw [hDbIdxEq] at hDbLt hDbVal
  have hDbByte := rodata_dup_db pl hDbLt
  refine X86.Entails.trans (X86.sepConj_mono_left _ hDbByte) ?_
  alloc_slot_enter
  repeat wp_erased_pure
  have hAddr : (pl.atomAddr debruijn32_3108AtomId +
      BitVec.zeroExtend 64 ((((0#32 - BitVec.truncate 32 (BitVec.zeroExtend 64 first)) &&&
        BitVec.truncate 32 (BitVec.zeroExtend 64 first)) * 0x076be629#32) >>> 27)) =
      pl.atomAddr debruijn32_3108AtomId + BitVec.ofNat 64 dbIdx := by
    have hT : BitVec.truncate 32 (BitVec.zeroExtend 64 first) = first := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [hT, hFirstId]
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [dbIdx, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr debruijn32_3108AtomId + BitVec.ofNat 64 dbIdx) .discarded
           [Pure.debruijn32Bytes.getD dbIdx 0#8] ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
    (a := pl.atomAddr debruijn32_3108AtomId + BitVec.ofNat 64 dbIdx) (dq := .discarded)
    (bs := [Pure.debruijn32Bytes.getD dbIdx 0#8])
    (by
      dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.as64]
      rw [hEnv.sym5, hAddr])
    (by simp [MemW.bytes]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
  repeat wp_erased_pure
  wp_erased_term
  have hIdxTr : (BitVec.zeroExtend 64 (BitVec.signExtend 32 (Pure.debruijn32Bytes.getD dbIdx 0#8))).truncate 32 =
      BitVec.ofNat 32 (Pure.ctz32Pure mask) := by
    have hT : (BitVec.zeroExtend 64 (BitVec.signExtend 32 (Pure.debruijn32Bytes.getD dbIdx 0#8))).truncate 32 =
        BitVec.signExtend 32 (Pure.debruijn32Bytes.getD dbIdx 0#8) := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [hT]; exact hDbVal
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((A ∗ PostPopUnlockedHeap vg pl physRem slotsRem st' gPos hgPos) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  exact as_b36_wp hA
    (allocSlotModeStrongPost_pack hgPos hIdxTr hOk hHead hTbl hLow hMono hModePost)

/-- `B34 -> B35 -> B36`: pop lowest set bit from `g.availMask ≠ 0#32` and return its index. -/
public theorem as_b34_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail physRem slotsRem gPos : Nat}
    {st0 st' : Pure.MallocngState} {p3 p4 : Val} {A : X86.SepProp}
    (hEnv : AllocSlotSymEnv pl envCtx)
    (hgPos : gPos < st'.groups.length)
    (_hInv' : Pure.MallocngStateInv st') (hVa' : X86VaBounds st')
    (hNe : (st'.groups[gPos]'hgPos).availMask ≠ 0#32)
    (hOk : Pure.AllocSlotPostOk sc req st' gPos)
    (hHead : activeRingHead st' sc = (st'.groups[gPos]'hgPos).metaAddr)
    (hTbl : st'.allocTable = st0.allocTable)
    (hLow : ∀ k, k < sc → st'.activeRings[k]? = st0.activeRings[k]?)
    (hMono : Pure.AllocSlotMetaMono st0 st')
    (hModePost : AllocSlotModePost mode sc req physAvail slotsAvail physRem slotsRem gPos st0 st')
    (hA : A ⊢ |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab) :
    let g := st'.groups[gPos]'hgPos
    (AllocSlotROData pl ∗ A ∗
     UnlockedHeapInv x86VmResources vg pl physRem slotsRem st' ∗
     AllocatorExtraInv physRem st') ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 34
        [.int .w64 (BitVec.zeroExtend 64 g.availMask),
         .int .w64 g.metaAddr, .int .w64 (BitVec.ofNat 64 req),
         p3, p4, .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  intro g
  unfold UnlockedHeapInv
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (⌜Pure.MallocngStateInv st' ∧ X86VaBounds st'⌝ ∗ _)) ?_
  refine X86.pure_sepConj_elim_left fun _ => ?_
  have hMetaSplit := sepList_extract MetaSlot st'.groups gPos hgPos
  have hMOpen : MetaSlot g =
      (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
       (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr ∗
        X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full g.freedMask ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
          (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages))) := by
    unfold MetaSlot X86.ptsToU32
    have h24 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK = g.metaAddr + 24#64 := rfl
    rw [h24]; sep_perm
  rw [hMetaSplit, hMOpen]
  alloc_slot_enter
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w32)
    (a := g.metaAddr + 24#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, 
    ProofLib.V4.Tactics.val_encodeLE_w32]
  repeat wp_erased_pure
  wp_erased_term
  obtain ⟨_, _, hPopEq, hFirstNe0'⟩ := debruijn32_ctz_lookup hNe
  have hTrMask : BitVec.truncate 32 (BitVec.zeroExtend 64 g.availMask) = g.availMask := by
    apply BitVec.eq_of_toNat_eq; simp
  have hFirstEq : (0#32 - g.availMask) &&& g.availMask = g.availMask &&& (0#32 - g.availMask) :=
    BitVec.and_comm _ _
  have hFirstNe0 : (g.availMask &&& (0#32 - g.availMask) == 0#32) = false := by
    rw [beq_eq_false_iff_ne, ← hFirstEq]; exact hFirstNe0'
  have hSubPop : g.availMask - (g.availMask &&& (0#32 - g.availMask)) = Pure.popLowestBit32 g.availMask := by
    rw [← hFirstEq]; exact hPopEq
  simp only [hTrMask, hFirstEq, hSubPop, hFirstNe0, Bool.false_eq_true, ↓reduceIte]
  let gPop : Pure.GroupDesc := { g with availMask := Pure.popLowestBit32 g.availMask }
  have hMClose :
      (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 (Pure.popLowestBit32 g.availMask)) ∗
       (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr ∗
        X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full g.freedMask ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
          (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages))) = MetaSlot gPop := by
    unfold MetaSlot X86.ptsToU32; dsimp only [gPop]
    have h24 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK = g.metaAddr + 24#64 := rfl
    rw [h24]; sep_perm
  have hMetaSet : sepList MetaSlot (st'.groups.set gPos gPop) =
      (MetaSlot gPop ∗ sepList MetaSlot (st'.groups.take gPos ++ st'.groups.drop (gPos + 1))) := by
    have h := sepList_extract MetaSlot (st'.groups.set gPos gPop) gPos (by simp [hgPos])
    simpa [List.take_set_of_le (Nat.le_refl _), List.drop_set_of_lt (Nat.lt_succ_self _)] using h
  refine X86.Entails.trans ?_
    (as_b35_wp hEnv hgPos hNe hOk hHead hTbl hLow hMono hModePost hA)
  unfold PostPopUnlockedHeap
  refine X86.Entails.trans (by
    rw [hMetaSet, ← hMClose]; sep_perm :
    _ ⊢ (AllocSlotROData pl ∗ A ∗
         AllocCtx (pl.atomAddr malloc_contextAtomId) st' ∗
         sepList MetaSlot (st'.groups.set gPos gPop) ∗
         sepList (GroupAt x86VmResources vg) st'.groups ∗
         sepList (MetaAreaAt x86VmResources vg st'.secret) st'.metaAreas ∗
         FreeMetaRingSep st'.freeMetaRing ∗
         X86.brkOwn st'.brkStart st'.brkCur ∗
         SlabPool x86VmResources vg physRem slotsRem ∗
         AllocatorExtraInv physRem st')) ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)
  exact X86.pure_sepConj_intro_left hVa' X86.Entails.rfl


/-- `B31 -> (B34 | B32 -> (B34 | B33 -> B34))`: decay `ctx.bounces[sc - 7]` when `7 ≤ sc ≤ 38`,
    then enter `B34` to pop the lowest set bit from `g.availMask ≠ 0`. -/
private theorem as_b31_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail physRem slotsRem gPos : Nat}
    {st0 st' : Pure.MallocngState} {p3 p4 : Val} {A : X86.SepProp}
    (hEnv : AllocSlotSymEnv pl envCtx)
    (hsc : sc < 48)
    (hgPos : gPos < st'.groups.length)
    (hInv' : Pure.MallocngStateInv st') (hVa' : X86VaBounds st')
    (hgSc : (st'.groups[gPos]'hgPos).sc = sc)
    (hNe : (st'.groups[gPos]'hgPos).availMask ≠ 0#32)
    (hOk : Pure.AllocSlotPostOk sc req st' gPos)
    (hHead : activeRingHead st' sc = (st'.groups[gPos]'hgPos).metaAddr)
    (hTbl : st'.allocTable = st0.allocTable)
    (hLow : ∀ k, k < sc → st'.activeRings[k]? = st0.activeRings[k]?)
    (hMono : Pure.AllocSlotMetaMono st0 st')
    (hPeq : physRem = physAvail) (hSeq : slotsRem = slotsAvail)
    (hRel : AllocSlotPreActRel st0 st')
    (hA : A ⊢ |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab) :
    let g := st'.groups[gPos]'hgPos
    (AllocSlotROData pl ∗ A ∗
     UnlockedHeapInv x86VmResources vg pl physRem slotsRem st' ∗
     AllocatorExtraInv physRem st') ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 31
        [.int .w64 (BitVec.zeroExtend 64 g.availMask),
         .int .w64 g.metaAddr, .int .w64 (BitVec.ofNat 64 req),
         p3, p4, .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  intro g
  have hwf := hInv'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g (List.getElem_mem hgPos)
  have hLast : g.lastIdx < 32 := hwf.2.2.2.2.2.1
  let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
  have hMetaSplit := sepList_extract MetaSlot st'.groups gPos hgPos
  have hMOpen : MetaSlot g =
      (X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes16 (flags.truncate 16)) ∗
       (X86.ptsTo (g.metaAddr + 32#64 + 2#64) .full ((AsmCore.leBytes64 flags).drop 2) ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr ∗
        X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full g.availMask ∗
        X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full g.freedMask)) := by
    unfold MetaSlot
    have h32 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS = g.metaAddr + 32#64 := rfl
    rw [h32, ptsToU64_split_lo16 (g.metaAddr + 32#64) flags]; sep_perm
  have hUOpen : UnlockedHeapInv x86VmResources vg pl physRem slotsRem st' =
      (X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes16 (flags.truncate 16)) ∗
       (⌜Pure.MallocngStateInv st' ∧ X86VaBounds st'⌝ ∗
        AllocCtx (pl.atomAddr malloc_contextAtomId) st' ∗
        ((X86.ptsTo (g.metaAddr + 32#64 + 2#64) .full ((AsmCore.leBytes64 flags).drop 2) ∗
          X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
          X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗
          X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr ∗
          X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full g.availMask ∗
          X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full g.freedMask) ∗
         sepList MetaSlot (st'.groups.take gPos ++ st'.groups.drop (gPos + 1))) ∗
        sepList (GroupAt x86VmResources vg) st'.groups ∗
        sepList (MetaAreaAt x86VmResources vg st'.secret) st'.metaAreas ∗
        FreeMetaRingSep st'.freeMetaRing ∗
        X86.brkOwn st'.brkStart st'.brkCur ∗
        SlabPool x86VmResources vg physRem slotsRem)) := by
    unfold UnlockedHeapInv; rw [hMetaSplit, hMOpen]; sep_perm
  have hScRead := packMetaFlags_lo16_sc (freeable := g.freeable) (sc := g.sc) (mapPages := g.mapPages) hLast
    (by rw [hgSc]; exact hsc)
  rw [hgSc] at hScRead
  alloc_slot_enter
  repeat wp_erased_pure
  refine X86.Entails.trans (by rw [hUOpen]; sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes16 (flags.truncate 16)) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
    (a := g.metaAddr + 32#64) (dq := .full) (bs := AsmCore.leBytes16 (flags.truncate 16))
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w16]
  repeat wp_erased_pure
  wp_erased_term
  have hReadEq : (((bvInsertBits 0 16 (BitVec.zeroExtend 64 (flags.truncate 16))
      (BitVec.zeroExtend 64 (flags.truncate 16 >>> 6))).truncate 32) &&& 0x3f#32) =
      BitVec.ofNat 32 sc := by
    dsimp only [flags]; rw [hgSc]; exact hScRead
  simp only [BitVec.truncate, hReadEq]
  refine X86.Entails.trans (by
    change (X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes16 (flags.truncate 16)) ∗ _) ⊢ _
    rw [hUOpen]; sep_perm :
    _ ⊢ (AllocSlotROData pl ∗ A ∗
         UnlockedHeapInv x86VmResources vg pl physRem slotsRem st' ∗
         AllocatorExtraInv physRem st')) ?_
  by_cases hIn : 7 ≤ sc ∧ sc ≤ 38
  · have hUgtFalse : (0x1f#32 : BitVec 32).ult (BitVec.ofNat 32 sc - 7#32) = false := by
      have hfin : ∀ s : Fin 48, 7 ≤ s.val → s.val ≤ 38 →
          (0x1f#32 : BitVec 32).ult (BitVec.ofNat 32 s.val - 7#32) = false := by decide
      exact hfin ⟨sc, hsc⟩ hIn.1 hIn.2
    simp only [hUgtFalse, Bool.false_eq_true, ↓reduceIte]
    -- `B32`: read `ctx.bounces[sc - 7]`
    have hBLen : st'.bounces.length = 32 := hInv'.2.2.2.2.2.2.1
    have hIdxLt : sc - 7 < st'.bounces.length := by omega
    obtain ⟨Fb, hCtxOpen, hCtxClose⟩ :=
      allocCtx_focus_bounce_update (pl.atomAddr malloc_contextAtomId) st' hIdxLt (by omega)
    let bVal : BitVec 8 := st'.bounces[sc - 7]'hIdxLt
    have hSextSub : BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 sc - 7#32))) =
        BitVec.ofNat 64 (sc - 7) := by
      have hfin : ∀ s : Fin 48, 7 ≤ s.val → s.val ≤ 38 →
          BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 s.val - 7#32))) =
            BitVec.ofNat 64 (s.val - 7) := by decide
      exact hfin ⟨sc, hsc⟩ hIn.1 hIn.2
    have hBAddr : pl.atomAddr malloc_contextAtomId +
        BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 sc - 7#32))) + 0x370#64 =
        pl.atomAddr malloc_contextAtomId + 880#64 + BitVec.ofNat 64 (sc - 7) := by
      rw [hSextSub, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (sc - 7)) 0x370#64, ← BitVec.add_assoc]
    have hUOpenB : UnlockedHeapInv x86VmResources vg pl physRem slotsRem st' =
        (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 880#64 + BitVec.ofNat 64 (sc - 7)) .full [bVal] ∗
         (⌜Pure.MallocngStateInv st' ∧ X86VaBounds st'⌝ ∗ Fb ∗
          sepList MetaSlot st'.groups ∗
          sepList (GroupAt x86VmResources vg) st'.groups ∗
          sepList (MetaAreaAt x86VmResources vg st'.secret) st'.metaAreas ∗
          FreeMetaRingSep st'.freeMetaRing ∗
          X86.brkOwn st'.brkStart st'.brkCur ∗
          SlabPool x86VmResources vg physRem slotsRem)) := by
      unfold UnlockedHeapInv; rw [hCtxOpen]; sep_perm
    alloc_slot_enter
    repeat wp_erased_pure
    refine X86.Entails.trans (by rw [hUOpenB]; sep_perm :
      _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 880#64 + BitVec.ofNat 64 (sc - 7)) .full [bVal] ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
      (a := pl.atomAddr malloc_contextAtomId + 880#64 + BitVec.ofNat 64 (sc - 7)) (dq := .full) (bs := [bVal])
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.as64]; exact hBAddr)
      (by simp [MemW.bytes]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
    repeat wp_erased_pure
    wp_erased_term
    by_cases hb0 : bVal = 0#8
    · rw [hb0] at hUOpenB ⊢
      simp only [beq_self_eq_true, ↓reduceIte]
      refine X86.Entails.trans (by
        change (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 880#64 + BitVec.ofNat 64 (sc - 7)) .full [0#8] ∗ _) ⊢ _
        rw [hUOpenB]; sep_perm :
        _ ⊢ (AllocSlotROData pl ∗ A ∗
             UnlockedHeapInv x86VmResources vg pl physRem slotsRem st' ∗
             AllocatorExtraInv physRem st')) ?_
      exact as_b34_wp hEnv hgPos hInv' hVa' hNe hOk hHead hTbl hLow hMono
        (by rw [hPeq, hSeq]; exact AllocSlotModePost_of_preActRel mode sc req hRel) hA
    · have hbNe : (bVal == 0#8) = false := beq_false_of_ne hb0
      simp only [hbNe, Bool.false_eq_true, ↓reduceIte]
      -- `B33`: decrement `ctx.bounces[sc - 7]` by 1
      alloc_slot_enter
      repeat wp_erased_pure
      refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w8)
        (a := pl.atomAddr malloc_contextAtomId + 880#64 + BitVec.ofNat 64 (sc - 7))
        (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
              Option.getD_some, Val.as64]; exact hBAddr)
        (by simp [MemW.bytes]) ?_
      simp only [envGet, List.getD, List.getElem?_cons_zero, 
        Option.getD_some, 
        ProofLib.V4.Tactics.val_encodeLE_w8]
      repeat wp_erased_pure
      wp_erased_term
      let b' : BitVec 8 := ((bVal.zeroExtend 64).truncate 32 - 1#32).truncate 8
      let st'' : Pure.MallocngState := { st' with bounces := st'.bounces.set (sc - 7) b' }
      obtain ⟨hInv'', hVa'', _⟩ := updateBounce_preserves hInv' hVa' (k := sc - 7) b'
      have hOk'' : Pure.AllocSlotPostOk sc req st'' gPos := by
        have hFit : req + 4 ≤ (st'.groups[gPos]'hgPos).stride := by
          rcases hOk with ⟨_, _, _, _, hF⟩ | ⟨st1, ma, ga, mp, hdr3, hW, hStEq, hPosEq⟩
          · exact hF
          · subst hStEq hPosEq
            have hGet : (Pure.insertRootMmapGroupState st1 sc
                (Pure.mkRootMmapGroup st1 ma ga sc 0 0 mp hdr3)).groups[st1.groups.length]'hgPos =
                Pure.mkRootMmapGroup st1 ma ga sc 0 0 mp hdr3 := by
              simp [Pure.insertRootMmapGroupState]
            rw [hGet]
            exact hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        exact Pure.AllocSlotPostOk.of_inv hInv'' hgPos hgSc hNe hFit
      have hExtraEq : AllocatorExtraInv physRem st'' = AllocatorExtraInv physRem st' := rfl
      refine X86.Entails.trans ?_
        (as_b34_wp (physRem := physRem) (slotsRem := slotsRem) (st' := st'') hEnv hgPos hInv'' hVa'' hNe hOk''
          hHead hTbl hLow hMono
          (by rw [hPeq, hSeq]; exact AllocSlotModePost_of_preActRel mode sc req
                (AllocSlotPreActRel_set_bounces hRel (st'.bounces.set (sc - 7) b'))) hA)
      unfold UnlockedHeapInv
      change (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 880#64 + BitVec.ofNat 64 (sc - 7)) .full [b'] ∗ _) ⊢ _
      rw [hExtraEq]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (⌜Pure.MallocngStateInv st' ∧ X86VaBounds st'⌝ ∗ _)) ?_
      refine X86.pure_sepConj_elim_left fun _ => ?_
      refine X86.Entails.trans (by
        change _ ⊢ (AllocSlotROData pl ∗ A ∗
             (AllocCtx (pl.atomAddr malloc_contextAtomId) { st' with bounces := st'.bounces.set (sc - 7) b' } ∗
              sepList MetaSlot st'.groups ∗
              sepList (GroupAt x86VmResources vg) st'.groups ∗
              sepList (MetaAreaAt x86VmResources vg st'.secret) st'.metaAreas ∗
              FreeMetaRingSep st'.freeMetaRing ∗
              X86.brkOwn st'.brkStart st'.brkCur ∗
              SlabPool x86VmResources vg physRem slotsRem) ∗
             AllocatorExtraInv physRem st')
        rw [← hCtxClose b']; sep_perm :
        _ ⊢ (AllocSlotROData pl ∗ A ∗
             (AllocCtx (pl.atomAddr malloc_contextAtomId) st'' ∗
              sepList MetaSlot st''.groups ∗
              sepList (GroupAt x86VmResources vg) st''.groups ∗
              sepList (MetaAreaAt x86VmResources vg st''.secret) st''.metaAreas ∗
              FreeMetaRingSep st''.freeMetaRing ∗
              X86.brkOwn st''.brkStart st''.brkCur ∗
              SlabPool x86VmResources vg physRem slotsRem) ∗
             AllocatorExtraInv physRem st')) ?_
      exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left ⟨hInv'', hVa''⟩ X86.Entails.rfl)))
  · have hUgtTrue : (0x1f#32 : BitVec 32).ult (BitVec.ofNat 32 sc - 7#32) = true := by
      have hfin : ∀ s : Fin 48, ¬ (7 ≤ s.val ∧ s.val ≤ 38) →
          (0x1f#32 : BitVec 32).ult (BitVec.ofNat 32 s.val - 7#32) = true := by decide
      exact hfin ⟨sc, hsc⟩ hIn
    simp only [hUgtTrue, ↓reduceIte]
    exact as_b34_wp hEnv hgPos hInv' hVa' hNe hOk hHead hTbl hLow hMono
      (by rw [hPeq, hSeq]; exact AllocSlotModePost_of_preActRel mode sc req hRel) hA

/-- `B14 -> B16 -> B17 -> B18 -> B31`: activate head group `g` (possibly after `B30` bumped
    `[g.groupAddr + 8]` to `newActive`), transferring `freedMask & fullSlotMask32 newActive`
    into `availMask` via atomic CAS, and enter `B31`. -/
private theorem as_b14_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail physRem slotsRem gPos newActive : Nat}
    {st0 st1 : Pure.MallocngState} {A : X86.SepProp}
    (hEnv : AllocSlotSymEnv pl envCtx)
    (hsc : sc < 48)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hgPos : gPos < st1.groups.length)
    (hInv1 : Pure.MallocngStateInv st1) (hVa1 : X86VaBounds st1)
    (hgSc : (st1.groups[gPos]'hgPos).sc = sc)
    (hHead1 : activeRingHead st1 sc = (st1.groups[gPos]'hgPos).metaAddr)
    (hAv0 : (st1.groups[gPos]'hgPos).availMask = 0#32)
    (hActGe : (st1.groups[gPos]'hgPos).activeIdx ≤ newActive)
    (hActLe : newActive ≤ (st1.groups[gPos]'hgPos).lastIdx)
    (hMaskNe : (Pure.fullSlotMask32 newActive &&& (st1.groups[gPos]'hgPos).freedMask) ≠ 0#32)
    (hTbl : st1.allocTable = st0.allocTable)
    (hLow : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?)
    (hMono : Pure.AllocSlotMetaMono st0 st1)
    (hPeq : physRem = physAvail) (hSeq : slotsRem = slotsAvail)
    (hRel : AllocSlotPreActRel st0 st1)
    (hA : A ⊢ |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab) :
    let g := st1.groups[gPos]'hgPos
    let gAct := { g with activeIdx := newActive }
    (AllocSlotROData pl ∗ A ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
     sepList MetaSlot st1.groups ∗
     sepList (GroupAt x86VmResources vg) (st1.groups.set gPos gAct) ∗
     sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
     FreeMetaRingSep st1.freeMetaRing ∗
     X86.brkOwn st1.brkStart st1.brkCur ∗
     SlabPool x86VmResources vg physRem slotsRem ∗
     AllocatorExtraInv physRem st1) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 14
        [.int .w64 g.metaAddr, .int .w64 (BitVec.ofNat 64 req),
         .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  intro g gAct
  have hwf := hInv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g (List.getElem_mem hgPos)
  have hLast : g.lastIdx < 32 := hwf.2.2.2.2.2.1
  have hActLe' : newActive ≤ g.lastIdx := hActLe
  have hNewLt : newActive < 32 := by omega
  have hMetaSplit := sepList_extract MetaSlot st1.groups gPos hgPos
  have hMOpen : MetaSlot g =
      (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 0#32) ∗
       X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
       X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
       (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
          (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages))) := by
    unfold MetaSlot X86.ptsToU64 X86.ptsToU32
    rw [hAv0]
    change (X86.ptsTo (g.metaAddr + 0#64) .full _ ∗ X86.ptsTo (g.metaAddr + 8#64) .full _ ∗
      X86.ptsTo (g.metaAddr + 16#64) .full _ ∗ X86.ptsTo (g.metaAddr + 24#64) .full _ ∗
      X86.ptsTo (g.metaAddr + 28#64) .full _ ∗ X86.ptsTo (g.metaAddr + 32#64) .full _) = _
    sep_perm
  obtain ⟨Fg, hGOpen, hGClose⟩ := groupAt_focus_activeIdx vg g
  have hGrpSplit : sepList (GroupAt x86VmResources vg) (st1.groups.set gPos gAct) =
      (GroupActiveIdxAt gAct ∗ Fg ∗
       sepList (GroupAt x86VmResources vg) (st1.groups.take gPos ++ st1.groups.drop (gPos + 1))) := by
    rw [← sepList_set (GroupAt x86VmResources vg) st1.groups gPos hgPos gAct, ← hGClose newActive,
      X86.sepConj_assoc]
  rw [hMetaSplit, hMOpen, hGrpSplit]
  -- Open `GroupActiveIdxAt gAct` once to obtain `actByte` with `actByte &&& 0x1f = newActive % 32`
  refine X86.Entails.trans (by sep_perm : _ ⊢ (GroupActiveIdxAt gAct ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (groupActiveIdxAt_open gAct hNewLt)) ?_
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.sepExists_elim fun actByte => ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (⌜actByte &&& 0x1f#8 = BitVec.ofNat 8 (gAct.activeIdx % 32) ∧
          (0 < gAct.mapPages → actByte = BitVec.ofNat 8 gAct.activeIdx)⌝ ∗ _)) ?_
  refine X86.pure_sepConj_elim_left fun ⟨hActMask, hActMp⟩ => ?_
  have hReAct : X86.ptsToU8 (g.groupAddr + 8#64) .full actByte ⊢ GroupActiveIdxAt gAct := by
    unfold GroupActiveIdxAt
    by_cases hMp : 0 < gAct.mapPages
    · simp only [hMp, ↓reduceIte]; rw [hActMp hMp]; exact X86.Entails.rfl
    · simp only [hMp, ↓reduceIte]
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ actByte)
      exact X86.pure_sepConj_intro_left hActMask X86.Entails.rfl
  obtain ⟨hShl2, _⟩ := shl2_activeByte_eq hNewLt hActMask
  have hMaskEq : (((2#32 <<< ((actByte.zeroExtend 32).toNat % 32)).zeroExtend 64 +
      0xffffffffffffffff#64).truncate 32) = Pure.fullSlotMask32 newActive := by
    rw [hShl2]
    have hZ : (BitVec.ofNat 32 newActive) = (BitVec.ofNat 8 newActive).zeroExtend 32 := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : newActive < 256), Nat.mod_eq_of_lt (by omega : newActive < 2 ^ 32)]
    have hM := activate_mask_eq_fullSlotMask32 hNewLt
    rw [← hZ] at hM; exact hM
  have hNegEq : (0#32 - (2#32 <<< ((actByte.zeroExtend 32).toNat % 32))) =
      ~~~Pure.fullSlotMask32 newActive := by
    rw [hShl2]
    have hfin : ∀ a : Fin 32, 0#32 - (2#32 <<< BitVec.ofNat 32 a.val) =
        ~~~Pure.fullSlotMask32 a.val := by decide
    exact hfin ⟨newActive, hNewLt⟩
  -- `B14`: load `avail_mask` (`= 0`) -> `B16`
  alloc_slot_enter
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 0#32) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
    (a := g.metaAddr + 24#64) (dq := .full) (bs := AsmCore.leBytes32 0#32)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
  repeat wp_erased_pure
  wp_erased_term
  simp only [beq_self_eq_true, ↓reduceIte]
  -- `B16`: load `g.groupAddr` (`m+16`), load `actByte` (`g+8`), compute `mask` & `negMask` -> `B17`
  alloc_slot_enter
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := g.metaAddr + 16#64) (dq := .full) (bs := AsmCore.leBytes64 g.groupAddr)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.groupAddr + 8#64) .full [actByte] ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
    (a := g.groupAddr + 8#64) (dq := .full) (bs := [actByte])
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
  repeat wp_erased_pure
  wp_erased_term
  simp only [BitVec.truncate, hMaskEq, hNegEq]
  -- `B17`: load `freedMask` (`m+28`), atomic CAS `m+28` to `freedMask &&& ~~~fullSlotMask32 newActive` -> `B18`
  alloc_slot_enter
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
    (a := g.metaAddr + 28#64) (dq := .full) (bs := AsmCore.leBytes32 g.freedMask)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
  repeat wp_erased_pure
  have hTrNeg : BitVec.truncate 32 (BitVec.zeroExtend 64 (~~~Pure.fullSlotMask32 newActive)) =
      ~~~Pure.fullSlotMask32 newActive := by apply BitVec.eq_of_toNat_eq; simp
  refine as_cas32_eq (a := g.metaAddr + 28#64) (oldV := g.freedMask)
    (desV := g.freedMask &&& ~~~Pure.fullSlotMask32 newActive)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [envGet, List.getD, Option.getD_some])
    (by simp [envGet, List.getD, Option.getD_some, hTrNeg]) ?_
  repeat wp_erased_pure
  wp_erased_term
  have hCasDone : (g.freedMask != g.freedMask) = false := by simp
  have hTrSelf : BitVec.truncate 32 (BitVec.zeroExtend 64 g.freedMask) = g.freedMask := by
    apply BitVec.eq_of_toNat_eq; simp
  simp only [beq_self_eq_true, ↓reduceIte, hTrSelf, hCasDone, Bool.false_eq_true]
  -- `B18`: store `fullSlotMask32 newActive &&& g.freedMask` into `m+24`, branch to `B31`
  alloc_slot_enter
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 0#32) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w32)
    (a := g.metaAddr + 24#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, 
    ProofLib.V4.Tactics.val_encodeLE_w32]
  repeat wp_erased_pure
  wp_erased_term
  have hTrMask : BitVec.truncate 32 (BitVec.zeroExtend 64 (Pure.fullSlotMask32 newActive)) =
      Pure.fullSlotMask32 newActive := by apply BitVec.eq_of_toNat_eq; simp
  have hNewAvNe : (Pure.fullSlotMask32 newActive &&& g.freedMask != 0#32) = true := by
    simp [g, hMaskNe]
  rw [hTrMask, hTrSelf, hNewAvNe]
  simp only [↓reduceIte]
  -- Transition pure state to `st2 = Pure.activateHeadGroupState st1 gPos newActive`
  let st2 := Pure.activateHeadGroupState st1 gPos newActive
  obtain ⟨gidA, restA, gPosA, hgPosA, hRingA, hGidA, _, hHeadA, _, _, _⟩ :=
    activeRingHead_nonempty_group hInv1 hsc (by rw [hHead1]; exact hwf.2.1)
  have hpEqA : gPosA = gPos := Pure.nodup_map_getElem_eq
    hInv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hgPosA hgPos (hHeadA.trans hHead1)
  subst gPosA
  obtain ⟨hActInv, hActTbl⟩ := Pure.activateHeadGroup_inv hInv1 hsc hgPos hRingA hGidA hAv0 hActGe hActLe hMaskNe
  have hVa2 : X86VaBounds st2 := x86VaBounds_activateHeadGroup hVa1
  have hExtra2 : AllocatorExtraInv physRem st2 = AllocatorExtraInv physRem st1 :=
    allocatorExtraInv_activateHeadGroup
  have hCtx2 : AllocCtx (pl.atomAddr malloc_contextAtomId) st2 =
      AllocCtx (pl.atomAddr malloc_contextAtomId) st1 :=
    allocCtx_activateHeadGroup_eq _ st1 hgPos
  have hgPos2 : gPos < st2.groups.length := by
    simp [st2, Pure.activateHeadGroupState, hgPos]
  have hG2 : st2.groups[gPos]'hgPos2 =
      { g with
        activeIdx := newActive
        availMask := Pure.fullSlotMask32 newActive &&& g.freedMask
        freedMask := g.freedMask &&& ~~~Pure.fullSlotMask32 newActive } := by
    have hSet : st2.groups = st1.groups.set gPos { g with
        activeIdx := newActive
        availMask := Pure.fullSlotMask32 newActive &&& g.freedMask
        freedMask := g.freedMask &&& ~~~Pure.fullSlotMask32 newActive } := by
      dsimp only [st2, Pure.activateHeadGroupState, g]
      rw [List.getElem?_eq_getElem hgPos]
      have hNeg : (0#32 - (2#32 <<< BitVec.ofNat 32 newActive)) = ~~~Pure.fullSlotMask32 newActive :=
        (by decide : ∀ a : Fin 32, 0#32 - (2#32 <<< BitVec.ofNat 32 a.val) = ~~~Pure.fullSlotMask32 a.val)
          ⟨newActive, hNewLt⟩
      simp only [hNeg]
    have hOpt : st2.groups[gPos]? = some { g with
        activeIdx := newActive
        availMask := Pure.fullSlotMask32 newActive &&& g.freedMask
        freedMask := g.freedMask &&& ~~~Pure.fullSlotMask32 newActive } := by
      rw [hSet, List.getElem?_set_self hgPos]
    rw [List.getElem?_eq_getElem hgPos2] at hOpt
    exact Option.some.inj hOpt
  have hHead2 : activeRingHead st2 sc = (st2.groups[gPos]'hgPos2).metaAddr := by
    have hEqHead : activeRingHead st2 sc = activeRingHead st1 sc := by
      unfold activeRingHead st2 Pure.activateHeadGroupState
      simp only [List.getElem?_eq_getElem hgPos]
      cases (st1.activeRings.getD sc []).head? with
      | none => rfl
      | some gid =>
        have hF : ∀ gs : List Pure.GroupDesc, ∀ i (hi : i < gs.length) g',
            g'.groupId = (gs[i]'hi).groupId → g'.metaAddr = (gs[i]'hi).metaAddr →
            (match (gs.set i g').find? (fun x => x.groupId == gid) with
             | some x => x.metaAddr | none => 0#64) =
            (match gs.find? (fun x => x.groupId == gid) with
             | some x => x.metaAddr | none => 0#64) := by
          intro gs; induction gs with
          | nil => intro _ hi; nomatch hi
          | cons x xs ih =>
            intro i hi g' hId hMa
            cases i with
            | zero =>
              dsimp only [List.getElem_cons_zero] at hId hMa
              simp only [List.set_cons_zero, List.find?_cons, hId]
              cases x.groupId == gid
              · rfl
              · exact hMa
            | succ n =>
              simp only [List.set_cons_succ, List.find?_cons]
              cases x.groupId == gid
              · exact ih n (Nat.lt_of_succ_lt_succ hi) g' hId hMa
              · rfl
        exact hF st1.groups gPos hgPos _ rfl rfl
    rw [hEqHead, hHead1, hG2]
  have hG2Sc : (st2.groups[gPos]'hgPos2).sc = sc := by rw [hG2]; exact hgSc
  have hG2Av : (st2.groups[gPos]'hgPos2).availMask = Pure.fullSlotMask32 newActive &&& g.freedMask := by
    rw [hG2]
  have hG2Ne : (st2.groups[gPos]'hgPos2).availMask ≠ 0#32 := by rw [hG2Av]; exact hMaskNe
  have hG2Str : Pure.sizeClassStride sc ≤ (st2.groups[gPos]'hgPos2).stride :=
    group_stride_ge_of_mask_ne hActInv (List.getElem_mem hgPos2) hsc hG2Sc (Or.inl hG2Ne)
  have hOk2 : Pure.AllocSlotPostOk sc req st2 gPos :=
    Pure.AllocSlotPostOk.of_inv hActInv hgPos2 hG2Sc hG2Ne (Nat.le_trans hReqFit hG2Str)
  have hTbl2 : st2.allocTable = st0.allocTable := hActTbl.trans hTbl
  have hLow2 : ∀ k, k < sc → st2.activeRings[k]? = st0.activeRings[k]? := by
    simpa [st2, Pure.activateHeadGroupState, List.getElem?_eq_getElem hgPos] using hLow
  have hMono2 : Pure.AllocSlotMetaMono st0 st2 := by
    simpa [Pure.AllocSlotMetaMono, st2, Pure.activateHeadGroupState,
      List.getElem?_eq_getElem hgPos] using hMono
  have hMClose2 :
      (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 (Pure.fullSlotMask32 newActive &&& g.freedMask)) ∗
       X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
       X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 (g.freedMask &&& ~~~Pure.fullSlotMask32 newActive)) ∗
       (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
          (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages))) =
      MetaSlot (st2.groups[gPos]'hgPos2) := by
    rw [hG2]; unfold MetaSlot X86.ptsToU64 X86.ptsToU32
    change _ = (X86.ptsTo (g.metaAddr + 0#64) .full _ ∗ X86.ptsTo (g.metaAddr + 8#64) .full _ ∗
      X86.ptsTo (g.metaAddr + 16#64) .full _ ∗ X86.ptsTo (g.metaAddr + 24#64) .full _ ∗
      X86.ptsTo (g.metaAddr + 28#64) .full _ ∗ X86.ptsTo (g.metaAddr + 32#64) .full _)
    sep_perm
  have hMetaSet2 : sepList MetaSlot st2.groups =
      (MetaSlot (st2.groups[gPos]'hgPos2) ∗
       sepList MetaSlot (st1.groups.take gPos ++ st1.groups.drop (gPos + 1))) := by
    have hSet : st2.groups = st1.groups.set gPos (st2.groups[gPos]'hgPos2) := by
      simp [st2, Pure.activateHeadGroupState, List.getElem?_eq_getElem hgPos]
    have hM := sepList_set MetaSlot st1.groups gPos hgPos (st2.groups[gPos]'hgPos2)
    rw [← hSet] at hM; exact hM.symm
  have hGrpSet2 : sepList (GroupAt x86VmResources vg) st2.groups =
      (GroupActiveIdxAt gAct ∗ Fg ∗
       sepList (GroupAt x86VmResources vg) (st1.groups.take gPos ++ st1.groups.drop (gPos + 1))) := by
    have hEqG : GroupAt x86VmResources vg (st2.groups[gPos]'hgPos2) = GroupAt x86VmResources vg gAct := by
      rw [hG2]; rfl
    have hSet : st2.groups = st1.groups.set gPos (st2.groups[gPos]'hgPos2) := by
      simp [st2, Pure.activateHeadGroupState, List.getElem?_eq_getElem hgPos]
    have hG := sepList_set (GroupAt x86VmResources vg) st1.groups gPos hgPos (st2.groups[gPos]'hgPos2)
    rw [← hSet, hEqG, ← hGClose newActive, X86.sepConj_assoc] at hG
    exact hG.symm
  have hTarget := as_b31_wp (vg := vg) (cfg := cfg) (onExit := onExit) (mode := mode)
    (p3 := .int .w64 (BitVec.zeroExtend 64
      (g.freedMask &&& BitVec.truncate 32 (BitVec.zeroExtend 64 (~~~Pure.fullSlotMask32 newActive)))))
    (p4 := .int .w64 (g.metaAddr + 28#64))
    (st' := st2) hEnv hsc hgPos2 hActInv hVa2 hG2Sc hG2Ne hOk2 hHead2
    hTbl2 hLow2 hMono2 hPeq hSeq
    (AllocSlotPreActRel_activate hInv1 hRel hgPos hAv0 hActLe hMaskNe) hA
  dsimp only at hTarget
  rw [hG2Av, show (st2.groups[gPos]'hgPos2).metaAddr = g.metaAddr by rw [hG2]] at hTarget
  refine X86.Entails.trans ?_ hTarget
  unfold UnlockedHeapInv
  rw [hCtx2, hExtra2, hMetaSet2, hGrpSet2, ← hMClose2]
  have hSecretEq : st2.secret = st1.secret ∧ st2.metaAreas = st1.metaAreas ∧
      st2.freeMetaRing = st1.freeMetaRing ∧ st2.brkStart = st1.brkStart ∧
      st2.brkCur = st1.brkCur := by
    simp [st2, Pure.activateHeadGroupState, List.getElem?_eq_getElem hgPos]
  rw [hSecretEq.1, hSecretEq.2.1, hSecretEq.2.2.1, hSecretEq.2.2.2.1, hSecretEq.2.2.2.2]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsToU8 (g.groupAddr + 8#64) .full actByte ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hReAct) ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (AllocSlotROData pl ∗ A ∗
         (AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
          (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 (Pure.fullSlotMask32 newActive &&& g.freedMask)) ∗
           X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
           X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 (g.freedMask &&& ~~~Pure.fullSlotMask32 newActive)) ∗
           (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
            X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗
            X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
              (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages))) ∗
          sepList MetaSlot (st1.groups.take gPos ++ st1.groups.drop (gPos + 1)) ∗
          GroupActiveIdxAt gAct ∗ Fg ∗
          sepList (GroupAt x86VmResources vg) (st1.groups.take gPos ++ st1.groups.drop (gPos + 1)) ∗
          sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
          FreeMetaRingSep st1.freeMetaRing ∗
          X86.brkOwn st1.brkStart st1.brkCur ∗
          SlabPool x86VmResources vg physRem slotsRem) ∗
         AllocatorExtraInv physRem st1)) ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ ?_))
  refine X86.pure_sepConj_intro_left ⟨hActInv, hVa2⟩ ?_
  sep_perm

/-! ### Page-Cross `active_idx` Bump (`B27 -> B29 <-> B28 -> B30 -> B14`) -/

private def bumpExitsAux (stride : BitVec 32) : Nat → BitVec 32 → Bool
  | 0, _ => false
  | n + 1, w1 =>
      let w2 := stride + w1
      let w0 := (w2 - 1#32) ^^^ w1
      if w0.sle 0xfff#32 then bumpExitsAux stride n w2 else true

private theorem bump_no_exit_step {stride w1 : BitVec 32}
    (hStrPos : 1 ≤ stride.toNat) (hBound : w1.toNat + stride.toNat < 2 ^ 31)
    (hSle : ((stride + w1 - 1#32) ^^^ w1).sle 0xfff#32 = true) :
    (stride + w1).toNat = w1.toNat + stride.toNat ∧
    w1.toNat % 4096 + stride.toNat ≤ 4096 := by
  have hw2 : (stride + w1).toNat = w1.toNat + stride.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
  have hw2m1 : (stride + w1 - 1#32).toNat = w1.toNat + stride.toNat - 1 := by
    rw [BitVec.toNat_sub, hw2]; simp only [BitVec.toNat_ofNat]
    have h1 : 1 % 2 ^ 32 = 1 := by decide
    rw [h1]; omega
  have hXorLt : ((stride + w1 - 1#32) ^^^ w1).toNat < 2 ^ 31 := by
    rw [BitVec.toNat_xor, hw2m1]
    exact Nat.xor_lt_two_pow (by omega) (by omega)
  have hXorLe : ((stride + w1 - 1#32) ^^^ w1).toNat ≤ 0xfff := by
    rw [BitVec.sle_eq_decide, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond] at hSle
    have h4095 : (0xfff#32 : BitVec 32).toNat = 4095 := rfl
    rw [h4095] at hSle
    simp only [show 2 * ((stride + w1 - 1#32) ^^^ w1).toNat < 2 ^ 32 by omega,
      show 2 * 4095 < 2 ^ 32 by decide, ↓reduceIte, decide_eq_true_eq] at hSle
    omega
  have hDivEq : (w1.toNat + stride.toNat - 1) / 4096 = w1.toNat / 4096 := by
    have hXorDiv : ((w1.toNat + stride.toNat - 1) ^^^ w1.toNat) / 4096 = 0 := by
      rw [BitVec.toNat_xor, hw2m1] at hXorLe; omega
    have hShr : ((w1.toNat + stride.toNat - 1) ^^^ w1.toNat) >>> 12 = 0 := by
      simpa [Nat.shiftRight_eq_div_pow] using hXorDiv
    rw [Nat.shiftRight_xor_distrib] at hShr
    have hEqShr : (w1.toNat + stride.toNat - 1) >>> 12 = w1.toNat >>> 12 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hbi := congrArg (fun x => Nat.testBit x i) hShr
      rw [Nat.testBit_xor, Nat.zero_testBit] at hbi
      cases h1 : Nat.testBit ((w1.toNat + stride.toNat - 1) >>> 12) i <;>
        cases h2 : Nat.testBit (w1.toNat >>> 12) i <;> simp_all
    simpa [Nat.shiftRight_eq_div_pow] using hEqShr
  exact ⟨hw2, by omega⟩

private theorem bumpExitsAux_mod_inv {stride : BitVec 32} (hStrPos : 1 ≤ stride.toNat) :
    ∀ (fuel : Nat) (w1 : BitVec 32),
      w1.toNat + fuel * stride.toNat < 2 ^ 31 →
      (w1.toNat % 4096) % stride.toNat ≠ 4096 % stride.toNat →
      4096 - w1.toNat % 4096 ≤ fuel * stride.toNat →
      bumpExitsAux stride fuel w1 = true := by
  intro fuel
  induction fuel with
  | zero => intro w1 _ _ hle; omega
  | succ n ih =>
    intro w1 hB hModNe hle
    unfold bumpExitsAux; dsimp only
    cases hsle : ((stride + w1 - 1#32) ^^^ w1).sle 0xfff#32
    · rfl
    · simp only [↓reduceIte]
      have hMul1 : stride.toNat ≤ (n + 1) * stride.toNat := Nat.le_mul_of_pos_left _ (by omega)
      obtain ⟨hw2, hRem⟩ := bump_no_exit_step hStrPos (by omega) hsle
      have hNe4096 : w1.toNat % 4096 + stride.toNat ≠ 4096 := by
        intro hEq
        have : (w1.toNat % 4096 + stride.toNat) % stride.toNat = 4096 % stride.toNat :=
          congrArg (· % stride.toNat) hEq
        rw [Nat.add_mod_right] at this
        exact hModNe this
      have hRemEq : (stride + w1).toNat % 4096 = w1.toNat % 4096 + stride.toNat := by
        rw [hw2]; omega
      rw [Nat.succ_mul] at hB hle
      exact ih (stride + w1) (by omega) (by rw [hRemEq, Nat.add_mod_right]; exact hModNe) (by omega)

private theorem bumpExitsAux_not_div {stride : BitVec 32} (hStrPos : 1 ≤ stride.toNat)
    (hNotDiv : 4096 % stride.toNat ≠ 0) :
    ∀ (fuel : Nat) (w1 : BitVec 32),
      w1.toNat + fuel * stride.toNat < 2 ^ 31 →
      4096 + (4096 - w1.toNat % 4096) ≤ fuel * stride.toNat →
      bumpExitsAux stride fuel w1 = true := by
  intro fuel
  induction fuel with
  | zero => intro w1 _ hle; omega
  | succ n ih =>
    intro w1 hB hle
    unfold bumpExitsAux; dsimp only
    cases hsle : ((stride + w1 - 1#32) ^^^ w1).sle 0xfff#32
    · rfl
    · simp only [↓reduceIte]
      have hMul1 : stride.toNat ≤ (n + 1) * stride.toNat := Nat.le_mul_of_pos_left _ (by omega)
      obtain ⟨hw2, hRem⟩ := bump_no_exit_step hStrPos (by omega) hsle
      rw [Nat.succ_mul] at hB hle
      by_cases hHit : w1.toNat % 4096 + stride.toNat = 4096
      · have hRem0 : (stride + w1).toNat % 4096 = 0 := by rw [hw2]; omega
        exact bumpExitsAux_mod_inv hStrPos n (stride + w1) (by omega)
          (by rw [hRem0, Nat.zero_mod]; exact hNotDiv.symm) (by omega)
      · have hRemEq : (stride + w1).toNat % 4096 = w1.toNat % 4096 + stride.toNat := by
          rw [hw2]; omega
        exact ih (stride + w1) (by omega) (by omega)

private theorem sizeClassStride_bounds_pos (s : Fin 47) :
    32 ≤ Pure.sizeClassStride (s.val + 1) ∧ Pure.sizeClassStride (s.val + 1) ≤ 131072 := by
  revert s; decide

private theorem bumpExitsAux_256 {sc oldAct : Nat} (hscPos : 1 ≤ sc) (hsc : sc < 48) (hOld : oldAct < 31) :
    let stride : BitVec 32 := BitVec.ofNat 32 (Pure.sizeClassStride sc)
    bumpExitsAux stride 256 (BitVec.ofNat 32 (oldAct + 2) * stride + 0x10#32) = true := by
  intro stride
  have hSb := sizeClassStride_bounds_pos ⟨sc - 1, by omega⟩
  rw [Nat.sub_add_cancel hscPos] at hSb
  have hStrNat : stride.toNat = Pure.sizeClassStride sc := by
    simp only [stride, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hMulLe : (oldAct + 2) * stride.toNat ≤ 32 * 131072 :=
    Nat.mul_le_mul (by omega) (by omega)
  have hw1Nat : (BitVec.ofNat 32 (oldAct + 2) * stride + 0x10#32).toNat =
      (oldAct + 2) * stride.toNat + 16 := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    have h1 : (oldAct + 2) % 2 ^ 32 = oldAct + 2 := Nat.mod_eq_of_lt (by omega)
    have h2 : (0x10#32 : BitVec 32).toNat = 16 := rfl
    rw [h1, h2, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hBound : (BitVec.ofNat 32 (oldAct + 2) * stride + 0x10#32).toNat + 256 * stride.toNat < 2 ^ 31 := by
    rw [hw1Nat]; omega
  by_cases hDiv : 4096 % stride.toNat = 0
  · refine bumpExitsAux_mod_inv (by omega) 256 _ hBound ?_ (by omega)
    rw [hDiv]
    have hModW1 : (BitVec.ofNat 32 (oldAct + 2) * stride + 0x10#32).toNat % stride.toNat = 16 := by
      rw [hw1Nat, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hDvd : stride.toNat ∣ 4096 := Nat.dvd_of_mod_eq_zero hDiv
    rw [Nat.mod_mod_of_dvd _ hDvd, hModW1]; omega
  · exact bumpExitsAux_not_div (by omega) hDiv 256 _ hBound (by omega)

private theorem as_b29_loop_wp {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {rPost ePost : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {req64 gAddr mAddr sc64 ctxAddr : BitVec 64} {stride : BitVec 32} {F : X86.SepProp} :
    ∀ (fuel c : Nat) (w1 : BitVec 32),
      c + fuel < 2 ^ 32 →
      bumpExitsAux stride fuel w1 = true →
      (∀ c' : Nat, c ≤ c' → c' ≤ c + fuel →
        F ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 30
          [.int .w64 req64, .int .w64 gAddr, .int .w64 ((BitVec.ofNat 32 c').zeroExtend 64),
           .int .w64 mAddr, .int .w64 sc64, .int .w64 sc64, .int .w64 ctxAddr]) →
      F ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 29
        [.int .w64 (w1.zeroExtend 64), .int .w64 req64, .int .w64 gAddr,
         .int .w64 ((BitVec.ofNat 32 c).zeroExtend 64), .int .w64 mAddr,
         .int .w64 (stride.zeroExtend 64), .int .w64 sc64, .int .w64 sc64, .int .w64 ctxAddr] := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ hEx _; simp [bumpExitsAux] at hEx
  | succ n ih =>
    intro c w1 hcf hEx hCont
    unfold bumpExitsAux at hEx; dsimp only at hEx
    alloc_slot_enter
    repeat wp_erased_pure
    wp_erased_term
    have hW2 : BitVec.truncate 32 (stride.zeroExtend 64 + w1.zeroExtend 64) = stride + w1 := by
      simp only [BitVec.truncate_eq_setWidth,
        BitVec.setWidth_add _ _ (by decide : 32 ≤ 64),
        BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    have hXor : BitVec.truncate 32 ((stride + w1).zeroExtend 64 + 0xffffffffffffffff#64) ^^^
        BitVec.truncate 32 (w1.zeroExtend 64) = (stride + w1 - 1#32) ^^^ w1 := by
      have h1 : BitVec.truncate 32 ((stride + w1).zeroExtend 64 + 0xffffffffffffffff#64) = stride + w1 - 1#32 := by
        simp only [BitVec.truncate_eq_setWidth,
          BitVec.setWidth_add _ _ (by decide : 32 ≤ 64),
          BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
        rw [BitVec.sub_eq_add_neg]; rfl
      have h2 : BitVec.truncate 32 (w1.zeroExtend 64) = w1 := by
        simp only [BitVec.truncate_eq_setWidth,
          BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
      rw [h1, h2]
    simp only [BitVec.truncate, hW2, hXor]
    cases hsle : ((stride + w1 - 1#32) ^^^ w1).sle 0xfff#32
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hCont c (Nat.le_refl c) (by omega)
    · simp only [↓reduceIte]
      rw [hsle] at hEx; simp only [↓reduceIte] at hEx
      alloc_slot_enter
      repeat wp_erased_pure
      wp_erased_term
      have hC1 : BitVec.truncate 32 ((BitVec.ofNat 32 c).zeroExtend 64) + 1#32 =
          BitVec.ofNat 32 (c + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mod_eq_of_lt (by omega : c < 2 ^ 32), Nat.mod_eq_of_lt (by omega : c + 1 < 2 ^ 32)]
      have hW2Id : BitVec.truncate 32 ((stride + w1).zeroExtend 64) = stride + w1 := by
        apply BitVec.eq_of_toNat_eq; simp
      simp only [BitVec.truncate, hC1, hW2Id]
      exact ih (c + 1) (stride + w1) (by omega) hEx fun c' hLo hHi => hCont c' (by omega) (by omega)

/-- `B27 -> B29 <-> B28 -> B30 -> B14`: singleton active-ring head with `activeIdx < lastIdx`
    and `fullSlotMask32 activeIdx &&& freedMask = 0`: bumps `active_idx` across the next 4 KiB
    page boundary (clamped to `lastIdx`) and enters `B14`. -/
private theorem as_b27_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail physRem slotsRem gPos : Nat}
    {st0 st1 : Pure.MallocngState} {A : X86.SepProp}
    (hEnv : AllocSlotSymEnv pl envCtx)
    (hsc : sc < 48)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hgPos : gPos < st1.groups.length)
    (hInv1 : Pure.MallocngStateInv st1) (hVa1 : X86VaBounds st1)
    (hgSc : (st1.groups[gPos]'hgPos).sc = sc)
    (hHead1 : activeRingHead st1 sc = (st1.groups[gPos]'hgPos).metaAddr)
    (hAv0 : (st1.groups[gPos]'hgPos).availMask = 0#32)
    (hOldLt : (st1.groups[gPos]'hgPos).activeIdx < (st1.groups[gPos]'hgPos).lastIdx)
    (hTbl : st1.allocTable = st0.allocTable)
    (hLow : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?)
    (hMono : Pure.AllocSlotMetaMono st0 st1)
    (hPeq : physRem = physAvail) (hSeq : slotsRem = slotsAvail)
    (hRel : AllocSlotPreActRel st0 st1)
    (hA : A ⊢ |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab) :
    let g := st1.groups[gPos]'hgPos
    (AllocSlotROData pl ∗ A ∗
     UnlockedHeapInv x86VmResources vg pl physRem slotsRem st1 ∗
     AllocatorExtraInv physRem st1) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 27
        [.int .w64 (BitVec.ofNat 64 req), .int .w64 g.groupAddr,
         .int .w64 (BitVec.ofNat 64 g.activeIdx), .int .w64 g.metaAddr,
         .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  intro g
  have hwf := hInv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g (List.getElem_mem hgPos)
  have hLast : g.lastIdx < 32 := hwf.2.2.2.2.2.1
  have hOldLt' : g.activeIdx < g.lastIdx := hOldLt
  have hOldLt31 : g.activeIdx < 31 := by omega
  have hScPos : 1 ≤ sc := by
    by_cases h0 : sc = 0
    · exfalso; have := hInv1.sc0_active_eq_last g (List.getElem_mem hgPos) (by rw [hgSc, h0]); omega
    · omega
  have hVirgin : ∀ idx, g.activeIdx < idx → idx ≤ g.lastIdx → g.freedMask.getLsbD idx = true :=
    hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
  have hScByte := rodata_dup_sc pl hsc
  refine X86.Entails.trans (X86.sepConj_mono_left _ hScByte) ?_
  unfold UnlockedHeapInv
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (⌜Pure.MallocngStateInv st1 ∧ X86VaBounds st1⌝ ∗ _)) ?_
  refine X86.pure_sepConj_elim_left fun _ => ?_
  have hMetaSplit := sepList_extract MetaSlot st1.groups gPos hgPos
  have hMOpen : MetaSlot g =
      (X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes16 (flags.truncate 16)) ∗
       (X86.ptsTo (g.metaAddr + 32#64 + 2#64) .full ((AsmCore.leBytes64 flags).drop 2) ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr ∗
        X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full g.availMask ∗
        X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full g.freedMask)) := by
    unfold MetaSlot
    have h32 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS = g.metaAddr + 32#64 := rfl
    rw [h32, ptsToU64_split_lo16 (g.metaAddr + 32#64) flags]; sep_perm
  have hScRead := packMetaFlags_lo16_sc (freeable := g.freeable) (sc := g.sc) (mapPages := g.mapPages) hLast
    (by rw [hgSc]; exact hsc)
  rw [hgSc] at hScRead
  -- `B27`: load `m->flags` low 16 bits, read `size_classes[sc]`, compute `stride` & `w1`, branch to `B29`
  alloc_slot_enter
  repeat wp_erased_pure
  refine X86.Entails.trans (by rw [hMetaSplit, hMOpen]; sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes16 (flags.truncate 16)) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
    (a := g.metaAddr + 32#64) (dq := .full) (bs := AsmCore.leBytes16 (flags.truncate 16))
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w16]
  repeat wp_erased_pure
  have hScRead' : (((bvInsertBits 0 16 (BitVec.zeroExtend 64 (flags.truncate 16))
      (BitVec.zeroExtend 64 (flags.truncate 16 >>> 6))).truncate 32) &&& 0x3f#32) =
      BitVec.ofNat 32 sc := by dsimp only [flags]; rw [hgSc]; exact hScRead
  have hScAddr : pl.atomAddr malloc_size_classesAtomId +
      (BitVec.zeroExtend 64 (((bvInsertBits 0 16 (BitVec.zeroExtend 64 (flags.truncate 16))
        (BitVec.zeroExtend 64 (flags.truncate 16 >>> 6))).truncate 32) &&& 0x3f#32) <<< 1) =
      pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * sc) := by
    rw [hScRead']; congr 1; apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : sc < 2 ^ 32), Nat.mod_eq_of_lt (by omega : 2 * sc < 2 ^ 64)]; omega
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * sc)) .discarded
           (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
    (a := pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * sc)) (dq := .discarded)
    (bs := AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc)))
    (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.as64]; rw [hEnv.sym2, hScAddr])
    (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w16]
  repeat wp_erased_pure
  wp_erased_term
  have hStrideEq : BitVec.zeroExtend 32 (BitVec.ofNat 16 (Pure.sizeClassUnits sc)) <<< 4 =
      BitVec.ofNat 32 (Pure.sizeClassStride sc) := by
    have hfin : ∀ s : Fin 48,
        BitVec.zeroExtend 32 (BitVec.ofNat 16 (Pure.sizeClassUnits s.val)) <<< 4 =
          BitVec.ofNat 32 (Pure.sizeClassStride s.val) := by decide
    exact hfin ⟨sc, hsc⟩
  have hCnt0 : BitVec.truncate 32 (BitVec.ofNat 64 g.activeIdx) + 2#32 =
      BitVec.ofNat 32 (g.activeIdx + 2) := by
    apply BitVec.eq_of_toNat_eq
    simp [
      Nat.mod_eq_of_lt (by omega : g.activeIdx < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : g.activeIdx + 2 < 2 ^ 32)]
  have hW1Eq : BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.ofNat 32 (g.activeIdx + 2) * BitVec.ofNat 32 (Pure.sizeClassStride sc)) + 0x10#64) =
      BitVec.ofNat 32 (g.activeIdx + 2) * BitVec.ofNat 32 (Pure.sizeClassStride sc) + 0x10#32 := by
    simp only [BitVec.truncate_eq_setWidth,
      BitVec.setWidth_add _ _ (by decide : 32 ≤ 64),
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]; rfl
  simp only [BitVec.truncate, hStrideEq, hCnt0, hW1Eq]
  -- Drop discarded `.rodata` slice and repack `MetaSlot g`, then run `as_b29_loop_wp`
  refine X86.Entails.trans (by
    change (X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * sc)) .discarded
      (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))) ∗ _) ⊢ _
    rw [hMetaSplit, hMOpen]
    sep_perm :
    _ ⊢ ((AllocSlotROData pl ∗ A ∗
          AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
          sepList MetaSlot st1.groups ∗
          sepList (GroupAt x86VmResources vg) st1.groups ∗
          sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
          FreeMetaRingSep st1.freeMetaRing ∗
          X86.brkOwn st1.brkStart st1.brkCur ∗
          SlabPool x86VmResources vg physRem slotsRem ∗
          AllocatorExtraInv physRem st1) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  refine as_b29_loop_wp 256 (g.activeIdx + 2) _ (by omega) (bumpExitsAux_256 hScPos hsc hOldLt31) ?_
  intro cntCur hCntLo hCntHi
  -- `B30`: clamp `cntCur` to `lastIdx + 1`, update `[g.groupAddr + 8]` via 5-bit RMW -> `B14`
  have hBnd := bumpActiveIdx_loop_ok hOldLt hLast cntCur hCntLo
  let newAct := min cntCur (g.lastIdx + 1) - 1
  have hMinEq : (if g.lastIdx + 1 < cntCur then g.lastIdx + 1 else cntCur) = min cntCur (g.lastIdx + 1) := by
    rw [Nat.min_def]; split <;> split <;> omega
  have hOldLtNew : g.activeIdx < newAct := by
    have h1 := hBnd.1; change g.activeIdx < (if g.lastIdx + 1 < cntCur then g.lastIdx + 1 else cntCur) - 1 at h1
    rw [hMinEq] at h1; exact h1
  have hNewLeLast : newAct ≤ g.lastIdx := by
    have h2 := hBnd.2; change (if g.lastIdx + 1 < cntCur then g.lastIdx + 1 else cntCur) - 1 ≤ g.lastIdx at h2
    rw [hMinEq] at h2; exact h2
  have hNewLt32 : newAct < 32 := by omega
  have hGrpSplit := sepList_extract (GroupAt x86VmResources vg) st1.groups gPos hgPos
  obtain ⟨Fg, hGOpen, hGClose⟩ := groupAt_focus_activeIdx vg g
  have hMOpen8 : MetaSlot g =
      (X86.ptsTo (g.metaAddr + 32#64) .full [flags.truncate 8] ∗
       (X86.ptsTo (g.metaAddr + 32#64 + 1#64) .full ((AsmCore.leBytes64 flags).drop 1) ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr ∗
        X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full g.availMask ∗
        X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full g.freedMask)) := by
    unfold MetaSlot
    have h32 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS = g.metaAddr + 32#64 := rfl
    rw [h32, ptsToU64_split_lo8 (g.metaAddr + 32#64) flags]; sep_perm
  -- Open `GroupActiveIdxAt g` to read `[g.groupAddr + 8]`
  rw [hGrpSplit, hGOpen]
  refine X86.Entails.trans (by sep_perm : _ ⊢ (GroupActiveIdxAt g ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (groupActiveIdxAt_open g (by omega))) ?_
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.sepExists_elim fun oldByte => ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (⌜oldByte &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32) ∧
          (0 < g.mapPages → oldByte = BitVec.ofNat 8 g.activeIdx)⌝ ∗ _)) ?_
  refine X86.pure_sepConj_elim_left fun ⟨_, hOldMp⟩ => ?_
  have hMpZero : 0 < g.mapPages → oldByte &&& 0xe0#8 = 0#8 := fun hMp => by
    rw [hOldMp hMp]
    have hfin : ∀ a : Fin 32, BitVec.ofNat 8 a.val &&& 0xe0#8 = 0#8 := by decide
    exact hfin ⟨g.activeIdx, by omega⟩
  have hLo8 := (packMetaFlags_lo8_parts (freeable := g.freeable) (sc := g.sc) (mapPages := g.mapPages) hLast).1
  alloc_slot_enter
  repeat wp_erased_pure
  refine X86.Entails.trans (by rw [hMetaSplit, hMOpen8]; sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 32#64) .full [flags.truncate 8] ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
    (a := g.metaAddr + 32#64) (dq := .full) (bs := [flags.truncate 8])
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.groupAddr + 8#64) .full [oldByte] ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
    (a := g.groupAddr + 8#64) (dq := .full) (bs := [oldByte])
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
  repeat wp_erased_pure
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w8)
    (a := g.groupAddr + 8#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, 
    Option.getD_some, 
    ProofLib.V4.Tactics.val_encodeLE_w8]
  repeat wp_erased_pure
  wp_erased_term
  have hNewActBv :
      (if (BitVec.ofNat 32 cntCur).slt (((flags.truncate 8).zeroExtend 32 &&& 0x1f#32) + 1#32)
       then BitVec.ofNat 32 cntCur
       else ((flags.truncate 8).zeroExtend 32 &&& 0x1f#32) + 1#32) - 1#32 =
      BitVec.ofNat 32 newAct := by
    rw [show (flags.truncate 8).zeroExtend 32 &&& 0x1f#32 = BitVec.ofNat 32 g.lastIdx from hLo8]
    have hL1 : BitVec.ofNat 32 g.lastIdx + 1#32 = BitVec.ofNat 32 (g.lastIdx + 1) := by
      apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : g.lastIdx < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : g.lastIdx + 1 < 2 ^ 32)]
    rw [hL1]
    have hSlt : (BitVec.ofNat 32 cntCur).slt (BitVec.ofNat 32 (g.lastIdx + 1)) =
        decide (cntCur < g.lastIdx + 1) := by
      rw [BitVec.slt_eq_decide, bv32_toInt_ofNat (by omega), bv32_toInt_ofNat (by omega)]
      simp only [decide_eq_decide]; omega
    rw [hSlt]
    by_cases hC : cntCur < g.lastIdx + 1
    · simp only [hC, decide_true, ↓reduceIte, newAct, Nat.min_eq_left (by omega : cntCur ≤ g.lastIdx + 1)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by simp [Nat.mod_eq_of_lt (by omega : cntCur < 2 ^ 32)]; omega)]
      simp [Nat.mod_eq_of_lt (by omega : cntCur < 2 ^ 32), Nat.mod_eq_of_lt (by omega : cntCur - 1 < 2 ^ 32)]
    · simp only [hC, decide_false, Bool.false_eq_true, ↓reduceIte, newAct,
        Nat.min_eq_right (by omega : g.lastIdx + 1 ≤ cntCur)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by simp [Nat.mod_eq_of_lt (by omega : g.lastIdx + 1 < 2 ^ 32)])]
      simp [Nat.mod_eq_of_lt (by omega : g.lastIdx + 1 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : g.lastIdx < 2 ^ 32)]
  have hTrC : BitVec.truncate 32 ((BitVec.ofNat 32 cntCur).zeroExtend 64) = BitVec.ofNat 32 cntCur := by
    apply BitVec.eq_of_toNat_eq; simp
  have hByteEq :
      ((((if (BitVec.truncate 32 ((BitVec.ofNat 32 cntCur).zeroExtend 64)).slt
            (((flags.truncate 8).zeroExtend 32 &&& 0x1f#32) + 1#32)
          then BitVec.truncate 32 ((BitVec.ofNat 32 cntCur).zeroExtend 64)
          else ((flags.truncate 8).zeroExtend 32 &&& 0x1f#32) + 1#32) - 1#32) &&& 0x1f#32) |||
        (oldByte.zeroExtend 32 &&& 0xffffffe0#32)).truncate 8 =
      (((BitVec.ofNat 32 newAct &&& 0x1f#32) ||| (oldByte.zeroExtend 32 &&& 0xffffffe0#32)).truncate 8) := by
    rw [hTrC, hNewActBv]
  have hMaskNeNew : (Pure.fullSlotMask32 newAct &&& g.freedMask) ≠ 0#32 :=
    Pure.bumpActiveIdx_mask_ne_zero hOldLtNew hNewLeLast hLast hVirgin
  have hRmwPack := groupActiveIdxAt_of_rmw g hNewLt32 hMpZero
  refine X86.Entails.trans (by
    rw [hByteEq]; exact X86.sepConj_mono_left _ hRmwPack) ?_
  have hGrpSetNew : (GroupActiveIdxAt { g with activeIdx := newAct } ∗ Fg ∗
      sepList (GroupAt x86VmResources vg) (st1.groups.take gPos ++ st1.groups.drop (gPos + 1))) =
      sepList (GroupAt x86VmResources vg) (st1.groups.set gPos { g with activeIdx := newAct }) := by
    rw [← sepList_set (GroupAt x86VmResources vg) st1.groups gPos hgPos, ← hGClose newAct, X86.sepConj_assoc]
  refine X86.Entails.trans ?_
    (as_b14_wp (newActive := newAct) hEnv hsc hReqFit hgPos hInv1 hVa1 hgSc hHead1 hAv0
      (Nat.le_of_lt hOldLtNew) hNewLeLast hMaskNeNew hTbl hLow hMono hPeq hSeq hRel hA)
  change (GroupActiveIdxAt { g with activeIdx := newAct } ∗ _) ⊢ _
  rw [hMetaSplit, hMOpen8, ← hGrpSetNew]
  sep_perm

private theorem fullSlotMask32_and_eq_self {lastIdx : Nat} {m : BitVec 32}
    (hLast : lastIdx < 32) (hBnd : m.toNat < 2 ^ (lastIdx + 1)) :
    Pure.fullSlotMask32 lastIdx &&& m = m := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and]
  by_cases hle : i ≤ lastIdx
  · have ht : (Pure.fullSlotMask32 lastIdx).getLsbD i = true := by
      have hfin : ∀ (l : Fin 32) (j : Fin 32), j.val ≤ l.val →
          (Pure.fullSlotMask32 l.val).getLsbD j.val = true := by decide
      exact hfin ⟨lastIdx, hLast⟩ ⟨i, hi⟩ hle
    rw [ht, Bool.true_and]
  · have hge : lastIdx + 1 ≤ i := by omega
    have hpow : 2 ^ (lastIdx + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge
    have hzero : m.getLsbD i = false := by
      simp only [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow (by omega)
    rw [hzero, Bool.and_false]

/-- `B11 -> (B14 | B12 -> (B27 | B13 -> B14))`: check whether head group `g` already has an
    active freed slot (`fullSlotMask32 g.activeIdx &&& g.freedMask ≠ 0`); if so enter `B14`,
    otherwise either bump `active_idx` (`B27` when singleton) or rotate to `g.nextMeta` (`B13 -> B14`). -/
private theorem as_b11_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail physRem slotsRem gid0 gPos : Nat}
    {rest : List Nat} {st0 st1 : Pure.MallocngState} {A : X86.SepProp}
    (hEnv : AllocSlotSymEnv pl envCtx)
    (hsc : sc < 48)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hgPos : gPos < st1.groups.length)
    (hInv1 : Pure.MallocngStateInv st1) (hVa1 : X86VaBounds st1)
    (hRing1 : st1.activeRings[sc]? = some (gid0 :: rest))
    (hGid0 : (st1.groups[gPos]'hgPos).groupId = gid0)
    (hgSc : (st1.groups[gPos]'hgPos).sc = sc)
    (hHead1 : activeRingHead st1 sc = (st1.groups[gPos]'hgPos).metaAddr)
    (hAv0 : (st1.groups[gPos]'hgPos).availMask = 0#32)
    (hFmNe : (st1.groups[gPos]'hgPos).freedMask ≠ 0#32)
    (hTbl : st1.allocTable = st0.allocTable)
    (hLow : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?)
    (hMono : Pure.AllocSlotMetaMono st0 st1)
    (hPeq : physRem = physAvail) (hSeq : slotsRem = slotsAvail)
    (hRel : AllocSlotPreActRel st0 st1)
    (hA : A ⊢ |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab) :
    let g := st1.groups[gPos]'hgPos
    (AllocSlotROData pl ∗ A ∗
     UnlockedHeapInv x86VmResources vg pl physRem slotsRem st1 ∗
     AllocatorExtraInv physRem st1) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 11
        [.int .w64 g.metaAddr, .int .w64 (BitVec.ofNat 64 req),
         .int .w64 (BitVec.zeroExtend 64 g.freedMask),
         .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  intro g
  have hwf := hInv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g (List.getElem_mem hgPos)
  have hLast : g.lastIdx < 32 := hwf.2.2.2.2.2.1
  have hActLe : g.activeIdx ≤ g.lastIdx := hwf.2.2.2.2.2.2.1
  have hActLt : g.activeIdx < 32 := by omega
  have hFmBnd : g.freedMask.toNat < 2 ^ (g.lastIdx + 1) :=
    hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hUniqAct := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMetaSplit := sepList_extract MetaSlot st1.groups gPos hgPos
  have hMOpen : MetaSlot g =
      (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
       X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.nextMeta) ∗
       (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
        X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full g.availMask ∗
        X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full g.freedMask ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
          (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages))) := by
    unfold MetaSlot X86.ptsToU64
    change (X86.ptsTo (g.metaAddr + 0#64) .full _ ∗ X86.ptsTo (g.metaAddr + 8#64) .full _ ∗
      X86.ptsTo (g.metaAddr + 16#64) .full _ ∗ _ ∗ _ ∗ _) = _
    sep_perm
  have hGrpSplit := sepList_extract (GroupAt x86VmResources vg) st1.groups gPos hgPos
  obtain ⟨Fg, hGOpen, hGClose⟩ := groupAt_focus_activeIdx vg g
  have hUOpen : UnlockedHeapInv x86VmResources vg pl physRem slotsRem st1 =
      (GroupActiveIdxAt g ∗
       X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
       X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.nextMeta) ∗
       (⌜Pure.MallocngStateInv st1 ∧ X86VaBounds st1⌝ ∗
        AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
        ((X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
          X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full g.availMask ∗
          X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full g.freedMask ∗
          X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
            (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages)) ∗
         sepList MetaSlot (st1.groups.take gPos ++ st1.groups.drop (gPos + 1))) ∗
        (Fg ∗ sepList (GroupAt x86VmResources vg) (st1.groups.take gPos ++ st1.groups.drop (gPos + 1))) ∗
        sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
        FreeMetaRingSep st1.freeMetaRing ∗
        X86.brkOwn st1.brkStart st1.brkCur ∗
        SlabPool x86VmResources vg physRem slotsRem)) := by
    unfold UnlockedHeapInv; rw [hMetaSplit, hMOpen, hGrpSplit, hGOpen]; sep_perm
  refine X86.Entails.trans (by rw [hUOpen]; sep_perm : _ ⊢ (GroupActiveIdxAt g ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (groupActiveIdxAt_open g hActLt)) ?_
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.sepExists_elim fun actByte => ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (⌜actByte &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32) ∧
          (0 < g.mapPages → actByte = BitVec.ofNat 8 g.activeIdx)⌝ ∗ _)) ?_
  refine X86.pure_sepConj_elim_left fun ⟨hActMask, hActMp⟩ => ?_
  have hReAct : X86.ptsToU8 (g.groupAddr + 8#64) .full actByte ⊢ GroupActiveIdxAt g := by
    unfold GroupActiveIdxAt
    by_cases hMp : 0 < g.mapPages
    · simp only [hMp, ↓reduceIte]; rw [hActMp hMp]; exact X86.Entails.rfl
    · simp only [hMp, ↓reduceIte]
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ actByte)
      exact X86.pure_sepConj_intro_left hActMask X86.Entails.rfl
  obtain ⟨hShl2, hAnd1f⟩ := shl2_activeByte_eq hActLt hActMask
  have hMaskAct : (2#32 <<< ((actByte.zeroExtend 32).toNat % 32)) - 1#32 = Pure.fullSlotMask32 g.activeIdx := by
    rw [hShl2]
    have hfin : ∀ a : Fin 32, (2#32 <<< BitVec.ofNat 32 a.val) - 1#32 = Pure.fullSlotMask32 a.val := by decide
    exact hfin ⟨g.activeIdx, hActLt⟩
  have hActZext : BitVec.zeroExtend 64 (actByte.zeroExtend 32 &&& 0x1f#32) =
      BitVec.ofNat 64 g.activeIdx := by
    rw [hAnd1f]; apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : g.activeIdx < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : g.activeIdx < 2 ^ 64)]
  have hTrFm : BitVec.truncate 32 (BitVec.zeroExtend 64 g.freedMask) = g.freedMask := by
    apply BitVec.eq_of_toNat_eq; simp
  -- `B11`: load `g.groupAddr`, load `actByte`, test `(fullSlotMask32 g.activeIdx &&& g.freedMask) != 0`
  alloc_slot_enter
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := g.metaAddr + 16#64) (dq := .full) (bs := AsmCore.leBytes64 g.groupAddr)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.groupAddr + 8#64) .full [actByte] ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
    (a := g.groupAddr + 8#64) (dq := .full) (bs := [actByte])
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
  repeat wp_erased_pure
  wp_erased_term
  simp only [BitVec.truncate, hMaskAct, hActZext, hTrFm]
  by_cases hM : (Pure.fullSlotMask32 g.activeIdx &&& g.freedMask) ≠ 0#32
  · have hMTrue : (Pure.fullSlotMask32 g.activeIdx &&& g.freedMask != 0#32) = true := by simp [hM]
    simp only [hMTrue, ↓reduceIte]
    have hSetId : st1.groups.set gPos { g with activeIdx := g.activeIdx } = st1.groups := by
      have hgId : ({ g with activeIdx := g.activeIdx } : Pure.GroupDesc) = g := by cases g; rfl
      rw [hgId, List.set_getElem_self]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsToU8 (g.groupAddr + 8#64) .full actByte ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hReAct) ?_
    refine X86.Entails.trans (by
      rw [hUOpen]
      sep_perm :
      _ ⊢ (AllocSlotROData pl ∗ A ∗
           UnlockedHeapInv x86VmResources vg pl physRem slotsRem st1 ∗
           AllocatorExtraInv physRem st1)) ?_
    unfold UnlockedHeapInv
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (⌜Pure.MallocngStateInv st1 ∧ X86VaBounds st1⌝ ∗ _)) ?_
    refine X86.pure_sepConj_elim_left fun _ => ?_
    refine X86.Entails.trans ?_
      (as_b14_wp (newActive := g.activeIdx) hEnv hsc hReqFit hgPos hInv1 hVa1 hgSc hHead1 hAv0
        (Nat.le_refl _) hActLe hM hTbl hLow hMono hPeq hSeq hRel hA)
    rw [hSetId]; sep_perm
  · have hM0 : Pure.fullSlotMask32 g.activeIdx &&& g.freedMask = 0#32 := Classical.not_not.mp hM
    have hMFalse : (Pure.fullSlotMask32 g.activeIdx &&& g.freedMask != 0#32) = false := by simp [hM0]
    simp only [hMFalse, Bool.false_eq_true, ↓reduceIte]
    have hActLtLast : g.activeIdx < g.lastIdx := by
      by_cases hLt : g.activeIdx < g.lastIdx
      · exact hLt
      · exfalso
        have hEq : g.activeIdx = g.lastIdx := by omega
        rw [hEq, fullSlotMask32_and_eq_self hLast hFmBnd] at hM0
        exact hFmNe hM0
    -- `B12`: load `g.nextMeta`, compare `g.metaAddr == g.nextMeta`
    alloc_slot_enter
    repeat wp_erased_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.nextMeta) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
      (a := g.metaAddr + 8#64) (dq := .full) (bs := AsmCore.leBytes64 g.nextMeta)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64])
      (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
    repeat wp_erased_pure
    wp_erased_term
    -- Repack `GroupActiveIdxAt g` and `UnlockedHeapInv` before splitting `rest`
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsToU8 (g.groupAddr + 8#64) .full actByte ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hReAct) ?_
    refine X86.Entails.trans (by
      rw [hUOpen]
      sep_perm :
      _ ⊢ (AllocSlotROData pl ∗ A ∗
           UnlockedHeapInv x86VmResources vg pl physRem slotsRem st1 ∗
           AllocatorExtraInv physRem st1)) ?_
    cases rest with
    | nil =>
      obtain ⟨gid0', rest', gPos', hgPos', hRing', hGid0', _, _, _, hSing, _⟩ :=
        activeRingHead_nonempty_group hInv1 hsc (by rw [hHead1]; exact hwf.2.1)
      have hRingEq : gid0' :: rest' = [gid0] := Option.some.inj (hRing'.symm.trans hRing1)
      obtain ⟨rfl, rfl⟩ := List.cons.inj hRingEq
      have hpEq : gPos' = gPos := Pure.nodup_map_getElem_eq
        hInv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hgPos' hgPos (hGid0'.trans hGid0.symm)
      subst gPos'
      have hNextEq : g.nextMeta = g.metaAddr := (hSing rfl).2
      rw [hNextEq]
      simp only [beq_self_eq_true, ↓reduceIte]
      exact as_b27_wp hEnv hsc hReqFit hgPos hInv1 hVa1 hgSc hHead1 hAv0 hActLtLast
        hTbl hLow hMono hPeq hSeq hRel hA
    | cons gid1 rest1 =>
      obtain ⟨hHeadDeq, _, hNextNeSelf, p1, hp1, hGid1, hMa1, _⟩ :=
        sepList_metaSlot_dequeue_multi hInv1 hsc hgPos hRing1 hGid0
      have hEqFalse : (g.metaAddr == g.nextMeta) = false := beq_false_of_ne hNextNeSelf.symm
      simp only [hEqFalse, Bool.false_eq_true, ↓reduceIte]
      -- `B13`: store `g.nextMeta` into `ctx.active[sc]`, rotate ring to `g1`, enter `B14`
      obtain ⟨Fc, hCtxOpen, hCtxClose⟩ :=
        allocCtx_rotateActiveRing (pl.atomAddr malloc_contextAtomId) hInv1 hsc hgPos hRing1 hGid0
      have hActAddr : pl.atomAddr malloc_contextAtomId +
          (BitVec.ofNat 64 sc <<< 3) + 0x50#64 =
          pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc) := by
        have hSh : (BitVec.ofNat 64 sc <<< 3) = BitVec.ofNat 64 (8 * sc) := by
          apply BitVec.eq_of_toNat_eq
          simp [Nat.mod_eq_of_lt (by omega : sc < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 * sc < 2 ^ 64)]; omega
        rw [hSh, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (8 * sc)) 0x50#64, ← BitVec.add_assoc]
      unfold UnlockedHeapInv
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (⌜Pure.MallocngStateInv st1 ∧ X86VaBounds st1⌝ ∗ _)) ?_
      refine X86.pure_sepConj_elim_left fun _ => ?_
      alloc_slot_enter
      repeat wp_erased_pure
      refine X86.Entails.trans (by rw [hCtxOpen]; sep_perm :
        _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
               (AsmCore.leBytes64 (activeRingHead st1 sc)) ∗ _)) ?_
      refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
        (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc))
        (by simp [envGet, List.getD, Option.getD_some, Val.as64, hActAddr])
        (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
      simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, 
        ProofLib.V4.Tactics.val_encodeLE_w64]
      repeat wp_erased_pure
      wp_erased_term
      let st2 := Pure.rotateActiveRingState st1 sc gid0 (gid1 :: rest1)
      have hHeadMasks : ∀ gx ∈ st1.groups, gx.groupId = gid0 → gx.availMask = 0#32 ∧ gx.freedMask ≠ 0#32 := by
        intro gx hgx hgidX
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hgx
        have hEq := Pure.nodup_map_getElem_eq
          hInv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hk hgPos (hgidX.trans hGid0.symm)
        subst hEq; exact ⟨hAv0, hFmNe⟩
      obtain ⟨hInv2, hTbl2Eq, hGrps2⟩ := Pure.rotateActiveRing_inv hInv1 hsc hRing1 hHeadMasks
      have hVa2 : X86VaBounds st2 := x86VaBounds_rotateActiveRing hVa1
      have hExtra2 : AllocatorExtraInv physRem st2 = AllocatorExtraInv physRem st1 :=
        allocatorExtraInv_rotateActiveRing
      have hp1_2 : p1 < st2.groups.length := by rw [hGrps2]; exact hp1
      have hg1Eq : st2.groups[p1]'hp1_2 = st1.groups[p1]'hp1 := by simp [st2, Pure.rotateActiveRingState]
      let g1 := st1.groups[p1]'hp1
      have hg1Mem : g1 ∈ st1.groups := List.getElem_mem hp1
      have hwf1 := hInv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g1 hg1Mem
      have hG1Last : g1.lastIdx < 32 := hwf1.2.2.2.2.2.1
      have hG1ActLe : g1.activeIdx ≤ g1.lastIdx := hwf1.2.2.2.2.2.2.1
      have hG1FmBnd : g1.freedMask.toNat < 2 ^ (g1.lastIdx + 1) :=
        hwf1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      obtain ⟨hG1Av0, hG1FmNe⟩ := activeRing_tail_masks hInv1 hsc hRing1 List.mem_cons_self hg1Mem hGid1
      have hG1Sc : g1.sc = sc := by
        obtain ⟨p1', hp1', hGid1', hg1Sc', _⟩ := find_group_in_ring hInv1 hsc hRing1 (List.mem_cons_of_mem _ List.mem_cons_self)
        have hpEq : p1' = p1 := Pure.nodup_map_getElem_eq
          hInv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp1' hp1 (hGid1'.trans hGid1.symm)
        subst p1'
        exact hg1Sc'
      have hG1Ne0 : g1.groupId ≠ g.groupId := by
        have hLen : sc < st1.activeRings.length := by rw [hInv1.2.2.2.2.2.2.2.1]; exact hsc
        have hGet : st1.activeRings[sc]'hLen = gid0 :: gid1 :: rest1 :=
          Option.some.inj ((List.getElem?_eq_getElem hLen).symm.trans hRing1)
        have hNd := (hInv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 sc hLen).1
        rw [hGet] at hNd
        intro hEq; rw [hGid1, hGid0] at hEq; subst hEq
        exact (List.nodup_cons.mp hNd).1 List.mem_cons_self
      have hG1ActEq : g1.activeIdx = g1.lastIdx := by
        have hNotLt : ¬ (g1.activeIdx < g1.lastIdx) := fun hlt =>
          hG1Ne0 (hUniqAct (by rw [hgSc]; exact hsc) hActLtLast g1 hg1Mem (hG1Sc.trans hgSc.symm) hlt)
        omega
      have hG1MaskNe : (Pure.fullSlotMask32 g1.activeIdx &&& g1.freedMask) ≠ 0#32 := by
        rw [hG1ActEq, fullSlotMask32_and_eq_self hG1Last hG1FmBnd]; exact hG1FmNe
      have hHead2 : activeRingHead st2 sc = (st2.groups[p1]'hp1_2).metaAddr := by
        have hLen : sc < st1.activeRings.length := by rw [hInv1.2.2.2.2.2.2.2.1]; exact hsc
        obtain ⟨p1', hp1', hGid1', _, hFind1'⟩ :=
          find_group_in_ring hInv1 hsc hRing1 (List.mem_cons_of_mem _ List.mem_cons_self)
        have hpEq : p1' = p1 := Pure.nodup_map_getElem_eq
          hInv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp1' hp1 (hGid1'.trans hGid1.symm)
        subst p1'
        dsimp only [activeRingHead, st2, Pure.rotateActiveRingState]
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hLen]
        dsimp only [Option.getD_some]; rw [List.cons_append, List.head?_cons]
        dsimp only; rw [hFind1']; rfl
      have hSetId2 : st2.groups.set p1 { st2.groups[p1]'hp1_2 with activeIdx := (st2.groups[p1]'hp1_2).activeIdx } =
          st2.groups := by
        have hId : ({ st2.groups[p1]'hp1_2 with activeIdx := (st2.groups[p1]'hp1_2).activeIdx } : Pure.GroupDesc) =
            st2.groups[p1]'hp1_2 := by cases st2.groups[p1]'hp1_2; rfl
        rw [hId, List.set_getElem_self]
      have hLow2 : ∀ k, k < sc → st2.activeRings[k]? = st0.activeRings[k]? := fun k hk => by
        dsimp only [st2, Pure.rotateActiveRingState]
        rw [List.getElem?_set_ne (by omega)]; exact hLow k hk
      have hMono2 : Pure.AllocSlotMetaMono st0 st2 := hMono
      have hTarget := as_b14_wp (vg := vg) (cfg := cfg) (onExit := onExit) (mode := mode) (st1 := st2) (gPos := p1) (newActive := (st2.groups[p1]'hp1_2).activeIdx)
        hEnv hsc hReqFit hp1_2 hInv2 hVa2 (by rw [hg1Eq]; exact hG1Sc) hHead2
        (by rw [hg1Eq]; exact hG1Av0) (Nat.le_refl _) (by rw [hg1Eq]; exact hG1ActLe)
        (by rw [hg1Eq]; exact hG1MaskNe) (hTbl2Eq.trans hTbl) hLow2 hMono2 hPeq hSeq
        (AllocSlotPreActRel_rotate hRel (by rw [hInv1.2.2.2.2.2.2.2.1]; exact hsc) hRing1) hA
      dsimp only at hTarget
      rw [hSetId2, hg1Eq, hMa1] at hTarget
      refine X86.Entails.trans ?_ hTarget
      rw [← hCtxClose, hExtra2]
      have hSt2F : st2.groups = st1.groups ∧ st2.secret = st1.secret ∧ st2.metaAreas = st1.metaAreas ∧
          st2.freeMetaRing = st1.freeMetaRing ∧ st2.brkStart = st1.brkStart ∧ st2.brkCur = st1.brkCur :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      rw [hSt2F.1, hSt2F.2.1, hSt2F.2.2.1, hSt2F.2.2.2.1, hSt2F.2.2.2.2.1, hSt2F.2.2.2.2.2]
      sep_perm

/-- `B10 -> (B25 -> (B11 | B26 -> B11) | B11)`: if the head group is completely freed and
    `freeable = true`, rotate to `g.nextMeta` before entering `B11`; otherwise enter `B11` directly. -/
private theorem as_b10_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail physRem slotsRem gid0 gPos : Nat}
    {rest : List Nat} {st0 st1 : Pure.MallocngState} {A : X86.SepProp}
    (hEnv : AllocSlotSymEnv pl envCtx)
    (hsc : sc < 48)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hgPos : gPos < st1.groups.length)
    (hInv1 : Pure.MallocngStateInv st1) (hVa1 : X86VaBounds st1)
    (hRing1 : st1.activeRings[sc]? = some (gid0 :: rest))
    (hGid0 : (st1.groups[gPos]'hgPos).groupId = gid0)
    (hgSc : (st1.groups[gPos]'hgPos).sc = sc)
    (hHead1 : activeRingHead st1 sc = (st1.groups[gPos]'hgPos).metaAddr)
    (hAv0 : (st1.groups[gPos]'hgPos).availMask = 0#32)
    (hFmNe : (st1.groups[gPos]'hgPos).freedMask ≠ 0#32)
    (hTbl : st1.allocTable = st0.allocTable)
    (hLow : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?)
    (hMono : Pure.AllocSlotMetaMono st0 st1)
    (hPeq : physRem = physAvail) (hSeq : slotsRem = slotsAvail)
    (hRel : AllocSlotPreActRel st0 st1)
    (hA : A ⊢ |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab) :
    let g := st1.groups[gPos]'hgPos
    (AllocSlotROData pl ∗ A ∗
     UnlockedHeapInv x86VmResources vg pl physRem slotsRem st1 ∗
     AllocatorExtraInv physRem st1) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 10
        [.int .w64 g.metaAddr, .int .w64 (BitVec.ofNat 64 req),
         .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  intro g
  have hwf := hInv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g (List.getElem_mem hgPos)
  have hLast : g.lastIdx < 32 := hwf.2.2.2.2.2.1
  let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
  have hMetaSplit := sepList_extract MetaSlot st1.groups gPos hgPos
  have hMOpen : MetaSlot g =
      (X86.ptsTo (g.metaAddr + 32#64) .full [flags.truncate 8] ∗
       X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
       X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.nextMeta) ∗
       (X86.ptsTo (g.metaAddr + 32#64 + 1#64) .full ((AsmCore.leBytes64 flags).drop 1) ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr ∗
        X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full g.availMask)) := by
    unfold MetaSlot X86.ptsToU32
    have h32 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS = g.metaAddr + 32#64 := rfl
    have h28 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK = g.metaAddr + 28#64 := rfl
    have h8 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT = g.metaAddr + 8#64 := rfl
    rw [h32, h28, h8, ptsToU64_split_lo8 (g.metaAddr + 32#64) flags]; unfold X86.ptsToU64; sep_perm
  have hUOpen : UnlockedHeapInv x86VmResources vg pl physRem slotsRem st1 =
      (X86.ptsTo (g.metaAddr + 32#64) .full [flags.truncate 8] ∗
       X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
       X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.nextMeta) ∗
       (⌜Pure.MallocngStateInv st1 ∧ X86VaBounds st1⌝ ∗
        AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
        ((X86.ptsTo (g.metaAddr + 32#64 + 1#64) .full ((AsmCore.leBytes64 flags).drop 1) ∗
          X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
          X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr ∗
          X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full g.availMask) ∗
         sepList MetaSlot (st1.groups.take gPos ++ st1.groups.drop (gPos + 1))) ∗
        sepList (GroupAt x86VmResources vg) st1.groups ∗
        sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
        FreeMetaRingSep st1.freeMetaRing ∗
        X86.brkOwn st1.brkStart st1.brkCur ∗
        SlabPool x86VmResources vg physRem slotsRem)) := by
    unfold UnlockedHeapInv; rw [hMetaSplit, hMOpen]; sep_perm
  obtain ⟨_, hFullEq, hFreeBit⟩ :=
    packMetaFlags_lo8_parts (freeable := g.freeable) (sc := g.sc) (mapPages := g.mapPages) hLast
  alloc_slot_enter
  repeat wp_erased_pure
  refine X86.Entails.trans (by rw [hUOpen]; sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 32#64) .full [flags.truncate 8] ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
    (a := g.metaAddr + 32#64) (dq := .full) (bs := [flags.truncate 8])
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
    (a := g.metaAddr + 28#64) (dq := .full) (bs := AsmCore.leBytes32 g.freedMask)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
  repeat wp_erased_pure
  wp_erased_term
  simp only [BitVec.truncate, show (2#32 <<< (((flags.truncate 8).zeroExtend 32).toNat % 32)) - 1#32 =
    Pure.fullSlotMask32 g.lastIdx from hFullEq]
  refine X86.Entails.trans (by rw [hUOpen]; sep_perm :
    _ ⊢ (AllocSlotROData pl ∗ A ∗
         UnlockedHeapInv x86VmResources vg pl physRem slotsRem st1 ∗
         AllocatorExtraInv physRem st1)) ?_
  cases hAllFree : (g.freedMask == Pure.fullSlotMask32 g.lastIdx)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact as_b11_wp hEnv hsc hReqFit hgPos hInv1 hVa1 hRing1 hGid0 hgSc hHead1 hAv0 hFmNe
      hTbl hLow hMono hPeq hSeq hRel hA
  · simp only [↓reduceIte]
    -- `B25`: check `g.freeable` (`bit 5` of `flags.truncate 8`)
    alloc_slot_enter
    repeat wp_erased_pure
    wp_erased_term
    simp only [BitVec.truncate, show (((flags.truncate 8).zeroExtend 64).truncate 32 &&& 0x20#32 == 0#32) =
      !g.freeable from hFreeBit]
    cases hFr : g.freeable
    · simp only [Bool.not_false, ↓reduceIte]
      exact as_b11_wp hEnv hsc hReqFit hgPos hInv1 hVa1 hRing1 hGid0 hgSc hHead1 hAv0 hFmNe
        hTbl hLow hMono hPeq hSeq hRel hA
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      -- `B26`: load `g.nextMeta`, store to `ctx.active[sc]`, rotate ring, load `newHead.freedMask` -> `B11`
      obtain ⟨Fc, hCtxOpen, hCtxClose⟩ :=
        allocCtx_rotateActiveRing (pl.atomAddr malloc_contextAtomId) hInv1 hsc hgPos hRing1 hGid0
      have hActAddr : pl.atomAddr malloc_contextAtomId +
          (BitVec.ofNat 64 sc <<< 3) + 0x50#64 =
          pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc) := by
        have hSh : (BitVec.ofNat 64 sc <<< 3) = BitVec.ofNat 64 (8 * sc) := by
          apply BitVec.eq_of_toNat_eq
          simp [Nat.mod_eq_of_lt (by omega : sc < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 * sc < 2 ^ 64)]; omega
        rw [hSh, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (8 * sc)) 0x50#64, ← BitVec.add_assoc]
      cases rest with
      | nil =>
        -- Singleton ring: `g.nextMeta = g.metaAddr`, rotation is identity on `st1`
        obtain ⟨gid0', rest', gPos', hgPos', hRing', hGid0', _, _, _, hSing, _⟩ :=
          activeRingHead_nonempty_group hInv1 hsc (by rw [hHead1]; exact hwf.2.1)
        have hRingEq : gid0' :: rest' = [gid0] := Option.some.inj (hRing'.symm.trans hRing1)
        obtain ⟨rfl, rfl⟩ := List.cons.inj hRingEq
        have hpEq : gPos' = gPos := Pure.nodup_map_getElem_eq
          hInv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hgPos' hgPos (hGid0'.trans hGid0.symm)
        subst gPos'
        have hNextEq : g.nextMeta = g.metaAddr := (hSing rfl).2
        alloc_slot_enter
        repeat wp_erased_pure
        refine X86.Entails.trans (by rw [hUOpen]; sep_perm :
          _ ⊢ (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.nextMeta) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
          (a := g.metaAddr + 8#64) (dq := .full) (bs := AsmCore.leBytes64 g.nextMeta)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
        repeat wp_erased_pure
        refine X86.Entails.trans (by rw [hCtxOpen]; sep_perm :
          _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
                 (AsmCore.leBytes64 (activeRingHead st1 sc)) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
          (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc))
          (by simp [envGet, List.getD, Option.getD_some, Val.as64, hActAddr])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, 
          ProofLib.V4.Tactics.val_encodeLE_w64]
        repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
          (a := g.metaAddr + 28#64) (dq := .full) (bs := AsmCore.leBytes32 g.freedMask)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64, hNextEq])
          (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
        simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
        repeat wp_erased_pure
        wp_erased_term
        rw [hNextEq]
        refine X86.Entails.trans ?_
          (as_b11_wp hEnv hsc hReqFit hgPos hInv1 hVa1 hRing1 hGid0 hgSc hHead1 hAv0 hFmNe
            hTbl hLow hMono hPeq hSeq hRel hA)
        have hCtxBack : (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
            (AsmCore.leBytes64 g.metaAddr) ∗ Fc) = AllocCtx (pl.atomAddr malloc_contextAtomId) st1 := by
          rw [← hHead1]; exact hCtxOpen.symm
        rw [hUOpen, hNextEq, ← hCtxBack]; sep_perm
      | cons gid1 rest1 =>
        obtain ⟨_, _, hNextNeSelf, p1, hp1, hGid1, hMa1, _⟩ :=
          sepList_metaSlot_dequeue_multi hInv1 hsc hgPos hRing1 hGid0
        let g1 := st1.groups[p1]'hp1
        have hp01 : gPos ≠ p1 := fun h => by
          subst h; exact hNextNeSelf hMa1.symm
        obtain ⟨Fms, hMs2, _⟩ := sepList_extract_two MetaSlot st1.groups gPos p1 hgPos hp1 hp01
        have hM1Open : MetaSlot g1 =
            (X86.ptsTo (g1.metaAddr + 28#64) .full (AsmCore.leBytes32 g1.freedMask) ∗
             (X86.ptsToU64 (g1.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g1.prevMeta ∗
              X86.ptsToU64 (g1.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g1.nextMeta ∗
              X86.ptsToU64 (g1.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g1.groupAddr ∗
              X86.ptsToU32 (g1.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full g1.availMask ∗
              X86.ptsToU64 (g1.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
                (Pure.packMetaFlags g1.lastIdx g1.freeable g1.sc g1.mapPages))) := by
          unfold MetaSlot X86.ptsToU32
          have h28 : g1.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK = g1.metaAddr + 28#64 := rfl
          rw [h28]; sep_perm
        have hM0Next : MetaSlot g =
            (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.nextMeta) ∗
             (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
              X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr ∗
              X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full g.availMask ∗
              X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full g.freedMask ∗
              X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
                (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages))) := by
          unfold MetaSlot X86.ptsToU64
          have h8 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT = g.metaAddr + 8#64 := rfl
          rw [h8]; sep_perm
        unfold UnlockedHeapInv
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (⌜Pure.MallocngStateInv st1 ∧ X86VaBounds st1⌝ ∗ _)) ?_
        refine X86.pure_sepConj_elim_left fun _ => ?_
        alloc_slot_enter
        repeat wp_erased_pure
        refine X86.Entails.trans (by rw [hMs2, hM0Next, hM1Open, hCtxOpen]; sep_perm :
          _ ⊢ (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.nextMeta) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
          (a := g.metaAddr + 8#64) (dq := .full) (bs := AsmCore.leBytes64 g.nextMeta)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
        repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
                 (AsmCore.leBytes64 (activeRingHead st1 sc)) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
          (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc))
          (by simp [envGet, List.getD, Option.getD_some, Val.as64, hActAddr])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, 
          ProofLib.V4.Tactics.val_encodeLE_w64]
        repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (g1.metaAddr + 28#64) .full (AsmCore.leBytes32 g1.freedMask) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
          (a := g1.metaAddr + 28#64) (dq := .full) (bs := AsmCore.leBytes32 g1.freedMask)
          (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                Option.getD_some, Val.as64, g1]
              try rw [hMa1]
              try rw [← hMa1])
          (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
        simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
        repeat wp_erased_pure
        wp_erased_term
        let st2 := Pure.rotateActiveRingState st1 sc gid0 (gid1 :: rest1)
        have hHeadMasks : ∀ gx ∈ st1.groups, gx.groupId = gid0 → gx.availMask = 0#32 ∧ gx.freedMask ≠ 0#32 := by
          intro gx hgx hgidX
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hgx
          have hEq := Pure.nodup_map_getElem_eq
            hInv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hk hgPos (hgidX.trans hGid0.symm)
          subst hEq; exact ⟨hAv0, hFmNe⟩
        obtain ⟨hInv2, hTbl2Eq, hGrps2⟩ := Pure.rotateActiveRing_inv hInv1 hsc hRing1 hHeadMasks
        have hVa2 : X86VaBounds st2 := x86VaBounds_rotateActiveRing hVa1
        have hExtra2 : AllocatorExtraInv physRem st2 = AllocatorExtraInv physRem st1 :=
          allocatorExtraInv_rotateActiveRing
        have hp1_2 : p1 < st2.groups.length := by rw [hGrps2]; exact hp1
        have hg1Eq : st2.groups[p1]'hp1_2 = g1 := by simp [st2, Pure.rotateActiveRingState, g1]
        have hLen : sc < st1.activeRings.length := by rw [hInv1.2.2.2.2.2.2.2.1]; exact hsc
        have hRing2 : st2.activeRings[sc]? = some (gid1 :: (rest1 ++ [gid0])) := by
          dsimp only [st2, Pure.rotateActiveRingState]
          rw [List.getElem?_set_self hLen]; rfl
        obtain ⟨hG1Av0, hG1FmNe⟩ :=
          activeRing_tail_masks hInv1 hsc hRing1 List.mem_cons_self (List.getElem_mem hp1) hGid1
        obtain ⟨p1', hp1', hGid1', hG1Sc', hFind1'⟩ :=
          find_group_in_ring hInv1 hsc hRing1 (List.mem_cons_of_mem _ List.mem_cons_self)
        have hpEq' : p1' = p1 := Pure.nodup_map_getElem_eq
          hInv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp1' hp1 (hGid1'.trans hGid1.symm)
        subst p1'
        have hHead2 : activeRingHead st2 sc = (st2.groups[p1]'hp1_2).metaAddr := by
          dsimp only [activeRingHead, st2, Pure.rotateActiveRingState]
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hLen]
          dsimp only [Option.getD_some]; rw [List.cons_append, List.head?_cons]
          dsimp only; rw [hFind1']; rfl
        have hLow2 : ∀ k, k < sc → st2.activeRings[k]? = st0.activeRings[k]? := fun k hk => by
          dsimp only [st2, Pure.rotateActiveRingState]
          rw [List.getElem?_set_ne (by omega)]; exact hLow k hk
        have hTarget := as_b11_wp (vg := vg) (cfg := cfg) (onExit := onExit) (mode := mode) (st1 := st2) (gid0 := gid1) (gPos := p1) (rest := rest1 ++ [gid0])
          hEnv hsc hReqFit hp1_2 hInv2 hVa2 hRing2 (by rw [hg1Eq]; exact hGid1)
          (by rw [hg1Eq]; exact hG1Sc') hHead2 (by rw [hg1Eq]; exact hG1Av0)
          (by rw [hg1Eq]; exact hG1FmNe) (hTbl2Eq.trans hTbl) hLow2 hMono hPeq hSeq
          (AllocSlotPreActRel_rotate hRel hLen hRing1) hA
        dsimp only at hTarget
        rw [hg1Eq] at hTarget
        dsimp only [g1] at hTarget
        rw [hMa1] at hTarget
        refine X86.Entails.trans ?_ hTarget
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (⌜Pure.MallocngStateInv st1 ∧ X86VaBounds st1⌝ ∗ _)) ?_
        refine X86.pure_sepConj_elim_left fun _ => ?_
        unfold UnlockedHeapInv
        rw [← hCtxClose, hExtra2]
        have hSt2F : st2.groups = st1.groups ∧ st2.secret = st1.secret ∧ st2.metaAreas = st1.metaAreas ∧
            st2.freeMetaRing = st1.freeMetaRing ∧ st2.brkStart = st1.brkStart ∧ st2.brkCur = st1.brkCur :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        rw [hSt2F.1, hSt2F.2.1, hSt2F.2.2.1, hSt2F.2.2.2.1, hSt2F.2.2.2.2.1, hSt2F.2.2.2.2.2,
          hMs2, hM0Next, hM1Open]
        refine X86.Entails.trans ?_
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _
            (X86.pure_sepConj_intro_left ⟨hInv2, hVa2⟩ X86.Entails.rfl))))
        sep_perm

/-- `B1 -> (B34 | B2 -> (B9 -> B10 | B3 -> (B8 | B4 -> (B7 | B5)) -> B5 -> (B10 | B6 -> B20)))`:
    non-empty active ring (`activeRingHead st0 sc ≠ 0`). Either pops directly (`B34`), activates
    a group in the ring (`B10`), or dequeues the empty singleton head and invokes `hToB20`. -/
public theorem as_b1_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail : Nat}
    {st0 : Pure.MallocngState} {p3 p4 : Val} {A : X86.SepProp}
    (hEnv : AllocSlotSymEnv pl envCtx)
    (hsc : sc < 48)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hInv0 : Pure.MallocngStateInv st0) (hVa0 : X86VaBounds st0)
    (hHeadNe : activeRingHead st0 sc ≠ 0#64)
    (hA : A ⊢ |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab)
    (hToB20 : ∀ (st1 : Pure.MallocngState) (v0 v1 v3 v4 : Val),
      Pure.MallocngStateInv st1 → X86VaBounds st1 →
      st1.activeRings[sc]? = some [] →
      st1.allocTable = st0.allocTable →
      (∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?) →
      Pure.AllocSlotMetaMono st0 st1 →
      st1.initDone = st0.initDone →
      st1.availMetaCount = st0.availMetaCount →
      st1.freeMetaRing = st0.freeMetaRing →
      AllocSlotEmptyRingRel st0 st1 →
      (AllocSlotROData pl ∗ A ∗
       UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st1 ∗
       AllocatorExtraInv physAvail st1) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
          (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
          (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
          onExit 20
          [v0, v1, .int .w64 (BitVec.ofNat 64 req), v3, v4,
           .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
           .int .w64 (pl.atomAddr malloc_contextAtomId)]) :
    (AllocSlotROData pl ∗ A ∗
     UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st0 ∗
     AllocatorExtraInv physAvail st0) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 1
        [.int .w64 (BitVec.ofNat 64 (sc + 10)),
         .int .w64 (activeRingHead st0 sc),
         .int .w64 (BitVec.ofNat 64 req), p3, p4,
         .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  obtain ⟨gid0, rest, gPos, hgPos, hRing0, hGid0, hgSc, hHead0, hMaNz, hSing, _⟩ :=
    activeRingHead_nonempty_group hInv0 hsc hHeadNe
  let g := st0.groups[gPos]'hgPos
  have hRel0 : AllocSlotPreActRel st0 st0 := AllocSlotPreActRel_refl st0
  have hMono0 : Pure.AllocSlotMetaMono st0 st0 := Pure.AllocSlotMetaMono.refl st0
  have hMetaSplit := sepList_extract MetaSlot st0.groups gPos hgPos
  have hMOpen : MetaSlot g =
      (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
       X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
       X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.nextMeta) ∗
       X86.ptsTo (g.metaAddr + 0#64) .full (AsmCore.leBytes64 g.prevMeta) ∗
       (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
          (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages))) := by
    unfold MetaSlot X86.ptsToU64 X86.ptsToU32
    change (X86.ptsTo (g.metaAddr + 0#64) .full _ ∗ X86.ptsTo (g.metaAddr + 8#64) .full _ ∗
      _ ∗ X86.ptsTo (g.metaAddr + 24#64) .full _ ∗ X86.ptsTo (g.metaAddr + 28#64) .full _ ∗ _) = _
    sep_perm
  have hUOpen : UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st0 =
      (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
       X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
       X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.nextMeta) ∗
       X86.ptsTo (g.metaAddr + 0#64) .full (AsmCore.leBytes64 g.prevMeta) ∗
       (⌜Pure.MallocngStateInv st0 ∧ X86VaBounds st0⌝ ∗
        AllocCtx (pl.atomAddr malloc_contextAtomId) st0 ∗
        ((X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr ∗
          X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
            (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages)) ∗
         sepList MetaSlot (st0.groups.take gPos ++ st0.groups.drop (gPos + 1))) ∗
        sepList (GroupAt x86VmResources vg) st0.groups ∗
        sepList (MetaAreaAt x86VmResources vg st0.secret) st0.metaAreas ∗
        FreeMetaRingSep st0.freeMetaRing ∗
        X86.brkOwn st0.brkStart st0.brkCur ∗
        SlabPool x86VmResources vg physAvail slotsAvail)) := by
    unfold UnlockedHeapInv; rw [hMetaSplit, hMOpen]; sep_perm
  -- `B1`: load `g.availMask` (`m+24`)
  rw [show activeRingHead st0 sc = g.metaAddr from hHead0.symm]
  alloc_slot_enter
  repeat wp_erased_pure
  refine X86.Entails.trans (by rw [hUOpen]; sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
    (a := g.metaAddr + 24#64) (dq := .full) (bs := AsmCore.leBytes32 g.availMask)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
  repeat wp_erased_pure
  wp_erased_term
  by_cases hAv : g.availMask ≠ 0#32
  · have hAvTrue : (g.availMask != 0#32) = true := by simp [hAv]
    simp only [hAvTrue, ↓reduceIte]
    have hStr : Pure.sizeClassStride sc ≤ g.stride :=
      group_stride_ge_of_mask_ne hInv0 (List.getElem_mem hgPos) hsc hgSc (Or.inl hAv)
    have hOk0 : Pure.AllocSlotPostOk sc req st0 gPos :=
      Pure.AllocSlotPostOk.of_inv hInv0 hgPos hgSc hAv (Nat.le_trans hReqFit hStr)
    refine X86.Entails.trans (by
      change (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗ _) ⊢ _
      rw [hUOpen]; sep_perm :
      _ ⊢ (AllocSlotROData pl ∗ A ∗
           UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st0 ∗
           AllocatorExtraInv physAvail st0)) ?_
    exact as_b34_wp hEnv hgPos hInv0 hVa0 hAv hOk0 hHead0.symm rfl (fun _ _ => rfl) hMono0
      (AllocSlotModePost_of_preActRel mode sc req hRel0) hA
  · have hAv0 : g.availMask = 0#32 := Classical.not_not.mp hAv
    have hAvFalse : (g.availMask != 0#32) = false := by simp [hAv0]
    simp only [hAvFalse, Bool.false_eq_true, ↓reduceIte]
    -- `B2`: load `g.freedMask` (`m+28`) and `g.nextMeta` (`m+8`)
    alloc_slot_enter
    repeat wp_erased_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
      (a := g.metaAddr + 28#64) (dq := .full) (bs := AsmCore.leBytes32 g.freedMask)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64])
      (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
    repeat wp_erased_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.nextMeta) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
      (a := g.metaAddr + 8#64) (dq := .full) (bs := AsmCore.leBytes64 g.nextMeta)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64])
      (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
    repeat wp_erased_pure
    wp_erased_term
    have hActAddr10 : pl.atomAddr malloc_contextAtomId +
        (BitVec.ofNat 64 (sc + 10) <<< 3) =
        pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc) := by
      have hSh : (BitVec.ofNat 64 (sc + 10) <<< 3) =
          BitVec.ofNat 64 (80 + 8 * sc) := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mod_eq_of_lt (by omega : sc + 10 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 80 + 8 * sc < 2 ^ 64)]; omega
      rw [hSh, BitVec.ofNat_add, BitVec.add_assoc]
    have hActAddr50 : pl.atomAddr malloc_contextAtomId +
        (BitVec.ofNat 64 sc <<< 3) + 0x50#64 =
        pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc) := by
      have hSh : (BitVec.ofNat 64 sc <<< 3) = BitVec.ofNat 64 (8 * sc) := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mod_eq_of_lt (by omega : sc < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 * sc < 2 ^ 64)]; omega
      rw [hSh, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (8 * sc)) 0x50#64, ← BitVec.add_assoc]
    by_cases hFm : g.freedMask ≠ 0#32
    · have hFmTrue : (g.freedMask != 0#32) = true := by simp [hFm]
      simp only [hFmTrue, ↓reduceIte]
      -- `B9`: store `g.nextMeta` into `ctx.active[sc]`, rotate ring -> `B10`
      obtain ⟨Fc, hCtxOpen, hCtxClose⟩ :=
        allocCtx_rotateActiveRing (pl.atomAddr malloc_contextAtomId) hInv0 hsc hgPos hRing0 hGid0
      alloc_slot_enter
      repeat wp_erased_pure
      refine X86.Entails.trans (by rw [hCtxOpen]; sep_perm :
        _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
               (AsmCore.leBytes64 (activeRingHead st0 sc)) ∗ _)) ?_
      refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
        (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc))
        (by simp [envGet, List.getD, Option.getD_some, Val.as64, hActAddr10])
        (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
      simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, 
        ProofLib.V4.Tactics.val_encodeLE_w64]
      repeat wp_erased_pure
      wp_erased_term
      cases rest with
      | nil =>
        have hNextEq : g.nextMeta = g.metaAddr := (hSing rfl).2
        rw [hNextEq] at hUOpen ⊢
        refine X86.Entails.trans ?_
          (as_b10_wp hEnv hsc hReqFit hgPos hInv0 hVa0 hRing0 hGid0 hgSc hHead0.symm hAv0 hFm
            rfl (fun _ _ => rfl) hMono0 rfl rfl hRel0 hA)
        have hCtxBack : (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
            (AsmCore.leBytes64 g.metaAddr) ∗ Fc) = AllocCtx (pl.atomAddr malloc_contextAtomId) st0 := by
          rw [hHead0]; exact hCtxOpen.symm
        change (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
          (AsmCore.leBytes64 g.metaAddr) ∗ _) ⊢ _
        rw [hUOpen, ← hCtxBack]; sep_perm
      | cons gid1 rest1 =>
        obtain ⟨_, _, _, p1, hp1, hGid1, hMa1, _⟩ :=
          sepList_metaSlot_dequeue_multi hInv0 hsc hgPos hRing0 hGid0
        let st1 := Pure.rotateActiveRingState st0 sc gid0 (gid1 :: rest1)
        have hHeadMasks : ∀ gx ∈ st0.groups, gx.groupId = gid0 → gx.availMask = 0#32 ∧ gx.freedMask ≠ 0#32 := by
          intro gx hgx hgidX
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hgx
          have hEq := Pure.nodup_map_getElem_eq
            hInv0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hk hgPos (hgidX.trans hGid0.symm)
          subst hEq; exact ⟨hAv0, hFm⟩
        obtain ⟨hInv1, hTbl1, hGrps1⟩ := Pure.rotateActiveRing_inv hInv0 hsc hRing0 hHeadMasks
        have hVa1 : X86VaBounds st1 := x86VaBounds_rotateActiveRing hVa0
        have hExtra1 : AllocatorExtraInv physAvail st1 = AllocatorExtraInv physAvail st0 :=
          allocatorExtraInv_rotateActiveRing
        have hp1_1 : p1 < st1.groups.length := by rw [hGrps1]; exact hp1
        have hg1Eq : st1.groups[p1]'hp1_1 = st0.groups[p1]'hp1 := rfl
        have hLen : sc < st0.activeRings.length := by rw [hInv0.2.2.2.2.2.2.2.1]; exact hsc
        have hRing1 : st1.activeRings[sc]? = some (gid1 :: (rest1 ++ [gid0])) := by
          dsimp only [st1, Pure.rotateActiveRingState]; rw [List.getElem?_set_self hLen]; rfl
        obtain ⟨hG1Av0, hG1FmNe⟩ :=
          activeRing_tail_masks hInv0 hsc hRing0 List.mem_cons_self (List.getElem_mem hp1) hGid1
        obtain ⟨p1', hp1', hGid1', hG1Sc', hFind1'⟩ :=
          find_group_in_ring hInv0 hsc hRing0 (List.mem_cons_of_mem _ List.mem_cons_self)
        have hpEq' : p1' = p1 := Pure.nodup_map_getElem_eq
          hInv0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp1' hp1 (hGid1'.trans hGid1.symm)
        subst p1'
        have hHead1 : activeRingHead st1 sc = (st1.groups[p1]'hp1_1).metaAddr := by
          dsimp only [activeRingHead, st1, Pure.rotateActiveRingState]
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hLen]
          dsimp only [Option.getD_some]; rw [List.cons_append, List.head?_cons]
          dsimp only; rw [hFind1']; rfl
        have hLow1 : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]? := fun k hk => by
          dsimp only [st1, Pure.rotateActiveRingState]; rw [List.getElem?_set_ne (by omega)]
        have hTarget := as_b10_wp (vg := vg) (cfg := cfg) (onExit := onExit) (mode := mode) (physAvail := physAvail) (slotsAvail := slotsAvail) (st1 := st1) (gid0 := gid1) (gPos := p1) (rest := rest1 ++ [gid0])
          hEnv hsc hReqFit hp1_1 hInv1 hVa1 hRing1 (by rw [hg1Eq]; exact hGid1)
          (by rw [hg1Eq]; exact hG1Sc') hHead1 (by rw [hg1Eq]; exact hG1Av0)
          (by rw [hg1Eq]; exact hG1FmNe) hTbl1 hLow1 hMono0 rfl rfl
          (AllocSlotPreActRel_rotate hRel0 hLen hRing0) hA
        dsimp only at hTarget
        rw [hg1Eq, hMa1] at hTarget
        refine X86.Entails.trans ?_ hTarget
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (⌜Pure.MallocngStateInv st0 ∧ X86VaBounds st0⌝ ∗ _)) ?_
        refine X86.pure_sepConj_elim_left fun _ => ?_
        unfold UnlockedHeapInv
        rw [← hCtxClose, hExtra1]
        have hSt1F : st1.groups = st0.groups ∧ st1.secret = st0.secret ∧ st1.metaAreas = st0.metaAreas ∧
            st1.freeMetaRing = st0.freeMetaRing ∧ st1.brkStart = st0.brkStart ∧ st1.brkCur = st0.brkCur :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        rw [hSt1F.1, hSt1F.2.1, hSt1F.2.2.1, hSt1F.2.2.2.1, hSt1F.2.2.2.2.1, hSt1F.2.2.2.2.2,
          hMetaSplit, hMOpen, BitVec.add_zero]
        refine X86.Entails.trans ?_
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _
            (X86.pure_sepConj_intro_left ⟨hInv1, hVa1⟩ X86.Entails.rfl))))
        sep_perm
    · have hFm0 : g.freedMask = 0#32 := Classical.not_not.mp hFm
      have hFmFalse : (g.freedMask != 0#32) = false := by simp [hFm0]
      simp only [hFmFalse, Bool.false_eq_true, ↓reduceIte]
      -- `B3`: compare `g.metaAddr == g.nextMeta`
      alloc_slot_enter
      repeat wp_erased_pure
      wp_erased_term
      have hEmptyHead : ∀ gx ∈ st0.groups, gx.groupId = gid0 → gx.availMask = 0#32 ∧ gx.freedMask = 0#32 := by
        intro gx hgx hgidX
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hgx
        have hEq := Pure.nodup_map_getElem_eq
          hInv0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hk hgPos (hgidX.trans hGid0.symm)
        subst hEq; exact ⟨hAv0, hFm0⟩
      have hLen : sc < st0.activeRings.length := by rw [hInv0.2.2.2.2.2.2.2.1]; exact hsc
      cases rest with
      | nil =>
        -- Singleton empty head: `B3 -> B8 -> B5 -> B6 -> B20`
        have hNextEq : g.nextMeta = g.metaAddr := (hSing rfl).2
        rw [hNextEq]
        simp only [beq_self_eq_true, ↓reduceIte]
        let st1 := Pure.dequeueEmptyHeadState st0 sc gid0 []
        obtain ⟨hInv1, hTbl1⟩ := Pure.dequeueEmptyHead_inv hInv0 hsc hRing0 hEmptyHead
        have hVa1 : X86VaBounds st1 := x86VaBounds_dequeueEmptyHead hVa0
        have hExtra1 : AllocatorExtraInv physAvail st1 = AllocatorExtraInv physAvail st0 :=
          allocatorExtraInv_dequeueEmptyHead
        obtain ⟨Fc, hCtxOpen, hCtxClose⟩ :=
          allocCtx_dequeueEmptyHead (pl.atomAddr malloc_contextAtomId) st0 (gid0 := gid0) (rest := []) hsc
        obtain ⟨Fm, hMsOld, hMsNew⟩ := sepList_metaSlot_dequeue_singleton hInv0 (sc := sc) hgPos hGid0
        have hHead1Zero : activeRingHead st1 sc = 0#64 := by
          unfold activeRingHead st1 Pure.dequeueEmptyHeadState
          simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hLen]
        -- `B8`: store `0#64` to `ctx.active[sc]` -> `B5`
        alloc_slot_enter
        repeat wp_erased_pure
        refine X86.Entails.trans (by rw [hCtxOpen]; sep_perm :
          _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
                 (AsmCore.leBytes64 (activeRingHead st0 sc)) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
          (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc))
          (by simp [envGet, List.getD, Option.getD_some, Val.as64, hActAddr10])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [envGet, List.getD, List.getElem?_cons_zero, 
          Option.getD_some, 
          ProofLib.V4.Tactics.val_encodeLE_w64]
        repeat wp_erased_pure
        wp_erased_term
        -- `B5`: zero `g->next`, zero `g->prev`, reload `ctx.active[sc]` (`= 0`) -> `B6 -> B20`
        alloc_slot_enter
        repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.metaAddr) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
          (a := g.metaAddr + 8#64)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [envGet, List.getD, List.getElem?_cons_zero, 
          Option.getD_some, 
          ProofLib.V4.Tactics.val_encodeLE_w64]
        repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (g.metaAddr + 0#64) .full (AsmCore.leBytes64 g.prevMeta) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
          (a := g.metaAddr + 0#64)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [envGet, List.getD, List.getElem?_cons_zero, 
          Option.getD_some, 
          ProofLib.V4.Tactics.val_encodeLE_w64]
        repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
                 (AsmCore.leBytes64 0#64) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
          (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) (dq := .full)
          (bs := AsmCore.leBytes64 0#64)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64, hActAddr50])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
        repeat wp_erased_pure
        wp_erased_term
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        -- `B6 -> B20`
        alloc_slot_enter
        wp_erased_term
        have hRing1 : st1.activeRings[sc]? = some [] := by
          dsimp only [st1, Pure.dequeueEmptyHeadState]; rw [List.getElem?_set_self hLen]
        have hLow1 : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]? := fun k hk => by
          dsimp only [st1, Pure.dequeueEmptyHeadState]; rw [List.getElem?_set_ne (by omega)]
        have hMono1 : Pure.AllocSlotMetaMono st0 st1 :=
          fun ma h => ⟨ma, h, rfl, Nat.le_refl _⟩
        have hEmpty1 : AllocSlotEmptyRingRel st0 st1 := by
          have hR := hRing0; rw [← hGid0] at hR
          have hE := AllocSlotEmptyRingRel_dequeueEmptyHead hInv0 hsc hgPos hR hAv0 hFm0
          simpa [st1, hGid0] using hE
        refine X86.Entails.trans ?_
          (hToB20 st1 _ _ _ _ hInv1 hVa1 hRing1 hTbl1 hLow1 hMono1 rfl rfl rfl hEmpty1)
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (⌜Pure.MallocngStateInv st0 ∧ X86VaBounds st0⌝ ∗ _)) ?_
        refine X86.pure_sepConj_elim_left fun _ => ?_
        have hM0Deq :
            (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
             X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
             X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 0#64) ∗
             X86.ptsTo (g.metaAddr + 0#64) .full (AsmCore.leBytes64 0#64) ∗
             (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr ∗
              X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
                (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages))) =
            MetaSlot { g with prevMeta := 0#64, nextMeta := 0#64 } := by
          unfold MetaSlot X86.ptsToU64 X86.ptsToU32
          change _ = (X86.ptsTo (g.metaAddr + 0#64) .full _ ∗ X86.ptsTo (g.metaAddr + 8#64) .full _ ∗
            _ ∗ X86.ptsTo (g.metaAddr + 24#64) .full _ ∗ X86.ptsTo (g.metaAddr + 28#64) .full _ ∗ _)
          sep_perm
        have hGrpEq1 : sepList (GroupAt x86VmResources vg) st1.groups =
            sepList (GroupAt x86VmResources vg) st0.groups := by
          have hMap : st1.groups.map (GroupAt x86VmResources vg) =
              st0.groups.map (GroupAt x86VmResources vg) := by
            simp only [st1, Pure.dequeueEmptyHeadState, List.map_map]
            congr 1; funext x; dsimp only [Function.comp_apply, Pure.dequeueGroupMap]
            by_cases hEq : (x.groupId == gid0) = true
            · simp only [hEq, ↓reduceIte]; rfl
            · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
              cases ([] : List Nat).idxOf? x.groupId <;> rfl
          clear hMsOld hMsNew hCtxOpen hCtxClose hUOpen
          have hSepMap : ∀ (l1 l2 : List Pure.GroupDesc),
              l1.map (GroupAt x86VmResources vg) = l2.map (GroupAt x86VmResources vg) →
              sepList (GroupAt x86VmResources vg) l1 = sepList (GroupAt x86VmResources vg) l2 := by
            intro l1; induction l1 with
            | nil => intro l2 h; cases l2 <;> simp_all
            | cons a xs ih =>
              intro l2 h; cases l2 with
              | nil => simp at h
              | cons b bs =>
                simp only [List.map_cons, List.cons.injEq] at h
                simp only [sepList_cons, h.1, ih bs h.2]
          exact hSepMap _ _ hMap
        have hMs1 : (MetaSlot { g with prevMeta := 0#64, nextMeta := 0#64 } ∗
            sepList MetaSlot (st0.groups.take gPos ++ st0.groups.drop (gPos + 1))) =
            sepList MetaSlot st1.groups := by
          have hMap : st1.groups = st0.groups.set gPos { g with prevMeta := 0#64, nextMeta := 0#64 } := by
            have hGidNd := hInv0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            apply List.ext_getElem (by simp [st1, Pure.dequeueEmptyHeadState])
            intro i hi1 _
            have hi : i < st0.groups.length := by simpa [st1, Pure.dequeueEmptyHeadState] using hi1
            simp only [st1, Pure.dequeueEmptyHeadState, List.getElem_map, List.getElem_set]
            unfold Pure.dequeueGroupMap
            by_cases hij : gPos = i
            · subst hij; simp [hGid0, g]
            · have hNe : (st0.groups[i]'hi).groupId ≠ gid0 := fun h =>
                hij (Pure.nodup_map_getElem_eq hGidNd hgPos hi (hGid0.trans h.symm))
              simp [hij, beq_false_of_ne hNe]
          rw [hMap, ← sepList_set MetaSlot st0.groups gPos hgPos]
        unfold UnlockedHeapInv
        rw [hHead1Zero] at hCtxClose
        rw [hExtra1, hGrpEq1]
        have hSt1F : st1.secret = st0.secret ∧ st1.metaAreas = st0.metaAreas ∧
            st1.freeMetaRing = st0.freeMetaRing ∧ st1.brkStart = st0.brkStart ∧ st1.brkCur = st0.brkCur :=
          ⟨rfl, rfl, rfl, rfl, rfl⟩
        rw [hSt1F.1, hSt1F.2.1, hSt1F.2.2.1, hSt1F.2.2.2.1, hSt1F.2.2.2.2]
        refine X86.Entails.trans (by
          change (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
            (AsmCore.leBytes64 0#64) ∗ _) ⊢ _
          rw [← hCtxClose, ← hMs1, ← hM0Deq]; sep_perm :
          _ ⊢ (AllocSlotROData pl ∗ A ∗
               ((AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
                 sepList MetaSlot st1.groups ∗
                 sepList (GroupAt x86VmResources vg) st0.groups ∗
                 sepList (MetaAreaAt x86VmResources vg st0.secret) st0.metaAreas ∗
                 FreeMetaRingSep st0.freeMetaRing ∗
                 X86.brkOwn st0.brkStart st0.brkCur ∗
                 SlabPool x86VmResources vg physAvail slotsAvail) ∗
                AllocatorExtraInv physAvail st0))) ?_
        refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ ?_))
        exact X86.pure_sepConj_intro_left ⟨hInv1, hVa1⟩ X86.Entails.rfl
      | cons gid1 rest1 =>
        -- Multi-node empty head: `B3 -> B4 -> B7 -> B5 -> B10`
        obtain ⟨hHead1Eq, hNextNz, hNextNeSelf, p1, hp1, hGid1, hMa1, hCases⟩ :=
          sepList_metaSlot_dequeue_multi hInv0 hsc hgPos hRing0 hGid0
        have hEqFalse : (g.metaAddr == g.nextMeta) = false := beq_false_of_ne hNextNeSelf.symm
        simp only [hEqFalse, Bool.false_eq_true, ↓reduceIte]
        let st1 := Pure.dequeueEmptyHeadState st0 sc gid0 (gid1 :: rest1)
        obtain ⟨hInv1, hTbl1⟩ := Pure.dequeueEmptyHead_inv hInv0 hsc hRing0 hEmptyHead
        have hGrpsLen1 : st1.groups.length = st0.groups.length := by
          simp [st1, Pure.dequeueEmptyHeadState]
        have hVa1 : X86VaBounds st1 := x86VaBounds_dequeueEmptyHead hVa0
        have hExtra1 : AllocatorExtraInv physAvail st1 = AllocatorExtraInv physAvail st0 :=
          allocatorExtraInv_dequeueEmptyHead
        obtain ⟨Fc, hCtxOpen, hCtxClose⟩ :=
          allocCtx_dequeueEmptyHead (pl.atomAddr malloc_contextAtomId) st0 (gid0 := gid0)
            (rest := gid1 :: rest1) hsc
        have hGrpEq1 : sepList (GroupAt x86VmResources vg) st1.groups =
            sepList (GroupAt x86VmResources vg) st0.groups := by
          have hMap : st1.groups.map (GroupAt x86VmResources vg) =
              st0.groups.map (GroupAt x86VmResources vg) := by
            simp only [st1, Pure.dequeueEmptyHeadState, List.map_map]
            congr 1; funext x; dsimp only [Function.comp_apply, Pure.dequeueGroupMap]
            by_cases hEq : (x.groupId == gid0) = true
            · simp only [hEq, ↓reduceIte]; rfl
            · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
              cases (gid1 :: rest1).idxOf? x.groupId <;> rfl
          have hSepMap : ∀ (l1 l2 : List Pure.GroupDesc),
              l1.map (GroupAt x86VmResources vg) = l2.map (GroupAt x86VmResources vg) →
              sepList (GroupAt x86VmResources vg) l1 = sepList (GroupAt x86VmResources vg) l2 := by
            intro l1; induction l1 with
            | nil => intro l2 h; cases l2 <;> simp_all
            | cons a xs ih =>
              intro l2 h; cases l2 with
              | nil => simp at h
              | cons b bs =>
                simp only [List.map_cons, List.cons.injEq] at h
                simp only [sepList_cons, h.1, ih bs h.2]
          exact hSepMap _ _ hMap
        have hp1_1 : p1 < st1.groups.length := by
          simp [st1, Pure.dequeueEmptyHeadState, hp1]
        have hG1Orig : st1.groups[p1]'hp1_1 =
            Pure.dequeueGroupMap gid0
              ((gid1 :: rest1).map fun gid =>
                match st0.groups.find? (fun x => x.groupId == gid) with
                | some x => x.metaAddr | none => 0#64)
              (gid1 :: rest1) (st0.groups[p1]'hp1) :=
          List.getElem_map _
        have hG1Id : (st1.groups[p1]'hp1_1).groupId = gid1 := by
          rw [hG1Orig]; unfold Pure.dequeueGroupMap
          split
          · exact hGid1
          · cases (gid1 :: rest1).idxOf? (st0.groups[p1]'hp1).groupId <;> exact hGid1
        have hG1Meta : (st1.groups[p1]'hp1_1).metaAddr = g.nextMeta := by
          rw [hG1Orig]; unfold Pure.dequeueGroupMap
          split
          · exact hMa1
          · cases (gid1 :: rest1).idxOf? (st0.groups[p1]'hp1).groupId <;> exact hMa1
        have hG1Sc : (st1.groups[p1]'hp1_1).sc = sc := by
          obtain ⟨p1', hp1', hGid1', hSc1', _⟩ :=
            find_group_in_ring hInv0 hsc hRing0 (List.mem_cons_of_mem _ List.mem_cons_self)
          have hpEq' : p1' = p1 := Pure.nodup_map_getElem_eq
            hInv0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp1' hp1 (hGid1'.trans hGid1.symm)
          subst p1'
          rw [hG1Orig]; unfold Pure.dequeueGroupMap
          split
          · exact hSc1'
          · cases (gid1 :: rest1).idxOf? (st0.groups[p1]'hp1).groupId <;> exact hSc1'
        obtain ⟨hG1Av0, hG1FmNe⟩ :=
          activeRing_tail_masks hInv0 hsc hRing0 List.mem_cons_self (List.getElem_mem hp1) hGid1
        have hG1Masks : (st1.groups[p1]'hp1_1).availMask = 0#32 ∧ (st1.groups[p1]'hp1_1).freedMask ≠ 0#32 := by
          rw [hG1Orig]; unfold Pure.dequeueGroupMap
          split
          · exact ⟨hG1Av0, hG1FmNe⟩
          · cases (gid1 :: rest1).idxOf? (st0.groups[p1]'hp1).groupId <;> exact ⟨hG1Av0, hG1FmNe⟩
        have hRing1 : st1.activeRings[sc]? = some (gid1 :: rest1) := by
          dsimp only [st1, Pure.dequeueEmptyHeadState]; rw [List.getElem?_set_self hLen]
        have hLow1 : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]? := fun k hk => by
          dsimp only [st1, Pure.dequeueEmptyHeadState]; rw [List.getElem?_set_ne (by omega)]
        have hMono1 : Pure.AllocSlotMetaMono st0 st1 :=
          fun ma h => ⟨ma, h, rfl, Nat.le_refl _⟩
        -- Repack `UnlockedHeapInv` back to clean form first, then open 2-node or 3-node `MetaSlot`s
        refine X86.Entails.trans (by
          change (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.nextMeta) ∗ _) ⊢ _
          rw [hUOpen]; sep_perm :
          _ ⊢ (AllocSlotROData pl ∗ A ∗
               UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st0 ∗
               AllocatorExtraInv physAvail st0)) ?_
        unfold UnlockedHeapInv
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (⌜Pure.MallocngStateInv st0 ∧ X86VaBounds st0⌝ ∗ _)) ?_
        refine X86.pure_sepConj_elim_left fun _ => ?_
        have hEmpty1 : AllocSlotEmptyRingRel st0 st1 := by
          have hR := hRing0; rw [← hGid0] at hR
          have hE := AllocSlotEmptyRingRel_dequeueEmptyHead hInv0 hsc hgPos hR hAv0 hFm0
          simpa [st1, hGid0] using hE
        have hFinishB10 := as_b10_wp (vg := vg) (cfg := cfg) (onExit := onExit) (mode := mode) (physAvail := physAvail) (slotsAvail := slotsAvail) (st1 := st1) (gid0 := gid1) (gPos := p1) (rest := rest1)
          hEnv hsc hReqFit hp1_1 hInv1 hVa1 hRing1 hG1Id hG1Sc
          (hHead1Eq.trans hG1Meta.symm) hG1Masks.1 hG1Masks.2 hTbl1 hLow1 hMono1 rfl rfl hEmpty1.1 hA
        dsimp only at hFinishB10
        rw [hG1Meta] at hFinishB10
        have hSt1F : st1.secret = st0.secret ∧ st1.metaAreas = st0.metaAreas ∧
            st1.freeMetaRing = st0.freeMetaRing ∧ st1.brkStart = st0.brkStart ∧ st1.brkCur = st0.brkCur :=
          ⟨rfl, rfl, rfl, rfl, rfl⟩
        rcases hCases with ⟨hR1Nil, hg0Prev, hg1Prev, hg1Next, Fms, hMsOld, hMsNew⟩ |
            ⟨pL, hpL, hMaL, _, _, _, Fms, hMsOld, hMsNew⟩
        · -- 2-node ring: `g1 = g.next = g.prev`
          let g1 := st0.groups[p1]'hp1
          rw [hMsOld, metaSlot_split_links g, metaSlot_split_links g1, hCtxOpen]
          -- `B4`: unlink `g` from `g1`
          alloc_slot_enter
          repeat wp_erased_pure
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
            (a := g.metaAddr + 0#64) (dq := .full) (bs := AsmCore.leBytes64 g.prevMeta)
            (by simp [envGet, List.getD, Option.getD_some, Val.as64])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
          repeat wp_erased_pure
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ (X86.ptsToU64 (g1.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g1.nextMeta ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
            (a := g1.metaAddr + 8#64)
            (by simp [envGet, List.getD, Option.getD_some, Val.as64]; rw [show g.prevMeta = g1.metaAddr from hg0Prev])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, 
            ProofLib.V4.Tactics.val_encodeLE_w64]
          repeat wp_erased_pure
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
            (a := g.metaAddr + 8#64) (dq := .full) (bs := AsmCore.leBytes64 g.nextMeta)
            (by simp [envGet, List.getD, Option.getD_some, Val.as64])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
          repeat wp_erased_pure
          refine X86.Entails.trans (by
            unfold X86.ptsToU64
            rw [show g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV = g.metaAddr from BitVec.add_zero _]
            sep_perm :
            _ ⊢ (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
            (a := g.metaAddr + 0#64) (dq := .full) (bs := AsmCore.leBytes64 g.prevMeta)
            (by simp [envGet, List.getD, Option.getD_some, Val.as64])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
          repeat wp_erased_pure
          refine X86.Entails.trans (by
            change (X86.ptsTo (g.metaAddr + 0#64) .full (AsmCore.leBytes64 g.prevMeta) ∗ _) ⊢ _
            sep_perm :
            _ ⊢ (X86.ptsToU64 (g1.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g1.prevMeta ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
            (a := g1.metaAddr + 0#64)
            (by simp [envGet, List.getD, Option.getD_some, Val.as64]; rw [show g.nextMeta = g1.metaAddr from hMa1.symm])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, 
            ProofLib.V4.Tactics.val_encodeLE_w64]
          repeat wp_erased_pure
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
                   (AsmCore.leBytes64 (activeRingHead st0 sc)) ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
            (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) (dq := .full)
            (bs := AsmCore.leBytes64 (activeRingHead st0 sc))
            (by simp [envGet, List.getD, Option.getD_some, Val.as64, hActAddr10])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
          repeat wp_erased_pure
          wp_erased_term
          have hHeadEq : (g.metaAddr == activeRingHead st0 sc) = true := by rw [hHead0]; simp
          simp only [hHeadEq, ↓reduceIte]
          -- `B7`: store `g.nextMeta` to `ctx.active[sc]` -> `B5`
          alloc_slot_enter
          repeat wp_erased_pure
          refine X86.Entails.trans (by
            change (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
              (AsmCore.leBytes64 (activeRingHead st0 sc)) ∗ _) ⊢ _
            unfold X86.ptsToU64; sep_perm :
            _ ⊢ (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
            (a := g.metaAddr + 8#64) (dq := .full) (bs := AsmCore.leBytes64 g.nextMeta)
            (by simp [envGet, List.getD, Option.getD_some, Val.as64])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
          repeat wp_erased_pure
          refine X86.Entails.trans (by
            change (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.nextMeta) ∗ _) ⊢ _
            sep_perm :
            _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
                   (AsmCore.leBytes64 (activeRingHead st0 sc)) ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
            (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc))
            (by simp [envGet, List.getD, Option.getD_some, Val.as64, hActAddr10])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, 
            ProofLib.V4.Tactics.val_encodeLE_w64]
          repeat wp_erased_pure
          wp_erased_term
          -- `B5`: zero `g->next`, zero `g->prev`, reload `ctx.active[sc]` (`= g.nextMeta ≠ 0`) -> `B10`
          alloc_slot_enter
          repeat wp_erased_pure
          refine X86.Entails.trans (by
            change (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
              (AsmCore.leBytes64 g.nextMeta) ∗ _) ⊢ _
            unfold X86.ptsToU64; sep_perm :
            _ ⊢ (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
            (a := g.metaAddr + 8#64)
            (by simp [envGet, List.getD, Option.getD_some, Val.as64])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, 
            ProofLib.V4.Tactics.val_encodeLE_w64]
          repeat wp_erased_pure
          refine X86.Entails.trans (by
            change (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 0#64) ∗ _) ⊢ _
            unfold X86.ptsToU64
            rw [show g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV = g.metaAddr from BitVec.add_zero _]
            sep_perm :
            _ ⊢ (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
            (a := g.metaAddr + 0#64)
            (by simp [envGet, List.getD, Option.getD_some, Val.as64])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, 
            ProofLib.V4.Tactics.val_encodeLE_w64]
          repeat wp_erased_pure
          refine X86.Entails.trans (by
            change (X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 0#64) ∗ _) ⊢ _
            sep_perm :
            _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
                   (AsmCore.leBytes64 g.nextMeta) ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
            (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) (dq := .full)
            (bs := AsmCore.leBytes64 g.nextMeta)
            (by simp [envGet, List.getD, Option.getD_some, Val.as64, hActAddr50])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
          repeat wp_erased_pure
          wp_erased_term
          have hNzB : (g.nextMeta != 0#64) = true := by simp [g, hNextNz]
          simp only [hNzB, ↓reduceIte]
          refine X86.Entails.trans ?_ hFinishB10
          refine X86.Entails.trans (by
            change (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
              (AsmCore.leBytes64 g.nextMeta) ∗ _) ⊢ _
            sep_perm :
            _ ⊢ (⌜Pure.MallocngStateInv st0 ∧ X86VaBounds st0⌝ ∗ _)) ?_
          refine X86.pure_sepConj_elim_left fun _ => ?_
          unfold UnlockedHeapInv
          rw [hHead1Eq] at hCtxClose
          rw [← hCtxClose, ← hMsNew, hExtra1, hGrpEq1,
            hSt1F.1, hSt1F.2.1, hSt1F.2.2.1, hSt1F.2.2.2.1, hSt1F.2.2.2.2,
            ← metaSlot_update_links g 0#64 0#64, ← metaSlot_update_links g1 g1.metaAddr g1.metaAddr,
            ← hMa1, ← hg0Prev]
          refine X86.Entails.trans ?_
            (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _
              (X86.pure_sepConj_intro_left ⟨hInv1, hVa1⟩ X86.Entails.rfl))))
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ (⌜Pure.MallocngStateInv st0 ∧ X86VaBounds st0⌝ ∗ _)) ?_
          refine X86.pure_sepConj_elim_left fun _ => ?_
          have hOff0 : BitVec.ofNat 64 Pure.META_OFF_PREV = 0#64 := rfl
          have hOff8 : BitVec.ofNat 64 Pure.META_OFF_NEXT = 8#64 := rfl
          unfold X86.ptsToU64
          rw [hOff0, hOff8, BitVec.add_zero]
          dsimp only [g, g1]
          sep_perm
        · -- 3+-node ring: `g1 = g.next`, `gL = g.prev` (`g1 ≠ gL`)
          let g1 := st0.groups[p1]'hp1
          let gL := st0.groups[pL]'hpL
          rw [hMsOld, metaSlot_split_links g, metaSlot_split_links g1, metaSlot_split_links gL, hCtxOpen]
          alloc_slot_enter
          repeat wp_erased_pure
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
            (a := g.metaAddr + 0#64) (dq := .full) (bs := AsmCore.leBytes64 g.prevMeta)
            (by simp [envGet, List.getD, Option.getD_some, Val.as64])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
          repeat wp_erased_pure
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ (X86.ptsToU64 (gL.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full gL.nextMeta ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
            (a := gL.metaAddr + 8#64)
            (by simp [envGet, List.getD, Option.getD_some, Val.as64]; rw [show g.prevMeta = gL.metaAddr from hMaL.symm])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, 
            ProofLib.V4.Tactics.val_encodeLE_w64]
          repeat wp_erased_pure
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
            (a := g.metaAddr + 8#64) (dq := .full) (bs := AsmCore.leBytes64 g.nextMeta)
            (by simp [envGet, List.getD, Option.getD_some, Val.as64])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
          repeat wp_erased_pure
          refine X86.Entails.trans (by
            unfold X86.ptsToU64
            rw [show g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV = g.metaAddr from BitVec.add_zero _]
            sep_perm :
            _ ⊢ (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
            (a := g.metaAddr + 0#64) (dq := .full) (bs := AsmCore.leBytes64 g.prevMeta)
            (by simp [envGet, List.getD, Option.getD_some, Val.as64])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
          repeat wp_erased_pure
          refine X86.Entails.trans (by
            change (X86.ptsTo (g.metaAddr + 0#64) .full (AsmCore.leBytes64 g.prevMeta) ∗ _) ⊢ _
            sep_perm :
            _ ⊢ (X86.ptsToU64 (g1.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g1.prevMeta ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
            (a := g1.metaAddr + 0#64)
            (by simp [envGet, List.getD, Option.getD_some, Val.as64]; rw [show g.nextMeta = g1.metaAddr from hMa1.symm])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, 
            ProofLib.V4.Tactics.val_encodeLE_w64]
          repeat wp_erased_pure
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
                   (AsmCore.leBytes64 (activeRingHead st0 sc)) ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
            (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) (dq := .full)
            (bs := AsmCore.leBytes64 (activeRingHead st0 sc))
            (by simp [envGet, List.getD, Option.getD_some, Val.as64, hActAddr10])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
          repeat wp_erased_pure
          wp_erased_term
          have hHeadEq : (g.metaAddr == activeRingHead st0 sc) = true := by rw [hHead0]; simp
          simp only [hHeadEq, ↓reduceIte]
          -- `B7` -> `B5` -> `B10`
          alloc_slot_enter
          repeat wp_erased_pure
          refine X86.Entails.trans (by
            change (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
              (AsmCore.leBytes64 (activeRingHead st0 sc)) ∗ _) ⊢ _
            unfold X86.ptsToU64; sep_perm :
            _ ⊢ (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
            (a := g.metaAddr + 8#64) (dq := .full) (bs := AsmCore.leBytes64 g.nextMeta)
            (by simp [envGet, List.getD, Option.getD_some, Val.as64])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
          repeat wp_erased_pure
          refine X86.Entails.trans (by
            change (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.nextMeta) ∗ _) ⊢ _
            sep_perm :
            _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
                   (AsmCore.leBytes64 (activeRingHead st0 sc)) ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
            (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc))
            (by simp [envGet, List.getD, Option.getD_some, Val.as64, hActAddr10])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, 
            ProofLib.V4.Tactics.val_encodeLE_w64]
          repeat wp_erased_pure
          wp_erased_term
          alloc_slot_enter
          repeat wp_erased_pure
          refine X86.Entails.trans (by
            change (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
              (AsmCore.leBytes64 g.nextMeta) ∗ _) ⊢ _
            unfold X86.ptsToU64; sep_perm :
            _ ⊢ (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
            (a := g.metaAddr + 8#64)
            (by simp [envGet, List.getD, Option.getD_some, Val.as64])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, 
            ProofLib.V4.Tactics.val_encodeLE_w64]
          repeat wp_erased_pure
          refine X86.Entails.trans (by
            change (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 0#64) ∗ _) ⊢ _
            unfold X86.ptsToU64
            rw [show g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV = g.metaAddr from BitVec.add_zero _]
            sep_perm :
            _ ⊢ (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
            (a := g.metaAddr + 0#64)
            (by simp [envGet, List.getD, Option.getD_some, Val.as64])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, 
            ProofLib.V4.Tactics.val_encodeLE_w64]
          repeat wp_erased_pure
          refine X86.Entails.trans (by
            change (X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 0#64) ∗ _) ⊢ _
            sep_perm :
            _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
                   (AsmCore.leBytes64 g.nextMeta) ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
            (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) (dq := .full)
            (bs := AsmCore.leBytes64 g.nextMeta)
            (by simp [envGet, List.getD, Option.getD_some, Val.as64, hActAddr50])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
          repeat wp_erased_pure
          wp_erased_term
          have hNzB : (g.nextMeta != 0#64) = true := by simp [g, hNextNz]
          simp only [hNzB, ↓reduceIte]
          refine X86.Entails.trans ?_ hFinishB10
          refine X86.Entails.trans (by
            change (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
              (AsmCore.leBytes64 g.nextMeta) ∗ _) ⊢ _
            sep_perm :
            _ ⊢ (⌜Pure.MallocngStateInv st0 ∧ X86VaBounds st0⌝ ∗ _)) ?_
          refine X86.pure_sepConj_elim_left fun _ => ?_
          unfold UnlockedHeapInv
          rw [hHead1Eq] at hCtxClose
          rw [← hCtxClose, ← hMsNew, hExtra1, hGrpEq1,
            hSt1F.1, hSt1F.2.1, hSt1F.2.2.1, hSt1F.2.2.2.1, hSt1F.2.2.2.2,
            ← metaSlot_update_links g 0#64 0#64, ← metaSlot_update_links g1 gL.metaAddr g1.nextMeta,
            ← metaSlot_update_links gL gL.prevMeta g1.metaAddr, ← hMa1, ← hMaL]
          refine X86.Entails.trans ?_
            (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _
              (X86.pure_sepConj_intro_left ⟨hInv1, hVa1⟩ X86.Entails.rfl))))
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ (⌜Pure.MallocngStateInv st0 ∧ X86VaBounds st0⌝ ∗ _)) ?_
          refine X86.pure_sepConj_elim_left fun _ => ?_
          have hOff0 : BitVec.ofNat 64 Pure.META_OFF_PREV = 0#64 := rfl
          have hOff8 : BitVec.ofNat 64 Pure.META_OFF_NEXT = 8#64 := rfl
          unfold X86.ptsToU64
          rw [hOff0, hOff8, BitVec.add_zero]
          dsimp only [g, g1, gL]
          sep_perm



end VerifiedLibraries.MallocngX86.AllocSlot
