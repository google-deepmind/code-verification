/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Lowering.Cert
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotMask
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotNewPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotTrimPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.GroupInsertPure
public import VerifiedLibraries.MallocngX86.Proofs.Spec
public import VerifiedLibraries.MallocngX86.Proofs.HeapInv
public import VerifiedLibraries.MallocngX86.Proofs.HeapOps
public import VerifiedLibraries.MallocngX86.Proofs.MallocImplEnframe
public import VerifiedLibraries.MallocngX86.Proofs.ReallocBase

import ProofLib.X86.Sep.Tactics
import ProofLib.Core.V4.Tactics.ErasedStep
import VerifiedLibraries.MallocngX86.Proofs.V5Helpers

/-!
# Shared Base & Spatial Helpers for x86-64 `alloc_slot` (`AllocSlotBase`)

Provides persistent `.rodata` byte extractors for `small_cnt_tabAtom` (`27` bytes) and
`med_cnt_tabAtom` (`4` bytes), bare `x86V4Arch` atomic RMW/CAS `wpOps` step helpers
(`as_cas32_eq`, `as_rmw_add32`, `as_rmw_add64`, `as_rmw_and64`), `X86VaBounds` and
`AllocatorExtraInv` preservation across all `alloc_slot` pure state transitions, and
depth-indexed stack budgets for `alloc_slot`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86.AllocSlot

open _root_.X86 (X86_USER_VA_LIMIT)
open _root_.X86.ObjLink (LinkPlacement RODataAtomLoaded)
open AtomSep (Dfrac VaGranularity)
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI
open VerifiedLibraries.Mallocng
open VerifiedLibraries.MallocngX86
open scoped X86.SepNotation

/-! ## 1. Persistent `.rodata` Table Extractors (`small_cnt_tabAtom`, `med_cnt_tabAtom`) -/

private theorem small_cnt_tab_meta :
    small_cnt_tabAtom.size = 27 ∧
    small_cnt_tabAtom.relocs = [] ∧
    small_cnt_tabAtom.bytes.length = 27 := by
  decide

private theorem smallCntTabBytes_slice_eq_u8 {i : Nat} (hi : i < 27) :
    (Pure.smallCntTabBytes.drop i).take 1 = [Pure.smallCntTabBytes.getD i 0#8] := by
  have hfin : i = (⟨i, hi⟩ : Fin 27).val := rfl
  rw [hfin]
  generalize (⟨i, hi⟩ : Fin 27) = j
  revert j; decide

/-- Extract persistent 8-bit `ptsTo` for `small_cnt_tab[i]` (`i < 27`) from
    `RODataAtomLoaded small_cnt_tabAtom pl`. -/
public theorem rodata_small_cnt_tab_u8 (pl : LinkPlacement) {i : Nat} (hi : i < 27) :
    RODataAtomLoaded small_cnt_tabAtom pl ⊢
      X86.ptsTo (pl.atomAddr small_cnt_tabAtomId + BitVec.ofNat 64 i) .discarded
        [Pure.smallCntTabBytes.getD i 0#8] := by
  rcases small_cnt_tab_meta with ⟨hsz, hrel, hlen⟩
  have hsub : i + 1 ≤ _root_.X86.ObjLink.x86RelocArch.dataSize small_cnt_tabAtom := by
    change i + 1 ≤ small_cnt_tabAtom.size; omega
  have hSlice :=
    AtomSep.ObjLink.roDataAtomLoadedG_extract_slice (Prop_ := X86.SepProp)
      (arch := _root_.X86.ObjLink.x86RelocArch) (atom := small_cnt_tabAtom) (pl := pl)
      (off := i) (len := 1) hsub hrel
      (by change small_cnt_tabAtom.bytes.length = small_cnt_tabAtom.size; omega)
  change RODataAtomLoaded small_cnt_tabAtom pl ⊢
    X86.ptsTo (pl.atomAddr small_cnt_tabAtomId + BitVec.ofNat 64 i) .discarded
      ((small_cnt_tabAtom.bytes.drop i).take 1) at hSlice
  rw [small_cnt_tabAtom_bytes_eq, smallCntTabBytes_slice_eq_u8 hi] at hSlice
  exact hSlice

private theorem med_cnt_tab_meta :
    med_cnt_tabAtom.size = 4 ∧
    med_cnt_tabAtom.relocs = [] ∧
    med_cnt_tabAtom.bytes.length = 4 := by
  decide

private theorem medCntTabBytes_slice_eq_u8 {i : Nat} (hi : i < 4) :
    (Pure.medCntTabBytes.drop i).take 1 = [Pure.medCntTabBytes.getD i 0#8] := by
  have hfin : i = (⟨i, hi⟩ : Fin 4).val := rfl
  rw [hfin]
  generalize (⟨i, hi⟩ : Fin 4) = j
  revert j; decide

/-- Extract persistent 8-bit `ptsTo` for `med_cnt_tab[i]` (`i < 4`) from
    `RODataAtomLoaded med_cnt_tabAtom pl`. -/
public theorem rodata_med_cnt_tab_u8 (pl : LinkPlacement) {i : Nat} (hi : i < 4) :
    RODataAtomLoaded med_cnt_tabAtom pl ⊢
      X86.ptsTo (pl.atomAddr med_cnt_tabAtomId + BitVec.ofNat 64 i) .discarded
        [Pure.medCntTabBytes.getD i 0#8] := by
  rcases med_cnt_tab_meta with ⟨hsz, hrel, hlen⟩
  have hsub : i + 1 ≤ _root_.X86.ObjLink.x86RelocArch.dataSize med_cnt_tabAtom := by
    change i + 1 ≤ med_cnt_tabAtom.size; omega
  have hSlice :=
    AtomSep.ObjLink.roDataAtomLoadedG_extract_slice (Prop_ := X86.SepProp)
      (arch := _root_.X86.ObjLink.x86RelocArch) (atom := med_cnt_tabAtom) (pl := pl)
      (off := i) (len := 1) hsub hrel
      (by change med_cnt_tabAtom.bytes.length = med_cnt_tabAtom.size; omega)
  change RODataAtomLoaded med_cnt_tabAtom pl ⊢
    X86.ptsTo (pl.atomAddr med_cnt_tabAtomId + BitVec.ofNat 64 i) .discarded
      ((med_cnt_tabAtom.bytes.drop i).take 1) at hSlice
  rw [med_cnt_tabAtom_bytes_eq, medCntTabBytes_slice_eq_u8 hi] at hSlice
  exact hSlice

/-! ## 2. Bare `x86V4Arch` Atomic RMW & CAS Step Helpers -/

public theorem as_cas32_eq {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {addrVar expVar desVar : VarId} {os of_ : AtomOrd} {rest : List Op}
    {env : List Val} {k : List Val → X86.SepProp}
    {a : BitVec 64} {oldV desV : BitVec 32} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hExp : envGet env expVar = .int .w32 oldV)
    (hDes : envGet env desVar = .int .w32 desV)
    (hCont : (X86.ptsTo a .full (AsmCore.leBytes32 desV) ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit rest (.int .w32 oldV :: env) k) :
    (X86.ptsTo a .full (AsmCore.leBytes32 oldV) ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit
        (.casAtm .w32 os of_ addrVar expVar desVar :: rest) env k := by
  simp only [wpOps]
  refine X86.Entails.trans ?_ (X86.Entails.of_eq
    (wpOp_casAtm_erased_eq (A := x86V4Arch)
      envCtx cfg ab onExit .w32 os of_ addrVar expVar desVar env _).symm)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ (AsmCore.leBytes32 oldV))
  dsimp only [x86V4Arch]
  rw [hAddr, hExp, hDes, ProofLib.V4.Tactics.val_decodeLE_w32]
  simp only [decide_true, ↓reduceIte, ProofLib.V4.Tactics.val_encodeLE_w32]
  refine X86.pure_sepConj_intro_left (by simp [AsmCore.leBytes32, MemW.bytes]) ?_
  refine X86.sepConj_mono_right _ (X86.sepImp_intro ?_)
  exact X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_comm _ _)) hCont

public theorem as_rmw_add32 {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {addrVar valVar : VarId} {ord : AtomOrd} {rest : List Op}
    {env : List Val} {k : List Val → X86.SepProp}
    {a : BitVec 64} {oldV deltaV : BitVec 32} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hVal : envGet env valVar = .int .w32 deltaV)
    (hCont : (X86.ptsTo a .full (AsmCore.leBytes32 (oldV + deltaV)) ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit rest (.int .w32 oldV :: env) k) :
    (X86.ptsTo a .full (AsmCore.leBytes32 oldV) ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit
        (.rmwAtm .add .w32 ord addrVar valVar :: rest) env k := by
  simp only [wpOps]
  refine X86.Entails.trans ?_ (X86.Entails.of_eq
    (wpOp_rmwAtm_erased_eq (A := x86V4Arch)
      envCtx cfg ab onExit .add .w32 ord addrVar valVar env _).symm)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ (AsmCore.leBytes32 oldV))
  dsimp only [x86V4Arch]
  rw [hAddr, hVal, ProofLib.V4.Tactics.val_decodeLE_w32]
  have hEval : evalRmwVal .add .w32 (.int .w32 oldV) (.int .w32 deltaV) = .int .w32 (oldV + deltaV) := rfl
  rw [hEval, ProofLib.V4.Tactics.val_encodeLE_w32]
  refine X86.pure_sepConj_intro_left (by simp [AsmCore.leBytes32, MemW.bytes]) ?_
  refine X86.sepConj_mono_right _ (X86.sepImp_intro ?_)
  exact X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_comm _ _)) hCont

public theorem as_rmw_add64 {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {addrVar valVar : VarId} {ord : AtomOrd} {rest : List Op}
    {env : List Val} {k : List Val → X86.SepProp}
    {a oldV deltaV : BitVec 64} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hVal : envGet env valVar = .int .w64 deltaV)
    (hCont : (X86.ptsTo a .full (AsmCore.leBytes64 (oldV + deltaV)) ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit rest (.int .w64 oldV :: env) k) :
    (X86.ptsTo a .full (AsmCore.leBytes64 oldV) ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit
        (.rmwAtm .add .w64 ord addrVar valVar :: rest) env k := by
  simp only [wpOps]
  refine X86.Entails.trans ?_ (X86.Entails.of_eq
    (wpOp_rmwAtm_erased_eq (A := x86V4Arch)
      envCtx cfg ab onExit .add .w64 ord addrVar valVar env _).symm)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ (AsmCore.leBytes64 oldV))
  dsimp only [x86V4Arch]
  rw [hAddr, hVal, ProofLib.V4.Tactics.val_decodeLE_w64]
  have hEval : evalRmwVal .add .w64 (.int .w64 oldV) (.int .w64 deltaV) = .int .w64 (oldV + deltaV) := rfl
  rw [hEval, ProofLib.V4.Tactics.val_encodeLE_w64]
  refine X86.pure_sepConj_intro_left (by simp [AsmCore.leBytes64, MemW.bytes]) ?_
  refine X86.sepConj_mono_right _ (X86.sepImp_intro ?_)
  exact X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_comm _ _)) hCont

public theorem as_rmw_and64 {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {addrVar valVar : VarId} {ord : AtomOrd} {rest : List Op}
    {env : List Val} {k : List Val → X86.SepProp}
    {a oldV maskV : BitVec 64} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hVal : envGet env valVar = .int .w64 maskV)
    (hCont : (X86.ptsTo a .full (AsmCore.leBytes64 (oldV &&& maskV)) ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit rest (.int .w64 oldV :: env) k) :
    (X86.ptsTo a .full (AsmCore.leBytes64 oldV) ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit
        (.rmwAtm .and .w64 ord addrVar valVar :: rest) env k := by
  simp only [wpOps]
  refine X86.Entails.trans ?_ (X86.Entails.of_eq
    (wpOp_rmwAtm_erased_eq (A := x86V4Arch)
      envCtx cfg ab onExit .and .w64 ord addrVar valVar env _).symm)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ (AsmCore.leBytes64 oldV))
  dsimp only [x86V4Arch]
  rw [hAddr, hVal, ProofLib.V4.Tactics.val_decodeLE_w64]
  have hEval : evalRmwVal .and .w64 (.int .w64 oldV) (.int .w64 maskV) = .int .w64 (oldV &&& maskV) := rfl
  rw [hEval, ProofLib.V4.Tactics.val_encodeLE_w64]
  refine X86.pure_sepConj_intro_left (by simp [AsmCore.leBytes64, MemW.bytes]) ?_
  refine X86.sepConj_mono_right _ (X86.sepImp_intro ?_)
  exact X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_comm _ _)) hCont

/-! ## 3. `X86VaBounds` & `AllocatorExtraInv` Preservation Helpers -/

public theorem x86VaBounds_dequeueEmptyHead {st : Pure.MallocngState}
    {sc gid0 : Nat} {rest : List Nat} (hVa : X86VaBounds st) :
    X86VaBounds (Pure.dequeueEmptyHeadState st sc gid0 rest) := by
  refine ⟨hVa.1, ?_, hVa.2.2⟩
  intro gx hgx
  obtain ⟨g, hgMem, rfl⟩ := List.mem_map.mp hgx
  have h0 := hVa.2.1 g hgMem
  unfold Pure.dequeueGroupMap
  split
  · exact h0
  · cases rest.idxOf? g.groupId <;> exact h0

public theorem allocatorExtraInv_dequeueEmptyHead {physAvail : Nat} {st : Pure.MallocngState}
    {sc gid0 : Nat} {rest : List Nat} :
    AllocatorExtraInv physAvail (Pure.dequeueEmptyHeadState st sc gid0 rest) =
      AllocatorExtraInv physAvail st := by
  unfold AllocatorExtraInv Pure.dequeueEmptyHeadState
  dsimp only
  have hMap : ∀ restAddrs,
      (st.groups.map (Pure.dequeueGroupMap gid0 restAddrs rest)).map Pure.GroupDesc.physBytes =
      st.groups.map Pure.GroupDesc.physBytes := by
    intro restAddrs
    rw [List.map_map]
    refine List.map_congr_left fun g _ => ?_
    change (Pure.dequeueGroupMap _ _ _ g).physBytes = g.physBytes
    unfold Pure.dequeueGroupMap
    split
    · rfl
    · cases rest.idxOf? g.groupId <;> rfl
  rw [hMap]

public theorem x86VaBounds_activateHeadGroup {st : Pure.MallocngState}
    {gPos newActive : Nat} (hVa : X86VaBounds st) :
    X86VaBounds (Pure.activateHeadGroupState st gPos newActive) := by
  unfold Pure.activateHeadGroupState
  cases hg : st.groups[gPos]? with
  | none => exact hVa
  | some g =>
    dsimp only
    have hgPos : gPos < st.groups.length :=
      Classical.byContradiction fun h => by
        rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hg; cases hg
    have hgEq : st.groups[gPos]'hgPos = g := by
      rw [List.getElem?_eq_getElem hgPos] at hg; exact Option.some.inj hg
    refine ⟨hVa.1, ?_, hVa.2.2⟩
    intro gx hgx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hgx
    have hk' : k < st.groups.length := by simpa using hk
    by_cases hkg : k = gPos
    · subst hkg; rw [List.getElem_set_self]
      have h0 := hVa.2.1 g (hgEq ▸ List.getElem_mem hgPos)
      simpa [Pure.GroupDesc.stride, Pure.GroupDesc.physBytes] using h0
    · rw [List.getElem_set_ne (Ne.symm hkg)]
      exact hVa.2.1 _ (List.getElem_mem hk')

public theorem allocatorExtraInv_activateHeadGroup {physAvail : Nat} {st : Pure.MallocngState}
    {gPos newActive : Nat} :
    AllocatorExtraInv physAvail (Pure.activateHeadGroupState st gPos newActive) =
      AllocatorExtraInv physAvail st := by
  unfold Pure.activateHeadGroupState
  cases hg : st.groups[gPos]? with
  | none => rfl
  | some g =>
    dsimp only
    have hgPos : gPos < st.groups.length :=
      Classical.byContradiction fun h => by
        rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hg; cases hg
    have hgEq : st.groups[gPos]'hgPos = g := by
      rw [List.getElem?_eq_getElem hgPos] at hg; exact Option.some.inj hg
    unfold AllocatorExtraInv
    have hMap : (st.groups.set gPos { g with
        activeIdx := newActive
        availMask := Pure.fullSlotMask32 newActive &&& g.freedMask
        freedMask := g.freedMask &&& (0#32 - (2#32 <<< BitVec.ofNat 32 newActive)) }).map
          Pure.GroupDesc.physBytes =
        st.groups.map Pure.GroupDesc.physBytes := by
      rw [List.map_set]
      have hAt : (st.groups.map Pure.GroupDesc.physBytes)[gPos]'(by simp [hgPos]) = g.physBytes := by
        rw [List.getElem_map, hgEq]
      have hEqP : ({ g with
          activeIdx := newActive
          availMask := Pure.fullSlotMask32 newActive &&& g.freedMask
          freedMask := g.freedMask &&& (0#32 - (2#32 <<< BitVec.ofNat 32 newActive)) } : Pure.GroupDesc).physBytes =
          g.physBytes := rfl
      rw [hEqP, ← hAt, List.set_getElem_self]
    simp only [hMap]

public theorem x86VaBounds_rotateActiveRing {st : Pure.MallocngState}
    {sc gid : Nat} {rest : List Nat} (hVa : X86VaBounds st) :
    X86VaBounds (Pure.rotateActiveRingState st sc gid rest) :=
  hVa

public theorem allocatorExtraInv_rotateActiveRing {physAvail : Nat} {st : Pure.MallocngState}
    {sc gid : Nat} {rest : List Nat} :
    AllocatorExtraInv physAvail (Pure.rotateActiveRingState st sc gid rest) =
      AllocatorExtraInv physAvail st :=
  rfl

public theorem x86VaBounds_insertRootMmapGroup {st : Pure.MallocngState}
    {sc : Nat} {newG : Pure.GroupDesc}
    (hVa : X86VaBounds st)
    (hNewMeta : newG.metaAddr.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hNewGrp : newG.groupAddr.toNat +
      (if 0 < newG.mapPages then newG.physBytes else 13 + (newG.lastIdx + 1) * newG.stride) ≤
      X86_USER_VA_LIMIT.toNat) :
    X86VaBounds (Pure.insertRootMmapGroupState st sc newG) := by
  refine ⟨hVa.1, ?_, hVa.2.2⟩
  intro gx hgx
  rcases List.mem_append.mp hgx with hOld | hNew
  · exact hVa.2.1 gx hOld
  · rcases List.mem_singleton.mp hNew with rfl
    exact ⟨hNewMeta, hNewGrp⟩

public theorem x86VaBounds_insertNestedGroup {st : Pure.MallocngState}
    {pPos sc : Nat} {pg' childG : Pure.GroupDesc}
    (hVa : X86VaBounds st)
    (hpPos : pPos < st.groups.length)
    (hPgSame : pg'.metaAddr = (st.groups[pPos]'hpPos).metaAddr ∧
      pg'.groupAddr = (st.groups[pPos]'hpPos).groupAddr ∧
      pg'.mapPages = (st.groups[pPos]'hpPos).mapPages ∧
      pg'.lastIdx = (st.groups[pPos]'hpPos).lastIdx ∧
      pg'.stride = (st.groups[pPos]'hpPos).stride ∧
      pg'.physBytes = (st.groups[pPos]'hpPos).physBytes)
    (hChildMeta : childG.metaAddr.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hChildGrp : childG.groupAddr.toNat +
      (if 0 < childG.mapPages then childG.physBytes else 13 + (childG.lastIdx + 1) * childG.stride) ≤
      X86_USER_VA_LIMIT.toNat) :
    X86VaBounds (Pure.insertNestedGroupState st pPos pg' sc childG) := by
  refine ⟨hVa.1, ?_, hVa.2.2⟩
  intro gx hgx
  rcases List.mem_append.mp hgx with hOld | hNew
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hOld
    have hk' : k < st.groups.length := by simpa using hk
    by_cases hkp : k = pPos
    · subst hkp; rw [List.getElem_set_self]
      have h0 := hVa.2.1 _ (List.getElem_mem hpPos)
      exact ⟨by rw [hPgSame.1]; exact h0.1,
        by rw [hPgSame.2.1, hPgSame.2.2.1, hPgSame.2.2.2.1, hPgSame.2.2.2.2.1, hPgSame.2.2.2.2.2]; exact h0.2⟩
    · rw [List.getElem_set_ne (Ne.symm hkp)]
      exact hVa.2.1 _ (List.getElem_mem hk')
  · rcases List.mem_singleton.mp hNew with rfl
    exact ⟨hChildMeta, hChildGrp⟩

/-! ## 4. Depth-Indexed Recursive Stack Budget (`allocSlotStackNeed`) -/

/-- Exact recursive stack budget for `alloc_slot(sc, req)`:
    each recursive frame uses `frameStride` bytes (callees `__malloc_alloc_meta` and `__mmap`
    are leaf calls from `alloc_slot`, plus recursive `alloc_slot(psc, ...)` with strictly
    smaller `Pure.allocSlotMaxDepth psc < Pure.allocSlotMaxDepth sc ≤ 6`). -/
@[expose] public def allocSlotStackNeed (frameStride leafMax sc : Nat) : Nat :=
  frameStride * (Pure.allocSlotMaxDepth sc + 1) + leafMax

public theorem allocSlotStackNeed_le (frameStride leafMax sc : Nat) :
    allocSlotStackNeed frameStride leafMax sc ≤ frameStride * 7 + leafMax := by
  unfold allocSlotStackNeed
  have h := Pure.allocSlotMaxDepth_le_6 sc
  have := Nat.mul_le_mul_left frameStride (Nat.add_le_add_right h 1)
  omega

public theorem allocSlotStackNeed_step {frameStride leafMax sc psc : Nat}
    (hDepth : Pure.allocSlotMaxDepth psc < Pure.allocSlotMaxDepth sc) :
    allocSlotStackNeed frameStride leafMax psc + frameStride ≤
      allocSlotStackNeed frameStride leafMax sc := by
  unfold allocSlotStackNeed
  have hMul : frameStride * (Pure.allocSlotMaxDepth psc + 1) + frameStride =
      frameStride * (Pure.allocSlotMaxDepth psc + 2) := by
    rw [Nat.mul_add, Nat.mul_add]; omega
  have hLe := Nat.mul_le_mul_left frameStride (show Pure.allocSlotMaxDepth psc + 2 ≤
    Pure.allocSlotMaxDepth sc + 1 by omega)
  omega

public theorem allocSlotStackNeed_leaf (frameStride leafMax sc : Nat) :
    frameStride + leafMax ≤ allocSlotStackNeed frameStride leafMax sc := by
  unfold allocSlotStackNeed
  have h1 : 1 ≤ Pure.allocSlotMaxDepth sc + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hMul := Nat.mul_le_mul_left frameStride h1
  omega

end VerifiedLibraries.MallocngX86.AllocSlot
