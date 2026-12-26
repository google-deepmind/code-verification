/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ErrorFmt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt4a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol2b1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.LinkExtProtocol2a1
import LibsignalBinary.Proofs.Cli.LinkExtProtocol2a
import GeneratedLean.RuntimeAtoms
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd.Generated.Fmt.FormatInnerV4
import VerifiedLibraries.RustStd.Proofs.Fmt.FormatInnerV4
import LibsignalBinary.Proofs.Common.RflKernel
import LibsignalBinary.Proofs.Cli.AutoCliTransfer

/-!
# `format_inner` 1-Argument Template Engine & `mkRuntimeDoubleVtable` (`Cli.LinkExtProtocol3d`)

Proves allocator cost bounds, `mkRuntimeDoubleVtable` over `CliRuntimeFmtCtx`, and the shared
1-argument `alloc::fmt::format::format_inner` bytecode execution lemma `format_inner_tpl1_ok`
(`16 ≤ lit0.length < 128`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option linter.unreachableTactic false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtProtocol3d

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk CalleeSavedPreserved CodeAtomLoaded Dfrac Entails MachineRegs
  RODataAtomLoaded Reaches SepPersistent SepProp StackBelow affine_elim
  bupd_frame_l bupd_frame_r bupd_intro emp length_leBytes64
  ptsTo ptsToU64 ptsToUninit ptsToUninit_add ptsTo_append ptsTo_uninit_of_full
  pure_elim pure_intro pure_sepConj_elim_left pure_sepConj_intro_left regsOwn
  roDataAtomLoaded_bounds roDataAtomLoaded_extract_slice
  sepConj_assoc sepConj_elim_right sepConj_emp
  sepConj_mono_left sepConj_mono_right
  sepExists_elim sepExists_intro sepExists_mono sepExists_sepConj_left sepExists_sepConj_right
)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost
)
open VerifiedLibraries.MuslRust (memcpyAtom)
open VerifiedLibraries.RustStd (
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
)
open VerifiedLibraries.RustStd.Pure (
  rawVecGrowCap rawVecGrowCap_ge_double rawVecGrowCap_le_of_bounds
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Spqr.ErrorFmt (fmtTemplate1Bytes)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (allocFormatInnerSym)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (CliRuntimeFmtCtx CliRuntimeFmtPlacement)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt1 (allocCliStringVtableAtom formatInnerAtom)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt2 (
  BoundedFmtVtable StringDoubleOwn allocCliStringVtable_props bfmtWriteStrSpec stringDoubleOwn_mono
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt4a (fmtWriteTpl1CustomSpec list_drop_take_mid)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2a1 (
  StringBufAt reaches_pure_4th runtimeStringWriteStrAtom
  stringBufAt_to_rustVecU8Own stringWriteNewCap stringWritePhysNeed stringWriteSlotsNeed
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2a (runtime_string_write_str_ok stringWriteStrSpec)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2b1 (StringRecvAt stringRecvAt_alloc_intro)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open LibsignalBinary.Proofs.Cli.AutoCliTransfer (
  PlRemap ctx_codeAtomLoaded_of_checkTwin abiCallOk_of_twin_entry
)
open ProofLib.V4 (SymId V4CallSpec Val AllocaId)
open ProofLib.Arm64.V4 (Arm64EnvCtx aapcs64Sret arm64V4Arch allocaRes)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open ProofLib.Core.V5 (MidProg)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked
  abiCallOk_of_wpProgCall_sret
  arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr arm64ExtSound_withCallFam_abiCallOk_gpr
  arm64ProgLinked_add arm64ProgLinked_empty
)
open VerifiedLibraries.RustStd (
  ccId_gpr ccId_sret rustStdCallConvTable
  formatInner_l2 formatInner_lower_l2
  rustNoAllocShimSpec rdlAllocSpec
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30

/-! ## 1. Allocator Cost Bounds & `mkRuntimeDoubleVtable` (`CliRuntimeFmtCtx`) -/

theorem mallocPhysCost_le_2120500 {req : Nat} (h : req ≤ 2100000) :
    mallocPhysCost req ≤ 2120500 := by
  unfold mallocPhysCost
  split_ifs with hlt
  · change min 1081344 (131072 + 48 * req) ≤ 2120500; omega
  · have hp : Arm64.Process.pageAlignUp (req + 20) ≤ req + 20 + 4095 := by
      unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
    omega

theorem reallocPhysCost_le_2120500 {req : Nat} (h : req ≤ 2100000) :
    reallocPhysCost req ≤ 2120500 :=
  mallocPhysCost_le_2120500 h

theorem mallocSlotsCost_le_32 (req : Nat) : mallocSlotsCost req ≤ 32 := by
  unfold mallocSlotsCost; split_ifs <;> omega

theorem reallocSlotsCost_le_36 (req : Nat) : reallocSlotsCost req ≤ 36 := by
  unfold reallocSlotsCost; have := mallocSlotsCost_le_32 req; omega

theorem nat_max_eq (a b : Nat) : Nat.max a b = max a b := rfl

private theorem reaches_contradict_false {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp} (h : P ⊢ ⌜False⌝ ∗ emp) :
    Reaches onExit pc P post :=
  Reaches.mono_pre h (Reaches.pure_left False.elim)

private theorem reaches_pull_exists_5 {α : Sort _} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D rest : SepProp} {Φ : α → SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ x, Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ Φ x ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ (∃ₛ x, Φ x) ∗ rest) post := by
  rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right,
    sepExists_sepConj_right, sepExists_sepConj_right]
  exact Reaches.exists_left hk

private theorem reaches_pull_pure_5 {P : Prop} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D rest1 rest2 : SepProp} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ rest1 ∗ rest2) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ (⌜P⌝ ∗ rest1) ∗ rest2) post :=
  Reaches.mono_pre (P' := ⌜P⌝ ∗ (A ∗ B ∗ C ∗ D ∗ rest1 ∗ rest2)) (by sep_perm)
    (Reaches.pure_left hk)

/-- Constructs a `BoundedFmtVtable` over `StringDoubleOwn` directly from `CliRuntimeFmtCtx`. -/
@[expose] def mkRuntimeDoubleVtable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr : BitVec 64) (paFloor saFloor : Nat)
    (hrt : RuntimeSatisfiesModule pl)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx)
    (hfmt_ctx : ctx ⊢ CliRuntimeFmtCtx pl) (h64 : 64 ≤ m.reallocStackNeed)
    (hvt_al : (pl.atomAddr allocCliStringVtableAtom.id).toNat % 8 = 0)
    (hvt_bnd : (pl.atomAddr allocCliStringVtableAtom.id).toNat + 0x20 ≤ 2 ^ 64) :
    BoundedFmtVtable onExit ctx where
  vtablePtr := pl.atomAddr allocCliStringVtableAtom.id
  writeStrFn := pl.atomAddr runtimeStringWriteStrAtom.id
  stackNeed := 144 + Nat.max m.mallocStackNeed m.reallocStackNeed
  recv := StringDoubleOwn m selfPtr paFloor saFloor
  hvtable_bound := hvt_bnd
  hvtable_align := hvt_al
  hvtable_slot := Entails.trans
    (Entails.trans hfmt_ctx (by unfold CliRuntimeFmtCtx; sep_cancel))
    (Entails.trans allocCliStringVtable_props (sepConj_elim_right _ _))
  recv_mono := stringDoubleOwn_mono m selfPtr paFloor saFloor
  hwrite_str := fun dataPtr strPtr dq bs rem hbs_rem => by
    apply AbiCallOk.of_exact_stack; intro rb hsp
    dsimp only [bfmtWriteStrSpec, StringDoubleOwn]
    refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hstr_bnd⟩ => ?_
    refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗
      StackBelow rb.sp (144 + Nat.max m.mallocStackNeed m.reallocStackNeed) ∗
      ptsTo strPtr dq bs ∗
      (∃ₛ (cap : Nat) (bufPtr : BitVec 64) (curBs : List (BitVec 8)) (pa sa : Nat),
        ⌜dataPtr = selfPtr ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 24 ≤ 2 ^ 64 ∧
          4 ≤ cap ∧ cap ≤ MAX_MALLOC_REQ ∧ curBs.length ≤ cap ∧ curBs.length + rem ≤ 2 * cap ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64 ∧
          (if curBs.length + rem ≤ cap then paFloor ≤ pa ∧ saFloor ≤ sa
           else 2 * cap ≤ MAX_MALLOC_REQ ∧
             paFloor + reallocPhysCost (2 * cap) ≤ pa ∧
             saFloor + reallocSlotsCost (2 * cap) ≤ sa)⌝ ∗
        ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
        ptsToU64 (selfPtr + 16#64) .full (BitVec.ofNat 64 curBs.length) ∗
        ptsTo bufPtr .full curBs ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 curBs.length) (cap - curBs.length) ∗
        m.Block bufPtr cap ∗ m.Heap pa sa) ∗ emp)
      (by sep_perm) ?_
    refine reaches_pull_exists_5 fun oldCap => ?_
    refine reaches_pull_exists_5 fun oldPtr => ?_
    refine reaches_pull_exists_5 fun curBs => ?_
    refine reaches_pull_exists_5 fun pa => ?_
    refine reaches_pull_exists_5 fun sa => ?_
    refine reaches_pull_pure_5 fun ⟨hd_eq, hself_al, hself_bnd,
      hc4, hcmax, hcur_le, hrem2, hold_nz, hold_bnd, hbud⟩ => ?_
    subst hd_eq
    have hgrow_eq : rawVecGrowCap oldCap (curBs.length + bs.length) = 2 * oldCap :=
      Nat.le_antisymm (rawVecGrowCap_le_of_bounds (by omega) (Nat.le_refl _) (by omega))
        (rawVecGrowCap_ge_double oldCap (curBs.length + bs.length))
    have hc_ne0 : oldCap ≠ 0 := by omega
    have hnew_max : stringWriteNewCap oldCap curBs.length bs.length ≤ MAX_MALLOC_REQ := by
      unfold stringWriteNewCap; split_ifs with hfit
      · exact hcmax
      · have hnot : ¬ curBs.length + rem ≤ oldCap := by omega
        simp only [hnot, ↓reduceIte] at hbud; rw [hgrow_eq]; exact hbud.1
    have hphys_le : stringWritePhysNeed oldCap curBs.length bs.length ≤ pa := by
      simp only [stringWritePhysNeed, hc_ne0, ↓reduceIte]; split_ifs with hfit
      · omega
      · have hnot : ¬ curBs.length + rem ≤ oldCap := by omega
        simp only [hnot, ↓reduceIte] at hbud; rw [hgrow_eq]; omega
    have hslots_le : stringWriteSlotsNeed oldCap curBs.length bs.length ≤ sa := by
      simp only [stringWriteSlotsNeed, hc_ne0, ↓reduceIte]; split_ifs with hfit
      · omega
      · have hnot : ¬ curBs.length + rem ≤ oldCap := by omega
        simp only [hnot, ↓reduceIte] at hbud; rw [hgrow_eq]; omega
    have hcall := runtime_string_write_str_ok m dataPtr oldPtr oldCap curBs strPtr dq bs pa sa
      hrt hno_ven hsym_memcpy hrt_ctx hm_ctx hfmt_ctx h64
    refine Reaches.mono_post (fun _ => ?_) (Reaches.mono_pre ?_
      (hcall rb (144 + Nat.max m.mallocStackNeed m.reallocStackNeed) hsp (Nat.le_refl _)))
    · refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      dsimp only [stringWriteStrSpec]
      refine sepExists_elim fun newPtr => sepExists_elim fun pa' => sepExists_elim fun sa' => ?_
      refine pure_sepConj_elim_left fun ⟨hr0, hpa', hsa'⟩ => ?_
      have hw0 : rb'.x0.truncate 32 = 0#32 := by rw [hr0]; rfl
      unfold StringBufAt
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜dataPtr.toNat % 8 = 0 ∧ dataPtr.toNat + 24 ≤ 2 ^ 64 ∧
          (curBs ++ bs).length ≤ stringWriteNewCap oldCap curBs.length bs.length ∧
          stringWriteNewCap oldCap curBs.length bs.length ≤ MAX_MALLOC_REQ ∧
          newPtr ≠ 0#64 ∧ newPtr.toNat + stringWriteNewCap oldCap curBs.length bs.length ≤ 2 ^ 64⌝ ∗
        (ptsTo strPtr dq bs ∗
          (ptsToU64 dataPtr .full (BitVec.ofNat 64 (stringWriteNewCap oldCap curBs.length bs.length)) ∗
            ptsToU64 (dataPtr + 8#64) .full newPtr ∗
            ptsToU64 (dataPtr + 16#64) .full (BitVec.ofNat 64 (curBs ++ bs).length) ∗
            (if stringWriteNewCap oldCap curBs.length bs.length = 0 then emp
             else ptsTo newPtr .full (curBs ++ bs) ∗
               ptsToUninit (newPtr + BitVec.ofNat 64 (curBs ++ bs).length)
                 (stringWriteNewCap oldCap curBs.length bs.length - (curBs ++ bs).length) ∗
               m.Block newPtr (stringWriteNewCap oldCap curBs.length bs.length)) ∗
            m.Heap pa' sa'))) ?_
      refine pure_sepConj_elim_left fun ⟨_, _, hlen_nc, hnc_max, hnp_nz, hnp_bnd⟩ => ?_
      refine sepConj_mono_right _ (pure_sepConj_intro_left hw0 ?_)
      have hnc4 : 4 ≤ stringWriteNewCap oldCap curBs.length bs.length := by
        unfold stringWriteNewCap; split_ifs <;> [omega; (rw [hgrow_eq]; omega)]
      have hnc_ne0 : stringWriteNewCap oldCap curBs.length bs.length ≠ 0 := by omega
      simp only [hnc_ne0, ↓reduceIte]
      refine Entails.trans ?_ (sepExists_intro _ (stringWriteNewCap oldCap curBs.length bs.length))
      refine Entails.trans ?_ (sepExists_intro _ newPtr)
      refine Entails.trans ?_ (sepExists_intro _ (curBs ++ bs))
      refine Entails.trans ?_ (sepExists_intro _ pa')
      refine Entails.trans ?_ (sepExists_intro _ sa')
      refine pure_sepConj_intro_left ⟨trivial, hself_al, hself_bnd, hnc4, hnc_max, hlen_nc, ?_,
        hnp_nz, hnp_bnd, ?_⟩ (by sep_perm)
      · rw [List.length_append]
        unfold stringWriteNewCap; split_ifs <;> [omega; (rw [hgrow_eq]; omega)]
      · rw [List.length_append]
        by_cases hfit : bs.length ≤ oldCap - curBs.length
        · simp only [stringWriteNewCap, stringWritePhysNeed, stringWriteSlotsNeed, hfit, ↓reduceIte] at hpa' hsa' ⊢
          have hsame : curBs.length + bs.length + (rem - bs.length) = curBs.length + rem := by omega
          rw [hsame]; split_ifs at hbud ⊢ <;> omega
        · have hnot : ¬ curBs.length + rem ≤ oldCap := by omega
          simp only [hnot, ↓reduceIte] at hbud
          simp only [stringWriteNewCap, stringWritePhysNeed, stringWriteSlotsNeed,
            hfit, hc_ne0, ↓reduceIte, hgrow_eq] at hpa' hsa' ⊢
          have hfit2 : curBs.length + bs.length + (rem - bs.length) ≤ 2 * oldCap := by omega
          simp only [hfit2, ↓reduceIte]; omega
    · dsimp only [stringWriteStrSpec]
      unfold StringBufAt
      simp only [hc_ne0, ↓reduceIte, sepConj_emp]
      refine Entails.trans (by sep_perm : _ ⊢
        ctx ∗ regsOwn rb ∗
        StackBelow rb.sp (144 + Nat.max m.mallocStackNeed m.reallocStackNeed) ∗
        ((ptsToU64 dataPtr .full (BitVec.ofNat 64 oldCap) ∗
          ptsToU64 (dataPtr + 8#64) .full oldPtr ∗
          ptsToU64 (dataPtr + 16#64) .full (BitVec.ofNat 64 curBs.length) ∗
          (ptsTo oldPtr .full curBs ∗
            ptsToUninit (oldPtr + BitVec.ofNat 64 curBs.length) (oldCap - curBs.length) ∗
            m.Block oldPtr oldCap)) ∗
          ptsTo strPtr dq bs ∗ m.Heap pa sa)) ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      exact pure_sepConj_intro_left
        ⟨hx0, hx1, hx2, hstr_bnd, hnew_max, hphys_le, hslots_le⟩
        (sepConj_mono_left _ (pure_sepConj_intro_left
          ⟨hself_al, hself_bnd, hcur_le, hcmax, hold_nz, hold_bnd⟩ Entails.rfl))

theorem stringRecvAt_to_doubleOwn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (cap : Nat) (curBs : List (BitVec 8))
    (paMin saMin paFloor saFloor rem : Nat)
    (hc4 : 4 ≤ cap) (hc2_max : 2 * cap ≤ MAX_MALLOC_REQ)
    (hrem2 : curBs.length + rem ≤ 2 * cap)
    (hpa : paFloor + reallocPhysCost (2 * cap) ≤ paMin)
    (hsa : saFloor + reallocSlotsCost (2 * cap) ≤ saMin) :
    StringRecvAt m selfPtr cap curBs paMin saMin ⊢
      StringDoubleOwn m selfPtr paFloor saFloor selfPtr rem := by
  unfold StringRecvAt StringBufAt StringDoubleOwn
  refine sepExists_elim fun bufPtr => sepExists_elim fun pa => sepExists_elim fun sa => ?_
  refine pure_sepConj_elim_left fun ⟨hpa0, hsa0⟩ => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hal, hbnd, hle, hmax, hnz, hbb⟩ => ?_
  have hne0 : cap ≠ 0 := by omega
  simp only [hne0, ↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine Entails.trans ?_ (sepExists_intro _ curBs)
  refine Entails.trans ?_ (sepExists_intro _ pa)
  refine Entails.trans ?_ (sepExists_intro _ sa)
  refine pure_sepConj_intro_left ⟨trivial, hal, hbnd, hc4, hmax, hle, hrem2, hnz, hbb, ?_⟩ (by sep_perm)
  split_ifs <;> [exact ⟨by omega, by omega⟩; exact ⟨hc2_max, by omega, by omega⟩]

theorem doubleOwn_to_stringRecvAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (paFloor saFloor rem : Nat) :
    StringDoubleOwn m selfPtr paFloor saFloor selfPtr rem ⊢
      ∃ₛ (cap : Nat) (curBs : List (BitVec 8)),
        StringRecvAt m selfPtr cap curBs paFloor saFloor := by
  unfold StringDoubleOwn StringRecvAt StringBufAt
  refine sepExists_elim fun cap => sepExists_elim fun bufPtr =>
    sepExists_elim fun curBs => sepExists_elim fun pa => sepExists_elim fun sa => ?_
  refine pure_sepConj_elim_left fun ⟨_, hal, hbnd, hc4, hmax, hle, _, hnz, hbb, hbud⟩ => ?_
  have hne0 : cap ≠ 0 := by omega
  have ⟨hpa, hsa⟩ : paFloor ≤ pa ∧ saFloor ≤ sa := by
    split_ifs at hbud <;> exact ⟨by omega, by omega⟩
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ curBs)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine Entails.trans ?_ (sepExists_intro _ pa)
  refine Entails.trans ?_ (sepExists_intro _ sa)
  simp only [hne0, ↓reduceIte]
  exact pure_sepConj_intro_left ⟨hpa, hsa⟩
    (Entails.trans (by sep_perm)
      (sepConj_mono_left (m.Heap pa sa)
        (pure_sepConj_intro_left ⟨hal, hbnd, hle, hmax, hnz, hbb⟩ Entails.rfl)))

/-! ## 2. `alloc::fmt::format::format_inner` on 1-Argument Templates (`16 ≤ lit0.length < 128`) -/

private theorem bit0_b64_false_of_align8 {p : BitVec 64} (h : p.toNat % 8 = 0) :
    (BitVec.truncate 32 p).getLsbD 0 = false ∧ p.getLsbD 0 = false := by
  simp only [BitVec.getLsbD, BitVec.toNat_setWidth, Nat.testBit_zero]
  exact ⟨decide_eq_false (by omega), decide_eq_false (by omega)⟩

private theorem fi_len_props {n : Nat} (h16 : 16 ≤ n) (h128 : n < 128) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 8 n) == 0#64) = false ∧
    ((BitVec.ofNat 8 n).getLsbD 7 = false ∧
      (BitVec.zeroExtend 64 (BitVec.ofNat 8 n)).getLsbD 7 = false) ∧
    BitVec.zeroExtend 64 (BitVec.ofNat 8 n) = BitVec.ofNat 64 n ∧
    (BitVec.ofNat 64 n == 0#64) = false ∧
    decide (BitVec.ofNat 64 n < 16#64) = false ∧
    BitVec.ofNat 64 n <<< 1 = BitVec.ofNat 64 (2 * n) ∧
    (BitVec.ofNat 64 (2 * n)).getLsbD 63 = false ∧
    (BitVec.ofNat 64 (2 * n) == 0#64) = false := by
  revert h16
  suffices ∀ j : Fin 128, 16 ≤ j.val →
      (BitVec.zeroExtend 64 (BitVec.ofNat 8 j.val) == 0#64) = false ∧
      ((BitVec.ofNat 8 j.val).getLsbD 7 = false ∧
        (BitVec.zeroExtend 64 (BitVec.ofNat 8 j.val)).getLsbD 7 = false) ∧
      BitVec.zeroExtend 64 (BitVec.ofNat 8 j.val) = BitVec.ofNat 64 j.val ∧
      (BitVec.ofNat 64 j.val == 0#64) = false ∧
      decide (BitVec.ofNat 64 j.val < 16#64) = false ∧
      BitVec.ofNat 64 j.val <<< 1 = BitVec.ofNat 64 (2 * j.val) ∧
      (BitVec.ofNat 64 (2 * j.val)).getLsbD 63 = false ∧
      (BitVec.ofNat 64 (2 * j.val) == 0#64) = false by
    intro h16; exact this ⟨n, h128⟩ h16
  decide

private theorem tpl1_slices {atom : ObjDataAtom} {pl : LinkPlacement} {lit0 : List (BitVec 8)}
    (hrel : atom.relocs = []) (hsz : atom.bytes.length = atom.size)
    (htpl : atom.bytes = fmtTemplate1Bytes lit0) :
    (RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded [BitVec.ofNat 8 lit0.length]) ∧
    (RODataAtomLoaded atom pl ⊢
      ptsTo (pl.atomAddr atom.id + BitVec.ofNat 64 (1 + lit0.length)) .discarded [0xc0#8]) ∧
    (RODataAtomLoaded atom pl ⊢
      ptsTo (pl.atomAddr atom.id + BitVec.ofNat 64 (2 + lit0.length)) .discarded [0x00#8]) ∧
    (RODataAtomLoaded atom pl ⊢
      ⌜(pl.atomAddr atom.id + 1#64).toNat + lit0.length ≤ 2 ^ 64⌝) := by
  have hlen : atom.size = lit0.length + 3 := by
    rw [← hsz, htpl]; simp [fmtTemplate1Bytes]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hs := roDataAtomLoaded_extract_slice (atom := atom) (pl := pl) (off := 0) (len := 1)
      (by omega) hrel (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, htpl] at hs
    simpa [fmtTemplate1Bytes] using hs
  · have hs := roDataAtomLoaded_extract_slice (atom := atom) (pl := pl)
      (off := 1 + lit0.length) (len := 1) (by omega) hrel (by omega)
    have hdrop : (atom.bytes.drop (1 + lit0.length)).take 1 = [0xc0#8] := by
      rw [htpl, fmtTemplate1Bytes, Nat.add_comm 1 lit0.length]; simp
    rwa [hdrop] at hs
  · have hs := roDataAtomLoaded_extract_slice (atom := atom) (pl := pl)
      (off := 2 + lit0.length) (len := 1) (by omega) hrel (by omega)
    have hdrop : (atom.bytes.drop (2 + lit0.length)).take 1 = [0x00#8] := by
      rw [htpl, fmtTemplate1Bytes,
        show 2 + lit0.length = (lit0 ++ [0xc0#8]).length + 1 by simp; omega,
        show lit0 ++ [0xc0#8, 0x00#8] = (lit0 ++ [0xc0#8]) ++ [0x00#8] by simp]
      simp
    rwa [hdrop] at hs
  · refine Entails.trans (roDataAtomLoaded_bounds atom pl)
      (pure_elim fun ⟨_, hb⟩ => pure_intro ?_)
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (pl.atomAddr atom.id).toNat + 1 < 2 ^ 64; omega)]
    change (pl.atomAddr atom.id).toNat + 1 + lit0.length ≤ 2 ^ 64; omega

@[expose] def formatInnerTpl1Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (argRes : SepProp)
    (piecesPtr argsPtr valPtr fmtFn sretPtr : BitVec 64)
    (pa sa physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = piecesPtr ∧ rb.x1 = argsPtr ∧ rb.x8 = sretPtr ∧
      argsPtr.toNat % 8 = 0 ∧ argsPtr.toNat + 16 ≤ 2 ^ 64 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
    ptsToUninit sretPtr 24 ∗
    ptsTo argsPtr .full (leBytes64 valPtr ++ leBytes64 fmtFn) ∗
    argRes ∗ m.Heap pa sa
  post := fun _ _ =>
    ∃ₛ fmtBytes : List (BitVec 8), ∃ₛ physAfter slotsAfter : Nat,
      ⌜pa - physNeed ≤ physAfter ∧ sa - slotsNeed ≤ slotsAfter⌝ ∗
      RustVecU8Own m.Block sretPtr .full fmtBytes ∗
      ptsTo argsPtr .full (leBytes64 valPtr ++ leBytes64 fmtFn) ∗
      argRes ∗ m.Heap physAfter slotsAfter

private abbrev rustStdFormatInnerAtom : AtomSep.ObjLink.CodeAtom :=
  VerifiedLibraries.RustStd.rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom

private def formatInnerTwinRemap : PlRemap :=
  { atoms := [
      (rustStdFormatInnerAtom.id, .atom formatInnerAtom.id 0),
      (VerifiedLibraries.RustStd.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34AtomId,
        .atom allocCliStringVtableAtom.id 0),
      (VerifiedLibraries.RustStd.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_35AtomId,
        .atom Generated.Runtime.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_35AtomId 0),
      (VerifiedLibraries.RustStd.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_6AtomId,
        .atom Generated.Runtime.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_6AtomId 0),
      (VerifiedLibraries.RustStd.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_37AtomId,
        .atom Generated.Runtime.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_37AtomId 0)
    ] }

private theorem format_inner_tpl1_ruststd_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (argStackNeed : Nat) (argRes : SepProp) (piecesPtr : BitVec 64) (lit0 : List (BitVec 8))
    (argsPtr valPtr fmtFn sretPtr : BitVec 64) (pa sa physNeed slotsNeed stackNeed : Nat)
    (h16 : 16 ≤ lit0.length) (h128 : lit0.length < 128)
    (hb0 : ctx ⊢ ptsTo piecesPtr .discarded [BitVec.ofNat 8 lit0.length])
    (hb1 : ctx ⊢ ptsTo (piecesPtr + BitVec.ofNat 64 (1 + lit0.length)) .discarded [0xc0#8])
    (hb2 : ctx ⊢ ptsTo (piecesPtr + BitVec.ofNat 64 (2 + lit0.length)) .discarded [0x00#8])
    (hcode : ctx ⊢ CodeAtomLoaded rustStdFormatInnerAtom pl)
    (hven_e8 : pl.veneerAt rustStdFormatInnerAtom.id 0xe8 = none)
    (hven_f8 : pl.veneerAt rustStdFormatInnerAtom.id 0xf8 = none)
    (hven_124 : pl.veneerAt rustStdFormatInnerAtom.id 0x124 = none)
    (hshim : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2") ctx
      rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") ctx
      (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed))
    (hstk_alloc : 96 + m.mallocStackNeed ≤ stackNeed)
    (hstk_fw : 96 + (112 + Nat.max argStackNeed (144 + Nat.max m.mallocStackNeed m.reallocStackNeed)) ≤ stackNeed)
    (hpa_init : mallocPhysCost (2 * lit0.length) ≤ physNeed)
    (hsa_init : mallocSlotsCost (2 * lit0.length) ≤ slotsNeed)
    (hfw : ∀ (dataPtr : BitVec 64), dataPtr.toNat % 8 = 0 → dataPtr.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
        (fmtWriteTpl1CustomSpec (144 + Nat.max m.mallocStackNeed m.reallocStackNeed) argStackNeed
          argRes
          (StringRecvAt m dataPtr (2 * lit0.length) []
            (pa - mallocPhysCost (2 * lit0.length)) (sa - mallocSlotsCost (2 * lit0.length)))
          (∃ₛ (capF : Nat) (bsF : List (BitVec 8)),
            StringRecvAt m dataPtr capF bsF (pa - physNeed) (sa - slotsNeed))
          lit0 dataPtr (pl.atomAddr VerifiedLibraries.RustStd.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34AtomId)
          piecesPtr argsPtr valPtr fmtFn .full)) :
    AbiCallOk onExit (pl.atomAddr rustStdFormatInnerAtom.id) ctx
      (formatInnerTpl1Spec m argRes piecesPtr argsPtr valPtr fmtFn sretPtr
        pa sa physNeed slotsNeed stackNeed) := by
  let fwStack := 112 + Nat.max argStackNeed (144 + Nat.max m.mallocStackNeed m.reallocStackNeed)
  let vtableAddr := pl.atomAddr VerifiedLibraries.RustStd.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34AtomId
  let symAddr : SymId → BitVec 64
    | 0 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2"
    | 1 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc"
    | 2 => pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write"
    | 3 => vtableAddr
    | _ => pl.atomAddr rustStdFormatInnerAtom.id
  let stackOf : SymId → Nat
    | 0 => 0
    | 1 => m.mallocStackNeed
    | 2 => fwStack
    | _ => 96 + Nat.max m.mallocStackNeed fwStack
  let shimPreFn : List (BitVec 64) → SepProp | [] => emp | _ => ⌜False⌝
  let shimPostFn : List (BitVec 64) → List (BitVec 64) → SepProp | [], [] => emp | _, _ => ⌜False⌝
  let allocPreFn : List (BitVec 64) → SepProp
    | [x0, x1] =>
      let req := x0.toNat; let align := x1.toNat
      ⌜1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
        mallocPhysCost req ≤ pa ∧ mallocSlotsCost req ≤ sa⌝ ∗ m.Heap pa sa
    | _ => ⌜False⌝
  let allocPostFn : List (BitVec 64) → List (BitVec 64) → SepProp
    | [x0, _], [ptr] =>
      let req := x0.toNat
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
      ptsToUninit ptr req ∗ m.Block ptr req ∗
      m.Heap (pa - mallocPhysCost req) (sa - mallocSlotsCost req)
    | _, _ => ⌜False⌝
  let FwIdx := { p : BitVec 64 // p.toNat % 8 = 0 ∧ p.toNat + 24 ≤ 2 ^ 64 }
  let fwPreFn : FwIdx → List (BitVec 64) → SepProp
    | ⟨dp, _⟩, [x0, x1, x2, x3] =>
      ⌜x0 = dp ∧ x1 = vtableAddr ∧ x2 = piecesPtr ∧ x3 = argsPtr ∧
        1 ≤ lit0.length ∧ lit0.length < 128 ∧ argsPtr.toNat % 8 = 0⌝ ∗
      ptsTo argsPtr .full (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ argRes ∗
      StringRecvAt m dp (2 * lit0.length) []
        (pa - mallocPhysCost (2 * lit0.length)) (sa - mallocSlotsCost (2 * lit0.length))
    | _, _ => ⌜False⌝
  let fwPostFn : FwIdx → List (BitVec 64) → List (BitVec 64) → SepProp
    | ⟨dp, _⟩, _, [r0] =>
      ptsTo argsPtr .full (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ argRes ∗
      ⌜r0.truncate 32 = 0#32⌝ ∗
      (∃ₛ (capF : Nat) (bsF : List (BitVec 8)),
        StringRecvAt m dp capF bsF (pa - physNeed) (sa - slotsNeed))
    | _, _, _ => ⌜False⌝
  let ext0 := Arm64EnvCtx.empty symAddr rustStdCallConvTable
  let ext1 := ext0.withCall 0 (ccId_gpr 0 0) (mkV4GprSpec (ccId_gpr 0 0) 0 0 shimPreFn shimPostFn)
  let ext2 := ext1.withCall 1 (ccId_gpr 2 1) (mkV4GprSpec (ccId_gpr 2 1) 2 1 allocPreFn allocPostFn)
  let ext := ext2.withCallFam 2 (ccId_gpr 4 1)
    (fun (d : FwIdx) => mkV4GprSpec (ccId_gpr 4 1) 4 1 (fwPreFn d) (fwPostFn d))
  have hExt1 : Arm64ExtSound onExit ctx ext1 stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_empty symAddr rustStdCallConvTable stackOf)
      rfl (Nat.le_refl 0)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim
  have hExt2 : Arm64ExtSound onExit ctx ext2 stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr hExt1 rfl (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) halloc
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr hExt2 rfl (fun _ => Nat.le_refl _)
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl) (fun d => hfw d.1 d.2.1 d.2.2)
  let abPred : (AllocaId → BitVec 64) → Prop :=
    fun ab => ∀ s, (ab s).toNat % 16 = (if s == 0 then 8 else 0)
  let prog : MidProg := MidProg.add MidProg.empty 4
    { fn := formatInner_l2, cc := ccId_sret 2, abPred := abPred }
  have hLinked : Arm64ProgLinked onExit ctx prog ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl ?_
    intro envCtx hSym _ _ hEnv
    exact formatInner_lower_l2 pl ctx envCtx m.mallocStackNeed fwStack hcode
      hven_e8 hven_f8 hven_124 (by rw [hSym]; rfl)
      (fun sig spec hSig hCall => ⟨rfl, by
        have := hEnv 0 (ccId_gpr 0 0) VerifiedLibraries.RustStd.cc0_0 sig spec rfl hSig hCall
        simpa [ext, ext2, ext1, ext0, Arm64EnvCtx.withCallFam, Arm64EnvCtx.withCall, Arm64EnvCtx.empty,
          symAddr, AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase] using this⟩)
      (fun sig spec hSig hCall => ⟨rfl, by
        have := hEnv 1 (ccId_gpr 2 1) VerifiedLibraries.RustStd.cc2_1 sig spec rfl hSig hCall
        simpa [ext, ext2, ext1, ext0, Arm64EnvCtx.withCallFam, Arm64EnvCtx.withCall, Arm64EnvCtx.empty,
          symAddr, AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase] using this⟩)
      (fun sig spec hSig hCall => ⟨rfl, by
        have := hEnv 2 (ccId_gpr 4 1) VerifiedLibraries.RustStd.cc4_1 sig spec rfl hSig hCall
        simpa [ext, ext2, ext1, ext0, Arm64EnvCtx.withCallFam, Arm64EnvCtx.withCall, Arm64EnvCtx.empty,
          symAddr, AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase] using this⟩)
  have hStackLe : stackOf 4 ≤ stackNeed := by
    change 96 + Nat.max m.mallocStackNeed fwStack ≤ stackNeed
    simp only [Nat.max_def]; split <;> omega
  refine abiCallOk_of_wpProgCall_sret (sym := 4) (ccId := ccId_sret 2) (nArgs := 2) (tp := 0#64)
    hLinked rfl hStackLe
    (fun sret xs => match xs with
      | [x0, x1] =>
        ⌜x0 = piecesPtr ∧ x1 = argsPtr ∧ sret = sretPtr ∧
          argsPtr.toNat % 8 = 0 ∧ argsPtr.toNat + 16 ≤ 2 ^ 64 ∧
          sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
          physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
        ptsToUninit sretPtr 24 ∗
        ptsTo argsPtr .full (leBytes64 valPtr ++ leBytes64 fmtFn) ∗
        argRes ∗ m.Heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ =>
      ∃ₛ fmtBytes : List (BitVec 8), ∃ₛ physAfter slotsAfter : Nat,
        ⌜pa - physNeed ≤ physAfter ∧ sa - slotsNeed ≤ slotsAfter⌝ ∗
        RustVecU8Own m.Block sretPtr .full fmtBytes ∗
        ptsTo argsPtr .full (leBytes64 valPtr ++ leBytes64 fmtFn) ∗
        argRes ∗ m.Heap physAfter slotsAfter)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro sret xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hlen
  dsimp only
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜x0 = piecesPtr ∧ x1 = argsPtr ∧ sret = sretPtr ∧
      argsPtr.toNat % 8 = 0 ∧ argsPtr.toNat + 16 ≤ 2 ^ 64 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
    (ctx ∗ ptsToUninit sretPtr 24 ∗
      ptsTo argsPtr .full (leBytes64 valPtr ++ leBytes64 fmtFn) ∗
      argRes ∗ m.Heap pa sa)) ?_
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hsret, hargs_al, _hargs_bnd, hsret_al, hsret_bnd, hpa, hsa⟩ => ?_
  subst x0 x1 sret
  prog_inline; intro ab hab; dsimp only [List.map]; prog_enter
  have hab_al : (ab 0).toNat % 8 = 0 := by have h := hab 0; simp at h; omega
  have halloca_eq : ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep formatInner_l2.allocas ab =
      (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 24 ∗ emp) := rfl
  rw [halloca_eq]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun hab_bnd => ?_
  have hdup3 : ctx ⊢
      ptsTo piecesPtr .discarded [BitVec.ofNat 8 lit0.length] ∗
      ptsTo (piecesPtr + BitVec.ofNat 64 (1 + lit0.length)) .discarded [0xc0#8] ∗
      ptsTo (piecesPtr + BitVec.ofNat 64 (2 + lit0.length)) .discarded [0x00#8] := by
    refine Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) ?_
    refine AtomSep.sepConj_mono hb0 ?_
    refine Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) ?_
    exact AtomSep.sepConj_mono hb1 hb2
  refine Entails.trans (by sep_perm : _ ⊢ ctx ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hdup3) ?_
  prog_steps_block
  have hargs_bit0 : (argsPtr &&& 1#64 != 0#64) = false := by
    rw [bne_eq_false_iff_eq]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    change argsPtr.toNat &&& 1 = 0
    rw [Nat.and_one_is_mod]; omega
  simp only [hargs_bit0, Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  have hb0_ne0 : (BitVec.zeroExtend 32 (BitVec.ofNat 8 lit0.length) == 0#32) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega
  simp only [hb0_ne0, Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  prog_steps_block
  have hb0_zext : BitVec.zeroExtend 64 (BitVec.ofNat 8 lit0.length) = BitVec.ofNat 64 lit0.length := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hb0_lo : ((BitVec.ofNat 64 lit0.length &&& 0x80#64) == 0#64) = true := by
    rw [beq_iff_eq]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat]
    by_cases h7 : i = 7
    · subst h7; simp [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h128]
    · have : (128 : Nat).testBit i = false := by
        rcases (by omega : i < 7 ∨ 7 < i) with hlt7 | hgt7
        · rw [Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 128 = 2 ^ i * (2 * 2 ^ (6 - i)) := by
            rw [← Nat.pow_succ', ← Nat.pow_add, show i + (6 - i + 1) = 7 by omega]
          rw [hpow, Nat.mul_div_cancel_left _ (Nat.two_pow_pos i)]; simp [Nat.mul_mod_right]
        · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt]
          · rfl
          · exact lt_of_lt_of_le (by decide : 128 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega : 8 ≤ i))
      simp [this]
  have hand255 : BitVec.ofNat 64 lit0.length &&& 255#64 = BitVec.ofNat 64 lit0.length := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    have hmod : lit0.length % 2 ^ 64 = lit0.length := by omega
    rw [hmod]
    change lit0.length &&& (2 ^ 8 - 1) = lit0.length
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  simp only [hb0_zext, hb0_lo, ↓reduceIte]
  prog_steps_block
  rw [hand255]
  have hptr1 : piecesPtr + 1#64 + BitVec.ofNat 64 lit0.length =
      piecesPtr + BitVec.ofNat 64 (1 + lit0.length) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hptr1]
  prog_steps_block
  prog_branch_false by decide
  prog_steps_block
  prog_branch_false by decide
  prog_steps_block
  prog_branch_true by decide
  prog_steps_block
  have hptr2 : piecesPtr + BitVec.ofNat 64 (1 + lit0.length) + 1#64 =
      piecesPtr + BitVec.ofNat 64 (2 + lit0.length) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hne0_64 : (BitVec.ofNat 64 lit0.length != 0#64) = true := by
    rw [bne_iff_ne]; intro h; have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this; change lit0.length % 2 ^ 64 = 0 at this; omega
  simp only [show [192#8][0] = (192#8 : BitVec 8) from rfl]
  simp only [hne0_64, ↓reduceIte, hptr2,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (192#8 : BitVec 8)) >>> 1 &&& 2#32) = 0#64 by decide,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (192#8 : BitVec 8)) >>> 2 &&& 2#32) = 0#64 by decide,
    show BitVec.zeroExtend 64 (ProofLib.V4.bvRbit (BitVec.truncate 32 (BitVec.zeroExtend 64 (192#8 : BitVec 8)) &&& 3#32) >>> 29) = 0#64 by decide,
    show BitVec.zeroExtend 64 (0#32 : BitVec 32) = 0#64 from rfl,
    BitVec.add_zero]
  prog_steps_block
  prog_branch_true by decide
  prog_steps_block
  prog_steps_block
  have hshl1 : BitVec.ofNat 64 lit0.length <<< 1 = BitVec.ofNat 64 (2 * lit0.length) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hbit63 : ((BitVec.ofNat 64 (2 * lit0.length) &&& 0x8000000000000000#64) != 0#64) = false := by
    rw [bne_eq_false_iff_eq]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat]
    by_cases h63 : i = 63
    · subst h63; simp [Nat.testBit_eq_decide_div_mod_eq]; omega
    · have : (0x8000000000000000 : Nat).testBit i = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 0x8000000000000000 = 2 ^ i * (2 * 2 ^ (62 - i)) := by
          rw [← Nat.pow_succ', ← Nat.pow_add, show i + (62 - i + 1) = 63 by omega]
        rw [hpow, Nat.mul_div_cancel_left _ (Nat.two_pow_pos i)]; simp [Nat.mul_mod_right]
      simp [this]
  have h2nz : (BitVec.ofNat 64 (2 * lit0.length) == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this; change (2 * lit0.length) % 2 ^ 64 = 0 at this; omega
  simp only [hshl1, hbit63, Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  simp only [h2nz, Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  have hShimCall : ext.calls 0 (ccId_gpr 0 0) (mkV4GprSpec (ccId_gpr 0 0) 0 0 shimPreFn shimPostFn) :=
    Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  have hAllocCall : ext.calls 1 (ccId_gpr 2 1) (mkV4GprSpec (ccId_gpr 2 1) 2 1 allocPreFn allocPostFn) :=
    Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  have hFwCall : ext.calls 2 (ccId_gpr 4 1) (mkV4GprSpec (ccId_gpr 4 1) 4 1
      (fwPreFn ⟨ab 0, hab_al, hab_bnd⟩) (fwPostFn ⟨ab 0, hab_al, hab_bnd⟩)) :=
    Or.inl ⟨rfl, rfl, ⟨⟨ab 0, hab_al, hab_bnd⟩, rfl⟩⟩
  prog_ext_call! hShimCall
  intro rets; rcases rets with _ | ⟨_, _⟩
  swap
  · dsimp only [mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
  dsimp only [mkV4GprSpec, matchGprList, shimPostFn]
  prog_steps_block
  have h2_toNat : (BitVec.ofNat 64 (2 * lit0.length)).toNat = 2 * lit0.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h1_toNat : (1#64 : BitVec 64).toNat = 1 := rfl
  have _ha1 : 1 ≤ (BitVec.ofNat 64 (2 * lit0.length)).toNat := by omega
  have _ha2 : (BitVec.ofNat 64 (2 * lit0.length)).toNat ≤ MAX_MALLOC_REQ := by
    rw [h2_toNat]; dsimp [MAX_MALLOC_REQ]; omega
  have _ha3 : (1#64 : BitVec 64).toNat ≤ 16 := by decide
  have _ha4 : (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 (2 * lit0.length)).toNat := by omega
  have _ha5 : mallocPhysCost (BitVec.ofNat 64 (2 * lit0.length)).toNat ≤ pa := by rw [h2_toNat]; omega
  have _ha6 : mallocSlotsCost (BitVec.ofNat 64 (2 * lit0.length)).toNat ≤ sa := by rw [h2_toNat]; omega
  prog_ext_call! hAllocCall => allocPtr
  rw [h2_toNat]
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜allocPtr ≠ 0#64 ∧ allocPtr.toNat % 16 = 0 ∧
      allocPtr.toNat + 2 * lit0.length ≤ USER_VA_LIMIT ∧
      allocPtr.toNat + 2 * lit0.length ≤ 2 ^ 64⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨hbuf_nz, _, _, hbuf_bnd⟩ => ?_
  prog_steps_block
  have hptr_bne0 : (allocPtr != 0#64) = true := bne_iff_ne.mpr hbuf_nz
  simp only [hptr_bne0, ↓reduceIte]
  have hab_sp : ptsToUninit (ab 0) 24 =
      (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 8) :=
    ptsToUninit_add (addr := ab 0) (m := 16) (n := 8) (by decide)
  rw [hab_sp]
  prog_steps_block
  have hrecv_in := stringRecvAt_alloc_intro m (ab 0) allocPtr (2 * lit0.length)
    (pa - mallocPhysCost (2 * lit0.length)) (sa - mallocSlotsCost (2 * lit0.length))
    hab_al hab_bnd (by omega) (by dsimp [MAX_MALLOC_REQ]; omega) hbuf_nz hbuf_bnd
  dsimp only [ProofLib.V4.Val.encodeLE]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 (ab 0) .full (BitVec.ofNat 64 (2 * lit0.length)) ∗
      ptsToU64 (ab 0 + 8#64) .full allocPtr ∗
      ptsToU64 (ab 0 + 16#64) .full 0#64 ∗
      ptsToUninit allocPtr (2 * lit0.length) ∗ m.Block allocPtr (2 * lit0.length) ∗
      m.Heap (pa - mallocPhysCost (2 * lit0.length)) (sa - mallocSlotsCost (2 * lit0.length))) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hrecv_in) ?_
  have hvt3 : (ProofLib.Core.V5.progArch arm64V4Arch ProofLib.V4.LeakModel.erased prog ext { } fun o _ => onExit o).symAddr
      ext 3 = vtableAddr := rfl
  rw [hvt3]
  have _hfw_pure : ab 0 = ab 0 ∧ vtableAddr = vtableAddr ∧ piecesPtr = piecesPtr ∧ argsPtr = argsPtr ∧
      1 ≤ lit0.length ∧ lit0.length < 128 ∧ argsPtr.toNat % 8 = 0 :=
    ⟨rfl, rfl, rfl, rfl, by omega, h128, hargs_al⟩
  prog_ext_call! hFwCall => fwRet
  refine Entails.trans (by sep_perm : _ ⊢ ⌜fwRet.truncate 32 = 0#32⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun hw0 => ?_
  prog_steps_block
  have hw0_ne : (fwRet.truncate 32 != 0#32) = false := by rw [hw0]; decide
  simp only [hw0_ne, Bool.false_eq_true, ↓reduceIte]
  refine Entails.trans (by sep_perm : _ ⊢
    (∃ₛ (capF : Nat) (bsF : List (BitVec 8)),
      StringRecvAt m (ab 0) capF bsF (pa - physNeed) (sa - slotsNeed)) ∗ _) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun capF => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun bsF => ?_
  dsimp only [StringRecvAt, StringBufAt]
  rw [sepExists_sepConj_left]; refine sepExists_elim fun bufF => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun paF => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun saF => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜pa - physNeed ≤ paF ∧ sa - slotsNeed ≤ saF⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨hpaF, hsaF⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜(ab 0).toNat % 8 = 0 ∧ (ab 0).toNat + 24 ≤ 2 ^ 64 ∧
      bsF.length ≤ capF ∧ capF ≤ MAX_MALLOC_REQ ∧ bufF ≠ 0#64 ∧ bufF.toNat + capF ≤ 2 ^ 64⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨_, _, hlenF, hmaxF, hnzF, hbndF⟩ => ?_
  have hm16 : (ptsToU64 (ab 0) .full (BitVec.ofNat 64 capF) ∗
      ptsToU64 (ab 0 + 8#64) .full bufF) =
      ptsTo (ab 0) .full (leBytes64 (BitVec.ofNat 64 capF) ++ leBytes64 bufF) := by
    dsimp only [ptsToU64]
    have hp := ptsTo_append (addr := ab 0) (dq := .full)
      (bs1 := leBytes64 (BitVec.ofNat 64 capF)) (bs2 := leBytes64 bufF) (by simp)
    rw [length_leBytes64] at hp; exact hp.symm
  have hsret_sp : ptsToUninit sretPtr 24 =
      (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 8) :=
    ptsToUninit_add (addr := sretPtr) (m := 16) (n := 8) (by decide)
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 (ab 0) .full (BitVec.ofNat 64 capF) ∗ ptsToU64 (ab 0 + 8#64) .full bufF) ∗
    ptsToUninit sretPtr 24 ∗ _) ?_
  rw [hm16, hsret_sp]
  prog_steps_block
  dsimp only [matchGprList]
  have hsret_u64 : ptsTo sretPtr .full
      (ProofLib.V4.Val.encodeLE .w128
        (ProofLib.V4.Val.decodeLE .w128 (leBytes64 (BitVec.ofNat 64 capF) ++ leBytes64 bufF))) =
      (ptsToU64 sretPtr .full (BitVec.ofNat 64 capF) ∗ ptsToU64 (sretPtr + 8#64) .full bufF) := by
    rw [ProofLib.V4.Val.encodeLE_decodeLE (w := .w128) (by simp)]
    dsimp only [ptsToU64]
    have hp := ptsTo_append (addr := sretPtr) (dq := .full)
      (bs1 := leBytes64 (BitVec.ofNat 64 capF)) (bs2 := leBytes64 bufF) (by simp)
    rwa [length_leBytes64] at hp
  have hvec :
      (ptsToU64 sretPtr .full (BitVec.ofNat 64 capF) ∗
        ptsToU64 (sretPtr + 8#64) .full bufF ∗
        ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 bsF.length) ∗
        (if capF = 0 then emp
         else ptsTo bufF .full bsF ∗
           ptsToUninit (bufF + BitVec.ofNat 64 bsF.length) (capF - bsF.length) ∗
           m.Block bufF capF)) ⊢
      RustVecU8Own m.Block sretPtr .full bsF :=
    Entails.trans
      (pure_sepConj_intro_left ⟨hsret_al, hsret_bnd, hlenF, hmaxF, hnzF, hbndF⟩ Entails.rfl)
      (stringBufAt_to_rustVecU8Own m.Block sretPtr bufF capF bsF)
  have hab_reclaim :
      (ptsTo (ab 0) .full (leBytes64 (BitVec.ofNat 64 capF) ++ leBytes64 bufF) ∗
        ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 bsF.length)) ⊢
      |==> (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 8) := by
    have h16 := ptsTo_uninit_of_full (ab 0) (leBytes64 (BitVec.ofNat 64 capF) ++ leBytes64 bufF)
    have h8 := ptsTo_uninit_of_full (ab 0 + 16#64) (leBytes64 (BitVec.ofNat 64 bsF.length))
    simp only [List.length_append, length_leBytes64] at h16 h8
    refine Entails.trans (AtomSep.sepConj_mono h16 h8) ?_
    refine Entails.trans (bupd_frame_r _ _) ?_
    exact Entails.trans (AtomSep.bupd_mono (bupd_frame_l _ _)) (Entails.of_eq (AtomSep.bupd_trans _))
  rw [hsret_u64]
  dsimp only [ProofLib.V4.Val.encodeLE]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo (ab 0) .full (leBytes64 (BitVec.ofNat 64 capF) ++ leBytes64 bufF) ∗
      ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 bsF.length)) ∗
    (ptsToU64 sretPtr .full (BitVec.ofNat 64 capF) ∗
      ptsToU64 (sretPtr + 8#64) .full bufF ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 bsF.length) ∗
      (if capF = 0 then emp
       else ptsTo bufF .full bsF ∗
         ptsToUninit (bufF + BitVec.ofNat 64 bsF.length) (capF - bsF.length) ∗
         m.Block bufF capF)) ∗
    ptsTo argsPtr .full (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ argRes ∗ m.Heap paF saF ∗ _) ?_
  refine Entails.trans (AtomSep.sepConj_mono hab_reclaim
    (AtomSep.sepConj_mono hvec Entails.rfl)) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  refine AtomSep.bupd_mono ?_
  refine AtomSep.sepConj_mono (pure_sepConj_intro_left hab_bnd (by rw [sepConj_emp]; exact Entails.rfl)) ?_
  refine Entails.trans ?_ (sepExists_intro _ bsF)
  refine Entails.trans ?_ (sepExists_intro _ paF)
  refine Entails.trans ?_ (sepExists_intro _ saF)
  refine pure_sepConj_intro_left ⟨hpaF, hsaF⟩ ?_
  sep_cancel

theorem format_inner_tpl1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (argStackNeed : Nat) (argRes : SepProp) (tplAtom : ObjDataAtom) (lit0 : List (BitVec 8))
    (argsPtr valPtr fmtFn sretPtr : BitVec 64) (pa sa physNeed slotsNeed stackNeed : Nat)
    (h16 : 16 ≤ lit0.length) (h128 : lit0.length < 128)
    (hrel : tplAtom.relocs = []) (hsz : tplAtom.bytes.length = tplAtom.size)
    (htpl : tplAtom.bytes = fmtTemplate1Bytes lit0)
    (hro : ctx ⊢ RODataAtomLoaded tplAtom pl)
    (hrt : RuntimeSatisfiesModule pl) (hplFmt : CliRuntimeFmtPlacement pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx)
    (hfmt_ctx : ctx ⊢ CliRuntimeFmtCtx pl)
    (hstk_alloc : 96 + m.mallocStackNeed ≤ stackNeed)
    (hstk_fw : 96 + (112 + Nat.max argStackNeed (144 + Nat.max m.mallocStackNeed m.reallocStackNeed)) ≤ stackNeed)
    (hpa_init : mallocPhysCost (2 * lit0.length) ≤ physNeed)
    (hsa_init : mallocSlotsCost (2 * lit0.length) ≤ slotsNeed)
    (hfw : ∀ (dataPtr : BitVec 64), dataPtr.toNat % 8 = 0 → dataPtr.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
        (fmtWriteTpl1CustomSpec (144 + Nat.max m.mallocStackNeed m.reallocStackNeed) argStackNeed
          argRes
          (StringRecvAt m dataPtr (2 * lit0.length) []
            (pa - mallocPhysCost (2 * lit0.length)) (sa - mallocSlotsCost (2 * lit0.length)))
          (∃ₛ (capF : Nat) (bsF : List (BitVec 8)),
            StringRecvAt m dataPtr capF bsF (pa - physNeed) (sa - slotsNeed))
          lit0 dataPtr (pl.atomAddr allocCliStringVtableAtom.id)
          (pl.atomAddr tplAtom.id) argsPtr valPtr fmtFn .full)) :
    AbiCallOk onExit (pl.symAddr allocFormatInnerSym) ctx
      (formatInnerTpl1Spec m argRes (pl.atomAddr tplAtom.id) argsPtr valPtr fmtFn sretPtr
        pa sa physNeed slotsNeed stackNeed) := by
  change AbiCallOk onExit (pl.symAddr "_RNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_inner") ctx _
  rw [hplFmt.sym_format_inner]
  have hcode : ctx ⊢ CodeAtomLoaded formatInnerAtom pl :=
    Entails.trans hfmt_ctx (by unfold CliRuntimeFmtCtx; sep_cancel)
  obtain ⟨hb0, hb1, hb2, _⟩ := tpl1_slices hrel hsz htpl
  have hpres : formatInnerTwinRemap.preservesMallocngSyms = true := by decide
  have hvt_eq : (formatInnerTwinRemap.apply pl).atomAddr
      VerifiedLibraries.RustStd.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34AtomId =
      pl.atomAddr allocCliStringVtableAtom.id := by
    rw [formatInnerTwinRemap.apply_atomAddr_of_lookup pl _ (t := .atom allocCliStringVtableAtom.id 0)
      (by
        dsimp only [formatInnerTwinRemap, List.lookup]
        rw [show (VerifiedLibraries.RustStd.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34AtomId ==
          rustStdFormatInnerAtom.id) = false by decide]
        simp)]
    simp [AtomSep.ObjLink.LinkPlacement.targetBase]
  exact abiCallOk_of_twin_entry (m := formatInnerTwinRemap) (aSrc := formatInnerAtom)
    (aDst := rustStdFormatInnerAtom) (by rfl_kernel)
    (format_inner_tpl1_ruststd_ok (pl := formatInnerTwinRemap.apply pl)
      (formatInnerTwinRemap.liftMallocng m hpres) argStackNeed argRes (pl.atomAddr tplAtom.id) lit0
      argsPtr valPtr fmtFn sretPtr pa sa physNeed slotsNeed stackNeed h16 h128
      (Entails.trans hro hb0) (Entails.trans hro hb1) (Entails.trans hro hb2)
      (ctx_codeAtomLoaded_of_checkTwin hcode (by rfl_kernel))
      (formatInnerTwinRemap.apply_no_veneers hplFmt.no_veneers _ _)
      (formatInnerTwinRemap.apply_no_veneers hplFmt.no_veneers _ _)
      (formatInnerTwinRemap.apply_no_veneers hplFmt.no_veneers _ _)
      (by rw [formatInnerTwinRemap.apply_symAddr_of_none pl _ rfl]; exact hrt.rust_no_alloc_shim_ok hrt_ctx)
      (by rw [formatInnerTwinRemap.apply_symAddr_of_none pl _ rfl]; exact hrt.rust_alloc_ok m pa sa hrt_ctx hm_ctx)
      hstk_alloc hstk_fw hpa_init hsa_init
      (fun dp hal hbnd => by
        rw [formatInnerTwinRemap.apply_symAddr_of_none pl _ rfl, hvt_eq]
        exact hfw dp hal hbnd))

end LibsignalBinary.Proofs.Cli.LinkExtProtocol3d
