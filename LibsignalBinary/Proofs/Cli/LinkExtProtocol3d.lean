/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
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

private theorem reaches_forget_ptsTo_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C Regs Tail Rest : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (len : Nat) {bs : List (BitVec 8)}
    (hperm : Tail ⊢ ptsTo addr .full bs ∗ Rest) (hlen : bs.length = len)
    (hk : Reaches onExit pc (C ∗ Regs ∗ (ptsToUninit addr len ∗ Rest)) post) :
    Reaches onExit pc (C ∗ Regs ∗ Tail) post := by
  subst hlen
  refine Reaches.bupd_left ?_ hk
  refine Entails.trans (sepConj_mono_right C (sepConj_mono_right Regs
    (Entails.trans hperm (Entails.trans
      (sepConj_mono_left Rest (ptsTo_uninit_of_full addr bs)) (bupd_frame_r _ _))))) ?_
  exact Entails.trans (sepConj_mono_right C (bupd_frame_l Regs _)) (bupd_frame_l C _)

set_option maxHeartbeats 400000 in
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
  have _ve8 := hplFmt.no_veneers formatInnerAtom.id 0xe8
  have _vf8 := hplFmt.no_veneers formatInnerAtom.id 0xf8
  have _v124 := hplFmt.no_veneers formatInnerAtom.id 0x124
  obtain ⟨hb0, hb1, hb2, _⟩ := tpl1_slices hrel hsz htpl
  obtain ⟨hcbz0, htbz7, handff, hne0, hnlo16, hlsl1, hbit63, h2nz⟩ := fi_len_props h16 h128
  have hshim := hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx
  have halloc := hrt.rust_alloc_ok m pa sa hrt_ctx hm_ctx
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [formatInnerTpl1Spec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx8, hargs_al, _hargs_bnd, hsret_al, hsret_bnd, hpa, hsa⟩ => ?_
  have ⟨_hal1, _hal2⟩ := bit0_b64_false_of_align8 hargs_al
  have _h96 : 96 ≤ stackNeed := by omega
  sym_stack_alloc 96; have hsp96 : 96 ≤ rb.sp.toNat := by assumption
  sym_steps 9
  rw [hx0, hx1, hx8]
  sym_branch htbnz_al
  all_goals try (exfalso; (first | rw [_hal1] at htbnz_al | rw [_hal2] at htbnz_al); cases htbnz_al; done)
  apply Reaches.with_ctx_ptsTo_discarded (Entails.trans hro hb0)
  sym_steps 1
  apply AtomSep.Reaches.drop_discarded_after_regs
  sym_branch hcbz_tag0
  all_goals try (exfalso; rw [hcbz0] at hcbz_tag0; cases hcbz_tag0; done)
  sym_steps 5
  sym_branch htbz_tag0
  all_goals try (exfalso; (first | rw [htbz7.1] at htbz_tag0 | rw [htbz7.2] at htbz_tag0); cases htbz_tag0; done)
  sym_steps 3
  rw [handff, BitVec.add_assoc,
    show 1#64 + BitVec.ofNat 64 lit0.length = BitVec.ofNat 64 (1 + lit0.length) by
      rw [← BitVec.ofNat_add]]
  apply Reaches.with_ctx_ptsTo_discarded (Entails.trans hro hb1)
  sym_steps 1
  apply AtomSep.Reaches.drop_discarded_after_regs
  sym_branch hcbz_c0
  all_goals try (exfalso; cases hcbz_c0; done)
  sym_steps 1
  sym_branch htbz_c0
  all_goals try (exfalso; cases htbz_c0; done)
  sym_steps 2
  sym_branch hbne_80
  all_goals try (exfalso; cases hbne_80; done)
  have hne0_bne : (BitVec.ofNat 64 lit0.length != 0#64) = true := by simp [bne, hne0]
  have hite_bne {α : Type} (a b : α) :
      (if (BitVec.ofNat 64 lit0.length != 0#64) = true then a else b) = a := by
    rw [hne0_bne]; rfl
  have hc0_9 :
      BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
              BitVec.zeroExtend 64 (BitVec.truncate 32 0#64))))) = 0#64 := rfl
  have hc0_1 :
      BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32
          (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then
            BitVec.zeroExtend 64
              (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 192#64) >>> 1))
          else
            if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then
              BitVec.zeroExtend 64 ((BitVec.truncate 32 192#64).sshiftRight 1)
            else
              BitVec.zeroExtend 64
                (BitVec.truncate 32
                  (BitVec.zeroExtend 64 (BitVec.truncate 32 192#64) >>> 1 &&&
                    BitVec.ofNat 64 (Nat.shiftLeft 1 31 - 1))))) &&&
          8589934594#64)) = 0#64 := rfl
  have hc0_2 :
      BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32
          (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then
            BitVec.zeroExtend 64
              (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 192#64) >>> 2))
          else
            if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then
              BitVec.zeroExtend 64 ((BitVec.truncate 32 192#64).sshiftRight 2)
            else
              BitVec.zeroExtend 64
                (BitVec.truncate 32
                  (BitVec.zeroExtend 64 (BitVec.truncate 32 192#64) >>> 2 &&&
                    BitVec.ofNat 64 (Nat.shiftLeft 1 30 - 1))))) &&&
          8589934594#64)) = 0#64 := rfl
  have hrev0 : reverseBits 0#32 = 0#32 := by
    unfold reverseBits Id.run
    dsimp only [bind, pure]
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    rfl
  have hc0_3 :
      BitVec.zeroExtend 64 (BitVec.truncate 32
        (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then
          BitVec.zeroExtend 64
            (BitVec.truncate 32
              (BitVec.zeroExtend 64
                  (reverseBits
                    (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 192#64) &&& 12884901891#64))) >>>
                29))
        else
          if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then
            BitVec.zeroExtend 64
              ((reverseBits
                    (BitVec.truncate 32
                      (BitVec.zeroExtend 64 (BitVec.truncate 32 192#64) &&& 12884901891#64))).sshiftRight
                29)
          else
            BitVec.zeroExtend 64
              (BitVec.truncate 32
                (BitVec.zeroExtend 64
                      (reverseBits
                        (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 192#64) &&& 12884901891#64))) >>>
                    29 &&&
                  BitVec.ofNat 64 (Nat.shiftLeft 1 3 - 1))))) = 0#64 := by
    change BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (reverseBits
          (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 192#64) &&& 12884901891#64))) >>> 29)))) = 0#64
    rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 192#64) &&& 12884901891#64) = 0#32 from rfl,
      hrev0]
    rfl
  sym_steps 14
  try rw [hite_bne]
  rw [hc0_9, hc0_1, hc0_2, hc0_3]
  simp only [BitVec.add_zero]
  rw [show 1 + lit0.length + 1 = 2 + lit0.length by omega]
  apply Reaches.with_ctx_ptsTo_discarded (Entails.trans hro hb2)
  sym_steps 1
  apply AtomSep.Reaches.drop_discarded_after_regs
  sym_branch hcbz_end
  all_goals try (exfalso; cases hcbz_end; done)
  sym_steps 3
  have _ := hnlo16
  sym_branch htbz_w9
  all_goals try (exfalso; (first | cases htbz_w9 | simp at htbz_w9); done)
  sym_steps 1
  have hubfm_lsl {α : Type} (a b : α) :
      (if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then a else b) = a := rfl
  have hubfm_eq {α : Type} (a b : α) :
      (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then a else b) = a := rfl
  try rw [hubfm_lsl]
  try rw [hubfm_eq]
  rw [hlsl1]
  sym_branch htbnz_63
  all_goals try (exfalso; rw [hbit63] at htbnz_63; cases htbnz_63; done)
  sym_branch hcbz_22
  all_goals try (exfalso; rw [h2nz] at hcbz_22; cases hcbz_22; done)
  have _hcap_sh : (0 : Nat) ≤ stackNeed - 96 := Nat.zero_le _
  sym_call hshim
  sym_steps 3
  have h2_toNat : (BitVec.ofNat 64 (2 * lit0.length)).toNat = 2 * lit0.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have _hcap_al : m.mallocStackNeed ≤ stackNeed - 96 := by omega
  have hpure_alloc :
      1 ≤ (BitVec.ofNat 64 (2 * lit0.length)).toNat ∧
      (BitVec.ofNat 64 (2 * lit0.length)).toNat ≤ MAX_MALLOC_REQ ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤
        (BitVec.ofNat 64 (2 * lit0.length)).toNat ∧
      mallocPhysCost (BitVec.ofNat 64 (2 * lit0.length)).toNat ≤ pa ∧
      mallocSlotsCost (BitVec.ofNat 64 (2 * lit0.length)).toNat ≤ sa := by
    rw [h2_toNat, show (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 from rfl]
    have hmax : 2 * lit0.length ≤ MAX_MALLOC_REQ := by
      dsimp [MAX_MALLOC_REQ]; omega
    exact ⟨by omega, hmax, by decide, by omega, by omega, by omega⟩
  sym_call halloc
  rw [h2_toNat]
  sym_branch hbr_oom
  · refine reaches_pure_4th fun ⟨hbuf_nz, _, _, hbuf_bnd⟩ => ?_
    let spF := rb.sp - 96#64
    have hdata_al : (spF + 8#64).toNat % 8 = 0 := by
      dsimp only [spF]; bv_omega
    have hdata_bnd : (spF + 8#64).toNat + 24 ≤ 2 ^ 64 := by
      dsimp only [spF]; bv_omega
    stack_frame split spF [8, 16, 8]
    sym_steps 7
    try rw [leBytes128_word128_pair]
    have hsp16 : ptsTo (spF + 8#64) .full
        (leBytes64 (BitVec.ofNat 64 (2 * lit0.length)) ++ leBytes64 rb_ret.x0) =
        (ptsToU64 (spF + 8#64) .full (BitVec.ofNat 64 (2 * lit0.length)) ∗
          ptsToU64 (spF + 16#64) .full rb_ret.x0) := by
      dsimp only [ptsToU64]
      have hp := ptsTo_append (addr := spF + 8#64) (dq := .full)
        (bs1 := leBytes64 (BitVec.ofNat 64 (2 * lit0.length))) (bs2 := leBytes64 rb_ret.x0) (by simp)
      rwa [length_leBytes64, show spF + 8#64 + BitVec.ofNat 64 8 = spF + 16#64 by bv_omega] at hp
    sep_rw [Entails.of_eq hsp16]
    have hrecv_in := stringRecvAt_alloc_intro m (spF + 8#64) rb_ret.x0
      (2 * lit0.length) (pa - mallocPhysCost (2 * lit0.length))
      (sa - mallocSlotsCost (2 * lit0.length)) hdata_al hdata_bnd
      (by omega) (by dsimp [MAX_MALLOC_REQ]; omega) hbuf_nz hbuf_bnd
    have hp16 : spF + 8#64 + 8#64 = spF + 16#64 := by bv_omega
    have hp24 : spF + 8#64 + 16#64 = spF + 24#64 := by bv_omega
    rw [hp16, hp24] at hrecv_in
    sep_rw [hrecv_in]
    have _hcap_fw :
        112 + Nat.max argStackNeed (144 + Nat.max m.mallocStackNeed m.reallocStackNeed) ≤
          stackNeed - 96 := by omega
    have hfw_call := hfw (spF + 8#64) hdata_al hdata_bnd
    sym_call hfw_call
    have hsp56 : rb.sp - 96#64 + 48#64 + 8#64 = spF + 56#64 := by dsimp only [spF]; bv_omega
    have hsp80 : spF + 56#64 + 24#64 = spF + 80#64 := by dsimp only [spF]; bv_omega
    rw [hsp56, hsp80]
    refine Reaches.mono_pre
      (P' := ⌜BitVec.truncate 32 rb_ret.x0 = 0#32⌝ ∗
        (ctx ∗ regsOwn _ ∗ StackBelow spF (stackNeed - 96) ∗
          ptsTo argsPtr .full (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ argRes ∗
          (∃ₛ (capF : Nat) (bsF : List (BitVec 8)),
            StringRecvAt m (spF + 8#64) capF bsF (pa - physNeed) (sa - slotsNeed)) ∗
          ptsToUninit spF 8 ∗
          ptsTo (spF + 80#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
          ptsToUninit (spF + 56#64) 8 ∗
          ptsTo (spF + 64#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
          ptsTo (spF + 48#64) .full (leBytes64 rb.x23) ∗
          ptsTo (spF + 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
          ptsToUninit sretPtr 24))
      (by sep_cancel)
      (Reaches.pure_left fun hw0_zero => ?_)
    sym_branch hcbnz_w0
    · exfalso; rw [hw0_zero] at hcbnz_w0; cases hcbnz_w0
    · refine Reaches.mono_pre (P' :=
          (∃ₛ (capF : Nat) (bsF : List (BitVec 8)),
            StringRecvAt m (spF + 8#64) capF bsF (pa - physNeed) (sa - slotsNeed)) ∗
          (ctx ∗ regsOwn _ ∗ StackBelow spF (stackNeed - 96) ∗
            ptsToUninit spF 8 ∗ ptsToUninit sretPtr 24 ∗
            ptsTo argsPtr .full (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ argRes ∗
            ptsTo (spF + 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
            ptsTo (spF + 48#64) .full (leBytes64 rb.x23) ∗
            ptsToUninit (spF + 56#64) 8 ∗
            ptsTo (spF + 64#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
            ptsTo (spF + 80#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)))
          (by sep_cancel) ?_
      rw [sepExists_sepConj_left]
      refine Reaches.exists_left fun capF => ?_
      rw [sepExists_sepConj_left]
      refine Reaches.exists_left fun bsF => ?_
      dsimp only [StringRecvAt, StringBufAt]
      rw [sepExists_sepConj_left]; refine Reaches.exists_left fun bufF => ?_
      rw [sepExists_sepConj_left]; refine Reaches.exists_left fun paF => ?_
      rw [sepExists_sepConj_left]; refine Reaches.exists_left fun saF => ?_
      rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hpaF, hsaF⟩ => ?_
      rw [sepConj_assoc, sepConj_assoc]
      refine Reaches.pure_left fun ⟨_, _, hlenF, hmaxF, hnzF, hbndF⟩ => ?_
      rw [hp16, hp24]
      have hm16 : (ptsToU64 (spF + 8#64) .full (BitVec.ofNat 64 capF) ∗
          ptsToU64 (spF + 16#64) .full bufF) =
          ptsTo (spF + 8#64) .full (leBytes64 (BitVec.ofNat 64 capF) ++ leBytes64 bufF) := by
        dsimp only [ptsToU64]
        have hp := ptsTo_append (addr := spF + 8#64) (dq := .full)
          (bs1 := leBytes64 (BitVec.ofNat 64 capF)) (bs2 := leBytes64 bufF) (by simp)
        rw [length_leBytes64, show spF + 8#64 + BitVec.ofNat 64 8 = spF + 16#64 by bv_omega] at hp
        exact hp.symm
      have hsret_sp : ptsToUninit sretPtr 24 =
          (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 8) :=
        ptsToUninit_add (addr := sretPtr) (m := 16) (n := 8) (by decide)
      sep_rw [Entails.of_eq hm16, Entails.of_eq hsret_sp]
      refine Reaches.mono_pre (by sep_cancel : _ ⊢
        ctx ∗ regsOwn _ ∗ (StackBelow spF (stackNeed - 96) ∗
          ptsToUninit spF 8 ∗
          ptsTo (spF + 8#64) .full (leBytes64 (BitVec.ofNat 64 capF) ++ leBytes64 bufF) ∗
          ptsToU64 (spF + 24#64) .full (BitVec.ofNat 64 bsF.length) ∗
          ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 8 ∗
          ptsTo (spF + 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
          ptsTo (spF + 48#64) .full (leBytes64 rb.x23) ∗
          ptsToUninit (spF + 56#64) 8 ∗
          ptsTo (spF + 64#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
          ptsTo (spF + 80#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
          ptsTo argsPtr .full (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ argRes ∗
          (if capF = 0 then emp
           else ptsTo bufF .full bsF ∗
             ptsToUninit (bufF + BitVec.ofNat 64 bsF.length) (capF - bsF.length) ∗
             m.Block bufF capF) ∗
          m.Heap paF saF)) ?_
      dsimp only [spF]
      sym_steps
      dsimp only [ptsToU64]
      refine reaches_forget_ptsTo_at (rb.sp - 96#64 + 8#64) 16
        (by sep_cancel; exact Entails.rfl) (by simp) ?_
      refine reaches_forget_ptsTo_at (rb.sp - 96#64 + 24#64) 8
        (by sep_cancel; exact Entails.rfl) (by simp) ?_
      have hj1 : (ptsToUninit (rb.sp - 96#64) 8 ∗ ptsToUninit (rb.sp - 96#64 + 8#64) 16) =
          ptsToUninit (rb.sp - 96#64) 24 :=
        (ptsToUninit_add (addr := rb.sp - 96#64) (m := 8) (n := 16) (by decide)).symm
      have hj2 : (ptsToUninit (rb.sp - 96#64) 24 ∗ ptsToUninit (rb.sp - 96#64 + 24#64) 8) =
          ptsToUninit (rb.sp - 96#64) 32 :=
        (ptsToUninit_add (addr := rb.sp - 96#64) (m := 24) (n := 8) (by decide)).symm
      sep_rw [Entails.of_eq hj1, Entails.of_eq hj2]
      sym_stack_free; sym_ret
      rw [AtomSep.Pure.leBytes128_append]
      have hsret_u64 : ptsTo sretPtr .full
          (leBytes64 (BitVec.ofNat 64 capF) ++ leBytes64 bufF) =
          (ptsToU64 sretPtr .full (BitVec.ofNat 64 capF) ∗
            ptsToU64 (sretPtr + 8#64) .full bufF) := by
        dsimp only [ptsToU64]
        have hp := ptsTo_append (addr := sretPtr) (dq := .full)
          (bs1 := leBytes64 (BitVec.ofNat 64 capF)) (bs2 := leBytes64 bufF) (by simp)
        rwa [length_leBytes64] at hp
      rw [hsret_u64]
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
      sep_rw [hvec]
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans ?_ (sepExists_intro _ bsF)
      refine Entails.trans ?_ (sepExists_intro _ paF)
      refine Entails.trans ?_ (sepExists_intro _ saF)
      exact pure_sepConj_intro_left ⟨hpaF, hsaF⟩ (by sep_perm)
  · have hx0_zero : rb_ret.x0 = 0#64 := by
      by_cases hz : rb_ret.x0 = 0#64
      · exact hz
      · have hbne : (rb_ret.x0 != 0#64) = true := bne_iff_ne.mpr hz
        rw [hbne] at hbr_oom; cases hbr_oom
    rw [hx0_zero]
    simp only [ne_eq, not_true_eq_false, false_and]
    exact reaches_contradict_false (by sep_cancel)

end LibsignalBinary.Proofs.Cli.LinkExtProtocol3d
