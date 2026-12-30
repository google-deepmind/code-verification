/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Core
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ErrorFmt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.MsgCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.LinkBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt1 -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx
import LibsignalBinary.Proofs.Cli.SpqrSendDefs
import LibsignalBinary.Proofs.Cli.LinkPanicHookPayload
import LibsignalBinary.Proofs.Cli.LinkExtProtocol2a1
import LibsignalBinary.Proofs.Cli.LinkExtProtocol2a
import LibsignalBinary.Proofs.Cli.LinkExtProtocol2b1
import LibsignalBinary.Proofs.Cli.LinkExtProtocol2b
import LibsignalBinary.Proofs.Cli.LinkExtProtocol3b
import LibsignalBinary.Proofs.Cli.LinkExtProtocol3d
import LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt2
import LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt4a

/-!
# `alloc::fmt::format::format_inner` Contracts (`Cli.LinkExtSpqrFmt`)

Instantiates `alloc_fmt_format_inner_u8_ok` (`Spqr.str1_1_offad3Atom`),
`alloc_fmt_format_inner_err_ok`, and `cli_spqr_fmt_inner_err_bounded_ok`
(`Cli.str1_1_off567Atom`) by reusing `Cli.LinkExtProtocol{2a,2b,3b,3d}` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk CodeAtomLoaded Dfrac Entails GName
  RODataAtomLoaded Reaches SepPersistent SepProp StackBelow
  pers_dup ptsTo ptsToU8 ptsToUninit
  pure_sepConj_elim_left pure_sepConj_intro_left regsOwn
  sepConj_assoc sepConj_elim_left sepConj_elim_right
  sepConj_mono_left sepConj_mono_right
  sepExists_elim sepExists_intro
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost
)
open CryptoVerification.LibsignalSpqrV1 (Error)
open CryptoVerification.SignalSession (Inputs Outcome OutcomeMatchesProcess)
open LibsignalBinary.Generated.Cli (str1_1_off567Atom)
open LibsignalBinary.Generated.Spqr (str1_1_offad3Atom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PanicHookLoadedCtx PanicHookPlacement)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrErrorOwn extDisplayU8Sym extFormatInnerSym spqrErrorFmtSym spqrErrorTag
)
open LibsignalBinary.Proofs.Spqr.ErrorFmt (
  SpqrErrorFmtCodeCtx SpqrErrorFmtPlacement fmtTemplate1Bytes litInvalidParams
)
open LibsignalBinary.Proofs.Spqr.MsgCodecDefs (allocFmtFormatInnerU8Spec)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (SpqrFullLoadedCtx)
open LibsignalBinary.Proofs.LinkBase (
  CliAllLoadedCtx LibsignalCliFullPlacement LibsignalCliStaticLoaded
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2OnExit cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendLoadedCtx allocFormatInnerSym)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (CliSpqrSendBudgets allocFmtFormatInnerErrSpec)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliSpqrSendBudgets)
open LibsignalBinary.Proofs.Cli.LinkPanicHookBase (PanicHookExtraCtx PanicHookExtraPlacement)
open LibsignalBinary.Proofs.Cli.LinkPanicHookPayload (align8_add)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (CliRuntimeFmtCtx CliRuntimeFmtPlacement)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2a1 (
  StringBufAt stringWriteNewCap stringWritePhysNeed stringWriteSlotsNeed
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2a (runtime_string_write_str_ok)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2b1 (
  StringRecvAt runtimeFormatterPadAtom runtimeStrDisplayAtom
  stringRecvAt_weaken_budget string_write_str_to_direct
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2b (
  direct_u8_display_ok formatDecimalNat_u8_len runtimeU8DisplayAtom
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol3b (
  bfmt_spqr_error_non_param_ok direct_spqr_error_invalid_params_ok
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol3d (
  doubleOwn_to_stringRecvAt formatInnerTpl1Spec format_inner_tpl1_ok
  mkRuntimeDoubleVtable nat_max_eq
  reallocPhysCost_le_2120500 reallocSlotsCost_le_36 stringRecvAt_to_doubleOwn
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded CliNonProtocolNoMlKemLoaded cliStartupPlacement_of_full
  libsignalCliStaticLoaded_to_nonProtocol nonProtocol_to_noMlKem
  noMlKem_to_cliAll noMlKem_to_panicHook noMlKem_to_panicHookExtra
  noMlKem_to_runtime noMlKem_to_spqrFull panicHookExtraPlacement_of_full
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt1 (
  allocCliStringVtableAtom allocCliStringWriteStrAtom allocCliWriteStrStack
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt2 (
  StringDoubleOwn allocCliStringVtable_props bfmtWriteStrSpec
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt4a (
  bfmt_write1_ok fmtWriteTpl1CustomSpec fmt_write_tpl1_custom_ok
)

/-! ## 1. Template Constants, Adapters, & Budgets -/

/-- Prefix literal (`39` B) of `Spqr.str1_1_offad3Atom` (`"unknown message type discriminant: {val}"`). -/
abbrev litUnknownMsgType : List (BitVec 8) :=
  (str1_1_offad3Atom.bytes.drop 1).take (str1_1_offad3Atom.bytes.length - 3)

/-- Prefix literal (`33` B) of `Cli.str1_1_off567Atom` (`"post-quantum ratchet send error: {e}"`). -/
abbrev litSendErrPrefix : List (BitVec 8) :=
  (str1_1_off567Atom.bytes.drop 1).take (str1_1_off567Atom.bytes.length - 3)

/-- Physical/slot/stack budgets for `alloc_fmt_format_inner_u8_ok` (`135,168` B, `32` slots). -/
@[expose] def fmtInnerU8Phys : Nat := 135168
@[expose] def fmtInnerU8Slots : Nat := 32
@[expose] def fmtInnerU8Stack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  512 + m.mallocStackNeed + allocCliWriteStrStack m

private theorem spqrErrorOwn_eq (ptr : BitVec 64) (dq : Dfrac) (err : Error) :
    SpqrErrorOwn ptr dq err = LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrErrorOwn ptr dq err := by
  unfold SpqrErrorOwn LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrErrorOwn
    LibsignalBinary.Proofs.Spqr.Defs.SpqrErrorBytesMatch
    LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrErrorBytesMatch
    spqrErrorTag LibsignalBinary.Proofs.Cli.SpqrSendDefs.spqrErrorTag
  cases err <;> rfl

private theorem rtFmt_to_vtable_props {pl : LinkPlacement} {ctx : SepProp}
    (hctxRtFmt : ctx ⊢ CliRuntimeFmtCtx pl) :
    (ctx ⊢ ⌜(pl.atomAddr allocCliStringVtableAtom.id).toNat % 8 = 0 ∧
      (pl.atomAddr allocCliStringVtableAtom.id).toNat + 0x20 ≤ 2 ^ 64⌝) ∧
    (ctx ⊢ ptsTo (pl.atomAddr allocCliStringVtableAtom.id + 0x18#64) .discarded
      (leBytes64 (pl.atomAddr allocCliStringWriteStrAtom.id))) :=
  have hvt : ctx ⊢ RODataAtomLoaded allocCliStringVtableAtom pl :=
    Entails.trans hctxRtFmt (by unfold CliRuntimeFmtCtx; sep_cancel)
  ⟨Entails.trans hvt (Entails.trans allocCliStringVtable_props (sepConj_elim_left _ _)),
   Entails.trans hvt (Entails.trans allocCliStringVtable_props (sepConj_elim_right _ _))⟩

private theorem reaches_dup_pure_4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre
    (Entails.trans
      (sepConj_mono_right A (sepConj_mono_right B (sepConj_mono_right C
        (pure_sepConj_elim_left fun hp =>
          pure_sepConj_intro_left hp (pure_sepConj_intro_left hp Entails.rfl)))))
      (by sep_perm : A ∗ B ∗ C ∗ (⌜P⌝ ∗ ⌜P⌝ ∗ rest) ⊢ ⌜P⌝ ∗ (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest)))
    (Reaches.pure_left hk)

private theorem stringRecvAt_to_doubleOwn_norealloc {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (selfPtr : BitVec 64)
    (cap : Nat) (curBs : List (BitVec 8)) (paMin saMin paFloor saFloor rem : Nat)
    (hc4 : 4 ≤ cap) (hrem : curBs.length + rem ≤ cap)
    (hpa : paFloor ≤ paMin) (hsa : saFloor ≤ saMin) :
    StringRecvAt m selfPtr cap curBs paMin saMin ⊢
      StringDoubleOwn m selfPtr paFloor saFloor selfPtr rem := by
  unfold StringRecvAt StringBufAt StringDoubleOwn
  have hc0 : cap ≠ 0 := by omega
  simp only [hc0, ↓reduceIte]
  refine sepExists_elim fun bufPtr => sepExists_elim fun pa => sepExists_elim fun sa =>
    pure_sepConj_elim_left fun ⟨hpa', hsa'⟩ => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hsAl, hsBd, hcur, hcMax, hbNz, hbBd⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine Entails.trans ?_ (sepExists_intro _ curBs)
  refine Entails.trans ?_ (sepExists_intro _ pa)
  refine Entails.trans ?_ (sepExists_intro _ sa)
  exact pure_sepConj_intro_left
    ⟨trivial, hsAl, hsBd, hc4, hcMax, hcur, by omega, hbNz, hbBd,
      by simp only [hrem, ↓reduceIte]; exact ⟨by omega, by omega⟩⟩
    (by sep_perm)

private theorem str1_1_offad3Atom_props :
    str1_1_offad3Atom.relocs = [] ∧ str1_1_offad3Atom.bytes.length = str1_1_offad3Atom.size ∧
      str1_1_offad3Atom.bytes = fmtTemplate1Bytes litUnknownMsgType ∧
      16 ≤ litUnknownMsgType.length ∧ litUnknownMsgType.length < 42 ∧
      mallocPhysCost (2 * litUnknownMsgType.length) ≤ fmtInnerU8Phys ∧
      mallocSlotsCost (2 * litUnknownMsgType.length) ≤ fmtInnerU8Slots := by decide

private theorem str1_1_off567Atom_props :
    str1_1_off567Atom.relocs = [] ∧ str1_1_off567Atom.bytes.length = str1_1_off567Atom.size ∧
      str1_1_off567Atom.bytes = fmtTemplate1Bytes litSendErrPrefix ∧
      litSendErrPrefix.length = 33 ∧
      mallocPhysCost 66 ≤ 300000 ∧ mallocSlotsCost 66 ≤ 32 ∧
      mallocPhysCost 66 + reallocPhysCost 132 ≤ 2500000 ∧
      mallocSlotsCost 66 + reallocSlotsCost 132 ≤ 128 := by decide

/-! ## 2. Concrete Instantiations: `alloc_fmt_format_inner_u8_ok` & `alloc_fmt_format_inner_err_ok` -/

/-- Polymorphic `alloc::fmt::format::format_inner` contract for `<u8 as Display>::fmt` on
`Spqr.str1_1_offad3Atom` under `CliRuntimeFmtCtx`, discharging `SpqrPoolExtDeps.fmt_u8_shared_ok`. -/
theorem alloc_fmt_format_inner_u8_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (argsPtr valPtr sretPtr : BitVec 64) (dqVal : Dfrac) (val : BitVec 8)
    (pa sa stackNeed : Nat) (hstack : fmtInnerU8Stack m ≤ stackNeed)
    (hm_stk : 64 ≤ m.reallocStackNeed ∧ m.mallocStackNeed ≤ m.reallocStackNeed)
    (hplRtFmt : CliRuntimeFmtPlacement pl) (hrt : RuntimeSatisfiesModule pl)
    (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxRt : ctx ⊢ RuntimeLoadedCtx pl) (hctxRtFmt : ctx ⊢ CliRuntimeFmtCtx pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl)
    (hro_ad3 : ctx ⊢ RODataAtomLoaded str1_1_offad3Atom pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr extFormatInnerSym) ctx
      (allocFmtFormatInnerU8Spec pl m.Heap m.Block (pl.atomAddr str1_1_offad3Atom.id)
        argsPtr valPtr sretPtr dqVal val pa sa fmtInnerU8Phys fmtInnerU8Slots stackNeed) := by
  obtain ⟨hrel, hsz, htpl, hl16, hl42, hmp, hms⟩ := str1_1_offad3Atom_props
  have hcode_u8 : ctx ⊢ CodeAtomLoaded runtimeU8DisplayAtom pl :=
    Entails.trans hctxRtFmt (by unfold CliRuntimeFmtCtx; sep_cancel)
  have hctx_vt : ctx ⊢ ⌜(pl.atomAddr allocCliStringVtableAtom.id).toNat % 8 = 0 ∧
      (pl.atomAddr allocCliStringVtableAtom.id).toNat + 0x20 ≤ 2 ^ 64⌝ ∗ ctx :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_left _ (rtFmt_to_vtable_props hctxRtFmt).1)
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [allocFmtFormatInnerU8Spec]
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono_left _ hctx_vt) (Entails.of_eq (sepConj_assoc _ _ _)))
    (Reaches.pure_left fun ⟨hvt_al, hvt_bd⟩ => ?_)
  refine reaches_dup_pure_4 fun hp_pre => ?_
  have hval1 : valPtr.toNat + 1 ≤ 2 ^ 64 := hp_pre.2.2.2.2.2.2.2.1
  let wsSN := 144 + Nat.max m.mallocStackNeed m.reallocStackNeed
  have hstk_alloc : 96 + m.mallocStackNeed ≤ stackNeed := by
    dsimp only [fmtInnerU8Stack, allocCliWriteStrStack] at hstack; simp only [nat_max_eq] at *; omega
  have hstk_fw : 96 + (112 + Nat.max (32 + Nat.max 160 wsSN) wsSN) ≤ stackNeed := by
    dsimp only [wsSN, fmtInnerU8Stack, allocCliWriteStrStack] at hstack ⊢; simp only [nat_max_eq] at *; omega
  have hfi := format_inner_tpl1_ok m (32 + Nat.max 160 wsSN) (ptsToU8 valPtr dqVal val)
    str1_1_offad3Atom litUnknownMsgType argsPtr valPtr (pl.symAddr extDisplayU8Sym) sretPtr
    pa sa fmtInnerU8Phys fmtInnerU8Slots stackNeed hl16 (by omega) hrel hsz htpl hro_ad3
    hrt hplRtFmt hctxRt hm hctxRtFmt hstk_alloc hstk_fw hmp hms
    (fun dataPtr _ _ => by
      let vt := mkRuntimeDoubleVtable m dataPtr (pa - fmtInnerU8Phys) (sa - fmtInnerU8Slots)
        hrt hplPh.no_veneers hplEx.sym_memcpy hctxRt hm hctxRtFmt hm_stk.1 hvt_al hvt_bd
      have hbw := bfmt_write1_ok vt (32 + Nat.max 160 vt.stackNeed) 3 (ptsToU8 valPtr dqVal val)
        str1_1_offad3Atom litUnknownMsgType dataPtr argsPtr valPtr (pl.symAddr extDisplayU8Sym)
        .full (litUnknownMsgType.length + 3) (Nat.le_refl _) hrel hsz htpl hro_ad3 hplPh hctxPh
        (fun fmtPtr0 hAl0 hBd0 =>
          have hlen3 : (formatDecimalNat val.toNat).length ≤ 3 := (formatDecimalNat_u8_len val).2
          direct_u8_display_ok vt.stackNeed
            (vt.recv dataPtr (litUnknownMsgType.length + 3 - litUnknownMsgType.length))
            (vt.recv dataPtr (litUnknownMsgType.length + 3 - litUnknownMsgType.length - 3))
            valPtr fmtPtr0 dataPtr vt.vtablePtr vt.writeStrFn dqVal val
            hval1 hAl0 hBd0 hplPh hctxPh hplRtFmt.sym_display_u8 hplEx.alias_lanon_203
            hcode_u8 vt.slot_align vt.hvtable_slot
            (fun digitsPtr => AbiCallOk.conseq
              (spec := bfmtWriteStrSpec vt.stackNeed vt.recv dataPtr digitsPtr .full
                (formatDecimalNat val.toNat) (litUnknownMsgType.length + 3 - litUnknownMsgType.length))
              (Nat.le_refl _) (fun _ => Entails.rfl)
              (fun _ _ => sepConj_mono_right _ (sepConj_mono_right _
                (vt.recv_mono dataPtr (by omega))))
              (vt.hwrite_str dataPtr digitsPtr .full (formatDecimalNat val.toNat) _ (by omega))))
      exact AbiCallOk.conseq
        (spec := fmtWriteTpl1CustomSpec vt.stackNeed (32 + Nat.max 160 vt.stackNeed)
          (ptsToU8 valPtr dqVal val) (vt.recv dataPtr (litUnknownMsgType.length + 3))
          (vt.recv dataPtr (litUnknownMsgType.length + 3 - (litUnknownMsgType.length + 3)))
          litUnknownMsgType dataPtr vt.vtablePtr (pl.atomAddr str1_1_offad3Atom.id)
          argsPtr valPtr (pl.symAddr extDisplayU8Sym) .full)
        (Nat.le_refl _)
        (fun _ => sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (stringRecvAt_to_doubleOwn_norealloc m dataPtr (2 * litUnknownMsgType.length) []
            (pa - mallocPhysCost (2 * litUnknownMsgType.length))
            (sa - mallocSlotsCost (2 * litUnknownMsgType.length))
            (pa - fmtInnerU8Phys) (sa - fmtInnerU8Slots) (litUnknownMsgType.length + 3)
            (by omega) (by simp only [List.length_nil, Nat.zero_add]; omega) (by omega) (by omega)))))
        (fun _ _ => sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (doubleOwn_to_stringRecvAt m dataPtr (pa - fmtInnerU8Phys) (sa - fmtInnerU8Slots) _))))
        hbw)
  have hp_fi : rb.x0 = pl.atomAddr str1_1_offad3Atom.id ∧ rb.x1 = argsPtr ∧ rb.x8 = sretPtr ∧
      argsPtr.toNat % 8 = 0 ∧ argsPtr.toNat + 16 ≤ 2 ^ 64 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      fmtInnerU8Phys ≤ pa ∧ fmtInnerU8Slots ≤ sa :=
    ⟨hp_pre.1, hp_pre.2.1, hp_pre.2.2.1, hp_pre.2.2.2.1, hp_pre.2.2.2.2.1,
     hp_pre.2.2.2.2.2.1, hp_pre.2.2.2.2.2.2.1, hp_pre.2.2.2.2.2.2.2.2.1, hp_pre.2.2.2.2.2.2.2.2.2⟩
  refine Reaches.mono_pre ?_ (hfi rb stackNeed hsp (Nat.le_refl _))
  dsimp only [formatInnerTpl1Spec]
  refine Entails.trans (by sep_cancel : _ ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
      ptsToUninit sretPtr 24 ∗ ptsTo argsPtr .full (leBytes64 valPtr ++ leBytes64 (pl.symAddr extDisplayU8Sym)) ∗
      ptsToU8 valPtr dqVal val ∗ m.Heap pa sa) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (pure_sepConj_intro_left hp_fi Entails.rfl)))

/-- Polymorphic verification of `CliSpqrSendExtDeps.fmt_inner_err_ok` (`Cli.str1_1_off567Atom`)
under Seam S2 (`piecesPtr = pl.atomAddr str1_1_off567Atom.id` and
`msg.toUTF8.data.toList.length ≤ 1,048,576` on `.invalidParams msg`) and `CliRuntimeFmtCtx`. -/
theorem alloc_fmt_format_inner_err_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets)
    (piecesPtr argsPtr errPtr sretPtr : BitVec 64) (dqErr : Dfrac) (err : Error) (pa sa : Nat)
    (hpieces : piecesPtr = pl.atomAddr str1_1_off567Atom.id)
    (herr_len : match err with | .invalidParams msg => msg.toUTF8.data.toList.length ≤ 1048576 | _ => True)
    (hm_stk : 64 ≤ m.reallocStackNeed ∧ m.mallocStackNeed ≤ m.reallocStackNeed)
    (hbud_phys : 2500000 ≤ B.fmtInnerPhys) (hbud_slots : 128 ≤ B.fmtInnerSlots)
    (hbud_stk : 1024 + m.mallocStackNeed + allocCliWriteStrStack m ≤ B.fmtInnerStack)
    (hplRtFmt : CliRuntimeFmtPlacement pl) (hrt : RuntimeSatisfiesModule pl)
    (hplErr : SpqrErrorFmtPlacement pl) (hctxErr : ctx ⊢ SpqrErrorFmtCodeCtx pl)
    (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxRt : ctx ⊢ RuntimeLoadedCtx pl) (hctxRtFmt : ctx ⊢ CliRuntimeFmtCtx pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl)
    (hctxSend : ctx ⊢ CliSpqrSendLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr allocFormatInnerSym) ctx
      (allocFmtFormatInnerErrSpec pl m.Heap m.Block piecesPtr argsPtr errPtr sretPtr dqErr err
        pa sa B.fmtInnerPhys B.fmtInnerSlots B.fmtInnerStack) := by
  subst hpieces
  obtain ⟨hrel, hsz, htpl, hl33, hmP, hmS, hmrP, hmrS⟩ := str1_1_off567Atom_props
  have hro_567 : ctx ⊢ RODataAtomLoaded str1_1_off567Atom pl :=
    Entails.trans hctxSend (by unfold CliSpqrSendLoadedCtx; sep_cancel)
  have hcode_pad : ctx ⊢ CodeAtomLoaded runtimeFormatterPadAtom pl :=
    Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel)
  have hcode_str : ctx ⊢ CodeAtomLoaded runtimeStrDisplayAtom pl :=
    Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel)
  have ⟨hvt_pure, hvt_slot⟩ := rtFmt_to_vtable_props hctxRtFmt
  have hctx_vt : ctx ⊢ ⌜(pl.atomAddr allocCliStringVtableAtom.id).toNat % 8 = 0 ∧
      (pl.atomAddr allocCliStringVtableAtom.id).toNat + 0x20 ≤ 2 ^ 64⌝ ∗ ctx :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_left _ hvt_pure)
  let wsSN := 144 + Nat.max m.mallocStackNeed m.reallocStackNeed
  have hstk_alloc : 96 + m.mallocStackNeed ≤ B.fmtInnerStack := by
    dsimp only [allocCliWriteStrStack] at hbud_stk; simp only [nat_max_eq] at *; omega
  have hstk_fw : 96 + (112 + Nat.max (448 + wsSN) wsSN) ≤ B.fmtInnerStack := by
    dsimp only [wsSN, allocCliWriteStrStack] at hbud_stk ⊢; simp only [nat_max_eq] at *; omega
  have hm_le_p : mallocPhysCost (2 * litSendErrPrefix.length) ≤ B.fmtInnerPhys := by
    rw [hl33]; change mallocPhysCost 66 ≤ B.fmtInnerPhys; omega
  have hm_le_s : mallocSlotsCost (2 * litSendErrPrefix.length) ≤ B.fmtInnerSlots := by
    rw [hl33]; change mallocSlotsCost 66 ≤ B.fmtInnerSlots; omega
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [allocFmtFormatInnerErrSpec]
  rw [← spqrErrorOwn_eq]
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono_left _ hctx_vt) (Entails.of_eq (sepConj_assoc _ _ _)))
    (Reaches.pure_left fun ⟨hvt_al, hvt_bd⟩ => ?_)
  have hvt_slot_al : (pl.atomAddr allocCliStringVtableAtom.id + 24#64).toNat % 8 = 0 :=
    align8_add _ 24 hvt_al rfl (by omega)
  refine reaches_dup_pure_4 fun hp_pre => ?_
  have hpa_ok : B.fmtInnerPhys ≤ pa := hp_pre.2.2.2.2.2.2.2.1
  have hsa_ok : B.fmtInnerSlots ≤ sa := hp_pre.2.2.2.2.2.2.2.2
  have hfi := format_inner_tpl1_ok m (448 + wsSN) (SpqrErrorOwn errPtr dqErr err)
    str1_1_off567Atom litSendErrPrefix argsPtr errPtr (pl.symAddr spqrErrorFmtSym) sretPtr
    pa sa B.fmtInnerPhys B.fmtInnerSlots B.fmtInnerStack (by omega) (by omega) hrel hsz htpl hro_567
    hrt hplRtFmt hctxRt hm hctxRtFmt hstk_alloc hstk_fw hm_le_p hm_le_s
    (fun dataPtr _ _ => by
      by_cases hparam : ∃ msg, err = .invalidParams msg
      · obtain ⟨msg, rfl⟩ := hparam
        have hmsg_len : (msg.toUTF8.data.toList.map fun b => BitVec.ofNat 8 b.toNat).length ≤ 1048576 := by
          rw [List.length_map]; exact herr_len
        let msgBs := msg.toUTF8.data.toList.map fun b => BitVec.ofNat 8 b.toNat
        have hpa1_ge : 2200000 ≤ pa - mallocPhysCost 66 := by omega
        have hsa1_ge : 96 ≤ sa - mallocSlotsCost 66 := by omega
        have hws0 := string_write_str_to_direct m (pl.atomAddr allocCliStringWriteStrAtom.id)
          dataPtr 66 [] (pl.atomAddr str1_1_off567Atom.id + 1#64) .discarded litSendErrPrefix
          (pa - mallocPhysCost 66) (sa - mallocSlotsCost 66)
          (by rw [hl33]; decide) (by simp [hl33, stringWritePhysNeed]) (by simp [hl33, stringWriteSlotsNeed])
          (fun bp pa' sa' => runtime_string_write_str_ok m dataPtr bp 66 []
            (pl.atomAddr str1_1_off567Atom.id + 1#64) .discarded litSendErrPrefix pa' sa'
            hrt hplPh.no_veneers hplEx.sym_memcpy hctxRt hm hctxRtFmt hm_stk.1)
        have hws_ip := string_write_str_to_direct m (pl.atomAddr allocCliStringWriteStrAtom.id)
          dataPtr 66 litSendErrPrefix
          (pl.atomAddr LibsignalBinary.Generated.Spqr.str1_1_offba0Atom.id + 1#64) .discarded litInvalidParams
          (pa - mallocPhysCost 66) (sa - mallocSlotsCost 66)
          (by rw [hl33]; decide) (by simp [hl33, stringWritePhysNeed, litInvalidParams])
          (by simp [hl33, stringWriteSlotsNeed, litInvalidParams])
          (fun bp pa' sa' => runtime_string_write_str_ok m dataPtr bp 66 litSendErrPrefix
            (pl.atomAddr LibsignalBinary.Generated.Spqr.str1_1_offba0Atom.id + 1#64) .discarded litInvalidParams pa' sa'
            hrt hplPh.no_veneers hplEx.sym_memcpy hctxRt hm hctxRtFmt hm_stk.1)
        have hcur49 : (litSendErrPrefix ++ litInvalidParams).length = 49 := by rw [List.length_append, hl33]; rfl
        have hmsg_len' : msgBs.length ≤ 1048576 := hmsg_len
        have hnc_le : stringWriteNewCap 66 (litSendErrPrefix ++ litInvalidParams).length msgBs.length ≤ 1048625 := by
          rw [hcur49]; unfold stringWriteNewCap VerifiedLibraries.RustStd.Pure.rawVecGrowCap
            VerifiedLibraries.RustStd.Pure.MIN_NON_ZERO_CAP_U8
          simp only [nat_max_eq]; split <;> omega
        have hphys_le : stringWritePhysNeed 66 (litSendErrPrefix ++ litInvalidParams).length msgBs.length ≤ 2120500 := by
          unfold stringWritePhysNeed; simp only [show (66 : Nat) ≠ 0 by decide, ↓reduceIte]
          split
          · exact Nat.zero_le _
          · exact reallocPhysCost_le_2120500 (by
              have hgrow_le : VerifiedLibraries.RustStd.Pure.rawVecGrowCap 66
                  ((litSendErrPrefix ++ litInvalidParams).length + msgBs.length) ≤ 1048625 := by
                rw [hcur49]; unfold VerifiedLibraries.RustStd.Pure.rawVecGrowCap
                  VerifiedLibraries.RustStd.Pure.MIN_NON_ZERO_CAP_U8
                simp only [nat_max_eq]; omega
              omega)
        have hslots_le : stringWriteSlotsNeed 66 (litSendErrPrefix ++ litInvalidParams).length msgBs.length ≤ 36 := by
          unfold stringWriteSlotsNeed; simp only [show (66 : Nat) ≠ 0 by decide, ↓reduceIte]
          split
          · exact Nat.zero_le _
          · exact reallocSlotsCost_le_36 _
        have hmax_ge : 1048625 ≤ MAX_MALLOC_REQ := by decide
        have hws_msg : ∀ sPtr, AbiCallOk onExit (pl.atomAddr allocCliStringWriteStrAtom.id) ctx
            (LibsignalBinary.Proofs.Cli.LinkExtProtocol2b1.directWriteStrSpec wsSN
              (StringRecvAt m dataPtr 66 (litSendErrPrefix ++ litInvalidParams)
                (pa - mallocPhysCost 66) (sa - mallocSlotsCost 66))
              (StringRecvAt m dataPtr
                (stringWriteNewCap 66 (litSendErrPrefix ++ litInvalidParams).length msgBs.length)
                ((litSendErrPrefix ++ litInvalidParams) ++ msgBs)
                (pa - B.fmtInnerPhys) (sa - B.fmtInnerSlots))
              dataPtr sPtr .discarded msgBs) := fun sPtr => by
          have hraw := string_write_str_to_direct m (pl.atomAddr allocCliStringWriteStrAtom.id)
            dataPtr 66 (litSendErrPrefix ++ litInvalidParams) sPtr .discarded msgBs
            (pa - mallocPhysCost 66) (sa - mallocSlotsCost 66)
            (by omega) (by omega) (by omega)
            (fun bp pa' sa' => runtime_string_write_str_ok m dataPtr bp 66
              (litSendErrPrefix ++ litInvalidParams) sPtr .discarded msgBs pa' sa'
              hrt hplPh.no_veneers hplEx.sym_memcpy hctxRt hm hctxRtFmt hm_stk.1)
          exact AbiCallOk.conseq
            (spec := LibsignalBinary.Proofs.Cli.LinkExtProtocol2b1.directWriteStrSpec wsSN
              (StringRecvAt m dataPtr 66 (litSendErrPrefix ++ litInvalidParams)
                (pa - mallocPhysCost 66) (sa - mallocSlotsCost 66))
              (StringRecvAt m dataPtr
                (stringWriteNewCap 66 (litSendErrPrefix ++ litInvalidParams).length msgBs.length)
                ((litSendErrPrefix ++ litInvalidParams) ++ msgBs)
                (pa - mallocPhysCost 66 - stringWritePhysNeed 66 (litSendErrPrefix ++ litInvalidParams).length msgBs.length)
                (sa - mallocSlotsCost 66 - stringWriteSlotsNeed 66 (litSendErrPrefix ++ litInvalidParams).length msgBs.length))
              dataPtr sPtr .discarded msgBs)
            (by dsimp only [LibsignalBinary.Proofs.Cli.LinkExtProtocol2b1.directWriteStrSpec]; exact Nat.le_refl _)
            (fun _ => Entails.rfl)
            (fun _ _ => sepConj_mono_right _ (sepConj_mono_right _
              (stringRecvAt_weaken_budget m dataPtr
                (stringWriteNewCap 66 (litSendErrPrefix ++ litInvalidParams).length msgBs.length)
                ((litSendErrPrefix ++ litInvalidParams) ++ msgBs) (by omega) (by omega))))
            hraw
        have hws0' : AbiCallOk onExit (pl.atomAddr allocCliStringWriteStrAtom.id) ctx
            (LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt4a.fmtStepWsSpec wsSN
              (StringRecvAt m dataPtr 66 [] (pa - mallocPhysCost 66) (sa - mallocSlotsCost 66))
              (StringRecvAt m dataPtr 66 litSendErrPrefix (pa - mallocPhysCost 66) (sa - mallocSlotsCost 66))
              dataPtr (pl.atomAddr str1_1_off567Atom.id + 1#64) .discarded litSendErrPrefix) := by
          rw [show stringWriteNewCap 66 [].length litSendErrPrefix.length = 66 by simp [hl33, stringWriteNewCap],
              show stringWritePhysNeed 66 [].length litSendErrPrefix.length = 0 by simp [hl33, stringWritePhysNeed],
              show stringWriteSlotsNeed 66 [].length litSendErrPrefix.length = 0 by simp [hl33, stringWriteSlotsNeed],
              Nat.sub_zero, Nat.sub_zero, List.nil_append] at hws0
          exact hws0
        have hlip16 : litInvalidParams.length = 16 := by decide
        have hws_ip' : AbiCallOk onExit (pl.atomAddr allocCliStringWriteStrAtom.id) ctx
            (LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt4a.fmtStepWsSpec wsSN
              (StringRecvAt m dataPtr 66 litSendErrPrefix (pa - mallocPhysCost 66) (sa - mallocSlotsCost 66))
              (StringRecvAt m dataPtr 66 (litSendErrPrefix ++ litInvalidParams)
                (pa - mallocPhysCost 66) (sa - mallocSlotsCost 66))
              dataPtr (pl.atomAddr LibsignalBinary.Generated.Spqr.str1_1_offba0Atom.id + 1#64)
              .discarded litInvalidParams) := by
          rw [show stringWriteNewCap 66 litSendErrPrefix.length litInvalidParams.length = 66 by
                simp [hl33, hlip16, stringWriteNewCap],
              show stringWritePhysNeed 66 litSendErrPrefix.length litInvalidParams.length = 0 by
                simp [hl33, hlip16, stringWritePhysNeed],
              show stringWriteSlotsNeed 66 litSendErrPrefix.length litInvalidParams.length = 0 by
                simp [hl33, hlip16, stringWriteSlotsNeed],
              Nat.sub_zero, Nat.sub_zero] at hws_ip
          exact hws_ip
        have hfw := fmt_write_tpl1_custom_ok wsSN (272 + wsSN)
          (SpqrErrorOwn errPtr dqErr (.invalidParams msg))
          (StringRecvAt m dataPtr 66 [] (pa - mallocPhysCost 66) (sa - mallocSlotsCost 66))
          (StringRecvAt m dataPtr 66 litSendErrPrefix (pa - mallocPhysCost 66) (sa - mallocSlotsCost 66))
          (StringRecvAt m dataPtr
            (stringWriteNewCap 66 (litSendErrPrefix ++ litInvalidParams).length msgBs.length)
            ((litSendErrPrefix ++ litInvalidParams) ++ msgBs)
            (pa - B.fmtInnerPhys) (sa - B.fmtInnerSlots))
          str1_1_off567Atom litSendErrPrefix dataPtr (pl.atomAddr allocCliStringVtableAtom.id)
          (pl.atomAddr allocCliStringWriteStrAtom.id) argsPtr errPtr (pl.symAddr spqrErrorFmtSym) .full
          hrel hsz htpl hvt_slot_al hvt_slot hro_567 hplPh hctxPh hws0'
          (fun fmtPtr0 _ _ => direct_spqr_error_invalid_params_ok wsSN
            (StringRecvAt m dataPtr 66 litSendErrPrefix (pa - mallocPhysCost 66) (sa - mallocSlotsCost 66))
            (StringRecvAt m dataPtr 66 (litSendErrPrefix ++ litInvalidParams)
              (pa - mallocPhysCost 66) (sa - mallocSlotsCost 66))
            (StringRecvAt m dataPtr
              (stringWriteNewCap 66 (litSendErrPrefix ++ litInvalidParams).length msgBs.length)
              ((litSendErrPrefix ++ litInvalidParams) ++ msgBs)
              (pa - B.fmtInnerPhys) (sa - B.fmtInnerSlots))
            errPtr fmtPtr0 dataPtr (pl.atomAddr allocCliStringVtableAtom.id)
            (pl.atomAddr allocCliStringWriteStrAtom.id) dqErr msg
            hplErr hplPh hplPh.no_veneers hplEx.sym_fmt_pad hplEx.sym_str_display
            hctxErr hctxPh hcode_pad hcode_str hvt_slot_al hvt_slot hws_ip' hws_msg)
        rw [hl33]
        exact AbiCallOk.conseq
          (spec := fmtWriteTpl1CustomSpec wsSN (272 + wsSN)
            (SpqrErrorOwn errPtr dqErr (.invalidParams msg))
            (StringRecvAt m dataPtr 66 [] (pa - mallocPhysCost 66) (sa - mallocSlotsCost 66))
            (StringRecvAt m dataPtr
              (stringWriteNewCap 66 (litSendErrPrefix ++ litInvalidParams).length msgBs.length)
              ((litSendErrPrefix ++ litInvalidParams) ++ msgBs)
              (pa - B.fmtInnerPhys) (sa - B.fmtInnerSlots))
            litSendErrPrefix dataPtr (pl.atomAddr allocCliStringVtableAtom.id)
            (pl.atomAddr str1_1_off567Atom.id) argsPtr errPtr (pl.symAddr spqrErrorFmtSym) .full)
          (by dsimp only [fmtWriteTpl1CustomSpec]; simp only [nat_max_eq]; omega)
          (fun _ => Entails.rfl)
          (fun _ _ => sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (Entails.trans
              (sepExists_intro (fun bsF => StringRecvAt m dataPtr
                (stringWriteNewCap 66 (litSendErrPrefix ++ litInvalidParams).length msgBs.length)
                bsF (pa - B.fmtInnerPhys) (sa - B.fmtInnerSlots))
                ((litSendErrPrefix ++ litInvalidParams) ++ msgBs))
              (sepExists_intro (fun capF => ∃ₛ bsF, StringRecvAt m dataPtr capF bsF
                (pa - B.fmtInnerPhys) (sa - B.fmtInnerSlots))
                (stringWriteNewCap 66 (litSendErrPrefix ++ litInvalidParams).length msgBs.length))))))
          hfw
      · let vt := mkRuntimeDoubleVtable m dataPtr (pa - B.fmtInnerPhys) (sa - B.fmtInnerSlots)
          hrt hplPh.no_veneers hplEx.sym_memcpy hctxRt hm hctxRtFmt hm_stk.1 hvt_al hvt_bd
        have hbw := bfmt_write1_ok vt (448 + vt.stackNeed) 71 (SpqrErrorOwn errPtr dqErr err)
          str1_1_off567Atom litSendErrPrefix dataPtr argsPtr errPtr (pl.symAddr spqrErrorFmtSym)
          .full 104 (by rw [hl33]) hrel hsz htpl hro_567 hplPh hctxPh
          (fun fmtPtr0 hAl0 hBd0 => bfmt_spqr_error_non_param_ok vt errPtr fmtPtr0 dataPtr dqErr err
            (104 - litSendErrPrefix.length)
            (by cases err with | invalidParams m0 => exact False.elim (hparam ⟨m0, rfl⟩) | _ => trivial)
            (by rw [hl33]) hAl0 hBd0 hplErr hplPh hplEx hctxErr hctxPh hctxEx)
        rw [hl33]
        exact AbiCallOk.conseq
          (spec := fmtWriteTpl1CustomSpec vt.stackNeed (448 + vt.stackNeed)
            (SpqrErrorOwn errPtr dqErr err) (vt.recv dataPtr 104)
            (vt.recv dataPtr (104 - (litSendErrPrefix.length + 71)))
            litSendErrPrefix dataPtr vt.vtablePtr (pl.atomAddr str1_1_off567Atom.id)
            argsPtr errPtr (pl.symAddr spqrErrorFmtSym) .full)
          (Nat.le_refl _)
          (fun _ => sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (stringRecvAt_to_doubleOwn m dataPtr 66 []
              (pa - mallocPhysCost 66) (sa - mallocSlotsCost 66)
              (pa - B.fmtInnerPhys) (sa - B.fmtInnerSlots) 104
              (by decide) (by decide) (by decide)
              (by change pa - B.fmtInnerPhys + reallocPhysCost 132 ≤ pa - mallocPhysCost 66; omega)
              (by change sa - B.fmtInnerSlots + reallocSlotsCost 132 ≤ sa - mallocSlotsCost 66; omega)))))
          (fun _ _ => sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (doubleOwn_to_stringRecvAt m dataPtr (pa - B.fmtInnerPhys) (sa - B.fmtInnerSlots) _))))
          hbw)
  exact hfi rb B.fmtInnerStack hsp (Nat.le_refl _)

/-- `onExit`-polymorphic `CliNonProtocolNoMlKemLoaded` variant of `cli_spqr_fmt_inner_err_bounded_ok`. -/
theorem cli_spqr_fmt_inner_err_bounded_of_nonProtocolNoMlKem {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl)
    (hplRtFmt : CliRuntimeFmtPlacement pl)
    (i : Inputs) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hctxRtFmt : ctx ⊢ CliRuntimeFmtCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ).Ctx)
    (piecesPtr argsPtr errPtr sretPtr : BitVec 64) (dqErr : Dfrac) (err : Error) (pa sa : Nat)
    (hpieces : piecesPtr = pl.atomAddr str1_1_off567Atom.id)
    (herr_len : match err with | .invalidParams msg => msg.toUTF8.data.toList.length ≤ 1048576 | _ => True) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr allocFormatInnerSym) ctx
      (allocFmtFormatInnerErrSpec pl m.Heap m.Block piecesPtr argsPtr errPtr sretPtr dqErr err
        pa sa cliSpqrSendBudgets.fmtInnerPhys cliSpqrSendBudgets.fmtInnerSlots
        cliSpqrSendBudgets.fmtInnerStack) := by
  dsimp only
  have hspqr : ctx ⊢ SpqrFullLoadedCtx pl := noMlKem_to_spqrFull hstat
  have hcli : ctx ⊢ CliAllLoadedCtx pl := noMlKem_to_cliAll hstat
  exact alloc_fmt_format_inner_err_ok
    (cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ) cliSpqrSendBudgets
    piecesPtr argsPtr errPtr sretPtr dqErr err pa sa hpieces herr_len
    ⟨by change 64 ≤ 4960; decide, by change 4880 ≤ 4960; decide⟩
    (by decide) (by decide)
    (by change 1024 + 4880 + (144 + Nat.max 64 4960) ≤ cliSpqrSendBudgets.fmtInnerStack
        dsimp [cliSpqrSendBudgets]; decide)
    hplRtFmt hrt hfull.spqrFull.errorFmt (Entails.trans hspqr (by unfold SpqrFullLoadedCtx; sep_cancel))
    hfull.panicHook (panicHookExtraPlacement_of_full hfull) (noMlKem_to_runtime hstat)
    hctxRtFmt (noMlKem_to_panicHook hstat)
    (noMlKem_to_panicHookExtra hstat) (Entails.trans hcli (by unfold CliAllLoadedCtx; sep_cancel)) hm

/-- `CliNonProtocolLoaded` variant of `cli_spqr_fmt_inner_err_bounded_ok`. -/
theorem cli_spqr_fmt_inner_err_bounded_of_nonProtocol {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl)
    (hplRtFmt : CliRuntimeFmtPlacement pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hctxRtFmt : ctx ⊢ CliRuntimeFmtCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (piecesPtr argsPtr errPtr sretPtr : BitVec 64) (dqErr : Dfrac) (err : Error) (pa sa : Nat)
    (hpieces : piecesPtr = pl.atomAddr str1_1_off567Atom.id)
    (herr_len : match err with | .invalidParams msg => msg.toUTF8.data.toList.length ≤ 1048576 | _ => True) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr allocFormatInnerSym) ctx
      (allocFmtFormatInnerErrSpec pl m.Heap m.Block piecesPtr argsPtr errPtr sretPtr dqErr err
        pa sa cliSpqrSendBudgets.fmtInnerPhys cliSpqrSendBudgets.fmtInnerSlots
        cliSpqrSendBudgets.fmtInnerStack) :=
  cli_spqr_fmt_inner_err_bounded_of_nonProtocolNoMlKem hfull hrt hplRtFmt i sp0 γ
    (nonProtocol_to_noMlKem hstat) hctxRtFmt hm piecesPtr argsPtr errPtr sretPtr dqErr err pa sa
    hpieces herr_len

/-- Concrete `.gib2` CLI contract for `alloc::fmt::format::format_inner` on
`Cli.str1_1_off567Atom` (`"post-quantum ratchet send error: {e}"`) with `.invalidParams msg`
bounded by `1,048,576` UTF-8 bytes under `CliRuntimeFmtCtx` + `CliRuntimeFmtPlacement`
(discharging Seam S2 of `CliSpqrSendExtDeps.fmt_inner_err_ok`). -/
theorem cli_spqr_fmt_inner_err_bounded_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl)
    (hplRtFmt : CliRuntimeFmtPlacement pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hctxRtFmt : ctx ⊢ CliRuntimeFmtCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (piecesPtr argsPtr errPtr sretPtr : BitVec 64) (dqErr : Dfrac) (err : Error) (pa sa : Nat)
    (hpieces : piecesPtr = pl.atomAddr str1_1_off567Atom.id)
    (herr_len : match err with | .invalidParams msg => msg.toUTF8.data.toList.length ≤ 1048576 | _ => True) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr allocFormatInnerSym) ctx
      (allocFmtFormatInnerErrSpec pl m.Heap m.Block piecesPtr argsPtr errPtr sretPtr dqErr err
        pa sa cliSpqrSendBudgets.fmtInnerPhys cliSpqrSendBudgets.fmtInnerSlots
        cliSpqrSendBudgets.fmtInnerStack) :=
  cli_spqr_fmt_inner_err_bounded_of_nonProtocol hfull hrt hplRtFmt i Q sp0 γ
    (libsignalCliStaticLoaded_to_nonProtocol hstat) hctxRtFmt hm piecesPtr argsPtr errPtr sretPtr
    dqErr err pa sa hpieces herr_len

end LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt
