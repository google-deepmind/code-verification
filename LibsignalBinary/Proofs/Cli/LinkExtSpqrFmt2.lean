/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt1 -- proof-setup: allow-public-import
import GeneratedLean.RuntimeAtoms
import LibsignalBinary.Proofs.Cli.AutoCliTransfer
import LibsignalBinary.Proofs.Cli.LinkPanicHookPayload
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Generated.RustStdAtoms
import VerifiedLibraries.RustStd.Proofs.CcTable
import VerifiedLibraries.RustStd.Generated.Fmt.StrDisplayV4
import VerifiedLibraries.RustStd.Proofs.Fmt.StrDisplayV4
import VerifiedLibraries.RustStd.Generated.Fmt.PadIntegralV4
import VerifiedLibraries.RustStd.Proofs.Fmt.PadIntegralV4
import VerifiedLibraries.RustStd.Generated.Fmt.DisplayUsizeV4
import VerifiedLibraries.RustStd.Proofs.Fmt.DisplayUsizeV4

/-!
# `BoundedFmtVtable`, `Formatter` Leaves, & `<u64 as Display>::fmt` (`Cli.LinkExtSpqrFmt2`)

Defines `BoundedFmtVtable` and `StringDoubleOwn` and verifies bounded
`Formatter::{write_str, pad_integral}` and `<u64 as Display>::fmt` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk CodeAtomLoaded Dfrac Entails
  RODataAtomLoaded SepPersistent SepProp
  bupd_frame_l bupd_frame_r pers_dup
  ptsTo ptsToU64 ptsToUninit ptsTo_uninit_of_full ptsToUninit_add
  pure_intro pure_sepConj_elim_left pure_sepConj_intro_left roDataAtomLoaded_bounds
  sepConj_assoc sepConj_elim_right
  sepConj_mono sepConj_mono_right sepExists_mono
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ reallocPhysCost reallocSlotsCost)
open VerifiedLibraries.RustStd (
  cc2_1 cc3_1 cc5_1 cc6_1 ccId_gpr
  defaultFmtFlags displayUsize_l2 displayUsize_lower_l2 fmtInnerU64Spec
  fmt_inner_atom_ok formatterBytes formatterWriteStr_l2 formatterWriteStr_lower_l2
  lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom
  padIntegral_l2 padIntegral_lower_l2
  rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom
  rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom
  rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom
  rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom
  writePrefixSpec write_prefix_atom_ok
)
open VerifiedLibraries.RustStd.Pure (formatDecimalNat_u64_length)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (
  PanicHookChunk4 PanicHookChunk5 PanicHookLoadedCtx PanicHookPlacement
)
open LibsignalBinary.Proofs.Cli.AutoCliTransfer (
  PlRemap abiCallOk_of_twin_entry checkTwinCodeAtom ctx_codeAtomLoaded_of_checkTwin
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookBase (PanicHookExtraCtx PanicHookExtraPlacement)
open LibsignalBinary.Proofs.Cli.LinkPanicHookPayload (align8_add rodata_slot_both)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt1 (
  allocCliStringVtableAtom allocCliStringWriteStrAtom
)
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4

/-! ## 1. `BoundedFmtVtable` & `StringDoubleOwn` -/

/-- Remaining-byte-budget `fmt::Write::write_str` contract (`bs.length ≤ rem`, infallible `0#32`). -/
@[expose] def bfmtWriteStrSpec (stackNeed : Nat) (recv : BitVec 64 → Nat → SepProp)
    (dataPtr strPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (rem : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = dataPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsTo strPtr dq bs ∗ recv dataPtr rem
  post := fun _ rb' =>
    ptsTo strPtr dq bs ∗ ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ recv dataPtr (rem - bs.length)
#derive_abi_frames bfmtWriteStrSpec

/-- Bounded-capacity `core::fmt::Write` vtable bundle tracking remaining byte allowance `rem : Nat`. -/
structure BoundedFmtVtable (onExit : ProcessOutcome → Prop) (ctx : SepProp) where
  vtablePtr     : BitVec 64
  writeStrFn    : BitVec 64
  stackNeed     : Nat
  recv          : BitVec 64 → Nat → SepProp
  hvtable_bound : vtablePtr.toNat + 0x20 ≤ 2 ^ 64
  hvtable_align : vtablePtr.toNat % 8 = 0
  hvtable_slot  : ctx ⊢ ptsTo (vtablePtr + 0x18#64) .discarded (leBytes64 writeStrFn)
  recv_mono     : ∀ (dataPtr : BitVec 64) {r1 r2 : Nat}, r1 ≤ r2 → recv dataPtr r2 ⊢ recv dataPtr r1
  hwrite_str    : ∀ (dataPtr strPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (rem : Nat),
    bs.length ≤ rem →
    AbiCallOk onExit writeStrFn ctx (bfmtWriteStrSpec stackNeed recv dataPtr strPtr dq bs rem)

theorem BoundedFmtVtable.slot_align {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : BoundedFmtVtable onExit ctx) : (vt.vtablePtr + 0x18#64).toNat % 8 = 0 :=
  align8_add vt.vtablePtr 24 vt.hvtable_align rfl (by have := vt.hvtable_bound; omega)

/-- Pre-allocated `String` receiver invariant (`4 ≤ cap`, `curBs.length + rem ≤ 2 * cap`) supporting
arbitrary sequences of writes summing to `≤ rem` with at most one `realloc` (`2 * cap`). -/
@[expose] def StringDoubleOwn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (paFloor saFloor : Nat)
    (dataPtr : BitVec 64) (rem : Nat) : SepProp :=
  ∃ₛ (cap : Nat) (bufPtr : BitVec 64) (curBs : List (BitVec 8)) (pa sa : Nat),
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
    m.Block bufPtr cap ∗ m.Heap pa sa

theorem stringDoubleOwn_mono {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (paFloor saFloor : Nat)
    (dataPtr : BitVec 64) {r1 r2 : Nat} (hle : r1 ≤ r2) :
    StringDoubleOwn m selfPtr paFloor saFloor dataPtr r2 ⊢
      StringDoubleOwn m selfPtr paFloor saFloor dataPtr r1 := by
  unfold StringDoubleOwn
  refine sepExists_mono fun cap => sepExists_mono fun bufPtr => sepExists_mono fun curBs =>
    sepExists_mono fun pa => sepExists_mono fun sa => ?_
  refine pure_sepConj_elim_left fun ⟨hd, hal, hbnd, hc4, hcmax, hcur, hr2, hbnz, hbb, hbud⟩ => ?_
  refine pure_sepConj_intro_left ⟨hd, hal, hbnd, hc4, hcmax, hcur, by omega, hbnz, hbb, ?_⟩ Entails.rfl
  by_cases h1 : curBs.length + r1 ≤ cap <;> by_cases h2 : curBs.length + r2 ≤ cap <;>
    simp only [h1, h2, ↓reduceIte] at hbud ⊢ <;> first | exact hbud | exact ⟨by omega, by omega⟩ | omega

/-- Extract alignment, non-wrap bound, and `+24` `write_str` slot of `allocCliStringVtableAtom`. -/
theorem allocCliStringVtable_props {pl : LinkPlacement} :
    RODataAtomLoaded allocCliStringVtableAtom pl ⊢
      ⌜(pl.atomAddr allocCliStringVtableAtom.id).toNat % 8 = 0 ∧
        (pl.atomAddr allocCliStringVtableAtom.id).toNat + 0x20 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr allocCliStringVtableAtom.id + 0x18#64) .discarded
        (leBytes64 (pl.atomAddr allocCliStringWriteStrAtom.id)) := by
  refine Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono ?_ ?_)
  · refine Entails.trans (roDataAtomLoaded_bounds allocCliStringVtableAtom pl)
      (AtomSep.pure_elim fun ⟨hal, hb⟩ => pure_intro ⟨hal, by change _ + 48 ≤ 2 ^ 48 at hb; omega⟩)
  · refine Entails.trans (rodata_slot_both (atom := allocCliStringVtableAtom) (off := 24)
      (tgt := .atom allocCliStringWriteStrAtom.id 0)) ?_
    dsimp only [ptsToU64, AtomSep.ObjLink.LinkPlacement.targetBase]; rw [BitVec.add_zero]
    exact sepConj_elim_right _ _

/-! ## 2. Bounded `Formatter::{write_str, pad_integral}` & `<u64 as Display>::fmt` -/

private theorem readSlice_fmt_0_8 (dataPtr vtablePtr : BitVec 64) (flags : BitVec 32)
    (width prec : BitVec 16) :
    AtomSep.Pure.readSlice (formatterBytes dataPtr vtablePtr flags width prec) 0 8 =
      leBytes64 dataPtr := by
  simp [formatterBytes, AtomSep.Pure.readSlice, leBytes64]

private theorem readSlice_fmt_8_8 (dataPtr vtablePtr : BitVec 64) (flags : BitVec 32)
    (width prec : BitVec 16) :
    AtomSep.Pure.readSlice (formatterBytes dataPtr vtablePtr flags width prec) 8 8 =
      leBytes64 vtablePtr := by
  simp [formatterBytes, AtomSep.Pure.readSlice, leBytes64]

private theorem readSlice_fmt_16_4 (dataPtr vtablePtr : BitVec 64) (flags : BitVec 32)
    (width prec : BitVec 16) :
    AtomSep.Pure.readSlice (formatterBytes dataPtr vtablePtr flags width prec) 16 4 =
      leBytes32 flags := by
  simp [formatterBytes, AtomSep.Pure.readSlice, leBytes64, leBytes32]

private theorem readSlice_fmt_20_2 (dataPtr vtablePtr : BitVec 64) (flags : BitVec 32)
    (width prec : BitVec 16) :
    AtomSep.Pure.readSlice (formatterBytes dataPtr vtablePtr flags width prec) 20 2 =
      leBytes16 width := by
  simp [formatterBytes, AtomSep.Pure.readSlice, leBytes64, leBytes32, leBytes16]

private theorem decodeLE_leBytes64 (v : BitVec 64) : Val.decodeLE .w64 (leBytes64 v) = .int .w64 v :=
  Val.decodeLE_encodeLE .w64 (v := .int .w64 v) rfl

private theorem decodeLE_leBytes32 (v : BitVec 32) : Val.decodeLE .w32 (leBytes32 v) = .int .w32 v :=
  Val.decodeLE_encodeLE .w32 (v := .int .w32 v) rfl

private theorem decodeLE_leBytes16 (v : BitVec 16) : Val.decodeLE .w16 (leBytes16 v) = .int .w16 v :=
  Val.decodeLE_encodeLE .w16 (v := .int .w16 v) rfl

private theorem abiCallOk_intro_ctx {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx extra : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hextra : ctx ⊢ extra)
    (h : AbiCallOk onExit entry ctx { spec with pre := fun rb => spec.pre rb ∗ extra }) :
    AbiCallOk onExit entry ctx spec := by
  intro rb cap hsp hcap
  refine AtomSep.Reaches.mono_pre (P' := ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗
    (spec.pre rb ∗ extra)) ?_ (h rb cap hsp hcap)
  refine Entails.trans (AtomSep.sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) ?_
  refine Entails.trans (by sep_perm : _ ⊢ ctx ∗ (ctx ∗ AtomSep.regsOwn rb ∗
    AtomSep.StackBelow rb.sp cap ∗ spec.pre rb)) ?_
  refine Entails.trans (AtomSep.sepConj_mono_left _ hextra) (by sep_perm)

private theorem val_int64_inj {a b : BitVec 64} (h : Val.int .w64 a = Val.int .w64 b) : a = b := by
  cases h; rfl

private theorem readArgs_cc2_1 (rb : AtomSep.MachineRegs) :
    readCallConvArgs cc2_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1] := rfl

private theorem readRets_cc2_1 (rb : AtomSep.MachineRegs) :
    readCallConvRets cc2_1 rb = [.int .w64 rb.x0] := rfl

private theorem readArgs_cc3_1 (rb : AtomSep.MachineRegs) :
    readCallConvArgs cc3_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] := rfl

private theorem readRets_cc3_1 (rb : AtomSep.MachineRegs) :
    readCallConvRets cc3_1 rb = [.int .w64 rb.x0] := rfl

private theorem readArgs_cc5_1 (rb : AtomSep.MachineRegs) :
    readCallConvArgs cc5_1 rb =
      [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3, .int .w64 rb.x4] := rfl

private theorem readRets_cc5_1 (rb : AtomSep.MachineRegs) :
    readCallConvRets cc5_1 rb = [.int .w64 rb.x0] := rfl

private theorem readArgs_cc6_1 (rb : AtomSep.MachineRegs) :
    readCallConvArgs cc6_1 rb =
      [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3,
       .int .w64 rb.x4, .int .w64 rb.x5] := rfl

private theorem readRets_cc6_1 (rb : AtomSep.MachineRegs) :
    readCallConvRets cc6_1 rb = [.int .w64 rb.x0] := rfl

private def bfmtWriteStrV4Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : BoundedFmtVtable onExit ctx) (dataPtr strPtr : BitVec 64) (sdq : Dfrac)
    (bs : List (BitVec 8)) (rem : Nat) : V4CallSpec SepProp where
  cc := ccId_gpr 3 1
  pre := fun args =>
    ⌜args = [.int .w64 dataPtr, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)] ∧
      strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsTo strPtr sdq bs ∗ vt.recv dataPtr rem
  post := fun _ rets =>
    ∃ₛ r0 : BitVec 64, ⌜rets = [.int .w64 r0] ∧ r0.truncate 32 = 0#32⌝ ∗
      ptsTo strPtr sdq bs ∗ vt.recv dataPtr (rem - bs.length)

private theorem bfmtWriteStrV4_fnSpecAt {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    [SepPersistent ctx] (vt : BoundedFmtVtable onExit ctx)
    (dataPtr strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (rem : Nat)
    (hbs : bs.length ≤ rem) {sig : AtomSep.ABI.V2.CallSig}
    (hSig : callConvToCallSig? cc3_1 vt.stackNeed .sysv = some sig) :
    ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit vt.writeStrFn
      (V4CallSpec.toCallSpec sig (bfmtWriteStrV4Spec vt dataPtr strPtr sdq bs rem)) := by
  refine fnSpecAt_of_abiCallOk_v4 hSig (Nat.le_refl _) (fun rb => ?_) (fun _ rb' => ?_)
    (vt.hwrite_str dataPtr strPtr sdq bs rem hbs)
  · rw [readArgs_cc3_1]; dsimp only [bfmtWriteStrV4Spec, bfmtWriteStrSpec]
    refine pure_sepConj_elim_left fun ⟨hArgs, hBnd⟩ => ?_
    simp only [List.cons.injEq, and_true] at hArgs
    rcases hArgs with ⟨h0, h1, h2⟩
    exact pure_sepConj_intro_left
      ⟨val_int64_inj h0, val_int64_inj h1, val_int64_inj h2, hBnd⟩ Entails.rfl
  · rw [readRets_cc3_1]; dsimp only [bfmtWriteStrV4Spec, bfmtWriteStrSpec]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜rb'.x0.truncate 32 = 0#32⌝ ∗
      (ptsTo strPtr sdq bs ∗ vt.recv dataPtr (rem - bs.length))) ?_
    refine pure_sepConj_elim_left fun hr0 => ?_
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ rb'.x0)
    exact pure_sepConj_intro_left ⟨rfl, hr0⟩ Entails.rfl

private abbrev runtimeFmtWriteStrAtom :=
  LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom

private abbrev rustStdFmtWriteStrAtom :=
  VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom

private def fmtWriteStrRemap : PlRemap where
  atoms := [(rustStdFmtWriteStrAtom.id, .atom runtimeFmtWriteStrAtom.id 0)]
  syms := []

private theorem fmtWriteStr_twin_ok :
    checkTwinCodeAtom fmtWriteStrRemap runtimeFmtWriteStrAtom rustStdFmtWriteStrAtom = true := by
  decide +kernel

/-- Bounded `Formatter::write_str` (`bs.length ≤ rem`). -/
@[expose] def bfmtFormatterWriteStrSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : BoundedFmtVtable onExit ctx) (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) (strPtr : BitVec 64) (sdq : Dfrac)
    (bs : List (BitVec 8)) (rem : Nat) : AbiSpec where
  stackNeed := vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = fmtPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    ptsTo strPtr sdq bs ∗ vt.recv dataPtr rem
  post := fun _ rb' =>
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    ptsTo strPtr sdq bs ∗ ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ vt.recv dataPtr (rem - bs.length)
#derive_abi_frames bfmtFormatterWriteStrSpec

theorem bfmt_formatter_write_str_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vt : BoundedFmtVtable onExit ctx)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (rem : Nat) (hbs : bs.length ≤ rem)
    (hplEx : PanicHookExtraPlacement pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_str") ctx
      (bfmtFormatterWriteStrSpec vt fmtPtr dataPtr fdq flags width prec strPtr sdq bs rem) := by
  rw [hplEx.sym_fmt_write_str]
  have hcodeRt : ctx ⊢ CodeAtomLoaded runtimeFmtWriteStrAtom pl :=
    Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel)
  have hcodeStd : ctx ⊢ CodeAtomLoaded rustStdFmtWriteStrAtom (fmtWriteStrRemap.apply pl) :=
    ctx_codeAtomLoaded_of_checkTwin hcodeRt fmtWriteStr_twin_ok
  refine abiCallOk_of_twin_entry (m := fmtWriteStrRemap)
    (aSrc := runtimeFmtWriteStrAtom) (aDst := rustStdFmtWriteStrAtom) (by decide) ?_
  let wsV4 := bfmtWriteStrV4Spec vt dataPtr strPtr sdq bs rem
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun _ _ _ => False
      callsInd := fun fnPtr ccId spec => fnPtr = vt.writeStrFn ∧ ccId = ccId_gpr 3 1 ∧ spec = wsV4 }
  have hLower := formatterWriteStr_lower_l2 (onExit := onExit) (fmtWriteStrRemap.apply pl) ctx
    envCtx vt.stackNeed hcodeStd (by
      rintro sig fnPtr spec hSig ⟨rfl, _, rfl⟩
      exact bfmtWriteStrV4_fnSpecAt vt dataPtr strPtr sdq bs rem hbs hSig)
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args =>
        ⌜args = [.int .w64 fmtPtr, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)] ∧
          fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        ptsTo strPtr sdq bs ∗ vt.recv dataPtr rem ∗
        ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn)
      post := fun _ rets =>
        ∃ₛ r0 : BitVec 64, ⌜rets = [.int .w64 r0] ∧ r0.truncate 32 = 0#32⌝ ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
          ptsTo strPtr sdq bs ∗ vt.recv dataPtr (rem - bs.length) }
  have hAbi := ProofLib.Arm64.V4.ErasedSteps.abiCallOk_of_abiLowerSoundTermNoTpidr_conseq
    (abiSpec := { bfmtFormatterWriteStrSpec vt fmtPtr dataPtr fdq flags width prec strPtr sdq bs rem with
      pre := fun rb =>
        (bfmtFormatterWriteStrSpec vt fmtPtr dataPtr fdq flags width prec strPtr sdq bs rem).pre rb ∗
        ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) })
    (v4Spec := v4Spec) (Nat.le_of_eq (Nat.zero_add _))
    (fun rb => by
      rw [readArgs_cc3_1]; dsimp only [bfmtFormatterWriteStrSpec, v4Spec]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜rb.x0 = fmtPtr ∧ rb.x1 = strPtr ∧
        rb.x2 = BitVec.ofNat 64 bs.length ∧ fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
        strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun ⟨h0, h1, h2, hfa, hfb, hsb⟩ => ?_
      refine pure_sepConj_intro_left ⟨by simp [h0, h1, h2], hfa, hfb, hsb⟩ (by sep_perm))
    (fun _ rb' => by
      rw [readRets_cc3_1]; dsimp only [bfmtFormatterWriteStrSpec, v4Spec]
      refine AtomSep.sepExists_elim fun r0 => pure_sepConj_elim_left fun ⟨hEq, hr0⟩ => ?_
      cases hEq; sep_cancel)
    hLower fun args _ab => by
      dsimp only [v4Spec, allocaRes]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜args = [.int .w64 fmtPtr, .int .w64 strPtr,
        .int .w64 (BitVec.ofNat 64 bs.length)] ∧ fmtPtr.toNat % 8 = 0 ∧
        fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun ⟨hArgs, _, _, hsb⟩ => ?_
      subst hArgs
      wp_erased_enter
      refine Entails.trans (by sep_perm : _ ⊢
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗ _) ?_
      refine ProofLib.Arm64.V4.ErasedSteps.wpOps_cons_load_ro_erased
        (w := .w64) (base := fmtPtr) (dq := fdq)
        (fullBs := formatterBytes dataPtr vt.vtablePtr flags width prec)
        (off := 0) (sliceBs := leBytes64 dataPtr)
        (hAddr := by simp [envGet]) (hBnd := by rw [VerifiedLibraries.RustStd.formatterBytes_length]; decide)
        (hSlice := readSlice_fmt_0_8 dataPtr vt.vtablePtr flags width prec) (hRest := ?_)
      rw [decodeLE_leBytes64]
      wp_erased_pure
      refine ProofLib.Arm64.V4.ErasedSteps.wpOps_cons_load_ro_erased
        (w := .w64) (base := fmtPtr) (dq := fdq)
        (fullBs := formatterBytes dataPtr vt.vtablePtr flags width prec)
        (off := 8) (sliceBs := leBytes64 vt.vtablePtr)
        (hAddr := by simp [envGet]) (hBnd := by rw [VerifiedLibraries.RustStd.formatterBytes_length]; decide)
        (hSlice := readSlice_fmt_8_8 dataPtr vt.vtablePtr flags width prec) (hRest := ?_)
      rw [decodeLE_leBytes64]
      wp_erased_pure
      refine Entails.trans (by sep_perm : _ ⊢
        ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗ _) ?_
      refine ProofLib.Arm64.V4.ErasedSteps.wpOps_cons_load_erased
        (w := .w64) (addr := vt.vtablePtr + 0x18#64) (dq := .discarded)
        (bs := leBytes64 vt.writeStrFn) (hAddr := by simp [envGet])
        (hLen := by simp [leBytes64, MemW.bytes]) (hRest := ?_)
      rw [decodeLE_leBytes64]
      dsimp only [wpOps]
      refine ProofLib.V4.Tactics.wpTerm_tailCallInd_erased (A := arm64V4Arch)
        (tgt := vt.writeStrFn) (spec := wsV4)
        (F := ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
          ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn))
        (hTgt := by simp [envGet]) (hCall := (⟨rfl, rfl, rfl⟩ : envCtx.callsInd _ _ _))
        (hPre := ?_) (hCont := ?_)
      · dsimp only [wsV4, bfmtWriteStrV4Spec, envGetList, envGet, List.map,
          arm64V4Arch, allocaResAux, formatterWriteStr_l2]
        change _ ⊢ (⌜_⌝ ∗ ptsTo strPtr sdq bs ∗ vt.recv dataPtr rem) ∗ _
        refine Entails.trans (by sep_perm : _ ⊢
          (⌜True ∧ fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
            ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn)) ∗
          ((ptsTo strPtr sdq bs ∗ vt.recv dataPtr rem) ∗
            (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
              ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn)))) ?_
        refine Entails.trans (sepConj_elim_right _ _) (AtomSep.sepConj_mono_left _ ?_)
        exact pure_sepConj_intro_left ⟨rfl, hsb⟩ Entails.rfl
      · intro retVals
        dsimp only [wsV4, bfmtWriteStrV4Spec, arm64V4Arch,
          allocaRes, allocaResAux, formatterWriteStr_l2]
        change ((∃ₛ r0 : BitVec 64, _) ∗ _) ⊢ _
        rw [AtomSep.sepExists_sepConj_left]
        refine AtomSep.sepExists_elim fun r0 => ?_
        refine Entails.trans (by sep_perm : _ ⊢ ⌜retVals = [.int .w64 r0] ∧ r0.truncate 32 = 0#32⌝ ∗ _) ?_
        refine pure_sepConj_elim_left fun h => Entails.trans ?_ (AtomSep.bupd_intro _)
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
            ⌜retVals = [.int .w64 r0] ∧ r0.truncate 32 = 0#32⌝) ∗
          (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            ptsTo strPtr sdq bs ∗ vt.recv dataPtr (rem - bs.length))) ?_
        refine Entails.trans (sepConj_elim_right _ _) ?_
        refine Entails.trans (pure_sepConj_intro_left h Entails.rfl) ?_
        refine Entails.trans (by sep_perm : _ ⊢ AtomSep.emp ∗ _)
          (AtomSep.sepConj_mono_right _ (AtomSep.sepExists_intro _ r0))
  exact abiCallOk_intro_ctx vt.hvtable_slot hAbi

/-- Bounded unpadded `Formatter::pad_integral` (`digits.length ≤ rem`). -/
@[expose] def bfmtPadIntegralSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : BoundedFmtVtable onExit ctx) (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (prec : BitVec 16) (digitsPtr : BitVec 64) (ddq : Dfrac)
    (digits : List (BitVec 8)) (rem : Nat) : AbiSpec where
  stackNeed := Nat.max 160 vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = fmtPtr ∧ rb.x1.truncate 32 = 1#32 ∧ rb.x3 = 0#64 ∧
      rb.x4 = digitsPtr ∧ rb.x5 = BitVec.ofNat 64 digits.length ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ digitsPtr.toNat + digits.length ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ptsTo digitsPtr ddq digits ∗ vt.recv dataPtr rem
  post := fun _ rb' =>
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ptsTo digitsPtr ddq digits ∗ ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ vt.recv dataPtr (rem - digits.length)
#derive_abi_frames bfmtPadIntegralSpec

private theorem flags_bit21_zero_and {flags : BitVec 32} (h21 : flags &&& 0x200000#32 = 0#32) :
    (BitVec.zeroExtend 64 flags &&& 0x200000#64).truncate 32 = 0#32 := by
  have htr : (BitVec.zeroExtend 64 flags &&& 0x200000#64).truncate 32 = flags &&& 0x200000#32 := by
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  rw [htr, h21]

private theorem flags_bit23_zero_and {flags : BitVec 32} (h23 : flags &&& 0x800000#32 = 0#32) :
    BitVec.zeroExtend 64 flags &&& 0x800000#64 = 0#64 := by
  have : BitVec.zeroExtend 64 flags &&& BitVec.zeroExtend 64 0x800000#32 =
      BitVec.zeroExtend 64 (flags &&& 0x800000#32) := by simp
  rw [show (0x800000#64 : BitVec 64) = BitVec.zeroExtend 64 0x800000#32 from rfl, this, h23]
  rfl

private def writePrefixNoopV4Spec : V4CallSpec SepProp where
  cc := ccId_gpr 5 1
  pre := fun args =>
    ∃ₛ a0 a1 a2 a3 a4 : BitVec 64,
      ⌜args = [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4] ∧
        a2.truncate 32 = 0xffffffff#32 ∧ a3 = 0#64⌝
  post := fun _ rets => ⌜rets = [.int .w64 0#64]⌝

private theorem writePrefixNoop_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode_wp : ctx ⊢ CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    {sig : AtomSep.ABI.V2.CallSig}
    (hSig : callConvToCallSig? cc5_1 48 .sysv = some sig) :
    ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
      (pl.atomAddr rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom.id)
      (V4CallSpec.toCallSpec sig writePrefixNoopV4Spec) := by
  refine fnSpecAt_of_abiCallOk_v4 hSig (Nat.le_refl _) (fun rb => ?_) (fun _ rb' => ?_)
    (write_prefix_atom_ok onExit pl ctx hcode_wp)
  · rw [readArgs_cc5_1]; dsimp only [writePrefixNoopV4Spec, writePrefixSpec]
    refine AtomSep.sepExists_elim fun a0 => AtomSep.sepExists_elim fun a1 =>
      AtomSep.sepExists_elim fun a2 => AtomSep.sepExists_elim fun a3 =>
      AtomSep.sepExists_elim fun a4 => AtomSep.pure_elim fun ⟨hArgs, h2, h3⟩ => ?_
    cases hArgs
    exact pure_intro ⟨h2, h3⟩
  · rw [readRets_cc5_1]; dsimp only [writePrefixNoopV4Spec, writePrefixSpec]
    exact AtomSep.pure_elim fun hx0 => pure_intro (by simp [hx0])

theorem bfmt_pad_integral_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vt : BoundedFmtVtable onExit ctx)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (digitsPtr : BitVec 64) (ddq : Dfrac) (digits : List (BitVec 8)) (rem : Nat)
    (hdig_rem : digits.length ≤ rem)
    (hplPh : PanicHookPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
      (bfmtPadIntegralSpec vt fmtPtr dataPtr fdq flags prec digitsPtr ddq digits rem) := by
  have hcode_pad : ctx ⊢ CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel)
  have hcode_wp : ctx ⊢ CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel)
  have hven_wp := hplPh.no_veneers rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88
  rw [hplPh.sym_pad_integral]
  let maxCallee := Nat.max 48 (vt.stackNeed - 112)
  let wsV4 := bfmtWriteStrV4Spec vt dataPtr digitsPtr ddq digits rem
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym ccId spec => sym = 0 ∧ ccId = ccId_gpr 5 1 ∧ spec = writePrefixNoopV4Spec
      callsInd := fun fnPtr ccId spec => fnPtr = vt.writeStrFn ∧ ccId = ccId_gpr 3 1 ∧ spec = wsV4 }
  have hLower := padIntegral_lower_l2 (onExit := onExit) pl ctx envCtx maxCallee 48 vt.stackNeed
    (Nat.le_max_left _ _) (by simp only [maxCallee, Nat.max_def]; split <;> omega) hcode_pad hven_wp
    (by
      rintro sig spec hSig ⟨_, _, rfl⟩
      refine ⟨by rfl, ?_⟩
      simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
        AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact writePrefixNoop_fnSpecAt hcode_wp hSig)
    (by
      rintro sig fnPtr spec hSig ⟨rfl, _, rfl⟩
      exact bfmtWriteStrV4_fnSpecAt vt dataPtr digitsPtr ddq digits rem hdig_rem hSig)
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 6 1
      pre := fun args =>
        ∃ₛ (x1 x2 : BitVec 64),
          ⌜args = [.int .w64 fmtPtr, .int .w64 x1, .int .w64 x2, .int .w64 0#64,
            .int .w64 digitsPtr, .int .w64 (BitVec.ofNat 64 digits.length)] ∧
            x1.truncate 32 = 1#32 ∧ fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
            digitsPtr.toNat + digits.length ≤ 2 ^ 64 ∧
            flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          ptsTo digitsPtr ddq digits ∗ vt.recv dataPtr rem ∗
          ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn)
      post := fun _ rets =>
        ∃ₛ r0 : BitVec 64, ⌜rets = [.int .w64 r0] ∧ r0.truncate 32 = 0#32⌝ ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          ptsTo digitsPtr ddq digits ∗ vt.recv dataPtr (rem - digits.length) }
  have hAbi := ProofLib.Arm64.V4.ErasedSteps.abiCallOk_of_abiLowerSoundTermNoTpidr_conseq
    (abiSpec := { bfmtPadIntegralSpec vt fmtPtr dataPtr fdq flags prec digitsPtr ddq digits rem with
      pre := fun rb =>
        (bfmtPadIntegralSpec vt fmtPtr dataPtr fdq flags prec digitsPtr ddq digits rem).pre rb ∗
        ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) })
    (v4Spec := v4Spec) (by dsimp only [bfmtPadIntegralSpec, maxCallee]; simp only [Nat.max_def]; split <;> split <;> omega)
    (fun rb => by
      rw [readArgs_cc6_1]; dsimp only [bfmtPadIntegralSpec, v4Spec]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜rb.x0 = fmtPtr ∧ rb.x1.truncate 32 = 1#32 ∧
        rb.x3 = 0#64 ∧ rb.x4 = digitsPtr ∧ rb.x5 = BitVec.ofNat 64 digits.length ∧
        fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ digitsPtr.toNat + digits.length ≤ 2 ^ 64 ∧
        flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun ⟨h0, h1, h3, h4, h5, hfa, hfb, hdb, hf21, hf23⟩ => ?_
      refine Entails.trans ?_ (AtomSep.sepExists_intro _ rb.x1)
      refine Entails.trans ?_ (AtomSep.sepExists_intro _ rb.x2)
      exact pure_sepConj_intro_left ⟨by simp [h0, h3, h4, h5], h1, hfa, hfb, hdb, hf21, hf23⟩
        (by sep_perm))
    (fun _ rb' => by
      rw [readRets_cc6_1]; dsimp only [bfmtPadIntegralSpec, v4Spec]
      refine AtomSep.sepExists_elim fun r0 => pure_sepConj_elim_left fun ⟨hEq, hr0⟩ => ?_
      cases hEq; sep_cancel)
    hLower fun args _ab => by
      dsimp only [v4Spec, allocaRes]
      rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun x1 => ?_
      rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun x2 => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hArgs, hx1, _, _, hdb, hf21, hf23⟩ => ?_
      subst hArgs
      have h21 := flags_bit21_zero_and hf21
      have h23 := flags_bit23_zero_and hf23
      wp_erased_enter
      wp_erased_pure
      refine Entails.trans (by sep_perm : _ ⊢
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗ _) ?_
      refine ProofLib.Arm64.V4.ErasedSteps.wpOps_cons_load_ro_erased
        (w := .w32) (base := fmtPtr) (dq := fdq)
        (fullBs := formatterBytes dataPtr vt.vtablePtr flags 0#16 prec)
        (off := 16) (sliceBs := leBytes32 flags)
        (hAddr := by simp [envGet]) (hBnd := by rw [VerifiedLibraries.RustStd.formatterBytes_length]; decide)
        (hSlice := readSlice_fmt_16_4 dataPtr vt.vtablePtr flags 0#16 prec) (hRest := ?_)
      rw [decodeLE_leBytes32]
      wp_erased_pure
      wp_erased_term
      have hCond0 : ((BitVec.zeroExtend 64 flags &&& 0x800000#64) != 0#64) = false := by
        rw [h23]; decide
      simp only [hCond0, Bool.false_eq_true, ↓reduceIte]
      wp_erased_steps
      refine ProofLib.Arm64.V4.ErasedSteps.wpOps_cons_load_ro_erased
        (w := .w16) (base := fmtPtr) (dq := fdq)
        (fullBs := formatterBytes dataPtr vt.vtablePtr flags 0#16 prec)
        (off := 20) (sliceBs := leBytes16 0#16)
        (hAddr := by simp [envGet]) (hBnd := by rw [VerifiedLibraries.RustStd.formatterBytes_length]; decide)
        (hSlice := readSlice_fmt_20_2 dataPtr vt.vtablePtr flags 0#16 prec) (hRest := ?_)
      rw [decodeLE_leBytes16]
      wp_erased_pure
      wp_erased_term
      have hUlt : ∀ x : BitVec 64, BitVec.ult x (BitVec.zeroExtend 64 (0#16 : BitVec 16)) = false :=
        fun x => by simp [BitVec.ult]
      simp only [hUlt, Bool.false_eq_true, ↓reduceIte]
      wp_erased_steps
      refine ProofLib.Arm64.V4.ErasedSteps.wpOps_cons_load_ro_erased
        (w := .w64) (base := fmtPtr) (dq := fdq)
        (fullBs := formatterBytes dataPtr vt.vtablePtr flags 0#16 prec)
        (off := 0) (sliceBs := leBytes64 dataPtr)
        (hAddr := by simp [envGet]) (hBnd := by rw [VerifiedLibraries.RustStd.formatterBytes_length]; decide)
        (hSlice := readSlice_fmt_0_8 dataPtr vt.vtablePtr flags 0#16 prec) (hRest := ?_)
      rw [decodeLE_leBytes64]
      wp_erased_pure
      refine ProofLib.Arm64.V4.ErasedSteps.wpOps_cons_load_ro_erased
        (w := .w64) (base := fmtPtr) (dq := fdq)
        (fullBs := formatterBytes dataPtr vt.vtablePtr flags 0#16 prec)
        (off := 8) (sliceBs := leBytes64 vt.vtablePtr)
        (hAddr := by simp [envGet]) (hBnd := by rw [VerifiedLibraries.RustStd.formatterBytes_length]; decide)
        (hSlice := readSlice_fmt_8_8 dataPtr vt.vtablePtr flags 0#16 prec) (hRest := ?_)
      rw [decodeLE_leBytes64]
      wp_erased_pure
      refine wpOps_call_erased_rule (A := arm64V4Arch) (spec := writePrefixNoopV4Spec)
        (F := ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          ptsTo digitsPtr ddq digits ∗ vt.recv dataPtr rem ∗
          ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn))
        (hCall := (⟨rfl, rfl, rfl⟩ : envCtx.calls _ _ _)) (hPre := ?_) (hCont := ?_)
      · dsimp only [writePrefixNoopV4Spec, envGetList, envGet, List.map, arm64V4Arch,
          allocaResAux, padIntegral_l2]
        change _ ⊢ (∃ₛ a0 a1 a2 a3 a4 : BitVec 64, _) ∗ _
        refine Entails.trans (by sep_perm : _ ⊢ AtomSep.emp ∗ _) (AtomSep.sepConj_mono_left _ ?_)
        simp only [BitVec.zero_or, hx1, h21]
        refine Entails.trans ?_ (AtomSep.sepExists_intro _ dataPtr)
        refine Entails.trans ?_ (AtomSep.sepExists_intro _ vt.vtablePtr)
        refine Entails.trans ?_ (AtomSep.sepExists_intro _ 0xffffffff#64)
        refine Entails.trans ?_ (AtomSep.sepExists_intro _ 0#64)
        refine Entails.trans ?_ (AtomSep.sepExists_intro _ 0#64)
        refine pure_intro ⟨rfl, by decide, rfl⟩
      · intro rets
        dsimp only [writePrefixNoopV4Spec]
        change (⌜rets = [.int .w64 0#64]⌝ ∗ _) ⊢ _
        refine pure_sepConj_elim_left fun hRets => ?_
        subst hRets
        dsimp only [List.reverse, List.reverseAux, List.append]
        wp_erased_steps
        rw [show ((0#64 &&& 1#64) != 0#64) = false from rfl]
        simp only [Bool.false_eq_true, ↓reduceIte]
        wp_erased_steps
        refine ProofLib.V4.Tactics.wpTerm_tailCallInd_erased (A := arm64V4Arch)
          (tgt := vt.writeStrFn) (spec := wsV4)
          (F := ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn))
          (hTgt := by simp [envGet]) (hCall := (⟨rfl, rfl, rfl⟩ : envCtx.callsInd _ _ _))
          (hPre := ?_) (hCont := ?_)
        · dsimp only [wsV4, bfmtWriteStrV4Spec, envGetList, envGet, List.map,
            arm64V4Arch, allocaResAux, padIntegral_l2]
          change _ ⊢ (⌜_⌝ ∗ ptsTo digitsPtr ddq digits ∗ vt.recv dataPtr rem) ∗ _
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo digitsPtr ddq digits ∗ vt.recv dataPtr rem) ∗
            (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
              ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn))) ?_
          refine AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left ⟨?_, hdb⟩ Entails.rfl)
          simp
        · intro retVals
          dsimp only [wsV4, bfmtWriteStrV4Spec, arm64V4Arch,
            allocaRes, allocaResAux, padIntegral_l2]
          change ((∃ₛ r0 : BitVec 64, _) ∗ _) ⊢ _
          rw [AtomSep.sepExists_sepConj_left]
          refine AtomSep.sepExists_elim fun r0 => ?_
          refine Entails.trans (by sep_perm : _ ⊢ ⌜retVals = [.int .w64 r0] ∧ r0.truncate 32 = 0#32⌝ ∗ _) ?_
          refine pure_sepConj_elim_left fun h => Entails.trans ?_ (AtomSep.bupd_intro _)
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
              ⌜retVals = [.int .w64 r0] ∧ r0.truncate 32 = 0#32⌝) ∗
            (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
              ptsTo digitsPtr ddq digits ∗ vt.recv dataPtr (rem - digits.length))) ?_
          refine Entails.trans (sepConj_elim_right _ _) ?_
          refine Entails.trans (pure_sepConj_intro_left h Entails.rfl) ?_
          refine Entails.trans (by sep_perm : _ ⊢ AtomSep.emp ∗ _)
            (AtomSep.sepConj_mono_right _ (AtomSep.sepExists_intro _ r0))
  exact abiCallOk_intro_ctx vt.hvtable_slot hAbi

/-- Bounded `core::fmt::Arguments` callback contract deducting `budget ≤ rem`. -/
@[expose] def bfmtArgSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : BoundedFmtVtable onExit ctx) (argStackNeed budget : Nat) (argRes : SepProp)
    (valPtr fmtPtr dataPtr : BitVec 64) (rem : Nat) : AbiSpec where
  stackNeed := argStackNeed
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ argRes ∗
    ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
    vt.recv dataPtr rem
  post := fun _ rb' =>
    argRes ∗ ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
    ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ vt.recv dataPtr (rem - budget)
#derive_abi_frames bfmtArgSpec

private theorem sub_twenty_sub_len {L : Nat} (hL : L ≤ 20) :
    20#64 - BitVec.ofNat 64 (20 - L) = BitVec.ofNat 64 L := by
  have hsum : BitVec.ofNat 64 (20 - L) + BitVec.ofNat 64 L = 20#64 := by
    rw [← BitVec.ofNat_add, show (20 - L) + L = 20 by omega]
  rw [← hsum, BitVec.add_comm, BitVec.add_sub_cancel]

private theorem reclaim_scratch20 (s : BitVec 64) {off : Nat} (bs : List (BitVec 8))
    (hsum : off + bs.length = 20) :
    (ptsToUninit s off ∗ ptsTo (s + BitVec.ofNat 64 off) .full bs) ⊢ |==> ptsToUninit s 20 := by
  refine Entails.trans (sepConj_mono_right _ (ptsTo_uninit_of_full _ bs))
    (Entails.trans (bupd_frame_l _ _) ?_)
  rw [← ptsToUninit_add (by omega : off + bs.length ≤ 2 ^ 64), hsum]
  exact Entails.rfl

private def fmtInnerU64V4Spec (v : BitVec 64) (bufPtr : BitVec 64) : V4CallSpec SepProp where
  cc := ccId_gpr 3 1
  pre := fun args =>
    ⌜args = [.int .w64 v, .int .w64 bufPtr, .int .w64 20#64] ∧ bufPtr.toNat + 20 ≤ 2 ^ 64⌝ ∗
    ptsToUninit bufPtr 20
  post := fun _ rets =>
    let digits := formatDecimalNat v.toNat
    ⌜rets = [.int .w64 (BitVec.ofNat 64 (20 - digits.length))]⌝ ∗
    ptsToUninit bufPtr (20 - digits.length) ∗
    ptsTo (bufPtr + BitVec.ofNat 64 (20 - digits.length)) .full digits

private theorem fmtInnerU64V4_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (v bufPtr : BitVec 64)
    (hcode_inner : ctx ⊢ CodeAtomLoaded rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl)
    {sig : AtomSep.ABI.V2.CallSig}
    (hSig : callConvToCallSig? cc3_1 16 .sysv = some sig) :
    ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
      (pl.atomAddr rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom.id)
      (V4CallSpec.toCallSpec sig (fmtInnerU64V4Spec v bufPtr)) := by
  refine fnSpecAt_of_abiCallOk_v4 hSig (Nat.le_refl _) (fun rb => ?_) (fun _ rb' => ?_)
    (fmt_inner_atom_ok onExit pl ctx v bufPtr hcode_inner hlut)
  · rw [readArgs_cc3_1]; dsimp only [fmtInnerU64V4Spec, fmtInnerU64Spec]
    refine pure_sepConj_elim_left fun ⟨hArgs, hBnd⟩ => ?_
    simp only [List.cons.injEq, and_true] at hArgs
    rcases hArgs with ⟨h0, h1, h2⟩
    exact pure_sepConj_intro_left
      ⟨val_int64_inj h0, val_int64_inj h1, val_int64_inj h2, hBnd⟩ Entails.rfl
  · rw [readRets_cc3_1]; dsimp only [fmtInnerU64V4Spec, fmtInnerU64Spec]
    refine pure_sepConj_elim_left fun hr0 => ?_
    exact pure_sepConj_intro_left (by simp [hr0]) Entails.rfl

private def bfmtPadIntegralV4Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : BoundedFmtVtable onExit ctx) (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (prec : BitVec 16) (digitsPtr : BitVec 64) (ddq : Dfrac)
    (digits : List (BitVec 8)) (rem : Nat) : V4CallSpec SepProp where
  cc := ccId_gpr 6 1
  pre := fun args =>
    ⌜args = [.int .w64 fmtPtr, .int .w64 1#64, .int .w64 1#64, .int .w64 0#64,
      .int .w64 digitsPtr, .int .w64 (BitVec.ofNat 64 digits.length)] ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ digitsPtr.toNat + digits.length ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ptsTo digitsPtr ddq digits ∗ vt.recv dataPtr rem
  post := fun _ rets =>
    ∃ₛ r0 : BitVec 64, ⌜rets = [.int .w64 r0] ∧ r0.truncate 32 = 0#32⌝ ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
      ptsTo digitsPtr ddq digits ∗ vt.recv dataPtr (rem - digits.length)

private theorem bfmtPadIntegralV4_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vt : BoundedFmtVtable onExit ctx)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (digitsPtr : BitVec 64) (ddq : Dfrac) (digits : List (BitVec 8)) (rem : Nat)
    (hdig_rem : digits.length ≤ rem)
    (hplPh : PanicHookPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl)
    {sig : AtomSep.ABI.V2.CallSig}
    (hSig : callConvToCallSig? cc6_1 (Nat.max 160 vt.stackNeed) .sysv = some sig) :
    ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
      (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral")
      (V4CallSpec.toCallSpec sig (bfmtPadIntegralV4Spec vt fmtPtr dataPtr fdq flags prec digitsPtr ddq digits rem)) := by
  refine fnSpecAt_of_abiCallOk_v4 hSig (Nat.le_refl _) (fun rb => ?_) (fun _ rb' => ?_)
    (bfmt_pad_integral_sym_ok vt fmtPtr dataPtr fdq flags prec digitsPtr ddq digits rem hdig_rem hplPh hctxPh)
  · rw [readArgs_cc6_1]; dsimp only [bfmtPadIntegralV4Spec, bfmtPadIntegralSpec]
    refine pure_sepConj_elim_left fun ⟨hArgs, hfa, hfb, hdb, hf21, hf23⟩ => ?_
    simp only [List.cons.injEq, and_true] at hArgs
    rcases hArgs with ⟨h0, h1, _, h3, h4, h5⟩
    exact pure_sepConj_intro_left
      ⟨val_int64_inj h0, by rw [val_int64_inj h1]; rfl, val_int64_inj h3,
       val_int64_inj h4, val_int64_inj h5, hfa, hfb, hdb, hf21, hf23⟩ Entails.rfl
  · rw [readRets_cc6_1]; dsimp only [bfmtPadIntegralV4Spec, bfmtPadIntegralSpec]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜rb'.x0.truncate 32 = 0#32⌝ ∗
      (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        ptsTo digitsPtr ddq digits ∗ vt.recv dataPtr (rem - digits.length))) ?_
    refine pure_sepConj_elim_left fun hr0 => ?_
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ rb'.x0)
    exact pure_sepConj_intro_left ⟨rfl, hr0⟩ Entails.rfl

/-- Bounded `<u64 as Display>::fmt` (`20 ≤ rem`, consumes `20` bytes from `rem`). -/
@[expose] def bfmtDisplayU64Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : BoundedFmtVtable onExit ctx) (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 64)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (rem : Nat) : AbiSpec where
  stackNeed := 80 + Nat.max 160 vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr ∧ valPtr.toNat + 8 ≤ 2 ^ 64 ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
    ptsToU64 valPtr vdq v ∗ ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    vt.recv dataPtr rem
  post := fun _ rb' =>
    ptsToU64 valPtr vdq v ∗ ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ vt.recv dataPtr (rem - 20)

theorem bfmt_display_u64_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vt : BoundedFmtVtable onExit ctx)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 64)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (rem : Nat) (hrem20 : 20 ≤ rem)
    (hplPh : PanicHookPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "_RNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmt") ctx
      (bfmtDisplayU64Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec rem) := by
  have hcode_disp : ctx ⊢ CodeAtomLoaded rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel)
  have hcode_inner : ctx ⊢ CodeAtomLoaded rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel)
  have hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk5; sep_cancel)
  have hven_inner := hplPh.no_veneers rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x2c
  have hven_pad := hplPh.no_veneers rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x48
  rw [hplPh.sym_display_usize]
  let digits := formatDecimalNat v.toNat
  have hlen1 : 1 ≤ digits.length := (formatDecimalNat_u64_length v.isLt).1
  have hlen20 : digits.length ≤ 20 := (formatDecimalNat_u64_length v.isLt).2
  have hdig_rem : digits.length ≤ rem := Nat.le_trans hlen20 hrem20
  let padStack := Nat.max 160 vt.stackNeed
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym ccId spec =>
        (sym = 0 ∧ ccId = ccId_gpr 3 1 ∧ ∃ bufPtr : BitVec 64, spec = fmtInnerU64V4Spec v bufPtr) ∨
        (sym = 1 ∧ ccId = ccId_gpr 6 1 ∧ ∃ digPtr : BitVec 64,
          spec = bfmtPadIntegralV4Spec vt fmtPtr dataPtr fdq flags prec digPtr .full digits rem)
      callsInd := fun _ _ _ => False }
  have hLower := displayUsize_lower_l2 (onExit := onExit) pl ctx envCtx padStack
    (Nat.le_trans (by decide) (Nat.le_max_left _ _)) hcode_disp hven_inner hven_pad
    (by
      rintro sig spec hSig (⟨_, _, bufPtr, rfl⟩ | ⟨h01, _⟩)
      · exact fmtInnerU64V4_fnSpecAt v bufPtr hcode_inner hlut hSig
      · cases h01)
    (by
      rintro sig spec hSig (⟨h10, _⟩ | ⟨_, _, digPtr, rfl⟩)
      · cases h10
      · refine ⟨by rfl, ?_⟩
        simpa [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
          using bfmtPadIntegralV4_fnSpecAt vt fmtPtr dataPtr fdq flags prec digPtr .full digits rem
            hdig_rem hplPh hctxPh hSig)
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 1
      pre := fun args =>
        ⌜args = [.int .w64 valPtr, .int .w64 fmtPtr] ∧ valPtr.toNat + 8 ≤ 2 ^ 64 ∧
          fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
          flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
        ptsToU64 valPtr vdq v ∗ ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        vt.recv dataPtr rem
      post := fun _ rets =>
        ∃ₛ r0 : BitVec 64, ⌜rets = [.int .w64 r0] ∧ r0.truncate 32 = 0#32⌝ ∗
          ptsToU64 valPtr vdq v ∗ ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          vt.recv dataPtr (rem - 20) }
  refine ProofLib.Arm64.V4.ErasedSteps.abiCallOk_of_abiLowerSoundTermNoTpidr_conseq
    (v4Spec := v4Spec) (Nat.le_refl _)
    (fun rb => by
      rw [readArgs_cc2_1]; dsimp only [bfmtDisplayU64Spec, v4Spec]
      refine pure_sepConj_elim_left fun ⟨h0, h1, hvb, hfa, hfb, hf21, hf23⟩ => ?_
      exact pure_sepConj_intro_left ⟨by simp [h0, h1], hvb, hfa, hfb, hf21, hf23⟩ Entails.rfl)
    (fun _ rb' => by
      rw [readRets_cc2_1]; dsimp only [bfmtDisplayU64Spec, v4Spec]
      refine AtomSep.sepExists_elim fun r0 => pure_sepConj_elim_left fun ⟨hEq, hr0⟩ => ?_
      cases hEq; sep_cancel)
    hLower fun args ab => by
      dsimp only [v4Spec, allocaRes]
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hArgs, _, hfa, hfb, hf21, hf23⟩ => ?_
      subst hArgs
      change ((ptsToU64 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        vt.recv dataPtr rem) ∗
        (⌜(ab 0).toNat + 20 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 20 ∗ AtomSep.emp)) ⊢ _
      refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 20 ≤ 2 ^ 64⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun hAbBnd => ?_
      wp_erased_enter
      wp_erased_pure
      refine Entails.trans (by sep_perm : _ ⊢ ptsTo valPtr vdq (leBytes64 v) ∗ _) ?_
      refine ProofLib.Arm64.V4.ErasedSteps.wpOps_cons_load_erased
        (w := .w64) (addr := valPtr) (dq := vdq) (bs := leBytes64 v)
        (hAddr := by simp [envGet]) (hLen := by simp [leBytes64, MemW.bytes]) (hRest := ?_)
      rw [decodeLE_leBytes64]
      wp_erased_pure
      refine wpOps_call_erased_rule (A := arm64V4Arch) (spec := fmtInnerU64V4Spec v (ab 0))
        (F := ptsToU64 valPtr vdq v ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          vt.recv dataPtr rem)
        (hCall := (Or.inl ⟨rfl, rfl, ab 0, rfl⟩ : envCtx.calls _ _ _)) (hPre := ?_) (hCont := ?_)
      · dsimp only [fmtInnerU64V4Spec, envGetList, envGet, List.map]
        change _ ⊢ (⌜_⌝ ∗ ptsToUninit (ab 0) 20) ∗ _
        refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0) 20 ∗ _)
          (AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left ⟨?_, hAbBnd⟩ Entails.rfl))
        simp
      · intro rets1
        dsimp only [fmtInnerU64V4Spec]
        change ((⌜rets1 = _⌝ ∗ _) ∗ _) ⊢ _
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun hRets1 => ?_
        subst hRets1
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
        wp_erased_pure
        have hDigPtrBnd :
            (ab 0 + BitVec.ofNat 64 (20 - digits.length)).toNat + digits.length ≤ 2 ^ 64 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 20 - digits.length < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : (ab 0).toNat + (20 - digits.length) < 2 ^ 64)]
          omega
        refine wpOps_call_erased_rule (A := arm64V4Arch)
          (spec := bfmtPadIntegralV4Spec vt fmtPtr dataPtr fdq flags prec
            (ab 0 + BitVec.ofNat 64 (20 - digits.length)) .full digits rem)
          (F := ptsToU64 valPtr vdq v ∗ ptsToUninit (ab 0) (20 - digits.length))
          (hCall := (Or.inr ⟨rfl, rfl, ab 0 + BitVec.ofNat 64 (20 - digits.length), rfl⟩ : envCtx.calls _ _ _))
          (hPre := ?_) (hCont := ?_)
        · dsimp only [bfmtPadIntegralV4Spec, envGetList, envGet, List.map]
          change _ ⊢ (⌜_⌝ ∗ ptsTo fmtPtr fdq _ ∗ ptsTo _ .full digits ∗ vt.recv dataPtr rem) ∗ _
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
              ptsTo (ab 0 + BitVec.ofNat 64 (20 - digits.length)) .full digits ∗
              vt.recv dataPtr rem) ∗ _)
            (AtomSep.sepConj_mono_left _
              (pure_sepConj_intro_left ⟨?_, hfa, hfb, hDigPtrBnd, hf21, hf23⟩ Entails.rfl))
          simp [digits, sub_twenty_sub_len hlen20]
        · intro rets2
          dsimp only [bfmtPadIntegralV4Spec]
          change ((∃ₛ r0 : BitVec 64, _) ∗ _) ⊢ _
          rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun r0 => ?_
          refine Entails.trans (by sep_perm : _ ⊢ ⌜rets2 = [.int .w64 r0] ∧ r0.truncate 32 = 0#32⌝ ∗ _) ?_
          refine pure_sepConj_elim_left fun ⟨hRets2, hr0⟩ => ?_
          subst hRets2
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
          wp_erased_steps
          have hRec : (ptsToUninit (ab 0) (20 - digits.length) ∗
              ptsTo (ab 0 + BitVec.ofNat 64 (20 - digits.length)) .full digits) ⊢
              |==> ptsToUninit (ab 0) 20 :=
            reclaim_scratch20 (ab 0) digits (by omega)
          have hWeak : vt.recv dataPtr (rem - digits.length) ⊢ vt.recv dataPtr (rem - 20) :=
            vt.recv_mono dataPtr (by omega)
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsToUninit (ab 0) (20 - digits.length) ∗
              ptsTo (ab 0 + BitVec.ofNat 64 (20 - digits.length)) .full digits) ∗
            (vt.recv dataPtr (rem - digits.length) ∗
              (ptsToU64 valPtr vdq v ∗
                ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec)))) ?_
          refine Entails.trans (sepConj_mono hRec (sepConj_mono hWeak Entails.rfl)) ?_
          refine Entails.trans (bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
          change _ ⊢ (⌜(ab 0).toNat + 20 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 20 ∗ AtomSep.emp) ∗ _
          refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (ab 0) 20 ∗ AtomSep.emp) ∗ _) ?_
          refine sepConj_mono (pure_sepConj_intro_left hAbBnd Entails.rfl) ?_
          refine Entails.trans ?_ (AtomSep.sepExists_intro _ r0)
          exact pure_sepConj_intro_left ⟨rfl, hr0⟩ (by sep_perm)

end LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt2
