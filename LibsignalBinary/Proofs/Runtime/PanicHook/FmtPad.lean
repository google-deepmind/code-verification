/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Runtime.Spec
public import VerifiedLibraries.RustStd.Proofs.Fmt.StrDisplay
public import VerifiedLibraries.RustStd.Proofs.Fmt.FmtWrite
public import GeneratedLean.PanicHookAtoms -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Object.PlacementTransport
import VerifiedLibraries.RustStd.Proofs.V5Helpers
import VerifiedLibraries.RustStd.Proofs.CcTable
import VerifiedLibraries.RustStd.Generated.Fmt.StrDisplayV4
import VerifiedLibraries.RustStd.Proofs.Fmt.StrDisplayV4
import GeneratedLean.VDec.PhV5RefStrDisplayDecomp

/-!
# PanicHook String-Formatting Atoms (`LibsignalBinary.Proofs.Runtime.PanicHook.FmtPad`)

Verification of the three-function string-formatting cluster:

1. `core::fmt::Formatter::pad` (unpadded fast path, delegated to
   `VerifiedLibraries.RustStd.formatter_pad_unpadded_atom_ok`)
2. `<str as core::fmt::Display>::fmt` (via `Formatter::pad` tail-jump)
3. `<&str as core::fmt::Display>::fmt` (ProofLib V5 `MidProg` over `PhV5RefStrDisplayDecomp`
   + `VerifiedLibraries.RustStd.formatterPad_lower_l2`)
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Runtime.PanicHook.FmtPad

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails Dfrac AbiSpec AbiCallOk CodeAtomLoaded ptsTo emp
  sepConj_mono_left sepConj_elim_left pure_sepConj_elim_left pure_sepConj_intro_left pure_elim)
open AtomSep.ABI.V2 (CallSig AtomVeneersLoaded)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded.retag0 pullPlacement0)
open VerifiedLibraries.RustStd (FmtWriteVtable fmtWriteStrSpec formatterBytes
  formatterPadUnpaddedSpec strDisplaySpec fmtArgSpec defaultFmtFlags
  cc3_1 ccId_gpr formatterPad_l2 formatterPad_lower_l2 abiCallOk_of_v4_noTpidr_noAllocas)
open ProofLib.V4 (Val SymId V4CallSpec envGet envGetList wpFnTerm)
open ProofLib.Arm64.V4 (Arm64EnvCtx arm64V4Arch aapcs64CallConv FrameChunksAbLayout
  arm64V4Arch_logic_entails arm64V4Arch_logic_sepConj)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList fnSpecAt_of_abiCallOk_v4)
open ProofLib.Core.V5 (MidFn MidProg wpProgCall_enter_noAllocas)
open ProofLib.Arm64.V5 (arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr
  arm64ProgLinked_empty arm64ProgLinked_add abiCallOk_of_wpProgCall_gpr
  fnSpecAt_of_abiCallOk_gpr arm64NoTpidrWith_mono_stackNeed aapcs64GprVals)
open GeneratedLean.VDec.PhV5RefStrDisplayDecomp (phRefStrDisplay_l2 phRefStrDisplay_hints
  phRefStrDisplay_ccTable phRefStrDisplay_ccEntries phRefStrDisplay_lowerSoundWith)

abbrev padAtom :=
  LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom
abbrev strDispAtom :=
  LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom
abbrev refStrDispAtom :=
  LibsignalBinary.Generated.PanicHook.rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsiKaSbYLw9fL_3stdAtom

private abbrev fmtWriteRes {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (dataPtr : BitVec 64) (bs : List (BitVec 8))
    (s : σ) (r0 : BitVec 64) : SepProp :=
  ∃ₛ failed : Bool, ∃ₛ s' : σ,
    ⌜vt.onWrite s bs s' failed ∧ r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
    vt.recv dataPtr s' failed

private theorem matchGprList1_frame {P Q : BitVec 64 → SepProp} {F : SepProp} {rets : List Val}
    (h : ∀ r0, (P r0 ∗ F) ⊢ Q r0) :
    (matchGprList 1 rets (fun rs => match rs with | [r0] => P r0 | _ => ⌜False⌝) ∗ F) ⊢
      matchGprList 1 rets (fun rs => match rs with | [r0] => Q r0 | _ => ⌜False⌝) := by
  cases rets with
  | nil => dsimp only [matchGprList]; exact pure_sepConj_elim_left False.elim
  | cons v tl =>
    cases v with
    | int w r0 =>
      cases w <;> try (dsimp only [matchGprList]; exact pure_sepConj_elim_left False.elim)
      cases tl with
      | nil => dsimp only [matchGprList]; exact h r0
      | cons _ _ => dsimp only [matchGprList]; exact pure_sepConj_elim_left False.elim
    | _ => dsimp only [matchGprList]; exact pure_sepConj_elim_left False.elim

private theorem retag_padAtom {pl : LinkPlacement} {ctx : SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded padAtom pl) :
    ctx ⊢ CodeAtomLoaded
      VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom
      (pullPlacement0 pl (fun _ => padAtom.id) id) :=
  Entails.trans hcode (CodeAtomLoaded.retag0 rfl (by decide) (by decide +kernel) (by decide) (by decide))

private theorem strDisplay_veneer_tail_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {P : BitVec 64 → BitVec 64 → BitVec 64 → SepProp}
    {Q : BitVec 64 → SepProp} {stk : Nat}
    (hcode_str : ctx ⊢ CodeAtomLoaded strDispAtom pl)
    (hven_str : ctx ⊢ AtomVeneersLoaded strDispAtom pl)
    (hpad : AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad") ctx
      { stackNeed := stk, pre := fun rb => P rb.x0 rb.x1 rb.x2, post := fun _ rb' => Q rb'.x0 }) :
    AbiCallOk onExit (pl.atomAddr strDispAtom.id) ctx
      { stackNeed := stk, pre := fun rb => P rb.x2 rb.x0 rb.x1, post := fun _ rb' => Q rb'.x0 } := by
  let rPad : AtomSep.ObjLink.RelocSite :=
    { offset := 0x10, kind := .jump26,
      target := .sym "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad" false, addend := 0 }
  let padSpec : AbiSpec :=
    { stackNeed := stk, pre := fun rb => P rb.x0 rb.x1 rb.x2, post := fun _ rb' => Q rb'.x0 }
  let padV4 : V4CallSpec SepProp :=
    mkV4GprSpec 0 3 1 (fun xs => match xs with | [a0, a1, a2] => P a0 a1 a2 | _ => ⌜False⌝)
      (fun _ rs => match rs with | [r0] => Q r0 | _ => ⌜False⌝)
  let padCs := ProofLib.Arm64.V4.V4CallSpec.toCallSpec (CallSig.c 3 1 stk .sysv) padV4
  have hfn : ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.resolveTarget rPad.target rPad.addend) padCs := by
    rw [show pl.resolveTarget rPad.target rPad.addend =
        pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad" from by
      dsimp only [rPad]; rw [AtomSep.ObjLink.LinkPlacement.resolveTarget_zero]; rfl]
    exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
      (fun _ => by dsimp [padSpec, aapcs64GprVals]; exact Entails.refl _)
      (fun _ _ => by dsimp [padSpec, aapcs64GprVals]; exact Entails.refl _) hpad
  have hven_fn : ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
      (pl.callTargetAddend strDispAtom.id rPad.offset rPad.target rPad.addend) padCs :=
    Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx))
      (Entails.trans (AtomSep.sepConj_mono hven_str hfn)
        (AtomSep.ABI.V2.atomVeneersLoaded_callTargetAddend (r := rPad) (by decide) (Or.inr rfl)))
  have hpad_call : AbiCallOk onExit (pl.callTarget strDispAtom.id 0x10 rPad.target) ctx padSpec := by
    have hcall_abi := (AtomSep.ABI.V2.fnSpecAt_iff_abiCallOk).mp hven_fn
    rw [show pl.callTargetAddend strDispAtom.id rPad.offset rPad.target rPad.addend =
        pl.callTarget strDispAtom.id 0x10 rPad.target from by
      dsimp only [rPad, AtomSep.ObjLink.LinkPlacement.callTargetAddend, AtomSep.ObjLink.LinkPlacement.callTarget]
      rw [AtomSep.ObjLink.LinkPlacement.resolveTarget_zero]] at hcall_abi
    exact hcall_abi.conseq (Nat.le_refl _)
      (fun _ => by dsimp [padSpec, padCs, padV4, mkV4GprSpec, ProofLib.Arm64.V4.V4CallSpec.toCallSpec,
        AtomSep.ABI.V2.CallSpec.toAbiSpec, AtomSep.ABI.V2.CallSig.readArgs, AtomSep.ABI.V2.RegLoc.read, matchGprList]
                   exact Entails.refl _)
      (fun _ _ => by dsimp [padSpec, padCs, padV4, mkV4GprSpec, ProofLib.Arm64.V4.V4CallSpec.toCallSpec,
        AtomSep.ABI.V2.CallSpec.toAbiSpec, AtomSep.ABI.V2.CallSig.readRets, AtomSep.ABI.V2.RegLoc.read, matchGprList]
                     exact Entails.refl _)
  intro rb cap hsp hcap
  have hCodeCtx : ctx ⊢ CodeAtomLoaded strDispAtom pl := hcode_str
  sym_steps 4; norm_regs
  let rb1 : AtomSep.MachineRegs := { rb with x0 := rb.x2, x1 := rb.x0, x2 := rb.x1, x8 := rb.x1 }
  exact AtomSep.Reaches.mono_pre
    (P' := ctx ∗ AtomSep.regsOwn rb1 ∗ AtomSep.StackBelow rb1.sp cap ∗ padSpec.pre rb1 ∗ emp)
    (by dsimp only [padSpec, rb1]; sep_perm)
    (AtomSep.step_atom_tail_jump26_conseq_for (atom := strDispAtom) (pl := pl) (off := 0x10)
      (r := rPad) (rb0 := rb) (rb := rb1) (cap := cap) (spec := padSpec) (flavor := .sysv) (R := emp)
      (Q := fun rb' => AtomSep.StackBelow rb.sp cap ∗ Q rb'.x0)
      hCodeCtx (by decide) (by decide) (by decide) rfl (by decide) (by decide)
      rfl (by constructor <;> rfl) hsp hcap hpad_call
      (fun _ _ => by dsimp only [padSpec, rb1]; sep_perm))

/-- Symbol-level verification of `core::fmt::Formatter::pad` on the unpadded fast path,
delegated to `VerifiedLibraries.RustStd.formatter_pad_unpadded_atom_ok`. -/
theorem formatter_pad_unpadded_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (s : σ)
    (hsym : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad" = pl.atomAddr padAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded padAtom pl) (_hven : ctx ⊢ AtomVeneersLoaded padAtom pl) :
    AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad") ctx
      (formatterPadUnpaddedSpec vt fmtPtr dataPtr fdq flags width prec strPtr sdq bs s) := by
  rw [hsym]
  exact VerifiedLibraries.RustStd.formatter_pad_unpadded_atom_ok onExit
    (pullPlacement0 pl (fun _ => padAtom.id) id) ctx vt
    fmtPtr dataPtr fdq flags width prec strPtr sdq bs s (retag_padAtom hcode)

/-- Symbol-level verification of `<str as core::fmt::Display>::fmt` on an unpadded `Formatter`,
delegating `Formatter::pad` to `formatter_pad_unpadded_sym_ok`. -/
theorem str_display_fmt_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8))
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16) (s : σ)
    (hsym_str : pl.symAddr "_RNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmt" = pl.atomAddr strDispAtom.id)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad" = pl.atomAddr padAtom.id)
    (hcode_pad : ctx ⊢ CodeAtomLoaded padAtom pl) (hven_pad : ctx ⊢ AtomVeneersLoaded padAtom pl)
    (hcode_str : ctx ⊢ CodeAtomLoaded strDispAtom pl) (hven_str : ctx ⊢ AtomVeneersLoaded strDispAtom pl) :
    AbiCallOk onExit (pl.symAddr "_RNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmt") ctx
      (strDisplaySpec vt strPtr sdq bs fmtPtr dataPtr fdq flags width prec s) := by
  rw [hsym_str]
  have hstep := strDisplay_veneer_tail_step
    (P := fun a0 a1 a2 =>
      ⌜a0 = fmtPtr ∧ a1 = strPtr ∧ a2 = BitVec.ofNat 64 bs.length ∧
        fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
        flags &&& 0x18000000#32 = 0#32⌝ ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
      ptsTo strPtr sdq bs ∗ vt.recv dataPtr s false)
    (Q := fun r0 =>
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
      ptsTo strPtr sdq bs ∗ fmtWriteRes vt dataPtr bs s r0)
    (stk := Nat.max 80 vt.stackNeed) hcode_str hven_str
    (formatter_pad_unpadded_sym_ok vt fmtPtr dataPtr fdq flags width prec strPtr sdq bs s
      hsym_pad hcode_pad hven_pad)
  refine hstep.conseq (by dsimp only [strDisplaySpec]; exact Nat.le_refl _)
    (fun _ => by
      dsimp only [strDisplaySpec]
      exact pure_sepConj_elim_left fun ⟨h0, h1, h2, hfa, hfb, hsb, hfl⟩ =>
        pure_sepConj_intro_left ⟨h2, h0, h1, hfa, hfb, hsb, hfl⟩ (Entails.refl _))
    (fun _ _ => by dsimp only [strDisplaySpec]; exact Entails.refl _)

private theorem formatter_pad_unaligned_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (s : σ)
    (hstr_bnd : strPtr.toNat + bs.length ≤ 2 ^ 64)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad" = pl.atomAddr padAtom.id)
    (hcode_pad : ctx ⊢ CodeAtomLoaded padAtom pl) :
    AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad") ctx
      { stackNeed := Nat.max 80 vt.stackNeed
        pre := fun rb =>
          ⌜rb.x0 = fmtPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length⌝ ∗
          ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
          ptsTo strPtr sdq bs ∗ vt.recv dataPtr s false
        post := fun _ rb' =>
          ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
          ptsTo strPtr sdq bs ∗ fmtWriteRes vt dataPtr bs s rb'.x0 } := by
  let pl' := pullPlacement0 pl (fun _ => padAtom.id) id
  let fmtBs := formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16
  let cbSpec : V4CallSpec SepProp :=
    mkV4GprSpec (ccId_gpr 3 1) 3 1
      (fun xs => match xs with
        | [a0, a1, a2] =>
          ⌜a0 = dataPtr ∧ a1 = strPtr ∧ a2 = BitVec.ofNat 64 bs.length ∧ strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
          ptsTo strPtr sdq bs ∗ vt.recv dataPtr s false
        | _ => ⌜False⌝)
      (fun _ rs => match rs with | [r0] => ptsTo strPtr sdq bs ∗ fmtWriteRes vt dataPtr bs s r0 | _ => ⌜False⌝)
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64, calls := fun _ _ _ => False,
      callsInd := fun fnPtr cc sp => fnPtr = vt.writeStrFn ∧ cc = ccId_gpr 3 1 ∧ sp = cbSpec }
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args => match args with
        | [.int .w64 fp, .int .w64 sp, .int .w64 sl] =>
          ctx ∗ ⌜fp = fmtPtr ∧ sp = strPtr ∧ sl = BitVec.ofNat 64 bs.length⌝ ∗
          ptsTo fmtPtr .full fmtBs ∗ ptsTo strPtr sdq bs ∗ vt.recv dataPtr s false
        | _ => ⌜False⌝
      post := fun _ rets => match rets with
        | [.int .w64 r0] => ptsTo fmtPtr .full fmtBs ∗ ptsTo strPtr sdq bs ∗ fmtWriteRes vt dataPtr bs s r0
        | _ => ⌜False⌝ }
  have hLower := formatterPad_lower_l2 (onExit := onExit) pl' ctx envCtx vt.stackNeed (retag_padAtom hcode_pad)
    (fun sig fnPtr sp hSig hInd => by
      rcases hInd with ⟨rfl, _, rfl⟩
      exact fnSpecAt_of_abiCallOk_v4 hSig (Nat.le_refl _)
        (fun _ => by dsimp [cbSpec, mkV4GprSpec, matchGprList, fmtWriteStrSpec]; exact Entails.refl _)
        (fun _ _ => by dsimp [cbSpec, mkV4GprSpec, matchGprList, fmtWriteStrSpec]; exact Entails.refl _)
        (vt.hwrite_str dataPtr strPtr sdq bs s))
  rw [hsym_pad]
  have hRaw : AbiCallOk onExit (pl.atomAddr padAtom.id) ctx
      { stackNeed := Nat.max 80 vt.stackNeed
        pre := fun rb => ctx ∗ ⌜rb.x0 = fmtPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length⌝ ∗
          ptsTo fmtPtr .full fmtBs ∗ ptsTo strPtr sdq bs ∗ vt.recv dataPtr s false
        post := fun _ rb' => ptsTo fmtPtr .full fmtBs ∗ ptsTo strPtr sdq bs ∗ fmtWriteRes vt dataPtr bs s rb'.x0 } := by
    refine abiCallOk_of_v4_noTpidr_noAllocas (envCtx := envCtx) (cc := cc3_1)
      (stackNeed := 80 + (vt.stackNeed - 80)) (fn := formatterPad_l2) (v4Spec := v4Spec) rfl
      (by simp only [Nat.max_def]; split <;> omega)
      (fun _ => by dsimp [v4Spec]; exact Entails.refl _)
      (fun _ _ => by dsimp [v4Spec]; exact Entails.refl _) hLower fun args _ => by
      dsimp only [v4Spec, wpFnTerm]
      split
      · rename_i fp sp sl
        refine Entails.trans (by sep_perm : _ ⊢
            ⌜fp = fmtPtr ∧ sp = strPtr ∧ sl = BitVec.ofNat 64 bs.length⌝ ∗
            (ctx ∗ ptsTo fmtPtr .full fmtBs ∗ ptsTo strPtr sdq bs ∗ vt.recv dataPtr s false)) ?_
        refine pure_sepConj_elim_left fun ⟨hfp, hsp, hsl⟩ => ?_
        have hfp' : fp = fmtPtr := hfp; have hsp' : sp = strPtr := hsp; subst hfp' hsp'
        rw [hsl]
        have hFmtSplit : ptsTo fp .full fmtBs =
            (ptsTo fp .full (leBytes64 dataPtr) ∗
              ptsTo (fp + 8#64) .full (leBytes64 vt.vtablePtr) ∗
              ptsTo (fp + 16#64) .full (leBytes32 defaultFmtFlags) ∗
              ptsTo (fp + 20#64) .full (leBytes16 0#16 ++ leBytes16 0#16)) := by
          dsimp only [fmtBs, formatterBytes]
          rw [AtomSep.ptsTo_append (by simp [leBytes64, leBytes32, leBytes16]),
              AtomSep.ptsTo_append (by simp [leBytes64, leBytes32, leBytes16]),
              AtomSep.ptsTo_append (by simp [leBytes32, leBytes16])]
          simp only [leBytes64, leBytes32, List.length_cons, List.length_nil]
          simp only [BitVec.add_assoc]; rfl
        refine Entails.trans (sepConj_mono_left _ vt.hvtable_slot) ?_
        rw [hFmtSplit]; wp_erased_enter; wp_erased_steps
        rw [show (defaultFmtFlags &&& 402653184#32 == 0#32) = true by decide]; simp only [↓reduceIte]
        wp_erased_enter; wp_erased_steps
        refine ProofLib.Core.V5.wpTerm_tailCallInd_mid (A := arm64V4Arch) (spec := cbSpec)
          (F := ptsTo fp .full fmtBs) (by simp [envGet]; exact ⟨rfl, rfl, rfl⟩) ?_ ?_
        · dsimp only [cbSpec, mkV4GprSpec, envGetList]
          simp only [arm64V4Arch_logic_sepConj, BitVec.zero_or, List.map, envGet, List.getD,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, matchGprList]
          rw [hFmtSplit]
          refine Entails.trans (by sep_perm : _ ⊢
            ((ptsTo sp sdq bs ∗ vt.recv dataPtr s false) ∗
              (ptsTo fp .full (leBytes64 dataPtr) ∗ ptsTo (fp + 8#64) .full (leBytes64 vt.vtablePtr) ∗
                ptsTo (fp + 16#64) .full (leBytes32 defaultFmtFlags) ∗
                ptsTo (fp + 20#64) .full (leBytes16 0#16 ++ leBytes16 0#16))) ∗
              ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn)) ?_
          exact Entails.trans (sepConj_elim_left _ _)
            (sepConj_mono_left _ (pure_sepConj_intro_left ⟨trivial, trivial, trivial, hstr_bnd⟩ (Entails.refl _)))
        · intro retVals
          simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj]
          dsimp only [cbSpec, mkV4GprSpec, envGetList]
          simp only [List.map, envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.getD_some, matchGprList]
          cases retVals with
          | nil => exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
          | cons v tl =>
            cases v with
            | int w r0 =>
              cases w <;> try exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
              cases tl with
              | nil => dsimp only [matchGprList]; rw [hFmtSplit]; sep_perm
              | cons _ _ => exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
            | _ => exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
      · exact pure_elim False.elim
  intro rb cap hsp hcap
  refine AtomSep.Reaches.mono_pre ?_ (hRaw rb cap hsp hcap)
  dsimp only
  exact Entails.trans (sepConj_mono_left _ (Entails.of_eq (AtomSep.pers_dup ctx))) (by sep_perm)

/-- Atom-level V5 verification of `<&str as core::fmt::Display>::fmt`, calling
`<str as Display>::fmt` + `VerifiedLibraries.RustStd.formatterPad_lower_l2`. -/
theorem ref_str_display_ph_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (refPtr strPtr fmtPtr dataPtr : BitVec 64) (rdq sdq : Dfrac) (bs : List (BitVec 8)) (s : σ)
    (hstr_bnd : strPtr.toNat + bs.length ≤ 2 ^ 64)
    (hcode_pad : ctx ⊢ CodeAtomLoaded padAtom pl) (_hven_pad : ctx ⊢ AtomVeneersLoaded padAtom pl)
    (hcode_str : ctx ⊢ CodeAtomLoaded strDispAtom pl) (hven_str : ctx ⊢ AtomVeneersLoaded strDispAtom pl)
    (hcode_ref : ctx ⊢ CodeAtomLoaded refStrDispAtom pl) (hven_ref : ctx ⊢ AtomVeneersLoaded refStrDispAtom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad" = pl.atomAddr padAtom.id)
    (hsym_str : pl.symAddr "_RNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmt" = pl.atomAddr strDispAtom.id) :
    AbiCallOk onExit (pl.atomAddr refStrDispAtom.id) ctx
      (fmtArgSpec vt (Nat.max 80 vt.stackNeed)
        (ptsTo refPtr rdq (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
          ptsTo strPtr sdq bs)
        bs refPtr fmtPtr dataPtr s) := by
  let symAddr : SymId → BitVec 64
    | 0 => pl.symAddr "_RNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmt"
    | 1 => pl.atomAddr refStrDispAtom.id
    | _ => 0#64
  let stackOf : SymId → Nat := fun _ => Nat.max 80 vt.stackNeed
  have hStrCall : AbiCallOk onExit (symAddr 0) ctx
      { stackNeed := Nat.max 80 vt.stackNeed
        pre := fun rb =>
          ⌜rb.x2 = fmtPtr ∧ rb.x0 = strPtr ∧ rb.x1 = BitVec.ofNat 64 bs.length⌝ ∗
          ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
          ptsTo strPtr sdq bs ∗ vt.recv dataPtr s false
        post := fun _ rb' =>
          ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
          ptsTo strPtr sdq bs ∗ fmtWriteRes vt dataPtr bs s rb'.x0 } := by
    dsimp only [symAddr]; rw [hsym_str]
    exact strDisplay_veneer_tail_step
      (P := fun a0 a1 a2 =>
        ⌜a0 = fmtPtr ∧ a1 = strPtr ∧ a2 = BitVec.ofNat 64 bs.length⌝ ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
        ptsTo strPtr sdq bs ∗ vt.recv dataPtr s false)
      (Q := fun r0 =>
        ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
        ptsTo strPtr sdq bs ∗ fmtWriteRes vt dataPtr bs s r0)
      (stk := Nat.max 80 vt.stackNeed) hcode_str hven_str
      (formatter_pad_unaligned_sym_ok vt fmtPtr dataPtr strPtr sdq bs s hstr_bnd hsym_pad hcode_pad)
  have hExt := arm64ExtSound_withCall_abiCallOk_gpr (sym := 0) (ccId := 1) (nArgs := 3) (nRets := 1)
    (arm64ExtSound_empty symAddr phRefStrDisplay_ccTable stackOf) rfl (Nat.le_refl _)
    (preFn := fun xs => match xs with
      | [a0, a1, a2] =>
        ⌜a2 = fmtPtr ∧ a0 = strPtr ∧ a1 = BitVec.ofNat 64 bs.length⌝ ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
        ptsTo strPtr sdq bs ∗ vt.recv dataPtr s false
      | _ => ⌜False⌝)
    (postFn := fun _ rs => match rs with
      | [r0] =>
        ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
        ptsTo strPtr sdq bs ∗ fmtWriteRes vt dataPtr bs s r0
      | _ => ⌜False⌝)
    (fun _ => by dsimp [aapcs64GprVals]; exact Entails.refl _)
    (fun _ _ => by dsimp [aapcs64GprVals]; exact Entails.refl _) hStrCall
  let mf : MidFn :=
    { fn := phRefStrDisplay_l2, cc := 0,
      abPred := FrameChunksAbLayout phRefStrDisplay_hints.frameSize phRefStrDisplay_hints.chunks }
  have hLinked := arm64ProgLinked_add (sym := 1) (mf := mf) (arm64ProgLinked_empty hExt) rfl
    fun envCtx _ _ _ hEnv => by
      have hLower := phRefStrDisplay_lowerSoundWith onExit pl ctx envCtx
        (Nat.max 80 vt.stackNeed) (fun _ => Nat.max 80 vt.stackNeed) hcode_ref hven_ref
        (fun _ _ => Nat.le_refl _)
        (fun desc calleeCc sig spec hmem hLk hSig hCall => by
          simp only [phRefStrDisplay_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
          subst hmem
          have hcc : calleeCc = aapcs64CallConv 3 1 0 0 false := by
            dsimp [phRefStrDisplay_ccTable, phRefStrDisplay_ccEntries] at hLk; cases hLk; rfl
          subst hcc
          refine ⟨rfl, ?_⟩
          rw [show pl.resolveTarget (.sym "_RNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmt" false) 0 = symAddr 0 by
            simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase, symAddr]]
          exact hEnv 0 1 (aapcs64CallConv 3 1 0 0 false) sig spec rfl hSig hCall)
      exact arm64NoTpidrWith_mono_stackNeed
        (by change 0 + Nat.max 80 vt.stackNeed ≤ Nat.max 80 vt.stackNeed; omega) hLower
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 1) (ccId := 0) (nArgs := 2) (nRets := 1)
    hLinked rfl (Nat.le_refl _)
    (preFn := fun xs => match xs with
      | [a0, a1] =>
        ⌜a0 = refPtr ∧ a1 = fmtPtr⌝ ∗
        (ptsTo refPtr rdq (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
          ptsTo strPtr sdq bs) ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
        vt.recv dataPtr s false
      | _ => ⌜False⌝)
    (postFn := fun _ rs => match rs with
      | [r0] =>
        (ptsTo refPtr rdq (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
          ptsTo strPtr sdq bs) ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
        fmtWriteRes vt dataPtr bs s r0
      | _ => ⌜False⌝)
    (fun _ => by dsimp [fmtArgSpec, aapcs64GprVals]; exact Entails.refl _)
    (fun _ _ => by dsimp [fmtArgSpec, aapcs64GprVals]; exact Entails.refl _)
    (fun xs hlen => by
      rcases xs with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> simp at hlen
      dsimp only
      rw [AtomSep.sepConj_comm ctx, AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨rfl, rfl⟩ => ?_
      rw [AtomSep.ptsTo_append (by simp [leBytes64]), show (leBytes64 strPtr).length = 8 from rfl]
      refine wpProgCall_enter_noAllocas (A := arm64V4Arch) rfl rfl rfl fun ab _ => ?_
      dsimp only [mf, GeneratedLean.VDec.PhV5RefStrDisplayDecomp.phRefStrDisplay_l2]
      prog_enter; prog_steps_block; prog_ext_call! => _
      intro rets
      exact matchGprList1_frame fun _ => by sep_perm)

end LibsignalBinary.Proofs.Runtime.PanicHook.FmtPad
