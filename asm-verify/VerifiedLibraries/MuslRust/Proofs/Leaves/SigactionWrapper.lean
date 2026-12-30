/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Leaves.SigactionBase
public import VerifiedLibraries.MuslRust.Proofs.Leaves.SigactionLibcSpecs
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy
import VerifiedLibraries.MuslRust.Proofs.V4.V5Helpers
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.MuslRust.Generated.GetHandlerSetDecomp
import VerifiedLibraries.MuslRust.Generated.SigactionDecomp

/-!
# `__get_handler_set` and `sigaction` / `__sigaction` (`VerifiedLibraries.MuslRust.Proofs.Leaves.SigactionWrapper`)

Verifies:
- `get_handler_setAtom` (`@[fn_spec "__get_handler_set"]`, `16` bytes, `.jump26` to `memcpy`) via
  ProofLib V5 (`getHandlerSet_l2` + `getHandlerSet_lowerSound` + `abiCallOk_of_singleMidFn_noTpidr`), and
- `sigactionAtom` (`@[fn_spec "sigaction"]` and `@[fn_spec "__sigaction"]`, `180` bytes,
  `stackNeed := 224`, covering `QueryNull`, `QueryOldUninit`, `QueryOldOwnUninit`, `QueryOld`,
  `SetNull`, `SetOldUninit`, and `SetOld`) via ProofLib V5 (`sigaction_l2` +
  `abiCallOk_of_singleMidFn_noTpidr` + `wp_sigaction_delegate`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.Reaches
open AtomSep.ObjLink
open AtomSep.ABI.V2
open ProofLib.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges
open ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust.V4
open VerifiedLibraries.MuslRust.Generated.GetHandlerSetDecomp
open VerifiedLibraries.MuslRust.Generated.SigactionDecomp

/-! ## 1. `__get_handler_set` (`get_handler_setAtom`, `stackNeed := 0`) -/

public section

/-- Persistent code context required by `__get_handler_set`. -/
@[expose] def getHandlerSetCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded get_handler_setAtom pl ∗ CodeAtomLoaded memcpyAtom pl

instance instSepPersistentGetHandlerSetCodeCtx (pl : LinkPlacement) :
    SepPersistent (getHandlerSetCodeCtx pl) :=
  inferInstanceAs (SepPersistent (_ ∗ _))

/-- Contract for `__get_handler_set(set)` writing into `ptsToUninit set 8`. -/
@[expose] def getHandlerSetUninitSpec (pl : LinkPlacement) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0.toNat + 8 ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x0 8 ∗
    MuslSigactionGlobals pl
  post := fun rb rb' =>
    ∃ₛ setBytes : List (BitVec 8),
      ⌜setBytes.length = 8 ∧ rb'.x0 = rb.x0⌝ ∗
      ptsTo rb.x0 .full setBytes ∗
      MuslSigactionGlobals pl

#derive_abi_frames getHandlerSetUninitSpec

/-- Contract for `__get_handler_set(set)` overwriting `ptsTo set .full dstBs` (`dstBs.length = 8`). -/
@[expose] def getHandlerSetSpec (pl : LinkPlacement) (dstBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜dstBs.length = 8 ∧ rb.x0.toNat + 8 ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x0 .full dstBs ∗
    MuslSigactionGlobals pl
  post := fun rb rb' =>
    ∃ₛ setBytes : List (BitVec 8),
      ⌜setBytes.length = 8 ∧ rb'.x0 = rb.x0⌝ ∗
      ptsTo rb.x0 .full setBytes ∗
      MuslSigactionGlobals pl

#derive_abi_frames getHandlerSetSpec

end -- public section

private def getHandlerSetUninitV5Spec (pl : LinkPlacement) : V4CallSpec SepProp :=
  mkV4GprSpec 0 1 1
    (fun xs => match xs with
      | [dst] => ⌜dst.toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToUninit dst 8 ∗ MuslSigactionGlobals pl
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [dst], [rv] =>
          ∃ₛ setBytes : List (BitVec 8),
            ⌜setBytes.length = 8 ∧ rv = dst⌝ ∗ ptsTo dst .full setBytes ∗ MuslSigactionGlobals pl
      | _, _ => ⌜False⌝)

private def memcpyUninit8V5Spec (srcBs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 1 3 1
    (fun xs => match xs with
      | [dst, src, len] =>
          ⌜len = 8#64 ∧ srcBs.length = 8 ∧ dst.toNat + 8 ≤ 2 ^ 64 ∧ src.toNat + 8 ≤ 2 ^ 64⌝ ∗
          ptsToUninit dst 8 ∗ ptsTo src .full srcBs
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [dst, src, _], [rv] =>
          ⌜rv = dst⌝ ∗ ptsTo dst .full srcBs ∗ ptsTo src .full srcBs
      | _, _ => ⌜False⌝)

private abbrev cc1_1 : CallConv Arm64Loc := aapcs64CallConv 1 1 0 0 false
private abbrev cc3_1 : CallConv Arm64Loc := aapcs64CallConv 3 1 0 0 false

private def getHandlerSetEnvCtx (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := fun s =>
    match s with
    | 0 => pl.atomAddr handler_setAtom.id
    | 1 => pl.symAddr "memcpy"
    | 2 => pl.atomAddr get_handler_setAtom.id
    | _ => 0#64
  calls := fun sym ccId spec =>
    sym = 1 ∧ ccId = 1 ∧ ∃ srcBs : List (BitVec 8), spec = memcpyUninit8V5Spec srcBs
  callsInd := fun _ _ _ => False
  callConvs := getHandlerSet_ccTable

private def getHandlerSetProg : MidProg :=
  MidProg.add MidProg.empty 2 { fn := getHandlerSet_l2, cc := 0 }

private theorem wp_getHandlerSetUninit (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (args : List Val) :
    (getHandlerSetUninitV5Spec pl).pre args ⊢
      wpProgCall arm64V4Arch .erased getHandlerSetProg (getHandlerSetEnvCtx pl) { tlsBase := 0#64 }
        (fun out _ => onExit out) 2 0 args ((getHandlerSetUninitV5Spec pl).post args) := by
  dsimp only [getHandlerSetUninitV5Spec, mkV4GprSpec]
  refine matchGprList_elim1 (Q := fun a =>
      wpProgCall arm64V4Arch .erased getHandlerSetProg (getHandlerSetEnvCtx pl) { tlsBase := 0#64 }
        (fun out _ => onExit out) 2 0 a ((getHandlerSetUninitV5Spec pl).post a)) fun dst => ?_
  refine pure_sepConj_elim_left fun hdst_nw => ?_
  refine Entails.trans (Q := MuslSigactionGlobals pl ∗ ptsToUninit dst 8) (by sep_perm) ?_
  unfold MuslSigactionGlobals
  simp only [sepExists_sepConj_left]
  refine sepExists_elim fun hs0 => sepExists_elim fun hs1 =>
    sepExists_elim fun unmask => sepExists_elim fun eintr => ?_
  simp only [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hinv, hhs_al, hhs_nw, hun_al, hei_al⟩ => ?_
  have hmerge_hs :
      (ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
       ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1) =
        ptsTo (pl.atomAddr handler_setAtom.id) .full (leBytes32 hs0 ++ leBytes32 hs1) := by
    dsimp only [ptsToU32]
    rw [ptsTo_append (by simp only [leBytes32, List.length_cons, List.length_nil]; omega)]
    rfl
  let srcBs : List (BitVec 8) := leBytes32 hs0 ++ leBytes32 hs1
  have hsrc_len : srcBs.length = 8 := rfl
  prog_inline
  intro ab _
  prog_enter
  prog_steps
  refine wpProgTerm_tailCall_ext_gpr1 (P := getHandlerSetProg) (ext := getHandlerSetEnvCtx pl)
    (onExit := onExit) (sym := 1) (cc := 1) (nArgs := 3)
    (preFn := fun xs => match xs with
      | [d, s, l] =>
          ⌜l = 8#64 ∧ srcBs.length = 8 ∧ d.toNat + 8 ≤ 2 ^ 64 ∧ s.toNat + 8 ≤ 2 ^ 64⌝ ∗
          ptsToUninit d 8 ∗ ptsTo s .full srcBs
      | _ => ⌜False⌝)
    (postFn := fun xs rs => match xs, rs with
      | [d, s, _], [rv] => ⌜rv = d⌝ ∗ ptsTo d .full srcBs ∗ ptsTo s .full srcBs
      | _, _ => ⌜False⌝)
    (xs := [dst, pl.atomAddr handler_setAtom.id, 8#64])
    (F := ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask ∗
          ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr)
    rfl ⟨rfl, rfl, srcBs, rfl⟩ rfl rfl ?_ fun rv => ?_
  · refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hsrc_len, hdst_nw, hhs_nw⟩ (Entails.refl _)))
    change _ ⊢ (ptsToUninit dst 8 ∗ ptsTo (pl.atomAddr handler_setAtom.id) .full (leBytes32 hs0 ++ leBytes32 hs1)) ∗ _
    rw [← hmerge_hs]
    sep_perm
  · dsimp only
    refine Entails.trans (Q := ⌜rv = dst⌝ ∗
      (ptsTo dst .full srcBs ∗
       ptsTo (pl.atomAddr handler_setAtom.id) .full srcBs ∗
       ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask ∗
       ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr)) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hrv => ?_
    dsimp only [getHandlerSetUninitV5Spec, mkV4GprSpec, matchGprList]
    refine Entails.trans ?_ (sepExists_intro _ srcBs)
    refine pure_sepConj_intro_left ⟨hsrc_len, hrv⟩ ?_
    refine sepConj_mono_right _ ?_
    unfold MuslSigactionGlobals
    refine Entails.trans ?_ (sepExists_intro _ hs0)
    refine Entails.trans ?_ (sepExists_intro _ hs1)
    refine Entails.trans ?_ (sepExists_intro _ unmask)
    refine Entails.trans ?_ (sepExists_intro _ eintr)
    refine pure_sepConj_intro_left ⟨hinv, hhs_al, hhs_nw, hun_al, hei_al⟩ ?_
    change (ptsTo (pl.atomAddr handler_setAtom.id) .full (leBytes32 hs0 ++ leBytes32 hs1) ∗ _) ⊢ _
    rw [← hmerge_hs]
    sep_perm

public section

/-- `get_handler_setAtom` satisfies `getHandlerSetUninitSpec pl`. -/
theorem get_handler_set_uninit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (_hndef_memcpy : pl.undefWeak "memcpy" = false)
    (hven_0c : pl.veneerAt get_handler_setAtom.id 0x0c = none) :
    AbiCallOk onExit (pl.atomAddr get_handler_setAtom.id)
      (getHandlerSetCodeCtx pl) (getHandlerSetUninitSpec pl) := by
  have hVen : getHandlerSetCodeCtx pl ⊢ AtomVeneersLoaded get_handler_setAtom pl :=
    Entails.trans (affine_elim _) (atomVeneersLoaded_of_relocs fun r hr hk => by
      have h0c : r.offset = 0x0c := by
        revert r hr hk; decide
      rw [h0c]; exact hven_0c)
  have hOk := abiCallOk_of_singleMidFn_noTpidr (onExit := onExit) (ctx := getHandlerSetCodeCtx pl)
    (ext := getHandlerSetEnvCtx pl) (stackOf := fun _ => 0) (flavor := .sysv)
    (sym := 2) (ccId := 0) (cc := cc1_1) (sig := CallSig.c 1 1 0 .sysv)
    (fn := getHandlerSet_l2) (spec := getHandlerSetUninitV5Spec pl)
    (fun s cId c sig' sp hCall hLk hSig => by
      rcases hCall with ⟨rfl, rfl, srcBs, rfl⟩
      change some cc3_1 = some c at hLk; cases hLk
      rw [callConvToCallSig?_aapcs64C 3 1 0 .sysv (by omega) (by omega)] at hSig; cases hSig
      change getHandlerSetCodeCtx pl ⊢ FnSpecAt onExit (pl.symAddr "memcpy") _
      rw [hsym_memcpy]
      refine ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4
        (callConvToCallSig?_aapcs64C 3 1 0 .sysv (by omega) (by omega))
        (Nat.le_refl 0) ?_ ?_
        (AbiCallOk.mono_ctx (ctx := CodeAtomLoaded memcpyAtom pl)
          (by dsimp only [getHandlerSetCodeCtx]; exact sepConj_elim_right _ _)
          (memcpy_uninit_atom_ok onExit pl .full srcBs))
      · intro rb
        have hargs : readCallConvArgs cc3_1 rb =
            [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] := rfl
        rw [hargs]; dsimp only [memcpyUninit8V5Spec, mkV4GprSpec, matchGprList, memcpyUninitSpec]
        refine pure_sepConj_elim_left fun ⟨hx2, hlen, hdnw, hsnw⟩ => ?_
        rw [hx2]
        exact pure_sepConj_intro_left ⟨hlen, hdnw, hsnw⟩ (Entails.refl _)
      · intro rb rb'
        have hargs : readCallConvArgs cc3_1 rb =
            [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] := rfl
        have hrets : readCallConvRets cc3_1 rb' = [.int .w64 rb'.x0] := rfl
        rw [hargs, hrets]; dsimp only [memcpyUninit8V5Spec, mkV4GprSpec, matchGprList, memcpyUninitSpec]
        sep_perm)
    rfl (callConvToCallSig?_aapcs64C 1 1 0 .sysv (by omega) (by omega))
    (fun envCtx hSymAddr _ _ hEnvCalls =>
      getHandlerSet_lowerSound onExit pl (getHandlerSetCodeCtx pl) envCtx
        (by dsimp only [getHandlerSetCodeCtx]; exact sepConj_elim_left _ _)
        hVen
        (by
          intro desc calleeCc sig spec hMem hCc hSig hCall
          simp only [getHandlerSet_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          subst hMem
          change some cc3_1 = some calleeCc at hCc; cases hCc
          rw [callConvToCallSig?_aapcs64C 3 1 0 .sysv (by omega) (by omega)] at hSig; cases hSig
          refine ⟨rfl, ?_⟩
          simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
            BitVec.add_zero, getHandlerSetEnvCtx] using hEnvCalls 1 1 cc3_1 (CallSig.c 3 1 0 .sysv) spec
            rfl (callConvToCallSig?_aapcs64C 3 1 0 .sysv (by omega) (by omega)) hCall)
        (by
          intro desc hMem
          simp only [getHandlerSet_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          subst hMem
          rw [hSymAddr]
          simp only [getHandlerSetEnvCtx, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
            handler_setAtomId, BitVec.ofInt_ofNat, BitVec.add_zero]
          rfl))
    (wp_getHandlerSetUninit onExit pl)
  refine AbiCallOk.conseq (Nat.le_refl 0) ?_ ?_ hOk
  · intro rb
    dsimp only [getHandlerSetUninitSpec, V4CallSpec.toAbiSpec, getHandlerSetUninitV5Spec,
      mkV4GprSpec, matchGprList, readCallConvArgs, cc1_1, aapcs64CallConv, Arm64Loc.readMachineRegs]
    exact Entails.refl _
  · intro rb rb'
    dsimp only [getHandlerSetUninitSpec, V4CallSpec.toAbiSpec, getHandlerSetUninitV5Spec,
      mkV4GprSpec, matchGprList, readCallConvArgs, readCallConvRets, cc1_1, aapcs64CallConv,
      Arm64Loc.readMachineRegs]
    exact Entails.refl _

/-- `get_handler_setAtom` satisfies `getHandlerSetSpec pl dstBs`. -/
theorem get_handler_set_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dstBs : List (BitVec 8))
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hndef_memcpy : pl.undefWeak "memcpy" = false)
    (hven_0c : pl.veneerAt get_handler_setAtom.id 0x0c = none) :
    AbiCallOk onExit (pl.atomAddr get_handler_setAtom.id)
      (getHandlerSetCodeCtx pl) (getHandlerSetSpec pl dstBs) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [getHandlerSetSpec]
  apply Reaches.mono_pre (P' :=
    ⌜dstBs.length = 8 ∧ rb.x0.toNat + 8 ≤ 2 ^ 64⌝ ∗
      (ptsTo rb.x0 .full dstBs ∗
        (getHandlerSetCodeCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp 0 ∗ MuslSigactionGlobals pl)))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hdst_len, hdst_nw⟩
  have huninit : ptsTo rb.x0 .full dstBs ⊢ |==> ptsToUninit rb.x0 8 := by
    rw [← hdst_len]
    exact ptsTo_uninit_of_full rb.x0 dstBs
  refine Reaches.bupd_left
    (Entails.trans (sepConj_mono huninit Entails.rfl) (bupd_frame_r _ _)) ?_
  have hcall :=
    get_handler_set_uninit_atom_ok onExit pl hsym_memcpy hndef_memcpy hven_0c
      rb 0 hsp (Nat.le_refl 0)
  dsimp only [getHandlerSetUninitSpec] at hcall
  refine Reaches.mono_pre ?_ hcall
  sep_cancel

@[fn_spec "__get_handler_set"]
theorem get_handler_set_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__get_handler_set" = pl.atomAddr get_handler_setAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hndef_memcpy : pl.undefWeak "memcpy" = false)
    (hven_0c : pl.veneerAt get_handler_setAtom.id 0x0c = none) :
    AbiCallOk onExit (pl.symAddr "__get_handler_set")
      (getHandlerSetCodeCtx pl) (getHandlerSetUninitSpec pl) := by
  rw [hsym]
  exact get_handler_set_uninit_atom_ok onExit pl hsym_memcpy hndef_memcpy hven_0c

@[fn_spec "__get_handler_set"]
theorem get_handler_set_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dstBs : List (BitVec 8))
    (hsym : pl.symAddr "__get_handler_set" = pl.atomAddr get_handler_setAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hndef_memcpy : pl.undefWeak "memcpy" = false)
    (hven_0c : pl.veneerAt get_handler_setAtom.id 0x0c = none) :
    AbiCallOk onExit (pl.symAddr "__get_handler_set")
      (getHandlerSetCodeCtx pl) (getHandlerSetSpec pl dstBs) := by
  rw [hsym]
  exact get_handler_set_atom_ok onExit pl dstBs hsym_memcpy hndef_memcpy hven_0c

/-! ## 2. `sigaction` & `__sigaction` (`sigactionAtom`, `stackNeed := 224`) -/

/-- Persistent code context required by `sigaction` / `__sigaction`. -/
@[expose] def sigactionCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded sigactionAtom pl ∗ libcSigactionCodeCtx pl

instance instSepPersistentSigactionCodeCtx (pl : LinkPlacement) :
    SepPersistent (sigactionCodeCtx pl) :=
  inferInstanceAs (SepPersistent (_ ∗ _))

/-- Contract for `sigaction(sig, NULL, NULL)` (`stackNeed := 224`). -/
@[expose] def sigactionQueryNullSpec : AbiSpec where
  stackNeed := 224
  pre := libcSigactionQueryNullSpec.pre
  post := libcSigactionQueryNullSpec.post

#derive_abi_frames sigactionQueryNullSpec

/-- Contract for `sigaction(sig, NULL, oldact)` into uninitialized `oldact` slices (`stackNeed := 224`). -/
@[expose] def sigactionQueryOldUninitSpec : AbiSpec where
  stackNeed := 224
  pre := libcSigactionQueryOldUninitSpec.pre
  post := libcSigactionQueryOldUninitSpec.post

#derive_abi_frames sigactionQueryOldUninitSpec

/-- Contract for `sigaction(sig, NULL, oldact)` into uninitialized `oldact` slices
    under exclusive `sigActionsOwn acts` (`stackNeed := 224`). -/
@[expose] def sigactionQueryOldOwnUninitSpec (acts : BitVec 32 → SigAction) : AbiSpec where
  stackNeed := 224
  pre := (libcSigactionQueryOldOwnUninitSpec acts).pre
  post := (libcSigactionQueryOldOwnUninitSpec acts).post

#derive_abi_frames sigactionQueryOldOwnUninitSpec

/-- Contract for `sigaction(sig, NULL, oldact)` overwriting 152-byte `oldBs` (`stackNeed := 224`). -/
@[expose] def sigactionQueryOldSpec (oldBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 224
  pre := (libcSigactionQueryOldSpec oldBs).pre
  post := (libcSigactionQueryOldSpec oldBs).post

#derive_abi_frames sigactionQueryOldSpec

/-- Contract for `sigaction(sig, act, NULL)` (`stackNeed := 224`). -/
@[expose] def sigactionSetNullSpec (pl : LinkPlacement) (dqThr dqAct : Dfrac)
    (thrByte : BitVec 8) (acts : BitVec 32 → SigAction) (actBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 224
  pre := (libcSigactionSetNullSpec pl dqThr dqAct thrByte acts actBs).pre
  post := (libcSigactionSetNullSpec pl dqThr dqAct thrByte acts actBs).post

#derive_abi_frames sigactionSetNullSpec

/-- Contract for `sigaction(sig, act, oldact)` into uninitialized `oldact` slices (`stackNeed := 224`). -/
@[expose] def sigactionSetOldUninitSpec (pl : LinkPlacement) (dqThr dqAct : Dfrac)
    (thrByte : BitVec 8) (acts : BitVec 32 → SigAction) (actBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 224
  pre := (libcSigactionSetOldUninitSpec pl dqThr dqAct thrByte acts actBs).pre
  post := (libcSigactionSetOldUninitSpec pl dqThr dqAct thrByte acts actBs).post

#derive_abi_frames sigactionSetOldUninitSpec

/-- Contract for `sigaction(sig, act, oldact)` overwriting 152-byte `oldBs` (`stackNeed := 224`). -/
@[expose] def sigactionSetOldSpec (pl : LinkPlacement) (dqThr dqAct : Dfrac)
    (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs oldBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 224
  pre := (libcSigactionSetOldSpec pl dqThr dqAct thrByte acts actBs oldBs).pre
  post := (libcSigactionSetOldSpec pl dqThr dqAct thrByte acts actBs oldBs).post

#derive_abi_frames sigactionSetOldSpec

end -- public section

/-! ## 3. Parameterized ProofLib V5 `MidProg` WP Proof for `sigaction_l2` -/

private theorem ValidMuslSignum.sigaction_v4_conds {sig : BitVec 32} (h : ValidMuslSignum sig) :
    (sig - 1#32).ule 63#32 = true ∧
    (sig - 32#32 == 2#32) = false ∧
    (2#32 : BitVec 32).ule (sig - 32#32) = true ∧
    (sig == 6#32) = false := by
  obtain ⟨hlo, hhi, hne_abrt, _, _, hnon_internal⟩ := h
  simp only [BitVec.ule_iff_le, beq_eq_false_iff_ne]
  have h1le : (1#32 : BitVec 32) ≤ sig := by rw [BitVec.le_def]; change 1 ≤ sig.toNat; omega
  refine ⟨?_, ?_, ?_, hne_abrt⟩
  · rw [BitVec.le_def, BitVec.toNat_sub_of_le h1le]
    change sig.toNat - 1 ≤ 63
    omega
  · intro heq
    have hnat := congrArg BitVec.toNat heq
    rcases hnon_internal with hlt32 | hge35
    · rw [BitVec.toNat_sub] at hnat
      change (4294967296 - 32 + sig.toNat) % 4294967296 = 2 at hnat
      omega
    · rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 32 ≤ sig.toNat; omega)] at hnat
      change sig.toNat - 32 = 2 at hnat
      omega
  · rw [BitVec.le_def]
    rcases hnon_internal with hlt32 | hge35
    · rw [BitVec.toNat_sub]
      change 2 ≤ (4294967296 - 32 + sig.toNat) % 4294967296
      omega
    · rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 32 ≤ sig.toNat; omega)]
      change 2 ≤ sig.toNat - 32
      omega

private def sigactionDelegateV5Spec
    (Pre Post : BitVec 64 → BitVec 64 → BitVec 64 → SepProp) : V4CallSpec SepProp :=
  mkV4GprSpec 1 3 1
    (fun xs => match xs with
      | [x0, x1, x2] => Pre x0 x1 x2
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [x0, x1, x2], [rv] => ⌜rv = 0#64⌝ ∗ Post x0 x1 x2
      | _, _ => ⌜False⌝)

private def sigactionDelegateEnvCtx (pl : LinkPlacement)
    (Pre Post : BitVec 64 → BitVec 64 → BitVec 64 → SepProp) : Arm64EnvCtx where
  symAddr := fun s =>
    match s with
    | 0 => pl.symAddr "__libc_sigaction"
    | 1 => pl.atomAddr sigactionAtom.id
    | _ => 0#64
  calls := fun sym ccId spec =>
    sym = 0 ∧ ccId = 1 ∧ spec = sigactionDelegateV5Spec Pre Post
  callsInd := fun _ _ _ => False
  callConvs := sigaction_ccTable

private def sigactionProg : MidProg :=
  MidProg.add MidProg.empty 1 { fn := sigaction_l2, cc := 0 }

/-- Parameterized V5 `MidProg` WP proof for `sigaction_l2`: verifies that for any `(Pre, Post)`
    whose precondition entails `ValidMuslSignum (x0.truncate 32)`, `sigaction_l2` skips both cold
    branches (`+0x44` invalid signum, `+0x58` `SIGABRT`), delegates to `__libc_sigaction`, and
    returns `0#64`. -/
private theorem wp_sigaction_delegate {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (Pre Post : BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    (hvalid_pre : ∀ x0 x1 x2, Pre x0 x1 x2 ⊢ ⌜ValidMuslSignum (x0.truncate 32)⌝)
    (args : List Val) :
    (sigactionDelegateV5Spec Pre Post).pre args ⊢
      wpProgCall arm64V4Arch .erased sigactionProg (sigactionDelegateEnvCtx pl Pre Post)
        { tlsBase := 0#64 } (fun out _ => onExit out) 1 0 args
        ((sigactionDelegateV5Spec Pre Post).post args) := by
  dsimp only [sigactionDelegateV5Spec, mkV4GprSpec]
  refine matchGprList_elim3 (Q := fun a =>
      wpProgCall arm64V4Arch .erased sigactionProg (sigactionDelegateEnvCtx pl Pre Post)
        { tlsBase := 0#64 } (fun out _ => onExit out) 1 0 a
        ((sigactionDelegateV5Spec Pre Post).post a)) fun x0 x1 x2 => ?_
  have hAssert : Pre x0 x1 x2 ⊢ ⌜ValidMuslSignum (x0.truncate 32)⌝ ∗ Pre x0 x1 x2 :=
    assert_pure_left (hvalid_pre x0 x1 x2)
  refine Entails.trans hAssert (pure_sepConj_elim_left fun hvalid => ?_)
  obtain ⟨hule, hne2, huge2, hne6⟩ := hvalid.sigaction_v4_conds
  prog_inline
  intro ab _
  -- Block 0 (+0x00): range check + ccmp
  prog_enter
  prog_steps_block
  simp only [hule, ↓reduceIte, hne2, huge2, Bool.not_false, Bool.and_self]
  -- Block 1 (+0x20): SIGABRT check (`sig == 6`)
  prog_enter
  prog_steps_block
  simp only [hne6, Bool.false_eq_true, ↓reduceIte]
  -- Block 2 (+0x2c): call `__libc_sigaction`, trunc/zext `0#64`, ret
  prog_enter
  refine wpProgOps_call_ext_gpr1 (P := sigactionProg) (ext := sigactionDelegateEnvCtx pl Pre Post)
    (onExit := onExit) (sym := 0) (cc := 1) (nArgs := 3)
    (preFn := fun xs => match xs with | [a0, a1, a2] => Pre a0 a1 a2 | _ => ⌜False⌝)
    (postFn := fun xs rs => match xs, rs with
      | [a0, a1, a2], [rv] => ⌜rv = 0#64⌝ ∗ Post a0 a1 a2
      | _, _ => ⌜False⌝)
    (xs := [x0, x1, x2])
    (F := emp)
    rfl ⟨rfl, rfl, rfl⟩ rfl rfl (by dsimp only; sep_perm) fun rv => ?_
  dsimp only
  refine Entails.trans (by sep_perm : ((⌜rv = 0#64⌝ ∗ Post x0 x1 x2) ∗ emp) ⊢ (⌜rv = 0#64⌝ ∗ Post x0 x1 x2)) ?_
  refine pure_sepConj_elim_left fun hrv => ?_
  subst hrv
  prog_steps
  dsimp only [sigactionDelegateV5Spec, mkV4GprSpec, matchGprList]
  exact pure_sepConj_intro_left rfl (Entails.refl _)

private def mkDelegatedAbiSpec (Pre Post : BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    (sn : Nat) : AbiSpec where
  stackNeed := sn
  pre := fun rb => Pre rb.x0 rb.x1 rb.x2
  post := fun rb rb' => ⌜rb'.x0 = 0#64⌝ ∗ Post rb.x0 rb.x1 rb.x2

private theorem sigaction_delegates_v4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (Pre Post : BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hcallee : AbiCallOk onExit (pl.symAddr "__libc_sigaction")
      (libcSigactionCodeCtx pl) (mkDelegatedAbiSpec Pre Post 144))
    (hvalid_pre : ∀ x0 x1 x2, Pre x0 x1 x2 ⊢ ⌜ValidMuslSignum (x0.truncate 32)⌝) :
    AbiCallOk onExit (pl.atomAddr sigactionAtom.id)
      (sigactionCodeCtx pl) (mkDelegatedAbiSpec Pre Post 224) := by
  have hVenLive : sigactionCodeCtx pl ⊢ AtomLiveVeneersLoaded sigactionAtom sigaction_hints pl :=
    Entails.trans (affine_elim _) (atomLiveVeneersLoaded_of_relocs fun r hr _ hLive => by
      have hall : ∀ r' ∈ sigactionAtom.relocs, r'.offset = 0x2c ∨
          ∀ b ∈ sigaction_hints.blocks, b.dead = true ∨ r'.offset < b.off ∨
            b.off + 4 * b.insnsLen ≤ r'.offset := by
        decide
      rcases hall r hr with h2c | hdead
      · rw [h2c]; exact hven_2c
      · exfalso
        rcases hLive with ⟨b, hb, hnd, hlo, hhi⟩
        rcases hdead b hb with hd | hlt | hge
        · rw [hd] at hnd; simp at hnd
        · omega
        · omega)
  have hOk := abiCallOk_of_singleMidFn_noTpidr (onExit := onExit) (ctx := sigactionCodeCtx pl)
    (ext := sigactionDelegateEnvCtx pl Pre Post)
    (stackOf := fun s => if s = 0 then 144 else 224) (flavor := .sysv)
    (sym := 1) (ccId := 0) (cc := sigaction_cc) (sig := CallSig.c 3 1 224 .sysv)
    (fn := sigaction_l2) (spec := sigactionDelegateV5Spec Pre Post)
    (fun s cId c sig' sp hCall hLk hSig => by
      rcases hCall with ⟨rfl, rfl, rfl⟩
      change some cc3_1 = some c at hLk; cases hLk
      change callConvToCallSig? (aapcs64CallConv 3 1 0 0 false) 144 .sysv = some sig' at hSig
      rw [callConvToCallSig?_aapcs64C 3 1 144 .sysv (by omega) (by omega)] at hSig; cases hSig
      change sigactionCodeCtx pl ⊢ FnSpecAt onExit (pl.symAddr "__libc_sigaction") _
      refine ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4
        (callConvToCallSig?_aapcs64C 3 1 144 .sysv (by omega) (by omega))
        (Nat.le_refl 144)
        (fun rb => by
          dsimp only [sigactionDelegateV5Spec, mkV4GprSpec, matchGprList, mkDelegatedAbiSpec,
            readCallConvArgs, cc3_1, aapcs64CallConv, Arm64Loc.readMachineRegs]
          exact Entails.refl _)
        (fun rb rb' => by
          dsimp only [sigactionDelegateV5Spec, mkV4GprSpec, matchGprList, mkDelegatedAbiSpec,
            readCallConvArgs, readCallConvRets, cc3_1, aapcs64CallConv, Arm64Loc.readMachineRegs]
          exact Entails.refl _)
        (AbiCallOk.mono_ctx (ctx := libcSigactionCodeCtx pl)
          (by dsimp only [sigactionCodeCtx]; exact sepConj_elim_right _ _)
          hcallee))
    rfl (callConvToCallSig?_aapcs64C 3 1 224 .sysv (by omega) (by omega))
    (fun envCtx _ _ _ hEnvCalls =>
      (sigaction_lowerSoundWith_liveVeneers onExit pl (sigactionCodeCtx pl) envCtx
        144 (fun _ => 144)
        (by dsimp only [sigactionCodeCtx]; exact sepConj_elim_left _ _)
        hVenLive (fun _ _ => Nat.le_refl _)
        (by
          intro desc calleeCc sig spec hMem hCc hSig hCall
          simp only [sigaction_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          subst hMem
          change some cc3_1 = some calleeCc at hCc; cases hCc
          rw [callConvToCallSig?_aapcs64C 3 1 144 .sysv (by omega) (by omega)] at hSig; cases hSig
          refine ⟨rfl, ?_⟩
          simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
            BitVec.add_zero, sigactionDelegateEnvCtx] using hEnvCalls 0 1 cc3_1 (CallSig.c 3 1 144 .sysv) spec
            rfl (callConvToCallSig?_aapcs64C 3 1 144 .sysv (by omega) (by omega)) hCall)).forget)
    (wp_sigaction_delegate pl Pre Post hvalid_pre)
  refine AbiCallOk.conseq (Nat.le_refl 224) ?_ ?_ hOk
  · intro rb
    dsimp only [mkDelegatedAbiSpec, V4CallSpec.toAbiSpec, sigactionDelegateV5Spec, mkV4GprSpec,
      matchGprList, readCallConvArgs, sigaction_cc, cc3_1, aapcs64CallConv, Arm64Loc.readMachineRegs]
    exact Entails.refl _
  · intro rb rb'
    dsimp only [mkDelegatedAbiSpec, V4CallSpec.toAbiSpec, sigactionDelegateV5Spec, mkV4GprSpec,
      matchGprList, readCallConvArgs, readCallConvRets, sigaction_cc, cc3_1, aapcs64CallConv,
      Arm64Loc.readMachineRegs]
    exact Entails.refl _

private theorem abiCallOk_pull_exists_post {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {sn : Nat}
    {Pre : BitVec 64 → BitVec 64 → BitVec 64 → SepProp}
    {α : Type} {Post : α → BitVec 64 → BitVec 64 → BitVec 64 → SepProp}
    (h : AbiCallOk onExit entry ctx
      (mkDelegatedAbiSpec Pre (fun x0 x1 x2 => ∃ₛ a : α, Post a x0 x1 x2) sn)) :
    AbiCallOk onExit entry ctx
      { stackNeed := sn
        pre := fun rb => Pre rb.x0 rb.x1 rb.x2
        post := fun rb rb' => ∃ₛ a : α, ⌜rb'.x0 = 0#64⌝ ∗ Post a rb.x0 rb.x1 rb.x2 } := by
  refine AbiCallOk.conseq (Nat.le_refl sn) (fun _ => by exact Entails.refl _) (fun rb rb' => ?_) h
  dsimp only [mkDelegatedAbiSpec]
  refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
  rw [sepExists_sepConj_left]
  exact sepExists_mono fun _ => Entails.of_eq (sepConj_comm _ _)

private theorem abiCallOk_push_exists_post {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {sn : Nat}
    {Pre : BitVec 64 → BitVec 64 → BitVec 64 → SepProp}
    {α : Type} {Post : α → BitVec 64 → BitVec 64 → BitVec 64 → SepProp}
    (h : AbiCallOk onExit entry ctx
      { stackNeed := sn
        pre := fun rb => Pre rb.x0 rb.x1 rb.x2
        post := fun rb rb' => ∃ₛ a : α, ⌜rb'.x0 = 0#64⌝ ∗ Post a rb.x0 rb.x1 rb.x2 }) :
    AbiCallOk onExit entry ctx
      (mkDelegatedAbiSpec Pre (fun x0 x1 x2 => ∃ₛ a : α, Post a x0 x1 x2) sn) := by
  refine AbiCallOk.conseq (Nat.le_refl sn) (fun _ => by exact Entails.refl _) (fun rb rb' => ?_) h
  dsimp only [mkDelegatedAbiSpec]
  refine sepExists_elim fun a => ?_
  refine sepConj_mono_right _ (sepExists_intro (fun a => Post a rb.x0 rb.x1 rb.x2) a)

/-! ## 4. Public `sigaction` Atom & Symbol Theorems -/

public section

/-- `sigactionAtom` satisfies `sigactionQueryNullSpec`. -/
theorem sigaction_query_null_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none) :
    AbiCallOk onExit (pl.atomAddr sigactionAtom.id)
      (sigactionCodeCtx pl) sigactionQueryNullSpec := by
  have hcall : AbiCallOk onExit (pl.symAddr "__libc_sigaction")
      (libcSigactionCodeCtx pl)
      (mkDelegatedAbiSpec
        (fun x0 x1 x2 => ⌜ValidMuslSignum (x0.truncate 32) ∧ x1 = 0#64 ∧ x2 = 0#64⌝)
        (fun _ _ _ => emp) 144) :=
    AbiCallOk.conseq (spec := libcSigactionQueryNullSpec) (Nat.le_refl 144)
      (fun _ => by exact Entails.refl _)
      (fun _ _ => by dsimp only [mkDelegatedAbiSpec, libcSigactionQueryNullSpec]; sep_perm)
      (libc_sigaction_query_null_sym_ok (onExit := onExit) hsym_libc hsym_ret hven_170)
  have hdel := sigaction_delegates_v4
    (fun x0 x1 x2 => ⌜ValidMuslSignum (x0.truncate 32) ∧ x1 = 0#64 ∧ x2 = 0#64⌝)
    (fun _ _ _ => emp) hven_2c hcall
    (fun _ _ _ => pure_elim fun ⟨hv, _, _⟩ => pure_intro hv)
  exact AbiCallOk.conseq (Nat.le_refl 224) (fun _ => by exact Entails.refl _)
    (fun _ _ => by dsimp only [sigactionQueryNullSpec, libcSigactionQueryNullSpec, mkDelegatedAbiSpec]; sep_perm)
    hdel

/-- `sigactionAtom` satisfies `sigactionQueryOldUninitSpec`. -/
theorem sigaction_query_old_uninit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.atomAddr sigactionAtom.id)
      (sigactionCodeCtx pl) sigactionQueryOldUninitSpec := by
  exact abiCallOk_pull_exists_post <| sigaction_delegates_v4
    (fun x0 x1 x2 =>
      ⌜ValidMuslSignum (x0.truncate 32) ∧ x1 = 0#64 ∧ x2 ≠ 0#64 ∧ x2.toNat + 152 ≤ 2 ^ 64⌝ ∗
      ptsToUninit x2 16 ∗ ptsToUninit (x2 + 0x88#64) 4)
    (fun _ _ x2 =>
      ∃ₛ oldSa : SigAction,
        ptsTo x2 .full (leBytes64 oldSa.handler ++ leBytes64 oldSa.mask) ∗
        ptsTo (x2 + 0x88#64) .full (leBytes32 (oldSa.flags.truncate 32)))
    hven_2c
    (abiCallOk_push_exists_post
      (libc_sigaction_query_old_uninit_sym_ok hsym_libc hsym_memcpy hsym_ret hven_170 hven_1a0))
    (fun _ _ _ => Entails.trans (sepConj_elim_left _ _) (pure_elim fun ⟨hv, _⟩ => pure_intro hv))

/-- `sigactionAtom` satisfies `sigactionQueryOldOwnUninitSpec acts`. -/
theorem sigaction_query_old_own_uninit_atom_ok (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (acts : BitVec 32 → SigAction)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.atomAddr sigactionAtom.id)
      (sigactionCodeCtx pl) (sigactionQueryOldOwnUninitSpec acts) := by
  exact sigaction_delegates_v4
    (fun x0 x1 x2 =>
      ⌜ValidMuslSignum (x0.truncate 32) ∧ x1 = 0#64 ∧ x2 ≠ 0#64 ∧ x2.toNat + 152 ≤ 2 ^ 64⌝ ∗
      sigActionsOwn acts ∗
      ptsToUninit x2 16 ∗ ptsToUninit (x2 + 0x88#64) 4)
    (fun x0 _ x2 =>
      sigActionsOwn acts ∗
      ptsTo x2 .full (leBytes64 (acts (x0.truncate 32)).handler ++
        leBytes64 (acts (x0.truncate 32)).mask) ∗
      ptsTo (x2 + 0x88#64) .full (leBytes32 ((acts (x0.truncate 32)).flags.truncate 32)))
    hven_2c
    (libc_sigaction_query_old_own_uninit_sym_ok acts
      hsym_libc hsym_memcpy hsym_ret hven_170 hven_1a0)
    (fun _ _ _ => Entails.trans (sepConj_elim_left _ _) (pure_elim fun ⟨hv, _⟩ => pure_intro hv))

/-- `sigactionAtom` satisfies `sigactionQueryOldSpec oldBs`. -/
theorem sigaction_query_old_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (oldBs : List (BitVec 8))
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.atomAddr sigactionAtom.id)
      (sigactionCodeCtx pl) (sigactionQueryOldSpec oldBs) := by
  exact abiCallOk_pull_exists_post <| sigaction_delegates_v4
    (fun x0 x1 x2 =>
      ⌜ValidMuslSignum (x0.truncate 32) ∧ x1 = 0#64 ∧ x2 ≠ 0#64 ∧
        x2.toNat + 152 ≤ 2 ^ 64 ∧ oldBs.length = 152⌝ ∗
      ptsTo x2 .full oldBs)
    (fun _ _ x2 => ∃ₛ oldSa : SigAction, ptsTo x2 .full (muslWriteOldSigaction oldBs oldSa))
    hven_2c
    (abiCallOk_push_exists_post
      (libc_sigaction_query_old_sym_ok oldBs hsym_libc hsym_memcpy hsym_ret hven_170 hven_1a0))
    (fun _ _ _ => Entails.trans (sepConj_elim_left _ _) (pure_elim fun ⟨hv, _⟩ => pure_intro hv))

/-- `sigactionAtom` satisfies `sigactionSetNullSpec`. -/
theorem sigaction_set_null_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs : List (BitVec 8))
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none) :
    AbiCallOk onExit (pl.atomAddr sigactionAtom.id)
      (sigactionCodeCtx pl) (sigactionSetNullSpec pl dqThr dqAct thrByte acts actBs) := by
  exact sigaction_delegates_v4
    (fun x0 x1 x2 =>
      ⌜x1 ≠ 0#64 ∧ x1.toNat + 152 ≤ 2 ^ 64 ∧ x2 = 0#64 ∧
        ValidMuslSigactionSet (x0.truncate 32) actBs⌝ ∗
      sigActionsOwn acts ∗
      sigMaskOwn 0#64 ∗
      MuslSigactionGlobals pl ∗
      ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsTo x1 dqAct actBs)
    (fun x0 x1 _ =>
      (∃ₛ newSa : SigAction, sigActionsOwn (updateSigActions acts (x0.truncate 32) newSa)) ∗
      sigMaskOwn 0#64 ∗
      MuslSigactionGlobals pl ∗
      ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsTo x1 dqAct actBs)
    hven_2c
    (libc_sigaction_set_null_sym_ok dqThr dqAct thrByte acts actBs
      hsym_libc hsym_memcpy hsym_eintr hsym_ret hven_138 hven_170)
    (fun _ _ _ => Entails.trans (sepConj_elim_left _ _) (pure_elim fun ⟨_, _, _, hv⟩ => pure_intro hv.2.1))

/-- `sigactionAtom` satisfies `sigactionSetOldUninitSpec`. -/
theorem sigaction_set_old_uninit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs : List (BitVec 8))
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.atomAddr sigactionAtom.id)
      (sigactionCodeCtx pl) (sigactionSetOldUninitSpec pl dqThr dqAct thrByte acts actBs) := by
  exact abiCallOk_pull_exists_post <| sigaction_delegates_v4
    (fun x0 x1 x2 =>
      ⌜x1 ≠ 0#64 ∧ x1.toNat + 152 ≤ 2 ^ 64 ∧ x2 ≠ 0#64 ∧ x2.toNat + 152 ≤ 2 ^ 64 ∧
        ValidMuslSigactionSet (x0.truncate 32) actBs⌝ ∗
      sigActionsOwn acts ∗
      sigMaskOwn 0#64 ∗
      MuslSigactionGlobals pl ∗
      ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsTo x1 dqAct actBs ∗
      ptsToUninit x2 16 ∗
      ptsToUninit (x2 + 0x88#64) 4)
    (fun x0 x1 x2 =>
      ∃ₛ newSa : SigAction,
        sigActionsOwn (updateSigActions acts (x0.truncate 32) newSa) ∗
        sigMaskOwn 0#64 ∗
        MuslSigactionGlobals pl ∗
        ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
        ptsTo x1 dqAct actBs ∗
        ptsTo x2 .full (leBytes64 (acts (x0.truncate 32)).handler ++
          leBytes64 (acts (x0.truncate 32)).mask) ∗
        ptsTo (x2 + 0x88#64) .full (leBytes32 ((acts (x0.truncate 32)).flags.truncate 32)))
    hven_2c
    (abiCallOk_push_exists_post
      (libc_sigaction_set_old_uninit_sym_ok dqThr dqAct thrByte acts actBs
        hsym_libc hsym_memcpy hsym_eintr hsym_ret hven_138 hven_170 hven_1a0))
    (fun _ _ _ => Entails.trans (sepConj_elim_left _ _) (pure_elim fun ⟨_, _, _, _, hv⟩ => pure_intro hv.2.1))

/-- `sigactionAtom` satisfies `sigactionSetOldSpec`. -/
theorem sigaction_set_old_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs oldBs : List (BitVec 8))
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.atomAddr sigactionAtom.id)
      (sigactionCodeCtx pl) (sigactionSetOldSpec pl dqThr dqAct thrByte acts actBs oldBs) := by
  exact abiCallOk_pull_exists_post <| sigaction_delegates_v4
    (fun x0 x1 x2 =>
      ⌜x1 ≠ 0#64 ∧ x1.toNat + 152 ≤ 2 ^ 64 ∧ x2 ≠ 0#64 ∧ x2.toNat + 152 ≤ 2 ^ 64 ∧
        oldBs.length = 152 ∧
        ValidMuslSigactionSet (x0.truncate 32) actBs⌝ ∗
      sigActionsOwn acts ∗
      sigMaskOwn 0#64 ∗
      MuslSigactionGlobals pl ∗
      ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsTo x1 dqAct actBs ∗
      ptsTo x2 .full oldBs)
    (fun x0 x1 x2 =>
      ∃ₛ newSa : SigAction,
        sigActionsOwn (updateSigActions acts (x0.truncate 32) newSa) ∗
        sigMaskOwn 0#64 ∗
        MuslSigactionGlobals pl ∗
        ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
        ptsTo x1 dqAct actBs ∗
        ptsTo x2 .full (muslWriteOldSigaction oldBs (acts (x0.truncate 32))))
    hven_2c
    (abiCallOk_push_exists_post
      (libc_sigaction_set_old_sym_ok dqThr dqAct thrByte acts actBs oldBs
        hsym_libc hsym_memcpy hsym_eintr hsym_ret hven_138 hven_170 hven_1a0))
    (fun _ _ _ => Entails.trans (sepConj_elim_left _ _) (pure_elim fun ⟨_, _, _, _, _, hv⟩ => pure_intro hv.2.1))

@[fn_spec "sigaction"]
theorem sigaction_query_null_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none) :
    AbiCallOk onExit (pl.symAddr "sigaction")
      (sigactionCodeCtx pl) sigactionQueryNullSpec := by
  rw [hsym]
  exact sigaction_query_null_atom_ok onExit pl hsym_libc hsym_ret hven_2c hven_170

@[fn_spec "__sigaction"]
theorem dunder_sigaction_query_null_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none) :
    AbiCallOk onExit (pl.symAddr "__sigaction")
      (sigactionCodeCtx pl) sigactionQueryNullSpec := by
  rw [hsym]
  exact sigaction_query_null_atom_ok onExit pl hsym_libc hsym_ret hven_2c hven_170

@[fn_spec "sigaction"]
theorem sigaction_query_old_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "sigaction")
      (sigactionCodeCtx pl) sigactionQueryOldUninitSpec := by
  rw [hsym]
  exact sigaction_query_old_uninit_atom_ok onExit pl
    hsym_libc hsym_memcpy hsym_ret hven_2c hven_170 hven_1a0

@[fn_spec "__sigaction"]
theorem dunder_sigaction_query_old_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "__sigaction")
      (sigactionCodeCtx pl) sigactionQueryOldUninitSpec := by
  rw [hsym]
  exact sigaction_query_old_uninit_atom_ok onExit pl
    hsym_libc hsym_memcpy hsym_ret hven_2c hven_170 hven_1a0

@[fn_spec "sigaction"]
theorem sigaction_query_old_own_uninit_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (acts : BitVec 32 → SigAction)
    (hsym : pl.symAddr "sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "sigaction")
      (sigactionCodeCtx pl) (sigactionQueryOldOwnUninitSpec acts) := by
  rw [hsym]
  exact sigaction_query_old_own_uninit_atom_ok onExit pl acts
    hsym_libc hsym_memcpy hsym_ret hven_2c hven_170 hven_1a0

@[fn_spec "__sigaction"]
theorem dunder_sigaction_query_old_own_uninit_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (acts : BitVec 32 → SigAction)
    (hsym : pl.symAddr "__sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "__sigaction")
      (sigactionCodeCtx pl) (sigactionQueryOldOwnUninitSpec acts) := by
  rw [hsym]
  exact sigaction_query_old_own_uninit_atom_ok onExit pl acts
    hsym_libc hsym_memcpy hsym_ret hven_2c hven_170 hven_1a0

@[fn_spec "sigaction"]
theorem sigaction_query_old_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (oldBs : List (BitVec 8))
    (hsym : pl.symAddr "sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "sigaction")
      (sigactionCodeCtx pl) (sigactionQueryOldSpec oldBs) := by
  rw [hsym]
  exact sigaction_query_old_atom_ok onExit pl oldBs
    hsym_libc hsym_memcpy hsym_ret hven_2c hven_170 hven_1a0

@[fn_spec "__sigaction"]
theorem dunder_sigaction_query_old_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (oldBs : List (BitVec 8))
    (hsym : pl.symAddr "__sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "__sigaction")
      (sigactionCodeCtx pl) (sigactionQueryOldSpec oldBs) := by
  rw [hsym]
  exact sigaction_query_old_atom_ok onExit pl oldBs
    hsym_libc hsym_memcpy hsym_ret hven_2c hven_170 hven_1a0

@[fn_spec "sigaction"]
theorem sigaction_set_null_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs : List (BitVec 8))
    (hsym : pl.symAddr "sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none) :
    AbiCallOk onExit (pl.symAddr "sigaction")
      (sigactionCodeCtx pl) (sigactionSetNullSpec pl dqThr dqAct thrByte acts actBs) := by
  rw [hsym]
  exact sigaction_set_null_atom_ok onExit pl dqThr dqAct thrByte acts actBs
    hsym_libc hsym_memcpy hsym_eintr hsym_ret hven_2c hven_138 hven_170

@[fn_spec "__sigaction"]
theorem dunder_sigaction_set_null_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs : List (BitVec 8))
    (hsym : pl.symAddr "__sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none) :
    AbiCallOk onExit (pl.symAddr "__sigaction")
      (sigactionCodeCtx pl) (sigactionSetNullSpec pl dqThr dqAct thrByte acts actBs) := by
  rw [hsym]
  exact sigaction_set_null_atom_ok onExit pl dqThr dqAct thrByte acts actBs
    hsym_libc hsym_memcpy hsym_eintr hsym_ret hven_2c hven_138 hven_170

@[fn_spec "sigaction"]
theorem sigaction_set_old_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs : List (BitVec 8))
    (hsym : pl.symAddr "sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "sigaction")
      (sigactionCodeCtx pl) (sigactionSetOldUninitSpec pl dqThr dqAct thrByte acts actBs) := by
  rw [hsym]
  exact sigaction_set_old_uninit_atom_ok onExit pl dqThr dqAct thrByte acts actBs
    hsym_libc hsym_memcpy hsym_eintr hsym_ret hven_2c hven_138 hven_170 hven_1a0

@[fn_spec "__sigaction"]
theorem dunder_sigaction_set_old_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs : List (BitVec 8))
    (hsym : pl.symAddr "__sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "__sigaction")
      (sigactionCodeCtx pl) (sigactionSetOldUninitSpec pl dqThr dqAct thrByte acts actBs) := by
  rw [hsym]
  exact sigaction_set_old_uninit_atom_ok onExit pl dqThr dqAct thrByte acts actBs
    hsym_libc hsym_memcpy hsym_eintr hsym_ret hven_2c hven_138 hven_170 hven_1a0

@[fn_spec "sigaction"]
theorem sigaction_set_old_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs oldBs : List (BitVec 8))
    (hsym : pl.symAddr "sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "sigaction")
      (sigactionCodeCtx pl) (sigactionSetOldSpec pl dqThr dqAct thrByte acts actBs oldBs) := by
  rw [hsym]
  exact sigaction_set_old_atom_ok onExit pl dqThr dqAct thrByte acts actBs oldBs
    hsym_libc hsym_memcpy hsym_eintr hsym_ret hven_2c hven_138 hven_170 hven_1a0

@[fn_spec "__sigaction"]
theorem dunder_sigaction_set_old_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs oldBs : List (BitVec 8))
    (hsym : pl.symAddr "__sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "__sigaction")
      (sigactionCodeCtx pl) (sigactionSetOldSpec pl dqThr dqAct thrByte acts actBs oldBs) := by
  rw [hsym]
  exact sigaction_set_old_atom_ok onExit pl dqThr dqAct thrByte acts actBs oldBs
    hsym_libc hsym_memcpy hsym_eintr hsym_ret hven_2c hven_138 hven_170 hven_1a0

end -- public section

end VerifiedLibraries.MuslRust
