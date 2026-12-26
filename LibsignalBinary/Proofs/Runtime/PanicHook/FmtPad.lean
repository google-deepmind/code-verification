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
import GeneratedLean.VDec.PhV5FormatterPadDecomp
import GeneratedLean.VDec.PhV5StrDisplayDecomp
import GeneratedLean.VDec.PhV5RefStrDisplayDecomp

/-!
# PanicHook String-Formatting Atoms (`LibsignalBinary.Proofs.Runtime.PanicHook.FmtPad`)

Clean-room ProofLib V5 (`MidProg` + `Arm64AbiLowerSoundTermNoTpidrWith`) verification of the linked
three-function string-formatting cluster:

1. `core::fmt::Formatter::pad` (unpadded fast path)
2. `<str as core::fmt::Display>::fmt`
3. `<&str as core::fmt::Display>::fmt`
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Runtime.PanicHook.FmtPad

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails Dfrac AbiCallOk CodeAtomLoaded ptsTo emp
  sepConj_emp emp_sepConj sepConj_mono_left sepConj_mono_right
  sepExists_intro sepForall_intro sepImp_intro
  pure_sepConj_elim_left pure_sepConj_intro_left)
open AtomSep.ABI.V2 (CallSig AtomVeneersLoaded)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.RustStd (FmtWriteVtable fmtWriteStrSpec formatterBytes
  formatterPadUnpaddedSpec strDisplaySpec fmtArgSpec defaultFmtFlags)
open ProofLib.V4 (Val SymId CallConvId CallConv CallConvTable BlockId VarId V4CallSpec
  wpTerm envGet envGetList)
open ProofLib.Arm64.V4 (Arm64Loc Arm64EnvCtx Arm64CallCfg arm64V4Arch aapcs64CallConv
  FrameChunksAbLayout)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList callConvToCallSig?_aapcs64C)
open ProofLib.Core.V5 (MidFn MidProg wpProgCall progArch remapV4Fn wpProgCall_enter_noAllocas)
open ProofLib.Arm64.V5 (Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_gpr fnSpecAt_of_abiCallOk_gpr
  arm64NoTpidrWith_mono_stackNeed arm64NoTpidrWith_remapSyms aapcs64GprVals)
open GeneratedLean.VDec.PhV5FormatterPadDecomp (phFormatterPad_l2 phFormatterPad_hints
  phFormatterPad_ccTable phFormatterPad_ccEntries phFormatterPad_lowerSoundWith)
open GeneratedLean.VDec.PhV5StrDisplayDecomp (phStrDisplay_l2 phStrDisplay_hints
  phStrDisplay_ccTable phStrDisplay_ccEntries phStrDisplay_lowerSoundWith)
open GeneratedLean.VDec.PhV5RefStrDisplayDecomp (phRefStrDisplay_l2 phRefStrDisplay_hints
  phRefStrDisplay_ccTable phRefStrDisplay_ccEntries phRefStrDisplay_lowerSoundWith)

abbrev padAtom :=
  LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom
abbrev strDispAtom :=
  LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom
abbrev refStrDispAtom :=
  LibsignalBinary.Generated.PanicHook.rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsiKaSbYLw9fL_3stdAtom

private abbrev padSym : SymId := 0
private abbrev strDispSym : SymId := 1
private abbrev refStrDispSym : SymId := 2
private abbrev deadCountCharsSym : SymId := 3

private abbrev fmtWriteRes {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (dataPtr : BitVec 64) (bs : List (BitVec 8))
    (s : σ) (r0 : BitVec 64) : SepProp :=
  ∃ₛ failed : Bool, ∃ₛ s' : σ,
    ⌜vt.onWrite s bs s' failed ∧ r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
    vt.recv dataPtr s' failed

private theorem wpTerm_prog_tailCallInd_erased {P : MidProg} {ext : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {onExit : ProcessOutcome → Prop} {blkId : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {tgtVar : VarId} {cc : CallConvId} {argVars : List VarId} {env : List Val}
    {tgt : BitVec 64} {spec : V4CallSpec SepProp} {Pre F : SepProp}
    (hTgt : (envGet env tgtVar).as64 = tgt)
    (hCall : ext.callsInd tgt cc spec)
    (hPre : Pre ⊢ spec.pre (envGetList env argVars) ∗ F)
    (hPost : ∀ rets : List Val, (spec.post (envGetList env argVars) rets ∗ F) ⊢ tailPost rets) :
    Pre ⊢ wpTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
      ext blkId jump post tailPost (.tailCallInd tgtVar cc argVars) env :=
  ProofLib.Core.V5.wpTerm_tailCallInd_mid
    (A := progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
    (hTgt ▸ hCall) hPre hPost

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

private theorem formatterBytes_split (fmtPtr dataPtr vtablePtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) :
    ptsTo fmtPtr fdq (formatterBytes dataPtr vtablePtr flags width prec) =
      (ptsTo fmtPtr fdq (leBytes64 dataPtr) ∗
        ptsTo (fmtPtr + 8#64) fdq (leBytes64 vtablePtr) ∗
        ptsTo (fmtPtr + 16#64) fdq (leBytes32 flags) ∗
        ptsTo (fmtPtr + 20#64) fdq (leBytes16 width ++ leBytes16 prec)) := by
  dsimp only [formatterBytes]
  have h1 : (leBytes64 dataPtr).length = 8 := rfl
  have h2 : (leBytes64 vtablePtr).length = 8 := rfl
  have h3 : (leBytes32 flags).length = 4 := rfl
  have h4 : (leBytes16 width ++ leBytes16 prec).length = 4 := rfl
  rw [AtomSep.ptsTo_append (by simp [h1, h2, h3, h4]), h1,
      AtomSep.ptsTo_append (by simp [h2, h3, h4]), h2,
      AtomSep.ptsTo_append (by simp [h3, h4]), h3]
  have ha1 : (fmtPtr + 8#64) + 8#64 = fmtPtr + 16#64 := by bv_omega
  have ha2 : (fmtPtr + 16#64) + 4#64 = fmtPtr + 20#64 := by bv_omega
  rw [ha1, ha2]

private def fmtStrCcEntries : List (CallConvId × CallConv Arm64Loc) := [
  (0, aapcs64CallConv 3 1 0 0 false),
  (1, aapcs64CallConv 2 1 0 0 false),
  (2, aapcs64CallConv 4 1 0 0 false),
]

private def fmtStrCcTable : CallConvTable Arm64Loc :=
  { lookup := fun id => (fmtStrCcEntries.find? fun p => p.1 == id).map Prod.snd }

private def padMidFn : MidFn :=
  { fn := remapV4Fn (fun _ => deadCountCharsSym) id phFormatterPad_l2,
    cc := 0, abPred := FrameChunksAbLayout phFormatterPad_hints.frameSize phFormatterPad_hints.chunks }

private def strDispMidFn : MidFn :=
  { fn := remapV4Fn (fun _ => padSym) (fun _ => 0) phStrDisplay_l2,
    cc := 0, abPred := FrameChunksAbLayout phStrDisplay_hints.frameSize phStrDisplay_hints.chunks }

private def refStrDispMidFn : MidFn :=
  { fn := remapV4Fn (fun _ => strDispSym) (fun c => if c == 0 then 1 else 0) phRefStrDisplay_l2,
    cc := 1, abPred := FrameChunksAbLayout phRefStrDisplay_hints.frameSize phRefStrDisplay_hints.chunks }

private def writeStrIndV4Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (dataPtr strPtr : BitVec 64) (sdq : Dfrac)
    (bs : List (BitVec 8)) (s : σ) : V4CallSpec SepProp :=
  mkV4GprSpec 2 4 1
    (fun xs => match xs with
      | [a0, a1, a2, _] =>
        ⌜a0 = dataPtr ∧ a1 = strPtr ∧ a2 = BitVec.ofNat 64 bs.length ∧
          strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsTo strPtr sdq bs ∗ vt.recv dataPtr s false
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ptsTo strPtr sdq bs ∗ fmtWriteRes vt dataPtr bs s r0
      | _ => ⌜False⌝)

private def fmtStrEnv {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (pl : LinkPlacement) (vt : FmtWriteVtable onExit ctx σ)
    (dataPtr strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (s : σ) : Arm64EnvCtx where
  symAddr
    | 0 => pl.atomAddr padAtom.id
    | 1 => pl.atomAddr strDispAtom.id
    | 2 => pl.atomAddr refStrDispAtom.id
    | 3 => pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core3str5count14do_count_chars"
    | _ => 0#64
  calls := fun _ _ _ => False
  callsInd := fun tgt cc sp =>
    tgt = vt.writeStrFn ∧ cc = 2 ∧ sp = writeStrIndV4Spec vt dataPtr strPtr sdq bs s
  callConvs := fmtStrCcTable

private def fmtStrStackOf {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) : SymId → Nat
  | 3 => 0
  | _ => Nat.max 80 vt.stackNeed

private theorem fmtStr_linkedPad {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (dataPtr strPtr : BitVec 64) (sdq : Dfrac)
    (bs : List (BitVec 8)) (s : σ)
    (hcode : ctx ⊢ CodeAtomLoaded padAtom pl) (hven : ctx ⊢ AtomVeneersLoaded padAtom pl) :
    Arm64ProgLinked onExit ctx (MidProg.add MidProg.empty padSym padMidFn)
      (fmtStrEnv pl vt dataPtr strPtr sdq bs s) (fmtStrStackOf vt) .sysv := by
  refine arm64ProgLinked_add (arm64ProgLinked_empty (fun _ _ _ _ _ h => False.elim h)) rfl
    fun envCtx hSym hInd hConv hEnv => ?_
  have hLower := phFormatterPad_lowerSoundWith onExit pl ctx
    (ProofLib.Arm64.V5.pullbackEnvCtx envCtx (fun _ => deadCountCharsSym) id phFormatterPad_ccTable)
    (vt.stackNeed - 80) (fun _ => 0) hcode hven (fun _ _ => Nat.zero_le _)
    (fun desc calleeCc sig spec hmem hLk hSig hCall => by
      simp only [phFormatterPad_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem
      have hcc : calleeCc = aapcs64CallConv 2 1 0 0 false := by
        dsimp [phFormatterPad_ccTable, phFormatterPad_ccEntries] at hLk; cases hLk; rfl
      subst hcc
      refine ⟨rfl, ?_⟩
      simpa [fmtStrEnv, deadCountCharsSym, AtomSep.ObjLink.LinkPlacement.resolveTarget, BitVec.add_zero] using
        hEnv deadCountCharsSym 1 (aapcs64CallConv 2 1 0 0 false) sig spec rfl hSig hCall)
    (fun desc calleeCc targetPc spec hmem hLk hCallInd => by
      dsimp only [ProofLib.Arm64.V5.pullbackEnvCtx] at hCallInd
      rw [hInd] at hCallInd; rcases hCallInd with ⟨rfl, hccEq, rfl⟩
      simp only [phFormatterPad_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · have hcc : calleeCc = aapcs64CallConv 4 1 0 0 false := by
          dsimp [phFormatterPad_ccTable, phFormatterPad_ccEntries] at hLk; cases hLk; rfl
        subst hcc
        refine ⟨vt.stackNeed, CallSig.c 4 1 vt.stackNeed .sysv,
          by dsimp [phFormatterPad_hints]; omega,
          callConvToCallSig?_aapcs64C 4 1 vt.stackNeed .sysv, ?_⟩
        exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
          (fun rb => by dsimp [aapcs64GprVals, fmtWriteStrSpec]; exact Entails.refl _)
          (fun rb rb' => by dsimp [aapcs64GprVals, fmtWriteStrSpec]; exact Entails.refl _)
          (vt.hwrite_str dataPtr strPtr sdq bs s)
      all_goals cases hccEq)
  exact arm64NoTpidrWith_remapSyms (fun _ => deadCountCharsSym) id
    (arm64NoTpidrWith_mono_stackNeed
      (by change 80 + (vt.stackNeed - 80) ≤ Nat.max 80 vt.stackNeed
          by_cases h : 80 ≤ vt.stackNeed <;> simp [Nat.max_def, h] <;> omega)
      hLower)

private theorem fmtStr_linkedStr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (dataPtr strPtr : BitVec 64) (sdq : Dfrac)
    (bs : List (BitVec 8)) (s : σ)
    (hcode_pad : ctx ⊢ CodeAtomLoaded padAtom pl) (hven_pad : ctx ⊢ AtomVeneersLoaded padAtom pl)
    (hcode_str : ctx ⊢ CodeAtomLoaded strDispAtom pl) (hven_str : ctx ⊢ AtomVeneersLoaded strDispAtom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad" = pl.atomAddr padAtom.id) :
    Arm64ProgLinked onExit ctx
      (MidProg.add (MidProg.add MidProg.empty padSym padMidFn) strDispSym strDispMidFn)
      (fmtStrEnv pl vt dataPtr strPtr sdq bs s) (fmtStrStackOf vt) .sysv := by
  refine arm64ProgLinked_add (fmtStr_linkedPad vt dataPtr strPtr sdq bs s hcode_pad hven_pad) rfl
    fun envCtx hSym hInd hConv hEnv => ?_
  have hLower := phStrDisplay_lowerSoundWith onExit pl ctx
    (ProofLib.Arm64.V5.pullbackEnvCtx envCtx (fun _ => padSym) (fun _ => 0) phStrDisplay_ccTable)
    (Nat.max 80 vt.stackNeed) (fun _ => Nat.max 80 vt.stackNeed) hcode_str hven_str
    (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hmem hLk hSig hCall => by
      simp only [phStrDisplay_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem
      have hcc : calleeCc = aapcs64CallConv 3 1 0 0 false := by
        dsimp [phStrDisplay_ccTable, phStrDisplay_ccEntries] at hLk; cases hLk; rfl
      subst hcc
      refine ⟨rfl, ?_⟩
      simpa [fmtStrEnv, padSym, AtomSep.ObjLink.LinkPlacement.resolveTarget, BitVec.add_zero, hsym_pad] using
        hEnv padSym 0 (aapcs64CallConv 3 1 0 0 false) sig spec rfl hSig hCall)
  exact arm64NoTpidrWith_remapSyms (fun _ => padSym) (fun _ => 0)
    (arm64NoTpidrWith_mono_stackNeed
      (by change 0 + Nat.max 80 vt.stackNeed ≤ Nat.max 80 vt.stackNeed; omega) hLower)

private theorem fmtStr_linkedRefStr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (dataPtr strPtr : BitVec 64) (sdq : Dfrac)
    (bs : List (BitVec 8)) (s : σ)
    (hcode_pad : ctx ⊢ CodeAtomLoaded padAtom pl) (hven_pad : ctx ⊢ AtomVeneersLoaded padAtom pl)
    (hcode_str : ctx ⊢ CodeAtomLoaded strDispAtom pl) (hven_str : ctx ⊢ AtomVeneersLoaded strDispAtom pl)
    (hcode_ref : ctx ⊢ CodeAtomLoaded refStrDispAtom pl) (hven_ref : ctx ⊢ AtomVeneersLoaded refStrDispAtom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad" = pl.atomAddr padAtom.id)
    (hsym_str : pl.symAddr "_RNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmt" = pl.atomAddr strDispAtom.id) :
    Arm64ProgLinked onExit ctx
      (MidProg.add (MidProg.add (MidProg.add MidProg.empty padSym padMidFn) strDispSym strDispMidFn)
        refStrDispSym refStrDispMidFn)
      (fmtStrEnv pl vt dataPtr strPtr sdq bs s) (fmtStrStackOf vt) .sysv := by
  refine arm64ProgLinked_add
    (fmtStr_linkedStr vt dataPtr strPtr sdq bs s hcode_pad hven_pad hcode_str hven_str hsym_pad) rfl
    fun envCtx hSym hInd hConv hEnv => ?_
  have hLower := phRefStrDisplay_lowerSoundWith onExit pl ctx
    (ProofLib.Arm64.V5.pullbackEnvCtx envCtx (fun _ => strDispSym) (fun c => if c == 0 then 1 else 0)
      phRefStrDisplay_ccTable)
    (Nat.max 80 vt.stackNeed) (fun _ => Nat.max 80 vt.stackNeed) hcode_ref hven_ref
    (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hmem hLk hSig hCall => by
      simp only [phRefStrDisplay_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem
      have hcc : calleeCc = aapcs64CallConv 3 1 0 0 false := by
        dsimp [phRefStrDisplay_ccTable, phRefStrDisplay_ccEntries] at hLk; cases hLk; rfl
      subst hcc
      refine ⟨rfl, ?_⟩
      simpa [fmtStrEnv, strDispSym, AtomSep.ObjLink.LinkPlacement.resolveTarget, BitVec.add_zero, hsym_str] using
        hEnv strDispSym 0 (aapcs64CallConv 3 1 0 0 false) sig spec rfl hSig hCall)
  exact arm64NoTpidrWith_remapSyms (fun _ => strDispSym) (fun c => if c == 0 then 1 else 0)
    (arm64NoTpidrWith_mono_stackNeed
      (by change 0 + Nat.max 80 vt.stackNeed ≤ Nat.max 80 vt.stackNeed; omega) hLower)

private theorem formatterPad_wp {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (s : σ)
    (P : MidProg) (hPad : P.fns padSym = some padMidFn)
    (hstr_bnd : strPtr.toNat + bs.length ≤ 2 ^ 64) (hflags : flags &&& 0x18000000#32 = 0#32) :
    (ctx ∗ ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
      ptsTo strPtr sdq bs ∗ vt.recv dataPtr s false) ⊢
      wpProgCall arm64V4Arch .erased P (fmtStrEnv pl vt dataPtr strPtr sdq bs s)
        { tlsBase := 0#64 } (fun o _ => onExit o) padSym 0
        [.int .w64 fmtPtr, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)]
        (fun rets => matchGprList 1 rets fun rs => match rs with
          | [r0] => ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
              ptsTo strPtr sdq bs ∗ fmtWriteRes vt dataPtr bs s r0
          | _ => ⌜False⌝) := by
  refine Entails.trans (sepConj_mono_left _ vt.hvtable_slot) ?_
  rw [formatterBytes_split]
  refine wpProgCall_enter_noAllocas (A := arm64V4Arch) hPad rfl rfl fun ab _ => ?_
  dsimp only [padMidFn, GeneratedLean.VDec.PhV5FormatterPadDecomp.phFormatterPad_l2]
  prog_enter
  prog_steps_block
  prog_branch_true by rw [beq_iff_eq]; exact hflags
  prog_steps_block
  refine wpTerm_prog_tailCallInd_erased (tgt := vt.writeStrFn)
    (spec := writeStrIndV4Spec vt dataPtr strPtr sdq bs s)
    (F := ptsTo (vt.vtablePtr + 24#64) .discarded (leBytes64 vt.writeStrFn) ∗
      (ptsTo fmtPtr fdq (leBytes64 dataPtr) ∗ ptsTo (fmtPtr + 8#64) fdq (leBytes64 vt.vtablePtr) ∗
        ptsTo (fmtPtr + 16#64) fdq (leBytes32 flags) ∗
        ptsTo (fmtPtr + 20#64) fdq (leBytes16 width ++ leBytes16 prec)))
    rfl ⟨rfl, rfl, rfl⟩ ?_ ?_
  · dsimp only [writeStrIndV4Spec, mkV4GprSpec, matchGprList, envGetList, envGet]
    exact Entails.trans (by sep_perm)
      (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, hstr_bnd⟩ (Entails.refl _)))
  · intro rets
    dsimp only [writeStrIndV4Spec, mkV4GprSpec, envGetList, envGet]
    exact matchGprList1_frame fun _ => by sep_cancel

private theorem strDisplay_wp {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (s : σ)
    (P : MidProg) (hPad : P.fns padSym = some padMidFn) (hStr : P.fns strDispSym = some strDispMidFn)
    (hstr_bnd : strPtr.toNat + bs.length ≤ 2 ^ 64) (hflags : flags &&& 0x18000000#32 = 0#32) :
    (ctx ∗ ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
      ptsTo strPtr sdq bs ∗ vt.recv dataPtr s false) ⊢
      wpProgCall arm64V4Arch .erased P (fmtStrEnv pl vt dataPtr strPtr sdq bs s)
        { tlsBase := 0#64 } (fun o _ => onExit o) strDispSym 0
        [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 fmtPtr]
        (fun rets => matchGprList 1 rets fun rs => match rs with
          | [r0] => ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
              ptsTo strPtr sdq bs ∗ fmtWriteRes vt dataPtr bs s r0
          | _ => ⌜False⌝) := by
  refine wpProgCall_enter_noAllocas (A := arm64V4Arch) hStr rfl rfl fun ab _ => ?_
  dsimp only [strDispMidFn, GeneratedLean.VDec.PhV5StrDisplayDecomp.phStrDisplay_l2]
  prog_enter
  prog_steps_block
  prog_call! (formatterPad_wp pl vt fmtPtr dataPtr fdq flags width prec strPtr sdq bs s P hPad
    hstr_bnd hflags)
  intro rets; rw [sepConj_emp]; exact Entails.refl _

private theorem refStrDisplay_wp {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (refPtr strPtr fmtPtr dataPtr : BitVec 64) (rdq sdq : Dfrac) (bs : List (BitVec 8)) (s : σ)
    (P : MidProg) (hPad : P.fns padSym = some padMidFn)
    (hStr : P.fns strDispSym = some strDispMidFn) (hRef : P.fns refStrDispSym = some refStrDispMidFn)
    (hstr_bnd : strPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ctx ∗ ptsTo refPtr rdq (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
      ptsTo strPtr sdq bs ∗
      ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
      vt.recv dataPtr s false) ⊢
      wpProgCall arm64V4Arch .erased P (fmtStrEnv pl vt dataPtr strPtr sdq bs s)
        { tlsBase := 0#64 } (fun o _ => onExit o) refStrDispSym 1
        [.int .w64 refPtr, .int .w64 fmtPtr]
        (fun rets => matchGprList 1 rets fun rs => match rs with
          | [r0] =>
            (ptsTo refPtr rdq (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
              ptsTo strPtr sdq bs) ∗
            ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
            fmtWriteRes vt dataPtr bs s r0
          | _ => ⌜False⌝) := by
  have hRefSplit : ptsTo refPtr rdq (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) =
      (ptsTo refPtr rdq (leBytes64 strPtr) ∗
        ptsTo (refPtr + 8#64) rdq (leBytes64 (BitVec.ofNat 64 bs.length))) := by
    have hl : ∀ x : BitVec 64, (leBytes64 x).length = 8 := fun _ => rfl
    rw [AtomSep.ptsTo_append (by simp [hl]), hl]
  rw [hRefSplit]
  refine wpProgCall_enter_noAllocas (A := arm64V4Arch) hRef rfl rfl fun ab _ => ?_
  dsimp only [refStrDispMidFn, GeneratedLean.VDec.PhV5RefStrDisplayDecomp.phRefStrDisplay_l2]
  prog_enter
  prog_steps_block
  prog_call! (strDisplay_wp pl vt fmtPtr dataPtr .full defaultFmtFlags 0#16 0#16 strPtr sdq bs s P
    hPad hStr hstr_bnd (by decide))
  intro rets
  exact matchGprList1_frame fun _ => by sep_perm

/-- Atom-level V5 verification of `core::fmt::Formatter::pad` on the unpadded fast path. -/
theorem formatter_pad_unpadded_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (s : σ)
    (hcode : ctx ⊢ CodeAtomLoaded padAtom pl) (hven : ctx ⊢ AtomVeneersLoaded padAtom pl) :
    AbiCallOk onExit (pl.atomAddr padAtom.id) ctx
      (formatterPadUnpaddedSpec vt fmtPtr dataPtr fdq flags width prec strPtr sdq bs s) := by
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := padSym) (ccId := 0) (nArgs := 3) (nRets := 1)
    (fmtStr_linkedPad vt dataPtr strPtr sdq bs s hcode hven) rfl (Nat.le_refl _)
    (preFn := fun xs => match xs with
      | [a0, a1, a2] =>
        ⌜a0 = fmtPtr ∧ a1 = strPtr ∧ a2 = BitVec.ofNat 64 bs.length ∧
          fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
          flags &&& 0x18000000#32 = 0#32⌝ ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        ptsTo strPtr sdq bs ∗ vt.recv dataPtr s false
      | _ => ⌜False⌝)
    (postFn := fun _ rs => match rs with
      | [r0] => ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
          ptsTo strPtr sdq bs ∗ fmtWriteRes vt dataPtr bs s r0
      | _ => ⌜False⌝)
    (fun rb => by dsimp [formatterPadUnpaddedSpec, aapcs64GprVals]; exact Entails.refl _)
    (fun rb rb' => by dsimp [formatterPadUnpaddedSpec, aapcs64GprVals]; exact Entails.refl _)
    (fun xs hlen => by
      rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> simp at hlen
      dsimp only
      rw [AtomSep.sepConj_comm ctx, AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨rfl, rfl, ha2, _, _, hsb, hfl⟩ => ?_
      subst ha2
      exact Entails.trans (by sep_perm)
        (formatterPad_wp pl vt a0 dataPtr fdq flags width prec a1 sdq bs s _ rfl hsb hfl))

/-- Symbol-level V5 verification of `core::fmt::Formatter::pad` on the unpadded fast path. -/
theorem formatter_pad_unpadded_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (s : σ)
    (hsym : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad" = pl.atomAddr padAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded padAtom pl) (hven : ctx ⊢ AtomVeneersLoaded padAtom pl) :
    AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad") ctx
      (formatterPadUnpaddedSpec vt fmtPtr dataPtr fdq flags width prec strPtr sdq bs s) := by
  rw [hsym]
  exact formatter_pad_unpadded_atom_ok vt fmtPtr dataPtr fdq flags width prec strPtr sdq bs s hcode hven

/-- Atom-level V5 verification of `<str as core::fmt::Display>::fmt` on an unpadded `Formatter`. -/
theorem str_display_fmt_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8))
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16) (s : σ)
    (hcode_pad : ctx ⊢ CodeAtomLoaded padAtom pl) (hven_pad : ctx ⊢ AtomVeneersLoaded padAtom pl)
    (hcode_str : ctx ⊢ CodeAtomLoaded strDispAtom pl) (hven_str : ctx ⊢ AtomVeneersLoaded strDispAtom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad" = pl.atomAddr padAtom.id) :
    AbiCallOk onExit (pl.atomAddr strDispAtom.id) ctx
      (strDisplaySpec vt strPtr sdq bs fmtPtr dataPtr fdq flags width prec s) := by
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := strDispSym) (ccId := 0) (nArgs := 3) (nRets := 1)
    (fmtStr_linkedStr vt dataPtr strPtr sdq bs s hcode_pad hven_pad hcode_str hven_str hsym_pad)
    rfl (Nat.le_refl _)
    (preFn := fun xs => match xs with
      | [a0, a1, a2] =>
        ⌜a0 = strPtr ∧ a1 = BitVec.ofNat 64 bs.length ∧ a2 = fmtPtr ∧
          fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
          flags &&& 0x18000000#32 = 0#32⌝ ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        ptsTo strPtr sdq bs ∗ vt.recv dataPtr s false
      | _ => ⌜False⌝)
    (postFn := fun _ rs => match rs with
      | [r0] => ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
          ptsTo strPtr sdq bs ∗ fmtWriteRes vt dataPtr bs s r0
      | _ => ⌜False⌝)
    (fun rb => by dsimp [strDisplaySpec, aapcs64GprVals]; exact Entails.refl _)
    (fun rb rb' => by dsimp [strDisplaySpec, aapcs64GprVals]; exact Entails.refl _)
    (fun xs hlen => by
      rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> simp at hlen
      dsimp only
      rw [AtomSep.sepConj_comm ctx, AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨rfl, ha1, rfl, _, _, hsb, hfl⟩ => ?_
      subst ha1
      exact Entails.trans (by sep_perm)
        (strDisplay_wp pl vt a2 dataPtr fdq flags width prec a0 sdq bs s _ rfl rfl hsb hfl))

/-- Symbol-level V5 verification of `<str as core::fmt::Display>::fmt` on an unpadded `Formatter`. -/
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
  exact str_display_fmt_atom_ok vt strPtr sdq bs fmtPtr dataPtr fdq flags width prec s
    hcode_pad hven_pad hcode_str hven_str hsym_pad

/-- Atom-level V5 verification of `<&str as core::fmt::Display>::fmt` (linked in `MidProg` with
`<str as Display>::fmt` and `Formatter::pad`). -/
theorem ref_str_display_ph_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (refPtr strPtr fmtPtr dataPtr : BitVec 64) (rdq sdq : Dfrac) (bs : List (BitVec 8)) (s : σ)
    (hstr_bnd : strPtr.toNat + bs.length ≤ 2 ^ 64)
    (hcode_pad : ctx ⊢ CodeAtomLoaded padAtom pl) (hven_pad : ctx ⊢ AtomVeneersLoaded padAtom pl)
    (hcode_str : ctx ⊢ CodeAtomLoaded strDispAtom pl) (hven_str : ctx ⊢ AtomVeneersLoaded strDispAtom pl)
    (hcode_ref : ctx ⊢ CodeAtomLoaded refStrDispAtom pl) (hven_ref : ctx ⊢ AtomVeneersLoaded refStrDispAtom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad" = pl.atomAddr padAtom.id)
    (hsym_str : pl.symAddr "_RNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmt" = pl.atomAddr strDispAtom.id) :
    AbiCallOk onExit (pl.atomAddr refStrDispAtom.id) ctx
      (fmtArgSpec vt (Nat.max 80 vt.stackNeed)
        (ptsTo refPtr rdq (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
          ptsTo strPtr sdq bs)
        bs refPtr fmtPtr dataPtr s) := by
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := refStrDispSym) (ccId := 1) (nArgs := 2) (nRets := 1)
    (fmtStr_linkedRefStr vt dataPtr strPtr sdq bs s hcode_pad hven_pad hcode_str hven_str
      hcode_ref hven_ref hsym_pad hsym_str)
    rfl (Nat.le_refl _)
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
    (fun rb => by dsimp [fmtArgSpec, aapcs64GprVals]; exact Entails.refl _)
    (fun rb rb' => by dsimp [fmtArgSpec, aapcs64GprVals]; exact Entails.refl _)
    (fun xs hlen => by
      rcases xs with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> simp at hlen
      dsimp only
      rw [AtomSep.sepConj_comm ctx, AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨rfl, rfl⟩ => ?_
      exact Entails.trans (by sep_perm)
        (refStrDisplay_wp pl vt a0 strPtr a1 dataPtr rdq sdq bs s _ rfl rfl rfl hstr_bnd))

end LibsignalBinary.Proofs.Runtime.PanicHook.FmtPad
