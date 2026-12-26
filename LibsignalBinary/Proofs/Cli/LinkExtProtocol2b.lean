/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookFmt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookFmt3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol2a1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol2b1 -- proof-setup: allow-public-import
public import GeneratedLean.RuntimeAtoms -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd.Generated.Fmt.PadIntegralV4
import VerifiedLibraries.RustStd.Proofs.Fmt.PadIntegralV4
import VerifiedLibraries.RustStd.Generated.Fmt.DisplaySmallV4
import VerifiedLibraries.RustStd.Proofs.Fmt.DisplaySmallV4
import GeneratedLean.VDec.ProtoV5CoreFmt3Decomp
import GeneratedLean.VDec.ProtoV5CoreFmt5Decomp
import LibsignalBinary.Proofs.Common.RflKernel
import LibsignalBinary.Proofs.Cli.AutoCliTransfer

/-!
# Direct `pad_integral`, `<u8>`, `NonZero<u8>`, & `DeviceId` `Display::fmt` (`Cli.LinkExtProtocol2b`)

Verifies `Formatter::pad_integral`, `Runtime`'s `<u8 as Display>::fmt`, `Protocol`'s
`NonZero<u8>::fmt`, and `DeviceId::fmt` under `directWriteStrSpec` / `directFmtArgSpec`
on ProofLib V5 for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtProtocol2b

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk Entails
  ptsTo ptsToUninit ptsToU8 ptsToU64 emp sepConj_emp
  ptsTo_nil ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_left sepConj_elim_right
  pure_sepConj_elim_left pure_sepConj_intro_left pure_intro pure_elim
  sepExists_elim sepExists_intro pers_dup
  bupd_intro bupd_frame_l bupd_frame_r bupd_mono roDataAtomLoaded_extract_slice
)
open AtomSep.ObjLink (
  CodeAtom ObjDataAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_bounds
)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open VerifiedLibraries.RustStd (
  defaultFmtFlags formatterBytes writePrefixSpec write_prefix_atom_ok
  cc2_1 cc3_1 cc5_1 cc6_1 ccId_gpr rustStdCallConvTable
  padIntegral_l2 padIntegral_lower_l2 displayU8_l2 displayU8_lower_l2
  rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom
  rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom
  lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom
)
open VerifiedLibraries.RustStd.Pure (
  decDigitsLut twoDigitsAscii twoDigitsAscii_length digitAscii
  formatDecimalNat_lt_10 formatDecimalNat_10_to_99 formatDecimalNat_100_to_999
)
open LibsignalBinary.Generated.Protocol (str1_1_off62Atom)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (
  PanicHookPlacement PanicHookLoadedCtx PanicHookChunk4 PanicHookChunk5
)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.Placement2 (
  ProtocolPlacement2 ProtocolFmtAndErrRoCtx displayU8Sym
  nonZeroU8FmtAtom deviceIdFmtAtom deviceIdFmtSym protocolFmtRo_to_str_off62
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt3 (fmtWriteOneCbSpec fmt_write_one_cb_sym_ok)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2b1 (
  directWriteStrSpec directFmtArgSpec directFmtArg_to_oneCb
)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open LibsignalBinary.Proofs.Cli.AutoCliTransfer (
  PlRemap ctx_codeAtomLoaded_of_checkTwin abiCallOk_of_twin_entry
)
open ProofLib.V4 (SymId V4CallSpec Val BlockId VarId CallConvId CallConvTable AllocaId V4Fn envGet envGetList wpTerm)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64EnvCtx Arm64CallCfg Arm64AtomHints aapcs64CallConv arm64V4Arch
  FrameChunksAbLayout checkArm64Atom checkAtomNoTpidr arm64AtomBridge_abiLowerSoundTermNoTpidrWith
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open ProofLib.Core.V5 (MidProg progArch)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked
  abiCallOk_of_wpProgCall_gpr arm64NoTpidr_to_with arm64NoTpidrWith_mono_stackNeed
  arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr
  arm64ProgLinked_add arm64ProgLinked_empty fnSpecAt_of_abiCallOk_gpr
  wpProgOps_call_ext_gpr1
)
open GeneratedLean.VDec.ProtoV5CoreFmt3Decomp (
  protoCoreFmt3_ccTable protoCoreFmt3_hints protoCoreFmt3_l2 protoCoreFmt3_lowerSoundWith
)
open GeneratedLean.VDec.ProtoV5CoreFmt5Decomp (protoCoreFmt5_hints)

abbrev runtimeU8DisplayAtom : CodeAtom :=
  LibsignalBinary.Generated.Runtime.rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom

private abbrev rustStdU8DisplayAtom : CodeAtom :=
  VerifiedLibraries.RustStd.rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom

/-! ## 0. Shared ProofLib V5 Helpers -/

private theorem formatterBytes_split (fmtPtr dataPtr vtablePtr : BitVec 64)
    (flags : BitVec 32) (width prec : BitVec 16) :
    ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr flags width prec) =
      (ptsTo fmtPtr .full (leBytes64 dataPtr) ∗
        ptsTo (fmtPtr + 8#64) .full (leBytes64 vtablePtr) ∗
        ptsTo (fmtPtr + 16#64) .full (leBytes32 flags) ∗
        ptsTo (fmtPtr + 20#64) .full (leBytes16 width) ∗
        ptsTo (fmtPtr + 22#64) .full (leBytes16 prec)) := by
  dsimp only [formatterBytes]
  have h1 : (leBytes64 dataPtr).length = 8 := rfl
  have h2 : (leBytes64 vtablePtr).length = 8 := rfl
  have h3 : (leBytes32 flags).length = 4 := rfl
  have h4 : (leBytes16 width).length = 2 := rfl
  have h5 : (leBytes16 prec).length = 2 := rfl
  rw [ptsTo_append (by simp [h1, h2, h3, h4, h5]), h1,
      ptsTo_append (by simp [h2, h3, h4, h5]), h2,
      ptsTo_append (by simp [h3, h4, h5]), h3,
      ptsTo_append (by simp [h4, h5]), h4]
  have ha1 : (fmtPtr + 8#64) + 8#64 = fmtPtr + 16#64 := by bv_omega
  have ha2 : (fmtPtr + 16#64) + 4#64 = fmtPtr + 20#64 := by bv_omega
  have ha3 : (fmtPtr + 20#64) + 2#64 = fmtPtr + 22#64 := by bv_omega
  rw [ha1, ha2, ha3]

private theorem resolveTarget_sym_zero (pl : LinkPlacement) (name : String) :
    pl.resolveTarget (.sym name false) 0 = pl.symAddr name := by
  simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
    AtomSep.ObjLink.LinkPlacement.targetBase]
  exact BitVec.add_zero _

private theorem resolveTarget_atom_zero (pl : LinkPlacement) (id : AtomSep.ObjLink.AtomId) :
    pl.resolveTarget (.atom id 0) 0 = pl.atomAddr id := by
  simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
    AtomSep.ObjLink.LinkPlacement.targetBase]
  bv_omega

private theorem matchGprList1_frame {P Q : BitVec 64 → SepProp} {F : SepProp} {rets : List Val}
    (h : ∀ r0, (P r0 ∗ F) ⊢ Q r0) :
    (matchGprList 1 rets (fun rs => match rs with | [r0] => P r0 | _ => ⌜False⌝) ∗ F) ⊢
      matchGprList 1 rets (fun rs => match rs with | [r0] => Q r0 | _ => ⌜False⌝) := by
  rcases rets with _ | ⟨v, _ | ⟨_, _⟩⟩
  · dsimp only [matchGprList]; exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
  · cases v with
    | int w x =>
      cases w with
      | w64 => exact h x
      | _ => dsimp only [matchGprList]; exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
    | _ => dsimp only [matchGprList]; exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
  · cases v with
    | int w x =>
      cases w with
      | w64 => dsimp only [matchGprList]; exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
      | _ => dsimp only [matchGprList]; exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
    | _ => dsimp only [matchGprList]; exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)

private theorem wpTerm_prog_tailCallInd_erased {P : MidProg} {ext : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {onExit : ProcessOutcome → Prop} {blkId : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {tgtVar : VarId} {cc : CallConvId} {argVars : List VarId} {env : List Val}
    {tgt : BitVec 64} {spec : V4CallSpec SepProp} {Pre F : SepProp}
    (hTgt : (envGet env tgtVar).as64 = tgt) (hCall : ext.callsInd tgt cc spec)
    (hPre : Pre ⊢ spec.pre (envGetList env argVars) ∗ F)
    (hPost : ∀ rets : List Val, (spec.post (envGetList env argVars) rets ∗ F) ⊢ tailPost rets) :
    Pre ⊢ wpTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext
      blkId jump post tailPost (.tailCallInd tgtVar cc argVars) env :=
  ProofLib.V4.Tactics.wpTerm_tailCallInd_erased
    (A := progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
    hTgt hCall hPre hPost

private theorem roData_ptsTo_full {atom : ObjDataAtom} {pl : LinkPlacement}
    (hrel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by rfl) :
    RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  simpa [List.take_of_length_le (Nat.le_of_eq hlen)] using
    roDataAtomLoaded_extract_slice (atom := atom) (pl := pl) (off := 0) (len := atom.size)
      (by omega) hrel hlen

private theorem roData_ctx_extract {atom : ObjDataAtom} {pl : LinkPlacement}
    {ctx P Q : SepProp} [SepPersistent ctx]
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hk : (pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64 →
      (ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes ∗ P) ⊢ Q)
    (hrel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by rfl) :
    (ctx ∗ P) ⊢ Q := by
  have hout : ctx ⊢ (⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
      (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono (Entails.trans hro (roDataAtomLoaded_bounds atom pl))
        (Entails.trans hro (roData_ptsTo_full hrel hlen)))
  have h1 : (ctx ∗ P) ⊢ ⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
      (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
      (ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes ∗ P) := by
    refine Entails.trans (sepConj_mono_left P (Entails.of_eq (pers_dup ctx))) ?_
    refine Entails.trans (sepConj_mono_left P (sepConj_mono_right ctx hout)) ?_
    sep_perm
  exact Entails.trans h1 (pure_sepConj_elim_left fun ⟨_, h48⟩ => hk (by rw [hlen]; omega))

/-! ## 1. Direct `Formatter::pad_integral` (`defaultFmtFlags`, `0#16`, `0#16`) -/

@[expose] def directPadIntegralSpec (wsStackNeed : Nat) (preRecv postRecv : SepProp)
    (fmtPtr dataPtr vtablePtr digitsPtr : BitVec 64) (ddq : Dfrac) (digits : List (BitVec 8)) :
    AbiSpec where
  stackNeed := Nat.max 160 wsStackNeed
  pre := fun rb =>
    ⌜rb.x0 = fmtPtr ∧ rb.x1.truncate 32 = 1#32 ∧ rb.x3 = 0#64 ∧
      rb.x4 = digitsPtr ∧ rb.x5 = BitVec.ofNat 64 digits.length ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      digitsPtr.toNat + digits.length ≤ 2 ^ 64⌝ ∗
    ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
    ptsTo digitsPtr ddq digits ∗ preRecv
  post := fun _ rb' =>
    ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
    ptsTo digitsPtr ddq digits ∗ ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ postRecv

#derive_abi_frames directPadIntegralSpec

theorem direct_pad_integral_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (wsStackNeed : Nat) (preRecv postRecv : SepProp)
    (fmtPtr dataPtr vtablePtr writeStrFn digitsPtr : BitVec 64)
    (ddq : Dfrac) (digits : List (BitVec 8))
    (hplPh : PanicHookPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl)
    (_hvt_align : (vtablePtr + 24#64).toNat % 8 = 0)
    (hvt_slot : ctx ⊢ ptsTo (vtablePtr + 24#64) .discarded (leBytes64 writeStrFn))
    (hws : AbiCallOk onExit writeStrFn ctx
      (directWriteStrSpec wsStackNeed preRecv postRecv dataPtr digitsPtr ddq digits)) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
      (directPadIntegralSpec wsStackNeed preRecv postRecv fmtPtr dataPtr vtablePtr
        digitsPtr ddq digits) := by
  have hcode_pad : ctx ⊢ CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel)
  have hcode_wp : ctx ⊢ CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel)
  have hven_wp := hplPh.no_veneers rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88
  let wpV4 : V4CallSpec SepProp :=
    mkV4GprSpec (ccId_gpr 5 1) 5 1
      (fun xs => match xs with
        | [_, _, a2, a3, _] => ⌜a2.truncate 32 = 0xffffffff#32 ∧ a3 = 0#64⌝
        | _ => ⌜False⌝)
      (fun _ rs => match rs with | [r0] => ⌜r0 = 0#64⌝ | _ => ⌜False⌝)
  let wsV4 : V4CallSpec SepProp :=
    mkV4GprSpec (ccId_gpr 3 1) 3 1
      (fun xs => match xs with
        | [a0, a1, a2] =>
          ⌜a0 = dataPtr ∧ a1 = digitsPtr ∧ a2 = BitVec.ofNat 64 digits.length ∧
            digitsPtr.toNat + digits.length ≤ 2 ^ 64⌝ ∗ ptsTo digitsPtr ddq digits ∗ preRecv
        | _ => ⌜False⌝)
      (fun _ rs => match rs with
        | [r0] => ptsTo digitsPtr ddq digits ∗ ⌜r0.truncate 32 = 0#32⌝ ∗ postRecv
        | _ => ⌜False⌝)
  let symAddr : SymId → BitVec 64
    | 0 => pl.atomAddr rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom.id
    | _ => pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id
  let stackOf : SymId → Nat
    | 0 => 48
    | _ => Nat.max 160 wsStackNeed
  let ext : Arm64EnvCtx :=
    { symAddr := symAddr
      calls := fun s cc sp => s = 0 ∧ cc = ccId_gpr 5 1 ∧ sp = wpV4
      callsInd := fun tgt cc sp => tgt = writeStrFn ∧ cc = ccId_gpr 3 1 ∧ sp = wsV4
      callConvs := rustStdCallConvTable }
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    intro s cId cc sig sp hCall hLk hSig
    rcases hCall with ⟨rfl, rfl, rfl⟩
    have hcc : cc = cc5_1 := Option.some.inj hLk.symm; subst hcc
    have hsig : sig = AtomSep.ABI.V2.CallSig.c 5 1 48 .sysv := Option.some.inj hSig.symm; subst hsig
    exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl 48)
      (fun _ => by dsimp [writePrefixSpec, wpV4]; exact Entails.refl _)
      (fun _ _ => by dsimp [writePrefixSpec, wpV4]; exact Entails.refl _)
      (write_prefix_atom_ok onExit pl ctx hcode_wp)
  let P := MidProg.add MidProg.empty 1 { fn := padIntegral_l2, cc := ccId_gpr 6 1, abPred := fun _ => True }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl fun envCtx _ hInd _ hCalls => ?_
    let maxCallee := Nat.max 48 (wsStackNeed - 112)
    have hL := padIntegral_lower_l2 (onExit := onExit) pl ctx envCtx maxCallee 48 wsStackNeed
      (Nat.le_max_left _ _) (by simp only [maxCallee, Nat.max_def]; split <;> omega) hcode_pad hven_wp
      (fun sig spec hSig hC => by
        refine ⟨rfl, ?_⟩
        rw [resolveTarget_atom_zero]
        exact hCalls 0 (ccId_gpr 5 1) cc5_1 sig spec rfl hSig hC)
      (fun sig fnPtr spec hSig hCInd => by
        rw [hInd] at hCInd; rcases hCInd with ⟨rfl, _, rfl⟩
        have hsig : sig = AtomSep.ABI.V2.CallSig.c 3 1 wsStackNeed .sysv := Option.some.inj hSig.symm; subst hsig
        exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
          (fun _ => by dsimp [directWriteStrSpec, wsV4]; exact Entails.refl _)
          (fun _ _ => by dsimp [directWriteStrSpec, wsV4]; exact Entails.refl _) hws)
    have hMono : 112 + maxCallee ≤ Nat.max 160 wsStackNeed := by
      simp only [maxCallee, Nat.max_def]; split <;> split <;> omega
    exact arm64NoTpidrWith_mono_stackNeed hMono (arm64NoTpidr_to_with hL)
  rw [hplPh.sym_pad_integral]
  refine abiCallOk_of_wpProgCall_gpr (sym := 1) (ccId := ccId_gpr 6 1) (nArgs := 6) (nRets := 1) (tp := 0#64)
    hLinked rfl (Nat.le_refl _)
    (fun xs => match xs with
      | [a0, a1, _, a3, a4, a5] =>
        ⌜a0 = fmtPtr ∧ a1.truncate 32 = 1#32 ∧ a3 = 0#64 ∧
          a4 = digitsPtr ∧ a5 = BitVec.ofNat 64 digits.length ∧
          fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
          digitsPtr.toNat + digits.length ≤ 2 ^ 64⌝ ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
        ptsTo digitsPtr ddq digits ∗ preRecv
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] =>
        ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
        ptsTo digitsPtr ddq digits ∗ ⌜r0.truncate 32 = 0#32⌝ ∗ postRecv
      | _ => ⌜False⌝)
    (fun _ => by dsimp [directPadIntegralSpec]; exact Entails.refl _)
    (fun _ _ => by dsimp [directPadIntegralSpec]; exact Entails.refl _) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  dsimp only
  refine Entails.trans (sepConj_mono_left _ hvt_slot) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜x0 = fmtPtr ∧ x1.truncate 32 = 1#32 ∧ x3 = 0#64 ∧
      x4 = digitsPtr ∧ x5 = BitVec.ofNat 64 digits.length ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      digitsPtr.toNat + digits.length ≤ 2 ^ 64⌝ ∗
    (ptsTo (vtablePtr + 24#64) .discarded (leBytes64 writeStrFn) ∗
      ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
      ptsTo digitsPtr ddq digits ∗ preRecv)) ?_
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx3, hx4, hx5, _, _, hdig_bnd⟩ => ?_
  subst x0 x3 x4 x5
  rw [formatterBytes_split]
  prog_inline; intro ab _; dsimp only [List.map]; prog_enter
  prog_steps_block
  prog_branch_false by
    have hfl32 : Val.decodeLE .w32 (List.take 4 (List.drop 0 (leBytes32 defaultFmtFlags))) =
        .int .w32 defaultFmtFlags := by decide
    rw [hfl32]; decide
  prog_steps_block
  prog_branch_false by
    have hw16 : Val.decodeLE .w16 (List.take 2 (List.drop 0 (leBytes16 0#16))) = .int .w16 0#16 := by decide
    rw [hw16]; simp [BitVec.ult]
  prog_steps_block
  have hfl32 : Val.decodeLE .w32 (List.take 4 (List.drop 0 (leBytes32 defaultFmtFlags))) =
      .int .w32 defaultFmtFlags := by decide
  have hx1_ne0 : (BitVec.truncate 32 x1 != 0#32) = true := by rw [hx1]; decide
  refine wpProgOps_call_ext_gpr1
    (xs := [dataPtr, vtablePtr, 0xffffffff#64, 0#64, 0#64])
    (F := ptsTo (vtablePtr + 24#64) .discarded (leBytes64 writeStrFn) ∗
      ptsTo fmtPtr .full (leBytes64 dataPtr) ∗ ptsTo (fmtPtr + 8#64) .full (leBytes64 vtablePtr) ∗
      ptsTo (fmtPtr + 16#64) .full (leBytes32 defaultFmtFlags) ∗
      ptsTo (fmtPtr + 20#64) .full (leBytes16 0#16) ∗
      ptsTo (fmtPtr + 22#64) .full (leBytes16 0#16) ∗
      ptsTo digitsPtr ddq digits ∗ preRecv)
    rfl ⟨rfl, rfl, rfl⟩
    (by
      simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.getD, hfl32, hx1_ne0, ↓reduceIte]
      rfl)
    rfl
    (by
      dsimp only [wpV4, mkV4GprSpec]
      refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono_left _ (pure_intro ⟨by decide, rfl⟩)))
    ?_
  intro rWp
  dsimp only [wpV4, mkV4GprSpec]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜rWp = 0#64⌝ ∗ _) (pure_sepConj_elim_left fun hrWp => ?_)
  subst rWp
  prog_steps_block
  prog_steps_block
  refine wpTerm_prog_tailCallInd_erased (tgt := writeStrFn) (spec := wsV4)
    (F := ptsTo (vtablePtr + 24#64) .discarded (leBytes64 writeStrFn) ∗
      ptsTo fmtPtr .full (leBytes64 dataPtr) ∗ ptsTo (fmtPtr + 8#64) .full (leBytes64 vtablePtr) ∗
      ptsTo (fmtPtr + 16#64) .full (leBytes32 defaultFmtFlags) ∗
      ptsTo (fmtPtr + 20#64) .full (leBytes16 0#16) ∗
      ptsTo (fmtPtr + 22#64) .full (leBytes16 0#16))
    rfl ⟨rfl, rfl, rfl⟩ ?_ ?_
  · dsimp only [wsV4, mkV4GprSpec, matchGprList, envGetList, envGet]
    exact Entails.trans (by sep_perm)
      (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, hdig_bnd⟩ (Entails.refl _)))
  · intro rets
    dsimp only [wsV4, mkV4GprSpec, envGetList, envGet]
    exact matchGprList1_frame fun _ => by sep_cancel

/-! ## 2. `Runtime` `<u8 as Display>::fmt` (`runtimeU8DisplayAtom`, ProofLib V5) -/

theorem formatDecimalNat_u8_len (v : BitVec 8) :
    1 ≤ (formatDecimalNat v.toNat).length ∧ (formatDecimalNat v.toNat).length ≤ 3 := by
  have hv := v.isLt
  by_cases h10 : v.toNat < 10
  · rw [formatDecimalNat_lt_10 h10]; simp
  · by_cases h100 : v.toNat < 100
    · rw [formatDecimalNat_10_to_99 (by omega) h100, twoDigitsAscii_length]; decide
    · rw [formatDecimalNat_100_to_999 (by omega) (by omega)]; simp [twoDigitsAscii_length]

private theorem lut_atom_bytes_eq :
    lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.bytes = decDigitsLut := by decide

private theorem u8_div100_magic (v : BitVec 8) :
    (BitVec.zeroExtend 32 v * 5243#32) >>> 19 = BitVec.ofNat 32 (v.toNat / 100) := by
  revert v; decide

private theorem u8_rem100_magic (v : BitVec 8) :
    BitVec.zeroExtend 32 v - BitVec.ofNat 32 (v.toNat / 100) * 100#32 =
      BitVec.ofNat 32 (v.toNat % 100) := by
  revert v; decide

private theorem decDigitsLut_slice_pair {k : Nat} (hk : k < 100) :
    AtomSep.Pure.readSlice decDigitsLut (2 * k) 2 = twoDigitsAscii k := by
  have h : ∀ i : Fin 100, AtomSep.Pure.readSlice decDigitsLut (2 * i.val) 2 = twoDigitsAscii i.val := by
    decide
  exact h ⟨k, hk⟩

private theorem decDigitsLut_slice_odd {k : Nat} (hk : k < 10) :
    AtomSep.Pure.readSlice decDigitsLut (2 * k + 1) 1 = [digitAscii k] := by
  have h : ∀ i : Fin 10, AtomSep.Pure.readSlice decDigitsLut (2 * i.val + 1) 1 = [digitAscii i.val] := by
    decide
  exact h ⟨k, hk⟩

private theorem u8_encode_w16_twoDigits {k : Nat} (hk : k < 100) :
    Val.encodeLE .w16 (Val.decodeLE .w16 (twoDigitsAscii k)) = twoDigitsAscii k := by
  have h : ∀ i : Fin 100, Val.encodeLE .w16 (Val.decodeLE .w16 (twoDigitsAscii i.val)) = twoDigitsAscii i.val := by
    decide
  exact h ⟨k, hk⟩

private theorem u8_encode_w8_digit {k : Nat} (hk : k < 10) :
    Val.encodeLE .w8 (Val.decodeLE .w8 [digitAscii k]) = [digitAscii k] := by
  have h : ∀ i : Fin 10, Val.encodeLE .w8 (Val.decodeLE .w8 [digitAscii i.val]) = [digitAscii i.val] := by
    decide
  exact h ⟨k, hk⟩

private theorem direct_u8_display_ruststd_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (wsStackNeed : Nat) (preRecv postRecv : SepProp)
    (valPtr fmtPtr dataPtr vtablePtr : BitVec 64) (vdq : Dfrac) (v : BitVec 8)
    (_hval_bnd : valPtr.toNat + 1 ≤ 2 ^ 64)
    (hfmt_align : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hven_pad : pl.veneerAt rustStdU8DisplayAtom.id 0x94 = none)
    (hcode_u8 : ctx ⊢ CodeAtomLoaded rustStdU8DisplayAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl)
    (hpad : ∀ digitsPtr, AbiCallOk onExit
      (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
      (directPadIntegralSpec wsStackNeed preRecv postRecv fmtPtr dataPtr vtablePtr
        digitsPtr .full (formatDecimalNat v.toNat))) :
    AbiCallOk onExit (pl.atomAddr rustStdU8DisplayAtom.id) ctx
      (directFmtArgSpec (32 + Nat.max 160 wsStackNeed)
        (ptsToU8 valPtr vdq v) preRecv postRecv valPtr fmtPtr dataPtr vtablePtr) := by
  let padStack := Nat.max 160 wsStackNeed
  let digits := formatDecimalNat v.toNat
  let lutAddr := pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id
  have hven : ctx ⊢ AtomVeneersLoaded rustStdU8DisplayAtom pl := by
    have hall : rustStdU8DisplayAtom.relocs.all (fun r =>
        !(r.kind == .call26 || r.kind == .jump26) || decide (r.offset = 0x94)) = true := by
      decide +kernel
    refine Entails.trans (AtomSep.affine_elim ctx)
      (AtomSep.ABI.V2.atomVeneersLoaded_of_relocs fun r hr hkind => ?_)
    have h1 := List.all_eq_true.mp hall r hr
    have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
      rcases hkind with h | h <;> simp [h]
    have hoff : r.offset = 0x94 := by simpa [hk] using h1
    rw [hoff]; exact hven_pad
  let mkPadV4 (digitsPtr : BitVec 64) : V4CallSpec SepProp :=
    mkV4GprSpec (ccId_gpr 6 1) 6 1
      (fun xs => match xs with
        | [a0, a1, _, a3, a4, a5] =>
          ⌜a0 = fmtPtr ∧ a1.truncate 32 = 1#32 ∧ a3 = 0#64 ∧
            a4 = digitsPtr ∧ a5 = BitVec.ofNat 64 digits.length ∧
            fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
            digitsPtr.toNat + digits.length ≤ 2 ^ 64⌝ ∗
          ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
          ptsTo digitsPtr .full digits ∗ preRecv
        | _ => ⌜False⌝)
      (fun _ rs => match rs with
        | [r0] =>
          ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
          ptsTo digitsPtr .full digits ∗ ⌜r0.truncate 32 = 0#32⌝ ∗ postRecv
        | _ => ⌜False⌝)
  let symAddr : SymId → BitVec 64
    | 0 => pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral"
    | 1 => lutAddr
    | _ => pl.atomAddr rustStdU8DisplayAtom.id
  let stackOf : SymId → Nat
    | 0 => padStack
    | 1 => 0
    | _ => 32 + padStack
  let ext : Arm64EnvCtx :=
    { symAddr := symAddr
      calls := fun s cc sp => s = 0 ∧ cc = ccId_gpr 6 1 ∧ ∃ dp, sp = mkPadV4 dp
      callsInd := fun _ _ _ => False
      callConvs := rustStdCallConvTable }
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    intro s cId cc sig sp hCall hLk hSig
    rcases hCall with ⟨rfl, rfl, dp, rfl⟩
    have hcc : cc = cc6_1 := Option.some.inj hLk.symm; subst hcc
    have hsig : sig = AtomSep.ABI.V2.CallSig.c 6 1 padStack .sysv := Option.some.inj hSig.symm; subst hsig
    exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
      (fun _ => by dsimp [directPadIntegralSpec, mkPadV4]; exact Entails.refl _)
      (fun _ _ => by dsimp [directPadIntegralSpec, mkPadV4]; exact Entails.refl _)
      (hpad dp)
  let P := MidProg.add MidProg.empty 2 { fn := displayU8_l2, cc := ccId_gpr 2 1, abPred := fun _ => True }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl fun envCtx hSym _ _ hCalls => ?_
    have hL := displayU8_lower_l2 (onExit := onExit) pl ctx envCtx padStack hcode_u8 hven
      (by rw [hSym]; rfl)
      (fun sig spec hSig hC => by
        refine ⟨rfl, ?_⟩
        rw [resolveTarget_sym_zero]
        exact hCalls 0 (ccId_gpr 6 1) cc6_1 sig spec rfl hSig hC)
    exact arm64NoTpidr_to_with hL
  refine abiCallOk_of_wpProgCall_gpr (sym := 2) (ccId := ccId_gpr 2 1) (nArgs := 2) (nRets := 1) (tp := 0#64)
    hLinked rfl (Nat.le_refl _)
    (fun xs => match xs with
      | [a0, a1] =>
        ⌜a0 = valPtr ∧ a1 = fmtPtr⌝ ∗ ptsToU8 valPtr vdq v ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗ preRecv
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] =>
        ptsToU8 valPtr vdq v ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
        ⌜r0.truncate 32 = 0#32⌝ ∗ postRecv
      | _ => ⌜False⌝)
    (fun _ => by dsimp [directFmtArgSpec]; exact Entails.refl _)
    (fun _ _ => by dsimp [directFmtArgSpec]; exact Entails.refl _) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hlen
  dsimp only
  refine roData_ctx_extract hlut (fun hlutBd => ?_)
  rw [lut_atom_bytes_eq] at hlutBd ⊢
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜x0 = valPtr ∧ x1 = fmtPtr⌝ ∗
    (ctx ∗ ptsTo lutAddr .discarded decDigitsLut ∗ ptsToU8 valPtr vdq v ∗
      ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗ preRecv)) ?_
  refine pure_sepConj_elim_left fun ⟨hx0, hx1⟩ => ?_
  subst x0 x1
  prog_inline; intro ab _; dsimp only [List.map]
  have halloc : ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep displayU8_l2.allocas ab =
      (⌜(ab 0).toNat + 3 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 3 ∗ emp) := rfl
  conv_lhs => rw [halloc, sepConj_emp]
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜(ab 0).toNat + 3 ≤ 2 ^ 64⌝ ∗
    (ctx ∗ ptsTo lutAddr .discarded decDigitsLut ∗ ptsToU8 valPtr vdq v ∗
      ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
      preRecv ∗ ptsToUninit (ab 0) 3)) ?_
  refine pure_sepConj_elim_left fun hab3 => ?_
  prog_enter
  -- Helper for block 6 (`pad_integral` call + reclaim):
  have hBlk6 : ∀ (curr : Nat) (hcurr : curr + digits.length = 3),
      (ptsToU8 valPtr vdq v ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
        preRecv ∗ ptsToUninit (ab 0) curr ∗
        ptsTo (ab 0 + BitVec.ofNat 64 curr) .full digits) ⊢
      ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } displayU8_l2 ab
        (fun rets => |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep displayU8_l2.allocas ab ∗
          matchGprList 1 rets fun rs => match rs with
            | [r0] =>
              ptsToU8 valPtr vdq v ∗
              ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
              ⌜r0.truncate 32 = 0#32⌝ ∗ postRecv
            | _ => ⌜False⌝))
        (fun rets => |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep displayU8_l2.allocas ab ∗
          matchGprList 1 rets fun rs => match rs with
            | [r0] =>
              ptsToU8 valPtr vdq v ∗
              ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
              ⌜r0.truncate 32 = 0#32⌝ ∗ postRecv
            | _ => ⌜False⌝))
        (fun o _ => onExit o) 6
        [.int .w64 fmtPtr, .int .w64 (BitVec.ofNat 64 curr), .int .w64 (ab 0 + 3#64)] := by
    intro curr hcurr
    have hlen_pos : 1 ≤ digits.length := (formatDecimalNat_u8_len v).1
    have hdig_bnd : (ab 0 + BitVec.ofNat 64 curr).toNat + digits.length ≤ 2 ^ 64 := by bv_omega
    have hlen_sub : (3#64 : BitVec 64) - BitVec.ofNat 64 curr = BitVec.ofNat 64 digits.length := by
      have : curr ≤ 3 := by omega
      have : digits.length = 3 - curr := by omega
      rw [this]; bv_omega
    have hbase : (ab 0 + 3#64) - 3#64 = ab 0 := by bv_solve
    prog_steps_block
    refine wpProgOps_call_ext_gpr1
      (xs := [fmtPtr, 1#64, 1#64, 0#64, ab 0 + BitVec.ofNat 64 curr, BitVec.ofNat 64 digits.length])
      (F := ptsToU8 valPtr vdq v ∗ ptsToUninit (ab 0) curr)
      rfl ⟨rfl, rfl, ab 0 + BitVec.ofNat 64 curr, rfl⟩
      (by
        simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.getD, hlen_sub])
      rfl
      (by
        dsimp only [mkPadV4, mkV4GprSpec]
        refine Entails.trans (by sep_perm)
          (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, by decide, rfl, rfl, rfl, hfmt_align, hfmt_bnd, hdig_bnd⟩ (Entails.refl _))))
      ?_
    intro r0
    dsimp only [mkPadV4, mkV4GprSpec]
    prog_steps_block
    rw [halloc]
    have hforget : (ptsToUninit (ab 0) curr ∗ ptsTo (ab 0 + BitVec.ofNat 64 curr) .full digits) ⊢
        |==> ptsToUninit (ab 0) 3 := by
      refine Entails.trans (sepConj_mono_right _ (ptsTo_uninit_of_full _ _)) ?_
      refine Entails.trans (bupd_frame_l _ _) ?_
      refine bupd_mono ?_
      rw [← ptsToUninit_add (addr := ab 0) (m := curr) (n := digits.length) (by omega), hcurr]
      exact Entails.rfl
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToUninit (ab 0) curr ∗ ptsTo (ab 0 + BitVec.ofNat 64 curr) .full digits) ∗
      (ptsToU8 valPtr vdq v ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
        ⌜r0.truncate 32 = 0#32⌝ ∗ postRecv)) ?_
    refine Entails.trans (sepConj_mono_left _ hforget) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    dsimp only [matchGprList]
    refine sepConj_mono_left _ (pure_sepConj_intro_left hab3 (by rw [sepConj_emp]; exact Entails.rfl))
  -- Helper for block 5 (write single digit `d < 10` at `ab 0 + (curr - 1)` then jump to block 6):
  have hBlk5 : ∀ (d : Nat) (hd : d < 10) (curr : Nat) (hcurr : 1 ≤ curr ∧ curr ≤ 3)
      (tailBs : List (BitVec 8)) (htail : tailBs.length = 3 - curr)
      (hfmt : digits = digitAscii d :: tailBs),
      (ptsTo lutAddr .discarded decDigitsLut ∗ ptsToU8 valPtr vdq v ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
        preRecv ∗ ptsToUninit (ab 0) curr ∗
        ptsTo (ab 0 + BitVec.ofNat 64 curr) .full tailBs) ⊢
      ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } displayU8_l2 ab
        (fun rets => |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep displayU8_l2.allocas ab ∗
          matchGprList 1 rets fun rs => match rs with
            | [r0] =>
              ptsToU8 valPtr vdq v ∗
              ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
              ⌜r0.truncate 32 = 0#32⌝ ∗ postRecv
            | _ => ⌜False⌝))
        (fun rets => |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep displayU8_l2.allocas ab ∗
          matchGprList 1 rets fun rs => match rs with
            | [r0] =>
              ptsToU8 valPtr vdq v ∗
              ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
              ⌜r0.truncate 32 = 0#32⌝ ∗ postRecv
            | _ => ⌜False⌝))
        (fun o _ => onExit o) 5
        [.int .w64 fmtPtr, .int .w64 (BitVec.ofNat 64 curr), .int .w64 lutAddr,
         .int .w64 (BitVec.ofNat 64 d), .int .w64 (ab 0 + 3#64)] := by
    intro d hd curr hcurr tailBs htail hfmt
    have hsplit : ptsToUninit (ab 0) curr =
        (ptsToUninit (ab 0) (curr - 1) ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 (curr - 1)) 1) := by
      have hm := ptsToUninit_add (addr := ab 0) (m := curr - 1) (n := 1) (by omega)
      rw [Nat.sub_add_cancel hcurr.1] at hm; exact hm
    rw [hsplit]
    prog_steps_block
    have hlen200 : decDigitsLut.length = 200 := VerifiedLibraries.RustStd.Pure.decDigitsLut_length
    have hdec_odd : (decDigitsLut.drop (2 * d + 1)).take 1 = [digitAscii d] := by
      simpa [AtomSep.Pure.readSlice] using decDigitsLut_slice_odd hd
    have hpts_odd : ptsTo lutAddr .discarded decDigitsLut ⊢
        ptsTo (lutAddr + BitVec.ofNat 64 (2 * d + 1)) .discarded [digitAscii d] := by
      have h1 : decDigitsLut = decDigitsLut.take (2 * d + 1) ++ ([digitAscii d] ++ decDigitsLut.drop (2 * d + 2)) := by
        conv_lhs => rw [← List.take_append_drop (2 * d + 1) decDigitsLut]
        congr 1
        conv_lhs => rw [← List.take_append_drop 1 (decDigitsLut.drop (2 * d + 1))]
        rw [hdec_odd, List.drop_drop]
      have hlt : (decDigitsLut.take (2 * d + 1)).length = 2 * d + 1 := by
        rw [List.length_take, hlen200]; omega
      have hdrop_le : (decDigitsLut.drop (2 * d + 2)).length ≤ 200 := by
        rw [List.length_drop, hlen200]; omega
      conv_lhs => rw [h1]
      rw [ptsTo_append (by rw [hlt]; simp; omega), hlt]
      rw [ptsTo_append (by simp; omega)]
      sep_cancel
    refine Entails.trans (sepConj_mono_left _ hpts_odd) ?_
    have hd_shl : (BitVec.ofNat 64 d &&& 0x7f#64) <<< 1 = BitVec.ofNat 64 (2 * d) := by
      have : (BitVec.ofNat 64 d &&& 0x7f#64) = BitVec.ofNat 64 d := by
        apply BitVec.eq_of_toNat_eq
        change (d % 2 ^ 64) &&& (2 ^ 7 - 1) = d % 2 ^ 64
        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [this]; bv_omega
    have hoff_eq : (lutAddr + (BitVec.ofNat 64 d &&& 0x7f#64) <<< 1) + 1#64 =
        lutAddr + BitVec.ofNat 64 (2 * d + 1) := by
      rw [hd_shl, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hst_addr : ab 0 + (BitVec.ofNat 64 curr - 1#64) =
        ab 0 + BitVec.ofNat 64 (curr - 1) := by bv_omega
    have hcurr_sub : BitVec.ofNat 64 curr - 1#64 = BitVec.ofNat 64 (curr - 1) := by bv_omega
    rw [← hoff_eq, ← hst_addr]
    prog_steps_block
    rw [hst_addr, hcurr_sub]
    have hmerge : (ptsTo (ab 0 + BitVec.ofNat 64 (curr - 1)) .full [digitAscii d] ∗
        ptsTo (ab 0 + BitVec.ofNat 64 curr) .full tailBs) =
        ptsTo (ab 0 + BitVec.ofNat 64 (curr - 1)) .full digits := by
      have ha : (ab 0 + BitVec.ofNat 64 (curr - 1)) + BitVec.ofNat 64 1 = ab 0 + BitVec.ofNat 64 curr := by bv_omega
      have hp := ptsTo_append (addr := ab 0 + BitVec.ofNat 64 (curr - 1)) (dq := .full)
        (bs1 := [digitAscii d]) (bs2 := tailBs) (by simp [htail]; omega)
      simp only [List.length_singleton, ha, List.singleton_append] at hp
      rw [hfmt, ← hp]
    refine Entails.trans ?_ (hBlk6 (curr - 1) (by rw [hfmt]; simp [htail]; omega))
    dsimp only [Val.encodeLE]
    sep_rw [Entails.of_eq hmerge]
    sep_cancel
  -- Step block 0: load v, compare v < 10
  have hsym1 : (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr ext 1 = lutAddr := rfl
  prog_steps_block
  by_cases hv10 : v.toNat < 10
  · prog_branch_true by simp [BitVec.ult]; bv_omega
    rw [hsym1]
    prog_steps_block
    have hfmt_lt10 : digits = [digitAscii v.toNat] := formatDecimalNat_lt_10 hv10
    have hv_eq : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 v)) = BitVec.ofNat 64 v.toNat := by
      bv_omega
    by_cases hv0 : v.toNat = 0
    · prog_branch_true by
        have hvz : v = 0#8 := BitVec.eq_of_toNat_eq hv0; subst hvz; decide
      rw [hv_eq]
      refine Entails.trans ?_ (hBlk5 v.toNat hv10 3 (by omega) [] rfl hfmt_lt10)
      rw [ptsTo_nil]; sep_cancel
    · prog_branch_false by simp; intro h; apply hv0; bv_omega
      prog_steps_block
      prog_branch_false by simp; intro h; apply hv0; bv_omega
      rw [hv_eq]
      refine Entails.trans ?_ (hBlk5 v.toNat hv10 3 (by omega) [] rfl hfmt_lt10)
      rw [ptsTo_nil]; sep_cancel
  · prog_branch_false by simp [BitVec.ult]; bv_omega
    rw [hsym1]
    have hv_ge10 : 10 ≤ v.toNat := by omega
    have hv_lt256 : v.toNat < 256 := v.isLt
    have hq_lt10 : v.toNat / 100 < 10 := by omega
    have hr_lt100 : v.toNat % 100 < 100 := Nat.mod_lt _ (by decide)
    have hpts_pair : ptsTo lutAddr .discarded decDigitsLut ⊢
        ptsTo lutAddr .discarded decDigitsLut ∗
        ptsTo (lutAddr + BitVec.ofNat 64 (2 * (v.toNat % 100))) .discarded (twoDigitsAscii (v.toNat % 100)) := by
      refine Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ ?_)
      have hdec_pair : (decDigitsLut.drop (2 * (v.toNat % 100))).take 2 = twoDigitsAscii (v.toNat % 100) := by
        simpa [AtomSep.Pure.readSlice] using decDigitsLut_slice_pair hr_lt100
      have hlen200 : decDigitsLut.length = 200 := VerifiedLibraries.RustStd.Pure.decDigitsLut_length
      have h1 : decDigitsLut = decDigitsLut.take (2 * (v.toNat % 100)) ++
          (twoDigitsAscii (v.toNat % 100) ++ decDigitsLut.drop (2 * (v.toNat % 100) + 2)) := by
        conv_lhs => rw [← List.take_append_drop (2 * (v.toNat % 100)) decDigitsLut]
        congr 1
        conv_lhs => rw [← List.take_append_drop 2 (decDigitsLut.drop (2 * (v.toNat % 100)))]
        rw [hdec_pair, List.drop_drop]
      have hlt : (decDigitsLut.take (2 * (v.toNat % 100))).length = 2 * (v.toNat % 100) := by
        rw [List.length_take, hlen200]; omega
      have hdrop_le : (decDigitsLut.drop (2 * (v.toNat % 100) + 2)).length ≤ 200 := by
        rw [List.length_drop, hlen200]; omega
      conv_lhs => rw [h1]
      rw [ptsTo_append (by rw [hlt]; simp [twoDigitsAscii_length]; omega), hlt]
      rw [ptsTo_append (by simp [twoDigitsAscii_length]; omega)]
      sep_cancel
    have hsplit12 : ptsToUninit (ab 0) 3 = (ptsToUninit (ab 0) 1 ∗ ptsToUninit (ab 0 + 1#64) 2) :=
      ptsToUninit_add (addr := ab 0) (m := 1) (n := 2) (by decide)
    rw [hsplit12]
    refine Entails.trans (by sep_perm : _ ⊢ ptsTo lutAddr .discarded decDigitsLut ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hpts_pair) ?_
    prog_steps_block
    have hdiv : ((v.zeroExtend 64).truncate 32 * 41#32) >>> 12 = BitVec.ofNat 32 (v.toNat / 100) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ushiftRight, BitVec.toNat_mul, Nat.shiftRight_eq_div_pow]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have hrem : (v.zeroExtend 64).truncate 32 - ((v.zeroExtend 64).truncate 32 * 41#32) >>> 12 * 100#32 =
        BitVec.ofNat 32 (v.toNat % 100) := by
      rw [hdiv]; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_sub, BitVec.toNat_mul]
      omega
    have hpair_off : lutAddr + ((BitVec.zeroExtend 64 ((v.zeroExtend 64).truncate 32 -
        ((v.zeroExtend 64).truncate 32 * 41#32) >>> 12 * 100#32) &&& 255#64) <<< 1) =
        lutAddr + BitVec.ofNat 64 (2 * (v.toNat % 100)) := by
      rw [hrem]
      have h255 : (BitVec.zeroExtend 64 (BitVec.ofNat 32 (v.toNat % 100)) &&& 255#64) =
          BitVec.ofNat 64 (v.toNat % 100) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_and, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        change _ &&& (2 ^ 8 - 1) = _
        rw [Nat.and_two_pow_sub_one_eq_mod]
        omega
      rw [h255]; bv_omega
    rw [hpair_off]
    have htd : twoDigitsAscii (v.toNat % 100) =
        [digitAscii (v.toNat % 100 / 10), digitAscii (v.toNat % 100 % 10)] := rfl
    conv_lhs => rw [htd]
    prog_steps_block
    have henc16 : Val.encodeLE .w16 (Val.decodeLE .w16
        [digitAscii (v.toNat % 100 / 10), digitAscii (v.toNat % 100 % 10)]) =
        twoDigitsAscii (v.toNat % 100) :=
      ProofLib.V4.Val.encodeLE_decodeLE .w16 rfl
    rw [henc16]
    prog_branch_true by simp [bne_iff_ne]; intro h; bv_omega
    prog_steps_block
    by_cases hv100 : v.toNat < 100
    · prog_branch_true by
        have hq0 : v.toNat / 100 = 0 := by omega
        rw [hdiv, hq0]; decide
      have hfmt99 : digits = twoDigitsAscii (v.toNat % 100) := by
        rw [Nat.mod_eq_of_lt hv100]; exact formatDecimalNat_10_to_99 hv_ge10 hv100
      refine Entails.trans ?_ (hBlk6 1 (by rw [hfmt99, twoDigitsAscii_length]))
      rw [hfmt99]; sep_cancel
    · prog_branch_false by
        rw [hdiv]; simp; intro h; bv_omega
      have hfmt255 : digits = digitAscii (v.toNat / 100) :: twoDigitsAscii (v.toNat % 100) :=
        formatDecimalNat_100_to_999 (by omega) (by omega)
      have hq64 : BitVec.zeroExtend 64 (BitVec.ofNat 32 (v.toNat / 100)) = BitVec.ofNat 64 (v.toNat / 100) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend]; omega
      rw [hdiv, hq64]
      refine Entails.trans ?_ (hBlk5 (v.toNat / 100) hq_lt10 1 (by omega) (twoDigitsAscii (v.toNat % 100))
        (by simp [twoDigitsAscii_length]) hfmt255)
      sep_cancel

private def u8TwinRemap : PlRemap :=
  { atoms :=
      [ (rustStdU8DisplayAtom.id, .atom runtimeU8DisplayAtom.id 0)
      , (lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id,
         .atom LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id 0) ] }

theorem direct_u8_display_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (wsStackNeed : Nat) (preRecv postRecv : SepProp)
    (valPtr fmtPtr dataPtr vtablePtr writeStrFn : BitVec 64) (vdq : Dfrac) (v : BitVec 8)
    (hval_bnd : valPtr.toNat + 1 ≤ 2 ^ 64)
    (hfmt_align : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hplPh : PanicHookPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl)
    (hsym_u8 : pl.symAddr displayU8Sym = pl.atomAddr runtimeU8DisplayAtom.id)
    (halias_203 :
      pl.atomAddr LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id =
      pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id)
    (hcode_u8 : ctx ⊢ CodeAtomLoaded runtimeU8DisplayAtom pl)
    (hvt_align : (vtablePtr + 24#64).toNat % 8 = 0)
    (hvt_slot : ctx ⊢ ptsTo (vtablePtr + 24#64) .discarded (leBytes64 writeStrFn))
    (hws : ∀ digitsPtr, AbiCallOk onExit writeStrFn ctx
      (directWriteStrSpec wsStackNeed preRecv postRecv dataPtr digitsPtr .full
        (formatDecimalNat v.toNat))) :
    AbiCallOk onExit (pl.symAddr displayU8Sym) ctx
      (directFmtArgSpec (32 + Nat.max 160 wsStackNeed)
        (ptsToU8 valPtr vdq v) preRecv postRecv valPtr fmtPtr dataPtr vtablePtr) := by
  have hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk5; sep_cancel)
  have hrm_203 : (u8TwinRemap.apply pl).atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id =
      pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id := by
    have h1 : (u8TwinRemap.atoms.lookup lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id) =
        some (.atom LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id 0) := by
      dsimp only [u8TwinRemap, List.lookup]
      rw [show (lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id == rustStdU8DisplayAtom.id) = false by rfl_kernel]
      simp
    rw [u8TwinRemap.apply_atomAddr_of_lookup pl _ h1]
    simpa [AtomSep.ObjLink.LinkPlacement.targetBase] using halias_203
  have hlut' : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom (u8TwinRemap.apply pl) :=
    Entails.trans hlut (Entails.of_eq (RODataAtomLoaded.eq_of_transport rfl rfl rfl hrm_203.symm .nil))
  have hven' : (u8TwinRemap.apply pl).veneerAt rustStdU8DisplayAtom.id 0x94 = none := by
    exact u8TwinRemap.apply_no_veneers hplPh.no_veneers _ _
  have hpad' : ∀ digitsPtr, AbiCallOk onExit
      ((u8TwinRemap.apply pl).symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
      (directPadIntegralSpec wsStackNeed preRecv postRecv fmtPtr dataPtr vtablePtr
        digitsPtr .full (formatDecimalNat v.toNat)) := fun digitsPtr => by
    rw [u8TwinRemap.apply_symAddr_of_none pl _ rfl]
    exact direct_pad_integral_ok wsStackNeed preRecv postRecv fmtPtr dataPtr vtablePtr writeStrFn
      digitsPtr .full (formatDecimalNat v.toNat) hplPh hctxPh hvt_align hvt_slot (hws digitsPtr)
  rw [hsym_u8]
  exact abiCallOk_of_twin_entry (m := u8TwinRemap) (aSrc := runtimeU8DisplayAtom)
    (aDst := rustStdU8DisplayAtom) (by rfl_kernel)
    (direct_u8_display_ruststd_ok (pl := u8TwinRemap.apply pl) wsStackNeed preRecv postRecv
      valPtr fmtPtr dataPtr vtablePtr vdq v hval_bnd hfmt_align hfmt_bnd hven'
      (ctx_codeAtomLoaded_of_checkTwin hcode_u8 (by rfl_kernel)) hlut' hpad')

/-! ## 3. `Protocol` `NonZero<u8>::fmt` & `DeviceId::fmt` (ProofLib V5) -/

private def nonZeroU8_ccTable : CallConvTable Arm64Loc :=
  ProofLib.Arm64.V4.arm64CallConvTableOf [(0, aapcs64CallConv 2 1 0 0 false), (1, aapcs64CallConv 2 1 0 0 false)]

private def nonZeroU8_hints : Arm64AtomHints :=
  { protoCoreFmt5_hints with
    blocks := protoCoreFmt5_hints.blocks.map fun b =>
      { b with entryLocs := [(Arm64Loc.x 1, 0), (Arm64Loc.x 0, 1)] } }

private def nonZeroU8_l1 : V4Fn :=
  { cc := 0, entry := 0, allocas := [{ size := 16, align := 16 }],
    blocks := [{
      params := [.int .w64, .int .w64],
      ops := [
        .pure (.allocaAddr 0 16) [],
        .load .w8 2,
        .pure (.zext .w8 .w64) [0],
        .pure (.const .w64 4#64) [],
        .pure (.bin .sub .w64) [3, 0],
        .pure (.const .w64 0xfffffffffffffffc#64) [],
        .pure (.bin .add .w64) [5, 0],
        .pure (.trunc .w64 .w8) [4],
        .store .w8 1 0,
        .call 0 1 [3, 8]
      ],
      term := .ret [0]
    }] }

private theorem nonZeroU8_atom_ok :
    checkArm64Atom nonZeroU8FmtAtom nonZeroU8_ccTable nonZeroU8_hints nonZeroU8_l1 = true := by
  decide +kernel

private theorem nonZeroU8_no_tpidr :
    checkAtomNoTpidr nonZeroU8FmtAtom nonZeroU8_hints = true := by
  decide +kernel

theorem direct_nonzero_u8_display_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (wsStackNeed : Nat) (preRecv postRecv : SepProp)
    (selfPtr fmtPtr dataPtr vtablePtr writeStrFn : BitVec 64) (vdq : Dfrac) (v : BitVec 8)
    (_hself_bnd : selfPtr.toNat + 1 ≤ 2 ^ 64)
    (hfmt_align : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hpl : ProtocolPlacementCore pl) (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hplPh : PanicHookPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl)
    (hsym_u8 : pl.symAddr displayU8Sym = pl.atomAddr runtimeU8DisplayAtom.id)
    (halias_203 :
      pl.atomAddr LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id =
      pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id)
    (hcode_u8 : ctx ⊢ CodeAtomLoaded runtimeU8DisplayAtom pl)
    (hvt_align : (vtablePtr + 24#64).toNat % 8 = 0)
    (hvt_slot : ctx ⊢ ptsTo (vtablePtr + 24#64) .discarded (leBytes64 writeStrFn))
    (hws : ∀ digitsPtr, AbiCallOk onExit writeStrFn ctx
      (directWriteStrSpec wsStackNeed preRecv postRecv dataPtr digitsPtr .full
        (formatDecimalNat v.toNat))) :
    AbiCallOk onExit (pl.atomAddr nonZeroU8FmtAtom.id) ctx
      (directFmtArgSpec (64 + Nat.max 160 wsStackNeed)
        (ptsToU8 selfPtr vdq v) preRecv postRecv selfPtr fmtPtr dataPtr vtablePtr) := by
  have hcode : ctx ⊢ CodeAtomLoaded nonZeroU8FmtAtom pl :=
    Entails.trans hfmt (by unfold ProtocolFmtAndErrRoCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded nonZeroU8FmtAtom pl :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers _))
  let u8Stack := 32 + Nat.max 160 wsStackNeed
  let mkU8V4 (valPtr : BitVec 64) : V4CallSpec SepProp :=
    mkV4GprSpec 1 2 1
      (fun xs => match xs with
        | [a0, a1] =>
          ⌜a0 = valPtr ∧ a1 = fmtPtr ∧ valPtr.toNat + 1 ≤ 2 ^ 64⌝ ∗ ptsToU8 valPtr .full v ∗
          ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗ preRecv
        | _ => ⌜False⌝)
      (fun _ rs => match rs with
        | [r0] =>
          ptsToU8 valPtr .full v ∗
          ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
          ⌜r0.truncate 32 = 0#32⌝ ∗ postRecv
        | _ => ⌜False⌝)
  let symAddr : SymId → BitVec 64
    | 0 => pl.symAddr displayU8Sym
    | _ => pl.atomAddr nonZeroU8FmtAtom.id
  let stackOf : SymId → Nat
    | 0 => u8Stack
    | _ => 64 + Nat.max 160 wsStackNeed
  let ext : Arm64EnvCtx :=
    { symAddr := symAddr
      calls := fun s cc sp => s = 0 ∧ cc = 1 ∧ ∃ vp : { p : BitVec 64 // p.toNat + 1 ≤ 2 ^ 64 }, sp = mkU8V4 vp.1
      callsInd := fun _ _ _ => False
      callConvs := nonZeroU8_ccTable }
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    intro s cId cc sig sp hCall hLk hSig
    rcases hCall with ⟨rfl, rfl, ⟨vp, hvp⟩, rfl⟩
    have hcc : cc = cc2_1 := Option.some.inj hLk.symm; subst hcc
    have hsig : sig = AtomSep.ABI.V2.CallSig.c 2 1 u8Stack .sysv := Option.some.inj hSig.symm; subst hsig
    exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
      (fun _ => by
        dsimp [directFmtArgSpec, mkU8V4]
        refine pure_sepConj_elim_left fun ⟨h0, h1, _⟩ => pure_sepConj_intro_left ⟨h0, h1⟩ Entails.rfl)
      (fun _ _ => by dsimp [directFmtArgSpec, mkU8V4]; exact Entails.refl _)
      (direct_u8_display_ok wsStackNeed preRecv postRecv vp fmtPtr dataPtr vtablePtr writeStrFn
        .full v hvp hfmt_align hfmt_bnd hplPh hctxPh hsym_u8 halias_203 hcode_u8 hvt_align hvt_slot hws)
  let P := MidProg.add MidProg.empty 1 { fn := nonZeroU8_l1, cc := 0, abPred := fun _ => True }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl fun envCtx hSym _ _ hCalls => ?_
    have hLs := arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit nonZeroU8FmtAtom pl ctx
      nonZeroU8_ccTable (aapcs64CallConv 2 1 0 0 false) nonZeroU8_hints nonZeroU8_l1 envCtx
      u8Stack (fun _ => u8Stack) rfl (fun _ h => h)
      hcode hven nonZeroU8_atom_ok nonZeroU8_no_tpidr (fun _ _ => Nat.le_refl _)
      (fun desc calleeCc sig spec hMem hLk hSig hCall => by
        simp only [nonZeroU8_hints, protoCoreFmt5_hints, List.mem_singleton] at hMem; subst hMem
        refine ⟨rfl, ?_⟩
        rw [resolveTarget_sym_zero]
        exact hCalls 0 1 calleeCc sig spec hLk hSig hCall)
      (fun _ hMem => by cases hMem) (fun _ _ _ _ hMem => by cases hMem)
      (fun _ hMem => by cases hMem) (fun _ hMem => by cases hMem)
    exact arm64NoTpidrWith_mono_stackNeed
      (by change 32 + u8Stack ≤ 64 + Nat.max 160 wsStackNeed; dsimp [u8Stack]; omega)
      (arm64NoTpidr_to_with hLs.forget)
  refine abiCallOk_of_wpProgCall_gpr (sym := 1) (ccId := 0) (nArgs := 2) (nRets := 1) (tp := 0#64)
    hLinked rfl (Nat.le_refl _)
    (fun xs => match xs with
      | [a0, a1] =>
        ⌜a0 = selfPtr ∧ a1 = fmtPtr⌝ ∗ ptsToU8 selfPtr vdq v ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗ preRecv
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] =>
        ptsToU8 selfPtr vdq v ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
        ⌜r0.truncate 32 = 0#32⌝ ∗ postRecv
      | _ => ⌜False⌝)
    (fun _ => by dsimp [directFmtArgSpec]; exact Entails.refl _)
    (fun _ _ => by dsimp [directFmtArgSpec]; exact Entails.refl _) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hlen
  dsimp only
  refine Entails.trans (sepConj_elim_right _ _) ?_
  refine pure_sepConj_elim_left fun ⟨hx0, hx1⟩ => ?_
  subst x0 x1
  prog_inline; intro ab _; dsimp only [List.map]
  have halloc : ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep nonZeroU8_l1.allocas ab =
      (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp) := rfl
  conv_lhs => rw [halloc, sepConj_emp]
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗
    (ptsToU8 selfPtr vdq v ∗
      ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
      preRecv ∗ ptsToUninit (ab 0) 16)) ?_
  refine pure_sepConj_elim_left fun hab16 => ?_
  prog_alloca_split (ab 0) into [12, 1, 3]
  have hslot_bd : (ab 0 + 12#64).toNat + 1 ≤ 2 ^ 64 := by bv_omega
  prog_enter
  prog_steps_block
  refine wpProgOps_call_ext_gpr1
    (xs := [ab 0 + 12#64, fmtPtr])
    (F := ptsToU8 selfPtr vdq v ∗ ptsToUninit (ab 0) 12 ∗ ptsToUninit (ab 0 + 13#64) 3)
    rfl ⟨rfl, rfl, ⟨ab 0 + 12#64, hslot_bd⟩, rfl⟩
    (by
      simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.getD])
    rfl
    (by
      dsimp only [mkU8V4, mkV4GprSpec, ptsToU8, Val.encodeLE, Val.asInt]
      refine Entails.trans (by sep_perm)
        (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, hslot_bd⟩ Entails.rfl)))
    ?_
  intro r0
  dsimp only [mkU8V4, mkV4GprSpec]
  prog_steps_block
  prog_reclaim
  dsimp only [matchGprList]
  sep_cancel

private theorem frameChunksAb0_align8 {frameSize sz : Nat} {ab : AllocaId → BitVec 64}
    (hf : frameSize % 16 = 0) (hf64 : frameSize < 2 ^ 64)
    (h : FrameChunksAbLayout frameSize [.localAlloca 0 sz, .saved, .saved] ab) :
    (ab 0).toNat % 8 = 0 := by
  rcases h with ⟨sp, hsp16, _, rfl⟩
  simp only [ProofLib.Arm64.V4.frameChunksAb, ProofLib.Arm64.V4.frameChunkAllocaOffAux,
    beq_self_eq_true, ↓reduceIte, Option.getD_some, ProofLib.V4.L1.intToBv64]
  have hsub : sp + BitVec.ofInt 64 (-(frameSize : Int)) = sp - BitVec.ofNat 64 frameSize := by
    simp [BitVec.ofInt_neg, BitVec.sub_eq_add_neg]
  rw [hsub, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf64]
  omega

/-- Direct `DeviceId::fmt` (`deviceIdFmtSym`) verification via `ProtoV5CoreFmt3Decomp` + `fmt_write_one_cb_sym_ok`. -/
theorem direct_device_id_display_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (wsStackNeed : Nat) (preRecv postRecv : SepProp)
    (selfPtr fmtPtr dataPtr vtablePtr writeStrFn : BitVec 64) (vdq : Dfrac) (v : BitVec 8)
    (hself_bnd : selfPtr.toNat + 1 ≤ 2 ^ 64)
    (_hfmt_align : fmtPtr.toNat % 8 = 0) (_hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hpl : ProtocolPlacementCore pl) (hpl2 : ProtocolPlacement2 pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hplPh : PanicHookPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl)
    (hsym_u8 : pl.symAddr displayU8Sym = pl.atomAddr runtimeU8DisplayAtom.id)
    (halias_203 :
      pl.atomAddr LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id =
      pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id)
    (hcode_u8 : ctx ⊢ CodeAtomLoaded runtimeU8DisplayAtom pl)
    (hvt_align : (vtablePtr + 24#64).toNat % 8 = 0)
    (hvt_slot : ctx ⊢ ptsTo (vtablePtr + 24#64) .discarded (leBytes64 writeStrFn))
    (hws : ∀ digitsPtr, AbiCallOk onExit writeStrFn ctx
      (directWriteStrSpec wsStackNeed preRecv postRecv dataPtr digitsPtr .full
        (formatDecimalNat v.toNat))) :
    AbiCallOk onExit (pl.symAddr deviceIdFmtSym) ctx
      (directFmtArgSpec (208 + Nat.max 160 wsStackNeed)
        (ptsToU8 selfPtr vdq v) preRecv postRecv selfPtr fmtPtr dataPtr vtablePtr) := by
  have hcode : ctx ⊢ CodeAtomLoaded deviceIdFmtAtom pl :=
    Entails.trans hfmt (by unfold ProtocolFmtAndErrRoCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded deviceIdFmtAtom pl :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers _))
  have hro62 : ctx ⊢ RODataAtomLoaded str1_1_off62Atom pl :=
    Entails.trans hfmt (protocolFmtRo_to_str_off62 hpl2)
  let nzStack := 64 + Nat.max 160 wsStackNeed
  let fwStack := 112 + nzStack
  let mkFwV4 (argsPtr : BitVec 64) : V4CallSpec SepProp :=
    mkV4GprSpec 1 4 1
      (fun xs => match xs with
        | [a0, a1, a2, a3] =>
          ⌜a0 = dataPtr ∧ a1 = vtablePtr ∧ a2 = pl.atomAddr str1_1_off62Atom.id ∧ a3 = argsPtr ∧
            (pl.atomAddr str1_1_off62Atom.id).toNat + 2 ≤ 2 ^ 64 ∧ argsPtr.toNat % 8 = 0⌝ ∗
          ptsTo (pl.atomAddr str1_1_off62Atom.id) .discarded [0xc0#8, 0x00#8] ∗
          ptsTo argsPtr .full (leBytes64 selfPtr ++ leBytes64 (pl.atomAddr nonZeroU8FmtAtom.id)) ∗
          ptsToU8 selfPtr vdq v ∗ preRecv
        | _ => ⌜False⌝)
      (fun _ rs => match rs with
        | [r0] =>
          ptsTo (pl.atomAddr str1_1_off62Atom.id) .discarded [0xc0#8, 0x00#8] ∗
          ptsTo argsPtr .full (leBytes64 selfPtr ++ leBytes64 (pl.atomAddr nonZeroU8FmtAtom.id)) ∗
          ptsToU8 selfPtr vdq v ∗
          ∃ₛ failed : Bool, ⌜r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
            (⌜failed = false⌝ ∗ postRecv)
        | _ => ⌜False⌝)
  let symAddr : SymId → BitVec 64
    | 0 => pl.atomAddr nonZeroU8FmtAtom.id
    | 1 => pl.atomAddr str1_1_off62Atom.id
    | 2 => pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write"
    | _ => pl.atomAddr deviceIdFmtAtom.id
  let stackOf : SymId → Nat
    | 2 => fwStack
    | _ => 208 + Nat.max 160 wsStackNeed
  let ext : Arm64EnvCtx :=
    { symAddr := symAddr
      calls := fun s cc sp => s = 2 ∧ cc = 1 ∧ ∃ ap, sp = mkFwV4 ap
      callsInd := fun _ _ _ => False
      callConvs := protoCoreFmt3_ccTable }
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    intro s cId cc sig sp hCall hLk hSig
    rcases hCall with ⟨rfl, rfl, ap, rfl⟩
    have hcc : cc = aapcs64CallConv 4 1 0 0 false := Option.some.inj hLk.symm; subst hcc
    have hsig : sig = AtomSep.ABI.V2.CallSig.c 4 1 fwStack .sysv := Option.some.inj hSig.symm; subst hsig
    have hcb : ∀ (fmtPtr0 : BitVec 64), fmtPtr0.toNat % 8 = 0 → fmtPtr0.toNat + 24 ≤ 2 ^ 64 →
        AbiCallOk onExit (pl.atomAddr nonZeroU8FmtAtom.id) ctx
          (LinkPanicHookFmt3.fmtOneCbArgSpec nzStack (ptsToU8 selfPtr vdq v) preRecv
            (fun failed => ⌜failed = false⌝ ∗ postRecv) selfPtr fmtPtr0 dataPtr vtablePtr) :=
      fun fmtPtr0 hfal hfbd =>
        directFmtArg_to_oneCb
          (direct_nonzero_u8_display_ok wsStackNeed preRecv postRecv selfPtr fmtPtr0 dataPtr
            vtablePtr writeStrFn vdq v hself_bnd hfal hfbd hpl hfmt hplPh hctxPh hsym_u8
            halias_203 hcode_u8 hvt_align hvt_slot hws)
    have hfw := fmt_write_one_cb_sym_ok nzStack (ptsToU8 selfPtr vdq v)
      preRecv (fun failed => ⌜failed = false⌝ ∗ postRecv) dataPtr vtablePtr writeStrFn
      (pl.atomAddr str1_1_off62Atom.id) .discarded ap selfPtr
      (pl.atomAddr nonZeroU8FmtAtom.id) .full hvt_align hvt_slot hplPh hctxPh hcb
    exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
      (fun _ => by dsimp [fmtWriteOneCbSpec, mkFwV4]; exact Entails.refl _)
      (fun _ _ => by dsimp [fmtWriteOneCbSpec, mkFwV4]; exact Entails.refl _) hfw
  let P := MidProg.add MidProg.empty 3
    { fn := protoCoreFmt3_l2, cc := 0,
      abPred := FrameChunksAbLayout protoCoreFmt3_hints.frameSize protoCoreFmt3_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl fun envCtx hSym _ _ hCalls => ?_
    have hLs := protoCoreFmt3_lowerSoundWith onExit pl ctx envCtx fwStack
      (fun _ => fwStack) hcode hven (fun _ _ => Nat.le_refl _)
      (fun desc calleeCc sig spec hMem hLk hSig hCall => by
        simp only [protoCoreFmt3_hints, List.mem_singleton] at hMem; subst hMem
        refine ⟨rfl, ?_⟩
        rw [resolveTarget_sym_zero]
        exact hCalls 2 1 calleeCc sig spec hLk hSig hCall)
      (fun desc hMem => by
        simp only [protoCoreFmt3_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl <;> (rw [hSym, resolveTarget_atom_zero]; rfl))
    exact arm64NoTpidrWith_mono_stackNeed
      (by change 32 + fwStack ≤ 208 + Nat.max 160 wsStackNeed; dsimp [fwStack, nzStack]; omega) hLs
  rw [hpl2.sym_device_id_fmt]
  refine abiCallOk_of_wpProgCall_gpr (sym := 3) (ccId := 0) (nArgs := 2) (nRets := 1) (tp := 0#64)
    hLinked rfl (Nat.le_refl _)
    (fun xs => match xs with
      | [a0, a1] =>
        ⌜a0 = selfPtr ∧ a1 = fmtPtr⌝ ∗ ptsToU8 selfPtr vdq v ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗ preRecv
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] =>
        ptsToU8 selfPtr vdq v ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
        ⌜r0.truncate 32 = 0#32⌝ ∗ postRecv
      | _ => ⌜False⌝)
    (fun _ => by dsimp [directFmtArgSpec]; exact Entails.refl _)
    (fun _ _ => by dsimp [directFmtArgSpec]; exact Entails.refl _) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hlen
  dsimp only
  refine roData_ctx_extract hro62 (fun hroBd => ?_)
  have htpl_eq : str1_1_off62Atom.bytes = [0xc0#8, 0x00#8] := rfl
  rw [htpl_eq] at hroBd ⊢
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜x0 = selfPtr ∧ x1 = fmtPtr⌝ ∗
    (ptsTo (pl.atomAddr str1_1_off62Atom.id) .discarded [0xc0#8, 0x00#8] ∗
      ptsToU8 selfPtr vdq v ∗
      ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗ preRecv)) ?_
  refine pure_sepConj_elim_left fun ⟨hx0, hx1⟩ => ?_
  subst x0 x1
  prog_inline; intro ab hAb; dsimp only [List.map]
  have habAl : (ab 0).toNat % 8 = 0 := frameChunksAb0_align8 (by decide) (by decide) hAb
  have halloc : ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep protoCoreFmt3_l2.allocas ab =
      (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp) := rfl
  conv_lhs => rw [halloc, sepConj_emp]
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗
    (ptsTo (pl.atomAddr str1_1_off62Atom.id) .discarded [0xc0#8, 0x00#8] ∗
      ptsToU8 selfPtr vdq v ∗
      ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
      preRecv ∗ ptsToUninit (ab 0) 16)) ?_
  refine pure_sepConj_elim_left fun hab16 => ?_
  prog_alloca_split (ab 0) into [8, 8]
  rw [formatterBytes_split]
  prog_enter
  prog_steps_block
  have hpair : (ptsTo (ab 0) .full (leBytes64 selfPtr) ∗
      ptsTo (ab 0 + 8#64) .full (leBytes64 (pl.atomAddr nonZeroU8FmtAtom.id))) =
      ptsTo (ab 0) .full (leBytes64 selfPtr ++ leBytes64 (pl.atomAddr nonZeroU8FmtAtom.id)) := by
    have hl : (leBytes64 selfPtr).length = 8 := rfl
    rw [ptsTo_append (by simp [hl]), hl]
  refine wpProgOps_call_ext_gpr1
    (xs := [dataPtr, vtablePtr, pl.atomAddr str1_1_off62Atom.id, ab 0])
    (F := ptsTo fmtPtr .full (leBytes64 dataPtr) ∗ ptsTo (fmtPtr + 8#64) .full (leBytes64 vtablePtr) ∗
      ptsTo (fmtPtr + 16#64) .full (leBytes32 defaultFmtFlags) ∗
      ptsTo (fmtPtr + 20#64) .full (leBytes16 0#16) ∗
      ptsTo (fmtPtr + 22#64) .full (leBytes16 0#16))
    rfl ⟨rfl, rfl, ab 0, rfl⟩ rfl rfl
    (by
      dsimp only [mkFwV4, mkV4GprSpec, Val.encodeLE]
      rw [← hpair]
      refine Entails.trans (by sep_perm)
        (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, hroBd, habAl⟩ (Entails.refl _))))
    ?_
  intro r0
  dsimp only [mkFwV4, mkV4GprSpec]
  simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  refine sepExists_elim fun failed => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
    (⌜failed = false⌝ ∗ _)) ?_
  refine pure_sepConj_elim_left fun hr0 => pure_sepConj_elim_left fun hfailed => ?_
  subst hfailed
  simp only [Bool.false_eq_true, ↓reduceIte] at hr0
  prog_steps_block
  rw [halloc]
  have hforget16 : ptsTo (ab 0) .full (leBytes64 selfPtr ++ leBytes64 (pl.atomAddr nonZeroU8FmtAtom.id)) ⊢
      |==> ptsToUninit (ab 0) 16 := by
    simpa using ptsTo_uninit_of_full (ab 0) (leBytes64 selfPtr ++ leBytes64 (pl.atomAddr nonZeroU8FmtAtom.id))
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo (ab 0) .full (leBytes64 selfPtr ++ leBytes64 (pl.atomAddr nonZeroU8FmtAtom.id)) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hforget16) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
  dsimp only [matchGprList]
  have h1 : ptsToUninit (ab 0) 16 ⊢ (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp) :=
    pure_sepConj_intro_left hab16 (by rw [sepConj_emp]; exact Entails.rfl)
  refine Entails.trans ?_ (sepConj_mono h1
    (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left hr0 Entails.rfl))))
  sep_cancel

end LibsignalBinary.Proofs.Cli.LinkExtProtocol2b
