/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Core
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ErrorFmt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt4a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol2b1 -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5SpqrErrorFmtDecomp
import LibsignalBinary.Proofs.Common.RflKernel
import LibsignalBinary.Proofs.Cli.AutoCliTransfer
import LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt4b
import LibsignalBinary.Proofs.Cli.LinkExtProtocol3b1

/-!
# Bounded & Direct `<spqr::Error as Display>::fmt` Proofs (`Cli.LinkExtProtocol3b`)

Proves `<spqr::Error as Display>::fmt` (`spqrErrorFmtSym`) in two modes for
`alloc::fmt::format::format_inner`:
1. `bfmt_spqr_error_non_param_ok`: all 15 non-`invalidParams` `spqr::Error` variants on any
   `BoundedFmtVtable` with `71 ≤ rem` (max total formatted output across all 15 variants is `71` B);
2. `direct_spqr_error_invalid_params_ok`: the `.invalidParams msg` variant on any non-failing
   `preRecv → midRecv → postRecv` state triple for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtProtocol3b

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk CodeAtomLoaded Dfrac Entails MachineRegs RODataAtomLoaded Reaches
  SepPersistent SepProp StackBelow affine_elim emp emp_sepConj pers_dup ptsTo ptsToU8
  ptsToU32 ptsToU64 ptsTo_append pure_sepConj_elim_left
  pure_sepConj_intro_left regsOwn roDataAtomLoaded_extract_slice sepConj_assoc
  sepConj_elim_left sepConj_elim_right sepConj_mono_left sepConj_mono_right
  sepExists_elim sepExists_intro
)
open AtomSep.ABI.V2 (AtomVeneersLoaded FnSpecAt atomVeneersLoaded_of_relocs)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement ObjDataAtom)
open ProofLib.V4 (AllocaId CallConv SymId V4CallSpec Val)
open ProofLib.Arm64.V4 (
  Arm64AbiLowerSoundTermNoTpidrWith Arm64EnvCtx Arm64Loc FrameChunksAbLayout
  aapcs64CallConv arm64V4Arch
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_gpr fnSpecAt_of_abiCallOk_gpr
)
open ProofLib.Core.V5 (MidProg progArch)
open VerifiedLibraries.RustStd (
  defaultFmtFlags formatterBytes formatterBytes_length formatterBytes_take16
)
open CryptoVerification.LibsignalSpqrV1 (Error)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PanicHookLoadedCtx PanicHookPlacement)
open LibsignalBinary.Proofs.Protocol.Placement2 (displayStrSym)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrErrorOwn spqrErrorFmtSym spqrErrorTag)
open LibsignalBinary.Proofs.Spqr.ErrorFmt (
  SpqrErrorFmtCodeCtx SpqrErrorFmtPlacement displayRefStrAtom displayRefU32Atom displayRefU64Atom
  encErrRefFmtAtom litEncErr litEpochRange litInvalidParams litKeyJump0 litKeyJump1 litKeyReq
  litKeyTrimmed litSendDec0 litSendDec1 litSerErr serErrRefFmtAtom spqrErrorFmtAtom
  spqrErrorFmtJtAtom
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookBase (PanicHookExtraCtx PanicHookExtraPlacement)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt2 (BoundedFmtVtable bfmtArgSpec)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt4a (
  bfmt_write1_ok fmtStepArgSpec fmtStepWsSpec fmtWriteTpl1CustomSpec fmt_write_tpl1_custom_ok
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt4b (bfmt_write2_ok fmtWriteTpl2BoundedSpec)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2b1 (
  directFmtArgSpec directWriteStrSpec direct_handshake_ref_str_display_ok
  handshakeRefStrDisplayAtom runtimeFormatterPadAtom runtimeStrDisplayAtom
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol3b1 (
  bfmt_err_stk bfmt_spqr_error_0_ok display_ref_u32_bfmt_ok display_ref_u64_bfmt_ok
  encoding_error_ref_fmt_bfmt_ok extract1_of_getElem1 extract2_concat mk_non_param_err_own
  nat_max_eq nonParamBucket ptsTo_pair32 ptsTo_pair64 ptsTo_split_extract self_off_bound
  serialize_error_ref_fmt_bfmt_ok
)
open LibsignalBinary.Generated.Spqr (
  str1_1_offafdAtom str1_1_offb1aAtom str1_1_offb2dAtom str1_1_offb3fAtom
  str1_1_offb51Atom str1_1_offb61Atom str1_1_offb7bAtom str1_1_offba0Atom
)
open GeneratedLean.VDec.CliV5SpqrErrorFmtDecomp (
  cliSpqrErrorFmt_atom_ok cliSpqrErrorFmt_cc cliSpqrErrorFmt_ccTable cliSpqrErrorFmt_hints
  cliSpqrErrorFmt_l1 cliSpqrErrorFmt_no_tpidr
)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open LibsignalBinary.Proofs.Cli.AutoCliTransfer (
  PlRemap ctx_codeAtomLoaded_of_checkTwin abiCallOk_of_twin_entry
)

/-! ## 0. Shared V5 Lowering & Memory Helpers for `spqr::Error::fmt` -/

private def spqrErrSymAddr (pl : LinkPlacement) (s : SymId) : BitVec 64 :=
  if s == 3 then
    pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_str"
  else if s == 6 then
    pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write"
  else
    match cliSpqrErrorFmt_hints.syms.find? (fun d => d.sym == s) with
    | some d => pl.resolveTarget d.target d.addend
    | none =>
      match cliSpqrErrorFmt_hints.dataRefs.find? (fun d => d.sym == s) with
      | some d => pl.resolveTarget d.target d.addend
      | none => pl.atomAddr spqrErrorFmtAtom.id

private theorem resolveTarget_atom_zero (pl : LinkPlacement) (id : AtomId) :
    pl.resolveTarget (.atom id 0) 0 = pl.atomAddr id := by
  simp [LinkPlacement.resolveTarget, BitVec.add_zero]

private theorem resolveTarget_sym_zero (pl : LinkPlacement) (name : String) :
    pl.resolveTarget (.sym name false) 0 = pl.symAddr name := by
  simp [LinkPlacement.resolveTarget, BitVec.add_zero]

private theorem spqrErrorFmt_veneers_ok {pl : LinkPlacement} (hpl : SpqrErrorFmtPlacement pl) :
    emp ⊢ AtomVeneersLoaded spqrErrorFmtAtom pl := by
  refine atomVeneersLoaded_of_relocs (by
    intro r hr hbr
    have hmem : r.offset ∈ ([0x44, 0x70, 0xa8, 0xe0, 0x10c, 0x148, 0x174, 0x194,
        0x1b4, 0x1d4, 0x1f4, 0x220, 0x268, 0x2a0, 0x2d8, 0x304] : List Nat) := by
      have hall : spqrErrorFmtAtom.relocs.all (fun r =>
          !(r.kind == .call26 || r.kind == .jump26) ||
          r.offset ∈ ([0x44, 0x70, 0xa8, 0xe0, 0x10c, 0x148, 0x174, 0x194,
            0x1b4, 0x1d4, 0x1f4, 0x220, 0x268, 0x2a0, 0x2d8, 0x304] : List Nat)) = true := by
        decide
      have h1 := List.all_eq_true.mp hall r hr
      rcases hbr with hk | hk <;> rw [hk] at h1 <;> simpa using h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
    · exact hpl.ven_err_44
    · exact hpl.ven_err_70
    · exact hpl.ven_err_a8
    · exact hpl.ven_err_e0
    · exact hpl.ven_err_10c
    · exact hpl.ven_err_148
    · exact hpl.ven_err_174
    · exact hpl.ven_err_194
    · exact hpl.ven_err_1b4
    · exact hpl.ven_err_1d4
    · exact hpl.ven_err_1f4
    · exact hpl.ven_err_220
    · exact hpl.ven_err_268
    · exact hpl.ven_err_2a0
    · exact hpl.ven_err_2d8
    · exact hpl.ven_err_304)

private theorem cliSpqrErrorFmt_syms_ok (pl : LinkPlacement) :
    ∀ desc ∈ cliSpqrErrorFmt_hints.syms,
      spqrErrSymAddr pl desc.sym = pl.resolveTarget desc.target desc.addend := by
  intro desc hmem
  simp only [cliSpqrErrorFmt_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem spqrErr_jt_addr (pl : LinkPlacement) (b : BitVec 8) :
    pl.atomAddr spqrErrorFmtJtAtom.id + BitVec.ofNat 64 b.toNat =
      spqrErrSymAddr pl 0 + BitVec.zeroExtend 64 b := by
  change pl.atomAddr spqrErrorFmtJtAtom.id + BitVec.ofNat 64 b.toNat =
    pl.resolveTarget (.atom spqrErrorFmtJtAtom.id 0) 0 + BitVec.zeroExtend 64 b
  rw [resolveTarget_atom_zero]
  congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]

private def spqrErrJtByte : Error → BitVec 8
  | .stateDecode => 0#8
  | .notImplemented => 108#8
  | .msgDecode => 76#8
  | .macVerifyFailed => 92#8
  | .epochOutOfRange _ => 36#8
  | .encodingDecoding => 116#8
  | .serialization => 148#8
  | .versionMismatch => 100#8
  | .minimumVersion => 176#8
  | .keyJump _ _ => 58#8
  | .keyTrimmed _ => 162#8
  | .keyAlreadyRequested _ => 22#8
  | .erroneousDataReceived => 50#8
  | .sendKeyEpochDecreased _ _ => 130#8
  | .invalidParams _ => 8#8
  | .chainNotAvailable => 84#8

private theorem spqrErr_jt_take_eq (err : Error) :
    (spqrErrorFmtJtAtom.bytes.drop (spqrErrorTag err).toNat).take 1 = [spqrErrJtByte err] := by
  cases err <;> dsimp only [spqrErrorTag, spqrErrJtByte] <;> decide

private theorem spqrErr_jt_byte_extract {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hjt : ctx ⊢ RODataAtomLoaded spqrErrorFmtJtAtom pl) (err : Error) :
    ctx ⊢ ptsTo (spqrErrSymAddr pl 0 + BitVec.zeroExtend 64 (spqrErrorTag err)) .discarded
      [spqrErrJtByte err] := by
  rw [← spqrErr_jt_addr pl (spqrErrorTag err)]
  have hsub : (spqrErrorTag err).toNat + 1 ≤ spqrErrorFmtJtAtom.size := by
    cases err <;> dsimp only [spqrErrorTag] <;> decide
  refine hjt.trans ?_
  rw [← spqrErr_jt_take_eq err]
  exact roDataAtomLoaded_extract_slice hsub

private def spqrErrEntrySym : SymId := 99

private def spqrErrProg : MidProg :=
  MidProg.empty.add spqrErrEntrySym
    { fn := cliSpqrErrorFmt_l1
      cc := 0
      abPred := FrameChunksAbLayout cliSpqrErrorFmt_hints.frameSize cliSpqrErrorFmt_hints.chunks }

private theorem spqrErr_linked_fmtWrite {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (maxCalleeStack : Nat)
    (fwCalls : V4CallSpec SepProp → Prop)
    (hpl : SpqrErrorFmtPlacement pl)
    (hctx : ctx ⊢ SpqrErrorFmtCodeCtx pl)
    (hFwCalls : ∀ (spec : V4CallSpec SepProp),
      fwCalls spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write")
        (ProofLib.Arm64.V4.V4CallSpec.toCallSpec
          (AtomSep.ABI.V2.CallSig.c 4 1 maxCalleeStack .sysv) spec)) :
    let ext : Arm64EnvCtx :=
      { symAddr := spqrErrSymAddr pl
        calls := fun s cc sp => s = 6 ∧ cc = 2 ∧ fwCalls sp
        callsInd := fun _ _ _ => False
        callConvs := cliSpqrErrorFmt_ccTable }
    let stackOf : SymId → Nat := fun s =>
      if s == spqrErrEntrySym then 80 + maxCalleeStack
      else if s == 3 then 0
      else maxCalleeStack
    Arm64ProgLinked onExit ctx spqrErrProg ext stackOf .sysv := by
  intro ext stackOf
  have hcode : ctx ⊢ CodeAtomLoaded spqrErrorFmtAtom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hVen : ctx ⊢ AtomVeneersLoaded spqrErrorFmtAtom pl :=
    Entails.trans (affine_elim ctx) (spqrErrorFmt_veneers_ok hpl)
  have hNoJmp6 : ProofLib.Arm64.V4.arm64CalleeHasJump26 spqrErrorFmtAtom
      { sym := 6, target := .sym "_RNvNtCs2kXltWtc1W_4core3fmt5write" false, addend := 0,
        ccId := 2, stackNeed := 0, flavor := .sysv } = false := by decide
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    intro s cId c sig sp hcall hcc hsig
    rcases hcall with ⟨rfl, rfl, hfw⟩
    have hlu : cliSpqrErrorFmt_ccTable.lookup 2 = some (aapcs64CallConv 4 1 0 0 false) := by decide
    have hc : c = aapcs64CallConv 4 1 0 0 false := Option.some.inj (hcc.symm.trans hlu)
    subst hc
    dsimp only [stackOf, spqrErrEntrySym] at hsig
    simp only [beq_iff_eq, show ¬(6 = 99) by decide, show ¬(6 = 3) by decide, ↓reduceIte] at hsig
    rw [ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 4 1 maxCalleeStack .sysv
      (by decide) (by decide)] at hsig
    injection hsig with hsig; subst hsig
    exact hFwCalls sp hfw
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (cc := cliSpqrErrorFmt_cc)
    (show cliSpqrErrorFmt_ccTable.lookup 0 = some cliSpqrErrorFmt_cc by decide) ?_
  intro envCtx hSym hInd _ hCalls
  refine ProofLib.Arm64.V4.arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit spqrErrorFmtAtom pl ctx
    cliSpqrErrorFmt_ccTable cliSpqrErrorFmt_cc cliSpqrErrorFmt_hints cliSpqrErrorFmt_l1 envCtx
    maxCalleeStack (fun d => stackOf d.sym)
    rfl (fun _ h => h) hcode hVen cliSpqrErrorFmt_atom_ok cliSpqrErrorFmt_no_tpidr
    (fun d hd => by
      simp only [cliSpqrErrorFmt_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · change 0 ≤ maxCalleeStack; omega
      · exact Nat.le_refl _)
    (fun desc calleeCc sig spec hmem hLk hSig hCall => by
      simp only [cliSpqrErrorFmt_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · refine ⟨rfl, ?_⟩
        rw [resolveTarget_sym_zero]
        exact hCalls 3 1 calleeCc sig spec hLk hSig hCall
      · refine ⟨rfl, ?_⟩
        rw [resolveTarget_sym_zero]
        exact hCalls 6 2 calleeCc sig spec hLk hSig hCall)
    (hDataRefs := fun desc hmem => by
      simp only [cliSpqrErrorFmt_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl
      rw [hSym]; dsimp only [ext, spqrErrSymAddr]; exact BitVec.add_zero _)
    (hSyms := fun desc hmem => by rw [hSym]; exact cliSpqrErrorFmt_syms_ok pl desc hmem)
    (hTailTop := Or.inr (Or.inr fun d hd hJmp _ => by
      simp only [cliSpqrErrorFmt_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · change 0 ≤ 16; decide
      · rw [hNoJmp6] at hJmp; cases hJmp))

private theorem spqrErr_ab0_bounds {ab : AllocaId → BitVec 64}
    (hLay : FrameChunksAbLayout cliSpqrErrorFmt_hints.frameSize cliSpqrErrorFmt_hints.chunks ab)
    (hBd : (ab 0).toNat + 64 ≤ 2 ^ 64) :
    (ab 0 + 16#64).toNat % 8 = 0 ∧
    (ab 0 + 48#64).toNat % 8 = 0 ∧
    (ab 0 + 8#64).toNat + 8 ≤ 2 ^ 64 ∧
    (ab 0 + 16#64).toNat + 32 ≤ 2 ^ 64 ∧
    (ab 0 + 48#64).toNat + 8 ≤ 2 ^ 64 ∧
    (ab 0 + 48#64).toNat + 16 ≤ 2 ^ 64 := by
  rcases hLay with ⟨sp0, hAl, rfl⟩
  have hab : ProofLib.Arm64.V4.frameChunksAb sp0 cliSpqrErrorFmt_hints.frameSize
      cliSpqrErrorFmt_hints.chunks 0 = sp0 - 80#64 := by
    change sp0 + BitVec.ofInt 64 (-80) = sp0 - 80#64
    bv_omega
  rw [hab] at hBd ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

private theorem ptsTo_formatterBytes_split (fmtPtr dataPtr vtablePtr : BitVec 64)
    (fl : BitVec 32) (w p : BitVec 16) :
    ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr fl w p) =
      (ptsTo fmtPtr .full (leBytes64 dataPtr) ∗
       ptsTo (fmtPtr + 8#64) .full (leBytes64 vtablePtr) ∗
       ptsTo (fmtPtr + 16#64) .full ((formatterBytes dataPtr vtablePtr fl w p).drop 16)) := by
  have hlen : (formatterBytes dataPtr vtablePtr fl w p).length = 24 := formatterBytes_length ..
  conv_lhs => rw [← List.take_append_drop 16 (formatterBytes dataPtr vtablePtr fl w p)]
  rw [formatterBytes_take16, ptsTo_append (by simp [leBytes64, hlen])]
  have h16 : (leBytes64 dataPtr ++ leBytes64 vtablePtr).length = 16 := by simp [leBytes64]
  rw [h16, ptsTo_append (by simp [leBytes64])]
  simp [leBytes64, sepConj_assoc]

private theorem ptsTo_pair64_eq (p : BitVec 64) (dq : Dfrac) (v0 v1 : BitVec 64) :
    ptsTo p dq (leBytes64 v0 ++ leBytes64 v1) =
      (ptsTo p dq (leBytes64 v0) ∗ ptsTo (p + 8#64) dq (leBytes64 v1)) := by
  rw [ptsTo_append (by simp [leBytes64])]; rfl

private theorem ptsTo_quad64_eq (p v0 v1 v2 v3 : BitVec 64) :
    ptsTo p .full (leBytes64 v0 ++ leBytes64 v1 ++ (leBytes64 v2 ++ leBytes64 v3)) =
      (ptsTo p .full (leBytes64 v0) ∗ ptsTo (p + 8#64) .full (leBytes64 v1) ∗
       ptsTo (p + 16#64) .full (leBytes64 v2) ∗ ptsTo (p + 24#64) .full (leBytes64 v3)) := by
  rw [ptsTo_append (by simp [leBytes64]), ptsTo_pair64_eq _ .full, ptsTo_pair64_eq _ .full]
  have h16 : (leBytes64 v0 ++ leBytes64 v1).length = 16 := by simp [leBytes64]
  rw [h16, show p + 16#64 + 8#64 = p + 24#64 by bv_omega, sepConj_assoc]

private theorem ptsTo_cons_split (ptr : BitVec 64) (dq : Dfrac) (b0 : BitVec 8) (tl : List (BitVec 8))
    (hlen : tl.length + 1 ≤ 2 ^ 64) :
    ptsTo ptr dq (b0 :: tl) = (ptsTo ptr dq [b0] ∗ ptsTo (ptr + 1#64) dq tl) := by
  have h := ptsTo_append (addr := ptr) (dq := dq) (bs1 := [b0]) (bs2 := tl) (by simp; omega)
  simpa using h

private theorem progArch_symAddr_eq {onExit : ProcessOutcome → Prop} (ext : Arm64EnvCtx) (s : SymId) :
    (progArch arm64V4Arch .erased spqrErrProg ext { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr ext s =
      ext.symAddr s := rfl

private theorem val_encodeLE_w64 (x : BitVec 64) :
    ProofLib.V4.Val.encodeLE .w64 (.int .w64 x) = leBytes64 x := rfl

private theorem bv64_64_sub16 (a : BitVec 64) : a + 64#64 - 16#64 = a + 48#64 := by bv_omega
private theorem bv64_64_add_neg16 (a : BitVec 64) :
    a + 64#64 + 18446744073709551600#64 = a + 48#64 := by bv_omega
private theorem bv64_48_add8 (a : BitVec 64) : a + 48#64 + 8#64 = a + 56#64 := by bv_omega
private theorem bv64_16_add8 (a : BitVec 64) : a + 16#64 + 8#64 = a + 24#64 := by bv_omega
private theorem bv64_24_add8 (a : BitVec 64) : a + 24#64 + 8#64 = a + 32#64 := by bv_omega
private theorem bv64_8_add8 (a : BitVec 64) : a + 8#64 + 8#64 = a + 16#64 := by bv_omega

private def mkFw1V4 (argRes preRecv postRecv : SepProp) (lit0 : List (BitVec 8))
    (dataPtr vtablePtr tplPtr argsPtr valPtr fmtFn : BitVec 64) : V4CallSpec SepProp :=
  mkV4GprSpec 2 4 1
    (fun xs => match xs with
      | [a0, a1, a2, a3] =>
        ⌜a0 = dataPtr ∧ a1 = vtablePtr ∧ a2 = tplPtr ∧ a3 = argsPtr ∧
          1 ≤ lit0.length ∧ lit0.length < 128 ∧ argsPtr.toNat % 8 = 0⌝ ∗
        ptsTo argsPtr .full (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ argRes ∗ preRecv
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] =>
        ptsTo argsPtr .full (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ argRes ∗
        ⌜r0.truncate 32 = 0#32⌝ ∗ postRecv
      | _ => ⌜False⌝)

private def mkFw2V4 {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : BoundedFmtVtable onExit ctx) (b0 b1 : Nat) (argRes0 argRes1 : SepProp)
    (lit0 lit1 lit2 : List (BitVec 8))
    (dataPtr tplPtr argsPtr valPtr0 fmtFn0 valPtr1 fmtFn1 : BitVec 64) (rem : Nat) :
    V4CallSpec SepProp :=
  mkV4GprSpec 2 4 1
    (fun xs => match xs with
      | [a0, a1, a2, a3] =>
        ⌜a0 = dataPtr ∧ a1 = vt.vtablePtr ∧ a2 = tplPtr ∧ a3 = argsPtr ∧
          1 ≤ lit0.length ∧ lit0.length < 128 ∧ 1 ≤ lit1.length ∧ lit1.length < 128 ∧
          lit2.length < 128 ∧ argsPtr.toNat % 8 = 0 ∧ argsPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
        ptsTo argsPtr .full
          (leBytes64 valPtr0 ++ leBytes64 fmtFn0 ++ (leBytes64 valPtr1 ++ leBytes64 fmtFn1)) ∗
        argRes0 ∗ argRes1 ∗ vt.recv dataPtr rem
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] =>
        ptsTo argsPtr .full
          (leBytes64 valPtr0 ++ leBytes64 fmtFn0 ++ (leBytes64 valPtr1 ++ leBytes64 fmtFn1)) ∗
        argRes0 ∗ argRes1 ∗ ⌜r0.truncate 32 = 0#32⌝ ∗
        vt.recv dataPtr (rem - (lit0.length + b0 + lit1.length + b1 + lit2.length))
      | _ => ⌜False⌝)

private theorem alloca64_dup_bound (ab : AllocaId → BitVec 64) :
    ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic [{ size := 64, align := 16 }] ab ⊢
      ⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗
      ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic [{ size := 64, align := 16 }] ab := by
  rw [ProofLib.Arm64.V5.midAllocaRes_arm64_eq, ProofLib.Arm64.V4.allocaRes_singleton]
  exact pure_sepConj_elim_left fun h =>
    pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)

/-! ## 1. Bounded `<spqr::Error as Display>::fmt` (Buckets 1 & 2, and Combined 15-Variant Export) -/

set_option hygiene false in
local macro "bfmt_err_fmt1_v5" errTerm:term:max tagIdx:term:max tgtBlk:term:max
    strAtom:ident lit0:ident argStack:term:max argBud:term:max
    argResFn:term:max cbAtom:ident cbOkFn:term:max hspBs:term:max : tactic =>
  `(tactic| {
    have hro : ctx ⊢ RODataAtomLoaded $strAtom pl :=
      Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
    have ⟨hlit1, hlit2⟩ : 1 ≤ List.length $lit0 ∧ List.length $lit0 < 128 := by decide
    have htot_le : List.length $lit0 + $argBud ≤ 71 := by decide
    have hstk : 112 + Nat.max $argStack vt.stackNeed ≤ 368 + vt.stackNeed := by
      simp only [nat_max_eq]; omega
    let fwCalls : V4CallSpec SepProp → Prop := fun sp =>
      ∃ (argsPtr valPtr : BitVec 64),
        argsPtr.toNat % 8 = 0 ∧ valPtr.toNat + 8 ≤ 2 ^ 64 ∧ selfPtr.toNat + 24 ≤ 2 ^ 64 ∧
        sp = mkFw1V4 ($argResFn valPtr) (vt.recv dataPtr rem)
          (vt.recv dataPtr (rem - (List.length $lit0 + $argBud)))
          $lit0 dataPtr vt.vtablePtr (pl.atomAddr (ObjDataAtom.id $strAtom)) argsPtr valPtr
          (pl.atomAddr (CodeAtom.id $cbAtom))
    let ext : Arm64EnvCtx :=
      { symAddr := spqrErrSymAddr pl
        calls := fun s cc sp => s = 6 ∧ cc = 2 ∧ fwCalls sp
        callsInd := fun _ _ _ => False
        callConvs := cliSpqrErrorFmt_ccTable }
    let stackOf : SymId → Nat := fun s =>
      if s == spqrErrEntrySym then 80 + (368 + vt.stackNeed)
      else if s == 3 then 0
      else 368 + vt.stackNeed
    have hLinked : Arm64ProgLinked onExit ctx spqrErrProg ext stackOf .sysv :=
      spqrErr_linked_fmtWrite (368 + vt.stackNeed) fwCalls hpl hctx (fun spec hfw => by
        rcases hfw with ⟨argsPtr, valPtr, hargsAl, hvalBd, hself24, rfl⟩
        have hbd4 : (selfPtr + 4#64).toNat + 4 ≤ 2 ^ 64 := self_off_bound hself24
        have hbd8 : (selfPtr + 8#64).toNat + 8 ≤ 2 ^ 64 := self_off_bound hself24
        exact fnSpecAt_of_abiCallOk_gpr (nArgs := 4) (nRets := 1) hstk
          (fun _ => by dsimp [fmtWriteTpl1CustomSpec]; exact Entails.rfl)
          (fun _ _ => by dsimp [fmtWriteTpl1CustomSpec]; exact Entails.rfl)
          (bfmt_write1_ok vt $argStack $argBud ($argResFn valPtr) $strAtom $lit0
            dataPtr argsPtr valPtr (pl.atomAddr (CodeAtom.id $cbAtom)) .full rem (by omega)
            rfl rfl (by decide) hro hplPh hctxPh
            (fun fmtPtr0 hfAl hfBd => $cbOkFn valPtr hvalBd fmtPtr0 hfAl hfBd)))
    refine abiCallOk_of_wpProgCall_gpr (sym := spqrErrEntrySym) (ccId := 0) (nArgs := 2) (nRets := 1)
      (tp := 0#64) hLinked rfl (by dsimp [stackOf, bfmtArgSpec]; omega)
      (fun xs => match xs with
        | [a0, a1] =>
          ⌜a0 = selfPtr ∧ a1 = fmtPtr⌝ ∗ SpqrErrorOwn selfPtr dq $errTerm ∗
          ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
          vt.recv dataPtr rem
        | _ => ⌜False⌝)
      (fun _ rs => match rs with
        | [r0] =>
          SpqrErrorOwn selfPtr dq $errTerm ∗
          ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
          ⌜r0.truncate 32 = 0#32⌝ ∗ vt.recv dataPtr (rem - 71)
        | _ => ⌜False⌝)
      (fun _ => by dsimp [bfmtArgSpec]; exact Entails.rfl)
      (fun _ _ => by dsimp [bfmtArgSpec]; exact Entails.rfl) ?_
    intro xs hlen
    rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hlen
    dsimp only
    have hjtS := spqrErr_jt_byte_extract hjt $errTerm
    refine Entails.trans (sepConj_mono_left _ hjtS) ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜x0 = selfPtr ∧ x1 = fmtPtr⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨hx0, hx1⟩ => ?_; subst x0 x1
    dsimp only [SpqrErrorOwn]
    simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
    refine sepExists_elim fun bs => ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜selfPtr.toNat + 24 ≤ 2 ^ 64 ∧ Spqr.Defs.SpqrErrorBytesMatch bs $errTerm⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨hself24, hm⟩ => ?_
    have hlen24 : bs.length = 24 := hm.1
    have htag0 : bs[0]? = some (spqrErrorTag $errTerm) := hm.2.1
    have hbs_cons : bs = spqrErrorTag $errTerm :: bs.drop 1 := by
      rcases bs with _ | ⟨b0, tl⟩ <;> simp at hlen24 htag0; subst htag0; rfl
    prog_inline; intro ab hLay
    sep_rw [alloca64_dup_bound ab]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hAbBd => ?_
    have ⟨harg_al, _, _, _, href48_bd, _⟩ := spqrErr_ab0_bounds hLay hAbBd
    prog_alloca_split (ab 0) into [8, 8, 8, 8, 8, 8, 8, 8]
    have hconsSplit := ptsTo_cons_split selfPtr dq (spqrErrorTag $errTerm) (bs.drop 1) (by simp [hlen24])
    rw [hbs_cons, hconsSplit, ptsTo_formatterBytes_split]
    dsimp only [spqrErrorTag, spqrErrJtByte]
    prog_enter
    prog_steps
    apply ProofLib.Core.V5.wpTerm_switch_erased
      (A := progArch arm64V4Arch .erased spqrErrProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
      (idx := $tagIdx) (tgt := $tgtBlk) (argVars := [74, 73, 72])
      (vals := [.int .w64 selfPtr, .int .w64 fmtPtr, .int .w64 (ab 0 + 64#64)])
      rfl (by decide) rfl
    change (_ ⊢ _)
    sep_rw [Entails.of_eq hconsSplit.symm]
    rw [← hbs_cons]
    have hsp_bs : ptsTo selfPtr dq bs = _ := $hspBs
    rw [hsp_bs]
    prog_steps
    simp only [progArch_symAddr_eq, val_encodeLE_w64]
    dsimp only [ext]
    simp only [
      show spqrErrSymAddr pl 7 = pl.atomAddr displayRefU32Atom.id from by
        change pl.resolveTarget (.atom displayRefU32Atom.id 0) 0 = _; exact resolveTarget_atom_zero ..,
      show spqrErrSymAddr pl 8 = pl.atomAddr str1_1_offb61Atom.id from by
        change pl.resolveTarget (.atom str1_1_offb61Atom.id 0) 0 = _; exact resolveTarget_atom_zero ..,
      show spqrErrSymAddr pl 9 = pl.atomAddr displayRefU64Atom.id from by
        change pl.resolveTarget (.atom displayRefU64Atom.id 0) 0 = _; exact resolveTarget_atom_zero ..,
      show spqrErrSymAddr pl 10 = pl.atomAddr str1_1_offafdAtom.id from by
        change pl.resolveTarget (.atom str1_1_offafdAtom.id 0) 0 = _; exact resolveTarget_atom_zero ..,
      show spqrErrSymAddr pl 18 = pl.atomAddr encErrRefFmtAtom.id from by
        change pl.resolveTarget (.atom encErrRefFmtAtom.id 0) 0 = _; exact resolveTarget_atom_zero ..,
      show spqrErrSymAddr pl 19 = pl.atomAddr str1_1_offb1aAtom.id from by
        change pl.resolveTarget (.atom str1_1_offb1aAtom.id 0) 0 = _; exact resolveTarget_atom_zero ..,
      show spqrErrSymAddr pl 21 = pl.atomAddr serErrRefFmtAtom.id from by
        change pl.resolveTarget (.atom serErrRefFmtAtom.id 0) 0 = _; exact resolveTarget_atom_zero ..,
      show spqrErrSymAddr pl 22 = pl.atomAddr str1_1_offb2dAtom.id from by
        change pl.resolveTarget (.atom str1_1_offb2dAtom.id 0) 0 = _; exact resolveTarget_atom_zero ..,
      show spqrErrSymAddr pl 23 = pl.atomAddr str1_1_offb51Atom.id from by
        change pl.resolveTarget (.atom str1_1_offb51Atom.id 0) 0 = _; exact resolveTarget_atom_zero ..]
    have hpair16 := ptsTo_pair64_eq (ab 0 + 16#64) .full (ab 0 + 48#64) (pl.atomAddr (CodeAtom.id $cbAtom))
    rw [bv64_16_add8] at hpair16
    sep_rw [Entails.of_eq hpair16.symm]
    have hfwCall : ext.calls 6 2 (mkFw1V4 ($argResFn (ab 0 + 48#64)) (vt.recv dataPtr rem)
        (vt.recv dataPtr (rem - (List.length $lit0 + $argBud)))
        $lit0 dataPtr vt.vtablePtr (pl.atomAddr (ObjDataAtom.id $strAtom)) (ab 0 + 16#64) (ab 0 + 48#64)
        (pl.atomAddr (CodeAtom.id $cbAtom))) :=
      ⟨rfl, rfl, ab 0 + 16#64, ab 0 + 48#64, harg_al, href48_bd, hself24, rfl⟩
    prog_ext_call! hfwCall => r0
    dsimp only
    sep_rw [Entails.of_eq hpair16]
    rw [← ptsTo_formatterBytes_split]
    sep_rw [Entails.of_eq hsp_bs.symm]
    prog_steps
    prog_reclaim
    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
    have hmono := vt.recv_mono dataPtr (r1 := rem - 71)
      (r2 := rem - (List.length $lit0 + $argBud)) (by omega)
    sep_rw [hmono]
    refine Entails.trans ?_ (sepExists_intro _ bs)
    refine Entails.trans ?_ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨hself24, hm⟩ (Entails.of_eq (AtomSep.sepConj_emp (ptsTo selfPtr dq bs)).symm)))
    sep_cancel })

set_option maxHeartbeats 600000 in
private theorem bfmt_spqr_error_1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vt : BoundedFmtVtable onExit ctx)
    (selfPtr fmtPtr dataPtr : BitVec 64) (dq : Dfrac) (err : Error) (rem : Nat)
    (hrem : 71 ≤ rem)
    (_hfmtAl : fmtPtr.toNat % 8 = 0) (_hfmt24 : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hpl : SpqrErrorFmtPlacement pl) (hplPh : PanicHookPlacement pl)
    (hplEx : PanicHookExtraPlacement pl)
    (hctx : ctx ⊢ SpqrErrorFmtCodeCtx pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl)
    (hctxEx : ctx ⊢ PanicHookExtraCtx pl) (hb : nonParamBucket err = 1) :
    AbiCallOk onExit (pl.atomAddr spqrErrorFmtAtom.id) ctx
      (bfmtArgSpec vt (448 + vt.stackNeed) 71 (SpqrErrorOwn selfPtr dq err)
        selfPtr fmtPtr dataPtr rem) := by
  have hjt : ctx ⊢ RODataAtomLoaded spqrErrorFmtJtAtom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hcode_u32 : ctx ⊢ CodeAtomLoaded displayRefU32Atom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hcode_u64 : ctx ⊢ CodeAtomLoaded displayRefU64Atom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  cases err with
  | keyTrimmed atIdx =>
    bfmt_err_fmt1_v5 (.keyTrimmed atIdx) 10 15 str1_1_offb51Atom litKeyTrimmed
      (32 + Nat.max 160 vt.stackNeed) 10
      (fun vp => ptsToU64 vp .full (selfPtr + 4#64) ∗ ptsToU32 (selfPtr + 4#64) dq atIdx)
      displayRefU32Atom
      (fun vp hvp f0 hfAl hfBd => display_ref_u32_bfmt_ok vt vp (selfPtr + 4#64)
        .full dq atIdx f0 dataPtr (rem - litKeyTrimmed.length) hvp hbd4 hfAl hfBd
        (by change 10 ≤ rem - 13; omega) hcode_u32 hpl.ven_ref_u32 hplPh hplEx hctxPh hctxEx)
      (ptsTo_split_extract 4 4 hlen24 (by decide) hm.2.2 rfl)
  | keyAlreadyRequested atIdx =>
    bfmt_err_fmt1_v5 (.keyAlreadyRequested atIdx) 11 3 str1_1_offb61Atom litKeyReq
      (32 + Nat.max 160 vt.stackNeed) 10
      (fun vp => ptsToU64 vp .full (selfPtr + 4#64) ∗ ptsToU32 (selfPtr + 4#64) dq atIdx)
      displayRefU32Atom
      (fun vp hvp f0 hfAl hfBd => display_ref_u32_bfmt_ok vt vp (selfPtr + 4#64)
        .full dq atIdx f0 dataPtr (rem - litKeyReq.length) hvp hbd4 hfAl hfBd
        (by change 10 ≤ rem - 23; omega) hcode_u32 hpl.ven_ref_u32 hplPh hplEx hctxPh hctxEx)
      (ptsTo_split_extract 4 4 hlen24 (by decide) hm.2.2 rfl)
  | epochOutOfRange ep =>
    bfmt_err_fmt1_v5 (.epochOutOfRange ep) 4 4 str1_1_offafdAtom litEpochRange
      (80 + Nat.max 160 vt.stackNeed) 20
      (fun vp => ptsToU64 vp .full (selfPtr + 8#64) ∗ ptsToU64 (selfPtr + 8#64) dq ep)
      displayRefU64Atom
      (fun vp hvp f0 hfAl hfBd => display_ref_u64_bfmt_ok vt vp (selfPtr + 8#64)
        .full dq ep f0 dataPtr (rem - litEpochRange.length) hvp hbd8 hfAl hfBd
        (by change 20 ≤ rem - 26; omega) hcode_u64 hpl.ven_ref_u64 hplPh hctxPh)
      (ptsTo_split_extract 8 8 hlen24 (by decide) hm.2.2 rfl)
  | encodingDecoding =>
    -- Sub-variant byte at offset 1 is existential inside hm.2.2; unpack inside wpProgCall via
    -- a direct proof below.
    have hro : ctx ⊢ RODataAtomLoaded str1_1_offb1aAtom pl :=
      Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
    have ⟨hlit1, hlit2⟩ : 1 ≤ litEncErr.length ∧ litEncErr.length < 128 := by decide
    have htot_le : litEncErr.length + 55 ≤ 71 := by decide
    have hstk : 112 + Nat.max (160 + vt.stackNeed) vt.stackNeed ≤ 368 + vt.stackNeed := by
      simp only [nat_max_eq]; omega
    let fwCalls : V4CallSpec SepProp → Prop := fun sp =>
      ∃ (argsPtr valPtr : BitVec 64) (sub : BitVec 8),
        argsPtr.toNat % 8 = 0 ∧ valPtr.toNat + 8 ≤ 2 ^ 64 ∧ (selfPtr + 1#64).toNat + 1 ≤ 2 ^ 64 ∧
        sp = mkFw1V4 (ptsToU64 valPtr .full (selfPtr + 1#64) ∗ ptsToU8 (selfPtr + 1#64) dq sub)
          (vt.recv dataPtr rem) (vt.recv dataPtr (rem - (litEncErr.length + 55)))
          litEncErr dataPtr vt.vtablePtr (pl.atomAddr str1_1_offb1aAtom.id) argsPtr valPtr
          (pl.atomAddr encErrRefFmtAtom.id)
    let ext : Arm64EnvCtx :=
      { symAddr := spqrErrSymAddr pl
        calls := fun s cc sp => s = 6 ∧ cc = 2 ∧ fwCalls sp
        callsInd := fun _ _ _ => False
        callConvs := cliSpqrErrorFmt_ccTable }
    let stackOf : SymId → Nat := fun s =>
      if s == spqrErrEntrySym then 80 + (368 + vt.stackNeed)
      else if s == 3 then 0
      else 368 + vt.stackNeed
    have hLinked : Arm64ProgLinked onExit ctx spqrErrProg ext stackOf .sysv :=
      spqrErr_linked_fmtWrite (368 + vt.stackNeed) fwCalls hpl hctx (fun spec hfw => by
        rcases hfw with ⟨argsPtr, valPtr, sub, hargsAl, hvalBd, hbd1, rfl⟩
        exact fnSpecAt_of_abiCallOk_gpr (nArgs := 4) (nRets := 1) hstk
          (fun _ => by dsimp [fmtWriteTpl1CustomSpec]; exact Entails.rfl)
          (fun _ _ => by dsimp [fmtWriteTpl1CustomSpec]; exact Entails.rfl)
          (bfmt_write1_ok vt (160 + vt.stackNeed) 55
            (ptsToU64 valPtr .full (selfPtr + 1#64) ∗ ptsToU8 (selfPtr + 1#64) dq sub)
            str1_1_offb1aAtom litEncErr dataPtr argsPtr valPtr (pl.atomAddr encErrRefFmtAtom.id)
            .full rem (by omega) rfl rfl (by decide) hro hplPh hctxPh
            (fun f0 hfAl hfBd => encoding_error_ref_fmt_bfmt_ok vt valPtr (selfPtr + 1#64)
              .full dq sub f0 dataPtr (rem - litEncErr.length) hvalBd hbd1 hfAl hfBd
              (by change 55 ≤ rem - 16; omega) hpl hplPh hplEx hctx hctxPh hctxEx)))
    refine abiCallOk_of_wpProgCall_gpr (sym := spqrErrEntrySym) (ccId := 0) (nArgs := 2) (nRets := 1)
      (tp := 0#64) hLinked rfl (by dsimp [stackOf, bfmtArgSpec]; omega)
      (fun xs => match xs with
        | [a0, a1] =>
          ⌜a0 = selfPtr ∧ a1 = fmtPtr⌝ ∗ SpqrErrorOwn selfPtr dq .encodingDecoding ∗
          ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
          vt.recv dataPtr rem
        | _ => ⌜False⌝)
      (fun _ rs => match rs with
        | [r0] =>
          SpqrErrorOwn selfPtr dq .encodingDecoding ∗
          ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
          ⌜r0.truncate 32 = 0#32⌝ ∗ vt.recv dataPtr (rem - 71)
        | _ => ⌜False⌝)
      (fun _ => by dsimp [bfmtArgSpec]; exact Entails.rfl)
      (fun _ _ => by dsimp [bfmtArgSpec]; exact Entails.rfl) ?_
    intro xs hlen
    rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hlen
    dsimp only
    have hjtS := spqrErr_jt_byte_extract hjt .encodingDecoding
    refine Entails.trans (sepConj_mono_left _ hjtS) ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜x0 = selfPtr ∧ x1 = fmtPtr⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨hx0, hx1⟩ => ?_; subst x0 x1
    dsimp only [SpqrErrorOwn]
    simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
    refine sepExists_elim fun bs => ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜selfPtr.toNat + 24 ≤ 2 ^ 64 ∧ Spqr.Defs.SpqrErrorBytesMatch bs .encodingDecoding⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨hself24, hm⟩ => ?_
    have hlen24 : bs.length = 24 := hm.1
    have htag0 : bs[0]? = some (spqrErrorTag .encodingDecoding) := hm.2.1
    have hbs_cons : bs = spqrErrorTag .encodingDecoding :: bs.drop 1 := by
      rcases bs with _ | ⟨b0, tl⟩ <;> simp at hlen24 htag0; subst htag0; rfl
    rcases hm.2.2 with ⟨sub, _hsub_le, hsub_at1⟩
    have hbd1 : (selfPtr + 1#64).toNat + 1 ≤ 2 ^ 64 := self_off_bound hself24
    prog_inline; intro ab hLay
    sep_rw [alloca64_dup_bound ab]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hAbBd => ?_
    have ⟨harg_al, _, _, _, href48_bd, _⟩ := spqrErr_ab0_bounds hLay hAbBd
    prog_alloca_split (ab 0) into [8, 8, 8, 8, 8, 8, 8, 8]
    have hconsSplit := ptsTo_cons_split selfPtr dq (spqrErrorTag .encodingDecoding) (bs.drop 1) (by simp [hlen24])
    rw [hbs_cons, hconsSplit, ptsTo_formatterBytes_split]
    dsimp only [spqrErrorTag, spqrErrJtByte]
    prog_enter; prog_steps
    apply ProofLib.Core.V5.wpTerm_switch_erased
      (A := progArch arm64V4Arch .erased spqrErrProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
      (idx := 5) (tgt := 12) (argVars := [74, 73, 72])
      (vals := [.int .w64 selfPtr, .int .w64 fmtPtr, .int .w64 (ab 0 + 64#64)])
      rfl (by decide) rfl
    change (_ ⊢ _)
    sep_rw [Entails.of_eq hconsSplit.symm]
    rw [← hbs_cons]
    have hsp_bs := ptsTo_split_extract (ptr := selfPtr) (dq := dq) 1 1 hlen24 (by decide)
      (extract1_of_getElem1 hlen24 hsub_at1) rfl
    rw [hsp_bs]
    prog_steps
    simp only [progArch_symAddr_eq, val_encodeLE_w64]
    dsimp only [ext]
    simp only [
      show spqrErrSymAddr pl 18 = pl.atomAddr encErrRefFmtAtom.id from by
        change pl.resolveTarget (.atom encErrRefFmtAtom.id 0) 0 = _; exact resolveTarget_atom_zero ..,
      show spqrErrSymAddr pl 19 = pl.atomAddr str1_1_offb1aAtom.id from by
        change pl.resolveTarget (.atom str1_1_offb1aAtom.id 0) 0 = _; exact resolveTarget_atom_zero ..]
    have hpair16 := ptsTo_pair64_eq (ab 0 + 16#64) .full (ab 0 + 48#64) (pl.atomAddr encErrRefFmtAtom.id)
    rw [bv64_16_add8] at hpair16
    sep_rw [Entails.of_eq hpair16.symm]
    have hfwCall : ext.calls 6 2 (mkFw1V4 (ptsToU64 (ab 0 + 48#64) .full (selfPtr + 1#64) ∗ ptsToU8 (selfPtr + 1#64) dq sub)
        (vt.recv dataPtr rem) (vt.recv dataPtr (rem - (litEncErr.length + 55)))
        litEncErr dataPtr vt.vtablePtr (pl.atomAddr str1_1_offb1aAtom.id) (ab 0 + 16#64) (ab 0 + 48#64)
        (pl.atomAddr encErrRefFmtAtom.id)) :=
      ⟨rfl, rfl, ab 0 + 16#64, ab 0 + 48#64, sub, harg_al, href48_bd, hbd1, rfl⟩
    prog_ext_call! hfwCall => r0
    sep_rw [Entails.of_eq hpair16]
    rw [← ptsTo_formatterBytes_split]
    sep_rw [Entails.of_eq hsp_bs.symm]
    prog_steps; prog_reclaim
    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
    have hmono := vt.recv_mono dataPtr (r1 := rem - 71) (r2 := rem - (litEncErr.length + 55)) (by omega)
    sep_rw [hmono]
    refine Entails.trans ?_ (sepExists_intro _ bs)
    refine Entails.trans ?_ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨hself24, hm⟩ (Entails.of_eq (AtomSep.sepConj_emp (ptsTo selfPtr dq bs)).symm)))
    sep_cancel
  | serialization =>
    have hro : ctx ⊢ RODataAtomLoaded str1_1_offb2dAtom pl :=
      Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
    have ⟨hlit1, hlit2⟩ : 1 ≤ litSerErr.length ∧ litSerErr.length < 128 := by decide
    have htot_le : litSerErr.length + 40 ≤ 71 := by decide
    have hstk : 112 + Nat.max vt.stackNeed vt.stackNeed ≤ 368 + vt.stackNeed := by
      simp only [nat_max_eq]; omega
    let fwCalls : V4CallSpec SepProp → Prop := fun sp =>
      ∃ (argsPtr valPtr : BitVec 64) (sub : BitVec 8),
        argsPtr.toNat % 8 = 0 ∧ valPtr.toNat + 8 ≤ 2 ^ 64 ∧ (selfPtr + 1#64).toNat + 1 ≤ 2 ^ 64 ∧
        sp = mkFw1V4 (ptsToU64 valPtr .full (selfPtr + 1#64) ∗ ptsToU8 (selfPtr + 1#64) dq sub)
          (vt.recv dataPtr rem) (vt.recv dataPtr (rem - (litSerErr.length + 40)))
          litSerErr dataPtr vt.vtablePtr (pl.atomAddr str1_1_offb2dAtom.id) argsPtr valPtr
          (pl.atomAddr serErrRefFmtAtom.id)
    let ext : Arm64EnvCtx :=
      { symAddr := spqrErrSymAddr pl
        calls := fun s cc sp => s = 6 ∧ cc = 2 ∧ fwCalls sp
        callsInd := fun _ _ _ => False
        callConvs := cliSpqrErrorFmt_ccTable }
    let stackOf : SymId → Nat := fun s =>
      if s == spqrErrEntrySym then 80 + (368 + vt.stackNeed)
      else if s == 3 then 0
      else 368 + vt.stackNeed
    have hLinked : Arm64ProgLinked onExit ctx spqrErrProg ext stackOf .sysv :=
      spqrErr_linked_fmtWrite (368 + vt.stackNeed) fwCalls hpl hctx (fun spec hfw => by
        rcases hfw with ⟨argsPtr, valPtr, sub, hargsAl, hvalBd, hbd1, rfl⟩
        exact fnSpecAt_of_abiCallOk_gpr (nArgs := 4) (nRets := 1) hstk
          (fun _ => by dsimp [fmtWriteTpl1CustomSpec]; exact Entails.rfl)
          (fun _ _ => by dsimp [fmtWriteTpl1CustomSpec]; exact Entails.rfl)
          (bfmt_write1_ok vt vt.stackNeed 40
            (ptsToU64 valPtr .full (selfPtr + 1#64) ∗ ptsToU8 (selfPtr + 1#64) dq sub)
            str1_1_offb2dAtom litSerErr dataPtr argsPtr valPtr (pl.atomAddr serErrRefFmtAtom.id)
            .full rem (by omega) rfl rfl (by decide) hro hplPh hctxPh
            (fun f0 hfAl hfBd => serialize_error_ref_fmt_bfmt_ok vt valPtr (selfPtr + 1#64)
              .full dq sub f0 dataPtr (rem - litSerErr.length) hvalBd hbd1 hfAl hfBd
              (by change 40 ≤ rem - 15; omega) hpl hplEx hctx hctxEx)))
    refine abiCallOk_of_wpProgCall_gpr (sym := spqrErrEntrySym) (ccId := 0) (nArgs := 2) (nRets := 1)
      (tp := 0#64) hLinked rfl (by dsimp [stackOf, bfmtArgSpec]; omega)
      (fun xs => match xs with
        | [a0, a1] =>
          ⌜a0 = selfPtr ∧ a1 = fmtPtr⌝ ∗ SpqrErrorOwn selfPtr dq .serialization ∗
          ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
          vt.recv dataPtr rem
        | _ => ⌜False⌝)
      (fun _ rs => match rs with
        | [r0] =>
          SpqrErrorOwn selfPtr dq .serialization ∗
          ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
          ⌜r0.truncate 32 = 0#32⌝ ∗ vt.recv dataPtr (rem - 71)
        | _ => ⌜False⌝)
      (fun _ => by dsimp [bfmtArgSpec]; exact Entails.rfl)
      (fun _ _ => by dsimp [bfmtArgSpec]; exact Entails.rfl) ?_
    intro xs hlen
    rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hlen
    dsimp only
    have hjtS := spqrErr_jt_byte_extract hjt .serialization
    refine Entails.trans (sepConj_mono_left _ hjtS) ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜x0 = selfPtr ∧ x1 = fmtPtr⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨hx0, hx1⟩ => ?_; subst x0 x1
    dsimp only [SpqrErrorOwn]
    simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
    refine sepExists_elim fun bs => ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜selfPtr.toNat + 24 ≤ 2 ^ 64 ∧ Spqr.Defs.SpqrErrorBytesMatch bs .serialization⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨hself24, hm⟩ => ?_
    have hlen24 : bs.length = 24 := hm.1
    have htag0 : bs[0]? = some (spqrErrorTag .serialization) := hm.2.1
    have hbs_cons : bs = spqrErrorTag .serialization :: bs.drop 1 := by
      rcases bs with _ | ⟨b0, tl⟩ <;> simp at hlen24 htag0; subst htag0; rfl
    rcases hm.2.2 with ⟨sub, _hsub_le, hsub_at1⟩
    have hbd1 : (selfPtr + 1#64).toNat + 1 ≤ 2 ^ 64 := self_off_bound hself24
    prog_inline; intro ab hLay
    sep_rw [alloca64_dup_bound ab]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hAbBd => ?_
    have ⟨harg_al, _, _, _, href48_bd, _⟩ := spqrErr_ab0_bounds hLay hAbBd
    prog_alloca_split (ab 0) into [8, 8, 8, 8, 8, 8, 8, 8]
    have hconsSplit := ptsTo_cons_split selfPtr dq (spqrErrorTag .serialization) (bs.drop 1) (by simp [hlen24])
    rw [hbs_cons, hconsSplit, ptsTo_formatterBytes_split]
    dsimp only [spqrErrorTag, spqrErrJtByte]
    prog_enter; prog_steps
    apply ProofLib.Core.V5.wpTerm_switch_erased
      (A := progArch arm64V4Arch .erased spqrErrProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
      (idx := 6) (tgt := 14) (argVars := [74, 73, 72])
      (vals := [.int .w64 selfPtr, .int .w64 fmtPtr, .int .w64 (ab 0 + 64#64)])
      rfl (by decide) rfl
    change (_ ⊢ _)
    sep_rw [Entails.of_eq hconsSplit.symm]
    rw [← hbs_cons]
    have hsp_bs := ptsTo_split_extract (ptr := selfPtr) (dq := dq) 1 1 hlen24 (by decide)
      (extract1_of_getElem1 hlen24 hsub_at1) rfl
    rw [hsp_bs]
    prog_steps
    simp only [progArch_symAddr_eq, val_encodeLE_w64]
    dsimp only [ext]
    simp only [
      show spqrErrSymAddr pl 21 = pl.atomAddr serErrRefFmtAtom.id from by
        change pl.resolveTarget (.atom serErrRefFmtAtom.id 0) 0 = _; exact resolveTarget_atom_zero ..,
      show spqrErrSymAddr pl 22 = pl.atomAddr str1_1_offb2dAtom.id from by
        change pl.resolveTarget (.atom str1_1_offb2dAtom.id 0) 0 = _; exact resolveTarget_atom_zero ..]
    have hpair16 := ptsTo_pair64_eq (ab 0 + 16#64) .full (ab 0 + 48#64) (pl.atomAddr serErrRefFmtAtom.id)
    rw [bv64_16_add8] at hpair16
    sep_rw [Entails.of_eq hpair16.symm]
    have hfwCall : ext.calls 6 2 (mkFw1V4 (ptsToU64 (ab 0 + 48#64) .full (selfPtr + 1#64) ∗ ptsToU8 (selfPtr + 1#64) dq sub)
        (vt.recv dataPtr rem) (vt.recv dataPtr (rem - (litSerErr.length + 40)))
        litSerErr dataPtr vt.vtablePtr (pl.atomAddr str1_1_offb2dAtom.id) (ab 0 + 16#64) (ab 0 + 48#64)
        (pl.atomAddr serErrRefFmtAtom.id)) :=
      ⟨rfl, rfl, ab 0 + 16#64, ab 0 + 48#64, sub, harg_al, href48_bd, hbd1, rfl⟩
    prog_ext_call! hfwCall => r0
    sep_rw [Entails.of_eq hpair16]
    rw [← ptsTo_formatterBytes_split]
    sep_rw [Entails.of_eq hsp_bs.symm]
    prog_steps; prog_reclaim
    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
    have hmono := vt.recv_mono dataPtr (r1 := rem - 71) (r2 := rem - (litSerErr.length + 40)) (by omega)
    sep_rw [hmono]
    refine Entails.trans ?_ (sepExists_intro _ bs)
    refine Entails.trans ?_ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨hself24, hm⟩ (Entails.of_eq (AtomSep.sepConj_emp (ptsTo selfPtr dq bs)).symm)))
    sep_cancel
  | _ => cases hb

set_option hygiene false in
local macro "bfmt_err_fmt2_v5" errTerm:term:max tagIdx:term:max tgtBlk:term:max
    strAtom:ident lit0:ident lit1:ident lit2:term:max
    argStack:term:max argBud:term:max argRes0Fn:term:max argRes1Fn:term:max
    cbAtom:ident cbOk0:term:max cbOk1:term:max hspBs:term:max hpairTerm:term:max : tactic =>
  `(tactic| {
    have hro : ctx ⊢ RODataAtomLoaded $strAtom pl :=
      Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
    have ⟨hlit0a, hlit0b⟩ : 1 ≤ List.length $lit0 ∧ List.length $lit0 < 128 := by decide
    have ⟨hlit1a, hlit1b⟩ : 1 ≤ List.length $lit1 ∧ List.length $lit1 < 128 := by decide
    have hlit2b : List.length $lit2 < 128 := by decide
    have htot_le : List.length $lit0 + $argBud + List.length $lit1 + $argBud +
        List.length $lit2 ≤ 71 := by decide
    have hstk : 112 + Nat.max (Nat.max $argStack $argStack) vt.stackNeed ≤ 368 + vt.stackNeed := by
      simp only [nat_max_eq]; omega
    let fwCalls : V4CallSpec SepProp → Prop := fun sp =>
      ∃ (argsPtr vp0 vp1 : BitVec 64),
        argsPtr.toNat % 8 = 0 ∧ argsPtr.toNat + 32 ≤ 2 ^ 64 ∧
        vp0.toNat + 8 ≤ 2 ^ 64 ∧ vp1.toNat + 8 ≤ 2 ^ 64 ∧ selfPtr.toNat + 24 ≤ 2 ^ 64 ∧
        sp = mkFw2V4 vt $argBud $argBud ($argRes0Fn vp0) ($argRes1Fn vp1)
          $lit0 $lit1 $lit2 dataPtr (pl.atomAddr (ObjDataAtom.id $strAtom)) argsPtr
          vp0 (pl.atomAddr (CodeAtom.id $cbAtom)) vp1 (pl.atomAddr (CodeAtom.id $cbAtom)) rem
    let ext : Arm64EnvCtx :=
      { symAddr := spqrErrSymAddr pl
        calls := fun s cc sp => s = 6 ∧ cc = 2 ∧ fwCalls sp
        callsInd := fun _ _ _ => False
        callConvs := cliSpqrErrorFmt_ccTable }
    let stackOf : SymId → Nat := fun s =>
      if s == spqrErrEntrySym then 80 + (368 + vt.stackNeed)
      else if s == 3 then 0
      else 368 + vt.stackNeed
    have hLinked : Arm64ProgLinked onExit ctx spqrErrProg ext stackOf .sysv :=
      spqrErr_linked_fmtWrite (368 + vt.stackNeed) fwCalls hpl hctx (fun spec hfw => by
        rcases hfw with ⟨argsPtr, vp0, vp1, hargsAl, hargs32, hvp0, hvp1, hself24, rfl⟩
        have hbd4_4 : (selfPtr + 4#64).toNat + 4 ≤ 2 ^ 64 := self_off_bound hself24
        have hbd8_4 : (selfPtr + 8#64).toNat + 4 ≤ 2 ^ 64 := self_off_bound hself24
        have hbd8_8 : (selfPtr + 8#64).toNat + 8 ≤ 2 ^ 64 := self_off_bound hself24
        have hbd16_8 : (selfPtr + 16#64).toNat + 8 ≤ 2 ^ 64 := self_off_bound hself24
        exact fnSpecAt_of_abiCallOk_gpr (nArgs := 4) (nRets := 1) hstk
          (fun _ => by dsimp [fmtWriteTpl2BoundedSpec]; exact Entails.rfl)
          (fun _ _ => by dsimp [fmtWriteTpl2BoundedSpec]; exact Entails.rfl)
          (bfmt_write2_ok vt $argStack $argStack $argBud $argBud ($argRes0Fn vp0) ($argRes1Fn vp1)
            $strAtom $lit0 $lit1 $lit2 dataPtr argsPtr
            vp0 (pl.atomAddr (CodeAtom.id $cbAtom)) vp1 (pl.atomAddr (CodeAtom.id $cbAtom))
            .full rem (by omega) rfl rfl (by decide) hro hplPh hctxPh
            (fun f0 hfAl hfBd => $cbOk0 vp0 hvp0 f0 hfAl hfBd)
            (fun f1 hfAl hfBd => $cbOk1 vp1 hvp1 f1 hfAl hfBd)))
    refine abiCallOk_of_wpProgCall_gpr (sym := spqrErrEntrySym) (ccId := 0) (nArgs := 2) (nRets := 1)
      (tp := 0#64) hLinked rfl (by dsimp [stackOf, bfmtArgSpec]; omega)
      (fun xs => match xs with
        | [a0, a1] =>
          ⌜a0 = selfPtr ∧ a1 = fmtPtr⌝ ∗ SpqrErrorOwn selfPtr dq $errTerm ∗
          ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
          vt.recv dataPtr rem
        | _ => ⌜False⌝)
      (fun _ rs => match rs with
        | [r0] =>
          SpqrErrorOwn selfPtr dq $errTerm ∗
          ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
          ⌜r0.truncate 32 = 0#32⌝ ∗ vt.recv dataPtr (rem - 71)
        | _ => ⌜False⌝)
      (fun _ => by dsimp [bfmtArgSpec]; exact Entails.rfl)
      (fun _ _ => by dsimp [bfmtArgSpec]; exact Entails.rfl) ?_
    intro xs hlen
    rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hlen
    dsimp only
    have hjtS := spqrErr_jt_byte_extract hjt $errTerm
    refine Entails.trans (sepConj_mono_left _ hjtS) ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜x0 = selfPtr ∧ x1 = fmtPtr⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨hx0, hx1⟩ => ?_; subst x0 x1
    dsimp only [SpqrErrorOwn]
    simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
    refine sepExists_elim fun bs => ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜selfPtr.toNat + 24 ≤ 2 ^ 64 ∧ Spqr.Defs.SpqrErrorBytesMatch bs $errTerm⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨hself24, hm⟩ => ?_
    have hlen24 : bs.length = 24 := hm.1
    have htag0 : bs[0]? = some (spqrErrorTag $errTerm) := hm.2.1
    have hbs_cons : bs = spqrErrorTag $errTerm :: bs.drop 1 := by
      rcases bs with _ | ⟨b0, tl⟩ <;> simp at hlen24 htag0; subst htag0; rfl
    prog_inline; intro ab hLay
    sep_rw [alloca64_dup_bound ab]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hAbBd => ?_
    have ⟨harg_al, _, href08_bd, harg32_bd, href48_bd, _⟩ := spqrErr_ab0_bounds hLay hAbBd
    prog_alloca_split (ab 0) into [8, 8, 8, 8, 8, 8, 8, 8]
    have hconsSplit := ptsTo_cons_split selfPtr dq (spqrErrorTag $errTerm) (bs.drop 1) (by simp [hlen24])
    rw [hbs_cons, hconsSplit, ptsTo_formatterBytes_split]
    dsimp only [spqrErrorTag, spqrErrJtByte]
    prog_enter; prog_steps
    apply ProofLib.Core.V5.wpTerm_switch_erased
      (A := progArch arm64V4Arch .erased spqrErrProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
      (idx := $tagIdx) (tgt := $tgtBlk) (argVars := [74, 73, 72])
      (vals := [.int .w64 selfPtr, .int .w64 fmtPtr, .int .w64 (ab 0 + 64#64)])
      rfl (by decide) rfl
    change (_ ⊢ _)
    sep_rw [Entails.of_eq hconsSplit.symm]
    rw [← hbs_cons]
    have hsp_bs : ptsTo selfPtr dq bs = _ := $hspBs
    have hpair := $hpairTerm
    rw [hsp_bs, hpair]
    prog_steps
    simp only [progArch_symAddr_eq, val_encodeLE_w64]
    dsimp only [ext]
    simp only [
      show spqrErrSymAddr pl 7 = pl.atomAddr displayRefU32Atom.id from by
        change pl.resolveTarget (.atom displayRefU32Atom.id 0) 0 = _; exact resolveTarget_atom_zero ..,
      show spqrErrSymAddr pl 9 = pl.atomAddr displayRefU64Atom.id from by
        change pl.resolveTarget (.atom displayRefU64Atom.id 0) 0 = _; exact resolveTarget_atom_zero ..,
      show spqrErrSymAddr pl 12 = pl.atomAddr str1_1_offb3fAtom.id from by
        change pl.resolveTarget (.atom str1_1_offb3fAtom.id 0) 0 = _; exact resolveTarget_atom_zero ..,
      show spqrErrSymAddr pl 20 = pl.atomAddr str1_1_offb7bAtom.id from by
        change pl.resolveTarget (.atom str1_1_offb7bAtom.id 0) 0 = _; exact resolveTarget_atom_zero ..]
    have hq_norm : (ab 0 + 16#64) + 8#64 = ab 0 + 24#64 ∧
        (ab 0 + 16#64) + 16#64 = ab 0 + 32#64 ∧
        (ab 0 + 16#64) + 24#64 = ab 0 + 40#64 := ⟨by bv_omega, by bv_omega, by bv_omega⟩
    have hquad := ptsTo_quad64_eq (ab 0 + 16#64) (ab 0 + 8#64) (pl.atomAddr (CodeAtom.id $cbAtom))
      (ab 0 + 48#64) (pl.atomAddr (CodeAtom.id $cbAtom))
    rw [hq_norm.1, hq_norm.2.1, hq_norm.2.2] at hquad
    sep_rw [Entails.of_eq hquad.symm]
    have hfwCall : ext.calls 6 2 (mkFw2V4 vt $argBud $argBud ($argRes0Fn (ab 0 + 8#64)) ($argRes1Fn (ab 0 + 48#64))
        $lit0 $lit1 $lit2 dataPtr (pl.atomAddr (ObjDataAtom.id $strAtom)) (ab 0 + 16#64)
        (ab 0 + 8#64) (pl.atomAddr (CodeAtom.id $cbAtom)) (ab 0 + 48#64)
        (pl.atomAddr (CodeAtom.id $cbAtom)) rem) :=
      ⟨rfl, rfl, ab 0 + 16#64, ab 0 + 8#64, ab 0 + 48#64, harg_al, harg32_bd, href08_bd, href48_bd, hself24, rfl⟩
    prog_ext_call! hfwCall => r0
    dsimp only
    sep_rw [Entails.of_eq hquad]
    rw [← ptsTo_formatterBytes_split]
    sep_rw [Entails.of_eq hpair.symm]
    sep_rw [Entails.of_eq hsp_bs.symm]
    prog_steps; prog_reclaim
    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
    have hmono := vt.recv_mono dataPtr (r1 := rem - 71)
      (r2 := rem - (List.length $lit0 + $argBud + List.length $lit1 + $argBud + List.length $lit2))
      (by omega)
    sep_rw [hmono]
    refine Entails.trans ?_ (sepExists_intro _ bs)
    refine Entails.trans ?_ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨hself24, hm⟩ (Entails.of_eq (AtomSep.sepConj_emp (ptsTo selfPtr dq bs)).symm)))
    sep_cancel })

set_option maxHeartbeats 600000 in
private theorem bfmt_spqr_error_2_non_param_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (vt : BoundedFmtVtable onExit ctx)
    (selfPtr fmtPtr dataPtr : BitVec 64) (dq : Dfrac) (err : Error) (rem : Nat)
    (hnp : match err with | .invalidParams _ => False | _ => True)
    (hrem : 71 ≤ rem)
    (_hfmtAl : fmtPtr.toNat % 8 = 0) (_hfmt24 : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hpl : SpqrErrorFmtPlacement pl) (hplPh : PanicHookPlacement pl)
    (hplEx : PanicHookExtraPlacement pl)
    (hctx : ctx ⊢ SpqrErrorFmtCodeCtx pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl)
    (hctxEx : ctx ⊢ PanicHookExtraCtx pl) (hb : nonParamBucket err = 2) :
    AbiCallOk onExit (pl.atomAddr spqrErrorFmtAtom.id) ctx
      (bfmtArgSpec vt (448 + vt.stackNeed) 71 (SpqrErrorOwn selfPtr dq err)
        selfPtr fmtPtr dataPtr rem) := by
  have hjt : ctx ⊢ RODataAtomLoaded spqrErrorFmtJtAtom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hcode_u32 : ctx ⊢ CodeAtomLoaded displayRefU32Atom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hcode_u64 : ctx ⊢ CodeAtomLoaded displayRefU64Atom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  cases err with
  | keyJump ctr atIdx =>
    bfmt_err_fmt2_v5 (.keyJump ctr atIdx) 9 6 str1_1_offb3fAtom litKeyJump0 litKeyJump1
      ([] : List (BitVec 8)) (32 + Nat.max 160 vt.stackNeed) 10
      (fun vp0 => ptsToU64 vp0 .full (selfPtr + 4#64) ∗ ptsToU32 (selfPtr + 4#64) dq ctr)
      (fun vp1 => ptsToU64 vp1 .full (selfPtr + 8#64) ∗ ptsToU32 (selfPtr + 8#64) dq atIdx)
      displayRefU32Atom
      (fun vp0 hvp0 f0 hfAl hfBd => display_ref_u32_bfmt_ok vt vp0 (selfPtr + 4#64)
        .full dq ctr f0 dataPtr (rem - litKeyJump0.length) hvp0 hbd4_4 hfAl hfBd
        (by change 10 ≤ rem - 10; omega) hcode_u32 hpl.ven_ref_u32 hplPh hplEx hctxPh hctxEx)
      (fun vp1 hvp1 f1 hfAl hfBd => display_ref_u32_bfmt_ok vt vp1 (selfPtr + 8#64)
        .full dq atIdx f1 dataPtr (rem - litKeyJump0.length - 10 - litKeyJump1.length)
        hvp1 hbd8_4 hfAl hfBd (by change 10 ≤ rem - 10 - 10 - 3; omega)
        hcode_u32 hpl.ven_ref_u32 hplPh hplEx hctxPh hctxEx)
      (ptsTo_split_extract 4 8 hlen24 (by decide) (extract2_concat 4 4 4 hm.2.2.1 hm.2.2.2) rfl)
      (ptsTo_pair32 selfPtr dq ctr atIdx)
  | sendKeyEpochDecreased sendEp ep =>
    bfmt_err_fmt2_v5 (.sendKeyEpochDecreased sendEp ep) 13 13 str1_1_offb7bAtom litSendDec0
      litSendDec1 ([0x29#8] : List (BitVec 8)) (80 + Nat.max 160 vt.stackNeed) 20
      (fun vp0 => ptsToU64 vp0 .full (selfPtr + 8#64) ∗ ptsToU64 (selfPtr + 8#64) dq sendEp)
      (fun vp1 => ptsToU64 vp1 .full (selfPtr + 16#64) ∗ ptsToU64 (selfPtr + 16#64) dq ep)
      displayRefU64Atom
      (fun vp0 hvp0 f0 hfAl hfBd => display_ref_u64_bfmt_ok vt vp0 (selfPtr + 8#64)
        .full dq sendEp f0 dataPtr (rem - litSendDec0.length) hvp0 hbd8_8 hfAl hfBd
        (by change 20 ≤ rem - 26; omega) hcode_u64 hpl.ven_ref_u64 hplPh hctxPh)
      (fun vp1 hvp1 f1 hfAl hfBd => display_ref_u64_bfmt_ok vt vp1 (selfPtr + 16#64)
        .full dq ep f1 dataPtr (rem - litSendDec0.length - 20 - litSendDec1.length)
        hvp1 hbd16_8 hfAl hfBd (by change 20 ≤ rem - 26 - 20 - 4; omega)
        hcode_u64 hpl.ven_ref_u64 hplPh hctxPh)
      (ptsTo_split_extract 8 16 hlen24 (by decide) (extract2_concat 8 8 8 hm.2.2.1 hm.2.2.2) rfl)
      (ptsTo_pair64 selfPtr dq sendEp ep)
  | invalidParams _ => cases hnp
  | _ => cases hb

/-- `<spqr::Error as Display>::fmt` (`spqrErrorFmtSym`) on any `BoundedFmtVtable` across all 15
non-`invalidParams` `Error` variants (`71 ≤ rem`). -/
theorem bfmt_spqr_error_non_param_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vt : BoundedFmtVtable onExit ctx)
    (selfPtr fmtPtr dataPtr : BitVec 64) (dq : Dfrac) (err : Error) (rem : Nat)
    (hnp : match err with | .invalidParams _ => False | _ => True)
    (hrem : 71 ≤ rem)
    (hfmtAl : fmtPtr.toNat % 8 = 0) (hfmt24 : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hpl : SpqrErrorFmtPlacement pl) (hplPh : PanicHookPlacement pl)
    (hplEx : PanicHookExtraPlacement pl)
    (hctx : ctx ⊢ SpqrErrorFmtCodeCtx pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl)
    (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit (pl.symAddr spqrErrorFmtSym) ctx
      (bfmtArgSpec vt (448 + vt.stackNeed) 71 (SpqrErrorOwn selfPtr dq err)
        selfPtr fmtPtr dataPtr rem) := by
  rw [hpl.sym_err_fmt]
  by_cases h0 : nonParamBucket err = 0
  · exact bfmt_spqr_error_0_ok vt selfPtr fmtPtr dataPtr dq err rem hrem hfmtAl hfmt24
      hpl hplEx hctx hctxEx h0
  · by_cases h1 : nonParamBucket err = 1
    · exact bfmt_spqr_error_1_ok vt selfPtr fmtPtr dataPtr dq err rem hrem hfmtAl hfmt24
        hpl hplPh hplEx hctx hctxPh hctxEx h1
    · exact bfmt_spqr_error_2_non_param_ok vt selfPtr fmtPtr dataPtr dq err rem hnp hrem
        hfmtAl hfmt24 hpl hplPh hplEx hctx hctxPh hctxEx
        (by cases err <;> simp [nonParamBucket] at h0 h1 ⊢)

/-! ## 2. Direct `<spqr::Error as Display>::fmt` on `.invalidParams msg` -/

private def spqrRefStrRemap : PlRemap where
  atoms := [(handshakeRefStrDisplayAtom.id, .atom displayRefStrAtom.id 0)]

private theorem display_ref_str_spqr_direct_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (wsStackNeed : Nat) (preRecv postRecv : SepProp)
    (refPtr strPtr fmtPtr dataPtr vtablePtr writeStrFn : BitVec 64)
    (bs : List (BitVec 8))
    (href_align : refPtr.toNat % 8 = 0) (href_bnd : refPtr.toNat + 16 ≤ 2 ^ 64)
    (hfmt_align : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hstr_bnd : strPtr.toNat + bs.length ≤ 2 ^ 64)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad" =
      pl.atomAddr runtimeFormatterPadAtom.id)
    (hsym_str : pl.symAddr displayStrSym = pl.atomAddr runtimeStrDisplayAtom.id)
    (hcode_ref : ctx ⊢ CodeAtomLoaded displayRefStrAtom pl)
    (hstr_ctx : ctx ⊢ ptsTo strPtr .discarded bs)
    (hcode_pad : ctx ⊢ CodeAtomLoaded runtimeFormatterPadAtom pl)
    (hcode_str : ctx ⊢ CodeAtomLoaded runtimeStrDisplayAtom pl)
    (hvt_align : (vtablePtr + 0x18#64).toNat % 8 = 0)
    (hvt_slot : ctx ⊢ ptsTo (vtablePtr + 0x18#64) .discarded (leBytes64 writeStrFn))
    (hws : AbiCallOk onExit writeStrFn ctx
      (directWriteStrSpec wsStackNeed preRecv postRecv dataPtr strPtr .discarded bs)) :
    AbiCallOk onExit (pl.atomAddr displayRefStrAtom.id) ctx
      (fmtStepArgSpec (Nat.max 80 wsStackNeed)
        (ptsTo refPtr .full (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)))
        preRecv postRecv refPtr fmtPtr dataPtr vtablePtr) := by
  have hDirect : AbiCallOk onExit (pl.atomAddr displayRefStrAtom.id) ctx
      (directFmtArgSpec (Nat.max 80 wsStackNeed)
        (ptsTo refPtr .full (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
          ptsTo strPtr .discarded bs)
        preRecv postRecv refPtr fmtPtr dataPtr vtablePtr) :=
    abiCallOk_of_twin_entry (m := spqrRefStrRemap) (aSrc := displayRefStrAtom)
      (aDst := handshakeRefStrDisplayAtom) (by rfl_kernel)
      (direct_handshake_ref_str_display_ok (pl := spqrRefStrRemap.apply pl)
        wsStackNeed preRecv postRecv refPtr strPtr fmtPtr dataPtr vtablePtr writeStrFn
        .full .discarded bs href_align href_bnd hfmt_align hfmt_bnd hstr_bnd
        (spqrRefStrRemap.apply_no_veneers hno_ven)
        (by rw [spqrRefStrRemap.apply_symAddr_of_none pl _ rfl,
                spqrRefStrRemap.apply_atomAddr_of_none pl _ (by decide)]; exact hsym_pad)
        (by rw [spqrRefStrRemap.apply_symAddr_of_none pl _ rfl,
                spqrRefStrRemap.apply_atomAddr_of_none pl _ (by decide)]; exact hsym_str)
        (ctx_codeAtomLoaded_of_checkTwin hcode_ref (by rfl_kernel))
        (ctx_codeAtomLoaded_of_checkTwin hcode_pad (by rfl_kernel))
        (ctx_codeAtomLoaded_of_checkTwin hcode_str (by rfl_kernel))
        hvt_align hvt_slot hws)
  rw [AbiCallOk.def_iff] at hDirect ⊢
  intro rb cap hsp hcap
  have hdup : ctx ⊢ ctx ∗ ptsTo strPtr .discarded bs :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ hstr_ctx)
  refine Reaches.conseq ?_ (fun _ => ?_) (hDirect rb cap hsp hcap)
  · dsimp only [fmtStepArgSpec, directFmtArgSpec]
    refine Entails.trans (sepConj_mono_left _ hdup) (by sep_perm)
  · refine sepConj_mono_right _ (AtomSep.sepExists_mono fun rb' => ?_)
    dsimp only [fmtStepArgSpec, directFmtArgSpec]
    have hdrop : ptsTo strPtr .discarded bs ⊢ emp := affine_elim _
    sep_rw [hdrop]; sep_cancel

set_option maxHeartbeats 600000 in
/-- `<spqr::Error as Display>::fmt` (`spqrErrorFmtSym`) on `.invalidParams msg` over any
`preRecv → midRecv → postRecv` state triple (`litInvalidParams` then `msg.toUTF8`). -/
theorem direct_spqr_error_invalid_params_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (wsStackNeed : Nat) (preRecv midRecv postRecv : SepProp)
    (selfPtr fmtPtr dataPtr vtablePtr writeStrFn : BitVec 64)
    (dq : Dfrac) (msg : String)
    (hpl : SpqrErrorFmtPlacement pl) (hplPh : PanicHookPlacement pl)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad" =
      pl.atomAddr runtimeFormatterPadAtom.id)
    (hsym_str : pl.symAddr displayStrSym = pl.atomAddr runtimeStrDisplayAtom.id)
    (hctx : ctx ⊢ SpqrErrorFmtCodeCtx pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl)
    (hcode_pad : ctx ⊢ CodeAtomLoaded runtimeFormatterPadAtom pl)
    (hcode_str : ctx ⊢ CodeAtomLoaded runtimeStrDisplayAtom pl)
    (hvt_align : (vtablePtr + 0x18#64).toNat % 8 = 0)
    (hvt_slot : ctx ⊢ ptsTo (vtablePtr + 0x18#64) .discarded (leBytes64 writeStrFn))
    (hws_lit : AbiCallOk onExit writeStrFn ctx
      (fmtStepWsSpec wsStackNeed preRecv midRecv dataPtr
        (pl.atomAddr str1_1_offba0Atom.id + 1#64) .discarded litInvalidParams))
    (hws_msg : ∀ sPtr, AbiCallOk onExit writeStrFn ctx
      (directWriteStrSpec wsStackNeed midRecv postRecv dataPtr sPtr .discarded
        (msg.toUTF8.data.toList.map fun b => BitVec.ofNat 8 b.toNat))) :
    AbiCallOk onExit (pl.symAddr spqrErrorFmtSym) ctx
      (fmtStepArgSpec (272 + wsStackNeed) (SpqrErrorOwn selfPtr dq (.invalidParams msg))
        preRecv postRecv selfPtr fmtPtr dataPtr vtablePtr) := by
  rw [hpl.sym_err_fmt]
  let msgBytes := msg.toUTF8.data.toList.map fun b => BitVec.ofNat 8 b.toNat
  have hjt : ctx ⊢ RODataAtomLoaded spqrErrorFmtJtAtom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hro : ctx ⊢ RODataAtomLoaded str1_1_offba0Atom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hcode_ref : ctx ⊢ CodeAtomLoaded displayRefStrAtom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hstk : 112 + Nat.max (Nat.max 80 wsStackNeed) wsStackNeed ≤ 192 + wsStackNeed := by
    simp only [nat_max_eq]; omega
  have ⟨hlit1, hlit2⟩ : 1 ≤ litInvalidParams.length ∧ litInvalidParams.length < 128 := by decide
  -- Unpack `sPtr` from `SpqrErrorOwn` and move persistent `ptsTo sPtr .discarded msgBytes` into ctx
  -- so `display_ref_str_spqr_direct_ok` can consume it as `hstr_ctx`.
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [fmtStepArgSpec]
  refine Reaches.mono_pre (P' := ⌜rb.x0 = selfPtr ∧ rb.x1 = fmtPtr⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  dsimp only [SpqrErrorOwn]
  conv => arg 3; simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  refine Reaches.exists_left fun bs => Reaches.exists_left fun sPtr => ?_
  refine Reaches.mono_pre (P' :=
      ⌜selfPtr.toNat + 24 ≤ 2 ^ 64 ∧ Spqr.Defs.SpqrErrorBytesMatch bs (.invalidParams msg)⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hself24, hm⟩ => ?_)
  refine Reaches.mono_pre (P' :=
      ⌜bs.extract 8 16 = leBytes64 sPtr ∧
        bs.extract 16 24 = leBytes64 (BitVec.ofNat 64 msgBytes.length) ∧
        sPtr.toNat + msgBytes.length ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hs8, hs16, hsBd⟩ => ?_)
  let ctxS : SepProp := ctx ∗ ptsTo sPtr .discarded msgBytes
  have hsubS : ctxS ⊢ ctx := sepConj_elim_left _ _
  have hstrS : ctxS ⊢ ptsTo sPtr .discarded msgBytes := sepConj_elim_right _ _
  let fwCalls : V4CallSpec SepProp → Prop := fun sp =>
    ∃ (argsPtr valPtr : BitVec 64),
      argsPtr.toNat % 8 = 0 ∧ valPtr.toNat % 8 = 0 ∧ valPtr.toNat + 16 ≤ 2 ^ 64 ∧
      sp = mkFw1V4
        (ptsTo valPtr .full (leBytes64 sPtr ++ leBytes64 (BitVec.ofNat 64 msgBytes.length)))
        preRecv postRecv litInvalidParams dataPtr vtablePtr (pl.atomAddr str1_1_offba0Atom.id)
        argsPtr valPtr (pl.atomAddr displayRefStrAtom.id)
  let ext : Arm64EnvCtx :=
    { symAddr := spqrErrSymAddr pl
      calls := fun s cc sp => s = 6 ∧ cc = 2 ∧ fwCalls sp
      callsInd := fun _ _ _ => False
      callConvs := cliSpqrErrorFmt_ccTable }
  let stackOf : SymId → Nat := fun s =>
    if s == spqrErrEntrySym then 80 + (192 + wsStackNeed)
    else if s == 3 then 0
    else 192 + wsStackNeed
  have hLinked : Arm64ProgLinked onExit ctxS spqrErrProg ext stackOf .sysv :=
    spqrErr_linked_fmtWrite (192 + wsStackNeed) fwCalls hpl (Entails.trans hsubS hctx)
      (fun spec hfw => by
        rcases hfw with ⟨argsPtr, valPtr, hargsAl, hvalAl, hval16, rfl⟩
        exact fnSpecAt_of_abiCallOk_gpr (nArgs := 4) (nRets := 1) hstk
          (fun _ => by dsimp [fmtWriteTpl1CustomSpec]; exact Entails.rfl)
          (fun _ _ => by dsimp [fmtWriteTpl1CustomSpec]; exact Entails.rfl)
          (fmt_write_tpl1_custom_ok wsStackNeed (Nat.max 80 wsStackNeed)
            (ptsTo valPtr .full (leBytes64 sPtr ++ leBytes64 (BitVec.ofNat 64 msgBytes.length)))
            preRecv midRecv postRecv str1_1_offba0Atom litInvalidParams dataPtr vtablePtr writeStrFn
            argsPtr valPtr (pl.atomAddr displayRefStrAtom.id) .full
            rfl rfl (by decide) hvt_align (Entails.trans hsubS hvt_slot) (Entails.trans hsubS hro)
            hplPh (Entails.trans hsubS hctxPh) (AbiCallOk.mono_ctx hsubS hws_lit)
            (fun fmtPtr0 hfAl hfBd => display_ref_str_spqr_direct_ok wsStackNeed midRecv postRecv
              valPtr sPtr fmtPtr0 dataPtr vtablePtr writeStrFn msgBytes
              hvalAl hval16 hfAl hfBd hsBd hno_ven hsym_pad hsym_str
              (Entails.trans hsubS hcode_ref) hstrS (Entails.trans hsubS hcode_pad)
              (Entails.trans hsubS hcode_str) hvt_align (Entails.trans hsubS hvt_slot)
              (AbiCallOk.mono_ctx hsubS (hws_msg sPtr)))))
  have hAbiS : AbiCallOk onExit (pl.atomAddr spqrErrorFmtAtom.id) ctxS
      { stackNeed := 272 + wsStackNeed
        pre := fun r => ⌜r.x0 = selfPtr ∧ r.x1 = fmtPtr⌝ ∗ ptsTo selfPtr dq bs ∗
          ptsTo sPtr .discarded msgBytes ∗
          ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗ preRecv
        post := fun _ r' => ptsTo selfPtr dq bs ∗
          ptsTo sPtr .discarded msgBytes ∗
          ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
          ⌜r'.x0.truncate 32 = 0#32⌝ ∗ postRecv } := by
    refine abiCallOk_of_wpProgCall_gpr (sym := spqrErrEntrySym) (ccId := 0) (nArgs := 2) (nRets := 1)
      (tp := 0#64) hLinked rfl (by dsimp [stackOf]; omega)
      (fun xs => match xs with
        | [a0, a1] =>
          ⌜a0 = selfPtr ∧ a1 = fmtPtr⌝ ∗ ptsTo selfPtr dq bs ∗
          ptsTo sPtr .discarded msgBytes ∗
          ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗ preRecv
        | _ => ⌜False⌝)
      (fun _ rs => match rs with
        | [r0] =>
          ptsTo selfPtr dq bs ∗
          ptsTo sPtr .discarded msgBytes ∗
          ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
          ⌜r0.truncate 32 = 0#32⌝ ∗ postRecv
        | _ => ⌜False⌝)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    intro xs hlen
    rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hlen
    dsimp only
    have hjtS := spqrErr_jt_byte_extract (Entails.trans hsubS hjt) (.invalidParams msg)
    refine Entails.trans (sepConj_mono_left _ hjtS) ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜x0 = selfPtr ∧ x1 = fmtPtr⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨hx0', hx1'⟩ => ?_; subst x0 x1
    have hlen24 : bs.length = 24 := hm.1
    have htag0 : bs[0]? = some (spqrErrorTag (.invalidParams msg)) := hm.2.1
    have hbs_cons : bs = spqrErrorTag (.invalidParams msg) :: bs.drop 1 := by
      rcases bs with _ | ⟨b0, tl⟩ <;> simp at hlen24 htag0; subst htag0; rfl
    have hsp_bs := ptsTo_split_extract (ptr := selfPtr) (dq := dq) 8 16 hlen24 (by decide)
      (extract2_concat 8 8 8 hs8 hs16) rfl
    prog_inline; intro ab hLay
    sep_rw [alloca64_dup_bound ab]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hAbBd => ?_
    have ⟨harg_al, href48_al, _, _, _, href48_16⟩ := spqrErr_ab0_bounds hLay hAbBd
    prog_alloca_split (ab 0) into [8, 8, 8, 8, 8, 8, 8, 8]
    have hconsSplit := ptsTo_cons_split selfPtr dq (spqrErrorTag (.invalidParams msg)) (bs.drop 1) (by simp [hlen24])
    rw [hbs_cons, hconsSplit, ptsTo_formatterBytes_split]
    dsimp only [spqrErrorTag, spqrErrJtByte]
    prog_enter; prog_steps
    apply ProofLib.Core.V5.wpTerm_switch_erased
      (A := progArch arm64V4Arch .erased spqrErrProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
      (idx := 14) (tgt := 2) (argVars := [74, 73, 72])
      (vals := [.int .w64 selfPtr, .int .w64 fmtPtr, .int .w64 (ab 0 + 64#64)])
      rfl (by decide) rfl
    change (_ ⊢ _)
    sep_rw [Entails.of_eq hconsSplit.symm]
    have hpairS := ptsTo_pair64_eq (selfPtr + 8#64) dq sPtr (BitVec.ofNat 64 msgBytes.length)
    rw [show selfPtr + 8#64 + 8#64 = selfPtr + 16#64 by bv_omega] at hpairS
    rw [← hbs_cons, hsp_bs, hpairS]
    prog_steps
    simp only [progArch_symAddr_eq, val_encodeLE_w64]
    dsimp only [ext]
    simp only [
      show spqrErrSymAddr pl 4 = pl.atomAddr str1_1_offba0Atom.id from by
        change pl.resolveTarget (.atom str1_1_offba0Atom.id 0) 0 = _; exact resolveTarget_atom_zero ..,
      show spqrErrSymAddr pl 5 = pl.atomAddr displayRefStrAtom.id from by
        change pl.resolveTarget (.atom displayRefStrAtom.id 0) 0 = _; exact resolveTarget_atom_zero ..]
    have hpair48 := ptsTo_pair64_eq (ab 0 + 48#64) .full sPtr (BitVec.ofNat 64 msgBytes.length)
    rw [bv64_48_add8] at hpair48
    have hpair16 := ptsTo_pair64_eq (ab 0 + 16#64) .full (ab 0 + 48#64) (pl.atomAddr displayRefStrAtom.id)
    rw [bv64_16_add8] at hpair16
    sep_rw [Entails.of_eq hpair48.symm]
    sep_rw [Entails.of_eq hpair16.symm]
    have hfwCall : ext.calls 6 2 (mkFw1V4
        (ptsTo (ab 0 + 48#64) .full (leBytes64 sPtr ++ leBytes64 (BitVec.ofNat 64 msgBytes.length)))
        preRecv postRecv litInvalidParams dataPtr vtablePtr (pl.atomAddr str1_1_offba0Atom.id)
        (ab 0 + 16#64) (ab 0 + 48#64) (pl.atomAddr displayRefStrAtom.id)) :=
      ⟨rfl, rfl, ab 0 + 16#64, ab 0 + 48#64, harg_al, href48_al, href48_16, rfl⟩
    prog_ext_call! hfwCall => r0
    sep_rw [Entails.of_eq hpair16]
    sep_rw [Entails.of_eq hpair48]
    sep_rw [Entails.of_eq hpairS.symm]
    rw [← ptsTo_formatterBytes_split]
    sep_rw [Entails.of_eq hsp_bs.symm]
    prog_steps; prog_reclaim
    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
    have hcons14 : ptsTo selfPtr dq bs =
        (ptsTo selfPtr dq [14#8] ∗ ptsTo (selfPtr + 1#64) dq (bs.drop 1)) := by
      conv_lhs => rw [hbs_cons, hconsSplit]
      rfl
    sep_rw [Entails.of_eq hcons14]
    sep_cancel
  rw [AbiCallOk.def_iff] at hAbiS
  have hReach := hAbiS rb cap hsp hcap
  refine Reaches.conseq ?_ (fun _ => ?_) hReach
  · dsimp only [ctxS]
    have hdupS : ptsTo sPtr .discarded msgBytes ⊢
        ptsTo sPtr .discarded msgBytes ∗ ptsTo sPtr .discarded msgBytes :=
      Entails.of_eq (pers_dup _)
    refine Entails.trans (by sep_perm : _ ⊢ ptsTo sPtr .discarded msgBytes ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hdupS) ?_
    refine Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left ⟨hx0, hx1⟩ Entails.rfl))))
  · have herr : (ptsTo selfPtr dq bs ∗ ptsTo sPtr .discarded msgBytes) ⊢
        SpqrErrorOwn selfPtr dq (.invalidParams msg) := by
      dsimp only [SpqrErrorOwn]
      refine Entails.trans ?_ (sepExists_intro _ bs)
      refine pure_sepConj_intro_left ⟨hself24, hm⟩ ?_
      refine sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ sPtr))
      exact pure_sepConj_intro_left ⟨hs8, hs16, hsBd⟩ Entails.rfl
    refine sepConj_mono_right _ (AtomSep.sepExists_mono fun rb' => ?_)
    dsimp only [SpqrErrorOwn] at herr ⊢
    sep_rw [herr]; sep_cancel

end LibsignalBinary.Proofs.Cli.LinkExtProtocol3b
