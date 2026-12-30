/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.LinkPanicHookIo -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookPayload -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.V5
import LibsignalBinary.Proofs.Runtime.PanicHook.Payload
import LibsignalBinary.Proofs.Runtime.PanicHook.Fmt
import GeneratedLean.VDec.CliV5PhLocationDispDecomp

/-!
# Panic Hook Formatters, `Location`/`usize` Display, & 4-Arg Template (`Cli.LinkPanicHookHook`)

Verifies `Any::type_id`, `payload_as_str`, `Adapter<Stderr>`/`Adapter<Cursor>`, `Location::Display`,
and 4-arg `fmt::write` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
public section
namespace LibsignalBinary.Proofs.Cli.LinkPanicHookHook

open Arm64 Arm64.Process
open AtomSep (AbiSpec AbiCallOk CodeAtomLoaded Dfrac Entails GotSlotFrozen MachineRegs RODataAtomLoaded Reaches SepPersistent SepProp StackBelow bupd_frame_l bupd_frame_r ptsTo ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsTo_uninit_of_full ptsToUninit_add pure_sepConj_elim_left pure_sepConj_intro_left regsOwn roDataAtomLoaded_bounds roDataAtomLoaded_extract_slice sepConj_assoc sepConj_elim_right sepConj_mono_left sepConj_mono_right sepExists_elim sepExists_intro sepExists_mono stderrStream)
open AtomSep.ObjLink (AtomId LinkPlacement ObjDataAtom pullPlacement0)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open VerifiedLibraries.MuslRust (memcpyAtom memcpy_uninit_sym_ok)
open VerifiedLibraries.RustStd (FmtWriteVtable defaultFmtFlags displayU64Spec display_usize_sym_ok fmtWriteStrSpec formatterBytes lanon_1699e6c0cf99637dfdb5a66151c647f0_55Atom lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom rNvNtCs2kXltWtc1W_4core3fmt5writeAtom rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtNtNtB6_3sys5stdio4unix6StderrENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6Atom rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_allBaAtom)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PanicHookChunk0 PanicHookChunk2 PanicHookChunk3 PanicHookChunk4 PanicHookChunk5 PanicHookChunk6 PanicHookLoadedCtx PanicHookPlacement)
open LibsignalBinary.Generated.PanicHook (cst16_offa0Atom lanon_1699e6c0cf99637dfdb5a66151c647f0_52Atom lanon_1699e6c0cf99637dfdb5a66151c647f0_767Atom rNvNtCsiKaSbYLw9fL_3std9panicking14payload_as_strAtom rNvXNtCs2kXltWtc1W_4core3anyNtNtCshlmZ2E5RoO1_5alloc6string6StringNtB2_3Any7type_idCsiKaSbYLw9fL_3stdAtom rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterINtNtNtCs2kXltWtc1W_4core2io6cursor6CursorQShEENtNtB15_3fmt5Write9write_strB6Atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtB8_5panic8location8LocationNtB6_7Display3fmtCsiKaSbYLw9fL_3stdAtom rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsiKaSbYLw9fL_3stdAtom str1_1_off42dAtom str1_1_off1979Atom)
open LibsignalBinary.Generated.Runtime (cst16_off90Atom lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom rNvXNtCs2kXltWtc1W_4core3anyReNtB2_3Any7type_idCsiKaSbYLw9fL_3stdAtom)
open LibsignalBinary.Proofs.Cli.LinkPanicHookBase (PanicHookExtraCtx PanicHookExtraPlacement roDataAtomLoaded_abs64_target_slot)
open LibsignalBinary.Proofs.Cli.LinkPanicHookIo (unix_stderr_write_all_atom_ok write_stderr_sym_ok)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt1 (ref_str_display_ph_atom_ok)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt2 (fmtBytesArgSpec fmtBytesArgSpec_of_fmtArgSpec u32_display_bytes_sym_ok)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt3 (FmtBytesFrame FmtBytesPost FmtBytesRegs add_off_1 add_off_lit fmt_bytes_arg_at_74 fmt_bytes_end_68 fmt_bytes_entry fmt_bytes_lit_at_74 fmt_bytes_step_68 locDataRes rodata_off_lit_bnd)
open LibsignalBinary.Proofs.Cli.LinkPanicHookPayload (align8_add)
open GeneratedLean.VDec.CliV5PhLocationDispDecomp (cliPhLocationDisp_cc cliPhLocationDisp_ccTable cliPhLocationDisp_hints cliPhLocationDisp_l2 cliPhLocationDisp_lowerSoundWith)
open ProofLib.V4 (AllocaId LeakModel SymId Val)
open ProofLib.Arm64.V4 (Arm64EnvCtx FrameChunksAbLayout aapcs64CallConv arm64V4Arch frameChunkAllocaOff frameChunkAllocaOffAux frameChunksAb)
open ProofLib.Arm64.V4.Bridges (matchGprList mkV4GprSpec)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked aapcs64GprVals abiCallOk_of_wpProgCall_gpr arm64ExtSound_empty arm64ExtSound_withCallFam_abiCallOk_gpr arm64ProgLinked_empty arm64WpProgOps_call_ext)
open ProofLib.Core.V5 (MidProg midAllocaRes midAllocaRes_singleton progArch wpProgCall_enter)

private theorem ctx_no_veneers {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (atom : AtomSep.ObjLink.CodeAtom) (hno : ∀ off, pl.veneerAt atom.id off = none) :
    ctx ⊢ AtomVeneersLoaded atom pl :=
  Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers hno)

theorem reaches_bupd_sub {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {C R T A B Rest : SepProp} {post : BitVec 64 → SepProp}
    (hfind : T ⊢ A ∗ Rest) (hupd : A ⊢ |==> B) (hk : Reaches onExit pc (C ∗ R ∗ (B ∗ Rest)) post) : Reaches onExit pc (C ∗ R ∗ T) post :=
  Reaches.bupd_left (Entails.trans (sepConj_mono_right C (sepConj_mono_right R (Entails.trans hfind (Entails.trans (sepConj_mono_left Rest hupd) (bupd_frame_r B Rest))))) (Entails.trans (sepConj_mono_right C (bupd_frame_l R _)) (bupd_frame_l C _))) hk
theorem reaches_eq_sub {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {C R T A B Rest : SepProp} {post : BitVec 64 → SepProp}
    (hfind : T ⊢ A ∗ Rest) (heq : A = B) (hk : Reaches onExit pc (C ∗ R ∗ (B ∗ Rest)) post) : Reaches onExit pc (C ∗ R ∗ T) post :=
  Reaches.mono_pre (sepConj_mono_right C (sepConj_mono_right R (heq ▸ hfind))) hk

theorem eq_with_x01 (r : MachineRegs) (v0 v1 : BitVec 64) (h0 : r.x0 = v0) (h1 : r.x1 = v1) : r = { r with x0 := v0, x1 := v1 } := by cases r; dsimp only at h0 h1; subst h0 h1; rfl
theorem eq_with_x012 (r : MachineRegs) (v0 v1 v2 : BitVec 64) (h0 : r.x0 = v0) (h1 : r.x1 = v1) (h2 : r.x2 = v2) : r = { r with x0 := v0, x1 := v1, x2 := v2 } := by cases r; dsimp only at h0 h1 h2; subst h0 h1 h2; rfl
@[expose] def anyTypeIdSpec (outPtr lo64 hi64 : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ⌜rb.x8 = outPtr ∧ outPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit outPtr 16
  post := fun _ _ => ptsTo outPtr .full (leBytes64 lo64 ++ leBytes64 hi64)
#derive_abi_frames anyTypeIdSpec

private def strTypeIdMap (id : AtomId) : AtomId :=
  if id == LibsignalBinary.Proofs.Runtime.PanicHook.Payload.strTypeIdAtom.id then
    rNvXNtCs2kXltWtc1W_4core3anyReNtB2_3Any7type_idCsiKaSbYLw9fL_3stdAtom.id
  else if id == LibsignalBinary.Generated.PanicHook.cst16_off90Atom.id then
    cst16_off90Atom.id
  else id

theorem str_any_type_id_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (outPtr : BitVec 64) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit (pl.atomAddr rNvXNtCs2kXltWtc1W_4core3anyReNtB2_3Any7type_idCsiKaSbYLw9fL_3stdAtom.id)
      ctx (anyTypeIdSpec outPtr 0xb9f602dc5fe9f65c#64 0x24c161f26c70c1f1#64) := by
  let pl' := pullPlacement0 pl strTypeIdMap id
  have hcode : ctx ⊢ CodeAtomLoaded LibsignalBinary.Proofs.Runtime.PanicHook.Payload.strTypeIdAtom pl' :=
    Entails.trans (Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel))
      (AtomSep.ObjLink.CodeAtomLoaded.retag0
        (real := rNvXNtCs2kXltWtc1W_4core3anyReNtB2_3Any7type_idCsiKaSbYLw9fL_3stdAtom)
        (canon := LibsignalBinary.Proofs.Runtime.PanicHook.Payload.strTypeIdAtom)
        (idMap := strTypeIdMap) (symMap := id)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have hro : ctx ⊢ RODataAtomLoaded LibsignalBinary.Generated.PanicHook.cst16_off90Atom pl' :=
    Entails.trans (Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel))
      (AtomSep.ObjLink.RODataAtomLoaded.retag0
        (real := cst16_off90Atom) (canon := LibsignalBinary.Generated.PanicHook.cst16_off90Atom)
        (idMap := strTypeIdMap) (symMap := id)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have hok := LibsignalBinary.Proofs.Runtime.PanicHook.Payload.str_any_type_id_atom_ok
      (onExit := onExit) (pl := pl') (ctx := ctx) outPtr hcode hro
  simpa [pl', strTypeIdMap, anyTypeIdSpec, LibsignalBinary.Proofs.Runtime.PanicHook.Payload.anyTypeIdSpec] using hok

theorem string_any_type_id_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (outPtr : BitVec 64) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr rNvXNtCs2kXltWtc1W_4core3anyNtNtCshlmZ2E5RoO1_5alloc6string6StringNtB2_3Any7type_idCsiKaSbYLw9fL_3stdAtom.id)
      ctx (anyTypeIdSpec outPtr 0xa0e05221f587336a#64 0x59b7734c1ed48d49#64) :=
  LibsignalBinary.Proofs.Runtime.PanicHook.Payload.string_any_type_id_atom_ok outPtr
    (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk0; sep_cancel))
    (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk2; sep_cancel))

@[expose] def payloadAsStrSpec (dataPtr anyVtable strPtr strLen : BitVec 64) (dq : Dfrac) (fieldOff : Nat) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = dataPtr ∧ rb.x1 = anyVtable ∧ dataPtr.toNat % 8 = 0 ∧ dataPtr.toNat + fieldOff + 16 ≤ 2 ^ 64⌝ ∗
    ptsTo (dataPtr + BitVec.ofNat 64 fieldOff) dq (leBytes64 strPtr ++ leBytes64 strLen)
  post := fun _ rb' =>
    ⌜rb'.x0 = strPtr ∧ rb'.x1 = strLen⌝ ∗ ptsTo (dataPtr + BitVec.ofNat 64 fieldOff) dq (leBytes64 strPtr ++ leBytes64 strLen)
#derive_abi_frames payloadAsStrSpec

theorem payload_as_str_static_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dataPtr strPtr strLen : BitVec 64) (dq : Dfrac)
    (hplPh : PanicHookPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking14payload_as_str") ctx
      (payloadAsStrSpec dataPtr (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom.id) strPtr strLen dq 0) := by
  rw [hplPh.sym_ph_12]
  have hvtable : ctx ⊢ ptsToU64 (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom.id + 24#64) .discarded
      (pl.atomAddr rNvXNtCs2kXltWtc1W_4core3anyReNtB2_3Any7type_idCsiKaSbYLw9fL_3stdAtom.id) := by
    simpa [AtomSep.ObjLink.LinkPlacement.targetBase] using
      Entails.trans (Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel))
        (roDataAtomLoaded_abs64_target_slot (atom := lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom) (pl := pl) (off := 24)
          (tgt := .atom rNvXNtCs2kXltWtc1W_4core3anyReNtB2_3Any7type_idCsiKaSbYLw9fL_3stdAtom.id 0))
  exact LibsignalBinary.Proofs.Runtime.PanicHook.Payload.payload_as_str_atom_ok dataPtr
    (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom.id)
    (pl.atomAddr rNvXNtCs2kXltWtc1W_4core3anyReNtB2_3Any7type_idCsiKaSbYLw9fL_3stdAtom.id)
    strPtr strLen 0xb9f602dc5fe9f65c#64 0x24c161f26c70c1f1#64 dq 0 (Or.inl ⟨rfl, rfl, rfl⟩)
    (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk0; sep_cancel))
    hvtable (fun outPtr => str_any_type_id_atom_ok outPtr hctxEx)

theorem payload_as_str_string_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dataPtr strPtr strLen : BitVec 64) (dq : Dfrac)
    (hplPh : PanicHookPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking14payload_as_str") ctx
      (payloadAsStrSpec dataPtr (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_767Atom.id) strPtr strLen dq 8) := by
  rw [hplPh.sym_ph_12]
  exact LibsignalBinary.Proofs.Runtime.PanicHook.Payload.payload_as_str_string_atom_ok dataPtr strPtr strLen dq
    (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk0; sep_cancel))
    (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk0; sep_cancel))
    (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk2; sep_cancel))
    (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk3; sep_cancel))

/-! ## 2. `Adapter<Stderr>` & `Adapter<Cursor<&mut [u8]>>` `FmtWriteVtable`s -/

@[expose] def stderrRecv (_dataPtr : BitVec 64) (errBytes : List (BitVec 8)) (failed : Bool) : SepProp :=
  ⌜failed = false⌝ ∗ stderrStream errBytes

private def stderrAdapterIdMap (id : AtomId) : AtomId :=
  if id == LibsignalBinary.Proofs.Runtime.PanicHook.Fmt.adapterStderrAtom.id then
    rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtNtNtB6_3sys5stdio4unix6StderrENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6Atom.id
  else if id == LibsignalBinary.Proofs.Runtime.PanicHook.Fmt.stderrWriteAllAtom.id then
    rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_allBaAtom.id
  else id

theorem adapter_stderr_write_str_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dataPtr strPtr : BitVec 64) (sdq : Dfrac)
    (bs errBytes : List (BitVec 8))
    (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit (pl.atomAddr rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtNtNtB6_3sys5stdio4unix6StderrENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6Atom.id)
      ctx (fmtWriteStrSpec 192 stderrRecv (fun s bs s' f => f = false ∧ s' = s ++ bs) dataPtr strPtr sdq bs errBytes) := by
  let pl' := pullPlacement0 pl stderrAdapterIdMap id
  have hcode : ctx ⊢ CodeAtomLoaded LibsignalBinary.Proofs.Runtime.PanicHook.Fmt.adapterStderrAtom pl' :=
    Entails.trans (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel))
      (AtomSep.ObjLink.CodeAtomLoaded.retag0
        (real := rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtNtNtB6_3sys5stdio4unix6StderrENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6Atom)
        (canon := LibsignalBinary.Proofs.Runtime.PanicHook.Fmt.adapterStderrAtom)
        (idMap := stderrAdapterIdMap) (symMap := id)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have hven : ctx ⊢ AtomVeneersLoaded LibsignalBinary.Proofs.Runtime.PanicHook.Fmt.adapterStderrAtom pl' :=
    ctx_no_veneers _ (fun off => by simp [pl', stderrAdapterIdMap, hplPh.no_veneers])
  have hwa : AbiCallOk onExit (pl'.atomAddr LibsignalBinary.Proofs.Runtime.PanicHook.Fmt.stderrWriteAllAtom.id) ctx
      (LibsignalBinary.Proofs.Runtime.PanicHook.Fmt.unixStderrWriteAllSpec strPtr sdq bs errBytes) := by
    have hwa0 := unix_stderr_write_all_atom_ok (onExit := onExit) (pl := pl) (ctx := ctx) strPtr sdq bs errBytes
      (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel))
      (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk6; sep_cancel))
      (hplPh.no_veneers _ _) (fun s err => write_stderr_sym_ok sdq s err
        (Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel)) (Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel))
        (Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel)) (Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel))
        hplEx.sym_write hplEx.sym_cp hplEx.sym_cp_c hplEx.ndef_cp_c hplEx.sym_ret (hplPh.no_veneers _ _) (hplPh.no_veneers _ _) (hplPh.no_veneers _ _))
    have hspec : LibsignalBinary.Proofs.Cli.LinkPanicHookIo.unixStderrWriteAllSpec strPtr sdq bs errBytes =
        LibsignalBinary.Proofs.Runtime.PanicHook.Fmt.unixStderrWriteAllSpec strPtr sdq bs errBytes := rfl
    rw [hspec] at hwa0
    simpa [pl', stderrAdapterIdMap,
      show LibsignalBinary.Proofs.Runtime.PanicHook.Fmt.stderrWriteAllAtom.id ≠
        LibsignalBinary.Proofs.Runtime.PanicHook.Fmt.adapterStderrAtom.id by decide +kernel] using hwa0
  have hok := LibsignalBinary.Proofs.Runtime.PanicHook.Fmt.adapter_stderr_write_str_atom_ok
    (onExit := onExit) (pl := pl') (ctx := ctx) dataPtr strPtr sdq bs errBytes hcode hven hwa
  have hrecv : LibsignalBinary.Proofs.Runtime.PanicHook.Fmt.stderrRecv = stderrRecv := rfl
  rw [hrecv] at hok
  simpa [pl', stderrAdapterIdMap] using hok

@[expose] def stderrFmtVtable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (h55_bnd : (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_55Atom.id).toNat + 0x20 ≤ 2 ^ 64)
    (h55_al : (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_55Atom.id).toNat % 8 = 0)
    (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    FmtWriteVtable onExit ctx (List (BitVec 8)) where
  vtablePtr := pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_55Atom.id
  writeStrFn := pl.atomAddr rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtNtNtB6_3sys5stdio4unix6StderrENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6Atom.id
  stackNeed := 192
  recv := stderrRecv
  onWrite := fun s bs s' f => f = false ∧ s' = s ++ bs
  hvtable_bound := h55_bnd
  hvtable_align := h55_al
  hvtable_slot := by
    simpa [ptsToU64, AtomSep.ObjLink.LinkPlacement.targetBase] using Entails.trans (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk5; sep_cancel))
      (roDataAtomLoaded_abs64_target_slot (atom := lanon_1699e6c0cf99637dfdb5a66151c647f0_55Atom) (pl := pl) (off := 24)
        (tgt := .atom rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtNtNtB6_3sys5stdio4unix6StderrENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6Atom.id 0))
  hwrite_str := fun dp sp sdq bs errBytes => adapter_stderr_write_str_atom_ok dp sp sdq bs errBytes hplPh hplEx hctxPh hctxEx

theorem reclaim_adapter32 (s a b : BitVec 64) :
    (ptsToU64 s .full a ∗ ptsToU64 (s + 8#64) .full b ∗ ptsToUninit (s + 16#64) 16) ⊢ |==> ptsToUninit s 32 := by
  dsimp only [ptsToU64]
  have hm : (ptsTo s .full (leBytes64 a) ∗ ptsTo (s + 8#64) .full (leBytes64 b)) = ptsTo s .full (leBytes64 a ++ leBytes64 b) :=
    (ptsTo_append (addr := s) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)).symm
  rw [← sepConj_assoc, hm]
  refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full _ _)) (Entails.trans (bupd_frame_r _ _) ?_)
  rw [show (leBytes64 a ++ leBytes64 b).length = 16 by rfl, ← ptsToUninit_add (by decide : 16 + 16 ≤ 2 ^ 64)]; exact Entails.rfl

@[expose] def cursorRecv (pl : LinkPlacement) (cursorPtr bufPtr dataPtr : BitVec 64)
    (written : List (BitVec 8)) (failed : Bool) : SepProp :=
  if failed then
    ptsToU64 dataPtr .full cursorPtr ∗ ptsToU64 (dataPtr + 8#64) .full (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id) ∗
    ptsToUninit cursorPtr 24 ∗ ptsToUninit bufPtr 512
  else
    ⌜written.length ≤ 512 ∧ dataPtr.toNat % 8 = 0 ∧ dataPtr.toNat + 16 ≤ 2 ^ 64 ∧ cursorPtr.toNat % 8 = 0 ∧ cursorPtr.toNat + 24 ≤ 2 ^ 64 ∧ bufPtr.toNat + 512 ≤ 2 ^ 64⌝ ∗
    ptsToU64 dataPtr .full cursorPtr ∗ ptsToU64 (dataPtr + 8#64) .full 0#64 ∗ ptsToU64 cursorPtr .full bufPtr ∗
    ptsToU64 (cursorPtr + 8#64) .full 512#64 ∗ ptsToU64 (cursorPtr + 16#64) .full (BitVec.ofNat 64 written.length) ∗
    ptsTo bufPtr .full written ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 written.length) (512 - written.length)

abbrev adapterCursorWriteStrAtom :=
  rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterINtNtNtCs2kXltWtc1W_4core2io6cursor6CursorQShEENtNtB15_3fmt5Write9write_strB6Atom

theorem adapter_cursor_write_str_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (cursorPtr bufPtr dataPtr strPtr : BitVec 64) (sdq : Dfrac)
    (bs written : List (BitVec 8))
    (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit (pl.atomAddr adapterCursorWriteStrAtom.id) ctx
      (fmtWriteStrSpec 96 (cursorRecv pl cursorPtr bufPtr)
        (fun s bs s' f => (f = false ∧ s' = s ++ bs) ∨ f = true) dataPtr strPtr sdq bs written) := by
  have hmcpy_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl := Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel)
  have hok := LibsignalBinary.Proofs.Runtime.PanicHook.Fmt.adapter_cursor_write_str_atom_ok
    (onExit := onExit) (pl := pl) (ctx := ctx) cursorPtr bufPtr dataPtr strPtr sdq bs written
    (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk0; sep_cancel))
    (ctx_no_veneers _ (hplPh.no_veneers _))
    (fun srcBs => AbiCallOk.mono_ctx hmcpy_ctx (memcpy_uninit_sym_ok (onExit := onExit) sdq srcBs hplEx.sym_memcpy))
  have hrecv : LibsignalBinary.Proofs.Runtime.PanicHook.Fmt.cursorRecv
      (pl.atomAddr LibsignalBinary.Proofs.Runtime.PanicHook.Fmt.writeZeroErrAtom.id) cursorPtr bufPtr =
      cursorRecv pl cursorPtr bufPtr := by
    funext dp w f; simp only [LibsignalBinary.Proofs.Runtime.PanicHook.Fmt.cursorRecv, cursorRecv,
      LibsignalBinary.Proofs.Runtime.PanicHook.Fmt.writeZeroErrAtom, hplEx.alias_lanon_381]
  rw [hrecv] at hok
  exact AbiCallOk.mono_stackNeed (by omega : 80 ≤ 96) hok

@[expose] def cursorFmtVtable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (cursorPtr bufPtr : BitVec 64)
    (h52_bnd : (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_52Atom.id).toNat + 0x20 ≤ 2 ^ 64)
    (h52_al : (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_52Atom.id).toNat % 8 = 0)
    (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    FmtWriteVtable onExit ctx (List (BitVec 8)) where
  vtablePtr := pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_52Atom.id
  writeStrFn := pl.atomAddr adapterCursorWriteStrAtom.id
  stackNeed := 96
  recv := cursorRecv pl cursorPtr bufPtr
  onWrite := fun s bs s' f => (f = false ∧ s' = s ++ bs) ∨ f = true
  hvtable_bound := h52_bnd
  hvtable_align := h52_al
  hvtable_slot := by
    simpa [ptsToU64, AtomSep.ObjLink.LinkPlacement.targetBase] using Entails.trans (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk3; sep_cancel))
      (roDataAtomLoaded_abs64_target_slot (atom := lanon_1699e6c0cf99637dfdb5a66151c647f0_52Atom) (pl := pl) (off := 24) (tgt := .atom adapterCursorWriteStrAtom.id 0))
  hwrite_str := fun dp sp sdq bs written => adapter_cursor_write_str_atom_ok cursorPtr bufPtr dp sp sdq bs written hplPh hplEx hctxPh hctxEx

/-! ## 3. `<usize as Display>::fmt`, `<&Location as Display>::fmt`, & 4-Arg Panic Message `fmt::write` -/

/-- Exact bytes formatted by `Location::Display::fmt` (`file:line:col`). -/
@[expose] def locDisplayBytes (fileBytes : List (BitVec 8)) (line col : BitVec 32) : List (BitVec 8) :=
  fileBytes ++ [0x3a#8] ++ Arm64.formatDecimalNat line.toNat ++
    [0x3a#8] ++ Arm64.formatDecimalNat col.toNat

/-- Exact bytes formatted by the 4-argument panic message template (`str1_1_off42dAtom`). -/
@[expose] def panicMsg4ArgsBytes (nameBytes fileBytes msgBytes : List (BitVec 8))
    (tidVal : BitVec 64) (line col : BitVec 32) : List (BitVec 8) :=
  [0x0a#8, 0x74#8, 0x68#8, 0x72#8, 0x65#8, 0x61#8, 0x64#8, 0x20#8, 0x27#8] ++
    nameBytes ++ [0x27#8, 0x20#8, 0x28#8] ++ Arm64.formatDecimalNat tidVal.toNat ++
    [0x29#8, 0x20#8, 0x70#8, 0x61#8, 0x6e#8, 0x69#8, 0x63#8, 0x6b#8, 0x65#8, 0x64#8,
      0x20#8, 0x61#8, 0x74#8, 0x20#8] ++
    locDisplayBytes fileBytes line col ++ [0x3a#8, 0x0a#8] ++ msgBytes ++ [0x0a#8]

private theorem max80_le (a b : Nat) (h : 112 ≤ a) : Nat.max 80 b ≤ (a + Nat.max 160 b) - 112 := by
  simp only [Nat.max_def]; split <;> split <;> omega
private theorem vt_le (a b : Nat) (h : 112 ≤ a) : b ≤ (a + Nat.max 160 b) - 112 := by
  simp only [Nat.max_def]; split <;> omega

private theorem ro_slice {pl : LinkPlacement} {ctx : SepProp} {atom : ObjDataAtom}
    (hro : ctx ⊢ RODataAtomLoaded atom pl) (off len : Nat) (bs : List (BitVec 8))
    (hb : off + len ≤ atom.size := by decide) (hrel : atom.relocs = [] := by decide)
    (hsz : atom.bytes.length = atom.size := by decide) (heq : (atom.bytes.drop off).take len = bs := by decide) :
    ctx ⊢ ptsTo (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded bs := by
  have hex := roDataAtomLoaded_extract_slice (atom := atom) (pl := pl) (off := off) (len := len) hb hrel hsz
  rw [heq] at hex; exact Entails.trans hro hex

private theorem ro_lit {pl : LinkPlacement} {ctx : SepProp} {atom : ObjDataAtom}
    (hro : ctx ⊢ RODataAtomLoaded atom pl) (off len : Nat) (bs : List (BitVec 8))
    (hb : (off + 1) + len ≤ atom.size := by decide) (hrel : atom.relocs = [] := by decide)
    (hsz : atom.bytes.length = atom.size := by decide) (heq : (atom.bytes.drop (off + 1)).take len = bs := by decide) :
    ctx ⊢ ptsTo ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 1#64) .discarded bs := by
  rw [add_off_1]; exact ro_slice hro (off + 1) len bs hb hrel hsz heq

private theorem step_ro_lit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (vt : FmtWriteVtable onExit ctx (List (BitVec 8)))
    (happend : ∀ s bs s', vt.onWrite s bs s' false → s' = s ++ bs)
    (rb rb_m : MachineRegs) (cap : Nat) (invRes : SepProp) (dataPtr argsPtr : BitVec 64)
    (s targetBs : List (BitVec 8))
    (atom : ObjDataAtom) (off idx : Nat) (tag : BitVec 8) (litBs : List (BitVec 8))
    (hsp : rb.sp.toNat % 16 = 0) (hsp_b : 112 ≤ rb.sp.toNat) (hcap112 : 112 ≤ cap) (hcap_vt : vt.stackNeed ≤ cap - 112)
    (hb48 : (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48) (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded atom pl) (hx22 : rb_m.x22 = pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (hregs : FmtBytesRegs vt rb rb_m dataPtr argsPtr idx)
    (hk : ∀ rb_n : MachineRegs, rb_n.x22 = pl.atomAddr atom.id + BitVec.ofNat 64 (off + 1 + litBs.length) → FmtBytesRegs vt rb rb_n dataPtr argsPtr idx →
      Reaches onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id + 104#64)
        (ctx ∗ regsOwn rb_n ∗ FmtBytesFrame vt rb cap invRes dataPtr (s ++ litBs) false)
        (FmtBytesPost vt rb cap invRes dataPtr targetBs))
    (htne : tag ≠ 0#8 := by decide) (hteq : tag = BitVec.ofNat 8 litBs.length := by decide) (hlen : litBs.length < 128 := by decide)
    (hsub : off + 1 + litBs.length ≤ atom.size := by decide) (hrel : atom.relocs = [] := by decide) (hsz : atom.bytes.length = atom.size := by decide)
    (htag_bs : (atom.bytes.drop off).take 1 = [tag] := by decide) (hlit_bs : (atom.bytes.drop (off + 1)).take litBs.length = litBs := by decide) :
    Reaches onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id + 104#64)
      (ctx ∗ regsOwn rb_m ∗ FmtBytesFrame vt rb cap invRes dataPtr s false)
      (FmtBytesPost vt rb cap invRes dataPtr targetBs) := by
  refine fmt_bytes_step_68 vt rb rb_m cap invRes dataPtr argsPtr s targetBs atom off idx tag htne hcode (ro_slice hro off 1 [tag] (by omega) hrel hsz htag_bs) hx22 hregs fun r1 hx2_1 hx8_1 hr1 => ?_
  rw [hteq] at hx8_1
  refine fmt_bytes_lit_at_74 vt happend rb r1 cap invRes dataPtr argsPtr _ s targetBs litBs idx hsp hsp_b hcap112 hcap_vt hlen (rodata_off_lit_bnd hb48 hsub) hcode (ro_lit hro off litBs.length litBs hsub hrel hsz hlit_bs) hx2_1 hx8_1 hr1 fun r2 hx22_2 hr2 => ?_
  rw [add_off_lit] at hx22_2; exact hk r2 hx22_2 hr2

private theorem step_ro_arg {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (vt : FmtWriteVtable onExit ctx (List (BitVec 8))) (rb rb_m : MachineRegs) (cap argStack : Nat) (invRes argRes restRes slotRest : SepProp)
    (dataPtr argsPtr valPtr fmtFn : BitVec 64) (s targetBs argBytes : List (BitVec 8)) (atom : ObjDataAtom) (off idx : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_b : 112 ≤ rb.sp.toNat) (hcap112 : 112 ≤ cap) (hcap_arg : argStack ≤ cap - 112)
    (hslot_al : (argsPtr + BitVec.ofNat 64 (16 * idx)).toNat % 8 = 0)
    (hslot_eq : invRes = (ptsTo (argsPtr + BitVec.ofNat 64 (16 * idx)) .full (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ slotRest))
    (hres_eq : invRes = (argRes ∗ restRes)) (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl) (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hfmt_fn : ∀ (fmtPtr : BitVec 64), fmtPtr.toNat % 8 = 0 → fmtPtr.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit fmtFn ctx (fmtBytesArgSpec vt argStack argRes argBytes valPtr fmtPtr dataPtr s))
    (hx22 : rb_m.x22 = pl.atomAddr atom.id + BitVec.ofNat 64 off) (hregs : FmtBytesRegs vt rb rb_m dataPtr argsPtr idx)
    (hk : ∀ rb_n : MachineRegs, rb_n.x22 = pl.atomAddr atom.id + BitVec.ofNat 64 (off + 1) → FmtBytesRegs vt rb rb_n dataPtr argsPtr (idx + 1) →
      Reaches onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id + 104#64)
        (ctx ∗ regsOwn rb_n ∗ FmtBytesFrame vt rb cap invRes dataPtr (s ++ argBytes) false)
        (FmtBytesPost vt rb cap invRes dataPtr targetBs))
    (hidx_lt : 16 * idx < 2 ^ 64 := by decide) (hb : off + 1 ≤ atom.size := by decide) (hrel : atom.relocs = [] := by decide)
    (hsz : atom.bytes.length = atom.size := by decide) (htag_bs : (atom.bytes.drop off).take 1 = [0xc0#8] := by decide) :
    Reaches onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id + 104#64)
      (ctx ∗ regsOwn rb_m ∗ FmtBytesFrame vt rb cap invRes dataPtr s false)
      (FmtBytesPost vt rb cap invRes dataPtr targetBs) := by
  refine fmt_bytes_step_68 vt rb rb_m cap invRes dataPtr argsPtr s targetBs atom off idx 0xc0#8 (by decide) hcode (ro_slice hro off 1 [0xc0#8] hb hrel hsz htag_bs) hx22 hregs fun r1 hx2_1 hx8_1 hr1 => ?_
  refine fmt_bytes_arg_at_74 vt rb r1 cap argStack invRes argRes restRes slotRest dataPtr argsPtr _ valPtr fmtFn .full s targetBs argBytes idx hsp hsp_b hcap112 hcap_arg hidx_lt hslot_al hslot_eq hres_eq hcode hfmt_fn hx2_1 hx8_1 hr1 fun r2 hx22_2 hr2 => ?_
  rw [add_off_1] at hx22_2; exact hk r2 hx22_2 hr2

theorem reclaim_quad16 (s : BitVec 64) (b0 b1 b2 b3 : List (BitVec 8))
    (h0 : b0.length = 16 := by simp) (h1 : b1.length = 16 := by simp)
    (h2 : b2.length = 16 := by simp) (h3 : b3.length = 16 := by simp) :
    (ptsTo s .full b0 ∗ ptsTo (s + 16#64) .full b1 ∗ ptsTo (s + 32#64) .full b2 ∗ ptsTo (s + 48#64) .full b3) ⊢ |==> ptsToUninit s 64 := by
  have hm01 : (ptsTo s .full b0 ∗ ptsTo (s + 16#64) .full b1) = ptsTo s .full (b0 ++ b1) := by
    rw [← (by simp [h0] : BitVec.ofNat 64 b0.length = 16#64)]; exact (ptsTo_append (addr := s) (dq := .full) (bs1 := b0) (bs2 := b1) (by omega)).symm
  have hm23 : (ptsTo (s + 32#64) .full b2 ∗ ptsTo (s + 48#64) .full b3) = ptsTo (s + 32#64) .full (b2 ++ b3) := by
    rw [← (by rw [BitVec.add_assoc]; rfl : (s + 32#64) + 16#64 = s + 48#64), ← (by simp [h2] : BitVec.ofNat 64 b2.length = 16#64)]
    exact (ptsTo_append (addr := s + 32#64) (dq := .full) (bs1 := b2) (bs2 := b3) (by omega)).symm
  have hm : (ptsTo s .full (b0 ++ b1) ∗ ptsTo (s + 32#64) .full (b2 ++ b3)) = ptsTo s .full ((b0 ++ b1) ++ (b2 ++ b3)) := by
    rw [← (by simp [h0, h1] : BitVec.ofNat 64 (b0 ++ b1).length = 32#64)]
    exact (ptsTo_append (addr := s) (dq := .full) (bs1 := b0 ++ b1) (bs2 := b2 ++ b3) (by simp [h0, h1, h2, h3])).symm
  rw [← sepConj_assoc, hm01, hm23, hm]
  have hlen64 : ((b0 ++ b1) ++ (b2 ++ b3)).length = 64 := by simp [h0, h1, h2, h3]
  have hu := ptsTo_uninit_of_full s ((b0 ++ b1) ++ (b2 ++ b3)); rw [hlen64] at hu; exact hu

theorem usize_display_bytes_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (vt : FmtWriteVtable onExit ctx (List (BitVec 8)))
    (happend : ∀ s bs s', vt.onWrite s bs s' false → s' = s ++ bs)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 64) (fmtPtr dataPtr : BitVec 64) (s : List (BitVec 8))
    (hval_al : valPtr.toNat % 8 = 0) (hfmt_al : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hplPh : PanicHookPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "_RNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmt") ctx
      (fmtBytesArgSpec vt (80 + Nat.max 160 vt.stackNeed) (ptsToU64 valPtr vdq v)
        (Arm64.formatDecimalNat v.toNat) valPtr fmtPtr dataPtr s) := by
  have hd := display_usize_sym_ok onExit pl ctx vt valPtr vdq v fmtPtr dataPtr .full defaultFmtFlags 0#16 s hplPh.sym_display_usize
    (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel)) (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel))
    (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk5; sep_cancel)) hplPh.sym_pad_integral
    (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel)) (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel))
    (hplPh.no_veneers _ _) (hplPh.no_veneers _ _) (hplPh.no_veneers _ _)
  intro rb cap hsp hcap; refine Reaches.mono_pre ?_ (Reaches.mono_post (fun _ => ?_) (hd rb cap hsp hcap))
  · dsimp only [fmtBytesArgSpec, displayU64Spec]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    exact pure_sepConj_elim_left fun ⟨hx0, hx1⟩ => pure_sepConj_intro_left ⟨hx0, hx1, hval_al, hfmt_al, hfmt_bnd, by decide, by decide⟩ Entails.rfl
  · refine sepConj_mono_right _ (sepExists_mono fun _ => ?_); dsimp only [displayU64Spec, fmtBytesArgSpec]; sep_cancel
    exact sepExists_mono fun failed => sepExists_mono fun s' =>
      pure_sepConj_elim_left fun ⟨hw, htr⟩ =>
        pure_sepConj_intro_left ⟨fun hf => happend s (Arm64.formatDecimalNat v.toNat) s' (hf ▸ hw), htr⟩ Entails.rfl

@[expose] def fmtWriteBytesSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : FmtWriteVtable onExit ctx (List (BitVec 8))) (stackNeed : Nat) (invRes : SepProp)
    (dataPtr tplPtr argsPtr : BitVec 64) (s outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x0 = dataPtr ∧ rb.x1 = vt.vtablePtr ∧ rb.x2 = tplPtr ∧ rb.x3 = argsPtr⌝ ∗ invRes ∗ vt.recv dataPtr s false
  post := fun _ rb' => invRes ∗ ∃ₛ failed : Bool, ∃ₛ s' : List (BitVec 8),
    ⌜(failed = false → s' = s ++ outBytes) ∧ rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
    vt.recv dataPtr s' failed

#derive_abi_frames fmtWriteBytesSpec

private abbrev locArgsRes (pl : LinkPlacement) (argsPtr fileRefPtr locPtr filePtr : BitVec 64) (fileBytes : List (BitVec 8)) (line col : BitVec 32) : SepProp :=
  ptsTo argsPtr .full (leBytes64 fileRefPtr ++ leBytes64 (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsiKaSbYLw9fL_3stdAtom.id)) ∗
  ptsTo (argsPtr + 16#64) .full (leBytes64 (locPtr + 16#64) ++ leBytes64 (pl.symAddr "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt")) ∗
  ptsTo (argsPtr + 32#64) .full (leBytes64 (locPtr + 20#64) ++ leBytes64 (pl.symAddr "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt")) ∗
  ptsTo fileRefPtr .full (leBytes64 filePtr ++ leBytes64 (BitVec.ofNat 64 fileBytes.length)) ∗
  ptsTo filePtr .discarded fileBytes ∗ ptsToU32 (locPtr + 16#64) .discarded line ∗ ptsToU32 (locPtr + 20#64) .discarded col

set_option maxRecDepth 4000 in
private theorem loc_fmt_write_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (vt : FmtWriteVtable onExit ctx (List (BitVec 8)))
    (happend : ∀ s bs s', vt.onWrite s bs s' false → s' = s ++ bs)
    (dataPtr argsPtr fileRefPtr locPtr filePtr : BitVec 64) (fileBytes s : List (BitVec 8)) (line col : BitVec 32)
    (hargs_al : argsPtr.toNat % 8 = 0) (_hargs_bnd : argsPtr.toNat + 48 ≤ 2 ^ 64) (hfref_al : fileRefPtr.toNat % 8 = 0) (hfref_bnd : fileRefPtr.toNat + 16 ≤ 2 ^ 64)
    (hloc_al : locPtr.toNat % 8 = 0) (hloc_bnd : locPtr.toNat + 24 ≤ 2 ^ 64) (hfile_bnd : filePtr.toNat + fileBytes.length ≤ 2 ^ 64)
    (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
      (fmtWriteBytesSpec vt (144 + Nat.max 160 vt.stackNeed)
        (locArgsRes pl argsPtr fileRefPtr locPtr filePtr fileBytes line col)
        dataPtr (pl.atomAddr str1_1_off1979Atom.id) argsPtr s (locDisplayBytes fileBytes line col)) := by
  rw [hplPh.sym_fmt_write]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl := Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel)
  have hro := Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk2; sep_cancel : PanicHookLoadedCtx pl ⊢ RODataAtomLoaded str1_1_off1979Atom pl)
  have hb48 := Entails.trans hro (roDataAtomLoaded_bounds str1_1_off1979Atom pl)
  let cap := 144 + Nat.max 160 vt.stackNeed
  have hloc16_al4 : (locPtr + 16#64).toNat % 4 = 0 := by have := align8_add locPtr 16 hloc_al rfl (by omega); omega
  have hloc20_al4 : (locPtr + 20#64).toNat % 4 = 0 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 20 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : locPtr.toNat + 20 < 2 ^ 64)]; omega
  let targetBs := s ++ locDisplayBytes fileBytes line col
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [fmtWriteBytesSpec]
  refine Reaches.mono_pre (P' := ⌜_ ∧ (pl.atomAddr str1_1_off1979Atom.id).toNat + 8 ≤ 2 ^ 48⌝ ∗ _)
    (Entails.trans (AtomSep.assert_pure_left (Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢ ctx ∗ _) (Entails.trans (AtomSep.sepConj_elim_left _ _) hb48))) Entails.rfl) (Reaches.pure_left fun ⟨_, h1979_b48⟩ => ?_)
  refine Reaches.mono_pre (P' := ⌜rb.x0 = dataPtr ∧ rb.x1 = vt.vtablePtr ∧ rb.x2 = pl.atomAddr str1_1_off1979Atom.id ∧ rb.x3 = argsPtr⌝ ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ locArgsRes pl argsPtr fileRefPtr locPtr filePtr fileBytes line col ∗ vt.recv dataPtr s false))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hx3⟩ => ?_)
  have ht0 := ro_slice hro 0 1 [0xc0#8]; rw [BitVec.add_zero] at ht0; have hcap112 : 112 ≤ cap := by dsimp [cap]; omega
  refine fmt_bytes_entry vt rb cap _ dataPtr _ argsPtr s targetBs 0xc0#8 hsp hcap112 hargs_al (by decide) hx0 hx1 hx2 hx3 hcode ht0 fun r0 hsp_b hx2_0 hx8_0 hr0 => ?_
  refine fmt_bytes_arg_at_74 vt rb r0 cap (Nat.max 80 vt.stackNeed) _ (ptsTo fileRefPtr .full (leBytes64 filePtr ++ leBytes64 (BitVec.ofNat 64 fileBytes.length)) ∗ ptsTo filePtr .discarded fileBytes) _ _ dataPtr argsPtr
    (pl.atomAddr str1_1_off1979Atom.id + 0#64) fileRefPtr _ .full s targetBs fileBytes 0 hsp hsp_b hcap112 (max80_le 144 vt.stackNeed (by decide)) (by decide)
    (by rw [BitVec.add_zero]; exact hargs_al) (by dsimp only [locArgsRes]; rw [BitVec.add_zero]) (by dsimp only [locArgsRes]; sep_perm) hcode
    (fun fp hfa hfb => fmtBytesArgSpec_of_fmtArgSpec vt happend _ _ fileBytes fileRefPtr fp dataPtr s (ref_str_display_ph_atom_ok vt fileRefPtr filePtr fp dataPtr .full .discarded fileBytes s hfref_al hfref_bnd hfa hfb hfile_bnd hplPh hplEx hctxPh hctxEx))
    (by rw [BitVec.add_zero]; exact hx2_0) hx8_0 hr0 fun r1 hx22_1 hr1 => ?_
  rw [add_off_1] at hx22_1
  refine step_ro_lit vt happend rb r1 cap _ dataPtr argsPtr _ targetBs str1_1_off1979Atom 1 1 0x01#8 [0x3a#8] hsp hsp_b hcap112 (vt_le 144 vt.stackNeed (by decide)) h1979_b48 hcode hro hx22_1 hr1 fun r2 hx22_2 hr2 => ?_
  refine step_ro_arg vt rb r2 cap (32 + Nat.max 160 vt.stackNeed) _ (ptsToU32 (locPtr + 16#64) .discarded line) _ _ dataPtr argsPtr (locPtr + 16#64) _
    _ targetBs (Arm64.formatDecimalNat line.toNat) str1_1_off1979Atom 3 1 hsp hsp_b hcap112 (by dsimp [cap]; omega) (align8_add argsPtr 16 hargs_al rfl (by omega))
    (by dsimp only [locArgsRes]; sep_perm) (by dsimp only [locArgsRes]; sep_perm) hcode hro
    (fun fp hfa hfb => u32_display_bytes_sym_ok vt happend (locPtr + 16#64) .discarded line fp dataPtr _ hloc16_al4 hfa hfb hplPh hplEx hctxPh hctxEx) hx22_2 hr2 fun r3 hx22_3 hr3 => ?_
  refine step_ro_lit vt happend rb r3 cap _ dataPtr argsPtr _ targetBs str1_1_off1979Atom 4 2 0x01#8 [0x3a#8] hsp hsp_b hcap112 (vt_le 144 vt.stackNeed (by decide)) h1979_b48 hcode hro hx22_3 hr3 fun r4 hx22_4 hr4 => ?_
  refine step_ro_arg vt rb r4 cap (32 + Nat.max 160 vt.stackNeed) _ (ptsToU32 (locPtr + 20#64) .discarded col) _ _ dataPtr argsPtr (locPtr + 20#64) _
    _ targetBs (Arm64.formatDecimalNat col.toNat) str1_1_off1979Atom 6 2 hsp hsp_b hcap112 (by dsimp [cap]; omega) (align8_add argsPtr 32 hargs_al rfl (by omega))
    (by dsimp only [locArgsRes]; sep_perm) (by dsimp only [locArgsRes]; sep_perm) hcode hro
    (fun fp hfa hfb => u32_display_bytes_sym_ok vt happend (locPtr + 20#64) .discarded col fp dataPtr _ hloc20_al4 hfa hfb hplPh hplEx hctxPh hctxEx) hx22_4 hr4 fun r5 hx22_5 hr5 => ?_
  exact fmt_bytes_end_68 vt rb r5 cap _ dataPtr argsPtr _ targetBs (by dsimp only [targetBs, locDisplayBytes]; simp only [List.append_assoc]) str1_1_off1979Atom 7 3 hsp hsp_b hcap112 hcode (ro_slice hro 7 1 [0x00#8]) hx22_5 hr5

private def locDispSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsiKaSbYLw9fL_3stdAtom.id
  | 1 => pl.gotSlot (.sym "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false)
  | 2 => pl.atomAddr str1_1_off1979Atom.id
  | 3 => pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write"
  | 4 => pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtB8_5panic8location8LocationNtB6_7Display3fmtCsiKaSbYLw9fL_3stdAtom.id
  | _ => 0#64

private def locDispStackOf (vtStack : Nat) : SymId → Nat
  | 3 => 144 + Nat.max 160 vtStack
  | _ => 224 + Nat.max 160 vtStack

private theorem merge_u64_pair (p a b : BitVec 64) :
    (ptsTo p .full (leBytes64 a) ∗ ptsTo (p + 8#64) .full (leBytes64 b)) =
      ptsTo p .full (leBytes64 a ++ leBytes64 b) :=
  (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)).symm

private theorem midAlloca64_eq (ab : AllocaId → BitVec 64) :
    midAllocaRes arm64V4Arch.logic cliPhLocationDisp_l2.allocas ab =
      (⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 64) := by
  change midAllocaRes arm64V4Arch.logic [{ size := 64, align := 16 }] ab = _
  rw [midAllocaRes_singleton]
  change (⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 64 ∗ AtomSep.emp) = _
  rw [AtomSep.sepConj_emp]

private theorem midAlloca64_elim {ab : AllocaId → BitVec 64} {F Q : SepProp}
    (hAb : FrameChunksAbLayout cliPhLocationDisp_hints.frameSize cliPhLocationDisp_hints.chunks ab)
    (hk : (ab 0).toNat % 8 = 0 → (ab 0).toNat + 64 ≤ 2 ^ 64 →
      (F ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
        ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
        ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 8) ⊢ Q) :
    (F ∗ midAllocaRes arm64V4Arch.logic cliPhLocationDisp_l2.allocas ab) ⊢ Q := by
  rcases hAb with ⟨entrySp, hsp16, hEq⟩
  have hOff : ProofLib.V4.L1.intToBv64
      ((frameChunkAllocaOffAux (-↑cliPhLocationDisp_hints.frameSize) 0
        cliPhLocationDisp_hints.chunks).getD (-↑cliPhLocationDisp_hints.frameSize)) = -80#64 := by
    decide +kernel
  have hab0 : ab 0 = entrySp - 80#64 := by
    rw [hEq]; dsimp only [frameChunksAb, frameChunkAllocaOff]; rw [hOff, ← BitVec.sub_eq_add_neg]
  have hal8 : (ab 0).toNat % 8 = 0 := by
    rw [hab0, BitVec.toNat_sub]; have := entrySp.isLt; simp only [BitVec.toNat_ofNat]; omega
  rw [midAlloca64_eq]
  refine Entails.trans (Q := ⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗ (F ∗ ptsToUninit (ab 0) 64))
    (by sep_perm) (pure_sepConj_elim_left fun hbnd => ?_)
  have hsplit : ptsToUninit (ab 0) 64 =
      (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
        ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
        ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 8) := by
    have step (off rem : Nat) (h : 8 + rem ≤ 2 ^ 64) :
        ptsToUninit (ab 0 + BitVec.ofNat 64 off) (8 + rem) =
          (ptsToUninit (ab 0 + BitVec.ofNat 64 off) 8 ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 (off + 8)) rem) := by
      simpa [BitVec.add_assoc, BitVec.ofNat_add] using ptsToUninit_add (addr := ab 0 + BitVec.ofNat 64 off) h
    have h0 := ptsToUninit_add (addr := ab 0) (m := 8) (n := 56) (by decide +kernel)
    rw [h0, step 8 48 (by decide +kernel), step 16 40 (by decide +kernel), step 24 32 (by decide +kernel),
      step 32 24 (by decide +kernel), step 40 16 (by decide +kernel), step 48 8 (by decide +kernel)]
  rw [hsplit]; exact Entails.trans (by sep_perm) (hk hal8 hbnd)

theorem location_display_bytes_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (vt : FmtWriteVtable onExit ctx (List (BitVec 8)))
    (happend : ∀ s bs s', vt.onWrite s bs s' false → s' = s ++ bs)
    (refLocPtr locPtr filePtr fmtPtr dataPtr : BitVec 64) (ldq : Dfrac)
    (fileBytes s : List (BitVec 8)) (line col : BitVec 32)
    (_href_al : refLocPtr.toNat % 8 = 0) (_href_bnd : refLocPtr.toNat + 8 ≤ 2 ^ 64)
    (hloc_al : locPtr.toNat % 8 = 0) (hloc_bnd : locPtr.toNat + 24 ≤ 2 ^ 64) (hfile_bnd : filePtr.toNat + fileBytes.length ≤ 2 ^ 64)
    (_hfmt_al : fmtPtr.toNat % 8 = 0) (_hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtB8_5panic8location8LocationNtB6_7Display3fmtCsiKaSbYLw9fL_3stdAtom.id)
      ctx (fmtBytesArgSpec vt (224 + Nat.max 160 vt.stackNeed)
        (ptsToU64 refLocPtr ldq locPtr ∗ locDataRes locPtr filePtr fileBytes line col)
        (locDisplayBytes fileBytes line col) refLocPtr fmtPtr dataPtr s) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtB8_5panic8location8LocationNtB6_7Display3fmtCsiKaSbYLw9fL_3stdAtom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk0; sep_cancel)
  have hgot_u32 : ctx ⊢ GotSlotFrozen pl (.sym "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false) :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk6; sep_cancel)
  let stackOf := locDispStackOf vt.stackNeed
  let u32Got := pl.gotSlot (.sym "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false)
  let u32Fn := pl.symAddr "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt"
  let strDispFn := pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsiKaSbYLw9fL_3stdAtom.id
  let tplPtr := pl.atomAddr str1_1_off1979Atom.id
  let ext0 := Arm64EnvCtx.empty (locDispSymAddr pl) cliPhLocationDisp_ccTable
  have hExt0 : Arm64ExtSound onExit ctx ext0 stackOf .sysv :=
    arm64ExtSound_empty (locDispSymAddr pl) cliPhLocationDisp_ccTable stackOf
  let Idx := { s0 : BitVec 64 // s0.toNat % 8 = 0 ∧ s0.toNat + 64 ≤ 2 ^ 64 }
  let fwSpec : Idx → AbiSpec := fun p =>
    fmtWriteBytesSpec vt (144 + Nat.max 160 vt.stackNeed)
      (locArgsRes pl (p.1 + 16#64) p.1 locPtr filePtr fileBytes line col)
      dataPtr tplPtr (p.1 + 16#64) s (locDisplayBytes fileBytes line col)
  let fwPre : Idx → List (BitVec 64) → SepProp := fun p xs =>
    ⌜xs = [dataPtr, vt.vtablePtr, tplPtr, p.1 + 16#64]⌝ ∗
    locArgsRes pl (p.1 + 16#64) p.1 locPtr filePtr fileBytes line col ∗ vt.recv dataPtr s false
  let fwPost : Idx → List (BitVec 64) → List (BitVec 64) → SepProp := fun p _ rs =>
    locArgsRes pl (p.1 + 16#64) p.1 locPtr filePtr fileBytes line col ∗
    ∃ₛ failed : Bool, ∃ₛ s' : List (BitVec 8),
      ⌜(failed = false → s' = s ++ locDisplayBytes fileBytes line col) ∧
        (rs.headD 0#64).truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗ vt.recv dataPtr s' failed
  have hCc0 : cliPhLocationDisp_ccTable.lookup 0 = some (aapcs64CallConv 2 1 0 0 false) := by decide +kernel
  have hCc1 : cliPhLocationDisp_ccTable.lookup 1 = some (aapcs64CallConv 4 1 0 0 false) := by decide +kernel
  have hExt := arm64ExtSound_withCallFam_abiCallOk_gpr (α := Idx)
    (sym := 3) (ccId := 1) (nArgs := 4) (nRets := 1) (abiSpec := fwSpec) (preFn := fwPre) (postFn := fwPost)
    hExt0 hCc1 (fun _ => Nat.le_refl _)
    (fun p rb => by
      dsimp only [fwPre, fwSpec, fmtWriteBytesSpec, aapcs64GprVals]
      exact pure_sepConj_elim_left fun h => by
        simp only [List.cons.injEq, and_true] at h; exact pure_sepConj_intro_left h Entails.rfl)
    (fun p _ rb' => Entails.rfl)
    (fun p => loc_fmt_write_sym_ok vt happend dataPtr (p.1 + 16#64) p.1 locPtr filePtr fileBytes s line col
      (align8_add p.1 16 p.2.1 rfl (by omega))
      (by rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide +kernel : 16 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : p.1.toNat + 16 < 2 ^ 64)]; omega)
      p.2.1 (by omega) hloc_al hloc_bnd hfile_bnd hplPh hplEx hctxPh hctxEx)
  let ext := ext0.withCallFam 3 1 (fun x => mkV4GprSpec 1 4 1 (fwPre x) (fwPost x))
  let P := MidProg.add MidProg.empty 4
    { fn := cliPhLocationDisp_l2, cc := 0,
      abPred := FrameChunksAbLayout cliPhLocationDisp_hints.frameSize cliPhLocationDisp_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine (arm64ProgLinked_empty hExt).add hCc0 ?_
    intro envCtx hSym hInd hCc hCalls
    have hLow := cliPhLocationDisp_lowerSoundWith onExit pl ctx envCtx (144 + Nat.max 160 vt.stackNeed)
      (fun _ => 144 + Nat.max 160 vt.stackNeed) hcode (ctx_no_veneers _ (hplPh.no_veneers _))
      (fun _ _ => Nat.le_refl _)
      (fun desc calleeCc sig spec hmem hlu hsig hcall => by
        simp only [cliPhLocationDisp_hints, List.mem_singleton] at hmem; subst hmem
        refine ⟨rfl, ?_⟩
        simpa [ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, locDispSymAddr,
          AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase] using
          hCalls 3 1 calleeCc sig spec hlu hsig hcall)
      (fun desc hmem => by
        simp only [cliPhLocationDisp_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;>
          (simp [hSym, ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, locDispSymAddr,
            AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]; rfl))
      (fun desc hmem => by
        simp only [cliPhLocationDisp_hints, List.mem_singleton] at hmem; subst hmem
        exact ⟨by simp [hSym, ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, locDispSymAddr], hgot_u32⟩)
    have hccEq : cliPhLocationDisp_cc = aapcs64CallConv 2 1 0 0 false := by decide +kernel
    have hsnEq : cliPhLocationDisp_hints.frameSize + (144 + Nat.max 160 vt.stackNeed) =
        224 + Nat.max 160 vt.stackNeed := by dsimp only [cliPhLocationDisp_hints]; omega
    rw [hccEq, hsnEq] at hLow
    simpa [stackOf, locDispStackOf, ext0, Arm64EnvCtx.empty, locDispSymAddr] using hLow
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 4) (ccId := 0) (nArgs := 2) (nRets := 1)
    hLinked hCc0 (Nat.le_refl _)
    (fun xs => ⌜xs = [refLocPtr, fmtPtr]⌝ ∗
      (ptsToU64 refLocPtr ldq locPtr ∗ locDataRes locPtr filePtr fileBytes line col) ∗
      ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
      vt.recv dataPtr s false)
    (fun _ rs => (ptsToU64 refLocPtr ldq locPtr ∗ locDataRes locPtr filePtr fileBytes line col) ∗
      ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
      ∃ₛ failed : Bool, ∃ₛ s' : List (BitVec 8),
        ⌜(failed = false → s' = s ++ locDisplayBytes fileBytes line col) ∧
          (rs.headD 0#64).truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗ vt.recv dataPtr s' failed)
    (fun rb => by
      dsimp only [fmtBytesArgSpec, aapcs64GprVals]
      exact pure_sepConj_elim_left fun ⟨hx0, hx1⟩ => pure_sepConj_intro_left (by simp [hx0, hx1]) Entails.rfl)
    (fun _ _ => Entails.rfl) ?_
  intro xs _
  refine Entails.trans (Q := ⌜xs = [refLocPtr, fmtPtr]⌝ ∗
    (ctx ∗ (ptsToU64 refLocPtr ldq locPtr ∗ locDataRes locPtr filePtr fileBytes line col) ∗
      ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
      vt.recv dataPtr s false)) (by sep_perm) (pure_sepConj_elim_left fun hxs => ?_)
  subst hxs
  have hgotPts : ctx ⊢ ptsToU64 u32Got .discarded u32Fn := hgot_u32
  refine Entails.trans (sepConj_mono_left _ hgotPts) ?_
  dsimp only [locDataRes, formatterBytes]
  have hlocSplit : ptsTo locPtr .discarded (leBytes64 filePtr ++ leBytes64 (BitVec.ofNat 64 fileBytes.length)) =
      (ptsToU64 locPtr .discarded filePtr ∗ ptsToU64 (locPtr + 8#64) .discarded (BitVec.ofNat 64 fileBytes.length)) :=
    ptsTo_append (addr := locPtr) (dq := .discarded) (bs1 := leBytes64 filePtr) (bs2 := leBytes64 (BitVec.ofNat 64 fileBytes.length)) (by simp)
  have hfmtSplit : ptsTo fmtPtr .full (leBytes64 dataPtr ++ (leBytes64 vt.vtablePtr ++ (leBytes32 defaultFmtFlags ++ (leBytes16 0#16 ++ leBytes16 0#16)))) =
      (ptsToU64 fmtPtr .full dataPtr ∗ ptsToU64 (fmtPtr + 8#64) .full vt.vtablePtr ∗
        ptsTo (fmtPtr + 16#64) .full (leBytes32 defaultFmtFlags ++ (leBytes16 0#16 ++ leBytes16 0#16))) := by
    rw [ptsTo_append (addr := fmtPtr) (dq := .full) (bs1 := leBytes64 dataPtr) (bs2 := _) (by simp),
      show BitVec.ofNat 64 (leBytes64 dataPtr).length = 8#64 from rfl,
      ptsTo_append (addr := fmtPtr + 8#64) (dq := .full) (bs1 := leBytes64 vt.vtablePtr) (bs2 := _) (by simp),
      show BitVec.ofNat 64 (leBytes64 vt.vtablePtr).length = 8#64 from rfl]
    simp [ptsToU64, BitVec.add_assoc]
  rw [hlocSplit, hfmtSplit]
  refine wpProgCall_enter (A := arm64V4Arch) (P := P) (hLookup := rfl) (hCc := rfl) fun ab hAb => ?_
  refine midAlloca64_elim hAb fun habAl habBnd => ?_
  prog_enter
  prog_steps_block
  have hEnc64 : ∀ v : BitVec 64, Val.encodeLE .w64 (.int .w64 v) = leBytes64 v := fun _ => rfl
  have hSym0 : (progArch arm64V4Arch LeakModel.erased P ext {} (fun o _ => onExit o)).symAddr ext 0 = strDispFn := rfl
  have hSym2 : (progArch arm64V4Arch LeakModel.erased P ext {} (fun o _ => onExit o)).symAddr ext 2 = tplPtr := rfl
  simp only [hEnc64]; rw [hSym0, hSym2]
  have h16_16 : (ab 0 + 16#64) + 16#64 = ab 0 + 32#64 := by rw [BitVec.add_assoc]; rfl
  have h16_32 : (ab 0 + 16#64) + 32#64 = ab 0 + 48#64 := by rw [BitVec.add_assoc]; rfl
  refine arm64WpProgOps_call_ext (P := P) (ext := ext) (hNone := rfl)
    (hExt := ext0.withCallFam_self 3 1 (fun x => mkV4GprSpec 1 4 1 (fwPre x) (fwPost x)) ⟨ab 0, habAl, habBnd⟩)
    (F := ptsToU64 u32Got .discarded u32Fn ∗ ptsToU64 refLocPtr ldq locPtr ∗
      ptsToU64 locPtr .discarded filePtr ∗ ptsToU64 (locPtr + 8#64) .discarded (BitVec.ofNat 64 fileBytes.length) ∗
      ptsToU64 fmtPtr .full dataPtr ∗ ptsToU64 (fmtPtr + 8#64) .full vt.vtablePtr ∗
      ptsTo (fmtPtr + 16#64) .full (leBytes32 defaultFmtFlags ++ (leBytes16 0#16 ++ leBytes16 0#16))) ?_ ?_
  · change _ ⊢ (fwPre ⟨ab 0, habAl, habBnd⟩ [dataPtr, vt.vtablePtr, tplPtr, ab 0 + 16#64] ∗ _)
    dsimp only [fwPre, locArgsRes]
    have h16 : (ab 0 + 16#64) + 8#64 = ab 0 + 24#64 := by rw [BitVec.add_assoc]; rfl
    have h32 : (ab 0 + 32#64) + 8#64 = ab 0 + 40#64 := by rw [BitVec.add_assoc]; rfl
    have h48 : (ab 0 + 48#64) + 8#64 = ab 0 + 56#64 := by rw [BitVec.add_assoc]; rfl
    rw [h16_16, h16_32, ← merge_u64_pair (ab 0), ← merge_u64_pair (ab 0 + 16#64),
      ← merge_u64_pair (ab 0 + 32#64), ← merge_u64_pair (ab 0 + 48#64), h16, h32, h48]
    exact Entails.trans (pure_sepConj_intro_left (rfl : [dataPtr, vt.vtablePtr, tplPtr, ab 0 + 16#64] = _) Entails.rfl) (by sep_perm)
  · intro rets
    change (matchGprList 1 rets (fwPost ⟨ab 0, habAl, habBnd⟩ [dataPtr, vt.vtablePtr, tplPtr, ab 0 + 16#64]) ∗ _) ⊢ _
    rcases rets with _ | ⟨v, _ | _⟩
    · exact pure_sepConj_elim_left False.elim
    · cases v with
      | int w r0 =>
        cases w with
        | w64 =>
          prog_steps_block
          dsimp only [fwPost, locArgsRes, matchGprList]
          rw [h16_16, h16_32, midAlloca64_eq]
          have hrecl := reclaim_quad16 (ab 0)
            (leBytes64 filePtr ++ leBytes64 (BitVec.ofNat 64 fileBytes.length))
            (leBytes64 (ab 0) ++ leBytes64 strDispFn)
            (leBytes64 (locPtr + 16#64) ++ leBytes64 u32Fn)
            (leBytes64 (locPtr + 20#64) ++ leBytes64 u32Fn)
          refine Entails.trans (Q := (ptsTo (ab 0) .full _ ∗ ptsTo (ab 0 + 16#64) .full _ ∗
              ptsTo (ab 0 + 32#64) .full _ ∗ ptsTo (ab 0 + 48#64) .full _) ∗ _)
            (by sep_perm) (Entails.trans (sepConj_mono_left _ hrecl) (Entails.trans (bupd_frame_r _ _) (AtomSep.bupd_mono ?_)))
          refine Entails.trans (pure_sepConj_intro_left habBnd Entails.rfl) ?_
          sep_cancel
        | _ => exact pure_sepConj_elim_left False.elim
      | _ => exact pure_sepConj_elim_left False.elim
    · cases v with
      | int w _ => cases w <;> exact pure_sepConj_elim_left False.elim
      | _ => exact pure_sepConj_elim_left False.elim

@[expose] def panicMsg4ArgsRes (pl : LinkPlacement)
    (argsPtr nameRefPtr namePtr tidValPtr tidVal locRefPtr locPtr filePtr msgRefPtr msgPtr : BitVec 64)
    (nameBytes fileBytes msgBytes : List (BitVec 8)) (line col : BitVec 32) (mdq : Dfrac) : SepProp :=
  ptsTo argsPtr .full (leBytes64 nameRefPtr ++ leBytes64 (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsiKaSbYLw9fL_3stdAtom.id)) ∗
  ptsTo (argsPtr + 16#64) .full (leBytes64 tidValPtr ++ leBytes64 (pl.symAddr "_RNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmt")) ∗
  ptsTo (argsPtr + 32#64) .full (leBytes64 locRefPtr ++ leBytes64 (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtB8_5panic8location8LocationNtB6_7Display3fmtCsiKaSbYLw9fL_3stdAtom.id)) ∗
  ptsTo (argsPtr + 48#64) .full (leBytes64 msgRefPtr ++ leBytes64 (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsiKaSbYLw9fL_3stdAtom.id)) ∗
  ptsTo nameRefPtr .full (leBytes64 namePtr ++ leBytes64 (BitVec.ofNat 64 nameBytes.length)) ∗
  ptsTo namePtr .discarded nameBytes ∗ ptsToU64 tidValPtr .full tidVal ∗
  ptsToU64 locRefPtr .full locPtr ∗ locDataRes locPtr filePtr fileBytes line col ∗
  ptsTo msgRefPtr .full (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBytes.length)) ∗ ptsTo msgPtr mdq msgBytes

set_option maxRecDepth 4000 in
theorem panic_msg_4args_fmt_write_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (vt : FmtWriteVtable onExit ctx (List (BitVec 8)))
    (happend : ∀ s bs s', vt.onWrite s bs s' false → s' = s ++ bs)
    (dataPtr argsPtr nameRefPtr namePtr tidValPtr tidVal locRefPtr locPtr filePtr msgRefPtr msgPtr : BitVec 64)
    (nameBytes fileBytes msgBytes s : List (BitVec 8)) (line col : BitVec 32) (mdq : Dfrac)
    (hargs_al : argsPtr.toNat % 8 = 0) (_hargs_bnd : argsPtr.toNat + 64 ≤ 2 ^ 64)
    (hnref_al : nameRefPtr.toNat % 8 = 0) (hnref_bnd : nameRefPtr.toNat + 16 ≤ 2 ^ 64) (hname_bnd : namePtr.toNat + nameBytes.length ≤ 2 ^ 64)
    (htid_al : tidValPtr.toNat % 8 = 0) (hlref_al : locRefPtr.toNat % 8 = 0) (hlref_bnd : locRefPtr.toNat + 8 ≤ 2 ^ 64)
    (hloc_al : locPtr.toNat % 8 = 0) (hloc_bnd : locPtr.toNat + 24 ≤ 2 ^ 64) (hfile_bnd : filePtr.toNat + fileBytes.length ≤ 2 ^ 64)
    (hmref_al : msgRefPtr.toNat % 8 = 0) (hmref_bnd : msgRefPtr.toNat + 16 ≤ 2 ^ 64) (hmsg_bnd : msgPtr.toNat + msgBytes.length ≤ 2 ^ 64)
    (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
      (fmtWriteBytesSpec vt (336 + Nat.max 160 vt.stackNeed)
        (panicMsg4ArgsRes pl argsPtr nameRefPtr namePtr tidValPtr tidVal locRefPtr locPtr filePtr msgRefPtr msgPtr nameBytes fileBytes msgBytes line col mdq)
        dataPtr (pl.atomAddr str1_1_off42dAtom.id) argsPtr s
        (panicMsg4ArgsBytes nameBytes fileBytes msgBytes tidVal line col)) := by
  rw [hplPh.sym_fmt_write]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl := Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel)
  have hro := Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk2; sep_cancel : PanicHookLoadedCtx pl ⊢ RODataAtomLoaded str1_1_off42dAtom pl)
  have hb48 := Entails.trans hro (roDataAtomLoaded_bounds str1_1_off42dAtom pl)
  let cap := 336 + Nat.max 160 vt.stackNeed
  let targetBs := s ++ panicMsg4ArgsBytes nameBytes fileBytes msgBytes tidVal line col
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [fmtWriteBytesSpec]
  refine Reaches.mono_pre (P' := ⌜_ ∧ (pl.atomAddr str1_1_off42dAtom.id).toNat + 39 ≤ 2 ^ 48⌝ ∗ _)
    (Entails.trans (AtomSep.assert_pure_left (Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢ ctx ∗ _) (Entails.trans (AtomSep.sepConj_elim_left _ _) hb48))) Entails.rfl) (Reaches.pure_left fun ⟨_, h42d_b48⟩ => ?_)
  refine Reaches.mono_pre (P' := ⌜rb.x0 = dataPtr ∧ rb.x1 = vt.vtablePtr ∧ rb.x2 = pl.atomAddr str1_1_off42dAtom.id ∧ rb.x3 = argsPtr⌝ ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ panicMsg4ArgsRes pl argsPtr nameRefPtr namePtr tidValPtr tidVal locRefPtr locPtr filePtr msgRefPtr msgPtr nameBytes fileBytes msgBytes line col mdq ∗ vt.recv dataPtr s false))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hx3⟩ => ?_)
  have ht0 := ro_slice hro 0 1 [0x09#8]; rw [BitVec.add_zero] at ht0; have hcap112 : 112 ≤ cap := by dsimp [cap]; omega
  refine fmt_bytes_entry vt rb cap _ dataPtr _ argsPtr s targetBs 0x09#8 hsp hcap112 hargs_al (by decide) hx0 hx1 hx2 hx3 hcode ht0 fun r0 hsp_b hx2_0 hx8_0 hr0 => ?_
  refine fmt_bytes_lit_at_74 vt happend rb r0 cap _ dataPtr argsPtr (pl.atomAddr str1_1_off42dAtom.id + 0#64) s targetBs
    [0x0a#8, 0x74#8, 0x68#8, 0x72#8, 0x65#8, 0x61#8, 0x64#8, 0x20#8, 0x27#8] 0
    hsp hsp_b hcap112 (vt_le 336 vt.stackNeed (by decide)) (by decide) (rodata_off_lit_bnd h42d_b48 (by decide)) hcode (ro_lit hro 0 9 _)
    (by rw [BitVec.add_zero]; exact hx2_0) hx8_0 hr0 fun r1 hx22_1 hr1 => ?_
  rw [add_off_lit] at hx22_1
  refine step_ro_arg vt rb r1 cap (Nat.max 80 vt.stackNeed) _
    (ptsTo nameRefPtr .full (leBytes64 namePtr ++ leBytes64 (BitVec.ofNat 64 nameBytes.length)) ∗ ptsTo namePtr .discarded nameBytes) _ _ dataPtr argsPtr nameRefPtr _ _ targetBs nameBytes str1_1_off42dAtom 10 0
    hsp hsp_b hcap112 (max80_le 336 vt.stackNeed (by decide)) (by rw [BitVec.add_zero]; exact hargs_al)
    (by dsimp only [panicMsg4ArgsRes]; rw [BitVec.add_zero]) (by dsimp only [panicMsg4ArgsRes]; sep_perm) hcode hro
    (fun fp hfa hfb => fmtBytesArgSpec_of_fmtArgSpec vt happend _ _ nameBytes nameRefPtr fp dataPtr _ (ref_str_display_ph_atom_ok vt nameRefPtr namePtr fp dataPtr .full .discarded nameBytes _ hnref_al hnref_bnd hfa hfb hname_bnd hplPh hplEx hctxPh hctxEx))
    hx22_1 hr1 fun r2 hx22_2 hr2 => ?_
  refine step_ro_lit vt happend rb r2 cap _ dataPtr argsPtr _ targetBs str1_1_off42dAtom 11 1 0x03#8 [0x27#8, 0x20#8, 0x28#8]
    hsp hsp_b hcap112 (vt_le 336 vt.stackNeed (by decide)) h42d_b48 hcode hro hx22_2 hr2 fun r3 hx22_3 hr3 => ?_
  refine step_ro_arg vt rb r3 cap (80 + Nat.max 160 vt.stackNeed) _ (ptsToU64 tidValPtr .full tidVal) _ _ dataPtr argsPtr tidValPtr _ _ targetBs (Arm64.formatDecimalNat tidVal.toNat) str1_1_off42dAtom 15 1
    hsp hsp_b hcap112 (by dsimp [cap]; omega) (align8_add argsPtr 16 hargs_al rfl (by omega))
    (by dsimp only [panicMsg4ArgsRes]; sep_perm) (by dsimp only [panicMsg4ArgsRes]; sep_perm) hcode hro
    (fun fp hfa hfb => usize_display_bytes_sym_ok vt happend tidValPtr .full tidVal fp dataPtr _ htid_al hfa hfb hplPh hctxPh) hx22_3 hr3 fun r4 hx22_4 hr4 => ?_
  refine step_ro_lit vt happend rb r4 cap _ dataPtr argsPtr _ targetBs str1_1_off42dAtom 16 2 0x0e#8
    [0x29#8, 0x20#8, 0x70#8, 0x61#8, 0x6e#8, 0x69#8, 0x63#8, 0x6b#8, 0x65#8, 0x64#8, 0x20#8, 0x61#8, 0x74#8, 0x20#8]
    hsp hsp_b hcap112 (vt_le 336 vt.stackNeed (by decide)) h42d_b48 hcode hro hx22_4 hr4 fun r5 hx22_5 hr5 => ?_
  refine step_ro_arg vt rb r5 cap (224 + Nat.max 160 vt.stackNeed) _ (ptsToU64 locRefPtr .full locPtr ∗ locDataRes locPtr filePtr fileBytes line col) _ _
    dataPtr argsPtr locRefPtr _ _ targetBs (locDisplayBytes fileBytes line col) str1_1_off42dAtom 31 2 hsp hsp_b hcap112 (by dsimp [cap]; omega) (align8_add argsPtr 32 hargs_al rfl (by omega))
    (by dsimp only [panicMsg4ArgsRes]; sep_perm) (by dsimp only [panicMsg4ArgsRes]; sep_perm) hcode hro
    (fun fp hfa hfb => location_display_bytes_atom_ok vt happend locRefPtr locPtr filePtr fp dataPtr .full fileBytes _ line col hlref_al hlref_bnd hloc_al hloc_bnd hfile_bnd hfa hfb hplPh hplEx hctxPh hctxEx)
    hx22_5 hr5 fun r6 hx22_6 hr6 => ?_
  refine step_ro_lit vt happend rb r6 cap _ dataPtr argsPtr _ targetBs str1_1_off42dAtom 32 3 0x02#8 [0x3a#8, 0x0a#8]
    hsp hsp_b hcap112 (vt_le 336 vt.stackNeed (by decide)) h42d_b48 hcode hro hx22_6 hr6 fun r7 hx22_7 hr7 => ?_
  refine step_ro_arg vt rb r7 cap (Nat.max 80 vt.stackNeed) _
    (ptsTo msgRefPtr .full (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBytes.length)) ∗ ptsTo msgPtr mdq msgBytes) _ _ dataPtr argsPtr msgRefPtr _ _ targetBs msgBytes str1_1_off42dAtom 35 3
    hsp hsp_b hcap112 (max80_le 336 vt.stackNeed (by decide)) (align8_add argsPtr 48 hargs_al rfl (by omega))
    (by dsimp only [panicMsg4ArgsRes]; sep_perm) (by dsimp only [panicMsg4ArgsRes]; sep_perm) hcode hro
    (fun fp hfa hfb => fmtBytesArgSpec_of_fmtArgSpec vt happend _ _ msgBytes msgRefPtr fp dataPtr _ (ref_str_display_ph_atom_ok vt msgRefPtr msgPtr fp dataPtr .full mdq msgBytes _ hmref_al hmref_bnd hfa hfb hmsg_bnd hplPh hplEx hctxPh hctxEx))
    hx22_7 hr7 fun r8 hx22_8 hr8 => ?_
  refine step_ro_lit vt happend rb r8 cap _ dataPtr argsPtr _ targetBs str1_1_off42dAtom 36 4 0x01#8 [0x0a#8]
    hsp hsp_b hcap112 (vt_le 336 vt.stackNeed (by decide)) h42d_b48 hcode hro hx22_8 hr8 fun r9 hx22_9 hr9 => ?_
  exact fmt_bytes_end_68 vt rb r9 cap _ dataPtr argsPtr _ targetBs (by dsimp only [targetBs, panicMsg4ArgsBytes, locDisplayBytes]; simp only [List.append_assoc]) str1_1_off42dAtom 38 4 hsp hsp_b hcap112 hcode (ro_slice hro 38 1 [0x00#8]) hx22_9 hr9

end LibsignalBinary.Proofs.Cli.LinkPanicHookHook
