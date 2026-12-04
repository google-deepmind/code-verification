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

/-!
# Panic Hook Formatters, `Location`/`usize` Display, & 4-Arg Template (`Cli.LinkPanicHookHook`)

Verifies `Any::type_id`, `payload_as_str`, `Adapter<Stderr>`/`Adapter<Cursor>`, and 4-arg `fmt::write` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
public section
namespace LibsignalBinary.Proofs.Cli.LinkPanicHookHook

open Arm64 Arm64.Process
open Carbon (AbiSpec AbiCallOk CodeAtomLoaded Dfrac Entails GotSlotFrozen MachineRegs RODataAtomLoaded Reaches SepPersistent SepProp StackBelow bupd_frame_l bupd_frame_r ptsTo ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsTo_uninit_of_full ptsToUninit_add pure_sepConj_elim_left pure_sepConj_intro_left regsOwn roDataAtomLoaded_bounds roDataAtomLoaded_extract_slice sepConj_assoc sepConj_elim_right sepConj_mono_left sepConj_mono_right sepExists_elim sepExists_intro sepExists_mono stderrStream)
open Carbon.ObjLink (LinkPlacement ObjDataAtom)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 memcpy_uninit_sym_ok syscallErrThreshold)
open VerifiedLibraries.RustStd (FmtWriteVtable defaultFmtFlags displayU64Spec displayU64Spec_frameX16 displayU64Spec_frameX30 display_usize_sym_ok fmtWriteStrSpec fmtWriteStrSpec_frameX16 fmtWriteStrSpec_frameX30 formatterBytes lanon_1699e6c0cf99637dfdb5a66151c647f0_55Atom lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom rNvNtCs2kXltWtc1W_4core3fmt5writeAtom rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtNtNtB6_3sys5stdio4unix6StderrENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6Atom rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_allBaAtom)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PanicHookChunk0 PanicHookChunk2 PanicHookChunk3 PanicHookChunk4 PanicHookChunk5 PanicHookChunk6 PanicHookLoadedCtx PanicHookPlacement)
open LibsignalBinary.Generated.PanicHook (cst16_offa0Atom lanon_1699e6c0cf99637dfdb5a66151c647f0_52Atom lanon_1699e6c0cf99637dfdb5a66151c647f0_767Atom rNvNtCsiKaSbYLw9fL_3std9panicking14payload_as_strAtom rNvXNtCs2kXltWtc1W_4core3anyNtNtCshlmZ2E5RoO1_5alloc6string6StringNtB2_3Any7type_idCsiKaSbYLw9fL_3stdAtom rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterINtNtNtCs2kXltWtc1W_4core2io6cursor6CursorQShEENtNtB15_3fmt5Write9write_strB6Atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtB8_5panic8location8LocationNtB6_7Display3fmtCsiKaSbYLw9fL_3stdAtom rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsiKaSbYLw9fL_3stdAtom str1_1_off42dAtom str1_1_off1979Atom)
open LibsignalBinary.Generated.Runtime (cst16_off90Atom lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom rNvXNtCs2kXltWtc1W_4core3anyReNtB2_3Any7type_idCsiKaSbYLw9fL_3stdAtom)
open LibsignalBinary.Proofs.Cli.LinkPanicHookBase (PanicHookExtraCtx PanicHookExtraPlacement reaches_mat_uninit roDataAtomLoaded_abs64_target_slot)
open LibsignalBinary.Proofs.Cli.LinkPanicHookEnv (reaches_pure_4th)
open LibsignalBinary.Proofs.Cli.LinkPanicHookIo (unixStderrWriteAllSpec unixStderrWriteAllSpec_frameX16 unixStderrWriteAllSpec_frameX30 unix_stderr_write_all_atom_ok write_stderr_sym_ok)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt1 (intro_pure_in_tail_pre ptsTo_length_lt_errThreshold ref_str_display_ph_atom_ok step_atom_call_blr)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt2 (fmtBytesArgSpec fmtBytesArgSpec_frameX16 fmtBytesArgSpec_frameX30 fmtBytesArgSpec_of_fmtArgSpec u32_display_bytes_sym_ok)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt3 (FmtBytesFrame FmtBytesPost FmtBytesRegs add_off_1 add_off_lit fmt_bytes_arg_at_74 fmt_bytes_end_68 fmt_bytes_entry fmt_bytes_lit_at_74 fmt_bytes_step_68 locDataRes rodata_off_lit_bnd)
open LibsignalBinary.Proofs.Cli.LinkPanicHookPayload (align8_add readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append reaches_perm_mat1 reaches_pull_exists_raw reaches_pull_pure_after_regs rodata_slot_both word64_pair_0 word64_pair_8)

attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 fmtWriteStrSpec_frameX16 fmtWriteStrSpec_frameX30 unixStderrWriteAllSpec_frameX16 unixStderrWriteAllSpec_frameX30 fmtBytesArgSpec_frameX16 fmtBytesArgSpec_frameX30 displayU64Spec_frameX16 displayU64Spec_frameX30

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
@[local simp] theorem anyTypeIdSpec_frameX16 (p l h : BitVec 64) : (anyTypeIdSpec p l h).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[local simp] theorem anyTypeIdSpec_frameX30 (p l h : BitVec 64) : (anyTypeIdSpec p l h).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem str_any_type_id_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (outPtr : BitVec 64) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit (pl.atomAddr rNvXNtCs2kXltWtc1W_4core3anyReNtB2_3Any7type_idCsiKaSbYLw9fL_3stdAtom.id)
      ctx (anyTypeIdSpec outPtr 0xb9f602dc5fe9f65c#64 0x24c161f26c70c1f1#64) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvXNtCs2kXltWtc1W_4core3anyReNtB2_3Any7type_idCsiKaSbYLw9fL_3stdAtom pl :=
    Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel)
  have hro : ctx ⊢ ptsTo (pl.atomAddr cst16_off90Atom.id) .discarded (leBytes64 0xb9f602dc5fe9f65c#64 ++ leBytes64 0x24c161f26c70c1f1#64) := by
    have hex := roDataAtomLoaded_extract_slice (atom := cst16_off90Atom) (pl := pl) (off := 0) (len := 16) (by decide) rfl (by decide)
    rw [BitVec.add_zero] at hex; exact Entails.trans (Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel)) hex
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [anyTypeIdSpec]
  refine Reaches.mono_pre (P' := ⌜rb.x8 = outPtr ∧ outPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 0 ∗ ptsToUninit outPtr 16)) (by sep_perm) (Reaches.pure_left fun ⟨hx8, _⟩ => ?_)
  subst hx8; refine reaches_mat_uninit rb.x8 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  apply reaches_perm_mat1; apply Reaches.with_ctx_ptsTo_discarded hro; sym_steps 4; norm_regs
  (conv => arg 3; rw [show leBytes128 48856307742461772449142782864826955356#128 = leBytes64 0xb9f602dc5fe9f65c#64 ++ leBytes64 0x24c161f26c70c1f1#64 from rfl])
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (Q2 := StackBelow rb.sp 0 ∗ ptsTo rb.x8 .full (leBytes64 0xb9f602dc5fe9f65c#64 ++ leBytes64 0x24c161f26c70c1f1#64)) ?_)) (by sym_ret)
  exact Entails.trans (by sep_perm : _ ⊢ ptsTo (pl.atomAddr cst16_off90Atom.id) .discarded (leBytes64 0xb9f602dc5fe9f65c#64 ++ leBytes64 0x24c161f26c70c1f1#64) ∗ _) (sepConj_elim_right _ _)

theorem string_any_type_id_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (outPtr : BitVec 64) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr rNvXNtCs2kXltWtc1W_4core3anyNtNtCshlmZ2E5RoO1_5alloc6string6StringNtB2_3Any7type_idCsiKaSbYLw9fL_3stdAtom.id)
      ctx (anyTypeIdSpec outPtr 0xa0e05221f587336a#64 0x59b7734c1ed48d49#64) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvXNtCs2kXltWtc1W_4core3anyNtNtCshlmZ2E5RoO1_5alloc6string6StringNtB2_3Any7type_idCsiKaSbYLw9fL_3stdAtom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk0; sep_cancel)
  have hro : ctx ⊢ ptsTo (pl.atomAddr cst16_offa0Atom.id) .discarded (leBytes64 0xa0e05221f587336a#64 ++ leBytes64 0x59b7734c1ed48d49#64) := by
    have hex := roDataAtomLoaded_extract_slice (atom := cst16_offa0Atom) (pl := pl) (off := 0) (len := 16) (by decide) rfl (by decide)
    rw [BitVec.add_zero] at hex; exact Entails.trans (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk2; sep_cancel)) hex
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [anyTypeIdSpec]
  refine Reaches.mono_pre (P' := ⌜rb.x8 = outPtr ∧ outPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 0 ∗ ptsToUninit outPtr 16)) (by sep_perm) (Reaches.pure_left fun ⟨hx8, _⟩ => ?_)
  subst hx8; refine reaches_mat_uninit rb.x8 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  apply reaches_perm_mat1; apply Reaches.with_ctx_ptsTo_discarded hro; sym_steps 4; norm_regs
  (conv => arg 3; rw [show leBytes128 119253820457955666950925731430647935850#128 = leBytes64 0xa0e05221f587336a#64 ++ leBytes64 0x59b7734c1ed48d49#64 from rfl])
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (Q2 := StackBelow rb.sp 0 ∗ ptsTo rb.x8 .full (leBytes64 0xa0e05221f587336a#64 ++ leBytes64 0x59b7734c1ed48d49#64)) ?_)) (by sym_ret)
  exact Entails.trans (by sep_perm : _ ⊢ ptsTo (pl.atomAddr cst16_offa0Atom.id) .discarded (leBytes64 0xa0e05221f587336a#64 ++ leBytes64 0x59b7734c1ed48d49#64) ∗ _) (sepConj_elim_right _ _)

@[expose] def payloadAsStrSpec (dataPtr anyVtable strPtr strLen : BitVec 64) (dq : Dfrac) (fieldOff : Nat) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = dataPtr ∧ rb.x1 = anyVtable ∧ dataPtr.toNat % 8 = 0 ∧ dataPtr.toNat + fieldOff + 16 ≤ 2 ^ 64⌝ ∗
    ptsTo (dataPtr + BitVec.ofNat 64 fieldOff) dq (leBytes64 strPtr ++ leBytes64 strLen)
  post := fun _ rb' =>
    ⌜rb'.x0 = strPtr ∧ rb'.x1 = strLen⌝ ∗ ptsTo (dataPtr + BitVec.ofNat 64 fieldOff) dq (leBytes64 strPtr ++ leBytes64 strLen)
@[simp] theorem payloadAsStrSpec_frameX16 (dp vt sp sl : BitVec 64) (d : Dfrac) (o : Nat) : (payloadAsStrSpec dp vt sp sl d o).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem payloadAsStrSpec_frameX30 (dp vt sp sl : BitVec 64) (d : Dfrac) (o : Nat) : (payloadAsStrSpec dp vt sp sl d o).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
private theorem step_ccmp_eq {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {atom : Carbon.ObjLink.CodeAtom} {pl : LinkPlacement} {rb rb' : MachineRegs} {R : SepProp} {off : Nat} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (heval : Carbon.evalPureInstr? (pl.atomAddr atom.id + BitVec.ofNat 64 off) (.condCompareReg .W64 true (.gpr 9#5) (.gpr 8#5) 0#4 .EQ) rb = some ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64, rb'))
    (hk : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4)) (ctx ∗ regsOwn rb' ∗ R) post)
    (h1 : off % 4 = 0 := by decide) (h2 : off + 4 ≤ atom.bytes.length := by decide) (h3 : Carbon.ObjLink.relocSiteAt atom.relocs off = none := by decide)
    (h4 : Nat.max atom.align 4 % 4 = 0 := by decide) (h5 : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.condCompareReg .W64 true (.gpr 9#5) (.gpr 8#5) 0#4 .EQ) := by decide) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ R) post := by
  refine Carbon.step_atom_pure_noReloc hcode h1 h2 h3 h4 h5 heval ?_; rwa [Carbon.atomAddr_add_off_add4]

set_option maxRecDepth 4000 in
theorem payload_as_str_static_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dataPtr strPtr strLen : BitVec 64) (dq : Dfrac)
    (hplPh : PanicHookPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking14payload_as_str") ctx
      (payloadAsStrSpec dataPtr (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom.id) strPtr strLen dq 0) := by
  rw [hplPh.sym_ph_12]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCsiKaSbYLw9fL_3std9panicking14payload_as_strAtom pl := Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk0; sep_cancel)
  let tidFn := pl.atomAddr rNvXNtCs2kXltWtc1W_4core3anyReNtB2_3Any7type_idCsiKaSbYLw9fL_3stdAtom.id
  have hslot : ctx ⊢ ⌜(pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom.id + 24#64).toNat % 8 = 0⌝ ∗
      ptsTo (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom.id + 24#64) .discarded (leBytes64 tidFn) := by
    simpa [ptsToU64, Carbon.ObjLink.LinkPlacement.targetBase, tidFn] using Entails.trans (Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel))
      (rodata_slot_both (atom := lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom) (off := 24) (tgt := .atom rNvXNtCs2kXltWtc1W_4core3anyReNtB2_3Any7type_idCsiKaSbYLw9fL_3stdAtom.id 0))
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [payloadAsStrSpec]
  refine Reaches.mono_pre (P' := ⌜(pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom.id + 24#64).toNat % 8 = 0⌝ ∗ _)
    (Entails.trans (Carbon.assert_pure_left (Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢ ctx ∗ _) (Entails.trans (Carbon.sepConj_elim_left _ _) (Entails.trans hslot (Carbon.sepConj_elim_left _ _))))) Entails.rfl) (Reaches.pure_left fun _ => ?_)
  refine Reaches.mono_pre (P' := ⌜rb.x0 = dataPtr ∧ rb.x1 = pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom.id ∧ dataPtr.toNat % 8 = 0 ∧ dataPtr.toNat + 0 + 16 ≤ 2 ^ 64⌝ ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 48 ∗ ptsTo (dataPtr + 0#64) dq (leBytes64 strPtr ++ leBytes64 strLen))) (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hdp_al, hdp_bnd⟩ => ?_)
  rw [BitVec.add_zero]
  have hsplit_dp : ptsTo dataPtr dq (leBytes64 strPtr ++ leBytes64 strLen) = (ptsToU64 dataPtr dq strPtr ∗ ptsToU64 (dataPtr + 8#64) dq strLen) :=
    ptsTo_append (addr := dataPtr) (dq := dq) (bs1 := leBytes64 strPtr) (bs2 := leBytes64 strLen) (by simp)
  have _hdp8_al : (dataPtr + 8#64).toNat % 8 = 0 := align8_add dataPtr 8 hdp_al rfl (by omega)
  (conv => arg 3; rw [hsplit_dp]); rw [eq_with_x01 rb dataPtr (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom.id) hx0 hx1]; dsimp only
  apply Reaches.with_ctx_ptsTo_discarded (Entails.trans hslot (sepConj_elim_right _ _)); sym_stack_alloc 48; sym_steps 7
  have hsp_sub : (rb.sp - 48#64).toNat = rb.sp.toNat - 48 := BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)
  have _ := rb.sp.isLt
  refine step_atom_call_blr (atom := rNvNtCsiKaSbYLw9fL_3std9panicking14payload_as_strAtom) (pl := pl) (off := 0x1c) (rn := .gpr 20#5) (entry := tidFn)
    (R := ptsTo ((rb.sp - 48#64) + 16#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗ ptsTo ((rb.sp - 48#64) + 32#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
      ptsTo (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom.id + 24#64) .discarded (leBytes64 tidFn) ∗ ptsToU64 dataPtr dq strPtr ∗ ptsToU64 (dataPtr + 8#64) dq strLen)
    (cap := 0) (anyTypeIdSpec_frameX30 (rb.sp - 48#64) _ _) ?_ hcode (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by dsimp only; omega)
    (Nat.zero_le _) (str_any_type_id_atom_ok (rb.sp - 48#64) hctxEx) ?_
  · dsimp only [anyTypeIdSpec]; exact intro_pure_in_tail_pre ⟨rfl, by omega⟩ (by sep_perm)
  · intro rb1 hcs1; dsimp only [anyTypeIdSpec]
    rcases hcs1 with ⟨hx19_1, _, hx21_1, hx22_1, hx23_1, hx24_1, hx25_1, hx26_1, hx27_1, hx28_1, _, hsp1, hd8_1, hd9_1, hd10_1, hd11_1, hd12_1, hd13_1, hd14_1, hd15_1⟩
    dsimp only at hx19_1 hx21_1 hx22_1 hx23_1 hx24_1 hx25_1 hx26_1 hx27_1 hx28_1 hsp1 hd8_1 hd9_1 hd10_1 hd11_1 hd12_1 hd13_1 hd14_1 hd15_1
    have hrb1 : rb1 = { rb1 with x19 := dataPtr, sp := rb.sp - 48#64 } := by cases rb1; dsimp only at hx19_1 hsp1; subst hx19_1 hsp1; rfl
    rw [hrb1]; sym_steps 2; (conv => arg 2; arg 1; dsimp only [Carbon.Pure.readSlice, word64OfBytesLE, leBytes64, List.cons_append, List.nil_append, List.drop, List.take])
    sym_steps 8; refine step_ccmp_eq hcode rfl ?_; sym_branch hbne; sym_steps 6; norm_regs
    refine reaches_bupd_sub (by sep_cancel; exact Entails.rfl) (ptsTo_uninit_of_full (rb.sp - 48#64) (leBytes64 0xb9f602dc5fe9f65c#64 ++ leBytes64 0x24c161f26c70c1f1#64)) ?_
    rw [show (leBytes64 0xb9f602dc5fe9f65c#64 ++ leBytes64 0x24c161f26c70c1f1#64).length = 16 by rfl]; sym_stack_free
    try rw [show ∀ C R T : SepProp, StackBelow rb.sp 48 ∗ C ∗ R ∗ T = C ∗ R ∗ StackBelow rb.sp 48 ∗ T from fun _ _ _ => by sep_perm]
    refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (Q2 := ⌜strPtr = strPtr ∧ strLen = strLen⌝ ∗ ptsTo (dataPtr + 0#64) dq (leBytes64 strPtr ++ leBytes64 strLen)) ?_))) (by sym_ret)
    rw [BitVec.add_zero, hsplit_dp]
    exact Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢ ptsTo (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom.id + 24#64) .discarded (leBytes64 tidFn) ∗ _) (Entails.trans (sepConj_elim_right _ _) (pure_sepConj_intro_left ⟨rfl, rfl⟩ (by sep_perm)))

set_option maxRecDepth 4000 in
theorem payload_as_str_string_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dataPtr strPtr strLen : BitVec 64) (dq : Dfrac)
    (hplPh : PanicHookPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking14payload_as_str") ctx
      (payloadAsStrSpec dataPtr (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_767Atom.id) strPtr strLen dq 8) := by
  rw [hplPh.sym_ph_12]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCsiKaSbYLw9fL_3std9panicking14payload_as_strAtom pl := Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk0; sep_cancel)
  let tidFn := pl.atomAddr rNvXNtCs2kXltWtc1W_4core3anyNtNtCshlmZ2E5RoO1_5alloc6string6StringNtB2_3Any7type_idCsiKaSbYLw9fL_3stdAtom.id
  have hslot : ctx ⊢ ⌜(pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_767Atom.id + 24#64).toNat % 8 = 0⌝ ∗
      ptsTo (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_767Atom.id + 24#64) .discarded (leBytes64 tidFn) := by
    simpa [ptsToU64, Carbon.ObjLink.LinkPlacement.targetBase, tidFn] using Entails.trans (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk3; sep_cancel))
      (rodata_slot_both (atom := lanon_1699e6c0cf99637dfdb5a66151c647f0_767Atom) (off := 24) (tgt := .atom rNvXNtCs2kXltWtc1W_4core3anyNtNtCshlmZ2E5RoO1_5alloc6string6StringNtB2_3Any7type_idCsiKaSbYLw9fL_3stdAtom.id 0))
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [payloadAsStrSpec]
  refine Reaches.mono_pre (P' := ⌜(pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_767Atom.id + 24#64).toNat % 8 = 0⌝ ∗ _)
    (Entails.trans (Carbon.assert_pure_left (Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢ ctx ∗ _) (Entails.trans (Carbon.sepConj_elim_left _ _) (Entails.trans hslot (Carbon.sepConj_elim_left _ _))))) Entails.rfl) (Reaches.pure_left fun _ => ?_)
  refine Reaches.mono_pre (P' := ⌜rb.x0 = dataPtr ∧ rb.x1 = pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_767Atom.id ∧ dataPtr.toNat % 8 = 0 ∧ dataPtr.toNat + 8 + 16 ≤ 2 ^ 64⌝ ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 48 ∗ ptsTo (dataPtr + 8#64) dq (leBytes64 strPtr ++ leBytes64 strLen))) (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hdp_al, hdp_bnd⟩ => ?_)
  have hsplit_dp : ptsTo (dataPtr + 8#64) dq (leBytes64 strPtr ++ leBytes64 strLen) = (ptsToU64 (dataPtr + 8#64) dq strPtr ∗ ptsToU64 (dataPtr + 16#64) dq strLen) := by
    rw [← (by rw [BitVec.add_assoc]; rfl : (dataPtr + 8#64) + 8#64 = dataPtr + 16#64)]
    exact ptsTo_append (addr := dataPtr + 8#64) (dq := dq) (bs1 := leBytes64 strPtr) (bs2 := leBytes64 strLen) (by simp)
  have _hdp8_al : (dataPtr + 8#64).toNat % 8 = 0 := align8_add dataPtr 8 hdp_al rfl (by omega)
  have _hdp16_al : (dataPtr + 16#64).toNat % 8 = 0 := align8_add dataPtr 16 hdp_al rfl (by omega)
  (conv => arg 3; rw [hsplit_dp]); rw [eq_with_x01 rb dataPtr (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_767Atom.id) hx0 hx1]; dsimp only
  apply Reaches.with_ctx_ptsTo_discarded (Entails.trans hslot (sepConj_elim_right _ _)); sym_stack_alloc 48; sym_steps 7
  have hsp_sub : (rb.sp - 48#64).toNat = rb.sp.toNat - 48 := BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)
  have _ := rb.sp.isLt
  refine step_atom_call_blr (atom := rNvNtCsiKaSbYLw9fL_3std9panicking14payload_as_strAtom) (pl := pl) (off := 0x1c) (rn := .gpr 20#5) (entry := tidFn)
    (R := ptsTo ((rb.sp - 48#64) + 16#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗ ptsTo ((rb.sp - 48#64) + 32#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
      ptsTo (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_767Atom.id + 24#64) .discarded (leBytes64 tidFn) ∗ ptsToU64 (dataPtr + 8#64) dq strPtr ∗ ptsToU64 (dataPtr + 16#64) dq strLen)
    (cap := 0) (anyTypeIdSpec_frameX30 (rb.sp - 48#64) _ _) ?_ hcode (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by dsimp only; omega)
    (Nat.zero_le _) (string_any_type_id_atom_ok (rb.sp - 48#64) hctxPh) ?_
  · dsimp only [anyTypeIdSpec]; exact intro_pure_in_tail_pre ⟨rfl, by omega⟩ (by sep_perm)
  · intro rb1 hcs1; dsimp only [anyTypeIdSpec]
    rcases hcs1 with ⟨hx19_1, hx20_1, hx21_1, hx22_1, hx23_1, hx24_1, hx25_1, hx26_1, hx27_1, hx28_1, _, hsp1, hd8_1, hd9_1, hd10_1, hd11_1, hd12_1, hd13_1, hd14_1, hd15_1⟩
    dsimp only at hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1 hx25_1 hx26_1 hx27_1 hx28_1 hsp1 hd8_1 hd9_1 hd10_1 hd11_1 hd12_1 hd13_1 hd14_1 hd15_1
    have hrb1 : rb1 = { rb1 with x19 := dataPtr, x20 := tidFn, sp := rb.sp - 48#64 } := by cases rb1; dsimp only at hx19_1 hx20_1 hsp1; subst hx19_1 hx20_1 hsp1; rfl
    rw [hrb1]; sym_steps 2; (conv => arg 2; arg 1; dsimp only [Carbon.Pure.readSlice, word64OfBytesLE, leBytes64, List.cons_append, List.nil_append, List.drop, List.take])
    sym_steps 8; refine step_ccmp_eq hcode rfl ?_; sym_branch hbne1; sym_steps 2
    refine reaches_bupd_sub (by sep_cancel; exact Entails.rfl) (ptsTo_uninit_of_full (rb.sp - 48#64) (leBytes64 0xa0e05221f587336a#64 ++ leBytes64 0x59b7734c1ed48d49#64)) ?_
    rw [show (leBytes64 0xa0e05221f587336a#64 ++ leBytes64 0x59b7734c1ed48d49#64).length = 16 by rfl]
    refine step_atom_call_blr (atom := rNvNtCsiKaSbYLw9fL_3std9panicking14payload_as_strAtom) (pl := pl) (off := 0x74) (rn := .gpr 20#5) (entry := tidFn)
      (R := ptsTo ((rb.sp - 48#64) + 16#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗ ptsTo ((rb.sp - 48#64) + 32#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        ptsTo (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_767Atom.id + 24#64) .discarded (leBytes64 tidFn) ∗ ptsToU64 (dataPtr + 8#64) dq strPtr ∗ ptsToU64 (dataPtr + 16#64) dq strLen)
      (cap := 0) (anyTypeIdSpec_frameX30 (rb.sp - 48#64) _ _) ?_ hcode (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by dsimp only; omega)
      (Nat.zero_le _) (string_any_type_id_atom_ok (rb.sp - 48#64) hctxPh) ?_
    · dsimp only [anyTypeIdSpec]; exact intro_pure_in_tail_pre ⟨rfl, by omega⟩ (by sep_perm)
    · intro rb2 hcs2; dsimp only [anyTypeIdSpec]
      rcases hcs2 with ⟨hx19_2, _, hx21_2, hx22_2, hx23_2, hx24_2, hx25_2, hx26_2, hx27_2, hx28_2, _, hsp2, hd8_2, hd9_2, hd10_2, hd11_2, hd12_2, hd13_2, hd14_2, hd15_2⟩
      dsimp only at hx19_2 hx21_2 hx22_2 hx23_2 hx24_2 hx25_2 hx26_2 hx27_2 hx28_2 hsp2 hd8_2 hd9_2 hd10_2 hd11_2 hd12_2 hd13_2 hd14_2 hd15_2
      have hrb2 : rb2 = { rb2 with x19 := dataPtr, sp := rb.sp - 48#64 } := by cases rb2; dsimp only at hx19_2 hsp2; subst hx19_2 hsp2; rfl
      rw [hrb2]; sym_steps 2; (conv => arg 2; arg 1; dsimp only [Carbon.Pure.readSlice, word64OfBytesLE, leBytes64, List.cons_append, List.nil_append, List.drop, List.take])
      sym_steps 8; refine step_ccmp_eq hcode rfl ?_; sym_branch hbne2; sym_steps 7; norm_regs
      refine reaches_bupd_sub (by sep_cancel; exact Entails.rfl) (ptsTo_uninit_of_full (rb.sp - 48#64) (leBytes64 0xa0e05221f587336a#64 ++ leBytes64 0x59b7734c1ed48d49#64)) ?_
      rw [show (leBytes64 0xa0e05221f587336a#64 ++ leBytes64 0x59b7734c1ed48d49#64).length = 16 by rfl]; sym_stack_free
      try rw [show ∀ C R T : SepProp, StackBelow rb.sp 48 ∗ C ∗ R ∗ T = C ∗ R ∗ StackBelow rb.sp 48 ∗ T from fun _ _ _ => by sep_perm]
      have := hx21_2.trans hx21_1; have := hx22_2.trans hx22_1; have := hx23_2.trans hx23_1; have := hx24_2.trans hx24_1
      have := hx25_2.trans hx25_1; have := hx26_2.trans hx26_1; have := hx27_2.trans hx27_1; have := hx28_2.trans hx28_1
      have := hd8_2.trans hd8_1; have := hd9_2.trans hd9_1; have := hd10_2.trans hd10_1; have := hd11_2.trans hd11_1
      have := hd12_2.trans hd12_1; have := hd13_2.trans hd13_1; have := hd14_2.trans hd14_1; have := hd15_2.trans hd15_1
      refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (Q2 := ⌜strPtr = strPtr ∧ strLen = strLen⌝ ∗ ptsTo (dataPtr + 8#64) dq (leBytes64 strPtr ++ leBytes64 strLen)) ?_))) (by sym_ret)
      rw [hsplit_dp]
      exact Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢ ptsTo (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_767Atom.id + 24#64) .discarded (leBytes64 tidFn) ∗ _) (Entails.trans (sepConj_elim_right _ _) (pure_sepConj_intro_left ⟨rfl, rfl⟩ (by sep_perm)))

/-! ## 2. `Adapter<Stderr>` & `Adapter<Cursor<&mut [u8]>>` `FmtWriteVtable`s -/

@[expose] def stderrRecv (_dataPtr : BitVec 64) (errBytes : List (BitVec 8)) (failed : Bool) : SepProp :=
  ⌜failed = false⌝ ∗ stderrStream errBytes

theorem adapter_stderr_write_str_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dataPtr strPtr : BitVec 64) (sdq : Dfrac)
    (bs errBytes : List (BitVec 8))
    (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit (pl.atomAddr rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtNtNtB6_3sys5stdio4unix6StderrENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6Atom.id)
      ctx (fmtWriteStrSpec 192 stderrRecv (fun s bs s' f => f = false ∧ s' = s ++ bs) dataPtr strPtr sdq bs errBytes) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtNtNtB6_3sys5stdio4unix6StderrENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6Atom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel)
  have hven : pl.veneerAt rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtNtNtB6_3sys5stdio4unix6StderrENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6Atom.id 20 = none := hplPh.no_veneers _ _
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [fmtWriteStrSpec, stderrRecv]
  refine Reaches.mono_pre (P' := ⌜bs.length < syscallErrThreshold.toNat⌝ ∗ _)
    (Entails.trans (Carbon.assert_pure_left (Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢ ptsTo strPtr sdq bs ∗ _)
      (Entails.trans (Carbon.sepConj_elim_left _ _) (ptsTo_length_lt_errThreshold strPtr sdq bs)))) Entails.rfl) (Reaches.pure_left fun _ => ?_)
  refine Reaches.mono_pre (P' := ⌜rb.x0 = dataPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧ strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ⌜false = false⌝ ∗
    (ctx ∗ regsOwn rb ∗ (StackBelow rb.sp 192 ∗ ptsTo strPtr sdq bs ∗ stderrStream errBytes)))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hstr_bnd⟩ => Reaches.pure_left fun _ => ?_)
  rw [eq_with_x012 rb dataPtr strPtr (BitVec.ofNat 64 bs.length) hx0 hx1 hx2]; dsimp only
  sym_stack_alloc 48; sym_steps 5
  have hwa : AbiCallOk onExit (pl.atomAddr rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_allBaAtom.id) ctx (unixStderrWriteAllSpec strPtr sdq bs errBytes) :=
    unix_stderr_write_all_atom_ok strPtr sdq bs errBytes
      (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel))
      (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk6; sep_cancel))
      (hplPh.no_veneers _ _) (fun s err => write_stderr_sym_ok sdq s err
        (Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel)) (Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel))
        (Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel)) (Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel))
        hplEx.sym_write hplEx.sym_cp hplEx.sym_cp_c hplEx.ndef_cp_c hplEx.sym_ret (hplPh.no_veneers _ _) (hplPh.no_veneers _ _) (hplPh.no_veneers _ _))
  sym_call hwa
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame); intro hx0_wa
  rw [hx0_wa]; sym_steps 1; sym_branch hcbz; sym_steps 5; norm_regs; sym_stack_free
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (Q2 := ptsTo strPtr sdq bs ∗ ∃ₛ failed : Bool, ∃ₛ s' : List (BitVec 8),
      ⌜(failed = false ∧ s' = errBytes ++ bs) ∧ (0#32 : BitVec 32) = (if failed then 1#32 else 0#32)⌝ ∗
      (⌜failed = false⌝ ∗ stderrStream s')) ?_))) (by sym_ret)
  sep_cancel; refine Entails.trans ?_ (sepExists_intro _ false); refine Entails.trans ?_ (sepExists_intro _ (errBytes ++ bs))
  exact pure_sepConj_intro_left ⟨⟨rfl, rfl⟩, rfl⟩ (pure_sepConj_intro_left rfl Entails.rfl)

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
    simpa [ptsToU64, Carbon.ObjLink.LinkPlacement.targetBase] using Entails.trans (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk5; sep_cancel))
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

private theorem intro_ex {α : Type} {P : SepProp} {F : α → SepProp} (x : α) (h : P ⊢ F x) : P ⊢ ∃ₛ y, F y := Entails.trans h (sepExists_intro F x)
private theorem buf_slice_bnd (bufPtr : BitVec 64) (pos n : Nat) (hbp : bufPtr.toNat + 512 ≤ 2 ^ 64)
    (hp : pos ≤ 512) (hn : pos + n ≤ 512) : (bufPtr + BitVec.ofNat 64 pos).toNat + (BitVec.ofNat 64 n).toNat ≤ 2 ^ 64 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  rcases Nat.eq_zero_or_pos n with rfl | _
  · exact Nat.le_of_lt (bufPtr + BitVec.ofNat 64 pos).isLt
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64), Nat.mod_eq_of_lt (by omega : bufPtr.toNat + pos < 2 ^ 64)]; omega

set_option maxRecDepth 4000 in
theorem adapter_cursor_write_str_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (cursorPtr bufPtr dataPtr strPtr : BitVec 64) (sdq : Dfrac)
    (bs written : List (BitVec 8))
    (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit (pl.atomAddr adapterCursorWriteStrAtom.id) ctx
      (fmtWriteStrSpec 96 (cursorRecv pl cursorPtr bufPtr)
        (fun s bs s' f => (f = false ∧ s' = s ++ bs) ∨ f = true) dataPtr strPtr sdq bs written) := by
  have hcode : ctx ⊢ CodeAtomLoaded adapterCursorWriteStrAtom pl := Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk0; sep_cancel)
  have hven : pl.veneerAt adapterCursorWriteStrAtom.id 72 = none := hplPh.no_veneers _ _
  have hmcpy_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl := Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [fmtWriteStrSpec]; (conv => arg 3; dsimp only [cursorRecv]; simp only [Bool.false_eq_true, ite_false])
  refine Reaches.mono_pre (P' := ⌜bs.length < syscallErrThreshold.toNat⌝ ∗ _)
    (Entails.trans (Carbon.assert_pure_left (Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢ ptsTo strPtr sdq bs ∗ _)
      (Entails.trans (Carbon.sepConj_elim_left _ _) (ptsTo_length_lt_errThreshold strPtr sdq bs)))) Entails.rfl) (Reaches.pure_left fun hlen_err => ?_)
  have hlen_lt : bs.length < 2 ^ 64 := Nat.lt_trans hlen_err (by decide)
  have hlen_bv : (BitVec.ofNat 64 bs.length).toNat = bs.length := by simp [Nat.mod_eq_of_lt hlen_lt]
  let pos := written.length
  have hw_len : written.length = pos := rfl
  refine Reaches.mono_pre (P' := ⌜rb.x0 = dataPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧ strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    (ctx ∗ regsOwn rb ∗ ((⌜pos ≤ 512 ∧ dataPtr.toNat % 8 = 0 ∧ dataPtr.toNat + 16 ≤ 2 ^ 64 ∧ cursorPtr.toNat % 8 = 0 ∧ cursorPtr.toNat + 24 ≤ 2 ^ 64 ∧ bufPtr.toNat + 512 ≤ 2 ^ 64⌝ ∗
      ptsToU64 dataPtr .full cursorPtr ∗ ptsToU64 (dataPtr + 8#64) .full 0#64 ∗ ptsToU64 cursorPtr .full bufPtr ∗
      ptsToU64 (cursorPtr + 8#64) .full 512#64 ∗ ptsToU64 (cursorPtr + 16#64) .full (BitVec.ofNat 64 pos) ∗
      ptsTo bufPtr .full written ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 pos) (512 - pos)) ∗ (StackBelow rb.sp 96 ∗ ptsTo strPtr sdq bs))))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hstr_bnd⟩ => ?_)
  refine reaches_pull_pure_after_regs fun ⟨hpos_le, hdp_al, hdp_bnd, hcp_al, hcp_bnd, hbp_bnd⟩ => ?_
  have hm16 : (ptsToU64 (cursorPtr + 8#64) .full 512#64 ∗ ptsToU64 (cursorPtr + 16#64) .full (BitVec.ofNat 64 pos)) =
      ptsTo (cursorPtr + 8#64) .full (leBytes64 512#64 ++ leBytes64 (BitVec.ofNat 64 pos)) := by
    rw [← (by rw [BitVec.add_assoc]; rfl : (cursorPtr + 8#64) + 8#64 = cursorPtr + 16#64)]
    exact (ptsTo_append (addr := cursorPtr + 8#64) (dq := .full) (bs1 := leBytes64 512#64) (bs2 := leBytes64 (BitVec.ofNat 64 pos)) (by simp)).symm
  refine reaches_eq_sub (by dsimp only [ptsToU64]; sep_cancel; exact Entails.rfl) hm16 ?_
  have _hdp8_al : (dataPtr + 8#64).toNat % 8 = 0 := align8_add dataPtr 8 hdp_al rfl (by omega)
  have _hcp8_al : (cursorPtr + 8#64).toNat % 8 = 0 := align8_add cursorPtr 8 hcp_al rfl (by omega)
  have _hcp16_al : (cursorPtr + 16#64).toNat % 8 = 0 := align8_add cursorPtr 16 hcp_al rfl (by omega)
  rw [eq_with_x012 rb dataPtr strPtr (BitVec.ofNat 64 bs.length) hx0 hx1 hx2]; dsimp only
  sym_stack_alloc 80; sym_steps 14; try simp only [readSlice_zero_leBytes64_pair, word64_pair_0, word64_pair_8]
  (conv => arg 3; simp only [show ((rb.sp - 80#64) + 32#64) + 16#64 = (rb.sp - 80#64) + 48#64 by rw [BitVec.add_assoc]; rfl,
    show ((rb.sp - 80#64) + 48#64) + 16#64 = (rb.sp - 80#64) + 64#64 by rw [BitVec.add_assoc]; rfl])
  have hpos_nlt : ¬ (512#64 < BitVec.ofNat 64 pos) := by simp [BitVec.lt_def, Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64)]; omega
  have hsub1 : 512#64 - BitVec.ofNat 64 pos = BitVec.ofNat 64 (512 - pos) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64)]; exact hpos_le)]
    simp [Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 512 - pos < 2 ^ 64)]
  simp only [decide_eq_false hpos_nlt, Bool.false_eq_true, ite_false, hsub1]
  (conv => arg 3; rw [← hm16])
  by_cases hfit : bs.length ≤ 512 - pos
  · have hnlt2 : ¬ (BitVec.ofNat 64 (512 - pos) < BitVec.ofNat 64 bs.length) := by
      simp [BitVec.lt_def, Nat.mod_eq_of_lt (by omega : 512 - pos < 2 ^ 64), hlen_bv]; omega
    sym_steps 4; simp only [decide_eq_false hnlt2, Bool.false_eq_true, ite_false]
    have hsplit_u : ptsToUninit (bufPtr + BitVec.ofNat 64 pos) (512 - pos) =
        (ptsToUninit (bufPtr + BitVec.ofNat 64 pos) bs.length ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (pos + bs.length)) (512 - (pos + bs.length))) := by
      rw [← (by rw [BitVec.add_assoc, ← BitVec.ofNat_add] : (bufPtr + BitVec.ofNat 64 pos) + BitVec.ofNat 64 bs.length = bufPtr + BitVec.ofNat 64 (pos + bs.length))]
      conv => lhs; rw [show 512 - pos = bs.length + (512 - (pos + bs.length)) by omega]
      exact ptsToUninit_add (by omega)
    (conv => arg 3; rw [hsplit_u])
    have hmc_dst := buf_slice_bnd bufPtr pos bs.length hbp_bnd hpos_le (by omega)
    have hmc_src : strPtr.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 := by rw [hlen_bv]; exact hstr_bnd
    sym_call (AbiCallOk.mono_ctx hmcpy_ctx (memcpy_uninit_sym_ok (onExit := onExit) sdq bs hplEx.sym_memcpy))
    apply Reaches.assert_pure (φ := rb_ret.x0 = bufPtr + BitVec.ofNat 64 pos) (by sep_frame); intro _
    sym_steps 3
    have hge_bv : BitVec.ofNat 64 bs.length ≤ BitVec.ofNat 64 (512 - pos) := by
      simp [BitVec.le_def, hlen_bv, Nat.mod_eq_of_lt (by omega : 512 - pos < 2 ^ 64)]; exact hfit
    sym_branch hbhs
    · sym_steps 7; norm_regs; try simp only [readSlice_zero_leBytes64_pair, word64_pair_0, word64_pair_8]
      try simp only [decide_eq_true hge_bv, ite_true]
      sym_stack_free
      refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (Q2 := ptsTo strPtr sdq bs ∗ ∃ₛ failed : Bool, ∃ₛ s' : List (BitVec 8),
          ⌜((failed = false ∧ s' = written ++ bs) ∨ failed = true) ∧ (0#32 : BitVec 32) = (if failed then 1#32 else 0#32)⌝ ∗
          cursorRecv pl cursorPtr bufPtr dataPtr s' failed) ?_))) (by sym_ret)
      have hm_buf : (ptsTo bufPtr .full written ∗ ptsTo (bufPtr + BitVec.ofNat 64 pos) .full bs) = ptsTo bufPtr .full (written ++ bs) := by
        rw [← hw_len]; exact (ptsTo_append (addr := bufPtr) (dq := .full) (bs1 := written) (bs2 := bs) (by omega)).symm
      have hadd_pos : BitVec.ofNat 64 bs.length + BitVec.ofNat 64 pos = BitVec.ofNat 64 (pos + bs.length) := by rw [BitVec.add_comm, ← BitVec.ofNat_add]
      refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢ (ptsTo bufPtr .full written ∗ ptsTo (bufPtr + BitVec.ofNat 64 pos) .full bs) ∗ _) ?_
      rw [hm_buf, hadd_pos]; dsimp only [ptsToU64]; sep_cancel
      apply intro_ex false; apply intro_ex (written ++ bs)
      dsimp only [cursorRecv, ptsToU64]; simp only [Bool.false_eq_true, ite_false]
      refine pure_sepConj_intro_left (by simp) ?_
      have hlen_app : (written ++ bs).length = pos + bs.length := by simp [hw_len]
      rw [hlen_app]
      exact pure_sepConj_intro_left ⟨by omega, hdp_al, hdp_bnd, hcp_al, hcp_bnd, hbp_bnd⟩ (by sep_perm)
    · exact False.elim (of_decide_eq_false hbhs hge_bv)
  · have hlt2 : BitVec.ofNat 64 (512 - pos) < BitVec.ofNat 64 bs.length := by
      simp [BitVec.lt_def, Nat.mod_eq_of_lt (by omega : 512 - pos < 2 ^ 64), hlen_bv]; omega
    sym_steps 4; simp only [decide_eq_true hlt2, ite_true]
    have htake_len : (bs.take (512 - pos)).length = 512 - pos := List.length_take_of_le (by omega)
    have hsplit_str : ptsTo strPtr sdq bs = (ptsTo strPtr sdq (bs.take (512 - pos)) ∗ ptsTo (strPtr + BitVec.ofNat 64 (512 - pos)) sdq (bs.drop (512 - pos))) := by
      conv => lhs; rw [← List.take_append_drop (512 - pos) bs]
      rw [ptsTo_append (addr := strPtr) (dq := sdq) (bs1 := bs.take (512 - pos)) (bs2 := bs.drop (512 - pos)) (by rw [htake_len, List.length_drop]; omega), htake_len]
    have hsplit_u2 : ptsToUninit (bufPtr + BitVec.ofNat 64 pos) (512 - pos) = ptsToUninit (bufPtr + BitVec.ofNat 64 pos) (bs.take (512 - pos)).length := by rw [htake_len]
    (conv => arg 3; rw [hsplit_str, hsplit_u2]); (conv => arg 3; arg 2; arg 1; rw [← htake_len])
    have hmc_dst := buf_slice_bnd bufPtr pos (bs.take (512 - pos)).length hbp_bnd hpos_le (by rw [htake_len]; omega)
    have hmc_src : strPtr.toNat + (BitVec.ofNat 64 (bs.take (512 - pos)).length).toNat ≤ 2 ^ 64 := by
      rw [htake_len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 512 - pos < 2 ^ 64)]; omega
    sym_call (AbiCallOk.mono_ctx hmcpy_ctx (memcpy_uninit_sym_ok (onExit := onExit) sdq (bs.take (512 - pos)) hplEx.sym_memcpy))
    apply Reaches.assert_pure (φ := rb_ret.x0 = bufPtr + BitVec.ofNat 64 pos) (by sep_frame); intro _
    (conv => arg 3; arg 2; arg 1; simp only [htake_len])
    sym_steps 3
    have hnge_bv : ¬ (BitVec.ofNat 64 bs.length ≤ BitVec.ofNat 64 (512 - pos)) := by simp only [BitVec.le_def, BitVec.lt_def] at hlt2 ⊢; omega
    sym_branch hbhs
    · exact False.elim (hnge_bv (of_decide_eq_true hbhs))
    · sym_steps 1; sym_branch hcbz8; sym_steps 10; norm_regs; try simp only [readSlice_zero_leBytes64_pair, word64_pair_0, word64_pair_8]
      try simp only [decide_eq_false hnge_bv, Bool.false_eq_true, ite_false]
      have hu_buf : (ptsTo bufPtr .full written ∗ ptsTo (bufPtr + BitVec.ofNat 64 pos) .full (bs.take (512 - pos))) ⊢ |==> ptsToUninit bufPtr 512 := by
        rw [show bufPtr + BitVec.ofNat 64 pos = bufPtr + BitVec.ofNat 64 written.length by rw [hw_len], ← ptsTo_append (by rw [hw_len, htake_len]; omega)]
        have hlen512 : (written ++ bs.take (512 - pos)).length = 512 := by rw [List.length_append, hw_len, htake_len]; omega
        have hu := ptsTo_uninit_of_full bufPtr (written ++ bs.take (512 - pos)); rw [hlen512] at hu; exact hu
      have hu_cur : (ptsTo cursorPtr .full (leBytes64 bufPtr) ∗ ptsTo (cursorPtr + 8#64) .full (leBytes64 512#64) ∗
          ptsTo (cursorPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 (512 - pos) + BitVec.ofNat 64 pos))) ⊢ |==> ptsToUninit cursorPtr 24 := by
        have hm1 : (ptsTo (cursorPtr + 8#64) .full (leBytes64 512#64) ∗ ptsTo (cursorPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 (512 - pos) + BitVec.ofNat 64 pos))) =
            ptsTo (cursorPtr + 8#64) .full (leBytes64 512#64 ++ leBytes64 (BitVec.ofNat 64 (512 - pos) + BitVec.ofNat 64 pos)) := by
          rw [← (by rw [BitVec.add_assoc]; rfl : (cursorPtr + 8#64) + 8#64 = cursorPtr + 16#64)]
          exact (ptsTo_append (addr := cursorPtr + 8#64) (dq := .full) (bs1 := leBytes64 512#64) (bs2 := _) (by simp)).symm
        have hm0 : (ptsTo cursorPtr .full (leBytes64 bufPtr) ∗ ptsTo (cursorPtr + 8#64) .full (leBytes64 512#64 ++ leBytes64 (BitVec.ofNat 64 (512 - pos) + BitVec.ofNat 64 pos))) =
            ptsTo cursorPtr .full (leBytes64 bufPtr ++ (leBytes64 512#64 ++ leBytes64 (BitVec.ofNat 64 (512 - pos) + BitVec.ofNat 64 pos))) :=
          (ptsTo_append (addr := cursorPtr) (dq := .full) (bs1 := leBytes64 bufPtr) (bs2 := _) (by simp)).symm
        rw [hm1, hm0]; exact ptsTo_uninit_of_full cursorPtr _
      refine reaches_bupd_sub (by sep_cancel; exact Entails.rfl) hu_buf ?_
      refine reaches_bupd_sub (by dsimp only [ptsToU64]; sep_cancel; exact Entails.rfl) hu_cur ?_
      sym_stack_free
      refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (Q2 := ptsTo strPtr sdq bs ∗ ∃ₛ failed : Bool, ∃ₛ s' : List (BitVec 8),
          ⌜((failed = false ∧ s' = written ++ bs) ∨ failed = true) ∧ (1#32 : BitVec 32) = (if failed then 1#32 else 0#32)⌝ ∗
          cursorRecv pl cursorPtr bufPtr dataPtr s' failed) ?_))) (by sym_ret)
      have ha381 : pl.atomAddr LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_381AtomId = pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id := hplEx.alias_lanon_381
      rw [hsplit_str, ha381]; sep_cancel
      apply intro_ex true; apply intro_ex written; dsimp only [cursorRecv, ptsToU64]; simp only [ite_true]
      exact pure_sepConj_intro_left (by simp) (by sep_perm)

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
    simpa [ptsToU64, Carbon.ObjLink.LinkPlacement.targetBase] using Entails.trans (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk3; sep_cancel))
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

@[simp] theorem fmtWriteBytesSpec_frameX16 {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : FmtWriteVtable onExit ctx (List (BitVec 8))) (n : Nat) (inv : SepProp)
    (d t a : BitVec 64) (s ob : List (BitVec 8)) : (fmtWriteBytesSpec vt n inv d t a s ob).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem fmtWriteBytesSpec_frameX30 {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : FmtWriteVtable onExit ctx (List (BitVec 8))) (n : Nat) (inv : SepProp)
    (d t a : BitVec 64) (s ob : List (BitVec 8)) : (fmtWriteBytesSpec vt n inv d t a s ob).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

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
    (Entails.trans (Carbon.assert_pure_left (Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢ ctx ∗ _) (Entails.trans (Carbon.sepConj_elim_left _ _) hb48))) Entails.rfl) (Reaches.pure_left fun ⟨_, h1979_b48⟩ => ?_)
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

set_option maxRecDepth 4000 in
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
  have hven : pl.veneerAt rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtB8_5panic8location8LocationNtB6_7Display3fmtCsiKaSbYLw9fL_3stdAtom.id 84 = none := hplPh.no_veneers _ _
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [fmtBytesArgSpec, locDataRes, formatterBytes]
  refine Reaches.mono_pre (P' := ⌜rb.x0 = refLocPtr ∧ rb.x1 = fmtPtr⌝ ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (224 + Nat.max 160 vt.stackNeed) ∗ ptsToU64 refLocPtr ldq locPtr ∗
      ptsTo locPtr .discarded (leBytes64 filePtr ++ leBytes64 (BitVec.ofNat 64 fileBytes.length)) ∗
      ptsToU32 (locPtr + 16#64) .discarded line ∗ ptsToU32 (locPtr + 20#64) .discarded col ∗ ptsTo filePtr .discarded fileBytes ∗
      ptsTo fmtPtr .full (leBytes64 dataPtr ++ (leBytes64 vt.vtablePtr ++ (leBytes32 defaultFmtFlags ++ (leBytes16 0#16 ++ leBytes16 0#16)))) ∗
      vt.recv dataPtr s false)) (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  rw [eq_with_x01 rb refLocPtr fmtPtr hx0 hx1]; dsimp only
  sym_stack_alloc 80; sym_steps; simp only [readSlice_zero_leBytes64_pair_append, word64_pair_0, word64_pair_8]
  have hsp_sub : (rb.sp - 80#64).toNat = rb.sp.toNat - 80 := BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)
  have _ := rb.sp.isLt; let s0 := rb.sp - 80#64; let u32Fn := pl.symAddr "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt"
  have hs_al : s0.toNat % 8 = 0 := by dsimp [s0]; omega
  have hreorg : (ptsTo (s0 + 32#64) .full (leBytes64 (locPtr + 16#64)) ∗ ptsTo ((s0 + 32#64) + 8#64) .full (leBytes64 u32Fn ++ leBytes64 (locPtr + 20#64)) ∗ ptsTo (s0 + 56#64) .full (leBytes64 u32Fn)) =
      (ptsTo (s0 + 32#64) .full (leBytes64 (locPtr + 16#64) ++ leBytes64 u32Fn) ∗ ptsTo (s0 + 48#64) .full (leBytes64 (locPtr + 20#64) ++ leBytes64 u32Fn)) := by
    rw [show (s0 + 32#64) + 8#64 = s0 + 40#64 by rw [BitVec.add_assoc]; rfl]
    have hsp40 : ptsTo (s0 + 40#64) .full (leBytes64 u32Fn ++ leBytes64 (locPtr + 20#64)) = (ptsTo (s0 + 40#64) .full (leBytes64 u32Fn) ∗ ptsTo (s0 + 48#64) .full (leBytes64 (locPtr + 20#64))) := by
      rw [← (by rw [BitVec.add_assoc]; rfl : (s0 + 40#64) + 8#64 = s0 + 48#64)]; exact ptsTo_append (addr := s0 + 40#64) (dq := .full) (bs1 := leBytes64 u32Fn) (bs2 := leBytes64 (locPtr + 20#64)) (by simp)
    have hm32 : (ptsTo (s0 + 32#64) .full (leBytes64 (locPtr + 16#64)) ∗ ptsTo (s0 + 40#64) .full (leBytes64 u32Fn)) = ptsTo (s0 + 32#64) .full (leBytes64 (locPtr + 16#64) ++ leBytes64 u32Fn) := by
      rw [← (by rw [BitVec.add_assoc]; rfl : (s0 + 32#64) + 8#64 = s0 + 40#64)]
      exact (ptsTo_append (addr := s0 + 32#64) (dq := .full) (bs1 := leBytes64 (locPtr + 16#64)) (bs2 := leBytes64 u32Fn) (by simp)).symm
    have hm48 : (ptsTo (s0 + 48#64) .full (leBytes64 (locPtr + 20#64)) ∗ ptsTo (s0 + 56#64) .full (leBytes64 u32Fn)) = ptsTo (s0 + 48#64) .full (leBytes64 (locPtr + 20#64) ++ leBytes64 u32Fn) := by
      rw [← (by rw [BitVec.add_assoc]; rfl : (s0 + 48#64) + 8#64 = s0 + 56#64)]
      exact (ptsTo_append (addr := s0 + 48#64) (dq := .full) (bs1 := leBytes64 (locPtr + 20#64)) (bs2 := leBytes64 u32Fn) (by simp)).symm
    rw [hsp40, ← hm32, ← hm48]; sep_perm
  refine reaches_eq_sub (by dsimp only [s0, u32Fn] at hreorg ⊢; sep_cancel; exact Entails.rfl) hreorg ?_
  have hfw := loc_fmt_write_sym_ok vt happend dataPtr (s0 + 16#64) s0 locPtr filePtr fileBytes s line col (align8_add s0 16 hs_al rfl (by dsimp [s0]; omega))
    (by change ((rb.sp - 80#64) + 16#64).toNat + 48 ≤ 2 ^ 64; rw [BitVec.toNat_add, hsp_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : rb.sp.toNat - 80 + 16 < 2 ^ 64)]; omega)
    hs_al (by dsimp [s0]; omega) hloc_al hloc_bnd hfile_bnd hplPh hplEx hctxPh hctxEx
  dsimp only [locArgsRes] at hfw
  rw [show (s0 + 16#64) + 16#64 = s0 + 32#64 by rw [BitVec.add_assoc]; rfl, show (s0 + 16#64) + 32#64 = s0 + 48#64 by rw [BitVec.add_assoc]; rfl] at hfw
  let ctx' := ctx ∗ (ptsTo locPtr .discarded (leBytes64 filePtr ++ leBytes64 (BitVec.ofNat 64 fileBytes.length)) ∗ ptsToU32 (locPtr + 16#64) .discarded line ∗ ptsToU32 (locPtr + 20#64) .discarded col ∗ ptsTo filePtr .discarded fileBytes)
  have hcode' : ctx' ⊢ CodeAtomLoaded rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtB8_5panic8location8LocationNtB6_7Display3fmtCsiKaSbYLw9fL_3stdAtom pl :=
    Entails.trans (Carbon.sepConj_elim_left ctx _) hcode
  have hfw' : AbiCallOk onExit _ ctx' _ := AbiCallOk.mono_ctx (Carbon.sepConj_elim_left ctx _) hfw
  sym_call hfw'
  refine reaches_pull_exists_raw Bool (by sep_cancel; exact Entails.rfl) fun failed => ?_
  refine reaches_pull_exists_raw (List (BitVec 8)) (by sep_cancel; exact Entails.rfl) fun s' => ?_
  refine reaches_pull_pure_after_regs fun ⟨hs'_ok, hw0⟩ => ?_
  sym_steps 2; norm_regs
  refine reaches_bupd_sub (by sep_cancel; exact Entails.rfl)
    (reclaim_quad16 s0 (leBytes64 filePtr ++ leBytes64 (BitVec.ofNat 64 fileBytes.length))
      (leBytes64 s0 ++ leBytes64 (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsiKaSbYLw9fL_3stdAtom.id))
      (leBytes64 (locPtr + 16#64) ++ leBytes64 u32Fn) (leBytes64 (locPtr + 20#64) ++ leBytes64 u32Fn)) ?_
  dsimp only [s0]; sym_stack_free
  try rw [show ∀ C R T : SepProp, StackBelow rb.sp (224 + Nat.max 160 vt.stackNeed) ∗ C ∗ R ∗ T = C ∗ R ∗ StackBelow rb.sp (224 + Nat.max 160 vt.stackNeed) ∗ T from fun _ _ _ => by sep_perm]
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (Q2 := (ptsToU64 refLocPtr ldq locPtr ∗ (ptsTo locPtr .discarded (leBytes64 filePtr ++ leBytes64 (BitVec.ofNat 64 fileBytes.length)) ∗
          ptsToU32 (locPtr + 16#64) .discarded line ∗ ptsToU32 (locPtr + 20#64) .discarded col ∗ ptsTo filePtr .discarded fileBytes)) ∗
      ptsTo fmtPtr .full (leBytes64 dataPtr ++ (leBytes64 vt.vtablePtr ++ (leBytes32 defaultFmtFlags ++ (leBytes16 0#16 ++ leBytes16 0#16)))) ∗
      ∃ₛ fl : Bool, ∃ₛ s'' : List (BitVec 8),
        ⌜(fl = false → s'' = s ++ locDisplayBytes fileBytes line col) ∧
          rb_ret.x0.truncate 32 = (if fl then 1#32 else 0#32)⌝ ∗
        vt.recv dataPtr s'' fl) ?_))) (by sym_ret)
  sep_cancel; apply intro_ex failed; apply intro_ex s'
  exact Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢ vt.recv dataPtr s' failed ∗ _)
    (Entails.trans (Carbon.sepConj_elim_left _ _) (pure_sepConj_intro_left ⟨hs'_ok, hw0⟩ Entails.rfl))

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
    (Entails.trans (Carbon.assert_pure_left (Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢ ctx ∗ _) (Entails.trans (Carbon.sepConj_elim_left _ _) hb48))) Entails.rfl) (Reaches.pure_left fun ⟨_, h42d_b48⟩ => ?_)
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
