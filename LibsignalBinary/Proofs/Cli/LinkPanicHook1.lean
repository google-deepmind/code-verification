/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.LinkPanicHookSync -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookHook -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.LinkPanicHookEnv

/-!
# `Stderr::write_fmt`, `Cursor::write_fmt`, `with_current_name`, & `default_hook::{closure#0}` (`Cli.LinkPanicHook1`)

Verifies `<unix::Stderr as io::Write>::write_fmt`, `<io::Cursor<&mut [u8]> as io::Write>::write_fmt`,
`thread::current::with_current_name`, and `panicking::default_hook::{closure#0}` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
public section
namespace LibsignalBinary.Proofs.Cli.LinkPanicHook1

open Arm64 Arm64.Process
open Carbon (AbiSpec AbiCallOk CalleeSavedPreserved CodeAtomLoaded Dfrac Entails GotSlotFrozen MachineRegs RODataAtomLoaded Reaches SepPersistent SepProp StackBelow bupd_frame_l bupd_frame_r ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsTo_nil ptsTo_uninit_of_full ptsToUninit_add pure_sepConj_intro_left regsOwn roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs sepConj_assoc sepConj_elim_left sepConj_elim_right sepConj_mono_left sepConj_mono_right sepExists_intro stderrStream tpidrOwn)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (syscallAtom syscallErrThreshold syscall_cpAtom syscall_cp_cAtom syscall_retAtom writeAtom)
open VerifiedLibraries.RustStd (lanon_1699e6c0cf99637dfdb5a66151c647f0_55Atom lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6result6ResultuNtNtNtB4_2io5error5ErrorEECsiKaSbYLw9fL_3stdAtom rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_allBaAtom rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_fmtBaAtom)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PanicHookChunk0 PanicHookChunk1 PanicHookChunk2 PanicHookChunk3 PanicHookChunk4 PanicHookChunk5 PanicHookChunk6 PanicHookLoadedCtx PanicHookPlacement panicBannerBytes)
open LibsignalBinary.Generated.PanicHook (aarch64_swp1_relaxAtom cst16_off20Atom lanon_1699e6c0cf99637dfdb5a66151c647f0_52Atom lanon_1699e6c0cf99637dfdb5a66151c647f0_91Atom lanon_1699e6c0cf99637dfdb5a66151c647f0_123Atom lanon_1699e6c0cf99637dfdb5a66151c647f0_353Atom rNCINvNtNtCsiKaSbYLw9fL_3std6thread7current17with_current_nameNCNCNvNtB8_9panicking12default_hook00uE0B8Atom rNCNvNtCsiKaSbYLw9fL_3std9panicking12default_hook0B5Atom rNvNCNvNtCsiKaSbYLw9fL_3std9panicking12default_hook011FIRST_PANICAtom rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtB8_5panic8location8LocationNtB6_7Display3fmtCsiKaSbYLw9fL_3stdAtom rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsiKaSbYLw9fL_3stdAtom rNvYINtNtNtCs2kXltWtc1W_4core2io6cursor6CursorQShENtNtCsiKaSbYLw9fL_3std2io5Write9write_fmtBQAtom str1_1_off42dAtom)
open LibsignalBinary.Proofs.Cli.LinkPanicHookBase (PanicHookExtraCtx PanicHookExtraPlacement aarch64Swp1Spec aarch64Swp1Spec_frameX16 aarch64Swp1Spec_frameX30 aarch64_swp1_relax_sym_ok isZeroSlowPathSym tlsCurrentThreadSym)
open LibsignalBinary.Proofs.Cli.LinkPanicHookEnv (reaches_pure_4th)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt1 (intro_pure_in_tail_pre step_atom_call_blr)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt3 (fmtWriteInlineStrSpec fmtWriteInlineStrSpec_frameX16 fmtWriteInlineStrSpec_frameX30 fmt_write_inline_str_sym_ok locDataRes)
open LibsignalBinary.Proofs.Cli.LinkPanicHookHook (cursorFmtVtable cursorRecv fmtWriteBytesSpec fmtWriteBytesSpec_frameX16 fmtWriteBytesSpec_frameX30 locDisplayBytes panicMsg4ArgsBytes panicMsg4ArgsRes panic_msg_4args_fmt_write_sym_ok reaches_bupd_sub reaches_eq_sub reclaim_adapter32 stderrFmtVtable stderrRecv)
open LibsignalBinary.Proofs.Cli.LinkPanicHookIo (dropIoResultOkSpec dropIoResultOkSpec_frameX16 dropIoResultOkSpec_frameX30 drop_io_result_ok_atom_ok syscallGettidSpec syscallGettidSpec_frameX16 syscallGettidSpec_frameX30 syscall_gettid_sym_ok unixStderrWriteAllSpec unixStderrWriteAllSpec_frameX16 unixStderrWriteAllSpec_frameX30 unix_stderr_write_all_atom_ok write_stderr_sym_ok)
open LibsignalBinary.Proofs.Cli.LinkPanicHookPayload (align8_add leBytes128_concat readSlice_zero_leBytes64_pair reaches_pull_exists_raw reaches_pull_pure_after_regs rodata_slot_both word64_pair_0 word64_pair_8)
open LibsignalBinary.Proofs.Cli.LinkPanicHookSync (backtraceLockSpec backtraceLockSpec_frameX16 backtraceLockSpec_frameX30 backtrace_lock_sym_ok isZeroSlowPathSpec outlined20UnlockSpec outlined20UnlockSpec_frameX16 outlined20UnlockSpec_frameX30 outlined_20_mutex_unlock_ok)

attribute [local simp] aarch64Swp1Spec_frameX16 aarch64Swp1Spec_frameX30 backtraceLockSpec_frameX16 backtraceLockSpec_frameX30 dropIoResultOkSpec_frameX16 dropIoResultOkSpec_frameX30 fmtWriteInlineStrSpec_frameX16 fmtWriteInlineStrSpec_frameX30 fmtWriteBytesSpec_frameX16 fmtWriteBytesSpec_frameX30 outlined20UnlockSpec_frameX16 outlined20UnlockSpec_frameX30 syscallGettidSpec_frameX16 syscallGettidSpec_frameX30 unixStderrWriteAllSpec_frameX16 unixStderrWriteAllSpec_frameX30

/-! ## 1. Pure & Spatial Framing Helpers -/

theorem ro_bounds_from_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx R : SepProp} [SepPersistent ctx]
    {post : BitVec 64 → SepProp} (atom : Carbon.ObjLink.ObjDataAtom) (pl : LinkPlacement) (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hk : (pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 → (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48 → Reaches onExit pc (ctx ∗ R) post) :
    Reaches onExit pc (ctx ∗ R) post :=
  Reaches.mono_pre (Carbon.assert_pure_left (Entails.trans (sepConj_elim_left ctx R) (Entails.trans hro (roDataAtomLoaded_bounds atom pl)))) (Reaches.pure_left fun ⟨h1, h2⟩ => hk h1 h2)

theorem reaches_with_ro_bytes {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx Regs R : SepProp} [SepPersistent ctx]
    {post : BitVec 64 → SepProp} {atom : Carbon.ObjLink.ObjDataAtom} {pl : LinkPlacement} (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hk : Reaches onExit pc (ctx ∗ Regs ∗ (ptsTo (pl.atomAddr atom.id) .discarded atom.bytes ∗ R)) post)
    (hrel : atom.relocs = [] := by decide) (hlen : atom.bytes.length = atom.size := by decide) : Reaches onExit pc (ctx ∗ Regs ∗ R) post := by
  have hdup := Entails.trans (Entails.of_eq (Carbon.pers_dup ctx)) (sepConj_mono_right ctx (Entails.trans hro (roDataAtomLoaded_noRelocs hrel hlen)))
  refine Reaches.mono_pre (Entails.trans (sepConj_mono_left _ hdup) ?_) hk; sep_perm

theorem reaches_with_ro_slot {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx Regs R : SepProp} [SepPersistent ctx]
    {post : BitVec 64 → SepProp} {addr val : BitVec 64} (hslot : ctx ⊢ ⌜addr.toNat % 8 = 0⌝ ∗ ptsTo addr .discarded (leBytes64 val))
    (hk : addr.toNat % 8 = 0 → Reaches onExit pc (ctx ∗ Regs ∗ (ptsTo addr .discarded (leBytes64 val) ∗ R)) post) : Reaches onExit pc (ctx ∗ Regs ∗ R) post := by
  have hdup := Entails.trans (Entails.of_eq (Carbon.pers_dup ctx)) (sepConj_mono_right ctx hslot)
  refine Reaches.mono_pre (Entails.trans (sepConj_mono_left _ hdup) ?_) (Reaches.pure_left hk); sep_perm

theorem reaches_with_pers {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx Regs P R : SepProp} [SepPersistent ctx]
    {post : BitVec 64 → SepProp} (hp : ctx ⊢ P) (hk : Reaches onExit pc (ctx ∗ Regs ∗ (P ∗ R)) post) : Reaches onExit pc (ctx ∗ Regs ∗ R) post := by
  have hdup := Entails.trans (Entails.of_eq (Carbon.pers_dup ctx)) (sepConj_mono_right ctx hp)
  refine Reaches.mono_pre (Entails.trans (sepConj_mono_left _ hdup) ?_) hk; sep_perm

theorem cond_false {α : Sort _} (a b : α) : (if false then a else b) = b := rfl
theorem cond_true {α : Sort _} (a b : α) : (if true then a else b) = a := rfl
theorem bv_sub_sub_c (x a b c : BitVec 64) (h : a + b = c := by rfl) : (x - a) - b = x - c := by rw [BitVec.sub_sub, h]
theorem bv_add_add_c (x a b c : BitVec 64) (h : a + b = c := by rfl) : (x + a) + b = x + c := by rw [BitVec.add_assoc, h]
theorem bv_add_sub_c (x a b c : BitVec 64) (h : a - b = c := by rfl) : (x + a) - b = x + c := by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg, h]
theorem bv_sub_add_c (x a b c : BitVec 64) (h : b - a = -c := by rfl) : (x - a) + b = x - c := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-a) b, ← BitVec.sub_eq_add_neg, h, ← BitVec.sub_eq_add_neg]

theorem sp_sub_off_al8 {sp : BitVec 64} (frame off : Nat) (hal : sp.toNat % 16 = 0) (hb : frame ≤ sp.toNat)
    (hf8 : frame % 8 = 0) (ho8 : off % 8 = 0) (hoff : off ≤ frame) (hf_lt : frame < 2 ^ 64 := by decide) :
    ((sp - BitVec.ofNat 64 frame) + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have _ := sp.isLt
  have h1 : (sp - BitVec.ofNat 64 frame).toNat = sp.toNat - frame := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp [Nat.mod_eq_of_lt hf_lt]; omega)]; simp [Nat.mod_eq_of_lt hf_lt]
  have h2 : ((sp - BitVec.ofNat 64 frame) + BitVec.ofNat 64 off).toNat = sp.toNat - frame + off := by
    rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h2]; omega

theorem sp_sub_al8 {sp : BitVec 64} (frame : Nat) (hal : sp.toNat % 16 = 0) (hb : frame ≤ sp.toNat)
    (hf8 : frame % 8 = 0) (hf_lt : frame < 2 ^ 64 := by decide) : (sp - BitVec.ofNat 64 frame).toNat % 8 = 0 := by
  simpa [BitVec.add_zero] using sp_sub_off_al8 frame 0 hal hb hf8 rfl (Nat.zero_le _) hf_lt

theorem sp_sub_al16 {sp : BitVec 64} (frame : Nat) (hal : sp.toNat % 16 = 0) (hb : frame ≤ sp.toNat)
    (hf16 : frame % 16 = 0) (hf_lt : frame < 2 ^ 64 := by decide) : (sp - BitVec.ofNat 64 frame).toNat % 16 = 0 := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp [Nat.mod_eq_of_lt hf_lt]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf_lt]; omega

theorem sp_sub_off_bnd {sp : BitVec 64} (frame off sz : Nat) (hb : frame ≤ sp.toNat)
    (hoff : off + sz ≤ frame) (hf_lt : frame < 2 ^ 64 := by decide) :
    ((sp - BitVec.ofNat 64 frame) + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have _ := sp.isLt
  have h1 : (sp - BitVec.ofNat 64 frame).toNat = sp.toNat - frame := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp [Nat.mod_eq_of_lt hf_lt]; omega)]; simp [Nat.mod_eq_of_lt hf_lt]
  have h2 : ((sp - BitVec.ofNat 64 frame) + BitVec.ofNat 64 off).toNat = sp.toNat - frame + off := by
    rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem split_pair_u64 (s a b : BitVec 64) : ptsTo s .full (leBytes64 a ++ leBytes64 b) = (ptsToU64 s .full a ∗ ptsToU64 (s + 8#64) .full b) :=
  ptsTo_append (addr := s) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)
theorem reaches_ent_sub {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {C R T A B Rest : SepProp} {post : BitVec 64 → SepProp}
    (hfind : T ⊢ A ∗ Rest) (hent : A ⊢ B) (hk : Reaches onExit pc (C ∗ R ∗ (B ∗ Rest)) post) : Reaches onExit pc (C ∗ R ∗ T) post :=
  Reaches.mono_pre (sepConj_mono_right C (sepConj_mono_right R (Entails.trans hfind (sepConj_mono_left Rest hent)))) hk
theorem reaches_drop_ctx_ro {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {C A Rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (C ∗ Rest) post) : Reaches onExit pc (C ∗ A ∗ Rest) post :=
  Reaches.mono_pre (sepConj_mono_right C (sepConj_elim_right A Rest)) hk
theorem reaches_drop_3rd {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {A B C rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (A ∗ B ∗ rest) post) : Reaches onExit pc (A ∗ B ∗ C ∗ rest) post :=
  Reaches.mono_pre (sepConj_mono_right A (sepConj_mono_right B (sepConj_elim_right C rest))) hk
theorem reaches_drop_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {A B C D rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) : Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ rest) post :=
  Reaches.mono_pre (sepConj_mono_right A (sepConj_mono_right B (sepConj_mono_right C (sepConj_elim_right D rest)))) hk
theorem reaches_drop_5th {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {A B C D E rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ rest) post) : Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ rest) post :=
  Reaches.mono_pre (sepConj_mono_right A (sepConj_mono_right B (sepConj_mono_right C (sepConj_mono_right D (sepConj_elim_right E rest))))) hk
theorem ptsTo_uninit_len {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat} (h : bs.length = n := by simp) : ptsTo p .full bs ⊢ |==> ptsToUninit p n := h ▸ ptsTo_uninit_of_full p bs
theorem bupd_of_r {P Q : SepProp} (R : SepProp) (h : P ⊢ |==> Q) : P ∗ R ⊢ |==> (Q ∗ R) := Entails.trans (sepConj_mono_left R h) (bupd_frame_r Q R)
theorem bupd_of_l (L : SepProp) {P Q : SepProp} (h : P ⊢ |==> Q) : L ∗ P ⊢ |==> (L ∗ Q) := Entails.trans (sepConj_mono_right L h) (bupd_frame_l L Q)
theorem bupd_pair {P1 Q1 P2 Q2 : SepProp} (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) : P1 ∗ P2 ⊢ |==> (Q1 ∗ Q2) := Entails.trans (Carbon.sepConj_mono h1 h2) (Carbon.bupd_sepConj Q1 Q2)

structure UpperPreserved (rb r : MachineRegs) : Prop where
  x24_eq : r.x24 = rb.x24
  x25_eq : r.x25 = rb.x25
  x26_eq : r.x26 = rb.x26
  x27_eq : r.x27 = rb.x27
  x28_eq : r.x28 = rb.x28
  d8_eq : r.simd.v8.truncate 64 = rb.simd.v8.truncate 64
  d9_eq : r.simd.v9.truncate 64 = rb.simd.v9.truncate 64
  d10_eq : r.simd.v10.truncate 64 = rb.simd.v10.truncate 64
  d11_eq : r.simd.v11.truncate 64 = rb.simd.v11.truncate 64
  d12_eq : r.simd.v12.truncate 64 = rb.simd.v12.truncate 64
  d13_eq : r.simd.v13.truncate 64 = rb.simd.v13.truncate 64
  d14_eq : r.simd.v14.truncate 64 = rb.simd.v14.truncate 64
  d15_eq : r.simd.v15.truncate 64 = rb.simd.v15.truncate 64

theorem UpperPreserved.refl (rb : MachineRegs) : UpperPreserved rb rb := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem UpperPreserved.after_call {rb rPrev rPre rRet : MachineRegs} (hprev : UpperPreserved rb rPrev) (hcs : CalleeSavedPreserved rPre rRet)
    (h24 : rPre.x24 = rb.x24 := by rfl) (h25 : rPre.x25 = rb.x25 := by rfl) (h26 : rPre.x26 = rb.x26 := by rfl)
    (h27 : rPre.x27 = rb.x27 := by rfl) (h28 : rPre.x28 = rb.x28 := by rfl)
    (hd8 : rPre.simd.v8.truncate 64 = rPrev.simd.v8.truncate 64 := by rfl) (hd9 : rPre.simd.v9.truncate 64 = rPrev.simd.v9.truncate 64 := by rfl)
    (hd10 : rPre.simd.v10.truncate 64 = rPrev.simd.v10.truncate 64 := by rfl) (hd11 : rPre.simd.v11.truncate 64 = rPrev.simd.v11.truncate 64 := by rfl)
    (hd12 : rPre.simd.v12.truncate 64 = rPrev.simd.v12.truncate 64 := by rfl) (hd13 : rPre.simd.v13.truncate 64 = rPrev.simd.v13.truncate 64 := by rfl)
    (hd14 : rPre.simd.v14.truncate 64 = rPrev.simd.v14.truncate 64 := by rfl) (hd15 : rPre.simd.v15.truncate 64 = rPrev.simd.v15.truncate 64 := by rfl) : UpperPreserved rb rRet :=
  ⟨hcs.x24_eq.trans h24, hcs.x25_eq.trans h25, hcs.x26_eq.trans h26, hcs.x27_eq.trans h27, hcs.x28_eq.trans h28,
   hcs.d8_eq.trans (hd8.trans hprev.d8_eq), hcs.d9_eq.trans (hd9.trans hprev.d9_eq), hcs.d10_eq.trans (hd10.trans hprev.d10_eq),
   hcs.d11_eq.trans (hd11.trans hprev.d11_eq), hcs.d12_eq.trans (hd12.trans hprev.d12_eq), hcs.d13_eq.trans (hd13.trans hprev.d13_eq),
   hcs.d14_eq.trans (hd14.trans hprev.d14_eq), hcs.d15_eq.trans (hd15.trans hprev.d15_eq)⟩

theorem blr_regs_x0 {rPre r : MachineRegs} (hcs : CalleeSavedPreserved rPre r) {v0 : BitVec 64} (h0 : r.x0 = v0) :
    regsOwn r = regsOwn ({ r with x0 := v0, x19 := rPre.x19, x20 := rPre.x20, x21 := rPre.x21, x22 := rPre.x22, x23 := rPre.x23, x24 := rPre.x24, x25 := rPre.x25, x26 := rPre.x26, x27 := rPre.x27, x28 := rPre.x28, x29 := rPre.x29, sp := rPre.sp }) := by
  cases r; have h19 := hcs.x19_eq; have h20 := hcs.x20_eq; have h21 := hcs.x21_eq; have h22 := hcs.x22_eq; have h23 := hcs.x23_eq; have h24 := hcs.x24_eq
  have h25 := hcs.x25_eq; have h26 := hcs.x26_eq; have h27 := hcs.x27_eq; have h28 := hcs.x28_eq; have h29 := hcs.x29_eq; have hsp := hcs.sp_eq
  dsimp only at *; subst h0 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 hsp; rfl

theorem blr_regs_x01 {rPre r : MachineRegs} (hcs : CalleeSavedPreserved rPre r) {v0 v1 : BitVec 64} (h0 : r.x0 = v0) (h1 : r.x1 = v1) :
    regsOwn r = regsOwn ({ r with x0 := v0, x1 := v1, x19 := rPre.x19, x20 := rPre.x20, x21 := rPre.x21, x22 := rPre.x22, x23 := rPre.x23, x24 := rPre.x24, x25 := rPre.x25, x26 := rPre.x26, x27 := rPre.x27, x28 := rPre.x28, x29 := rPre.x29, sp := rPre.sp }) := by
  cases r; have h19 := hcs.x19_eq; have h20 := hcs.x20_eq; have h21 := hcs.x21_eq; have h22 := hcs.x22_eq; have h23 := hcs.x23_eq; have h24 := hcs.x24_eq
  have h25 := hcs.x25_eq; have h26 := hcs.x26_eq; have h27 := hcs.x27_eq; have h28 := hcs.x28_eq; have h29 := hcs.x29_eq; have hsp := hcs.sp_eq
  dsimp only at *; subst h0 h1 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 hsp; rfl

private theorem and3_eq_zero_of_mod8 {a : BitVec 64} (h : a.toNat % 8 = 0) : a &&& 3#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and]; change a.toNat &&& (2 ^ 2 - 1) = 0; rw [Nat.and_two_pow_sub_one_eq_mod a.toNat 2]; omega
private theorem cst16_off20_qword : leBytes128 (word128OfBytesLE cst16_off20Atom.bytes 0) = leBytes64 512#64 ++ leBytes64 0#64 := rfl

@[local simp] private theorem stderrFmtVtable_stackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hb : (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_55Atom.id).toNat + 0x20 ≤ 2 ^ 64) (ha : (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_55Atom.id).toNat % 8 = 0)
    (hp : PanicHookPlacement pl) (he : PanicHookExtraPlacement pl) (hcp : ctx ⊢ PanicHookLoadedCtx pl) (hce : ctx ⊢ PanicHookExtraCtx pl) :
    (stderrFmtVtable (onExit := onExit) hb ha hp he hcp hce).stackNeed = 192 := rfl
@[local simp] private theorem cursorFmtVtable_stackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (cp bp : BitVec 64) (hb : (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_52Atom.id).toNat + 0x20 ≤ 2 ^ 64) (ha : (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_52Atom.id).toNat % 8 = 0)
    (hp : PanicHookPlacement pl) (he : PanicHookExtraPlacement pl) (hcp : ctx ⊢ PanicHookLoadedCtx pl) (hce : ctx ⊢ PanicHookExtraCtx pl) :
    (cursorFmtVtable (onExit := onExit) cp bp hb ha hp he hcp hce).stackNeed = 96 := rfl

/-! ## 2. `Stderr::write_fmt` (Inline & 4-Args) and `Cursor::write_fmt` (4-Args) -/

private theorem panicMsg4ArgsBytes_append_note_eq (fileBytes msgBytes : List (BitVec 8))
    (line col : BitVec 32) :
    panicMsg4ArgsBytes lanon_1699e6c0cf99637dfdb5a66151c647f0_91Atom.bytes fileBytes msgBytes 1#64 line col ++
      lanon_1699e6c0cf99637dfdb5a66151c647f0_123Atom.bytes =
    panicBannerBytes fileBytes line col msgBytes := by
  have hpre :
      ([0x0a#8, 0x74#8, 0x68#8, 0x72#8, 0x65#8, 0x61#8, 0x64#8, 0x20#8, 0x27#8] ++
        lanon_1699e6c0cf99637dfdb5a66151c647f0_91Atom.bytes ++
        [0x27#8, 0x20#8, 0x28#8] ++ Arm64.formatDecimalNat (1#64 : BitVec 64).toNat ++
        [0x29#8, 0x20#8, 0x70#8, 0x61#8, 0x6e#8, 0x69#8, 0x63#8, 0x6b#8, 0x65#8, 0x64#8,
          0x20#8, 0x61#8, 0x74#8, 0x20#8]) =
      bytesOfString "\nthread '<unnamed>' (1) panicked at " := by decide
  have hmid : ([0x3a#8, 0x0a#8] : List (BitVec 8)) = bytesOfString ":\n" := by decide
  have hsuf : ([0x0a#8] : List (BitVec 8)) ++ lanon_1699e6c0cf99637dfdb5a66151c647f0_123Atom.bytes =
      bytesOfString "\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n" := by decide
  dsimp only [panicMsg4ArgsBytes, locDisplayBytes, panicBannerBytes]
  rw [← hpre, ← hmid, ← hsuf]
  simp only [List.append_assoc]

@[expose] def stderrWriteFmtInlineSpec (strPtr : BitVec 64) (sdq : Dfrac) (bs errInit : List (BitVec 8)) : AbiSpec where
  stackNeed := 368
  pre := fun rb => ⌜rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 (2 * bs.length + 1) ∧ bs.length < 2 ^ 63 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo strPtr sdq bs ∗ stderrStream errInit
  post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ ptsTo strPtr sdq bs ∗ stderrStream (errInit ++ bs)
@[simp] theorem stderrWriteFmtInlineSpec_frameX16 (sp : BitVec 64) (sdq : Dfrac) (bs ei : List (BitVec 8)) : (stderrWriteFmtInlineSpec sp sdq bs ei).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem stderrWriteFmtInlineSpec_frameX30 (sp : BitVec 64) (sdq : Dfrac) (bs ei : List (BitVec 8)) : (stderrWriteFmtInlineSpec sp sdq bs ei).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

set_option maxRecDepth 4000 in
theorem stderr_write_fmt_inline_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (strPtr : BitVec 64) (sdq : Dfrac) (bs errInit : List (BitVec 8)) (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit (pl.atomAddr rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_fmtBaAtom.id) ctx (stderrWriteFmtInlineSpec strPtr sdq bs errInit) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_fmtBaAtom pl := Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel)
  have h55_ro : ctx ⊢ RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_55Atom pl := Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk5; sep_cancel)
  have hven := hplPh.no_veneers rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_fmtBaAtom.id 40
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [stderrWriteFmtInlineSpec]
  refine ro_bounds_from_ctx lanon_1699e6c0cf99637dfdb5a66151c647f0_55Atom pl h55_ro fun h55_al_raw h55_b48 => ?_
  have h55_al : (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_55Atom.id).toNat % 8 = 0 := h55_al_raw
  have h55_bnd : (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_55Atom.id).toNat + 0x20 ≤ 2 ^ 64 := by change (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_55Atom.id).toNat + 48 ≤ 2 ^ 48 at h55_b48; omega
  apply Reaches.assert_pure (φ := rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 (2 * bs.length + 1) ∧ bs.length < 2 ^ 63 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64) (by sep_frame)
  rintro ⟨hx1, hx2, hlen, hstr_bnd⟩; sym_stack_alloc 64; sym_steps 10
  have hfw := fmt_write_inline_str_sym_ok (stderrFmtVtable (onExit := onExit) h55_bnd h55_al hplPh hplEx hctxPh hctxEx) (rb.sp - 64#64) strPtr sdq bs errInit hplPh hctxPh
  rw [hx1, hx2]; refine reaches_ent_sub (B := (stderrFmtVtable (onExit := onExit) h55_bnd h55_al hplPh hplEx hctxPh hctxEx).recv (rb.sp - 64#64) errInit false) (by sep_cancel; exact Entails.rfl) (pure_sepConj_intro_left rfl Entails.rfl) ?_
  sym_call hfw; dsimp only [stderrFmtVtable, stderrRecv]
  refine reaches_pull_exists_raw Bool (by sep_cancel; exact Entails.rfl) fun failed => ?_; refine reaches_pull_exists_raw (List (BitVec 8)) (by sep_cancel; exact Entails.rfl) fun s' => ?_
  apply Reaches.assert_pure (φ := (failed = false ∧ s' = errInit ++ bs) ∧ rb_ret.x0.truncate 32 = (if failed then 1#32 else 0#32)) (by sep_frame)
  rintro ⟨⟨rfl, rfl⟩, hw0⟩; have hs8_al := sp_sub_off_al8 64 8 hsp hsp_bound rfl rfl (by decide)
  refine reaches_eq_sub (by sep_cancel; exact Entails.rfl) (split_pair_u64 (rb.sp - 64#64) rb.x0 0#64) ?_; dsimp only [ptsToU64]; sym_steps 2; sym_branch hcbz8
  · sym_steps 4; norm_regs; refine reaches_bupd_sub (by dsimp only [ptsToU64]; sep_cancel; exact Entails.rfl) (reclaim_adapter32 (rb.sp - 64#64) rb.x0 0#64) ?_; sym_stack_free; sym_ret
  · rw [cond_false] at hw0; rw [hw0] at hcbz8; simp at hcbz8

@[expose] def stderrWriteFmt4ArgsSpec (pl : LinkPlacement) (argsPtr nameRefPtr namePtr tidValPtr tidVal locRefPtr locPtr filePtr msgRefPtr msgPtr : BitVec 64)
    (nameBytes fileBytes msgBytes errInit : List (BitVec 8)) (line col : BitVec 32) (mdq : Dfrac) : AbiSpec where
  stackNeed := 592
  pre := fun rb => ⌜rb.x1 = pl.atomAddr str1_1_off42dAtom.id ∧ rb.x2 = argsPtr⌝ ∗
    panicMsg4ArgsRes pl argsPtr nameRefPtr namePtr tidValPtr tidVal locRefPtr locPtr filePtr msgRefPtr msgPtr nameBytes fileBytes msgBytes line col mdq ∗ stderrStream errInit
  post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗
    panicMsg4ArgsRes pl argsPtr nameRefPtr namePtr tidValPtr tidVal locRefPtr locPtr filePtr msgRefPtr msgPtr nameBytes fileBytes msgBytes line col mdq ∗
    stderrStream (errInit ++ panicMsg4ArgsBytes nameBytes fileBytes msgBytes tidVal line col)
@[simp] theorem stderrWriteFmt4ArgsSpec_frameX16 (pl : LinkPlacement) (a nr np tvp tv lr lp fp mr mp : BitVec 64) (nb fb mb ei : List (BitVec 8)) (ln cl : BitVec 32) (mdq : Dfrac) : (stderrWriteFmt4ArgsSpec pl a nr np tvp tv lr lp fp mr mp nb fb mb ei ln cl mdq).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem stderrWriteFmt4ArgsSpec_frameX30 (pl : LinkPlacement) (a nr np tvp tv lr lp fp mr mp : BitVec 64) (nb fb mb ei : List (BitVec 8)) (ln cl : BitVec 32) (mdq : Dfrac) : (stderrWriteFmt4ArgsSpec pl a nr np tvp tv lr lp fp mr mp nb fb mb ei ln cl mdq).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

set_option maxRecDepth 4000 in
theorem stderr_write_fmt_4args_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (argsPtr nameRefPtr namePtr tidValPtr tidVal locRefPtr locPtr filePtr msgRefPtr msgPtr : BitVec 64)
    (nameBytes fileBytes msgBytes errInit : List (BitVec 8)) (line col : BitVec 32) (mdq : Dfrac)
    (hargs_al : argsPtr.toNat % 8 = 0) (hargs_bnd : argsPtr.toNat + 64 ≤ 2 ^ 64) (hnref_al : nameRefPtr.toNat % 8 = 0) (hnref_bnd : nameRefPtr.toNat + 16 ≤ 2 ^ 64)
    (hname_bnd : namePtr.toNat + nameBytes.length ≤ 2 ^ 64) (htid_al : tidValPtr.toNat % 8 = 0) (hlref_al : locRefPtr.toNat % 8 = 0) (hlref_bnd : locRefPtr.toNat + 8 ≤ 2 ^ 64)
    (hloc_al : locPtr.toNat % 8 = 0) (hloc_bnd : locPtr.toNat + 24 ≤ 2 ^ 64) (hfile_bnd : filePtr.toNat + fileBytes.length ≤ 2 ^ 64)
    (hmref_al : msgRefPtr.toNat % 8 = 0) (hmref_bnd : msgRefPtr.toNat + 16 ≤ 2 ^ 64) (hmsg_bnd : msgPtr.toNat + msgBytes.length ≤ 2 ^ 64)
    (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit (pl.atomAddr rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_fmtBaAtom.id)
      ctx (stderrWriteFmt4ArgsSpec pl argsPtr nameRefPtr namePtr tidValPtr tidVal locRefPtr locPtr filePtr msgRefPtr msgPtr nameBytes fileBytes msgBytes errInit line col mdq) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_fmtBaAtom pl := Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel)
  have h55_ro : ctx ⊢ RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_55Atom pl := Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk5; sep_cancel)
  have hven := hplPh.no_veneers rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_fmtBaAtom.id 40
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [stderrWriteFmt4ArgsSpec]
  refine ro_bounds_from_ctx lanon_1699e6c0cf99637dfdb5a66151c647f0_55Atom pl h55_ro fun h55_al_raw h55_b48 => ?_
  have h55_al : (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_55Atom.id).toNat % 8 = 0 := h55_al_raw
  have h55_bnd : (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_55Atom.id).toNat + 0x20 ≤ 2 ^ 64 := by change (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_55Atom.id).toNat + 48 ≤ 2 ^ 48 at h55_b48; omega
  apply Reaches.assert_pure (φ := rb.x1 = pl.atomAddr str1_1_off42dAtom.id ∧ rb.x2 = argsPtr) (by sep_frame); rintro ⟨hx1, hx2⟩; sym_stack_alloc 64; sym_steps 10
  have hfw := panic_msg_4args_fmt_write_sym_ok (stderrFmtVtable (onExit := onExit) h55_bnd h55_al hplPh hplEx hctxPh hctxEx)
    (fun _ _ _ h => h.2) (rb.sp - 64#64) argsPtr nameRefPtr namePtr tidValPtr tidVal locRefPtr locPtr filePtr msgRefPtr msgPtr
    nameBytes fileBytes msgBytes errInit line col mdq hargs_al hargs_bnd hnref_al hnref_bnd hname_bnd htid_al hlref_al hlref_bnd hloc_al hloc_bnd hfile_bnd hmref_al hmref_bnd hmsg_bnd hplPh hplEx hctxPh hctxEx
  rw [hx1, hx2]; refine reaches_ent_sub (B := (stderrFmtVtable (onExit := onExit) h55_bnd h55_al hplPh hplEx hctxPh hctxEx).recv (rb.sp - 64#64) errInit false) (by sep_cancel; exact Entails.rfl) (pure_sepConj_intro_left rfl Entails.rfl) ?_
  sym_call hfw; dsimp only [stderrFmtVtable, stderrRecv]
  refine reaches_pull_exists_raw Bool (by sep_cancel; exact Entails.rfl) fun failed => ?_
  refine reaches_pull_exists_raw (List (BitVec 8)) (by sep_cancel; exact Entails.rfl) fun s' => ?_
  apply Reaches.assert_pure (φ := ((failed = false → s' = errInit ++ panicMsg4ArgsBytes nameBytes fileBytes msgBytes tidVal line col) ∧ rb_ret.x0.truncate 32 = (if failed then 1#32 else 0#32)) ∧ failed = false) (by sep_frame)
  rintro ⟨⟨hs', hw0⟩, rfl⟩; have hs'_eq := hs' rfl; subst hs'_eq; have hs8_al := sp_sub_off_al8 64 8 hsp hsp_bound rfl rfl (by decide)
  refine reaches_eq_sub (by sep_cancel; exact Entails.rfl) (split_pair_u64 (rb.sp - 64#64) rb.x0 0#64) ?_; dsimp only [ptsToU64]; sym_steps 2; sym_branch hcbz8
  · sym_steps 4; norm_regs; refine reaches_bupd_sub (by dsimp only [ptsToU64]; sep_cancel; exact Entails.rfl) (reclaim_adapter32 (rb.sp - 64#64) rb.x0 0#64) ?_; sym_stack_free; sym_ret
  · rw [cond_false] at hw0; rw [hw0] at hcbz8; simp at hcbz8

@[expose] def cursorWriteFmt4ArgsOut (pl : LinkPlacement) (cursorPtr bufPtr resX0 : BitVec 64)
    (expectedBytes : List (BitVec 8)) (failed : Bool) : SepProp :=
  if failed then ⌜resX0 = pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id⌝ ∗ ptsToUninit cursorPtr 24 ∗ ptsToUninit bufPtr 512
  else ⌜resX0 = 0#64 ∧ expectedBytes.length ≤ 512⌝ ∗
    ptsToU64 cursorPtr .full bufPtr ∗ ptsToU64 (cursorPtr + 8#64) .full 512#64 ∗ ptsToU64 (cursorPtr + 16#64) .full (BitVec.ofNat 64 expectedBytes.length) ∗
    ptsTo bufPtr .full expectedBytes ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 expectedBytes.length) (512 - expectedBytes.length)

@[expose] def cursorWriteFmt4ArgsSpec (pl : LinkPlacement) (cursorPtr bufPtr argsPtr nameRefPtr namePtr tidValPtr tidVal locRefPtr locPtr filePtr msgRefPtr msgPtr : BitVec 64)
    (nameBytes fileBytes msgBytes : List (BitVec 8)) (line col : BitVec 32) (mdq : Dfrac) : AbiSpec where
  stackNeed := 560
  pre := fun rb => ⌜rb.x0 = cursorPtr ∧ rb.x1 = pl.atomAddr str1_1_off42dAtom.id ∧ rb.x2 = argsPtr ∧ cursorPtr.toNat % 8 = 0 ∧ cursorPtr.toNat + 24 ≤ 2 ^ 64 ∧ bufPtr.toNat + 512 ≤ 2 ^ 64⌝ ∗
    ptsToU64 cursorPtr .full bufPtr ∗ ptsToU64 (cursorPtr + 8#64) .full 512#64 ∗ ptsToU64 (cursorPtr + 16#64) .full 0#64 ∗ ptsToUninit bufPtr 512 ∗
    panicMsg4ArgsRes pl argsPtr nameRefPtr namePtr tidValPtr tidVal locRefPtr locPtr filePtr msgRefPtr msgPtr nameBytes fileBytes msgBytes line col mdq
  post := fun _ rb' => panicMsg4ArgsRes pl argsPtr nameRefPtr namePtr tidValPtr tidVal locRefPtr locPtr filePtr msgRefPtr msgPtr nameBytes fileBytes msgBytes line col mdq ∗
    ∃ₛ failed : Bool, cursorWriteFmt4ArgsOut pl cursorPtr bufPtr rb'.x0 (panicMsg4ArgsBytes nameBytes fileBytes msgBytes tidVal line col) failed
@[simp] theorem cursorWriteFmt4ArgsSpec_frameX16 (pl : LinkPlacement) (cp bp a nr np tvp tv lr lp fp mr mp : BitVec 64) (nb fb mb : List (BitVec 8)) (ln cl : BitVec 32) (mdq : Dfrac) : (cursorWriteFmt4ArgsSpec pl cp bp a nr np tvp tv lr lp fp mr mp nb fb mb ln cl mdq).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem cursorWriteFmt4ArgsSpec_frameX30 (pl : LinkPlacement) (cp bp a nr np tvp tv lr lp fp mr mp : BitVec 64) (nb fb mb : List (BitVec 8)) (ln cl : BitVec 32) (mdq : Dfrac) : (cursorWriteFmt4ArgsSpec pl cp bp a nr np tvp tv lr lp fp mr mp nb fb mb ln cl mdq).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

set_option maxRecDepth 4000 in
theorem cursor_write_fmt_4args_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (cursorPtr bufPtr argsPtr nameRefPtr namePtr tidValPtr tidVal locRefPtr locPtr filePtr msgRefPtr msgPtr : BitVec 64)
    (nameBytes fileBytes msgBytes : List (BitVec 8)) (line col : BitVec 32) (mdq : Dfrac)
    (hargs_al : argsPtr.toNat % 8 = 0) (hargs_bnd : argsPtr.toNat + 64 ≤ 2 ^ 64) (hnref_al : nameRefPtr.toNat % 8 = 0) (hnref_bnd : nameRefPtr.toNat + 16 ≤ 2 ^ 64)
    (hname_bnd : namePtr.toNat + nameBytes.length ≤ 2 ^ 64) (htid_al : tidValPtr.toNat % 8 = 0) (hlref_al : locRefPtr.toNat % 8 = 0) (hlref_bnd : locRefPtr.toNat + 8 ≤ 2 ^ 64)
    (hloc_al : locPtr.toNat % 8 = 0) (hloc_bnd : locPtr.toNat + 24 ≤ 2 ^ 64) (hfile_bnd : filePtr.toNat + fileBytes.length ≤ 2 ^ 64)
    (hmref_al : msgRefPtr.toNat % 8 = 0) (hmref_bnd : msgRefPtr.toNat + 16 ≤ 2 ^ 64) (hmsg_bnd : msgPtr.toNat + msgBytes.length ≤ 2 ^ 64)
    (h381_ne0 : pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id ≠ 0#64)
    (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit (pl.atomAddr rNvYINtNtNtCs2kXltWtc1W_4core2io6cursor6CursorQShENtNtCsiKaSbYLw9fL_3std2io5Write9write_fmtBQAtom.id)
      ctx (cursorWriteFmt4ArgsSpec pl cursorPtr bufPtr argsPtr nameRefPtr namePtr tidValPtr tidVal locRefPtr locPtr filePtr msgRefPtr msgPtr nameBytes fileBytes msgBytes line col mdq) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvYINtNtNtCs2kXltWtc1W_4core2io6cursor6CursorQShENtNtCsiKaSbYLw9fL_3std2io5Write9write_fmtBQAtom pl := Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk1; sep_cancel)
  have h52_ro : ctx ⊢ RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_52Atom pl := Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk3; sep_cancel)
  have hven := hplPh.no_veneers rNvYINtNtNtCs2kXltWtc1W_4core2io6cursor6CursorQShENtNtCsiKaSbYLw9fL_3std2io5Write9write_fmtBQAtom.id 40
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [cursorWriteFmt4ArgsSpec]
  refine ro_bounds_from_ctx lanon_1699e6c0cf99637dfdb5a66151c647f0_52Atom pl h52_ro fun h52_al_raw h52_b48 => ?_
  have h52_al : (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_52Atom.id).toNat % 8 = 0 := h52_al_raw
  have h52_bnd : (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_52Atom.id).toNat + 0x20 ≤ 2 ^ 64 := by change (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_52Atom.id).toNat + 48 ≤ 2 ^ 48 at h52_b48; omega
  apply Reaches.assert_pure (φ := rb.x0 = cursorPtr ∧ rb.x1 = pl.atomAddr str1_1_off42dAtom.id ∧ rb.x2 = argsPtr ∧ cursorPtr.toNat % 8 = 0 ∧ cursorPtr.toNat + 24 ≤ 2 ^ 64 ∧ bufPtr.toNat + 512 ≤ 2 ^ 64) (by sep_frame)
  rintro ⟨hx0, hx1, hx2, hcur_al, hcur_bnd, hbuf_bnd⟩; sym_stack_alloc 64
  have hs_al := sp_sub_al8 64 hsp hsp_bound rfl; have hs8_al := sp_sub_off_al8 64 8 hsp hsp_bound rfl rfl (by decide)
  have hs_bnd : (rb.sp - 64#64).toNat + 16 ≤ 2 ^ 64 := by simpa [BitVec.add_zero] using sp_sub_off_bnd 64 0 16 hsp_bound (by decide)
  sym_steps 10; rw [hx0, hx1, hx2]; refine reaches_eq_sub (by sep_cancel; exact Entails.rfl) (split_pair_u64 (rb.sp - 64#64) cursorPtr 0#64) ?_
  have hfw := panic_msg_4args_fmt_write_sym_ok (cursorFmtVtable (onExit := onExit) cursorPtr bufPtr h52_bnd h52_al hplPh hplEx hctxPh hctxEx)
    (fun _ _ _ h => by rcases h with ⟨_, rfl⟩ | hc; exact rfl; cases hc)
    (rb.sp - 64#64) argsPtr nameRefPtr namePtr tidValPtr tidVal locRefPtr locPtr filePtr msgRefPtr msgPtr
    nameBytes fileBytes msgBytes ([] : List (BitVec 8)) line col mdq hargs_al hargs_bnd hnref_al hnref_bnd hname_bnd htid_al hlref_al hlref_bnd hloc_al hloc_bnd hfile_bnd hmref_al hmref_bnd hmsg_bnd hplPh hplEx hctxPh hctxEx
  let inv := panicMsg4ArgsRes pl argsPtr nameRefPtr namePtr tidValPtr tidVal locRefPtr locPtr filePtr msgRefPtr msgPtr nameBytes fileBytes msgBytes line col mdq
  have hinit_recv : (ptsToU64 (rb.sp - 64#64) .full cursorPtr ∗ ptsToU64 ((rb.sp - 64#64) + 8#64) .full 0#64 ∗
      ptsToU64 cursorPtr .full bufPtr ∗ ptsToU64 (cursorPtr + 8#64) .full 512#64 ∗ ptsToU64 (cursorPtr + 16#64) .full 0#64 ∗ ptsToUninit bufPtr 512) ⊢
      (cursorFmtVtable (onExit := onExit) cursorPtr bufPtr h52_bnd h52_al hplPh hplEx hctxPh hctxEx).recv (rb.sp - 64#64) ([] : List (BitVec 8)) false := by
    dsimp only [cursorFmtVtable, cursorRecv]; rw [cond_false]
    refine pure_sepConj_intro_left ⟨by decide, hs_al, hs_bnd, hcur_al, hcur_bnd, hbuf_bnd⟩ ?_
    dsimp only [List.length_nil, Nat.sub_zero]; rw [ptsTo_nil, show bufPtr + BitVec.ofNat 64 0 = bufPtr from BitVec.add_zero bufPtr]; sep_perm
  refine reaches_ent_sub (B := (cursorFmtVtable (onExit := onExit) cursorPtr bufPtr h52_bnd h52_al hplPh hplEx hctxPh hctxEx).recv (rb.sp - 64#64) ([] : List (BitVec 8)) false) (by sep_cancel; exact Entails.rfl) hinit_recv ?_
  sym_call hfw; refine reaches_pull_exists_raw Bool (by sep_cancel; exact Entails.rfl) fun failed => ?_
  refine reaches_pull_exists_raw (List (BitVec 8)) (by sep_cancel; exact Entails.rfl) fun written => ?_
  refine reaches_pull_pure_after_regs fun ⟨hwrit, hw0⟩ => ?_
  cases failed
  · have hweq : written = panicMsg4ArgsBytes nameBytes fileBytes msgBytes tidVal line col := by simpa using hwrit rfl
    subst hweq; dsimp only [cursorFmtVtable, cursorRecv]; rw [cond_false] at hw0 ⊢
    apply Reaches.assert_pure (φ := (panicMsg4ArgsBytes nameBytes fileBytes msgBytes tidVal line col).length ≤ 512 ∧ (rb.sp - 64#64).toNat % 8 = 0 ∧ (rb.sp - 64#64).toNat + 16 ≤ 2 ^ 64 ∧ cursorPtr.toNat % 8 = 0 ∧ cursorPtr.toNat + 24 ≤ 2 ^ 64 ∧ bufPtr.toNat + 512 ≤ 2 ^ 64) (by sep_frame)
    rintro ⟨hpos, _, _, _, _, _⟩; dsimp only [ptsToU64]; sym_steps 2; sym_branch hcbz8
    · sym_steps 4; norm_regs; refine reaches_bupd_sub (by dsimp only [ptsToU64]; sep_cancel; exact Entails.rfl) (reclaim_adapter32 (rb.sp - 64#64) cursorPtr 0#64) ?_
      sym_stack_free; try rw [show ∀ C R T : SepProp, StackBelow rb.sp 560 ∗ C ∗ R ∗ T = C ∗ R ∗ StackBelow rb.sp 560 ∗ T from fun _ _ _ => by sep_perm]
      refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (Q2 := inv ∗ ∃ₛ fl : Bool, cursorWriteFmt4ArgsOut pl cursorPtr bufPtr 0#64 (panicMsg4ArgsBytes nameBytes fileBytes msgBytes tidVal line col) fl) ?_))) (by sym_ret)
      dsimp only [inv]; sep_cancel; refine Entails.trans ?_ (sepExists_intro _ false); dsimp only [cursorWriteFmt4ArgsOut, ptsToU64]; rw [cond_false]
      exact pure_sepConj_intro_left ⟨rfl, hpos⟩ (by sep_frame)
    · rw [hw0] at hcbz8; simp at hcbz8
  · dsimp only [cursorFmtVtable, cursorRecv]; rw [cond_true] at hw0 ⊢; dsimp only [ptsToU64]; sym_steps 2; sym_branch hcbz8
    · rw [hw0] at hcbz8; simp at hcbz8
    · sym_branch hcbz0
      · exfalso; exact h381_ne0 (eq_of_beq hcbz0)
      · sym_steps 3; norm_regs; refine reaches_bupd_sub (by dsimp only [ptsToU64]; sep_cancel; exact Entails.rfl) (reclaim_adapter32 (rb.sp - 64#64) cursorPtr (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id)) ?_
        sym_stack_free; try rw [show ∀ C R T : SepProp, StackBelow rb.sp 560 ∗ C ∗ R ∗ T = C ∗ R ∗ StackBelow rb.sp 560 ∗ T from fun _ _ _ => by sep_perm]
        refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (Q2 := inv ∗ ∃ₛ fl : Bool, cursorWriteFmt4ArgsOut pl cursorPtr bufPtr (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id) (panicMsg4ArgsBytes nameBytes fileBytes msgBytes tidVal line col) fl) ?_))) (by sym_ret)
        dsimp only [inv]; sep_cancel; refine Entails.trans ?_ (sepExists_intro _ true); dsimp only [cursorWriteFmt4ArgsOut]; rw [cond_true]; exact pure_sepConj_intro_left rfl (by sep_frame)

/-! ## 3. `thread::current::with_current_name` (`"<unnamed>"` Fast Path) -/

@[expose] def withCurrentNameSpec (pl : LinkPlacement) (envPtr stderrDataPtr locRefPtr locPtr filePtr msgRefPtr msgPtr : BitVec 64)
    (envDq bpDq mdq : Dfrac) (fileBytes msgBytes errInit : List (BitVec 8)) (line col : BitVec 32) : AbiSpec where
  stackNeed := 1312
  pre := fun rb => ⌜rb.x0 = envPtr ∧ rb.x1 = 0#64 ∧ envPtr.toNat % 8 = 0 ∧ envPtr.toNat + 32 ≤ 2 ^ 64 ∧ locRefPtr.toNat % 8 = 0 ∧ locRefPtr.toNat + 8 ≤ 2 ^ 64 ∧
      locPtr.toNat % 8 = 0 ∧ locPtr.toNat + 24 ≤ 2 ^ 64 ∧ filePtr.toNat + fileBytes.length ≤ 2 ^ 64 ∧ msgRefPtr.toNat % 8 = 0 ∧ msgRefPtr.toNat + 16 ≤ 2 ^ 64 ∧ msgPtr.toNat + msgBytes.length ≤ 2 ^ 64⌝ ∗
    ptsTo envPtr envDq (leBytes64 locRefPtr ++ leBytes64 msgRefPtr) ∗ ptsTo (envPtr + 16#64) envDq (leBytes64 stderrDataPtr ++ leBytes64 (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_353Atom.id)) ∗
    ptsToU64 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 16#64) bpDq 0#64 ∗ ptsToU64 locRefPtr .full locPtr ∗ locDataRes locPtr filePtr fileBytes line col ∗
    ptsTo msgRefPtr .full (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBytes.length)) ∗ ptsTo msgPtr mdq msgBytes ∗ stderrStream errInit
  post := fun _ _ =>
    ptsTo envPtr envDq (leBytes64 locRefPtr ++ leBytes64 msgRefPtr) ∗ ptsTo (envPtr + 16#64) envDq (leBytes64 stderrDataPtr ++ leBytes64 (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_353Atom.id)) ∗
    ptsToU64 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 16#64) bpDq 0#64 ∗ ptsToU64 locRefPtr .full locPtr ∗ locDataRes locPtr filePtr fileBytes line col ∗
    ptsTo msgRefPtr .full (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBytes.length)) ∗ ptsTo msgPtr mdq msgBytes ∗
    stderrStream (errInit ++ panicMsg4ArgsBytes lanon_1699e6c0cf99637dfdb5a66151c647f0_91Atom.bytes fileBytes msgBytes 1#64 line col)
@[simp] theorem withCurrentNameSpec_frameX16 (pl : LinkPlacement) (ep sd lr lp fp mr mp : BitVec 64) (ed bd md : Dfrac) (fb mb ei : List (BitVec 8)) (ln cl : BitVec 32) : (withCurrentNameSpec pl ep sd lr lp fp mr mp ed bd md fb mb ei ln cl).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem withCurrentNameSpec_frameX30 (pl : LinkPlacement) (ep sd lr lp fp mr mp : BitVec 64) (ed bd md : Dfrac) (fb mb ei : List (BitVec 8)) (ln cl : BitVec 32) : (withCurrentNameSpec pl ep sd lr lp fp mr mp ed bd md fb mb ei ln cl).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private structure WcnUpperPreserved (rb r : MachineRegs) : Prop where
  x26_eq : r.x26 = rb.x26
  x27_eq : r.x27 = rb.x27
  d8_eq : r.simd.v8.truncate 64 = rb.simd.v8.truncate 64
  d9_eq : r.simd.v9.truncate 64 = rb.simd.v9.truncate 64
  d10_eq : r.simd.v10.truncate 64 = rb.simd.v10.truncate 64
  d11_eq : r.simd.v11.truncate 64 = rb.simd.v11.truncate 64
  d12_eq : r.simd.v12.truncate 64 = rb.simd.v12.truncate 64
  d13_eq : r.simd.v13.truncate 64 = rb.simd.v13.truncate 64
  d14_eq : r.simd.v14.truncate 64 = rb.simd.v14.truncate 64
  d15_eq : r.simd.v15.truncate 64 = rb.simd.v15.truncate 64
private theorem WcnUpperPreserved.of_cs {rb r1 r2 : MachineRegs} (h2 : CalleeSavedPreserved r1 r2) (h1 : WcnUpperPreserved rb r1) : WcnUpperPreserved rb r2 :=
  ⟨h2.x26_eq.trans h1.x26_eq, h2.x27_eq.trans h1.x27_eq, h2.d8_eq.trans h1.d8_eq, h2.d9_eq.trans h1.d9_eq, h2.d10_eq.trans h1.d10_eq,
   h2.d11_eq.trans h1.d11_eq, h2.d12_eq.trans h1.d12_eq, h2.d13_eq.trans h1.d13_eq, h2.d14_eq.trans h1.d14_eq, h2.d15_eq.trans h1.d15_eq⟩

private theorem split_saved80 (b : BitVec 64) : ptsToUninit b 80 = (ptsToUninit b 16 ∗ ptsToUninit (b + 16#64) 16 ∗ ptsToUninit (b + 32#64) 16 ∗ ptsToUninit (b + 48#64) 16 ∗ ptsToUninit (b + 64#64) 16) := by
  rw [ptsToUninit_add (addr := b) (m := 16) (n := 64) (by omega), ptsToUninit_add (addr := b + 16#64) (m := 16) (n := 48) (by omega), bv_add_add_c b 16#64 16#64 32#64, ptsToUninit_add (addr := b + 32#64) (m := 16) (n := 32) (by omega), bv_add_add_c b 32#64 16#64 48#64, ptsToUninit_add (addr := b + 48#64) (m := 16) (n := 16) (by omega), bv_add_add_c b 48#64 16#64 64#64]

private theorem split_wcn_frame640 (s1 : BitVec 64) :
    ptsToUninit (s1 - 640#64) 640 = (ptsToUninit (s1 - 640#64) 8 ∗ ptsToUninit ((s1 - 640#64) + 8#64) 16 ∗ ptsToUninit ((s1 - 640#64) + 24#64) 8 ∗
      ptsToUninit ((s1 - 640#64) + 32#64) 512 ∗ ptsToUninit (s1 - 96#64) 8 ∗ ptsToUninit (s1 - 88#64) 8 ∗
      ptsToUninit (s1 - 80#64) 16 ∗ ptsToUninit (s1 - 64#64) 16 ∗ ptsToUninit (s1 - 48#64) 16 ∗ ptsToUninit (s1 - 32#64) 16 ∗ ptsToUninit (s1 - 16#64) 16) := by
  rw [ptsToUninit_add (addr := s1 - 640#64) (m := 8) (n := 632) (by omega), ptsToUninit_add (addr := (s1 - 640#64) + 8#64) (m := 16) (n := 616) (by omega), bv_add_add_c (s1 - 640#64) 8#64 16#64 24#64,
    ptsToUninit_add (addr := (s1 - 640#64) + 24#64) (m := 8) (n := 608) (by omega), bv_add_add_c (s1 - 640#64) 24#64 8#64 32#64, ptsToUninit_add (addr := (s1 - 640#64) + 32#64) (m := 512) (n := 96) (by omega),
    bv_add_add_c (s1 - 640#64) 32#64 512#64 544#64, bv_sub_add_c s1 640#64 544#64 96#64, ptsToUninit_add (addr := s1 - 96#64) (m := 8) (n := 88) (by omega), bv_sub_add_c s1 96#64 8#64 88#64,
    ptsToUninit_add (addr := s1 - 88#64) (m := 8) (n := 80) (by omega), bv_sub_add_c s1 88#64 8#64 80#64, ptsToUninit_add (addr := s1 - 80#64) (m := 16) (n := 64) (by omega), bv_sub_add_c s1 80#64 16#64 64#64,
    ptsToUninit_add (addr := s1 - 64#64) (m := 16) (n := 48) (by omega), bv_sub_add_c s1 64#64 16#64 48#64, ptsToUninit_add (addr := s1 - 48#64) (m := 16) (n := 32) (by omega), bv_sub_add_c s1 48#64 16#64 32#64,
    ptsToUninit_add (addr := s1 - 32#64) (m := 16) (n := 16) (by omega), bv_sub_add_c s1 32#64 16#64 16#64]

private theorem reclaim_wcn_frame640 (s1 : BitVec 64) (b8 : List (BitVec 8)) (hb8 : b8.length = 16) (v24 : BitVec 64)
    (a0 a1 a2 a3 : List (BitVec 8)) (ha0 : a0.length = 16) (ha1 : a1.length = 16) (ha2 : a2.length = 16) (ha3 : a3.length = 16) :
    (ptsToUninit (s1 - 640#64) 8 ∗ ptsTo ((s1 - 640#64) + 8#64) .full b8 ∗ ptsToU64 ((s1 - 640#64) + 24#64) .full v24 ∗
      ptsToUninit ((s1 - 640#64) + 32#64) 512 ∗ ptsToUninit (s1 - 96#64) 8 ∗ ptsToUninit (s1 - 88#64) 24 ∗
      ptsTo (s1 - 64#64) .full a0 ∗ ptsTo (s1 - 48#64) .full a1 ∗ ptsTo (s1 - 32#64) .full a2 ∗ ptsTo (s1 - 16#64) .full a3) ⊢ |==> ptsToUninit (s1 - 640#64) 640 := by
  have hu24 : ptsToUninit (s1 - 88#64) 24 = (ptsToUninit (s1 - 88#64) 8 ∗ ptsToUninit (s1 - 80#64) 16) := by rw [ptsToUninit_add (addr := s1 - 88#64) (m := 8) (n := 16) (by omega), bv_sub_add_c s1 88#64 8#64 80#64]
  rw [hu24, sepConj_assoc (ptsToUninit (s1 - 88#64) 8), split_wcn_frame640 s1]; dsimp only [ptsToU64]
  exact bupd_of_l _ (bupd_pair (ptsTo_uninit_len hb8) (bupd_pair ptsTo_uninit_len (bupd_of_l _ (bupd_of_l _ (bupd_of_l _ (bupd_of_l _
    (bupd_pair (ptsTo_uninit_len ha0) (bupd_pair (ptsTo_uninit_len ha1) (bupd_pair (ptsTo_uninit_len ha2) (ptsTo_uninit_len ha3))))))))))

private theorem split_buf512 (s2 : BitVec 64) :
    ptsToUninit (s2 + 32#64) 512 = (ptsToUninit (s2 + 32#64) 16 ∗ ptsToUninit (s2 + 48#64) 32 ∗ ptsToUninit (s2 + 80#64) 32 ∗ ptsToUninit (s2 + 112#64) 32 ∗
      ptsToUninit (s2 + 144#64) 16 ∗ ptsToUninit (s2 + 160#64) 32 ∗ ptsToUninit (s2 + 192#64) 32 ∗ ptsToUninit (s2 + 224#64) 32 ∗ ptsToUninit (s2 + 256#64) 32 ∗
      ptsToUninit (s2 + 288#64) 32 ∗ ptsToUninit (s2 + 320#64) 32 ∗ ptsToUninit (s2 + 352#64) 32 ∗ ptsToUninit (s2 + 384#64) 32 ∗ ptsToUninit (s2 + 416#64) 32 ∗
      ptsToUninit (s2 + 448#64) 32 ∗ ptsToUninit (s2 + 480#64) 32 ∗ ptsToUninit (s2 + 512#64) 32) := by
  rw [ptsToUninit_add (addr := s2 + 32#64) (m := 16) (n := 496) (by omega), bv_add_add_c s2 32#64 16#64 48#64, ptsToUninit_add (addr := s2 + 48#64) (m := 32) (n := 464) (by omega), bv_add_add_c s2 48#64 32#64 80#64,
    ptsToUninit_add (addr := s2 + 80#64) (m := 32) (n := 432) (by omega), bv_add_add_c s2 80#64 32#64 112#64, ptsToUninit_add (addr := s2 + 112#64) (m := 32) (n := 400) (by omega), bv_add_add_c s2 112#64 32#64 144#64,
    ptsToUninit_add (addr := s2 + 144#64) (m := 16) (n := 384) (by omega), bv_add_add_c s2 144#64 16#64 160#64, ptsToUninit_add (addr := s2 + 160#64) (m := 32) (n := 352) (by omega), bv_add_add_c s2 160#64 32#64 192#64,
    ptsToUninit_add (addr := s2 + 192#64) (m := 32) (n := 320) (by omega), bv_add_add_c s2 192#64 32#64 224#64, ptsToUninit_add (addr := s2 + 224#64) (m := 32) (n := 288) (by omega), bv_add_add_c s2 224#64 32#64 256#64,
    ptsToUninit_add (addr := s2 + 256#64) (m := 32) (n := 256) (by omega), bv_add_add_c s2 256#64 32#64 288#64, ptsToUninit_add (addr := s2 + 288#64) (m := 32) (n := 224) (by omega), bv_add_add_c s2 288#64 32#64 320#64,
    ptsToUninit_add (addr := s2 + 320#64) (m := 32) (n := 192) (by omega), bv_add_add_c s2 320#64 32#64 352#64, ptsToUninit_add (addr := s2 + 352#64) (m := 32) (n := 160) (by omega), bv_add_add_c s2 352#64 32#64 384#64,
    ptsToUninit_add (addr := s2 + 384#64) (m := 32) (n := 128) (by omega), bv_add_add_c s2 384#64 32#64 416#64, ptsToUninit_add (addr := s2 + 416#64) (m := 32) (n := 96) (by omega), bv_add_add_c s2 416#64 32#64 448#64,
    ptsToUninit_add (addr := s2 + 448#64) (m := 32) (n := 64) (by omega), bv_add_add_c s2 448#64 32#64 480#64, ptsToUninit_add (addr := s2 + 480#64) (m := 32) (n := 32) (by omega), bv_add_add_c s2 480#64 32#64 512#64]

private theorem reclaim_buf512 (s2 : BitVec 64) (z16 z32 : List (BitVec 8)) (hz16 : z16.length = 16) (hz32 : z32.length = 32) :
    (ptsTo (s2 + 32#64) .full z16 ∗ ptsTo (s2 + 48#64) .full z32 ∗ ptsTo (s2 + 80#64) .full z32 ∗ ptsTo (s2 + 112#64) .full z32 ∗
      ptsTo (s2 + 144#64) .full z16 ∗ ptsTo (s2 + 160#64) .full z32 ∗ ptsTo (s2 + 192#64) .full z32 ∗ ptsTo (s2 + 224#64) .full z32 ∗
      ptsTo (s2 + 256#64) .full z32 ∗ ptsTo (s2 + 288#64) .full z32 ∗ ptsTo (s2 + 320#64) .full z32 ∗ ptsTo (s2 + 352#64) .full z32 ∗
      ptsTo (s2 + 384#64) .full z32 ∗ ptsTo (s2 + 416#64) .full z32 ∗ ptsTo (s2 + 448#64) .full z32 ∗ ptsTo (s2 + 480#64) .full z32 ∗
      ptsTo (s2 + 512#64) .full z32) ⊢ |==> ptsToUninit (s2 + 32#64) 512 := by
  rw [split_buf512 s2]; repeat refine bupd_pair (ptsTo_uninit_len (by assumption)) ?_
  exact ptsTo_uninit_len hz32

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
theorem with_current_name_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (envPtr stderrDataPtr locRefPtr locPtr filePtr msgRefPtr msgPtr : BitVec 64) (envDq bpDq mdq : Dfrac) (fileBytes msgBytes errInit : List (BitVec 8)) (line col : BitVec 32)
    (h381_ne0 : pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id ≠ 0#64)
    (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit (pl.atomAddr rNCINvNtNtCsiKaSbYLw9fL_3std6thread7current17with_current_nameNCNCNvNtB8_9panicking12default_hook00uE0B8Atom.id)
      ctx (withCurrentNameSpec pl envPtr stderrDataPtr locRefPtr locPtr filePtr msgRefPtr msgPtr envDq bpDq mdq fileBytes msgBytes errInit line col) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNCINvNtNtCsiKaSbYLw9fL_3std6thread7current17with_current_nameNCNCNvNtB8_9panicking12default_hook00uE0B8Atom pl := Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk0; sep_cancel)
  have hgot_gt : ctx ⊢ GotSlotFrozen pl (.sym "gettid" true) := Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk6; sep_cancel)
  have hgot_us : ctx ⊢ GotSlotFrozen pl (.sym "_RNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmt" false) := Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk6; sep_cancel)
  have h91_ro : ctx ⊢ RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_91Atom pl := Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk2; sep_cancel)
  have hcst_ro : ctx ⊢ RODataAtomLoaded cst16_off20Atom pl := Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk2; sep_cancel)
  have h353_ro : ctx ⊢ RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_353Atom pl := Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk3; sep_cancel)
  have h381_ro : ctx ⊢ RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom pl := Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk5; sep_cancel)
  have hven1 := hplPh.no_veneers rNCINvNtNtCsiKaSbYLw9fL_3std6thread7current17with_current_nameNCNCNvNtB8_9panicking12default_hook00uE0B8Atom.id 216
  have hven2 := hplPh.no_veneers rNCINvNtNtCsiKaSbYLw9fL_3std6thread7current17with_current_nameNCNCNvNtB8_9panicking12default_hook00uE0B8Atom.id 384
  have hbp16_al := align8_add _ 16 hplEx.broken_pipe_align8 rfl (by have := hplEx.broken_pipe_bound; omega)
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [withCurrentNameSpec]
  refine ro_bounds_from_ctx lanon_1699e6c0cf99637dfdb5a66151c647f0_91Atom pl h91_ro fun _ h91_b48 => ?_
  refine ro_bounds_from_ctx cst16_off20Atom pl hcst_ro fun hcst_al16 hcst_b48 => ?_
  refine ro_bounds_from_ctx lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom pl h381_ro fun h381_al_raw _ => ?_
  have h91_bnd : (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_91Atom.id).toNat + lanon_1699e6c0cf99637dfdb5a66151c647f0_91Atom.bytes.length ≤ 2 ^ 64 := by
    change (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_91Atom.id).toNat + 9 ≤ 2 ^ 48 at h91_b48; change (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_91Atom.id).toNat + 9 ≤ 2 ^ 64; omega
  have hcst_bnd : (pl.atomAddr cst16_off20Atom.id).toNat + 16 ≤ 2 ^ 64 := by change (pl.atomAddr cst16_off20Atom.id).toNat + 16 ≤ 2 ^ 48 at hcst_b48; omega
  have hcst_al8 : (pl.atomAddr cst16_off20Atom.id).toNat % 8 = 0 := by change (pl.atomAddr cst16_off20Atom.id).toNat % 16 = 0 at hcst_al16; omega
  have h381_al8 : (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id).toNat % 8 = 0 := h381_al_raw
  apply Reaches.assert_pure (φ := rb.x0 = envPtr ∧ rb.x1 = 0#64 ∧ envPtr.toNat % 8 = 0 ∧ envPtr.toNat + 32 ≤ 2 ^ 64 ∧ locRefPtr.toNat % 8 = 0 ∧ locRefPtr.toNat + 8 ≤ 2 ^ 64 ∧
    locPtr.toNat % 8 = 0 ∧ locPtr.toNat + 24 ≤ 2 ^ 64 ∧ filePtr.toNat + fileBytes.length ≤ 2 ^ 64 ∧ msgRefPtr.toNat % 8 = 0 ∧ msgRefPtr.toNat + 16 ≤ 2 ^ 64 ∧ msgPtr.toNat + msgBytes.length ≤ 2 ^ 64) (by sep_frame)
  rintro ⟨hx0, hx1, henv_al, henv_bnd, hlref_al, hlref_bnd, hloc_al, hloc_bnd, hfile_bnd, hmref_al, hmref_bnd, hmsg_bnd⟩
  have henv16_al := align8_add envPtr 16 henv_al rfl (by omega); sym_stack_alloc 80
  have hsub80 : (rb.sp - 80#64).toNat = rb.sp.toNat - 80 := BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)
  have hs1_al := sp_sub_al8 80 hsp hsp_bound rfl; have hs1_16 := sp_sub_off_al8 80 16 hsp hsp_bound rfl rfl (by decide)
  have hs1_32 := sp_sub_off_al8 80 32 hsp hsp_bound rfl rfl (by decide); have hs1_48 := sp_sub_off_al8 80 48 hsp hsp_bound rfl rfl (by decide)
  have hs1_64 := sp_sub_off_al8 80 64 hsp hsp_bound rfl rfl (by decide); sym_step
  have hsplit64 : ptsToUninit ((rb.sp - 80#64) + 16#64) 64 = (ptsToUninit ((rb.sp - 80#64) + 16#64) 16 ∗ ptsToUninit ((rb.sp - 80#64) + 32#64) 16 ∗ ptsToUninit ((rb.sp - 80#64) + 48#64) 16 ∗ ptsToUninit ((rb.sp - 80#64) + 64#64) 16) := by
    let b := rb.sp - 80#64
    rw [ptsToUninit_add (addr := b + 16#64) (m := 16) (n := 48) (by omega), bv_add_add_c b 16#64 16#64 32#64, ptsToUninit_add (addr := b + 32#64) (m := 16) (n := 32) (by omega), bv_add_add_c b 32#64 16#64 48#64, ptsToUninit_add (addr := b + 48#64) (m := 16) (n := 16) (by omega), bv_add_add_c b 48#64 16#64 64#64]
  refine reaches_eq_sub (by sep_cancel; exact Entails.rfl) hsplit64 ?_; sym_steps 5; sym_stack_alloc 640
  have hsp720 : 720 ≤ rb.sp.toNat := by omega
  have hs1_eq := bv_sub_sub_c rb.sp 80#64 640#64 720#64
  have hs2_al16 : ((rb.sp - 80#64) - 640#64).toNat % 16 = 0 := by rw [hs1_eq]; exact sp_sub_al16 720 hsp hsp720 rfl
  have hs2_8_al : (((rb.sp - 80#64) - 640#64) + 8#64).toNat % 8 = 0 := by rw [hs1_eq]; exact sp_sub_off_al8 720 8 hsp hsp720 rfl rfl (by decide)
  have hs2_8_bnd : (((rb.sp - 80#64) - 640#64) + 8#64).toNat + 16 ≤ 2 ^ 64 := by rw [hs1_eq]; exact sp_sub_off_bnd 720 8 16 hsp720 (by decide)
  have hs2_24_al : (((rb.sp - 80#64) - 640#64) + 24#64).toNat % 8 = 0 := by rw [hs1_eq]; exact sp_sub_off_al8 720 24 hsp hsp720 rfl rfl (by decide)
  have hs2_32_bnd : (((rb.sp - 80#64) - 640#64) + 32#64).toNat + 512 ≤ 2 ^ 64 := by rw [hs1_eq]; exact sp_sub_off_bnd 720 32 512 hsp720 (by decide)
  have hcur_eq := (bv_sub_sub_c rb.sp 80#64 88#64 168#64).trans (bv_sub_add_c rb.sp 720#64 552#64 168#64).symm
  have hcur_al : ((rb.sp - 80#64) - 88#64).toNat % 8 = 0 := by rw [hcur_eq]; exact sp_sub_off_al8 720 552 hsp hsp720 rfl rfl (by decide)
  have hcur_bnd : ((rb.sp - 80#64) - 88#64).toNat + 24 ≤ 2 ^ 64 := by rw [hcur_eq]; exact sp_sub_off_bnd 720 552 24 hsp720 (by decide)
  have hcur8_al : ((rb.sp - 80#64) - 80#64).toNat % 8 = 0 := by rw [(bv_sub_sub_c rb.sp 80#64 80#64 160#64).trans (bv_sub_add_c rb.sp 720#64 560#64 160#64).symm]; exact sp_sub_off_al8 720 560 hsp hsp720 rfl rfl (by decide)
  have hcur16_al : ((rb.sp - 80#64) - 72#64).toNat % 8 = 0 := by rw [(bv_sub_sub_c rb.sp 80#64 72#64 152#64).trans (bv_sub_add_c rb.sp 720#64 568#64 152#64).symm]; exact sp_sub_off_al8 720 568 hsp hsp720 rfl rfl (by decide)
  have hargs_eq := (bv_sub_sub_c rb.sp 80#64 64#64 144#64).trans (bv_sub_add_c rb.sp 720#64 576#64 144#64).symm
  have hargs_al : ((rb.sp - 80#64) - 64#64).toNat % 8 = 0 := by rw [hargs_eq]; exact sp_sub_off_al8 720 576 hsp hsp720 rfl rfl (by decide)
  have hargs_bnd : ((rb.sp - 80#64) - 64#64).toNat + 64 ≤ 2 ^ 64 := by rw [hargs_eq]; exact sp_sub_off_bnd 720 576 64 hsp720 (by decide)
  have ha16 := bv_sub_add_c (rb.sp - 80#64) 64#64 16#64 48#64; have ha32 := bv_sub_add_c (rb.sp - 80#64) 64#64 32#64 32#64; have ha48 := bv_sub_add_c (rb.sp - 80#64) 64#64 48#64 16#64
  have ha16_al : ((rb.sp - 80#64) - 48#64).toNat % 8 = 0 := by rw [← ha16]; exact align8_add _ 16 hargs_al rfl (by omega)
  have ha32_al : ((rb.sp - 80#64) - 32#64).toNat % 8 = 0 := by rw [← ha32]; exact align8_add _ 32 hargs_al rfl (by omega)
  have ha48_al : ((rb.sp - 80#64) - 16#64).toNat % 8 = 0 := by rw [← ha48]; exact align8_add _ 48 hargs_al rfl (by omega)
  sym_step; refine reaches_eq_sub (by sep_cancel; exact Entails.rfl) (split_wcn_frame640 (rb.sp - 80#64)) ?_
  rw [hx0, hx1]; sym_branch hcbz1 <;> try (exfalso; simp at hcbz1; done)
  dsimp only [ptsToU64]; sym_steps 2; sym_branch hcbz_bp <;> try (exfalso; simp at hcbz_bp; done)
  sym_steps 12; rw [hplPh.sym_gettid_zero]; sym_branch hcbz_gt <;> try (exfalso; simp at hcbz_gt; done)
  sym_step
  have hgt := syscall_gettid_sym_ok (onExit := onExit) (Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel)) (Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel)) hplEx.sym_syscall hplEx.sym_ret (hplPh.no_veneers _ _)
  sym_call hgt; have hup1 : WcnUpperPreserved rb rb_ret := WcnUpperPreserved.of_cs hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  apply Reaches.assert_pure (φ := rb_ret.x0 = 1#64) (by sep_frame); intro hx0_gt; rw [hx0_gt]
  refine reaches_with_ro_bytes hcst_ro ?_; refine reaches_eq_sub (by sep_cancel; exact Entails.rfl) (split_buf512 ((rb.sp - 80#64) - 640#64)) ?_
  sym_steps 41
  rw [show (1#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) ||| 0#64 &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) = 1#64 from rfl,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 9#64) = BitVec.ofNat 64 lanon_1699e6c0cf99637dfdb5a66151c647f0_91Atom.bytes.length from rfl]
  refine reaches_bupd_sub (by sep_cancel; exact Entails.rfl) (reclaim_buf512 ((rb.sp - 80#64) - 640#64) _ _ (by simp) (by simp)) ?_
  rw [cst16_off20_qword]; refine reaches_eq_sub (by sep_cancel; exact Entails.rfl) (split_pair_u64 ((rb.sp - 80#64) - 80#64) 512#64 0#64) ?_; refine reaches_with_ro_bytes h91_ro ?_
  have hcwf := cursor_write_fmt_4args_atom_ok (onExit := onExit) ((rb.sp - 80#64) - 88#64) (((rb.sp - 80#64) - 640#64) + 32#64) ((rb.sp - 80#64) - 64#64) (((rb.sp - 80#64) - 640#64) + 8#64)
    (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_91Atom.id) (((rb.sp - 80#64) - 640#64) + 24#64) 1#64 locRefPtr locPtr filePtr msgRefPtr msgPtr lanon_1699e6c0cf99637dfdb5a66151c647f0_91Atom.bytes fileBytes msgBytes line col mdq
    hargs_al hargs_bnd hs2_8_al hs2_8_bnd h91_bnd hs2_24_al hlref_al hlref_bnd hloc_al hloc_bnd hfile_bnd hmref_al hmref_bnd hmsg_bnd h381_ne0 hplPh hplEx hctxPh hctxEx
  have hc8 := bv_sub_add_c (rb.sp - 80#64) 88#64 8#64 80#64; have hc72 := bv_sub_add_c (rb.sp - 80#64) 80#64 8#64 72#64
  have hc16 : ((rb.sp - 80#64) - 88#64) + 16#64 = ((rb.sp - 80#64) - 80#64) + 8#64 := (bv_sub_add_c (rb.sp - 80#64) 88#64 16#64 72#64).trans hc72.symm
  dsimp only [cursorWriteFmt4ArgsSpec, panicMsg4ArgsRes, ptsToU64] at hcwf; rw [hc8, hc16, ha16, ha32, ha48] at hcwf
  let ctx_cwf := ctx ∗ ptsTo (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_91Atom.id) .discarded lanon_1699e6c0cf99637dfdb5a66151c647f0_91Atom.bytes ∗ ptsTo (pl.atomAddr cst16_off20Atom.id) .discarded cst16_off20Atom.bytes
  have hcode_cwf : ctx_cwf ⊢ CodeAtomLoaded rNCINvNtNtCsiKaSbYLw9fL_3std6thread7current17with_current_nameNCNCNvNtB8_9panicking12default_hook00uE0B8Atom pl := Entails.trans (sepConj_elim_left ctx _) hcode
  sym_call (AbiCallOk.mono_ctx (ctx' := ctx_cwf) (sepConj_elim_left ctx _) hcwf); refine reaches_drop_ctx_ro (reaches_drop_ctx_ro ?_)
  have hup2 : WcnUpperPreserved rb rb_ret := WcnUpperPreserved.of_cs hcs ⟨rfl, rfl, hup1.d8_eq, hup1.d9_eq, hup1.d10_eq, hup1.d11_eq, hup1.d12_eq, hup1.d13_eq, hup1.d14_eq, hup1.d15_eq⟩
  have hepilogue : ∀ (r_ep : MachineRegs), r_ep.sp = (rb.sp - 80#64) - 640#64 → r_ep.x29 = rb.sp - 80#64 → WcnUpperPreserved rb r_ep →
      Reaches onExit (pl.atomAddr rNCINvNtNtCsiKaSbYLw9fL_3std6thread7current17with_current_nameNCNCNvNtB8_9panicking12default_hook00uE0B8Atom.id + 576#64)
        (ctx ∗ regsOwn r_ep ∗ (StackBelow ((rb.sp - 80#64) - 640#64) 592 ∗ ptsToUninit ((rb.sp - 80#64) - 640#64) 640 ∗
          ptsTo (rb.sp - 80#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗ ptsTo ((rb.sp - 80#64) + 16#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x25) ∗
          ptsTo ((rb.sp - 80#64) + 32#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗ ptsTo ((rb.sp - 80#64) + 48#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
          ptsTo ((rb.sp - 80#64) + 64#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗ ptsTo envPtr envDq (leBytes64 locRefPtr ++ leBytes64 msgRefPtr) ∗
          ptsTo (envPtr + 16#64) envDq (leBytes64 stderrDataPtr ++ leBytes64 (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_353Atom.id)) ∗
          ptsTo (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 16#64) bpDq (leBytes64 0#64) ∗
          ptsTo locRefPtr .full (leBytes64 locPtr) ∗ locDataRes locPtr filePtr fileBytes line col ∗
          ptsTo msgRefPtr .full (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBytes.length)) ∗ ptsTo msgPtr mdq msgBytes ∗
          stderrStream (errInit ++ panicMsg4ArgsBytes lanon_1699e6c0cf99637dfdb5a66151c647f0_91Atom.bytes fileBytes msgBytes 1#64 line col)))
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 1312 ∗
          (withCurrentNameSpec pl envPtr stderrDataPtr locRefPtr locPtr filePtr msgRefPtr msgPtr envDq bpDq mdq fileBytes msgBytes errInit line col).post rb rb') := by
    intro r_ep hr_sp _ hup_ep; sym_step; rw [hr_sp, bv_sub_add_c (rb.sp - 80#64) 640#64 640#64 0#64, BitVec.sub_zero]; sym_stack_free; sym_steps 5
    have hrec80 : (ptsTo (rb.sp - 80#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗ ptsTo ((rb.sp - 80#64) + 16#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x25) ∗
        ptsTo ((rb.sp - 80#64) + 32#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗ ptsTo ((rb.sp - 80#64) + 48#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo ((rb.sp - 80#64) + 64#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)) ⊢ |==> ptsToUninit (rb.sp - 80#64) 80 := by
      rw [split_saved80 (rb.sp - 80#64)]
      exact bupd_pair (ptsTo_uninit_of_full _ _) (bupd_pair (ptsTo_uninit_of_full _ _) (bupd_pair (ptsTo_uninit_of_full _ _) (bupd_pair (ptsTo_uninit_of_full _ _) (ptsTo_uninit_of_full _ _))))
    refine reaches_bupd_sub (by sep_cancel; exact Entails.rfl) hrec80 ?_; sym_stack_free; dsimp only [withCurrentNameSpec, ptsToU64]; sym_ret
    try exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hup_ep.x26_eq, hup_ep.x27_eq, rfl, rfl, rfl, hup_ep.d8_eq, hup_ep.d9_eq, hup_ep.d10_eq, hup_ep.d11_eq, hup_ep.d12_eq, hup_ep.d13_eq, hup_ep.d14_eq, hup_ep.d15_eq⟩
  refine reaches_pull_exists_raw Bool (by sep_cancel; exact Entails.rfl) fun failed => ?_
  cases failed
  · dsimp only [cursorWriteFmt4ArgsOut]; rw [cond_false]; refine reaches_pull_pure_after_regs fun ⟨hx0_ok, hpos⟩ => ?_
    let written := panicMsg4ArgsBytes lanon_1699e6c0cf99637dfdb5a66151c647f0_91Atom.bytes fileBytes msgBytes 1#64 line col
    have hpos : written.length ≤ 512 := hpos
    sym_branch hcbz_ok <;> try (exfalso; simp [hx0_ok] at hcbz_ok; done)
    rw [bv_sub_add_c (rb.sp - 80#64) 88#64 16#64 72#64]; dsimp only [ptsToU64]
    have h353_56 := Entails.trans h353_ro (rodata_slot_both (atom := lanon_1699e6c0cf99637dfdb5a66151c647f0_353Atom) (pl := pl) (off := 56) (tgt := .atom LibsignalBinary.Generated.PanicHook.rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_allBaAtom.id 0))
    dsimp only [LinkPlacement.targetBase, ptsToU64] at h353_56; rw [hplEx.alias_stderr_write_all, BitVec.add_zero] at h353_56
    refine reaches_with_ro_slot h353_56 fun _ => ?_; sym_steps 2; sym_branch hbhs
    · exfalso; have hge : 513 ≤ (BitVec.ofNat 64 written.length).toNat := by simpa [BitVec.le_def] using hbhs
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : written.length < 2 ^ 64)] at hge; omega
    · sym_steps 3
      have hwa := unix_stderr_write_all_atom_ok (onExit := onExit) (((rb.sp - 80#64) - 640#64) + 32#64) .full written errInit
        (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel)) (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk6; sep_cancel))
        (hplPh.no_veneers _ _) (fun s err => write_stderr_sym_ok .full s err
          (Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel)) (Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel))
          (Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel)) (Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel))
          hplEx.sym_write hplEx.sym_cp hplEx.sym_cp_c hplEx.ndef_cp_c hplEx.sym_ret (hplPh.no_veneers _ _) (hplPh.no_veneers _ _) (hplPh.no_veneers _ _))
      refine step_atom_call_blr (R := ?R_blr) (off := 520) (rn := .gpr 8#5) (cap := 592)
        (spec := unixStderrWriteAllSpec (((rb.sp - 80#64) - 640#64) + 32#64) .full written errInit) (hfx30 := unixStderrWriteAllSpec_frameX30 _ _ _ _)
        (hpre_perm := ?hpre_blr) (hcode := hcode) (htarget := rfl) (hsp := hs2_al16) (hcap := by change 144 ≤ 592; decide) (hok := hwa) (hcont := ?hk_blr)
      case hpre_blr => dsimp only [unixStderrWriteAllSpec]; exact intro_pure_in_tail_pre ⟨rfl, rfl, by omega, Nat.lt_of_le_of_lt hpos (by decide)⟩ (by sep_cancel; exact Entails.rfl)
      case hk_blr =>
        intro rb_wa hcs_wa; dsimp only [unixStderrWriteAllSpec]
        have hup3 : WcnUpperPreserved rb rb_wa := WcnUpperPreserved.of_cs hcs_wa ⟨rfl, rfl, hup2.d8_eq, hup2.d9_eq, hup2.d10_eq, hup2.d11_eq, hup2.d12_eq, hup2.d13_eq, hup2.d14_eq, hup2.d15_eq⟩
        apply Reaches.assert_pure (φ := rb_wa.x0 = 0#64) (by sep_frame); intro hx0_wa
        sym_branch hcbz_wa <;> try (exfalso; simp [hx0_wa] at hcbz_wa; done)
        try rw [sepConj_assoc (ctx ∗ regsOwn _)]
        have hrec_cur : (ptsTo ((rb.sp - 80#64) - 88#64) .full (leBytes64 (((rb.sp - 80#64) - 640#64) + 32#64)) ∗
            ptsTo (((rb.sp - 80#64) - 88#64) + 8#64) .full (leBytes64 512#64) ∗ ptsTo ((rb.sp - 80#64) - 72#64) .full (leBytes64 (BitVec.ofNat 64 written.length)) ∗
            ptsTo (((rb.sp - 80#64) - 640#64) + 32#64) .full written ∗ ptsToUninit ((((rb.sp - 80#64) - 640#64) + 32#64) + BitVec.ofNat 64 written.length) (512 - written.length)) ⊢
            |==> (ptsToUninit ((rb.sp - 80#64) - 88#64) 24 ∗ ptsToUninit (((rb.sp - 80#64) - 640#64) + 32#64) 512) := by
          have hc24 : ptsToUninit ((rb.sp - 80#64) - 88#64) 24 = (ptsToUninit ((rb.sp - 80#64) - 88#64) 8 ∗ ptsToUninit (((rb.sp - 80#64) - 88#64) + 8#64) 8 ∗ ptsToUninit ((rb.sp - 80#64) - 72#64) 8) := by
            rw [ptsToUninit_add (addr := (rb.sp - 80#64) - 88#64) (m := 8) (n := 16) (by omega), ptsToUninit_add (addr := ((rb.sp - 80#64) - 88#64) + 8#64) (m := 8) (n := 8) (by omega), show (((rb.sp - 80#64) - 88#64) + 8#64) + 8#64 = (rb.sp - 80#64) - 72#64 by rw [hc8, hc72]]
          have hb512 := ptsToUninit_add (addr := ((rb.sp - 80#64) - 640#64) + 32#64) (m := written.length) (n := 512 - written.length) (by omega)
          rw [show written.length + (512 - written.length) = 512 by omega] at hb512; rw [hc24, hb512, sepConj_assoc (ptsToUninit ((rb.sp - 80#64) - 88#64) 8), sepConj_assoc (ptsToUninit (((rb.sp - 80#64) - 88#64) + 8#64) 8)]
          exact bupd_pair ptsTo_uninit_len (bupd_pair ptsTo_uninit_len (bupd_pair ptsTo_uninit_len (bupd_of_r _ (ptsTo_uninit_len rfl))))
        refine reaches_bupd_sub (by sep_cancel; exact Entails.rfl) hrec_cur ?_
        refine reaches_bupd_sub (by dsimp only [ptsToU64]; sep_cancel; exact Entails.rfl) (reclaim_wcn_frame640 (rb.sp - 80#64) _ (by simp) 1#64 _ _ _ _ (by simp) (by simp) (by simp) (by simp)) ?_
        refine Reaches.mono_pre ?_ (hepilogue rb_wa hcs_wa.sp_eq hcs_wa.x29_eq hup3); sep_cancel
  · dsimp only [cursorWriteFmt4ArgsOut]; rw [cond_true]; refine reaches_pull_pure_after_regs fun hx0_err => ?_
    have hrb_err : rb_ret = { rb_ret with x0 := pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id } := by cases rb_ret; subst hx0_err; rfl
    rw [hrb_err]; sym_branch hcbz_err
    · exfalso; exact h381_ne0 (eq_of_beq hcbz_err)
    · sym_steps 3; rw [and3_eq_zero_of_mod8 h381_al8]; sym_branch hblo <;> try (exfalso; simp at hblo; done)
      sym_branch hcbz8 <;> try (exfalso; simp at hcbz8; done)
      have h353_72 := Entails.trans h353_ro (rodata_slot_both (atom := lanon_1699e6c0cf99637dfdb5a66151c647f0_353Atom) (pl := pl) (off := 72) (tgt := .atom LibsignalBinary.Generated.PanicHook.rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_fmtBaAtom.id 0))
      dsimp only [LinkPlacement.targetBase, ptsToU64] at h353_72; rw [hplEx.alias_stderr_write_fmt, BitVec.add_zero] at h353_72
      refine reaches_with_ro_slot h353_72 fun _ => ?_; sym_steps 11; refine reaches_with_ro_bytes h91_ro ?_
      have hswf := stderr_write_fmt_4args_atom_ok (onExit := onExit) ((rb.sp - 80#64) - 64#64) (((rb.sp - 80#64) - 640#64) + 8#64)
        (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_91Atom.id) (((rb.sp - 80#64) - 640#64) + 24#64) 1#64 locRefPtr locPtr filePtr msgRefPtr msgPtr lanon_1699e6c0cf99637dfdb5a66151c647f0_91Atom.bytes fileBytes msgBytes errInit line col mdq
        hargs_al hargs_bnd hs2_8_al hs2_8_bnd h91_bnd hs2_24_al hlref_al hlref_bnd hloc_al hloc_bnd hfile_bnd hmref_al hmref_bnd hmsg_bnd hplPh hplEx hctxPh hctxEx
      dsimp only [stderrWriteFmt4ArgsSpec, panicMsg4ArgsRes, ptsToU64] at hswf; rw [ha16, ha32, ha48] at hswf
      refine step_atom_call_blr (R := ?R_blr2) (off := 484) (rn := .gpr 9#5) (cap := 592)
        (hfx30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩) (hpre_perm := ?hpre_blr2) (hcode := hcode)
        (htarget := rfl) (hsp := hs2_al16) (hcap := Nat.le_refl 592) (hok := hswf) (hcont := ?hk_blr2)
      case hpre_blr2 => dsimp only; exact intro_pure_in_tail_pre ⟨rfl, rfl⟩ (by sep_cancel; exact Entails.rfl)
      case hk_blr2 =>
        intro rb_wf hcs_wf; dsimp only
        have hup3 : WcnUpperPreserved rb rb_wf := WcnUpperPreserved.of_cs hcs_wf ⟨rfl, rfl, hup2.d8_eq, hup2.d9_eq, hup2.d10_eq, hup2.d11_eq, hup2.d12_eq, hup2.d13_eq, hup2.d14_eq, hup2.d15_eq⟩
        apply Reaches.assert_pure (φ := rb_wf.x0 = 0#64) (by sep_frame); intro hx0_wf
        sym_branch hcbnz_wf <;> try (exfalso; simp [hx0_wf] at hcbnz_wf; done)
        sym_step; try rw [sepConj_assoc (ctx ∗ regsOwn _)]
        refine reaches_bupd_sub (by dsimp only [ptsToU64]; sep_cancel; exact Entails.rfl) (reclaim_wcn_frame640 (rb.sp - 80#64) _ (by simp) 1#64 _ _ _ _ (by simp) (by simp) (by simp) (by simp)) ?_
        refine Reaches.mono_pre ?_ (hepilogue rb_wf hcs_wf.sp_eq hcs_wf.x29_eq hup3); sep_cancel

/-! ## 4. `panicking::default_hook::{closure#0}` (`stackNeed := 1408`) -/

@[expose] def hookLockGlobals (pl : LinkPlacement) (tp : BitVec 64) (dqLse dqGpc dqLpc dqCur bpDq : Dfrac) (lseFlag poisonByte fpByte : BitVec 8) : SepProp :=
  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
  ptsToU64 (pl.symAddr "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNT") dqGpc 1#64 ∗
  ptsToU64 (tp + 0x40#64) dqLpc 1#64 ∗ ptsToU64 (tp + 0x50#64) dqCur 0#64 ∗
  ptsToU32 (pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id) .full 0#32 ∗
  ptsToU8 (pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id + 4#64) .full poisonByte ∗
  ptsToU8 (pl.atomAddr rNvNCNvNtCsiKaSbYLw9fL_3std9panicking12default_hook011FIRST_PANICAtom.id) .full fpByte ∗
  ptsToU64 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 16#64) bpDq 0#64

private theorem split_cl0_96 (s : BitVec 64) :
    ptsToUninit s 96 = (ptsToUninit s 16 ∗ ptsToUninit (s + 16#64) 16 ∗ ptsToUninit (s + 32#64) 16 ∗ ptsToUninit (s + 48#64) 8 ∗ ptsToUninit (s + 56#64) 8 ∗ ptsToUninit (s + 64#64) 16 ∗ ptsToUninit (s + 80#64) 16) := by
  rw [ptsToUninit_add (addr := s) (m := 16) (n := 80) (by omega), ptsToUninit_add (addr := s + 16#64) (m := 16) (n := 64) (by omega), bv_add_add_c s 16#64 16#64 32#64, ptsToUninit_add (addr := s + 32#64) (m := 16) (n := 48) (by omega), bv_add_add_c s 32#64 16#64 48#64, ptsToUninit_add (addr := s + 48#64) (m := 8) (n := 40) (by omega), bv_add_add_c s 48#64 8#64 56#64, ptsToUninit_add (addr := s + 56#64) (m := 8) (n := 32) (by omega), bv_add_add_c s 56#64 8#64 64#64, ptsToUninit_add (addr := s + 64#64) (m := 16) (n := 16) (by omega), bv_add_add_c s 64#64 16#64 80#64]

private theorem reclaim_cl0_96 (s : BitVec 64) (b0 b16 b32 b48 b64 b80 : List (BitVec 8))
    (h0 : b0.length = 16) (h16 : b16.length = 16) (h32 : b32.length = 16) (h48 : b48.length = 8) (h64 : b64.length = 16) (h80 : b80.length = 16) :
    (ptsTo s .full b0 ∗ ptsTo (s + 16#64) .full b16 ∗ ptsTo (s + 32#64) .full b32 ∗ ptsTo (s + 48#64) .full b48 ∗ ptsToUninit (s + 56#64) 8 ∗ ptsTo (s + 64#64) .full b64 ∗ ptsTo (s + 80#64) .full b80) ⊢ |==> ptsToUninit s 96 := by
  rw [split_cl0_96 s]; exact bupd_pair (ptsTo_uninit_len h0) (bupd_pair (ptsTo_uninit_len h16) (bupd_pair (ptsTo_uninit_len h32) (bupd_pair (ptsTo_uninit_len h48) (bupd_of_l _ (bupd_pair (ptsTo_uninit_len h64) (ptsTo_uninit_len h80))))))

@[expose] def defaultHookClosure0Spec (pl : LinkPlacement) (tp closure0EnvPtr stderrDataPtr stylePtr locRefPtr locPtr filePtr msgRefPtr msgPtr : BitVec 64)
    (dqLse dqGpc dqLpc dqCur envDq stDq bpDq mdq : Dfrac) (lseFlag poisonByte : BitVec 8) (fileBytes msgBytes errInit : List (BitVec 8)) (line col : BitVec 32) : AbiSpec where
  stackNeed := 1408
  pre := fun rb => ⌜rb.x0 = closure0EnvPtr ∧ rb.x1 = stderrDataPtr ∧ rb.x2 = pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_353Atom.id ∧
      closure0EnvPtr.toNat % 8 = 0 ∧ closure0EnvPtr.toNat + 24 ≤ 2 ^ 64 ∧ stylePtr.toNat + 1 ≤ 2 ^ 64 ∧ (tp + 0x50#64).toNat % 8 = 0 ∧ (tp + 0x50#64).toNat + 8 ≤ 2 ^ 64 ∧
      locRefPtr.toNat % 8 = 0 ∧ locRefPtr.toNat + 8 ≤ 2 ^ 64 ∧ locPtr.toNat % 8 = 0 ∧ locPtr.toNat + 24 ≤ 2 ^ 64 ∧ filePtr.toNat + fileBytes.length ≤ 2 ^ 64 ∧
      msgRefPtr.toNat % 8 = 0 ∧ msgRefPtr.toNat + 16 ≤ 2 ^ 64 ∧ msgPtr.toNat + msgBytes.length ≤ 2 ^ 64⌝ ∗
    hookLockGlobals pl tp dqLse dqGpc dqLpc dqCur bpDq lseFlag poisonByte 1#8 ∗ ptsTo closure0EnvPtr envDq (leBytes64 locRefPtr ++ leBytes64 msgRefPtr) ∗
    ptsToU64 (closure0EnvPtr + 16#64) envDq stylePtr ∗ ptsToU8 stylePtr stDq 2#8 ∗ ptsToU64 locRefPtr .full locPtr ∗ locDataRes locPtr filePtr fileBytes line col ∗
    ptsTo msgRefPtr .full (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBytes.length)) ∗ ptsTo msgPtr mdq msgBytes ∗ stderrStream errInit
  post := fun _ _ => hookLockGlobals pl tp dqLse dqGpc dqLpc dqCur bpDq lseFlag poisonByte 0#8 ∗ ptsTo closure0EnvPtr envDq (leBytes64 locRefPtr ++ leBytes64 msgRefPtr) ∗
    ptsToU64 (closure0EnvPtr + 16#64) envDq stylePtr ∗ ptsToU8 stylePtr stDq 2#8 ∗ ptsToU64 locRefPtr .full locPtr ∗ locDataRes locPtr filePtr fileBytes line col ∗
    ptsTo msgRefPtr .full (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBytes.length)) ∗ ptsTo msgPtr mdq msgBytes ∗ stderrStream (errInit ++ panicBannerBytes fileBytes line col msgBytes)
@[simp] theorem defaultHookClosure0Spec_frameX16 (pl : LinkPlacement) (tp ce sd sp lr lp fp mr mp : BitVec 64) (d1 d2 d3 d4 d5 d6 d7 d8 : Dfrac) (lf pb : BitVec 8) (fb mb ei : List (BitVec 8)) (ln cl : BitVec 32) : (defaultHookClosure0Spec pl tp ce sd sp lr lp fp mr mp d1 d2 d3 d4 d5 d6 d7 d8 lf pb fb mb ei ln cl).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem defaultHookClosure0Spec_frameX30 (pl : LinkPlacement) (tp ce sd sp lr lp fp mr mp : BitVec 64) (d1 d2 d3 d4 d5 d6 d7 d8 : Dfrac) (lf pb : BitVec 8) (fb mb ei : List (BitVec 8)) (ln cl : BitVec 32) : (defaultHookClosure0Spec pl tp ce sd sp lr lp fp mr mp d1 d2 d3 d4 d5 d6 d7 d8 lf pb fb mb ei ln cl).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 800000 in
theorem default_hook_closure0_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (tp closure0EnvPtr stderrDataPtr stylePtr locRefPtr locPtr filePtr msgRefPtr msgPtr : BitVec 64)
    (dqLse dqGpc dqLpc dqCur envDq stDq bpDq mdq : Dfrac) (lseFlag poisonByte : BitVec 8) (fileBytes msgBytes errInit : List (BitVec 8)) (line col : BitVec 32)
    (h381_ne0 : pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id ≠ 0#64) (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) (htp : ctx ⊢ tpidrOwn .discarded tp)
    (his_zero : AbiCallOk onExit (pl.symAddr isZeroSlowPathSym) ctx (isZeroSlowPathSpec tp dqLpc 1#64)) :
    AbiCallOk onExit (pl.atomAddr rNCNvNtCsiKaSbYLw9fL_3std9panicking12default_hook0B5Atom.id) ctx
      (defaultHookClosure0Spec pl tp closure0EnvPtr stderrDataPtr stylePtr locRefPtr locPtr filePtr msgRefPtr msgPtr dqLse dqGpc dqLpc dqCur envDq stDq bpDq mdq lseFlag poisonByte fileBytes msgBytes errInit line col) := by
  let cl0Atom := rNCNvNtCsiKaSbYLw9fL_3std9panicking12default_hook0B5Atom
  have hcode : ctx ⊢ CodeAtomLoaded cl0Atom pl := Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk0; sep_cancel)
  have h353_ro : ctx ⊢ RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_353Atom pl := Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk3; sep_cancel)
  have h123_ro : ctx ⊢ RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_123Atom pl := Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk2; sep_cancel)
  have hswp_code : ctx ⊢ CodeAtomLoaded aarch64_swp1_relaxAtom pl := Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk2; sep_cancel)
  have hven_bt := hplPh.no_veneers cl0Atom.id 36; have hven_wcn := hplPh.no_veneers cl0Atom.id 124
  have hven_swp := hplPh.no_veneers cl0Atom.id 168; have hven_drp := hplPh.no_veneers cl0Atom.id 272
  have hven_ul := hplPh.no_veneers cl0Atom.id 276; have hfp_bnd := hplPh.first_panic_bound
  dsimp only [cl0Atom] at hcode hven_bt hven_wcn hven_swp hven_drp hven_ul
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [defaultHookClosure0Spec, hookLockGlobals]
  refine ro_bounds_from_ctx lanon_1699e6c0cf99637dfdb5a66151c647f0_123Atom pl h123_ro fun _ h123_b48 => ?_
  have h123_bnd : (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_123Atom.id).toNat + lanon_1699e6c0cf99637dfdb5a66151c647f0_123Atom.bytes.length ≤ 2 ^ 64 := by
    change (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_123Atom.id).toNat + 78 ≤ 2 ^ 48 at h123_b48; change (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_123Atom.id).toNat + 78 ≤ 2 ^ 64; omega
  apply Reaches.assert_pure (φ := rb.x0 = closure0EnvPtr ∧ rb.x1 = stderrDataPtr ∧ rb.x2 = pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_353Atom.id ∧
    closure0EnvPtr.toNat % 8 = 0 ∧ closure0EnvPtr.toNat + 24 ≤ 2 ^ 64 ∧ stylePtr.toNat + 1 ≤ 2 ^ 64 ∧ (tp + 0x50#64).toNat % 8 = 0 ∧ (tp + 0x50#64).toNat + 8 ≤ 2 ^ 64 ∧
    locRefPtr.toNat % 8 = 0 ∧ locRefPtr.toNat + 8 ≤ 2 ^ 64 ∧ locPtr.toNat % 8 = 0 ∧ locPtr.toNat + 24 ≤ 2 ^ 64 ∧ filePtr.toNat + fileBytes.length ≤ 2 ^ 64 ∧
    msgRefPtr.toNat % 8 = 0 ∧ msgRefPtr.toNat + 16 ≤ 2 ^ 64 ∧ msgPtr.toNat + msgBytes.length ≤ 2 ^ 64) (by sep_frame)
  rintro ⟨hx0, hx1, hx2, hce_al, hce_bnd, hst_bnd, htp50_al, htp50_bnd, hlref_al, hlref_bnd, hloc_al, hloc_bnd, hfile_bnd, hmref_al, hmref_bnd, hmsg_bnd⟩
  have hce16_al := align8_add closure0EnvPtr 16 hce_al rfl (by omega); sym_stack_alloc 96
  have hs_al16 := sp_sub_al16 96 hsp hsp_bound rfl; have hs_al8 := sp_sub_al8 96 hsp hsp_bound rfl
  have hs_bnd32 : (rb.sp - 96#64).toNat + 32 ≤ 2 ^ 64 := by simpa [BitVec.add_zero] using sp_sub_off_bnd 96 0 32 hsp_bound (by decide)
  have hs16_al := sp_sub_off_al8 96 16 hsp hsp_bound rfl rfl (by decide); have hs32_al := sp_sub_off_al8 96 32 hsp hsp_bound rfl rfl (by decide)
  have hs48_al := sp_sub_off_al8 96 48 hsp hsp_bound rfl rfl (by decide); have hs64_al := sp_sub_off_al8 96 64 hsp hsp_bound rfl rfl (by decide)
  have hs80_al := sp_sub_off_al8 96 80 hsp hsp_bound rfl rfl (by decide); (conv => arg 3; rw [split_cl0_96 (rb.sp - 96#64)])
  sym_steps 9; rw [hx0, hx1, hx2]; refine reaches_with_pers htp ?_
  let ctx_tp := ctx ∗ tpidrOwn .discarded tp
  have hcode_tp : ctx_tp ⊢ CodeAtomLoaded rNCNvNtCsiKaSbYLw9fL_3std9panicking12default_hook0B5Atom pl := Entails.trans (sepConj_elim_left ctx _) hcode
  have hbt := AbiCallOk.mono_ctx (ctx' := ctx_tp) (sepConj_elim_left ctx _) (backtrace_lock_sym_ok (onExit := onExit) tp dqLse dqGpc dqLpc lseFlag poisonByte hplPh hplEx hctxPh his_zero)
  sym_call hbt; refine reaches_drop_ctx_ro ?_; have hup1 := UpperPreserved.after_call (UpperPreserved.refl rb) hcs
  refine reaches_pure_4th fun ⟨hbt_x0, hbt_w1⟩ => ?_; sym_steps 9; rw [hbt_x0, hbt_w1]
  dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero]
  rw [leBytes128_concat, show pl.symAddr tlsCurrentThreadSym = 0x50#64 from hplEx.sym_tls_current]
  dsimp only [ptsToU64]; refine reaches_with_pers htp ?_; sym_steps 3; refine reaches_drop_4th ?_
  sym_branch hbls <;> try (exfalso; simp at hbls; done)
  sym_steps 2
  have hwcn := with_current_name_atom_ok (onExit := onExit) (rb.sp - 96#64) stderrDataPtr locRefPtr locPtr filePtr msgRefPtr msgPtr .full bpDq mdq fileBytes msgBytes errInit line col h381_ne0 hplPh hplEx hctxPh hctxEx
  dsimp only [withCurrentNameSpec, ptsToU64] at hwcn; sym_call hwcn; have hup2 := UpperPreserved.after_call hup1 hcs
  dsimp only [ptsToU64, ptsToU8]; sym_steps 2
  sym_branch hcbz_st <;> try (exfalso; simp at hcbz_st; done)
  sym_step; sym_branch hbeq1 <;> try (exfalso; simp at hbeq1; done)
  sym_step; sym_branch hbne2 <;> try (exfalso; simp at hbne2; done)
  sym_steps 3
  have hswp := AbiCallOk.mono_ctx hswp_code (aarch64_swp1_relax_sym_ok (onExit := onExit) dqLse lseFlag 1#8 hplPh.sym_ph_5)
  dsimp only [aarch64Swp1Spec, ptsToU8] at hswp; sym_call hswp; have hup3 := UpperPreserved.after_call hup2 hcs
  refine reaches_pure_4th fun ⟨hx0_swp, _⟩ => ?_
  sym_branch hcbz_fp <;> try (exfalso; simp [hx0_swp] at hcbz_fp; done)
  have h353_72 := Entails.trans h353_ro (rodata_slot_both (atom := lanon_1699e6c0cf99637dfdb5a66151c647f0_353Atom) (pl := pl) (off := 72) (tgt := .atom LibsignalBinary.Generated.PanicHook.rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_fmtBaAtom.id 0))
  simp only [LinkPlacement.targetBase, ptsToU64, hplEx.alias_stderr_write_fmt, BitVec.add_zero] at h353_72
  refine reaches_with_ro_slot h353_72 fun _ => ?_; sym_steps 5; refine reaches_drop_3rd ?_; refine reaches_with_ro_bytes h123_ro ?_
  have hwf_note := stderr_write_fmt_inline_atom_ok (onExit := onExit) (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_123Atom.id) .discarded lanon_1699e6c0cf99637dfdb5a66151c647f0_123Atom.bytes
    (errInit ++ panicMsg4ArgsBytes lanon_1699e6c0cf99637dfdb5a66151c647f0_91Atom.bytes fileBytes msgBytes 1#64 line col) hplPh hplEx hctxPh hctxEx
  refine step_atom_call_blr (R := ?R_blr0) (off := 196) (rn := .gpr 8#5) (cap := 1312)
    (spec := stderrWriteFmtInlineSpec (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_123Atom.id) .discarded lanon_1699e6c0cf99637dfdb5a66151c647f0_123Atom.bytes
      (errInit ++ panicMsg4ArgsBytes lanon_1699e6c0cf99637dfdb5a66151c647f0_91Atom.bytes fileBytes msgBytes 1#64 line col))
    (hfx30 := stderrWriteFmtInlineSpec_frameX30 _ _ _ _) (hpre_perm := ?hpre_blr0) (hcode := hcode)
    (htarget := rfl) (hsp := hs_al16) (hcap := by change 368 ≤ 1312; decide) (hok := hwf_note) (hcont := ?hk_blr0)
  case hpre_blr0 => dsimp only [stderrWriteFmtInlineSpec]; exact intro_pure_in_tail_pre ⟨rfl, rfl, by change 78 < 2 ^ 63; decide, h123_bnd⟩ (by sep_cancel; exact Entails.rfl)
  case hk_blr0 =>
    intro rb_note hcs_note; dsimp only [stderrWriteFmtInlineSpec]; have hup4 := UpperPreserved.after_call hup3 hcs_note
    (conv => arg 3; rw [sepConj_assoc ⌜_⌝, sepConj_assoc (ptsTo (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_123Atom.id) .discarded _)])
    refine reaches_pure_4th fun hx0_note => reaches_drop_4th (reaches_drop_5th ?_)
    rw [blr_regs_x0 hcs_note hx0_note]; dsimp only; sym_step
    have hdrp : AbiCallOk onExit (pl.atomAddr LibsignalBinary.Generated.PanicHook.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6result6ResultuNtNtNtB4_2io5error5ErrorEECsiKaSbYLw9fL_3stdAtom.id) ctx dropIoResultOkSpec := by
      rw [hplEx.alias_drop_io_result]; exact drop_io_result_ok_atom_ok (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk3; sep_cancel))
    sym_call hdrp; have hup5 := UpperPreserved.after_call hup4 hcs
    have hul := outlined_20_mutex_unlock_ok (onExit := onExit) dqLse lseFlag hplPh hplEx hctxPh
    dsimp only [outlined20UnlockSpec, ptsToU8, ptsToU32] at hul; sym_call hul; have hup6 := UpperPreserved.after_call hup5 hcs; sym_steps 5
    refine reaches_bupd_sub (by sep_cancel; exact Entails.rfl) (reclaim_cl0_96 (rb.sp - 96#64) _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) ?_
    sym_stack_free; dsimp only [hookLockGlobals, ptsToU64, ptsToU32, ptsToU8]
    rw [List.append_assoc, panicMsg4ArgsBytes_append_note_eq]; sym_ret
    try exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hup6.d8_eq, hup6.d9_eq, hup6.d10_eq, hup6.d11_eq, hup6.d12_eq, hup6.d13_eq, hup6.d14_eq, hup6.d15_eq⟩

end LibsignalBinary.Proofs.Cli.LinkPanicHook1
