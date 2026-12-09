/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Runtime.Spec
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet

/-!
# Musl `close` & `open` Proofs (`LibsignalBinary.Proofs.Runtime.FileIo`)

Proves `AtomSep.ObjLink` `AbiCallOk` contracts for `__aio_close`, `close` (`SYS_close` via
`__syscall_cp` + `__syscall_ret`), and `open` (`SYS_openat` `AT_FDCWD` via `__syscall_cp` +
optional `SYS_fcntl(F_SETFD, FD_CLOEXEC)` + `__syscall_ret` across `rdonly`, `-ENOENT`, and
`O_WRONLY | O_CREAT | O_TRUNC`) ([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Runtime.FileIo

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk CodeAtomLoaded
  MachineRegs StackBelow regsOwn ptsTo codeAt
  fdOwn fdCredit fsEntries svc0InstrWord
  OPEN_AUX_MASK OPEN_WRONLY_CREAT_TRUNC_BASE ValidRelFilePath cStringOfBytes updateFsEntries
  sepConj_elim_left sepConj_elim_right codeAtomLoaded_word_noReloc
  atomAddr_add_off_add4 zeroExtend_truncate32_of_lt Reaches)
open AtomSep.ObjLink (LinkPlacement CodeAtom relocSiteAt)
open VerifiedLibraries.MuslRust (syscall_cpAtom syscall_cp_cAtom syscall_retAtom errno_locationAtom
  ErrnoOwn syscallErrThreshold syscallRetOkSpec syscallRetSpec
  syscall_ret_sym_fast_ok syscall_ret_sym_full_ok)
open LibsignalBinary.Generated.Runtime (openAtom closeAtom aio_closeAtom)
open LibsignalBinary.Proofs.Runtime.Defs (aioCloseNoopSpec muslCloseSpec
  muslOpenRdonlySpec muslOpenEnoentSpec muslOpenWronlyCreatTruncSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)

/-! ## 1. Stack-Slice, Syscall-Instruction, & 32-Bit Flag Helpers -/

private theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

private theorem truncate32_zeroExtend64 (w : BitVec 32) :
    (w.zeroExtend 64).truncate 32 = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi]

@[local simp]
private theorem sxtw_nonneg_reduced (v : BitVec 64) :
    v &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      0#64 &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) =
      (v.truncate 32).zeroExtend 64 := by
  have hm : ∀ k : Fin 64,
      (BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)).getLsbD k.val = decide (k.val < 32) := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 := hm ⟨i, hi⟩
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_zero, Bool.false_and,
    Bool.or_false, BitVec.zeroExtend_eq_setWidth,
    BitVec.getLsbD_setWidth, h1, hi, decide_true, Bool.true_and]
  cases decide (i < 32) <;> simp

@[local simp]
private theorem sbfm64_sxtw_raw (src : BitVec 64) :
    src &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      (if src.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) =
      (src.truncate 32).signExtend 64 :=
  AtomSep.sbfm64_sxtw src

@[local simp]
private theorem sbfm64_sxtw_ze32 (w : BitVec 32) :
    w.zeroExtend 64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      (if w.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) =
      w.signExtend 64 := by
  have hbit : (w.zeroExtend 64).getLsbD 31 = w.getLsbD 31 := by
    simp [BitVec.zeroExtend]
  rw [← hbit, sbfm64_sxtw_raw, truncate32_zeroExtend64]

private theorem step_fcntl_setfd_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx sb rest : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {fd : BitVec 64} {desc : FdEntry}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FCNTL)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_pos : 0 < fd.toNat)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hcmd : rb.x1.truncate 32 = F_SETFD_W32)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir)
    (hcont : Reaches onExit (pc + 4#64)
      (ctx ∗ regsOwn { rb with x0 := 0#64 } ∗ sb ∗
       fdOwn fd .full { desc with cloexec := (rb.x2 &&& 1#64) != 0#64 } ∗ rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ sb ∗ fdOwn fd .full desc ∗ rest) post := by
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ fdOwn fd .full desc ∗ (sb ∗ rest))
    (by sep_perm) ?_
  refine Reaches.step_sys_fcntl_setfd_in_ctx hcode halign hnr hfd hfd_pos hfd_lt hcmd hkind ?_
  exact Reaches.mono_pre (by sep_perm) hcont

@[local simp]
private theorem readSlice_zero_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  unfold AtomSep.Pure.readSlice leBytes64
  rfl

@[local simp]
private theorem readSlice_zero_leBytes64_pair_append (a b : BitVec 64) (rest : List (BitVec 8)) :
    AtomSep.Pure.readSlice (leBytes64 a ++ (leBytes64 b ++ rest)) 0 16 = leBytes64 a ++ leBytes64 b := by
  unfold AtomSep.Pure.readSlice leBytes64
  rfl

private theorem with_ctx_svc_word {onExit : ProcessOutcome → Prop}
    (atom : CodeAtom) {pl : LinkPlacement} (off : Nat) {ctx rest : SepProp}
    {post : BitVec 64 → SepProp}
    (hatom : ctx ⊢ CodeAtomLoaded atom pl)
    (hk :
      (ctx ⊢ codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (leBytes32 svc0InstrWord)) →
      (pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0 →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ rest) post)
    (hoff_align : off % 4 = 0 := by atom_decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by atom_decide)
    (hnone : relocSiteAt atom.relocs off = none := by atom_decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by atom_decide)
    (hw : word32OfBytesLE atom.bytes off = svc0InstrWord := by atom_decide) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ rest) post := by
  have hw0 := codeAtomLoaded_word_noReloc (atom := atom) (pl := pl)
    hoff_align hoff_bound hnone halign_atom
  have hpure : (ctx ∗ rest) ⊢ ⌜(pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0⌝ :=
    Entails.trans (sepConj_elim_left ctx rest)
      (Entails.trans hatom (Entails.trans hw0 (sepConj_elim_left _ _)))
  have hcode : ctx ⊢ codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (leBytes32 svc0InstrWord) := by
    rw [← hw]
    exact Entails.trans hatom (Entails.trans hw0 (sepConj_elim_right _ _))
  exact Reaches.assert_pure hpure (hk hcode)

private theorem sccp_trampoline_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hc : AbiCallOk onExit (pl.atomAddr syscall_cp_cAtom.id) ctx spec) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx spec := by
  rw [hpl.sym_syscall_cp]
  have hcode : ctx ⊢ CodeAtomLoaded syscall_cpAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  have hndef := hpl.ndef_syscall_cp_c
  have hven := hpl.ven_syscall_cp
  intro rb cap hsp hcap
  sym_jump
  rw [hpl.sym_syscall_cp_c]
  exact hc rb cap hsp hcap

private theorem bv32_or_and (a b c : BitVec 32) :
    (a ||| b) &&& c = (a &&& c) ||| (b &&& c) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

private theorem bv32_and_eq_zero_of_disj {flags mask aux : BitVec 32}
    (hflags : flags &&& ~~~aux = 0#32) (hdisj : mask &&& aux = 0#32) :
    flags &&& mask = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hf := congrArg (fun v => v.getLsbD i) hflags
  have hd := congrArg (fun v => v.getLsbD i) hdisj
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
    Bool.true_and] at hf hd ⊢
  revert hf hd
  cases flags.getLsbD i <;> cases mask.getLsbD i <;> cases aux.getLsbD i <;> decide

private theorem truncate32_signExtend64 (w : BitVec 32) :
    (w.signExtend 64).truncate 32 = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi64 : i < 64 := by omega
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend,
    hi, hi64, decide_true, Bool.true_and, ↓reduceIte]

private theorem truncate32_or (a b : BitVec 64) :
    (a ||| b).truncate 32 = a.truncate 32 ||| b.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.truncate, hi]

private theorem truncate32_and (a b : BitVec 64) :
    (a &&& b).truncate 32 = a.truncate 32 &&& b.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.truncate, hi]

private theorem truncate32_zero64 : BitVec.truncate 32 0#64 = 0#32 := rfl

private theorem getLsbD_zeroExtend64_of_lt (w : BitVec 32) (i : Nat) (hi : i < 32 := by decide) :
    (w.zeroExtend 64).getLsbD i = w.getLsbD i := by
  have hi64 : i < 64 := by omega
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, hi64, decide_true,
    Bool.true_and]

private theorem signExtend64_eq_zeroExtend64_of_slt_false {w : BitVec 32}
    (h : w.slt 0#32 = false) :
    w.signExtend 64 = w.zeroExtend 64 := by
  have hw_lt : w.toNat < 2 ^ 31 := by
    have hisLt := w.isLt
    unfold BitVec.slt BitVec.toInt at h
    have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
    rw [h0] at h
    by_cases hcond : 2 * w.toNat < 2 ^ 32
    · omega
    · simp only [hcond, ↓reduceIte, show (2 * 0 < 2 ^ 32) from by decide,
        decide_eq_false_iff_not] at h
      omega
  have hmsb : w.msb = false := by
    rw [BitVec.msb_eq_decide]
    simp only [decide_eq_false_iff_not]
    omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_signExtend, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
    hi, decide_true, Bool.true_and, hmsb]
  by_cases hlt : i < 32
  · simp [hlt]
  · have hge : w.toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) (by omega))
    simp [hlt, BitVec.getLsbD, Nat.testBit_lt_two_pow hge]

private theorem fd_slt_zero_false {fd : BitVec 64} (h : fd.toNat < FsState.maxOpenFds) :
    (fd.truncate 32).slt 0#32 = false := by
  have hlt : fd.toNat < 2 ^ 31 := by
    dsimp [FsState.maxOpenFds] at h
    omega
  have htr : (fd.truncate 32).toNat = fd.toNat := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  unfold BitVec.slt BitVec.toInt
  have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
  rw [htr, h0]
  have hcond : 2 * fd.toNat < 2 ^ 32 := by omega
  simp only [hcond, ↓reduceIte, show (2 * 0 < 2 ^ 32) from by decide,
    decide_eq_false_iff_not]
  omega

private theorem fd_nat_props {fd : Nat} (h3 : 3 ≤ fd) (hmax : fd < FsState.maxOpenFds) :
    let fdBv := BitVec.ofNat 64 fd
    fdBv.toNat = fd ∧
    fdBv.getLsbD 31 = false ∧
    (fdBv.truncate 32).signExtend 64 = fdBv ∧
    (fdBv.truncate 32).zeroExtend 64 = fdBv ∧
    fdBv < syscallErrThreshold := by
  dsimp only
  have hmax_val : FsState.maxOpenFds = 1024 := rfl
  have h64 : fd < 2 ^ 64 := by omega
  have h32 : fd < 2 ^ 32 := by omega
  have h31 : fd < 2 ^ 31 := by omega
  have htoNat : (BitVec.ofNat 64 fd).toNat = fd := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]
  have hze : ((BitVec.ofNat 64 fd).truncate 32).zeroExtend 64 = BitVec.ofNat 64 fd :=
    zeroExtend_truncate32_of_lt (by rw [htoNat]; exact h32)
  have hslt : ((BitVec.ofNat 64 fd).truncate 32).slt 0#32 = false :=
    fd_slt_zero_false (by rw [htoNat]; exact hmax)
  have hse : ((BitVec.ofNat 64 fd).truncate 32).signExtend 64 = BitVec.ofNat 64 fd := by
    rw [signExtend64_eq_zeroExtend64_of_slt_false hslt, hze]
  have hbit31 : (BitVec.ofNat 64 fd).getLsbD 31 = false := by
    rw [BitVec.getLsbD_ofNat]
    simp [Nat.testBit_lt_two_pow h31]
  have herr : BitVec.ofNat 64 fd < syscallErrThreshold := by
    rw [BitVec.lt_def, htoNat]
    have hthr : 1024 < syscallErrThreshold.toNat := by decide
    omega
  exact ⟨htoNat, hbit31, hse, hze, herr⟩

private theorem flags_rdonly_props {flags : BitVec 32}
    (h : flags &&& ~~~OPEN_AUX_MASK = 0#32) :
    flags.getLsbD 6 = false ∧
    ((flags &&& 0x7fc000#32) &&& 0xffc07fff#32) = 0#32 ∧
    (flags ||| 0x20000#32) &&& ~~~OPEN_AUX_MASK = 0#32 ∧
    checkOpenFlags (flags ||| 0x20000#32) = none ∧
    (flags ||| 0x20000#32) &&& O_CREAT_W32 = 0#32 ∧
    ((flags ||| 0x20000#32) &&& O_CLOEXEC_W32) = (flags &&& O_CLOEXEC_W32) := by
  have hbit6 : flags.getLsbD 6 = false := by
    have hm : (~~~OPEN_AUX_MASK).getLsbD 6 = true := by decide
    have h6 := congrArg (fun v => v.getLsbD 6) h
    simp only [BitVec.getLsbD_and, hm, Bool.and_true, BitVec.getLsbD_zero] at h6
    exact h6
  have htmp : ((flags &&& 0x7fc000#32) &&& 0xffc07fff#32) = 0#32 := by
    rw [BitVec.and_assoc]
    exact bv32_and_eq_zero_of_disj h (by decide)
  have hor_aux : (flags ||| 0x20000#32) &&& ~~~OPEN_AUX_MASK = 0#32 := by
    rw [bv32_or_and, h]
    decide
  have hknown : (flags ||| 0x20000#32) &&& ~~~OPENAT_KNOWN_MASK = 0#32 :=
    bv32_and_eq_zero_of_disj hor_aux (by decide)
  have hacc : (flags ||| 0x20000#32) &&& 3#32 = 0#32 :=
    bv32_and_eq_zero_of_disj hor_aux (by decide)
  have hcreat : (flags ||| 0x20000#32) &&& O_CREAT_W32 = 0#32 :=
    bv32_and_eq_zero_of_disj hor_aux (by decide)
  have hchk : checkOpenFlags (flags ||| 0x20000#32) = none := by
    unfold checkOpenFlags
    rw [hknown, hacc, hcreat]
    have hf1 : ((0#32 : BitVec 32) != 0#32) = false := by decide
    have hf2 : ((0#32 : BitVec 32) == 3#32) = false := by decide
    simp only [hf1, hf2, Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hclo : ((flags ||| 0x20000#32) &&& O_CLOEXEC_W32) = (flags &&& O_CLOEXEC_W32) := by
    rw [bv32_or_and]
    have h0 : (0x20000#32 : BitVec 32) &&& O_CLOEXEC_W32 = 0#32 := by decide
    rw [h0, BitVec.or_zero]
  exact ⟨hbit6, htmp, hor_aux, hchk, hcreat, hclo⟩

private theorem flags_wronly_creat_trunc_props {flags : BitVec 32}
    (h : flags &&& ~~~OPEN_AUX_MASK = OPEN_WRONLY_CREAT_TRUNC_BASE) :
    flags.getLsbD 6 = true ∧
    (flags ||| 0x20000#32) &&& ~~~OPEN_AUX_MASK = OPEN_WRONLY_CREAT_TRUNC_BASE ∧
    ((flags ||| 0x20000#32) &&& O_CLOEXEC_W32) = (flags &&& O_CLOEXEC_W32) := by
  have hbit6 : flags.getLsbD 6 = true := by
    have hm : (~~~OPEN_AUX_MASK).getLsbD 6 = true := by decide
    have hb : OPEN_WRONLY_CREAT_TRUNC_BASE.getLsbD 6 = true := by decide
    have h6 := congrArg (fun v => v.getLsbD 6) h
    simp only [BitVec.getLsbD_and, hm, Bool.and_true, hb] at h6
    exact h6
  have hor_aux : (flags ||| 0x20000#32) &&& ~~~OPEN_AUX_MASK = OPEN_WRONLY_CREAT_TRUNC_BASE := by
    rw [bv32_or_and, h]
    decide
  have hclo : ((flags ||| 0x20000#32) &&& O_CLOEXEC_W32) = (flags &&& O_CLOEXEC_W32) := by
    rw [bv32_or_and]
    have h0 : (0x20000#32 : BitVec 32) &&& O_CLOEXEC_W32 = 0#32 := by decide
    rw [h0, BitVec.or_zero]
  exact ⟨hbit6, hor_aux, hclo⟩

private theorem cloexec_bit19_eq (flags : BitVec 32) :
    ((flags &&& O_CLOEXEC_W32) != 0#32) = flags.getLsbD 19 := by
  have heq : (flags &&& O_CLOEXEC_W32) = if flags.getLsbD 19 then O_CLOEXEC_W32 else 0#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases hi19 : i = 19
    · subst hi19
      have hc19 : O_CLOEXEC_W32.getLsbD 19 = true := by decide
      have hc0 : (0#32 : BitVec 32).getLsbD 19 = false := rfl
      cases h : flags.getLsbD 19 <;> simp only [BitVec.getLsbD_and, h, hc19, hc0, ↓reduceIte,
        Bool.false_eq_true, Bool.and_true]
    · have hc_i : O_CLOEXEC_W32.getLsbD i = false := by
        have hall : ∀ k : Fin 32, k.val ≠ 19 → O_CLOEXEC_W32.getLsbD k.val = false := by decide
        exact hall ⟨i, hi⟩ hi19
      have hc0 : (0#32 : BitVec 32).getLsbD i = false := BitVec.getLsbD_zero
      cases h : flags.getLsbD 19 <;> simp only [BitVec.getLsbD_and, hc_i, hc0, ↓reduceIte,
        Bool.false_eq_true, Bool.and_false]
  rw [heq]
  cases flags.getLsbD 19 <;> decide

/-! ## 2. `__aio_close` (`musl_close:3`) -/

theorem aio_close_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "__aio_close") ctx aioCloseNoopSpec := by
  rw [hpl.sym_aio_close]
  have hcode : ctx ⊢ CodeAtomLoaded aio_closeAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [aioCloseNoopSpec]
  sym_ret

/-! ## 3. Private `sccp` (`syscall_cp_cAtom`) Contracts for `close` and `openat` -/

private def sccpCloseSpec (fd : BitVec 64) (entry : FdEntry) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = SYS_CLOSE ∧
      (rb.x1.truncate 32).slt 0#32 = false ∧
      (rb.x1.truncate 32).zeroExtend 64 = fd ∧
      3 ≤ fd.toNat ∧
      fd.toNat < FsState.maxOpenFds ∧
      (entry.kind = .localFile ∨ entry.kind = .localDir)⌝ ∗
    fdOwn fd .full entry
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    fdCredit 1

private theorem sccp_close_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fd : BitVec 64) (entry : FdEntry)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx (sccpCloseSpec fd entry) := by
  refine sccp_trampoline_ok hpl hctx ?_
  have hatom : ctx ⊢ CodeAtomLoaded syscall_cp_cAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [sccpCloseSpec]
  refine reaches_pure_4th fun ⟨hnr, hnonneg, hfd, h3, hmax, hkind⟩ => ?_
  sym_steps
  refine with_ctx_svc_word syscall_cp_cAtom 0x1c hatom fun hsvc halign => ?_
  apply Reaches.mono_pre (P' :=
    ctx ∗ regsOwn
      { rb with x8 := rb.x0, x0 := rb.x1, x1 := rb.x2, x2 := rb.x3,
                x3 := rb.x4, x4 := rb.x5, x5 := rb.x6 } ∗
    fdOwn fd .full entry ∗ StackBelow rb.sp 0)
  · sep_perm
  refine Reaches.step_sys_close_in_ctx hsvc halign hnr hnonneg hfd ⟨h3, hmax⟩ hkind ?_
  rw [atomAddr_add_off_add4]
  sym_steps
  sym_ret

private def sccpOpenatRdonlySpec (pathPtr : BitVec 64) (dqFs dqPath : Dfrac)
    (entries : FsPath → Option FsEntry) (pathBytes content : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = SYS_OPENAT ∧
      rb.x1.truncate 32 = AT_FDCWD_W32 ∧
      rb.x2 = pathPtr ∧
      rb.x3.truncate 32 &&& ~~~OPEN_AUX_MASK = 0#32 ∧
      0#8 ∉ pathBytes ∧
      pathBytes.length < PATH_MAX ∧
      ValidRelFilePath (cStringOfBytes pathBytes) ∧
      entries (normalizePath (cStringOfBytes pathBytes)) = some (.file content) ∧
      ancestorWalkErrno? { entries := entries } (cStringOfBytes pathBytes) = none⌝ ∗
    fdCredit 1 ∗
    fsEntries dqFs entries ∗
    ptsTo pathPtr dqPath (pathBytes ++ [0#8])
  post := fun rb rb' =>
    ∃ₛ fd : Nat,
      ⌜3 ≤ fd ∧
        fd < FsState.maxOpenFds ∧
        rb'.x0 = BitVec.ofNat 64 fd⌝ ∗
      fdOwn (BitVec.ofNat 64 fd) .full
        { path := cStringOfBytes pathBytes, accMode := .rdonly, append := false,
          cloexec := (rb.x3.truncate 32 &&& O_CLOEXEC_W32) != 0#32, offset := 0 } ∗
      fsEntries dqFs entries ∗
      ptsTo pathPtr dqPath (pathBytes ++ [0#8])

private theorem sccp_openat_rdonly_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (pathPtr : BitVec 64) (dqFs dqPath : Dfrac) (entries : FsPath → Option FsEntry)
    (pathBytes content : List (BitVec 8))
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      (sccpOpenatRdonlySpec pathPtr dqFs dqPath entries pathBytes content) := by
  refine sccp_trampoline_ok hpl hctx ?_
  have hatom : ctx ⊢ CodeAtomLoaded syscall_cp_cAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [sccpOpenatRdonlySpec]
  refine reaches_pure_4th
    fun ⟨hnr, hdfd, hx2, hflags, hnul, hplen, hpath, hfile, hanc⟩ => ?_
  subst hx2
  sym_steps
  refine with_ctx_svc_word syscall_cp_cAtom 0x1c hatom fun hsvc halign => ?_
  apply Reaches.mono_pre (P' :=
    ctx ∗ regsOwn
      { rb with x8 := rb.x0, x0 := rb.x1, x1 := rb.x2, x2 := rb.x3,
                x3 := rb.x4, x4 := rb.x5, x5 := rb.x6 } ∗
    fdCredit 1 ∗ fsEntries dqFs entries ∗ ptsTo rb.x2 dqPath (pathBytes ++ [0#8]) ∗
    StackBelow rb.sp 0)
  · sep_perm
  refine Reaches.step_sys_openat_rdonly_in_ctx hsvc halign hnr hdfd hflags
    hnul hplen hpath hfile hanc fun fd h3 hmax => ?_
  rw [atomAddr_add_off_add4]
  sym_steps
  sym_ret
  sym_pack_post [fd]

private def sccpOpenatEnoentSpec (pathPtr : BitVec 64) (dqFs dqPath : Dfrac)
    (entries : FsPath → Option FsEntry) (pathBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = SYS_OPENAT ∧
      rb.x1.truncate 32 = AT_FDCWD_W32 ∧
      rb.x2 = pathPtr ∧
      checkOpenFlags (rb.x3.truncate 32) = none ∧
      rb.x3.truncate 32 &&& O_CREAT_W32 = 0#32 ∧
      0#8 ∉ pathBytes ∧
      pathBytes.length < PATH_MAX ∧
      ValidRelFilePath (cStringOfBytes pathBytes) ∧
      entries (normalizePath (cStringOfBytes pathBytes)) = none ∧
      ancestorWalkErrno? { entries := entries } (cStringOfBytes pathBytes) = none⌝ ∗
    fdCredit 1 ∗
    fsEntries dqFs entries ∗
    ptsTo pathPtr dqPath (pathBytes ++ [0#8])
  post := fun _ rb' =>
    ⌜rb'.x0 = -ENOENT⌝ ∗
    fdCredit 1 ∗
    fsEntries dqFs entries ∗
    ptsTo pathPtr dqPath (pathBytes ++ [0#8])

private theorem sccp_openat_enoent_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (pathPtr : BitVec 64) (dqFs dqPath : Dfrac) (entries : FsPath → Option FsEntry)
    (pathBytes : List (BitVec 8))
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      (sccpOpenatEnoentSpec pathPtr dqFs dqPath entries pathBytes) := by
  refine sccp_trampoline_ok hpl hctx ?_
  have hatom : ctx ⊢ CodeAtomLoaded syscall_cp_cAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [sccpOpenatEnoentSpec]
  refine reaches_pure_4th
    fun ⟨hnr, hdfd, hx2, hchk, hnocreat, hnul, hplen, hpath, hmiss, hanc⟩ => ?_
  subst hx2
  sym_steps
  refine with_ctx_svc_word syscall_cp_cAtom 0x1c hatom fun hsvc halign => ?_
  apply Reaches.mono_pre (P' :=
    ctx ∗ regsOwn
      { rb with x8 := rb.x0, x0 := rb.x1, x1 := rb.x2, x2 := rb.x3,
                x3 := rb.x4, x4 := rb.x5, x5 := rb.x6 } ∗
    fdCredit 1 ∗ fsEntries dqFs entries ∗ ptsTo rb.x2 dqPath (pathBytes ++ [0#8]) ∗
    StackBelow rb.sp 0)
  · sep_perm
  refine Reaches.step_sys_openat_enoent_in_ctx hsvc halign hnr hdfd hchk hnocreat
    hnul hplen hpath hmiss hanc ?_
  rw [atomAddr_add_off_add4]
  sym_steps
  sym_ret

private def sccpOpenatWronlyCreatTruncSpec (pathPtr : BitVec 64) (dqPath : Dfrac)
    (entries : FsPath → Option FsEntry) (pathBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = SYS_OPENAT ∧
      rb.x1.truncate 32 = AT_FDCWD_W32 ∧
      rb.x2 = pathPtr ∧
      rb.x3.truncate 32 &&& ~~~OPEN_AUX_MASK = OPEN_WRONLY_CREAT_TRUNC_BASE ∧
      rb.x4.truncate 32 &&& O_CREAT_OWNER_RW_MASK = O_CREAT_OWNER_RW_MASK ∧
      0#8 ∉ pathBytes ∧
      pathBytes.length < PATH_MAX ∧
      ValidRelFilePath (cStringOfBytes pathBytes) ∧
      entries (normalizePath (cStringOfBytes pathBytes)) ≠ some .dir ∧
      ancestorWalkErrno? { entries := entries } (cStringOfBytes pathBytes) = none⌝ ∗
    fdCredit 1 ∗
    fsEntries .full entries ∗
    ptsTo pathPtr dqPath (pathBytes ++ [0#8])
  post := fun rb rb' =>
    ∃ₛ fd : Nat,
      ⌜3 ≤ fd ∧
        fd < FsState.maxOpenFds ∧
        rb'.x0 = BitVec.ofNat 64 fd⌝ ∗
      fdOwn (BitVec.ofNat 64 fd) .full
        { path := cStringOfBytes pathBytes, accMode := .wronly, append := false,
          cloexec := (rb.x3.truncate 32 &&& O_CLOEXEC_W32) != 0#32, offset := 0 } ∗
      fsEntries .full
        (updateFsEntries entries (normalizePath (cStringOfBytes pathBytes)) (some (.file []))) ∗
      ptsTo pathPtr dqPath (pathBytes ++ [0#8])

private theorem sccp_openat_wronly_creat_trunc_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (pathPtr : BitVec 64) (dqPath : Dfrac) (entries : FsPath → Option FsEntry)
    (pathBytes : List (BitVec 8))
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      (sccpOpenatWronlyCreatTruncSpec pathPtr dqPath entries pathBytes) := by
  refine sccp_trampoline_ok hpl hctx ?_
  have hatom : ctx ⊢ CodeAtomLoaded syscall_cp_cAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [sccpOpenatWronlyCreatTruncSpec]
  refine reaches_pure_4th
    fun ⟨hnr, hdfd, hx2, hflags, hmode, hnul, hplen, hpath, hnotdir, hanc⟩ => ?_
  subst hx2
  sym_steps
  refine with_ctx_svc_word syscall_cp_cAtom 0x1c hatom fun hsvc halign => ?_
  apply Reaches.mono_pre (P' :=
    ctx ∗ regsOwn
      { rb with x8 := rb.x0, x0 := rb.x1, x1 := rb.x2, x2 := rb.x3,
                x3 := rb.x4, x4 := rb.x5, x5 := rb.x6 } ∗
    fdCredit 1 ∗ fsEntries .full entries ∗ ptsTo rb.x2 dqPath (pathBytes ++ [0#8]) ∗
    StackBelow rb.sp 0)
  · sep_perm
  refine Reaches.step_sys_openat_wronly_creat_trunc_in_ctx hsvc halign hnr hdfd hflags
    hnul hplen hpath hnotdir hanc hmode fun fd h3 hmax => ?_
  rw [atomAddr_add_off_add4]
  sym_steps
  sym_ret
  sym_pack_post [fd]

/-! ## 4. Musl `close` (`musl_close:4`) -/

theorem musl_close_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fd : BitVec 64) (entry : FdEntry)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "close") ctx (muslCloseSpec fd entry) := by
  rw [hpl.sym_close]
  have hcode : ctx ⊢ CodeAtomLoaded closeAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  have hndef_aio := hpl.ndef_aio_close
  have hven_aio := hpl.ven_close_aio
  have hven_sccp := hpl.ven_close_sccp
  have hven_ret := hpl.ven_close_ret
  have haio := aio_close_in_runtime_ctx (onExit := onExit) hpl hctx
  have hsccp := sccp_close_ok (onExit := onExit) fd entry hpl hctx
  have hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec :=
    AbiCallOk.mono_ctx (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel))
      (syscall_ret_sym_fast_ok hpl.sym_syscall_ret)
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [muslCloseSpec]
  refine reaches_pure_4th fun ⟨hnonneg, hfd, h3, hmax, hkind⟩ => ?_
  have hse_fd : (rb.x0.truncate 32).signExtend 64 = fd := by
    rw [signExtend64_eq_zeroExtend64_of_slt_false hnonneg, hfd]
  have hfd_slt : (fd.truncate 32).slt 0#32 = false := fd_slt_zero_false hmax
  have hfd_ze : (fd.truncate 32).zeroExtend 64 = fd :=
    zeroExtend_truncate32_of_lt (by dsimp [FsState.maxOpenFds] at hmax; omega)
  sym_stack_alloc 16
  sym_steps
  sym_call haio
  apply Reaches.assert_pure (φ := rb_ret.x0 = rb.x0) (by sep_frame)
  intro hx0_aio
  sym_steps
  rw [hx0_aio]
  simp only [sbfm64_sxtw_raw]
  rw [hse_fd]
  have hpure_sccp :
      (57#64 : BitVec 64) = SYS_CLOSE ∧
      (fd.truncate 32).slt 0#32 = false ∧
      (fd.truncate 32).zeroExtend 64 = fd ∧
      3 ≤ fd.toNat ∧
      fd.toNat < FsState.maxOpenFds ∧
      (entry.kind = .localFile ∨ entry.kind = .localDir) :=
    ⟨rfl, hfd_slt, hfd_ze, h3, hmax, hkind⟩
  sym_call hsccp
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame)
  intro hx0_sccp
  rw [hx0_sccp]
  sym_steps
  have h0_ok : (0#64 : BitVec 64) < syscallErrThreshold := by decide
  sym_call hret
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame)
  intro hx0_ret
  sym_block to 0x40
  norm_regs
  sym_stack_free
  sym_ret

/-! ## 5. Musl `open` (`musl_open:3`) -/

theorem musl_open_rdonly_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (pathPtr : BitVec 64) (dqFs dqPath : Dfrac) (entries : FsPath → Option FsEntry)
    (pathBytes content : List (BitVec 8))
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "open") ctx
      (muslOpenRdonlySpec pathPtr dqFs dqPath entries pathBytes content) := by
  rw [hpl.sym_open]
  have hcode : ctx ⊢ CodeAtomLoaded openAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven_sccp := hpl.ven_open_sccp
  have hven_ret := hpl.ven_open_ret
  have hsccp := sccp_openat_rdonly_ok (onExit := onExit) pathPtr dqFs dqPath entries
    pathBytes content hpl hctx
  have hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec :=
    AbiCallOk.mono_ctx (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel))
      (syscall_ret_sym_fast_ok hpl.sym_syscall_ret)
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [muslOpenRdonlySpec]
  refine reaches_pure_4th
    fun ⟨hx0, hflags, hnul, hplen, hpath, hfile, hanc⟩ => ?_
  subst hx0
  have ⟨hbit6, htmp, hor_aux, _, _, hclo_or⟩ := flags_rdonly_props hflags
  sym_stack_alloc 80
  sym_steps 6
  sym_branch hbr_creat
  · exfalso
    simp only [truncate32_or, truncate32_zeroExtend64, truncate32_zero64, BitVec.zero_or]
      at hbr_creat
    rw [getLsbD_zeroExtend64_of_lt _ 6, hbit6] at hbr_creat
    exact Bool.false_ne_true hbr_creat
  · sym_steps 4
    sym_branch hbr_notmp
    · -- `b.ne +0x4c` taken (`w0 = 0 ≠ 0x404000`)
      sym_steps 6
      simp only [sbfm64_sxtw_ze32, truncate32_or, truncate32_zeroExtend64,
        truncate32_zero64, BitVec.zero_or]
      have hor32 :
          ((rb.x1.truncate 32 ||| BitVec.truncate 32 562949953552384#64).signExtend 64).truncate 32 =
            (rb.x1.truncate 32 ||| 0x20000#32) :=
        truncate32_signExtend64 _
      have hflags_sccp :
          ((rb.x1.truncate 32 ||| BitVec.truncate 32 562949953552384#64).signExtend 64).truncate 32 &&&
            ~~~OPEN_AUX_MASK = 0#32 := by
        rw [hor32]
        exact hor_aux
      sym_call hsccp
      sym_open_inv as ⟨fd⟩
      apply Reaches.assert_pure
        (φ := 3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ rb_ret.x0 = BitVec.ofNat 64 fd)
        (by sep_frame)
      rintro ⟨h3, hmax, hx0_fd⟩
      have ⟨hfd_nat, hfd_bit31, hfd_se, hfd_ze, hfd_err⟩ := fd_nat_props h3 hmax
      have hclo_simpl :
          (((rb.x1.truncate 32 ||| BitVec.truncate 32 562949953552384#64).signExtend 64).truncate 32 &&&
            O_CLOEXEC_W32) = (rb.x1.truncate 32 &&& O_CLOEXEC_W32) := by
        rw [hor32]
        exact hclo_or
      rw [hclo_simpl, hx0_fd]
      sym_steps 1
      sym_branch hbr_neg
      sym_branch hbr_clo0
      · sym_steps 1
        simp only [sxtw_nonneg_reduced]
        rw [hfd_ze]
        have hpure_ret : BitVec.ofNat 64 fd < syscallErrThreshold := hfd_err
        sym_call hret
        apply Reaches.assert_pure (φ := rb_ret.x0 = BitVec.ofNat 64 fd) (by sep_frame)
        intro hx0_ret
        sym_block to 0x98
        norm_regs
        sym_stack_free
        sym_ret
        sym_pack_post [fd]
      · have hb19 : (rb.x1.truncate 32).getLsbD 19 = true := by
          cases h : (rb.x1.truncate 32).getLsbD 19 <;> simp_all
        sym_steps 4
        simp only [sxtw_nonneg_reduced]
        rw [hfd_ze]
        refine with_ctx_svc_word openAtom 0x84 hcode fun hsvc halign => ?_
        refine step_fcntl_setfd_4th hsvc halign rfl hfd_ze
          (by rw [hfd_nat]; omega)
          (by rw [hfd_nat]; dsimp [FsState.maxOpenFds] at hmax; omega)
          rfl (Or.inl rfl) ?_
        rw [atomAddr_add_off_add4]
        sym_steps 1
        have hpure_ret : BitVec.ofNat 64 fd < syscallErrThreshold := hfd_err
        sym_call hret
        apply Reaches.assert_pure (φ := rb_ret.x0 = BitVec.ofNat 64 fd) (by sep_frame)
        intro hx0_ret
        sym_block to 0x98
        norm_regs
        sym_stack_free
        sym_ret
        have hclo_bool : ((rb.x1.truncate 32 &&& O_CLOEXEC_W32) != 0#32) = true := by
          rw [cloexec_bit19_eq, hb19]
        have h11 : (((1#64 : BitVec 64) &&& 1#64) != 0#64) = true := rfl
        dsimp only []
        simp only [hclo_bool, h11]
        sym_pack_post [fd]
    · -- `b.ne +0x4c` not taken is impossible (`w0 = 0 ≠ 0x404000`)
      exfalso
      simp only [truncate32_and, truncate32_zeroExtend64] at hbr_notmp
      change (((rb.x1.truncate 32 &&& 0x7fc000#32) &&& 0xffc07fff#32) != 0x404000#32) = false
        at hbr_notmp
      rw [htmp] at hbr_notmp
      exact Bool.noConfusion (Eq.trans (by decide : ((0#32 : BitVec 32) != 0x404000#32) = true).symm hbr_notmp)

theorem musl_open_enoent_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (pathPtr : BitVec 64) (dqFs dqPath : Dfrac) (entries : FsPath → Option FsEntry)
    (pathBytes : List (BitVec 8))
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "open") ctx
      (muslOpenEnoentSpec pathPtr dqFs dqPath entries pathBytes) := by
  rw [hpl.sym_open]
  have hcode : ctx ⊢ CodeAtomLoaded openAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven_sccp := hpl.ven_open_sccp
  have hven_ret := hpl.ven_open_ret
  have hsccp := sccp_openat_enoent_ok (onExit := onExit) pathPtr dqFs dqPath entries
    pathBytes hpl hctx
  have hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetSpec :=
    AbiCallOk.mono_ctx (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel))
      (syscall_ret_sym_full_ok hpl.sym_syscall_ret hpl.sym_errno_location hpl.ven_syscall_ret_errno)
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [muslOpenEnoentSpec]
  refine reaches_pure_4th
    fun ⟨hx0, hflags, hnul, hplen, hpath, hmiss, hanc⟩ => ?_
  subst hx0
  have ⟨hbit6, htmp, _, hchk, hcreat, _⟩ := flags_rdonly_props hflags
  sym_stack_alloc 80
  sym_steps 6
  sym_branch hbr_creat
  · exfalso
    simp only [truncate32_or, truncate32_zeroExtend64, truncate32_zero64, BitVec.zero_or]
      at hbr_creat
    rw [getLsbD_zeroExtend64_of_lt _ 6, hbit6] at hbr_creat
    exact Bool.false_ne_true hbr_creat
  · sym_steps 4
    sym_branch hbr_notmp
    · sym_steps 6
      simp only [sbfm64_sxtw_ze32, truncate32_or, truncate32_zeroExtend64,
        truncate32_zero64, BitVec.zero_or]
      have hor32 :
          ((rb.x1.truncate 32 ||| BitVec.truncate 32 562949953552384#64).signExtend 64).truncate 32 =
            (rb.x1.truncate 32 ||| 0x20000#32) :=
        truncate32_signExtend64 _
      have hchk_sccp :
          checkOpenFlags
            (((rb.x1.truncate 32 ||| BitVec.truncate 32 562949953552384#64).signExtend 64).truncate 32) = none := by
        rw [hor32]
        exact hchk
      have hcreat_sccp :
          (((rb.x1.truncate 32 ||| BitVec.truncate 32 562949953552384#64).signExtend 64).truncate 32) &&&
            O_CREAT_W32 = 0#32 := by
        rw [hor32]
        exact hcreat
      sym_call hsccp
      apply Reaches.assert_pure (φ := rb_ret.x0 = -ENOENT) (by sep_frame)
      intro hx0_err
      rw [hx0_err]
      sym_steps 3
      norm_regs
      sym_call hret
      apply Reaches.assert_pure (φ := rb_ret.x0 = -1#64) (by sep_frame)
      intro hx0_ret
      sym_block to 0x98
      norm_regs
      sym_stack_free
      sym_ret
    · exfalso
      simp only [truncate32_and, truncate32_zeroExtend64] at hbr_notmp
      change (((rb.x1.truncate 32 &&& 0x7fc000#32) &&& 0xffc07fff#32) != 0x404000#32) = false
        at hbr_notmp
      rw [htmp] at hbr_notmp
      exact Bool.noConfusion (Eq.trans (by decide : ((0#32 : BitVec 32) != 0x404000#32) = true).symm hbr_notmp)

theorem musl_open_wronly_creat_trunc_in_runtime_ctx {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (pathPtr : BitVec 64) (dqPath : Dfrac) (entries : FsPath → Option FsEntry)
    (pathBytes : List (BitVec 8))
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "open") ctx
      (muslOpenWronlyCreatTruncSpec pathPtr dqPath entries pathBytes) := by
  rw [hpl.sym_open]
  have hcode : ctx ⊢ CodeAtomLoaded openAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven_sccp := hpl.ven_open_sccp
  have hven_ret := hpl.ven_open_ret
  have hsccp := sccp_openat_wronly_creat_trunc_ok (onExit := onExit) pathPtr dqPath entries
    pathBytes hpl hctx
  have hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec :=
    AbiCallOk.mono_ctx (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel))
      (syscall_ret_sym_fast_ok hpl.sym_syscall_ret)
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [muslOpenWronlyCreatTruncSpec]
  refine reaches_pure_4th
    fun ⟨hx0, hflags, hmode, hnul, hplen, hpath, hnotdir, hanc⟩ => ?_
  subst hx0
  have ⟨hbit6, hor_aux, hclo_or⟩ := flags_wronly_creat_trunc_props hflags
  sym_stack_alloc 80
  sym_steps 6
  sym_branch hbr_creat
  · -- `tbnz w19, #6, +0x30` taken: loads `mode` into `w4`, builds `va_list`, reaches `+0x64`
    sym_steps 13
    simp only [sbfm64_sxtw_ze32, truncate32_or, truncate32_zeroExtend64,
      truncate32_zero64, BitVec.zero_or]
    have hor32 :
        ((rb.x1.truncate 32 ||| BitVec.truncate 32 562949953552384#64).signExtend 64).truncate 32 =
          (rb.x1.truncate 32 ||| 0x20000#32) :=
      truncate32_signExtend64 _
    have hflags_sccp :
        ((rb.x1.truncate 32 ||| BitVec.truncate 32 562949953552384#64).signExtend 64).truncate 32 &&&
          ~~~OPEN_AUX_MASK = OPEN_WRONLY_CREAT_TRUNC_BASE := by
      rw [hor32]
      exact hor_aux
    have hmode_sccp :
        word32OfBytesLE (AtomSep.Pure.readSlice (leBytes64 rb.x2) 0 4) 0 &&&
          O_CREAT_OWNER_RW_MASK = O_CREAT_OWNER_RW_MASK := by
      have hw2_byte (k : Nat) (hk : k + 8 ≤ 32) :
          rb.x2.extractLsb' k 8 = (rb.x2.truncate 32).extractLsb' k 8 := by
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        have hlt : k + j < 32 := by omega
        simp [BitVec.truncate, hj, hlt]
      have hw2 : AtomSep.Pure.readSlice (leBytes64 rb.x2) 0 4 = leBytes32 (rb.x2.truncate 32) := by
        unfold AtomSep.Pure.readSlice leBytes64 leBytes32
        simp only [List.drop, List.take, hw2_byte 0 (by decide), hw2_byte 8 (by decide),
          hw2_byte 16 (by decide), hw2_byte 24 (by decide)]
      rw [hw2, AtomSep.word32OfBytesLE_leBytes32]
      exact hmode
    sym_call hsccp
    sym_open_inv as ⟨fd⟩
    apply Reaches.assert_pure
      (φ := 3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ rb_ret.x0 = BitVec.ofNat 64 fd)
      (by sep_frame)
    rintro ⟨h3, hmax, hx0_fd⟩
    have ⟨hfd_nat, hfd_bit31, hfd_se, hfd_ze, hfd_err⟩ := fd_nat_props h3 hmax
    have hclo_simpl :
        (((rb.x1.truncate 32 ||| BitVec.truncate 32 562949953552384#64).signExtend 64).truncate 32 &&&
          O_CLOEXEC_W32) = (rb.x1.truncate 32 &&& O_CLOEXEC_W32) := by
      rw [hor32]
      exact hclo_or
    rw [hclo_simpl, hx0_fd]
    sym_steps 1
    sym_branch hbr_neg
    sym_branch hbr_clo0
    · sym_steps 1
      simp only [sxtw_nonneg_reduced]
      rw [hfd_ze]
      have hpure_ret : BitVec.ofNat 64 fd < syscallErrThreshold := hfd_err
      sym_call hret
      apply Reaches.assert_pure (φ := rb_ret.x0 = BitVec.ofNat 64 fd) (by sep_frame)
      intro hx0_ret
      sym_block to 0x98
      norm_regs
      sym_stack_free
      sym_ret
      sym_pack_post [fd]
    · have hb19 : (rb.x1.truncate 32).getLsbD 19 = true := by
        cases h : (rb.x1.truncate 32).getLsbD 19 <;> simp_all
      sym_steps 4
      simp only [sxtw_nonneg_reduced]
      rw [hfd_ze]
      refine with_ctx_svc_word openAtom 0x84 hcode fun hsvc halign => ?_
      refine step_fcntl_setfd_4th hsvc halign rfl hfd_ze
        (by rw [hfd_nat]; omega)
        (by rw [hfd_nat]; dsimp [FsState.maxOpenFds] at hmax; omega)
        rfl (Or.inl rfl) ?_
      rw [atomAddr_add_off_add4]
      sym_steps 1
      have hpure_ret : BitVec.ofNat 64 fd < syscallErrThreshold := hfd_err
      sym_call hret
      apply Reaches.assert_pure (φ := rb_ret.x0 = BitVec.ofNat 64 fd) (by sep_frame)
      intro hx0_ret
      sym_block to 0x98
      norm_regs
      sym_stack_free
      sym_ret
      have hclo_bool : ((rb.x1.truncate 32 &&& O_CLOEXEC_W32) != 0#32) = true := by
        rw [cloexec_bit19_eq, hb19]
      have h11 : (((1#64 : BitVec 64) &&& 1#64) != 0#64) = true := rfl
      dsimp only []
      simp only [hclo_bool, h11]
      sym_pack_post [fd]
  · exfalso
    simp only [truncate32_or, truncate32_zeroExtend64, truncate32_zero64, BitVec.zero_or]
      at hbr_creat
    rw [getLsbD_zeroExtend64_of_lt _ 6, hbit6] at hbr_creat
    exact Bool.noConfusion hbr_creat

end LibsignalBinary.Proofs.Runtime.FileIo
