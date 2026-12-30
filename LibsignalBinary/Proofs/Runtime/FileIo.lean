/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Runtime.Defs
public import LibsignalBinary.Proofs.Runtime.Spec
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet
import VerifiedLibraries.MuslRust.Proofs.Syscalls.Interactive.Core
import VerifiedLibraries.MuslRust.Proofs.Syscalls.Interactive.CloseIsatty
import VerifiedLibraries.MuslRust.Proofs.Syscalls.FsSyscalls

/-!
# Musl `close` & `open` Proofs (`LibsignalBinary.Proofs.Runtime.FileIo`)

Delegates `__aio_close`, `close`, `__syscall_cp`, `__syscall_ret`, and `open` (`ENOENT`) to
`VerifiedLibraries.MuslRust.Proofs.Syscalls.{Interactive,FsSyscalls}`, with an `ErrnoOwn`-free
existential-fd success-path `open` helper (`musl_open_ok_sym_ok`) for `open_rdonly` and
`open_wronly_creat_trunc`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Runtime.FileIo

open Arm64
open Arm64.Process (ProcessOutcome)
open AsmCore (AT_FDCWD_W32 F_SETFD_W32
  O_CREAT_W32 O_CLOEXEC_W32 O_NONBLOCK_W32 S_IRUSR S_IWUSR S_IALLUGO
  PATH_MAX FsState FsTree FdEntry normalizePath)
open AtomSep (SepProp SepPersistent SepNoTpidr Dfrac MachineRegs AbiSpec AbiCallOk
  CalleeSavedPreserved Reaches CodeAtomLoaded Entails
  OPEN_AUX_MASK OPEN_WRONLY_CREAT_TRUNC_BASE
  ValidRelFilePath cStringOfBytes parentDir
  fsResolveTargetIno? fsResolveParentTarget? fsTreePathHasMode
  codeAt svc0InstrWord regsOwn StackBelow ptsTo fdOwn fdCredit fsTreeOwn
  stdinStream stdoutStream stderrStream
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_elim sepExists_intro
  sepConj_mono_right sepConj_elim_left sepConj_elim_right)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement pullPlacement0 relocSiteAt
  codeAtomLoaded_word_noReloc)
open AtomSep.Process (persistent_entails_sepConj)
open VerifiedLibraries.MuslRust (ErrnoOwn syscallRetOkSpec syscallRetSpec
  syscallErrThreshold syscall_cpAtom syscall_cp_cAtom syscall_retAtom errno_locationAtom
  syscall_ret_sym_fast_ok syscall_ret_sym_full_ok
  muslOpenCode muslOpenPlacementOk muslOpenModeArg sccpOpenSpec muslOpenRetVal muslOpenSpec
  musl_open_sym_ok)
open VerifiedLibraries.MuslRust.Interactive (aioCloseSpec aioCloseCodeAtomCtx
  aio_close_codeAtom_sym_ok SyscallCpPlacement syscallCpCtx syscall_cp_generic_sym_ok
  ClosePlacement closeCtx close_file_sym_ok)
open LibsignalBinary.Generated.Runtime (openAtom closeAtom aio_closeAtom)
open LibsignalBinary.Proofs.Runtime.Defs (aioCloseNoopSpec muslCloseSpec
  stdioOpenTok openatCap stdioOpenTok_intro openatCap_intro
  muslOpenRdonlySpec muslOpenEnoentSpec muslOpenWronlyCreatTruncSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)

private abbrev retagCloseId : AtomId → AtomId := fun id =>
  if id = VerifiedLibraries.MuslRust.closeAtom.id then closeAtom.id
  else if id = VerifiedLibraries.MuslRust.aio_closeAtom.id then aio_closeAtom.id
  else id

private abbrev retagOpenId : AtomId → AtomId := fun id =>
  if id = VerifiedLibraries.MuslRust.openAtom.id then openAtom.id else id

private theorem sccp_placement {pl : LinkPlacement} (hpl : RuntimePlacement pl) :
    SyscallCpPlacement pl :=
  ⟨hpl.sym_syscall_cp, hpl.sym_syscall_cp_c, hpl.ndef_syscall_cp_c, hpl.ven_syscall_cp⟩

private theorem sccp_ctx_from_runtime {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    ctx ⊢ syscallCpCtx pl :=
  Entails.trans hctx (by unfold RuntimeLoadedCtx syscallCpCtx; sep_cancel)

local instance instSepNoTpidrStdioOpenTok : SepNoTpidr stdioOpenTok := by
  unfold stdioOpenTok; infer_instance

local instance instSepNoTpidrOpenatCap : SepNoTpidr openatCap := by
  unfold openatCap; infer_instance

/-! ## 1. `__aio_close` & `close` -/

public section

/-- `__aio_close` in `RuntimeLoadedCtx` (via `VerifiedLibraries.MuslRust.Interactive`). -/
theorem aio_close_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "__aio_close") ctx aioCloseNoopSpec := by
  change AbiCallOk onExit (pl.symAddr "__aio_close") ctx aioCloseSpec
  have hcode : ctx ⊢ aioCloseCodeAtomCtx aio_closeAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx aioCloseCodeAtomCtx; sep_cancel)
  exact AbiCallOk.mono_ctx hcode
    (aio_close_codeAtom_sym_ok aio_closeAtom (by decide) hpl.sym_aio_close)

/-- `close(fd)` in `RuntimeLoadedCtx` (via `VerifiedLibraries.MuslRust.Interactive.close_file_sym_ok`). -/
theorem musl_close_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fd : BitVec 64) (entry : FdEntry)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "close") ctx (muslCloseSpec fd entry) := by
  let pl' := pullPlacement0 pl retagCloseId id
  have hIdCp : retagCloseId syscall_cpAtom.id = syscall_cpAtom.id := by decide
  have hIdCpC : retagCloseId syscall_cp_cAtom.id = syscall_cp_cAtom.id := by decide
  have hIdRet : retagCloseId syscall_retAtom.id = syscall_retAtom.id := by decide
  have hIdClose : retagCloseId VerifiedLibraries.MuslRust.closeAtom.id = closeAtom.id := by decide
  have hIdAio : retagCloseId VerifiedLibraries.MuslRust.aio_closeAtom.id = aio_closeAtom.id := by decide
  have hCpEq : CodeAtomLoaded syscall_cpAtom pl = CodeAtomLoaded syscall_cpAtom pl' :=
    CodeAtomLoaded.pull0_unchanged hIdCp (fun r hr => by
      simp only [syscall_cpAtom, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
      exact ⟨fun _ _ h => by simp at h, fun _ _ _ => rfl⟩)
  have hCpCEq : CodeAtomLoaded syscall_cp_cAtom pl = CodeAtomLoaded syscall_cp_cAtom pl' :=
    CodeAtomLoaded.pull0_unchanged hIdCpC (fun r hr => by simp [syscall_cp_cAtom] at hr)
  have hRetEq : CodeAtomLoaded syscall_retAtom pl = CodeAtomLoaded syscall_retAtom pl' :=
    CodeAtomLoaded.pull0_unchanged hIdRet (fun r hr => by
      simp only [syscall_retAtom, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
      exact ⟨fun _ _ h => by simp at h, fun _ _ _ => rfl⟩)
  have hCloseCtx : ctx ⊢ closeCtx pl' := by
    have h1 : ctx ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.closeAtom pl' :=
      Entails.trans (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel))
        (CodeAtomLoaded.retag0 (real := closeAtom))
    have h2 : ctx ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.aio_closeAtom pl' :=
      Entails.trans (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel))
        (CodeAtomLoaded.retag0 (real := aio_closeAtom))
    have h3 : ctx ⊢ CodeAtomLoaded syscall_cpAtom pl' :=
      hCpEq ▸ Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
    have h4 : ctx ⊢ CodeAtomLoaded syscall_cp_cAtom pl' :=
      hCpCEq ▸ Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
    have h5 : ctx ⊢ CodeAtomLoaded syscall_retAtom pl' :=
      hRetEq ▸ Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
    unfold closeCtx VerifiedLibraries.MuslRust.Interactive.aioCloseCtx syscallCpCtx
    exact persistent_entails_sepConj ctx h1
      (persistent_entails_sepConj ctx h2
        (persistent_entails_sepConj ctx (persistent_entails_sepConj ctx h3 h4) h5))
  have hClosePl : ClosePlacement pl' :=
    ⟨⟨by simpa [pl', pullPlacement0, hIdCp] using hpl.sym_syscall_cp,
      by simpa [pl', pullPlacement0, hIdCpC] using hpl.sym_syscall_cp_c,
      by simpa [pl', pullPlacement0] using hpl.ndef_syscall_cp_c,
      by simpa [pl', pullPlacement0, hIdCp] using hpl.ven_syscall_cp⟩,
     by simpa [pl', pullPlacement0, hIdClose] using hpl.sym_close,
     by simpa [pl', pullPlacement0, hIdAio, VerifiedLibraries.MuslRust.Interactive.AioClosePlacement] using
       hpl.sym_aio_close,
     by simpa [pl', pullPlacement0, hIdRet] using hpl.sym_syscall_ret,
     by simpa [pl', pullPlacement0] using hpl.ndef_aio_close,
     by simpa [pl', pullPlacement0, hIdClose] using hpl.ven_close_aio,
     by simpa [pl', pullPlacement0, hIdClose] using hpl.ven_close_sccp,
     by simpa [pl', pullPlacement0, hIdClose] using hpl.ven_close_ret⟩
  have hOk := AbiCallOk.mono_ctx hCloseCtx (close_file_sym_ok (onExit := onExit) fd entry hClosePl)
  simp only [pl', pullPlacement0, id] at hOk
  refine hOk.conseq (by dsimp only [muslCloseSpec]; exact Nat.le_refl _)
    (fun _ => by
      dsimp only [muslCloseSpec]
      exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5⟩ =>
        pure_sepConj_intro_left ⟨h1, h2, ⟨h3, h4⟩, h5⟩ (Entails.refl _))
    (fun _ _ => by dsimp only [muslCloseSpec]; exact Entails.refl _)

end -- public section

/-! ## 2. Shared `open` Helpers -/

private theorem bv32_or_and (a b c : BitVec 32) :
    (a ||| b) &&& c = (a &&& c) ||| (b &&& c) := by
  ext i hi; simp; cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl

private theorem bv32_and_eq_zero_of_disj {flags mask aux : BitVec 32}
    (hflags : flags &&& ~~~aux = 0#32) (hdisj : mask &&& aux = 0#32) :
    flags &&& mask = 0#32 := by
  ext i hi
  have hf := congrArg (fun x => x.getLsbD i) hflags
  have hd := congrArg (fun x => x.getLsbD i) hdisj
  simp [hi] at hf hd ⊢
  cases h1 : flags.getLsbD i <;> cases h2 : mask.getLsbD i <;> cases h3 : aux.getLsbD i <;> simp_all

private theorem flags_rdonly_props {flags : BitVec 32} (h : flags &&& ~~~OPEN_AUX_MASK = 0#32) :
    flags.getLsbD 6 = false ∧
    ((flags &&& 0x404000#32) == 0x404000#32) = false ∧
    (flags ||| 0x20000#32) &&& ~~~OPEN_AUX_MASK = 0#32 ∧
    checkOpenFlags (flags ||| 0x20000#32) = none ∧
    (flags ||| 0x20000#32) &&& O_CREAT_W32 = 0#32 ∧
    ((flags ||| 0x20000#32) &&& O_CLOEXEC_W32) = (flags &&& O_CLOEXEC_W32) ∧
    ((flags ||| 0x20000#32) &&& O_NONBLOCK_W32) = (flags &&& O_NONBLOCK_W32) ∧
    ((flags ||| 0x20000#32) &&& O_NOFOLLOW_W32) = (flags &&& O_NOFOLLOW_W32) := by
  have h1 : flags.getLsbD 6 = false := by
    have := congrArg (fun x => x.getLsbD 6) (bv32_and_eq_zero_of_disj h (mask := 1#32 <<< 6) (by decide))
    simpa using this
  have h2 : ((flags &&& 0x404000#32) == 0x404000#32) = false := by
    have hb : flags.getLsbD 14 = false := by
      have := congrArg (fun x => x.getLsbD 14) (bv32_and_eq_zero_of_disj h (mask := 0x4000#32) (by decide))
      simpa using this
    rw [beq_eq_false_iff_ne]; intro heq
    have := congrArg (fun x => x.getLsbD 14) heq
    rw [BitVec.getLsbD_and, hb, Bool.false_and] at this; exact absurd this (by decide)
  have h3 : (flags ||| 0x20000#32) &&& ~~~OPEN_AUX_MASK = 0#32 := by
    rw [bv32_or_and, h, show (0x20000#32 &&& ~~~OPEN_AUX_MASK) = 0#32 by decide]; rfl
  have h4 : checkOpenFlags (flags ||| 0x20000#32) = none := by
    have hknown := bv32_and_eq_zero_of_disj h3 (mask := ~~~(AsmCore.openatKnownMask arm64Abi)) (by decide)
    have hacc := bv32_and_eq_zero_of_disj h3 (mask := 3#32) (by decide)
    have hcreat := bv32_and_eq_zero_of_disj h3 (mask := O_CREAT_W32) (by decide)
    unfold checkOpenFlags AsmCore.checkOpenFlags
    simp only [hknown, hacc, hcreat, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, Bool.false_and]
    split <;> simp
  exact ⟨h1, h2, h3, h4, bv32_and_eq_zero_of_disj h3 (by decide),
    by rw [bv32_or_and, show (0x20000#32 &&& O_CLOEXEC_W32) = 0#32 by decide, BitVec.or_zero],
    by rw [bv32_or_and, show (0x20000#32 &&& O_NONBLOCK_W32) = 0#32 by decide, BitVec.or_zero],
    by rw [bv32_or_and, show (0x20000#32 &&& O_NOFOLLOW_W32) = 0#32 by decide, BitVec.or_zero]⟩

private theorem flags_wronly_props {flags : BitVec 32}
    (h : flags &&& ~~~OPEN_AUX_MASK = OPEN_WRONLY_CREAT_TRUNC_BASE) :
    flags.getLsbD 6 = true ∧
    (flags ||| 0x20000#32) &&& ~~~OPEN_AUX_MASK = OPEN_WRONLY_CREAT_TRUNC_BASE ∧
    ((flags ||| 0x20000#32) &&& O_CLOEXEC_W32) = (flags &&& O_CLOEXEC_W32) ∧
    ((flags ||| 0x20000#32) &&& O_NONBLOCK_W32) = (flags &&& O_NONBLOCK_W32) ∧
    ((flags ||| 0x20000#32) &&& O_NOFOLLOW_W32) = (flags &&& O_NOFOLLOW_W32) := by
  have h1 : flags.getLsbD 6 = true := by
    have hb := congrArg (fun x => x.getLsbD 6) h
    rw [BitVec.getLsbD_and, show (~~~OPEN_AUX_MASK).getLsbD 6 = true by decide, Bool.and_true,
      show OPEN_WRONLY_CREAT_TRUNC_BASE.getLsbD 6 = true by decide] at hb
    exact hb
  exact ⟨h1,
    by rw [bv32_or_and, h, show (0x20000#32 &&& ~~~OPEN_AUX_MASK) = 0#32 by decide, BitVec.or_zero],
    by rw [bv32_or_and, show (0x20000#32 &&& O_CLOEXEC_W32) = 0#32 by decide, BitVec.or_zero],
    by rw [bv32_or_and, show (0x20000#32 &&& O_NONBLOCK_W32) = 0#32 by decide, BitVec.or_zero],
    by rw [bv32_or_and, show (0x20000#32 &&& O_NOFOLLOW_W32) = 0#32 by decide, BitVec.or_zero]⟩

private theorem cloexec_bit19_eq (flags : BitVec 32) :
    ((flags &&& O_CLOEXEC_W32) != 0#32) = flags.getLsbD 19 := by
  change ((flags &&& 0x80000#32) != 0#32) = flags.getLsbD 19; bv_solve

private theorem open_runtime_code_pl {pl : LinkPlacement} {ctx : SepProp}
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    (ctx ⊢ muslOpenCode (pullPlacement0 pl retagOpenId id)) ∧
    muslOpenPlacementOk (pullPlacement0 pl retagOpenId id) :=
  ⟨Entails.trans (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel))
      (CodeAtomLoaded.retag0 (real := openAtom)),
    by simpa [pullPlacement0, retagOpenId] using hpl.sym_open,
    by simpa [pullPlacement0, retagOpenId] using hpl.ven_open_sccp,
    by simpa [pullPlacement0, retagOpenId] using hpl.ven_open_ret⟩

private theorem reaches_unpack_stdioOpenTok {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ rem : List (BitVec 8), Reaches onExit pc (stdinStream rem ∗ P) post) :
    Reaches onExit pc (stdioOpenTok ∗ P) post := by
  unfold stdioOpenTok; rw [AtomSep.sepExists_sepConj_left]; exact AtomSep.Reaches.exists_left hk

private theorem reaches_unpack_openatCap {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ rem : List (BitVec 8), Reaches onExit pc (stdinStream rem ∗ fdCredit 1 ∗ P) post) :
    Reaches onExit pc (openatCap ∗ P) post := by
  unfold openatCap
  exact Reaches.mono_pre (by sep_perm)
    (reaches_unpack_stdioOpenTok fun rem => Reaches.mono_pre (by sep_perm) (hk rem))

private theorem with_ctx_svc_word {onExit : ProcessOutcome → Prop}
    (atom : CodeAtom) {pl : LinkPlacement} (off : Nat) {ctx rest : SepProp} {post : BitVec 64 → SepProp}
    (hatom : ctx ⊢ CodeAtomLoaded atom pl)
    (hk : (ctx ⊢ codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (leBytes32 svc0InstrWord)) →
      (pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0 →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ rest) post)
    (hoff_align : off % 4 = 0 := by decide) (hoff_bound : off + 4 ≤ atom.bytes.length := by decide +kernel)
    (hnone : relocSiteAt atom.relocs off = none := by decide +kernel)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hw : word32OfBytesLE atom.bytes off = svc0InstrWord := by decide +kernel) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ rest) post := by
  have hw0 := codeAtomLoaded_word_noReloc (atom := atom) (pl := pl) hoff_align hoff_bound hnone halign_atom
  exact Reaches.assert_pure
    (Entails.trans (sepConj_elim_left ctx rest) (Entails.trans hatom (Entails.trans hw0 (sepConj_elim_left _ _))))
    (hk (by rw [← hw]; exact Entails.trans hatom (Entails.trans hw0 (sepConj_elim_right _ _))))

private theorem step_fcntl_setfd_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx sb rest : SepProp} [SepPersistent ctx] {rb : MachineRegs} {fd : BitVec 64} {desc : FdEntry}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord)) (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FCNTL) (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_pos : 0 < fd.toNat) (hfd_lt : fd.toNat < 2 ^ 31)
    (hcmd : rb.x1.truncate 32 = F_SETFD_W32) (hkind : desc.kind = .localFile ∨ desc.kind = .localDir)
    (hcont : Reaches onExit (pc + 4#64)
      (ctx ∗ regsOwn { rb with x0 := 0#64 } ∗ sb ∗
       fdOwn fd .full { desc with cloexec := (rb.x2 &&& 1#64) != 0#64 } ∗ rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ sb ∗ fdOwn fd .full desc ∗ rest) post :=
  Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ fdOwn fd .full desc ∗ (sb ∗ rest)) (by sep_perm)
    (Reaches.step_sys_fcntl_setfd_in_ctx hcode halign hnr hfd hfd_pos hfd_lt hcmd hkind
      (Reaches.mono_pre (by sep_perm) hcont))

private theorem fd_nat_props {fd : Nat} (h3 : 3 ≤ fd) (hmax : fd < FsState.maxOpenFds) :
    (BitVec.ofNat 64 fd).toNat = fd ∧
    (BitVec.ofNat 64 fd).getLsbD 31 = false ∧
    ((BitVec.ofNat 64 fd).truncate 32).zeroExtend 64 = BitVec.ofNat 64 fd ∧
    (BitVec.ofNat 64 fd &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      0#64 &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) = BitVec.ofNat 64 fd ∧
    BitVec.ofNat 64 fd < syscallErrThreshold := by
  have hLt : fd < 1024 := hmax
  have hBv : BitVec.ofNat 64 fd < 1024#64 := by rw [BitVec.lt_def]; simp; omega
  have hMask : BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) = 0xffffffff#64 := by decide
  refine ⟨by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; omega, by bv_solve, by bv_solve,
    by rw [hMask]; bv_solve,
    VerifiedLibraries.MuslRust.Interactive.ofNat_lt_syscallErrThreshold (by change fd ≤ 0x7ffff000; omega)⟩

/-! ## 3. `open` (`ENOENT`) -/

public section

/-- `open(path, O_RDONLY [| O_CLOEXEC ...], mode)` on a missing path (`ENOENT`) in
`RuntimeLoadedCtx` (via `VerifiedLibraries.MuslRust.musl_open_sym_ok`). -/
theorem musl_open_enoent_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (pathPtr : BitVec 64) (dqFs dqPath : Dfrac) (tree : FsTree) (pathBytes : List (BitVec 8))
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "open") ctx
      (muslOpenEnoentSpec pathPtr dqFs dqPath tree pathBytes) := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [muslOpenEnoentSpec]
  refine Reaches.mono_pre (P' :=
    ⌜rb.x0 = pathPtr ∧ rb.x1.truncate 32 &&& ~~~OPEN_AUX_MASK = 0#32 ∧
      0#8 ∉ pathBytes ∧ pathBytes.length < PATH_MAX ∧
      ValidRelFilePath (cStringOfBytes pathBytes) ∧
      tree.entries (normalizePath (cStringOfBytes pathBytes)) = none ∧
      fsResolveTargetIno? (resolveAtPath (FsState.ofTree tree) AT_FDCWD_W32
        (cStringOfBytes pathBytes)
        (followLast := !((rb.x1.truncate 32 &&& O_NOFOLLOW_W32) != 0#32))) = some none⌝ ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ ptsTo pathPtr dqPath (pathBytes ++ [0#8]) ∗ ErrnoOwn))
    (by sep_perm) ?_
  apply AtomSep.Reaches.pure_left
  rintro ⟨hx0, hflags, hnul, hplen, hpath, hmiss, hres⟩
  let flags32 := rb.x1.truncate 32
  let mode32 := rb.x2.truncate 32
  let res : SepProp := openatCap ∗ fsTreeOwn dqFs tree ∗ ptsTo pathPtr dqPath (pathBytes ++ [0#8])
  let pl' := pullPlacement0 pl retagOpenId id
  obtain ⟨hOpenCode, hOpenPl⟩ := open_runtime_code_pl hpl hctx
  have hprops := flags_rdonly_props hflags
  have hCp : AbiCallOk onExit (pl'.symAddr "__syscall_cp") ctx
      (sccpOpenSpec 0 pathPtr flags32 mode32 res (-2#64) res) := by
    have hCp0 := syscall_cp_generic_sym_ok (onExit := onExit) (pl := pl)
      (P := fun rbCp =>
        ⌜rbCp.x0 = 56#64 ∧ rbCp.x1 = -100#64 ∧ rbCp.x2 = pathPtr ∧
          rbCp.x3 = BitVec.signExtend 64 (flags32 ||| 0x20000#32) ∧
          rbCp.x4 = muslOpenModeArg flags32 mode32 ∧ rbCp.x5 = 0#64 ∧ rbCp.x6 = 0#64⌝ ∗ res)
      (Q := fun _ ret => ⌜ret = -2#64⌝ ∗ res)
      (sccp_placement hpl)
      (fun pc rbCp rSvc hAlign hx8 hx0s hx1s hx2s _ _ _ => by
        refine Reaches.mono_pre (P' :=
          ⌜rbCp.x0 = 56#64 ∧ rbCp.x1 = -100#64 ∧ rbCp.x2 = pathPtr ∧
            rbCp.x3 = BitVec.signExtend 64 (flags32 ||| 0x20000#32) ∧
            rbCp.x4 = muslOpenModeArg flags32 mode32 ∧ rbCp.x5 = 0#64 ∧ rbCp.x6 = 0#64⌝ ∗
          (openatCap ∗ codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rSvc ∗
            fsTreeOwn dqFs tree ∗ ptsTo pathPtr dqPath (pathBytes ++ [0#8]))) (by dsimp only [res]; sep_perm) ?_
        apply AtomSep.Reaches.pure_left
        rintro ⟨hr0, hr1, hr2, hr3, _, _, _⟩
        refine reaches_unpack_openatCap fun rem => ?_
        have hfl32 : rSvc.x2.truncate 32 = flags32 ||| 0x20000#32 := by rw [hx2s, hr3]; bv_solve_fast
        have hnofol : arm64Abi.oNofollow.truncate 32 = O_NOFOLLOW_W32 := by decide
        have hstep := AtomSep.Reaches.step_sys_openat_enoent (onExit := onExit)
          (dqFs := dqFs) (dqPath := dqPath) (tree := tree) (pathBytes := pathBytes) (rem := rem)
          hAlign (by rw [hx8, hr0]; rfl) (by rw [hx0s, hr1]; decide)
          (by rw [hfl32]; exact hprops.2.2.2.1) (by rw [hfl32]; exact hprops.2.2.2.2.1)
          hnul hplen hpath hmiss (by rw [hfl32, hnofol, hprops.2.2.2.2.2.2.2]; exact hres)
        refine Reaches.mono_pre (by rw [hx1s, hr2]; sep_perm) (Reaches.mono_post (fun _ => ?_) hstep)
        refine sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ (-2#64)))
        rw [hx1s, hr2]; dsimp only [res]
        refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left rfl (Entails.refl _)))
        have hcap' : stdinStream rem ∗ fdCredit 1 ⊢ openatCap := Entails.trans (by sep_perm) (openatCap_intro rem)
        sep_cancel; exact hcap')
    simpa [pl', pullPlacement0, sccpOpenSpec] using AbiCallOk.mono_ctx (sccp_ctx_from_runtime hctx) hCp0
  have hRet : AbiCallOk onExit (pl'.symAddr "__syscall_ret") ctx syscallRetSpec := by
    have hRetCtx : ctx ⊢ CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl :=
      Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
    simpa [pl', pullPlacement0] using AbiCallOk.mono_ctx hRetCtx
      (syscall_ret_sym_full_ok (onExit := onExit) (pl := pl)
        hpl.sym_syscall_ret hpl.sym_errno_location hpl.ven_syscall_ret_errno)
  have hOk := musl_open_sym_ok (onExit := onExit) (pl := pl') (ctx := ctx)
    0 pathPtr flags32 mode32 res (-2#64) res none hOpenPl hOpenCode hCp hRet
  simp only [pl', pullPlacement0] at hOk
  rw [AbiCallOk.def_iff] at hOk
  refine Reaches.mono_pre ?_ (Reaches.mono_post (fun _ => ?_) (hOk rb cap hsp hcap))
  · dsimp only [muslOpenSpec, res]
    refine Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left ⟨hx0, rfl, rfl, fun h => by simp at h⟩ (by sep_perm)))))
  · dsimp only [muslOpenSpec, res]
    refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
    rw [show muslOpenRetVal (-2#64) = -1#64 by decide]; sep_perm

end -- public section

/-! ## 4. `ErrnoOwn`-Free Success-Path `open` Helper -/

private theorem musl_open_ok_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (path : BitVec 64) (flags32 mode32 : BitVec 32)
    (preSys : SepProp) (desc : FdEntry) (postRest : Nat → SepProp)
    (htmp : flags32.getLsbD 6 = false → ((flags32 &&& 0x404000#32) == 0x404000#32) = false)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir)
    (hclo : flags32.getLsbD 19 = true → desc.cloexec = true)
    (hpl : muslOpenPlacementOk pl)
    (hcode : ctx ⊢ muslOpenCode pl)
    (hcp : AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      { stackNeed := 0
        pre := fun rb =>
          ⌜rb.x0 = 56#64 ∧ rb.x1 = -100#64 ∧ rb.x2 = path ∧
            rb.x3 = BitVec.signExtend 64 (flags32 ||| 0x20000#32) ∧
            rb.x4 = muslOpenModeArg flags32 mode32 ∧ rb.x5 = 0#64 ∧ rb.x6 = 0#64⌝ ∗ preSys
        post := fun _ rb' =>
          ∃ₛ fd : Nat, ⌜3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ rb'.x0 = BitVec.ofNat 64 fd⌝ ∗
            fdOwn (BitVec.ofNat 64 fd) .full desc ∗ postRest fd })
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec) :
    AbiCallOk onExit (pl.symAddr "open") ctx
      { stackNeed := 112
        pre := fun rb =>
          ⌜rb.x0 = path ∧ rb.x1.truncate 32 = flags32 ∧ rb.x2.truncate 32 = mode32⌝ ∗ preSys
        post := fun _ rb' =>
          ∃ₛ fd : Nat, ⌜3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ rb'.x0 = BitVec.ofNat 64 fd⌝ ∗
            fdOwn (BitVec.ofNat 64 fd) .full desc ∗ postRest fd } := by
  obtain ⟨hsym, hven64, hven8c⟩ := hpl
  unfold muslOpenCode at hcode
  rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only
  refine Reaches.mono_pre (P' :=
    ⌜rb0.x0 = path ∧ rb0.x1.truncate 32 = flags32 ∧ rb0.x2.truncate 32 = mode32⌝ ∗
    (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 112 ∗ preSys)) (by sep_perm) ?_
  apply AtomSep.Reaches.pure_left
  rintro ⟨hx0, hx1, hx2⟩
  have h19Eq :
      BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x1))) =
      BitVec.zeroExtend 64 flags32 := by rw [hx1]; bv_solve_fast
  have hx3Eq :
      (BitVec.zeroExtend 64 (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
              BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x1))) ||| 562949953552384#64)) &&&
          BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
        (if (BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.truncate 32
                (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                  BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x1))) |||
                562949953552384#64)).getLsbD 31 = true
          then 18446744073709551615#64 else 0#64) &&&
          ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) =
      BitVec.signExtend 64 (flags32 ||| 0x20000#32) := by
    rw [show BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) = 0xffffffff#64 by decide, hx1]; bv_solve
  have hModeRead :
      BitVec.zeroExtend 64 (word32OfBytesLE (AtomSep.Pure.readSlice (leBytes64 rb0.x2) 0 4) 0) =
      mode32.zeroExtend 64 := by
    rw [← hx2]
    simp only [leBytes64, AtomSep.Pure.readSlice, word32OfBytesLE, List.drop, List.take,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    bv_solve
  have hDescClo : flags32.getLsbD 19 = true → { desc with cloexec := true } = desc := fun h19 => by
    cases desc; dsimp only at hclo; simp [hclo h19]
  sym_stack_alloc 80
  sym_steps 40
  sym_branch
  · -- O_CREAT set (bit 6 = true)
    sym_steps 40
    have hbit6 : flags32.getLsbD 6 = true := by rw [h19Eq] at hbr; simpa using hbr
    have hModeEq : muslOpenModeArg flags32 mode32 = mode32.zeroExtend 64 := by
      unfold muslOpenModeArg; simp only [hbit6, Bool.true_or, ↓reduceIte]
    sym_call hcp; sym_open_inv as ⟨fd⟩
    apply Reaches.assert_pure (φ := 3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ rb_ret.x0 = BitVec.ofNat 64 fd) (by sep_frame)
    rintro ⟨hfd3, hfdMax, hrx0⟩
    have ⟨hfdNat, hfd31, hfdZe, hfdSxtw, hfdErr⟩ := fd_nat_props hfd3 hfdMax
    rw [hrx0, h19Eq]; sym_steps 20; sym_branch
    · sym_steps 20; rw [hfdSxtw]
      sym_call hret
      apply Reaches.assert_pure (φ := rb_ret.x0 = BitVec.ofNat 64 fd) (by sep_frame); intro hretX0
      sym_steps 10; sym_stack_free; sym_ret; sym_pack_post [fd]
    · sym_steps 20; rw [hfdSxtw]
      have hb19 : flags32.getLsbD 19 = true := by
        have : (BitVec.zeroExtend 64 flags32).getLsbD 19 = true := by simpa using hbr
        simpa using this
      refine with_ctx_svc_word VerifiedLibraries.MuslRust.openAtom 0x84 hcode fun hsvc halign => ?_
      refine step_fcntl_setfd_4th hsvc halign rfl hfdZe (by rw [hfdNat]; omega)
        (by rw [hfdNat]; change fd < 1024 at hfdMax; omega) rfl hkind ?_
      rw [show (pl.atomAddr VerifiedLibraries.MuslRust.openAtom.id + 132#64) + 4#64 =
          pl.atomAddr VerifiedLibraries.MuslRust.openAtom.id + 136#64 by bv_solve_fast]
      sym_steps 5; sym_call hret
      apply Reaches.assert_pure (φ := rb_ret.x0 = BitVec.ofNat 64 fd) (by sep_frame); intro hretX0
      sym_steps 10; sym_stack_free; sym_ret
      have h11 : (((1#64 : BitVec 64) &&& 1#64) != 0#64) = true := rfl
      rw [h11, hDescClo hb19]; sym_pack_post [fd]
  · -- O_CREAT clear (bit 6 = false)
    sym_steps 40
    have hbit6 : flags32.getLsbD 6 = false := by rw [h19Eq] at hbr; simpa using hbr
    sym_branch
    · -- O_TMPFILE clear
      sym_steps 40
      have hModeEq : muslOpenModeArg flags32 mode32 = 0#64 := by
        unfold muslOpenModeArg; simp only [hbit6, htmp hbit6, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      sym_call hcp; sym_open_inv as ⟨fd⟩
      apply Reaches.assert_pure (φ := 3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ rb_ret.x0 = BitVec.ofNat 64 fd) (by sep_frame)
      rintro ⟨hfd3, hfdMax, hrx0⟩
      have ⟨hfdNat, hfd31, hfdZe, hfdSxtw, hfdErr⟩ := fd_nat_props hfd3 hfdMax
      rw [hrx0, h19Eq]; sym_steps 20; sym_branch
      · sym_steps 20; rw [hfdSxtw]
        sym_call hret
        apply Reaches.assert_pure (φ := rb_ret.x0 = BitVec.ofNat 64 fd) (by sep_frame); intro hretX0
        sym_steps 10; sym_stack_free; sym_ret; sym_pack_post [fd]
      · sym_steps 20; rw [hfdSxtw]
        have hb19 : flags32.getLsbD 19 = true := by
          have : (BitVec.zeroExtend 64 flags32).getLsbD 19 = true := by simpa using hbr
          simpa using this
        refine with_ctx_svc_word VerifiedLibraries.MuslRust.openAtom 0x84 hcode fun hsvc halign => ?_
        refine step_fcntl_setfd_4th hsvc halign rfl hfdZe (by rw [hfdNat]; omega)
          (by rw [hfdNat]; change fd < 1024 at hfdMax; omega) rfl hkind ?_
        rw [show (pl.atomAddr VerifiedLibraries.MuslRust.openAtom.id + 132#64) + 4#64 =
            pl.atomAddr VerifiedLibraries.MuslRust.openAtom.id + 136#64 by bv_solve_fast]
        sym_steps 5; sym_call hret
        apply Reaches.assert_pure (φ := rb_ret.x0 = BitVec.ofNat 64 fd) (by sep_frame); intro hretX0
        sym_steps 10; sym_stack_free; sym_ret
        have h11 : (((1#64 : BitVec 64) &&& 1#64) != 0#64) = true := rfl
        rw [h11, hDescClo hb19]; sym_pack_post [fd]
    · -- O_TMPFILE set: ruled out by `htmp`
      exfalso
      have htmpTrue : ((flags32 &&& 0x404000#32) == 0x404000#32) = true := by rw [hx1] at hbr; bv_solve
      exact Bool.false_ne_true ((htmp hbit6).symm.trans htmpTrue)

private theorem open_ok_runtime_run {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (rb0 : MachineRegs) (cap : Nat) (hsp : rb0.sp.toNat % 16 = 0) (hcap : 112 ≤ cap)
    (pathPtr : BitVec 64) (hx0 : rb0.x0 = pathPtr)
    (preRes postRes : SepProp) [SepNoTpidr preRes] [SepNoTpidr postRes] (desc : FdEntry)
    (htmp : (rb0.x1.truncate 32).getLsbD 6 = false →
      (((rb0.x1.truncate 32) &&& 0x404000#32) == 0x404000#32) = false)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir)
    (hclo : (rb0.x1.truncate 32).getLsbD 19 = true → desc.cloexec = true)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hSvc : ∀ (pc : BitVec 64) (rSvc : MachineRegs),
      pc.toNat % 4 = 0 → rSvc.x8 = SYS_OPENAT → rSvc.x0.truncate 32 = AT_FDCWD_W32 →
      rSvc.x1 = pathPtr → rSvc.x2.truncate 32 = (rb0.x1.truncate 32 ||| 0x20000#32) →
      rSvc.x3 = muslOpenModeArg (rb0.x1.truncate 32) (rb0.x2.truncate 32) →
      Reaches onExit pc (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rSvc ∗ preRes)
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ ∃ₛ ret : BitVec 64,
          regsOwn { rSvc with x0 := ret } ∗
          ∃ₛ fd : Nat, ⌜3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ ret = BitVec.ofNat 64 fd⌝ ∗
            fdOwn (BitVec.ofNat 64 fd) .full desc ∗ postRes)) :
    Reaches onExit (pl.symAddr "open")
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ preRes)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
        ∃ₛ fd : Nat, ⌜3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ rb'.x0 = BitVec.ofNat 64 fd⌝ ∗
          fdOwn (BitVec.ofNat 64 fd) .full desc ∗ postRes) := by
  let flags32 := rb0.x1.truncate 32
  let mode32 := rb0.x2.truncate 32
  let pl' := pullPlacement0 pl retagOpenId id
  obtain ⟨hOpenCode, hOpenPl⟩ := open_runtime_code_pl hpl hctx
  have hCp : AbiCallOk onExit (pl'.symAddr "__syscall_cp") ctx
      { stackNeed := 0
        pre := fun rb =>
          ⌜rb.x0 = 56#64 ∧ rb.x1 = -100#64 ∧ rb.x2 = pathPtr ∧
            rb.x3 = BitVec.signExtend 64 (flags32 ||| 0x20000#32) ∧
            rb.x4 = muslOpenModeArg flags32 mode32 ∧ rb.x5 = 0#64 ∧ rb.x6 = 0#64⌝ ∗ preRes
        post := fun _ rb' =>
          ∃ₛ fd : Nat, ⌜3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ rb'.x0 = BitVec.ofNat 64 fd⌝ ∗
            fdOwn (BitVec.ofNat 64 fd) .full desc ∗ postRes } := by
    have hCp0 := syscall_cp_generic_sym_ok (onExit := onExit) (pl := pl)
      (P := fun rb =>
        ⌜rb.x0 = 56#64 ∧ rb.x1 = -100#64 ∧ rb.x2 = pathPtr ∧
          rb.x3 = BitVec.signExtend 64 (flags32 ||| 0x20000#32) ∧
          rb.x4 = muslOpenModeArg flags32 mode32 ∧ rb.x5 = 0#64 ∧ rb.x6 = 0#64⌝ ∗ preRes)
      (Q := fun _ ret =>
        ∃ₛ fd : Nat, ⌜3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ ret = BitVec.ofNat 64 fd⌝ ∗
          fdOwn (BitVec.ofNat 64 fd) .full desc ∗ postRes)
      (sccp_placement hpl)
      (fun pc rbCp rSvc hAlign hx8 hx0s hx1s hx2s hx3s _ _ => by
        refine Reaches.mono_pre (P' :=
          ⌜rbCp.x0 = 56#64 ∧ rbCp.x1 = -100#64 ∧ rbCp.x2 = pathPtr ∧
            rbCp.x3 = BitVec.signExtend 64 (flags32 ||| 0x20000#32) ∧
            rbCp.x4 = muslOpenModeArg flags32 mode32 ∧ rbCp.x5 = 0#64 ∧ rbCp.x6 = 0#64⌝ ∗
          (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rSvc ∗ preRes)) (by sep_perm) ?_
        apply AtomSep.Reaches.pure_left
        rintro ⟨hr0, hr1, hr2, hr3, hr4, _, _⟩
        exact hSvc pc rSvc hAlign (by rw [hx8, hr0]; rfl) (by rw [hx0s, hr1]; decide)
          (by rw [hx1s, hr2]) (by rw [hx2s, hr3]; bv_solve_fast) (by rw [hx3s, hr4]))
    simpa [pl', pullPlacement0] using AbiCallOk.mono_ctx (sccp_ctx_from_runtime hctx) hCp0
  have hRet : AbiCallOk onExit (pl'.symAddr "__syscall_ret") ctx syscallRetOkSpec := by
    simpa [pl', pullPlacement0] using AbiCallOk.mono_ctx
      (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel))
      (syscall_ret_sym_fast_ok (onExit := onExit) (pl := pl) hpl.sym_syscall_ret)
  have hOk := musl_open_ok_sym_ok (onExit := onExit) (pl := pl') (ctx := ctx)
    pathPtr flags32 mode32 preRes desc (fun _ => postRes) htmp hkind hclo hOpenPl hOpenCode hCp hRet
  simp only [pl', pullPlacement0] at hOk
  rw [AbiCallOk.def_iff] at hOk
  refine Reaches.mono_pre ?_ (Reaches.mono_post (fun _ => ?_) (hOk rb0 cap hsp hcap))
  · exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨hx0, rfl, rfl⟩ (Entails.refl _))))
  · refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepExists_elim fun fd => Entails.trans ?_ (sepExists_intro _ fd))))
    sep_perm

/-! ## 5. `open` (`O_RDONLY` & `O_WRONLY | O_CREAT | O_TRUNC`) -/

public section

/-- `open(path, O_RDONLY [| O_CLOEXEC ...], mode)` opening an existing regular file in
`RuntimeLoadedCtx`. -/
theorem musl_open_rdonly_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (pathPtr : BitVec 64) (dqFs dqPath : Dfrac) (tree : FsTree)
    (pathBytes content : List (BitVec 8))
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "open") ctx
      (muslOpenRdonlySpec pathPtr dqFs dqPath tree pathBytes content) := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [muslOpenRdonlySpec]
  refine Reaches.mono_pre (P' :=
    ⌜rb.x0 = pathPtr ∧ rb.x1.truncate 32 &&& ~~~OPEN_AUX_MASK = 0#32 ∧
      0#8 ∉ pathBytes ∧ pathBytes.length < PATH_MAX ∧
      ValidRelFilePath (cStringOfBytes pathBytes) ∧
      tree.entries (normalizePath (cStringOfBytes pathBytes)) = some (.file content) ∧
      fsResolveTargetIno? (resolveAtPath (FsState.ofTree tree) AT_FDCWD_W32
        (cStringOfBytes pathBytes)
        (followLast := !((rb.x1.truncate 32 &&& O_NOFOLLOW_W32) != 0#32))) =
        some (tree.lookupName (normalizePath (cStringOfBytes pathBytes))) ∧
      fsTreePathHasMode tree (normalizePath (cStringOfBytes pathBytes)) S_IRUSR = true⌝ ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ ptsTo pathPtr dqPath (pathBytes ++ [0#8])))
    (by sep_perm) ?_
  apply AtomSep.Reaches.pure_left
  rintro ⟨hx0, hflags, hnul, hplen, hpath, hfile, hres, hperm⟩
  let flags32 := rb.x1.truncate 32
  let desc : FdEntry :=
    { ino := (tree.lookupName (normalizePath (cStringOfBytes pathBytes))).getD 0,
      accMode := .rdonly, append := false,
      cloexec := (flags32 &&& O_CLOEXEC_W32) != 0#32,
      nonblock := (flags32 &&& O_NONBLOCK_W32) != 0#32, offset := 0 }
  have hprops := flags_rdonly_props hflags
  refine Reaches.mono_post (fun _ => by dsimp only [desc, flags32]; sep_perm)
    (open_ok_runtime_run rb cap hsp hcap pathPtr hx0
      (openatCap ∗ fsTreeOwn dqFs tree ∗ ptsTo pathPtr dqPath (pathBytes ++ [0#8]))
      (stdioOpenTok ∗ fsTreeOwn dqFs tree ∗ ptsTo pathPtr dqPath (pathBytes ++ [0#8]))
      desc (fun _ => hprops.2.1) (Or.inl rfl)
      (fun h19 => by dsimp only [desc]; rw [cloexec_bit19_eq]; exact h19)
      hpl hctx (fun pc rSvc hAlign hnr hdfd hx1s hfl32 _ => by
        refine Reaches.mono_pre (P' :=
          openatCap ∗ codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rSvc ∗
            fsTreeOwn dqFs tree ∗ ptsTo pathPtr dqPath (pathBytes ++ [0#8])) (by sep_perm) ?_
        refine reaches_unpack_openatCap fun rem => ?_
        have hnofol : arm64Abi.oNofollow.truncate 32 = O_NOFOLLOW_W32 := by decide
        have hstep := AtomSep.Reaches.step_sys_openat_rdonly (onExit := onExit)
          (dqFs := dqFs) (dqPath := dqPath) (tree := tree) (pathBytes := pathBytes)
          (rem := rem) (content := content)
          hAlign hnr hdfd (by rw [hfl32]; exact hprops.2.2.1) hnul hplen hpath hfile
          (by rw [hfl32, hnofol, hprops.2.2.2.2.2.2.2]; exact hres) hperm
        refine Reaches.mono_pre (by rw [hx1s]; sep_perm) (Reaches.mono_post (fun _ => ?_) hstep)
        refine sepConj_mono_right _ (sepExists_elim fun fd => ?_)
        refine Entails.trans (by sep_perm) ?_
        refine pure_sepConj_elim_left fun ⟨h3, hLt⟩ => ?_
        refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 fd))
        refine sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ fd))
        refine pure_sepConj_intro_left ⟨h3, hLt, rfl⟩ ?_
        rw [hx1s, hfl32, hprops.2.2.2.2.2.1, hprops.2.2.2.2.2.2.1]
        have htok : stdinStream rem ⊢ stdioOpenTok := stdioOpenTok_intro rem
        sep_cancel; exact htok))

/-- `open(path, O_WRONLY | O_CREAT | O_TRUNC [| O_CLOEXEC ...], mode)` creating or truncating a
relative regular file in `RuntimeLoadedCtx`. -/
theorem musl_open_wronly_creat_trunc_in_runtime_ctx {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (pathPtr : BitVec 64) (dqPath : Dfrac) (tree : FsTree)
    (pathBytes outBs errBs : List (BitVec 8))
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "open") ctx
      (muslOpenWronlyCreatTruncSpec pathPtr dqPath tree pathBytes outBs errBs) := by
  rw [AbiCallOk.def_iff]
  intro rb0 cap hsp hcap
  dsimp only [muslOpenWronlyCreatTruncSpec]
  refine Reaches.mono_pre (P' :=
    ⌜rb0.x0 = pathPtr ∧ rb0.x1.truncate 32 &&& ~~~OPEN_AUX_MASK = OPEN_WRONLY_CREAT_TRUNC_BASE ∧
      0#8 ∉ pathBytes ∧ pathBytes.length < PATH_MAX ∧
      ValidRelFilePath (cStringOfBytes pathBytes) ∧
      (∀ e, tree.entries (normalizePath (cStringOfBytes pathBytes)) = some e → e.kind = .regFile) ∧
      fsResolveParentTarget? (resolveAtPath (FsState.ofTree tree) AT_FDCWD_W32
        (cStringOfBytes pathBytes)
        (followLast := !((rb0.x1.truncate 32 &&& O_NOFOLLOW_W32) != 0#32))) =
        some (some (parentDir (normalizePath (cStringOfBytes pathBytes))),
              some (normalizePath (cStringOfBytes pathBytes)),
              tree.lookupName (normalizePath (cStringOfBytes pathBytes))) ∧
      (if (tree.lookupName (normalizePath (cStringOfBytes pathBytes))).isSome then
          fsTreePathHasMode tree (normalizePath (cStringOfBytes pathBytes)) S_IWUSR
        else fsTreePathHasMode tree (parentDir (normalizePath (cStringOfBytes pathBytes))) S_IWUSR) = true⌝ ∗
    (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗
      stdioOpenTok ∗ fdCredit (FsState.maxOpenFds - 3) ∗ stdoutStream outBs ∗
      stderrStream errBs ∗ fsTreeOwn .full tree ∗ ptsTo pathPtr dqPath (pathBytes ++ [0#8])))
    (by sep_perm) ?_
  apply AtomSep.Reaches.pure_left
  rintro ⟨hx0, hflags, hnul, hplen, hpath, hreg, hres, hperm⟩
  let flags32 := rb0.x1.truncate 32
  let mode32 := rb0.x2.truncate 32
  let normPath := normalizePath (cStringOfBytes pathBytes)
  let newMode : BitVec 16 := (rb0.x2.truncate 16 &&& S_IALLUGO) &&& ~~~0o022#16
  let ino := match tree.lookupName normPath with | some i => i | none => tree.nextIno
  let tree' := match tree.lookupName normPath with
    | some i => tree.updateInode i (fun inode => { inode with content := .file [] })
    | none => (tree.allocInode { mode := newMode, content := .file [] }).1.setName normPath (some tree.nextIno)
  let desc : FdEntry :=
    { ino := ino, accMode := .wronly, append := false,
      cloexec := (flags32 &&& O_CLOEXEC_W32) != 0#32,
      nonblock := (flags32 &&& O_NONBLOCK_W32) != 0#32, offset := 0 }
  let preRes : SepProp :=
    stdioOpenTok ∗ fdCredit (FsState.maxOpenFds - 3) ∗ stdoutStream outBs ∗
    stderrStream errBs ∗ fsTreeOwn .full tree ∗ ptsTo pathPtr dqPath (pathBytes ++ [0#8])
  let postRes : SepProp :=
    stdioOpenTok ∗ fdCredit (FsState.maxOpenFds - 4) ∗ stdoutStream outBs ∗
    stderrStream errBs ∗ fsTreeOwn .full tree' ∗ ptsTo pathPtr dqPath (pathBytes ++ [0#8])
  have hprops := flags_wronly_props hflags
  have hModeArg : muslOpenModeArg flags32 mode32 = mode32.zeroExtend 64 := by
    unfold muslOpenModeArg; dsimp only [flags32]; simp only [hprops.1, Bool.true_or, ↓reduceIte]
  refine Reaches.mono_post (fun _ => by dsimp only [desc, postRes, ino, tree', newMode, normPath, flags32]; sep_perm)
    (open_ok_runtime_run rb0 cap hsp hcap pathPtr hx0 preRes postRes desc
      (fun h6 => absurd hprops.1 (by rw [h6]; decide)) (Or.inl rfl)
      (fun h19 => by dsimp only [desc]; rw [cloexec_bit19_eq]; exact h19)
      hpl hctx (fun pc rSvc hAlign hnr hdfd hx1s hfl32 hx3s => by
        refine Reaches.mono_pre (P' :=
          stdioOpenTok ∗ codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rSvc ∗
            fdCredit (FsState.maxOpenFds - 3) ∗ stdoutStream outBs ∗ stderrStream errBs ∗
            fsTreeOwn .full tree ∗ ptsTo pathPtr dqPath (pathBytes ++ [0#8]))
          (by dsimp only [preRes]; sep_perm) ?_
        refine reaches_unpack_stdioOpenTok fun rem => ?_
        have hmode16 : rSvc.x3.truncate 16 = rb0.x2.truncate 16 := by
          rw [hx3s, hModeArg]; dsimp only [mode32]; bv_solve_fast
        have hnofol : arm64Abi.oNofollow.truncate 32 = O_NOFOLLOW_W32 := by decide
        have hstep := AtomSep.Reaches.step_sys_openat_wronly_creat_trunc (onExit := onExit)
          (dqPath := dqPath) (tree := tree) (pathBytes := pathBytes)
          (rem := rem) (outBs := outBs) (errBs := errBs)
          hAlign hnr hdfd (by rw [hfl32]; exact hprops.2.1) hnul hplen hpath hreg
          (by rw [hfl32, hnofol, hprops.2.2.2.2]; exact hres) hperm
        refine Reaches.mono_pre (by rw [hx1s]; sep_perm) (Reaches.mono_post (fun _ => ?_) hstep)
        refine sepConj_mono_right _ (sepExists_elim fun fd => ?_)
        refine Entails.trans (by sep_perm) ?_
        refine pure_sepConj_elim_left fun ⟨h3, hLt⟩ => ?_
        refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 fd))
        refine sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ fd))
        refine pure_sepConj_intro_left ⟨h3, hLt, rfl⟩ ?_
        rw [hx1s, hfl32, hprops.2.2.1, hprops.2.2.2.1, hmode16]
        dsimp only [desc, postRes, tree', ino, newMode, normPath]
        have htok : stdinStream rem ⊢ stdioOpenTok := stdioOpenTok_intro rem
        sep_cancel; exact htok))

end -- public section

end LibsignalBinary.Proofs.Runtime.FileIo
