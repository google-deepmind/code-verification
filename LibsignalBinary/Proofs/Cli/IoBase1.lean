/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import LibsignalBinary.Proofs.Runtime.Spec
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import

import ProofLib.Arm64.V4.Arm64AtomBridge
import ProofLib.Core.V4.Tactics
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.MuslRust.Proofs.V4.CcTable
import LibsignalBinary.Proofs.Common.V4ShallowCompat
import VerifiedLibraries.RustStd.Proofs.Alloc.DoReserveAlloc

/-!
# CLI Process I/O Base Proof Helpers (`LibsignalBinary.Proofs.Cli.IoBase1`)

Proof helpers backing `LibsignalBinary.Proofs.Cli.IoBase`:
1. Musl `open(path, O_RDONLY | O_CLOEXEC)` on a missing path (`musl_open_enoent_val_ok_aux`,
   exposing `ErrnoValOwn1 2#32`, using `VerifiedLibraries.MuslRust.Interactive.syscall_cp_generic_sym_ok`),
2. Musl `read` and `write` on open local file descriptors `3 ≤ fd < maxOpenFds`
   (`musl_read_file_sym_ok_aux`, `musl_write_file_sym_ok_aux`, delegating to
   `VerifiedLibraries.MuslRust.Interactive.{read_file_uninit_sym_ok, write_file_sym_ok}`),
3. Crate-local `RawVecInner<u8>::finish_grow` (`io_finish_grow_u8_fresh_atom_ok_aux`,
   `io_finish_grow_u8_realloc_atom_ok_aux`, delegating to
   `VerifiedLibraries.RustStd.{alloc_finish_grow_fresh_pool_atom_ok, alloc_finish_grow_realloc_pool_atom_ok}`
   via `AtomSep.ObjLink.{CodeAtomLoaded.retag0, pullPlacement0}`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.IoBase1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent SepNoTpidr Dfrac Entails MachineRegs Reaches
  CodeAtomLoaded ptsTo ptsToU32 ptsToUninit tpidrOwn emp codeAt regsOwn
  fdOwn fdCredit fsTreeOwn stdinStream svc0InstrWord
  ValidRelFilePath cStringOfBytes fsResolveTargetIno? spliceFileWrite
  pure_intro pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_elim sepExists_intro
)
open AtomSep.ObjLink (AtomId LinkPlacement pullPlacement0)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open VerifiedLibraries.MuslRust (
  readAtom writeAtom syscall_cpAtom syscall_cp_cAtom syscall_retAtom errno_locationAtom
  ErrnoOwn syscallRetErrValSpec syscall_ret_err_val_sym_ok
)
open VerifiedLibraries.MuslRust.Interactive (
  SyscallCpPlacement syscallCpCtx syscall_cp_generic_sym_ok
  ReadPlacement readCtx read_file_uninit_sym_ok
  WritePlacement writeCtx write_file_sym_ok
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.RustStd (
  rustAllocSym rustReallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rdlAllocSpec rdlReallocGrowSpec
  rustAllocPoolSpec rustReallocPoolSpec
  allocFinishGrowFreshPoolSpec allocFinishGrowReallocPoolSpec
  alloc_finish_grow_fresh_pool_atom_ok alloc_finish_grow_realloc_pool_atom_ok
)
open LibsignalBinary.Generated.Runtime (openAtom)
open LibsignalBinary.Proofs.Runtime.Defs (
  finishGrowU8FreshSpec finishGrowU8ReallocSpec openatCap stdioOpenTok openatCap_intro
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Generated.Cli (
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs4gLz47EVBAN_16libsignal_cli_ioAtom
)

/-! ## 1. Public Contracts & Helpers -/

abbrev ioFinishGrowAtom :=
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs4gLz47EVBAN_16libsignal_cli_ioAtom

@[expose] def ErrnoValOwn1 (val : BitVec 32) : SepProp :=
  ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full val

@[expose] def errnoLocationPtrSpec1 (tp : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ rb' => ⌜rb'.x0 = tp - 0xa4#64⌝

@[expose] def muslOpenEnoentValSpec1 (pathPtr : BitVec 64) (dqFs dqPath : Dfrac)
    (tree : FsTree) (pathBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 112
  pre := fun rb =>
    ⌜rb.x0 = pathPtr ∧
      rb.x1.truncate 32 = O_CLOEXEC_W32 ∧
      0#8 ∉ pathBytes ∧
      pathBytes.length < PATH_MAX ∧
      ValidRelFilePath (cStringOfBytes pathBytes) ∧
      tree.entries (normalizePath (cStringOfBytes pathBytes)) = none ∧
      fsResolveTargetIno? (resolveAtPath (FsState.ofTree tree) AT_FDCWD_W32
        (cStringOfBytes pathBytes) (followLast := true)) = some none⌝ ∗
    openatCap ∗
    fsTreeOwn dqFs tree ∗
    ptsTo pathPtr dqPath (pathBytes ++ [0#8]) ∗
    ErrnoOwn
  post := fun _ rb' =>
    ⌜rb'.x0 = -1#64⌝ ∗
    openatCap ∗
    fsTreeOwn dqFs tree ∗
    ptsTo pathPtr dqPath (pathBytes ++ [0#8]) ∗
    ErrnoValOwn1 2#32

@[expose] def muslReadFileSpec1 (fd : BitVec 64) (dqFs : Dfrac) (desc : FdEntry)
    (tree : FsTree) (content : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜(rb.x0.truncate 32).slt 0#32 = false ∧
      (rb.x0.truncate 32).zeroExtend 64 = fd ∧
      3 ≤ fd.toNat ∧
      fd.toNat < FsState.maxOpenFds ∧
      desc.kind = .localFile ∧
      desc.accMode.canRead = true ∧
      (tree.inodes desc.ino).map (·.content) = some (.file content) ∧
      desc.offset + rb.x2.toNat ≤ MAX_LFS_FILESIZE ∧
      rb.x2.toNat ≤ MAX_RW_COUNT ∧
      (rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT)⌝ ∗
    fdOwn fd .full desc ∗
    fsTreeOwn dqFs tree ∗
    ptsToUninit rb.x1 rb.x2.toNat
  post := fun rb rb' =>
    let chunk := (content.drop desc.offset).take rb.x2.toNat
    ⌜rb'.x0 = BitVec.ofNat 64 chunk.length⌝ ∗
    fdOwn fd .full { desc with offset := desc.offset + chunk.length } ∗
    fsTreeOwn dqFs tree ∗
    ptsTo rb.x1 .full chunk ∗
    ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)

@[expose] def muslWriteFileSpec1 (fd : BitVec 64) (dqBuf : Dfrac) (desc : FdEntry)
    (tree : FsTree) (content writeBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜(rb.x0.truncate 32).slt 0#32 = false ∧
      (rb.x0.truncate 32).zeroExtend 64 = fd ∧
      3 ≤ fd.toNat ∧
      fd.toNat < FsState.maxOpenFds ∧
      desc.kind = .localFile ∧
      desc.accMode.canWrite = true ∧
      desc.append = false ∧
      (tree.inodes desc.ino).map (·.content) = some (.file content) ∧
      (∀ p, tree.pathOf desc.ino = some p → p.isEmpty = false ∧ tree.lookupName p = some desc.ino) ∧
      writeBytes.length = rb.x2.toNat ∧
      desc.offset + writeBytes.length ≤ FS_SAFE_MAX_FILESIZE ∧
      writeBytes.length ≤ MAX_RW_COUNT ∧
      (writeBytes = [] → rb.x1.toNat ≤ USER_VA_LIMIT)⌝ ∗
    fdOwn fd .full desc ∗
    fsTreeOwn .full tree ∗
    ptsTo rb.x1 dqBuf writeBytes
  post := fun rb rb' =>
    let newContent := spliceFileWrite content desc.offset writeBytes
    ⌜rb'.x0 = rb.x2⌝ ∗
    fdOwn fd .full { desc with offset := desc.offset + writeBytes.length } ∗
    fsTreeOwn .full (tree.updateInode desc.ino (fun inode => { inode with content := .file newContent })) ∗
    ptsTo rb.x1 dqBuf writeBytes

@[local simp]
theorem readSlice_zero_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl

@[local simp]
theorem readSlice_zero_leBytes64_pair_append (a b : BitVec 64) (rest : List (BitVec 8)) :
    AtomSep.Pure.readSlice (leBytes64 a ++ (leBytes64 b ++ rest)) 0 16 =
      leBytes64 a ++ leBytes64 b := rfl

theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

/-! ## 2. Musl `open` (`ENOENT` with concrete `ErrnoValOwn1 2#32`) -/

open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.Tactics ProofLib.Arm64.V4
open VerifiedLibraries.MuslRust.V4 (
  cc1_1 cc7_1 callConvToCallSig?_cc1_1 callConvToCallSig?_cc7_1
)
open LibsignalBinary.Proofs.Common.V4ShallowCompat (
  abiCallOk_of_v4_noTpidr fnSpecAt_of_abiCallOk_v4
)

private def syscallRetEnoentSpec : AbiSpec where
  stackNeed := 32
  pre := fun rb => ⌜rb.x0 = -ENOENT⌝ ∗ ErrnoOwn
  post := fun _ rb' => ⌜rb'.x0 = -1#64⌝ ∗ ErrnoValOwn1 2#32

private theorem syscall_ret_enoent_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetEnoentSpec := by
  have hcode : ctx ⊢ CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [syscallRetEnoentSpec] at hcap ⊢
  unfold ErrnoOwn
  refine Reaches.mono_pre
    (P' := (∃ₛ tp : BitVec 64, ∃ₛ oldErr : BitVec 32,
        tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErr) ∗
      (ctx ∗ regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗ ⌜rb.x0 = -ENOENT⌝))
    (by sep_perm) ?_
  rw [AtomSep.sepExists_sepConj_left]
  refine Reaches.exists_left fun tp => ?_
  rw [AtomSep.sepExists_sepConj_left]
  refine Reaches.exists_left fun oldErr => ?_
  have hbase := AbiCallOk.mono_ctx hcode
    (syscall_ret_err_val_sym_ok (onExit := onExit) tp 2 oldErr
      hpl.sym_syscall_ret hpl.sym_errno_location hpl.ven_syscall_ret_errno)
  rw [AbiCallOk.def_iff] at hbase
  have hreach := hbase rb cap hsp hcap
  dsimp only [syscallRetErrValSpec] at hreach
  refine Reaches.conseq ?_ (fun pc' => ?_) hreach
  · refine Entails.trans (by sep_perm : _ ⊢ ⌜rb.x0 = -ENOENT⌝ ∗
        (ctx ∗ regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗
          tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErr))
      (pure_sepConj_elim_left fun hx0 => ?_)
    have hpre : 1 ≤ 2 ∧ 2 ≤ 4095 ∧ rb.x0 = -BitVec.ofNat 64 2 := ⟨by decide, by decide, hx0⟩
    refine Entails.trans (by sep_perm : _ ⊢ (ctx ∗ regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗
        tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErr) ∗ emp) ?_
    refine Entails.trans (sepConj_mono_right _ (pure_intro hpre)) ?_
    sep_perm
  · refine sepConj_mono_right _ (sepExists_elim fun rb' => ?_)
    refine Entails.trans ?_ (sepExists_intro _ rb')
    refine Entails.trans
      (Q := (⌜AtomSep.CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ AtomSep.StackBelow rb.sp cap ∗
        ⌜rb'.x0 = -1#64⌝) ∗ (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 2#32))
      (by sep_perm) ?_
    refine Entails.trans (sepConj_mono_right _
      (sepExists_intro (fun tp' => tpidrOwn .discarded tp' ∗ ptsToU32 (tp' - 0xa4#64) .full 2#32) tp)) ?_
    unfold ErrnoValOwn1
    sep_perm

private def sccpOpenatEnoentPre (pathPtr : BitVec 64) (dqFs dqPath : Dfrac)
    (tree : FsTree) (pathBytes : List (BitVec 8))
    (nr dfd path flags _ _ _ : BitVec 64) : SepProp :=
  ⌜nr = SYS_OPENAT ∧
    dfd.truncate 32 = AT_FDCWD_W32 ∧
    path = pathPtr ∧
    checkOpenFlags (flags.truncate 32) = none ∧
    flags.truncate 32 &&& O_CREAT_W32 = 0#32 ∧
    0#8 ∉ pathBytes ∧
    pathBytes.length < PATH_MAX ∧
    ValidRelFilePath (cStringOfBytes pathBytes) ∧
    tree.entries (normalizePath (cStringOfBytes pathBytes)) = none ∧
    fsResolveTargetIno? (resolveAtPath (FsState.ofTree tree) AT_FDCWD_W32
      (cStringOfBytes pathBytes)
      (followLast := !((flags.truncate 32 &&& Arm64.arm64Abi.oNofollow.truncate 32) != 0#32))) =
      some none⌝ ∗
  openatCap ∗
  fsTreeOwn dqFs tree ∗
  ptsTo pathPtr dqPath (pathBytes ++ [0#8])

private def sccpOpenatEnoentPost (pathPtr : BitVec 64) (dqFs dqPath : Dfrac)
    (tree : FsTree) (pathBytes : List (BitVec 8))
    (_ _ _ _ _ _ _ r : BitVec 64) : SepProp :=
  ⌜r = -ENOENT⌝ ∗
  openatCap ∗
  fsTreeOwn dqFs tree ∗
  ptsTo pathPtr dqPath (pathBytes ++ [0#8])

private def sccpOpenatEnoentV4Spec (ccId : CallConvId) (pathPtr : BitVec 64)
    (dqFs dqPath : Dfrac) (tree : FsTree) (pathBytes : List (BitVec 8)) : V4CallSpec SepProp where
  cc := ccId
  pre := fun
    | [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4, .int .w64 a5, .int .w64 a6] =>
      sccpOpenatEnoentPre pathPtr dqFs dqPath tree pathBytes a0 a1 a2 a3 a4 a5 a6
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4, .int .w64 a5, .int .w64 a6],
      [.int .w64 r] => sccpOpenatEnoentPost pathPtr dqFs dqPath tree pathBytes a0 a1 a2 a3 a4 a5 a6 r
    | _, _ => ⌜False⌝

private theorem sccp_openat_enoent_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (pathPtr : BitVec 64) (dqFs dqPath : Dfrac) (tree : FsTree) (pathBytes : List (BitVec 8))
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      { stackNeed := 0
        pre := fun rb => sccpOpenatEnoentPre pathPtr dqFs dqPath tree pathBytes
          rb.x0 rb.x1 rb.x2 rb.x3 rb.x4 rb.x5 rb.x6
        post := fun rb rb' => sccpOpenatEnoentPost pathPtr dqFs dqPath tree pathBytes
          rb.x0 rb.x1 rb.x2 rb.x3 rb.x4 rb.x5 rb.x6 rb'.x0 } := by
  haveI : ∀ rb : MachineRegs,
      SepNoTpidr (sccpOpenatEnoentPre pathPtr dqFs dqPath tree pathBytes
        rb.x0 rb.x1 rb.x2 rb.x3 rb.x4 rb.x5 rb.x6) := by
    intro rb; unfold sccpOpenatEnoentPre openatCap stdioOpenTok; infer_instance
  haveI : ∀ (rb : MachineRegs) (r : BitVec 64),
      SepNoTpidr (sccpOpenatEnoentPost pathPtr dqFs dqPath tree pathBytes
        rb.x0 rb.x1 rb.x2 rb.x3 rb.x4 rb.x5 rb.x6 r) := by
    intro rb r; unfold sccpOpenatEnoentPost openatCap stdioOpenTok; infer_instance
  have hCpCtx : ctx ⊢ syscallCpCtx pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx syscallCpCtx; sep_cancel)
  have hCpPl : SyscallCpPlacement pl :=
    ⟨hpl.sym_syscall_cp, hpl.sym_syscall_cp_c, hpl.ndef_syscall_cp_c, hpl.ven_syscall_cp⟩
  refine AbiCallOk.mono_ctx hCpCtx
    (syscall_cp_generic_sym_ok hCpPl fun pc0 rb rSvc hAl hx8 hx0 hx1 hx2 _ _ _ => ?_)
  unfold sccpOpenatEnoentPre sccpOpenatEnoentPost
  rw [← hx8, ← hx0, ← hx1, ← hx2]
  refine Reaches.mono_pre
    (P' := ⌜rSvc.x8 = SYS_OPENAT ∧ rSvc.x0.truncate 32 = AT_FDCWD_W32 ∧ rSvc.x1 = pathPtr ∧
        checkOpenFlags (rSvc.x2.truncate 32) = none ∧ rSvc.x2.truncate 32 &&& O_CREAT_W32 = 0#32 ∧
        0#8 ∉ pathBytes ∧ pathBytes.length < PATH_MAX ∧ ValidRelFilePath (cStringOfBytes pathBytes) ∧
        tree.entries (normalizePath (cStringOfBytes pathBytes)) = none ∧
        fsResolveTargetIno? (resolveAtPath (FsState.ofTree tree) AT_FDCWD_W32
          (cStringOfBytes pathBytes)
          (followLast := !((rSvc.x2.truncate 32 &&& Arm64.arm64Abi.oNofollow.truncate 32) != 0#32))) =
          some none⌝ ∗
      ((∃ₛ rem : List (BitVec 8), stdinStream rem) ∗
        (codeAt pc0 (leBytes32 svc0InstrWord) ∗ regsOwn rSvc ∗ fdCredit 1 ∗
          fsTreeOwn dqFs tree ∗ ptsTo pathPtr dqPath (pathBytes ++ [0#8]))))
    (by unfold openatCap stdioOpenTok; sep_perm)
    (Reaches.pure_left fun ⟨hnr, hdfd, hpathPtr, hchk, hnocreat, hnul, hplen, hpath, hmiss, hres⟩ => ?_)
  rw [AtomSep.sepExists_sepConj_left]
  refine Reaches.exists_left fun rem => ?_
  subst hpathPtr
  have hStep := Reaches.step_sys_openat_enoent (onExit := onExit) (pc := pc0) (rb := rSvc)
    (dqFs := dqFs) (dqPath := dqPath) (tree := tree) (pathBytes := pathBytes) (rem := rem)
    hAl hnr hdfd hchk hnocreat hnul hplen hpath hmiss hres
  refine Reaches.mono_pre (by sep_perm) (Reaches.mono_post (fun pc' => ?_) hStep)
  refine sepConj_mono_right _ ?_
  refine Entails.trans ?_
    (sepExists_intro (fun r => regsOwn { rSvc with x0 := r } ∗
      ⌜r = -ENOENT⌝ ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ ptsTo rSvc.x1 dqPath (pathBytes ++ [0#8]))
      (-ENOENT))
  refine Entails.trans
    (Q := regsOwn { rSvc with x0 := -ENOENT } ∗ (fdCredit 1 ∗ stdinStream rem) ∗
      fsTreeOwn dqFs tree ∗ ptsTo rSvc.x1 dqPath (pathBytes ++ [0#8]))
    (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (openatCap_intro rem))) ?_
  refine Entails.trans (by sep_perm)
    (sepConj_mono_right _ (pure_sepConj_intro_left rfl (Entails.refl _)))

private def syscallRetEnoentV4Spec (ccId : CallConvId) : V4CallSpec SepProp where
  cc := ccId
  pre := fun | [.int .w64 r] => ⌜r = -ENOENT⌝ ∗ ErrnoOwn | _ => ⌜False⌝
  post := fun _ rets =>
    match rets with
    | [.int .w64 r] => ⌜r = -1#64⌝ ∗ ErrnoValOwn1 2#32
    | _ => ⌜False⌝

private def openEnoent_cc : CallConv Arm64Loc := {
  argLocs := [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2],
  retLocs := [Arm64Loc.x0],
  preservedLocs := Arm64Loc.aapcs64Preserved,
  argTys := [(.int .w64), (.int .w64), (.int .w64)],
  retTys := [(.int .w64)],
  stackAlign := 16,
  callerReturnSlot := false
}

private def openEnoent_ccEntries : List (CallConvId × CallConv Arm64Loc) := [
  (0, openEnoent_cc),
  (1, cc7_1),
  (2, cc1_1),
]

private def openEnoent_ccTable : CallConvTable Arm64Loc :=
  { lookup := fun id => (openEnoent_ccEntries.find? fun p => p.1 == id).map Prod.snd }

private def openEnoent_saved : PreservedMap Arm64Loc :=
  [(Arm64Loc.x19, .spilled (-64) .w64), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg),
   (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg),
   (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg),
   (Arm64Loc.x29, .spilled (-80) .w64),
   (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg),
   (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)]

private def openEnoent_hints : Arm64AtomHints := {
  frameSize := 80,
  maxCalleeStack := 32,
  chunks := [.saved, .saved, .saved, .localAlloca 0 56],
  spills := [{ slot := 0, offsetFromEntrySp := (-56), size := 56 }],
  callees := [
    { sym := 0, target := .sym "__syscall_cp" false, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv },
    { sym := 1, target := .sym "__syscall_ret" false, addend := 0, ccId := 2, stackNeed := 32, flavor := .sysv },
  ],
  blocks := [
    { off := 0x0, insnsLen := 7, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2], spOff := 0, saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp openEnoent_cc, retState := .inReg, freeSlots := [(-80), (-72), (-64)], dead := false },
    { off := 0x1c, insnsLen := 5, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x19], spOff := (-80), saved := openEnoent_saved, retState := .spilled (-72) .w64, freeSlots := [], dead := false },
    { off := 0x30, insnsLen := 0, entryLocs := [], spOff := (-80), saved := openEnoent_saved, retState := .spilled (-72) .w64, freeSlots := [], dead := true },
    { off := 0x4c, insnsLen := 9, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x2, Arm64Loc.x19, Arm64Loc.x4], spOff := (-80), saved := openEnoent_saved, retState := .spilled (-72) .w64, freeSlots := [], dead := false },
    { off := 0x70, insnsLen := 1, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x19, Arm64Loc.x3], spOff := (-80), saved := openEnoent_saved, retState := .spilled (-72) .w64, freeSlots := [], dead := false },
    { off := 0x74, insnsLen := 0, entryLocs := [], spOff := (-80), saved := openEnoent_saved, retState := .spilled (-72) .w64, freeSlots := [], dead := true },
    { off := 0x88, insnsLen := 5, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x3], spOff := (-80), saved := openEnoent_saved, retState := .spilled (-72) .w64, freeSlots := [], dead := false },
  ]
}

private def openEnoent_l1 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [{ size := 56, align := 8 }],
  blocks := [
    { params := [.int .w64, .int .w64, .int .w64],
      ops := [
        .pure (.allocaAddr 0 (-24)) [],
        .pure (.const .w32 0#32) [],
        .pure (.trunc .w64 .w32) [3],
        .pure (.bin .or .w32) [1, 0],
        .pure (.zext .w32 .w64) [0],
        .pure (.allocaAddr 0 48) [],
        .store .w64 0 6,
        .pure (.const .w64 0#64) [],
        .pure (.bin .or .w64) [0, 9],
        .pure (.const .w64 64#64) [],
        .pure (.bin .and .w64) [4, 0],
        .pure (.const .w64 0#64) [],
        .pure (.cmp .ne .w64) [1, 0],
      ],
      term := .condBr 0 2 [] 1 [13, 4, 7] },
    { params := [.int .w64, .int .w64, .int .w64],
      ops := [
        .pure (.trunc .w64 .w32) [2],
        .pure (.const .w32 8372224#32) [],
        .pure (.bin .and .w32) [1, 0],
        .pure (.zext .w32 .w64) [0],
        .pure (.const .w64 0#64) [],
        .pure (.trunc .w64 .w32) [1],
        .pure (.const .w32 4290805759#32) [],
        .pure (.bin .and .w32) [1, 0],
        .pure (.zext .w32 .w64) [0],
        .pure (.trunc .w64 .w32) [0],
        .pure (.const .w32 4210688#32) [],
        .pure (.bin .sub .w32) [1, 0],
        .pure (.const .w32 0#32) [],
        .pure (.cmp .slt .w32) [1, 0],
        .pure (.cmp .eq .w32) [2, 1],
        .pure (.cmp .uge .w32) [5, 4],
        .pure (.ovf .subS .w32) [6, 5],
        .pure .boolNot [2],
      ],
      term := .condBr 0 3 [19, 18, 13] 2 [] },
    { params := [], ops := [], term := .unreachable },
    { params := [.int .w64, .int .w64, .int .w64],
      ops := [
        .pure (.trunc .w64 .w32) [1],
        .pure (.const .w32 131072#32) [],
        .pure (.bin .or .w32) [1, 0],
        .pure (.zext .w32 .w64) [0],
        .pure (.const .w64 0#64) [],
        .pure (.const .w64 0#64) [],
        .pure (.const .w64 18446744073709551516#64) [],
        .pure (.const .w64 32#64) [],
        .pure (.bin .shl .w64) [4, 0],
        .pure (.const .w64 32#64) [],
        .pure (.bin .ashr .w64) [1, 0],
        .pure (.const .w64 56#64) [],
        .call 0 1 [0, 5, 14, 1, 12, 6, 7],
        .pure (.const .w64 32#64) [],
        .pure (.bin .shl .w64) [1, 0],
        .pure (.const .w64 32#64) [],
        .pure (.bin .ashr .w64) [1, 0],
        .pure (.const .w64 2147483648#64) [],
        .pure (.bin .and .w64) [5, 0],
        .pure (.const .w64 0#64) [],
        .pure (.cmp .ne .w64) [1, 0],
      ],
      term := .condBr 0 6 [4] 4 [22, 4] },
    { params := [.int .w64, .int .w64],
      ops := [
        .pure (.const .w64 524288#64) [],
        .pure (.bin .and .w64) [2, 0],
        .pure (.const .w64 0#64) [],
        .pure (.cmp .eq .w64) [1, 0],
      ],
      term := .condBr 0 6 [4] 5 [] },
    { params := [], ops := [], term := .unreachable },
    { params := [.int .w64],
      ops := [
        .pure (.const .w64 0#64) [],
        .pure (.bin .or .w64) [0, 1],
        .call 1 2 [0],
      ],
      term := .ret [0] },
  ]
}

private def openEnoent_l2 : V4Fn := {
  openEnoent_l1 with
  blocks := [
    { params := [.int .w64, .int .w64, .int .w64],
      ops := [.pure (.trunc .w64 .w32) [1], .pure (.zext .w32 .w64) [0], .pure (.allocaAddr 0 48) [],
              .store .w64 0 3, .pure (.const .w64 0x0#64) [], .pure (.bin .or .w64) [0, 6],
              .pure (.const .w64 0x40#64) [], .pure (.bin .and .w64) [4, 0],
              .pure (.const .w64 0x0#64) [], .pure (.cmp .ne .w64) [1, 0]],
      term := .condBr 0 2 [] 1 [10, 4, 7] },
    { params := [.int .w64, .int .w64, .int .w64],
      ops := [.pure (.trunc .w64 .w32) [2], .pure (.const .w32 0x7fc000#32) [],
              .pure (.bin .and .w32) [1, 0], .pure (.const .w64 0x0#64) [],
              .pure (.const .w32 0xffc07fff#32) [], .pure (.bin .and .w32) [2, 0],
              .pure (.const .w32 0x404000#32) [], .pure (.cmp .ne .w32) [1, 0]],
      term := .condBr 0 3 [9, 8, 4] 2 [] },
    { params := [], ops := [], term := .unreachable },
    { params := [.int .w64, .int .w64, .int .w64],
      ops := [.pure (.trunc .w64 .w32) [1], .pure (.const .w32 0x20000#32) [],
              .pure (.bin .or .w32) [1, 0], .pure (.zext .w32 .w64) [0],
              .pure (.const .w64 0x0#64) [], .pure (.const .w64 0x0#64) [],
              .pure (.const .w64 0xffffffffffffff9c#64) [], .pure (.const .w64 0x20#64) [],
              .pure (.bin .shl .w64) [4, 0], .pure (.const .w64 0x20#64) [],
              .pure (.bin .ashr .w64) [1, 0], .pure (.const .w64 0x38#64) [],
              .call 0 1 [0, 5, 14, 1, 12, 6, 7], .pure (.const .w64 0x20#64) [],
              .pure (.bin .shl .w64) [1, 0], .pure (.const .w64 0x20#64) [],
              .pure (.bin .ashr .w64) [1, 0], .pure (.const .w64 0x80000000#64) [],
              .pure (.bin .and .w64) [5, 0], .pure (.const .w64 0x0#64) [],
              .pure (.cmp .ne .w64) [1, 0]],
      term := .condBr 0 6 [4] 4 [22, 4] },
    { params := [.int .w64, .int .w64],
      ops := [.pure (.const .w64 0x80000#64) [], .pure (.bin .and .w64) [2, 0],
              .pure (.const .w64 0x0#64) [], .pure (.cmp .eq .w64) [1, 0]],
      term := .condBr 0 6 [4] 5 [] },
    { params := [], ops := [], term := .unreachable },
    { params := [.int .w64],
      ops := [.pure (.const .w64 0x0#64) [], .pure (.bin .or .w64) [0, 1], .call 1 2 [0]],
      term := .ret [0] },
  ]
}

private theorem openEnoent_atom_ok :
    checkArm64Atom openAtom openEnoent_ccTable openEnoent_hints openEnoent_l1 = true := by
  decide +kernel

private theorem openEnoent_no_tpidr :
    checkAtomNoTpidr openAtom openEnoent_hints = true := by
  decide +kernel

private theorem openEnoent_l2_ok :
    ProofLib.V4.L2.checkRaise .erased openEnoent_l1 ProofLib.V4.L2.L2Hints.default openEnoent_l2 = true := by
  decide +kernel

private def openEnoentV4Spec (pathPtr : BitVec 64) (dqFs dqPath : Dfrac)
    (tree : FsTree) (pathBytes : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 0
  pre := fun
    | [.int .w64 x0, .int .w64 x1, .int .w64 _] =>
      ⌜x0 = pathPtr ∧
        x1.truncate 32 = O_CLOEXEC_W32 ∧
        0#8 ∉ pathBytes ∧
        pathBytes.length < PATH_MAX ∧
        ValidRelFilePath (cStringOfBytes pathBytes) ∧
        tree.entries (normalizePath (cStringOfBytes pathBytes)) = none ∧
        fsResolveTargetIno? (resolveAtPath (FsState.ofTree tree) AT_FDCWD_W32
          (cStringOfBytes pathBytes) (followLast := true)) = some none⌝ ∗
      openatCap ∗
      fsTreeOwn dqFs tree ∗
      ptsTo pathPtr dqPath (pathBytes ++ [0#8]) ∗
      ErrnoOwn
    | _ => ⌜False⌝
  post := fun _ rets =>
    match rets with
    | [.int .w64 r] =>
      ⌜r = -1#64⌝ ∗
      openatCap ∗
      fsTreeOwn dqFs tree ∗
      ptsTo pathPtr dqPath (pathBytes ++ [0#8]) ∗
      ErrnoValOwn1 2#32
    | _ => ⌜False⌝

private theorem ptsTo_uninit_of_len8 {a : BitVec 64} {bs : List (BitVec 8)}
    (h : bs.length = 8) : ptsTo a .full bs ⊢ |==> ptsToUninit a 8 :=
  h ▸ AtomSep.ptsTo_uninit_of_full a bs

theorem musl_open_enoent_val_ok_aux {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (pathPtr : BitVec 64) (dqFs dqPath : Dfrac) (tree : FsTree)
    (pathBytes : List (BitVec 8))
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "open") ctx
      (muslOpenEnoentValSpec1 pathPtr dqFs dqPath tree pathBytes) := by
  rw [hpl.sym_open]
  let cpSpec := sccpOpenatEnoentV4Spec 1 pathPtr dqFs dqPath tree pathBytes
  let retSpec := syscallRetEnoentV4Spec 2
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec =>
        (sym = 0 ∧ cc = 1 ∧ spec = cpSpec) ∨ (sym = 1 ∧ cc = 2 ∧ spec = retSpec)
      callsInd := fun _ _ _ => False }
  have hcode : ctx ⊢ CodeAtomLoaded openAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  have hVen : ctx ⊢ AtomVeneersLoaded openAtom pl := by
    refine Entails.trans (AtomSep.affine_elim _) (atomVeneersLoaded_of_relocs fun r hr hk => ?_)
    have hall : ∀ r ∈ openAtom.relocs,
        (r.kind = .call26 ∨ r.kind = .jump26) → r.offset = 0x64 ∨ r.offset = 0x8c := by decide
    rcases hall r hr hk with h64 | h8c
    · rw [h64]; exact hpl.ven_open_sccp
    · rw [h8c]; exact hpl.ven_open_ret
  have hLower : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr openAtom.id) ctx envCtx
      openEnoent_cc (openEnoent_hints.frameSize + openEnoent_hints.maxCalleeStack) .sysv openEnoent_l2 :=
    Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := openEnoent_l2) (fnLo := openEnoent_l1)
      (hPers := (inferInstance : SepPersistent ctx)) rfl (Entails.refl ctx)
      (ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased ctx
        (inferInstance : SepPersistent ctx) openEnoent_l1 openEnoent_l2
        ProofLib.V4.L2.L2Hints.default
        (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
        (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch) openEnoent_l2_ok)
      (arm64AtomBridge_abiLowerSoundTermNoTpidr onExit openAtom pl ctx
        openEnoent_ccTable openEnoent_cc openEnoent_hints openEnoent_l1 envCtx
        rfl (fun _ h => h) hcode hVen openEnoent_atom_ok openEnoent_no_tpidr
        (fun descC calleeCc sig spec hMem hCc hSig hCall => by
          simp only [openEnoent_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl
          · change some cc7_1 = some calleeCc at hCc; cases hCc
            rw [callConvToCallSig?_cc7_1] at hSig; cases hSig
            rcases hCall with ⟨_, _, rfl⟩ | ⟨h01, _, _⟩
            · refine ⟨rfl, ?_⟩
              simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
                BitVec.add_zero] using
                fnSpecAt_of_abiCallOk_v4 (cc := cc7_1) (stackNeed := 0)
                  (callConvToCallSig?_cc7_1 0) rfl (Nat.le_refl 0)
                  (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
                  (sccp_openat_enoent_ok pathPtr dqFs dqPath tree pathBytes hpl hctx)
            · cases h01
          · change some cc1_1 = some calleeCc at hCc; cases hCc
            rw [callConvToCallSig?_cc1_1] at hSig; cases hSig
            rcases hCall with ⟨h10, _, _⟩ | ⟨_, _, rfl⟩
            · cases h10
            · refine ⟨rfl, ?_⟩
              simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
                BitVec.add_zero] using
                fnSpecAt_of_abiCallOk_v4 (cc := cc1_1) (stackNeed := 32)
                  (callConvToCallSig?_cc1_1 32) rfl (Nat.le_refl 32)
                  (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
                  (syscall_ret_enoent_sym_ok hpl hctx)))
  refine abiCallOk_of_v4_noTpidr (cc := openEnoent_cc)
    (v4Spec := openEnoentV4Spec pathPtr dqFs dqPath tree pathBytes) (Nat.le_refl 112)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
  intro args ab
  dsimp only [openEnoentV4Spec, openEnoent_l2, openEnoent_l1]
  split
  · rename_i x0 x1 x2
    dsimp only [allocaRes, allocaResAux, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep]
    refine Entails.trans
      (by sep_perm : _ ⊢ ⌜x0 = pathPtr ∧ x1.truncate 32 = O_CLOEXEC_W32 ∧ 0#8 ∉ pathBytes ∧
        pathBytes.length < PATH_MAX ∧ ValidRelFilePath (cStringOfBytes pathBytes) ∧
        tree.entries (normalizePath (cStringOfBytes pathBytes)) = none ∧
        fsResolveTargetIno? (resolveAtPath (FsState.ofTree tree) AT_FDCWD_W32
          (cStringOfBytes pathBytes) (followLast := true)) = some none⌝ ∗
        ⌜(ab 0).toNat + 56 ≤ 2 ^ 64⌝ ∗
        (ptsToUninit (ab 0) 56 ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
          ptsTo pathPtr dqPath (pathBytes ++ [0#8]) ∗ ErrnoOwn))
      (pure_sepConj_elim_left fun ⟨hx0, hx1, hnul, hplen, hpath, hmiss, hres⟩ =>
        pure_sepConj_elim_left fun hNw => ?_)
    subst x0
    have hSplit56 : ptsToUninit (ab 0) 56 =
        ptsToUninit (ab 0) 48 ∗ ptsToUninit (ab 0 + 48#64) 8 :=
      AtomSep.ptsToUninit_split (ab 0) 48 8 (by omega)
    refine Entails.trans (sepConj_mono_left _ (Entails.of_eq hSplit56)) ?_
    wp_erased_enter; wp_erased_steps
    rw [hx1]
    wp_erased_split hbr0
    · exfalso; revert hbr0; decide
    · wp_erased_enter; wp_erased_steps
      rw [hx1]
      wp_erased_split hbr1
      · wp_erased_enter; wp_erased_steps
        refine wpOps_call_ret64_erased (A := arm64V4Arch) (spec := cpSpec)
          (F := ptsToUninit (ab 0) 48 ∗ ptsTo (ab 0 + 48#64) .full (leBytes64 x2) ∗ ErrnoOwn)
          (postBody := fun r =>
            ⌜r = -ENOENT⌝ ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
              ptsTo pathPtr dqPath (pathBytes ++ [0#8]))
          (Or.inl ⟨rfl, rfl, rfl⟩)
          (by
            simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
              List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
              BitVec.zero_or, cpSpec, sccpOpenatEnoentV4Spec, sccpOpenatEnoentPre]
            have hfollow :
                (!(BitVec.truncate 32
                    ((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 O_CLOEXEC_W32) ||| 131072#32) <<<
                          32).sshiftRight 32) &&&
                    BitVec.truncate 32 (BitVec.zeroExtend 64 O_NOFOLLOW_W32) != 0#32)) = true := by
              decide
            refine Entails.trans (by sep_perm)
              (sepConj_mono_left _ (pure_sepConj_intro_left
                ⟨by decide, by decide, trivial, by decide, by decide, hnul, hplen, hpath, hmiss,
                  by rw [hfollow]; exact hres⟩
                (Entails.refl _))))
          (fun r => by
            simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
              List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
              BitVec.zero_or, cpSpec, sccpOpenatEnoentV4Spec, sccpOpenatEnoentPost]
            exact Entails.refl _)
          (fun rets hne => by
            simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
              List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
              BitVec.zero_or, cpSpec, sccpOpenatEnoentV4Spec]
            split
            · exact False.elim (hne _ rfl)
            · exact Entails.refl _)
          (fun r => ?_)
        change ((⌜r = -ENOENT⌝ ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
            ptsTo pathPtr dqPath (pathBytes ++ [0#8])) ∗
          (ptsToUninit (ab 0) 48 ∗ ptsTo (ab 0 + 48#64) .full (leBytes64 x2) ∗ ErrnoOwn)) ⊢ _
        refine Entails.trans
          (Q := ⌜r = -ENOENT⌝ ∗ (openatCap ∗ fsTreeOwn dqFs tree ∗
            ptsTo pathPtr dqPath (pathBytes ++ [0#8]) ∗
            ptsToUninit (ab 0) 48 ∗ ptsTo (ab 0 + 48#64) .full (leBytes64 x2) ∗ ErrnoOwn))
          (by sep_perm) (pure_sepConj_elim_left fun hr => ?_)
        subst r
        wp_erased_steps
        wp_erased_enter; wp_erased_steps
        refine wpOps_call_ret64_erased (A := arm64V4Arch) (spec := retSpec)
          (F := ptsToUninit (ab 0) 48 ∗ ptsTo (ab 0 + 48#64) .full (leBytes64 x2) ∗
            openatCap ∗ fsTreeOwn dqFs tree ∗ ptsTo pathPtr dqPath (pathBytes ++ [0#8]))
          (postBody := fun r => ⌜r = -1#64⌝ ∗ ErrnoValOwn1 2#32)
          (Or.inr ⟨rfl, rfl, rfl⟩)
          (by
            simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
              List.getElem?_cons_zero, Option.getD_some,
              BitVec.zero_or, retSpec, syscallRetEnoentV4Spec]
            refine Entails.trans (by sep_perm)
              (sepConj_mono_left _ (pure_sepConj_intro_left (by decide) (Entails.refl _))))
          (fun r => by dsimp only [retSpec, syscallRetEnoentV4Spec]; exact Entails.refl _)
          (fun rets hne => by
            dsimp only [retSpec, syscallRetEnoentV4Spec]
            split
            · exact False.elim (hne _ rfl)
            · exact Entails.refl _)
          (fun r => ?_)
        change ((⌜r = -1#64⌝ ∗ ErrnoValOwn1 2#32) ∗
          (ptsToUninit (ab 0) 48 ∗ ptsTo (ab 0 + 48#64) .full (leBytes64 x2) ∗
            openatCap ∗ fsTreeOwn dqFs tree ∗ ptsTo pathPtr dqPath (pathBytes ++ [0#8]))) ⊢ _
        refine Entails.trans
          (Q := ⌜r = -1#64⌝ ∗ (ErrnoValOwn1 2#32 ∗ ptsToUninit (ab 0) 48 ∗
            ptsTo (ab 0 + 48#64) .full (leBytes64 x2) ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
            ptsTo pathPtr dqPath (pathBytes ++ [0#8])))
          (by sep_perm) (pure_sepConj_elim_left fun hr => ?_)
        subst r
        wp_erased_steps
        sep_apply (ptsTo_uninit_of_len8 (a := ab 0 + 48#64) (by simp [leBytes64] : (leBytes64 x2).length = 8))
        refine Entails.trans
          (Q := (ptsToUninit (ab 0) 48 ∗ ptsToUninit (ab 0 + 48#64) 8) ∗
            (openatCap ∗ fsTreeOwn dqFs tree ∗ ptsTo pathPtr dqPath (pathBytes ++ [0#8]) ∗
              ErrnoValOwn1 2#32))
          (by sep_perm) ?_
        refine Entails.trans (sepConj_mono_left _ (Entails.of_eq hSplit56.symm)) ?_
        refine Entails.trans
          (Q := (⌜(ab 0).toNat + 56 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 56 ∗ emp) ∗
            (⌜True⌝ ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
              ptsTo pathPtr dqPath (pathBytes ++ [0#8]) ∗ ErrnoValOwn1 2#32))
          ?_ (AtomSep.bupd_intro _)
        refine sepConj_mono (pure_sepConj_intro_left hNw (by sep_perm))
          (pure_sepConj_intro_left trivial (Entails.refl _))
      · exfalso; revert hbr1; decide
  · exact pure_sepConj_elim_left False.elim

/-! ## 3. Musl `read` & `write` on Local File Descriptors (`VerifiedLibraries.MuslRust.Interactive`) -/

theorem musl_read_file_sym_ok_aux {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fd : BitVec 64) (dqFs : Dfrac) (desc : FdEntry) (tree : FsTree) (content : List (BitVec 8))
    (hrt_pl : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (_hcode : ctx ⊢ CodeAtomLoaded readAtom pl)
    (hsym_read : pl.symAddr "read" = pl.atomAddr readAtom.id)
    (_hven_cp : pl.veneerAt readAtom.id 0x28 = none)
    (_hven_ret : pl.veneerAt readAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.symAddr "read") ctx (muslReadFileSpec1 fd dqFs desc tree content) := by
  cases hino : tree.inodes desc.ino with
  | none =>
    rw [AbiCallOk.def_iff]
    intro rb cap _ _
    dsimp only [muslReadFileSpec1]
    refine reaches_pure_4th fun ⟨_, _, _, _, _, _, hmap, _, _, _⟩ => ?_
    simp [hino] at hmap
  | some inode =>
    have hReadCtx : ctx ⊢ readCtx pl := by
      unfold readCtx syscallCpCtx
      have hrt' : ctx ⊢ CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl ∗
          CodeAtomLoaded syscall_retAtom pl :=
        Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
      exact Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx))
        (Entails.trans (sepConj_mono _hcode hrt') (by sep_perm))
    have hReadPl : ReadPlacement pl :=
      ⟨⟨hrt_pl.sym_syscall_cp, hrt_pl.sym_syscall_cp_c, hrt_pl.ndef_syscall_cp_c, hrt_pl.ven_syscall_cp⟩,
       hsym_read, hrt_pl.sym_syscall_ret, _hven_cp, _hven_ret⟩
    refine AbiCallOk.conseq (Nat.le_refl 32) (fun rb => ?_) (fun rb rb' => ?_)
      (AbiCallOk.mono_ctx hReadCtx (read_file_uninit_sym_ok fd dqFs desc tree inode content hReadPl))
    · dsimp only [muslReadFileSpec1]
      refine pure_sepConj_elim_left fun ⟨_, hfd, h3, hmax, hkind, hread, hmap, hlfs, hrw, hzero⟩ => ?_
      simp only [hino, Option.map_some, Option.some.injEq] at hmap
      exact pure_sepConj_intro_left ⟨hfd, h3, hmax, hkind, hread, hino, hmap, hlfs, hrw, hzero⟩
        (by sep_perm)
    · dsimp only [muslReadFileSpec1]
      sep_perm

theorem musl_write_file_sym_ok_aux {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fd : BitVec 64) (dqBuf : Dfrac) (desc : FdEntry) (tree : FsTree)
    (content writeBytes : List (BitVec 8))
    (hrt_pl : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (_hcode : ctx ⊢ CodeAtomLoaded writeAtom pl)
    (hsym_write : pl.symAddr "write" = pl.atomAddr writeAtom.id)
    (_hven_cp : pl.veneerAt writeAtom.id 0x28 = none)
    (_hven_ret : pl.veneerAt writeAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.symAddr "write") ctx
      (muslWriteFileSpec1 fd dqBuf desc tree content writeBytes) := by
  cases hino : tree.inodes desc.ino with
  | none =>
    rw [AbiCallOk.def_iff]
    intro rb cap _ _
    dsimp only [muslWriteFileSpec1]
    refine reaches_pure_4th fun ⟨_, _, _, _, _, _, _, hmap, _, _, _, _, _⟩ => ?_
    simp [hino] at hmap
  | some inode =>
    have hWriteCtx : ctx ⊢ writeCtx pl := by
      unfold writeCtx syscallCpCtx
      have hrt' : ctx ⊢ CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl ∗
          CodeAtomLoaded syscall_retAtom pl :=
        Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
      exact Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx))
        (Entails.trans (sepConj_mono _hcode hrt') (by sep_perm))
    have hWritePl : WritePlacement pl :=
      ⟨⟨hrt_pl.sym_syscall_cp, hrt_pl.sym_syscall_cp_c, hrt_pl.ndef_syscall_cp_c, hrt_pl.ven_syscall_cp⟩,
       hsym_write, hrt_pl.sym_syscall_ret, _hven_cp, _hven_ret⟩
    refine AbiCallOk.conseq (Nat.le_refl 32) (fun rb => ?_) (fun rb rb' => ?_)
      (AbiCallOk.mono_ctx hWriteCtx
        (write_file_sym_ok fd dqBuf desc tree inode content writeBytes hWritePl))
    · dsimp only [muslWriteFileSpec1]
      refine pure_sepConj_elim_left fun ⟨_, hfd, h3, hmax, hkind, hwrite, happ, hmap, hpath, hlen, hsafe, hrw, hzero⟩ => ?_
      simp only [hino, Option.map_some, Option.some.injEq] at hmap
      exact pure_sepConj_intro_left
        ⟨hfd, h3, hmax, hkind, hwrite, happ, hino, hmap, hpath, hlen, hsafe, hrw, hzero⟩
        (by sep_perm)
    · dsimp only [muslWriteFileSpec1]
      have hUpd : tree.updateInode desc.ino
            (fun inode => { inode with content := .file (spliceFileWrite content desc.offset writeBytes) }) =
          tree.setInode desc.ino
            (some { inode with content := .file (spliceFileWrite content desc.offset writeBytes) }) := by
        simp [FsTree.updateInode, hino]
      rw [hUpd]
      sep_perm

/-! ## 4. `RawVecInner<u8>::finish_grow` (`VerifiedLibraries.RustStd` via `retag0`) -/

private abbrev canonFinishGrowB7Atom :=
  VerifiedLibraries.RustStd.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom

private def fgIdMap (id : AtomId) : AtomId :=
  if id = canonFinishGrowB7Atom.id then ioFinishGrowAtom.id else id

private theorem ioFinishGrow_retag0 (pl : LinkPlacement) :
    CodeAtomLoaded ioFinishGrowAtom pl ⊢
      CodeAtomLoaded canonFinishGrowB7Atom (pullPlacement0 pl fgIdMap id) :=
  CodeAtomLoaded.retag0

private theorem max_malloc_req_le_2p62 : MAX_MALLOC_REQ ≤ 2 ^ 62 := by
  dsimp [MAX_MALLOC_REQ]; decide

theorem io_finish_grow_u8_fresh_atom_ok_aux {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr : BitVec 64)
    (physAvail slotsAvail allocStackNeed : Nat)
    (_hcode : ctx ⊢ CodeAtomLoaded ioFinishGrowAtom pl)
    (_hven_shim : pl.veneerAt ioFinishGrowAtom.id 84 = none)
    (_hven_alloc : pl.veneerAt ioFinishGrowAtom.id 96 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr ioFinishGrowAtom.id) ctx
      (finishGrowU8FreshSpec m.Heap m.Block outPtr physAvail slotsAvail allocStackNeed) := by
  let pl' := pullPlacement0 pl fgIdMap id
  let heapIn := m.Heap physAvail slotsAvail
  let heapOut := fun newReq =>
    m.Heap (physAvail - mallocPhysCost newReq) (slotsAvail - mallocSlotsCost newReq)
  let canAlloc := fun newReq (_align : Nat) =>
    newReq ≤ MAX_MALLOC_REQ ∧ mallocPhysCost newReq ≤ physAvail ∧ mallocSlotsCost newReq ≤ slotsAvail
  have hcode' : ctx ⊢ CodeAtomLoaded canonFinishGrowB7Atom pl' :=
    Entails.trans _hcode (ioFinishGrow_retag0 pl)
  have hven_shim' : pl'.veneerAt canonFinishGrowB7Atom.id 0x54 = none := by
    simpa [pl', fgIdMap] using _hven_shim
  have hven_alloc' : pl'.veneerAt canonFinishGrowB7Atom.id 0x60 = none := by
    simpa [pl', fgIdMap] using _hven_alloc
  have hshim' : AbiCallOk onExit
      (pl'.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec := by
    simpa [pl', rustNoAllocShimSym] using hshim
  have halloc0 : AbiCallOk onExit
      (pl'.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed) := by
    simpa [pl', rustAllocSym] using halloc
  have halloc' : AbiCallOk onExit
      (pl'.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") ctx
      (rustAllocPoolSpec heapIn heapOut m.Block canAlloc allocStackNeed) := by
    refine AbiCallOk.conseq
      (spec := rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)
      (Nat.le_refl allocStackNeed) (fun rb => ?_) (fun _ _ => Entails.refl _) halloc0
    dsimp only [rustAllocPoolSpec, rdlAllocSpec, heapIn, canAlloc]
    refine pure_sepConj_elim_left fun ⟨h1, _, ha16, har, hmax, hp, hs⟩ => ?_
    exact pure_sepConj_intro_left ⟨h1, hmax, ha16, har, hp, hs⟩ (Entails.refl _)
  have hfg := alloc_finish_grow_fresh_pool_atom_ok heapIn heapOut m.Block canAlloc
    outPtr allocStackNeed hcode' hven_shim' hven_alloc' hshim' halloc'
  have hatom : pl'.atomAddr canonFinishGrowB7Atom.id = pl.atomAddr ioFinishGrowAtom.id := by
    simp [pl', fgIdMap]
  rw [hatom] at hfg
  refine AbiCallOk.conseq
    (spec := allocFinishGrowFreshPoolSpec heapIn heapOut m.Block canAlloc outPtr allocStackNeed)
    (Nat.le_refl (32 + allocStackNeed)) (fun rb => ?_) (fun rb rb' => ?_) hfg
  · dsimp only [finishGrowU8FreshSpec, allocFinishGrowFreshPoolSpec, heapIn, canAlloc]
    refine pure_sepConj_elim_left fun ⟨hx0, _, _, hbnd, hx1, hpos, hmax, hp, hs⟩ => ?_
    exact pure_sepConj_intro_left
      ⟨hx0, hbnd, hx1, hpos, Nat.le_trans hmax max_malloc_req_le_2p62, hmax, hp, hs⟩
      (Entails.refl _)
  · dsimp only [finishGrowU8FreshSpec, allocFinishGrowFreshPoolSpec, heapOut]
    refine Entails.trans ?_ (sepExists_intro _ rb'.x0)
    exact Entails.refl _

theorem io_finish_grow_u8_realloc_atom_ok_aux {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (_hcode : ctx ⊢ CodeAtomLoaded ioFinishGrowAtom pl)
    (_hven_realloc : pl.veneerAt ioFinishGrowAtom.id 40 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr ioFinishGrowAtom.id) ctx
      (finishGrowU8ReallocSpec m.Heap m.Block outPtr oldPtr bs physAvail slotsAvail reallocStackNeed) := by
  let pl' := pullPlacement0 pl fgIdMap id
  let heapIn := m.Heap physAvail slotsAvail
  let heapOut := fun oldReq newReq =>
    m.Heap (physAvail - reallocPhysCost newReq + freePhysRefund oldReq)
      (slotsAvail - reallocSlotsCost newReq)
  let canRealloc := fun (_oldReq : Nat) newReq (_align : Nat) =>
    newReq ≤ MAX_MALLOC_REQ ∧ reallocPhysCost newReq ≤ physAvail ∧ reallocSlotsCost newReq ≤ slotsAvail
  have hcode' : ctx ⊢ CodeAtomLoaded canonFinishGrowB7Atom pl' :=
    Entails.trans _hcode (ioFinishGrow_retag0 pl)
  have hven_realloc' : pl'.veneerAt canonFinishGrowB7Atom.id 0x28 = none := by
    simpa [pl', fgIdMap] using _hven_realloc
  have hrealloc' : ∀ oldReq : Nat, AbiCallOk onExit
      (pl'.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc") ctx
      (rustReallocPoolSpec heapIn (heapOut oldReq) m.Block oldPtr bs oldReq
        (canRealloc oldReq) reallocStackNeed) := fun oldReq => by
    have hrealloc0 : AbiCallOk onExit
        (pl'.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc") ctx
        (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed) := by
      simpa [pl', rustReallocSym] using hrealloc oldReq
    refine AbiCallOk.conseq
      (spec := rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)
      (Nat.le_refl reallocStackNeed) (fun rb => ?_) (fun _ _ => Entails.refl _) hrealloc0
    dsimp only [rustReallocPoolSpec, rdlReallocGrowSpec, heapIn, canRealloc]
    refine pure_sepConj_elim_left fun ⟨hx0, _, hold, ha16, han, hbs, h1old, hle, _, hmax, hp, hs⟩ => ?_
    exact pure_sepConj_intro_left
      ⟨hx0, hold, ha16, han, hbs, hle, Nat.le_trans h1old hle, hmax, hp, hs⟩
      (Entails.refl _)
  have hfg := alloc_finish_grow_realloc_pool_atom_ok heapIn heapOut m.Block canRealloc
    outPtr oldPtr bs reallocStackNeed hcode' hven_realloc' hrealloc'
  have hatom : pl'.atomAddr canonFinishGrowB7Atom.id = pl.atomAddr ioFinishGrowAtom.id := by
    simp [pl', fgIdMap]
  rw [hatom] at hfg
  refine AbiCallOk.conseq
    (spec := allocFinishGrowReallocPoolSpec heapIn heapOut m.Block canRealloc outPtr oldPtr bs reallocStackNeed)
    (Nat.le_refl (32 + reallocStackNeed)) (fun rb => ?_) (fun rb rb' => ?_) hfg
  · dsimp only [finishGrowU8ReallocSpec, allocFinishGrowReallocPoolSpec, heapIn, canRealloc]
    refine pure_sepConj_elim_left fun ⟨hx0, _, _, hbnd, hx1_ne, hx2, hold, hbs, hle, _, hmax, hp, hs⟩ => ?_
    have h1old : 1 ≤ rb.x1.toNat :=
      Nat.pos_of_ne_zero fun hz => hx1_ne (BitVec.eq_of_toNat_eq hz)
    exact pure_sepConj_intro_left
      ⟨hx0, hbnd, hx1_ne, hx2, hold, hbs, h1old, hle,
        Nat.le_trans hmax max_malloc_req_le_2p62, hmax, hp, hs⟩
      (Entails.refl _)
  · dsimp only [finishGrowU8ReallocSpec, allocFinishGrowReallocPoolSpec, heapOut]
    refine Entails.trans ?_ (sepExists_intro _ rb'.x0)
    exact Entails.refl _

end LibsignalBinary.Proofs.Cli.IoBase1
