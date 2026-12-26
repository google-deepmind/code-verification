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

import ProofLib.Arm64.V5
import ProofLib.Core.V4.Tactics
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.MuslRust.Proofs.V4.CcTable
import VerifiedLibraries.MuslRust.Proofs.V4.MuslAtomBridge
import VerifiedLibraries.MuslRust.Proofs.V4.IoSyscallsV4
import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet
import VerifiedLibraries.MuslRust.Proofs.Stdio.StdioFread
import VerifiedLibraries.MuslRust.Generated.SyscallCpDecomp
import VerifiedLibraries.MuslRust.Generated.ReadDecomp
import VerifiedLibraries.MuslRust.Generated.WriteDecomp
import GeneratedLean.VDec.CliV5IoReadHelperDecomp

/-!
# CLI Process I/O Base Proof Helpers (`LibsignalBinary.Proofs.Cli.IoBase1`)

ProofLib V5 (`v0.92.0`) and `VerifiedLibraries.MuslRust` V4/V5 machine-code proofs backing
`LibsignalBinary.Proofs.Cli.IoBase`:
1. Musl `open(path, O_RDONLY | O_CLOEXEC)` on a missing path (`musl_open_enoent_val_ok_aux`,
   exposing `ErrnoValOwn1 2#32`),
2. Musl `read` and `write` on open local file descriptors `3 ≤ fd < maxOpenFds`
   (`musl_read_file_sym_ok_aux`, `musl_write_file_sym_ok_aux`),
3. Crate-local `RawVecInner<u8>::finish_grow` (`io_finish_grow_u8_fresh_atom_ok_aux`,
   `io_finish_grow_u8_realloc_atom_ok_aux`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.IoBase1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent SepNoTpidr Dfrac Entails MachineRegs Reaches
  CodeAtomLoaded ptsTo ptsToU32 ptsToU64 ptsToUninit tpidrOwn emp codeAt regsOwn
  fdOwn fdCredit fsTreeOwn stdinStream svc0InstrWord
  ValidRelFilePath cStringOfBytes fsResolveTargetIno? spliceFileWrite
  pure_elim pure_intro pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_emp sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_elim sepExists_intro
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open VerifiedLibraries.MuslRust (
  readAtom writeAtom syscall_cpAtom syscall_cp_cAtom syscall_retAtom errno_locationAtom
  ErrnoOwn syscallErrThreshold syscall_ret_sym_fast_ok
  syscallRetErrValSpec syscall_ret_err_val_sym_ok
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.RustStd (
  rustAllocSym rustReallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rdlAllocSpec rdlReallocGrowSpec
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
      fsResolveTargetIno? (resolveAtPath ({ tree := tree } : FsState) AT_FDCWD_W32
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

/-! ## 2. Private ProofLib V4/V5 Helpers -/

open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.Tactics ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust.V4 (
  cc1_1 cc7_1
  syscall_cp_c_l2 syscall_cp_c_lower_l2
  abiCallOk_of_v4_tpidr abiCallOk_of_v4_noTpidr abiCallOk_of_v4_noTpidr_noAllocas
  fnSpecAt_of_abiCallOk_v4
  callConvToCallSig?_cc1_1 callConvToCallSig?_cc7_1
)
open VerifiedLibraries.MuslRust.Generated.SyscallCpDecomp (
  syscallCp_cc syscallCp_hints syscallCp_l2 syscallCp_lowerSound
)
open VerifiedLibraries.MuslRust.Generated.ReadDecomp (
  read_cc read_hints read_l2 read_lowerSound
)
open VerifiedLibraries.MuslRust.Generated.WriteDecomp (
  write_cc write_hints write_l2 write_lowerSound
)
open GeneratedLean.VDec.CliV5IoReadHelperDecomp (
  cliIoReadHelper_cc cliIoReadHelper_ccTable cliIoReadHelper_hints
  cliIoReadHelper_l1 cliIoReadHelper_l2
)

private def killBlocksHints (h : Arm64AtomHints) (deadIds : List Nat) : Arm64AtomHints :=
  { h with blocks := h.blocks.mapIdx fun i b =>
      if i ∈ deadIds then { b with insnsLen := 0, dead := true } else b }

private def killBlocksFn (fn : V4Fn) (deadIds : List Nat) : V4Fn :=
  { fn with blocks := fn.blocks.mapIdx fun i b =>
      if i ∈ deadIds then { b with ops := [], term := .unreachable } else b }

private theorem shl32_ashr32_eq_fd (x fd : BitVec 64)
    (hslt : (x.truncate 32).slt 0#32 = false)
    (hze : (x.truncate 32).zeroExtend 64 = fd) :
    (x <<< 32).sshiftRight 32 = fd := by
  rw [← hze]; bv_solve

private theorem truncate32_fd_eq {fd : BitVec 64} (hfd : fd.toNat < FsState.maxOpenFds) :
    (fd.truncate 32).zeroExtend 64 = fd := by
  have hmax : FsState.maxOpenFds = 1024 := rfl
  have hlt : fd.toNat < 2 ^ 32 := by omega
  bv_solve

private theorem sccp_v4_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (pre7 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    (post7 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    [∀ a0 a1 a2 a3 a4 a5 a6, SepNoTpidr (pre7 a0 a1 a2 a3 a4 a5 a6)]
    [∀ a0 a1 a2 a3 a4 a5 a6 r, SepNoTpidr (post7 a0 a1 a2 a3 a4 a5 a6 r)]
    (hSvc : ∀ (pc0 : BitVec 64) (rb : MachineRegs), pc0.toNat % 4 = 0 →
      Reaches onExit pc0
        (codeAt pc0 (leBytes32 svc0InstrWord) ∗ regsOwn rb ∗
          pre7 rb.x8 rb.x0 rb.x1 rb.x2 rb.x3 rb.x4 rb.x5)
        (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗
          ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
            post7 rb.x8 rb.x0 rb.x1 rb.x2 rb.x3 rb.x4 rb.x5 r)) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      { stackNeed := 0
        pre := fun rb => pre7 rb.x0 rb.x1 rb.x2 rb.x3 rb.x4 rb.x5 rb.x6
        post := fun rb rb' => post7 rb.x0 rb.x1 rb.x2 rb.x3 rb.x4 rb.x5 rb.x6 rb'.x0 } := by
  let mkV4 (ccId : CallConvId) : V4CallSpec SepProp :=
    { cc := ccId
      pre := fun
        | [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4, .int .w64 a5, .int .w64 a6] =>
          pre7 a0 a1 a2 a3 a4 a5 a6
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4, .int .w64 a5, .int .w64 a6],
          [.int .w64 r] => post7 a0 a1 a2 a3 a4 a5 a6 r
        | _, _ => ⌜False⌝ }
  have hNoTpPre : ∀ ccId args, SepNoTpidr ((mkV4 ccId).pre args) := fun ccId args => by
    dsimp only [mkV4]; split <;> infer_instance
  have hNoTpPost : ∀ ccId args rets, SepNoTpidr ((mkV4 ccId).post args rets) := fun ccId args rets => by
    dsimp only [mkV4]; split <;> infer_instance
  have hcp_c : ctx ⊢ CodeAtomLoaded syscall_cp_cAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  have hcp : ctx ⊢ CodeAtomLoaded syscall_cpAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  have hCpCOk : AbiCallOk onExit (pl.atomAddr syscall_cp_cAtom.id) ctx
      { stackNeed := 0
        pre := fun rb => pre7 rb.x0 rb.x1 rb.x2 rb.x3 rb.x4 rb.x5 rb.x6
        post := fun rb rb' => post7 rb.x0 rb.x1 rb.x2 rb.x3 rb.x4 rb.x5 rb.x6 rb'.x0 } := by
    let svcSpec := mkV4 1
    let envCtx : Arm64EnvCtx :=
      { symAddr := fun _ => 0#64
        calls := fun sym cc spec => sym = 1 ∧ cc = 1 ∧ spec = svcSpec
        callsInd := fun _ _ _ => False }
    have hLower := syscall_cp_c_lower_l2 (onExit := onExit) pl ctx envCtx hcp_c
      (fun spec ⟨_, _, hEq⟩ pc0 rb tp0 hAl => by
        subst hEq; dsimp only [svcSpec, mkV4]
        refine Reaches.mono_pre
          (P' := (codeAt pc0 (leBytes32 svc0InstrWord) ∗ regsOwn rb ∗
              pre7 rb.x8 rb.x0 rb.x1 rb.x2 rb.x3 rb.x4 rb.x5) ∗ (ctx ∗ tpidrOwn .discarded tp0))
          (by sep_perm) ?_
        refine Reaches.mono_post (fun pc' => ?_)
          (Reaches.frame (ctx ∗ tpidrOwn .discarded tp0) (hSvc pc0 rb hAl))
        refine Entails.trans
          (Q := ctx ∗ (⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
              post7 rb.x8 rb.x0 rb.x1 rb.x2 rb.x3 rb.x4 rb.x5 r))
          (by sep_perm) (AtomSep.sepConj_elim_right _ _))
    haveI := hNoTpPre 12
    haveI := hNoTpPost 12
    refine abiCallOk_of_v4_tpidr (cc := cc7_1) (v4Spec := mkV4 12) (Nat.zero_le _)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
    intro tp args ab
    dsimp only [mkV4]
    split
    · rename_i a0 a1 a2 a3 a4 a5 a6
      dsimp only [allocaRes]
      wp_erased_enter; wp_erased_steps
      refine wpOps_call_ret64_erased (A := arm64V4Arch) (spec := svcSpec) (F := emp)
        (postBody := fun r => post7 a0 a1 a2 a3 a4 a5 a6 r)
        ⟨rfl, rfl, rfl⟩
        (by
          simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
            BitVec.zero_or, svcSpec, mkV4]
          exact Entails.refl _)
        (fun r => by
          simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
            BitVec.zero_or, svcSpec, mkV4]
          exact Entails.refl _)
        (fun rets hne => by
          simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
            BitVec.zero_or, svcSpec, mkV4]
          split
          · exact False.elim (hne _ rfl)
          · exact Entails.refl _)
        (fun r => ?_)
      wp_erased_steps
      dsimp only [syscall_cp_c_l2, allocaResAux]
      exact Entails.trans (by sep_perm) (AtomSep.bupd_intro _)
    · exact pure_sepConj_elim_left False.elim
  rw [hpl.sym_syscall_cp]
  let calleeSpec := mkV4 1
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec => sym = 0 ∧ cc = 1 ∧ spec = calleeSpec
      callsInd := fun _ _ _ => False }
  have hVen : ctx ⊢ AtomVeneersLoaded syscall_cpAtom pl := by
    refine Entails.trans (AtomSep.affine_elim _) (atomVeneersLoaded_of_relocs fun r hr _ => ?_)
    have h0 : r.offset = 0x00 := by revert r hr; decide
    rw [h0]; exact hpl.ven_syscall_cp
  have hLower := syscallCp_lowerSound onExit pl ctx envCtx hcp hVen
    (fun desc calleeCc sig spec hMem hCc hSig hCall => by
      simp only [syscallCp_hints, List.mem_singleton] at hMem; subst hMem
      change some cc7_1 = some calleeCc at hCc; cases hCc
      rw [callConvToCallSig?_cc7_1] at hSig; cases hSig
      rcases hCall with ⟨_, _, rfl⟩
      refine ⟨hpl.ndef_syscall_cp_c, ?_⟩
      simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
        BitVec.add_zero, hpl.sym_syscall_cp_c] using
        fnSpecAt_of_abiCallOk_v4 (cc := cc7_1) (stackNeed := 0)
          (callConvToCallSig?_cc7_1 0) rfl (Nat.le_refl 0)
          (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hCpCOk)
  have hAlloc : syscallCp_l2.allocas = [] := by
    rw [syscallCp_l2, (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]; rfl
  refine abiCallOk_of_v4_noTpidr_noAllocas (cc := syscallCp_cc) (v4Spec := mkV4 0) hAlloc
    (Nat.zero_le _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
  intro args ab
  dsimp only [mkV4]
  split
  · rename_i a0 a1 a2 a3 a4 a5 a6
    wp_erased_enter; wp_erased_steps
    refine wpTerm_tailCall_erased (A := arm64V4Arch) (spec := calleeSpec) (F := emp)
      ⟨rfl, rfl, rfl⟩ (Entails.of_eq (sepConj_emp _).symm) (fun _ => Entails.of_eq (sepConj_emp _))
  · exact pure_elim False.elim

private def syscallRetOkV4Spec (ccId : CallConvId) : V4CallSpec SepProp where
  cc := ccId
  pre := fun | [.int .w64 x0] => ⌜x0 < syscallErrThreshold⌝ | _ => ⌜False⌝
  post := fun args rets =>
    match rets with
    | [v] =>
      match args, v with
      | [.int .w64 x0], .int .w64 r => ⌜r = x0⌝
      | _, _ => ⌜False⌝
    | _ => ⌜False⌝

/-! ## 3. Musl `open` (`ENOENT` with concrete `ErrnoValOwn1 2#32`) -/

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
    fsResolveTargetIno? (resolveAtPath ({ tree := tree } : FsState) AT_FDCWD_W32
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
  haveI : ∀ a0 a1 a2 a3 a4 a5 a6,
      SepNoTpidr (sccpOpenatEnoentPre pathPtr dqFs dqPath tree pathBytes a0 a1 a2 a3 a4 a5 a6) := by
    intros; unfold sccpOpenatEnoentPre openatCap stdioOpenTok; infer_instance
  haveI : ∀ a0 a1 a2 a3 a4 a5 a6 r,
      SepNoTpidr (sccpOpenatEnoentPost pathPtr dqFs dqPath tree pathBytes a0 a1 a2 a3 a4 a5 a6 r) := by
    intros; unfold sccpOpenatEnoentPost openatCap stdioOpenTok; infer_instance
  refine sccp_v4_sym_ok hpl hctx (sccpOpenatEnoentPre pathPtr dqFs dqPath tree pathBytes)
    (sccpOpenatEnoentPost pathPtr dqFs dqPath tree pathBytes) fun pc0 rb hAl => ?_
  unfold sccpOpenatEnoentPre sccpOpenatEnoentPost
  refine Reaches.mono_pre
    (P' := ⌜rb.x8 = SYS_OPENAT ∧ rb.x0.truncate 32 = AT_FDCWD_W32 ∧ rb.x1 = pathPtr ∧
        checkOpenFlags (rb.x2.truncate 32) = none ∧ rb.x2.truncate 32 &&& O_CREAT_W32 = 0#32 ∧
        0#8 ∉ pathBytes ∧ pathBytes.length < PATH_MAX ∧ ValidRelFilePath (cStringOfBytes pathBytes) ∧
        tree.entries (normalizePath (cStringOfBytes pathBytes)) = none ∧
        fsResolveTargetIno? (resolveAtPath ({ tree := tree } : FsState) AT_FDCWD_W32
          (cStringOfBytes pathBytes)
          (followLast := !((rb.x2.truncate 32 &&& Arm64.arm64Abi.oNofollow.truncate 32) != 0#32))) =
          some none⌝ ∗
      ((∃ₛ rem : List (BitVec 8), stdinStream rem) ∗
        (codeAt pc0 (leBytes32 svc0InstrWord) ∗ regsOwn rb ∗ fdCredit 1 ∗
          fsTreeOwn dqFs tree ∗ ptsTo pathPtr dqPath (pathBytes ++ [0#8]))))
    (by unfold openatCap stdioOpenTok; sep_perm)
    (Reaches.pure_left fun ⟨hnr, hdfd, hpathPtr, hchk, hnocreat, hnul, hplen, hpath, hmiss, hres⟩ => ?_)
  rw [AtomSep.sepExists_sepConj_left]
  refine Reaches.exists_left fun rem => ?_
  subst hpathPtr
  have hStep := Reaches.step_sys_openat_enoent (onExit := onExit) (pc := pc0) (rb := rb)
    (dqFs := dqFs) (dqPath := dqPath) (tree := tree) (pathBytes := pathBytes) (rem := rem)
    hAl hnr hdfd hchk hnocreat hnul hplen hpath hmiss hres
  refine Reaches.mono_pre (by sep_perm) (Reaches.mono_post (fun pc' => ?_) hStep)
  refine sepConj_mono_right _ ?_
  refine Entails.trans ?_
    (sepExists_intro (fun r => regsOwn { rb with x0 := r } ∗
      ⌜r = -ENOENT⌝ ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ ptsTo rb.x1 dqPath (pathBytes ++ [0#8]))
      (-ENOENT))
  refine Entails.trans
    (Q := regsOwn { rb with x0 := -ENOENT } ∗ (fdCredit 1 ∗ stdinStream rem) ∗
      fsTreeOwn dqFs tree ∗ ptsTo rb.x1 dqPath (pathBytes ++ [0#8]))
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
        fsResolveTargetIno? (resolveAtPath ({ tree := tree } : FsState) AT_FDCWD_W32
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
        fsResolveTargetIno? (resolveAtPath ({ tree := tree } : FsState) AT_FDCWD_W32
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

/-! ## 4. Musl `read` & `write` on Local File Descriptors (`3 ≤ fd < maxOpenFds`) -/

private def readFileV4Spec (ccId : CallConvId) (fd : BitVec 64) (dqFs : Dfrac) (desc : FdEntry)
    (tree : FsTree) (content : List (BitVec 8)) : V4CallSpec SepProp where
  cc := ccId
  pre := fun
    | [.int .w64 x0, .int .w64 x1, .int .w64 x2] =>
      ⌜(x0.truncate 32).slt 0#32 = false ∧
        (x0.truncate 32).zeroExtend 64 = fd ∧
        3 ≤ fd.toNat ∧
        fd.toNat < FsState.maxOpenFds ∧
        desc.kind = .localFile ∧
        desc.accMode.canRead = true ∧
        (tree.inodes desc.ino).map (·.content) = some (.file content) ∧
        desc.offset + x2.toNat ≤ MAX_LFS_FILESIZE ∧
        x2.toNat ≤ MAX_RW_COUNT ∧
        (x2 = 0#64 → x1.toNat ≤ USER_VA_LIMIT)⌝ ∗
      fdOwn fd .full desc ∗
      fsTreeOwn dqFs tree ∗
      ptsToUninit x1 x2.toNat
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 _, .int .w64 x1, .int .w64 x2], [.int .w64 r] =>
      let chunk := (content.drop desc.offset).take x2.toNat
      ⌜r = BitVec.ofNat 64 chunk.length⌝ ∗
      fdOwn fd .full { desc with offset := desc.offset + chunk.length } ∗
      fsTreeOwn dqFs tree ∗
      ptsTo x1 .full chunk ∗
      ptsToUninit (x1 + BitVec.ofNat 64 chunk.length) (x2.toNat - chunk.length)
    | _, _ => ⌜False⌝

private def sccpReadFilePre (fd : BitVec 64) (dqFs : Dfrac) (desc : FdEntry)
    (tree : FsTree) (content : List (BitVec 8))
    (nr fdArg buf cnt _ _ _ : BitVec 64) : SepProp :=
  ⌜nr = SYS_READ ∧
    (fdArg.truncate 32).zeroExtend 64 = fd ∧
    3 ≤ fd.toNat ∧
    fd.toNat < FsState.maxOpenFds ∧
    desc.kind = .localFile ∧
    desc.accMode.canRead = true ∧
    (tree.inodes desc.ino).map (·.content) = some (.file content) ∧
    desc.offset + cnt.toNat ≤ MAX_LFS_FILESIZE ∧
    cnt.toNat ≤ MAX_RW_COUNT ∧
    (cnt = 0#64 → buf.toNat ≤ USER_VA_LIMIT)⌝ ∗
  fdOwn fd .full desc ∗
  fsTreeOwn dqFs tree ∗
  ptsToUninit buf cnt.toNat

private def sccpReadFilePost (fd : BitVec 64) (dqFs : Dfrac) (desc : FdEntry)
    (tree : FsTree) (content : List (BitVec 8))
    (_ _ buf cnt _ _ _ r : BitVec 64) : SepProp :=
  let chunk := (content.drop desc.offset).take cnt.toNat
  ⌜r = BitVec.ofNat 64 chunk.length⌝ ∗
  fdOwn fd .full { desc with offset := desc.offset + chunk.length } ∗
  fsTreeOwn dqFs tree ∗
  ptsTo buf .full chunk ∗
  ptsToUninit (buf + BitVec.ofNat 64 chunk.length) (cnt.toNat - chunk.length)

private def sccpReadFileV4Spec (ccId : CallConvId) (fd : BitVec 64) (dqFs : Dfrac) (desc : FdEntry)
    (tree : FsTree) (content : List (BitVec 8)) : V4CallSpec SepProp where
  cc := ccId
  pre := fun
    | [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4, .int .w64 a5, .int .w64 a6] =>
      sccpReadFilePre fd dqFs desc tree content a0 a1 a2 a3 a4 a5 a6
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4, .int .w64 a5, .int .w64 a6],
      [.int .w64 r] => sccpReadFilePost fd dqFs desc tree content a0 a1 a2 a3 a4 a5 a6 r
    | _, _ => ⌜False⌝

private theorem sccp_read_file_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fd : BitVec 64) (dqFs : Dfrac) (desc : FdEntry) (tree : FsTree) (content : List (BitVec 8))
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      { stackNeed := 0
        pre := fun rb => sccpReadFilePre fd dqFs desc tree content rb.x0 rb.x1 rb.x2 rb.x3 rb.x4 rb.x5 rb.x6
        post := fun rb rb' => sccpReadFilePost fd dqFs desc tree content rb.x0 rb.x1 rb.x2 rb.x3 rb.x4 rb.x5 rb.x6 rb'.x0 } := by
  haveI : ∀ a0 a1 a2 a3 a4 a5 a6, SepNoTpidr (sccpReadFilePre fd dqFs desc tree content a0 a1 a2 a3 a4 a5 a6) := by
    intros; unfold sccpReadFilePre; infer_instance
  haveI : ∀ a0 a1 a2 a3 a4 a5 a6 r, SepNoTpidr (sccpReadFilePost fd dqFs desc tree content a0 a1 a2 a3 a4 a5 a6 r) := by
    intros; unfold sccpReadFilePost; infer_instance
  refine sccp_v4_sym_ok hpl hctx (sccpReadFilePre fd dqFs desc tree content)
    (sccpReadFilePost fd dqFs desc tree content) fun pc0 rb hAl => ?_
  unfold sccpReadFilePre sccpReadFilePost
  refine Reaches.mono_pre
    (P' := ⌜rb.x8 = SYS_READ ∧ (rb.x0.truncate 32).zeroExtend 64 = fd ∧
        3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds ∧ desc.kind = .localFile ∧
        desc.accMode.canRead = true ∧
        (tree.inodes desc.ino).map (·.content) = some (.file content) ∧
        desc.offset + rb.x2.toNat ≤ MAX_LFS_FILESIZE ∧ rb.x2.toNat ≤ MAX_RW_COUNT ∧
        (rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT)⌝ ∗
      (codeAt pc0 (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ fdOwn fd .full desc ∗ fsTreeOwn dqFs tree ∗ ptsToUninit rb.x1 rb.x2.toNat)))
    (by sep_perm)
    (Reaches.pure_left fun ⟨hnr, hfd, h3, hmax, hkind, hread, hinoMap, hlfs, hrw, hzero⟩ => ?_)
  cases hino : tree.inodes desc.ino with
  | none => simp [hino] at hinoMap
  | some inode =>
    simp [hino] at hinoMap
    have hStep := Reaches.step_sys_read_file_uninit (onExit := onExit) (pc := pc0) (rb := rb)
      (fd := fd) (dqFs := dqFs) (desc := desc) (tree := tree) (inode := inode) (content := content)
      hAl hnr hfd h3 hmax hkind hread hino hinoMap hlfs hrw hzero
    refine Reaches.mono_post (fun pc' => ?_) hStep
    let chunk := (content.drop desc.offset).take rb.x2.toNat
    refine sepConj_mono_right _ ?_
    refine Entails.trans ?_
      (sepExists_intro (fun r => regsOwn { rb with x0 := r } ∗
        ⌜r = BitVec.ofNat 64 chunk.length⌝ ∗
        fdOwn fd .full { desc with offset := desc.offset + chunk.length } ∗
        fsTreeOwn dqFs tree ∗ ptsTo rb.x1 .full chunk ∗
        ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length))
        (BitVec.ofNat 64 chunk.length))
    refine Entails.trans (by sep_perm)
      (sepConj_mono_right _ (pure_sepConj_intro_left rfl (Entails.refl _)))

theorem musl_read_file_sym_ok_aux {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fd : BitVec 64) (dqFs : Dfrac) (desc : FdEntry) (tree : FsTree) (content : List (BitVec 8))
    (hrt_pl : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (_hcode : ctx ⊢ CodeAtomLoaded readAtom pl)
    (hsym_read : pl.symAddr "read" = pl.atomAddr readAtom.id)
    (_hven_cp : pl.veneerAt readAtom.id 0x28 = none)
    (_hven_ret : pl.veneerAt readAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.symAddr "read") ctx (muslReadFileSpec1 fd dqFs desc tree content) := by
  rw [hsym_read]
  let cpSpec := sccpReadFileV4Spec 1 fd dqFs desc tree content
  let retSpec := syscallRetOkV4Spec 2
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec =>
        (sym = 0 ∧ cc = 1 ∧ spec = cpSpec) ∨ (sym = 1 ∧ cc = 2 ∧ spec = retSpec)
      callsInd := fun _ _ _ => False }
  have hret_c : ctx ⊢ CodeAtomLoaded syscall_retAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hVen : ctx ⊢ AtomVeneersLoaded readAtom pl := by
    refine Entails.trans (AtomSep.affine_elim _) (atomVeneersLoaded_of_relocs fun r hr hk => ?_)
    have hall : ∀ r ∈ readAtom.relocs,
        (r.kind = .call26 ∨ r.kind = .jump26) → r.offset = 0x28 ∨ r.offset = 0x30 := by decide
    rcases hall r hr hk with h28 | h30
    · rw [h28]; exact _hven_cp
    · rw [h30]; exact _hven_ret
  have hLower := read_lowerSound onExit pl ctx envCtx _hcode hVen
    (fun descC calleeCc sig spec hMem hCc hSig hCall => by
      simp only [read_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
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
              (sccp_read_file_ok fd dqFs desc tree content hrt_pl hrt)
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
              (AbiCallOk.mono_ctx hret_c (syscall_ret_sym_fast_ok hrt_pl.sym_syscall_ret)))
  have hAlloc : read_l2.allocas = [] := by
    rw [read_l2, (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]; rfl
  refine abiCallOk_of_v4_noTpidr_noAllocas (cc := read_cc)
    (v4Spec := readFileV4Spec 0 fd dqFs desc tree content) hAlloc (Nat.le_refl 32)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
  intro args ab
  dsimp only [readFileV4Spec]
  split
  · rename_i fdArg buf cnt
    refine pure_sepConj_elim_left fun ⟨hslt, hfd, h3, hmax, hkind, hread, hino, hlfs, hrw, hzero⟩ => ?_
    wp_erased_enter; wp_erased_steps
    let chunk := (content.drop desc.offset).take cnt.toNat
    refine wpOps_call_ret64_erased (A := arm64V4Arch) (spec := cpSpec) (F := emp)
      (postBody := fun r =>
        ⌜r = BitVec.ofNat 64 chunk.length⌝ ∗
        fdOwn fd .full { desc with offset := desc.offset + chunk.length } ∗
        fsTreeOwn dqFs tree ∗ ptsTo buf .full chunk ∗
        ptsToUninit (buf + BitVec.ofNat 64 chunk.length) (cnt.toNat - chunk.length))
      (Or.inl ⟨rfl, rfl, rfl⟩)
      (by
        simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
          BitVec.zero_or, cpSpec, sccpReadFileV4Spec, sccpReadFilePre]
        rw [shl32_ashr32_eq_fd fdArg fd hslt hfd]
        exact Entails.trans (Entails.of_eq (sepConj_emp _).symm)
          (sepConj_mono_left emp (pure_sepConj_intro_left
            ⟨rfl, truncate32_fd_eq hmax, h3, hmax, hkind, hread, hino, hlfs, hrw, hzero⟩
            (Entails.refl _))))
      (fun r => by
        simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
          BitVec.zero_or, cpSpec, sccpReadFileV4Spec, sccpReadFilePost]
        exact Entails.refl _)
      (fun rets hne => by
        simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
          BitVec.zero_or, cpSpec, sccpReadFileV4Spec]
        split
        · exact False.elim (hne _ rfl)
        · exact Entails.refl _)
      (fun r => ?_)
    refine Entails.trans (Entails.of_eq (sepConj_emp _)) (pure_sepConj_elim_left fun hr => ?_)
    subst hr
    have hchunk_le : chunk.length ≤ MAX_RW_COUNT :=
      Nat.le_trans (List.length_take_le _ _) hrw
    have hlt_ret : BitVec.ofNat 64 chunk.length < syscallErrThreshold := by
      rw [BitVec.lt_def, BitVec.toNat_ofNat]
      have hmax_lt : MAX_RW_COUNT < syscallErrThreshold.toNat := by decide
      exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mod_le _ _) hchunk_le) hmax_lt
    wp_erased_steps
    refine wpTerm_tailCall_erased (A := arm64V4Arch) (spec := retSpec)
      (F := fdOwn fd .full { desc with offset := desc.offset + chunk.length } ∗
        fsTreeOwn dqFs tree ∗ ptsTo buf .full chunk ∗
        ptsToUninit (buf + BitVec.ofNat 64 chunk.length) (cnt.toNat - chunk.length))
      (Or.inr ⟨rfl, rfl, rfl⟩)
      (by simp only [retSpec, syscallRetOkV4Spec]; exact pure_sepConj_intro_left hlt_ret (Entails.refl _))
      (fun rets => by
        simp only [retSpec, syscallRetOkV4Spec]
        rcases rets with _ | ⟨v, _ | _⟩
        · exact pure_sepConj_elim_left False.elim
        · cases v with
          | int w rv =>
            cases w <;> first
              | exact pure_sepConj_elim_left False.elim
              | exact pure_sepConj_elim_left fun hrv => pure_sepConj_intro_left hrv (Entails.refl _)
          | _ => exact pure_sepConj_elim_left False.elim
        · exact pure_sepConj_elim_left False.elim)
  · exact pure_elim False.elim

private def writeFileV4Spec (ccId : CallConvId) (fd : BitVec 64) (dqBuf : Dfrac) (desc : FdEntry)
    (tree : FsTree) (content writeBytes : List (BitVec 8)) : V4CallSpec SepProp where
  cc := ccId
  pre := fun
    | [.int .w64 x0, .int .w64 x1, .int .w64 x2] =>
      ⌜(x0.truncate 32).slt 0#32 = false ∧
        (x0.truncate 32).zeroExtend 64 = fd ∧
        3 ≤ fd.toNat ∧
        fd.toNat < FsState.maxOpenFds ∧
        desc.kind = .localFile ∧
        desc.accMode.canWrite = true ∧
        desc.append = false ∧
        (tree.inodes desc.ino).map (·.content) = some (.file content) ∧
        (∀ p, tree.pathOf desc.ino = some p → p.isEmpty = false ∧ tree.lookupName p = some desc.ino) ∧
        writeBytes.length = x2.toNat ∧
        desc.offset + writeBytes.length ≤ FS_SAFE_MAX_FILESIZE ∧
        writeBytes.length ≤ MAX_RW_COUNT ∧
        (writeBytes = [] → x1.toNat ≤ USER_VA_LIMIT)⌝ ∗
      fdOwn fd .full desc ∗
      fsTreeOwn .full tree ∗
      ptsTo x1 dqBuf writeBytes
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 _, .int .w64 x1, .int .w64 x2], [.int .w64 r] =>
      let newContent := spliceFileWrite content desc.offset writeBytes
      ⌜r = x2⌝ ∗
      fdOwn fd .full { desc with offset := desc.offset + writeBytes.length } ∗
      fsTreeOwn .full (tree.updateInode desc.ino (fun inode => { inode with content := .file newContent })) ∗
      ptsTo x1 dqBuf writeBytes
    | _, _ => ⌜False⌝

private def sccpWriteFilePre (fd : BitVec 64) (dqBuf : Dfrac) (desc : FdEntry)
    (tree : FsTree) (content writeBytes : List (BitVec 8))
    (nr fdArg buf cnt _ _ _ : BitVec 64) : SepProp :=
  ⌜nr = SYS_WRITE ∧
    (fdArg.truncate 32).zeroExtend 64 = fd ∧
    3 ≤ fd.toNat ∧
    fd.toNat < FsState.maxOpenFds ∧
    desc.kind = .localFile ∧
    desc.accMode.canWrite = true ∧
    desc.append = false ∧
    (tree.inodes desc.ino).map (·.content) = some (.file content) ∧
    (∀ p, tree.pathOf desc.ino = some p → p.isEmpty = false ∧ tree.lookupName p = some desc.ino) ∧
    writeBytes.length = cnt.toNat ∧
    desc.offset + writeBytes.length ≤ FS_SAFE_MAX_FILESIZE ∧
    writeBytes.length ≤ MAX_RW_COUNT ∧
    (writeBytes = [] → buf.toNat ≤ USER_VA_LIMIT)⌝ ∗
  fdOwn fd .full desc ∗
  fsTreeOwn .full tree ∗
  ptsTo buf dqBuf writeBytes

private def sccpWriteFilePost (fd : BitVec 64) (dqBuf : Dfrac) (desc : FdEntry)
    (tree : FsTree) (content writeBytes : List (BitVec 8))
    (_ _ buf cnt _ _ _ r : BitVec 64) : SepProp :=
  let newContent := spliceFileWrite content desc.offset writeBytes
  ⌜r = cnt⌝ ∗
  fdOwn fd .full { desc with offset := desc.offset + writeBytes.length } ∗
  fsTreeOwn .full (tree.updateInode desc.ino (fun inode => { inode with content := .file newContent })) ∗
  ptsTo buf dqBuf writeBytes

private def sccpWriteFileV4Spec (ccId : CallConvId) (fd : BitVec 64) (dqBuf : Dfrac)
    (desc : FdEntry) (tree : FsTree) (content writeBytes : List (BitVec 8)) : V4CallSpec SepProp where
  cc := ccId
  pre := fun
    | [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4, .int .w64 a5, .int .w64 a6] =>
      sccpWriteFilePre fd dqBuf desc tree content writeBytes a0 a1 a2 a3 a4 a5 a6
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4, .int .w64 a5, .int .w64 a6],
      [.int .w64 r] => sccpWriteFilePost fd dqBuf desc tree content writeBytes a0 a1 a2 a3 a4 a5 a6 r
    | _, _ => ⌜False⌝

private theorem sccp_write_file_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fd : BitVec 64) (dqBuf : Dfrac) (desc : FdEntry) (tree : FsTree)
    (content writeBytes : List (BitVec 8))
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      { stackNeed := 0
        pre := fun rb => sccpWriteFilePre fd dqBuf desc tree content writeBytes rb.x0 rb.x1 rb.x2 rb.x3 rb.x4 rb.x5 rb.x6
        post := fun rb rb' => sccpWriteFilePost fd dqBuf desc tree content writeBytes rb.x0 rb.x1 rb.x2 rb.x3 rb.x4 rb.x5 rb.x6 rb'.x0 } := by
  haveI : ∀ a0 a1 a2 a3 a4 a5 a6, SepNoTpidr (sccpWriteFilePre fd dqBuf desc tree content writeBytes a0 a1 a2 a3 a4 a5 a6) := by
    intros; unfold sccpWriteFilePre; infer_instance
  haveI : ∀ a0 a1 a2 a3 a4 a5 a6 r, SepNoTpidr (sccpWriteFilePost fd dqBuf desc tree content writeBytes a0 a1 a2 a3 a4 a5 a6 r) := by
    intros; unfold sccpWriteFilePost; infer_instance
  refine sccp_v4_sym_ok hpl hctx (sccpWriteFilePre fd dqBuf desc tree content writeBytes)
    (sccpWriteFilePost fd dqBuf desc tree content writeBytes) fun pc0 rb hAl => ?_
  unfold sccpWriteFilePre sccpWriteFilePost
  refine Reaches.mono_pre
    (P' := ⌜rb.x8 = SYS_WRITE ∧ (rb.x0.truncate 32).zeroExtend 64 = fd ∧
        3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds ∧ desc.kind = .localFile ∧
        desc.accMode.canWrite = true ∧ desc.append = false ∧
        (tree.inodes desc.ino).map (·.content) = some (.file content) ∧
        (∀ p, tree.pathOf desc.ino = some p → p.isEmpty = false ∧ tree.lookupName p = some desc.ino) ∧
        writeBytes.length = rb.x2.toNat ∧
        desc.offset + writeBytes.length ≤ FS_SAFE_MAX_FILESIZE ∧
        writeBytes.length ≤ MAX_RW_COUNT ∧
        (writeBytes = [] → rb.x1.toNat ≤ USER_VA_LIMIT)⌝ ∗
      (codeAt pc0 (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ fdOwn fd .full desc ∗ fsTreeOwn .full tree ∗ ptsTo rb.x1 dqBuf writeBytes)))
    (by sep_perm)
    (Reaches.pure_left fun ⟨hnr, hfd, h3, hmax, hkind, hwrite, happ, hinoMap, hpath, hlen, hsafe, hrw, hzero⟩ => ?_)
  cases hino : tree.inodes desc.ino with
  | none => simp [hino] at hinoMap
  | some inode =>
    simp [hino] at hinoMap
    have hStep := Reaches.step_sys_write_file (onExit := onExit) (pc := pc0) (rb := rb)
      (fd := fd) (dqBuf := dqBuf) (desc := desc) (tree := tree) (inode := inode)
      (content := content) (writeBytes := writeBytes)
      hAl hnr hfd h3 hmax hkind hwrite happ hino hinoMap hpath hlen hsafe hrw hzero
    refine Reaches.mono_post (fun pc' => ?_) hStep
    let newContent := spliceFileWrite content desc.offset writeBytes
    have hUpd : tree.updateInode desc.ino (fun inode => { inode with content := .file newContent }) =
        tree.setInode desc.ino (some { inode with content := .file newContent }) := by
      simp [FsTree.updateInode, hino]
    refine sepConj_mono_right _ ?_
    refine Entails.trans ?_
      (sepExists_intro (fun r => regsOwn { rb with x0 := r } ∗
        ⌜r = rb.x2⌝ ∗
        fdOwn fd .full { desc with offset := desc.offset + writeBytes.length } ∗
        fsTreeOwn .full (tree.updateInode desc.ino (fun inode => { inode with content := .file newContent })) ∗
        ptsTo rb.x1 dqBuf writeBytes) rb.x2)
    rw [hUpd]
    refine Entails.trans (by sep_perm)
      (sepConj_mono_right _ (pure_sepConj_intro_left rfl (Entails.refl _)))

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
  rw [hsym_write]
  let cpSpec := sccpWriteFileV4Spec 1 fd dqBuf desc tree content writeBytes
  let retSpec := syscallRetOkV4Spec 2
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec =>
        (sym = 0 ∧ cc = 1 ∧ spec = cpSpec) ∨ (sym = 1 ∧ cc = 2 ∧ spec = retSpec)
      callsInd := fun _ _ _ => False }
  have hret_c : ctx ⊢ CodeAtomLoaded syscall_retAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hVen : ctx ⊢ AtomVeneersLoaded writeAtom pl := by
    refine Entails.trans (AtomSep.affine_elim _) (atomVeneersLoaded_of_relocs fun r hr hk => ?_)
    have hall : ∀ r ∈ writeAtom.relocs,
        (r.kind = .call26 ∨ r.kind = .jump26) → r.offset = 0x28 ∨ r.offset = 0x30 := by decide
    rcases hall r hr hk with h28 | h30
    · rw [h28]; exact _hven_cp
    · rw [h30]; exact _hven_ret
  have hLower := write_lowerSound onExit pl ctx envCtx _hcode hVen
    (fun descC calleeCc sig spec hMem hCc hSig hCall => by
      simp only [write_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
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
              (sccp_write_file_ok fd dqBuf desc tree content writeBytes hrt_pl hrt)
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
              (AbiCallOk.mono_ctx hret_c (syscall_ret_sym_fast_ok hrt_pl.sym_syscall_ret)))
  have hAlloc : write_l2.allocas = [] := by
    rw [write_l2, (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]; rfl
  refine abiCallOk_of_v4_noTpidr_noAllocas (cc := write_cc)
    (v4Spec := writeFileV4Spec 0 fd dqBuf desc tree content writeBytes) hAlloc (Nat.le_refl 32)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
  intro args ab
  dsimp only [writeFileV4Spec]
  split
  · rename_i fdArg buf cnt
    refine pure_sepConj_elim_left fun ⟨hslt, hfd, h3, hmax, hkind, hwrite, happ, hino, hpath, hlen, hsafe, hrw, hzero⟩ => ?_
    wp_erased_enter; wp_erased_steps
    let newContent := spliceFileWrite content desc.offset writeBytes
    refine wpOps_call_ret64_erased (A := arm64V4Arch) (spec := cpSpec) (F := emp)
      (postBody := fun r =>
        ⌜r = cnt⌝ ∗
        fdOwn fd .full { desc with offset := desc.offset + writeBytes.length } ∗
        fsTreeOwn .full (tree.updateInode desc.ino (fun inode => { inode with content := .file newContent })) ∗
        ptsTo buf dqBuf writeBytes)
      (Or.inl ⟨rfl, rfl, rfl⟩)
      (by
        simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
          BitVec.zero_or, cpSpec, sccpWriteFileV4Spec, sccpWriteFilePre]
        rw [shl32_ashr32_eq_fd fdArg fd hslt hfd]
        exact Entails.trans (Entails.of_eq (sepConj_emp _).symm)
          (sepConj_mono_left emp (pure_sepConj_intro_left
            ⟨rfl, truncate32_fd_eq hmax, h3, hmax, hkind, hwrite, happ, hino, hpath, hlen, hsafe, hrw, hzero⟩
            (Entails.refl _))))
      (fun r => by
        simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
          BitVec.zero_or, cpSpec, sccpWriteFileV4Spec, sccpWriteFilePost]
        exact Entails.refl _)
      (fun rets hne => by
        simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
          BitVec.zero_or, cpSpec, sccpWriteFileV4Spec]
        split
        · exact False.elim (hne _ rfl)
        · exact Entails.refl _)
      (fun r => ?_)
    refine Entails.trans (Entails.of_eq (sepConj_emp _)) (pure_sepConj_elim_left fun hr => ?_)
    subst r
    have hlt_ret : cnt < syscallErrThreshold := by
      rw [BitVec.lt_def, ← hlen]
      have hmax_lt : MAX_RW_COUNT < syscallErrThreshold.toNat := by decide
      exact Nat.lt_of_le_of_lt hrw hmax_lt
    wp_erased_steps
    refine wpTerm_tailCall_erased (A := arm64V4Arch) (spec := retSpec)
      (F := fdOwn fd .full { desc with offset := desc.offset + writeBytes.length } ∗
        fsTreeOwn .full (tree.updateInode desc.ino (fun inode => { inode with content := .file newContent })) ∗
        ptsTo buf dqBuf writeBytes)
      (Or.inr ⟨rfl, rfl, rfl⟩)
      (by simp only [retSpec, syscallRetOkV4Spec]; exact pure_sepConj_intro_left hlt_ret (Entails.refl _))
      (fun rets => by
        simp only [retSpec, syscallRetOkV4Spec]
        rcases rets with _ | ⟨v, _ | _⟩
        · exact pure_sepConj_elim_left False.elim
        · cases v with
          | int w rv =>
            cases w <;> first
              | exact pure_sepConj_elim_left False.elim
              | exact pure_sepConj_elim_left fun hrv => pure_sepConj_intro_left hrv (Entails.refl _)
          | _ => exact pure_sepConj_elim_left False.elim
        · exact pure_sepConj_elim_left False.elim)
  · exact pure_elim False.elim

/-! ## 5. `RawVecInner<u8>::finish_grow` (`ioFinishGrowAtom`, ProofLib V5) -/

private abbrev regsOfGpr : List (BitVec 64) → MachineRegs
  | [] => default
  | [x0] => { (default : MachineRegs) with x0 }
  | [x0, x1] => { (default : MachineRegs) with x0, x1 }
  | [x0, x1, x2] => { (default : MachineRegs) with x0, x1, x2 }
  | [x0, x1, x2, x3] => { (default : MachineRegs) with x0, x1, x2, x3 }
  | _ => default

private abbrev gprPre (spec : AbiSpec) (xs : List (BitVec 64)) : SepProp :=
  spec.pre (regsOfGpr xs)

private abbrev gprPost (spec : AbiSpec) (xs rs : List (BitVec 64)) : SepProp :=
  spec.post (regsOfGpr xs) (regsOfGpr rs)

private abbrev fgSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr rustReallocSym
  | 1 => pl.symAddr rustNoAllocShimSym
  | 2 => pl.symAddr rustAllocSym
  | _ => pl.atomAddr ioFinishGrowAtom.id

private theorem resolveTarget_sym_zero (pl : LinkPlacement) (name : String) :
    pl.resolveTarget (.sym name false) 0 = pl.symAddr name := by
  simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
    AtomSep.ObjLink.LinkPlacement.targetBase]
  exact BitVec.add_zero _

private theorem ptsToUninit_split24 (p : BitVec 64) :
    ptsToUninit p 24 ⊢
      ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 := by
  rw [show (24 : Nat) = 8 + 16 from rfl, AtomSep.ptsToUninit_add (by decide)]
  rw [show (16 : Nat) = 8 + 8 from rfl, AtomSep.ptsToUninit_add (by decide)]
  have h16 : p + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = p + 16#64 := by bv_omega
  rw [h16]
  sep_cancel

private theorem bit63_zero_of_lt {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    x &&& 0x8000000000000000#64 = 0#64 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_and, BitVec.getElem_zero]
  by_cases hi63 : i = 63
  · subst hi63
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_lt_two_pow hx, Bool.false_and]
  · have hm : (0x8000000000000000#64 : BitVec 64)[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]
      change Nat.testBit (2 ^ 63) i = false
      rw [Nat.testBit_two_pow]
      simp [Ne.symm hi63]
    rw [hm, Bool.and_false]

private theorem entails_pure_left_pair {φ : Prop} {A B Q : SepProp}
    (h : φ → (A ∗ B) ⊢ Q) :
    ((⌜φ⌝ ∗ A) ∗ B) ⊢ Q := by
  refine Entails.trans (by sep_cancel : ((⌜φ⌝ ∗ A) ∗ B) ⊢ ⌜φ⌝ ∗ (A ∗ B)) ?_
  exact pure_sepConj_elim_left h

private def fgFreshHints : Arm64AtomHints := killBlocksHints cliIoReadHelper_hints [2]
private def fgFreshL1 : V4Fn := killBlocksFn cliIoReadHelper_l1 [2]
private def fgFreshL2 : V4Fn := killBlocksFn cliIoReadHelper_l2 [2]

private theorem fgFresh_atom_ok :
    checkArm64Atom ioFinishGrowAtom cliIoReadHelper_ccTable fgFreshHints fgFreshL1 = true := by
  decide +kernel

private theorem fgFresh_l2_ok :
    ProofLib.V4.L2.checkRaise .erased fgFreshL1 ProofLib.V4.L2.L2Hints.default fgFreshL2 = true := by
  decide +kernel

private theorem fgFresh_noTls : fnUsesTlsBase fgFreshL1 = false := by decide +kernel

private def fgReallocHints : Arm64AtomHints := killBlocksHints cliIoReadHelper_hints [6]
private def fgReallocL1 : V4Fn := killBlocksFn cliIoReadHelper_l1 [6]
private def fgReallocL2 : V4Fn := killBlocksFn cliIoReadHelper_l2 [6]

private theorem fgRealloc_atom_ok :
    checkArm64Atom ioFinishGrowAtom cliIoReadHelper_ccTable fgReallocHints fgReallocL1 = true := by
  decide +kernel

private theorem fgRealloc_l2_ok :
    ProofLib.V4.L2.checkRaise .erased fgReallocL1 ProofLib.V4.L2.L2Hints.default fgReallocL2 = true := by
  decide +kernel

private theorem fgRealloc_noTls : fnUsesTlsBase fgReallocL1 = false := by decide +kernel

private theorem fg_live_prog_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    (deadIds : List Nat) (maxCallee : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded ioFinishGrowAtom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded ioFinishGrowAtom (killBlocksHints cliIoReadHelper_hints deadIds) pl)
    (hChk : checkArm64Atom ioFinishGrowAtom cliIoReadHelper_ccTable
      (killBlocksHints cliIoReadHelper_hints deadIds) (killBlocksFn cliIoReadHelper_l1 deadIds) = true)
    (hL2 : ProofLib.V4.L2.checkRaise .erased
      (killBlocksFn cliIoReadHelper_l1 deadIds) ProofLib.V4.L2.L2Hints.default
      (killBlocksFn cliIoReadHelper_l2 deadIds) = true)
    (hNoTls : fnUsesTlsBase (killBlocksFn cliIoReadHelper_l1 deadIds) = false)
    (hSymEq : ext.symAddr = fgSymAddr pl) (hCcEq : ext.callConvs = cliIoReadHelper_ccTable)
    (hExt : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hS0 : stackOf 0 ≤ maxCallee) (hS1 : stackOf 1 ≤ maxCallee) (hS2 : stackOf 2 ≤ maxCallee)
    (hS3 : stackOf 3 = 32 + maxCallee) :
    Arm64ProgLinked onExit ctx
      (MidProg.add MidProg.empty 3
        { fn := killBlocksFn cliIoReadHelper_l2 deadIds, cc := 0, abPred := fun _ => True })
      ext stackOf .sysv := by
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (by rw [hCcEq]; rfl) ?_
  intro envCtx _ _ _ hCalls
  rw [hSymEq, hS3]
  refine arm64NoTpidr_to_with ?_
  have hRef := ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased ctx
    (inferInstance : SepPersistent ctx)
    (killBlocksFn cliIoReadHelper_l1 deadIds) (killBlocksFn cliIoReadHelper_l2 deadIds)
    ProofLib.V4.L2.L2Hints.default
    (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
    (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch) hL2
  have hAlloc : (killBlocksFn cliIoReadHelper_l2 deadIds).allocas =
      (killBlocksFn cliIoReadHelper_l1 deadIds).allocas := by
    dsimp only [killBlocksFn, cliIoReadHelper_l2]
    exact (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2
  have hLow1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit ioFinishGrowAtom pl
    ctx cliIoReadHelper_ccTable cliIoReadHelper_cc
    (killBlocksHints cliIoReadHelper_hints deadIds) (killBlocksFn cliIoReadHelper_l1 deadIds)
    envCtx maxCallee (fun d => stackOf d.sym) rfl (fun _ h => h) hNoTls hCode hVen hChk
    (by
      intro d hd
      simp only [killBlocksHints, cliIoReadHelper_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> dsimp only <;> assumption)
    (by
      intro desc calleeCc sig spec hmem hLook hSig hCall
      simp only [killBlocksHints, cliIoReadHelper_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rw [← hCcEq] at hLook
      rcases hmem with rfl | rfl | rfl
      · dsimp only at hLook hSig hCall ⊢
        rw [resolveTarget_sym_zero]
        have hFn := hCalls 0 1 calleeCc sig spec hLook hSig hCall
        rw [hSymEq] at hFn; exact ⟨rfl, hFn⟩
      · dsimp only at hLook hSig hCall ⊢
        rw [resolveTarget_sym_zero]
        have hFn := hCalls 1 2 calleeCc sig spec hLook hSig hCall
        rw [hSymEq] at hFn; exact ⟨rfl, hFn⟩
      · dsimp only at hLook hSig hCall ⊢
        rw [resolveTarget_sym_zero]
        have hFn := hCalls 2 3 calleeCc sig spec hLook hSig hCall
        rw [hSymEq] at hFn; exact ⟨rfl, hFn⟩)
  exact (Arm64AbiLowerSoundTermNoTpidrWith.of_refines
    (fnHi := killBlocksFn cliIoReadHelper_l2 deadIds)
    (fnLo := killBlocksFn cliIoReadHelper_l1 deadIds)
    hAlloc (Entails.refl _) hRef hLow1).forget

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
  let stackOf : SymId → Nat
    | 0 => 0
    | 1 => 0
    | 2 => allocStackNeed
    | _ => 32 + allocStackNeed
  let allocSpec := rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed
  let targetSpec := finishGrowU8FreshSpec m.Heap m.Block outPtr physAvail slotsAvail allocStackNeed
  let shimV4 : V4CallSpec SepProp := mkV4GprSpec 2 0 0 (fun _ => emp) (fun _ _ => emp)
  let allocV4 : V4CallSpec SepProp := mkV4GprSpec 3 2 1 (gprPre allocSpec) (gprPost allocSpec)
  let ext : Arm64EnvCtx :=
    ((Arm64EnvCtx.empty (fgSymAddr pl) cliIoReadHelper_ccTable).withCall 1 2 shimV4).withCall 2 3 allocV4
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (hPrev := arm64ExtSound_withCall_abiCallOk_gpr
        (hPrev := arm64ExtSound_empty (fgSymAddr pl) cliIoReadHelper_ccTable stackOf)
        (hCc := rfl) (hStack := Nat.le_refl 0)
        (hPre := fun _ => Entails.refl _) (hPost := fun _ _ => Entails.refl _) (hOk := hshim))
      (hCc := rfl) (hStack := Nat.le_refl allocStackNeed)
      (hPre := fun _ => Entails.refl _) (hPost := fun _ _ => Entails.refl _) (hOk := halloc)
  have hVen : ctx ⊢ AtomLiveVeneersLoaded ioFinishGrowAtom fgFreshHints pl := by
    refine Entails.trans (AtomSep.affine_elim _) (atomLiveVeneersLoaded_of_relocs fun r hr _ hLive => ?_)
    have hrel : r.offset = 40 ∨ r.offset = 84 ∨ r.offset = 96 :=
      (by decide : ∀ r ∈ ioFinishGrowAtom.relocs, r.offset = 40 ∨ r.offset = 84 ∨ r.offset = 96) r hr
    rcases hrel with h40 | h84 | h96
    · rw [h40] at hLive; simp [isLiveAtomOffset, fgFreshHints, killBlocksHints, cliIoReadHelper_hints] at hLive
    · rw [h84]; exact _hven_shim
    · rw [h96]; exact _hven_alloc
  have hLinked := fg_live_prog_linked [2] allocStackNeed _hcode hVen fgFresh_atom_ok fgFresh_l2_ok
    fgFresh_noTls rfl rfl hExtSound (Nat.zero_le _) (Nat.zero_le _) (Nat.le_refl _) rfl
  refine abiCallOk_of_wpProgCall_gpr (sym := 3) (ccId := 0) (nArgs := 4) (nRets := 1) (tp := 0#64)
    hLinked rfl (Nat.le_refl _) (gprPre targetSpec) (gprPost targetSpec)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hlen
  dsimp only [gprPre, gprPost, targetSpec, finishGrowU8FreshSpec, regsOfGpr]
  refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
  refine pure_sepConj_elim_left fun ⟨hx0, hout_ne, hout_al, hout_bnd, hx1, hreq_pos, hreq_max, hphys, hslots⟩ => ?_
  subst x0 x1
  have hreq_lt63 : x3.toNat < 2 ^ 63 :=
    Nat.lt_of_le_of_lt hreq_max (by dsimp [MAX_MALLOC_REQ]; decide)
  have hbit63 : x3 &&& 0x8000000000000000#64 = 0#64 := bit63_zero_of_lt hreq_lt63
  have hx3_ne0 : x3 ≠ 0#64 := by intro h; rw [h] at hreq_pos; simp at hreq_pos
  prog_inline; intro ab _; dsimp only [List.map]; prog_enter
  prog_steps_block; prog_branch_false
  prog_steps_block; prog_enter; prog_steps_block; prog_branch_false
  prog_steps_block
  refine wpProgOps_call_ext_gpr0 (xs := []) (F := ptsToUninit outPtr 24 ∗ m.Heap physAvail slotsAvail)
    rfl (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) rfl rfl (by sep_cancel) ?_
  prog_steps_block
  refine wpProgOps_call_ext_gpr1 (xs := [x3, 1#64]) (F := ptsToUninit outPtr 24)
    rfl (Or.inl ⟨rfl, rfl, rfl⟩) rfl rfl
    (by
      dsimp only [gprPre, allocSpec, rdlAllocSpec, regsOfGpr]
      sep_cancel
      exact ⟨hreq_pos, hreq_max, by decide, hreq_pos, hphys, hslots⟩)
    ?_
  intro newPtr
  dsimp only [gprPost, allocSpec, rdlAllocSpec, regsOfGpr]
  refine entails_pure_left_pair fun ⟨hnp_ne, hnp_al, hnp_va, hnp_bnd⟩ => ?_
  prog_steps_block; prog_branch_true
  refine Entails.trans (sepConj_mono_right _ (ptsToUninit_split24 outPtr)) ?_
  prog_steps_block
  dsimp only [matchGprList]
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, ProofLib.V4.Val.encodeLE, ptsToU64]
  refine Entails.trans ?_ (sepExists_intro _ newPtr)
  sep_cancel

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
  let stackOf : SymId → Nat
    | 0 => reallocStackNeed
    | 1 => 0
    | 2 => 0
    | _ => 32 + reallocStackNeed
  let mkReallocSpec (oldReq : Nat) :=
    rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed
  let targetSpec :=
    finishGrowU8ReallocSpec m.Heap m.Block outPtr oldPtr bs physAvail slotsAvail reallocStackNeed
  let mkReallocV4 (oldReq : Nat) : V4CallSpec SepProp :=
    mkV4GprSpec 1 4 1 (gprPre (mkReallocSpec oldReq)) (gprPost (mkReallocSpec oldReq))
  let ext : Arm64EnvCtx :=
    { symAddr := fgSymAddr pl
      callConvs := cliIoReadHelper_ccTable
      calls := fun s cId sp => s = 0 ∧ cId = 1 ∧ ∃ oldReq, sp = mkReallocV4 oldReq
      callsInd := fun _ _ _ => False }
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    intro s cId cc sig sp hCall hLook hSig
    rcases hCall with ⟨rfl, rfl, oldReq, rfl⟩
    have hcc : cc = aapcs64CallConv 4 1 0 0 false := Option.some.inj hLook.symm
    subst hcc
    have hsig : sig = AtomSep.ABI.V2.CallSig.c 4 1 reallocStackNeed .sysv :=
      Option.some.inj hSig.symm
    subst hsig
    exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl reallocStackNeed)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) (hrealloc oldReq)
  have hVen : ctx ⊢ AtomLiveVeneersLoaded ioFinishGrowAtom fgReallocHints pl := by
    refine Entails.trans (AtomSep.affine_elim _) (atomLiveVeneersLoaded_of_relocs fun r hr _ hLive => ?_)
    have hrel : r.offset = 40 ∨ r.offset = 84 ∨ r.offset = 96 :=
      (by decide : ∀ r ∈ ioFinishGrowAtom.relocs, r.offset = 40 ∨ r.offset = 84 ∨ r.offset = 96) r hr
    rcases hrel with h40 | h84 | h96
    · rw [h40]; exact _hven_realloc
    · rw [h84] at hLive; simp [isLiveAtomOffset, fgReallocHints, killBlocksHints, cliIoReadHelper_hints] at hLive
    · rw [h96] at hLive; simp [isLiveAtomOffset, fgReallocHints, killBlocksHints, cliIoReadHelper_hints] at hLive
  have hLinked := fg_live_prog_linked [6] reallocStackNeed _hcode hVen fgRealloc_atom_ok fgRealloc_l2_ok
    fgRealloc_noTls rfl rfl hExtSound (Nat.le_refl _) (Nat.zero_le _) (Nat.zero_le _) rfl
  refine abiCallOk_of_wpProgCall_gpr (sym := 3) (ccId := 0) (nArgs := 4) (nRets := 1) (tp := 0#64)
    hLinked rfl (Nat.le_refl _) (gprPre targetSpec) (gprPost targetSpec)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hlen
  dsimp only [gprPre, gprPost, targetSpec, finishGrowU8ReallocSpec, regsOfGpr]
  refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
  refine pure_sepConj_elim_left fun ⟨hx0, hout_ne, hout_al, hout_bnd, hx1_ne, hx2, hold_ne,
      hbs_le, hold_le, hreq_pos, hreq_max, hphys, hslots⟩ => ?_
  subst x0 x2
  have hreq_lt63 : x3.toNat < 2 ^ 63 :=
    Nat.lt_of_le_of_lt hreq_max (by dsimp [MAX_MALLOC_REQ]; decide)
  have hbit63 : x3 &&& 0x8000000000000000#64 = 0#64 := bit63_zero_of_lt hreq_lt63
  prog_inline; intro ab _; dsimp only [List.map]; prog_enter
  prog_steps_block; prog_branch_false
  prog_steps_block; prog_branch_false
  prog_steps_block
  refine wpProgOps_call_ext_gpr1 (xs := [oldPtr, x1, 1#64, x3]) (F := ptsToUninit outPtr 24)
    rfl ⟨rfl, rfl, x1.toNat, rfl⟩ rfl rfl
    (by
      dsimp only [gprPre, mkReallocSpec, rdlReallocGrowSpec, regsOfGpr]
      sep_cancel
      exact ⟨rfl, hold_ne, by decide, hreq_pos, hbs_le, hold_le, hreq_pos, hreq_max, hphys, hslots⟩)
    ?_
  intro newPtr
  dsimp only [gprPost, mkReallocSpec, rdlReallocGrowSpec, regsOfGpr]
  refine entails_pure_left_pair fun ⟨hnp_ne, hnp_al, hnp_va, hnp_bnd⟩ => ?_
  prog_steps_block; prog_branch_true
  refine Entails.trans (sepConj_mono_right _ (ptsToUninit_split24 outPtr)) ?_
  prog_steps_block
  dsimp only [matchGprList]
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, ProofLib.V4.Val.encodeLE, ptsToU64]
  refine Entails.trans ?_ (sepExists_intro _ newPtr)
  sep_cancel

end LibsignalBinary.Proofs.Cli.IoBase1
