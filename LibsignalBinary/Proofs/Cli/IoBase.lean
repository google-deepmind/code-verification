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
public import LibsignalBinary.Proofs.Cli.Base
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.IoBase1
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5IoBase1Decomp
import GeneratedLean.VDec.CliV5IoReadHelperDecomp

/-!
# CLI Process I/O Base Primitives & `write_stdout` (`LibsignalBinary.Proofs.Cli.IoBase`)

Establishes the shared placement/context bundle and low-level contracts for `libsignal_cli_io`
([LibsignalBinary](../../../README.md)):
1. `IoPlacement` & `IoLoadedCtx` over `GeneratedLean.CliAtoms` + `RuntimeLoadedCtx`,
2. Concrete-value `ErrnoValOwn` (`__errno_location` + `muslOpenEnoentValSpec` yielding `ENOENT = 2`),
3. Musl `read` and `write` contracts on open local file descriptors `3 ≤ fd < maxOpenFds`
   (`muslReadFileSpec` & `muslWriteFileSpec`),
4. Crate-local `RawVecInner<u8>::finish_grow` (`ioFinishGrowAtom` fresh + realloc, ProofLib V5),
5. `libsignal_cli_io::write_stdout` (`ioWriteStdoutAtom`, chunked `SYS_write` loop, ProofLib V5).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.IoBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs
  CodeAtomLoaded ptsTo ptsToU32 ptsToU64 ptsToUninit tpidrOwn emp
  fdOwn fsTreeOwn stdoutStream
  ValidRelFilePath cStringOfBytes fsResolveTargetIno? spliceFileWrite
  ptsTo_append sepExists_intro sepExists_mono
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open VerifiedLibraries.MuslRust (
  readAtom writeAtom errno_locationAtom
  ErrnoOwn syscallErrThreshold errnoLocationSpec errno_location_sym_ok
  muslStdoutWriteSpec write_sym_ok
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.RustStd (
  rustAllocSym rustDeallocSym rustReallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rdlAllocSpec rdlReallocGrowSpec
)
open LibsignalBinary.Proofs.Runtime.Defs (
  finishGrowU8FreshSpec finishGrowU8ReallocSpec openatCap
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Cli.IoBase1 (
  musl_open_enoent_val_ok_aux musl_read_file_sym_ok_aux musl_write_file_sym_ok_aux
)
open LibsignalBinary.Generated.Cli (
  rNvCs4gLz47EVBAN_16libsignal_cli_io10read_stdinAtom
  rNvCs4gLz47EVBAN_16libsignal_cli_io10write_fileAtom
  rNvCs4gLz47EVBAN_16libsignal_cli_io12write_stdoutAtom
  rNvCs4gLz47EVBAN_16libsignal_cli_io9read_fileAtom
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs4gLz47EVBAN_16libsignal_cli_ioAtom
)
open ProofLib.V4 (SymId CallConvId Val V4CallSpec wpBlockTerm)
open ProofLib.Arm64.V4 (Arm64EnvCtx aapcs64CallConv arm64V4Arch)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open ProofLib.Core.V5 (MidProg)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked
  arm64NoTpidr_to_with
  arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr
  arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_gpr fnSpecAt_of_abiCallOk_gpr
  wpProgOps_call_ext_gpr0 wpProgOps_call_ext_gpr1
)
open GeneratedLean.VDec.CliV5IoBase1Decomp (
  cliIoBase1_ccTable cliIoBase1_hints cliIoBase1_l2 cliIoBase1_lowerSoundWith
)
open GeneratedLean.VDec.CliV5IoReadHelperDecomp (
  cliIoReadHelper_ccTable cliIoReadHelper_hints cliIoReadHelper_l2 cliIoReadHelper_lowerSoundWith
)

/-! ## 1. Symbol Constants, Placement Invariants, and Code Context -/

/-- Mangled symbol name for `libsignal_cli_io::read_stdin`. -/
@[expose] def readStdinSym : String :=
  "_RNvCs4gLz47EVBAN_16libsignal_cli_io10read_stdin"

/-- Mangled symbol name for `libsignal_cli_io::write_file`. -/
@[expose] def writeFileSym : String :=
  "_RNvCs4gLz47EVBAN_16libsignal_cli_io10write_file"

/-- Mangled symbol name for `libsignal_cli_io::write_stdout`. -/
@[expose] def writeStdoutSym : String :=
  "_RNvCs4gLz47EVBAN_16libsignal_cli_io12write_stdout"

/-- Mangled symbol name for `libsignal_cli_io::read_file`. -/
@[expose] def readFileSym : String :=
  "_RNvCs4gLz47EVBAN_16libsignal_cli_io9read_file"

abbrev ioReadStdinAtom := rNvCs4gLz47EVBAN_16libsignal_cli_io10read_stdinAtom
abbrev ioWriteFileAtom := rNvCs4gLz47EVBAN_16libsignal_cli_io10write_fileAtom
abbrev ioWriteStdoutAtom := rNvCs4gLz47EVBAN_16libsignal_cli_io12write_stdoutAtom
abbrev ioReadFileAtom := rNvCs4gLz47EVBAN_16libsignal_cli_io9read_fileAtom
abbrev ioFinishGrowAtom :=
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs4gLz47EVBAN_16libsignal_cli_ioAtom

/-- Static placement invariants for `libsignal_cli_io` and its musl/allocator dependencies. -/
structure IoPlacement (pl : LinkPlacement) : Prop where
  runtime : RuntimePlacement pl := by exact {}
  sym_read_stdin : pl.symAddr readStdinSym = pl.atomAddr ioReadStdinAtom.id := by decide
  sym_write_file : pl.symAddr writeFileSym = pl.atomAddr ioWriteFileAtom.id := by decide
  sym_write_stdout : pl.symAddr writeStdoutSym = pl.atomAddr ioWriteStdoutAtom.id := by decide
  sym_read_file : pl.symAddr readFileSym = pl.atomAddr ioReadFileAtom.id := by decide
  sym_read : pl.symAddr "read" = pl.atomAddr readAtom.id := by decide
  sym_write : pl.symAddr "write" = pl.atomAddr writeAtom.id := by decide
  sym_errno_loc2 : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtom.id := by decide
  ndef_rust_dealloc : pl.undefWeak rustDeallocSym = false := by decide
  ven_read_cp : pl.veneerAt readAtom.id 0x28 = none := by decide
  ven_read_ret : pl.veneerAt readAtom.id 0x30 = none := by decide
  ven_write_cp : pl.veneerAt writeAtom.id 0x28 = none := by decide
  ven_write_ret : pl.veneerAt writeAtom.id 0x30 = none := by decide
  ven_fg_realloc : pl.veneerAt ioFinishGrowAtom.id 40 = none := by decide
  ven_fg_shim : pl.veneerAt ioFinishGrowAtom.id 84 = none := by decide
  ven_fg_alloc : pl.veneerAt ioFinishGrowAtom.id 96 = none := by decide
  ven_write_stdout_write : pl.veneerAt ioWriteStdoutAtom.id 72 = none := by decide
  ven_write_stdout_errno : pl.veneerAt ioWriteStdoutAtom.id 84 = none := by decide
  ven_write_file_open : pl.veneerAt ioWriteFileAtom.id 128 = none := by decide
  ven_write_file_errno1 : pl.veneerAt ioWriteFileAtom.id 136 = none := by decide
  ven_write_file_write : pl.veneerAt ioWriteFileAtom.id 208 = none := by decide
  ven_write_file_errno2 : pl.veneerAt ioWriteFileAtom.id 220 = none := by decide
  ven_write_file_close : pl.veneerAt ioWriteFileAtom.id 264 = none := by decide
  ven_read_stdin_read : pl.veneerAt ioReadStdinAtom.id 84 = none := by decide
  ven_read_stdin_errno : pl.veneerAt ioReadStdinAtom.id 96 = none := by decide
  ven_read_stdin_memcpy : pl.veneerAt ioReadStdinAtom.id 216 = none := by decide
  ven_read_stdin_fg : pl.veneerAt ioReadStdinAtom.id 280 = none := by decide
  ven_read_stdin_dealloc : pl.veneerAt ioReadStdinAtom.id 416 = none := by decide
  ven_read_file_open : pl.veneerAt ioReadFileAtom.id 132 = none := by decide
  ven_read_file_errno1 : pl.veneerAt ioReadFileAtom.id 140 = none := by decide
  ven_read_file_errno2 : pl.veneerAt ioReadFileAtom.id 156 = none := by decide
  ven_read_file_read : pl.veneerAt ioReadFileAtom.id 228 = none := by decide
  ven_read_file_errno3 : pl.veneerAt ioReadFileAtom.id 240 = none := by decide
  ven_read_file_memcpy : pl.veneerAt ioReadFileAtom.id 360 = none := by decide
  ven_read_file_fg : pl.veneerAt ioReadFileAtom.id 432 = none := by decide
  ven_read_file_dealloc : pl.veneerAt ioReadFileAtom.id 496 = none := by decide
  ven_read_file_close : pl.veneerAt ioReadFileAtom.id 504 = none := by decide

/-- Persistent code context for `libsignal_cli_io` (`RuntimeLoadedCtx` + `read`/`write` + the 5
`libsignal_cli_io` atoms). -/
@[expose] def IoLoadedCtx (pl : LinkPlacement) : SepProp :=
  RuntimeLoadedCtx pl ∗
  CodeAtomLoaded readAtom pl ∗
  CodeAtomLoaded writeAtom pl ∗
  CodeAtomLoaded ioReadStdinAtom pl ∗
  CodeAtomLoaded ioWriteFileAtom pl ∗
  CodeAtomLoaded ioWriteStdoutAtom pl ∗
  CodeAtomLoaded ioReadFileAtom pl ∗
  CodeAtomLoaded ioFinishGrowAtom pl

instance instSepPersistentIoLoadedCtx (pl : LinkPlacement) :
    SepPersistent (IoLoadedCtx pl) := by
  unfold IoLoadedCtx
  infer_instance

/-! ## 2. Arithmetic Helper -/

theorem fd_slt_zero_false {fd : BitVec 64} (h : fd.toNat < FsState.maxOpenFds) :
    (fd.truncate 32).slt 0#32 = false := by
  have hlt : fd.toNat < 2 ^ 31 := by dsimp [FsState.maxOpenFds] at h; omega
  have htr : (fd.truncate 32).toNat = fd.toNat := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  unfold BitVec.slt BitVec.toInt
  have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
  rw [htr, h0]
  have hcond : 2 * fd.toNat < 2 ^ 32 := by omega
  simp only [hcond, ↓reduceIte, show (2 * 0 < 2 ^ 32) from by decide,
    decide_eq_false_iff_not]
  omega

/-! ## 3. Concrete-Value `ErrnoValOwn` & `musl_open_enoent_val_ok` -/

/-- Thread-local `errno` slot holding the concrete 32-bit value `val`. -/
@[expose] def ErrnoValOwn (val : BitVec 32) : SepProp :=
  ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full val

theorem errnoValOwn_entails_errnoOwn (val : BitVec 32) :
    ErrnoValOwn val ⊢ ErrnoOwn := by
  unfold ErrnoValOwn ErrnoOwn
  refine sepExists_mono fun tp => ?_
  exact sepExists_intro (fun v => tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full v) val

/-- `AbiSpec` for `__errno_location()` given `tpidrOwn .discarded tp` in context. -/
@[expose] def errnoLocationPtrSpec (tp : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ rb' => ⌜rb'.x0 = tp - 0xa4#64⌝

/-- `__errno_location` (`2` underscores) returns `tp - 0xa4#64`. -/
theorem errno_location_two_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (tp : BitVec 64)
    (hsym_errno : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtom.id) :
    AbiCallOk onExit (pl.symAddr "__errno_location")
      (CodeAtomLoaded errno_locationAtom pl ∗ tpidrOwn .discarded tp)
      (errnoLocationPtrSpec tp) := by
  refine AbiCallOk.absorb_pers_ctx ?_
  refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_)
    (errno_location_sym_ok (onExit := onExit) tp hsym_errno)
  · dsimp only [errnoLocationSpec, AbiSpec.withPersCtx, errnoLocationPtrSpec]
    exact Nat.le_refl 0
  · dsimp only [AbiSpec.withPersCtx, errnoLocationPtrSpec, errnoLocationSpec]
    sep_cancel
  · dsimp only [AbiSpec.withPersCtx, errnoLocationPtrSpec, errnoLocationSpec]
    sep_cancel

/-- Refined `open` contract on a missing path (`O_RDONLY | O_CLOEXEC` without `O_CREAT`) exposing
`ErrnoValOwn 2#32` (`ENOENT = 2`) in the postcondition (`stackNeed := 112`). -/
@[expose] def muslOpenEnoentValSpec (pathPtr : BitVec 64) (dqFs dqPath : Dfrac)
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
    ErrnoValOwn 2#32

/-- Musl `open(pathPtr, O_RDONLY | O_CLOEXEC)` on a missing path sets `errno := ENOENT` (`2#32`)
and returns `-1#64` (`0-sorry`). -/
theorem musl_open_enoent_val_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (pathPtr : BitVec 64) (dqFs dqPath : Dfrac) (tree : FsTree)
    (pathBytes : List (BitVec 8))
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "open") ctx
      (muslOpenEnoentValSpec pathPtr dqFs dqPath tree pathBytes) :=
  musl_open_enoent_val_ok_aux pathPtr dqFs dqPath tree pathBytes hpl hctx

/-! ## 4. Musl `read` & `write` Contracts on Local File Descriptors (`3 ≤ fd < maxOpenFds`) -/

/-- `AbiSpec` for musl `read(fd, buf, count)` on an open local file `3 ≤ fd < maxOpenFds`
(`count ≤ MAX_RW_COUNT`, `stackNeed := 32`). -/
@[expose] def muslReadFileSpec (fd : BitVec 64) (dqFs : Dfrac) (desc : FdEntry)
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

/-- Musl `read` (`readAtom`) satisfies `muslReadFileSpec` (`0-sorry`). -/
theorem musl_read_file_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fd : BitVec 64) (dqFs : Dfrac) (desc : FdEntry)
    (tree : FsTree) (content : List (BitVec 8))
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "read") ctx
      (muslReadFileSpec fd dqFs desc tree content) :=
  musl_read_file_sym_ok_aux fd dqFs desc tree content
    hpl.runtime (Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel))
    hpl.sym_read hpl.ven_read_cp hpl.ven_read_ret

/-- `AbiSpec` for musl `write(fd, buf, count)` on an open local file `3 ≤ fd < maxOpenFds`
(`count = writeBytes.length ≤ MAX_RW_COUNT`, `stackNeed := 32`). -/
@[expose] def muslWriteFileSpec (fd : BitVec 64) (dqBuf : Dfrac) (desc : FdEntry)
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

/-- Musl `write` (`writeAtom`) satisfies `muslWriteFileSpec` (`0-sorry`). -/
theorem musl_write_file_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fd : BitVec 64) (dqBuf : Dfrac) (desc : FdEntry)
    (tree : FsTree) (content writeBytes : List (BitVec 8))
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "write") ctx
      (muslWriteFileSpec fd dqBuf desc tree content writeBytes) :=
  musl_write_file_sym_ok_aux fd dqBuf desc tree content writeBytes
    hpl.runtime (Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel))
    hpl.sym_write hpl.ven_write_cp hpl.ven_write_ret

/-! ## 5. Shared ProofLib V5 Helpers & `RawVecInner<u8>::finish_grow` (`ioFinishGrowAtom`) -/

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

private theorem fg_veneers_loaded {pl : LinkPlacement} {ctx : SepProp}
    (hpl : IoPlacement pl) :
    ctx ⊢ AtomVeneersLoaded ioFinishGrowAtom pl := by
  refine Entails.trans (by sep_cancel : ctx ⊢ emp) ?_
  refine atomVeneersLoaded_of_relocs fun r hr _ => ?_
  have hrel : r.offset = 40 ∨ r.offset = 84 ∨ r.offset = 96 :=
    (by decide : ∀ r ∈ ioFinishGrowAtom.relocs, r.offset = 40 ∨ r.offset = 84 ∨ r.offset = 96) r hr
  rcases hrel with h | h | h <;> rw [h]
  · exact hpl.ven_fg_realloc
  · exact hpl.ven_fg_shim
  · exact hpl.ven_fg_alloc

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

private theorem resolveTarget_sym_zero (pl : LinkPlacement) (name : String) :
    pl.resolveTarget (.sym name false) 0 = pl.symAddr name := by
  simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
    AtomSep.ObjLink.LinkPlacement.targetBase]
  exact BitVec.add_zero _

private theorem entails_pure_left_pair {φ : Prop} {A B Q : SepProp}
    (h : φ → (A ∗ B) ⊢ Q) :
    ((⌜φ⌝ ∗ A) ∗ B) ⊢ Q := by
  refine Entails.trans (by sep_cancel : ((⌜φ⌝ ∗ A) ∗ B) ⊢ ⌜φ⌝ ∗ (A ∗ B)) ?_
  exact AtomSep.pure_sepConj_elim_left h

private theorem fg_prog_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    (maxCallee : Nat) (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl)
    (hSymEq : ext.symAddr = fgSymAddr pl) (hCcEq : ext.callConvs = cliIoReadHelper_ccTable)
    (hExt : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hS0 : stackOf 0 ≤ maxCallee) (hS1 : stackOf 1 ≤ maxCallee) (hS2 : stackOf 2 ≤ maxCallee)
    (hS3 : stackOf 3 = 32 + maxCallee) :
    Arm64ProgLinked onExit ctx
      (MidProg.add MidProg.empty 3 { fn := cliIoReadHelper_l2, cc := 0, abPred := fun _ => True })
      ext stackOf .sysv := by
  have hCode : ctx ⊢ CodeAtomLoaded ioFinishGrowAtom pl :=
    Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  have hVen : ctx ⊢ AtomVeneersLoaded ioFinishGrowAtom pl := fg_veneers_loaded hpl
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (by rw [hCcEq]; rfl) ?_
  intro envCtx _ _ _ hCalls
  rw [hSymEq, hS3]
  refine arm64NoTpidr_to_with ?_
  refine (cliIoReadHelper_lowerSoundWith onExit pl ctx envCtx maxCallee
    (fun d => stackOf d.sym) hCode hVen ?_ ?_).forget
  · intro d hd
    simp only [cliIoReadHelper_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> dsimp only <;> assumption
  · intro desc calleeCc sig spec hmem hLook hSig hCall
    simp only [cliIoReadHelper_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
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
      rw [hSymEq] at hFn; exact ⟨rfl, hFn⟩

/-- Crate-local `ioFinishGrowAtom` satisfies `finishGrowU8FreshSpec` (`0-sorry`). -/
theorem io_finish_grow_u8_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr : BitVec 64)
    (physAvail slotsAvail allocStackNeed : Nat)
    (hpl : IoPlacement pl)
    (hctx : ctx ⊢ IoLoadedCtx pl)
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
  have hLinked := fg_prog_linked allocStackNeed hpl hctx rfl rfl hExtSound
    (Nat.zero_le _) (Nat.zero_le _) (Nat.le_refl _) rfl
  refine abiCallOk_of_wpProgCall_gpr (sym := 3) (ccId := 0) (nArgs := 4) (nRets := 1) (tp := 0#64)
    hLinked rfl (Nat.le_refl _) (gprPre targetSpec) (gprPost targetSpec)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hlen
  dsimp only [gprPre, gprPost, targetSpec, finishGrowU8FreshSpec, regsOfGpr]
  refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
  refine AtomSep.pure_sepConj_elim_left fun ⟨hx0, hout_ne, hout_al, hout_bnd, hx1, hreq_pos, hreq_max, hphys, hslots⟩ => ?_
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
  refine Entails.trans (AtomSep.sepConj_mono_right _ (ptsToUninit_split24 outPtr)) ?_
  prog_steps_block
  dsimp only [matchGprList]
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, ProofLib.V4.Val.encodeLE, ptsToU64]
  refine Entails.trans ?_ (sepExists_intro _ newPtr)
  sep_cancel

/-- Crate-local `ioFinishGrowAtom` satisfies `finishGrowU8ReallocSpec` (`0-sorry`). -/
theorem io_finish_grow_u8_realloc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hpl : IoPlacement pl)
    (hctx : ctx ⊢ IoLoadedCtx pl)
    (hrealloc :
      ∀ oldReq : Nat,
        AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
          (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail
            reallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr ioFinishGrowAtom.id) ctx
      (finishGrowU8ReallocSpec m.Heap m.Block outPtr oldPtr bs physAvail slotsAvail
        reallocStackNeed) := by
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
  have hLinked := fg_prog_linked reallocStackNeed hpl hctx rfl rfl hExtSound
    (Nat.le_refl _) (Nat.zero_le _) (Nat.zero_le _) rfl
  refine abiCallOk_of_wpProgCall_gpr (sym := 3) (ccId := 0) (nArgs := 4) (nRets := 1) (tp := 0#64)
    hLinked rfl (Nat.le_refl _) (gprPre targetSpec) (gprPost targetSpec)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hlen
  dsimp only [gprPre, gprPost, targetSpec, finishGrowU8ReallocSpec, regsOfGpr]
  refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
  refine AtomSep.pure_sepConj_elim_left fun ⟨hx0, hout_ne, hout_al, hout_bnd, hx1_ne, hx2, hold_ne,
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
  refine Entails.trans (AtomSep.sepConj_mono_right _ (ptsToUninit_split24 outPtr)) ?_
  prog_steps_block
  dsimp only [matchGprList]
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, ProofLib.V4.Val.encodeLE, ptsToU64]
  refine Entails.trans ?_ (sepExists_intro _ newPtr)
  sep_cancel

/-! ## 6. `libsignal_cli_io::write_stdout` (`ioWriteStdoutAtom`, ProofLib V5) -/

/-- `AbiSpec` for `libsignal_cli_io::write_stdout(bytes: &[u8]) -> Result<(), IoError>`:
writes all of `bytes` to `stdoutStream` in `≤ 0x7ffff000`-byte chunks and returns `0#64` (`Ok(())`,
`stackNeed := 96`). -/
@[expose] def writeStdoutSpec (basePtr : BitVec 64) (dq : Dfrac)
    (bytes outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    ⌜rb.x0 = basePtr ∧
      rb.x1.toNat = bytes.length ∧
      basePtr.toNat + bytes.length ≤ 2 ^ 64⌝ ∗
    ptsTo basePtr dq bytes ∗
    stdoutStream outBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsTo basePtr dq bytes ∗
    stdoutStream (outBytes ++ bytes)

#derive_abi_frames writeStdoutSpec

private abbrev wsSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr "write"
  | 1 => pl.symAddr "__errno_location"
  | _ => pl.atomAddr ioWriteStdoutAtom.id

private theorem ws_veneers_loaded {pl : LinkPlacement} {ctx : SepProp}
    (hpl : IoPlacement pl) :
    ctx ⊢ AtomVeneersLoaded ioWriteStdoutAtom pl := by
  refine Entails.trans (by sep_cancel : ctx ⊢ emp) ?_
  refine atomVeneersLoaded_of_relocs fun r hr _ => ?_
  have hrel : r.offset = 72 ∨ r.offset = 84 :=
    (by decide : ∀ r ∈ ioWriteStdoutAtom.relocs, r.offset = 72 ∨ r.offset = 84) r hr
  rcases hrel with h | h <;> rw [h]
  · exact hpl.ven_write_stdout_write
  · exact hpl.ven_write_stdout_errno

private theorem bv_sub_of_le64 {a b : Nat} (ha : a < 2 ^ 64) (hle : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  have hb : b < 2 ^ 64 := Nat.lt_of_le_of_lt hle ha
  rw [BitVec.toNat_sub_of_le]
  · simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le a b) ha)]
  · rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    exact hle

/-- `libsignal_cli_io::write_stdout` (`ioWriteStdoutAtom`) satisfies `writeStdoutSpec` (`0-sorry`). -/
theorem write_stdout_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (basePtr : BitVec 64) (dq : Dfrac) (bytes outBytes : List (BitVec 8))
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr ioWriteStdoutAtom.id) ctx
      (writeStdoutSpec basePtr dq bytes outBytes) := by
  let stackOf : SymId → Nat
    | 0 => 32
    | 1 => 0
    | _ => 96
  let mkWriteV4 (chunk curOut : List (BitVec 8)) : V4CallSpec SepProp :=
    mkV4GprSpec 1 3 1 (gprPre (muslStdoutWriteSpec dq chunk curOut))
      (gprPost (muslStdoutWriteSpec dq chunk curOut))
  let targetSpec := writeStdoutSpec basePtr dq bytes outBytes
  let ext : Arm64EnvCtx :=
    { symAddr := wsSymAddr pl
      callConvs := cliIoBase1_ccTable
      calls := fun s cId sp => s = 0 ∧ cId = 1 ∧ ∃ chunk curOut, sp = mkWriteV4 chunk curOut
      callsInd := fun _ _ _ => False }
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    intro s cId cc sig sp hCall hLook hSig
    rcases hCall with ⟨rfl, rfl, chunk, curOut, rfl⟩
    have hcc : cc = aapcs64CallConv 3 1 0 0 false := Option.some.inj hLook.symm
    subst hcc
    have hsig : sig = AtomSep.ABI.V2.CallSig.c 3 1 32 .sysv := Option.some.inj hSig.symm
    subst hsig
    exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl 32)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
      (AbiCallOk.mono_ctx
        (Entails.trans hctx (by unfold IoLoadedCtx RuntimeLoadedCtx; sep_cancel))
        (write_sym_ok dq chunk curOut
          hpl.sym_write hpl.runtime.sym_syscall_cp hpl.runtime.sym_syscall_cp_c
          hpl.runtime.ndef_syscall_cp_c hpl.runtime.sym_syscall_ret
          hpl.runtime.ven_syscall_cp hpl.ven_write_cp hpl.ven_write_ret))
  let P : MidProg :=
    MidProg.add MidProg.empty 2 { fn := cliIoBase1_l2, cc := 0, abPred := fun _ => True }
  have hCode : ctx ⊢ CodeAtomLoaded ioWriteStdoutAtom pl :=
    Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  have hVen : ctx ⊢ AtomVeneersLoaded ioWriteStdoutAtom pl := ws_veneers_loaded hpl
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExtSound) rfl ?_
    intro envCtx _ _ _ hCalls
    refine arm64NoTpidr_to_with ?_
    refine (cliIoBase1_lowerSoundWith onExit pl ctx envCtx 32
      (fun d => stackOf d.sym) hCode hVen ?_ ?_).forget
    · intro d hd
      simp only [cliIoBase1_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> (dsimp only; simp only [stackOf]; omega)
    · intro desc calleeCc sig spec hmem hLook hSig hCall
      simp only [cliIoBase1_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · dsimp only at hLook hSig hCall ⊢
        rw [resolveTarget_sym_zero]
        exact ⟨rfl, hCalls 0 1 calleeCc sig spec hLook hSig hCall⟩
      · dsimp only at hLook hSig hCall ⊢
        rw [resolveTarget_sym_zero]
        exact ⟨rfl, hCalls 1 2 calleeCc sig spec hLook hSig hCall⟩
  refine abiCallOk_of_wpProgCall_gpr (sym := 2) (ccId := 0) (nArgs := 2) (nRets := 1) (tp := 0#64)
    hLinked rfl (Nat.le_refl _) (gprPre targetSpec) (gprPost targetSpec)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hlen
  dsimp only [gprPre, gprPost, targetSpec, writeStdoutSpec, regsOfGpr]
  refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
  refine AtomSep.pure_sepConj_elim_left fun ⟨hx0, hx1_len, hbase_bnd⟩ => ?_
  subst x0
  have hlen_lt : bytes.length < 2 ^ 64 := by rw [← hx1_len]; exact x1.isLt
  have hx1_eq : x1 = BitVec.ofNat 64 bytes.length := by rw [← hx1_len]; simp
  subst x1
  prog_inline; intro ab _; dsimp only [List.map]; prog_enter
  prog_pure_n 6; prog_steps 2
  let loopInv (n : Nat) (args : List Val) : SepProp :=
    ∃ₛ written : Nat,
      ⌜written ≤ bytes.length ∧ bytes.length - written ≤ n ∧
        args = [.int .w64 (BitVec.ofNat 64 bytes.length), .int .w64 basePtr,
          .int .w64 (BitVec.ofNat 64 written), .int .w64 0x7ffff000#64]⌝ ∗
      ptsTo basePtr dq bytes ∗
      stdoutStream (outBytes ++ bytes.take written)
  refine Entails.trans
    (Q := loopInv bytes.length
      [.int .w64 (BitVec.ofNat 64 bytes.length), .int .w64 basePtr,
       .int .w64 0#64, .int .w64 0x7ffff000#64]) ?_ ?_
  · dsimp only [loopInv]
    refine Entails.trans ?_ (sepExists_intro _ 0)
    simp only [List.take, List.append_nil]
    sep_cancel
    exact ⟨Nat.zero_le _, Nat.le_refl _, trivial⟩
  · refine (Nat.strongRecOn (motive := fun n => ∀ args, loopInv n args ⊢
      wpBlockTerm _ .erased _ _ cliIoBase1_l2 ab _ _ _ 1 args) bytes.length ?_) _
    intro n ih args
    dsimp only [loopInv]
    refine AtomSep.sepExists_elim fun written => ?_
    refine AtomSep.pure_sepConj_elim_left fun ⟨hw_le, hfuel, hargs⟩ => ?_
    subst hargs
    have hw64 : written < 2 ^ 64 := Nat.lt_of_le_of_lt hw_le hlen_lt
    prog_enter; prog_steps_block
    by_cases hw_done : written = bytes.length
    · subst hw_done
      have hule : (BitVec.ofNat 64 bytes.length).ule (BitVec.ofNat 64 bytes.length) = true := by
        simp [BitVec.ule]
      simp only [hule, ↓reduceIte]
      prog_steps_block
      rw [List.take_length]
      dsimp only [matchGprList, gprPost, regsOfGpr]
      sep_cancel
    · have hw_lt : written < bytes.length := by omega
      have hnot_le : ¬ (BitVec.ofNat 64 bytes.length ≤ BitVec.ofNat 64 written) := by
        rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hlen_lt, Nat.mod_eq_of_lt hw64]
        omega
      prog_branch_false
      let rem := bytes.length - written
      let want := min rem MAX_RW_COUNT
      have hmax_val : MAX_RW_COUNT = 0x7ffff000 := rfl
      have hwant_pos : 1 ≤ want := by dsimp only [want, rem]; omega
      have hwant_le_rem : want ≤ rem := Nat.min_le_left _ _
      have hwant_le_max : want ≤ MAX_RW_COUNT := Nat.min_le_right _ _
      have hwant64 : want < 2 ^ 64 := by omega
      have hrem64 : rem < 2 ^ 64 := by dsimp only [rem]; omega
      have hmax64 : MAX_RW_COUNT < 2 ^ 64 := by decide
      have hwant_bv :
          (if (BitVec.ofNat 64 bytes.length - BitVec.ofNat 64 written).ult 0x7ffff000#64 = true
           then BitVec.ofNat 64 bytes.length - BitVec.ofNat 64 written
           else 0x7ffff000#64) = BitVec.ofNat 64 want := by
        rw [bv_sub_of_le64 hlen_lt hw_le]
        change (if (BitVec.ofNat 64 rem).ult (BitVec.ofNat 64 MAX_RW_COUNT) = true
                then BitVec.ofNat 64 rem else BitVec.ofNat 64 MAX_RW_COUNT) = BitVec.ofNat 64 want
        have hlt_iff : ((BitVec.ofNat 64 rem).ult (BitVec.ofNat 64 MAX_RW_COUNT) = true) ↔ rem < MAX_RW_COUNT := by
          rw [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem64, Nat.mod_eq_of_lt hmax64]
        by_cases hlt : rem < MAX_RW_COUNT
        · simp [hlt_iff.mpr hlt, want, Nat.min_eq_left (Nat.le_of_lt hlt)]
        · simp [show ¬ ((BitVec.ofNat 64 rem).ult (BitVec.ofNat 64 MAX_RW_COUNT) = true) from
            fun h => hlt (hlt_iff.mp h), want, Nat.min_eq_right (Nat.le_of_not_lt hlt)]
      prog_steps_block
      let chunk := (bytes.drop written).take want
      have htl_w : (bytes.take written).length = written := List.length_take_of_le hw_le
      have hchunk_len : chunk.length = want := by
        dsimp only [chunk]; rw [List.length_take, List.length_drop]; omega
      have hbytes_eq :
          bytes = bytes.take written ++ (chunk ++ bytes.drop (written + want)) := by
        dsimp only [chunk]
        rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
      have hsplit1 := ptsTo_append (addr := basePtr) (dq := dq)
        (bs1 := bytes.take written) (bs2 := chunk ++ bytes.drop (written + want))
        (by rw [htl_w, List.length_append, hchunk_len, List.length_drop]; omega)
      have hsplit2 := ptsTo_append (addr := basePtr + BitVec.ofNat 64 written) (dq := dq)
        (bs1 := chunk) (bs2 := bytes.drop (written + want))
        (by rw [hchunk_len, List.length_drop]; omega)
      rw [htl_w] at hsplit1
      rw [hchunk_len] at hsplit2
      have hpts_split :
          ptsTo basePtr dq bytes =
            (ptsTo basePtr dq (bytes.take written) ∗
             ptsTo (basePtr + BitVec.ofNat 64 written) dq chunk ∗
             ptsTo (basePtr + BitVec.ofNat 64 written + BitVec.ofNat 64 want) dq
               (bytes.drop (written + want))) :=
        (congrArg (ptsTo basePtr dq) hbytes_eq).trans (hsplit1.trans (congrArg _ hsplit2))
      refine wpProgOps_call_ext_gpr1
        (xs := [1#64, basePtr + BitVec.ofNat 64 written, BitVec.ofNat 64 want])
        (F := ptsTo basePtr dq (bytes.take written) ∗
              ptsTo (basePtr + BitVec.ofNat 64 written + BitVec.ofNat 64 want) dq
                (bytes.drop (written + want)))
        rfl ⟨rfl, rfl, chunk, outBytes ++ bytes.take written, rfl⟩
        (by simp [ProofLib.V4.envGetList, hwant_bv]) rfl
        (by
          dsimp only [gprPre, muslStdoutWriteSpec, regsOfGpr]
          rw [hpts_split]
          sep_cancel
          refine ⟨rfl, ?_, ?_, ?_⟩
          · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwant64, hchunk_len]
          · rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwant64]
            exact Nat.lt_of_le_of_lt hwant_le_max (by decide)
          · intro hnil; rw [hnil] at hchunk_len; simp at hchunk_len; omega)
        ?_
      intro r0
      dsimp only [gprPost, muslStdoutWriteSpec, regsOfGpr]
      refine entails_pure_left_pair fun hr0 => ?_
      have hmin_want : min chunk.length MAX_RW_COUNT = want := by
        rw [hchunk_len]; exact Nat.min_eq_left hwant_le_max
      rw [hmin_want] at hr0
      subst hr0
      have hwant_ne0 : BitVec.ofNat 64 want ≠ 0#64 := by
        intro h
        have hz := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwant64] at hz
        change want = 0 at hz; omega
      have hwant_lt63 : (BitVec.ofNat 64 want).toNat < 2 ^ 63 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwant64]; omega
      have hwant_bit63 : BitVec.ofNat 64 want &&& 0x8000000000000000#64 = 0#64 :=
        bit63_zero_of_lt hwant_lt63
      prog_steps_block; prog_branch_false
      prog_steps_block; prog_branch_true
      prog_steps_block; prog_branch_true
      have hadd_ww :
          BitVec.ofNat 64 want + BitVec.ofNat 64 written = BitVec.ofNat 64 (written + want) := by
        apply BitVec.eq_of_toNat_eq
        have hww64 : written + want < 2 ^ 64 := by omega
        simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwant64,
              Nat.mod_eq_of_lt hw64, Nat.mod_eq_of_lt hww64, Nat.add_comm]
      have hchunk_take : chunk.take (min chunk.length MAX_RW_COUNT) = chunk := by
        rw [hmin_want, List.take_of_length_le (Nat.le_of_eq hchunk_len)]
      have hout_eq :
          (outBytes ++ bytes.take written) ++ chunk.take (min chunk.length MAX_RW_COUNT) =
            outBytes ++ bytes.take (written + want) := by
        rw [hchunk_take, List.append_assoc]
        congr 1
        dsimp only [chunk]
        exact (List.take_add (l := bytes) (i := written) (j := want)).symm
      rw [hadd_ww, hout_eq]
      refine Entails.trans ?_
        (ih (bytes.length - (written + want))
          (by dsimp only [rem] at hwant_le_rem; omega)
          [.int .w64 (BitVec.ofNat 64 bytes.length), .int .w64 basePtr,
           .int .w64 (BitVec.ofNat 64 (written + want)), .int .w64 0x7ffff000#64])
      dsimp only [loopInv]
      refine Entails.trans ?_ (sepExists_intro _ (written + want))
      rw [hpts_split]
      sep_cancel
      exact ⟨by dsimp only [rem] at hwant_le_rem; omega, Nat.le_refl _, rfl⟩

/-- Symbol-addressed `libsignal_cli_io::write_stdout` contract (`0-sorry`). -/
theorem write_stdout_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (basePtr : BitVec 64) (dq : Dfrac) (bytes outBytes : List (BitVec 8))
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr writeStdoutSym) ctx
      (writeStdoutSpec basePtr dq bytes outBytes) := by
  rw [hpl.sym_write_stdout]
  exact write_stdout_atom_ok basePtr dq bytes outBytes hpl hctx

end LibsignalBinary.Proofs.Cli.IoBase
