/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.IoBase
public import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.IoWrite
import LibsignalBinary.Proofs.Cli.IoReadStdin
import LibsignalBinary.Proofs.Cli.IoReadFile
import ProofLib.Arm64.ABI.FrameAuto

/-!
# `libsignal_cli_io` Bounded File & Standard-Input Contracts (`LibsignalBinary.Proofs.Cli.Io`)

Public umbrella module re-exporting specifications and ProofLib V5 contracts for
`libsignal_cli_io::{write_file, read_stdin, read_file}` ([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.Io

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk spliceFileWrite)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Cli.IoBase (ioReadFileAtom ioReadStdinAtom ioWriteFileAtom readFileSym
  readStdinSym writeFileSym IoPlacement IoLoadedCtx)

/-! ## 1. Public Capacity, Budget, and Specification Re-Exports -/

abbrev STDIN_CAP : Nat := IoDefs.STDIN_CAP
abbrev FILE_CAP : Nat := IoDefs.FILE_CAP
abbrev IO_STEP_PHYS : Nat := IoDefs.IO_STEP_PHYS
abbrev IO_STEP_SLOTS : Nat := IoDefs.IO_STEP_SLOTS
abbrev IO_CALL_PHYS : Nat := IoDefs.IO_CALL_PHYS
abbrev IO_CALL_SLOTS : Nat := IoDefs.IO_CALL_SLOTS
abbrev remGrowPhys (maxCap cap : Nat) : Nat := IoDefs.remGrowPhys maxCap cap
abbrev remGrowSteps (maxCap cap : Nat) : Nat := IoDefs.remGrowSteps maxCap cap
theorem remGrowPhys_le_call (maxCap cap : Nat) : remGrowPhys maxCap cap ≤ IO_CALL_PHYS := IoDefs.remGrowPhys_le_call maxCap cap
theorem remGrowSteps_le_ten (maxCap cap : Nat) : remGrowSteps maxCap cap ≤ 10 := IoDefs.remGrowSteps_le_ten maxCap cap
theorem remGrowPhys_step {maxCap cap newCap : Nat} (hmax_le : maxCap ≤ FILE_CAP) (hlt : cap < newCap)
    (hnew_le : newCap ≤ maxCap) (hnew_ge : 4096 ≤ newCap) (hdbl : 2 * cap ≤ newCap ∨ newCap = maxCap) :
    remGrowPhys maxCap newCap + VerifiedLibraries.Mallocng.Pure.mallocPhysCost newCap ≤ remGrowPhys maxCap cap :=
  IoDefs.remGrowPhys_step hmax_le hlt hnew_le hnew_ge hdbl
theorem remGrowSteps_step {maxCap cap newCap : Nat} (hmax_le : maxCap ≤ FILE_CAP) (hlt : cap < newCap)
    (hnew_le : newCap ≤ maxCap) (hnew_ge : 4096 ≤ newCap) (hdbl : 2 * cap ≤ newCap ∨ newCap = maxCap) :
    remGrowSteps maxCap newCap + 1 ≤ remGrowSteps maxCap cap :=
  IoDefs.remGrowSteps_step hmax_le hlt hnew_le hnew_ge hdbl
theorem mallocPhysCost_le_io_step {req : Nat} (hle : req ≤ FILE_CAP) :
    VerifiedLibraries.Mallocng.Pure.mallocPhysCost req ≤ IO_STEP_PHYS := IoDefs.mallocPhysCost_le_io_step hle
theorem reallocPhysCost_le_io_step {req : Nat} (hle : req ≤ FILE_CAP) :
    VerifiedLibraries.Mallocng.Pure.reallocPhysCost req ≤ IO_STEP_PHYS := IoDefs.reallocPhysCost_le_io_step hle
theorem mallocSlotsCost_le_io_step (req : Nat) :
    VerifiedLibraries.Mallocng.Pure.mallocSlotsCost req ≤ IO_STEP_SLOTS := IoDefs.mallocSlotsCost_le_io_step req
theorem reallocSlotsCost_le_io_step (req : Nat) :
    VerifiedLibraries.Mallocng.Pure.reallocSlotsCost req ≤ IO_STEP_SLOTS := IoDefs.reallocSlotsCost_le_io_step req
abbrev RustVecU8Buf (block : BitVec 64 → Nat → SepProp) (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  IoDefs.RustVecU8Buf block cap ptr bs
theorem spliceFileWrite_nil_zero (bs : List (BitVec 8)) : spliceFileWrite [] 0 bs = bs := IoDefs.spliceFileWrite_nil_zero bs

/-! ## 2. `libsignal_cli_io::write_file` Specifications & Theorems -/

abbrev writeFileOkSpec (pathPtr bytesPtr : BitVec 64) (dqPath dqBytes : Dfrac)
    (tree : FsTree) (pathBytes bytes outBs errBs : List (BitVec 8)) : AbiSpec :=
  IoDefs.writeFileOkSpec pathPtr bytesPtr dqPath dqBytes tree pathBytes bytes outBs errBs
#derive_abi_frames writeFileOkSpec
abbrev writeFileTooLongSpec : AbiSpec := IoDefs.writeFileTooLongSpec
#derive_abi_frames writeFileTooLongSpec
abbrev writeFileNulSpec (pathPtr : BitVec 64) (dqPath : Dfrac) (pathBytes : List (BitVec 8)) : AbiSpec :=
  IoDefs.writeFileNulSpec pathPtr dqPath pathBytes
#derive_abi_frames writeFileNulSpec
theorem write_file_ok_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (pathPtr bytesPtr : BitVec 64) (dqPath dqBytes : Dfrac) (tree : FsTree)
    (pathBytes bytes outBs errBs : List (BitVec 8))
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr ioWriteFileAtom.id) ctx
      (writeFileOkSpec pathPtr bytesPtr dqPath dqBytes tree pathBytes bytes outBs errBs) :=
  IoWrite.write_file_ok_atom_ok pathPtr bytesPtr dqPath dqBytes tree pathBytes bytes outBs errBs hpl hctx
theorem write_file_ok_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (pathPtr bytesPtr : BitVec 64) (dqPath dqBytes : Dfrac) (tree : FsTree)
    (pathBytes bytes outBs errBs : List (BitVec 8))
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr writeFileSym) ctx
      (writeFileOkSpec pathPtr bytesPtr dqPath dqBytes tree pathBytes bytes outBs errBs) :=
  IoWrite.write_file_ok_sym_ok pathPtr bytesPtr dqPath dqBytes tree pathBytes bytes outBs errBs hpl hctx
theorem write_file_too_long_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) : AbiCallOk onExit (pl.atomAddr ioWriteFileAtom.id) ctx writeFileTooLongSpec :=
  IoWrite.write_file_too_long_atom_ok hpl hctx
theorem write_file_too_long_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) : AbiCallOk onExit (pl.symAddr writeFileSym) ctx writeFileTooLongSpec :=
  IoWrite.write_file_too_long_sym_ok hpl hctx
theorem write_file_nul_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (pathPtr : BitVec 64) (dqPath : Dfrac) (pathBytes : List (BitVec 8)) (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr ioWriteFileAtom.id) ctx (writeFileNulSpec pathPtr dqPath pathBytes) :=
  IoWrite.write_file_nul_atom_ok pathPtr dqPath pathBytes hpl hctx
theorem write_file_nul_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (pathPtr : BitVec 64) (dqPath : Dfrac) (pathBytes : List (BitVec 8)) (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr writeFileSym) ctx (writeFileNulSpec pathPtr dqPath pathBytes) :=
  IoWrite.write_file_nul_sym_ok pathPtr dqPath pathBytes hpl hctx

/-! ## 3. `libsignal_cli_io::read_stdin` Specifications & Theorems -/

abbrev readStdinSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr : BitVec 64) (origStdin : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec :=
  IoDefs.readStdinSpec m sretPtr origStdin physAvail slotsAvail
#derive_abi_frames readStdinSpec

/-- `libsignal_cli_io::read_stdin` satisfies `readStdinSpec` (`0-sorry`). -/
theorem read_stdin_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (sretPtr : BitVec 64)
    (origStdin : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr ioReadStdinAtom.id) ctx
      (readStdinSpec m sretPtr origStdin physAvail slotsAvail) :=
  IoReadStdin.read_stdin_atom_ok m sretPtr origStdin physAvail slotsAvail hpl hctx hm

theorem read_stdin_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (sretPtr : BitVec 64)
    (origStdin : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr readStdinSym) ctx
      (readStdinSpec m sretPtr origStdin physAvail slotsAvail) :=
  IoReadStdin.read_stdin_sym_ok m sretPtr origStdin physAvail slotsAvail hpl hctx hm

/-! ## 4. `libsignal_cli_io::read_file` Specifications & Entrypoints -/

abbrev readFileMissingSpec (sretPtr pathPtr : BitVec 64) (dqFs dqPath : Dfrac)
    (tree : FsTree) (pathBytes : List (BitVec 8)) : AbiSpec :=
  IoDefs.readFileMissingSpec sretPtr pathPtr dqFs dqPath tree pathBytes

#derive_abi_frames readFileMissingSpec

abbrev readFileExistingSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr pathPtr : BitVec 64) (dqFs dqPath : Dfrac)
    (tree : FsTree) (pathBytes content : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec :=
  IoDefs.readFileExistingSpec m sretPtr pathPtr dqFs dqPath tree pathBytes content
    physAvail slotsAvail

#derive_abi_frames readFileExistingSpec

/-- Missing-file `libsignal_cli_io::read_file` contract (`0-sorry`). -/
theorem read_file_missing_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr pathPtr : BitVec 64) (dqFs dqPath : Dfrac)
    (tree : FsTree) (pathBytes : List (BitVec 8))
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr ioReadFileAtom.id) ctx
      (readFileMissingSpec sretPtr pathPtr dqFs dqPath tree pathBytes) :=
  IoReadFile.read_file_missing_atom_ok sretPtr pathPtr dqFs dqPath tree pathBytes hpl hctx

theorem read_file_missing_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr pathPtr : BitVec 64) (dqFs dqPath : Dfrac)
    (tree : FsTree) (pathBytes : List (BitVec 8))
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr readFileSym) ctx
      (readFileMissingSpec sretPtr pathPtr dqFs dqPath tree pathBytes) :=
  IoReadFile.read_file_missing_sym_ok sretPtr pathPtr dqFs dqPath tree pathBytes hpl hctx

/-- Existing-file `libsignal_cli_io::read_file` contract (`0-sorry`). -/
theorem read_file_existing_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr pathPtr : BitVec 64) (dqFs dqPath : Dfrac)
    (tree : FsTree) (pathBytes content : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr ioReadFileAtom.id) ctx
      (readFileExistingSpec m sretPtr pathPtr dqFs dqPath tree pathBytes content
        physAvail slotsAvail) :=
  IoReadFile.read_file_existing_atom_ok m sretPtr pathPtr dqFs dqPath tree pathBytes content
    physAvail slotsAvail hpl hctx hm

/-- Symbol-addressed existing-file `libsignal_cli_io::read_file` contract (`0-sorry`). -/
theorem read_file_existing_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr pathPtr : BitVec 64) (dqFs dqPath : Dfrac)
    (tree : FsTree) (pathBytes content : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr readFileSym) ctx
      (readFileExistingSpec m sretPtr pathPtr dqFs dqPath tree pathBytes content
        physAvail slotsAvail) :=
  IoReadFile.read_file_existing_sym_ok m sretPtr pathPtr dqFs dqPath tree pathBytes content
    physAvail slotsAvail hpl hctx hm

end LibsignalBinary.Proofs.Cli.Io
