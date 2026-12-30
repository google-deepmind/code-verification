/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Spec.Top
import CaseStudies.Hashbrown.Generated.HashbrownBinPlacement
import CaseStudies.Hashbrown.Proofs.V2.Carve
import CaseStudies.Hashbrown.Proofs.V2.ExecveLink
import CaseStudies.Hashbrown.Proofs.V2.New
import CaseStudies.Hashbrown.Proofs.V2.Len
import CaseStudies.Hashbrown.Proofs.V2.IsEmpty
import CaseStudies.Hashbrown.Proofs.V2.Clear
import CaseStudies.Hashbrown.Proofs.V2.ContainsKey
import CaseStudies.Hashbrown.Proofs.V2.Get
import CaseStudies.Hashbrown.Proofs.V2.Remove
import CaseStudies.Hashbrown.Proofs.V2.Drop
import CaseStudies.Hashbrown.Proofs.V2.RehashInPlace
import CaseStudies.Hashbrown.Proofs.V2.Insert
import CaseStudies.Hashbrown.Proofs.V2.RustMainTop
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memmove
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memset
import VerifiedLibraries.MuslRust.Proofs.Leaves.Write
import ProofLib.Core.Process.FastPlacementCore
import ProofLib.Arm64.Process.FastElf

/-!
# Whole-Binary `HashbrownCliUniversalStmt` Instantiation (`CaseStudies.Hashbrown.Proofs.Link`)

Instantiates the layout-generic `hashbrownCli_elfRunsTo_of_pool` theorem at the concrete `rust-lld`
static `ET_EXEC` binary `hashbrownCliBytes` (`hashbrownBinPl`, `phdrAddr = 0x200040#64`,
`entryAddr = 0x224e00#64`, `tdataVaddr = 0x280dc8#64`, `phnum = 9`, `tlsIdx = 5`) and the default
verified `mkDefaultHashbrownOpsIface`, discharging static ELF carving (`elab_static_carve`),
`#check_fn_specs`, `HashbrownFullPlacement`, `MuslRustTlsPhdrLayout`, `extract_loaded_ctx`, and
`extract_writable_init`.
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.Proofs.V2

open CaseStudies.Hashbrown

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open AtomSep.Process
open VerifiedLibraries.MuslRust
open VerifiedLibraries.Mallocng
open VerifiedLibraries.RustStd

#check_fn_specs
  [hbNewAtom,
   hbWithCapacityAtom,
   hbInsertAtom,
   hbGetAtom,
   hbContainsKeyAtom,
   hbRemoveAtom,
   hbLenAtom,
   hbIsEmptyAtom,
   hbClearAtom,
   hbDropAtom,
   reserveRehashAtom,
   rustAllocShimAtom,
   rustDeallocShimAtom,
   rustReallocShimAtom,
   rustAllocZeroedShimAtom,
   rustNoAllocShimAtom,
   langStartAtom,
   backtraceAtom,
   langStartClosureAtom,
   langStartVtableShimAtom,
   printBoolAtom,
   stripPrefixAtom,
   parseCommandAtom,
   splitOnceSpaceAtom,
   parseDecimalU64Atom,
   rustMainAtom,
   bytesEqAtom,
   printU64Atom,
   mainAtom,
   stderrWriteAllAtom,
   stderrRefWriteAllAtom,
   unixStderrWriteAllAtom]
  ignoring
    ["_RNvCs1njKG4L9aB3_7___rustc18___rdl_alloc_zeroed",
     "_RNvMNtCs89ugn4b1LpI_9hashbrown3rawNtB2_11Fallibility17capacity_overflow",
     "_RNvMNtCs89ugn4b1LpI_9hashbrown3rawNtB2_11Fallibility9alloc_err",
     "_RNvXsd_NtNtCs2kXltWtc1W_4core2io5errorNtB5_11CustomOwnerNtNtNtB9_3ops4drop4Drop4drop",
     "syscall",
     "_RNvNtCs2kXltWtc1W_4core4cell22panic_already_borrowed",
     "_RNvNtCs2kXltWtc1W_4core6option13expect_failed",
     "_RNvMNtNtNtNtCsiKaSbYLw9fL_3std3sys4sync5mutex5futexNtB2_5Mutex14lock_contended",
     "_Unwind_Resume",
     "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions16get_os_functions",
     "_RNvNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions13set_functions19set_functions_inner",
     "_RNvNtNtCs2kXltWtc1W_4core5slice5index16slice_index_fail",
     "_RNvNtCs2kXltWtc1W_4core9panicking16panic_in_cleanup"]

/-- Concrete static placement witness for `hashbrownCliBytes` (`hashbrownBinPl`). -/
private theorem hashbrownBinFullPlacement : HashbrownFullPlacement hashbrownBinPl 0x224e00#64 :=
  { mallocng := by constructor <;> decide
    caller := { unix_stderr_words_eq := by exact_refl_true } }

private theorem elfRunsTo_to_arm64MachineFor
    {elfBytes : List (BitVec 8)} {budget : ProcessInputs → Prop}
    {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    (h : Arm64.Process.ElfRunsTo elfBytes
      (fun inputs => ProcessInputs.Valid inputs ∧ budget inputs)
      post oom Program.pureMem) :
    ∀ cpu : CpuProfile, cpu.Valid →
      AsmCore.Process.ElfRunsTo (Arm64.Process.arm64MachineFor cpu) elfBytes
        (fun inputs => (Arm64.Process.arm64MachineFor cpu).inputsValid inputs ∧ budget inputs)
        post oom (Arm64.Process.arm64MachineFor cpu).defaultProg := by
  intro cpu hcpu
  rcases h with ⟨img, hparse, hrun⟩
  refine ⟨img, hparse, fun inputs ⟨⟨hv, haux⟩, hbud⟩ => ?_⟩
  rcases hrun cpu hcpu inputs ⟨hv, hbud⟩ haux with ⟨s0, hload, hproc⟩
  refine ⟨MtState.ofSingle s0, ?_, hproc⟩
  show (img.loadState inputs cpu).map MtState.ofSingle = .ok (MtState.ofSingle s0)
  rw [hload]; rfl

/-- Whole-binary `Arm64.Process.ElfRunsTo` instantiated at `hashbrownCliBytes` (`hashbrownBinPl`)
    from a `HashbrownHeapPoolInit` witness across every valid `CpuProfile`. -/
private theorem hashbrown_cli_elfRunsTo_of_pool
    (poolInit : ∀ onExit : ProcessOutcome → Prop,
      ∀ (auxvPtr : BitVec 64) (auxPairs : List (BitVec 64 × BitVec 64))
        (randPtr : BitVec 64) (rand16 : List (BitVec 8)),
        HashbrownHeapPoolInit onExit hashbrownBinFullPlacement.mallocng
          (mkMuslAllocDeps onExit hashbrownBinFullPlacement.leaves)
          auxvPtr auxPairs randPtr rand16 0#8) :
    ElfRunsTo hashbrownCliBytes
      (fun inputs => inputs.Valid ∧ HashbrownStdinBudget inputs)
      (fun inputs => HashbrownCliPost inputs.stdin)
      (fun _ _ => False)
      Program.pureMem :=
  hashbrownCli_elfRunsTo_of_pool
    hashbrownCliBytes
    hashbrownBinPl
    0x200040#64
    0x224e00#64
    0x280dc8#64
    9
    5
    hashbrownBinPhdrBytes
    hashbrownBinPtTlsInitBytes
    hashbrownCliLoadedCtx
    hashbrownCliWritableInit
    hashbrownBinFullPlacement
    poolInit
    (fun onExit =>
      mkDefaultHashbrownOpsIface onExit hashbrownBinFullPlacement.leaves
        hashbrownBinFullPlacement.rustStd {})
    hashbrownCli_parse_ok
    (fun hp hl => hashbrownCli_carve_static hp hl)
    (by fast_pl)
    (by
      dsimp only [HashbrownStaticLoaded,
        VerifiedLibraries.RustStd.RustStdCodeCtx,
        VerifiedLibraries.RustStd.langStartCodeCtx,
        VerifiedLibraries.RustStd.langStartCleanupCodeCtx,
        VerifiedLibraries.RustStd.makeHandlerAtom,
        VerifiedLibraries.RustStd.langStartInternalAtom,
        VerifiedLibraries.RustStd.rtCleanupClosureAtom,
        VerifiedLibraries.RustStd.dropHandlerAtom,
        VerifiedLibraries.RustStd.finishGrowAtom,
        VerifiedLibraries.RustStd.doReserveU8Atom,
        VerifiedLibraries.RustStd.stdinAtom,
        VerifiedLibraries.RustStd.stdinInitializeAtom,
        VerifiedLibraries.RustStd.stdinInitClosureAtom,
        VerifiedLibraries.RustStd.stdinInitVtableDataAtom,
        VerifiedLibraries.RustStd.stdinReadToEndAtom,
        VerifiedLibraries.RustStd.bufReaderStdinReadToEndAtom,
        VerifiedLibraries.RustStd.defaultReadToEndAtom,
        VerifiedLibraries.RustStd.smallProbeReadAtom,
        VerifiedLibraries.RustStd.stdoutInitializeAtom,
        VerifiedLibraries.RustStd.stdoutInitClosureAtom,
        VerifiedLibraries.RustStd.stdoutInitVtableDataAtom,
        VerifiedLibraries.RustStd.stdoutCleanupInitializeAtom,
        VerifiedLibraries.RustStd.stdoutCleanupClosureAtom,
        VerifiedLibraries.RustStd.stdoutCleanupVtableDataAtom,
        VerifiedLibraries.RustStd.dropGlueLineWriterStdoutAtom,
        VerifiedLibraries.RustStd.lockWriteAllAtom,
        VerifiedLibraries.RustStd.adapterStdoutLockWriteStrAtom,
        VerifiedLibraries.RustStd.stdoutWriteFmtAtom,
        VerifiedLibraries.RustStd.stdioPrintAtom,
        VerifiedLibraries.RustStd.printToBufferIfCaptureUsedAtom,
        HashbrownAllocShimCtx,
        HashbrownBinCodeCtx,
        CliHelpersCodeCtx,
        HashbrownStdErrLocalCtx,
        HashbrownMainCodeCtx,
        rustAllocShimAtom,
        rustDeallocShimAtom,
        rustReallocShimAtom,
        rustAllocZeroedShimAtom,
        rustNoAllocShimAtom,
        rustMainAtom,
        bytesEqAtom,
        stripPrefixAtom,
        splitOnceSpaceAtom,
        parseDecimalU64Atom,
        parseCommandAtom,
        printBoolAtom,
        printU64Atom,
        falseLitAtom,
        trueLitAtom,
        insertPfxAtom,
        removePfxAtom,
        getPfxAtom,
        containsPfxAtom,
        withCapPfxAtom,
        lenCmdAtom,
        isEmptyCmdAtom,
        clearCmdAtom,
        invalidCmdMsgAtom,
        noneLitAtom,
        lineTooLongMsgAtom,
        u64FmtTemplateAtom,
        stderrWriteAllAtom,
        stderrRefWriteAllAtom,
        rsUnixStderrWriteAllAtom,
        backtraceAtom,
        langStartClosureAtom,
        langStartVtableShimAtom,
        langStartVtableDataAtom]
      extract_loaded_ctx)
    (fun _ => by
      rw [mkDefaultHashbrownOpsIface_ctx]
      dsimp only [DefaultHashbrownOpsCtx,
        hbNewAtom,
        hbNewTemplateDataAtom,
        hbEmptyCtrlDataAtom,
        hbLenAtom,
        hbIsEmptyAtom,
        hbClearAtom,
        hbContainsKeyAtom,
        hbGetAtom,
        hbRemoveAtom,
        hbDropAtom,
        hbWithCapacityAtom,
        hbInsertAtom,
        reserveRehashAtom]
      extract_loaded_ctx)
    (fun _ =>
      Entails.trans
        (by
          rw [mkDefaultHashbrownOpsIface_extraCtx, sepConj_emp]
          dsimp only [HashbrownStaticWritable,
            VerifiedLibraries.RustStd.RustStdGlobalsInit,
            VerifiedLibraries.RustStd.stdinInstanceAtom,
            VerifiedLibraries.RustStd.stdoutGlobalAtom,
            VerifiedLibraries.RustStd.outputCaptureUsedAtom,
            stderrInstanceDataAtom]
          extract_writable_init)
        (bupd_intro _))

/-- Whole-binary `HashbrownCliUniversalStmt` instantiated at `hashbrownCliBytes` (`hashbrownBinPl`)
    from a `HashbrownHeapPoolInit` witness across every valid `CpuProfile`. -/
private theorem hashbrown_cli_universal_of_pool
    (poolInit : ∀ onExit : ProcessOutcome → Prop,
      ∀ (auxvPtr : BitVec 64) (auxPairs : List (BitVec 64 × BitVec 64))
        (randPtr : BitVec 64) (rand16 : List (BitVec 8)),
        HashbrownHeapPoolInit onExit hashbrownBinFullPlacement.mallocng
          (mkMuslAllocDeps onExit hashbrownBinFullPlacement.leaves)
          auxvPtr auxPairs randPtr rand16 0#8) :
    HashbrownCliUniversalStmt :=
  fun cpu hcpu =>
    elfRunsTo_to_arm64MachineFor (budget := HashbrownStdinBudget)
      (hashbrown_cli_elfRunsTo_of_pool poolInit) cpu hcpu

/-- Unconditional-memory whole-binary adequacy corollary (`oom := fun _ _ => True`) derived via
    `elfRunsTo_oomTrue_of_budgeted` (`A21`). -/
private theorem hashbrown_cli_oom_safe_of_pool
    (poolInit : ∀ onExit : ProcessOutcome → Prop,
      ∀ (auxvPtr : BitVec 64) (auxPairs : List (BitVec 64 × BitVec 64))
        (randPtr : BitVec 64) (rand16 : List (BitVec 8)),
        HashbrownHeapPoolInit onExit hashbrownBinFullPlacement.mallocng
          (mkMuslAllocDeps onExit hashbrownBinFullPlacement.leaves)
          auxvPtr auxPairs randPtr rand16 0#8) :
    ElfRunsTo hashbrownCliBytes
      (fun inputs => inputs.Valid ∧ inputs.stdin.length ≤ HashbrownCliMaxStdin)
      (fun inputs => HashbrownCliPost inputs.stdin)
      (fun _ _ => True)
      Program.pureMem :=
  elfRunsTo_oomTrue_of_budgeted
    (fun inputs => 8 * 2 ^ 20 + 8 * inputs.stdin.length)
    (by
      have h := hashbrown_cli_elfRunsTo_of_pool poolInit
      unfold HashbrownStdinBudget at h
      simpa only [and_assoc] using h)

/-- Closed whole-binary `HashbrownCliUniversalStmt` (`oom := False` under `HashbrownStdinBudget`)
    for `hashbrown_cli.elf`, instantiated with `VerifiedLibraries.RustStd.mkHashbrownHeapPoolInit`. -/
public theorem hashbrown_cli_universal_proof : HashbrownCliUniversalStmt :=
  hashbrown_cli_universal_of_pool fun onExit auxvPtr auxPairs randPtr rand16 =>
    VerifiedLibraries.RustStd.mkHashbrownHeapPoolInit
      onExit hashbrownBinFullPlacement.mallocng
      (mkMuslAllocDeps onExit hashbrownBinFullPlacement.leaves)
      auxvPtr auxPairs randPtr rand16 0#8

/-- Closed unconditional-memory whole-binary adequacy corollary (`oom := fun _ _ => True`) for
    `hashbrown_cli.elf` (`A21`). -/
public theorem hashbrown_cli_oom_safe :
    ElfRunsTo hashbrownCliBytes
      (fun inputs => inputs.Valid ∧ inputs.stdin.length ≤ HashbrownCliMaxStdin)
      (fun inputs => HashbrownCliPost inputs.stdin)
      (fun _ _ => True)
      Program.pureMem :=
  hashbrown_cli_oom_safe_of_pool fun onExit auxvPtr auxPairs randPtr rand16 =>
    VerifiedLibraries.RustStd.mkHashbrownHeapPoolInit
      onExit hashbrownBinFullPlacement.mallocng
      (mkMuslAllocDeps onExit hashbrownBinFullPlacement.leaves)
      auxvPtr auxPairs randPtr rand16 0#8

end CaseStudies.Hashbrown.Proofs.V2
