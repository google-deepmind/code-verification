# `ProofLib/Effects`: Constant-Time, Memory-Access Bounds, & Syscall-Equivalence Proof Library

> [!NOTE]
> **Experimental (constant-time specs & bridges):** Constant-time specifications ([`Specs/Dsl/Ct.lean`](../../../Specs/Dsl/Ct.lean)), leakage contracts, and the `SubroutineCt*` proof bridges in this directory are **experimental** and under active review — interfaces may change.

[`ProofLib/Arm64/Effects.lean`](../Effects.lean) (`namespace AtomSep.Effects`) provides the untrusted verification infrastructure for proving effect-trace security and resource properties over `Specs.Dsl.Ct` (experimental subroutine constant-time) and `Arm64.Trusted.Process` (`ElfSyscallEquiv`, and `ElfRunsTo` with `memAccessBytes` / `ctTrace?` bounds).

## Module Map

| File | Purpose |
|---|---|
| [`Theory.lean`](Theory.lean) | Pure algebraic laws (`StepsTrace`, `ctTrace?`, `ctTraceEquiv`, `syscallTrace`, `memAccessBytes`), instruction-level classification (`isCtPureNoEff`, `isZeroMemNoSvc`), and whole-binary reduction theorems (`elfSyscallEquiv_of_runsTo`, `loadState_public_eq`) |
| [`Hoare.lean`](Hoare.lean) | Weakest precondition `WpAtEff` (`ElimBupd` IPM integration), `ReachesEffAt`, persistent mode contexts (`ctModeCtx`, `ctUnboundedCtx`, `memOnlyCtx`, `syscOnlyCtx`), full-ISA pure/`UDIV`/`SDIV`/`MSR DIT`/`MRS TPIDR_EL0`/load/store/syscall steppers, and loop combinators (`ct_nat_loop`, `mem_nat_loop`, `ct_mem_nat_loop`) |
| [`ABI.lean`](ABI.lean) | Persistent traced procedure contracts (`FnSpecEffAt`, `SymFnSpecEff`), existential constant-time procedure contracts (`CtFnSpecAt`), `CallSpec` decorators (`withMemBound`, `withMemExact`, `withCt`, `withCtMemExact`), and direct `BL`/`RET` rules |
| [`Process.lean`](Process.lean) | Mode-specialized whole-ELF adequacy bridges (`elf_adequacy_ct_unbounded`, `elf_adequacy_ct_memBound`, `elf_adequacy_memBound`, `elf_adequacy_sysc`, `elfRunsTo_memBound_of_exec`, `elfRunsTo_memExact_of_exec`, `elfSyscallEquiv_of_exec`) |
| [`ReactiveServer.lean`](ReactiveServer.lean) | Effect-traced reactive-server bridges over `ElfPartialRunsTo` (`always` every-step trace invariants, per-point `Responsive`, `responsive_of_reaches_eff`, `processPartialRunsTo_and_responsive_eff`, `elfPartialRunsTo_of_inv_eff`, `elfPartialRunsTo_always_of_inv_eff`, `elfPartialRunsTo_always_and_inv_eff`, `elfPartialRunsTo_responsive_of_reaches_eff`) |
| [`Tactics.lean`](Tactics.lean) | Persistent-`codeAt` region steppers (`*_ctx`, `*_ct_unbounded_ctx`) and pure evaluator normalization (`eff_eval`, `eff_eval_gpr`) |
| [`SubroutineCt.lean`](SubroutineCt.lean) | 0-TCB adequacy bridge from `ReachesEff` / `FnSpecEffAt` into `Specs.Dsl.Ct` (`subroutine_ct_with`, `ComputesCT`, `ElfLib.{uniqueSubroutineCt,computesCt,rustComputesCt}`) across all three `LeakageModel`s (`.armFeatDit`, `.armFeatDitPlusFmov`, `.classicCt`) and `EnvModel.{noSyscalls,linuxAlloc,linuxAllocRand}`, plus metadata-preserving `patchRwBytesOnly` / `totalOnSecrets_of_patchRw` and pigeonhole `exists_validMmapAddr_avoiding_ranges` |
| [`SubroutineCtDeclass.lean`](SubroutineCtDeclass.lean) | Opt-in compositional proof bridge for `Specs.Dsl.Ct` static breakpoint-splicing declassification (`DeclassReaches` combinators, `AllocOracle.shift` / `phase2_linuxAlloc_adapter`, `Mem.writeBytes` & `spliceCopies?` multi-buffer framing, single-`.branch` / single-`.value` / multi-cut phase theorems; not imported by `ProofLib.Arm64.Effects`) |
| [`SubroutineCtAlloc.lean`](SubroutineCtAlloc.lean) | Opt-in oracle-coupled `EnvModel.linuxAlloc` / `EnvModel.linuxAllocRand` and single-branch declassification bridge (`AllocVmPub`, `AllocCtExec`, `AllocCtExecRand`, `ReachesEffHistInv`, `computesCt_linuxAlloc_of_allocCtExec`, `computesCt_linuxAllocRand_of_allocCtExecRand`, `computesCt_linuxAlloc_of_reachesEffHistInv`, `computesCtDeclass_linuxAlloc_of_single_branch_alloc`, `computesCTDeclass_ofProgram_of_single_branch_reachesEff`, `elfLib_computesCtDeclass_of_fastCheck`) for non-fixed `SYS_mmap`, moving `SYS_mremap`, `SYS_munmap`, and strictly demonic `SYS_getrandom` |

## Orthogonal Effect-Channel Resources

Every traced proof starts from `ExecAtEff` / `ReachesEff` ([`../Logic/Core.lean`](../Logic/Core.lean)) with five orthogonal, sealed separation-logic channels:

| Channel | Exclusive / Linear Resource | Persistent / Ignored Resource | Purpose |
|---|---|---|---|
| Raw trace | `effectsOwn eff` | `effectsIgnored` | Exact `List Effect` prefix (discard when using projected channels) |
| Constant-time | `ctTraceOwn ct` | `ctTraceIgnored` | Projected `ctTrace? eff = some ct` (rules out `.varTime`) |
| Syscalls | `syscallTraceOwn st` | `syscallTraceIgnored` | Projected `syscallTrace eff = st` (non-syscall steps frame automatically) |
| `PSTATE.DIT` | `ditOwn (.own q) d` | `ditOwn .discarded d` | Architectural data-independent timing bit (splittable, persistable) |
| Memory bytes | `memCredits k`, `memSpent k` | `memBoundCap B`, `memCreditsUnbounded` | Splittable byte credits (`memCredits (a + b) = memCredits a ∗ memCredits b`), spent receipts (`k ≤ memAccessBytes eff`), and cap witness (`memAccessBytes eff ≤ B`) |

## Choosing a Proof Mode

- **Single-run CT trace tracking (`ctTrace?`)**: enter `ctUnboundedCtx` (`elf_adequacy_ct_unbounded`), enable `PSTATE.DIT = 1` (`step_msr_dit_ct`), and compose loops with `ct_nat_loop` and subroutines with `CtFnSpecAt` (whose `∀ pub, ∃ ctDelta, ∀ sec ct0` quantifier order enforces secret-independence without manually writing shadow trace lists). For top-level constant-time specifications, lift `ReachesEff` / `FnSpecEffAt` into `Specs.Dsl.Ct` via [`SubroutineCt.lean`](SubroutineCt.lean).
- **Memory-access upper or exact bounds (`memAccessBytes tr ≤ B` or `= B`)**: enter `memOnlyCtx` (`elf_adequacy_memBound`), pay `memCredits k` only on memory loads, stores, and memory-touching syscalls (pure ALU/branch steps spend 0 credits and require no `ditOwn`), drop `memSpent k` for upper bounds or accumulate it via `memSpent_add` alongside `memBoundCap B` for exact counts (`EffExitObs.memExact B`).
- **Joint constant-time + memory bounds**: enter `ctModeCtx` (`elf_adequacy_ct_memBound`), combine `ct_mem_nat_loop` / `CallSpec.withCtMemExact`, and observe both at exit via `(EffExitObs.ct ct).sep (EffExitObs.memExact B)`.
- **Syscall-trace equivalence (`ElfSyscallEquiv`)**: enter `syscOnlyCtx` (`elf_adequacy_sysc`); non-syscall instructions frame `syscallTraceOwn st` untouched, and `SVC #0` syscalls append to `st`.
- **Interactive reactive servers (`ElfPartialRunsTo` `always` + `Responsive`)**: use [`ReactiveServer.lean`](ReactiveServer.lean) (`elfPartialRunsTo_always_of_inv_eff`, `elfPartialRunsTo_responsive_of_reaches_eff`, `processPartialRunsTo_and_responsive_eff`) to prove every-step effect-trace safety and per-request liveness for non-terminating servers.
- **Library subroutines (`Specs.Dsl.Ct`: `subroutine_ct_with`, `ComputesCT`, `ComputesCTDeclass`, `ElfLib.*`):** see `docs/dev/guides/constant-time.md` and use [`SubroutineCt.lean`](SubroutineCt.lean) (`subroutine_ct_with_of_reachesEff_{dit,fmov,classicCt}`, `computesCt_of_reachesEff_{dit,fmov,classicCt}`, `subroutine_ct_with_of_fnSpecEffAt_dit`, and `elfLib_*_of_fastCheck`), [`SubroutineCtDeclass.lean`](SubroutineCtDeclass.lean) for multi-cut / `.value` declassification, and [`SubroutineCtAlloc.lean`](SubroutineCtAlloc.lean) (`computesCt_linuxAlloc_of_allocCtExec`, `computesCt_linuxAllocRand_of_allocCtExecRand`, `computesCt_linuxAlloc_of_reachesEffHistInv`, `computesCtDeclass_linuxAlloc_of_single_branch_alloc`, `computesCTDeclass_ofProgram_of_single_branch_reachesEff`, and `elfLib_computesCtDeclass_of_fastCheck`) for single-branch `ComputesCTDeclass` and allocating subroutines under `EnvModel.linuxAlloc` (allocator syscalls: non-fixed `SYS_mmap`, moving `SYS_mremap`, `SYS_munmap`) and `EnvModel.linuxAllocRand` (plus strictly demonic `SYS_getrandom`). `ExitEnv` `exclFails` preservation requires every executed instruction on the trace to be non-store-exclusive (`isStxrInstr inst = false`, i.e., no `STXR`/`STLXR`/`STXP`/`STLXP`).
