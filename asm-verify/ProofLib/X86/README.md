# `ProofLib/X86`: x86-64 Verification Library (Experimental, ProofLib V5)

> [!WARNING]
> **Experimental:** Linux x86-64 (`EM_X86_64`) support across [`X86/`](../../X86/README.md), `ProofLib/X86/`, and `tools/vdec/vdec-x86/` is **experimental**. Interfaces and proof rules may change while the x86-64 TCB and verification stack undergo review and hardening. AArch64 ([`Arm64/`](../../Arm64/README.md), [`ProofLib/`](../README.md)) remains the primary supported target.

`ProofLib/X86/` (`prooflib-x86`) is the experimental Linux x86-64 (`EM_X86_64`) instantiation of `ProofLib/Core` and the three-tier ProofLib V5 verification stack (`MidProg`, `Mem2Reg` + `BufReaches`, and `AbsMem`) over the experimental [`X86/Trusted`](../../X86/README.md) ISA (covering `CpuProfile`-gated `CPUID`/`XGETBV` and Waves 1–3B: `VEX`/`BMI1`/`BMI2`/`ADX`, `ZMM0..31`/`k0..7`, SSE1–SSE4.2, AVX/AVX2/F16C/FMA3, AES-NI/VAES/PCLMULQDQ/SHA-NI/GFNI/RDRAND/RDSEED/RDTSC/CLFLUSH*, and 4-byte EVEX + opmask ALU + AVX-512 — see `docs/x86-isa-expansion-plan.md`) and Linux process semantics (including one-way W^X `RW -> RX` `mprotect`; `Role::Proof`, `0 TCB`, zero `Arm64`, zero `ProofLib.Arm64`, and zero public `Iris` imports).

Read this file for the stack overview, package dependency cone, module map, and build commands. Use [`COOKBOOK.md`](COOKBOOK.md) for copy-pasteable end-to-end recipes covering ELF extraction, all three V5 tiers, `.traced` constant-time proofs, static ELF carving, and minimal machine-level stepping.

---

## Architecture & Package Dependency Cone

```text
AsmCore/                 (ISA-agnostic Linux memory, ELF64, 9-constructor Effect, syscalls)
   │
   ├──────────────────────────────┐
   ▼                              ▼
X86/Trusted/                 ProofLib/Core/
(Role::Spec, 0 theorems;     (Role::Proof, ISA-agnostic separation algebra,
 X86.State, X86.decode,       ObjUnitCore, StaticCarveCore, Core.V4,
 X86.Step, X86.Effect,        and three-tier Core.V5: MidProg / Tier1 / AbsMem)
 X86.Process.ElfRunsTo)           │
   │                              │
   └──────────────┬───────────────┘
                  ▼
           ProofLib/X86/     (Role::Proof, 0 TCB; zero Arm64 / ProofLib.Arm64 imports)
             ├── Core/       Register bank, variable-length decode, camera world, raw step rules
             ├── Logic/      Sealed X86.SepProp, Hoare combinators, SysV stack frames
             ├── Sep/        Multi-logic SepAlgebra tactic registration (sep_perm/frame/cancel)
             ├── SymExec/    Minimal retained single-step rules (CRT / _start / raw syscalls)
             ├── Object/     x86-64 CodeAtom/ObjDataAtom relocations & per-atom SL predicates
             ├── ABI/        System V AMD64 ABI, canonical FnSpec/FnSpecAt, & CtFnSpec
             ├── Effects/    SpecsX86.Ct adequacy bridges (SubroutineCt, SubroutineCtAlloc, SubroutineCtDeclass)
             ├── Lowering/   Placement-generic decode/relocs, SSE2/FP, & extended L0→L1 rules
             ├── Program/    Direct V5 MidProg linking (X86ProgLinked) & Tiers 0/1/2 exports
             ├── Process/    Static x86-64 ELF64 init, memPool carving, single-thread MT bridge, & ElfRunsTo adequacy
             ├── V4/         x86V4Arch, L0Machine, Cert 1/2 checkers, & core ALU/mem/ctrl rules
             ├── Concurrent/ Unified x86-64 SC concurrency semantics, Iris cameras/ghosts/invariants, IPM, SeqLift, & adequacy
             └── Testing/    Adversarial shapes, emitter alignment, V5 three-tier, & SC concurrency smoke tests
                  ▲
         tools/vdec/vdec-x86/  (x86-64 V4/V5 lifter, Cert 1/2 emitter, & x86-decompile --v4-census)
```

| Package | Upstream Dependencies | Forbidden Imports | Role |
| :--- | :--- | :--- | :--- |
| [`X86/`](../../X86/lakefile.toml) | [`AsmCore/`](../../AsmCore/lakefile.toml) | `Arm64.*`, `ProofLib.*` | Trusted x86-64 ISA & Linux ELF semantics (`Role::Spec`, 0 theorems) |
| [`ProofLib/X86/`](lakefile.toml) | [`AsmCore/`](../../AsmCore/lakefile.toml), [`X86/`](../../X86/lakefile.toml), [`ProofLib/Core/`](../Core/lakefile.toml) | `Arm64.*`, `ProofLib.Arm64.*` | Untrusted x86-64 V5 verification library (`Role::Proof`, 0 TCB) |
| [`ProofLib/X86/Testing`](Testing.lean) | [`ProofLib/X86/`](lakefile.toml) | `Arm64.*`, `ProofLib.Arm64.*` | Conformance, emitter alignment, and V5 tier smoke tests |

---

## Which File to Read for X

| If you need... | Read | Key Exports |
| :--- | :--- | :--- |
| Package barrel & top-level re-exports | [`ProofLib/X86.lean`](../X86.lean) | Re-exports core stepper, tactics, and architecture modules |
| Architectural register bank (`X86Regs`) | [`Core/Regs.lean`](Core/Regs.lean) | `X86Regs`, `ofState`, `agreeExcept` |
| Variable-length decode prefix invariance (`1..15` bytes) | [`Core/Decode.lean`](Core/Decode.lean) | `decode_append`, `readExecBytes_eq_append`, `fetchInst` lemmas |
| Step-indexed camera world (`X86WorldUR`) & Linux memory embedding | [`Core/World.lean`](Core/World.lean) | `X86MachineFrag`, `X86WorldRel`, `x86VaSlotConfig`, `x86SyscallEnv` |
| Operational execution model (`SafeRun`, `ReachesRaw`) & raw syscalls | [`Core/Model.lean`](Core/Model.lean), [`Core/ModelSyscalls.lean`](Core/ModelSyscalls.lean) | `SafeRun`, `ExecAtRaw`, `ReachesRaw`, `afterSyscallRegs`, `syscallBytes` |
| Sealed `X86.SepProp`, BI connectives, `ExecAt`, `Reaches`, & Hoare rules | [`Logic/Core.lean`](Logic/Core.lean), [`Logic/SepProp.lean`](Logic/SepProp.lean), [`Logic/Hoare.lean`](Logic/Hoare.lean) | `X86.SepProp`, `ptsTo`, `ptsToUninit`, `codeAt`, `fsBaseOwnAt`, `Reaches`, `ReachesAt` |
| System V stack frames, `[rsp]` return slot, & callee-saved areas | [`Logic/StackFrame.lean`](Logic/StackFrame.lean) | `stackBytes`, `retSlot`, `rspAligned16`, `rspAlignedEntry`, `calleeSavedAt` |
| Separation-logic tactic registration (`sep_perm`, `sep_frame`, `sep_cancel`) | [`Sep/Tactics.lean`](Sep/Tactics.lean) | `instSepAlgebraX86`, `instSpatialAlgebraX86`, `x86SepOps` |
| Minimal retained single-step rules for `_start`, CRT, & raw syscalls | [`SymExec/StepShapes.lean`](SymExec/StepShapes.lean) | `step_push_reg64`, `step_pop_reg64`, `step_call_rel`, `step_ret`, `step_div_reg64_*`, `step_sse_*`, `step_syscall_6arg_ret` |
| Fine-grained `CodeAtom`/`ObjDataAtom` IR & ELF64 relocation checkers | [`Object/Atoms.lean`](Object/Atoms.lean) | `x86RelocArch` (`eMachine := 62`, `codeWordWidth := 1`), `patchCodeRelocBytes`, `codeAtomRealizesSlice`, `checkPhdrSlice*` |
| Per-atom SL predicates (`CodeAtomLoaded`, `RODataAtomLoaded`, `GotSlotFrozen`) | [`Object/ObjUnit.lean`](Object/ObjUnit.lean) | `instIpmLogicX86`, `x86WorldOps`, `CodeAtomLoaded`, `RODataAtomLoaded`, `RWDataAtomInit`, `BssDataAtomInit`, `GotSlotFrozen` |
| System V AMD64 register classes, `SysvPreserved`, & optional `FS` TLS | [`ABI/SysV.lean`](ABI/SysV.lean) | `argGprs`, `retGprs`, `calleeSavedGprs`, `readCallConvArgs`, `SysvPreserved`, `tlsRes`, `mkCallCfg` |
| Canonical subroutine contract (`FnSpec`/`FnSpecAt`) & `LowerCert` | [`ABI/Contract.lean`](ABI/Contract.lean) | `FnSpec`, `FnSpecAt`, `LowerCert`, `FnSpec.of_wpFnTerm`, `FnSpec.weaken`, `FnSpec.frame`, `FnSpecAt.call_rel` |
| `.traced` subroutine constant-time contracts | [`ABI/ConstantTime.lean`](ABI/ConstantTime.lean) | `CtTrace`, `CtFnSpec`, `CtFnSpecAt`, `ctEffect_branch`, `memAccessBytes_branch`, `CtFnSpec.{noninterference,no_varTime,memAccessBytes_le}` |
| `SpecsX86.Ct` adequacy, `linuxAlloc`, `ComputesCTDeclass`, randomness tapes, `NoResidue`, & streaming CT (0 TCB) | [`Effects/SubroutineCt.lean`](Effects/SubroutineCt.lean), [`Effects/SubroutineCtAlloc.lean`](Effects/SubroutineCtAlloc.lean), [`Effects/SubroutineCtDeclass.lean`](Effects/SubroutineCtDeclass.lean), [`Effects/SubroutineCtExt.lean`](Effects/SubroutineCtExt.lean) | `subroutine_ct_with_of_reachesEff_classicCt`, `computesCt_of_reachesEff_classicCt`, `computesCt_noSyscalls_of_reachesEff_classicCt`, `totalOnSecrets_of_patchRw`, `computesCt_linuxAlloc_of_{allocCtExec,reachesEffHistInv}`, `computesCtDeclass_linuxAlloc_of_single_branch_alloc`, `step_*_ct_ctx`, `step_rep_stosb_zero_loop_ct_ctx`, `computesCTDeclass_of_single_branch_reachesEff_classicCt`, `ModelStepReaches.lift_withRandTape`, `ScrubPolicy.zeroSnapshot`, `computesCT_withZeroScrub_implies_noResidue`, `StreamingSpec`/`StreamingCt` |
| Placement-generic decode & `PC32`/`PLT32`/`GOTPCREL*` relaxation rules | [`Lowering/Placement.lean`](Lowering/Placement.lean) | `decode_linked_slice_eq_atom`, `codeAtomRealizesSlice_pc32_plt32`, `GotSiteResolution`, `codeAtomRealizesSlice_got_reloc` |
| Extended integer/bit/atomic & SSE2/scalar-FP lowering rules | [`Lowering/RulesExt.lean`](Lowering/RulesExt.lean), [`Lowering/RulesSimd.lean`](Lowering/RulesSimd.lean) | `cmovcc`/`setcc`/`bsr`/`bsf`/`bswap`/`bt*`, SSE2 packed-int (`.ditSafe`) & scalar FP (fail-closed `.varTime`) |
| Direct V5 `MidProg` linking (`X86EnvCtx`, `X86ProgLinked`, `progLink_sound`) | [`Program/Link.lean`](Program/Link.lean) | `X86EnvCtx`, `X86EnvCtx.withCall`, `machCallWp`, `X86LowerCert`, `X86ProgLinked`, `progLink_sound`, `fnSpec_of_wpProgCall` |
| V5 Tiers 0/1/2 composition (`MidProg`, `Mem2Reg`/`BufReaches`, `AbsMem`) | [`Program/Tiers.lean`](Program/Tiers.lean) | `x86_fnSpec_of_midProg`, `x86_fnSpec_of_mem2reg[_noKept]`, `x86_fnSpec_of_bufReaches`, `x86_fnSpec_of_pureReaches`, `x86_fnSpec_of_absProg[_from]`, `memRel_alloc_*_in` |
| Static x86-64 ELF64 init, `execve(2)` stack layout, `memPool` carving, & single-thread MT bridge | [`Process/ElfInit.lean`](Process/ElfInit.lean), [`Process/StaticCarve.lean`](Process/StaticCarve.lean), [`Process/MtSingleBridge.lean`](Process/MtSingleBridge.lean) | `checkElfHeaderSummary`, `loadState_world_init`, `elab_x86_static_carve`, `extract_x86_loaded_ctx`, `extract_x86_writable_init`, `elfRunsTo_of_carve_static` |
| `x86V4Arch`, `L0Machine`, Cert 1/2 checkers, & core ALU/flags/mem rules | [`V4/README.md`](V4/README.md) | `x86V4Arch`, `x86CallConvTable`, `x86IslandSpec`, `x86SyscallContract`, `x86L0Machine`, `x86CheckData`, `Rules{Alu,FlagsCtrl,Mem}` |
| Unified x86-64 SC concurrency semantics, Iris cameras/ghosts/invariants, IPM, `SeqLift`, & adequacy | [`Concurrent.lean`](Concurrent.lean), `Concurrent/{Adequacy,Cameras,ElfBridge,Ghost,Invariants,Ipm,SeqLift,Steps,SyscallSteps,World,Wp}.lean` | Multi-threaded x86-64 SC `Wp`, ghost state/invariants, IPM, sequential-to-concurrent `SeqLift`, syscall steps, ELF bridge, & adequacy |
| Conformance stubs, emitter alignment, V5 smoke tests, W^X JIT, `.classicCt` crypto acid tests, & SC concurrency smoke tests | [`Testing/AdversarialShapes.lean`](Testing/AdversarialShapes.lean), [`Testing/V4EmitterAlignmentTests.lean`](Testing/V4EmitterAlignmentTests.lean), [`Testing/V5ProgramTests.lean`](Testing/V5ProgramTests.lean), [`Testing/WxJitTests.lean`](Testing/WxJitTests.lean), [`Testing/Effects/SubroutineCtTests.lean`](Testing/Effects/SubroutineCtTests.lean), [`Testing/Effects/SubroutineCtAllocTests.lean`](Testing/Effects/SubroutineCtAllocTests.lean), [`Testing/Effects/SubroutineCtExtTests.lean`](Testing/Effects/SubroutineCtExtTests.lean), [`Testing/Effects/CryptoAcidTestCt.lean`](Testing/Effects/CryptoAcidTestCt.lean), [`Testing/Concurrency/SmokeTests.lean`](Testing/Concurrency/SmokeTests.lean) | 8 CISC architectural shapes, verbatim `vdec-x86` Cert 1/2 checks, Tiers 0/1/2 tests, one-way W^X JIT tests, `.classicCt` adequacy + 7 negative witnesses, `EnvModel.linuxAlloc` + randomness-tape/`NoResidue`/streaming CT tests, GCC `-O2` crypto acid tests (`chacha20_quarter_round`, `chacha20_xor_stream`, `ct_shl_public_count`, `ct_zeroize`, `aead_open`), and SC concurrency smoke tests |

---

## Size & Complexity Summary

`ProofLib/X86` keeps its core verification library compact (`61` library modules, plus `15` test suites) by sharing all ISA-agnostic separation-logic tactics, object-linking cores, ELF carving, and three-tier V5 IR semantics/tactics directly from [`ProofLib/Core/`](../Core/lakefile.toml):

| Directory | Lean Files | Lines of Code | Scope |
| :--- | :---: | :---: | :--- |
| `ProofLib/X86.lean` + `Testing.lean` | 2 | 84 | Top-level library & test suite barrels |
| `Core/` | 7 | 10,373 | Register bank, decode invariance, camera world, raw operational, effect & syscall rules |
| `Logic/` + `Sep/` | 5 | 7,214 | Sealed `X86.SepProp`, Hoare & effect rules, SysV stack frames, `SepAlgebra` tactics |
| `SymExec/` | 1 | 927 | Minimal retained single-step rules for `_start`, CRT, and non-whitelisted syscalls |
| `Object/` | 2 | 1,615 | `x86RelocArch`, byte-level ELF64 relocations, and per-atom SL predicates |
| `ABI/` | 3 | 919 | System V AMD64 ABI, canonical `FnSpec`/`FnSpecAt`, and `.traced` `CtTrace`/`CtFnSpec` |
| `Effects/` | 4 | 10,999 | `SpecsX86.Ct` adequacy (`SubroutineCt`), `EnvModel.linuxAlloc` (`SubroutineCtAlloc`), single-branch `ComputesCTDeclass` (`SubroutineCtDeclass`), and randomness-tape/`NoResidue`/streaming CT (`SubroutineCtExt`) |
| `Lowering/` | 13 | 29,287 | Placement-generic relocation/decode soundness, extended integer/bit/atomic & SSE2/FP rules |
| `Program/` | 2 | 843 | Direct V5 `X86ProgLinked` (`MidProg`) and Tiers 0/1/2 exports (`Mem2Reg`/`BufReaches`/`AbsMem`) |
| `Process/` | 4 | 3,311 | Static ELF64 initialization, `FastElf`, `elab_x86_static_carve`, `MtSingleBridge`, and `elfRunsTo_of_carve_static` |
| `V4/` | 7 | 4,632 | `x86V4Arch`, `L0Machine`, Cert 1/2 checkers, & core architecture/lowering infrastructure |
| `Concurrent/` (+ `Concurrent.lean`) | 12 | 18,073 | Unified x86-64 SC concurrency semantics, Iris cameras/ghosts/invariants, IPM, `SeqLift`, syscall steps, ELF bridge, & adequacy |
| `Testing/` | 15 | 25,913 | Adversarial shapes, emitter alignment, V5 smoke tests, W^X JIT, `.classicCt` / `linuxAlloc` / `SubroutineCtExt` adequacy, crypto acid tests, & SC concurrency smoke tests |
| **Total (`ProofLib/X86`)** | **77** | **114,190** | **Zero `Arm64` imports, zero `sorry`, standard kernel axioms only** |

---

## Building, Checking, & Testing

```bash
# 1. Build the prooflib-x86 package with warnings as errors
timeout 600 lake -d ProofLib/X86 build --no-ansi --wfail

# 2. Run the x86-64 liftability census on a static EM_X86_64 ELF or .o file
cargo run --release --locked --manifest-path tools/Cargo.toml -p vdec-x86 --bin x86-decompile -- \
  --v4-census path/to/my_bin

# 3. Run trust guards and Rust oracle/lifter tests
./scripts/tcb-map --check
cargo test --locked --manifest-path tools/vdec/vdec-x86/Cargo.toml
```

> **Module hygiene:** Every `.lean` file under `ProofLib/X86/` starts with `module` and uses private `import` by default, restricting `public import` strictly to signature types and never using `import all` or nested `lean-toolchain` files.
