# `tools/isa-oracle` — Common AArch64 & x86-64 ISA Oracle Interface (`[TEST ONLY]`)

`isa-oracle` is a zero-dependency crate defining uniform Rust traits (`Arm64Oracle`, `x86::X86Oracle`), typed architectural states (`CpuState`, `x86::X86State`), test inputs (`TestInput`, `x86::X86TestInput`), execution outcomes (`Outcome`, `x86::X86Outcome`), step effect traces (`StepEffectTrace`, `x86::X86StepEffectTrace`), and differential comparison/adjudication policies (`Policy`, `x86::X86Policy`) shared across all ISA evaluators:

### AArch64 (`Arm64Oracle`)
1. **Official ARM Sail Armv9.4-A (`rems-project/sail-arm`)**: [`tools/sail-aarch64`](../sail-aarch64/README.md) (`SailOracle`)
2. **Unicorn Engine (`UC_ARCH_ARM64` / `UC_CPU_ARM64_MAX`)**: [`tools/unicorn-aarch64`](../unicorn-aarch64/README.md) (`UnicornOracle`)
3. **Lean 4 `Arm64.Step` / `Arm64.execInst` (`diff_eval --serve`)**: [`tools/run-trusted-tests`](../run-trusted-tests/src/lib.rs) (`LeanOracle` backed by `Arm64/Testing/Harness/Serve.lean`)

### x86-64 (`x86::X86Oracle`)
1. **Sail x86-64 (`shina-lab/sail-x86`)**: [`tools/sail-x86`](../sail-x86/README.md) (`SailX86Oracle`)
2. **Unicorn Engine (`UC_ARCH_X86` / `UC_MODE_64`)**: `tools/unicorn-x86` (`UnicornX86Oracle`)
3. **Physical Linux x86-64 Silicon (`ptrace`)**: `tools/x86-native-oracle` (`NativeX86Oracle`)
4. **Lean 4 `X86.Step` / `X86.execInst` (`x86_diff_eval --serve`)**: [`tools/run-trusted-tests`](../run-trusted-tests/src/lib.rs) (`LeanX86Oracle` backed by `X86/Testing/Harness/Serve.lean`)

## Key Exports

| Item | Description |
| :--- | :--- |
| [`CpuState`](src/lib.rs) / [`x86::X86State`](src/x86.rs) | Complete user-space register, flag, FP/SIMD, and TLS state for AArch64 (`EL0`) and x86-64 (`CPL=3`). |
| [`TestInput`](src/lib.rs) / [`x86::X86TestInput`](src/x86.rs) | Canonical single- or multi-instruction test inputs with code/data pages, permissions, watch ranges, `exit_pc`/`exit_rip`, and `max_steps` (plus NOP neutralization for unmodeled probes). |
| [`Outcome`](src/lib.rs) / [`x86::X86Outcome`](src/x86.rs) | Typed execution results (`Ok`, `Unmodeled`, `Fault`, `Syscall`, `StepLimit`, `OracleError`) and per-step memory-access traces (`StepEffectTrace`, `X86StepEffectTrace`). |
| [`Arm64Oracle`](src/lib.rs) / [`x86::X86Oracle`](src/x86.rs) | Uniform oracle traits (`name`, `load`, `step`, default `run`, default `run_batch`). |
| [`Policy`](src/lib.rs) / [`x86::X86Policy`](src/x86.rs) | Differential comparison and multi-oracle adjudication rules (`diff`, `diff_x86_with_policy`, `adjudicate_three_way`, `diff_x86_step_effects`). |

## Running Tests

```bash
cargo test --locked --manifest-path tools/Cargo.toml -p isa-oracle
```
