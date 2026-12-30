# `ProofLib/X86/V4`: x86-64 Backend for ProofLib V4 (Experimental)

> [!WARNING]
> **Experimental:** x86-64 support ([`X86/`](../../../X86/README.md), [`ProofLib/X86/`](../README.md)) is **experimental**, under active review/hardening, and excluded from external release exports. AArch64 remains the primary supported target.

`ProofLib/X86/V4/` instantiates the frozen `4.0.0` ISA-agnostic ProofLib V4 verification contracts ([`ProofLib/Core/V4/`](../../Core/V4/README.md)) for Linux x86-64 inside the standalone `prooflib-x86` Lake package (`Role::Proof`, `0 TCB`, zero `Arm64` and zero `ProofLib.Arm64` imports).

Start here for architecture, module navigation, and build commands; keep `AGENT_MEMORY.md` open for field-tested x86-64 invariants and gotchas, and [`COOKBOOK.md`](COOKBOOK.md) for copy-paste Lean 4 and Rust recipes.

---

## Stack Architecture

```text
X86/Trusted/          (frozen TCB, Role::Spec, 0 theorems; depends only on AsmCore)
  │  X86.State, X86.Instr, X86.decode, X86.execInstPure, X86.Step, X86.Effect
  ▼
ProofLib/X86/         (minimal retained machine stepper, Role::Proof, 0 TCB)
  │  X86.SepProp, X86.Reaches, X86.ExecAt, StepShapes, SepAlgebra tactics
  ▼
ProofLib/X86/V4/      (V4 architecture binding, L0→L1 Cert 1, L2 raising, Shallow & CT tactics)
  │  x86IpmLogic, x86V4Arch, x86L0Machine, x86IslandSpec, x86CheckData, L1Rules
  ▲
tools/vdec/vdec-x86/  (standalone Rust frontend implementing vdec_core::isa::IsaFrontend)
     decode_x86_stream → lift_x86_v4 (L0→L1→L2 + Origins) → emit_x86_v4_certs (Cert 1 & Cert 2)
```

Every layer is strictly additive with respect to `main` (zero `main`-owned file edits); see `docs/x86-thin-branch-plan.md` for the branch invariants and trust-isolation matrix.

---

## Which File to Read for X

| If you need... | Read | Key Exports |
|---|---|---|
| Architecture binding, `IpmLogic`, `CallConv`, islands, syscalls, `V4Arch` | [`Arch.lean`](Arch.lean) | `x86IpmLogic`, `X86Flag`, `X86Loc`, `x86CallConvTable`, `x86IslandSpec`, `x86SyscallContract`, `x86V4Arch`, `x86V4ArchWith`, `x86RawEntries`, `x86RawEntries_consistent` |
| L0 → L1 register/flag state relation & step combinators | [`L1StateRel.lean`](L1StateRel.lean) | `X86LocMap`, `x86LocIdx`, `x86LocDecEq`, `x86EnvAgrees`, `x86StateRel`, `X86L1StepSimG`, `l1Step_cons`, `l1Step_kill`, `l1Step_undef`, `l1Step_assert` |
| Shared `Core.V4.L1.L0Machine` & `IslandMachineBridge` wiring | [`L0Machine.lean`](L0Machine.lean) | `x86L0Machine`, `x86IslandMachine`, `x86TranslateLeak`, `x86IslandCheck_*`, `reaches_to_wpAtEff`, `l1StepSimG_to_wpAtEff` |
| Per-instruction L0 → L1 lifting rules for all 8 CISC shapes | [`L1Rules.lean`](L1Rules.lean) | `l1_rule_add_mem32_reg32`, `l1_rule_mov_al_bl`, `l1_rule_{inc,imul,bsf}_reg64`, `l1_rule_shl64_cl_*`, `l1_rule_rep_movsq_*`, `l1_rule_{push,pop}_reg64`, `l1_rule_call_rel`, `l1_rule_ret`, `l1_rule_div_reg64`, `l1_rule_sse_{load,store}128_aligned`, `l1_rule_syscall_6arg`, `l1_rule_pxor_ditSafe` |
| General-purpose ALU, bitwise, carry, move, & `lea` L0 → L1 rules | [`RulesAlu.lean`](RulesAlu.lean) | `l1_rule_{add,sub,and,or,xor}_reg64_reg64`, `l1_rule_xor_reg32_self`, `l1_rule_{adc,sbb}_reg64_reg64`, `l1_rule_{not,neg}_reg64`, `l1_rule_mov{,16,zx,sxd}_*`, `l1_rule_lea*_base_disp` |
| General-purpose compare, branch, `cmovcc`/`setcc`, & shift L0 → L1 rules | [`RulesFlagsCtrl.lean`](RulesFlagsCtrl.lean) | `wpOps_condCodeEval` (all 16 `CondCode`s), `l1_rule_{cmp,test}_*`, `l1_rule_cmovcc_*`, `l1_rule_setcc_reg8`, `l1_rule_{jmp,jcc}_rel`, `l1_rule_{shr,sar}64_imm` |
| General-purpose load/store, `movdqu`, string, & `rsp`-imm L0 → L1 rules | [`RulesMem.lean`](RulesMem.lean) | `l1_rule_load{64,32_zext,8_low}`, `l1_rule_movzx_r32_mem8`, `l1_rule_store{64,32,8}`, `l1_rule_sse_{load,store}128_unaligned`, `l1_rule_rep_{movsb,stosq}_*`, `l1_rule_{sub,add}_rsp_imm` |
| V4 shape, stress, Cert 1, & L2/tactic regression suites | [`V4FreezeCheck.lean`](../Testing/V4FreezeCheck.lean), [`V4StressCtUpper.lean`](../Testing/V4StressCtUpper.lean), [`V4StressMemDivSys.lean`](../Testing/V4StressMemDivSys.lean), [`V4Cert1Check.lean`](../Testing/V4Cert1Check.lean), [`V4L2AndTacticsCheck.lean`](../Testing/V4L2AndTacticsCheck.lean) | Adversarial shape checks, CT uppercase & RMW/div/syscall stress proofs, sharded Cert 1, and L2/tactic regression tests |
| Committed Rust→Lean E2E `vdec-x86` Cert 1 & Cert 2 verification | [`V4EmitterAlignmentTests.lean`](../Testing/V4EmitterAlignmentTests.lean) | Verbatim `vdec-x86` emitted `movAlBl`, `addMemRdiEax`, `x86MemRmwRepMemcpy`, `x86DivModAndSyscallWrite` (`V4Fn.wf`, sharded `checkL0L1Slice`, `checkRaise_sound`) |
| x86-64 invariants, pitfalls, & CT-safe pass matrix | `AGENT_MEMORY.md` | 12 field-tested rules (`BEq`, `IpmLogic.Entails`, `.classicCt`, `DIV`, partial-reg, `syscall`, L2 passes, `lean-ide`) |
| Worked Lean 4 & Rust proof recipes | [`COOKBOOK.md`](COOKBOOK.md) | 7 recipes: `vdec-x86`, Cert 1, Cert 2, prologues, `Shallow`/`v4_*`, `CtCallSummary`/`v4_ct_call`, `L1Rules` |
| ISA-agnostic V4 core contracts, L1 framework, & Rust decompiler | [`ProofLib/Core/V4/README.md`](../../Core/V4/README.md), [`ProofLib/Core/V4/L1/README.md`](../../Core/V4/L1/README.md), [`tools/vdec/README.md`](../../../tools/vdec/README.md) | Core `V4Fn`, `V4Arch`, `L0Machine`, `Cert1`, `L2.Raise`, `Shallow.*`, `vdec-core` |
| Thin-branch invariants & package boundaries | `docs/x86-thin-branch-plan.md` | Additive-only rules, merge-never-rebase workflow, package trust table |

Standalone machine-stepper conformance stubs live in [`../Testing/AdversarialShapes.lean`](../Testing/AdversarialShapes.lean); the Rust x86-64 frontend lives in [`tools/vdec/vdec-x86/`](../../../tools/vdec/vdec-x86/Cargo.toml).

---

## Backend Design Summary

- **Exploded-flag locations (`X86Loc`)**: 39 user-space value locations — 16 64-bit GPRs (`.gpr`), 16 128-bit XMM registers (`.xmm`), and 7 exploded `Ty.bool` flags (`.flag .cf/.pf/.af/.zf/.sf/.of/.df`). Pure-island eligibility (`x86EligibleLoc`) excludes `.gpr .rsp` and `.flag .df`.
- **System V AMD64 calling conventions (`x86CallConvTable`)**: 16-byte stack alignment, `preservedLocs := [rbx, rbp, r12, r13, r14, r15]`, and `callerReturnSlot := true` (`x86L0Machine.lrLoc? := none`) for implicit `[rsp]` return addresses.
- **Pure islands & `.classicCt` timing (`x86IslandSpec`, `X86RawId`)**: `.ditSafe` (`pxor`/AES-NI/PCLMULQDQ/immediate-count integer SSE2), `.leakInputs` (`bsf`/`bsr`/register-count SSE2 shifts), and fail-closed `.varTime` (`rcl`/`rcr`, all scalar FP including `addsd`, plus unmodeled syscalls).
- **Linux x86-64 syscalls (`x86SyscallContract`)**: `rax` number/return, `[rdi, rsi, rdx, r10, r8, r9]` arguments, killed `[rcx, r11]`, `preservesTlsBase := true`, and 28 whitelisted `SyscallId`s (`clone`, `vfork`, `execve`, `rt_sigreturn`, and `arch_prctl` rejected).
- **Dual-mode `V4Arch` (`x86V4Arch`)**: `.erased` collapses `emitLeak` and `ditInv` to `X86.emp` (zero CT overhead); `.traced` enforces `LeakEvent.preservesCT`, failing closed on `.rawVarTime`.

---

## Building, Checking, & Testing

```bash
# 1. Full thin-branch gate (additive diff guard, trust/isolation lints, Markdown links,
#    scoped --wfail Lake builds for X86 + ProofLib/X86, and strict kernel axiom audit)
./scripts/ci/check-x86-thin-branch.sh
./scripts/ci/check-x86-thin-branch.sh --fast    # lints & diff guard only

# 2. Build the prooflib-x86 Lake package directly (warnings as errors)
timeout 600 lake -d ProofLib/X86 build --no-ansi --wfail

# 3. Run the standalone Rust vdec-x86 test suite (decoder, lifter, Cert 1/2 emitter, stress tests)
cargo test --locked --manifest-path tools/vdec/vdec-x86/Cargo.toml

# 4. Single-file incremental Lean check / outline inside ProofLib/X86
#    ALWAYS pass --no-lake --lean-path so lean-ide resolves prooflib-x86 instead of ProofLib/Core
LP="$(lake -d ProofLib/X86 env printenv LEAN_PATH)"
.agents/skills/lean-ide/lean-ide check --no-lake --lean-path "$LP" ProofLib/X86/Testing/V4Cert1Check.lean
.agents/skills/lean-ide/lean-ide outline --no-lake --lean-path "$LP" --public-only ProofLib/X86/V4/Arch.lean
```

> **Package hygiene:** [`ProofLib/X86/lakefile.toml`](../lakefile.toml) uses `srcDir = "../.."` and depends only on `asm-core`, `x86`, and `prooflib-core`. Never add `Arm64` or `prooflib-arm64` imports, never create a nested `lean-toolchain`, and keep every `.lean` file starting with `module` (zero `import all`).
