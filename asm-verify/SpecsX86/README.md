# `SpecsX86`: x86-64 User-Readable Specification DSL (Experimental)

> [!WARNING]
> **Experimental:** Linux x86-64 (`EM_X86_64`) support across [`X86/`](../X86/README.md), `SpecsX86/`, and [`ProofLib/X86/`](../ProofLib/X86/README.md) — as well as constant-time subroutine specifications (`SpecsX86.Ct`, [`Specs/Dsl/Ct.lean`](../Specs/Dsl/Ct.lean)) — is **experimental** and under active review; interfaces may change without notice. (The AArch64 core functional Spec DSL in [`Specs/Dsl.lean`](../Specs/Dsl.lean) is **not** experimental.)

Opt-in x86-64 library specification vocabulary (`Lib::SpecsX86`, `Role::Spec`, `TrustCategory::CaseStudiesTcb`, zero `Arm64` / `Specs` / `ProofLib` / `Iris` imports, zero theorems):

- [`../SpecsX86.lean`](../SpecsX86.lean) — Umbrella module re-exporting `SpecsX86.{SepLogic,Core,Linux,Ct}`.
- [`SepLogic.lean`](SepLogic.lean) — Ground byte-granular separation logic for x86-64.
- [`Core.lean`](Core.lean) — OS- and ABI-parametric System V AMD64 subroutine Hoare specifications.
- [`Linux.lean`](Linux.lean) — Linux user-space x86-64 subroutine and static ELF64 library wrappers.
- [`Ct.lean`](Ct.lean) — Experimental x86-64 constant-time subroutine specifications (`.classicCt`, `ComputesCT`, `ComputesCTDeclass`).
