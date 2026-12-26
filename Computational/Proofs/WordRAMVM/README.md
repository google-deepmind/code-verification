# `WordRAMVM` & `FunVM` Universal Verified Compiler (`Computational/Proofs/WordRAMVM/`)

Untrusted proof-only infrastructure (**0-TCB**: zero edits to `Specifications/`, `Theorems/`, `ComparatorChallenge/`, `comparator/`, or `Arm64/Trusted/`).

This directory implements the first phase of the computational proof refactor (PQXDH `KeyInd` closure): replacing the monolithic `WordRAM.Form1` dependent de Bruijn AST / static-inlining reductions with a universal, verified bytecode VM (`WordRAMVM`) and structured high-level compiler (`FunVM`).

## Module Map

### 1. Bytecode VM Foundation (`WordRAMVM/`)
- `ISA.lean`, `Stmt.lean`, `Interpreter.lean`, `InterpreterBulk.lean`: 16-opcode `OracleWordRAM` bytecode ISA, structured statements, and bulk memory ops (`memcpy`/`memset`/`memcmp`/`memlt`).
- `Bank0Trampoline.lean`, `Soundness1.lean`, `Stdlib/Transducer.lean`: Bank-0 coroutine trampoline, bit-packing primitives, and 1-stage/2-stage `Transducer` composition (`runTransducer1`, `runTransducer2`, `QueryCostWithin`).

### 2. Universal Verified Compiler (`WordRAMVM/FunVM/`)
- `Syntax.lean`, `WireCodec.lean`, `WireCodecRT.lean`: First-order structured language (`FVal`, `FStmt`, `FFunc`, `FProg`), `WireSchema` exact `BitCodec` round-trips, and compiled wire-codec runtime (`16 MiB` `.olean.private`).
- `CompileOps.lean`, `CompileBytes.lean`, `Compile.lean`: Verified compiler from `FunVM` to `WordRAMVM` bytecode (`8.7 MiB` `.olean.private`, 0 `omega`).
- `CoreLink.lean`, `DriverBase.lean`, `Driver1.lean`, `Driver2.lean`: Universal 1-stage (`FunDriver1Spec`, `funVM_linked1_targetRAMWithin`) and 2-stage (`FunDriver2Spec`, `funVM_linked2_targetRAMWithin`) Word-RAM adversary drivers with split RO/online `QueryCostWithin`.
- `StaticSafety.lean`, `StaticCost.lean`: Domain-agnostic static safety verifier (`FValVmState`, `evalOk_ret_typed`, `funCallOk_of_evalOk_zero`) and unified static cost/step analyzer (`IdTree`, `@FStmt.rec`, `stepStmt_sound`) shared across `Shcr`, `Sig`, and `Gdh` witness drivers.
- `Lib/Avl.lean`, `Lib/Crypto.lean`: Reusable $O(\log N)$ copy-on-write AVL map and `primSpec` oracle wrappers.

### 3. Shared PQXDH Libraries (`WordRAMVM/FunVM/Pqxdh/Common/`)
- `BudgetDom.lean`: Hoisted `Q4`/`Q8` polynomial budget dominance, `A_guarded` response-size guard (`respFitsGuard_*`), `GameAdvRAMWithin` query-budget tightening, and `pqxdhTimeH`/`pqxdhAddrBudget` bridges.
- `SigDdhLib.lean`: Shared wire schemas, `ShortAnsAt` bounds, 31-function `primSigDdhCryptoFns` bundle (19 lifted `PrimQuery` wrappers + 9 crypto helpers + `sigSignOracleFn`/`ddhOracleFn`/`guardDdhOracleFn`), `routeUnifAssoc` query bounds, and `GapSigNativeRAMWithin`/`GapDhNativeRAMWithin` bridges.
- `KeyIndEquivLib.lean`: Shared query-bound, RO/online coupling, `evalDistEq`, and `StateT`/`SimRel` equivalence lemmas factored out across `ShcrEquiv`, `SigEquiv`, `GdhEquiv`, `SigQueryBounds`, and `GdhQueryBounds`.

### 4. Phase 1: PQXDH `KeyInd` Closure (`WordRAMVM/FunVM/Pqxdh/KeyInd/`)
- **KEM-SHCR (2-stage, `Driver2`)**: `ShcrProg`, `ShcrEvalBase`..`ShcrEntryEval`, `ShcrEquiv`, `ShcrWitnessProg`, `ShcrWitnessOracle`, `ShcrWitnessDriver`, `ShcrWitness` (`shcr_ram_witness_27`).
- **One-Key `GapSigEufCma` (1-stage, `Driver1`)**: `SigProg`, `SigEvalBase`..`SigDispatchEval`, `SigQueryBounds`, `SigEquiv`, `SigWitnessProg`, `SigWitnessDriver`, `SigWitness` (`sig_ram_witness_27`).
- **One-Key `GapDhWithSign` (1-stage, `Driver1`)**: `GdhProg`, `GdhEvalBase`..`GdhEvalHandle`, `GdhQueryBounds`, `GdhEquiv`, `GdhWitnessProg`, `GdhWitnessDriver`, `GdhWitness` (`gdh_ram_witness_27`).
- **Combined Headline**: `ShallowCombiner.lean` + `Headline.lean` (`pqxdhKeyIndAbstractδAt_27_closed : PqxdhKeyIndAbstractδAt (2 ^ 27) S`, `pqxdhKeyIndAbstractδAt_35_closed`), wired into `Computational/Proofs/WordRAM/Compile/PqMFTightHeadline.lean` and `Computational/Proofs/WordRAM/Form1/Pqxdh/PqxdhHeadlineClosed.lean`.

## Key Invariants & Engineering Conventions

- **Zero solver bloat**: All `FunVM` and `KeyInd` reduction modules use `0` `omega`/`linarith`/`nlinarith`/`ring`/`ring_nf` (only the thin 190-LOC `ShallowCombiner.lean` real-number summation glue uses `ring`/`linarith`) and `0` compiler-trust tactics (`native_decide`/`bv_decide`).
- **Kernel-fast arithmetic**: Never leave large constants (`2 ^ 18`, `2 ^ 27`, `278528`) on the right-hand side of `Nat.add`/`Nat.mul` during `isDefEq` (both recurse structurally on their 2nd argument in Lean's kernel), and generalize `nIO := n + 2 ^ 18` as an opaque `Nat` with `hNIO : 2 ^ 18 ≤ nIO` so both C++ `leanchecker` and Rust `con-ron --verified --jobs=1` stay fast without unary `whnf` blowup.
- **Lean `v4.37.0` implicit `@[defeq]` validator**: Bare `:= rfl` triggers `@[defeq]` validation with `smartUnfolding := false`, which stalls on nested-inductive `WireSchema` reductions (`WireSchema.rec_1`). Use `:= (rfl)` (parenthesized) or explicit `simp only` on kernel-evaluated `Bool` checks (`checkListAux`, `checkFnS`, `WireSchema.size`).
- **`stripGdhState` coupling (`GdhEquiv`)**: `gdhInitFinishSpec` leaves 4 unread initiator metadata fields (`honestPeer`, `spkHonest`, `opkHonest`, `pqspkHonest`) default; `GdhCoupled` couples initiator entries via `vs.stA = stripGdhState stA`.
- **Module encapsulation**: Every file starts with `module`, defaults to private `import`, restricts `public import` to signature types, and keeps `public def` driver specs opaque (not `@[expose]`).

## Kernel Replay Benchmark (`PqxdhKeyIndAbstractδAt (2 ^ 27) S`, All 3 Reductions)

Measured on `Lean v4.37.0` against `Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.Headline.pqxdhKeyIndAbstractδAt_27_closed`:

| Metric | Legacy `WordRAM.Form1` (`KeyInd`) | `FunVM` (`KeyInd` — `Sig` + `Shcr` + `Gdh`) | Speedup / Reduction |
|---|---:|---:|---:|
| Export NDJSON size | `2,775 MiB` | **`796 MiB`** (`15.39M` lines) | **3.49× smaller** |
| `leanexport` time / peak RSS | — | **`50.2 s`** / `4.95 GiB` | — |
| C++ `leanchecker --silent --from-export` | `4,017 s` (`66m 57s`) | **`186.6 s` (`3m 06.6s`)** / `1.76 GiB` | **21.5× faster** |
| Verified Rust `con-ron --verified --jobs=1` | — | **ACCEPTED `45,605` decls in `80.9 s` (`1m 20.9s`)** / `1.40 GiB` | **100% verified** |
