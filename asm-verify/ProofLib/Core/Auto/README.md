<!--
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-->

# Opt-In Proof Automation (`ProofLibCoreAuto` & `ProofLibArm64Auto`)

Zero-TCB (`[propext, Classical.choice, Quot.sound]` only), additive, opt-in Lean 4 proof automation for ProofLib V5 machine-code proofs:

- **`ProofLibCoreAuto`** (`ProofLib/Core/Auto/`): ISA-agnostic pure solvers, Diaframe-style separation-logic bi-abduction, and native-IPM V5 stepping over `IpmLogic` and `V4Arch`.
- **`ProofLibArm64Auto`** (`ProofLib/Arm64/Auto.lean`): thin AArch64 registration layer adding `AtomSep.ptsToU{8,16,32,64,128}` scalar aliases, `CallSpec`/`V4CallSpec`/`Arm64ExtCallee`/`matchGprList` normalizers (`regsOfVals_gprs{1..8}_x*`, `regsOfVals_sret{0..4}_*`, `CallSpec.sret0..4`, `V4CallSpec.withTailAlloca`, `Arm64ExtCallee.ofCallSpec*`/`ofAbiCallOk*`, `matchGprList_{0..8}_elim`, pre-indexed in `sl_call_simp`), concrete `ElimBupd` instances for `arm64V4Arch`/`progArch`/`progArchN`, and `RODataAtomLoaded` persistent extraction.

Both libraries are separate precompiled `lean_lib` targets so importing them never invalidates core `ProofLib` `.so` caches.

## Quick Start

Import privately in any AArch64 proof module (never `public import`):

```lean
import ProofLib.Arm64.Auto
```

Register module-local struct ownership predicates with `attribute [local sl_unfold]` (or `@[local sl_unfold]` on private definitions) so `sl_auto`, `v5_steps`, and `v5_call!` open and fold them on demand:

```lean
@[local sl_unfold]
private def WidgetOwn (p : BitVec 64) (a b : BitVec 64) : SepProp :=
  ⌜p ≠ 0#64⌝ ∗ ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b
```

## Architecture & Module Map

| Module | Role |
|---|---|
| [`Auto.lean`](../Auto.lean) | Umbrella re-export for `ProofLibCoreAuto` |
| [`Solvers/PureCtx.lean`](Solvers/PureCtx.lean) | Heavy-sep `LCtx` filtering, `And`-flattening, `AllocaId`-safe BFS relevance pruning, heartbeat-capped speculative probes, `@[auto_pure_simp]` |
| [`Solvers/BvNat.lean`](Solvers/BvNat.lean) | `BitVec ↔ Nat` bridge (`bv_nat`), `evalOvfPred`/`evalCmpPred`/`bvInsertBits`/`bvClz`/`bvRbit` normalization (`v5_bv_norm`, `v5_bv_solve`), affine `BitVec 64` pointer decomposition |
| [`Solvers/ByteSlice.lean`](Solvers/ByteSlice.lean) | `Val.encodeLE`/`decodeLE` ↔ `leBytes*`/`word*OfBytesLE`, `List`/`ByteArray`/`readSlice`/`writeSlice` bridges, 1/2/4/8-byte expansion (`byte_slice_norm`, `byte_slice_solve`) |
| [`Solvers/AutoPure.lean`](Solvers/AutoPure.lean) | Tiered pure dispatcher (`auto_pure`, `auto_pure_fast`, `cond_bv_solve`) and `decideProp?`/`decideBool?` |
| [`SL/Rules.lean`](SL/Rules.lean) | `IpmLogic`-polymorphic `BiAbduct`/`BiAbductBupd`, `SlCont`, `bupd`-aware framing/wand/existential rules, unconditional `ptsTo`/`ptsToUninit` carve/coalesce/reclaim lemmas |
| [`SL/Hints.lean`](SL/Hints.lean) | Scoped persistent hint registries (`@[sl_unfold]`, `@[sl_split]`, `@[sl_merge]`, `@[sl_pers]`, `@[sl_call_unfold]`) and scalar `ptsTo` alias table |
| [`SL/MemAbduct.lean`](SL/MemAbduct.lean) | Native-IPM arithmetic-aware memory bi-abductor: affine matching, single-chunk carving, `ptsTo .full → |==> ptsToUninit` reclamation (preserving untouched prefix/suffix live bytes on partial overlaps), multi-chunk coalescing (concrete and symbolic lengths), and extended `wpBlockTerm` `ElimBupd` synthesis |
| [`SL/Engine.lean`](SL/Engine.lean) | Multi-pass Diaframe loop (`sl_unpack`, `sl_frame`, `sl_auto`, `sl_auto!`, `sl_apply`, `sl_have`, `sl_pack`) with deferred pure goals, rigid MVar pinning, argument congruence, wand restoration, and speculative struct open/close |
| [`V5/Rules.lean`](V5/Rules.lean) | Native `EnvsEntails` rules for `Op.load`, `Op.store` (linear `writeSlice` in-place slice stores), `Op.undef`, `Op.assert`, `Op.call`, `Op.callInd`, `Term.tailCall`, `Term.tailCallInd` (`progArch`, `progArchN`, raw `V4Arch`), `ite` branching, and `blockAbsorbsBupdAuto` (`.load`/`.store`/`.storeAtm`/`.callInd`/`.tailCallInd`/`.undef`) |
| [`V5/Step.lean`](V5/Step.lean) | `O(1)` RHS-only pure/enter/term lift, cached `L2.raiseFn` entry (incl. `MidBlockCtx.wpBlk` and `List.reverse` reduction), native `Op.load`/`Op.store`/`Op.assert`, unified `v5_call!` / `v5_tailcall!` (incl. `MidSpecOk`, `wpProgCallN`, and `Arm64EnvCtx.withCall`/`Arm64ExtCallee.envCtxOf` auto-resolution), `v5_branch*`, `v5_steps`, `v5_auto`, `v5_jump!` |
| [`Arm64/Auto.lean`](../../Arm64/Auto.lean) | AArch64 `ptsToU*`, `CallSpec`/`V4CallSpec`/`matchGprList`, `RODataAtomLoaded`, and `ofCallSpecRet1` registrations |

## Tactic Reference

### 1. Pure Solvers (`Solvers/`)

| Tactic | Behavior |
|---|---|
| `bv_nat` | `BitVec ↔ Nat` arithmetic bridge + `omega` with `AllocaId`-safe pruning (avoids `omega` WHNF blowups on `2^64` and `SepProp` hypotheses) |
| `v5_bv_norm` | Normalizes `evalOvfPred`, `evalCmpPred`, `bvInsertBits`, `bvClz`/`bvRbit`/`bvCtz`/`bvBswap`, and `zext`/`trunc` bit-0 patterns |
| `v5_bv_solve` / `v5_bv_solve_fast` | `bv_nat` → `v5_bv_norm` + `bv_solve_fast` → (when `v5_bv_solve`) `bv_smt` / `bv_solve` |
| `byte_slice_norm` / `byte_slice_solve` | Normalizes `Val.encodeLE`/`decodeLE`, `leBytes*`, `word*OfBytesLE`, `List.take`/`drop`, `ByteArray`, and solves via small-width expansion, `list_solve`, and `slice_smt` |
| `auto_pure` / `auto_pure_fast` | Tiered dispatcher (`rfl`/assumption → affine BV → `bv_nat` → `byte_slice_solve` → `v5_bv_solve` → `cond_bv_solve`); prints remaining subgoals on failure |
| `cond_bv_solve` | Splits `ite`/`dite` conditions (`Classical.em`) and discharges each branch with the pure solver stack |

### 2. Diaframe Separation Logic (`SL/Engine.lean`)

| Tactic | Behavior |
|---|---|
| `sl_unpack` | Enters IPM, canonicalizes the `IpmLogic` instance, deduplicates colliding leaf names, honors self-naming `"h" ∷ P` wrappers (routing `⌜φ⌝` → `LCtx`, `□`/`SepPersistent` → `Δp`, `"_"` → drop), and unpacks `∗`, `∃ₛ`, `⌜φ⌝`, reducible `ite`/`dite`, and constructor-applied `match`/`casesOn` leaves in `Δs` |
| `sl_frame [h₁, ...]?` | Partial framing without all-or-nothing rollback; strips `named` wrappers in goals transparently and leaves unmatched spatial/pure residuals |
| `sl_auto [h₁, ...]?` | Multi-pass bi-abduction: exact/affine framing, memory carve/coalesce/reclaim (`\|==>`), deferred pure goals, iterative-deepening struct open/pack, persistent extraction, and wand restoration (leaves unsolved residuals) |
| `sl_auto! [h₁, ...]?` | Same as `sl_auto`, failing unless all subgoals close completely |
| `sl_apply e (with [h₁, ...])?` | Applies entailment, wand, or `wpBlockTerm` continuation lemma `e`, matching arguments modulo congruence and framing preconditions |
| `sl_have (nm \| _ := )? e (with [h₁, ...])?` | Forward-applies `e` in IPM context, framing its precondition and introducing its postcondition as `nm` (e.g., `sl_have h := myLemma` or `sl_have _ := myLemma`) |
| `sl_pack (nm \| _ := )? p (with [h₁, ...])?` | Folds/packs predicate `p` from current `Δs` into hypothesis `nm` (e.g., `sl_pack h := MyStruct ...`) |

### 3. Native-IPM V5 Steppers (`V5/Step.lean`)

| Tactic | Behavior |
|---|---|
| `v5_call! (spec)? (=> r \| _ \| (r0, ...))? (with [h₁, ...])?` | Steps `Op.call`, `Op.callInd`, `Term.tailCall`, or `Term.tailCallInd` across `progArch`, `progArchN`, raw `V4Arch`, `MidSpecOk`, and `wpProgCall`/`wpProgCallN` lemmas (auto-resolving `withCall`/`withCallInd`/`Arm64ExtCallee.envCtxOf` chains when no explicit `spec` is passed); normalizes `CallSpec`/`AbiSpec`, reclaims `ptsTo .full → \|==> ptsToUninit`, and unpacks returns/postcondition |
| `v5_tailcall! (spec)? (=> r \| _ \| (r0, ...))? (with [h₁, ...])?` | Alias for `v5_call!` on `Term.tailCall` / `Term.tailCallInd` (including `V4CallSpec.withTailAlloca`) |
| `v5_load_uninit` | Steps `Op.load` directly from an exact or prefix `ptsToUninit` leaf in IPM (also tried automatically as a fallback inside `v5_steps`) |
| `v5_branch (as h)?` | Prunes a cheaply decidable `ite` branch (capped at 10k heartbeats, no `grind`/`bv_smt`), or splits introducing `h` (default `hCond`) |
| `v5_branch_split (as h)?` | Splits an `ite` branch immediately without running speculative branch-pruning probes |
| `v5_branch_true` / `v5_branch_false` | Takes the `true`/`false` branch of `ite`, discharging the guard with `auto_pure` (leaves a subgoal if unsolved) |
| `v5_steps [h₁, ...]? (until [b₁, ...])?` | Straight-line stepper across `Op.pure`, `Op.undef`, `Op.assert`, `Op.load` (incl. `ptsToUninit` and sub-word scalar loads), `Op.store`, `Op.isaRaw`, `Term.br`, and cheaply decidable `Term.condBr`, with cached `L2.raiseFn` single-block entry; steps supplied call specs `[h₁, ...]`; stops at undecided branches, revisited blocks, and `until` block IDs |
| `v5_steps_block [h₁, ...]?` | Single-block variant of `v5_steps` that stops before entering the next `wpBlockTerm` (including when started mid-block at `wpOps`/`wpTerm`) and steps supplied call specs `[h₁, ...]` |
| `v5_auto [h₁, ...]? (until [b₁, ...])?` | Full native-IPM VCGen: straight-line steps, capped branch pruning, up to 4 live branch splits per path, supplied call specs, `until` cutpoints, and speculative return closing via `sl_auto` |
| `v5_jump! e (with [h₁, ...])?` | Alias for `sl_apply e (with [h₁, ...])?` on block continuations (`wpBlockTerm`) |

## Scoped Attributes

Always prefer `attribute [local ...]` (or `@[local ...]`) inside proof modules so hints do not leak across downstream importers:

| Attribute | Effect |
|---|---|
| `@[local sl_unfold]` | Bidirectional on-demand unfolding (open from `Δs` and fold into RHS) |
| `@[local sl_unfold_lhs]` / `@[local sl_unfold_rhs]` | One-sided on-demand unfolding |
| `@[local sl_split]` / `@[local sl_merge]` | Custom spatial entailment split/merge hints |
| `@[local sl_pers]` | Non-consuming persistent extraction hints (`RODataAtomLoaded` is pre-registered) |
| `@[local sl_call_unfold]` | Additional definitions/lemmas unfolded during `v5_call!` spec normalization |
| `@[local auto_pure_simp]` | Cheap, terminating pure normalization lemmas used by `bv_nat` and `auto_pure` |

## Practical Usage Notes

1. **`AbiSpec` callees without wrapper boilerplate**: Pass `fnSpecAt_of_abiCallOk_c ...` directly to `v5_call!`. `CallSpec.ofAbiSpec` and the pre-registered `regsOfVals_gprs{1..8}_x*` lemmas normalize arguments and returns in `O(1)` without expanding 64-field `MachineRegs.mk`, and `MemAbduct` automatically reclaims `ptsTo .full → |==> ptsToUninit` for uninitialized out-parameters.
2. **Direct `MidSpecOk` and `wpProgCallN` lemmas**: `v5_call!` automatically matches `MidSpecOk`, `wpProgCall`, and depth-indexed `wpProgCallN` hypotheses (both explicit and scanned from `LCtx`).
3. **Choosing `v5_steps` vs. `v5_steps_block`**: Use `v5_steps_block` before invoking an explicit block continuation lemma via `v5_jump!`; use `v5_steps` or `v5_auto` to step straight through linear and diamond CFGs without single-use block lemmas.
4. **Raw direct calls and `|==>`**: `ProofLib.V4.wpOp` (`.call`) and `wpTerm` (`.tailCall`) carry no outer `bupd` on a raw `V4Arch` (unlike `.callInd`, `progArch`, and `progArchN`), so `ElimBupd` does not hold unconditionally on raw direct calls. When a raw tail call wraps its callee with `V4CallSpec.withTailAlloca`, `sl_auto` preserves `|==> allocaRes ...` inside `∗` and matches existing `|==>` hypotheses, view-shift lemmas passed via `with [...]`, or whole-leaf `ptsTo .full → |==> ptsToUninit` splits directly.
5. **Tests**: Positive and negative `#guard_msgs` regression suites live under [`ProofLib/Arm64/Testing/Auto/`](../../Arm64/Testing/Auto/SmokeTests.lean).
