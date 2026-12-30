/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import Lean
import ProofLib.Core.V5.MidProg.Tactics
import ProofLib.Core.V4.Tactics.ErasedStep
meta import ProofLib.Core.V4.Tactics.ErasedStep
public import ProofLib.Core.V4.WP.Refinement
public import ProofLib.Core.V4.L2.Raise

/-!
# V5 Affine Offset Peeling, L2 Block Reducer Caching, & Non-DefEq `proveAddrEq?` Tests

ISA-agnostic regression and micro-benchmark suite covering:
1. Mod-2^64 `peelBv64ConstOffset` (`+` negative wrapped offsets and `-` `HSub.hSub`) with
   `< 1 ms` `tryCloseBvAffineEq?` bridging in `runProgLoadSlice` / `runProgStoreExact`.
2. `.w8` singleton `[b]` load returning `b` directly (without `[b][0]`).
3. Multi-byte slice load at a negative-wrapped peeled relative offset (`(ab 0 + 1840) + (-31)`
   into `ptsTo (ab 0 + 1808) .full [b0, b1, b2, b3]`).
4. Fast rejection of non-defeq symbolic affine `BitVec 64` addresses in `proveAddrEq?`
   (no bare default-transparency `rfl` unfolding `BitVec.add`).
5. 256-op negative-offset V5 stack block under `L2.raiseFn`: fast `rodataConstFold`/
   `explodedFlagCmpFusion`/`partialRegInsertFold`/`deadCodeElim` short-circuits and `O(1)`
   per-module `reduceL2RaiseFnBlockProof?` caching across repeated `prog_enter` calls.
-/

set_option autoImplicit false

namespace ProofLib.Core.Testing.V5PeelL2Tests

open AtomSep AtomSep.IPM ProofLib.V4 ProofLib.V4.L2 ProofLib.V4.Tactics ProofLib.Core.V5

/-! ## 1. Mod-2^64 Offset Peeling, Singleton `[b]` Load, & `HSub` Store -/

/-- Single negative-offset `.w8` load (`sp + (-32#64)`) from singleton `[k0]`, XOR with `[c0]`,
    and stores back to `buf` and `sp + (-32#64)`. -/
@[expose] public def fnNegOffSingleton : V4Fn where
  cc := 0
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops :=
          [ .pure (.const .w64 (BitVec.ofNat 64 (2 ^ 64 - 32))) [],
            .pure (.bin .add .w64) [2, 0],
            .load .w8 0,
            .load .w8 3,
            .pure (.bin .xor .w8) [0, 1],
            .store .w8 5 0,
            .store .w8 3 1 ]
        term := .ret [] } ]

/-- Verify that affine-bridged `.w8` singleton `[k0]` returns `k0` directly (without `[k0][0]`),
    exact-base `[c0]` preserves `[c0][0]`, and `(ab 0 + 1840#64) + (-32#64)` bridges to
    `ab 0 + 1808#64` in both load and store. -/
public theorem test_neg_offset_singleton_direct_byte {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {post tailPost : List Val → Prop_}
    (bufPtr : BitVec 64) (k0 c0 : BitVec 8)
    (hPost : A.logic.Entails
      (A.logic.sepConj
        (A.logic.ptsTo (ab 0 + 1808#64) .full (Val.encodeLE .w8 (.int .w8 [c0][0])))
        (A.logic.ptsTo bufPtr .full (Val.encodeLE .w8 (.int .w8 ([c0][0] ^^^ k0)))))
      (post [])) :
    A.logic.Entails
      (A.logic.sepConj
        (A.logic.ptsTo (ab 0 + 1808#64) .full [k0])
        (A.logic.ptsTo bufPtr .full [c0]))
      (wpBlockTerm A .erased envCtx cfg fnNegOffSingleton ab post tailPost onExit 0
        [.int .w64 (ab 0 + 1840#64), .int .w64 bufPtr]) := by
  prog_enter
  prog_steps_block 20
  exact hPost

/-- Verify `HSub.hSub` (`(ab 0 + 1840#64) - 32#64`) store into `ptsToUninit (ab 0 + 1808#64) 1`
    and multi-byte slice load at `(ab 0 + 1840#64) + (-31#64)` into `ptsTo (ab 0 + 1808#64) .full bs`. -/
@[expose] public def fnSubAndSlice : V4Fn where
  cc := 0
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w8]
        ops :=
          [ .pure (.const .w64 32#64) [],
            .pure (.bin .sub .w64) [2, 0],
            .store .w8 0 2,
            .pure (.const .w64 (BitVec.ofNat 64 (2 ^ 64 - 31))) [],
            .pure (.bin .add .w64) [4, 0],
            .load .w8 0 ]
        term := .ret [0] } ]

public theorem test_hsub_uninit_store_and_neg_slice_load {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {post tailPost : List Val → Prop_}
    (b0 b1 b2 b3 : BitVec 8)
    (hPost : ∀ P, A.logic.Entails P (post [.int .w8 [b0, b1, b2, b3][1]])) :
    A.logic.Entails
      (A.logic.sepConj
        (A.logic.ptsToUninit (ab 0 + 1808#64) 1)
        (A.logic.ptsTo (ab 0 + 1808#64) .full [b0, b1, b2, b3]))
      (wpBlockTerm A .erased envCtx cfg fnSubAndSlice ab post tailPost onExit 0
        [.int .w64 (ab 0 + 1840#64), .int .w8 b0]) := by
  prog_enter
  prog_steps_block 20
  exact hPost _

/-! ## 2. Fast Non-DefEq Affine `proveAddrEq?` Rejection (No Bare `rfl` Blowup) -/

/-- Verify `proveAddrEq?` closes negative-wrapped equalities via `< 1 ms` `tryCloseBvAffineEq?`
    and rejects non-defeq symbolic affine BV64 inequalities without burning `rfl` heartbeats. -/
public theorem test_proveAddrEq_neg_affine_and_fast_reject
    (ab : AllocaId → BitVec 64) (symOff : Nat) (_hSym : symOff = symOff) :
    ((ab 0 + 1840#64) + BitVec.ofNat 64 (2 ^ 64 - 32) = ab 0 + 1808#64) := by
  run_tac do
    let g ← Lean.Elab.Tactic.getMainGoal
    g.withContext do
      let ty := (← Lean.instantiateMVars (← g.getType)).consumeMData
      let some (_, lhs, rhs) := ty.eq? | throwError "expected Eq"
      -- Construct symbolic non-defeq affine address `(ab 0 + 1840#64) + BitVec.ofNat 64 symOff`
      -- and check `proveAddrEq?` rejects 16 comparisons quickly without bare `rfl`.
      let base1840 := lhs.getArg! 4
      let symFVar ← Lean.Meta.getLocalDeclFromUserName `symOff
      let symBv := Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 64) symFVar.toExpr
      let symAddr ← Lean.Meta.mkAppM ``HAdd.hAdd #[base1840, symBv]
      for i in [:16] do
        let slot ← Lean.Meta.mkAppM ``HAdd.hAdd
          #[rhs.getArg! 4, Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 64) (Lean.mkNatLit (1808 + i))]
        if (← proveAddrEq? symAddr slot).isSome then
          throwError "unexpected proof for symbolic non-equal affine address {i}"
      let some pf ← proveAddrEq? lhs rhs
        | throwError "proveAddrEq? failed to close negative-wrapped affine equality"
      g.assign pf

/-! ## 3. 256-Op Negative-Offset V5 Stack Block & L2 Reducer Caching Micro-Benchmark -/

@[expose] public def mkIterOps (i : Nat) (depth : Nat) : List Op :=
  let bufIdx := depth
  let spIdx := depth + 1
  let negOff : BitVec 64 := BitVec.ofNat 64 (2 ^ 64 - 32 + i)
  let posOff : BitVec 64 := BitVec.ofNat 64 i
  [ .pure (.const .w64 negOff) [],
    .pure (.bin .add .w64) [spIdx + 1, 0],
    .load .w8 0,
    .pure (.const .w64 posOff) [],
    .pure (.bin .add .w64) [bufIdx + 4, 0],
    .load .w8 0,
    .pure (.zext .w8 .w32) [3],
    .pure (.zext .w8 .w32) [1],
    .pure (.bin .xor .w32) [0, 1],
    .pure (.const .w32 255#32) [],
    .pure (.bin .and .w32) [1, 0],
    .pure (.const .w32 0#32) [],
    .pure (.bin .or .w32) [1, 0],
    .pure (.trunc .w32 .w8) [0],
    .store .w8 9 0,
    .store .w8 12 8
  ]

@[expose] public def mkAllOps : Nat → Nat → List Op
  | 0, _ => []
  | n + 1, depth =>
    let i := 15 - n
    mkIterOps i depth ++ mkAllOps n (depth + 14)

@[expose] public def benchFnL1 : V4Fn where
  cc := 0
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops := mkAllOps 16 0
        term := .ret [] } ]

@[expose] public def benchFnL2 : V4Fn :=
  L2.raiseFn .erased benchFnL1 L2Hints.default

@[expose] public def sepBytes {Prop_ : Type} (L : IpmLogic Prop_) (base : BitVec 64)
    (off : Nat) : List (BitVec 8) → Prop_
  | [] => L.emp
  | [b] => L.ptsTo (base + BitVec.ofNat 64 off) .full [b]
  | b :: rest =>
      L.sepConj (L.ptsTo (base + BitVec.ofNat 64 off) .full [b]) (sepBytes L base (off + 1) rest)

/-- 256-op negative-offset V5 stack block with repeated `prog_enter` across two branches
    (verifying cold L2 reduction + `O(1)` cached 2nd `prog_enter` + symbolic-offset sibling
    atom in the LHS). -/
public theorem bench_256op_neg_offset_repeated_enter {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {post tailPost : List Val → Prop_}
    (flag : Bool) (bufPtr : BitVec 64) (symOff : Nat) (extraBs : List (BitVec 8))
    (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 k15 : BitVec 8)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : BitVec 8)
    (hPost : ∀ P, A.logic.Entails P (post [])) :
    A.logic.Entails
      (A.logic.sepConj
        (A.logic.ptsTo (ab 0 + BitVec.ofNat 64 (symOff + 16)) .full extraBs)
        (A.logic.sepConj
          (sepBytes A.logic (ab 0) 1808 [k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11,k12,k13,k14,k15])
          (sepBytes A.logic bufPtr 0 [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15])))
      (wpBlockTerm A .erased envCtx cfg benchFnL2 ab post tailPost onExit 0
        [.int .w64 (ab 0 + 1840#64), .int .w64 bufPtr]) := by
  dsimp only [sepBytes]
  simp only [Nat.reduceAdd]
  cases flag <;> (
    prog_enter
    prog_steps_block 280
    exact hPost _)

set_option maxRecDepth 65536 in
/-- Direct verification that the L2 no-op short-circuit lemmas fire cleanly on `benchFnL1`. -/
public theorem test_l2_noop_shortcircuits :
    runL2PassBlock .erased L2Hints.default .rodataConstFold (benchFnL1.blocks[0]!) = benchFnL1.blocks[0]! ∧
    runL2PassBlock .traced L2Hints.default .rodataConstFold (benchFnL1.blocks[0]!) = benchFnL1.blocks[0]! ∧
    runL2PassBlock .erased L2Hints.default .explodedFlagCmpFusion (benchFnL1.blocks[0]!) = benchFnL1.blocks[0]! := by
  refine ⟨?_, ?_, ?_⟩
  · exact runL2PassBlock_rodata_empty .erased L2Hints.default _ rfl
  · exact runL2PassBlock_rodata_traced L2Hints.default _
  · exact runL2PassBlock_explodedFlags_noop .erased L2Hints.default _ rfl

end ProofLib.Core.Testing.V5PeelL2Tests
