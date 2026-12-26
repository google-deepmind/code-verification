/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.V5

/-!
# ProofLib V5 Tier-1 `Mem2Reg` Performance & Scaling Regression Tests

Guards three 0-TCB Tier-1 `Mem2Reg` build-time optimizations under default `maxHeartbeats`
and default `maxRecDepth` on an 8-block, ~1,210-op (170–190 ops/block) function with 20
promoted scalar stack slots:
1. Structural `let`-shared `promoteBlock` proof (`resolveBlockAndPromotedProg`) replacing
   naive kernel `Eq.refl` reduction (`O(N)` proof term, hoisted per-slot `findPromotedField`,
   `absEnvGet_skip16/4/succ/zero` lookups).
2. WHNF-free MetaM `inferEntryAbs` resolution + dirty-worklist `inferEntryAbsLoop` + hoisted
   single-check `_hTier1EntryAbs` across multi-block `buf_steps`/`funcm_steps`.
3. `runFuncMEnter?` `decide +kernel` discharge of `checkMem2Reg` without manual `plan_ok` or
   `maxRecDepth` bumps on 20-slot plans.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Testing.V5.Tier1Mem2RegPerfTests

open AsmCore.Process (ProcessOutcome)
open AtomSep AtomSep.ABI.V2 AtomSep.IPM
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5

private def mkFields20 : List PromotedField :=
  (List.range 20).map fun i => { slot := 0, off := i * 8, w := .w64 }

/-- Realistic 190-op entry block: 20 alloca-address derivations, 20 stores, 20 loads,
    90 cascading 64-bit arithmetic ops (`add`/`mul`/`xor`), 20 stores, 20 loads. -/
private def mkHeavyOps : List Op :=
  let addrs : List Op :=
    (List.range 20).map fun i =>
      .pure (.allocaAddr 0 (Int.ofNat (i * 8))) []
  let stores1 : List Op :=
    (List.range 20).map fun i =>
      .store .w64 (19 - i) 21
  let loads1 : List Op :=
    (List.range 20).map fun _ =>
      .load .w64 19
  let arith : List Op :=
    (List.range 30).flatMap fun _ =>
      [ .pure (.bin .add .w64) [0, 1]
      , .pure (.bin .mul .w64) [0, 2]
      , .pure (.bin .xor .w64) [0, 3] ]
  let stores2 : List Op :=
    (List.range 20).map fun i =>
      .store .w64 (129 - i) 0
  let loads2 : List Op :=
    (List.range 20).map fun _ =>
      .load .w64 129
  addrs ++ stores1 ++ loads1 ++ arith ++ stores2 ++ loads2

/-- Realistic 170-op relay block deriving 20 slot addresses from block param `ptr0` via
    `const + add`, loading/computing/storing across all 20 slots, and forwarding `(acc, ptr0)`. -/
private def mkRelayHeavyOps : List Op :=
  let addrs : List Op :=
    (List.range 20).flatMap fun i =>
      [ .pure (.const .w64 (BitVec.ofNat 64 (i * 8))) []
      , .pure (.bin .add .w64) [2 * i + 1, 0] ]
  let loads1 : List Op :=
    (List.range 20).map fun i =>
      .load .w64 (38 - i)
  let arith : List Op :=
    (List.range 30).flatMap fun _ =>
      [ .pure (.bin .add .w64) [0, 1]
      , .pure (.bin .mul .w64) [0, 2]
      , .pure (.bin .add .w64) [0, 3] ]
  let stores1 : List Op :=
    (List.range 20).map fun i =>
      .store .w64 (148 - 2 * i) 0
  addrs ++ loads1 ++ arith ++ stores1

/-- 8-block function with 20 promoted stack slots and 170–190 ops per block (~1,210 ops total). -/
private def fnHeavy8 : V4Fn where
  cc := 0
  entry := 0
  allocas := [{ size := 160, align := 8 }]
  blocks := [
    { params := [.int .w64, .int .w64], ops := mkHeavyOps, term := .br 1 [0, 149] },
    { params := [.int .w64, .int .w64], ops := mkRelayHeavyOps, term := .br 2 [0, 150] },
    { params := [.int .w64, .int .w64], ops := mkRelayHeavyOps, term := .br 3 [0, 150] },
    { params := [.int .w64, .int .w64], ops := mkRelayHeavyOps, term := .br 4 [0, 150] },
    { params := [.int .w64, .int .w64], ops := mkRelayHeavyOps, term := .br 5 [0, 150] },
    { params := [.int .w64, .int .w64], ops := mkRelayHeavyOps, term := .br 6 [0, 150] },
    { params := [.int .w64, .int .w64], ops := mkRelayHeavyOps, term := .br 7 [0, 150] },
    { params := [.int .w64, .int .w64], ops := [.load .w64 0], term := .ret [0] }
  ]

private def fnL2TwoBlock : V4Fn where
  cc := 0
  entry := 0
  allocas := [{ size := 160, align := 8 }]
  blocks := [
    { params := [.int .w64, .int .w64], ops := mkHeavyOps, term := .br 1 [0, 149] },
    { params := [.int .w64, .int .w64], ops := [.load .w64 0], term := .ret [0] }
  ]

private def fnHeavyL2 : V4Fn := raiseFn .erased fnL2TwoBlock L2Hints.default

private def planExplicit : Mem2RegPlan where
  fields := mkFields20
  kept := []
  entryAbs := [
    [.unknown, .unknown],
    [.unknown, .alloca 0 0#64],
    [.unknown, .alloca 0 0#64],
    [.unknown, .alloca 0 0#64],
    [.unknown, .alloca 0 0#64],
    [.unknown, .alloca 0 0#64],
    [.unknown, .alloca 0 0#64],
    [.unknown, .alloca 0 0#64]
  ]
  retArities := []

private def planExplicitL2 : Mem2RegPlan where
  fields := mkFields20
  kept := []
  entryAbs := [
    [.unknown, .unknown],
    [.unknown, .alloca 0 0#64]
  ]
  retArities := []

private def planInfer : Mem2RegPlan where
  fields := mkFields20
  kept := []
  entryAbs := inferEntryAbs fnHeavy8 []
  retArities := []

private def planInferL2 : Mem2RegPlan where
  fields := mkFields20
  kept := []
  entryAbs := inferEntryAbs fnHeavyL2 []
  retArities := []

/-- Dirty-worklist `inferEntryAbs` produces the exact expected inter-block `AbsPtr` table. -/
private theorem test_inferEntryAbs_exact :
    inferEntryAbs fnHeavy8 [] = planExplicit.entryAbs :=
  eq_of_beqAbsPtrTable rfl

set_option maxHeartbeats 50000 in
/-- Tight-heartbeat regression guard (25% of default `maxHeartbeats`): a single 190-op
    promoted block with 20 slots enters and steps cleanly without kernel `promoteBlock` blowup. -/
private theorem test_single_190op_block_tight_heartbeats
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tp x y : BitVec 64)
    (hCont : ∀ v nrs, BufReaches (promoteFn fnHeavy8 planExplicit) symAddr ab tp
      (fun out m' => (∃ v' nrs', out = .ret [.int .w64 v'] nrs') ∧ m' = [])
      1 [.int .w64 v, .int .w64 (ab 0)] nrs []) :
    BufReaches (promoteFn fnHeavy8 planExplicit) symAddr ab tp
      (fun out m' => (∃ v' nrs', out = .ret [.int .w64 v'] nrs') ∧ m' = [])
      0 [.int .w64 x, .int .w64 y] (initRegs planExplicit) [] := by
  buf_enter
  buf_pure
  exact hCont _ _

/-- Hotspot 1: full 8-block `buf_steps` with explicit `entryAbs` and 20 promoted slots
    (~1,210 ops total). -/
private theorem test_buf_8blocks_explicit
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tp x y : BitVec 64) :
    BufReaches (promoteFn fnHeavy8 planExplicit) symAddr ab tp
      (fun out m' => (∃ v nrs, out = .ret [.int .w64 v] nrs) ∧ m' = [])
      0 [.int .w64 x, .int .w64 y] (initRegs planExplicit) [] := by
  buf_steps
  exact ⟨⟨_, _, rfl⟩, rfl⟩

/-- Hotspot 2: full 8-block `buf_steps` with `entryAbs := inferEntryAbs fnHeavy8 []`
    under default `maxHeartbeats` and `maxRecDepth` (hoisted single `inferEntryAbs` check). -/
private theorem test_buf_8blocks_infer
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tp x y : BitVec 64) :
    BufReaches (promoteFn fnHeavy8 planInfer) symAddr ab tp
      (fun out m' => (∃ v nrs, out = .ret [.int .w64 v] nrs) ∧ m' = [])
      0 [.int .w64 x, .int .w64 y] (initRegs planInfer) [] := by
  buf_steps
  exact ⟨⟨_, _, rfl⟩, rfl⟩

/-- Hotspot 2b: `L2.raiseFn` 190-op + exit block `buf_steps` with `entryAbs := inferEntryAbs fnHeavyL2 []`
    under default `maxHeartbeats` and `maxRecDepth`. -/
private theorem test_buf_infer_l2
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tp x y : BitVec 64) :
    BufReaches (promoteFn fnHeavyL2 planInferL2) symAddr ab tp
      (fun out m' => (∃ v nrs, out = .ret [.int .w64 v] nrs) ∧ m' = [])
      0 [.int .w64 x, .int .w64 y] (initRegs planInferL2) [] := by
  buf_steps
  exact ⟨⟨_, _, rfl⟩, rfl⟩

/-- Hotspot 3: `funcm_steps` across all 8 blocks WITHOUT manual `plan_ok` in context and
    WITHOUT `maxRecDepth` bump on a 20-slot `inferEntryAbs` plan. -/
private theorem test_funcm_8blocks_no_plan_ok
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx}
    {tp x y : BitVec 64} {ab : AllocaId → BitVec 64} :
    emp ⊢ arm64WpPromotedBlock envCtx { tlsBase := tp } ab onExit fnHeavy8 planInfer
      (fun _ => emp) (fun _ => emp)
      0 [.int .w64 x, .int .w64 y] (initRegs planInfer) := by
  dsimp only [arm64WpPromotedBlock]
  funcm_steps
  exact AtomSep.bupd_intro _

/-- Hotspot 3b: `funcm_steps` on `L2.raiseFn` WITHOUT manual `plan_ok` or `maxRecDepth` bump
    on a 20-slot plan. -/
private theorem test_funcm_enter_l2_no_plan_ok
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx}
    {tp x y : BitVec 64} {ab : AllocaId → BitVec 64} :
    emp ⊢ arm64WpPromotedBlock envCtx { tlsBase := tp } ab onExit fnHeavyL2 planExplicitL2
      (fun _ => emp) (fun _ => emp)
      0 [.int .w64 x, .int .w64 y] (initRegs planExplicitL2) := by
  dsimp only [arm64WpPromotedBlock]
  funcm_steps
  exact AtomSep.bupd_intro _

end ProofLib.Arm64.Testing.V5.Tier1Mem2RegPerfTests
