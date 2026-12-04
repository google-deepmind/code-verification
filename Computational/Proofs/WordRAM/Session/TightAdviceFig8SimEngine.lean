/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperSim  -- proof-setup: allow-public-import challSimDF'PaperProg appears in exported theorem signatures
public import Computational.Proofs.ReductionDsl.SM.Theorem1  -- proof-setup: allow-public-import challSimProg and privRedBProg appear in exported theorem signatures
public import Computational.Proofs.WordRAM.Compile.CodeSize  -- proof-setup: allow-public-import compLitW appears in exported theorem signatures
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import compOpW appears in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceFig8Core  -- proof-setup: allow-public-import qfCompLen appears in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros  -- proof-setup: allow-public-import sm* weights appear in exported theorem signatures
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.WordRAM.Session.TightAdviceAstBridge

/-!
# Sharp Shallow Bounds for the 3 `XS` Challenge Simulators (`Session/TightAdviceFig8SimEngine`)

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Discharges `challSimProg_tight`, `privRedBProg_tight`, and `challSimDF'PaperProg_tight` directly
via `Auto.AstMetric` + `Auto.AstTactic.auto_ast` in O(|DAG|).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open ReductionDsl (bits)
open Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_succ_le)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (compOpW)
open Computational.Proofs.WordRAM.Session.TightAdviceAstBridge (compLitW_eq_ast compOpW_eq_ast
  qfCompLen_eq_ast)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8Core (qfCompLen)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros (smDFQueryL smMOpL smOpW smQOp
  smQueryL smSampL smTOpL)

namespace Computational.Proofs.WordRAM.Session.TightAdviceFig8SimEngine

private theorem smTOpL_le_smMOpL6 (o : CryptoGames.SM.SMOp) : smTOpL o ≤ smMOpL o + 6 := by
  cases o <;> dsimp only [smTOpL, smMOpL] <;> omega

section SmSimBounds

variable {Key St St₂ Msg Coins RCoins C : Type}
  {init : Party → Key → Option St} {send : St → Msg → Coins → Option (St × C)}
  {receive : St → C → RCoins → Option (St × ℕ × ℕ × Msg)}
  {eqMsg : Msg → Msg → Bool} {eqCt : C → C → Bool} {blank : Msg → Msg}
  {injOK : C → Bool} {stOK : Party → St → Bool} {φ : St → Option St₂}
  {stSort : CryptoGames.SM.SMSort}
  {sampKey : ProbComp (Option Key)} {sampCoins : ProbComp (Option Coins)}
  {sampRCoins : ProbComp (Option RCoins)}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem challSimProg_tight (q qep : ℕ) (hbq : bits q ≤ 200) (hbqep : bits qep ≤ 200) :
    let R := CryptoGames.SM.challSimProg (init := init) (send := send) (receive := receive)
      (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
      (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins) (sampRCoins := sampRCoins)
      q 3 qep
    qfCompLen smQOp smTOpL smMOpL smSampL smQueryL R.init +
      qfCompLen smQOp smTOpL smMOpL smSampL smQueryL R.handle +
      qfCompLen smQOp smTOpL smMOpL smSampL smQueryL R.finish ≤ 97000 ∧
    compOpW smOpW R.init + compOpW smOpW R.handle + compOpW smOpW R.finish ≤ 200000 ∧
    compLitW R.init + compLitW R.handle + compLitW R.finish ≤ 31000 := by
  intro R
  have _ : bits (q + 1) ≤ 201 := (bits_succ_le q).trans (by omega)
  have _ : bits (qep + 1) ≤ 201 := (bits_succ_le qep).trans (by omega)
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [R]; simp only [qfCompLen_eq_ast]; auto_ast [smTOpL_le_smMOpL6]
  · dsimp only [R]; simp only [compOpW_eq_ast]; auto_ast
  · dsimp only [R]; simp only [compLitW_eq_ast]; auto_ast

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem privRedBProg_tight (q qep i : ℕ) (hbq : bits q ≤ 200) (hbqep : bits qep ≤ 200)
    (hbi : bits i ≤ 200) :
    let R := CryptoGames.SM.privRedBProg (init := init) (send := send) (receive := receive)
      (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
      (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins) (sampRCoins := sampRCoins)
      q 3 qep i
    qfCompLen smQOp smTOpL smMOpL smSampL smQueryL R.init +
      qfCompLen smQOp smTOpL smMOpL smSampL smQueryL R.handle +
      qfCompLen smQOp smTOpL smMOpL smSampL smQueryL R.finish ≤ 97000 ∧
    compOpW smOpW R.init + compOpW smOpW R.handle + compOpW smOpW R.finish ≤ 200000 ∧
    compLitW R.init + compLitW R.handle + compLitW R.finish ≤ 31000 := by
  intro R
  have _ : bits (q + 1) ≤ 201 := (bits_succ_le q).trans (by omega)
  have _ : bits (qep + 1) ≤ 201 := (bits_succ_le qep).trans (by omega)
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [R]; simp only [qfCompLen_eq_ast]; auto_ast [smTOpL_le_smMOpL6]
  · dsimp only [R]; simp only [compOpW_eq_ast]; auto_ast
  · dsimp only [R]; simp only [compLitW_eq_ast]; auto_ast

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem challSimDF'PaperProg_tight (q qep : ℕ) (hbq : bits q ≤ 200) (hbqep : bits qep ≤ 200) :
    let R := CryptoGames.SM.challSimDF'PaperProg (init := init) (send := send) (receive := receive)
      (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
      (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins) (sampRCoins := sampRCoins)
      q 3 qep
    qfCompLen smQOp smTOpL smMOpL smSampL smDFQueryL R.init +
      qfCompLen smQOp smTOpL smMOpL smSampL smDFQueryL R.handle +
      qfCompLen smQOp smTOpL smMOpL smSampL smDFQueryL R.finish ≤ 97000 ∧
    compOpW smOpW R.init + compOpW smOpW R.handle + compOpW smOpW R.finish ≤ 200000 ∧
    compLitW R.init + compLitW R.handle + compLitW R.finish ≤ 36000 := by
  intro R
  have _ : bits (q + 1) ≤ 201 := (bits_succ_le q).trans (by omega)
  have _ : bits (qep + 1) ≤ 201 := (bits_succ_le qep).trans (by omega)
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [R]; simp only [qfCompLen_eq_ast]; auto_ast [smTOpL_le_smMOpL6]
  · dsimp only [R]; simp only [compOpW_eq_ast]; auto_ast
  · dsimp only [R]; simp only [compLitW_eq_ast]; auto_ast

end SmSimBounds

end Computational.Proofs.WordRAM.Session.TightAdviceFig8SimEngine
