/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs  -- proof-setup: allow-public-import redFSAuthMultiBucketProg appears in exported theorem signature
public import Computational.Proofs.WordRAM.Session.TightAdviceRouterMacros  -- proof-setup: allow-public-import MultiFsSrcBounds appears in exported theorem signature
import Computational.Proofs.WordRAM.Session.TightAdviceAstBridge

/-!
# Sharp `MultiFsSrcBounds` for Multi-Session `redFSAuthMultiBucketProg` (`Session/TightAdviceFig8MultiEngine`)

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Proves `redFSAuthMultiBucketProg_srcBounds` directly via `Auto.AstMetric` + `Auto.AstTactic.auto_ast`
in O(|DAG|) with zero manual per-helper AST lemmas.
-/

public section

set_option autoImplicit false

open OracleSpec OracleComp
open CryptoGames.CKA (CKAOp CKASamp DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoVerification.E2E (Bytes)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (tightLenSpec_compLe_macroLenSpec)
open Computational.Proofs.WordRAM.Session.TightAdviceAstBridge (ckaTOpL_le_ckaOpL6
  compLoopCtrlNodes_eq_ast compOpW_eq_ast compQWeight_eq_ast compSmallCtrlNodes_eq_ast
  compVarOpQ_eq_ast qfCompLen_eq_ast)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros (ckaOpL ckaOpW ckaQOp ckaTOpL
  ckaVarC)
open Computational.Proofs.WordRAM.Session.TightAdviceRouterMacros (MultiFsSrcBounds routerQLenCap
  routerQOpWCap)

namespace Computational.Proofs.WordRAM.Session.TightAdviceFig8MultiEngine

set_option maxHeartbeats 1600000 in
/-- Exported `MultiFsSrcBounds` for `redFSAuthMultiBucketProg` (`fig8.redFSAuth`, closing at `M1`). -/
theorem redFSAuthMultiBucketProg_srcBounds {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    (L B Δcka qep maxSkip B0 : ℕ) (gMain la : Bool) (tL : Option ℕ) (par : Bool) :
    let _ : Inhabited Pt := ⟨0⟩
    MultiFsSrcBounds (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) B0 450000 200000 927000 2820000 6050 460 1
      (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.redFSAuthMultiBucketProg
        L B Δcka qep maxSkip gMain la tL par) := by
  let _ : Inhabited Pt := ⟨0⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [qfCompLen_eq_ast]
    auto_ast [ckaTOpL_le_ckaOpL6]
  · simp only [compOpW_eq_ast]; auto_ast
  · simp only [compQWeight_eq_ast]; auto_ast
  · simp only [compQWeight_eq_ast]; auto_ast
  · simp only [compVarOpQ_eq_ast]; auto_ast
  · simp only [compSmallCtrlNodes_eq_ast]; auto_ast
  · simp only [compLoopCtrlNodes_eq_ast]; auto_ast

end Computational.Proofs.WordRAM.Session.TightAdviceFig8MultiEngine
