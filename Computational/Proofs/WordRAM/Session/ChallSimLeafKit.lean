/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.ChallSimDFLeafKit  -- proof-setup: allow-public-import LeafKit, opsAll, smLiftQFreeOp and LiftQFree appear in exported statements

/-!
# Concrete `LeafKit` for `smPureAuxBundle` (C7B, non-DF `challSim` / `privRedB`)

**Not trusted.** Non-DF mirror of C8B-QC's `ChallSimDFLeafKit`, at
`M := BundlesCompilers.smPureAuxBundle ℓ Pt C Dh encPt encT lam` (interface `fig8SmIface ℓ Pt`),
`toDen := toDenSM ℓ Pt`. Both bundles share `smOpMacro`, so the generic `LiftQFree` lemmas of
`ChallSimDFLeafKit` apply verbatim.

* `liftQFree_sm`: `LiftQFree` of every compiled `smPureAuxBundle` expression avoiding `eqCt`.
* `smLeafKit idOf OpOK hOp`: the `LeafKit`, with `AuxOK := (· = (idOf .A, idOf .B))` and `hOpE`
  from `BundlesCompilers.smOpMacro_eval`.
* `smLeafKit_auxOK`: the `AuxOK` witness holds at the challenger's aux `(idOf .A, idOf .B)`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey IdentityKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec)
open ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var atomicFig8Ops atomicSessionOps atomicSig
  fig8SmIface)

namespace Computational.Proofs.WordRAM.Session.ChallSimLeafKit

open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree)
open Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK (LeafKit)
open Computational.Proofs.WordRAM.Session.ChallSimDFLeafKit (opsAll smLiftQFreeOp
  smOpMacro_liftQFree liftQFree_compilePureAuxExpr_of)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxExpr)
open Computational.Proofs.ReductionDsl.MacroLift (toVal)
open Computational.Proofs.WordRAM.Compile.Interface (exprFitsW)
open Computational.Proofs.WordRAM.Session.Fig8Compile (withAtomicSmp)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (smPureAuxBundle smOpMacro
  smOpMacro_eval fig8SmOpsShallow)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortSM toDenSM)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.SM (SMOp)

section Sm

variable {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {ιW : Type} {W : OracleSpec ιW}

/-- `LiftQFree` of every compiled `smPureAuxBundle` expression avoiding `eqCt`. -/
theorem liftQFree_sm {Γ : List (Ty _)} {t : Ty _}
    (e : Expr (fig8SmOpsShallow ℓ Pt) Γ t) (he : opsAll smLiftQFreeOp e = true) :
    LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (smPureAuxBundle ℓ Pt C Dh encPt encT lam) e) :=
  liftQFree_compilePureAuxExpr_of _ smLiftQFreeOp (smOpMacro_liftQFree (W := W)) e he

variable (w) in
/-- The concrete `LeafKit` for `smPureAuxBundle` / `toDenSM`. -/
@[expose] def smLeafKit
    (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
    (idOf : Party → IdentityKey)
    (OpOK : IdentityKey × IdentityKey → (o : SMOp) →
      ((fig8SmOpsShallow ℓ Pt).dom o).denote → Prop)
    (hOp : ∀ aux o x, OpOK aux o x →
      exprFitsW w enc (smOpMacro ℓ Pt C Dh encPt encT lam o)
        (.cons (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((fig8SmOpsShallow ℓ Pt).dom o) x)
          (.cons aux .nil))) :
    LeafKit (I := withAtomicSmp (fig8SmIface ℓ Pt)) w enc
      (smPureAuxBundle ℓ Pt C Dh encPt encT lam) (toDenSM ℓ Pt) where
  AuxOK := (· = (idOf .A, idOf .B))
  OpOK := OpOK
  hOpE := by
    rintro _ rfl o x
    exact smOpMacro_eval (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) (idOf := idOf) o x
  hOp := hOp

end Sm

end Computational.Proofs.WordRAM.Session.ChallSimLeafKit
