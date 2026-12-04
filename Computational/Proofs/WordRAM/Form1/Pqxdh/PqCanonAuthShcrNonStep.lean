/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrHoles  -- proof-setup: allow-public-import

/-!
# `RedNonStepHoles2NYB` assembly for the hoisted `Auth.shcr` arm (`PqCanonAuthShcrNonStep`)

Untrusted, proofs only. Assembles the shcr arm's `RedNonStepHoles2NYB 35` (the subset of
`RedHoles2NYB` consumed by `kernelSim2_withKindFuels2_holes`; no `pre`/`post` step fields) at
`rc := canonAuShcrNatRC2 S b hw n F`, closing the static fields (`extOK`, `gen`, `reqInit/CD/Res/Fin`)
from `PqCanonAuthShcrHoles`. Everything else is collected in `ShcrNonStepResid` with
`Inv1/Inv2/InvP`, `Reach1/Reach2/ReachP`, `Q_in`, `YOK` all **abstract**, so the native
heap-invariant choice (TCH's kind-weighted `NatInvAt`) and the concrete `Reach`
(`AuthBaseStInv ∧ RoBothAvlInv`) are plugged in downstream. `shcrYOKLen` / `shcrQLen` are the
length-guard instantiations of `YOK` / `Q_in` used by the phase-side consumer.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrNonStep

open _root_.MainSecurity (RAMMacros BitCodec RAMSnapshot Fits)
open _root_.ReductionDsl (Env PB)
open Computational.Proofs.WordRAM.Compile.CompCompile (compReq compLen CompXB)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (ReachOK2QY)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK compilePhase)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (pqAuthPrimWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim RedNonStepHoles2NYB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuShcrR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (AuthNatFuels authAnsCap
  canonAuShcrNatRC2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (authNIO)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrHoles (shcrWS)
open _root_.SignalPqxdh (QueryBudget Setup Bytes authSpec)
open _root_.SignalPqxdh.Costed (pqAuthPrimIface authCodec)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)

/-- `64 ≤ w → 0 < w` as a term (avoids postponed tactic blocks inside binders). -/
theorem shcr_hw0 {w : Nat} (hw : 64 ≤ w) : 0 < w := by omega

/-- **Residual (state-dependent) fields of the shcr `RedNonStepHoles2NYB 35`**, with the native
invariants `Inv1/Inv2/InvP`, reachability `Reach1/Reach2/ReachP`, and guards `Q_in`/`YOK` abstract
(one fuel `q` for both stages, as in `CompiledSim2Q`). -/
structure ShcrNonStepResid (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w) (n : Nat)
    (F : AuthNatFuels) (Q_in : (authSpec S).Domain → Prop) (YOK : Bytes × Bytes → Prop)
    (Inv1 Inv2 : Nat → RAMSnapshot numRegs → (canonAuShcrR2 S b w (shcr_hw0 hw)).σ.denote → Prop)
    (InvP : RAMSnapshot numRegs → (canonAuShcrR2 S b w (shcr_hw0 hw)).π.denote →
      (canonAuShcrR2 S b w (shcr_hw0 hw)).σ.denote → Prop)
    (Reach1 Reach2 : Nat → (canonAuShcrR2 S b w (shcr_hw0 hw)).σ.denote → Prop)
    (ReachP : (canonAuShcrR2 S b w (shcr_hw0 hw)).π.denote →
      (canonAuShcrR2 S b w (shcr_hw0 hw)).σ.denote → Prop)
    (q : Nat) (x : Bytes × Bytes) : Prop where
  xInit : ∃ X, CompXB (I := reSampI pqAuthPrimIface (pqBaseSampFn w (shcr_hw0 hw)))
      (pqAuthPrimAnsBridge.nativeAnsA authAnsCap) (pqAuthEMF w)
      (pqECNatAuthPrim w (shcr_hw0 hw) authAnsCap) (canonAuShcrR2 S b w (shcr_hw0 hw)).init X ∧
    X (.cons x .nil : Env [.prod (PB 1568) (PB 3168)]) ≤ (canonAuShcrNatRC2 S b hw n F).init.xMax
  xCD : ∃ X, CompXB (I := reSampI pqAuthPrimIface (pqBaseSampFn w (shcr_hw0 hw)))
      (pqAuthPrimAnsBridge.nativeAnsA authAnsCap) (pqAuthEMF w)
      (pqECNatAuthPrim w (shcr_hw0 hw) authAnsCap) (canonAuShcrR2 S b w (shcr_hw0 hw)).chDone X ∧
    ∀ k snap s (bb : Bool), k ≤ q → Inv1 k snap s → Reach1 k s →
      X (.cons s (.cons bb .nil)) ≤ (canonAuShcrNatRC2 S b hw n F).cd.xMax
  xRes : ∃ X, CompXB (I := reSampI pqAuthPrimIface (pqBaseSampFn w (shcr_hw0 hw)))
      (pqAuthPrimAnsBridge.nativeAnsA authAnsCap) (pqAuthEMF w)
      (pqECNatAuthPrim w (shcr_hw0 hw) authAnsCap) (canonAuShcrR2 S b w (shcr_hw0 hw)).resume X ∧
    ∀ snap pv s (y : Bytes × Bytes), YOK y → InvP snap pv s → ReachP pv s →
      X (.cons s (.cons pv (.cons y .nil))) ≤ (canonAuShcrNatRC2 S b hw n F).res.xMax
  xFin : ∃ X, CompXB (I := reSampI pqAuthPrimIface (pqBaseSampFn w (shcr_hw0 hw)))
      (pqAuthPrimAnsBridge.nativeAnsA authAnsCap) (pqAuthEMF w)
      (pqECNatAuthPrim w (shcr_hw0 hw) authAnsCap) (canonAuShcrR2 S b w (shcr_hw0 hw)).finish X ∧
    ∀ k snap s (bb : Bool) (y : Bytes × Bytes), YOK y → k ≤ q → Inv2 k snap s → Reach2 k s →
      X (.cons s (.cons bb (.cons y .nil))) ≤ (canonAuShcrNatRC2 S b hw n F).fin.xMax
  dsInit :
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (shcr_hw0 hw))).domCodec
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (shcr_hw0 hw))).pairCodec
    DesSerOK (reSampI pqAuthPrimIface (pqBaseSampFn w (shcr_hw0 hw))) w RAMMacros.none sEnc
      (canonAuShcrNatRC2 S b hw n F).init
      (compilePhase w (pqAuthEMF w) (pqECNatAuthPrim w (shcr_hw0 hw) authAnsCap)
        (canonAuShcrNatRC2 S b hw n F).init (canonAuShcrR2 S b w (shcr_hw0 hw)).init)
      (compLen (pqAuthEMF w) (pqECNatAuthPrim w (shcr_hw0 hw) authAnsCap)
        (canonAuShcrR2 S b w (shcr_hw0 hw)).init)
      (35 * (canonAuShcrR2 S b w (shcr_hw0 hw)).init.cost + (canonAuShcrNatRC2 S b hw n F).init.xMax)
      (RAMSnapshot.empty numRegs) ((shcrWS S w (shcr_hw0 hw)).cIn₁.encode x)
      (.prod .unit (canonAuShcrR2 S b w (shcr_hw0 hw)).σ)
      (.cons x .nil : Env [.prod (PB 1568) (PB 3168)]) id
      (fun (p : List Bool × RAMSnapshot numRegs)
          (r : Unit × (canonAuShcrR2 S b w (shcr_hw0 hw)).σ.denote) =>
        (shcrWS S w (shcr_hw0 hw)).cAIn.decodeOut p.1 = r.1 ∧ Inv1 q p.2 r.2)
  dsCD : ∀ k snap s (bb : Bool), k ≤ q → Inv1 k snap s → Reach1 k s →
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (shcr_hw0 hw))).domCodec
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (shcr_hw0 hw))).pairCodec
    DesSerOKG (reSampI pqAuthPrimIface (pqBaseSampFn w (shcr_hw0 hw))) w RAMMacros.none sEnc
      (pqAuthPrimAnsBridge.nativeAnsA authAnsCap) (canonAuShcrNatRC2 S b hw n F).cd
      (compilePhase w (pqAuthEMF w) (pqECNatAuthPrim w (shcr_hw0 hw) authAnsCap)
        (canonAuShcrNatRC2 S b hw n F).cd (canonAuShcrR2 S b w (shcr_hw0 hw)).chDone)
      (compLen (pqAuthEMF w) (pqECNatAuthPrim w (shcr_hw0 hw) authAnsCap)
        (canonAuShcrR2 S b w (shcr_hw0 hw)).chDone)
      (35 * (canonAuShcrR2 S b w (shcr_hw0 hw)).chDone.cost + (canonAuShcrNatRC2 S b hw n F).cd.xMax)
      snap ((shcrWS S w (shcr_hw0 hw)).cAOut.encode bb) (canonAuShcrR2 S b w (shcr_hw0 hw)).chDone
      (.cons s (.cons bb .nil) : Env [(canonAuShcrR2 S b w (shcr_hw0 hw)).σ, .bool]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (c : Bytes) =>
        (shcrWS S w (shcr_hw0 hw)).cCh.decodeOut p.1 = c ∧ Inv2 q p.2 s)
  dsRes : ∀ snap pv s (t : (authSpec S).Domain) (y : Bytes × Bytes), Q_in t → YOK y →
    InvP snap pv s → ReachP pv s →
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (shcr_hw0 hw))).domCodec
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (shcr_hw0 hw))).pairCodec
    DesSerOKG (reSampI pqAuthPrimIface (pqBaseSampFn w (shcr_hw0 hw))) w RAMMacros.none sEnc
      (pqAuthPrimAnsBridge.nativeAnsA authAnsCap) (canonAuShcrNatRC2 S b hw n F).res
      (compilePhase w (pqAuthEMF w) (pqECNatAuthPrim w (shcr_hw0 hw) authAnsCap)
        (canonAuShcrNatRC2 S b hw n F).res (canonAuShcrR2 S b w (shcr_hw0 hw)).resume)
      (compLen (pqAuthEMF w) (pqECNatAuthPrim w (shcr_hw0 hw) authAnsCap)
        (canonAuShcrR2 S b w (shcr_hw0 hw)).resume)
      (35 * (canonAuShcrR2 S b w (shcr_hw0 hw)).resume.cost + (canonAuShcrNatRC2 S b hw n F).res.xMax)
      snap ((shcrWS S w (shcr_hw0 hw)).cIn₂.encode y) (canonAuShcrR2 S b w (shcr_hw0 hw)).resume
      (.cons s (.cons pv (.cons y .nil)) : Env [(canonAuShcrR2 S b w (shcr_hw0 hw)).σ,
        (canonAuShcrR2 S b w (shcr_hw0 hw)).π, .prod (PB 32) (PB 1568)])
      (fun p => ((authCodec S).rdec t p.1, p.2))
      (fun (p : List Bool × RAMSnapshot numRegs)
          (r : (authSpec S).Range t × (canonAuShcrR2 S b w (shcr_hw0 hw)).σ.denote) =>
        (shcrWS S w (shcr_hw0 hw)).game.decR t p.1 = r.1 ∧ Inv2 q p.2 r.2)
  dsFin : ∀ k snap s (bb : Bool) (y : Bytes × Bytes), YOK y → k ≤ q → Inv2 k snap s → Reach2 k s →
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (shcr_hw0 hw))).domCodec
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (shcr_hw0 hw))).pairCodec
    DesSerOKG (reSampI pqAuthPrimIface (pqBaseSampFn w (shcr_hw0 hw))) w RAMMacros.none sEnc
      (pqAuthPrimAnsBridge.nativeAnsA authAnsCap) (canonAuShcrNatRC2 S b hw n F).fin
      (compilePhase w (pqAuthEMF w) (pqECNatAuthPrim w (shcr_hw0 hw) authAnsCap)
        (canonAuShcrNatRC2 S b hw n F).fin (canonAuShcrR2 S b w (shcr_hw0 hw)).finish)
      (compLen (pqAuthEMF w) (pqECNatAuthPrim w (shcr_hw0 hw) authAnsCap)
        (canonAuShcrR2 S b w (shcr_hw0 hw)).finish)
      (35 * (canonAuShcrR2 S b w (shcr_hw0 hw)).finish.cost + (canonAuShcrNatRC2 S b hw n F).fin.xMax)
      snap ((shcrWS S w (shcr_hw0 hw)).cAOut.encode bb ++ (shcrWS S w (shcr_hw0 hw)).cIn₂.encode y)
      (canonAuShcrR2 S b w (shcr_hw0 hw)).finish
      (.cons s (.cons bb (.cons y .nil)) :
        Env [(canonAuShcrR2 S b w (shcr_hw0 hw)).σ, .bool, .prod (PB 32) (PB 1568)]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Bytes) =>
        (shcrWS S w (shcr_hw0 hw)).cOut.decodeOut p.1 = o)
  fitsInit : compFitsW (I := reSampI pqAuthPrimIface (pqBaseSampFn w (shcr_hw0 hw))) w sEnc
    (pqAuthPrimAnsBridge.nativeAnsA authAnsCap) (canonAuShcrR2 S b w (shcr_hw0 hw)).init
    (.cons x .nil : Env [.prod (PB 1568) (PB 3168)])
  fitsCD : ∀ k snap s (bb : Bool), k ≤ q → Inv1 k snap s → Reach1 k s →
    compFitsW (I := reSampI pqAuthPrimIface (pqBaseSampFn w (shcr_hw0 hw))) w sEnc
      (pqAuthPrimAnsBridge.nativeAnsA authAnsCap) (canonAuShcrR2 S b w (shcr_hw0 hw)).chDone
      (.cons s (.cons bb .nil))
  fitsRes : ∀ snap pv s (y : Bytes × Bytes), YOK y → InvP snap pv s → ReachP pv s →
    compFitsW (I := reSampI pqAuthPrimIface (pqBaseSampFn w (shcr_hw0 hw))) w sEnc
      (pqAuthPrimAnsBridge.nativeAnsA authAnsCap) (canonAuShcrR2 S b w (shcr_hw0 hw)).resume
      (.cons s (.cons pv (.cons y .nil)))
  fitsFin : ∀ k snap s (bb : Bool) (y : Bytes × Bytes), YOK y → k ≤ q → Inv2 k snap s →
    Reach2 k s →
    compFitsW (I := reSampI pqAuthPrimIface (pqBaseSampFn w (shcr_hw0 hw))) w sEnc
      (pqAuthPrimAnsBridge.nativeAnsA authAnsCap) (canonAuShcrR2 S b w (shcr_hw0 hw)).finish
      (.cons s (.cons bb (.cons y .nil)))
  reach :
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (shcr_hw0 hw))).domCodec
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (shcr_hw0 hw))).pairCodec
    ReachOK2QY (canonAuShcrR2 S b w (shcr_hw0 hw)) (pqAuthPrimAnsBridge.nativeAnsA authAnsCap)
    Q_in YOK Reach1 Reach2 ReachP q q x

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrNonStep
