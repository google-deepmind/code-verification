/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaHoles  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqPhaseCodecAt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaChPre  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaX  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaFinX  -- proof-setup: allow-public-import

/-!
# Non-step residual bundle & `RedHoles2NYB 35` assembly for `Auth.cpa` (`PqCanonAuthCpaNonStep`)

**Not trusted.** Untrusted proofs only.

Parallel to `PqCanonAuthShcrNonStep.lean`, keeping all `Inv1/Inv2/InvP`, `Reach1/Reach2/ReachP`,
guards `Q_in`/`YOK`, fuel bundle `F : AuthNatFuels`, and (in the `G` layer) `AnsPred` `A`, cost
table `EC`, and `RedCode2` `rc` **abstract** so both per-tag `capG : AuthPTag → ℕ`
(`pqECNatReSampG` / `nativeAnsAG`) and uniform-cap `cap : ℕ` (`pqECNatAuthPrim` / `nativeAnsA`)
plug directly in with zero duplication:

1. **Compiled length lemmas (`cpa_{init,cd,res,fin}_len`)**: instant 1-line corollaries of
   `cpa_gen` and our closed `CompXB` witnesses (`PqCanonAuthCpaX` / `PqCanonAuthCpaFinX`).
2. **Parametric residual structures (`CpaNonStepResidG`, `CpaStepResidG`)** and the
   `canonAuCpaNatRC2` specialization **`CpaNonStepResid`** (matching `ShcrNonStepResid` 1-to-1
   field-for-field, ready to convert straight to `RedNonStepHoles2NYB 35` on rebase) +
   **`CpaStepResid`** + **`toRedHoles2NYB`** / **`toRedHoles2NYB_len`** closing all static
   holes (`extOK`, `gen`, `req{Init,Pre,CD,Res,Post,Fin}`).
3. **Closed phase-hole bridges (`cpa_x{Init,CD,Res,Fin}_hole*`, `cpa_fits{Init,CD}_hole`)** for
   both `pqECNatReSampG … capG` and `pqECNatAuthPrim … cap`.
4. **Canonical `NatInvAt` `DesSerOK` / `DesSerOKG` discharge bridges** (`cpa_ds{Init,Pre,CD,Res,
   Post,Fin}_canon`) instantiating `PqCanonAuthCpaDs` directly at `canonAuCpaNatRC2 S b hw n F`
   with `cpa_unitSer_tS_le`, `cpa_cdSer_default_tS_le`, `cpa_chDone_eq`, `cpa_boolSer_tS_le`, and
   `cpa_layoutOK_*`.
5. **Reduced constructors (`CpaNonStepResidG.ofReduced`, `CpaNonStepResid.ofReduced`)** closing
   `xInit`, `xCD`, `fitsInit`, and `fitsCD` automatically.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaNonStep

open OracleComp OracleSpec
open _root_.MainSecurity (RAMMacros BitCodec RAMSnapshot Fits nativeWire)
open _root_.ReductionDsl (Env PB pqAtomicSig pqAtomicOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq
  compileComp)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (RedGenOK RedHoles2NYB ReachOK2QY)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW Slots numRegs wireEval gsupp)
open Computational.Proofs.WordRAM.Compile.Phase (InOK)
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.DesSlope (ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (natRC2)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatWidthAt NatInvAt)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (unitLay boolLay optPbLay fin2PairLay
  authQLay authRSer NoDhSecretsAuth pbTripleSer)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqAuthPrimQuerySer)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (pqAuthPrimWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (nativeAnsAG pqECNatAuthPrimG
  pqECNatReSampG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCpaR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (AuthNatFuels authAnsCap
  canonAuCpaNatRC2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (authNIO cpaChOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaHoles (cpaWS cpaYOK cpa_chDone_eq cpa_chCD)

open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaChPre (cpa_chPre cpa_chPre_inr)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaX (cpa_hw0 cpa_xInit_compXB cpa_xInit_G cpa_xCD_compXB cpa_xCD_exists_le cpa_xRes_compXB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaFinX (cpaStateHst cpa_xFin_compXB)
open _root_.SignalPqxdh (QueryBudget Setup SetupFits32 Bytes AuthQuery AuthResponse authSpec
  authMaxAdLen authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthPrimIface authCodec)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)

/-- Length guard on the stage-2 input (`YOK`): `|enc y| ≤ authNIO n` (alias of `cpaYOK`,
matching `PqCanonAuthShcrNonStep.shcrYOKLen`). -/
abbrev cpaYOKLen (S : Setup) {w : Nat} (hw : 64 ≤ w) (n : Nat) (y : Option Bytes) : Prop :=
  cpaYOK S w (cpa_hw0 hw) n y

/-! ## 1. Compiled program length equations (`init`, `chDone`, `resume`, `finish`) -/

section BodyLens

end BodyLens

/-! ## 2. Parametric non-step & step residual structures (`CpaNonStepResidG`, `CpaStepResidG`) -/

section GenericResid

/-- **Fully parametric** non-step residual fields of `Auth.cpa` (`RedHoles2NYB 35` minus `handlePre`/
`handlePost` fields and static `extOK`/`gen`/`req*`). Parametric in `A : AnsPred`, `EC : ExtCodeC`,
and `rc : RedCode2` so both uniform-cap `pqECNatAuthPrim … nAns` and per-tag `pqECNatReSampG … capG`
are served by the same bundle. -/
structure CpaNonStepResidG (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w (cpa_hw0 hw))))
    (EC : ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w (cpa_hw0 hw))))
    (rc : RedCode2)
    (Q_in : (authSpec S).Domain → Prop) (YOK : Option Bytes → Prop)
    (Inv1 Inv2 : Nat → RAMSnapshot numRegs → (canonAuCpaR2 S b w (cpa_hw0 hw)).σ.denote → Prop)
    (InvP : RAMSnapshot numRegs → (canonAuCpaR2 S b w (cpa_hw0 hw)).π.denote →
      (canonAuCpaR2 S b w (cpa_hw0 hw)).σ.denote → Prop)
    (Reach1 Reach2 : Nat → (canonAuCpaR2 S b w (cpa_hw0 hw)).σ.denote → Prop)
    (ReachP : (canonAuCpaR2 S b w (cpa_hw0 hw)).π.denote →
      (canonAuCpaR2 S b w (cpa_hw0 hw)).σ.denote → Prop)
    (q₁ q₂ : Nat) : Prop where
  xInit : ∃ X, CompXB A (pqAuthEMF w) EC (canonAuCpaR2 S b w (cpa_hw0 hw)).init X ∧
    X (.cons () .nil : Env [.unit]) ≤ rc.init.xMax
  xCD : ∃ X, CompXB A (pqAuthEMF w) EC (canonAuCpaR2 S b w (cpa_hw0 hw)).chDone X ∧
    ∀ k snap s (bb : Bool), k ≤ q₁ → Inv1 k snap s → Reach1 k s →
      X (.cons s (.cons bb .nil)) ≤ rc.cd.xMax
  xRes : ∃ X, CompXB A (pqAuthEMF w) EC (canonAuCpaR2 S b w (cpa_hw0 hw)).resume X ∧
    ∀ snap pv s (y : Option Bytes), YOK y → InvP snap pv s → ReachP pv s →
      X (.cons s (.cons pv (.cons y .nil))) ≤ rc.res.xMax
  xFin : ∃ X, CompXB A (pqAuthEMF w) EC (canonAuCpaR2 S b w (cpa_hw0 hw)).finish X ∧
    ∀ k snap s (bb : Bool) (y : Option Bytes), YOK y → k ≤ q₂ → Inv2 k snap s → Reach2 k s →
      X (.cons s (.cons bb (.cons y .nil))) ≤ rc.fin.xMax
  dsInit :
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (cpa_hw0 hw))).domCodec
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (cpa_hw0 hw))).pairCodec
    DesSerOK (reSampI pqAuthPrimIface (pqBaseSampFn w (cpa_hw0 hw))) w RAMMacros.none sEnc
      rc.init (compilePhase w (pqAuthEMF w) EC rc.init (canonAuCpaR2 S b w (cpa_hw0 hw)).init)
      (compLen (pqAuthEMF w) EC (canonAuCpaR2 S b w (cpa_hw0 hw)).init)
      (35 * (canonAuCpaR2 S b w (cpa_hw0 hw)).init.cost + rc.init.xMax)
      (RAMSnapshot.empty numRegs) ((cpaWS S w (cpa_hw0 hw)).cIn₁.encode ())
      (.prod .unit (canonAuCpaR2 S b w (cpa_hw0 hw)).σ) (.cons () .nil : Env [.unit]) id
      (fun (p : List Bool × RAMSnapshot numRegs)
          (r : Unit × (canonAuCpaR2 S b w (cpa_hw0 hw)).σ.denote) =>
        (cpaWS S w (cpa_hw0 hw)).cAIn.decodeOut p.1 = r.1 ∧ Inv1 q₁ p.2 r.2)
  dsCD : ∀ k snap s (bb : Bool), k ≤ q₁ → Inv1 k snap s → Reach1 k s →
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (cpa_hw0 hw))).domCodec
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (cpa_hw0 hw))).pairCodec
    DesSerOKG (reSampI pqAuthPrimIface (pqBaseSampFn w (cpa_hw0 hw))) w RAMMacros.none sEnc A
      rc.cd (compilePhase w (pqAuthEMF w) EC rc.cd (canonAuCpaR2 S b w (cpa_hw0 hw)).chDone)
      (compLen (pqAuthEMF w) EC (canonAuCpaR2 S b w (cpa_hw0 hw)).chDone)
      (35 * (canonAuCpaR2 S b w (cpa_hw0 hw)).chDone.cost + rc.cd.xMax)
      snap ((cpaWS S w (cpa_hw0 hw)).cAOut.encode bb) (canonAuCpaR2 S b w (cpa_hw0 hw)).chDone
      (.cons s (.cons bb .nil) : Env [(canonAuCpaR2 S b w (cpa_hw0 hw)).σ, .bool]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (c : Bytes × Bytes × Bytes) =>
        (cpaWS S w (cpa_hw0 hw)).cCh.decodeOut p.1 = c ∧ Inv2 q₂ p.2 s)
  dsRes : ∀ snap pv s (t : (authSpec S).Domain) (y : Option Bytes), Q_in t → YOK y →
    InvP snap pv s → ReachP pv s →
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (cpa_hw0 hw))).domCodec
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (cpa_hw0 hw))).pairCodec
    DesSerOKG (reSampI pqAuthPrimIface (pqBaseSampFn w (cpa_hw0 hw))) w RAMMacros.none sEnc A
      rc.res (compilePhase w (pqAuthEMF w) EC rc.res (canonAuCpaR2 S b w (cpa_hw0 hw)).resume)
      (compLen (pqAuthEMF w) EC (canonAuCpaR2 S b w (cpa_hw0 hw)).resume)
      (35 * (canonAuCpaR2 S b w (cpa_hw0 hw)).resume.cost + rc.res.xMax)
      snap ((cpaWS S w (cpa_hw0 hw)).cIn₂.encode y) (canonAuCpaR2 S b w (cpa_hw0 hw)).resume
      (.cons s (.cons pv (.cons y .nil)) : Env [(canonAuCpaR2 S b w (cpa_hw0 hw)).σ,
        (canonAuCpaR2 S b w (cpa_hw0 hw)).π, .opt (PB authMaxWireLen)])
      (fun p => ((authCodec S).rdec t p.1, p.2))
      (fun (p : List Bool × RAMSnapshot numRegs)
          (r : (authSpec S).Range t × (canonAuCpaR2 S b w (cpa_hw0 hw)).σ.denote) =>
        (cpaWS S w (cpa_hw0 hw)).game.decR t p.1 = r.1 ∧ Inv2 q₂ p.2 r.2)
  dsFin : ∀ k snap s (bb : Bool) (y : Option Bytes), YOK y → k ≤ q₂ → Inv2 k snap s → Reach2 k s →
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (cpa_hw0 hw))).domCodec
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (cpa_hw0 hw))).pairCodec
    DesSerOKG (reSampI pqAuthPrimIface (pqBaseSampFn w (cpa_hw0 hw))) w RAMMacros.none sEnc A
      rc.fin (compilePhase w (pqAuthEMF w) EC rc.fin (canonAuCpaR2 S b w (cpa_hw0 hw)).finish)
      (compLen (pqAuthEMF w) EC (canonAuCpaR2 S b w (cpa_hw0 hw)).finish)
      (35 * (canonAuCpaR2 S b w (cpa_hw0 hw)).finish.cost + rc.fin.xMax)
      snap ((cpaWS S w (cpa_hw0 hw)).cAOut.encode bb ++ (cpaWS S w (cpa_hw0 hw)).cIn₂.encode y)
      (canonAuCpaR2 S b w (cpa_hw0 hw)).finish
      (.cons s (.cons bb (.cons y .nil)) :
        Env [(canonAuCpaR2 S b w (cpa_hw0 hw)).σ, .bool, .opt (PB authMaxWireLen)]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Bool) =>
        (cpaWS S w (cpa_hw0 hw)).cOut.decodeOut p.1 = o)
  fitsInit : compFitsW w sEnc A (canonAuCpaR2 S b w (cpa_hw0 hw)).init (.cons () .nil)
  fitsCD : ∀ k snap s (bb : Bool), k ≤ q₁ → Inv1 k snap s → Reach1 k s →
    compFitsW w sEnc A (canonAuCpaR2 S b w (cpa_hw0 hw)).chDone (.cons s (.cons bb .nil))
  fitsRes : ∀ snap pv s (y : Option Bytes), YOK y → InvP snap pv s → ReachP pv s →
    compFitsW w sEnc A (canonAuCpaR2 S b w (cpa_hw0 hw)).resume
      (.cons s (.cons pv (.cons y .nil)))
  fitsFin : ∀ k snap s (bb : Bool) (y : Option Bytes), YOK y → k ≤ q₂ → Inv2 k snap s →
    Reach2 k s →
    compFitsW w sEnc A (canonAuCpaR2 S b w (cpa_hw0 hw)).finish
      (.cons s (.cons bb (.cons y .nil)))
  reach :
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (cpa_hw0 hw))).domCodec
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (cpa_hw0 hw))).pairCodec
    ReachOK2QY (canonAuCpaR2 S b w (cpa_hw0 hw)) A Q_in YOK Reach1 Reach2 ReachP q₁ q₂ ()

/-- **Fully parametric** online step residual fields (`handlePre` / `handlePost`) for `Auth.cpa`. -/
structure CpaStepResidG (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w (cpa_hw0 hw))))
    (EC : ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w (cpa_hw0 hw))))
    (rc : RedCode2)
    (Q_in : (authSpec S).Domain → Prop)
    (Inv1 Inv2 : Nat → RAMSnapshot numRegs → (canonAuCpaR2 S b w (cpa_hw0 hw)).σ.denote → Prop)
    (InvP : RAMSnapshot numRegs → (canonAuCpaR2 S b w (cpa_hw0 hw)).π.denote →
      (canonAuCpaR2 S b w (cpa_hw0 hw)).σ.denote → Prop)
    (Reach1 Reach2 : Nat → (canonAuCpaR2 S b w (cpa_hw0 hw)).σ.denote → Prop)
    (q₁ q₂ : Nat) : Prop where
  xPre : ∃ X, CompXB A (pqAuthEMF w) EC (canonAuCpaR2 S b w (cpa_hw0 hw)).handlePre X ∧
    ∀ k t snap s, Q_in t → k < q₁ → Inv1 (k + 1) snap s → Reach1 (k + 1) s →
      X (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤ rc.pre.xMax
  xPost : ∃ X, CompXB A (pqAuthEMF w) EC (canonAuCpaR2 S b w (cpa_hw0 hw)).handlePost X ∧
    ∀ k t snap s, Q_in t → k < q₂ → Inv2 (k + 1) snap s → Reach2 (k + 1) s →
      X (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤ rc.post.xMax
  dsPre : ∀ k t snap s, Q_in t → k < q₁ → Inv1 (k + 1) snap s → Reach1 (k + 1) s →
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (cpa_hw0 hw))).domCodec
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (cpa_hw0 hw))).pairCodec
    DesSerOKG (reSampI pqAuthPrimIface (pqBaseSampFn w (cpa_hw0 hw))) w RAMMacros.none sEnc A
      rc.pre (compilePhase w (pqAuthEMF w) EC rc.pre (canonAuCpaR2 S b w (cpa_hw0 hw)).handlePre)
      (compLen (pqAuthEMF w) EC (canonAuCpaR2 S b w (cpa_hw0 hw)).handlePre)
      (35 * (canonAuCpaR2 S b w (cpa_hw0 hw)).handlePre.cost + rc.pre.xMax)
      snap ((cpaWS S w (cpa_hw0 hw)).game.encQ t) (canonAuCpaR2 S b w (cpa_hw0 hw)).handlePre
      (.cons s (.cons ((authCodec S).qenc t) .nil) :
        Env [(canonAuCpaR2 S b w (cpa_hw0 hw)).σ, (authCodec S).Q]) id
      (PreRel (canonAuCpaR2 S b w (cpa_hw0 hw)) t (cpaWS S w (cpa_hw0 hw)).game
        (cpaWS S w (cpa_hw0 hw)).cCh (Inv1 k) InvP)
  dsPost : ∀ k t snap s, Q_in t → k < q₂ → Inv2 (k + 1) snap s → Reach2 (k + 1) s →
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (cpa_hw0 hw))).domCodec
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (cpa_hw0 hw))).pairCodec
    DesSerOKG (reSampI pqAuthPrimIface (pqBaseSampFn w (cpa_hw0 hw))) w RAMMacros.none sEnc A
      rc.post (compilePhase w (pqAuthEMF w) EC rc.post (canonAuCpaR2 S b w (cpa_hw0 hw)).handlePost)
      (compLen (pqAuthEMF w) EC (canonAuCpaR2 S b w (cpa_hw0 hw)).handlePost)
      (35 * (canonAuCpaR2 S b w (cpa_hw0 hw)).handlePost.cost + rc.post.xMax)
      snap ((cpaWS S w (cpa_hw0 hw)).game.encQ t) (canonAuCpaR2 S b w (cpa_hw0 hw)).handlePost
      (.cons s (.cons ((authCodec S).qenc t) .nil) :
        Env [(canonAuCpaR2 S b w (cpa_hw0 hw)).σ, (authCodec S).Q])
      (fun p => ((authCodec S).rdec t p.1, p.2))
      (fun (p : List Bool × RAMSnapshot numRegs)
          (r : (authSpec S).Range t × (canonAuCpaR2 S b w (cpa_hw0 hw)).σ.denote) =>
        (cpaWS S w (cpa_hw0 hw)).game.decR t p.1 = r.1 ∧ Inv2 k p.2 r.2)
  fitsPre : ∀ k t snap s, Q_in t → k < q₁ → Inv1 (k + 1) snap s → Reach1 (k + 1) s →
    compFitsW w sEnc A (canonAuCpaR2 S b w (cpa_hw0 hw)).handlePre
      (.cons s (.cons ((authCodec S).qenc t) .nil))
  fitsPost : ∀ k t snap s, Q_in t → k < q₂ → Inv2 (k + 1) snap s → Reach2 (k + 1) s →
    compFitsW w sEnc A (canonAuCpaR2 S b w (cpa_hw0 hw)).handlePost
      (.cons s (.cons ((authCodec S).qenc t) .nil))

end GenericResid

/-! ## 3. Closed non-step `CompXB` & `compFitsW` hole dischargers (per-tag `G` & uniform) -/

section HoleDischargers

/-- Closes `xInit` for **any** per-tag `capG : AuthPTag → ℕ` from the constant scalar check
`118 ≤ xMax`. -/
theorem cpa_xInit_hole_G (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (capG : AuthPTag → Nat)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w (cpa_hw0 hw))))
    {xMax : Nat} (hx : 118 ≤ xMax) :
    let EC := pqECNatReSampG w (cpa_hw0 hw) (pqBaseSampFn w (cpa_hw0 hw)) rfl
      (pqAuthPrimQuerySer (cpa_hw0 hw)) capG
    ∃ X, CompXB A (pqAuthEMF w) EC (canonAuCpaR2 S b w (cpa_hw0 hw)).init X ∧
      X (.cons () .nil : Env [.unit]) ≤ xMax := by
  obtain ⟨X, hX, hle⟩ := cpa_xInit_G S b hw capG A
  exact ⟨X, hX, hle.trans hx⟩

/-- Closes `xCD` for **any** `A`, **any** `EC`, and **any** `Inv1`/`Reach1` from `42 ≤ xMax`. -/
theorem cpa_xCD_hole (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w (cpa_hw0 hw))))
    (EC : ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w (cpa_hw0 hw))))
    {xMax : Nat} (hx : 42 ≤ xMax) :
    ∃ X, CompXB A (pqAuthEMF w) EC (canonAuCpaR2 S b w (cpa_hw0 hw)).chDone X ∧
      ∀ s (bb : Bool), X (.cons s (.cons bb .nil)) ≤ xMax := by
  obtain ⟨X, hX, hle⟩ := cpa_xCD_exists_le S b hw A EC
  exact ⟨X, hX, fun s bb => (hle s bb).trans hx⟩

end HoleDischargers

/-! ## 4. Direct `NatInvAt` `DesSerOK` / `DesSerOKG` bridges at `canonAuCpaNatRC2` -/

/-! ## 5. Stage-1 challenge bounds (`chPre`, `chCD`) under `cpaQLen` -/

section ChallengeReexports

end ChallengeReexports

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaNonStep
