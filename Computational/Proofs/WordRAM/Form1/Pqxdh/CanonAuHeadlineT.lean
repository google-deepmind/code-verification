/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves  -- proof-setup: allow-public-import

/-!
# Scoped Truncating `Auth.{sig, gdh}` PQXDH Lemma 1 Word-RAM Headline Assembly (`CanonAuHeadlineT`)

Untrusted, proofs only (`Computational/Proofs/`). `Auth`-side analogue of `CanonKiHeadlineT`
(and parallel T-arm counterpart of the `Auth` side of `PqCanonHeadline` + `PqCanonAuthArmLeaves`),
routing **only** `Auth.sig` and `Auth.gdh` through `CanonKiTrunc.canonKiTruncR` (`canonAuTSigR`,
`canonAuTGdhR`) while keeping `Auth.shcr`, `Auth.ck`, `Auth.msgk`, `Auth.cpa`, and `Auth.int`
(`canonAuthHeadlineReds`, `Auth{Shcr,Ck,Mk,Cpa,Int}{CH,QC}`) **100% untouched** and reusing
`canonAuthHeadlineFuels` verbatim (`0` fuel bumps, `mult = 10850 = 35 * 310`):

1. **`canonAuthHeadlineRedsT` & Per-Kind `35 * costAtS` Bounds (§1):**
   Defines `canonAuthHeadlineRedsT`, proves equality with `canonAuthHeadlineReds` on `.shcr`, `.ck`,
   `.msgk`, `.cpa`, and `.int` at `64 ≤ w`, and proves `canonAuTSigR_costAtS_le` and
   `canonAuTGdhR_costAtS_le` at `10850 * cOn` / `10850 * cOff`.
2. **Scoped T-Arm `Auth` Leaf Bundles & `Q_dom`-Guarded Per-Phase Bridges (§2):**
   Defines `AuthChainHonestHypsT`, `AuthQueryCapHypsT`, and `AuthSimHoleHypsT` (swapping only
   `.sig` and `.gdh`, reusing `Auth{Shcr,Ck,Mk,Cpa,Int}{CH,QC}` verbatim from `PqCanonHeadline`),
   plus `AuTSigPhaseFacts` / `authTSig{Phase,Honest}Leaves`, `AuTGdhPhaseFacts` /
   `authTGdh{Phase,Honest}Leaves`, and `AuthExecLeavesT`.
3. **Standalone Lemma 1b, `(KeyInd, AuthT)`, & Joint `(KeyIndT, AuthT)` Headlines (§3):**
   Proves `form1Auth1KeyForAbstract{,_38}_of_leavesT`, `pqxdhAuth1KeyAbstractδ{At_38,}_of_leavesT`,
   `pqxdh{,CorrectAndSecure}Abstractδ{At_35_38,}_of_leavesAuT`, and the joint T-chain Lemma 1
   headlines `pqxdh{,CorrectAndSecure}Abstractδ{At_35_38,}_of_leavesTT`.
4. **Concrete Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130`) Witnesses (§4):**
   Instantiates `canonAuT_witness_regimeA_w64_n20` and `canonAuT_witness_regimeB_w192_n130` at the
   concrete `canonAuthSplitNums`, pairing honest `sigReal` / `gdhReal` trace-distribution agreement
   with `UnboundedAuthSide`, `AuthAdvOK`, `2 ^ 64 < q_total * sigXS` uniform-fuel overflow at
   `w = 64`, and `Fits 64` / `Fits 192` native cap bounds.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineT

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit Fits RAMWidthOK RAMWordWindow wordsFor)
open _root_.ReductionDsl (pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary AuthQuery BoundedAdv Bytes CryptoWellFormedPrimitivesδ
  Primitives QueryBudget Setup SetupFits32 authSpec gdhPrimQueryBudget primQueryBudget)
open _root_.SignalPqxdh.Costed (authCodec sigAndDdhOracle)
open _root_.SignalPqxdh.Security (authGdhQueryBudget authKindCounts authQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame ckWire cpaWire gdhWire intWire mkWire shcrWire
  sigWire)
open _root_.SignalPqxdh.Security.Abstract (PqxdhAbstractδ PqxdhAbstractδAt PqxdhAuth1KeyAbstractδ
  PqxdhAuth1KeyAbstractδAt PqxdhCorrectAndSecureAbstractδ PqxdhCorrectAndSecureAbstractδAt
  authAdviceBudget keyIndAdviceBudget)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1g2KindProgH a1s2KindProgH)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR)
open Computational.Proofs.WordRAM.Compile.ReSampDist (liftImpl)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (gdhReal sigReal)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge (AuthTransducerLinks
  KeyIndTransducerLinks pqxdhAbstractδAt_of_form1 pqxdhAbstractδ_of_form1
  pqxdhCorrectAndSecureAbstractδAt_of_form1 pqxdhCorrectAndSecureAbstractδ_of_form1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly (AuthReds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (AuthCanonExecHypsT AuthCanonKernelSimGT AuthCanonPhaseHypsT AuthCompileSimHolesPqMFT auTWitnessBudgetA auTWitnessBudgetB auTWitnessSetup authPqMFRedsT authPqMFRedsTOf authPqMFRedsT_of_ge64 canonAuKiTruncC_costAtS_le canonAuTGdhNatRCG canonAuTGdhR canonAuTSigNatRCG canonAuTSigR canonAuT_witness_regimeA_w64_n20 canonAuT_witness_regimeB_w192_n130 form1Auth1KeyForAbstract_38_of_canonPhaseHypsT form1Auth1KeyForAbstract_of_canonPhaseHypsT pqxdhAbstractδAt_35_38_of_canonPhaseHypsAuT pqxdhAbstractδ_of_canonPhaseHypsAuT pqxdhAuth1KeyAbstractδAt_38_of_canonPhaseHypsT pqxdhAuth1KeyAbstractδ_of_canonPhaseHypsT pqxdhCorrectAndSecureAbstractδAt_35_38_of_canonExecHypsAuT pqxdhCorrectAndSecureAbstractδ_of_canonExecHypsAuT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (a1g2H_inRange a1s2H_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT (KeyIndChainHonestHypsT
  KeyIndQueryCapHypsT KeyIndSimHoleHypsT keyIndCanonExecHypsT_of_leaves)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT (KeyIndCanonPhaseHypsT
  form1KeyIndForAbstract_35_of_canonPhaseHypsT form1KeyIndForAbstract_of_canonPhaseHypsT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuGdhR canonAuSigR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles (Arm1PhaseFacts)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHolesQ (Arm1HonestFactsQ Arm1QFit
  Arm1RunFactsQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves (authChalDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (canonAuthNatFuels costAtS_reSampC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (Arm1ChainHonest Arm1QueryCap
  AuthCkCH AuthCkQC AuthCpaCH AuthCpaQC AuthIntCH AuthIntQC AuthMkCH AuthMkQC AuthShcrCH AuthShcrQC
  KeyIndChainHonestHyps KeyIndQueryCapHyps KeyIndSimHoleHyps armSplitNumsOf1
  canonAuthHeadlineFuels canonAuthHeadlineReds canonAuthHeadlineReds_of_ge64 canonAuthSplitNums
  canonAuthSplitOK keyIndCanonExecHyps_of_leaves)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ kiSdWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (Arm1HonestLeaves Arm1PhaseLeaves
  Arm2HonestLeaves Arm2PhaseLeaves arm1ChainHonest_of_leaves arm2ChainHonest_of_leaves)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (authPqMFReds_of_ge64 pqCanonQFix
  pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts (a1g2KindProgH_splitCert
  a1s2KindProgH_splitCert)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auAuthSigDdhCapG
  auAuthSigDdhCapG_le auPTagCapG_le pqECNatAuthSigDdhCapG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (CkInHonest CpaIn₂Honest
  Form1Auth1KeyForAbstract GdhInHonest IntAnsHonest MkAnsHonest PrimAnsHonest ShcrIn₁Honest
  ShcrIn₂Honest SigDdhAnsHonest SigInHonest UnboundedAuthSide UnitInHonest authNIO cpaChOK
  gdhChalPreds pqChalAnsBudget pqPrimAnsBudget pqxdhRAMTimeMin sigChalPreds)
open Computational.Proofs.WordRAM.Link.PqxdhLinksClosed (authTransducerLinks authTransducerLinks_at
  keyIndTransducerLinks keyIndTransducerLinks_at)

/-! ## 1. Canonical Scoped Truncating `Auth` Headline Reductions & Per-Kind `35 * costAtS` Bounds -/

/-- Canonical macro-free `AuthReds` at `canonAuthHeadlineFuels` with **only** `.sig` and `.gdh`
routed through `canonKiTruncR` (`canonAuTSigR`, `canonAuTGdhR`). -/
@[expose] def canonAuthHeadlineRedsT (S : Setup) (b : QueryBudget) (w n : ℕ) : AuthReds :=
  authPqMFRedsT S (fun b' _ n' => canonAuthHeadlineFuels S b' n') b w n

theorem canonAuthHeadlineRedsT_of_ge64 (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) :
    canonAuthHeadlineRedsT S b w n =
      authPqMFRedsTOf S b hw n (canonAuthHeadlineFuels S b n) :=
  authPqMFRedsT_of_ge64 S (fun b' _ n' => canonAuthHeadlineFuels S b' n') b hw n

/-- `shcr` on `canonAuthHeadlineRedsT` equals `canonAuthHeadlineReds` at `64 ≤ w`. -/
theorem canonAuthHeadlineRedsT_shcr_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) :
    (canonAuthHeadlineRedsT S b w n).shcr = (canonAuthHeadlineReds S b w n).shcr := by
  rw [canonAuthHeadlineRedsT_of_ge64 S b hw n, canonAuthHeadlineReds_of_ge64 S b hw n]; rfl

/-- `ck` on `canonAuthHeadlineRedsT` equals `canonAuthHeadlineReds` at `64 ≤ w`. -/
theorem canonAuthHeadlineRedsT_ck_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) :
    (canonAuthHeadlineRedsT S b w n).ck = (canonAuthHeadlineReds S b w n).ck := by
  rw [canonAuthHeadlineRedsT_of_ge64 S b hw n, canonAuthHeadlineReds_of_ge64 S b hw n]; rfl

/-- `msgk` on `canonAuthHeadlineRedsT` equals `canonAuthHeadlineReds` at `64 ≤ w`. -/
theorem canonAuthHeadlineRedsT_msgk_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) :
    (canonAuthHeadlineRedsT S b w n).msgk = (canonAuthHeadlineReds S b w n).msgk := by
  rw [canonAuthHeadlineRedsT_of_ge64 S b hw n, canonAuthHeadlineReds_of_ge64 S b hw n]; rfl

/-- `cpa` on `canonAuthHeadlineRedsT` equals `canonAuthHeadlineReds` at `64 ≤ w`. -/
theorem canonAuthHeadlineRedsT_cpa_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) :
    (canonAuthHeadlineRedsT S b w n).cpa = (canonAuthHeadlineReds S b w n).cpa := by
  rw [canonAuthHeadlineRedsT_of_ge64 S b hw n, canonAuthHeadlineReds_of_ge64 S b hw n]; rfl

/-- `int` on `canonAuthHeadlineRedsT` equals `canonAuthHeadlineReds` at `64 ≤ w`. -/
theorem canonAuthHeadlineRedsT_int_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) :
    (canonAuthHeadlineRedsT S b w n).int = (canonAuthHeadlineReds S b w n).int := by
  rw [canonAuthHeadlineRedsT_of_ge64 S b hw n, canonAuthHeadlineReds_of_ge64 S b hw n]; rfl

/-- `Auth.sig` (`canonAuTSigR`) per-kind `35 * costAtS` bounds matching `pqCanonKindList 10850`
(`0` fuel bump). -/
theorem canonAuTSigR_costAtS_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (st : (canonAuTSigR S b w hw).σ.denote) (t : AuthQuery S) :
    (authQueryKind t = 0 →
      35 * costAtS (canonAuTSigR S b w hw).handle (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      10850 * (canonAuthSplitNums S b).sig.cOn) ∧
    (authQueryKind t = 1 →
      35 * costAtS (canonAuTSigR S b w hw).handle (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      10850 * (canonAuthSplitNums S b).sig.cOff) := by
  have hT := (a1s2H_inRange S b).handle
  let cert := a1s2KindProgH_splitCert S b
  have hmul : costAtS (canonAuTSigR S b w hw).handle
      (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      310 * costAtS (a1s2KindProgH S b).handle (.cons st (.cons ((authCodec S).qenc t) .nil)) := by
    dsimp only [canonAuTSigR, reSampR]
    rw [costAtS_reSampC]
    exact canonAuKiTruncC_costAtS_le _ hT _
  exact ⟨fun h0 => by
      have := cert.on_le st t h0
      dsimp only [canonAuthSplitNums, armSplitNumsOf1, cert] at *; omega,
    fun h1 => by
      have := cert.off_le st t h1
      dsimp only [canonAuthSplitNums, armSplitNumsOf1, cert] at *; omega⟩

/-! ## 2. Scoped T-Arm `Auth` Leaf Bundles & `Q_dom`-Guarded Per-Phase Bridges -/

/-- T-arm `Auth.sig` `chain_halts` + `honestResp` wrapper on `canonAuthHeadlineRedsT`. -/
structure AuthSigCHT (S : Setup) : Prop where
  ok : ∀ b w n, UnboundedAuthSide S b w n →
    Arm1ChainHonest S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b) pqChalAnsBudget
      SigInHonest SigDdhAnsHonest (sigWire (authGame S)) (canonAuthHeadlineRedsT S b w n).sig

/-- T-arm `Auth.gdh` `chain_halts` + `honestResp` wrapper on `canonAuthHeadlineRedsT`. -/
structure AuthGdhCHT (S : Setup) : Prop where
  ok : ∀ b w n, UnboundedAuthSide S b w n →
    Arm1ChainHonest S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b) pqChalAnsBudget
      GdhInHonest SigDdhAnsHonest (gdhWire (authGame S)) (canonAuthHeadlineRedsT S b w n).gdh

/-- **Scoped T-arm `Auth` `chain_halts` + `honestResp` leaf bundle**: swaps **only** `sig`
(`AuthSigCHT`) and `gdh` (`AuthGdhCHT`), reusing `AuthShcrCH`, `AuthCkCH`, `AuthMkCH`, `AuthCpaCH`,
and `AuthIntCH` verbatim from `PqCanonHeadline`. -/
structure AuthChainHonestHypsT (S : Setup) : Prop where
  sig : AuthSigCHT S
  gdh : AuthGdhCHT S
  shcr : AuthShcrCH S
  ck : AuthCkCH S
  msgk : AuthMkCH S
  cpa : AuthCpaCH S
  int : AuthIntCH S

/-- T-arm `Auth.sig` `queryCaps` wrapper on `canonAuthHeadlineRedsT`. -/
structure AuthSigQCT (S : Setup) : Prop where
  ok : ∀ b w n, UnboundedAuthSide S b w n →
    Arm1QueryCap b w n (authNIO n) (authKindCounts b) pqChalAnsBudget SigInHonest sigChalPreds
      ![2 * min S.N_spk_tot S.N_recv, authGdhQueryBudget S b, gdhPrimQueryBudget S b]
      (sigWire (authGame S)) (canonAuthHeadlineRedsT S b w n).sig
      (UnboundedAssembly.AuthAdvOK S b)

/-- T-arm `Auth.gdh` `queryCaps` wrapper on `canonAuthHeadlineRedsT`. -/
structure AuthGdhQCT (S : Setup) : Prop where
  ok : ∀ b w n, UnboundedAuthSide S b w n →
    Arm1QueryCap b w n (authNIO n) (authKindCounts b) pqChalAnsBudget GdhInHonest gdhChalPreds
      ![authGdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
      (gdhWire (authGame S)) (canonAuthHeadlineRedsT S b w n).gdh
      (UnboundedAssembly.AuthAdvOK S b)

/-- **Scoped T-arm `Auth` `queryCaps` leaf bundle**: swaps **only** `sig` (`AuthSigQCT`) and `gdh`
(`AuthGdhQCT`), reusing `AuthShcrQC`, `AuthCkQC`, `AuthMkQC`, `AuthCpaQC`, and `AuthIntQC`
verbatim from `PqCanonHeadline`. -/
structure AuthQueryCapHypsT (S : Setup) : Prop where
  sig : AuthSigQCT S
  gdh : AuthGdhQCT S
  shcr : AuthShcrQC S
  ck : AuthCkQC S
  msgk : AuthMkQC S
  cpa : AuthCpaQC S
  int : AuthIntQC S

/-- **Scoped T-arm `Auth` kernel simulation leaf bundle** on `canonAuthHeadlineRedsT`
(constructible via `AuthSimHoleHypsT.ofPqMFHoles`). -/
structure AuthSimHoleHypsT (S : Setup) where
  kernel_sim : ∀ b w n (hs : UnboundedAuthSide S b w n) (A : BoundedAdv (AuthAdversary S) b),
    AllGameQueriesFit n A.1.run →
    AuthCanonKernelSimGT S b w n authAnsCap (2 ^ 17) (2 ^ 17) (2 ^ 17) (by have := hs.1.1; omega)
      (canonAuthHeadlineRedsT S b w n) A

/-- Bundled phase facts for truncating `Auth.sig` (`canonAuTSigR`). -/
abbrev AuTSigPhaseFacts (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ)
    (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (A : AnsPred (kiSdJ w (by omega))) : Type :=
  letI := (kiSdWS w (by omega)).domCodec
  letI := (kiSdWS w (by omega)).pairCodec
  Arm1PhaseFacts b w n (authNIO n) (authKindCounts b) (sigWire (authGame S))
    (wireBridgeT (kiSdJ w (by omega))) 35 enc A (pqAuthEMF w)
    (pqECNatAuthSigDdhCapG w (by omega) authAnsCap)
    (canonAuTSigR S b w (by omega)) (canonAuTSigNatRCG S b hw n (canonAuthHeadlineFuels S b n))
    (canonAuthHeadlineFuels S b n).sigKs

/-- **`Auth.sig` (`canonAuTSigR`) worst-case per-phase leaves** at `64 ≤ w`, from bundled phase
facts `P`, `authChalDomShort`-guarded `compQFit` facts `QF`, and run facts `R`. -/
@[expose] noncomputable def authTSigPhaseLeaves (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw : 64 ≤ w) (n : ℕ) {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool}
    {A : AnsPred (kiSdJ w (by omega))} {qI qF : ℕ} {qK : Fin 2 → ℕ} (B_spqr B_pt B_ct : ℕ)
    (P : AuTSigPhaseFacts S b hw n enc A)
    (QF : letI := (kiSdWS w (by omega)).domCodec
      letI := (kiSdWS w (by omega)).pairCodec
      Arm1QFit P (authChalDomShort sigAndDdhOracle B_spqr B_pt B_ct))
    (R : letI := (kiSdWS w (by omega)).domCodec
      letI := (kiSdWS w (by omega)).pairCodec
      Arm1RunFactsQ S P (authChalDomShort sigAndDdhOracle B_spqr B_pt B_ct) (b.q_ro + b.q_roRoot)
        qI qK qF pqChalAnsBudget (kiSdWS w (by omega)).wireIso) :
    Arm1PhaseLeaves S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b) qI qK qF
      pqChalAnsBudget (sigWire (authGame S)) (canonAuthHeadlineRedsT S b w n).sig := by
  rw [canonAuthHeadlineRedsT_of_ge64 S b hw n]
  letI := (kiSdWS w (by omega)).domCodec
  letI := (kiSdWS w (by omega)).pairCodec
  exact PqCanonArmHolesQ.Arm1PhaseFacts.toPhaseLeavesQ P QF R

/-- **`Auth.sig` (`canonAuTSigR`) honest-run leaves** at `64 ≤ w` (`SigInHonest`, `SigDdhAnsHonest`). -/
@[expose] noncomputable def authTSigHonestLeaves (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw : 64 ≤ w) (n : ℕ) {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool}
    {A : AnsPred (kiSdJ w (by omega))} (B_spqr B_pt B_ct : ℕ)
    (P : AuTSigPhaseFacts S b hw n enc A)
    (QF : letI := (kiSdWS w (by omega)).domCodec
      letI := (kiSdWS w (by omega)).pairCodec
      Arm1QFit P (authChalDomShort sigAndDdhOracle B_spqr B_pt B_ct))
    (H : letI := (kiSdWS w (by omega)).domCodec
      letI := (kiSdWS w (by omega)).pairCodec
      Arm1HonestFactsQ P (authChalDomShort sigAndDdhOracle B_spqr B_pt B_ct)
        SigInHonest SigDdhAnsHonest (kiSdWS w (by omega)).wireIso) :
    Arm1HonestLeaves b w n (authKindCounts b) SigInHonest SigDdhAnsHonest (sigWire (authGame S))
      (canonAuthHeadlineRedsT S b w n).sig := by
  rw [canonAuthHeadlineRedsT_of_ge64 S b hw n]
  letI := (kiSdWS w (by omega)).domCodec
  letI := (kiSdWS w (by omega)).pairCodec
  exact PqCanonArmHolesQ.Arm1PhaseFacts.toHonestLeavesQ P QF H

/-- Bundled phase facts for truncating `Auth.gdh` (`canonAuTGdhR`). -/
abbrev AuTGdhPhaseFacts (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ)
    (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (A : AnsPred (kiSdJ w (by omega))) : Type :=
  letI := (kiSdWS w (by omega)).domCodec
  letI := (kiSdWS w (by omega)).pairCodec
  Arm1PhaseFacts b w n (authNIO n) (authKindCounts b) (gdhWire (authGame S))
    (wireBridgeT (kiSdJ w (by omega))) 35 enc A (pqAuthEMF w)
    (pqECNatAuthSigDdhCapG w (by omega) authAnsCap)
    (canonAuTGdhR S b w (by omega)) (canonAuTGdhNatRCG S b hw n (canonAuthHeadlineFuels S b n))
    (canonAuthHeadlineFuels S b n).gdhKs

/-- **`Auth.gdh` (`canonAuTGdhR`) worst-case per-phase leaves** at `64 ≤ w`, from bundled phase
facts `P`, `authChalDomShort`-guarded `compQFit` facts `QF`, and run facts `R`. -/
@[expose] noncomputable def authTGdhPhaseLeaves (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw : 64 ≤ w) (n : ℕ) {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool}
    {A : AnsPred (kiSdJ w (by omega))} {qI qF : ℕ} {qK : Fin 2 → ℕ} (B_spqr B_pt B_ct : ℕ)
    (P : AuTGdhPhaseFacts S b hw n enc A)
    (QF : letI := (kiSdWS w (by omega)).domCodec
      letI := (kiSdWS w (by omega)).pairCodec
      Arm1QFit P (authChalDomShort sigAndDdhOracle B_spqr B_pt B_ct))
    (R : letI := (kiSdWS w (by omega)).domCodec
      letI := (kiSdWS w (by omega)).pairCodec
      Arm1RunFactsQ S P (authChalDomShort sigAndDdhOracle B_spqr B_pt B_ct) (b.q_ro + b.q_roRoot)
        qI qK qF pqChalAnsBudget (kiSdWS w (by omega)).wireIso) :
    Arm1PhaseLeaves S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b) qI qK qF
      pqChalAnsBudget (gdhWire (authGame S)) (canonAuthHeadlineRedsT S b w n).gdh := by
  rw [canonAuthHeadlineRedsT_of_ge64 S b hw n]
  letI := (kiSdWS w (by omega)).domCodec
  letI := (kiSdWS w (by omega)).pairCodec
  exact PqCanonArmHolesQ.Arm1PhaseFacts.toPhaseLeavesQ P QF R

/-- **`Auth.gdh` (`canonAuTGdhR`) honest-run leaves** at `64 ≤ w` (`GdhInHonest`, `SigDdhAnsHonest`). -/
@[expose] noncomputable def authTGdhHonestLeaves (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw : 64 ≤ w) (n : ℕ) {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool}
    {A : AnsPred (kiSdJ w (by omega))} (B_spqr B_pt B_ct : ℕ)
    (P : AuTGdhPhaseFacts S b hw n enc A)
    (QF : letI := (kiSdWS w (by omega)).domCodec
      letI := (kiSdWS w (by omega)).pairCodec
      Arm1QFit P (authChalDomShort sigAndDdhOracle B_spqr B_pt B_ct))
    (H : letI := (kiSdWS w (by omega)).domCodec
      letI := (kiSdWS w (by omega)).pairCodec
      Arm1HonestFactsQ P (authChalDomShort sigAndDdhOracle B_spqr B_pt B_ct)
        GdhInHonest SigDdhAnsHonest (kiSdWS w (by omega)).wireIso) :
    Arm1HonestLeaves b w n (authKindCounts b) GdhInHonest SigDdhAnsHonest (gdhWire (authGame S))
      (canonAuthHeadlineRedsT S b w n).gdh := by
  rw [canonAuthHeadlineRedsT_of_ge64 S b hw n]
  letI := (kiSdWS w (by omega)).domCodec
  letI := (kiSdWS w (by omega)).pairCodec
  exact PqCanonArmHolesQ.Arm1PhaseFacts.toHonestLeavesQ P QF H

/-- Builds `AuthGdhCHT S` from per-phase + honest-run leaves on `canonAuthHeadlineRedsT.gdh`. -/
theorem authGdhCHT_of_leaves {S : Setup}
    (gdh : ∀ b w n, UnboundedAuthSide S b w n →
      Arm1PhaseLeaves S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
        (pqCanonQFix S b (b.q_ro + b.q_roRoot)) (pqCanonQKind S b (b.q_ro + b.q_roRoot))
        (pqCanonQFix S b (b.q_ro + b.q_roRoot)) pqChalAnsBudget (gdhWire (authGame S))
        (canonAuthHeadlineRedsT S b w n).gdh)
    (gdhH : ∀ b w n, UnboundedAuthSide S b w n →
      Arm1HonestLeaves b w n (authKindCounts b) GdhInHonest SigDdhAnsHonest (gdhWire (authGame S))
        (canonAuthHeadlineRedsT S b w n).gdh) :
    AuthGdhCHT S where
  ok b w n hs := arm1ChainHonest_of_leaves (gdh b w n hs) (gdhH b w n hs)

/-- Per-phase execution leaves for all 7 `Auth` arms (`sig`/`gdh` on `canonAuthHeadlineRedsT`,
and the 5 untouched arms `shcr`/`ck`/`msgk`/`cpa`/`int` on `canonAuthHeadlineReds`). -/
structure AuthExecLeavesT (S : Setup) where
  sig : ∀ b w n, UnboundedAuthSide S b w n →
    Arm1PhaseLeaves S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      (pqCanonQFix S b (b.q_ro + b.q_roRoot)) (pqCanonQKind S b (b.q_ro + b.q_roRoot))
      (pqCanonQFix S b (b.q_ro + b.q_roRoot)) pqChalAnsBudget (sigWire (authGame S))
      (canonAuthHeadlineRedsT S b w n).sig
  sigH : ∀ b w n, UnboundedAuthSide S b w n →
    Arm1HonestLeaves b w n (authKindCounts b) SigInHonest SigDdhAnsHonest (sigWire (authGame S))
      (canonAuthHeadlineRedsT S b w n).sig
  gdh : ∀ b w n, UnboundedAuthSide S b w n →
    Arm1PhaseLeaves S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      (pqCanonQFix S b (b.q_ro + b.q_roRoot)) (pqCanonQKind S b (b.q_ro + b.q_roRoot))
      (pqCanonQFix S b (b.q_ro + b.q_roRoot)) pqChalAnsBudget (gdhWire (authGame S))
      (canonAuthHeadlineRedsT S b w n).gdh
  gdhH : ∀ b w n, UnboundedAuthSide S b w n →
    Arm1HonestLeaves b w n (authKindCounts b) GdhInHonest SigDdhAnsHonest (gdhWire (authGame S))
      (canonAuthHeadlineRedsT S b w n).gdh
  shcr : ∀ b w n, UnboundedAuthSide S b w n →
    Arm2PhaseLeaves S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      (pqCanonQFix S b (b.q_ro + b.q_roRoot)) (pqCanonQFix S b (b.q_ro + b.q_roRoot))
      (pqCanonQFix S b (b.q_ro + b.q_roRoot)) (pqCanonQFix S b (b.q_ro + b.q_roRoot))
      (pqCanonQKind S b (b.q_ro + b.q_roRoot)) (pqCanonQKind S b (b.q_ro + b.q_roRoot))
      (shcrWire (authGame S)) (canonAuthHeadlineReds S b w n).shcr (fun _ => True)
  shcrH : ∀ b w n, UnboundedAuthSide S b w n →
    Arm2HonestLeaves b w n (authKindCounts b) ShcrIn₁Honest ShcrIn₂Honest
      (shcrWire (authGame S)) (canonAuthHeadlineReds S b w n).shcr (fun _ => True)
  ck : ∀ b w n, UnboundedAuthSide S b w n →
    Arm1PhaseLeaves S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      (pqCanonQFix S b (b.q_ro + b.q_roRoot)) (pqCanonQKind S b (b.q_ro + b.q_roRoot))
      (pqCanonQFix S b (b.q_ro + b.q_roRoot)) pqPrimAnsBudget (ckWire (authGame S))
      (canonAuthHeadlineReds S b w n).ck
  ckH : ∀ b w n, UnboundedAuthSide S b w n →
    Arm1HonestLeaves b w n (authKindCounts b) CkInHonest PrimAnsHonest (ckWire (authGame S))
      (canonAuthHeadlineReds S b w n).ck
  msgk : ∀ b w n, UnboundedAuthSide S b w n →
    Arm1PhaseLeaves S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      (pqCanonQFix S b (b.q_ro + b.q_roRoot)) (pqCanonQKind S b (b.q_ro + b.q_roRoot))
      (pqCanonQFix S b (b.q_ro + b.q_roRoot)) pqChalAnsBudget (mkWire (authGame S))
      (canonAuthHeadlineReds S b w n).msgk
  msgkH : ∀ b w n, UnboundedAuthSide S b w n →
    Arm1HonestLeaves b w n (authKindCounts b) UnitInHonest MkAnsHonest (mkWire (authGame S))
      (canonAuthHeadlineReds S b w n).msgk
  cpa : ∀ b w n, UnboundedAuthSide S b w n →
    Arm2PhaseLeaves S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      (pqCanonQFix S b (b.q_ro + b.q_roRoot)) (pqCanonQFix S b (b.q_ro + b.q_roRoot))
      (pqCanonQFix S b (b.q_ro + b.q_roRoot)) (pqCanonQFix S b (b.q_ro + b.q_roRoot))
      (pqCanonQKind S b (b.q_ro + b.q_roRoot)) (pqCanonQKind S b (b.q_ro + b.q_roRoot))
      (cpaWire (authGame S)) (canonAuthHeadlineReds S b w n).cpa (cpaChOK n)
  cpaH : ∀ b w n, UnboundedAuthSide S b w n →
    Arm2HonestLeaves b w n (authKindCounts b) UnitInHonest CpaIn₂Honest
      (cpaWire (authGame S)) (canonAuthHeadlineReds S b w n).cpa (cpaChOK n)
  int : ∀ b w n, UnboundedAuthSide S b w n →
    Arm1PhaseLeaves S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      (pqCanonQFix S b (b.q_ro + b.q_roRoot)) (pqCanonQKind S b (b.q_ro + b.q_roRoot))
      (pqCanonQFix S b (b.q_ro + b.q_roRoot)) pqChalAnsBudget (intWire (authGame S))
      (canonAuthHeadlineReds S b w n).int
  intH : ∀ b w n, UnboundedAuthSide S b w n →
    Arm1HonestLeaves b w n (authKindCounts b) UnitInHonest IntAnsHonest (intWire (authGame S))
      (canonAuthHeadlineReds S b w n).int

/-- Assembles `AuthCanonExecHypsT S` from `(AuthChainHonestHypsT, AuthQueryCapHypsT,
AuthSimHoleHypsT)` and unconditional `canonAuthSplitOK`. -/
def authCanonExecHypsT_of_leaves {S : Setup}
    (hCH : AuthChainHonestHypsT S) (hQC : AuthQueryCapHypsT S) (hSim : AuthSimHoleHypsT S) :
    AuthCanonExecHypsT S where
  splits := canonAuthSplitNums S
  splits_ok := canonAuthSplitOK S
  sig_exec := ⟨fun b w n hs =>
    ⟨(hCH.sig.ok b w n hs).chain_halts, (hCH.sig.ok b w n hs).honestResp,
      (hQC.sig.ok b w n hs).queryCaps⟩⟩
  gdh_exec := ⟨fun b w n hs =>
    ⟨(hCH.gdh.ok b w n hs).chain_halts, (hCH.gdh.ok b w n hs).honestResp,
      (hQC.gdh.ok b w n hs).queryCaps⟩⟩
  shcr_exec := ⟨fun b w n hs => by
    have h1 := hCH.shcr.ok b w n hs
    have h2 := hQC.shcr.ok b w n hs
    rw [canonAuthHeadlineReds_of_ge64 S b hs.1.1 n] at h1 h2
    rw [authPqMFReds_of_ge64 _ _ _ hs.1.1]
    exact ⟨h1.chain_halts, h1.honestResp, h2.queryCaps⟩⟩
  ck_exec := ⟨fun b w n hs => by
    have h1 := hCH.ck.ok b w n hs
    have h2 := hQC.ck.ok b w n hs
    rw [canonAuthHeadlineReds_of_ge64 S b hs.1.1 n] at h1 h2
    rw [authPqMFReds_of_ge64 _ _ _ hs.1.1]
    exact ⟨h1.chain_halts, h1.honestResp, h2.queryCaps⟩⟩
  mk_exec := ⟨fun b w n hs => by
    have h1 := hCH.msgk.ok b w n hs
    have h2 := hQC.msgk.ok b w n hs
    rw [canonAuthHeadlineReds_of_ge64 S b hs.1.1 n] at h1 h2
    rw [authPqMFReds_of_ge64 _ _ _ hs.1.1]
    exact ⟨h1.chain_halts, h1.honestResp, h2.queryCaps⟩⟩
  cpa_exec := ⟨fun b w n hs => by
    have h1 := hCH.cpa.ok b w n hs
    have h2 := hQC.cpa.ok b w n hs
    rw [canonAuthHeadlineReds_of_ge64 S b hs.1.1 n] at h1 h2
    rw [authPqMFReds_of_ge64 _ _ _ hs.1.1]
    exact ⟨h1.chain_halts, h1.honestResp, h2.queryCaps⟩⟩
  int_exec := ⟨fun b w n hs => by
    have h1 := hCH.int.ok b w n hs
    have h2 := hQC.int.ok b w n hs
    rw [canonAuthHeadlineReds_of_ge64 S b hs.1.1 n] at h1 h2
    rw [authPqMFReds_of_ge64 _ _ _ hs.1.1]
    exact ⟨h1.chain_halts, h1.honestResp, h2.queryCaps⟩⟩
  sim_holes := ⟨hSim.kernel_sim⟩

/-! ## 3. Fully Wired Lemma 1b, `(KeyInd, AuthT)`, & Joint `(KeyIndT, AuthT)` Word-RAM Headlines -/

/-- `Form1Auth1KeyForAbstract (2 ^ 38) S` from the 3 T-arm `Auth` leaf bundles. -/
theorem form1Auth1KeyForAbstract_38_of_leavesT {S : Setup}
    (hCH : AuthChainHonestHypsT S) (hQC : AuthQueryCapHypsT S) (hSim : AuthSimHoleHypsT S) :
    Form1Auth1KeyForAbstract (2 ^ 38) S :=
  form1Auth1KeyForAbstract_38_of_canonPhaseHypsT
    (authCanonExecHypsT_of_leaves hCH hQC hSim).toPhaseHyps

/-- Legacy `Form1Auth1KeyForAbstract (2 ^ 38) S` from the 3 T-arm `Auth` leaf bundles. -/
theorem form1Auth1KeyForAbstract_of_leavesT {S : Setup}
    (hCH : AuthChainHonestHypsT S) (hQC : AuthQueryCapHypsT S) (hSim : AuthSimHoleHypsT S) :
    Form1Auth1KeyForAbstract (2 ^ 38) S :=
  form1Auth1KeyForAbstract_of_canonPhaseHypsT
    (authCanonExecHypsT_of_leaves hCH hQC hSim).toPhaseHyps

/-- **Lemma 1b (`Auth` Word-RAM Security) at `D_red = 2 ^ 38`** via scoped T-arm `Auth`
leaves (`canonAuTSigR`, `canonAuTGdhR`). -/
theorem pqxdhAuth1KeyAbstractδAt_38_of_leavesT {S : Setup}
    (hCH : AuthChainHonestHypsT S) (hQC : AuthQueryCapHypsT S) (hSim : AuthSimHoleHypsT S) :
    PqxdhAuth1KeyAbstractδAt (2 ^ 38) S :=
  pqxdhAuth1KeyAbstractδAt_38_of_canonPhaseHypsT
    (authCanonExecHypsT_of_leaves hCH hQC hSim).toPhaseHyps
    (authTransducerLinks_at S (by decide))

/-- Legacy Lemma 1b (`Auth` Word-RAM Security) at `2 ^ 38` via scoped T-arm `Auth` leaves. -/
theorem pqxdhAuth1KeyAbstractδ_of_leavesT {S : Setup}
    (hCH : AuthChainHonestHypsT S) (hQC : AuthQueryCapHypsT S) (hSim : AuthSimHoleHypsT S) :
    PqxdhAuth1KeyAbstractδAt (2 ^ 38) S :=
  pqxdhAuth1KeyAbstractδ_of_canonPhaseHypsT
    (authCanonExecHypsT_of_leaves hCH hQC hSim).toPhaseHyps
    (authTransducerLinks_at S (by decide))

/-- **Combined Lemma 1 Word-RAM Security (`PqxdhAbstractδAt (2 ^ 35) (2 ^ 38) S`)**. -/
theorem pqxdhAbstractδAt_35_38_of_leavesAuT {S : Setup}
    (hCHKi : KeyIndChainHonestHyps S) (hQCKi : KeyIndQueryCapHyps S) (hSimKi : KeyIndSimHoleHyps S)
    (hCHAu : AuthChainHonestHypsT S) (hQCAu : AuthQueryCapHypsT S) (hSimAu : AuthSimHoleHypsT S) :
    PqxdhAbstractδAt (2 ^ 35) (2 ^ 38) S :=
  pqxdhAbstractδAt_35_38_of_canonPhaseHypsAuT
    (keyIndCanonExecHyps_of_leaves hCHKi hQCKi hSimKi).toPhaseHyps
    (keyIndTransducerLinks_at S (by decide))
    (authCanonExecHypsT_of_leaves hCHAu hQCAu hSimAu).toPhaseHyps
    (authTransducerLinks_at S (by decide))

/-- Legacy combined Lemma 1 Word-RAM Security at `(2 ^ 35, 2 ^ 38)`. -/
theorem pqxdhAbstractδ_of_leavesAuT {S : Setup}
    (hCHKi : KeyIndChainHonestHyps S) (hQCKi : KeyIndQueryCapHyps S) (hSimKi : KeyIndSimHoleHyps S)
    (hCHAu : AuthChainHonestHypsT S) (hQCAu : AuthQueryCapHypsT S) (hSimAu : AuthSimHoleHypsT S) :
    PqxdhAbstractδAt (2 ^ 35) (2 ^ 38) S :=
  pqxdhAbstractδ_of_canonPhaseHypsAuT
    (keyIndCanonExecHyps_of_leaves hCHKi hQCKi hSimKi).toPhaseHyps
    (keyIndTransducerLinks_at S (by decide))
    (authCanonExecHypsT_of_leaves hCHAu hQCAu hSimAu).toPhaseHyps
    (authTransducerLinks_at S (by decide))

/-- **Top-level Lemma 1 Word-RAM Headline (`PqxdhCorrectAndSecureAbstractδAt (2 ^ 35) (2 ^ 38)`)**. -/
theorem pqxdhCorrectAndSecureAbstractδAt_35_38_of_leavesAuT
    (hCHKi : ∀ S : Setup, KeyIndChainHonestHyps S)
    (hQCKi : ∀ S : Setup, KeyIndQueryCapHyps S)
    (hSimKi : ∀ S : Setup, KeyIndSimHoleHyps S)
    (hCHAu : ∀ S : Setup, AuthChainHonestHypsT S)
    (hQCAu : ∀ S : Setup, AuthQueryCapHypsT S)
    (hSimAu : ∀ S : Setup, AuthSimHoleHypsT S) :
    PqxdhCorrectAndSecureAbstractδAt (2 ^ 35) (2 ^ 38) :=
  pqxdhCorrectAndSecureAbstractδAt_35_38_of_canonExecHypsAuT
    (fun S => keyIndCanonExecHyps_of_leaves (hCHKi S) (hQCKi S) (hSimKi S))
    (fun S => keyIndTransducerLinks_at S (by decide))
    (fun S => authCanonExecHypsT_of_leaves (hCHAu S) (hQCAu S) (hSimAu S))
    (fun S => authTransducerLinks_at S (by decide))

/-- Legacy top-level Lemma 1 Word-RAM Headline at `(2 ^ 35, 2 ^ 38)`. -/
theorem pqxdhCorrectAndSecureAbstractδ_of_leavesAuT
    (hCHKi : ∀ S : Setup, KeyIndChainHonestHyps S)
    (hQCKi : ∀ S : Setup, KeyIndQueryCapHyps S)
    (hSimKi : ∀ S : Setup, KeyIndSimHoleHyps S)
    (hCHAu : ∀ S : Setup, AuthChainHonestHypsT S)
    (hQCAu : ∀ S : Setup, AuthQueryCapHypsT S)
    (hSimAu : ∀ S : Setup, AuthSimHoleHypsT S) :
    PqxdhCorrectAndSecureAbstractδAt (2 ^ 35) (2 ^ 38) :=
  pqxdhCorrectAndSecureAbstractδ_of_canonExecHypsAuT
    (fun S => keyIndCanonExecHyps_of_leaves (hCHKi S) (hQCKi S) (hSimKi S))
    (fun S => keyIndTransducerLinks_at S (by decide))
    (fun S => authCanonExecHypsT_of_leaves (hCHAu S) (hQCAu S) (hSimAu S))
    (fun S => authTransducerLinks_at S (by decide))

/-- **Joint T-Chain Abstract Word-RAM Lemma 1 at `(2 ^ 35, 2 ^ 38)`** from
`KeyIndCanonPhaseHypsT` and `AuthCanonPhaseHypsT`. -/
theorem pqxdhAbstractδAt_35_38_of_canonPhaseHypsTT {S : Setup}
    (HK : KeyIndCanonPhaseHypsT S) (HTLKi : KeyIndTransducerLinks S (2 ^ 35))
    (HA : AuthCanonPhaseHypsT S) (HTLAu : AuthTransducerLinks S (2 ^ 38)) :
    PqxdhAbstractδAt (2 ^ 35) (2 ^ 38) S :=
  pqxdhAbstractδAt_of_form1 (by decide) (by decide)
    (form1KeyIndForAbstract_35_of_canonPhaseHypsT HK) HTLKi
    (form1Auth1KeyForAbstract_38_of_canonPhaseHypsT HA) HTLAu

/-- Legacy Joint T-Chain Abstract Word-RAM Lemma 1 at `(2 ^ 35, 2 ^ 38)`. -/
theorem pqxdhAbstractδ_of_canonPhaseHypsTT {S : Setup}
    (HK : KeyIndCanonPhaseHypsT S) (HTLKi : KeyIndTransducerLinks S (2 ^ 35))
    (HA : AuthCanonPhaseHypsT S) (HTLAu : AuthTransducerLinks S (2 ^ 38)) :
    PqxdhAbstractδAt (2 ^ 35) (2 ^ 38) S :=
  pqxdhAbstractδAt_35_38_of_canonPhaseHypsTT HK HTLKi HA HTLAu

/-- **Joint T-Chain Lemma 1 Word-RAM Security (`PqxdhAbstractδAt (2 ^ 35) (2 ^ 38) S`)**. -/
theorem pqxdhAbstractδAt_35_38_of_leavesTT {S : Setup}
    (hCHKi : KeyIndChainHonestHypsT S) (hQCKi : KeyIndQueryCapHypsT S) (hSimKi : KeyIndSimHoleHypsT S)
    (hCHAu : AuthChainHonestHypsT S) (hQCAu : AuthQueryCapHypsT S) (hSimAu : AuthSimHoleHypsT S) :
    PqxdhAbstractδAt (2 ^ 35) (2 ^ 38) S :=
  pqxdhAbstractδAt_35_38_of_canonPhaseHypsTT
    (keyIndCanonExecHypsT_of_leaves hCHKi hQCKi hSimKi).toPhaseHyps
    (keyIndTransducerLinks_at S (by decide))
    (authCanonExecHypsT_of_leaves hCHAu hQCAu hSimAu).toPhaseHyps
    (authTransducerLinks_at S (by decide))

/-- Legacy Joint T-Chain Lemma 1 Word-RAM Security at `(2 ^ 35, 2 ^ 38)`. -/
theorem pqxdhAbstractδ_of_leavesTT {S : Setup}
    (hCHKi : KeyIndChainHonestHypsT S) (hQCKi : KeyIndQueryCapHypsT S) (hSimKi : KeyIndSimHoleHypsT S)
    (hCHAu : AuthChainHonestHypsT S) (hQCAu : AuthQueryCapHypsT S) (hSimAu : AuthSimHoleHypsT S) :
    PqxdhAbstractδAt (2 ^ 35) (2 ^ 38) S :=
  pqxdhAbstractδ_of_canonPhaseHypsTT
    (keyIndCanonExecHypsT_of_leaves hCHKi hQCKi hSimKi).toPhaseHyps
    (keyIndTransducerLinks_at S (by decide))
    (authCanonExecHypsT_of_leaves hCHAu hQCAu hSimAu).toPhaseHyps
    (authTransducerLinks_at S (by decide))

/-- **Joint T-Chain Top-Level Lemma 1 Word-RAM Headline (`PqxdhCorrectAndSecureAbstractδAt
(2 ^ 35) (2 ^ 38)`)**. -/
theorem pqxdhCorrectAndSecureAbstractδAt_35_38_of_leavesTT
    (hCHKi : ∀ S : Setup, KeyIndChainHonestHypsT S)
    (hQCKi : ∀ S : Setup, KeyIndQueryCapHypsT S)
    (hSimKi : ∀ S : Setup, KeyIndSimHoleHypsT S)
    (hCHAu : ∀ S : Setup, AuthChainHonestHypsT S)
    (hQCAu : ∀ S : Setup, AuthQueryCapHypsT S)
    (hSimAu : ∀ S : Setup, AuthSimHoleHypsT S) :
    PqxdhCorrectAndSecureAbstractδAt (2 ^ 35) (2 ^ 38) :=
  pqxdhCorrectAndSecureAbstractδAt_of_form1 (by decide) (by decide)
    (fun S => form1KeyIndForAbstract_35_of_canonPhaseHypsT
      (keyIndCanonExecHypsT_of_leaves (hCHKi S) (hQCKi S) (hSimKi S)).toPhaseHyps)
    (fun S => keyIndTransducerLinks_at S (by decide))
    (fun S => form1Auth1KeyForAbstract_38_of_canonPhaseHypsT
      (authCanonExecHypsT_of_leaves (hCHAu S) (hQCAu S) (hSimAu S)).toPhaseHyps)
    (fun S => authTransducerLinks_at S (by decide))

/-- Legacy Joint T-Chain Top-Level Lemma 1 Word-RAM Headline at `(2 ^ 35, 2 ^ 38)`. -/
theorem pqxdhCorrectAndSecureAbstractδ_of_leavesTT
    (hCHKi : ∀ S : Setup, KeyIndChainHonestHypsT S)
    (hQCKi : ∀ S : Setup, KeyIndQueryCapHypsT S)
    (hSimKi : ∀ S : Setup, KeyIndSimHoleHypsT S)
    (hCHAu : ∀ S : Setup, AuthChainHonestHypsT S)
    (hQCAu : ∀ S : Setup, AuthQueryCapHypsT S)
    (hSimAu : ∀ S : Setup, AuthSimHoleHypsT S) :
    PqxdhCorrectAndSecureAbstractδAt (2 ^ 35) (2 ^ 38) :=
  pqxdhCorrectAndSecureAbstractδAt_35_38_of_leavesTT hCHKi hQCKi hSimKi hCHAu hQCAu hSimAu

/-! ## 4. Concrete Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130`) Headline Witnesses -/

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineT
