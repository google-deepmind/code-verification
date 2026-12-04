/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiFuelsT  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves  -- proof-setup: allow-public-import

/-!
# Truncating `KeyInd` PQXDH Lemma 1 Word-RAM Headline Assembly (`CanonKiHeadlineT`)

Untrusted, proofs only. Parallel T-arm counterpart of `PqCanonHeadline` (plus per-phase
`KeyIndExecLeavesT` / `KiT{Sig,Gdh}PhaseFacts` bridges matching `PqCanonKeyIndExec` and
`PqCanonKeyIndArmLeaves`), routing `KeyInd.sig` and `KeyInd.gdh` through `CanonKiTrunc.canonKiTruncR`
(`canonKiTSigR`, `canonKiTGdhR`) while reusing `KeyInd.shcr` and all 7 `Auth` arms
(`AuthChainHonestHyps`, `AuthQueryCapHyps`, `AuthSimHoleHyps`) verbatim with zero edits to
`PqCanonHeadline.lean`:

* Per-query dynamic cost multiplier (`CanonKiTrunc.canonKiTruncC_costAtS_le`,
  `CanonKiCompInst.K_ki_le_L5`): **`K_ki = 58 ≤ 232 = L5 budget (mult 8120), 4×`**
  (`35 * 58 = 2030 ≤ 8120 = 35 * 232`, `4×` slack).
* Identical conclusions (`Form1KeyIndForAbstract`, `PqxdhKeyIndAbstractδ{At,}`, `PqxdhAbstractδ{At,}`,
  `PqxdhCorrectAndSecureAbstractδ{At,}`) and identical premise structure to `PqCanonHeadline`, with
  only the 3 `KeyInd` leaf bundles swapped to their T-arm counterparts
  (`KeyIndChainHonestHypsT`, `KeyIndQueryCapHypsT`, `KeyIndSimHoleHypsT`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT

open OracleSpec
open _root_.MainSecurity (AllGameQueriesFit Fits RAMWordWindow wordsFor)
open _root_.ReductionDsl (pqAtomicSig pqKeyIndCodec)
open _root_.SignalPqxdh (BoundedAdv KeyIndAdversary KeyIndQuery QueryBudget Setup
  gdhPrimQueryBudget gdhQueryBudget primQueryBudget)
open _root_.SignalPqxdh.Security (keyIndKindCounts keyIndQueryKind)
open _root_.SignalPqxdh.Security.RAM (gdhWire keyIndGame shcrWire sigWire)
open _root_.SignalPqxdh.Security.Abstract (PqxdhAbstractδ PqxdhAbstractδAt
  PqxdhCorrectAndSecureAbstractδ PqxdhCorrectAndSecureAbstractδAt PqxdhKeyIndAbstractδ
  PqxdhKeyIndAbstractδAt authAdviceBudget keyIndAdviceBudget)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (fgKeyInd1KeyGapDhKindAtomicProgH sigKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly (KeyIndReds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (gdhKH_toAuth_inRange
  sigKH_toAuth_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst (CanonKeyIndKernelSimHT
  canonKiTGdhR canonKiTSigR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiFuelsT (KeyIndCanonExecHypsT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT (KeyIndCompileSimHolesPqMFT canonKiTGdhNatRCG canonKiTSigNatRCG form1KeyIndForAbstract_35_of_canonPhaseHypsT form1KeyIndForAbstract_of_canonPhaseHypsT keyIndPqMFRedsT keyIndPqMFRedsTOf keyIndPqMFRedsT_of_ge64 pqxdhAbstractδAt_35_38_of_canonPhaseHypsT pqxdhAbstractδ_of_canonPhaseHypsT pqxdhCorrectAndSecureAbstractδAt_35_38_of_canonPhaseHypsT pqxdhCorrectAndSecureAbstractδ_of_canonPhaseHypsT pqxdhKeyIndAbstractδAt_35_of_canonPhaseHypsT pqxdhKeyIndAbstractδ_of_canonPhaseHypsT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (canonKiTruncC canonKiTruncC_costAtS_le
  canonKiTruncR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles (Arm1HonestFacts Arm1PhaseFacts
  Arm1RunFacts)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (costAtS_reSampC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (Arm1ChainHonest Arm1QueryCap
  Arm2ChainHonest Arm2QueryCap AuthChainHonestHyps AuthQueryCapHyps AuthSimHoleHyps armSplitNumsOf1
  authCanonExecHyps_of_leaves canonKeyIndHeadlineFuels canonKeyIndHeadlineReds
  canonKeyIndHeadlineReds_of_ge64 canonKeyIndSplitNums canonKeyIndSplitOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ kiSdWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (Arm1HonestLeaves Arm1PhaseLeaves
  Arm2HonestLeaves Arm2PhaseLeaves arm1ChainHonest_of_leaves arm2ChainHonest_of_leaves)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (KeyIndBudgetClamped clampBudget
  pqCanonQFix pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts
  (fgKeyInd1KeyGapDhKindAtomicProgH_splitCert sigKeyInd1KeyKindAtomicProgH_splitCert)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auSigDdhCapG auSigDdhCapG_le
  pqECNatAuthSigDdhG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (Form1KeyIndForAbstract GdhInHonest
  ShcrIn₁Honest ShcrIn₂Honest SigDdhAnsHonest SigInHonest UnboundedSide authNIO gdhChalPreds
  keyIndNIO pqChalAnsBudget sigChalPreds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqSigDdhToAuthR)
open Computational.Proofs.WordRAM.Link.PqxdhLinksClosed (authTransducerLinks authTransducerLinks_at
  keyIndTransducerLinks keyIndTransducerLinks_at)

/-! ## 1. Canonical Truncating `KeyInd` Headline Reductions & Per-Kind `35 * costAtS` Bounds -/

/-- Canonical truncating macro-free `KeyIndReds` at `canonKeyIndHeadlineFuels`. -/
@[expose] def canonKeyIndHeadlineRedsT (S : Setup) (b : QueryBudget) (w n : ℕ) : KeyIndReds :=
  keyIndPqMFRedsT S (fun b' _ n' => canonKeyIndHeadlineFuels S b' n') b w n

theorem canonKeyIndHeadlineRedsT_of_ge64 (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) :
    canonKeyIndHeadlineRedsT S b w n =
      keyIndPqMFRedsTOf S b hw n (canonKeyIndHeadlineFuels S b n) :=
  keyIndPqMFRedsT_of_ge64 S (fun b' _ n' => canonKeyIndHeadlineFuels S b' n') b hw n

/-- `shcr` on `canonKeyIndHeadlineRedsT` equals `canonKeyIndHeadlineReds` at `64 ≤ w`. -/
theorem canonKeyIndHeadlineRedsT_shcr_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) :
    (canonKeyIndHeadlineRedsT S b w n).shcr = (canonKeyIndHeadlineReds S b w n).shcr := by
  rw [canonKeyIndHeadlineRedsT_of_ge64 S b hw n, canonKeyIndHeadlineReds_of_ge64 S b hw n]; rfl

/-! ## 2. Orthogonal T-Arm `KeyInd` Leaf Bundles & Per-Phase `KeyIndExecLeavesT` Bridges -/

/-- T-arm `KeyInd` `chain_halts` + `honestResp` leaf bundle on `canonKeyIndHeadlineRedsT`. -/
structure KeyIndChainHonestHypsT (S : Setup) : Prop where
  sig : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    Arm1ChainHonest S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) pqChalAnsBudget
      SigInHonest SigDdhAnsHonest (sigWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).sig
  gdh : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    Arm1ChainHonest S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) pqChalAnsBudget
      GdhInHonest SigDdhAnsHonest (gdhWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).gdh
  shcr : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    Arm2ChainHonest S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) ShcrIn₁Honest
      ShcrIn₂Honest (shcrWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).shcr

/-- T-arm `KeyInd` `queryCaps` leaf bundle on `canonKeyIndHeadlineRedsT`. -/
structure KeyIndQueryCapHypsT (S : Setup) : Prop where
  sig : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    Arm1QueryCap b w n (keyIndNIO n) (keyIndKindCounts b) pqChalAnsBudget SigInHonest sigChalPreds
      ![2 * min S.N_spk_tot S.N_recv, gdhQueryBudget S b, gdhPrimQueryBudget S b]
      (sigWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).sig
      (UnboundedAssembly.KeyIndAdvOK S (clampBudget b))
  gdh : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    Arm1QueryCap b w n (keyIndNIO n) (keyIndKindCounts b) pqChalAnsBudget GdhInHonest gdhChalPreds
      ![gdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
      (gdhWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).gdh
      (UnboundedAssembly.KeyIndAdvOK S (clampBudget b))
  shcr : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    Arm2QueryCap b w n (keyIndNIO n) (keyIndKindCounts b) (primQueryBudget S b)
      (shcrWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).shcr
      (UnboundedAssembly.KeyIndAdvOK S (clampBudget b))

/-- T-arm `KeyInd` compiled simulation leaf bundle on `canonKeyIndHeadlineRedsT`. -/
structure KeyIndSimHoleHypsT (S : Setup) where
  kernel_sim : ∀ b w n (hs : UnboundedSide S b w n), KeyIndBudgetClamped b →
    ∀ (A : BoundedAdv (KeyIndAdversary S) b),
    AllGameQueriesFit n A.1.run →
    CanonKeyIndKernelSimHT S b w keyIndAnsCap (by have := hs.1.1; omega)
      (canonKeyIndHeadlineRedsT S b w n) A

/-- Bundled phase facts for truncating `KeyInd.sig` (`canonKiTSigR`). -/
abbrev KiTSigPhaseFacts (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ)
    (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (A : AnsPred (kiSdJ w (by omega))) : Type :=
  letI := (kiSdWS w (by omega)).domCodec
  letI := (kiSdWS w (by omega)).pairCodec
  Arm1PhaseFacts b w n (keyIndNIO n) (keyIndKindCounts b) (sigWire (keyIndGame S))
    (wireBridgeT (kiSdJ w (by omega))) 35 enc A (pqEMF w)
    (pqECNatAuthSigDdhG w (by omega) (2 ^ 15))
    (canonKiTSigR S b w (by omega)) (canonKiTSigNatRCG S b hw n (canonKeyIndHeadlineFuels S b n))
    (canonKeyIndHeadlineFuels S b n).sigKs

@[expose] noncomputable def keyIndTSigPhaseLeaves (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw : 64 ≤ w) (n : ℕ) {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool}
    {A : AnsPred (kiSdJ w (by omega))} {qI qF : ℕ} {qK : Fin 2 → ℕ}
    (P : KiTSigPhaseFacts S b hw n enc A)
    (R : letI := (kiSdWS w (by omega)).domCodec
      letI := (kiSdWS w (by omega)).pairCodec
      Arm1RunFacts S P b.q_ro qI qK qF pqChalAnsBudget (kiSdWS w (by omega)).wireIso) :
    Arm1PhaseLeaves S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) qI qK qF pqChalAnsBudget
      (sigWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).sig := by
  rw [canonKeyIndHeadlineRedsT_of_ge64 S b hw n]
  letI := (kiSdWS w (by omega)).domCodec
  letI := (kiSdWS w (by omega)).pairCodec
  exact P.toPhaseLeaves R

@[expose] noncomputable def keyIndTSigHonestLeaves (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw : 64 ≤ w) (n : ℕ) {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool}
    {A : AnsPred (kiSdJ w (by omega))} (P : KiTSigPhaseFacts S b hw n enc A)
    (H : letI := (kiSdWS w (by omega)).domCodec
      letI := (kiSdWS w (by omega)).pairCodec
      Arm1HonestFacts P SigInHonest SigDdhAnsHonest (kiSdWS w (by omega)).wireIso) :
    Arm1HonestLeaves b w n (keyIndKindCounts b) SigInHonest SigDdhAnsHonest
      (sigWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).sig := by
  rw [canonKeyIndHeadlineRedsT_of_ge64 S b hw n]
  letI := (kiSdWS w (by omega)).domCodec
  letI := (kiSdWS w (by omega)).pairCodec
  exact P.toHonestLeaves H

/-- Bundled phase facts for truncating `KeyInd.gdh` (`canonKiTGdhR`). -/
abbrev KiTGdhPhaseFacts (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ)
    (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (A : AnsPred (kiSdJ w (by omega))) : Type :=
  letI := (kiSdWS w (by omega)).domCodec
  letI := (kiSdWS w (by omega)).pairCodec
  Arm1PhaseFacts b w n (keyIndNIO n) (keyIndKindCounts b) (gdhWire (keyIndGame S))
    (wireBridgeT (kiSdJ w (by omega))) 35 enc A (pqEMF w)
    (pqECNatAuthSigDdhG w (by omega) (2 ^ 15))
    (canonKiTGdhR S b w (by omega)) (canonKiTGdhNatRCG S b hw n (canonKeyIndHeadlineFuels S b n))
    (canonKeyIndHeadlineFuels S b n).gdhKs

@[expose] noncomputable def keyIndTGdhPhaseLeaves (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw : 64 ≤ w) (n : ℕ) {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool}
    {A : AnsPred (kiSdJ w (by omega))} {qI qF : ℕ} {qK : Fin 2 → ℕ}
    (P : KiTGdhPhaseFacts S b hw n enc A)
    (R : letI := (kiSdWS w (by omega)).domCodec
      letI := (kiSdWS w (by omega)).pairCodec
      Arm1RunFacts S P b.q_ro qI qK qF pqChalAnsBudget (kiSdWS w (by omega)).wireIso) :
    Arm1PhaseLeaves S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) qI qK qF pqChalAnsBudget
      (gdhWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).gdh := by
  rw [canonKeyIndHeadlineRedsT_of_ge64 S b hw n]
  letI := (kiSdWS w (by omega)).domCodec
  letI := (kiSdWS w (by omega)).pairCodec
  exact P.toPhaseLeaves R

@[expose] noncomputable def keyIndTGdhHonestLeaves (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw : 64 ≤ w) (n : ℕ) {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool}
    {A : AnsPred (kiSdJ w (by omega))} (P : KiTGdhPhaseFacts S b hw n enc A)
    (H : letI := (kiSdWS w (by omega)).domCodec
      letI := (kiSdWS w (by omega)).pairCodec
      Arm1HonestFacts P GdhInHonest SigDdhAnsHonest (kiSdWS w (by omega)).wireIso) :
    Arm1HonestLeaves b w n (keyIndKindCounts b) GdhInHonest SigDdhAnsHonest
      (gdhWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).gdh := by
  rw [canonKeyIndHeadlineRedsT_of_ge64 S b hw n]
  letI := (kiSdWS w (by omega)).domCodec
  letI := (kiSdWS w (by omega)).pairCodec
  exact P.toHonestLeaves H

/-- Per-phase execution leaves for the 3 `KeyInd` arms on `canonKeyIndHeadlineRedsT`
(parallel to `PqCanonKeyIndExec.KeyIndExecLeaves`; `shcr` / `shcrH` match `canonKeyIndHeadlineReds`
definitionally via `canonKeyIndHeadlineRedsT_shcr_eq`). -/
structure KeyIndExecLeavesT (S : Setup) where
  sig : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    Arm1PhaseLeaves S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) (pqCanonQFix S b b.q_ro)
      (pqCanonQKind S b b.q_ro) (pqCanonQFix S b b.q_ro) pqChalAnsBudget
      (sigWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).sig
  sigH : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    Arm1HonestLeaves b w n (keyIndKindCounts b) SigInHonest SigDdhAnsHonest
      (sigWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).sig
  gdh : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    Arm1PhaseLeaves S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) (pqCanonQFix S b b.q_ro)
      (pqCanonQKind S b b.q_ro) (pqCanonQFix S b b.q_ro) pqChalAnsBudget
      (gdhWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).gdh
  gdhH : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    Arm1HonestLeaves b w n (keyIndKindCounts b) GdhInHonest SigDdhAnsHonest
      (gdhWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).gdh
  shcr : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    Arm2PhaseLeaves S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) (pqCanonQFix S b b.q_ro)
      (pqCanonQFix S b b.q_ro) (pqCanonQFix S b b.q_ro) (pqCanonQFix S b b.q_ro)
      (pqCanonQKind S b b.q_ro) (pqCanonQKind S b b.q_ro)
      (shcrWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).shcr (fun _ => True)
  shcrH : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    Arm2HonestLeaves b w n (keyIndKindCounts b) ShcrIn₁Honest ShcrIn₂Honest
      (shcrWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).shcr (fun _ => True)

/-- Assembles `KeyIndCanonExecHypsT S` from `(KeyIndChainHonestHypsT, KeyIndQueryCapHypsT,
KeyIndSimHoleHypsT)` and unconditional `canonKeyIndSplitOK`. -/
def keyIndCanonExecHypsT_of_leaves {S : Setup}
    (hCH : KeyIndChainHonestHypsT S) (hQC : KeyIndQueryCapHypsT S) (hSim : KeyIndSimHoleHypsT S) :
    KeyIndCanonExecHypsT S where
  splits := canonKeyIndSplitNums S
  splits_ok := canonKeyIndSplitOK S
  sig_exec b w n hs hb :=
    ⟨(hCH.sig b w n hs hb).chain_halts, (hCH.sig b w n hs hb).honestResp,
      (hQC.sig b w n hs hb).queryCaps⟩
  gdh_exec b w n hs hb :=
    ⟨(hCH.gdh b w n hs hb).chain_halts, (hCH.gdh b w n hs hb).honestResp,
      (hQC.gdh b w n hs hb).queryCaps⟩
  shcr_exec b w n hs hb :=
    ⟨(hCH.shcr b w n hs hb).chain_halts, (hCH.shcr b w n hs hb).honestResp,
      (hQC.shcr b w n hs hb).queryCaps⟩
  kernel_sim := hSim.kernel_sim

/-! ## 3. Fully Wired T-Arm Lemma 1 Word-RAM Headlines (`PqxdhLinksClosed` + `SplitOK` Closed) -/

/-- `Form1KeyIndForAbstract (2 ^ 35) S` from the 3 T-arm `KeyInd` leaf bundles. -/
theorem form1KeyIndForAbstract_35_of_leavesT {S : Setup}
    (hCH : KeyIndChainHonestHypsT S) (hQC : KeyIndQueryCapHypsT S) (hSim : KeyIndSimHoleHypsT S) :
    Form1KeyIndForAbstract (2 ^ 35) S :=
  form1KeyIndForAbstract_35_of_canonPhaseHypsT
    (keyIndCanonExecHypsT_of_leaves hCH hQC hSim).toPhaseHyps

/-- Legacy `Form1KeyIndForAbstract (2 ^ 35) S` from the 3 T-arm `KeyInd` leaf bundles. -/
theorem form1KeyIndForAbstract_of_leavesT {S : Setup}
    (hCH : KeyIndChainHonestHypsT S) (hQC : KeyIndQueryCapHypsT S) (hSim : KeyIndSimHoleHypsT S) :
    Form1KeyIndForAbstract (2 ^ 35) S :=
  form1KeyIndForAbstract_of_canonPhaseHypsT
    (keyIndCanonExecHypsT_of_leaves hCH hQC hSim).toPhaseHyps

/-- **Lemma 1a (`KeyInd` Word-RAM Security) at `D_red = 2 ^ 35`** via T-arm `KeyInd` leaves. -/
theorem pqxdhKeyIndAbstractδAt_35_of_leavesT {S : Setup}
    (hCH : KeyIndChainHonestHypsT S) (hQC : KeyIndQueryCapHypsT S) (hSim : KeyIndSimHoleHypsT S) :
    PqxdhKeyIndAbstractδAt (2 ^ 35) S :=
  pqxdhKeyIndAbstractδAt_35_of_canonPhaseHypsT
    (keyIndCanonExecHypsT_of_leaves hCH hQC hSim).toPhaseHyps
    (keyIndTransducerLinks_at S (by decide))

/-- Legacy Lemma 1a (`KeyInd` Word-RAM Security) at `2 ^ 35` via T-arm `KeyInd` leaves. -/
theorem pqxdhKeyIndAbstractδ_of_leavesT {S : Setup}
    (hCH : KeyIndChainHonestHypsT S) (hQC : KeyIndQueryCapHypsT S) (hSim : KeyIndSimHoleHypsT S) :
    PqxdhKeyIndAbstractδAt (2 ^ 35) S :=
  pqxdhKeyIndAbstractδ_of_canonPhaseHypsT
    (keyIndCanonExecHypsT_of_leaves hCH hQC hSim).toPhaseHyps
    (keyIndTransducerLinks_at S (by decide))

/-- **Combined Lemma 1 Word-RAM Security (`PqxdhAbstractδAt (2 ^ 35) (2 ^ 38) S`)**. -/
theorem pqxdhAbstractδAt_35_38_of_leavesT {S : Setup}
    (hCHKi : KeyIndChainHonestHypsT S) (hQCKi : KeyIndQueryCapHypsT S) (hSimKi : KeyIndSimHoleHypsT S)
    (hCHAu : AuthChainHonestHyps S) (hQCAu : AuthQueryCapHyps S) (hSimAu : AuthSimHoleHyps S) :
    PqxdhAbstractδAt (2 ^ 35) (2 ^ 38) S :=
  pqxdhAbstractδAt_35_38_of_canonPhaseHypsT
    (keyIndCanonExecHypsT_of_leaves hCHKi hQCKi hSimKi).toPhaseHyps
    (keyIndTransducerLinks_at S (by decide))
    (authCanonExecHyps_of_leaves hCHAu hQCAu hSimAu).toPhaseHyps
    (authTransducerLinks_at S (by decide))

/-- Legacy combined Lemma 1 Word-RAM Security at `(2 ^ 35, 2 ^ 38)`. -/
theorem pqxdhAbstractδ_of_leavesT {S : Setup}
    (hCHKi : KeyIndChainHonestHypsT S) (hQCKi : KeyIndQueryCapHypsT S) (hSimKi : KeyIndSimHoleHypsT S)
    (hCHAu : AuthChainHonestHyps S) (hQCAu : AuthQueryCapHyps S) (hSimAu : AuthSimHoleHyps S) :
    PqxdhAbstractδAt (2 ^ 35) (2 ^ 38) S :=
  pqxdhAbstractδ_of_canonPhaseHypsT
    (keyIndCanonExecHypsT_of_leaves hCHKi hQCKi hSimKi).toPhaseHyps
    (keyIndTransducerLinks_at S (by decide))
    (authCanonExecHyps_of_leaves hCHAu hQCAu hSimAu).toPhaseHyps
    (authTransducerLinks_at S (by decide))

/-- **Top-level Lemma 1 Word-RAM Headline (`PqxdhCorrectAndSecureAbstractδAt (2 ^ 35) (2 ^ 38)`)**. -/
theorem pqxdhCorrectAndSecureAbstractδAt_35_38_of_leavesT
    (hCHKi : ∀ S : Setup, KeyIndChainHonestHypsT S)
    (hQCKi : ∀ S : Setup, KeyIndQueryCapHypsT S)
    (hSimKi : ∀ S : Setup, KeyIndSimHoleHypsT S)
    (hCHAu : ∀ S : Setup, AuthChainHonestHyps S)
    (hQCAu : ∀ S : Setup, AuthQueryCapHyps S)
    (hSimAu : ∀ S : Setup, AuthSimHoleHyps S) :
    PqxdhCorrectAndSecureAbstractδAt (2 ^ 35) (2 ^ 38) :=
  pqxdhCorrectAndSecureAbstractδAt_35_38_of_canonPhaseHypsT
    (fun S => (keyIndCanonExecHypsT_of_leaves (hCHKi S) (hQCKi S) (hSimKi S)).toPhaseHyps)
    (fun S => keyIndTransducerLinks_at S (by decide))
    (fun S => (authCanonExecHyps_of_leaves (hCHAu S) (hQCAu S) (hSimAu S)).toPhaseHyps)
    (fun S => authTransducerLinks_at S (by decide))

/-- Legacy top-level Lemma 1 Word-RAM Headline at `(2 ^ 35, 2 ^ 38)`. -/
theorem pqxdhCorrectAndSecureAbstractδ_of_leavesT
    (hCHKi : ∀ S : Setup, KeyIndChainHonestHypsT S)
    (hQCKi : ∀ S : Setup, KeyIndQueryCapHypsT S)
    (hSimKi : ∀ S : Setup, KeyIndSimHoleHypsT S)
    (hCHAu : ∀ S : Setup, AuthChainHonestHyps S)
    (hQCAu : ∀ S : Setup, AuthQueryCapHyps S)
    (hSimAu : ∀ S : Setup, AuthSimHoleHyps S) :
    PqxdhCorrectAndSecureAbstractδAt (2 ^ 35) (2 ^ 38) :=
  pqxdhCorrectAndSecureAbstractδ_of_canonPhaseHypsT
    (fun S => (keyIndCanonExecHypsT_of_leaves (hCHKi S) (hQCKi S) (hSimKi S)).toPhaseHyps)
    (fun S => keyIndTransducerLinks_at S (by decide))
    (fun S => (authCanonExecHyps_of_leaves (hCHAu S) (hQCAu S) (hSimAu S)).toPhaseHyps)
    (fun S => authTransducerLinks_at S (by decide))

/-! ## 4. Machine-Checked Regime A (`w = 64, n = 2 ^ 20, q_total = 2 ^ 24`) & Regime B (`w = 192, n = 2 ^ 130`) Witnesses -/

/-- **Regime A (`w = 64, n = 2 ^ 20, q_total = 2 ^ 24`)** `Fits 64` & `K_ki = 58 ≤ 232` (`4×`,
`mult = 8120`) satisfiability witness across `keyIndNIO`, `auSigDdhCapG (2 ^ 15)`, `FB`, `HB`,
`xOn` at `q_total = 2 ^ 24`, and uniform `gdhXF` up to `mOn = 2 ^ 16, mOff = 2 ^ 20` (higher
`q_total ≤ 2 ^ 24` on `finish` uses TCH `NatInvAt` / `NatWidthAt` in `PqCanonTouchedAt`). -/
example : RAMWordWindow 64 ∧
    (58 : ℕ) ≤ 232 ∧ 4 * 58 ≤ 232 ∧ 35 * 58 ≤ 8120 ∧
    Fits 64 keyIndAnsCap ∧ Fits 64 authAnsCap ∧
    (∀ g, Fits 64 (auSigDdhCapG (2 ^ 15) g)) ∧
    Fits 64 (keyIndNIO (2 ^ 20)) ∧
    Fits 64 (wordsFor 64 (keyIndNIO (2 ^ 20)) + 2 + 3 + 2000000) ∧
    Fits 64 (4000000000 * (2 ^ 24 + 1) + 150 * (2 ^ 20 + 1)) ∧
    Fits 64 (1000000000 + 500000000 * (2 ^ 16 * (2 ^ 16 + 1)) + 50000000 * 2 ^ 20) :=
  ⟨⟨by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide,
   fun g => Computational.Proofs.WordRAM.Compile.Phase.fits_mono
     (auSigDdhCapG_le (by decide) g) (by decide),
   by decide, by decide, by decide, by decide⟩

/-- **Regime B (`w = 192, n = 2 ^ 130`)** `Fits 192` & `K_ki = 58 ≤ 232` (`4×`, `mult = 8120`)
satisfiability witness across `keyIndNIO`, `auSigDdhCapG (2 ^ 15)`, `xOn`, `sigXF`, `gdhXF`, `FB`,
and `HB` (up to `mOn = 2 ^ 64, mOff = 2 ^ 128`). -/
example : RAMWordWindow 192 ∧
    (58 : ℕ) ≤ 232 ∧ 4 * 58 ≤ 232 ∧ 35 * 58 ≤ 8120 ∧
    Fits 192 keyIndAnsCap ∧ Fits 192 authAnsCap ∧
    (∀ g, Fits 192 (auSigDdhCapG (2 ^ 15) g)) ∧
    Fits 192 (keyIndNIO (2 ^ 130)) ∧
    Fits 192 (wordsFor 192 (keyIndNIO (2 ^ 130)) + 2 + 3 + 2000000) ∧
    Fits 192 (4000000000 * (2 ^ 128 + 1) + 150 * (2 ^ 130 + 1)) ∧
    Fits 192 (1000000000 + 500000000 * (2 ^ 64 * (2 ^ 64 + 1)) + 50000000 * 2 ^ 128) :=
  ⟨⟨by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide,
   fun g => Computational.Proofs.WordRAM.Compile.Phase.fits_mono
     (auSigDdhCapG_le (by decide) g) (by decide),
   by decide, by decide, by decide, by decide⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT
