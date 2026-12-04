/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSimCloseT
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiChainHonClose
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiQueryCaps
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrHeadline

/-!
# Closed `KeyInd` Word-RAM Headlines & Lemma 1a (`CanonKiHeadlineClosed`)

Untrusted proof module (`std3` axioms only). Combines the unconditional T-arm `sig`/`gdh` closers
(`PqCanonKiChainHonClose`, `CanonKiSimCloseT`, `PqCanonKiQueryCaps`) with the unconditional `shcr`
closers (`PqCanonKiShcrHeadline`) to close all three `KeyInd` leaf bundles (`#1`, `#2`, `#3`,
`#11`, `#12`, `#13`), `Form1KeyIndForAbstract`, and Lemma 1a (`PqxdhKeyIndAbstractδ`) with zero
open hypotheses.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineClosed

open _root_.MainSecurity (OracleRAMTransducer TwoStageRAMTransducer)
open _root_.SignalPqxdh (QueryBudget Setup SetupFits32 gdhPrimQueryBudget gdhQueryBudget
  primQueryBudget)
open _root_.SignalPqxdh.Security (keyIndKindCounts)
open _root_.SignalPqxdh.Security.RAM (gdhWire keyIndGame shcrWire sigWire)
open _root_.SignalPqxdh.Security.Abstract (PqxdhAbstractδ PqxdhAbstractδAt
  PqxdhCorrectAndSecureAbstractδ PqxdhCorrectAndSecureAbstractδAt PqxdhKeyIndAbstractδ
  PqxdhKeyIndAbstractδAt keyIndAdviceBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiFuelsT (KeyIndCanonExecHypsT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT (KeyIndChainHonestHypsT
  KeyIndQueryCapHypsT KeyIndSimHoleHypsT form1KeyIndForAbstract_35_of_leavesT
  form1KeyIndForAbstract_of_leavesT keyIndCanonExecHypsT_of_leaves pqxdhAbstractδAt_35_38_of_leavesT
  pqxdhAbstractδ_of_leavesT pqxdhCorrectAndSecureAbstractδAt_35_38_of_leavesT
  pqxdhCorrectAndSecureAbstractδ_of_leavesT pqxdhKeyIndAbstractδAt_35_of_leavesT
  pqxdhKeyIndAbstractδ_of_leavesT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSimCloseT
  (canonKiSimCloseT_witness_regimeB_w192_n20_q30 keyIndSimHoleHypsT_of_shcr_closed
   kiTGdh_kernelSim1_closed kiTSig_kernelSim1_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (Arm1QueryCap AuthChainHonestHyps
  AuthQueryCapHyps AuthSimHoleHyps)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiChainHonClose (keyIndGdhCHT_closed
  keyIndSigCHT_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiQueryCaps (ki_tGdh_queryCaps_of_kernelSim1
  ki_tSig_queryCaps_of_kernelSim1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (KeyIndBudgetClamped clampBudget
  keyIndAdvOK_of_clampBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT (canonKeyIndHeadlineRedsT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrHeadline (kiShcrCH_closedT
  kiShcrQC_closedT kiShcr_shcr_kernel_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt
  (pqCanonTouchedAt_witness_regimeA_w64_n20_q22 pqCanonWitnessBudgetA pqCanonWitnessBudgetB
   pqCanonWitnessSetup)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (Form1KeyIndForAbstract GdhInHonest
  KeyIndAdvOK RAMRed2ForAbstract RAMRedForAbstract ShcrIn₁Honest ShcrIn₂Honest SigDdhAnsHonest
  SigInHonest UnboundedSide gdhChalPreds keyIndNIO pqChalAnsBudget sigChalPreds)

/-! ## 1. Closed `KeyInd` T-Arm Leaf Bundles (`#1`, `#2`, `#3`, `#11`, `#12`, `#13`) -/

/-- **Unconditional `KeyIndChainHonestHypsT S` closer** (`#1` `sig`, `#2` `gdh`, `#3` `shcr`
`chain_halts` + `honestResp`). -/
theorem keyIndChainHonestHypsT_closed (S : Setup) : KeyIndChainHonestHypsT S where
  sig := keyIndSigCHT_closed S
  gdh := keyIndGdhCHT_closed S
  shcr := kiShcrCH_closedT S

/-- **Unconditional `KeyIndQueryCapHypsT S` closer** (`#1` `sig`, `#2` `gdh`, `#3` `shcr`
`queryCaps`). -/
theorem keyIndQueryCapHypsT_closed (S : Setup) : KeyIndQueryCapHypsT S where
  sig b w n hs _ := ⟨fun pk hpkHon hpkEnc oa hAGB hAdvOK =>
    ki_tSig_queryCaps_of_kernelSim1 S b (by have := hs.1.1; omega)
      (canonKeyIndHeadlineRedsT S b w n).sig
      (fun pk' hpkHon' _ oa' hAGB' hAdvB => kiTSig_kernelSim1_closed hs ⟨⟨oa'⟩, hAdvB⟩ hAGB'.2.2 pk' hpkHon')
      pk hpkHon hpkEnc oa hAGB (keyIndAdvOK_of_clampBudget hAdvOK)⟩
  gdh b w n hs hb := ⟨fun uv huvHon huvEnc oa hAGB hAdvOK =>
    ki_tGdh_queryCaps_of_kernelSim1 S b (by have := hs.1.1; omega)
      (canonKeyIndHeadlineRedsT S b w n).gdh
      (fun ⟨U, V⟩ huvHon' _ oa' hAGB' hAdvB => kiTGdh_kernelSim1_closed hs hb ⟨⟨oa'⟩, hAdvB⟩ hAGB'.2.2 U V huvHon')
      uv huvHon huvEnc oa hAGB (keyIndAdvOK_of_clampBudget hAdvOK)⟩
  shcr := kiShcrQC_closedT S

/-- **Unconditional `KeyIndSimHoleHypsT S` closer** (`#11` `sig`, `#12` `gdh`, `#13` `shcr`
compiled `KernelSim`). -/
theorem keyIndSimHoleHypsT_closed (S : Setup) : KeyIndSimHoleHypsT S :=
  keyIndSimHoleHypsT_of_shcr_closed (kiShcr_shcr_kernel_closed S)

/-- **Unconditional `KeyIndCanonExecHypsT S` bundle** assembled from the three closed T-arm leaf
bundles. -/
def keyIndCanonExecHypsT_closed (S : Setup) : KeyIndCanonExecHypsT S :=
  keyIndCanonExecHypsT_of_leaves
    (keyIndChainHonestHypsT_closed S)
    (keyIndQueryCapHypsT_closed S)
    (keyIndSimHoleHypsT_closed S)

/-! ## 2. Closed `Form1KeyIndForAbstract` & Lemma 1a (`PqxdhKeyIndAbstractδ`) -/

/-- **Unconditional `Form1KeyIndForAbstract (2 ^ 35) S` closer** at tight `D_red = 2 ^ 35`. -/
theorem form1KeyIndForAbstract_35_closed (S : Setup) : Form1KeyIndForAbstract (2 ^ 35) S :=
  form1KeyIndForAbstract_35_of_leavesT
    (keyIndChainHonestHypsT_closed S)
    (keyIndQueryCapHypsT_closed S)
    (keyIndSimHoleHypsT_closed S)

/-- Legacy unconditional `Form1KeyIndForAbstract (2 ^ 35) S` closer. -/
theorem form1KeyIndForAbstract_closed (S : Setup) :
    Form1KeyIndForAbstract (2 ^ 35) S :=
  form1KeyIndForAbstract_of_leavesT
    (keyIndChainHonestHypsT_closed S)
    (keyIndQueryCapHypsT_closed S)
    (keyIndSimHoleHypsT_closed S)

/-- **Unconditional Lemma 1a (`PqxdhKeyIndAbstractδAt (2 ^ 35) S`) closer** at `D_red = 2 ^ 35`. -/
theorem pqxdhKeyIndAbstractδAt_35_closed (S : Setup) : PqxdhKeyIndAbstractδAt (2 ^ 35) S :=
  pqxdhKeyIndAbstractδAt_35_of_leavesT
    (keyIndChainHonestHypsT_closed S)
    (keyIndQueryCapHypsT_closed S)
    (keyIndSimHoleHypsT_closed S)

/-- Legacy unconditional Lemma 1a (`PqxdhKeyIndAbstractδAt (2 ^ 35) S`) closer. -/
theorem pqxdhKeyIndAbstractδ_closed (S : Setup) : PqxdhKeyIndAbstractδAt (2 ^ 35) S :=
  pqxdhKeyIndAbstractδ_of_leavesT
    (keyIndChainHonestHypsT_closed S)
    (keyIndQueryCapHypsT_closed S)
    (keyIndSimHoleHypsT_closed S)

/-! ## 3. Combined Lemma 1 Corollaries Parameterized by `Auth` Alone -/

/-- **Combined Lemma 1 (`PqxdhAbstractδAt (2 ^ 35) (2 ^ 38) S`)** with `KeyInd` discharged
unconditionally. -/
theorem pqxdhAbstractδAt_35_38_of_auth {S : Setup}
    (hCHAu : AuthChainHonestHyps S) (hQCAu : AuthQueryCapHyps S) (hSimAu : AuthSimHoleHyps S) :
    PqxdhAbstractδAt (2 ^ 35) (2 ^ 38) S :=
  pqxdhAbstractδAt_35_38_of_leavesT
    (keyIndChainHonestHypsT_closed S)
    (keyIndQueryCapHypsT_closed S)
    (keyIndSimHoleHypsT_closed S)
    hCHAu hQCAu hSimAu

/-- Legacy combined Lemma 1 at `(2 ^ 35, 2 ^ 38)` with `KeyInd` discharged unconditionally. -/
theorem pqxdhAbstractδ_of_auth {S : Setup}
    (hCHAu : AuthChainHonestHyps S) (hQCAu : AuthQueryCapHyps S) (hSimAu : AuthSimHoleHyps S) :
    PqxdhAbstractδAt (2 ^ 35) (2 ^ 38) S :=
  pqxdhAbstractδ_of_leavesT
    (keyIndChainHonestHypsT_closed S)
    (keyIndQueryCapHypsT_closed S)
    (keyIndSimHoleHypsT_closed S)
    hCHAu hQCAu hSimAu

/-- **Top-level Lemma 1 (`PqxdhCorrectAndSecureAbstractδAt (2 ^ 35) (2 ^ 38)`)** with `KeyInd`
discharged unconditionally. -/
theorem pqxdhCorrectAndSecureAbstractδAt_35_38_of_auth
    (hCHAu : ∀ S : Setup, AuthChainHonestHyps S)
    (hQCAu : ∀ S : Setup, AuthQueryCapHyps S)
    (hSimAu : ∀ S : Setup, AuthSimHoleHyps S) :
    PqxdhCorrectAndSecureAbstractδAt (2 ^ 35) (2 ^ 38) :=
  pqxdhCorrectAndSecureAbstractδAt_35_38_of_leavesT
    keyIndChainHonestHypsT_closed
    keyIndQueryCapHypsT_closed
    keyIndSimHoleHypsT_closed
    hCHAu hQCAu hSimAu

/-- Legacy top-level Lemma 1 at `(2 ^ 35, 2 ^ 38)` with `KeyInd` discharged unconditionally. -/
theorem pqxdhCorrectAndSecureAbstractδ_of_auth
    (hCHAu : ∀ S : Setup, AuthChainHonestHyps S)
    (hQCAu : ∀ S : Setup, AuthQueryCapHyps S)
    (hSimAu : ∀ S : Setup, AuthSimHoleHyps S) :
    PqxdhCorrectAndSecureAbstractδAt (2 ^ 35) (2 ^ 38) :=
  pqxdhCorrectAndSecureAbstractδ_of_leavesT
    keyIndChainHonestHypsT_closed
    keyIndQueryCapHypsT_closed
    keyIndSimHoleHypsT_closed
    hCHAu hQCAu hSimAu

/-! ## 4. Zero-Hypothesis Concrete Witnesses (Regime A `w = 64` & Regime B `w = 192`) -/

/-- **Zero-hypothesis Regime A (`w = 64, n = 2 ^ 20, q_total = 2 ^ 22, q_on = 16`) Lemma 1a &
transducer extraction witness.** -/
theorem canonKiHeadlineClosed_witness_regimeA_w64_n20 :
    ∃ (S : Setup) (b : QueryBudget) (Rsig Rgdh : OracleRAMTransducer)
      (Rshcr : TwoStageRAMTransducer),
      SetupFits32 S ∧
      UnboundedSide S b 64 (2 ^ 20) ∧
      b.q_total = 2 ^ 22 ∧
      b.q_on = 16 ∧
      Form1KeyIndForAbstract (2 ^ 35) S ∧
      Form1KeyIndForAbstract (2 ^ 35) S ∧
      PqxdhKeyIndAbstractδAt (2 ^ 35) S ∧
      PqxdhKeyIndAbstractδAt (2 ^ 35) S ∧
      RAMRedForAbstract (2 ^ 35) S b 64 (2 ^ 20) (keyIndNIO (2 ^ 20)) b.q_ro
        (keyIndKindCounts b) pqChalAnsBudget SigInHonest SigDdhAnsHonest sigChalPreds
        ![2 * min S.N_spk_tot S.N_recv, gdhQueryBudget S b, gdhPrimQueryBudget S b]
        (sigWire (keyIndGame S)) Rsig (KeyIndAdvOK S b) ∧
      RAMRedForAbstract (2 ^ 35) S b 64 (2 ^ 20) (keyIndNIO (2 ^ 20)) b.q_ro
        (keyIndKindCounts b) pqChalAnsBudget GdhInHonest SigDdhAnsHonest gdhChalPreds
        ![gdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
        (gdhWire (keyIndGame S)) Rgdh (KeyIndAdvOK S b) ∧
      RAMRed2ForAbstract (2 ^ 35) S b 64 (2 ^ 20) (keyIndNIO (2 ^ 20)) b.q_ro
        (keyIndKindCounts b) ShcrIn₁Honest ShcrIn₂Honest (primQueryBudget S b)
        (shcrWire (keyIndGame S)) Rshcr (fun _ => True) (KeyIndAdvOK S b) := by
  have hs := pqCanonTouchedAt_witness_regimeA_w64_n20_q22.1
  obtain ⟨Rsig, Rgdh, Rshcr, hSig, hGdh, hShcr, _⟩ :=
    form1KeyIndForAbstract_closed pqCanonWitnessSetup pqCanonWitnessBudgetA 64 (2 ^ 20) hs
  exact ⟨pqCanonWitnessSetup, pqCanonWitnessBudgetA, Rsig, Rgdh, Rshcr, hs.2.2.2.1, hs, rfl, rfl,
    form1KeyIndForAbstract_35_closed _, form1KeyIndForAbstract_closed _,
    pqxdhKeyIndAbstractδAt_35_closed _, pqxdhKeyIndAbstractδ_closed _, hSig, hGdh, hShcr⟩

/-- **Zero-hypothesis Regime B (`w = 192, n = 2 ^ 20, q_total = 2 ^ 30, q_on = 2 ^ 16`) Lemma 1a &
transducer extraction witness.** -/
theorem canonKiHeadlineClosed_witness_regimeB_w192_n20 :
    ∃ (S : Setup) (b : QueryBudget) (Rsig Rgdh : OracleRAMTransducer)
      (Rshcr : TwoStageRAMTransducer),
      SetupFits32 S ∧
      UnboundedSide S b 192 (2 ^ 20) ∧
      b.q_total = 2 ^ 30 ∧
      b.q_on = 2 ^ 16 ∧
      Form1KeyIndForAbstract (2 ^ 35) S ∧
      Form1KeyIndForAbstract (2 ^ 35) S ∧
      PqxdhKeyIndAbstractδAt (2 ^ 35) S ∧
      PqxdhKeyIndAbstractδAt (2 ^ 35) S ∧
      RAMRedForAbstract (2 ^ 35) S b 192 (2 ^ 20) (keyIndNIO (2 ^ 20)) b.q_ro
        (keyIndKindCounts b) pqChalAnsBudget SigInHonest SigDdhAnsHonest sigChalPreds
        ![2 * min S.N_spk_tot S.N_recv, gdhQueryBudget S b, gdhPrimQueryBudget S b]
        (sigWire (keyIndGame S)) Rsig (KeyIndAdvOK S b) ∧
      RAMRedForAbstract (2 ^ 35) S b 192 (2 ^ 20) (keyIndNIO (2 ^ 20)) b.q_ro
        (keyIndKindCounts b) pqChalAnsBudget GdhInHonest SigDdhAnsHonest gdhChalPreds
        ![gdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
        (gdhWire (keyIndGame S)) Rgdh (KeyIndAdvOK S b) ∧
      RAMRed2ForAbstract (2 ^ 35) S b 192 (2 ^ 20) (keyIndNIO (2 ^ 20)) b.q_ro
        (keyIndKindCounts b) ShcrIn₁Honest ShcrIn₂Honest (primQueryBudget S b)
        (shcrWire (keyIndGame S)) Rshcr (fun _ => True) (KeyIndAdvOK S b) := by
  have hs := canonKiSimCloseT_witness_regimeB_w192_n20_q30.1
  obtain ⟨Rsig, Rgdh, Rshcr, hSig, hGdh, hShcr, _⟩ :=
    form1KeyIndForAbstract_closed pqCanonWitnessSetup pqCanonWitnessBudgetB 192 (2 ^ 20) hs
  exact ⟨pqCanonWitnessSetup, pqCanonWitnessBudgetB, Rsig, Rgdh, Rshcr, hs.2.2.2.1, hs, rfl, rfl,
    form1KeyIndForAbstract_35_closed _, form1KeyIndForAbstract_closed _,
    pqxdhKeyIndAbstractδAt_35_closed _, pqxdhKeyIndAbstractδ_closed _, hSig, hGdh, hShcr⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineClosed
