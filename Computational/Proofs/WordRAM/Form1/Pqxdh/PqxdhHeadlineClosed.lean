/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineClosed  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.PqMFTightHeadline
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineClosed
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaFlip
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaSimClose
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntClosed
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrSim

/-!
# Unconditional Zero-Hypothesis PQXDH Lemma 1 Word-RAM Headline Closer (`PqxdhHeadlineClosed`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

Combines:
1. **`CanonAuHeadlineClosed`** (all 6 non-CPA `Auth` arms + `CanonKiHeadlineClosed` `KeyInd` arms
   + `PqCanonAuthTQueryCaps` free `AuthCpaQC`),
2. **`PqCanonAuthCpaFlip`** (`#9` `authCpaCH : ∀ S : Setup, AuthCpaCH S`), and
3. **`PqCanonAuthCpaSimClose`** (`#19` `auCpa_kernel_closed`)

to close **all `55 / 55` PQXDH Lemma 1 (`KeyInd` + `Auth`) Word-RAM leaves unconditionally** with
**zero open hypotheses**, exporting:
- `authChainHonestHypsT_closed (S : Setup) : AuthChainHonestHypsT S`
- `authSimHoleHypsT_closed (S : Setup) : AuthSimHoleHypsT S`
- `authQueryCapHypsT_closed (S : Setup) : AuthQueryCapHypsT S`
- `form1Auth1KeyForAbstract_38_closed` & `form1Auth1KeyForAbstract_closed`
- `pqxdhAuth1KeyAbstractδAt_38_closed` & `pqxdhAuth1KeyAbstractδ_closed` (Lemma 1b)
- `pqxdhAbstractδAt_35_38_closed` & `pqxdhAbstractδ_closed`
- `pqxdhCorrectAndSecureAbstractδAt_35_38_closed : PqxdhCorrectAndSecureAbstractδAt (2 ^ 35) (2 ^ 38)`
- `pqxdhCorrectAndSecureAbstractδ_closed : PqxdhCorrectAndSecureAbstractδ` (Lemma 1)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqxdhHeadlineClosed

open _root_.MainSecurity (AllGameQueriesFit RAMWidthOK ramWireMax)
open _root_.SignalPqxdh (AuthAdversary BoundedAdv QueryBudget Setup SetupFits32)
open _root_.SignalPqxdh.Security.RAM (authGame cpaWire intWire)
open _root_.SignalPqxdh.Security.Abstract (PqxdhAbstractδ PqxdhAbstractδAt PqxdhAuth1KeyAbstractδ
  PqxdhAuth1KeyAbstractδAt PqxdhCorrectAndSecureAbstractδ PqxdhCorrectAndSecureAbstractδAt
  PqxdhKeyIndAbstractδ PqxdhKeyIndAbstractδAt authAdviceBudget)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (aeadCpa1KeyKindProgH prfHmac1KeyKindProgH)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Compile.PqMFTightHeadline
  (pqxdhAbstractδAt_27_30_closed pqxdhAuth1KeyAbstractδAt_30_closed
   pqxdhCorrectAndSecureAbstractδAt_27_30_closed pqxdhKeyIndAbstractδAt_27_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineClosed (AuCpaKernelSimClosed
  authChainHonestHypsT_of_cpaCH authQueryCapHypsT_of_cpaKernel authSimHoleHypsT_of_cpaKernel
  form1Auth1KeyForAbstract_38_of_cpa pqxdhAbstractδAt_35_38_of_cpa
  pqxdhAuth1KeyAbstractδAt_38_of_cpa pqxdhCorrectAndSecureAbstractδAt_35_38_of_cpa)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineT (AuthChainHonestHypsT
  AuthQueryCapHypsT AuthSimHoleHypsT canonAuthHeadlineRedsT canonAuthHeadlineRedsT_int_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimR2 canonPrfHmacR
  pqAuthPrimWireSecW pqPrfHmacWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineClosed
  (pqxdhKeyIndAbstractδAt_35_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (KernelSim2Q)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaFlip (authCpaCH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaSimClose (auCpa_kernel_closed
  pqCanonAuthCpa_sim_witness_regimeB_w192_n130)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntClosed
  (pqCanonAuthInt_closed_witness_regimeA_w64_n20 pqCanonAuthInt_closed_witness_regimeB_w192_n130
   realQueryAuthAdv realQueryAuthAdv_bounded realQueryAuthAdv_fit_witness)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim (pqCanonWitnessBudgetA_q24)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrSim (auSimWitnessAdvB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (AuthCpaCH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (pqCanonWitnessBudgetB
  pqCanonWitnessSetup)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auPrfHmacCapG nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (Form1Auth1KeyForAbstract
  UnboundedAuthSide authNIO pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge pqPrfHmacAnsBridge)

/-! ## §1. Unconditional `Auth` Leaf Bundles (`#4`–`#10`, `#14`–`#20` — `0` Open Hypotheses) -/

/-- **Unconditional `#9` `AuthCpaCH S` closer** re-exported from `PqCanonAuthCpaFlip`. -/
theorem authCpaCH_closed (S : Setup) : AuthCpaCH S :=
  authCpaCH S

/-- **Unconditional `#19` `AuCpaKernelSimClosed S` closer** from `PqCanonAuthCpaSimClose`. -/
theorem auCpaKernelSimClosed_holds (S : Setup) : AuCpaKernelSimClosed S :=
  fun b _ _ hs A hFit => auCpa_kernel_closed S b hs A hFit

/-- **Unconditional `AuthChainHonestHypsT S` closer** (`7 / 7` arms, `0` hypotheses). -/
theorem authChainHonestHypsT_closed (S : Setup) : AuthChainHonestHypsT S :=
  authChainHonestHypsT_of_cpaCH S (authCpaCH S)

/-- **Unconditional `AuthSimHoleHypsT S` closer** (`7 / 7` arms, `0` hypotheses). -/
theorem authSimHoleHypsT_closed (S : Setup) : AuthSimHoleHypsT S :=
  authSimHoleHypsT_of_cpaKernel S (auCpaKernelSimClosed_holds S)

/-- **Unconditional `AuthQueryCapHypsT S` closer** (`7 / 7` arms including free `AuthCpaQC S`,
`0` hypotheses). -/
theorem authQueryCapHypsT_closed (S : Setup) : AuthQueryCapHypsT S :=
  authQueryCapHypsT_of_cpaKernel S (auCpaKernelSimClosed_holds S)

/-! ## §2. Unconditional `Form1Auth1KeyForAbstract`, Lemma 1b, & Full Lemma 1 (`0` Hypotheses) -/

/-- **Unconditional `Form1Auth1KeyForAbstract (2 ^ 38) S` closer** (legacy `2 ^ 38` budget). -/
theorem form1Auth1KeyForAbstract_38_closed (S : Setup) : Form1Auth1KeyForAbstract (2 ^ 38) S :=
  form1Auth1KeyForAbstract_38_of_cpa S (authCpaCH S) (auCpaKernelSimClosed_holds S)

/-- **Unconditional Lemma 1a (`PqxdhKeyIndAbstractδ S`) closer** at `keyIndAdviceBudget = 2 ^ 27`
(`16 MiB`, `0` hypotheses). -/
theorem pqxdhKeyIndAbstractδ_closed (S : Setup) : PqxdhKeyIndAbstractδ S :=
  pqxdhKeyIndAbstractδAt_27_closed S

/-- **Unconditional Lemma 1b (`PqxdhAuth1KeyAbstractδAt (2 ^ 38) S`) closer** (`0` hypotheses). -/
theorem pqxdhAuth1KeyAbstractδAt_38_closed (S : Setup) : PqxdhAuth1KeyAbstractδAt (2 ^ 38) S :=
  pqxdhAuth1KeyAbstractδAt_38_of_cpa S (authCpaCH S) (auCpaKernelSimClosed_holds S)

/-- **Unconditional Lemma 1b (`PqxdhAuth1KeyAbstractδ S`) closer** at `authAdviceBudget = 2 ^ 30`
(`128 MiB`, `0` hypotheses). -/
theorem pqxdhAuth1KeyAbstractδ_closed (S : Setup) : PqxdhAuth1KeyAbstractδ S :=
  pqxdhAuth1KeyAbstractδAt_30_closed S

/-- **Unconditional combined Lemma 1 (`PqxdhAbstractδAt (2 ^ 35) (2 ^ 38) S`)** (`0` hypotheses). -/
theorem pqxdhAbstractδAt_35_38_closed (S : Setup) : PqxdhAbstractδAt (2 ^ 35) (2 ^ 38) S :=
  pqxdhAbstractδAt_35_38_of_cpa S (authCpaCH S) (auCpaKernelSimClosed_holds S)

/-- **Unconditional combined Lemma 1 (`PqxdhAbstractδ S`)** at `(2 ^ 27, 2 ^ 30)` (`0` hypotheses). -/
theorem pqxdhAbstractδ_closed (S : Setup) : PqxdhAbstractδ S :=
  pqxdhAbstractδAt_27_30_closed S

/-- **Unconditional top-level Lemma 1 (`PqxdhCorrectAndSecureAbstractδAt (2 ^ 35) (2 ^ 38)`)**
(`0` hypotheses). -/
theorem pqxdhCorrectAndSecureAbstractδAt_35_38_closed :
    PqxdhCorrectAndSecureAbstractδAt (2 ^ 35) (2 ^ 38) :=
  pqxdhCorrectAndSecureAbstractδAt_35_38_of_cpa authCpaCH auCpaKernelSimClosed_holds

/-- **Unconditional top-level PQXDH Lemma 1 (`PqxdhCorrectAndSecureAbstractδ`, `55 / 55` leaves
closed at `(2 ^ 27, 2 ^ 30)` = `16 MiB / 128 MiB`, `0` open hypotheses).** -/
theorem pqxdhCorrectAndSecureAbstractδ_closed : PqxdhCorrectAndSecureAbstractδ :=
  pqxdhCorrectAndSecureAbstractδAt_27_30_closed

/-- Proof alias for `SignalPqxdh.Security.headlineδ` in `Computational/Theorems/Lemmas.lean`. -/
theorem headlineδ_proof : PqxdhCorrectAndSecureAbstractδ :=
  pqxdhCorrectAndSecureAbstractδ_closed

/-! ## §3. Zero-Hypothesis Regime A (`w = 64, n = 2 ^ 20`) & `ramWireMax`-Free Regime B (`w = 192, n = 2 ^ 130`) Witnesses -/

/-- **Zero-hypothesis Regime A (`w = 64, n = 2 ^ 20`) full Lemma 1 & `cpa` `KernelSim2Q` witness.** -/
theorem pqxdhHeadlineClosed_witness_regimeA_w64_n20 :
    ∃ (S : Setup) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
      SetupFits32 S ∧
      UnboundedAuthSide S b 64 (2 ^ 20) ∧
      b.q_total = 2 ^ 24 ∧
      AllGameQueriesFit (2 ^ 20) A.1.run ∧
      AuthChainHonestHypsT S ∧
      AuthQueryCapHypsT S ∧
      AuthSimHoleHypsT S ∧
      PqxdhKeyIndAbstractδAt (2 ^ 35) S ∧
      PqxdhAuth1KeyAbstractδAt (2 ^ 38) S ∧
      PqxdhAbstractδAt (2 ^ 35) (2 ^ 38) S ∧
      PqxdhAbstractδ S ∧
      PqxdhCorrectAndSecureAbstractδ ∧
      KernelSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn 64 (by decide))
        (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
        (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
        (canonAuthPrimR2 tightWidths (aeadCpa1KeyKindProgH S b))
        (fun c? => ((cpaWire (authGame S)).cIn₂.encode c?).length ≤ authNIO (2 ^ 20))
        (cpaWire (authGame S)) (canonAuthHeadlineRedsT S b 64 (2 ^ 20)).cpa 64 b.q_total
        A.1.run () := by
  let S := pqCanonWitnessSetup
  let b := pqCanonWitnessBudgetA_q24
  let A : BoundedAdv (AuthAdversary S) b :=
    ⟨realQueryAuthAdv S (by decide),
      realQueryAuthAdv_bounded S b (by decide) (by decide) (by decide) (by decide)⟩
  have hAU : UnboundedAuthSide S b 64 (2 ^ 20) := pqCanonAuthInt_closed_witness_regimeA_w64_n20.1
  have hFit : AllGameQueriesFit (2 ^ 20) A.1.run :=
    realQueryAuthAdv_fit_witness (2 ^ 20) (by decide)
  exact ⟨S, b, A, hAU.2.2.2.1, hAU, rfl, hFit,
    authChainHonestHypsT_closed S, authQueryCapHypsT_closed S, authSimHoleHypsT_closed S,
    pqxdhKeyIndAbstractδAt_35_closed S, pqxdhAuth1KeyAbstractδAt_38_closed S,
    pqxdhAbstractδAt_35_38_closed S, pqxdhAbstractδ_closed S,
    pqxdhCorrectAndSecureAbstractδ_closed,
    auCpa_kernel_closed S b hAU A hFit⟩

/-- **Zero-hypothesis `ramWireMax`-free Regime B (`w = 192, n = 2 ^ 130`, `ramWireMax < 2 ^ 130`)
full Lemma 1, `.cpa` `KernelSim2Q`, & `.int` `KernelSim1` witness (`0` `UnboundedAuthSide` or
`n ≤ ramWireMax` hypotheses).** -/
theorem pqxdhHeadlineClosed_witness_regimeB_w192_n130 :
    ∃ (S : Setup) (b : QueryBudget) (A_int A_cpa : BoundedAdv (AuthAdversary S) b),
      ramWireMax < 2 ^ 130 ∧
      SetupFits32 S ∧
      RAMWidthOK 192 (2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO (2 ^ 130)))
        (authNIO (2 ^ 130)) ∧
      b.q_total = 2 ^ 30 ∧
      AllGameQueriesFit (2 ^ 20) A_int.1.run ∧
      AuthChainHonestHypsT S ∧
      AuthQueryCapHypsT S ∧
      AuthSimHoleHypsT S ∧
      PqxdhKeyIndAbstractδ S ∧
      PqxdhAuth1KeyAbstractδ S ∧
      PqxdhAbstractδ S ∧
      PqxdhCorrectAndSecureAbstractδ ∧
      KernelSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn 192 (by decide))
        (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
        (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
        (canonAuthPrimR2 tightWidths (aeadCpa1KeyKindProgH S b))
        (fun c? => ((cpaWire (authGame S)).cIn₂.encode c?).length ≤ authNIO (2 ^ 130))
        (cpaWire (authGame S)) (canonAuthHeadlineRedsT S b 192 (2 ^ 130)).cpa 192 b.q_total
        A_cpa.1.run () ∧
      KernelSim1 (pqPrfHmacWireSecW tightWidths) (pqBaseSampFn 192 (by decide))
        (nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap))
        (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b))
        (intWire (authGame S)) (canonAuthHeadlineRedsT S b 192 (2 ^ 130)).int 192 b.q_total
        A_int.1.run () := by
  let S := pqCanonWitnessSetup
  let b := pqCanonWitnessBudgetB
  let A_int : BoundedAdv (AuthAdversary S) b :=
    ⟨realQueryAuthAdv S (by decide),
      realQueryAuthAdv_bounded S b (by decide) (by decide) (by decide) (by decide)⟩
  have hB := pqCanonAuthInt_closed_witness_regimeB_w192_n130
  have hCpaB := pqCanonAuthCpa_sim_witness_regimeB_w192_n130
  have hFit : AllGameQueriesFit (2 ^ 20) A_int.1.run :=
    realQueryAuthAdv_fit_witness (2 ^ 20) (by decide)
  refine ⟨S, b, A_int, auSimWitnessAdvB, by unfold ramWireMax; decide, hB.1.2.2.1, hB.1.2.2.2,
    rfl, hFit,
    authChainHonestHypsT_closed S, authQueryCapHypsT_closed S, authSimHoleHypsT_closed S,
    pqxdhKeyIndAbstractδ_closed S, pqxdhAuth1KeyAbstractδ_closed S, pqxdhAbstractδ_closed S,
    pqxdhCorrectAndSecureAbstractδ_closed, hCpaB.2, ?_⟩
  rw [canonAuthHeadlineRedsT_int_eq S b (by decide) (2 ^ 130)]
  exact hB.2.1

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqxdhHeadlineClosed
