/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WInterface -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntBound
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntHRefine
import Computational.Proofs.WordRAM.Compile.PqMFAuthM5IntStats
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WBase
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaIntBase
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntQCap
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntSim
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe

/-!
# Closed Audit-M5 Word-RAM Certificate for `Auth.int` (`AuthM5WIntCert`)

Untrusted, proofs only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Closes **Arm 10 (`AuthM5IntCert`)** for the 3-arm Audit-M5 HMAC-PRF reduction
`prfHmacM5_1KeyKindProg` (`authM5IntCert_closed (S : Setup) : AuthM5IntCert S`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntCert

open _root_.MainSecurity (ShortAnsAt)
open _root_.SignalPqxdh (QueryBudget Setup primQueryBudget primSpec prfHmacSpec)
open _root_.SignalPqxdh.Security.RAM (authGame intWire)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt
  (prfHmacM5_1KeyKindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntBound
  (prfHmacM5_1KeyKindDslAdv_bounded)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntH
  (prfHmacM5_1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntHCost
  (prfHmacM5_1KeyKindProgH_primBounded)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntHRefine
  (prfHmacM5_1KeyKindProgH_elim)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5IntStats (intM5H_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WBase (authM5_int_adv_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaIntBase (au_intM5_fuels_ok
  authM5IntRed authM5IntRed_of_ge64 authM5Int_rawStats authM5Int_tight)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntQCap
  (auIntM5_wireRedR_queryCaps_of_queryBounded)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntSim (auIntM5_chain_halts_closed
  auIntM5_dom_hmDomShort_closed auIntM5_dom_shortDom_closed auIntM5_honestResp_closed
  auIntM5_kernel_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WInterface (AuthM5IntCert authM5_res1_of_raw)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes (AuHmShortDom
  auHm_shortAnsAt_to_nativeAnsAG isQueryBoundP_evalKernel_restrictAnsAt_of_kernelSim1_short)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonPrfHmacR pqPrfHmacWireSecW
  tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auPrfHmacCapG nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (shortAnsAt_wireIso_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (intChalPreds pqChalAnsBudget)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqPrfHmacAnsBridge)

/-- **Closed Audit-M5 Arm 10 (`int`)**: `prfHmacM5_1KeyKindProg` Word-RAM certificate
(`0` open hypotheses). -/
def authM5IntCert_closed (S : Setup) : AuthM5IntCert S where
  red := authM5IntRed S
  tight b w n hs := authM5Int_tight hs
  res b w n hs := by
    rw [authM5IntRed_of_ge64 S b hs.1.1 n]
    obtain ⟨h1, h2, h3⟩ := au_intM5_fuels_ok S b hs
    refine authM5_res1_of_raw (authM5Int_rawStats hs)
      ⟨h1, h2, h3, auIntM5_chain_halts_closed S b hs, auIntM5_honestResp_closed S b hs, ?_⟩
    intro u _ _ oa hAdv hOK j
    cases u
    have hw0 : 0 < w := by have := hs.1.1; omega
    let B_ws := pqPrfHmacWireSecW tightWidths
    let f := pqBaseSampFn w hw0
    let _ := (B_ws.reSamp f).domCodec
    let _ := (B_ws.reSamp f).pairCodec
    have hAns : ∀ g x' (a : (primSpec + prfHmacSpec).Range (B_ws.toQ g x')),
        AuHmShortDom g x' →
        ShortAnsAt (primSpec + prfHmacSpec) pqChalAnsBudget (B_ws.toQ g x') a →
        nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap) g x' (B_ws.ansBack g x' a) :=
      fun g x' a hq ha =>
        auHm_shortAnsAt_to_nativeAnsAG w hw0 g x' (B_ws.ansBack g x' a) hq
          ((shortAnsAt_wireIso_iff (B_ws.reSamp f).wireIso pqChalAnsBudget ⟨g, x'⟩ a).mp ha)
    have hK := auIntM5_kernel_closed S b hs ⟨⟨oa⟩, hOK⟩ hAdv.2.2
    rw [authM5IntRed_of_ge64 S b hs.1.1 n] at hK
    exact isQueryBoundP_evalKernel_restrictAnsAt_of_kernelSim1_short
      B_ws f (nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap)) AuHmShortDom
      pqChalAnsBudget (intChalPreds j)
      (canonPrfHmacR tightWidths (prfHmacM5_1KeyKindProgH S b))
      (intWire (authGame S)) _ w b.q_total oa ()
      hAns hK (auIntM5_dom_shortDom_closed S b hs oa hAdv)
      (auIntM5_wireRedR_queryCaps_of_queryBounded hw0 hAdv hOK j)
  adv_eq b w n hs A hFit P hP hSpqr :=
    authM5_int_adv_eq hs.1 (prfHmacM5_1KeyKindProg S b) (prfHmacM5_1KeyKindProgH S b)
      (intM5H_inRange S b) hP hSpqr
      (auIntM5_kernel_closed S b hs A hFit)
      (auIntM5_dom_hmDomShort_closed S b hs A hFit)
      (prfHmacM5_1KeyKindProgH_elim S b P A)
      (prfHmacM5_1KeyKindProgH_primBounded S b A)
      (prfHmacM5_1KeyKindDslAdv_bounded S b A).1

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntCert
