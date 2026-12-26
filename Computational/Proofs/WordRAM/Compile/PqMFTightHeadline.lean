/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.Pqxdh  -- proof-setup: allow-public-import
import Computational.Proofs.SpecLemmas.Pqxdh.Security.HeadlineDelta
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5GdhRecvCert
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5GdhSendCert
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5SigShcrCert
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaCert
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntCert
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WInterface
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCert
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.Headline

/-!
# Tightened Unconditional PQXDH Lemma 1 Standalone Headlines (`D_ki = 2 ^ 27`, `D_auth = 2 ^ 30`)

Untrusted, proofs only (`std3` axioms only). Assembles Lemma 1a (`KeyInd` at `2 ^ 27`, via the
verified `FunVM` universal compiler) and Lemma 1b (`Auth` at `2 ^ 30`, Audit-M5 10-arm split).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFTightHeadline

open _root_.SignalPqxdh (Setup)
open _root_.SignalPqxdh.Security (wellFormedδ_pqxdhCorrect)
open _root_.SignalPqxdh.Security.Abstract (PqxdhAbstractδAt PqxdhAuth1KeyAbstractδAt
  PqxdhCorrectAndSecureAbstractδAt PqxdhKeyIndAbstractδAt)
open Form1.Pqxdh.AuthM5GdhRecvCert (authM5GdhRecvCert_closed)
open Form1.Pqxdh.AuthM5GdhSendCert (authM5GdhSendCert_closed)
open Form1.Pqxdh.AuthM5SigShcrCert (authM5ShcrCert_closed authM5SigCert_closed)
open Form1.Pqxdh.AuthM5WCpaCert (authM5CpaCert_closed)
open Form1.Pqxdh.AuthM5WIntCert (authM5IntCert_closed)
open Form1.Pqxdh.AuthM5WInterface (pqxdhAuth1KeyAbstractδAt_30_of_10arms)
open Form1.Pqxdh.AuthM5WPrfCert (authM5CkRecvCert_closed authM5CkSendCert_closed
  authM5MkRecvCert_closed authM5MkSendCert_closed)

theorem pqxdhKeyIndAbstractδAt_27_closed (S : Setup) : PqxdhKeyIndAbstractδAt (2 ^ 27) S :=
  Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.Headline.pqxdhKeyIndAbstractδAt_27_closed S

theorem pqxdhAuth1KeyAbstractδAt_30_closed (S : Setup) : PqxdhAuth1KeyAbstractδAt (2 ^ 30) S :=
  pqxdhAuth1KeyAbstractδAt_30_of_10arms (authM5SigCert_closed S) (authM5ShcrCert_closed S)
    (authM5GdhSendCert_closed S) (authM5GdhRecvCert_closed S) (authM5CkSendCert_closed S)
    (authM5CkRecvCert_closed S) (authM5MkSendCert_closed S) (authM5MkRecvCert_closed S)
    (authM5CpaCert_closed S) (authM5IntCert_closed S)

theorem pqxdhAbstractδAt_27_30_closed (S : Setup) : PqxdhAbstractδAt (2 ^ 27) (2 ^ 30) S :=
  ⟨pqxdhKeyIndAbstractδAt_27_closed S, pqxdhAuth1KeyAbstractδAt_30_closed S⟩

theorem pqxdhCorrectAndSecureAbstractδAt_27_30_closed :
    PqxdhCorrectAndSecureAbstractδAt (2 ^ 27) (2 ^ 30) :=
  fun P S => ⟨wellFormedδ_pqxdhCorrect P, pqxdhAbstractδAt_27_30_closed S⟩

end Computational.Proofs.WordRAM.Compile.PqMFTightHeadline
