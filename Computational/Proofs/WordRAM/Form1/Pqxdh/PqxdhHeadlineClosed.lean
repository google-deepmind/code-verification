/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.Pqxdh  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly  -- proof-setup: allow-public-import
import Computational.Proofs.SpecLemmas.Pqxdh.Security.HeadlineDelta
import Computational.Proofs.WordRAM.Compile.PqMFTightHeadline
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5GdhRecvCert
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5GdhSendCert
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5SigShcrCert
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaCert
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntCert
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WInterface
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCert
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineClosed

/-!
# Unconditional Zero-Hypothesis PQXDH Lemma 1 Word-RAM Headline Closer (`PqxdhHeadlineClosed`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

Combines:
1. **`CanonKiHeadlineClosed`** (Lemma 1a `KeyInd` Word-RAM arms),
2. **All 10 unconditional Audit-M5 `Auth` Word-RAM certificates** (`AuthM5SigShcrCert`,
   `AuthM5GdhSendCert`, `AuthM5GdhRecvCert`, `AuthM5WPrfCert`, `AuthM5WCpaCert`, `AuthM5WIntCert`)
   via `AuthM5WInterface`, and
3. **`PqMFTightHeadline`** (tightened `(2 ^ 27, 2 ^ 30)` = `16 MiB / 128 MiB` headline)

to close **PQXDH Lemma 1 (`KeyInd` + Audit-M5 RO-cache-persisting `Auth`) unconditionally** with
**zero open hypotheses**, exporting:
- `form1Auth1KeyForAbstract_38_closed`
- `pqxdhKeyIndAbstractδ_closed` (Lemma 1a at `2 ^ 27`)
- `pqxdhAuth1KeyAbstractδAt_38_closed` & `pqxdhAuth1KeyAbstractδ_closed` (Lemma 1b at `2 ^ 38` / `2 ^ 30`)
- `pqxdhAbstractδAt_35_38_closed` & `pqxdhAbstractδ_closed`
- `pqxdhCorrectAndSecureAbstractδAt_35_38_closed : PqxdhCorrectAndSecureAbstractδAt (2 ^ 35) (2 ^ 38)`
- `pqxdhCorrectAndSecureAbstractδ_closed : PqxdhCorrectAndSecureAbstractδ` (Lemma 1)
- `headlineδ_proof : PqxdhCorrectAndSecureAbstractδ`
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqxdhHeadlineClosed

open _root_.SignalPqxdh (Setup)
open _root_.SignalPqxdh.Security (wellFormedδ_pqxdhCorrect)
open _root_.SignalPqxdh.Security.Abstract (PqxdhAbstractδ PqxdhAbstractδAt PqxdhAuth1KeyAbstractδ
  PqxdhAuth1KeyAbstractδAt PqxdhCorrectAndSecureAbstractδ PqxdhCorrectAndSecureAbstractδAt
  PqxdhKeyIndAbstractδ)
open Computational.Proofs.WordRAM.Compile.PqMFTightHeadline
  (pqxdhAbstractδAt_27_30_closed pqxdhAuth1KeyAbstractδAt_30_closed
   pqxdhCorrectAndSecureAbstractδAt_27_30_closed pqxdhKeyIndAbstractδAt_27_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5GdhRecvCert (authM5GdhRecvCert_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5GdhSendCert (authM5GdhSendCert_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5SigShcrCert (authM5ShcrCert_closed
  authM5SigCert_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaCert (authM5CpaCert_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntCert (authM5IntCert_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WInterface
  (form1Auth1KeyForAbstract_38_of_10arms pqxdhAuth1KeyAbstractδAt_38_of_10arms)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCert (authM5CkRecvCert_closed
  authM5CkSendCert_closed authM5MkRecvCert_closed authM5MkSendCert_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineClosed
  (pqxdhKeyIndAbstractδAt_35_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (Form1Auth1KeyForAbstract)

/-! ## Unconditional `Form1Auth1KeyForAbstract`, Lemma 1b, & Full Lemma 1 (`0` Hypotheses) -/

/-- **Unconditional `Form1Auth1KeyForAbstract (2 ^ 38) S` closer** (legacy `2 ^ 38` budget). -/
theorem form1Auth1KeyForAbstract_38_closed (S : Setup) : Form1Auth1KeyForAbstract (2 ^ 38) S :=
  form1Auth1KeyForAbstract_38_of_10arms
    (authM5SigCert_closed S) (authM5ShcrCert_closed S)
    (authM5GdhSendCert_closed S) (authM5GdhRecvCert_closed S)
    (authM5CkSendCert_closed S) (authM5CkRecvCert_closed S)
    (authM5MkSendCert_closed S) (authM5MkRecvCert_closed S)
    (authM5CpaCert_closed S) (authM5IntCert_closed S)

/-- **Unconditional Lemma 1a (`PqxdhKeyIndAbstractδ S`) closer** at `keyIndAdviceBudget = 2 ^ 27`
(`16 MiB`, `0` hypotheses). -/
theorem pqxdhKeyIndAbstractδ_closed (S : Setup) : PqxdhKeyIndAbstractδ S :=
  pqxdhKeyIndAbstractδAt_27_closed S

/-- **Unconditional Lemma 1b (`PqxdhAuth1KeyAbstractδAt (2 ^ 38) S`) closer** (`0` hypotheses). -/
theorem pqxdhAuth1KeyAbstractδAt_38_closed (S : Setup) : PqxdhAuth1KeyAbstractδAt (2 ^ 38) S :=
  pqxdhAuth1KeyAbstractδAt_38_of_10arms
    (authM5SigCert_closed S) (authM5ShcrCert_closed S)
    (authM5GdhSendCert_closed S) (authM5GdhRecvCert_closed S)
    (authM5CkSendCert_closed S) (authM5CkRecvCert_closed S)
    (authM5MkSendCert_closed S) (authM5MkRecvCert_closed S)
    (authM5CpaCert_closed S) (authM5IntCert_closed S)

/-- **Unconditional Lemma 1b (`PqxdhAuth1KeyAbstractδ S`) closer** at `authAdviceBudget = 2 ^ 30`
(`128 MiB`, `0` hypotheses). -/
theorem pqxdhAuth1KeyAbstractδ_closed (S : Setup) : PqxdhAuth1KeyAbstractδ S :=
  pqxdhAuth1KeyAbstractδAt_30_closed S

/-- **Unconditional combined Lemma 1 (`PqxdhAbstractδAt (2 ^ 35) (2 ^ 38) S`)** (`0` hypotheses). -/
theorem pqxdhAbstractδAt_35_38_closed (S : Setup) : PqxdhAbstractδAt (2 ^ 35) (2 ^ 38) S :=
  ⟨pqxdhKeyIndAbstractδAt_35_closed S, pqxdhAuth1KeyAbstractδAt_38_closed S⟩

/-- **Unconditional combined Lemma 1 (`PqxdhAbstractδ S`)** at `(2 ^ 27, 2 ^ 30)` (`0` hypotheses). -/
theorem pqxdhAbstractδ_closed (S : Setup) : PqxdhAbstractδ S :=
  pqxdhAbstractδAt_27_30_closed S

/-- **Unconditional top-level Lemma 1 (`PqxdhCorrectAndSecureAbstractδAt (2 ^ 35) (2 ^ 38)`)**
(`0` hypotheses). -/
theorem pqxdhCorrectAndSecureAbstractδAt_35_38_closed :
    PqxdhCorrectAndSecureAbstractδAt (2 ^ 35) (2 ^ 38) :=
  fun P S => ⟨wellFormedδ_pqxdhCorrect P, pqxdhAbstractδAt_35_38_closed S⟩

/-- **Unconditional top-level PQXDH Lemma 1 (`PqxdhCorrectAndSecureAbstractδ` at
`(2 ^ 27, 2 ^ 30)` = `16 MiB / 128 MiB`, `0` open hypotheses).** -/
theorem pqxdhCorrectAndSecureAbstractδ_closed : PqxdhCorrectAndSecureAbstractδ :=
  pqxdhCorrectAndSecureAbstractδAt_27_30_closed

/-- Proof alias for `SignalPqxdh.Security.headlineδ` in `Computational/Theorems/Lemmas.lean`. -/
theorem headlineδ_proof : PqxdhCorrectAndSecureAbstractδ :=
  pqxdhCorrectAndSecureAbstractδ_closed

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqxdhHeadlineClosed
