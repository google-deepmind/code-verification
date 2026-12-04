/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindBundle  -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBundle
import Computational.Proofs.SignalPqxdh.Security.AuthSigHop1KeyD

/-!
# PQXDH word-RAM headline assembly at the kind-split DSL families (L7-PQ)

Untrusted, proofs only. Instantiates `Pqxdh.Assembly` at the DSL families whose advantage bounds
are proved:

* `KeyInd`: `(pqxdhKeyInd1KeyKindCostedSims S).eval`
  (`KeyInd1KeyKindBundle.pqxdhKeyInd1KeyKindCostedSims_securityδ`);
* `Auth`: `(auth1KeyKindDslFamily S).R.eval` (the kind-split family of `pqxdh_auth1KeySecureδ`).

So the word-RAM headlines (`PqxdhKeyIndRAMδ S`, `PqxdhAuth1KeyRAMδ S`, `PqxdhRAMδ S`, and the
top-level `PqxdhCorrectAndSecureRAMδ`) reduce to the named records `KeyIndRAMHyps` /
`Auth1KeyRAMHyps` against these families. As documented on `Assembly.Res1` / `Assembly.Res2`, any
discharger closing the `desc` field (`R.descBits < 2 ^ 64`) via the `.op`-aware description-size
lemmas must carry an explicit `2 ≤ τ` because L1's `pqEMF_extL` now requires `91 ≤ C`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AssemblyKind

open _root_.SignalPqxdh (Setup)
open _root_.SignalPqxdh.Security (PqxdhAuth1KeyReductionBoundδ)
open _root_.SignalPqxdh.Security.RAM (PqxdhAuth1KeyRAMδ PqxdhCorrectAndSecureRAMδ PqxdhKeyIndRAMδ
  PqxdhRAMδ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly (Auth1KeyRAMHyps KeyIndRAMHyps pqxdhKeyIndRAMδ_of_hyps)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (pqxdhKeyInd1KeyKindCostedSims)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBundle
  (pqxdhKeyInd1KeyKindCostedSims_securityδ)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindBundle (auth1KeyKindDslFamily)
open _root_.Proofs.SignalPqxdh.Security (authSig1KeyPerKBound_holds)
open _root_.Proofs.SignalPqxdh.Security.PqxdhDelta (auth1KeyGapDhAnyStmt_holds
  auth1KeySigHopStmt_of_perK pqxdhAuth1KeyReductionBoundδ_of)

/-- The `Auth` advantage bound of the kind-split family (the bound inside
`pqxdh_auth1KeySecureδ`). -/
theorem auth1KeyKind_boundδ (S : Setup) :
    PqxdhAuth1KeyReductionBoundδ S (auth1KeyKindDslFamily S).R.eval :=
  pqxdhAuth1KeyReductionBoundδ_of S (auth1KeyKindDslFamily S)
    (auth1KeySigHopStmt_of_perK S (fun P hP b A k _ => authSig1KeyPerKBound_holds S P hP b A k))
    (auth1KeyGapDhAnyStmt_holds S)

/-- **`KeyInd` word-RAM headline** from the named obligations against the kind-split family. -/
theorem pqxdhKeyIndRAMδ_of_kindHyps (S : Setup)
    (H : KeyIndRAMHyps S (pqxdhKeyInd1KeyKindCostedSims S).eval) : PqxdhKeyIndRAMδ S :=
  pqxdhKeyIndRAMδ_of_hyps H (pqxdhKeyInd1KeyKindCostedSims_securityδ S)

end Computational.Proofs.WordRAM.Form1.Pqxdh.AssemblyKind
