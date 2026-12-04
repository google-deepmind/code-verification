/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS  -- proof-setup: allow-public-import redFSAuthDFPaperMultiBucketModeProgGen appears in exported theorem
public import Computational.Proofs.WordRAM.Session.TightAdviceOuterDFRouter  -- proof-setup: allow-public-import MultiFsSrcBoundsSharp appears in exported theorem
import Computational.Proofs.WordRAM.Session.TightAdviceAstBridge

/-!
# Sharp `MultiFsSrcBoundsSharp` Bound for `redFSAuthDFPaperMultiBucketModeProgGen` (`gMain = false`)

**Not trusted** (`Computational/Proofs/` only). Discharged via `Auto.AstMetric` + `auto_ast`.
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open Computational.Proofs.WordRAM.Session.TightAdviceOuterDFRouter (MultiFsSrcBoundsSharp)

namespace Computational.Proofs.WordRAM.Session.TightAdviceOuterDFFsBucketF

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey} {lam : Pt}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
/-- **`MultiFsSrcBoundsSharp` for `redFSAuthDFPaperMultiBucketModeProgGen` at `gMain = false`.** -/
theorem redFSAuthDFPaperMultiBucketModeProgGen_false_multiFsSharp
    (L B Δcka Δbucket qep maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (par : Bool) :
    MultiFsSrcBoundsSharp (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) B
      509000 253800 1012000 3720000 6230 540 36 1
      (CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProgGen L B Δcka Δbucket qep
        maxSkip false la tL par) := by
  close_multiFsSharp

end Computational.Proofs.WordRAM.Session.TightAdviceOuterDFFsBucketF
