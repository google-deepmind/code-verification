/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2  -- proof-setup: allow-public-import redFSAuthDFShiftedPaperMultiGenProg appears in exported theorem
public import Computational.Proofs.WordRAM.Session.TightAdviceOuterDFRouter  -- proof-setup: allow-public-import MultiFsSrcBoundsSharp appears in exported theorem
import Computational.Proofs.WordRAM.Session.TightAdviceAstBridge

/-!
# Sharp `MultiFsSrcBoundsSharp` Bound for `redFSAuthDFShiftedPaperMultiGenProg` (`B_fs` Shifted)

**Not trusted** (`Computational/Proofs/` only). Discharged via `Auto.AstMetric` + `auto_ast`.
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open Computational.Proofs.WordRAM.Session.TightAdviceOuterDFRouter (MultiFsSrcBoundsSharp)

namespace Computational.Proofs.WordRAM.Session.TightAdviceOuterDFFsShifted

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey} {lam : Pt}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- **`MultiFsSrcBoundsSharp` for `redFSAuthDFShiftedPaperMultiGenProg` (`B_fs` shifted `B1`/`B2`).** -/
theorem redFSAuthDFShiftedPaperMultiGenProg_multiFsSharp (L B Δcka qep maxSkip l tStar : ℕ)
    (authH la : Bool) :
    MultiFsSrcBoundsSharp (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) B
      665000 325000 1215000 4680000 8700 660 50 1
      (Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2.redFSAuthDFShiftedPaperMultiGenProg
        L B Δcka qep maxSkip l tStar authH la) := by
  close_multiFsSharp

end Computational.Proofs.WordRAM.Session.TightAdviceOuterDFFsShifted
