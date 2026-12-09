/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS -- proof-setup: allow-public-import
import Computational.Proofs.E2E.SessionAuthMultiPot

/-!
# Per-Session Query Bound for `redFSAuthDFPaperMultiBucketMode`

Establishes the `2 * q` per-session `FSMultiSpec` query bound for the mode-split
Stage-2 `(tL, par)`-bucket reduction `redFSAuthDFPaperMultiBucketMode`.-/

set_option autoImplicit false

namespace Computational.Proofs.E2E.SessionAuthMultiEndBucketPot

public section

open _root_.CryptoGames (CKAScheme PRFPRNG FSAEADScheme)
open _root_.CryptoGames.SM.Construction (Header redFSAuthDFPaperMultiBucketMode)
open _root_.CryptoGames.SM.Construction.DeliverForge (SchemeAdversaryDF MakesAtMostQueriesDF)

/-- Per-session `min (2 * q) (q + 2)` query bound on `redFSAuthDFPaperMultiBucketMode`. -/
theorem redFSAuthDFPaperMultiBucketMode_sess_isQueryBoundP_min
    {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (L : ℕ) (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    (q Δcka Δbucket qep : ℕ) (gMain : Bool) (tL : Option ℕ) (par la : Bool)
    (A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E)
    (hq : MakesAtMostQueriesDF A q) (s : ℕ) :
    (redFSAuthDFPaperMultiBucketMode L cka prng fs lam Δcka Δbucket qep gMain la tL par A).IsQueryBoundP
      (fun x => (match x with | .inl _ => false | .inr ⟨s', _⟩ => decide (s' = s)) = true)
      (min (2 * q) (q + 2)) :=
  SessionAuthMultiPot.redFSAuthDFPaperMultiBucketMode_sess_isQueryBoundP_min_core
    L cka prng fs lam q Δcka Δbucket qep gMain tL par la A hq s

/-- Per-session `2 * q` query bound on `redFSAuthDFPaperMultiBucketMode`. -/
theorem redFSAuthDFPaperMultiBucketMode_sess_isQueryBoundP
    {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (L : ℕ) (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    (q Δcka Δbucket qep : ℕ) (gMain : Bool) (tL : Option ℕ) (par la : Bool)
    (A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E)
    (hq : MakesAtMostQueriesDF A q) (s : ℕ) :
    (redFSAuthDFPaperMultiBucketMode L cka prng fs lam Δcka Δbucket qep gMain la tL par A).IsQueryBoundP
      (fun x => (match x with | .inl _ => false | .inr ⟨s', _⟩ => decide (s' = s)) = true)
      (2 * q) :=
  (redFSAuthDFPaperMultiBucketMode_sess_isQueryBoundP_min L cka prng fs lam q Δcka Δbucket qep
    gMain tL par la A hq s).mono (Nat.min_le_left _ _)

end

end Computational.Proofs.E2E.SessionAuthMultiEndBucketPot
