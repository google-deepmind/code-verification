/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM
public import Computational.Proofs.WordRAM.Form1.QueryCapTransfer  -- proof-setup: allow-public-import transitive signature types
public import VCVio.OracleComp.QueryTracking.SubSpec

/-!
# Form-1 bridge: the semantic query caps of the Session adversary maps (`SessionMapsCaps`)

Untrusted, proofs only. Every word-RAM Session adversary map `runAdv P W g dIn dA w qF qOut c R`
(and its two-stage form `runAdv2`) wraps the transducer run in the trusted per-class cap
`capQ (advCls ℓ Pt ιW) ![qOut, c] …` and then answers primitive queries by `P.simAdv W`. So the
resulting `OracleComp (unifSpec + W)` asks at most `qOut` queries of `W`, for **every** transducer
`R`, source adversary `A`, word size, and fuel:

* `capQ_eq`: the trusted `MainSecurity.capQ` is `QueryCapTransfer.capQ` (definitionally);
* `isQueryBoundP_simAdv`: `P.simAdv W` turns a bound on class-0 (`W`) queries into a bound on
  `.inr` queries of `unifSpec + W` (coins forwarded to `.inl`, primitive queries become `ProbComp`
  lifts, i.e. `.inl` queries only, `W` queries forwarded 1:1);
* `simAdv_capQ_isQueryBoundP`, `runAdv_isQueryBoundP`, `runAdv2_isQueryBoundP`;
* **`sessionMapsCaps_of_toMaps`**: `SessionMapsCaps qep q (R.toMaps P w q qep)` for every bundle
  `R`. Each map's `qOut` in `SessionRAMReds.toMaps` is literally the cap of the corresponding
  `SessionMapsCaps` conjunct; the hypotheses `SM.MakesAtMostQueries A q` (resp.
  `A.IsQueryBoundP … q`) on the source adversary are not needed.
-/

public section

set_option autoImplicit false

open CryptoVerification.E2E.RAM (SessPrimArgs SessionMapsCaps SessionRAMReds advCls advDflt runAdv runAdv2)
open MainSecurity (BitCodec GameWireCodec OracleRAMTransducer TwoStageRAMTransducer)
open Matrix (vecCons vecEmpty)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Form1.SessionMapsCaps

open OracleComp OracleSpec

section Generic

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

/-- The trusted cap is the L5 cap. -/
theorem capQ_eq {ι : Type} {T : OracleSpec ι} {k : ℕ} {α : Type} (ps : Fin k → ι → Bool)
    (b : Fin k → ℕ) (d : (i : ι) → T i) (X : OracleComp T α) :
    MainSecurity.capQ ps b d X =
      MainSecurity.capQ ps b d X := rfl

/-- `P.simAdv W` maps a bound on the class-0 (`W`) queries of `unifSpec + (sessPrimSpec + W)` to the
same bound on the `.inr` (`W`) queries of `unifSpec + W`. -/
theorem isQueryBoundP_simAdv {ιW : Type} [BitCodec Pt] [Inhabited Pt] (P : SessPrimArgs ℓ Pt)
    (W : OracleSpec ιW) {α : Type} (Y : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α)
    {n : ℕ} (h : IsQueryBoundP Y (fun i => advCls ℓ Pt ιW 0 i = true) n)
    {p : ℕ ⊕ ιW → Prop} [DecidablePred p] (hp : ∀ u, ¬ p (.inl u)) :
    IsQueryBoundP (simulateQ (P.simAdv W) Y) p n := by
  refine IsQueryBoundP.simulateQ_of_step h ?_ ?_
  · rintro (u | (pq | t)) hpq
    · simp [advCls] at hpq
    · simp [advCls] at hpq
    · change IsQueryBoundP (query (spec := unifSpec + W) (.inr t) : OracleComp (unifSpec + W) _)
        _ 1
      rw [show (query (spec := unifSpec + W) (.inr t) : OracleComp (unifSpec + W) _) =
          liftM ((unifSpec + W).query (.inr t)) >>= pure from (bind_pure _).symm,
        isQueryBoundP_query_bind_iff]
      exact ⟨Or.inr Nat.zero_lt_one, fun _ => by simp⟩
  · rintro (u | (pq | t)) hpq
    · change IsQueryBoundP (query (spec := unifSpec + W) (.inl u) : OracleComp (unifSpec + W) _)
        _ 0
      rw [show (query (spec := unifSpec + W) (.inl u) : OracleComp (unifSpec + W) _) =
          liftM ((unifSpec + W).query (.inl u)) >>= pure from (bind_pure _).symm,
        isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (hp u), fun _ => by simp⟩
    · change IsQueryBoundP (liftM (P.impl pq) : OracleComp (unifSpec + W) _) _ 0
      exact IsQueryBoundP.liftComp_subSpec (p := fun _ => False)
        (fun t => ⟨False.elim, fun h' => hp t h'⟩) (isQueryBoundP_false _ 0)
    · simp [advCls] at hpq

/-- **Every capped, simulated computation asks at most `qOut` assumption queries.** -/
theorem simAdv_capQ_isQueryBoundP {ιW : Type} [BitCodec Pt] [Inhabited Pt]
    (P : SessPrimArgs ℓ Pt) (W : OracleSpec ιW) [∀ t, Inhabited (W t)] {α : Type}
    (X : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α) (qOut c : ℕ)
    {p : ℕ ⊕ ιW → Prop} [DecidablePred p] (hp : ∀ u, ¬ p (.inl u)) :
    IsQueryBoundP
      (simulateQ (P.simAdv W) (MainSecurity.capQ (advCls ℓ Pt ιW) ![qOut, c] (advDflt ℓ Pt W) X))
      p qOut := by
  refine isQueryBoundP_simAdv P W _ ?_ hp
  rw [capQ_eq]
  exact Computational.Proofs.WordRAM.Form1.QueryCapTransfer.isQueryBoundP_capQ _ _ _ X 0

end Generic

section Maps

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]
variable {ι ιW : Type} {G : OracleSpec ι} {In aIn : Type} [BitCodec In] [BitCodec aIn]

/-- One-stage adversary maps ask at most `qOut` assumption queries. -/
theorem runAdv_isQueryBoundP (P : SessPrimArgs ℓ Pt) (W : OracleSpec ιW) [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)] (g : GameWireCodec G)
    (dIn : In) (dA : aIn) (w qF qOut c : ℕ) (R : OracleRAMTransducer)
    (A : aIn → OracleComp (unifSpec + G) Bool) (x : In) {p : ℕ ⊕ ιW → Prop} [DecidablePred p]
    (hp : ∀ u, ¬ p (.inl u)) :
    IsQueryBoundP (runAdv P W g dIn dA w qF qOut c R A x) p qOut :=
  simAdv_capQ_isQueryBoundP P W _ qOut c hp

/-- Two-stage adversary maps ask at most `qOut` assumption queries (both stages together). -/
theorem runAdv2_isQueryBoundP (P : SessPrimArgs ℓ Pt) (W : OracleSpec ιW) [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)] (g : GameWireCodec G)
    (dIn : In) (dA : aIn) (w qF qOut c : ℕ) (R : TwoStageRAMTransducer)
    (A : aIn → OracleComp (unifSpec + G) Bool) (x : In) {p : ℕ ⊕ ιW → Prop} [DecidablePred p]
    (hp : ∀ u, ¬ p (.inl u)) :
    IsQueryBoundP (runAdv2 P W g dIn dA w qF qOut c R A x) p qOut :=
  simAdv_capQ_isQueryBoundP P W _ qOut c hp

/-- Close a `CKA`/`PRFPRNG`/`FSAEAD.MakesAtMostQueries` goal at a `runAdv` map. -/
macro "cap_leaf" : tactic => `(tactic| (
  first
    | unfold CryptoGames.CKA.MakesAtMostQueries
    | unfold CryptoGames.PRFPRNG.MakesAtMostQueries
    | unfold CryptoGames.FSAEAD.MakesAtMostQueries
  refine runAdv_isQueryBoundP _ _ _ _ _ _ _ _ _ _ _ _ ?_
  intro u h
  simp at h))

/-- **`SessionMapsCaps` holds at the adversary maps of every Session RAM bundle.** -/
theorem sessionMapsCaps_of_toMaps (R : SessionRAMReds) (P : SessPrimArgs ℓ Pt) (w q qep : ℕ) :
    SessionMapsCaps qep q (R.toMaps P w q qep) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro tL _ A _; cap_leaf
  · intro i _ tL _ A _; cap_leaf
  · intro i _ tL _ A _; cap_leaf
  · intro tL _ t _ A _; cap_leaf
  · intro i _ tL _ A _; cap_leaf
  · intro tL _ t _ j _ stage la A _; cap_leaf
  · intro i _ A _; cap_leaf
  · intro i _ A _; cap_leaf
  · intro t _ A _
    exact ⟨by cap_leaf, fun j _ stage la => by cap_leaf⟩
  · intro t _ A _
    exact ⟨by cap_leaf, fun j _ stage la => by cap_leaf⟩
  · intro tL _ par t _ A _
    exact ⟨by cap_leaf, fun j _ stage la => by cap_leaf⟩

end Maps

end Computational.Proofs.WordRAM.Form1.SessionMapsCaps

-- AUTO-BRIDGE BEGIN
namespace CryptoVerification.E2E.RAM
export Computational.Proofs.WordRAM.Form1.SessionMapsCaps
  (capQ_eq isQueryBoundP_simAdv simAdv_capQ_isQueryBoundP runAdv_isQueryBoundP
   runAdv2_isQueryBoundP sessionMapsCaps_of_toMaps)
end CryptoVerification.E2E.RAM
-- AUTO-BRIDGE END
