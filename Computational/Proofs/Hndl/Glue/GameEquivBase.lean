/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Assumptions.HndlAssumptions
public import Computational.Proofs.Hndl.Pqxdh.Defs
public import Computational.Proofs.Hndl.Pqxdh.SamplingBase
public import Computational.Proofs.Hndl.Pqxdh.HybridsDefs
public import Computational.Proofs.Hndl.Pqxdh.PrimSimBase
public import Computational.Proofs.Hndl.Pqxdh.Hop2KemCca -- proof-setup: allow-public-import (hndlKemCcaRedBody, kemCcaStepPrim)
public import Computational.Proofs.Hndl.Pqxdh.Hop3HkdfPrf -- proof-setup: allow-public-import (hndlHkdfPrfRedBody, hkdfPrfStepPrim)
public import Computational.Proofs.Hndl.CompCli.Defs
import Computational.Proofs.GameHop.Advantage
import Computational.Proofs.Hndl.Pqxdh.Hop1Collisions
import Computational.Proofs.Hndl.Pqxdh.Hop4FinalZero

/-!
# Exact Game and Type Equivalence Adapters for Post-Quantum HNDL (`#1580` / `#1591` / `#1586`)

Provides zero-loss, sorry-free adapters bridging the three independently developed Tier-1
post-quantum HNDL modules:

1. **Handshake game equivalence (`KeyInd1KeyHndl`):**
   * `#1591` (`Computational.Proofs.Hndl.Pqxdh.Defs.KeyInd1KeyHndlAdvantage`) and `#1580`
     (`SignalPqxdh.Hndl.KeyInd1KeyHndl`) are definitionally equal (`rfl`).
   * `#1586` (`Computational.Proofs.Hndl.CompCli.Defs.KeyInd1KeyHndlAdvantage`) differs from
     `#1580`/`#1591` solely on `.roQuery secrets` (returning stateless
     `.drKeyResp (P.hkdfDerive96 secrets)` rather than `.noneResp`). Wrapping any adversary in
     `stripRoQuery P` establishes exact `ProbComp` and advantage equality while preserving all
     `QueryBounded` budgets (and reducing to the identity when `IsQueryBoundP A.run isKeyIndRoQuery 0`).
2. **KEM IND-CCA2 isomorphism (`#1591` ↔ `#1580`):**
   * Bidirectional query-renaming adapters `kemCcaAdvPqxdhToSpec` / `kemCcaAdvSpecToPqxdh`
     preserving exact `Bounded`, `q_dec`, `q_prim`, `kemIndCcaExp`, and `KemIndCca` advantage.
3. **Standard-model HKDF PRF embedding (`#1591` ↔ `#1580`):**
   * Exact embedding `hkdfPrfAdvSpecToPqxdh` (`#1580 → #1591`) for every `#1580` adversary, and
     inverse parser `parseHkdfPrfPrefix` / `hkdfPrfAdvPqxdhToSpec` (`#1591 → #1580`) with exact
     advantage preservation on any adversary whose reachable queries satisfy `AllHkdfQueriesValid P`.
   * Proves `AllHkdfQueriesValid P` for `#1591`'s straight-line reduction `hndlHkdfPrfRed` (and its
     `primSpec`-routed `.roQuery` variant `hndlHkdfPrfPrimRoRedRaw`) under `WellFormedDh P` (using
     `hDh.x25519_len`), lifting `#1591`'s `pqxdh_hndl_key_ind_1key_security` directly onto `#1580`'s
     `SignalPqxdh.Hndl.KemIndCca` and `SignalPqxdh.Hndl.HkdfPrf` games.
4. **Transparent (`@[expose]`) spec-typed reductions, `primSpec`-routed `.roQuery`, & Word-RAM seam:**
   * Exports transparent (`@[expose]`) spec-typed reductions `hndlCtCollSpecAdv`,
     `hndlKemCcaSpecAdv`, and `hndlHkdfPrfSpecAdv` (for `#1580`), plus `P`-agnostic
     `primSpec.hkdfDerive96`-routed `.roQuery` reductions `hndlKemCcaPrimRoSpecAdv` and
     `hndlHkdfPrfPrimRoSpecAdv` (for `#1586`, valid for arbitrary `b.q_ro ≥ 0` within the exact
     same `hndlRedPrimBudget S b` primitive-query budget, with zero `P`-embedding).
   * Discharges `#1586`'s `CompCli.Defs.KeyInd1KeyHndlBoundAt` unconditionally from `#1591`.
   * Isolates the exact Word-RAM cost-lifting bridges `pqxdh_hndl_key_ind_inSec_of_ramLifting`
     (`#1580`) and `compCli_hndl_key_ind_inSec_of_ramLifting` (`#1586`) from the explicit
     reductions to `#1580`'s `(T, D)`-bounded `InSecKemIndCca` and `InSecHkdfPrf` suprema.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.Glue.GameEquivBase

open scoped ENNReal
open OracleComp OracleSpec
open SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ DRKey F_X25519 KemDeltaCorrect
  KeyIndAdversary KeyIndQuery KeyIndResponse KeyIndState PrimBaseSpec PrimQuery Primitives
  QueryBounded QueryBudget Setup WellFormedDh evalHkdfOrRo isGameQuery
  isKeyIndOnlineQuery isKeyIndRecvQuery isKeyIndRoQuery isKeyIndSendQuery isPrimQuery
  keyIndSpec primBaseImpl primImpl primSpec sampleBytes32 sampleCoins32 sampleDRKey96
  sampleScalar32)
open SignalPqxdh.Hndl (HkdfPrfNativeRAMWithin InSecHkdfPrf InSecKemIndCca KemIndCcaNativeRAMWithin)
open Computational.Proofs.GameHop.Advantage (boolBias_le_two_mul_boolDist_of_eq_zero)
open Computational.Proofs.Hndl.Pqxdh.Defs (buildDhPrefix hndlPqxdhAdvantageBound hndlRedPrimBudget)
open Computational.Proofs.Hndl.Pqxdh.SamplingBase (ctCollAdv ctCollAdv_bounded embedUnifTo
  primChalQ chalQ isQueryBoundP_embedUnifTo_right sampleFin sampleFinVec simulateQ_embedUnifTo
  simulateQ_embedUnifTo_stateT)
open Computational.Proofs.Hndl.Pqxdh.HybridsDefs (HndlPrfState hndlKemHybridExp hndlPrfHybridExp
  pairUnflat)
open Computational.Proofs.Hndl.Pqxdh.PrimSimBase (IsPrimRightBounded allTestedCleanHndlPrim
  allTestedCleanHndlPrim_bounded commonStepPrim commonStepPrim_bounded
  findHonestPrincipalPrim_bounded finishInitiatePrim_bounded hasBadPrecompTable
  hndlStepPrimBudget koskBundleOkPrim_bounded koskSenderOkPrim_bounded mapFinPrim
  mapFinPrim_bounded recordKeyIndRespPrim_bounded resolveSigPkPrim_bounded runWithFuel
  runWithFuel_bounded runWithFuel_pure runWithFuel_query_inl_bind runWithFuel_query_inr_bind
  sampleKemKeyGenPrim sampleKemKeyGenPrim_bounded acceptKeysPreChecksPrim_bounded)
open Computational.Proofs.Hndl.Pqxdh.Hop1Collisions (hop1_hndl_bound)
open Computational.Proofs.Hndl.Pqxdh.Hop2KemCca (hndlKemCcaRed hndlKemCcaRedBody
  hndlKemCcaRed_bounded hop2_kemCca_bound kemCcaStepPrim kemCcaStepPrim_bounded)
open Computational.Proofs.Hndl.Pqxdh.Hop3HkdfPrf (evalDist_kemHybridFull_eq_prfHybrid0
  hndlHkdfPrfRed hndlHkdfPrfRedBody hndlHkdfPrfRed_bounded hkdfPrfStepPrim hkdfPrfInitStepPrim
  hkdfPrfAcceptOpkStepPrim hkdfPrfAcceptNoOpkStepPrim hop3_hkdfPrf_bound)
open Computational.Proofs.Hndl.Pqxdh.Hop4FinalZero (hop4_final_zero)
open Computational.Proofs.Hndl.CompCli.Defs (KeyInd1KeyHndlBoundAt)

/-! ## 1. Handshake Game Equivalence (`KeyInd1KeyHndl`: `#1580` ↔ `#1591` ↔ `#1586`) -/

theorem pqxdhKeyIndImpl1KeyHndl_pqxdh_eq_spec (S : Setup) (P : Primitives) :
    Computational.Proofs.Hndl.Pqxdh.Defs.pqxdhKeyIndImpl1KeyHndl S P =
      SignalPqxdh.Hndl.pqxdhKeyIndImpl1KeyHndl S P := rfl

theorem pqxdhKeyInd1KeyHndlExp_pqxdh_eq_spec (S : Setup) (P : Primitives)
    (A : KeyIndAdversary S) :
    Computational.Proofs.Hndl.Pqxdh.Defs.pqxdhKeyInd1KeyHndlExp S P A =
      SignalPqxdh.Hndl.pqxdhKeyInd1KeyHndlExp S P A := rfl

theorem keyInd1KeyHndlAdvantage_pqxdh_eq_spec (S : Setup) (P : Primitives)
    (A : KeyIndAdversary S) :
    Computational.Proofs.Hndl.Pqxdh.Defs.KeyInd1KeyHndlAdvantage S P A =
      SignalPqxdh.Hndl.KeyInd1KeyHndl S P A := rfl

/-- Query implementation for `stripRoQueryComp`: replaces `.inr (.roQuery secrets)` with
stateless `P.hkdfDerive96 secrets` and forwards every other query verbatim. -/
@[expose] def stripRoQueryImpl {S : Setup} (P : Primitives) :
    QueryImpl (unifSpec + keyIndSpec S) (OracleComp (unifSpec + keyIndSpec S)) := fun q =>
  match q with
  | .inr (.roQuery secrets) => pure (KeyIndResponse.drKeyResp (P.hkdfDerive96 secrets))
  | q => liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) q)

/-- Strips `.roQuery secrets` calls from a `KeyInd` adversary computation by evaluating the
public stateless function `P.hkdfDerive96 secrets` locally, forwarding every other query verbatim.
Bridges `#1586`'s `CompCli.Defs.pqxdhKeyIndImpl1KeyHndl` (where `.roQuery` evaluates real
`P.hkdfDerive96`) to `#1580`/`#1591`'s `pqxdhKeyIndImpl1KeyHndl` (where `.roQuery` returns
`.noneResp`). -/
@[expose] def stripRoQueryComp {S : Setup} {α : Type} (P : Primitives)
    (oa : OracleComp (unifSpec + keyIndSpec S) α) :
    OracleComp (unifSpec + keyIndSpec S) α :=
  simulateQ (stripRoQueryImpl P) oa

private theorem stripRoQueryImpl_inl {S : Setup} (P : Primitives) (uq : ℕ) :
    stripRoQueryImpl (S := S) P (.inl uq) =
      liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl uq)) := rfl

private theorem stripRoQueryImpl_roQuery {S : Setup} (P : Primitives) (secrets : Bytes) :
    stripRoQueryImpl (S := S) P (.inr (.roQuery secrets)) =
      pure (KeyIndResponse.drKeyResp (P.hkdfDerive96 secrets)) := rfl

private theorem stripRoQueryImpl_ne_ro {S : Setup} (P : Primitives) (kq : KeyIndQuery S)
    (hne : ∀ secrets, kq ≠ .roQuery secrets) :
    stripRoQueryImpl P (.inr kq) =
      liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr kq)) := by
  cases kq with
  | roQuery s => exact absurd rfl (hne s)
  | _ => rfl

/-- Adversary-level `.roQuery` stripping adapter for `KeyIndAdversary S`. -/
@[expose] def stripRoQuery {S : Setup} (P : Primitives) (A : KeyIndAdversary S) :
    KeyIndAdversary S :=
  ⟨stripRoQueryComp P A.run⟩

private theorem compCli_keyIndImpl_roQuery_run {S : Setup} (P : Primitives)
    (secrets : Bytes) (st : KeyIndState S) :
    (Computational.Proofs.Hndl.CompCli.Defs.pqxdhKeyIndImpl1KeyHndl S P (.roQuery secrets)).run st =
      pure (.drKeyResp (P.hkdfDerive96 secrets), st) := by
  change (do
    let st' ← (get : StateT (KeyIndState S) ProbComp (KeyIndState S))
    let (dk, roCache') ← liftM (evalHkdfOrRo false P st'.roCache secrets)
    set { st' with roCache := roCache' }
    return KeyIndResponse.drKeyResp dk).run st = _
  simp [evalHkdfOrRo, StateT.run_pure]

private theorem compCli_keyIndImpl_eq_pqxdh_of_ne_ro {S : Setup} (P : Primitives)
    (kq : KeyIndQuery S) (hne : ∀ secrets, kq ≠ .roQuery secrets) :
    Computational.Proofs.Hndl.CompCli.Defs.pqxdhKeyIndImpl1KeyHndl S P kq =
      Computational.Proofs.Hndl.Pqxdh.Defs.pqxdhKeyIndImpl1KeyHndl S P kq := by
  cases kq with
  | roQuery secrets => exact absurd rfl (hne secrets)
  | _ => rfl

/-- Exact simulation equality between `#1586`'s HNDL handshake oracle on `oa` and `#1580`/`#1591`'s
HNDL handshake oracle on `stripRoQueryComp P oa`. -/
theorem simulateQ_compCli_eq_pqxdh_stripRoQueryComp {S : Setup} {α : Type} (P : Primitives)
    (oa : OracleComp (unifSpec + keyIndSpec S) α) (st : KeyIndState S) :
    (simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
          Computational.Proofs.Hndl.CompCli.Defs.pqxdhKeyIndImpl1KeyHndl S P)
        oa).run st =
      (simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
          Computational.Proofs.Hndl.Pqxdh.Defs.pqxdhKeyIndImpl1KeyHndl S P)
        (stripRoQueryComp P oa)).run st := by
  let impl1 : QueryImpl (unifSpec + keyIndSpec S) (StateT (KeyIndState S) ProbComp) :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
      Computational.Proofs.Hndl.CompCli.Defs.pqxdhKeyIndImpl1KeyHndl S P
  let impl2 : QueryImpl (unifSpec + keyIndSpec S) (StateT (KeyIndState S) ProbComp) :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
      Computational.Proofs.Hndl.Pqxdh.Defs.pqxdhKeyIndImpl1KeyHndl S P
  change (simulateQ impl1 oa).run st = (simulateQ impl2 (stripRoQueryComp P oa)).run st
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a =>
    simp [stripRoQueryComp, simulateQ_pure, StateT.run_pure]
  | query_bind q k ih =>
    unfold stripRoQueryComp
    rw [simulateQ_bind, simulateQ_bind, simulateQ_bind]
    cases q with
    | inl uq =>
      simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
        stripRoQueryImpl_inl, StateT.run_bind]
      have hq : impl1 (.inl uq) = impl2 (.inl uq) := rfl
      rw [hq]
      refine bind_congr fun p => ?_
      exact ih p.1 p.2
    | inr kq =>
      by_cases hro : ∃ secrets, kq = .roQuery secrets
      · rcases hro with ⟨secrets, rfl⟩
        simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
          stripRoQueryImpl_roQuery, simulateQ_pure, pure_bind, StateT.run_bind]
        have hstep : (impl1 (.inr (.roQuery secrets))).run st =
            pure (.drKeyResp (P.hkdfDerive96 secrets), st) :=
          compCli_keyIndImpl_roQuery_run P secrets st
        rw [hstep, pure_bind]
        exact ih (.drKeyResp (P.hkdfDerive96 secrets)) st
      · have hne : ∀ secrets, kq ≠ .roQuery secrets := fun s hs => hro ⟨s, hs⟩
        simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
        rw [stripRoQueryImpl_ne_ro P kq hne]
        simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
          StateT.run_bind]
        have hstep : impl1 (.inr kq) = impl2 (.inr kq) :=
          compCli_keyIndImpl_eq_pqxdh_of_ne_ro P kq hne
        rw [hstep]
        refine bind_congr fun p => ?_
        exact ih p.1 p.2

/-- Exact `ProbComp` equality between `#1586`'s HNDL handshake experiment on `A` and `#1591`'s
(equivalently `#1580`'s) HNDL handshake experiment on `stripRoQuery P A`. -/
theorem compCli_pqxdhKeyInd1KeyHndlExp_eq_pqxdh_stripRoQuery (S : Setup) (P : Primitives)
    (A : KeyIndAdversary S) :
    Computational.Proofs.Hndl.CompCli.Defs.pqxdhKeyInd1KeyHndlExp S P A =
      Computational.Proofs.Hndl.Pqxdh.Defs.pqxdhKeyInd1KeyHndlExp S P (stripRoQuery P A) := by
  unfold Computational.Proofs.Hndl.CompCli.Defs.pqxdhKeyInd1KeyHndlExp
    Computational.Proofs.Hndl.CompCli.Defs.pqxdhKeyInd1KeyHndlExpForHandshake
    Computational.Proofs.Hndl.Pqxdh.Defs.pqxdhKeyInd1KeyHndlExp
    stripRoQuery
  refine bind_congr fun secb => ?_
  dsimp only
  rw [simulateQ_compCli_eq_pqxdh_stripRoQueryComp P A.run (KeyIndState.empty S secb)]
  rfl

/-- Exact advantage equality between `#1586` and `#1591` via `stripRoQuery P`. -/
theorem compCli_keyInd1KeyHndlAdvantage_eq_pqxdh_stripRoQuery (S : Setup) (P : Primitives)
    (A : KeyIndAdversary S) :
    Computational.Proofs.Hndl.CompCli.Defs.KeyInd1KeyHndlAdvantage S P A =
      Computational.Proofs.Hndl.Pqxdh.Defs.KeyInd1KeyHndlAdvantage S P (stripRoQuery P A) := by
  unfold Computational.Proofs.Hndl.CompCli.Defs.KeyInd1KeyHndlAdvantage
    Computational.Proofs.Hndl.Pqxdh.Defs.KeyInd1KeyHndlAdvantage
  rw [compCli_pqxdhKeyInd1KeyHndlExp_eq_pqxdh_stripRoQuery]

/-- Exact advantage equality between `#1586` and `#1580` via `stripRoQuery P`. -/
theorem compCli_keyInd1KeyHndlAdvantage_eq_spec_stripRoQuery (S : Setup) (P : Primitives)
    (A : KeyIndAdversary S) :
    Computational.Proofs.Hndl.CompCli.Defs.KeyInd1KeyHndlAdvantage S P A =
      SignalPqxdh.Hndl.KeyInd1KeyHndl S P (stripRoQuery P A) :=
  compCli_keyInd1KeyHndlAdvantage_eq_pqxdh_stripRoQuery S P A

/-- `stripRoQueryComp` issues zero `.roQuery` queries. -/
theorem isQueryBoundP_stripRoQueryComp_ro_zero {S : Setup} {α : Type} (P : Primitives)
    (oa : OracleComp (unifSpec + keyIndSpec S) α) :
    (stripRoQueryComp P oa).IsQueryBoundP isKeyIndRoQuery 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    simp [stripRoQueryComp, simulateQ_pure]
  | query_bind q k ih =>
    unfold stripRoQueryComp
    rw [simulateQ_bind]
    cases q with
    | inl uq =>
      simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
        stripRoQueryImpl_inl]
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (by simp [isKeyIndRoQuery]),
        fun u => by simpa [stripRoQueryComp, isKeyIndRoQuery] using ih u⟩
    | inr kq =>
      by_cases hro : ∃ secrets, kq = .roQuery secrets
      · rcases hro with ⟨secrets, rfl⟩
        simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
          stripRoQueryImpl_roQuery, pure_bind]
        exact ih _
      · have hne : ∀ secrets, kq ≠ .roQuery secrets := fun s hs => hro ⟨s, hs⟩
        have hnotRo : ¬ isKeyIndRoQuery (.inr kq) := by
          cases kq with
          | roQuery s => exact absurd rfl (hne s)
          | _ => simp [isKeyIndRoQuery]
        simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
        rw [stripRoQueryImpl_ne_ro P kq hne, isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl hnotRo, fun r => by simpa [stripRoQueryComp, hnotRo] using ih r⟩

/-- `stripRoQueryComp` never increases the query count for any predicate `p`. -/
theorem isQueryBoundP_stripRoQueryComp_of_bound {S : Setup} {α : Type} (P : Primitives)
    (p : (ℕ ⊕ KeyIndQuery S) → Prop) [DecidablePred p]
    {oa : OracleComp (unifSpec + keyIndSpec S) α} {n : ℕ}
    (h : oa.IsQueryBoundP p n) :
    (stripRoQueryComp P oa).IsQueryBoundP p n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a =>
    simp [stripRoQueryComp, simulateQ_pure]
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    unfold stripRoQueryComp
    rw [simulateQ_bind]
    cases q with
    | inl uq =>
      simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
        stripRoQueryImpl_inl]
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨h.1, fun u => ih u (h.2 u)⟩
    | inr kq =>
      by_cases hro : ∃ secrets, kq = .roQuery secrets
      · rcases hro with ⟨secrets, rfl⟩
        simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
          stripRoQueryImpl_roQuery, pure_bind]
        have hk := ih (.drKeyResp (P.hkdfDerive96 secrets)) (h.2 (.drKeyResp (P.hkdfDerive96 secrets)))
        by_cases hp : p (.inr (.roQuery secrets))
        · simp only [hp, ↓reduceIte] at hk
          exact OracleComp.IsQueryBoundP.mono hk (Nat.sub_le n 1)
        · simp only [hp, ↓reduceIte] at hk
          exact hk
      · have hne : ∀ secrets, kq ≠ .roQuery secrets := fun s hs => hro ⟨s, hs⟩
        simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
        rw [stripRoQueryImpl_ne_ro P kq hne, isQueryBoundP_query_bind_iff]
        exact ⟨h.1, fun r => ih r (h.2 r)⟩

/-- `stripRoQuery P` preserves every `QueryBudget` bound `b`. -/
theorem queryBounded_stripRoQuery {S : Setup} (P : Primitives) {b : QueryBudget}
    {A : KeyIndAdversary S} (hA : QueryBounded A b) :
    QueryBounded (stripRoQuery P A) b :=
  ⟨isQueryBoundP_stripRoQueryComp_of_bound P isKeyIndRoQuery hA.1,
   isQueryBoundP_stripRoQueryComp_of_bound P isKeyIndSendQuery hA.2.1,
   isQueryBoundP_stripRoQueryComp_of_bound P isKeyIndRecvQuery hA.2.2.1,
   isQueryBoundP_stripRoQueryComp_of_bound P (fun q => isGameQuery q = true) hA.2.2.2.1,
   isQueryBoundP_stripRoQueryComp_of_bound P isKeyIndOnlineQuery hA.2.2.2.2⟩

/-- Sharpened query bound showing `stripRoQuery P A` satisfies `{ b with q_ro := 0 }`. -/
theorem queryBounded_stripRoQuery_zeroRo {S : Setup} (P : Primitives) {b : QueryBudget}
    {A : KeyIndAdversary S} (hA : QueryBounded A b) :
    QueryBounded (stripRoQuery P A) { b with q_ro := 0 } :=
  ⟨isQueryBoundP_stripRoQueryComp_ro_zero P A.run,
   isQueryBoundP_stripRoQueryComp_of_bound P isKeyIndSendQuery hA.2.1,
   isQueryBoundP_stripRoQueryComp_of_bound P isKeyIndRecvQuery hA.2.2.1,
   isQueryBoundP_stripRoQueryComp_of_bound P (fun q => isGameQuery q = true) hA.2.2.2.1,
   isQueryBoundP_stripRoQueryComp_of_bound P isKeyIndOnlineQuery hA.2.2.2.2⟩

/-- When an adversary issues zero `.roQuery` queries, `stripRoQueryComp` is the identity. -/
theorem stripRoQueryComp_eq_self_of_no_roQuery {S : Setup} {α : Type} (P : Primitives)
    {oa : OracleComp (unifSpec + keyIndSpec S) α}
    (h0 : oa.IsQueryBoundP isKeyIndRoQuery 0) :
    stripRoQueryComp P oa = oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [stripRoQueryComp, simulateQ_pure]
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at h0
    unfold stripRoQueryComp
    rw [simulateQ_bind]
    cases q with
    | inl uq =>
      simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
        stripRoQueryImpl_inl]
      refine bind_congr fun u => ih u (by simpa [isKeyIndRoQuery] using h0.2 u)
    | inr kq =>
      by_cases hro : ∃ secrets, kq = .roQuery secrets
      · rcases hro with ⟨secrets, rfl⟩
        rcases h0.1 with hnot | hpos
        · exact absurd trivial hnot
        · omega
      · have hne : ∀ secrets, kq ≠ .roQuery secrets := fun s hs => hro ⟨s, hs⟩
        have hnotRo : ¬ isKeyIndRoQuery (.inr kq) := by
          cases kq with
          | roQuery s => exact absurd rfl (hne s)
          | _ => simp [isKeyIndRoQuery]
        simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
        rw [stripRoQueryImpl_ne_ro P kq hne]
        refine bind_congr fun r => ih r (by simpa [hnotRo] using h0.2 r)

/-- For any adversary with zero `.roQuery` queries, `#1586`, `#1591`, and `#1580` have identical
HNDL handshake advantage with no wrapper at all. -/
theorem compCli_keyInd1KeyHndlAdvantage_eq_spec_of_no_roQuery (S : Setup) (P : Primitives)
    (A : KeyIndAdversary S) (h0 : A.run.IsQueryBoundP isKeyIndRoQuery 0) :
    Computational.Proofs.Hndl.CompCli.Defs.KeyInd1KeyHndlAdvantage S P A =
      SignalPqxdh.Hndl.KeyInd1KeyHndl S P A := by
  rw [compCli_keyInd1KeyHndlAdvantage_eq_spec_stripRoQuery]
  have hEq : stripRoQuery P A = A := by
    cases A with
    | mk run =>
      unfold stripRoQuery
      congr 1
      exact stripRoQueryComp_eq_self_of_no_roQuery P h0
  rw [hEq]

/-! ## 2. Exact `KemIndCca` Isomorphism (`#1591` ↔ `#1580`) -/

/-- Translates `#1591`'s `kemCcaSpec` oracle queries into `#1580`'s `SignalPqxdh.Hndl.kemCcaSpec`. -/
@[expose] def kemCcaCompPqxdhToSpec {α : Type}
    (oa : OracleComp (PrimBaseSpec + Computational.Proofs.Hndl.Pqxdh.Defs.kemCcaSpec) α) :
    OracleComp (PrimBaseSpec + SignalPqxdh.Hndl.kemCcaSpec) α :=
  simulateQ
    (fun q => match q with
      | .inl bq =>
        liftM (OracleSpec.query (spec := PrimBaseSpec + SignalPqxdh.Hndl.kemCcaSpec) (.inl bq))
      | .inr (.decaps ct) =>
        liftM (OracleSpec.query (spec := PrimBaseSpec + SignalPqxdh.Hndl.kemCcaSpec)
          (.inr (.decaps ct))))
    oa

/-- Translates a `#1591` `KemIndCcaAdv` into `#1580`'s `SignalPqxdh.Hndl.KemIndCcaAdv`. -/
@[expose] def kemCcaAdvPqxdhToSpec
    (A : Computational.Proofs.Hndl.Pqxdh.Defs.KemIndCcaAdv) :
    SignalPqxdh.Hndl.KemIndCcaAdv where
  run pk ct ss := kemCcaCompPqxdhToSpec (A.run pk ct ss)
  q_dec := A.q_dec
  q_prim := A.q_prim

/-- Translates `#1580`'s `SignalPqxdh.Hndl.kemCcaSpec` oracle queries into `#1591`'s `kemCcaSpec`. -/
@[expose] def kemCcaCompSpecToPqxdh {α : Type}
    (oa : OracleComp (PrimBaseSpec + SignalPqxdh.Hndl.kemCcaSpec) α) :
    OracleComp (PrimBaseSpec + Computational.Proofs.Hndl.Pqxdh.Defs.kemCcaSpec) α :=
  simulateQ
    (fun q => match q with
      | .inl bq =>
        liftM (OracleSpec.query
          (spec := PrimBaseSpec + Computational.Proofs.Hndl.Pqxdh.Defs.kemCcaSpec) (.inl bq))
      | .inr (.decaps ct) =>
        liftM (OracleSpec.query
          (spec := PrimBaseSpec + Computational.Proofs.Hndl.Pqxdh.Defs.kemCcaSpec)
          (.inr (.decaps ct))))
    oa

/-- Translates a `#1580` `SignalPqxdh.Hndl.KemIndCcaAdv` into `#1591`'s `KemIndCcaAdv`. -/
@[expose] def kemCcaAdvSpecToPqxdh
    (A : SignalPqxdh.Hndl.KemIndCcaAdv) :
    Computational.Proofs.Hndl.Pqxdh.Defs.KemIndCcaAdv where
  run pk ct ss := kemCcaCompSpecToPqxdh (A.run pk ct ss)
  q_dec := A.q_dec
  q_prim := A.q_prim

private theorem isQueryBoundP_kemCcaCompPqxdhToSpec_right {α : Type}
    {oa : OracleComp (PrimBaseSpec + Computational.Proofs.Hndl.Pqxdh.Defs.kemCcaSpec) α} {n : ℕ}
    (h : oa.IsQueryBoundP (fun q => q.isRight = true) n) :
    (kemCcaCompPqxdhToSpec oa).IsQueryBoundP (fun q => q.isRight = true) n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => simp [kemCcaCompPqxdhToSpec, simulateQ_pure]
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    unfold kemCcaCompPqxdhToSpec
    rw [simulateQ_bind]
    cases q with
    | inl bq =>
      simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨h.1, fun r => ih r (h.2 r)⟩
    | inr dq =>
      cases dq with
      | decaps ct =>
        simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨h.1, fun r => ih r (h.2 r)⟩

private theorem isQueryBoundP_kemCcaCompPqxdhToSpec_prim {α : Type}
    {oa : OracleComp (PrimBaseSpec + Computational.Proofs.Hndl.Pqxdh.Defs.kemCcaSpec) α} {n : ℕ}
    (h : oa.IsQueryBoundP (fun q => isPrimQuery q = true) n) :
    (kemCcaCompPqxdhToSpec oa).IsQueryBoundP (fun q => isPrimQuery q = true) n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => simp [kemCcaCompPqxdhToSpec, simulateQ_pure]
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    unfold kemCcaCompPqxdhToSpec
    rw [simulateQ_bind]
    cases q with
    | inl bq =>
      simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
      rw [isQueryBoundP_query_bind_iff]
      cases bq with
      | inl uq => exact ⟨h.1, fun r => ih r (h.2 r)⟩
      | inr pq => exact ⟨h.1, fun r => ih r (h.2 r)⟩
    | inr dq =>
      cases dq with
      | decaps ct =>
        simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨h.1, fun r => ih r (h.2 r)⟩

theorem kemCcaAdvPqxdhToSpec_bounded
    {A : Computational.Proofs.Hndl.Pqxdh.Defs.KemIndCcaAdv} (hA : A.Bounded) :
    (kemCcaAdvPqxdhToSpec A).Bounded :=
  ⟨fun pk ct ss => isQueryBoundP_kemCcaCompPqxdhToSpec_right (hA.1 pk ct ss),
   fun pk ct ss => isQueryBoundP_kemCcaCompPqxdhToSpec_prim (hA.2 pk ct ss)⟩

private theorem isQueryBoundP_kemCcaCompSpecToPqxdh_right {α : Type}
    {oa : OracleComp (PrimBaseSpec + SignalPqxdh.Hndl.kemCcaSpec) α} {n : ℕ}
    (h : oa.IsQueryBoundP (fun q => q.isRight = true) n) :
    (kemCcaCompSpecToPqxdh oa).IsQueryBoundP (fun q => q.isRight = true) n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => simp [kemCcaCompSpecToPqxdh, simulateQ_pure]
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    unfold kemCcaCompSpecToPqxdh
    rw [simulateQ_bind]
    cases q with
    | inl bq =>
      simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨h.1, fun r => ih r (h.2 r)⟩
    | inr dq =>
      cases dq with
      | decaps ct =>
        simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨h.1, fun r => ih r (h.2 r)⟩

private theorem isQueryBoundP_kemCcaCompSpecToPqxdh_prim {α : Type}
    {oa : OracleComp (PrimBaseSpec + SignalPqxdh.Hndl.kemCcaSpec) α} {n : ℕ}
    (h : oa.IsQueryBoundP (fun q => isPrimQuery q = true) n) :
    (kemCcaCompSpecToPqxdh oa).IsQueryBoundP (fun q => isPrimQuery q = true) n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => simp [kemCcaCompSpecToPqxdh, simulateQ_pure]
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    unfold kemCcaCompSpecToPqxdh
    rw [simulateQ_bind]
    cases q with
    | inl bq =>
      simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
      rw [isQueryBoundP_query_bind_iff]
      cases bq with
      | inl uq => exact ⟨h.1, fun r => ih r (h.2 r)⟩
      | inr pq => exact ⟨h.1, fun r => ih r (h.2 r)⟩
    | inr dq =>
      cases dq with
      | decaps ct =>
        simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨h.1, fun r => ih r (h.2 r)⟩

theorem kemCcaAdvSpecToPqxdh_bounded
    {A : SignalPqxdh.Hndl.KemIndCcaAdv} (hA : A.Bounded) :
    (kemCcaAdvSpecToPqxdh A).Bounded :=
  ⟨fun pk ct ss => isQueryBoundP_kemCcaCompSpecToPqxdh_right (hA.1 pk ct ss),
   fun pk ct ss => isQueryBoundP_kemCcaCompSpecToPqxdh_prim (hA.2 pk ct ss)⟩

private theorem simulateQ_kemCcaCompPqxdhToSpec {α : Type}
    (P : Primitives) (dec1 : QueryImpl Computational.Proofs.Hndl.Pqxdh.Defs.kemCcaSpec ProbComp)
    (dec2 : QueryImpl SignalPqxdh.Hndl.kemCcaSpec ProbComp)
    (hdec : ∀ ct, dec1 (.decaps ct) = dec2 (.decaps ct))
    (oa : OracleComp (PrimBaseSpec + Computational.Proofs.Hndl.Pqxdh.Defs.kemCcaSpec) α) :
    simulateQ (primBaseImpl P + dec1) oa =
      simulateQ (primBaseImpl P + dec2) (kemCcaCompPqxdhToSpec oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [kemCcaCompPqxdhToSpec, simulateQ_pure]
  | query_bind q k ih =>
    unfold kemCcaCompPqxdhToSpec
    rw [simulateQ_bind, simulateQ_bind, simulateQ_bind]
    cases q with
    | inl bq =>
      simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
      have hq : (primBaseImpl P + dec1) (.inl bq) = (primBaseImpl P + dec2) (.inl bq) := rfl
      rw [hq]
      exact bind_congr fun r => ih r
    | inr dq =>
      cases dq with
      | decaps ct =>
        simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
        have hq : (primBaseImpl P + dec1) (.inr (.decaps ct)) =
            (primBaseImpl P + dec2) (.inr (.decaps ct)) := hdec ct
        rw [hq]
        exact bind_congr fun r => ih r

private theorem simulateQ_kemCcaCompSpecToPqxdh {α : Type}
    (P : Primitives) (dec2 : QueryImpl SignalPqxdh.Hndl.kemCcaSpec ProbComp)
    (dec1 : QueryImpl Computational.Proofs.Hndl.Pqxdh.Defs.kemCcaSpec ProbComp)
    (hdec : ∀ ct, dec2 (.decaps ct) = dec1 (.decaps ct))
    (oa : OracleComp (PrimBaseSpec + SignalPqxdh.Hndl.kemCcaSpec) α) :
    simulateQ (primBaseImpl P + dec2) oa =
      simulateQ (primBaseImpl P + dec1) (kemCcaCompSpecToPqxdh oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [kemCcaCompSpecToPqxdh, simulateQ_pure]
  | query_bind q k ih =>
    unfold kemCcaCompSpecToPqxdh
    rw [simulateQ_bind, simulateQ_bind, simulateQ_bind]
    cases q with
    | inl bq =>
      simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
      have hq : (primBaseImpl P + dec2) (.inl bq) = (primBaseImpl P + dec1) (.inl bq) := rfl
      rw [hq]
      exact bind_congr fun r => ih r
    | inr dq =>
      cases dq with
      | decaps ct =>
        simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
        have hq : (primBaseImpl P + dec2) (.inr (.decaps ct)) =
            (primBaseImpl P + dec1) (.inr (.decaps ct)) := hdec ct
        rw [hq]
        exact bind_congr fun r => ih r

theorem kemIndCcaExp_pqxdh_eq_spec (P : Primitives)
    (A : Computational.Proofs.Hndl.Pqxdh.Defs.KemIndCcaAdv) :
    Computational.Proofs.Hndl.Pqxdh.Defs.kemIndCcaExp P A =
      SignalPqxdh.Hndl.kemIndCcaExp P (kemCcaAdvPqxdhToSpec A) := by
  unfold Computational.Proofs.Hndl.Pqxdh.Defs.kemIndCcaExp SignalPqxdh.Hndl.kemIndCcaExp
    kemCcaAdvPqxdhToSpec
  refine bind_congr fun b => bind_congr fun kp => bind_congr fun r => ?_
  cases P.kemEncaps kp.1 r with
  | none => rfl
  | some p =>
    refine bind_congr fun ss1 => ?_
    dsimp only
    congr 1
    exact simulateQ_kemCcaCompPqxdhToSpec P _ _ (fun _ => rfl) (A.run kp.1 p.2 (if b then p.1 else ss1))

theorem kemIndCca_pqxdh_eq_spec (P : Primitives)
    (A : Computational.Proofs.Hndl.Pqxdh.Defs.KemIndCcaAdv) :
    Computational.Proofs.Hndl.Pqxdh.Defs.KemIndCca P A =
      SignalPqxdh.Hndl.KemIndCca P (kemCcaAdvPqxdhToSpec A) := by
  unfold Computational.Proofs.Hndl.Pqxdh.Defs.KemIndCca SignalPqxdh.Hndl.KemIndCca
  rw [kemIndCcaExp_pqxdh_eq_spec]

theorem kemIndCcaExp_spec_eq_pqxdh (P : Primitives)
    (A : SignalPqxdh.Hndl.KemIndCcaAdv) :
    SignalPqxdh.Hndl.kemIndCcaExp P A =
      Computational.Proofs.Hndl.Pqxdh.Defs.kemIndCcaExp P (kemCcaAdvSpecToPqxdh A) := by
  unfold SignalPqxdh.Hndl.kemIndCcaExp Computational.Proofs.Hndl.Pqxdh.Defs.kemIndCcaExp
    kemCcaAdvSpecToPqxdh
  refine bind_congr fun b => bind_congr fun kp => bind_congr fun r => ?_
  cases P.kemEncaps kp.1 r with
  | none => rfl
  | some p =>
    refine bind_congr fun ss1 => ?_
    dsimp only
    congr 1
    exact simulateQ_kemCcaCompSpecToPqxdh P _ _ (fun _ => rfl) (A.run kp.1 p.2 (if b then p.1 else ss1))

theorem kemIndCca_spec_eq_pqxdh (P : Primitives)
    (A : SignalPqxdh.Hndl.KemIndCcaAdv) :
    SignalPqxdh.Hndl.KemIndCca P A =
      Computational.Proofs.Hndl.Pqxdh.Defs.KemIndCca P (kemCcaAdvSpecToPqxdh A) := by
  unfold SignalPqxdh.Hndl.KemIndCca Computational.Proofs.Hndl.Pqxdh.Defs.KemIndCca
  rw [kemIndCcaExp_spec_eq_pqxdh]

/-! ## 3. Exact `HkdfPrf` Embedding (`#1591` ↔ `#1580`) -/

/-- Converts a structured 3-DH or 4-DH `#1580` `HkdfPrfQuery` to its concrete `#1591` byte prefix
`F_X25519 ++ dh1 ++ dh2 ++ dh3 [++ dh4]`. -/
@[expose] def hkdfPrfQueryToPrefix : SignalPqxdh.Hndl.HkdfPrfQuery → Bytes
  | .eval3 d1 d2 d3 => buildDhPrefix d1.toList d2.toList d3.toList none
  | .eval4 d1 d2 d3 d4 => buildDhPrefix d1.toList d2.toList d3.toList (some d4.toList)

theorem hkdfPrfQueryToPrefix_append (q : SignalPqxdh.Hndl.HkdfPrfQuery) (ss : Bytes) :
    hkdfPrfQueryToPrefix q ++ ss = q.buildIkm ss := by
  cases q <;> rfl

theorem hkdfPrfQueryToPrefix_inj : Function.Injective hkdfPrfQueryToPrefix := by
  intro q₁ q₂ hEq
  cases q₁ with
  | eval3 a1 a2 a3 =>
    cases q₂ with
    | eval3 b1 b2 b3 =>
      simp only [hkdfPrfQueryToPrefix, buildDhPrefix, List.append_assoc] at hEq
      have h1 := List.append_cancel_left hEq
      have h2 := List.append_inj h1 (by simp [a1.toList_length, b1.toList_length])
      have h3 := List.append_inj h2.2 (by simp [a2.toList_length, b2.toList_length])
      have e1 : a1 = b1 := Subtype.ext h2.1
      have e2 : a2 = b2 := Subtype.ext h3.1
      have e3 : a3 = b3 := Subtype.ext h3.2
      subst e1; subst e2; subst e3; rfl
    | eval4 b1 b2 b3 b4 =>
      have hlen := congrArg List.length hEq
      simp [hkdfPrfQueryToPrefix, buildDhPrefix, F_X25519, a1.toList_length, a2.toList_length,
        a3.toList_length, b1.toList_length, b2.toList_length, b3.toList_length,
        b4.toList_length] at hlen
  | eval4 a1 a2 a3 a4 =>
    cases q₂ with
    | eval3 b1 b2 b3 =>
      have hlen := congrArg List.length hEq
      simp [hkdfPrfQueryToPrefix, buildDhPrefix, F_X25519, a1.toList_length, a2.toList_length,
        a3.toList_length, a4.toList_length, b1.toList_length, b2.toList_length,
        b3.toList_length] at hlen
    | eval4 b1 b2 b3 b4 =>
      simp only [hkdfPrfQueryToPrefix, buildDhPrefix, List.append_assoc] at hEq
      have h1 := List.append_cancel_left hEq
      have h2 := List.append_inj h1 (by simp [a1.toList_length, b1.toList_length])
      have h3 := List.append_inj h2.2 (by simp [a2.toList_length, b2.toList_length])
      have h4 := List.append_inj h3.2 (by simp [a3.toList_length, b3.toList_length])
      have e1 : a1 = b1 := Subtype.ext h2.1
      have e2 : a2 = b2 := Subtype.ext h3.1
      have e3 : a3 = b3 := Subtype.ext h4.1
      have e4 : a4 = b4 := Subtype.ext h4.2
      subst e1; subst e2; subst e3; subst e4; rfl

/-- Parses a `#1591` `HkdfPrf` byte prefix back into `#1580`'s structured 3-DH or 4-DH
`SignalPqxdh.Hndl.HkdfPrfQuery` (`F_X25519` followed by three or four 32-byte X25519 outputs). -/
@[expose] def parseHkdfPrfPrefix (pfx : Bytes) : Option SignalPqxdh.Hndl.HkdfPrfQuery :=
  if pfx.take 32 != F_X25519 then none
  else if h128 : pfx.length = 128 then
    let d1 : List.Vector UInt8 32 := ⟨(pfx.drop 32).take 32, by simp [h128]⟩
    let d2 : List.Vector UInt8 32 := ⟨(pfx.drop 64).take 32, by simp [h128]⟩
    let d3 : List.Vector UInt8 32 := ⟨(pfx.drop 96).take 32, by simp [h128]⟩
    some (.eval3 d1 d2 d3)
  else if h160 : pfx.length = 160 then
    let d1 : List.Vector UInt8 32 := ⟨(pfx.drop 32).take 32, by simp [h160]⟩
    let d2 : List.Vector UInt8 32 := ⟨(pfx.drop 64).take 32, by simp [h160]⟩
    let d3 : List.Vector UInt8 32 := ⟨(pfx.drop 96).take 32, by simp [h160]⟩
    let d4 : List.Vector UInt8 32 := ⟨(pfx.drop 128).take 32, by simp [h160]⟩
    some (.eval4 d1 d2 d3 d4)
  else none

private theorem take_append_of_len {α : Type} (a b : List α) {n : ℕ} (ha : a.length = n) :
    (a ++ b).take n = a := by
  rw [List.take_append_of_le_length (by omega), ← ha, List.take_length]

private theorem drop_append_of_len {α : Type} (a b : List α) {n : ℕ} (ha : a.length = n) :
    (a ++ b).drop n = b := by
  rw [List.drop_append_of_le_length (by omega), ← ha, List.drop_length, List.nil_append]

private theorem drop_add_eq {α : Type} (l : List α) (m n : ℕ) :
    l.drop (m + n) = (l.drop m).drop n := by
  rw [List.drop_drop, Nat.add_comm]

private theorem f_x25519_length : F_X25519.length = 32 := by
  simp [F_X25519]

theorem parseHkdfPrfPrefix_buildDhPrefix_none {dh1 dh2 dh3 : Bytes}
    (h1 : dh1.length = 32) (h2 : dh2.length = 32) (h3 : dh3.length = 32) :
    parseHkdfPrfPrefix (buildDhPrefix dh1 dh2 dh3 none) =
      some (.eval3 ⟨dh1, h1⟩ ⟨dh2, h2⟩ ⟨dh3, h3⟩) := by
  unfold parseHkdfPrfPrefix buildDhPrefix
  have hlen : (F_X25519 ++ dh1 ++ dh2 ++ dh3).length = 128 := by
    simp [f_x25519_length, h1, h2, h3]
  have htake0 : (F_X25519 ++ dh1 ++ dh2 ++ dh3).take 32 = F_X25519 := by
    rw [List.append_assoc, List.append_assoc]
    exact take_append_of_len F_X25519 (dh1 ++ (dh2 ++ dh3)) f_x25519_length
  have hdrop32 : (F_X25519 ++ dh1 ++ dh2 ++ dh3).drop 32 = dh1 ++ (dh2 ++ dh3) := by
    rw [List.append_assoc, List.append_assoc]
    exact drop_append_of_len F_X25519 (dh1 ++ (dh2 ++ dh3)) f_x25519_length
  have hdrop64 : (F_X25519 ++ dh1 ++ dh2 ++ dh3).drop 64 = dh2 ++ dh3 := by
    rw [show (64 : ℕ) = 32 + 32 from rfl, drop_add_eq, hdrop32]
    exact drop_append_of_len dh1 (dh2 ++ dh3) h1
  have hdrop96 : (F_X25519 ++ dh1 ++ dh2 ++ dh3).drop 96 = dh3 := by
    rw [show (96 : ℕ) = 64 + 32 from rfl, drop_add_eq, hdrop64]
    exact drop_append_of_len dh2 dh3 h2
  have ht1 : ((F_X25519 ++ dh1 ++ dh2 ++ dh3).drop 32).take 32 = dh1 := by
    rw [hdrop32]; exact take_append_of_len dh1 (dh2 ++ dh3) h1
  have ht2 : ((F_X25519 ++ dh1 ++ dh2 ++ dh3).drop 64).take 32 = dh2 := by
    rw [hdrop64]; exact take_append_of_len dh2 dh3 h2
  have ht3 : ((F_X25519 ++ dh1 ++ dh2 ++ dh3).drop 96).take 32 = dh3 := by
    rw [hdrop96, ← h3, List.take_length]
  simp only [htake0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hlen, ↓reduceDIte]
  congr 1
  congr 1
  · exact Subtype.ext ht1
  · exact Subtype.ext ht2
  · exact Subtype.ext ht3

theorem parseHkdfPrfPrefix_buildDhPrefix_some {dh1 dh2 dh3 dh4 : Bytes}
    (h1 : dh1.length = 32) (h2 : dh2.length = 32)
    (h3 : dh3.length = 32) (h4 : dh4.length = 32) :
    parseHkdfPrfPrefix (buildDhPrefix dh1 dh2 dh3 (some dh4)) =
      some (.eval4 ⟨dh1, h1⟩ ⟨dh2, h2⟩ ⟨dh3, h3⟩ ⟨dh4, h4⟩) := by
  unfold parseHkdfPrfPrefix buildDhPrefix
  have hlen : (F_X25519 ++ dh1 ++ dh2 ++ dh3 ++ dh4).length = 160 := by
    simp [f_x25519_length, h1, h2, h3, h4]
  have htake0 : (F_X25519 ++ dh1 ++ dh2 ++ dh3 ++ dh4).take 32 = F_X25519 := by
    rw [List.append_assoc, List.append_assoc, List.append_assoc]
    exact take_append_of_len F_X25519 (dh1 ++ (dh2 ++ (dh3 ++ dh4))) f_x25519_length
  have hdrop32 : (F_X25519 ++ dh1 ++ dh2 ++ dh3 ++ dh4).drop 32 = dh1 ++ (dh2 ++ (dh3 ++ dh4)) := by
    rw [List.append_assoc, List.append_assoc, List.append_assoc]
    exact drop_append_of_len F_X25519 (dh1 ++ (dh2 ++ (dh3 ++ dh4))) f_x25519_length
  have hdrop64 : (F_X25519 ++ dh1 ++ dh2 ++ dh3 ++ dh4).drop 64 = dh2 ++ (dh3 ++ dh4) := by
    rw [show (64 : ℕ) = 32 + 32 from rfl, drop_add_eq, hdrop32]
    exact drop_append_of_len dh1 (dh2 ++ (dh3 ++ dh4)) h1
  have hdrop96 : (F_X25519 ++ dh1 ++ dh2 ++ dh3 ++ dh4).drop 96 = dh3 ++ dh4 := by
    rw [show (96 : ℕ) = 64 + 32 from rfl, drop_add_eq, hdrop64]
    exact drop_append_of_len dh2 (dh3 ++ dh4) h2
  have hdrop128 : (F_X25519 ++ dh1 ++ dh2 ++ dh3 ++ dh4).drop 128 = dh4 := by
    rw [show (128 : ℕ) = 96 + 32 from rfl, drop_add_eq, hdrop96]
    exact drop_append_of_len dh3 dh4 h3
  have ht1 : ((F_X25519 ++ dh1 ++ dh2 ++ dh3 ++ dh4).drop 32).take 32 = dh1 := by
    rw [hdrop32]; exact take_append_of_len dh1 (dh2 ++ (dh3 ++ dh4)) h1
  have ht2 : ((F_X25519 ++ dh1 ++ dh2 ++ dh3 ++ dh4).drop 64).take 32 = dh2 := by
    rw [hdrop64]; exact take_append_of_len dh2 (dh3 ++ dh4) h2
  have ht3 : ((F_X25519 ++ dh1 ++ dh2 ++ dh3 ++ dh4).drop 96).take 32 = dh3 := by
    rw [hdrop96]; exact take_append_of_len dh3 dh4 h3
  have ht4 : ((F_X25519 ++ dh1 ++ dh2 ++ dh3 ++ dh4).drop 128).take 32 = dh4 := by
    rw [hdrop128, ← h4, List.take_length]
  have h160ne128 : ¬ (160 : ℕ) = 128 := by decide
  simp only [htake0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hlen, h160ne128, ↓reduceDIte]
  congr 1
  congr 1
  · exact Subtype.ext ht1
  · exact Subtype.ext ht2
  · exact Subtype.ext ht3
  · exact Subtype.ext ht4

theorem parseHkdfPrfPrefix_toPrefix (q : SignalPqxdh.Hndl.HkdfPrfQuery) :
    parseHkdfPrfPrefix (hkdfPrfQueryToPrefix q) = some q := by
  cases q with
  | eval3 d1 d2 d3 =>
    rcases d1 with ⟨l1, h1⟩; rcases d2 with ⟨l2, h2⟩; rcases d3 with ⟨l3, h3⟩
    exact parseHkdfPrfPrefix_buildDhPrefix_none h1 h2 h3
  | eval4 d1 d2 d3 d4 =>
    rcases d1 with ⟨l1, h1⟩; rcases d2 with ⟨l2, h2⟩; rcases d3 with ⟨l3, h3⟩; rcases d4 with ⟨l4, h4⟩
    exact parseHkdfPrfPrefix_buildDhPrefix_some h1 h2 h3 h4

theorem parseHkdfPrfPrefix_eq_some_iff (pfx : Bytes) (q : SignalPqxdh.Hndl.HkdfPrfQuery) :
    parseHkdfPrfPrefix pfx = some q ↔ pfx = hkdfPrfQueryToPrefix q := by
  constructor
  · intro h
    unfold parseHkdfPrfPrefix at h
    split_ifs at h with hne h128 h160
    · simp only [Option.some.injEq] at h
      subst h
      have htake : pfx.take 32 = F_X25519 := by simpa using hne
      simp only [hkdfPrfQueryToPrefix, buildDhPrefix, List.Vector.toList, List.append_assoc]
      have hsplit3 : (pfx.drop 96).take 32 = pfx.drop 96 :=
        List.take_of_length_le (by simp [h128])
      have hsplit2 : (pfx.drop 64).take 32 ++ pfx.drop 96 = pfx.drop 64 := by
        rw [show (96 : ℕ) = 64 + 32 from rfl, drop_add_eq, List.take_append_drop]
      have hsplit1 : (pfx.drop 32).take 32 ++ pfx.drop 64 = pfx.drop 32 := by
        rw [show (64 : ℕ) = 32 + 32 from rfl, drop_add_eq, List.take_append_drop]
      rw [hsplit3, hsplit2, hsplit1, ← htake, List.take_append_drop]
    · simp only [Option.some.injEq] at h
      subst h
      have htake : pfx.take 32 = F_X25519 := by simpa using hne
      simp only [hkdfPrfQueryToPrefix, buildDhPrefix, List.Vector.toList, List.append_assoc]
      have hsplit4 : (pfx.drop 128).take 32 = pfx.drop 128 :=
        List.take_of_length_le (by simp [h160])
      have hsplit3 : (pfx.drop 96).take 32 ++ pfx.drop 128 = pfx.drop 96 := by
        rw [show (128 : ℕ) = 96 + 32 from rfl, drop_add_eq, List.take_append_drop]
      have hsplit2 : (pfx.drop 64).take 32 ++ pfx.drop 96 = pfx.drop 64 := by
        rw [show (96 : ℕ) = 64 + 32 from rfl, drop_add_eq, List.take_append_drop]
      have hsplit1 : (pfx.drop 32).take 32 ++ pfx.drop 64 = pfx.drop 32 := by
        rw [show (64 : ℕ) = 32 + 32 from rfl, drop_add_eq, List.take_append_drop]
      rw [hsplit4, hsplit3, hsplit2, hsplit1, ← htake, List.take_append_drop]
  · intro h
    subst h
    exact parseHkdfPrfPrefix_toPrefix q

/-- Default `DRKey` returned only on unreachable malformed prefixes in `hkdfPrfCompPqxdhToSpec`. -/
@[expose] def defaultDRKey : DRKey :=
  { rootKey := [], chainKey := [], pqrKey := [] }

/-- Translates `#1591`'s `hkdfPrfSpec` oracle queries into `#1580`'s `SignalPqxdh.Hndl.hkdfPrfSpec`
via `parseHkdfPrfPrefix` (returning `pure defaultDRKey` on unparseable prefixes). -/
@[expose] def hkdfPrfCompPqxdhToSpec {α : Type}
    (oa : OracleComp (PrimBaseSpec + Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec) α) :
    OracleComp (PrimBaseSpec + SignalPqxdh.Hndl.hkdfPrfSpec) α :=
  simulateQ
    (fun q => match q with
      | .inl bq =>
        liftM (OracleSpec.query (spec := PrimBaseSpec + SignalPqxdh.Hndl.hkdfPrfSpec) (.inl bq))
      | .inr (.eval pfx) =>
        match parseHkdfPrfPrefix pfx with
        | some sq =>
          liftM (OracleSpec.query (spec := PrimBaseSpec + SignalPqxdh.Hndl.hkdfPrfSpec) (.inr sq))
        | none => pure defaultDRKey)
    oa

/-- Translates a `#1591` `HkdfPrfAdv` into `#1580`'s `SignalPqxdh.Hndl.HkdfPrfAdv`. -/
@[expose] def hkdfPrfAdvPqxdhToSpec
    (A : Computational.Proofs.Hndl.Pqxdh.Defs.HkdfPrfAdv) :
    SignalPqxdh.Hndl.HkdfPrfAdv where
  run := hkdfPrfCompPqxdhToSpec A.run
  q_prf := A.q_prf
  q_prim := A.q_prim

/-- Translates `#1580`'s `SignalPqxdh.Hndl.hkdfPrfSpec` queries into `#1591`'s `hkdfPrfSpec`. -/
@[expose] def hkdfPrfCompSpecToPqxdh {α : Type}
    (oa : OracleComp (PrimBaseSpec + SignalPqxdh.Hndl.hkdfPrfSpec) α) :
    OracleComp (PrimBaseSpec + Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec) α :=
  simulateQ
    (fun q => match q with
      | .inl bq =>
        liftM (OracleSpec.query
          (spec := PrimBaseSpec + Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec) (.inl bq))
      | .inr sq =>
        liftM (OracleSpec.query
          (spec := PrimBaseSpec + Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec)
          (.inr (.eval (hkdfPrfQueryToPrefix sq)))))
    oa

/-- Translates a `#1580` `SignalPqxdh.Hndl.HkdfPrfAdv` into `#1591`'s `HkdfPrfAdv`. -/
@[expose] def hkdfPrfAdvSpecToPqxdh
    (A : SignalPqxdh.Hndl.HkdfPrfAdv) :
    Computational.Proofs.Hndl.Pqxdh.Defs.HkdfPrfAdv where
  run := hkdfPrfCompSpecToPqxdh A.run
  q_prf := A.q_prf
  q_prim := A.q_prim

private theorem isQueryBoundP_hkdfPrfCompPqxdhToSpec_right {α : Type}
    {oa : OracleComp (PrimBaseSpec + Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec) α} {n : ℕ}
    (h : oa.IsQueryBoundP (fun q => q.isRight = true) n) :
    (hkdfPrfCompPqxdhToSpec oa).IsQueryBoundP (fun q => q.isRight = true) n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => simp [hkdfPrfCompPqxdhToSpec, simulateQ_pure]
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    unfold hkdfPrfCompPqxdhToSpec
    rw [simulateQ_bind]
    cases q with
    | inl bq =>
      simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨h.1, fun r => ih r (h.2 r)⟩
    | inr pq =>
      cases pq with
      | eval pfx =>
        simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
        cases hparse : parseHkdfPrfPrefix pfx with
        | none =>
          simp only [pure_bind]
          have hk := ih defaultDRKey (h.2 defaultDRKey)
          simp only [Sum.isRight_inr, ↓reduceIte] at hk
          exact OracleComp.IsQueryBoundP.mono hk (Nat.sub_le n 1)
        | some sq =>
          rw [isQueryBoundP_query_bind_iff]
          exact ⟨h.1, fun r => ih r (h.2 r)⟩

private theorem isQueryBoundP_hkdfPrfCompPqxdhToSpec_prim {α : Type}
    {oa : OracleComp (PrimBaseSpec + Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec) α} {n : ℕ}
    (h : oa.IsQueryBoundP (fun q => isPrimQuery q = true) n) :
    (hkdfPrfCompPqxdhToSpec oa).IsQueryBoundP (fun q => isPrimQuery q = true) n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => simp [hkdfPrfCompPqxdhToSpec, simulateQ_pure]
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    unfold hkdfPrfCompPqxdhToSpec
    rw [simulateQ_bind]
    cases q with
    | inl bq =>
      simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
      rw [isQueryBoundP_query_bind_iff]
      cases bq with
      | inl uq => exact ⟨h.1, fun r => ih r (h.2 r)⟩
      | inr pq => exact ⟨h.1, fun r => ih r (h.2 r)⟩
    | inr pq =>
      cases pq with
      | eval pfx =>
        simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
        cases hparse : parseHkdfPrfPrefix pfx with
        | none =>
          simp only [pure_bind]
          have h2 := h.2 defaultDRKey
          simp only [isPrimQuery, Bool.false_eq_true, ↓reduceIte] at h2
          exact ih defaultDRKey h2
        | some sq =>
          rw [isQueryBoundP_query_bind_iff]
          exact ⟨h.1, fun r => ih r (h.2 r)⟩

theorem hkdfPrfAdvPqxdhToSpec_bounded
    {A : Computational.Proofs.Hndl.Pqxdh.Defs.HkdfPrfAdv} (hA : A.Bounded) :
    (hkdfPrfAdvPqxdhToSpec A).Bounded :=
  ⟨isQueryBoundP_hkdfPrfCompPqxdhToSpec_right hA.1,
   isQueryBoundP_hkdfPrfCompPqxdhToSpec_prim hA.2⟩

private theorem isQueryBoundP_hkdfPrfCompSpecToPqxdh_right {α : Type}
    {oa : OracleComp (PrimBaseSpec + SignalPqxdh.Hndl.hkdfPrfSpec) α} {n : ℕ}
    (h : oa.IsQueryBoundP (fun q => q.isRight = true) n) :
    (hkdfPrfCompSpecToPqxdh oa).IsQueryBoundP (fun q => q.isRight = true) n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => simp [hkdfPrfCompSpecToPqxdh, simulateQ_pure]
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    unfold hkdfPrfCompSpecToPqxdh
    rw [simulateQ_bind]
    cases q with
    | inl bq =>
      simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨h.1, fun r => ih r (h.2 r)⟩
    | inr sq =>
      simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨h.1, fun r => ih r (h.2 r)⟩

private theorem isQueryBoundP_hkdfPrfCompSpecToPqxdh_prim {α : Type}
    {oa : OracleComp (PrimBaseSpec + SignalPqxdh.Hndl.hkdfPrfSpec) α} {n : ℕ}
    (h : oa.IsQueryBoundP (fun q => isPrimQuery q = true) n) :
    (hkdfPrfCompSpecToPqxdh oa).IsQueryBoundP (fun q => isPrimQuery q = true) n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => simp [hkdfPrfCompSpecToPqxdh, simulateQ_pure]
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    unfold hkdfPrfCompSpecToPqxdh
    rw [simulateQ_bind]
    cases q with
    | inl bq =>
      simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
      rw [isQueryBoundP_query_bind_iff]
      cases bq with
      | inl uq => exact ⟨h.1, fun r => ih r (h.2 r)⟩
      | inr pq => exact ⟨h.1, fun r => ih r (h.2 r)⟩
    | inr sq =>
      simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨h.1, fun r => ih r (h.2 r)⟩

theorem hkdfPrfAdvSpecToPqxdh_bounded
    {A : SignalPqxdh.Hndl.HkdfPrfAdv} (hA : A.Bounded) :
    (hkdfPrfAdvSpecToPqxdh A).Bounded :=
  ⟨isQueryBoundP_hkdfPrfCompSpecToPqxdh_right hA.1,
   isQueryBoundP_hkdfPrfCompSpecToPqxdh_prim hA.2⟩

/-- Pure deterministic evaluator matching `primImpl P`. -/
@[expose] def primEvalVal (P : Primitives) : (q : PrimQuery) → primSpec.Range q
  | .x25519 sk pk          => P.x25519 sk pk
  | .x25519Base sk         => P.x25519Base sk
  | .isCanonical pk        => P.isCanonical pk
  | .pow8 pk               => P.pow8 pk
  | .sigPkGen sk           => P.sigPkGen sk
  | .sigSign sk m r        => P.sigSign sk m r
  | .sigVerify pk m sg     => P.sigVerify pk m sg
  | .kemKeyGen seed        => P.kemKeyGen seed
  | .kemEncaps pk r        => P.kemEncaps pk r
  | .kemDecaps sk ct       => P.kemDecaps sk ct
  | .hkdfDerive96 ikm      => P.hkdfDerive96 ikm
  | .rootCreateChain rk dh => P.rootCreateChain rk dh
  | .chainKdfSeed ck       => P.chainKdfSeed ck
  | .chainKdfNext ck       => P.chainKdfNext ck
  | .spqrInitSend p r      => P.spqrInitSend p r
  | .spqrInitRecv p m      => P.spqrInitRecv p m
  | .deriveMsgKeys m s     => P.deriveMsgKeys m s
  | .aeadEnc mk ad pt      => P.aeadEnc mk ad pt
  | .aeadDec mk ad ct      => P.aeadDec mk ad ct

theorem primImpl_eq_pure_primEvalVal (P : Primitives) (q : PrimQuery) :
    primImpl P q = pure (primEvalVal P q) := by
  cases q <;> rfl

/-- Reachability invariant certifying that every `.inr (.eval pfx)` query issued by a `#1591`
`HkdfPrf` computation under deterministic `primImpl P` parses to a structured 3-DH or 4-DH
`#1580` `SignalPqxdh.Hndl.HkdfPrfQuery`. -/
inductive AllHkdfQueriesValid (P : Primitives) :
    {α : Type} → OracleComp (PrimBaseSpec + Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec) α →
      Prop where
  | pure {α : Type} (a : α) : AllHkdfQueriesValid P (pure a)
  | unif_bind {α : Type} (n : ℕ)
      (k : Fin (n + 1) →
        OracleComp (PrimBaseSpec + Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec) α) :
      (∀ u, AllHkdfQueriesValid P (k u)) →
      AllHkdfQueriesValid P
        (liftM (OracleSpec.query
          (spec := PrimBaseSpec + Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec)
          (.inl (.inl n))) >>= k)
  | prim_bind {α : Type} (pq : PrimQuery)
      (k : primSpec.Range pq →
        OracleComp (PrimBaseSpec + Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec) α) :
      AllHkdfQueriesValid P (k (primEvalVal P pq)) →
      AllHkdfQueriesValid P
        (liftM (OracleSpec.query
          (spec := PrimBaseSpec + Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec)
          (.inl (.inr pq))) >>= k)
  | prf_bind {α : Type} (pfx : Bytes)
      (k : DRKey →
        OracleComp (PrimBaseSpec + Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec) α) :
      (parseHkdfPrfPrefix pfx).isSome = true →
      (∀ dk, AllHkdfQueriesValid P (k dk)) →
      AllHkdfQueriesValid P
        (liftM (OracleSpec.query
          (spec := PrimBaseSpec + Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec)
          (.inr (.eval pfx))) >>= k)

theorem AllHkdfQueriesValid.bind {P : Primitives} {α β : Type}
    {oa : OracleComp (PrimBaseSpec + Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec) α}
    {f : α → OracleComp (PrimBaseSpec + Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec) β}
    (h1 : AllHkdfQueriesValid P oa) (h2 : ∀ a, AllHkdfQueriesValid P (f a)) :
    AllHkdfQueriesValid P (oa >>= f) := by
  induction h1 with
  | pure a => simpa using h2 a
  | unif_bind n k _ ih =>
    rw [bind_assoc]
    exact AllHkdfQueriesValid.unif_bind n _ fun u => ih u
  | prim_bind pq k _ ih =>
    rw [bind_assoc]
    exact AllHkdfQueriesValid.prim_bind pq _ ih
  | prf_bind pfx k hvalid _ ih =>
    rw [bind_assoc]
    exact AllHkdfQueriesValid.prf_bind pfx _ hvalid fun dk => ih dk

theorem allHkdfQueriesValid_of_no_right {P : Primitives} {α : Type}
    {oa : OracleComp (PrimBaseSpec + Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec) α}
    (h0 : oa.IsQueryBoundP (fun q => q.isRight = true) 0) :
    AllHkdfQueriesValid P oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact AllHkdfQueriesValid.pure a
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at h0
    cases q with
    | inl bq =>
      cases bq with
      | inl n =>
        exact AllHkdfQueriesValid.unif_bind n k fun u => ih u (by simpa using h0.2 u)
      | inr pq =>
        exact AllHkdfQueriesValid.prim_bind pq k (ih _ (by simpa using h0.2 (primEvalVal P pq)))
    | inr rq =>
      rcases h0.1 with hnot | hpos
      · simp at hnot
      · omega

private def mapPrfCache (c : List (SignalPqxdh.Hndl.HkdfPrfQuery × DRKey)) :
    List (Bytes × DRKey) :=
  c.map (fun (q, dk) => (hkdfPrfQueryToPrefix q, dk))

private theorem find_mapPrfCache (c : List (SignalPqxdh.Hndl.HkdfPrfQuery × DRKey))
    (sq : SignalPqxdh.Hndl.HkdfPrfQuery) :
    ((mapPrfCache c).find? (fun (m, _) => m == hkdfPrfQueryToPrefix sq)).map Prod.snd =
      (c.find? (fun (q', _) => q' == sq)).map Prod.snd := by
  induction c with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨q', dk⟩
    simp only [mapPrfCache, List.map_cons, List.find?_cons]
    have hbeq : (hkdfPrfQueryToPrefix q' == hkdfPrfQueryToPrefix sq) = (q' == sq) := by
      cases h : (q' == sq)
      · have hne : q' ≠ sq := by simpa using h
        have hne' : hkdfPrfQueryToPrefix q' ≠ hkdfPrfQueryToPrefix sq :=
          fun heq => hne (hkdfPrfQueryToPrefix_inj heq)
        simp [hne']
      · have heq : q' = sq := by simpa using h
        subst heq; simp
    rw [hbeq]
    cases (q' == sq)
    · exact ih
    · rfl

private def hkdfPrfImpl1 (P : Primitives) (b : Bool) (ss : Bytes) :
    QueryImpl Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec
      (StateT (List (Bytes × DRKey)) ProbComp) := fun (.eval pfx) => do
  if b then return P.hkdfDerive96 (pfx ++ ss)
  else
    let cache ← get
    match cache.find? (fun (m, _) => m == pfx) with
    | some (_, dk) => return dk
    | none =>
      let dk ← liftM sampleDRKey96
      set ((pfx, dk) :: cache)
      return dk

private def hkdfPrfImpl2 (P : Primitives) (b : Bool) (ss : Bytes) :
    QueryImpl SignalPqxdh.Hndl.hkdfPrfSpec
      (StateT (List (SignalPqxdh.Hndl.HkdfPrfQuery × DRKey)) ProbComp) := fun sq => do
  if b then return P.hkdfDerive96 (sq.buildIkm ss)
  else
    let cache ← get
    match cache.find? (fun (q', _) => q' == sq) with
    | some (_, dk) => return dk
    | none =>
      let dk ← liftM sampleDRKey96
      set ((sq, dk) :: cache)
      return dk

private theorem simulateQ_hkdfPrf_pqxdh_eq_spec_of_valid {α : Type}
    (P : Primitives) (b : Bool) (ss : Bytes)
    {oa : OracleComp (PrimBaseSpec + Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec) α}
    (hv : AllHkdfQueriesValid P oa)
    (c : List (SignalPqxdh.Hndl.HkdfPrfQuery × DRKey)) :
    let full1 := (primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
        hkdfPrfImpl1 P b ss
    let full2 := (primBaseImpl P).liftTarget
        (StateT (List (SignalPqxdh.Hndl.HkdfPrfQuery × DRKey)) ProbComp) +
        hkdfPrfImpl2 P b ss
    (simulateQ full1 oa).run (mapPrfCache c) =
      (simulateQ full2 (hkdfPrfCompPqxdhToSpec oa)).run c >>=
        fun (a, c') => pure (a, mapPrfCache c') := by
  intro full1 full2
  induction hv generalizing c with
  | pure a =>
    simp [hkdfPrfCompPqxdhToSpec, simulateQ_pure, StateT.run_pure]
  | unif_bind n k _ ih =>
    unfold hkdfPrfCompPqxdhToSpec
    rw [simulateQ_bind, simulateQ_bind, simulateQ_bind]
    simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind]
    have hq1 : (full1 (.inl (.inl n))).run (mapPrfCache c) =
        ((liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _) >>=
          fun u => pure (u, mapPrfCache c)) := rfl
    have hq2 : (full2 (.inl (.inl n))).run c =
        ((liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _) >>=
          fun u => pure (u, c)) := rfl
    rw [hq1, hq2, bind_assoc, bind_assoc, bind_assoc]
    refine bind_congr fun u => ?_
    simp only [pure_bind]
    exact ih u c
  | prim_bind pq k _ ih =>
    unfold hkdfPrfCompPqxdhToSpec
    rw [simulateQ_bind, simulateQ_bind, simulateQ_bind]
    simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind]
    have hq1 : (full1 (.inl (.inr pq))).run (mapPrfCache c) =
        pure (primEvalVal P pq, mapPrfCache c) := by
      change (primImpl P pq >>= fun r => pure (r, mapPrfCache c)) = _
      rw [primImpl_eq_pure_primEvalVal, pure_bind]
    have hq2 : (full2 (.inl (.inr pq))).run c = pure (primEvalVal P pq, c) := by
      change (primImpl P pq >>= fun r => pure (r, c)) = _
      rw [primImpl_eq_pure_primEvalVal, pure_bind]
    rw [hq1, hq2, pure_bind, pure_bind]
    exact ih c
  | prf_bind pfx k hvalid _ ih =>
    obtain ⟨sq, hparse⟩ := Option.isSome_iff_exists.mp hvalid
    have hpfx : pfx = hkdfPrfQueryToPrefix sq := (parseHkdfPrfPrefix_eq_some_iff pfx sq).mp hparse
    unfold hkdfPrfCompPqxdhToSpec
    rw [simulateQ_bind, simulateQ_bind, simulateQ_bind]
    simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, hparse,
      StateT.run_bind]
    cases b with
    | true =>
      have h1 : (full1 (.inr (.eval pfx))).run (mapPrfCache c) =
          pure (P.hkdfDerive96 (pfx ++ ss), mapPrfCache c) := by
        change (hkdfPrfImpl1 P true ss (.eval pfx)).run (mapPrfCache c) = _
        simp [hkdfPrfImpl1, StateT.run_pure]
      have h2 : (full2 (.inr sq)).run c = pure (P.hkdfDerive96 (sq.buildIkm ss), c) := by
        change (hkdfPrfImpl2 P true ss sq).run c = _
        simp [hkdfPrfImpl2, StateT.run_pure]
      rw [h1, h2, pure_bind, pure_bind, hpfx, hkdfPrfQueryToPrefix_append]
      exact ih (P.hkdfDerive96 (sq.buildIkm ss)) c
    | false =>
      have hfind := find_mapPrfCache c sq
      cases hf2 : c.find? (fun (q', _) => q' == sq) with
      | some e2 =>
        rw [hf2] at hfind
        cases hf1 : (mapPrfCache c).find? (fun (m, _) => m == hkdfPrfQueryToPrefix sq) with
        | none => rw [hf1] at hfind; simp at hfind
        | some e1 =>
          rw [hf1] at hfind
          have hdk : e1.2 = e2.2 := by simpa using hfind
          have h1 : (full1 (.inr (.eval pfx))).run (mapPrfCache c) =
              pure (e1.2, mapPrfCache c) := by
            change (hkdfPrfImpl1 P false ss (.eval pfx)).run (mapPrfCache c) = _
            unfold hkdfPrfImpl1
            simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind,
              hpfx, hf1, StateT.run_pure]
          have h2 : (full2 (.inr sq)).run c = pure (e2.2, c) := by
            change (hkdfPrfImpl2 P false ss sq).run c = _
            unfold hkdfPrfImpl2
            simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind,
              hf2, StateT.run_pure]
          rw [h1, h2, pure_bind, pure_bind, hdk]
          exact ih e2.2 c
      | none =>
        rw [hf2] at hfind
        cases hf1 : (mapPrfCache c).find? (fun (m, _) => m == hkdfPrfQueryToPrefix sq) with
        | some e1 => rw [hf1] at hfind; simp at hfind
        | none =>
          have h1 : (full1 (.inr (.eval pfx))).run (mapPrfCache c) =
              (sampleDRKey96 >>= fun dk => pure (dk, mapPrfCache ((sq, dk) :: c))) := by
            change (hkdfPrfImpl1 P false ss (.eval pfx)).run (mapPrfCache c) = _
            unfold hkdfPrfImpl1
            simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind,
              hpfx, hf1]
            change (sampleDRKey96 >>= fun dk => pure (dk, (hkdfPrfQueryToPrefix sq, dk) :: mapPrfCache c)) = _
            rfl
          have h2 : (full2 (.inr sq)).run c =
              (sampleDRKey96 >>= fun dk => pure (dk, (sq, dk) :: c)) := by
            change (hkdfPrfImpl2 P false ss sq).run c = _
            unfold hkdfPrfImpl2
            simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind,
              hf2]
            rfl
          rw [h1, h2, bind_assoc, bind_assoc, bind_assoc]
          refine bind_congr fun dk => ?_
          simp only [pure_bind]
          exact ih dk ((sq, dk) :: c)

/-- Exact `hkdfPrfExp` equality (`#1591` → `#1580`) for any adversary whose reachable queries satisfy
`AllHkdfQueriesValid P`. -/
theorem hkdfPrfExp_pqxdh_eq_spec_of_valid (P : Primitives)
    (A : Computational.Proofs.Hndl.Pqxdh.Defs.HkdfPrfAdv)
    (hv : AllHkdfQueriesValid P A.run) :
    Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfExp P A =
      SignalPqxdh.Hndl.hkdfPrfExp P (hkdfPrfAdvPqxdhToSpec A) := by
  unfold Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfExp SignalPqxdh.Hndl.hkdfPrfExp
    hkdfPrfAdvPqxdhToSpec
  refine bind_congr fun b => bind_congr fun ss => ?_
  have hsim := simulateQ_hkdfPrf_pqxdh_eq_spec_of_valid P b ss hv []
  exact (congrArg (· >>= fun p => pure (p.1 == b)) hsim).trans (by rw [bind_assoc])

/-- Exact `HkdfPrf` advantage equality (`#1591` → `#1580`) under `AllHkdfQueriesValid P`. -/
theorem hkdfPrf_pqxdh_eq_spec_of_valid (P : Primitives)
    (A : Computational.Proofs.Hndl.Pqxdh.Defs.HkdfPrfAdv)
    (hv : AllHkdfQueriesValid P A.run) :
    Computational.Proofs.Hndl.Pqxdh.Defs.HkdfPrf P A =
      SignalPqxdh.Hndl.HkdfPrf P (hkdfPrfAdvPqxdhToSpec A) := by
  unfold Computational.Proofs.Hndl.Pqxdh.Defs.HkdfPrf SignalPqxdh.Hndl.HkdfPrf
  rw [hkdfPrfExp_pqxdh_eq_spec_of_valid P A hv]

private theorem allHkdfQueriesValid_hkdfPrfCompSpecToPqxdh {α : Type} (P : Primitives)
    (oa : OracleComp (PrimBaseSpec + SignalPqxdh.Hndl.hkdfPrfSpec) α) :
    AllHkdfQueriesValid P (hkdfPrfCompSpecToPqxdh oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    simpa [hkdfPrfCompSpecToPqxdh, simulateQ_pure] using AllHkdfQueriesValid.pure (P := P) a
  | query_bind q k ih =>
    unfold hkdfPrfCompSpecToPqxdh
    rw [simulateQ_bind]
    cases q with
    | inl bq =>
      cases bq with
      | inl n =>
        simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
        exact AllHkdfQueriesValid.unif_bind n _ fun u => ih u
      | inr pq =>
        simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
        exact AllHkdfQueriesValid.prim_bind pq _ (ih _)
    | inr sq =>
      simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
      exact AllHkdfQueriesValid.prf_bind (hkdfPrfQueryToPrefix sq) _
        (by rw [parseHkdfPrfPrefix_toPrefix]; rfl) fun dk => ih dk

private theorem hkdfPrfCompPqxdhToSpec_comp_specToPqxdh {α : Type}
    (oa : OracleComp (PrimBaseSpec + SignalPqxdh.Hndl.hkdfPrfSpec) α) :
    hkdfPrfCompPqxdhToSpec (hkdfPrfCompSpecToPqxdh oa) = oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [hkdfPrfCompSpecToPqxdh, hkdfPrfCompPqxdhToSpec, simulateQ_pure]
  | query_bind q k ih =>
    unfold hkdfPrfCompSpecToPqxdh hkdfPrfCompPqxdhToSpec
    rw [simulateQ_bind, simulateQ_bind]
    cases q with
    | inl bq =>
      simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
      exact bind_congr fun r => ih r
    | inr sq =>
      simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
        parseHkdfPrfPrefix_toPrefix]
      exact bind_congr fun r => ih r

/-- Exact `HkdfPrf` advantage equality (`#1580` → `#1591`) for every `#1580` adversary. -/
theorem hkdfPrf_spec_eq_pqxdh (P : Primitives) (A : SignalPqxdh.Hndl.HkdfPrfAdv) :
    SignalPqxdh.Hndl.HkdfPrf P A =
      Computational.Proofs.Hndl.Pqxdh.Defs.HkdfPrf P (hkdfPrfAdvSpecToPqxdh A) := by
  rw [hkdfPrf_pqxdh_eq_spec_of_valid P (hkdfPrfAdvSpecToPqxdh A)
    (allHkdfQueriesValid_hkdfPrfCompSpecToPqxdh P A.run)]
  have hEq : hkdfPrfAdvPqxdhToSpec (hkdfPrfAdvSpecToPqxdh A) = A := by
    cases A with
    | mk run q_prf q_prim =>
      unfold hkdfPrfAdvPqxdhToSpec hkdfPrfAdvSpecToPqxdh
      congr 1
      exact hkdfPrfCompPqxdhToSpec_comp_specToPqxdh run
  rw [hEq]

/-! ## 4. Proving `AllHkdfQueriesValid P` for `#1591`'s Straight-Line PRF Reduction -/

private theorem allHkdfQueriesValid_primChalQ_bind {P : Primitives} {α : Type} (pq : PrimQuery)
    {k : primSpec.Range pq →
      OracleComp (PrimBaseSpec + Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec) α}
    (hk : AllHkdfQueriesValid P (k (primEvalVal P pq))) :
    AllHkdfQueriesValid P
      (primChalQ (C := Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec) pq >>= k) :=
  AllHkdfQueriesValid.prim_bind pq k hk

private theorem allHkdfQueriesValid_chalQ {P : Primitives} (pfx : Bytes)
    (hv : (parseHkdfPrfPrefix pfx).isSome = true) :
    AllHkdfQueriesValid P
      (chalQ (C := Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec) (.eval pfx)) := by
  change AllHkdfQueriesValid P
    (liftM (OracleSpec.query
      (spec := PrimBaseSpec + Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec)
      (.inr (.eval pfx))) >>= pure)
  exact AllHkdfQueriesValid.prf_bind pfx pure hv (fun dk => AllHkdfQueriesValid.pure dk)

private theorem allHkdfQueriesValid_runWithFuel {P : Primitives} {ι : Type}
    {spec : OracleSpec.{0, 0} ι} {σ : Type}
    (step : (q : ι) → σ →
      OracleComp (PrimBaseSpec + Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec)
        (spec.Range q × σ))
    (hstep : ∀ q s, AllHkdfQueriesValid P (step q s))
    (oa : OracleComp (unifSpec + spec) Bool) (st : σ) (fuel : ℕ) :
    AllHkdfQueriesValid P (runWithFuel step oa st fuel) := by
  induction oa using OracleComp.inductionOn generalizing st fuel with
  | pure b =>
    rw [runWithFuel_pure]
    exact AllHkdfQueriesValid.pure (b, st)
  | query_bind q k ih =>
    cases q with
    | inl uq =>
      rw [runWithFuel_query_inl_bind]
      exact (allHkdfQueriesValid_of_no_right (isQueryBoundP_embedUnifTo_right _)).bind
        (fun u => ih u st fuel)
    | inr gq =>
      cases fuel with
      | zero => exact AllHkdfQueriesValid.pure (false, st)
      | succ f =>
        rw [runWithFuel_query_inr_bind]
        exact (hstep gq st).bind (fun p => ih p.1 p.2 f)

private theorem allHkdfQueriesValid_hkdfPrfInitStepPrim {P : Primitives} (hDh : WellFormedDh P)
    (S : Setup) (b : QueryBudget) (ekSks ekPks : Fin S.N_send_tot → Bytes)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes) (kVal : ℕ)
    (sid : SignalPqxdh.SessionId S) (u : Fin S.N_id) (sSlot : Fin S.N_send_tot)
    (bundle : SignalPqxdh.PreKeyBundleInput)
    (pst : Computational.Proofs.Hndl.Pqxdh.HybridsDefs.HndlPrfState S) :
    AllHkdfQueriesValid P
      (hkdfPrfInitStepPrim S b ekSks ekPks kemEncs randSs kVal sid u sSlot bundle pst) := by
  unfold hkdfPrfInitStepPrim
  dsimp only
  split_ifs
  · exact AllHkdfQueriesValid.pure _
  · cases pst.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none => exact AllHkdfQueriesValid.pure _
    | some uP =>
      refine (allHkdfQueriesValid_of_no_right (koskBundleOkPrim_bounded _ _ _ _ _).2).bind fun okB => ?_
      split_ifs
      · exact AllHkdfQueriesValid.pure _
      · refine (allHkdfQueriesValid_of_no_right (resolveSigPkPrim_bounded _ _).2).bind fun _ => ?_
        refine allHkdfQueriesValid_primChalQ_bind _ ?_
        refine allHkdfQueriesValid_primChalQ_bind _ ?_
        split_ifs
        · exact AllHkdfQueriesValid.pure _
        · refine allHkdfQueriesValid_primChalQ_bind _ ?_
          refine allHkdfQueriesValid_primChalQ_bind _ ?_
          refine allHkdfQueriesValid_primChalQ_bind _ ?_
          have hLen1 : (primEvalVal P (.x25519 uP.2.secIKA0 bundle.spkB)).length = 32 :=
            hDh.x25519_len _ _
          have hLen2 : (primEvalVal P (.x25519 (ekSks sSlot) bundle.ikB)).length = 32 :=
            hDh.x25519_len _ _
          have hLen3 : (primEvalVal P (.x25519 (ekSks sSlot) bundle.spkB)).length = 32 :=
            hDh.x25519_len _ _
          have hTail : ∀ (dh4? : Option Bytes),
              (∀ dh4, dh4? = some dh4 → dh4.length = 32) →
              AllHkdfQueriesValid P
                ((let dhPfx := buildDhPrefix
                    (primEvalVal P (.x25519 uP.2.secIKA0 bundle.spkB))
                    (primEvalVal P (.x25519 (ekSks sSlot) bundle.ikB))
                    (primEvalVal P (.x25519 (ekSks sSlot) bundle.spkB)) dh4?
                  match Computational.Proofs.Hndl.Pqxdh.HybridsDefs.findHonestBundleIdx S
                      pst.base.spkBundles bundle.pqspkB with
                  | some bIdx =>
                    let idx := Computational.Proofs.Hndl.Pqxdh.Defs.pairFlatIdx S bIdx sSlot
                    match kemEncs idx with
                    | none => pure none
                    | some (_, ct) =>
                      if idx.val < kVal then
                        embedUnifTo (Computational.Proofs.Hndl.Pqxdh.HybridsDefs.evalPrfCache
                          pst.prfCache (idx.val, dhPfx)) >>= fun (dk, cache') =>
                        pure (some (dk, ct, cache'))
                      else if idx.val == kVal then
                        chalQ (C := Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec) (.eval dhPfx) >>=
                          fun dk => pure (some (dk, ct, pst.prfCache))
                      else
                        primChalQ (.hkdfDerive96 (dhPfx ++ randSs idx)) >>= fun dk =>
                        pure (some (dk, ct, pst.prfCache))
                  | none =>
                    embedUnifTo SignalPqxdh.sampleCoins32 >>= fun kemCoins =>
                    primChalQ (.kemEncaps bundle.pqspkB kemCoins) >>= fun kemRes =>
                    match kemRes with
                    | none => pure none
                    | some (ss0, ct) =>
                      primChalQ (.hkdfDerive96 (dhPfx ++ ss0)) >>= fun dk =>
                      pure (some (dk, ct, pst.prfCache))) >>= fun res? =>
                  match res? with
                  | none => pure (.noneResp, pst)
                  | some (drKeyReal, kemCt, prfCache') =>
                    Computational.Proofs.Hndl.Pqxdh.PrimSimBase.finishInitiatePrim S sid uP.2 bundle
                      (ekSks sSlot) (ekPks sSlot) kemCt drKeyReal pst.base >>= fun (resp, st') =>
                    pure (resp, { base := st', prfCache := prfCache' })) := by
            intro dh4? hLen4
            have hValidPfx : (parseHkdfPrfPrefix (buildDhPrefix
                (primEvalVal P (.x25519 uP.2.secIKA0 bundle.spkB))
                (primEvalVal P (.x25519 (ekSks sSlot) bundle.ikB))
                (primEvalVal P (.x25519 (ekSks sSlot) bundle.spkB)) dh4?)).isSome = true := by
              cases dh4? with
              | none =>
                rw [parseHkdfPrfPrefix_buildDhPrefix_none hLen1 hLen2 hLen3]; rfl
              | some dh4 =>
                rw [parseHkdfPrfPrefix_buildDhPrefix_some hLen1 hLen2 hLen3 (hLen4 dh4 rfl)]; rfl
            refine AllHkdfQueriesValid.bind ?_ fun res? => ?_
            · cases Computational.Proofs.Hndl.Pqxdh.HybridsDefs.findHonestBundleIdx S
                  pst.base.spkBundles bundle.pqspkB with
              | none =>
                refine (allHkdfQueriesValid_of_no_right (isQueryBoundP_embedUnifTo_right _)).bind fun _ => ?_
                refine allHkdfQueriesValid_primChalQ_bind _ ?_
                cases primEvalVal P (.kemEncaps bundle.pqspkB _) with
                | none => exact AllHkdfQueriesValid.pure _
                | some _ => exact allHkdfQueriesValid_primChalQ_bind _ (AllHkdfQueriesValid.pure _)
              | some bIdx =>
                dsimp only
                cases kemEncs (Computational.Proofs.Hndl.Pqxdh.Defs.pairFlatIdx S bIdx sSlot) with
                | none => exact AllHkdfQueriesValid.pure _
                | some _ =>
                  split_ifs
                  · exact (allHkdfQueriesValid_of_no_right (isQueryBoundP_embedUnifTo_right _)).bind
                      fun _ => AllHkdfQueriesValid.pure _
                  · exact (allHkdfQueriesValid_chalQ _ hValidPfx).bind
                      fun _ => AllHkdfQueriesValid.pure _
                  · exact allHkdfQueriesValid_primChalQ_bind _ (AllHkdfQueriesValid.pure _)
            · cases res? with
              | none => exact AllHkdfQueriesValid.pure _
              | some t =>
                exact (allHkdfQueriesValid_of_no_right
                  (finishInitiatePrim_bounded _ _ _ _ _ _ _ _ _).2).bind fun _ =>
                    AllHkdfQueriesValid.pure _
          cases bundle.opkB? with
          | none =>
            simp only [pure_bind]
            exact hTail none (by intro _ h; cases h)
          | some p =>
            simp only [bind_assoc]
            refine allHkdfQueriesValid_primChalQ_bind _ ?_
            simp only [pure_bind]
            exact hTail (some _) (by intro _ h; cases h; exact hDh.x25519_len _ _)

private theorem allHkdfQueriesValid_hkdfPrfAcceptOpkStepPrim {P : Primitives} (hDh : WellFormedDh P)
    (S : Setup) (b : QueryBudget)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes) (kVal : ℕ)
    (kB : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (hdr : SignalPqxdh.HandshakeHdr)
    (pst : Computational.Proofs.Hndl.Pqxdh.HybridsDefs.HndlPrfState S) :
    AllHkdfQueriesValid P
      (hkdfPrfAcceptOpkStepPrim S b kemEncs randSs kVal kB j o hdr pst) := by
  unfold hkdfPrfAcceptOpkStepPrim
  dsimp only
  split_ifs
  · exact AllHkdfQueriesValid.pure _
  · exact AllHkdfQueriesValid.pure _
  · refine (allHkdfQueriesValid_of_no_right (koskSenderOkPrim_bounded _ _ _).2).bind fun _ => ?_
    split_ifs
    · exact AllHkdfQueriesValid.pure _
    · cases pst.base.principals.find? (fun (idx, _) => idx == kB.val) with
      | none => exact AllHkdfQueriesValid.pure _
      | some kP =>
        cases pst.base.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
        | none => exact AllHkdfQueriesValid.pure _
        | some bP =>
          cases pst.base.opkEntries.find? (fun (idx, _) => idx == (kB.val, j.val, o.val)) with
          | none => exact AllHkdfQueriesValid.pure _
          | some oP =>
            dsimp only
            split_ifs
            · exact AllHkdfQueriesValid.pure _
            · refine (allHkdfQueriesValid_of_no_right (acceptKeysPreChecksPrim_bounded _).2).bind
                fun _ => ?_
              split_ifs
              · exact AllHkdfQueriesValid.pure _
              · refine allHkdfQueriesValid_primChalQ_bind _ ?_
                refine allHkdfQueriesValid_primChalQ_bind _ ?_
                refine allHkdfQueriesValid_primChalQ_bind _ ?_
                refine allHkdfQueriesValid_primChalQ_bind _ ?_
                have hValidPfx : (parseHkdfPrfPrefix (buildDhPrefix
                    (primEvalVal P (.x25519 bP.2.spkSk hdr.ikAPk))
                    (primEvalVal P (.x25519 kP.2.secIKA0 hdr.ekAPk))
                    (primEvalVal P (.x25519 bP.2.spkSk hdr.ekAPk))
                    (some (primEvalVal P (.x25519 oP.2.opkSk hdr.ekAPk))))).isSome = true := by
                  dsimp only [primEvalVal]
                  rw [parseHkdfPrfPrefix_buildDhPrefix_some (hDh.x25519_len _ _)
                    (hDh.x25519_len _ _) (hDh.x25519_len _ _) (hDh.x25519_len _ _)]
                  rfl
                refine AllHkdfQueriesValid.bind ?_ fun dk? => ?_
                · cases Computational.Proofs.Hndl.Pqxdh.Hop3HkdfPrf.findHonestCtSlotPrecomp S
                      kemEncs (Computational.Proofs.Hndl.Pqxdh.Defs.spkFlatIdx S kB j) hdr.kemCt with
                  | none =>
                    refine allHkdfQueriesValid_primChalQ_bind _ ?_
                    cases primEvalVal P (.kemDecaps bP.2.pqspkSk hdr.kemCt) with
                    | none => exact AllHkdfQueriesValid.pure _
                    | some _ => exact allHkdfQueriesValid_primChalQ_bind _ (AllHkdfQueriesValid.pure _)
                  | some s =>
                    dsimp only
                    split_ifs
                    · exact (allHkdfQueriesValid_of_no_right (isQueryBoundP_embedUnifTo_right _)).bind
                        fun _ => AllHkdfQueriesValid.pure _
                    · exact (allHkdfQueriesValid_chalQ _ hValidPfx).bind
                        fun _ => AllHkdfQueriesValid.pure _
                    · exact allHkdfQueriesValid_primChalQ_bind _ (AllHkdfQueriesValid.pure _)
                · cases dk? with
                  | none => exact AllHkdfQueriesValid.pure _
                  | some _ =>
                    refine (allHkdfQueriesValid_of_no_right
                      (findHonestPrincipalPrim_bounded _ _).2).bind fun hp => ?_
                    refine (allHkdfQueriesValid_of_no_right
                      (recordKeyIndRespPrim_bounded _ _).2).bind fun _ => ?_
                    cases hp <;> exact AllHkdfQueriesValid.pure _

private theorem allHkdfQueriesValid_hkdfPrfAcceptNoOpkStepPrim {P : Primitives}
    (hDh : WellFormedDh P) (S : Setup) (b : QueryBudget)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes) (kVal : ℕ)
    (kB : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk)
    (hdr : SignalPqxdh.HandshakeHdr)
    (pst : Computational.Proofs.Hndl.Pqxdh.HybridsDefs.HndlPrfState S) :
    AllHkdfQueriesValid P
      (hkdfPrfAcceptNoOpkStepPrim S b kemEncs randSs kVal kB j l hdr pst) := by
  unfold hkdfPrfAcceptNoOpkStepPrim
  dsimp only
  split_ifs
  · exact AllHkdfQueriesValid.pure _
  · exact AllHkdfQueriesValid.pure _
  · refine (allHkdfQueriesValid_of_no_right (koskSenderOkPrim_bounded _ _ _).2).bind fun _ => ?_
    split_ifs
    · exact AllHkdfQueriesValid.pure _
    · cases pst.base.principals.find? (fun (idx, _) => idx == kB.val) with
      | none => exact AllHkdfQueriesValid.pure _
      | some kP =>
        cases pst.base.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
        | none => exact AllHkdfQueriesValid.pure _
        | some bP =>
          refine (allHkdfQueriesValid_of_no_right (acceptKeysPreChecksPrim_bounded _).2).bind
            fun _ => ?_
          split_ifs
          · exact AllHkdfQueriesValid.pure _
          · refine allHkdfQueriesValid_primChalQ_bind _ ?_
            refine allHkdfQueriesValid_primChalQ_bind _ ?_
            refine allHkdfQueriesValid_primChalQ_bind _ ?_
            have hValidPfx : (parseHkdfPrfPrefix (buildDhPrefix
                (primEvalVal P (.x25519 bP.2.spkSk hdr.ikAPk))
                (primEvalVal P (.x25519 kP.2.secIKA0 hdr.ekAPk))
                (primEvalVal P (.x25519 bP.2.spkSk hdr.ekAPk)) none)).isSome = true := by
              dsimp only [primEvalVal]
              rw [parseHkdfPrfPrefix_buildDhPrefix_none (hDh.x25519_len _ _)
                (hDh.x25519_len _ _) (hDh.x25519_len _ _)]
              rfl
            refine AllHkdfQueriesValid.bind ?_ fun dk? => ?_
            · cases Computational.Proofs.Hndl.Pqxdh.Hop3HkdfPrf.findHonestCtSlotPrecomp S
                  kemEncs (Computational.Proofs.Hndl.Pqxdh.Defs.spkFlatIdx S kB j) hdr.kemCt with
              | none =>
                refine allHkdfQueriesValid_primChalQ_bind _ ?_
                cases primEvalVal P (.kemDecaps bP.2.pqspkSk hdr.kemCt) with
                | none => exact AllHkdfQueriesValid.pure _
                | some _ => exact allHkdfQueriesValid_primChalQ_bind _ (AllHkdfQueriesValid.pure _)
              | some s =>
                dsimp only
                split_ifs
                · exact (allHkdfQueriesValid_of_no_right (isQueryBoundP_embedUnifTo_right _)).bind
                    fun _ => AllHkdfQueriesValid.pure _
                · exact (allHkdfQueriesValid_chalQ _ hValidPfx).bind
                    fun _ => AllHkdfQueriesValid.pure _
                · exact allHkdfQueriesValid_primChalQ_bind _ (AllHkdfQueriesValid.pure _)
            · cases dk? with
              | none => exact AllHkdfQueriesValid.pure _
              | some _ =>
                refine (allHkdfQueriesValid_of_no_right
                  (findHonestPrincipalPrim_bounded _ _).2).bind fun hp => ?_
                refine (allHkdfQueriesValid_of_no_right
                  (recordKeyIndRespPrim_bounded _ _).2).bind fun _ => ?_
                cases hp <;> exact AllHkdfQueriesValid.pure _

private theorem allHkdfQueriesValid_hkdfPrfStepPrim {P : Primitives} (hDh : WellFormedDh P)
    (S : Setup) (b : QueryBudget)
    (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
    (ekSks ekPks : Fin S.N_send_tot → Bytes)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (kVal : ℕ) (q : KeyIndQuery S)
    (pst : Computational.Proofs.Hndl.Pqxdh.HybridsDefs.HndlPrfState S) :
    AllHkdfQueriesValid P
      (hkdfPrfStepPrim S b kemKeys ekSks ekPks kemEncs randSs kVal q pst) := by
  cases q with
  | initiateOPK u i bundle =>
    dsimp only [hkdfPrfStepPrim]
    split_ifs
    · exact AllHkdfQueriesValid.pure _
    · exact allHkdfQueriesValid_hkdfPrfInitStepPrim hDh S b ekSks ekPks kemEncs randSs kVal _ u _
        bundle pst
  | initiateNoOPK u i bundle =>
    dsimp only [hkdfPrfStepPrim]
    split_ifs
    · exact AllHkdfQueriesValid.pure _
    · exact allHkdfQueriesValid_hkdfPrfInitStepPrim hDh S b ekSks ekPks kemEncs randSs kVal _ u _
        bundle pst
  | acceptOPK kB j o hdr =>
    exact allHkdfQueriesValid_hkdfPrfAcceptOpkStepPrim hDh S b kemEncs randSs kVal kB j o hdr pst
  | acceptNoOPK kB j l hdr =>
    exact allHkdfQueriesValid_hkdfPrfAcceptNoOpkStepPrim hDh S b kemEncs randSs kVal kB j l hdr pst
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | testSession _ | roQuery _
  | revealDhSecrets | revealSessionKey _ | registerKey _ | revealSpkSk _ _ =>
    dsimp only [hkdfPrfStepPrim]
    exact (allHkdfQueriesValid_of_no_right
      (commonStepPrim_bounded S kemKeys _ pst.base).2).bind fun _ => AllHkdfQueriesValid.pure _

private theorem allHkdfQueriesValid_hndlHkdfPrfRedBody {P : Primitives} (hDh : WellFormedDh P)
    (S : Setup) (b : QueryBudget) (A : KeyIndAdversary S)
    (k : Fin (S.N_spk_tot * S.N_send_tot)) :
    AllHkdfQueriesValid P (hndlHkdfPrfRedBody S b A k) := by
  unfold hndlHkdfPrfRedBody
  refine (allHkdfQueriesValid_of_no_right
    (mapFinPrim_bounded S.N_spk_tot _ 1 0 (fun _ => sampleKemKeyGenPrim_bounded)).2).bind fun kemKeys => ?_
  refine (allHkdfQueriesValid_of_no_right (isQueryBoundP_embedUnifTo_right _)).bind fun ekSks => ?_
  refine (allHkdfQueriesValid_of_no_right
    (mapFinPrim_bounded S.N_send_tot _ 1 0
      (fun s => IsPrimRightBounded.primQ (.x25519Base (ekSks s)))).2).bind fun ekPks => ?_
  refine (allHkdfQueriesValid_of_no_right (isQueryBoundP_embedUnifTo_right _)).bind fun kemCoins => ?_
  refine (allHkdfQueriesValid_of_no_right
    (mapFinPrim_bounded (S.N_spk_tot * S.N_send_tot) _ 1 0
      (fun idx => IsPrimRightBounded.primQ
        (.kemEncaps (kemKeys (Computational.Proofs.Hndl.Pqxdh.HybridsDefs.pairUnflat S idx).1).1
          (kemCoins idx)))).2).bind fun kemEncs => ?_
  refine (allHkdfQueriesValid_of_no_right (isQueryBoundP_embedUnifTo_right _)).bind fun randSsBase => ?_
  split_ifs
  · exact allHkdfQueriesValid_of_no_right (isQueryBoundP_embedUnifTo_right _)
  · refine (allHkdfQueriesValid_of_no_right (isQueryBoundP_embedUnifTo_right _)).bind fun secb => ?_
    refine (allHkdfQueriesValid_runWithFuel _
      (fun q pst => allHkdfQueriesValid_hkdfPrfStepPrim hDh S b kemKeys ekSks ekPks kemEncs
        randSsBase k.val q pst)
      A.run _ b.q_total).bind fun res => ?_
    refine (allHkdfQueriesValid_of_no_right (allTestedCleanHndlPrim_bounded _).2).bind fun clean => ?_
    split_ifs
    · exact allHkdfQueriesValid_of_no_right (isQueryBoundP_embedUnifTo_right _)
    · exact AllHkdfQueriesValid.pure _

/-! ## 5. Spec-Typed `#1591` Reductions (`#1580` Game Types) & `#1586` Handshake Discharge -/

/-- Proof-irrelevant `#1591` `KemIndCcaAdv` reduction taking a plain `KeyIndAdversary S`. -/
@[expose] def hndlKemCcaRedRaw (S : Setup) (b : QueryBudget) (A : KeyIndAdversary S) :
    Computational.Proofs.Hndl.Pqxdh.Defs.KemIndCcaAdv where
  run pkStar ctStar ssStar :=
    if hM : S.N_spk_tot * S.N_send_tot = 0 then
      embedUnifTo ($ᵗ Bool)
    else
      haveI : NeZero (S.N_spk_tot * S.N_send_tot) := ⟨hM⟩
      embedUnifTo (sampleFin (S.N_spk_tot * S.N_send_tot)) >>= fun k =>
        hndlKemCcaRedBody S b A k pkStar ctStar ssStar
  q_dec  := b.q_total
  q_prim := hndlRedPrimBudget S b

/-- Proof-irrelevant `#1591` `HkdfPrfAdv` reduction taking a plain `KeyIndAdversary S`. -/
@[expose] def hndlHkdfPrfRedRaw (S : Setup) (b : QueryBudget) (A : KeyIndAdversary S) :
    Computational.Proofs.Hndl.Pqxdh.Defs.HkdfPrfAdv where
  run :=
    if hM : S.N_spk_tot * S.N_send_tot = 0 then
      embedUnifTo ($ᵗ Bool)
    else
      haveI : NeZero (S.N_spk_tot * S.N_send_tot) := ⟨hM⟩
      embedUnifTo (sampleFin (S.N_spk_tot * S.N_send_tot)) >>= fun k =>
        hndlHkdfPrfRedBody S b A k
  q_prf  := b.q_total
  q_prim := hndlRedPrimBudget S b

private theorem hndlKemCcaRed_eq_raw (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    hndlKemCcaRed S b A = hndlKemCcaRedRaw S b A.1 := rfl

private theorem hndlHkdfPrfRed_eq_raw (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    hndlHkdfPrfRed S b A = hndlHkdfPrfRedRaw S b A.1 := rfl

/-- Universal 1-query ciphertext-collision adversary typed over `#1580`'s
`SignalPqxdh.Hndl.KemIndCcaAdv` (`q_dec = 0`, `q_prim = 1`). -/
@[expose] def hndlCtCollSpecAdv : SignalPqxdh.Hndl.KemIndCcaAdv :=
  kemCcaAdvPqxdhToSpec ctCollAdv

/-- Straight-line KEM IND-CCA2 reduction from `#1591`, typed over `#1580`'s
`SignalPqxdh.Hndl.KemIndCcaAdv` and taking a plain `KeyIndAdversary S` (proof-irrelevant in
`QueryBounded`). -/
@[expose] def hndlKemCcaSpecAdv (S : Setup) (b : QueryBudget) (A : KeyIndAdversary S) :
    SignalPqxdh.Hndl.KemIndCcaAdv :=
  kemCcaAdvPqxdhToSpec (hndlKemCcaRedRaw S b A)

/-- Straight-line standard-model HKDF-PRF reduction from `#1591`, typed over `#1580`'s
`SignalPqxdh.Hndl.HkdfPrfAdv` and taking a plain `KeyIndAdversary S` (proof-irrelevant in
`QueryBounded`). -/
@[expose] def hndlHkdfPrfSpecAdv (S : Setup) (b : QueryBudget) (A : KeyIndAdversary S) :
    SignalPqxdh.Hndl.HkdfPrfAdv :=
  hkdfPrfAdvPqxdhToSpec (hndlHkdfPrfRedRaw S b A)

theorem hndlCtCollSpecAdv_bounded :
    hndlCtCollSpecAdv.Bounded ∧
    hndlCtCollSpecAdv.q_dec = 0 ∧
    hndlCtCollSpecAdv.q_prim = 1 :=
  ⟨kemCcaAdvPqxdhToSpec_bounded ctCollAdv_bounded, rfl, rfl⟩

theorem hndlKemCcaSpecAdv_bounded (S : Setup) (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) :
    (hndlKemCcaSpecAdv S b A.1).Bounded ∧
    (hndlKemCcaSpecAdv S b A.1).q_dec ≤ b.q_total ∧
    (hndlKemCcaSpecAdv S b A.1).q_prim ≤ hndlRedPrimBudget S b := by
  have h := hndlKemCcaRed_bounded S b A
  rw [hndlKemCcaRed_eq_raw] at h
  exact ⟨kemCcaAdvPqxdhToSpec_bounded h.1, h.2.1, h.2.2⟩

theorem hndlHkdfPrfSpecAdv_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    (hndlHkdfPrfSpecAdv S b A.1).Bounded ∧
    (hndlHkdfPrfSpecAdv S b A.1).q_prf ≤ b.q_total ∧
    (hndlHkdfPrfSpecAdv S b A.1).q_prim ≤ hndlRedPrimBudget S b := by
  have h := hndlHkdfPrfRed_bounded S b A
  rw [hndlHkdfPrfRed_eq_raw] at h
  exact ⟨hkdfPrfAdvPqxdhToSpec_bounded h.1, h.2.1, h.2.2⟩

/-! ### 5a. `Primitives`-Agnostic `primSpec`-Routed `.roQuery` Reductions (`#1586` Seam) -/

/-- Per-query dispatch step for `hndlKemCcaPrimRoSpecAdv`: identical to `kemCcaStepPrim`, except
`.roQuery secrets` is routed directly through `primSpec.hkdfDerive96 secrets` rather than
returning `.noneResp`. Completely `Primitives`-agnostic and matches `#1586`'s
`CompCli.Defs.pqxdhKeyIndImpl1KeyHndl` for arbitrary `b.q_ro ≥ 0`. -/
@[expose] def kemCcaStepPrimWithRo (S : Setup) (b : QueryBudget)
    (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
    (ekSks ekPks : Fin S.N_send_tot → Bytes)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (kVal : Nat) (bStar : Fin S.N_spk_tot) (ctStar ssStar : Bytes)
    (q : KeyIndQuery S) (st : KeyIndState S) :
    OracleComp (PrimBaseSpec + Computational.Proofs.Hndl.Pqxdh.Defs.kemCcaSpec)
      (KeyIndResponse × KeyIndState S) :=
  match q with
  | .roQuery secrets =>
    primChalQ (C := Computational.Proofs.Hndl.Pqxdh.Defs.kemCcaSpec) (.hkdfDerive96 secrets) >>=
      fun dk => pure (.drKeyResp dk, st)
  | q => kemCcaStepPrim S b kemKeys ekSks ekPks kemEncs randSs kVal bStar ctStar ssStar q st

/-- Body of `hndlKemCcaPrimRoSpecAdv` at fixed pair index `k : Fin (S.N_spk_tot * S.N_send_tot)`. -/
@[expose] def hndlKemCcaPrimRoRedBody (S : Setup) (b : QueryBudget) (A : KeyIndAdversary S)
    (k : Fin (S.N_spk_tot * S.N_send_tot)) (pkStar ctStar ssStar : Bytes) :
    OracleComp (PrimBaseSpec + Computational.Proofs.Hndl.Pqxdh.Defs.kemCcaSpec) Bool :=
  let (bStar, _) := pairUnflat S k
  mapFinPrim S.N_spk_tot
    (fun _ => sampleKemKeyGenPrim (C := Computational.Proofs.Hndl.Pqxdh.Defs.kemCcaSpec)) >>=
    fun kemKeysBase =>
  let kemKeys := Function.update kemKeysBase bStar (pkStar, ([] : Bytes))
  embedUnifTo (sampleFinVec S.N_send_tot sampleScalar32) >>= fun ekSks =>
  mapFinPrim S.N_send_tot (fun s => primChalQ (.x25519Base (ekSks s))) >>= fun ekPks =>
  embedUnifTo (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32) >>= fun kemCoins =>
  mapFinPrim (S.N_spk_tot * S.N_send_tot) (fun idx =>
    if idx == k then pure (some (ssStar, ctStar))
    else
      let p := pairUnflat S idx
      primChalQ (.kemEncaps (kemKeys p.1).1 (kemCoins idx))) >>= fun kemEncs =>
  embedUnifTo (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32) >>= fun randSs =>
  if hasBadPrecompTable S kemKeys ekPks kemEncs then
    embedUnifTo ($ᵗ Bool)
  else
    embedUnifTo ($ᵗ Bool) >>= fun secb =>
    runWithFuel
      (kemCcaStepPrimWithRo S b kemKeys ekSks ekPks kemEncs randSs k.val bStar ctStar ssStar)
      A.run (KeyIndState.empty S secb) b.q_total >>= fun (b', finalSt) =>
    allTestedCleanHndlPrim finalSt >>= fun clean =>
    if !clean then embedUnifTo ($ᵗ Bool)
    else pure (b' == secb)

/-- Raw `#1591`-typed `KemIndCcaAdv` routing `.roQuery` through `primSpec.hkdfDerive96`. -/
@[expose] def hndlKemCcaPrimRoRedRaw (S : Setup) (b : QueryBudget) (A : KeyIndAdversary S) :
    Computational.Proofs.Hndl.Pqxdh.Defs.KemIndCcaAdv where
  run pkStar ctStar ssStar :=
    if hM : S.N_spk_tot * S.N_send_tot = 0 then
      embedUnifTo ($ᵗ Bool)
    else
      haveI : NeZero (S.N_spk_tot * S.N_send_tot) := ⟨hM⟩
      embedUnifTo (sampleFin (S.N_spk_tot * S.N_send_tot)) >>= fun k =>
        hndlKemCcaPrimRoRedBody S b A k pkStar ctStar ssStar
  q_dec  := b.q_total
  q_prim := hndlRedPrimBudget S b

/-- `Primitives`-agnostic KEM IND-CCA2 reduction typed over `#1580`'s
`SignalPqxdh.Hndl.KemIndCcaAdv` that routes `.roQuery secrets` directly through
`primSpec.hkdfDerive96 secrets` (charging `≤ 1 ≤ hndlStepPrimBudget S b` primitive query per
`.roQuery`, preserving `q_dec ≤ b.q_total` and `q_prim ≤ hndlRedPrimBudget S b` for all
`b.q_ro ≥ 0`). -/
@[expose] def hndlKemCcaPrimRoSpecAdv (S : Setup) (b : QueryBudget) (A : KeyIndAdversary S) :
    SignalPqxdh.Hndl.KemIndCcaAdv :=
  kemCcaAdvPqxdhToSpec (hndlKemCcaPrimRoRedRaw S b A)

/-- Per-query dispatch step for `hndlHkdfPrfPrimRoSpecAdv`: identical to `hkdfPrfStepPrim`, except
`.roQuery secrets` is routed directly through `primSpec.hkdfDerive96 secrets` rather than
returning `.noneResp`. Completely `Primitives`-agnostic and matches `#1586`'s
`CompCli.Defs.pqxdhKeyIndImpl1KeyHndl` for arbitrary `b.q_ro ≥ 0`. -/
@[expose] def hkdfPrfStepPrimWithRo (S : Setup) (b : QueryBudget)
    (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
    (ekSks ekPks : Fin S.N_send_tot → Bytes)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (kVal : ℕ) (q : KeyIndQuery S) (pst : HndlPrfState S) :
    OracleComp (PrimBaseSpec + Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec)
      ((keyIndSpec S).Range q × HndlPrfState S) :=
  match q with
  | .roQuery secrets =>
    primChalQ (C := Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec) (.hkdfDerive96 secrets) >>=
      fun dk => pure (.drKeyResp dk, pst)
  | q => hkdfPrfStepPrim S b kemKeys ekSks ekPks kemEncs randSs kVal q pst

/-- Body of `hndlHkdfPrfPrimRoSpecAdv` at fixed pair index `k : Fin (S.N_spk_tot * S.N_send_tot)`. -/
@[expose] def hndlHkdfPrfPrimRoRedBody (S : Setup) (b : QueryBudget) (A : KeyIndAdversary S)
    (k : Fin (S.N_spk_tot * S.N_send_tot)) :
    OracleComp (PrimBaseSpec + Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec) Bool := do
  let kemKeys ← mapFinPrim (C := Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec) S.N_spk_tot
    (fun _ => sampleKemKeyGenPrim)
  let ekSks ← embedUnifTo (sampleFinVec S.N_send_tot sampleScalar32)
  let ekPks ← mapFinPrim (C := Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec) S.N_send_tot
    (fun s => primChalQ (.x25519Base (ekSks s)))
  let kemCoins ← embedUnifTo (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32)
  let kemEncs ← mapFinPrim (C := Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec)
    (S.N_spk_tot * S.N_send_tot) fun idx =>
      let p := pairUnflat S idx
      primChalQ (.kemEncaps (kemKeys p.1).1 (kemCoins idx))
  let randSsBase ← embedUnifTo (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32)
  if hasBadPrecompTable S kemKeys ekPks kemEncs then
    embedUnifTo ($ᵗ Bool)
  else
    let secb ← embedUnifTo ($ᵗ Bool)
    let (b', finalPst) ←
      runWithFuel (hkdfPrfStepPrimWithRo S b kemKeys ekSks ekPks kemEncs randSsBase k.val)
        A.run (HndlPrfState.empty S secb) b.q_total
    let clean ← allTestedCleanHndlPrim finalPst.base
    if !clean then
      embedUnifTo ($ᵗ Bool)
    else
      pure (b' == secb)

/-- Raw `#1591`-typed `HkdfPrfAdv` routing `.roQuery` through `primSpec.hkdfDerive96`. -/
@[expose] def hndlHkdfPrfPrimRoRedRaw (S : Setup) (b : QueryBudget) (A : KeyIndAdversary S) :
    Computational.Proofs.Hndl.Pqxdh.Defs.HkdfPrfAdv where
  run :=
    if hM : S.N_spk_tot * S.N_send_tot = 0 then
      embedUnifTo ($ᵗ Bool)
    else
      haveI : NeZero (S.N_spk_tot * S.N_send_tot) := ⟨hM⟩
      embedUnifTo (sampleFin (S.N_spk_tot * S.N_send_tot)) >>= fun k =>
        hndlHkdfPrfPrimRoRedBody S b A k
  q_prf  := b.q_total
  q_prim := hndlRedPrimBudget S b

/-- `Primitives`-agnostic standard-model HKDF-PRF reduction typed over `#1580`'s
`SignalPqxdh.Hndl.HkdfPrfAdv` that routes `.roQuery secrets` directly through
`primSpec.hkdfDerive96 secrets` (charging `≤ 1 ≤ hndlStepPrimBudget S b` primitive query per
`.roQuery`, preserving `q_prf ≤ b.q_total` and `q_prim ≤ hndlRedPrimBudget S b` for all
`b.q_ro ≥ 0`). -/
@[expose] def hndlHkdfPrfPrimRoSpecAdv (S : Setup) (b : QueryBudget) (A : KeyIndAdversary S) :
    SignalPqxdh.Hndl.HkdfPrfAdv :=
  hkdfPrfAdvPqxdhToSpec (hndlHkdfPrfPrimRoRedRaw S b A)

private theorem kemCcaStepPrimWithRo_bounded (S : Setup) (b : QueryBudget)
    (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
    (ekSks ekPks : Fin S.N_send_tot → Bytes)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (kVal : Nat) (bStar : Fin S.N_spk_tot) (ctStar ssStar : Bytes)
    (q : KeyIndQuery S) (st : KeyIndState S) :
    IsPrimRightBounded
      (kemCcaStepPrimWithRo S b kemKeys ekSks ekPks kemEncs randSs kVal bStar ctStar ssStar q st)
      (hndlStepPrimBudget S b) 1 := by
  cases q with
  | roQuery secrets =>
    dsimp only [kemCcaStepPrimWithRo]
    exact ((IsPrimRightBounded.primQ _).bind (p₂ := 0) (r₂ := 0) fun _ =>
      IsPrimRightBounded.pure _).mono (by unfold hndlStepPrimBudget; omega) (by omega)
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | initiateOPK _ _ _
  | initiateNoOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ | testSession _
  | revealDhSecrets | revealSessionKey _ | registerKey _ | revealSpkSk _ _ =>
    dsimp only [kemCcaStepPrimWithRo]
    exact kemCcaStepPrim_bounded S b kemKeys ekSks ekPks kemEncs randSs kVal bStar ctStar ssStar
      _ st

theorem hndlKemCcaPrimRoSpecAdv_bounded (S : Setup) (b : QueryBudget) (A : KeyIndAdversary S) :
    (hndlKemCcaPrimRoSpecAdv S b A).Bounded ∧
    (hndlKemCcaPrimRoSpecAdv S b A).q_dec ≤ b.q_total ∧
    (hndlKemCcaPrimRoSpecAdv S b A).q_prim ≤ hndlRedPrimBudget S b := by
  have hRun : ∀ pkStar ctStar ssStar,
      IsPrimRightBounded ((hndlKemCcaPrimRoRedRaw S b A).run pkStar ctStar ssStar)
        (hndlRedPrimBudget S b) b.q_total := by
    intro pkStar ctStar ssStar
    dsimp only [hndlKemCcaPrimRoRedRaw]
    split_ifs with hM
    · exact (IsPrimRightBounded.embedUnif ($ᵗ Bool)).mono (Nat.zero_le _) (Nat.zero_le _)
    · have : NeZero (S.N_spk_tot * S.N_send_tot) := ⟨hM⟩
      refine ((IsPrimRightBounded.embedUnif (sampleFin (S.N_spk_tot * S.N_send_tot))).bind
        (p₂ := hndlRedPrimBudget S b) (r₂ := b.q_total) fun k => ?_).mono (by omega) (by omega)
      unfold hndlKemCcaPrimRoRedBody
      have hKeys : IsPrimRightBounded
          (mapFinPrim S.N_spk_tot
            (fun _ => sampleKemKeyGenPrim (C := Computational.Proofs.Hndl.Pqxdh.Defs.kemCcaSpec)))
          S.N_spk_tot 0 := by
        simpa using mapFinPrim_bounded S.N_spk_tot
          (fun _ => sampleKemKeyGenPrim (C := Computational.Proofs.Hndl.Pqxdh.Defs.kemCcaSpec))
          1 0 (fun _ => sampleKemKeyGenPrim_bounded)
      refine (hKeys.bind
        (p₂ := S.N_send_tot + S.N_spk_tot * S.N_send_tot + (b.q_total + 1) * hndlStepPrimBudget S b)
        (r₂ := b.q_total) fun kemKeysBase => ?_).mono ?_ (by omega)
      · refine ((IsPrimRightBounded.embedUnif (sampleFinVec S.N_send_tot sampleScalar32)).bind
          (p₂ := S.N_send_tot + S.N_spk_tot * S.N_send_tot + (b.q_total + 1) * hndlStepPrimBudget S b)
          (r₂ := b.q_total) fun ekSks => ?_).mono (by omega) (by omega)
        have hEks : IsPrimRightBounded
            (mapFinPrim S.N_send_tot (fun s : Fin S.N_send_tot =>
              primChalQ (C := Computational.Proofs.Hndl.Pqxdh.Defs.kemCcaSpec)
                (.x25519Base (ekSks s))))
            S.N_send_tot 0 := by
          simpa using mapFinPrim_bounded S.N_send_tot
            (fun s : Fin S.N_send_tot =>
              primChalQ (C := Computational.Proofs.Hndl.Pqxdh.Defs.kemCcaSpec)
                (.x25519Base (ekSks s)))
            1 0 (fun _ => IsPrimRightBounded.primQ _)
        refine (hEks.bind
          (p₂ := S.N_spk_tot * S.N_send_tot + (b.q_total + 1) * hndlStepPrimBudget S b)
          (r₂ := b.q_total) fun ekPks => ?_).mono (by omega) (by omega)
        refine ((IsPrimRightBounded.embedUnif
            (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32)).bind
          (p₂ := S.N_spk_tot * S.N_send_tot + (b.q_total + 1) * hndlStepPrimBudget S b)
          (r₂ := b.q_total) fun kemCoins => ?_).mono (by omega) (by omega)
        have hEncs : IsPrimRightBounded
            (mapFinPrim (S.N_spk_tot * S.N_send_tot) (fun idx =>
              if idx == k then pure (some (ssStar, ctStar))
              else
                let p := pairUnflat S idx
                primChalQ (C := Computational.Proofs.Hndl.Pqxdh.Defs.kemCcaSpec)
                  (.kemEncaps (Function.update kemKeysBase (pairUnflat S k).1 (pkStar, []) p.1).1
                    (kemCoins idx))))
            (S.N_spk_tot * S.N_send_tot) 0 := by
          simpa using mapFinPrim_bounded (S.N_spk_tot * S.N_send_tot)
            (fun idx =>
              if idx == k then pure (some (ssStar, ctStar))
              else
                let p := pairUnflat S idx
                primChalQ (C := Computational.Proofs.Hndl.Pqxdh.Defs.kemCcaSpec)
                  (.kemEncaps (Function.update kemKeysBase (pairUnflat S k).1 (pkStar, []) p.1).1
                    (kemCoins idx)))
            1 0 (fun _ => IsPrimRightBounded.ite _
              (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl)
              (fun _ => IsPrimRightBounded.primQ _))
        refine (hEncs.bind
          (p₂ := (b.q_total + 1) * hndlStepPrimBudget S b) (r₂ := b.q_total) fun kemEncs => ?_).mono
          (by omega) (by omega)
        refine ((IsPrimRightBounded.embedUnif
            (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32)).bind
          (p₂ := (b.q_total + 1) * hndlStepPrimBudget S b) (r₂ := b.q_total) fun randSs => ?_).mono
          (by omega) (by omega)
        refine IsPrimRightBounded.ite _
          (fun _ => (IsPrimRightBounded.embedUnif ($ᵗ Bool)).mono (Nat.zero_le _) (Nat.zero_le _))
          (fun _ => ?_)
        refine ((IsPrimRightBounded.embedUnif ($ᵗ Bool)).bind
          (p₂ := (b.q_total + 1) * hndlStepPrimBudget S b) (r₂ := b.q_total) fun secb => ?_).mono
          (by omega) (by omega)
        have hRunFuel := runWithFuel_bounded
          (kemCcaStepPrimWithRo S b (Function.update kemKeysBase (pairUnflat S k).1 (pkStar, []))
            ekSks ekPks kemEncs randSs k.val (pairUnflat S k).1 ctStar ssStar)
          (hndlStepPrimBudget S b) 1
          (kemCcaStepPrimWithRo_bounded S b _ ekSks ekPks kemEncs randSs k.val
            (pairUnflat S k).1 ctStar ssStar)
          A.run (KeyIndState.empty S secb) b.q_total
        refine (hRunFuel.bind (p₂ := 4 * S.N_sess_tot) (r₂ := 0) fun res => ?_).mono ?_ ?_
        · refine ((allTestedCleanHndlPrim_bounded res.2).bind (p₂ := 0) (r₂ := 0) fun clean => ?_).mono
            (by omega) (by omega)
          exact IsPrimRightBounded.ite _
            (fun _ => IsPrimRightBounded.embedUnif ($ᵗ Bool))
            (fun _ => IsPrimRightBounded.pure _)
        · have h4 : 4 * S.N_sess_tot ≤ hndlStepPrimBudget S b := by
            unfold hndlStepPrimBudget; omega
          have hmul : (b.q_total + 1) * hndlStepPrimBudget S b =
              b.q_total * hndlStepPrimBudget S b + hndlStepPrimBudget S b := Nat.add_one_mul _ _
          omega
        · rw [Nat.mul_one]; omega
      · unfold hndlRedPrimBudget hndlStepPrimBudget; omega
  exact ⟨kemCcaAdvPqxdhToSpec_bounded ⟨fun pk ct ss => (hRun pk ct ss).2,
    fun pk ct ss => (hRun pk ct ss).1⟩, le_rfl, le_rfl⟩

private theorem hkdfPrfInitStepPrim_bounded_aux (S : Setup) (b : QueryBudget)
    (ekSks ekPks : Fin S.N_send_tot → Bytes)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (kVal : ℕ) (sid : SignalPqxdh.SessionId S) (u : Fin S.N_id) (sSlot : Fin S.N_send_tot)
    (bundle : SignalPqxdh.PreKeyBundleInput) (pst : HndlPrfState S) :
    IsPrimRightBounded
      (hkdfPrfInitStepPrim S b ekSks ekPks kemEncs randSs kVal sid u sSlot bundle pst)
      (hndlStepPrimBudget S b) 1 := by
  unfold hkdfPrfInitStepPrim
  refine IsPrimRightBounded.ite _
    (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)) fun _ => ?_
  cases pst.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
  | some uP =>
    have hlP : (pst.base.principals.take S.N_id).length ≤ S.N_id := List.length_take_le _ _
    have hlS : (pst.base.spkBundles.take S.N_spk_tot).length ≤ S.N_spk_tot := List.length_take_le _ _
    have hlO : (pst.base.opkEntries.take S.N_opk_tot).length ≤ S.N_opk_tot := List.length_take_le _ _
    have hlA : (pst.base.advKeys.take b.q_total).length ≤ b.q_total := List.length_take_le _ _
    have hK := koskBundleOkPrim_bounded (C := Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec)
      (pst.base.principals.take S.N_id) (pst.base.spkBundles.take S.N_spk_tot)
      (pst.base.opkEntries.take S.N_opk_tot) (pst.base.advKeys.take b.q_total) bundle
    have hRest : IsPrimRightBounded
        (Computational.Proofs.Hndl.Pqxdh.PrimSimBase.resolveSigPkPrim
            (C := Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec)
            (pst.base.principals.take S.N_id) bundle.ikB >>= fun sigPkB =>
         primChalQ (.sigVerify sigPkB (SignalPqxdh.encodeEC bundle.spkB) bundle.spkSig) >>= fun v1 =>
         primChalQ (.sigVerify sigPkB (SignalPqxdh.encodeKEM bundle.pqspkB) bundle.pqspkSig) >>= fun v2 =>
         if !(v1 && v2) then pure (.noneResp, pst)
         else
           let ekASk := ekSks sSlot
           let ekAPk := ekPks sSlot
           primChalQ (.x25519 uP.2.secIKA0 bundle.spkB) >>= fun dh1 =>
           primChalQ (.x25519 ekASk bundle.ikB) >>= fun dh2 =>
           primChalQ (.x25519 ekASk bundle.spkB) >>= fun dh3 =>
           (match bundle.opkB? with
            | none => pure none
            | some (_, opkPk) => primChalQ (.x25519 ekASk opkPk) >>= fun dh4 => pure (some dh4)) >>= fun dh4? =>
           let dhPfx := buildDhPrefix dh1 dh2 dh3 dh4?
           (match Computational.Proofs.Hndl.Pqxdh.HybridsDefs.findHonestBundleIdx S
                pst.base.spkBundles bundle.pqspkB with
            | some bIdx =>
              let idx := Computational.Proofs.Hndl.Pqxdh.Defs.pairFlatIdx S bIdx sSlot
              match kemEncs idx with
              | none => pure none
              | some (_, ct) =>
                if idx.val < kVal then
                  embedUnifTo (Computational.Proofs.Hndl.Pqxdh.HybridsDefs.evalPrfCache
                    pst.prfCache (idx.val, dhPfx)) >>= fun (dk, cache') =>
                  pure (some (dk, ct, cache'))
                else if idx.val == kVal then
                  chalQ (C := Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec) (.eval dhPfx) >>= fun dk =>
                  pure (some (dk, ct, pst.prfCache))
                else
                  primChalQ (.hkdfDerive96 (dhPfx ++ randSs idx)) >>= fun dk =>
                  pure (some (dk, ct, pst.prfCache))
            | none =>
              embedUnifTo sampleCoins32 >>= fun kemCoins =>
              primChalQ (.kemEncaps bundle.pqspkB kemCoins) >>= fun kemRes =>
              match kemRes with
              | none => pure none
              | some (ss0, ct) =>
                primChalQ (.hkdfDerive96 (dhPfx ++ ss0)) >>= fun dk =>
                pure (some (dk, ct, pst.prfCache))) >>= fun res? =>
           match res? with
           | none => pure (.noneResp, pst)
           | some (drKeyReal, kemCt, prfCache') =>
             Computational.Proofs.Hndl.Pqxdh.PrimSimBase.finishInitiatePrim S sid uP.2 bundle
               ekASk ekAPk kemCt drKeyReal pst.base >>= fun (resp, st') =>
             pure (resp, { base := st', prfCache := prfCache' }))
        (4 * S.N_id + S.N_spk_tot + S.N_opk_tot + 8 * S.N_recv_tot + 14) 1 := by
      refine ((resolveSigPkPrim_bounded (pst.base.principals.take S.N_id) bundle.ikB).bind
        (p₂ := 3 * S.N_id + S.N_spk_tot + S.N_opk_tot + 8 * S.N_recv_tot + 13) (r₂ := 1) fun _ => ?_).mono
        (by omega) le_rfl
      refine ((IsPrimRightBounded.primQ _).bind
        (p₂ := 3 * S.N_id + S.N_spk_tot + S.N_opk_tot + 8 * S.N_recv_tot + 12) (r₂ := 1) fun _ => ?_).mono
        (by omega) le_rfl
      refine ((IsPrimRightBounded.primQ _).bind
        (p₂ := 3 * S.N_id + S.N_spk_tot + S.N_opk_tot + 8 * S.N_recv_tot + 11) (r₂ := 1) fun _ => ?_).mono
        (by omega) le_rfl
      refine IsPrimRightBounded.ite _
        (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)) (fun _ => ?_)
      refine ((IsPrimRightBounded.primQ _).bind
        (p₂ := 3 * S.N_id + S.N_spk_tot + S.N_opk_tot + 8 * S.N_recv_tot + 10) (r₂ := 1) fun dh1 => ?_).mono
        (by omega) le_rfl
      refine ((IsPrimRightBounded.primQ _).bind
        (p₂ := 3 * S.N_id + S.N_spk_tot + S.N_opk_tot + 8 * S.N_recv_tot + 9) (r₂ := 1) fun dh2 => ?_).mono
        (by omega) le_rfl
      refine ((IsPrimRightBounded.primQ _).bind
        (p₂ := 3 * S.N_id + S.N_spk_tot + S.N_opk_tot + 8 * S.N_recv_tot + 8) (r₂ := 1) fun dh3 => ?_).mono
        (by omega) le_rfl
      have hDh4 : IsPrimRightBounded
          (match bundle.opkB? with
           | none => pure (none : Option Bytes)
           | some (_, opkPk) =>
             primChalQ (C := Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec)
               (.x25519 (ekSks sSlot) opkPk) >>= fun dh4 => pure (some dh4)) 1 0 := by
        cases bundle.opkB? with
        | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl
        | some _ => exact ((IsPrimRightBounded.primQ _).bind fun _ => IsPrimRightBounded.pure _).mono (by omega) le_rfl
      refine (hDh4.bind (p₂ := 3 * S.N_id + S.N_spk_tot + S.N_opk_tot + 8 * S.N_recv_tot + 7) (r₂ := 1) fun dh4? => ?_).mono
        (by omega) (by omega)
      let dhPfx := buildDhPrefix dh1 dh2 dh3 dh4?
      have hKey : IsPrimRightBounded
          (match Computational.Proofs.Hndl.Pqxdh.HybridsDefs.findHonestBundleIdx S
              pst.base.spkBundles bundle.pqspkB with
           | some bIdx =>
             let idx := Computational.Proofs.Hndl.Pqxdh.Defs.pairFlatIdx S bIdx sSlot
             match kemEncs idx with
             | none => pure none
             | some (_, ct) =>
               if idx.val < kVal then
                 embedUnifTo (Computational.Proofs.Hndl.Pqxdh.HybridsDefs.evalPrfCache
                   pst.prfCache (idx.val, dhPfx)) >>= fun (dk, cache') =>
                 pure (some (dk, ct, cache'))
               else if idx.val == kVal then
                 chalQ (C := Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec) (.eval dhPfx) >>= fun dk =>
                 pure (some (dk, ct, pst.prfCache))
               else
                 primChalQ (.hkdfDerive96 (dhPfx ++ randSs idx)) >>= fun dk =>
                 pure (some (dk, ct, pst.prfCache))
           | none =>
             embedUnifTo sampleCoins32 >>= fun kemCoins =>
             primChalQ (.kemEncaps bundle.pqspkB kemCoins) >>= fun kemRes =>
             match kemRes with
             | none => pure none
             | some (ss0, ct) =>
               primChalQ (.hkdfDerive96 (dhPfx ++ ss0)) >>= fun dk =>
               pure (some (dk, ct, pst.prfCache))) 2 1 := by
        cases Computational.Proofs.Hndl.Pqxdh.HybridsDefs.findHonestBundleIdx S
            pst.base.spkBundles bundle.pqspkB with
        | none =>
          refine ((IsPrimRightBounded.embedUnif sampleCoins32).bind (p₂ := 2) (r₂ := 1) fun _ => ?_).mono
            (by omega) (by omega)
          refine ((IsPrimRightBounded.primQ _).bind (p₂ := 1) (r₂ := 1) fun res => ?_).mono
            (by omega) (by omega)
          cases res with
          | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
          | some _ =>
            exact ((IsPrimRightBounded.primQ _).bind fun _ => IsPrimRightBounded.pure _).mono
              (by omega) (Nat.zero_le _)
        | some bIdx =>
          dsimp only
          cases kemEncs (Computational.Proofs.Hndl.Pqxdh.Defs.pairFlatIdx S bIdx sSlot) with
          | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
          | some _ =>
            split_ifs
            · exact ((IsPrimRightBounded.embedUnif _).bind fun _ =>
                IsPrimRightBounded.pure _).mono (by omega) (by omega)
            · exact ((IsPrimRightBounded.chalQ _).bind fun _ =>
                IsPrimRightBounded.pure _).mono (by omega) (by omega)
            · exact ((IsPrimRightBounded.primQ _).bind fun _ =>
                IsPrimRightBounded.pure _).mono (by omega) (by omega)
      refine (hKey.bind (p₂ := 3 * S.N_id + S.N_spk_tot + S.N_opk_tot + 8 * S.N_recv_tot + 5) (r₂ := 0) fun res? => ?_).mono ?_ ?_
      · cases res? with
        | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl
        | some t =>
          exact ((finishInitiatePrim_bounded S sid uP.2 bundle (ekSks sSlot) (ekPks sSlot)
            t.2.1 t.1 pst.base).bind (p₂ := 0) (r₂ := 0) fun _ =>
            IsPrimRightBounded.pure _).mono (by omega) le_rfl
      · omega
      · omega
    refine (hK.bind fun _ =>
      IsPrimRightBounded.ite _
        (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _))
        (fun _ => hRest)).mono ?_ (by omega)
    unfold hndlStepPrimBudget Setup.N_dh Setup.N_sess_tot
    omega

private theorem hkdfPrfAcceptOpkStepPrim_bounded_aux (S : Setup) (b : QueryBudget)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (kVal : ℕ) (kB : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (hdr : SignalPqxdh.HandshakeHdr) (pst : HndlPrfState S) :
    IsPrimRightBounded
      (hkdfPrfAcceptOpkStepPrim S b kemEncs randSs kVal kB j o hdr pst)
      (hndlStepPrimBudget S b) 1 := by
  unfold hkdfPrfAcceptOpkStepPrim
  refine IsPrimRightBounded.ite _ (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)) fun _ =>
    IsPrimRightBounded.ite _ (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)) fun _ => ?_
  have hlP : (pst.base.principals.take S.N_id).length ≤ S.N_id := List.length_take_le _ _
  have hlA : (pst.base.advKeys.take b.q_total).length ≤ b.q_total := List.length_take_le _ _
  have hK := koskSenderOkPrim_bounded (C := Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec)
    (pst.base.principals.take S.N_id) (pst.base.advKeys.take b.q_total) hdr.ikAPk
  refine (hK.bind (p₂ := S.N_id + 8 * S.N_send_tot + 16) (r₂ := 1) fun _ =>
    IsPrimRightBounded.ite _ (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)) fun _ => ?_).mono
      ?_ (by omega)
  · cases pst.base.principals.find? (fun (idx, _) => idx == kB.val) with
    | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
    | some kP =>
      cases pst.base.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
      | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
      | some bP =>
        cases pst.base.opkEntries.find? (fun (idx, _) => idx == (kB.val, j.val, o.val)) with
        | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
        | some oP =>
          refine IsPrimRightBounded.ite _ (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)) fun _ => ?_
          refine ((acceptKeysPreChecksPrim_bounded _).bind (p₂ := S.N_id + 8 * S.N_send_tot + 11) (r₂ := 1) fun _ => ?_).mono
            (by omega) (by omega)
          refine IsPrimRightBounded.ite _
            (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)) (fun _ => ?_)
          refine ((IsPrimRightBounded.primQ _).bind (p₂ := S.N_id + 8 * S.N_send_tot + 10) (r₂ := 1) fun _ => ?_).mono
            (by omega) le_rfl
          refine ((IsPrimRightBounded.primQ _).bind (p₂ := S.N_id + 8 * S.N_send_tot + 9) (r₂ := 1) fun _ => ?_).mono
            (by omega) le_rfl
          refine ((IsPrimRightBounded.primQ _).bind (p₂ := S.N_id + 8 * S.N_send_tot + 8) (r₂ := 1) fun _ => ?_).mono
            (by omega) le_rfl
          refine ((IsPrimRightBounded.primQ _).bind (p₂ := S.N_id + 8 * S.N_send_tot + 7) (r₂ := 1) fun _ => ?_).mono
            (by omega) le_rfl
          refine (IsPrimRightBounded.bind (p₁ := 2) (r₁ := 1) (p₂ := S.N_id + 8 * S.N_send_tot + 5) (r₂ := 0) ?_ fun dk? => ?_).mono ?_ ?_
          · dsimp only
            cases Computational.Proofs.Hndl.Pqxdh.Hop3HkdfPrf.findHonestCtSlotPrecomp S kemEncs
                (Computational.Proofs.Hndl.Pqxdh.Defs.spkFlatIdx S kB j) hdr.kemCt with
            | none =>
              refine ((IsPrimRightBounded.primQ _).bind (p₂ := 1) (r₂ := 1) fun ss? => ?_).mono
                (by omega) (by omega)
              cases ss? with
              | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
              | some _ =>
                exact ((IsPrimRightBounded.primQ _).bind fun _ => IsPrimRightBounded.pure _).mono
                  (by omega) (Nat.zero_le _)
            | some _ =>
              dsimp only
              split_ifs
              · exact ((IsPrimRightBounded.embedUnif _).bind fun _ =>
                  IsPrimRightBounded.pure _).mono (by omega) (by omega)
              · exact ((IsPrimRightBounded.chalQ _).bind fun _ =>
                  IsPrimRightBounded.pure _).mono (by omega) (by omega)
              · exact ((IsPrimRightBounded.primQ _).bind fun _ =>
                  IsPrimRightBounded.pure _).mono (by omega) (by omega)
          · cases dk? with
            | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl
            | some _ =>
              refine ((findHonestPrincipalPrim_bounded (pst.base.principals.take S.N_id) hdr.ikAPk).bind
                (p₂ := 8 * S.N_send_tot) (r₂ := 0) fun hp =>
                ((recordKeyIndRespPrim_bounded _ _).bind (p₂ := 0) (r₂ := 0) fun _ => by
                  cases hp <;> exact IsPrimRightBounded.pure _).mono (by omega) le_rfl).mono
                (by omega) le_rfl
          · omega
          · omega
  · unfold hndlStepPrimBudget Setup.N_dh Setup.N_sess_tot
    omega

private theorem hkdfPrfAcceptNoOpkStepPrim_bounded_aux (S : Setup) (b : QueryBudget)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (kVal : ℕ) (kB : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk)
    (hdr : SignalPqxdh.HandshakeHdr) (pst : HndlPrfState S) :
    IsPrimRightBounded
      (hkdfPrfAcceptNoOpkStepPrim S b kemEncs randSs kVal kB j l hdr pst)
      (hndlStepPrimBudget S b) 1 := by
  unfold hkdfPrfAcceptNoOpkStepPrim
  refine IsPrimRightBounded.ite _ (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)) fun _ =>
    IsPrimRightBounded.ite _ (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)) fun _ => ?_
  have hlP : (pst.base.principals.take S.N_id).length ≤ S.N_id := List.length_take_le _ _
  have hlA : (pst.base.advKeys.take b.q_total).length ≤ b.q_total := List.length_take_le _ _
  have hK := koskSenderOkPrim_bounded (C := Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec)
    (pst.base.principals.take S.N_id) (pst.base.advKeys.take b.q_total) hdr.ikAPk
  refine (hK.bind (p₂ := S.N_id + 8 * S.N_send_tot + 15) (r₂ := 1) fun _ =>
    IsPrimRightBounded.ite _ (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)) fun _ => ?_).mono
      ?_ (by omega)
  · cases pst.base.principals.find? (fun (idx, _) => idx == kB.val) with
    | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
    | some kP =>
      cases pst.base.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
      | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
      | some bP =>
        refine ((acceptKeysPreChecksPrim_bounded _).bind (p₂ := S.N_id + 8 * S.N_send_tot + 10) (r₂ := 1) fun _ => ?_).mono
          (by omega) (by omega)
        refine IsPrimRightBounded.ite _
          (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)) (fun _ => ?_)
        refine ((IsPrimRightBounded.primQ _).bind (p₂ := S.N_id + 8 * S.N_send_tot + 9) (r₂ := 1) fun _ => ?_).mono
          (by omega) le_rfl
        refine ((IsPrimRightBounded.primQ _).bind (p₂ := S.N_id + 8 * S.N_send_tot + 8) (r₂ := 1) fun _ => ?_).mono
          (by omega) le_rfl
        refine ((IsPrimRightBounded.primQ _).bind (p₂ := S.N_id + 8 * S.N_send_tot + 7) (r₂ := 1) fun _ => ?_).mono
          (by omega) le_rfl
        refine (IsPrimRightBounded.bind (p₁ := 2) (r₁ := 1) (p₂ := S.N_id + 8 * S.N_send_tot + 5) (r₂ := 0) ?_ fun dk? => ?_).mono ?_ ?_
        · dsimp only
          cases Computational.Proofs.Hndl.Pqxdh.Hop3HkdfPrf.findHonestCtSlotPrecomp S kemEncs
              (Computational.Proofs.Hndl.Pqxdh.Defs.spkFlatIdx S kB j) hdr.kemCt with
          | none =>
            refine ((IsPrimRightBounded.primQ _).bind (p₂ := 1) (r₂ := 1) fun ss? => ?_).mono
              (by omega) (by omega)
            cases ss? with
            | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
            | some _ =>
              exact ((IsPrimRightBounded.primQ _).bind fun _ => IsPrimRightBounded.pure _).mono
                (by omega) (Nat.zero_le _)
          | some _ =>
            dsimp only
            split_ifs
            · exact ((IsPrimRightBounded.embedUnif _).bind fun _ =>
                IsPrimRightBounded.pure _).mono (by omega) (by omega)
            · exact ((IsPrimRightBounded.chalQ _).bind fun _ =>
                IsPrimRightBounded.pure _).mono (by omega) (by omega)
            · exact ((IsPrimRightBounded.primQ _).bind fun _ =>
                IsPrimRightBounded.pure _).mono (by omega) (by omega)
        · cases dk? with
          | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl
          | some _ =>
            refine ((findHonestPrincipalPrim_bounded (pst.base.principals.take S.N_id) hdr.ikAPk).bind
              (p₂ := 8 * S.N_send_tot) (r₂ := 0) fun hp =>
              ((recordKeyIndRespPrim_bounded _ _).bind (p₂ := 0) (r₂ := 0) fun _ => by
                cases hp <;> exact IsPrimRightBounded.pure _).mono (by omega) le_rfl).mono
              (by omega) le_rfl
        · omega
        · omega
  · unfold hndlStepPrimBudget Setup.N_dh Setup.N_sess_tot
    omega

private theorem hkdfPrfStepPrimWithRo_bounded (S : Setup) (b : QueryBudget)
    (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
    (ekSks ekPks : Fin S.N_send_tot → Bytes)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (kVal : ℕ) (q : KeyIndQuery S) (pst : HndlPrfState S) :
    IsPrimRightBounded
      (hkdfPrfStepPrimWithRo S b kemKeys ekSks ekPks kemEncs randSs kVal q pst)
      (hndlStepPrimBudget S b) 1 := by
  cases q with
  | roQuery secrets =>
    dsimp only [hkdfPrfStepPrimWithRo]
    exact ((IsPrimRightBounded.primQ _).bind (p₂ := 0) (r₂ := 0) fun _ =>
      IsPrimRightBounded.pure _).mono (by unfold hndlStepPrimBudget; omega) (by omega)
  | initiateOPK u i bundle =>
    dsimp only [hkdfPrfStepPrimWithRo, hkdfPrfStepPrim]
    exact IsPrimRightBounded.ite _
      (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _))
      (fun _ => hkdfPrfInitStepPrim_bounded_aux S b ekSks ekPks kemEncs randSs kVal _ u _ bundle pst)
  | initiateNoOPK u i bundle =>
    dsimp only [hkdfPrfStepPrimWithRo, hkdfPrfStepPrim]
    exact IsPrimRightBounded.ite _
      (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) (Nat.zero_le _))
      (fun _ => hkdfPrfInitStepPrim_bounded_aux S b ekSks ekPks kemEncs randSs kVal _ u _ bundle pst)
  | acceptOPK kB j o hdr =>
    exact hkdfPrfAcceptOpkStepPrim_bounded_aux S b kemEncs randSs kVal kB j o hdr pst
  | acceptNoOPK kB j l hdr =>
    exact hkdfPrfAcceptNoOpkStepPrim_bounded_aux S b kemEncs randSs kVal kB j l hdr pst
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | testSession _
  | revealDhSecrets | revealSessionKey _ | registerKey _ | revealSpkSk _ _ =>
    dsimp only [hkdfPrfStepPrimWithRo, hkdfPrfStepPrim]
    exact ((commonStepPrim_bounded (C := Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec)
      S kemKeys _ pst.base).bind (p₂ := 0) (r₂ := 0) fun _ =>
      IsPrimRightBounded.pure _).mono (by unfold hndlStepPrimBudget; omega) (by omega)

theorem hndlHkdfPrfPrimRoSpecAdv_bounded (S : Setup) (b : QueryBudget) (A : KeyIndAdversary S) :
    (hndlHkdfPrfPrimRoSpecAdv S b A).Bounded ∧
    (hndlHkdfPrfPrimRoSpecAdv S b A).q_prf ≤ b.q_total ∧
    (hndlHkdfPrfPrimRoSpecAdv S b A).q_prim ≤ hndlRedPrimBudget S b := by
  have hBody : ∀ k : Fin (S.N_spk_tot * S.N_send_tot),
      IsPrimRightBounded (hndlHkdfPrfPrimRoRedBody S b A k) (hndlRedPrimBudget S b) b.q_total := by
    intro k
    unfold hndlHkdfPrfPrimRoRedBody
    have h1 := mapFinPrim_bounded (C := Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec) S.N_spk_tot
      (fun _ => sampleKemKeyGenPrim) 1 0 (fun _ => sampleKemKeyGenPrim_bounded)
    have h2 : ∀ ekSks : Fin S.N_send_tot → Bytes,
        IsPrimRightBounded
          (mapFinPrim (C := Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec) S.N_send_tot
            (fun s => primChalQ (.x25519Base (ekSks s))))
          S.N_send_tot 0 := fun ekSks =>
      (mapFinPrim_bounded (C := Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec) S.N_send_tot
        (fun s => primChalQ (.x25519Base (ekSks s))) 1 0
        (fun _ => IsPrimRightBounded.primQ _)).mono (Nat.le_of_eq (Nat.mul_one _))
        (Nat.le_of_eq (Nat.mul_zero _))
    have h3 : ∀ (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
        (kemCoins : Fin (S.N_spk_tot * S.N_send_tot) → Bytes),
        IsPrimRightBounded
          (mapFinPrim (C := Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec)
            (S.N_spk_tot * S.N_send_tot) fun idx =>
              let p := pairUnflat S idx
              primChalQ (.kemEncaps (kemKeys p.1).1 (kemCoins idx)))
          (S.N_spk_tot * S.N_send_tot) 0 := fun kemKeys kemCoins =>
      (mapFinPrim_bounded (C := Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec)
        (S.N_spk_tot * S.N_send_tot)
        (fun idx => let p := pairUnflat S idx; primChalQ (.kemEncaps (kemKeys p.1).1 (kemCoins idx))) 1 0
        (fun _ => IsPrimRightBounded.primQ _)).mono (Nat.le_of_eq (Nat.mul_one _))
        (Nat.le_of_eq (Nat.mul_zero _))
    let B_body := b.q_total * hndlStepPrimBudget S b + (8 * (S.N_send_tot + S.N_recv_tot) + 1)
    have hRunBound : ∀ kemKeys ekSks ekPks kemEncs randSsBase,
        IsPrimRightBounded
          (if hasBadPrecompTable S kemKeys ekPks kemEncs then embedUnifTo ($ᵗ Bool)
           else do
             let secb ← embedUnifTo ($ᵗ Bool)
             let (b', finalPst) ←
               runWithFuel (hkdfPrfStepPrimWithRo S b kemKeys ekSks ekPks kemEncs randSsBase k.val)
                 A.run (HndlPrfState.empty S secb) b.q_total
             let clean ← allTestedCleanHndlPrim finalPst.base
             if !clean then embedUnifTo ($ᵗ Bool) else pure (b' == secb))
          B_body b.q_total := fun kemKeys ekSks ekPks kemEncs randSsBase => by
      refine IsPrimRightBounded.ite _
        (fun _ => (IsPrimRightBounded.embedUnif ($ᵗ Bool)).mono (Nat.zero_le _) (Nat.zero_le _))
        (fun _ => ?_)
      refine ((IsPrimRightBounded.embedUnif ($ᵗ Bool)).bind (p₂ := B_body) (r₂ := b.q_total) fun secb => ?_).mono
        (by omega) (by omega)
      refine ((runWithFuel_bounded (hkdfPrfStepPrimWithRo S b kemKeys ekSks ekPks kemEncs randSsBase k.val)
        (hndlStepPrimBudget S b) 1
        (hkdfPrfStepPrimWithRo_bounded S b kemKeys ekSks ekPks kemEncs randSsBase k.val)
        A.run (HndlPrfState.empty S secb) b.q_total).bind
        (p₂ := 8 * (S.N_send_tot + S.N_recv_tot) + 1) (r₂ := 0) fun res => ?_).mono
        (by dsimp only [B_body]; omega) (by omega)
      refine ((allTestedCleanHndlPrim_bounded res.2.base).bind (p₂ := 0) (r₂ := 0) fun _ =>
        IsPrimRightBounded.ite _
          (fun _ => IsPrimRightBounded.embedUnif ($ᵗ Bool))
          (fun _ => IsPrimRightBounded.pure _)).mono (by unfold Setup.N_sess_tot; omega) (by omega)
    refine (h1.bind (p₂ := S.N_send_tot + S.N_spk_tot * S.N_send_tot + B_body) (r₂ := b.q_total) fun kemKeys => ?_).mono
      ?_ (by simp)
    · refine ((IsPrimRightBounded.embedUnif _).bind
        (p₂ := S.N_send_tot + S.N_spk_tot * S.N_send_tot + B_body) (r₂ := b.q_total) fun ekSks => ?_).mono
        (by omega) (by omega)
      refine ((h2 ekSks).bind (p₂ := S.N_spk_tot * S.N_send_tot + B_body) (r₂ := b.q_total) fun ekPks => ?_).mono
        (by omega) (by omega)
      refine ((IsPrimRightBounded.embedUnif _).bind
        (p₂ := S.N_spk_tot * S.N_send_tot + B_body) (r₂ := b.q_total) fun kemCoins => ?_).mono
        (by omega) (by omega)
      refine ((h3 kemKeys kemCoins).bind (p₂ := B_body) (r₂ := b.q_total) fun kemEncs => ?_).mono
        (by omega) (by omega)
      refine ((IsPrimRightBounded.embedUnif _).bind (p₂ := B_body) (r₂ := b.q_total) fun randSsBase =>
        hRunBound kemKeys ekSks ekPks kemEncs randSsBase).mono (by omega) (by omega)
    · dsimp only [B_body]
      unfold hndlRedPrimBudget hndlStepPrimBudget Setup.N_dh Setup.N_sess_tot
      have hMul : (b.q_total + 1) *
          (16 * (S.N_id + S.N_spk_tot + S.N_opk_tot + S.N_send_tot + (S.N_send_tot + S.N_recv_tot) + b.q_total) + 32) =
          b.q_total * (16 * (S.N_id + S.N_spk_tot + S.N_opk_tot + S.N_send_tot + (S.N_send_tot + S.N_recv_tot) + b.q_total) + 32) +
          (16 * (S.N_id + S.N_spk_tot + S.N_opk_tot + S.N_send_tot + (S.N_send_tot + S.N_recv_tot) + b.q_total) + 32) :=
        Nat.add_one_mul _ _
      omega
  have hMain : IsPrimRightBounded (hndlHkdfPrfPrimRoRedRaw S b A).run (hndlRedPrimBudget S b) b.q_total := by
    dsimp only [hndlHkdfPrfPrimRoRedRaw]
    by_cases hM : S.N_spk_tot * S.N_send_tot = 0
    · simp only [hM, ↓reduceDIte]
      exact (IsPrimRightBounded.embedUnif ($ᵗ Bool)).mono (Nat.zero_le _) (Nat.zero_le _)
    · simp only [hM, ↓reduceDIte]
      have : NeZero (S.N_spk_tot * S.N_send_tot) := ⟨hM⟩
      exact ((IsPrimRightBounded.embedUnif (sampleFin (S.N_spk_tot * S.N_send_tot))).bind
        hBody).mono (by omega) (by omega)
  exact ⟨hkdfPrfAdvPqxdhToSpec_bounded ⟨hMain.2, hMain.1⟩, le_rfl, le_rfl⟩

private theorem allHkdfQueriesValid_hkdfPrfStepPrimWithRo {P : Primitives} (hDh : WellFormedDh P)
    (S : Setup) (b : QueryBudget)
    (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
    (ekSks ekPks : Fin S.N_send_tot → Bytes)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (kVal : ℕ) (q : KeyIndQuery S) (pst : HndlPrfState S) :
    AllHkdfQueriesValid P
      (hkdfPrfStepPrimWithRo S b kemKeys ekSks ekPks kemEncs randSs kVal q pst) := by
  cases q with
  | roQuery secrets =>
    dsimp only [hkdfPrfStepPrimWithRo]
    exact allHkdfQueriesValid_primChalQ_bind _ (AllHkdfQueriesValid.pure _)
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | initiateOPK _ _ _
  | initiateNoOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ | testSession _
  | revealDhSecrets | revealSessionKey _ | registerKey _ | revealSpkSk _ _ =>
    dsimp only [hkdfPrfStepPrimWithRo]
    exact allHkdfQueriesValid_hkdfPrfStepPrim hDh S b kemKeys ekSks ekPks kemEncs randSs kVal _ pst

private theorem allHkdfQueriesValid_hndlHkdfPrfPrimRoRedBody {P : Primitives} (hDh : WellFormedDh P)
    (S : Setup) (b : QueryBudget) (A : KeyIndAdversary S)
    (k : Fin (S.N_spk_tot * S.N_send_tot)) :
    AllHkdfQueriesValid P (hndlHkdfPrfPrimRoRedBody S b A k) := by
  unfold hndlHkdfPrfPrimRoRedBody
  refine (allHkdfQueriesValid_of_no_right
    (mapFinPrim_bounded S.N_spk_tot _ 1 0 (fun _ => sampleKemKeyGenPrim_bounded)).2).bind fun kemKeys => ?_
  refine (allHkdfQueriesValid_of_no_right (isQueryBoundP_embedUnifTo_right _)).bind fun ekSks => ?_
  refine (allHkdfQueriesValid_of_no_right
    (mapFinPrim_bounded S.N_send_tot _ 1 0
      (fun s => IsPrimRightBounded.primQ (.x25519Base (ekSks s)))).2).bind fun ekPks => ?_
  refine (allHkdfQueriesValid_of_no_right (isQueryBoundP_embedUnifTo_right _)).bind fun kemCoins => ?_
  refine (allHkdfQueriesValid_of_no_right
    (mapFinPrim_bounded (S.N_spk_tot * S.N_send_tot) _ 1 0
      (fun idx => IsPrimRightBounded.primQ
        (.kemEncaps (kemKeys (pairUnflat S idx).1).1 (kemCoins idx)))).2).bind fun kemEncs => ?_
  refine (allHkdfQueriesValid_of_no_right (isQueryBoundP_embedUnifTo_right _)).bind fun randSsBase => ?_
  split_ifs
  · exact allHkdfQueriesValid_of_no_right (isQueryBoundP_embedUnifTo_right _)
  · refine (allHkdfQueriesValid_of_no_right (isQueryBoundP_embedUnifTo_right _)).bind fun secb => ?_
    refine (allHkdfQueriesValid_runWithFuel _
      (fun q pst => allHkdfQueriesValid_hkdfPrfStepPrimWithRo hDh S b kemKeys ekSks ekPks kemEncs
        randSsBase k.val q pst)
      A.run _ b.q_total).bind fun res => ?_
    refine (allHkdfQueriesValid_of_no_right (allTestedCleanHndlPrim_bounded _).2).bind fun clean => ?_
    split_ifs
    · exact allHkdfQueriesValid_of_no_right (isQueryBoundP_embedUnifTo_right _)
    · exact AllHkdfQueriesValid.pure _

private theorem stripRoQueryComp_inl {S : Setup} {α : Type} (P : Primitives) (uq : ℕ)
    (k : Fin (uq + 1) → OracleComp (unifSpec + keyIndSpec S) α) :
    stripRoQueryComp P (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl uq)) >>= k) =
      (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl uq)) >>=
        fun u => stripRoQueryComp P (k u)) := by
  unfold stripRoQueryComp
  rw [simulateQ_bind]
  simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
    stripRoQueryImpl_inl]

private theorem stripRoQueryComp_roQuery {S : Setup} {α : Type} (P : Primitives) (secrets : Bytes)
    (k : KeyIndResponse → OracleComp (unifSpec + keyIndSpec S) α) :
    stripRoQueryComp P
        (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr (.roQuery secrets))) >>= k) =
      stripRoQueryComp P (k (.drKeyResp (P.hkdfDerive96 secrets))) := by
  unfold stripRoQueryComp
  rw [simulateQ_bind]
  simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
    stripRoQueryImpl_roQuery, pure_bind]

private theorem stripRoQueryComp_ne_ro {S : Setup} {α : Type} (P : Primitives)
    (kq : KeyIndQuery S) (hne : ∀ secrets, kq ≠ .roQuery secrets)
    (k : (keyIndSpec S).Range kq → OracleComp (unifSpec + keyIndSpec S) α) :
    stripRoQueryComp P (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr kq)) >>= k) =
      (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr kq)) >>=
        fun r => stripRoQueryComp P (k r)) := by
  unfold stripRoQueryComp
  rw [simulateQ_bind]
  simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
  rw [stripRoQueryImpl_ne_ro P kq hne]

private theorem simulateQ_runWithFuel_primRo_eq_stripRoQuery
    {S : Setup} {ιC : Type} {C : OracleSpec.{0, 0} ιC} {σ : Type}
    (P : Primitives) (cImpl : QueryImpl C ProbComp)
    (step₁ step₂ : (q : KeyIndQuery S) → σ →
      OracleComp (PrimBaseSpec + C) ((keyIndSpec S).Range q × σ))
    (hRo : ∀ secrets st,
      simulateQ (primBaseImpl P + cImpl) (step₁ (.roQuery secrets) st) =
        pure (.drKeyResp (P.hkdfDerive96 secrets), st))
    (hNe : ∀ q st, (∀ secrets, q ≠ .roQuery secrets) → step₁ q st = step₂ q st)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (st : σ) {n f₁ f₂ : ℕ}
    (hn : oa.IsQueryBoundP (fun q => isGameQuery q = true) n)
    (hf₁ : n ≤ f₁) (hf₂ : n ≤ f₂) :
    simulateQ (primBaseImpl P + cImpl) (runWithFuel step₁ oa st f₁) =
      simulateQ (primBaseImpl P + cImpl) (runWithFuel step₂ (stripRoQueryComp P oa) st f₂) := by
  induction oa using OracleComp.inductionOn generalizing st n f₁ f₂ with
  | pure b =>
    simp [stripRoQueryComp, simulateQ_pure, runWithFuel_pure]
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at hn
    cases q with
    | inl uq =>
      have hfalse : isGameQuery (ι := KeyIndQuery S) (.inl uq) = false := rfl
      rw [stripRoQueryComp_inl, runWithFuel_query_inl_bind, runWithFuel_query_inl_bind]
      simp only [simulateQ_bind, simulateQ_embedUnifTo]
      refine bind_congr fun u => ih u st ?_ hf₁ hf₂
      have hu := hn.2 u
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hu
      exact hu
    | inr kq =>
      have htrue : isGameQuery (ι := KeyIndQuery S) (.inr kq) = true := rfl
      have hpos : 0 < n := by
        rcases hn.1 with hnot | hp
        · exact absurd htrue hnot
        · exact hp
      cases n with
      | zero => omega
      | succ n' =>
        have hkBound : ∀ r, (k r).IsQueryBoundP (fun q => isGameQuery q = true) n' := fun r => by
          have hr := hn.2 r
          simp only [htrue, ↓reduceIte, Nat.add_sub_cancel] at hr
          exact hr
        cases f₁ with
        | zero => omega
        | succ f₁' =>
          by_cases hro : ∃ secrets, kq = .roQuery secrets
          · rcases hro with ⟨secrets, rfl⟩
            rw [stripRoQueryComp_roQuery, runWithFuel_query_inr_bind, simulateQ_bind, hRo, pure_bind]
            exact ih (.drKeyResp (P.hkdfDerive96 secrets)) st (hkBound _) (by omega) (by omega)
          · have hne : ∀ secrets, kq ≠ .roQuery secrets := fun s hs => hro ⟨s, hs⟩
            cases f₂ with
            | zero => omega
            | succ f₂' =>
              rw [stripRoQueryComp_ne_ro P kq hne, runWithFuel_query_inr_bind,
                runWithFuel_query_inr_bind, hNe kq st hne]
              simp only [simulateQ_bind]
              exact bind_congr fun p => ih p.1 p.2 (hkBound p.1) (by omega) (by omega)

private theorem simulateQ_runWithFuel_stateT_primRo_eq_stripRoQuery
    {S : Setup} {ιC : Type} {C : OracleSpec.{0, 0} ιC} {σ τ : Type}
    (P : Primitives) (cImpl : QueryImpl C (StateT τ ProbComp))
    (step₁ step₂ : (q : KeyIndQuery S) → σ →
      OracleComp (PrimBaseSpec + C) ((keyIndSpec S).Range q × σ))
    (hRo : ∀ secrets st cState,
      (simulateQ ((primBaseImpl P).liftTarget (StateT τ ProbComp) + cImpl)
        (step₁ (.roQuery secrets) st)).run cState =
        pure ((.drKeyResp (P.hkdfDerive96 secrets), st), cState))
    (hNe : ∀ q st, (∀ secrets, q ≠ .roQuery secrets) → step₁ q st = step₂ q st)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (st : σ) (cState : τ) {n f₁ f₂ : ℕ}
    (hn : oa.IsQueryBoundP (fun q => isGameQuery q = true) n)
    (hf₁ : n ≤ f₁) (hf₂ : n ≤ f₂) :
    (simulateQ ((primBaseImpl P).liftTarget (StateT τ ProbComp) + cImpl)
      (runWithFuel step₁ oa st f₁)).run cState =
    (simulateQ ((primBaseImpl P).liftTarget (StateT τ ProbComp) + cImpl)
      (runWithFuel step₂ (stripRoQueryComp P oa) st f₂)).run cState := by
  induction oa using OracleComp.inductionOn generalizing st cState n f₁ f₂ with
  | pure b =>
    simp [stripRoQueryComp, simulateQ_pure, runWithFuel_pure, StateT.run_pure]
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at hn
    cases q with
    | inl uq =>
      have hfalse : isGameQuery (ι := KeyIndQuery S) (.inl uq) = false := rfl
      rw [stripRoQueryComp_inl, runWithFuel_query_inl_bind, runWithFuel_query_inl_bind]
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_embedUnifTo_stateT, bind_assoc, pure_bind]
      refine bind_congr fun u => ih u st cState ?_ hf₁ hf₂
      have hu := hn.2 u
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hu
      exact hu
    | inr kq =>
      have htrue : isGameQuery (ι := KeyIndQuery S) (.inr kq) = true := rfl
      have hpos : 0 < n := by
        rcases hn.1 with hnot | hp
        · exact absurd htrue hnot
        · exact hp
      cases n with
      | zero => omega
      | succ n' =>
        have hkBound : ∀ r, (k r).IsQueryBoundP (fun q => isGameQuery q = true) n' := fun r => by
          have hr := hn.2 r
          simp only [htrue, ↓reduceIte, Nat.add_sub_cancel] at hr
          exact hr
        cases f₁ with
        | zero => omega
        | succ f₁' =>
          by_cases hro : ∃ secrets, kq = .roQuery secrets
          · rcases hro with ⟨secrets, rfl⟩
            rw [stripRoQueryComp_roQuery, runWithFuel_query_inr_bind, simulateQ_bind,
              StateT.run_bind, hRo, pure_bind]
            exact ih (.drKeyResp (P.hkdfDerive96 secrets)) st cState (hkBound _) (by omega) (by omega)
          · have hne : ∀ secrets, kq ≠ .roQuery secrets := fun s hs => hro ⟨s, hs⟩
            cases f₂ with
            | zero => omega
            | succ f₂' =>
              rw [stripRoQueryComp_ne_ro P kq hne, runWithFuel_query_inr_bind,
                runWithFuel_query_inr_bind, hNe kq st hne]
              simp only [simulateQ_bind, StateT.run_bind]
              exact bind_congr fun p =>
                ih p.1.1 p.1.2 p.2 (hkBound p.1.1) (by omega) (by omega)

/-- Exact `ProbComp` equality between the `primSpec`-routed `.roQuery` KEM IND-CCA2 reduction on
`A` and the original `#1591` reduction on `stripRoQuery P A`. -/
theorem kemIndCcaExp_primRo_eq_stripRoQuery (P : Primitives) (S : Setup) (b : QueryBudget)
    (A : KeyIndAdversary S)
    (hTot : A.run.IsQueryBoundP (fun q => isGameQuery q = true) b.q_total) :
    SignalPqxdh.Hndl.kemIndCcaExp P (hndlKemCcaPrimRoSpecAdv S b A) =
      SignalPqxdh.Hndl.kemIndCcaExp P (hndlKemCcaSpecAdv S b (stripRoQuery P A)) := by
  have hSim :
      ∀ (decImpl : QueryImpl Computational.Proofs.Hndl.Pqxdh.Defs.kemCcaSpec ProbComp)
        (pkStar ctStar ssStar : Bytes),
        simulateQ (primBaseImpl P + decImpl)
          ((hndlKemCcaPrimRoRedRaw S b A).run pkStar ctStar ssStar) =
        simulateQ (primBaseImpl P + decImpl)
          ((hndlKemCcaRedRaw S b (stripRoQuery P A)).run pkStar ctStar ssStar) := by
    intro decImpl pkStar ctStar ssStar
    dsimp only [hndlKemCcaPrimRoRedRaw, hndlKemCcaRedRaw]
    by_cases hM : S.N_spk_tot * S.N_send_tot = 0
    · simp only [hM, ↓reduceDIte]
    · simp only [hM, ↓reduceDIte, simulateQ_bind]
      refine bind_congr fun k => ?_
      unfold hndlKemCcaPrimRoRedBody hndlKemCcaRedBody
      simp only [simulateQ_bind]
      refine bind_congr fun kemKeysBase => bind_congr fun ekSks => bind_congr fun ekPks =>
        bind_congr fun kemCoins => bind_congr fun kemEncs => bind_congr fun randSs => ?_
      split_ifs
      · rfl
      · simp only [simulateQ_bind]
        refine bind_congr fun secb => ?_
        have hRo : ∀ secrets st,
            simulateQ (primBaseImpl P + decImpl)
              (kemCcaStepPrimWithRo S b
                (Function.update kemKeysBase (pairUnflat S k).1 (pkStar, []))
                ekSks ekPks kemEncs randSs k.val (pairUnflat S k).1 ctStar ssStar
                (.roQuery secrets) st) =
              pure (KeyIndResponse.drKeyResp (P.hkdfDerive96 secrets), st) := by
          intro secrets st
          unfold kemCcaStepPrimWithRo primChalQ
          simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map, simulateQ_pure]
          change (primImpl P (.hkdfDerive96 secrets) >>=
            fun dk => pure (KeyIndResponse.drKeyResp dk, st)) = _
          rw [primImpl_eq_pure_primEvalVal, pure_bind]
          rfl
        have hNe : ∀ q st, (∀ secrets, q ≠ .roQuery secrets) →
            kemCcaStepPrimWithRo S b
              (Function.update kemKeysBase (pairUnflat S k).1 (pkStar, []))
              ekSks ekPks kemEncs randSs k.val (pairUnflat S k).1 ctStar ssStar q st =
            kemCcaStepPrim S b
              (Function.update kemKeysBase (pairUnflat S k).1 (pkStar, []))
              ekSks ekPks kemEncs randSs k.val (pairUnflat S k).1 ctStar ssStar q st := by
          intro q st hne
          cases q with
          | roQuery s => exact absurd rfl (hne s)
          | _ => rfl
        rw [simulateQ_runWithFuel_primRo_eq_stripRoQuery P decImpl _ _ hRo hNe A.run
          (KeyIndState.empty S secb) hTot le_rfl le_rfl]
        rfl
  unfold hndlKemCcaPrimRoSpecAdv hndlKemCcaSpecAdv
  rw [← kemIndCcaExp_pqxdh_eq_spec, ← kemIndCcaExp_pqxdh_eq_spec]
  unfold Computational.Proofs.Hndl.Pqxdh.Defs.kemIndCcaExp
  refine bind_congr fun bit => bind_congr fun kp => bind_congr fun r => ?_
  cases P.kemEncaps kp.1 r with
  | none => rfl
  | some p =>
    refine bind_congr fun ss1 => ?_
    dsimp only
    congr 1
    exact hSim _ kp.1 p.2 (if bit then p.1 else ss1)

/-- Exact advantage equality between `hndlKemCcaPrimRoSpecAdv S b A` and
`hndlKemCcaSpecAdv S b (stripRoQuery P A)`. -/
theorem kemIndCca_primRo_eq_stripRoQuery (P : Primitives) (S : Setup) (b : QueryBudget)
    (A : KeyIndAdversary S)
    (hTot : A.run.IsQueryBoundP (fun q => isGameQuery q = true) b.q_total) :
    SignalPqxdh.Hndl.KemIndCca P (hndlKemCcaPrimRoSpecAdv S b A) =
      SignalPqxdh.Hndl.KemIndCca P (hndlKemCcaSpecAdv S b (stripRoQuery P A)) := by
  unfold SignalPqxdh.Hndl.KemIndCca
  rw [kemIndCcaExp_primRo_eq_stripRoQuery P S b A hTot]

/-- Exact `ProbComp` equality between the `primSpec`-routed `.roQuery` HKDF-PRF reduction on `A`
and the original `#1591` reduction on `stripRoQuery P A` (under `WellFormedDh P`). -/
theorem hkdfPrfExp_primRo_eq_stripRoQuery {P : Primitives} (hDh : WellFormedDh P)
    (S : Setup) (b : QueryBudget) (A : KeyIndAdversary S)
    (hTot : A.run.IsQueryBoundP (fun q => isGameQuery q = true) b.q_total) :
    SignalPqxdh.Hndl.hkdfPrfExp P (hndlHkdfPrfPrimRoSpecAdv S b A) =
      SignalPqxdh.Hndl.hkdfPrfExp P (hndlHkdfPrfSpecAdv S b (stripRoQuery P A)) := by
  have hSim :
      ∀ (cImpl : QueryImpl Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfSpec
          (StateT (List (Bytes × DRKey)) ProbComp)),
        (simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) + cImpl)
          (hndlHkdfPrfPrimRoRedRaw S b A).run).run [] =
        (simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) + cImpl)
          (hndlHkdfPrfRedRaw S b (stripRoQuery P A)).run).run [] := by
    intro cImpl
    dsimp only [hndlHkdfPrfPrimRoRedRaw, hndlHkdfPrfRedRaw]
    by_cases hM : S.N_spk_tot * S.N_send_tot = 0
    · simp only [hM, ↓reduceDIte]
    · simp only [hM, ↓reduceDIte, simulateQ_bind, StateT.run_bind]
      refine bind_congr fun kp => ?_
      unfold hndlHkdfPrfPrimRoRedBody hndlHkdfPrfRedBody
      simp only [simulateQ_bind, StateT.run_bind]
      refine bind_congr fun p1 => bind_congr fun p2 => bind_congr fun p3 =>
        bind_congr fun p4 => bind_congr fun p5 => bind_congr fun p6 => ?_
      split_ifs
      · rfl
      · simp only [simulateQ_bind, StateT.run_bind]
        refine bind_congr fun p7 => ?_
        have hRo : ∀ secrets pst cState,
            (simulateQ
              ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) + cImpl)
              (hkdfPrfStepPrimWithRo S b p1.1 p2.1 p3.1 p5.1 p6.1 kp.1.val (.roQuery secrets) pst)).run
              cState =
            pure ((KeyIndResponse.drKeyResp (P.hkdfDerive96 secrets), pst), cState) := by
          intro secrets pst cState
          unfold hkdfPrfStepPrimWithRo primChalQ
          simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map, simulateQ_pure, StateT.run_bind, StateT.run_pure]
          change ((primImpl P (.hkdfDerive96 secrets) >>= fun dk => pure (dk, cState)) >>=
            fun x => pure ((KeyIndResponse.drKeyResp x.1, pst), x.2)) = _
          rw [primImpl_eq_pure_primEvalVal, pure_bind, pure_bind]
          rfl
        have hNe : ∀ q pst, (∀ secrets, q ≠ .roQuery secrets) →
            hkdfPrfStepPrimWithRo S b p1.1 p2.1 p3.1 p5.1 p6.1 kp.1.val q pst =
            hkdfPrfStepPrim S b p1.1 p2.1 p3.1 p5.1 p6.1 kp.1.val q pst := by
          intro q pst hne
          cases q with
          | roQuery s => exact absurd rfl (hne s)
          | _ => rfl
        rw [simulateQ_runWithFuel_stateT_primRo_eq_stripRoQuery P cImpl _ _ hRo hNe A.run
          (HndlPrfState.empty S p7.1) p7.2 hTot le_rfl le_rfl]
        rfl
  have hValid1 : AllHkdfQueriesValid P (hndlHkdfPrfPrimRoRedRaw S b A).run := by
    unfold hndlHkdfPrfPrimRoRedRaw
    dsimp only
    split_ifs with hM
    · exact allHkdfQueriesValid_of_no_right (isQueryBoundP_embedUnifTo_right _)
    · exact (allHkdfQueriesValid_of_no_right (isQueryBoundP_embedUnifTo_right _)).bind
        fun k => allHkdfQueriesValid_hndlHkdfPrfPrimRoRedBody hDh S b A k
  have hValid2 : AllHkdfQueriesValid P (hndlHkdfPrfRedRaw S b (stripRoQuery P A)).run := by
    unfold hndlHkdfPrfRedRaw
    dsimp only
    split_ifs with hM
    · exact allHkdfQueriesValid_of_no_right (isQueryBoundP_embedUnifTo_right _)
    · exact (allHkdfQueriesValid_of_no_right (isQueryBoundP_embedUnifTo_right _)).bind
        fun k => allHkdfQueriesValid_hndlHkdfPrfRedBody hDh S b (stripRoQuery P A) k
  unfold hndlHkdfPrfPrimRoSpecAdv hndlHkdfPrfSpecAdv
  rw [← hkdfPrfExp_pqxdh_eq_spec_of_valid P _ hValid1,
      ← hkdfPrfExp_pqxdh_eq_spec_of_valid P _ hValid2]
  unfold Computational.Proofs.Hndl.Pqxdh.Defs.hkdfPrfExp
  refine bind_congr fun bit => bind_congr fun ss => ?_
  dsimp only
  congr 1
  exact hSim _

/-- Exact advantage equality between `hndlHkdfPrfPrimRoSpecAdv S b A` and
`hndlHkdfPrfSpecAdv S b (stripRoQuery P A)` under `WellFormedDh P`. -/
theorem hkdfPrf_primRo_eq_stripRoQuery {P : Primitives} (hDh : WellFormedDh P)
    (S : Setup) (b : QueryBudget) (A : KeyIndAdversary S)
    (hTot : A.run.IsQueryBoundP (fun q => isGameQuery q = true) b.q_total) :
    SignalPqxdh.Hndl.HkdfPrf P (hndlHkdfPrfPrimRoSpecAdv S b A) =
      SignalPqxdh.Hndl.HkdfPrf P (hndlHkdfPrfSpecAdv S b (stripRoQuery P A)) := by
  unfold SignalPqxdh.Hndl.HkdfPrf
  rw [hkdfPrfExp_primRo_eq_stripRoQuery hDh S b A hTot]

/-- **Spec-typed standard-model 1-key HNDL PQXDH handshake security theorem (`#1591` → `#1580`):**
bounds `#1580`'s `SignalPqxdh.Hndl.KeyInd1KeyHndl S P A.1` directly in terms of `#1580`'s
`SignalPqxdh.Hndl.KemIndCca` and `SignalPqxdh.Hndl.HkdfPrf` (zero random oracle, zero classical
X25519/Gap-DH/XEdDSA assumptions). -/
theorem pqxdh_hndl_key_ind_1key_security_spec (S : Setup) (P : Primitives)
    (hWf : CryptoWellFormedPrimitivesδ P) (δ : ℝ≥0∞) (hδ : KemDeltaCorrect P δ)
    (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) :
    SignalPqxdh.Hndl.KeyInd1KeyHndl S P A.1 ≤
      hndlPqxdhAdvantageBound S δ
        (SignalPqxdh.Hndl.KemIndCca P hndlCtCollSpecAdv)
        (SignalPqxdh.Hndl.KemIndCca P (hndlKemCcaSpecAdv S b A.1))
        (SignalPqxdh.Hndl.HkdfPrf P (hndlHkdfPrfSpecAdv S b A.1)) := by
  let M : ℕ := S.N_spk_tot * S.N_send_tot
  let H0 : ProbComp Bool := hndlKemHybridExp S P 0 A.1
  let HM : ProbComp Bool := hndlKemHybridExp S P M A.1
  let F0 : ProbComp Bool := hndlPrfHybridExp S P 0 A.1
  let FM : ProbComp Bool := hndlPrfHybridExp S P M A.1
  have h1 := hop1_hndl_bound S P hWf δ hδ A.1
  have h2 := hop2_kemCca_bound S P δ hWf.toWellFormedKemδ hδ b A
  have hBridge : 𝒟[HM] = 𝒟[F0] := evalDist_kemHybridFull_eq_prfHybrid0 S P A.1
  have h3 := hop3_hkdfPrf_bound S P b A
  have h4 : 𝒟[FM].boolBias = 0 := hop4_final_zero S P hWf A.1
  have hBias : 𝒟[H0].boolBias ≤ 2 * 𝒟[H0].boolDist 𝒟[FM] :=
    boolBias_le_two_mul_boolDist_of_eq_zero 𝒟[H0] 𝒟[FM] h4
  have hTri : 𝒟[H0].boolDist 𝒟[FM] ≤ 𝒟[H0].boolDist 𝒟[HM] + 𝒟[HM].boolDist 𝒟[FM] :=
    ENNReal.absDiff_triangle (𝒟[H0] {true}) (𝒟[HM] {true}) (𝒟[FM] {true})
  have hDist : 𝒟[H0].boolDist 𝒟[FM] ≤
      (M : ℝ≥0∞) * (Computational.Proofs.Hndl.Pqxdh.Defs.KemIndCca P (hndlKemCcaRed S b A) + δ) +
      (M : ℝ≥0∞) * Computational.Proofs.Hndl.Pqxdh.Defs.HkdfPrf P (hndlHkdfPrfRed S b A) := by
    calc 𝒟[H0].boolDist 𝒟[FM]
        ≤ 𝒟[H0].boolDist 𝒟[HM] + 𝒟[HM].boolDist 𝒟[FM] := hTri
      _ = 𝒟[H0].boolDist 𝒟[HM] + 𝒟[F0].boolDist 𝒟[FM] := by rw [hBridge]
      _ ≤ (M : ℝ≥0∞) *
            (Computational.Proofs.Hndl.Pqxdh.Defs.KemIndCca P (hndlKemCcaRed S b A) + δ) +
          (M : ℝ≥0∞) * Computational.Proofs.Hndl.Pqxdh.Defs.HkdfPrf P (hndlHkdfPrfRed S b A) :=
          add_le_add h2 h3
  have hH0 : 𝒟[H0].boolBias ≤
      2 * (M : ℝ≥0∞) *
        (Computational.Proofs.Hndl.Pqxdh.Defs.KemIndCca P (hndlKemCcaRed S b A) + δ) +
      2 * (M : ℝ≥0∞) * Computational.Proofs.Hndl.Pqxdh.Defs.HkdfPrf P (hndlHkdfPrfRed S b A) := by
    calc 𝒟[H0].boolBias
        ≤ 2 * 𝒟[H0].boolDist 𝒟[FM] := hBias
      _ ≤ 2 * ((M : ℝ≥0∞) *
            (Computational.Proofs.Hndl.Pqxdh.Defs.KemIndCca P (hndlKemCcaRed S b A) + δ) +
          (M : ℝ≥0∞) * Computational.Proofs.Hndl.Pqxdh.Defs.HkdfPrf P (hndlHkdfPrfRed S b A)) := by
          gcongr
      _ = 2 * (M : ℝ≥0∞) *
            (Computational.Proofs.Hndl.Pqxdh.Defs.KemIndCca P (hndlKemCcaRed S b A) + δ) +
          2 * (M : ℝ≥0∞) * Computational.Proofs.Hndl.Pqxdh.Defs.HkdfPrf P (hndlHkdfPrfRed S b A) := by
          rw [mul_add, ← mul_assoc, ← mul_assoc]
  have hMain :
      Computational.Proofs.Hndl.Pqxdh.Defs.KeyInd1KeyHndlAdvantage S P A.1 ≤
        hndlPqxdhAdvantageBound S δ
          (Computational.Proofs.Hndl.Pqxdh.Defs.KemIndCca P ctCollAdv)
          (Computational.Proofs.Hndl.Pqxdh.Defs.KemIndCca P (hndlKemCcaRed S b A))
          (Computational.Proofs.Hndl.Pqxdh.Defs.HkdfPrf P (hndlHkdfPrfRed S b A)) := by
    unfold hndlPqxdhAdvantageBound
    dsimp only
    calc Computational.Proofs.Hndl.Pqxdh.Defs.KeyInd1KeyHndlAdvantage S P A.1
        ≤ 𝒟[H0].boolBias +
          ((S.N_spk_tot * (S.N_spk_tot - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 +
          ((S.N_send_tot * (S.N_send_tot - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 +
          ((S.N_spk_tot * (S.N_send_tot * (S.N_send_tot - 1) / 2) : ℕ) : ℝ≥0∞) *
            (Computational.Proofs.Hndl.Pqxdh.Defs.KemIndCca P ctCollAdv +
              1 / (2 : ℝ≥0∞) ^ 256) +
          (M : ℝ≥0∞) * δ := h1
      _ ≤ (2 * (M : ℝ≥0∞) *
            (Computational.Proofs.Hndl.Pqxdh.Defs.KemIndCca P (hndlKemCcaRed S b A) + δ) +
           2 * (M : ℝ≥0∞) * Computational.Proofs.Hndl.Pqxdh.Defs.HkdfPrf P (hndlHkdfPrfRed S b A)) +
          ((S.N_spk_tot * (S.N_spk_tot - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 +
          ((S.N_send_tot * (S.N_send_tot - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 +
          ((S.N_spk_tot * (S.N_send_tot * (S.N_send_tot - 1) / 2) : ℕ) : ℝ≥0∞) *
            (Computational.Proofs.Hndl.Pqxdh.Defs.KemIndCca P ctCollAdv +
              1 / (2 : ℝ≥0∞) ^ 256) +
          (M : ℝ≥0∞) * δ := by gcongr
      _ = ((S.N_spk_tot * (S.N_spk_tot - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 +
          ((S.N_send_tot * (S.N_send_tot - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 +
          ((S.N_spk_tot * (S.N_send_tot * (S.N_send_tot - 1) / 2) : ℕ) : ℝ≥0∞) *
            (Computational.Proofs.Hndl.Pqxdh.Defs.KemIndCca P ctCollAdv +
              1 / (2 : ℝ≥0∞) ^ 256) +
          2 * (M : ℝ≥0∞) *
            Computational.Proofs.Hndl.Pqxdh.Defs.KemIndCca P (hndlKemCcaRed S b A) +
          3 * (M : ℝ≥0∞) * δ +
          2 * (M : ℝ≥0∞) * Computational.Proofs.Hndl.Pqxdh.Defs.HkdfPrf P (hndlHkdfPrfRed S b A) := by
          ring
  have hCt : Computational.Proofs.Hndl.Pqxdh.Defs.KemIndCca P ctCollAdv =
      SignalPqxdh.Hndl.KemIndCca P hndlCtCollSpecAdv :=
    kemIndCca_pqxdh_eq_spec P ctCollAdv
  have hKem :
      Computational.Proofs.Hndl.Pqxdh.Defs.KemIndCca P (hndlKemCcaRed S b A) =
      SignalPqxdh.Hndl.KemIndCca P (hndlKemCcaSpecAdv S b A.1) := by
    rw [hndlKemCcaRed_eq_raw]
    exact kemIndCca_pqxdh_eq_spec P (hndlKemCcaRedRaw S b A.1)
  have hValid : AllHkdfQueriesValid P (hndlHkdfPrfRedRaw S b A.1).run := by
    unfold hndlHkdfPrfRedRaw
    dsimp only
    split_ifs with hM
    · exact allHkdfQueriesValid_of_no_right (isQueryBoundP_embedUnifTo_right _)
    · exact (allHkdfQueriesValid_of_no_right (isQueryBoundP_embedUnifTo_right _)).bind
        fun k => allHkdfQueriesValid_hndlHkdfPrfRedBody hWf.toWellFormedDh S b A.1 k
  have hPrf :
      Computational.Proofs.Hndl.Pqxdh.Defs.HkdfPrf P (hndlHkdfPrfRed S b A) =
      SignalPqxdh.Hndl.HkdfPrf P (hndlHkdfPrfSpecAdv S b A.1) := by
    rw [hndlHkdfPrfRed_eq_raw]
    exact hkdfPrf_pqxdh_eq_spec_of_valid P (hndlHkdfPrfRedRaw S b A.1) hValid
  rw [← keyInd1KeyHndlAdvantage_pqxdh_eq_spec, ← hCt, ← hKem, ← hPrf]
  exact hMain

/-- Closed-form `#1580`-typed HNDL handshake advantage bound for `#1586`'s `CompCli` handshake
adversary `advK`, expressed over the `Primitives`-agnostic `primSpec`-routed `.roQuery`
reductions `hndlKemCcaPrimRoSpecAdv` and `hndlHkdfPrfPrimRoSpecAdv`. -/
@[expose] noncomputable def hndlHandshakeBoundForCompCli (S : Setup) (P : Primitives)
    (δ : ℝ≥0∞) (b : QueryBudget) (advK : KeyIndAdversary S) : ℝ≥0∞ :=
  hndlPqxdhAdvantageBound S δ
    (SignalPqxdh.Hndl.KemIndCca P hndlCtCollSpecAdv)
    (SignalPqxdh.Hndl.KemIndCca P (hndlKemCcaPrimRoSpecAdv S b advK))
    (SignalPqxdh.Hndl.HkdfPrf P (hndlHkdfPrfPrimRoSpecAdv S b advK))

/-- **Direct `#1591` → `#1586` handshake discharge:** unconditionally proves `#1586`'s
`CompCli.Defs.KeyInd1KeyHndlBoundAt` hypothesis from `#1591` at `hndlHandshakeBoundForCompCli`. -/
theorem compCli_keyInd1KeyHndlBoundAt_of_pqxdh (S : Setup) (P : Primitives)
    (hWf : CryptoWellFormedPrimitivesδ P) (δ : ℝ≥0∞) (hδ : KemDeltaCorrect P δ)
    (b : QueryBudget) :
    KeyInd1KeyHndlBoundAt S P b (hndlHandshakeBoundForCompCli S P δ b) := by
  intro advK hQ
  rw [compCli_keyInd1KeyHndlAdvantage_eq_spec_stripRoQuery]
  have hSpec := pqxdh_hndl_key_ind_1key_security_spec S P hWf δ hδ b
    ⟨stripRoQuery P advK, queryBounded_stripRoQuery P hQ⟩
  rw [← kemIndCca_primRo_eq_stripRoQuery P S b advK hQ.2.2.2.1,
      ← hkdfPrf_primRo_eq_stripRoQuery hWf.toWellFormedDh S b advK hQ.2.2.2.1] at hSpec
  exact hSpec

/-! ## 6. Handshake Adversary-Class Scalar Wrapper & Word-RAM Cost-Lifting Seam -/

/-- The 2 post-quantum handshake primitive insecurity bounds (`KemIndCca` and standard-model
`HkdfPrf`, zero random oracle, zero Gap-DH/X25519/XEdDSA). Companion to `#1586`'s
`SessHndlInSecValues`. -/
structure HndlHandshakeInSecValues where
  kemIndCca : ℝ≥0∞
  hkdfPrf   : ℝ≥0∞

/-- Adversary-class / resource predicates restricting the 2 post-quantum handshake primitives
(eliminating unbounded `∀ B` brute-force quantification on concrete `Primitives`). -/
structure HndlHandshakeAdvClasses where
  kemIndCca : SignalPqxdh.Hndl.KemIndCcaAdv → Prop
  hkdfPrf   : SignalPqxdh.Hndl.HkdfPrfAdv → Prop

/-- Asserts that `H` dominates `#1580`'s `KemIndCca` and `HkdfPrf` on `P` over adversary classes
`clsH`. -/
@[expose] def HndlHandshakePrimitiveBounds (P : Primitives)
    (clsH : HndlHandshakeAdvClasses) (H : HndlHandshakeInSecValues) : Prop :=
  (∀ B, clsH.kemIndCca B → SignalPqxdh.Hndl.KemIndCca P B ≤ H.kemIndCca) ∧
  (∀ B, clsH.hkdfPrf B → SignalPqxdh.Hndl.HkdfPrf P B ≤ H.hkdfPrf)

/-- Membership of the 3 explicit `Primitives`-agnostic handshake reductions (`hndlCtCollSpecAdv`,
`hndlKemCcaPrimRoSpecAdv`, `hndlHkdfPrfPrimRoSpecAdv`) for `advK` in `clsH`. -/
@[expose] def HndlHandshakeRedsInClasses (S : Setup) (b : QueryBudget)
    (advK : KeyIndAdversary S) (clsH : HndlHandshakeAdvClasses) : Prop :=
  clsH.kemIndCca hndlCtCollSpecAdv ∧
  clsH.kemIndCca (hndlKemCcaPrimRoSpecAdv S b advK) ∧
  clsH.hkdfPrf (hndlHkdfPrfPrimRoSpecAdv S b advK)

theorem hndlHandshakeBoundForCompCli_le_scalar (S : Setup) (P : Primitives) (δ : ℝ≥0∞)
    (b : QueryBudget) (advK : KeyIndAdversary S)
    (clsH : HndlHandshakeAdvClasses) (H : HndlHandshakeInSecValues)
    (hH : HndlHandshakePrimitiveBounds P clsH H)
    (hClsH : HndlHandshakeRedsInClasses S b advK clsH) :
    hndlHandshakeBoundForCompCli S P δ b advK ≤
      hndlPqxdhAdvantageBound S δ H.kemIndCca H.kemIndCca H.hkdfPrf := by
  unfold hndlHandshakeBoundForCompCli hndlPqxdhAdvantageBound
  dsimp only
  have h1 := hH.1 _ hClsH.1
  have h2 := hH.1 _ hClsH.2.1
  have h3 := hH.2 _ hClsH.2.2
  gcongr

/-- **Word-RAM Cost-Lifting Seam (`#1591` → `#1580` `InSec*` suprema):**
Whenever the follow-up Word-RAM lifting proof certifies `KemIndCcaNativeRAMWithin w T D` for
`hndlCtCollSpecAdv` and `hndlKemCcaSpecAdv S b A.1`, and `HkdfPrfNativeRAMWithin w T D` for
`hndlHkdfPrfSpecAdv S b A.1`, `#1591`'s proved handshake security theorem immediately lifts to
`#1580`'s `(w, T, D)`-bounded `InSecKemIndCca` and `InSecHkdfPrf` suprema. -/
theorem pqxdh_hndl_key_ind_inSec_of_ramLifting (S : Setup) (P : Primitives)
    (hWf : CryptoWellFormedPrimitivesδ P) (δ : ℝ≥0∞) (hδ : KemDeltaCorrect P δ)
    (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b)
    (w T D q_dec q_prf q_prim : ℕ)
    (hq_dec : b.q_total ≤ q_dec) (hq_prf : b.q_total ≤ q_prf)
    (hq_prim1 : 1 ≤ q_prim) (hq_prim : hndlRedPrimBudget S b ≤ q_prim)
    (hRamCt : KemIndCcaNativeRAMWithin w T D hndlCtCollSpecAdv)
    (hRamKem : KemIndCcaNativeRAMWithin w T D (hndlKemCcaSpecAdv S b A.1))
    (hRamPrf : HkdfPrfNativeRAMWithin w T D (hndlHkdfPrfSpecAdv S b A.1)) :
    SignalPqxdh.Hndl.KeyInd1KeyHndl S P A.1 ≤
      hndlPqxdhAdvantageBound S δ
        (InSecKemIndCca P w T D q_dec q_prim)
        (InSecKemIndCca P w T D q_dec q_prim)
        (InSecHkdfPrf P w T D q_prf q_prim) := by
  have hBase := pqxdh_hndl_key_ind_1key_security_spec S P hWf δ hδ b A
  have hCtB := hndlCtCollSpecAdv_bounded
  have hKemB := hndlKemCcaSpecAdv_bounded S b A
  have hPrfB := hndlHkdfPrfSpecAdv_bounded S b A
  have hLeCt : SignalPqxdh.Hndl.KemIndCca P hndlCtCollSpecAdv ≤
      InSecKemIndCca P w T D q_dec q_prim :=
    le_iSup_of_le hndlCtCollSpecAdv <|
      le_iSup_of_le ⟨hCtB.1, by omega, by omega⟩ <|
        le_iSup_of_le hRamCt le_rfl
  have hLeKem : SignalPqxdh.Hndl.KemIndCca P (hndlKemCcaSpecAdv S b A.1) ≤
      InSecKemIndCca P w T D q_dec q_prim :=
    le_iSup_of_le (hndlKemCcaSpecAdv S b A.1) <|
      le_iSup_of_le ⟨hKemB.1, hKemB.2.1.trans hq_dec, hKemB.2.2.trans hq_prim⟩ <|
        le_iSup_of_le hRamKem le_rfl
  have hLePrf : SignalPqxdh.Hndl.HkdfPrf P (hndlHkdfPrfSpecAdv S b A.1) ≤
      InSecHkdfPrf P w T D q_prf q_prim :=
    le_iSup_of_le (hndlHkdfPrfSpecAdv S b A.1) <|
      le_iSup_of_le ⟨hPrfB.1, hPrfB.2.1.trans hq_prf, hPrfB.2.2.trans hq_prim⟩ <|
        le_iSup_of_le hRamPrf le_rfl
  refine hBase.trans ?_
  unfold hndlPqxdhAdvantageBound
  dsimp only
  gcongr

/-- **Word-RAM Cost-Lifting Seam (`#1586` `CompCli` → `#1580` `InSec*` suprema):**
Lifts `#1586`'s `CompCli.Defs.KeyInd1KeyHndlAdvantage` (where `.roQuery` evaluates real
`P.hkdfDerive96`) directly to `#1580`'s `(w, T, D)`-bounded `InSecKemIndCca` and `InSecHkdfPrf`
suprema using the `Primitives`-agnostic `primSpec`-routed `.roQuery` reductions
`hndlKemCcaPrimRoSpecAdv` and `hndlHkdfPrfPrimRoSpecAdv` (valid for arbitrary `b.q_ro ≥ 0`). -/
theorem compCli_hndl_key_ind_inSec_of_ramLifting (S : Setup) (P : Primitives)
    (hWf : CryptoWellFormedPrimitivesδ P) (δ : ℝ≥0∞) (hδ : KemDeltaCorrect P δ)
    (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b)
    (w T D q_dec q_prf q_prim : ℕ)
    (hq_dec : b.q_total ≤ q_dec) (hq_prf : b.q_total ≤ q_prf)
    (hq_prim1 : 1 ≤ q_prim) (hq_prim : hndlRedPrimBudget S b ≤ q_prim)
    (hRamCt : KemIndCcaNativeRAMWithin w T D hndlCtCollSpecAdv)
    (hRamKem : KemIndCcaNativeRAMWithin w T D (hndlKemCcaPrimRoSpecAdv S b A.1))
    (hRamPrf : HkdfPrfNativeRAMWithin w T D (hndlHkdfPrfPrimRoSpecAdv S b A.1)) :
    Computational.Proofs.Hndl.CompCli.Defs.KeyInd1KeyHndlAdvantage S P A.1 ≤
      hndlPqxdhAdvantageBound S δ
        (InSecKemIndCca P w T D q_dec q_prim)
        (InSecKemIndCca P w T D q_dec q_prim)
        (InSecHkdfPrf P w T D q_prf q_prim) := by
  have hBase := compCli_keyInd1KeyHndlBoundAt_of_pqxdh S P hWf δ hδ b A.1 A.2
  have hCtB := hndlCtCollSpecAdv_bounded
  have hKemB := hndlKemCcaPrimRoSpecAdv_bounded S b A.1
  have hPrfB := hndlHkdfPrfPrimRoSpecAdv_bounded S b A.1
  have hLeCt : SignalPqxdh.Hndl.KemIndCca P hndlCtCollSpecAdv ≤
      InSecKemIndCca P w T D q_dec q_prim :=
    le_iSup_of_le hndlCtCollSpecAdv <|
      le_iSup_of_le ⟨hCtB.1, by omega, by omega⟩ <|
        le_iSup_of_le hRamCt le_rfl
  have hLeKem : SignalPqxdh.Hndl.KemIndCca P (hndlKemCcaPrimRoSpecAdv S b A.1) ≤
      InSecKemIndCca P w T D q_dec q_prim :=
    le_iSup_of_le (hndlKemCcaPrimRoSpecAdv S b A.1) <|
      le_iSup_of_le ⟨hKemB.1, hKemB.2.1.trans hq_dec, hKemB.2.2.trans hq_prim⟩ <|
        le_iSup_of_le hRamKem le_rfl
  have hLePrf : SignalPqxdh.Hndl.HkdfPrf P (hndlHkdfPrfPrimRoSpecAdv S b A.1) ≤
      InSecHkdfPrf P w T D q_prf q_prim :=
    le_iSup_of_le (hndlHkdfPrfPrimRoSpecAdv S b A.1) <|
      le_iSup_of_le ⟨hPrfB.1, hPrfB.2.1.trans hq_prf, hPrfB.2.2.trans hq_prim⟩ <|
        le_iSup_of_le hRamPrf le_rfl
  refine hBase.trans ?_
  unfold hndlHandshakeBoundForCompCli hndlPqxdhAdvantageBound
  dsimp only
  gcongr

end Computational.Proofs.Hndl.Glue.GameEquivBase
