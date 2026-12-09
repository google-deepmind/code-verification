/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5ForgeryA -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5SlotPrf -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5SendTag -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.AuthPrfHmacB
import Computational.Proofs.SignalPqxdh.Security.AuthPrfHmacD
import Computational.Proofs.SignalPqxdh.Security.AuthPrfHmacHA
import Computational.Proofs.SignalPqxdh.Security.AuthPrfHmacHB
import Computational.Proofs.SignalPqxdh.Security.AuthPrfHmacHD
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

/-!
# Audit M5: Branch-B `PrfHmac` arm, Joint Disjointness, and `G3.8_send → G4_fn` Hop

Completes the Audit M5 `G3.8_send → G4_fn` authentication hop:

1. **Section 1 (Branch-B `PrfHmac` arm):** Defines `prfHmacBArm` / `prfHmacBExp` (testing the
   truncated 8-byte HMAC tag at MK birth index `j_mk`), proves query bounds (`≤ S.N_recv_tot`
   `prfHmacSpec` queries and `≤ primQueryBudget S b` primitive queries), and proves
   `prob_mkBirth_le_prfHmacBExp_real`.
2. **Section 2 (Joint Disjointness on `G4_joint`):** Defines `runAuthM5JointCounts` recording
   mutually exclusive Branch-A forgery attempts (`cntA`) and Branch-B per-MK-index tag checks
   (`pendB`) with `cntA + pendB.length ≤ S.N_recv_tot`, bounds both ideal-RF tails against
   `runAuthM5JointCounts`, and derives `joint_ideal_rf_tail_le : ≤ (S.N_recv_tot : ℝ) / 2^64`.
3. **Section 3 (Joint `2 * S.N_sess_tot`-arm `prfHmacReductionAuthM5` and `G3.8_send → G4_fn`):**
   Assembles the `2 * S.N_sess_tot`-arm `PrfHmacAdv` (`S.N_sess_tot` Branch-A arms + `S.N_send_tot`
   send-tag arms + `S.N_recv_tot` Branch-B arms), proves `prfHmacReductionAuthM5_bounded`, and
   proves `authM5_hop_G3_8_G4_fn_le` matching `pqxdhAuthBound` verbatim.
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators
open OracleSpec OracleComp MeasureTheory
open SignalPqxdh SignalPqxdh.Security
open SignalPqxdh.Security.AuthSubHops1to3
open SignalPqxdh.Security.FgGapDh hiding primQ embedUnif embedPrim

namespace Proofs.SignalPqxdh.Security

/-! ## Shared expectation-coupling and query-bound helpers -/

private theorem evalDist_bind_true_eq_probExpect_gen {α : Type} (mx : ProbComp α)
    (k : α → ProbComp Bool) :
    𝒟[mx >>= k] {true} = probExpect mx (fun a => 𝒟[k a] {true}) := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  rw [evalDist_bind_of_discrete,
    MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
  rfl

/-- One-sided expectation coupling for `ℝ≥0∞`-valued observables. -/
private def CplExp {α β : Type} (R : α → β → Prop) (mx : ProbComp α) (my : ProbComp β) : Prop :=
  ∀ (fL : α → ℝ≥0∞) (fR : β → ℝ≥0∞), (∀ a b, R a b → fL a ≤ fR b) →
    probExpect mx fL ≤ probExpect my fR

private theorem CplExp_pure {α β : Type} {R : α → β → Prop} {a : α} {b : β} (h : R a b) :
    CplExp R (pure a) (pure b) := fun fL fR hF => by
  simpa only [probExpect_pure] using hF a b h

private theorem CplExp_bind {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}
    {mx : ProbComp α} {my : ProbComp β} {f : α → ProbComp γ} {g : β → ProbComp δ}
    (h : CplExp R mx my) (hfg : ∀ a b, R a b → CplExp S (f a) (g b)) :
    CplExp S (mx >>= f) (my >>= g) := fun fL fR hF => by
  rw [probExpect_bind, probExpect_bind]
  exact h _ _ (fun a b hab => hfg a b hab fL fR hF)

private theorem CplExp_same {α β γ : Type} {R : β → γ → Prop} (mx : ProbComp α)
    {f : α → ProbComp β} {g : α → ProbComp γ}
    (h : ∀ a ∈ support mx, CplExp R (f a) (g a)) : CplExp R (mx >>= f) (mx >>= g) := fun fL fR hF => by
  rw [probExpect_bind, probExpect_bind]
  exact probExpect_mono_of_support mx _ _ (fun a ha => h a ha fL fR hF)

private theorem CplExp_left_const {α β γ : Type} {R : β → γ → Prop} (mx : ProbComp α)
    {f : α → ProbComp β} {my : ProbComp γ}
    (h : ∀ a ∈ support mx, CplExp R (f a) my) : CplExp R (mx >>= f) my := fun fL fR hF => by
  rw [probExpect_bind]
  exact probExpect_const_le_of_support mx _ _ (fun a ha => h a ha fL fR hF)

private theorem CplExp_simulateQ {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ₁ σ₂ α : Type}
    (impl₁ : QueryImpl spec (StateT σ₁ ProbComp))
    (impl₂ : QueryImpl spec (StateT σ₂ ProbComp))
    (I : σ₁ → σ₂ → Prop)
    (himpl : ∀ (t : ι) (s₁ : σ₁) (s₂ : σ₂), I s₁ s₂ →
      CplExp (fun p q => p.1 = q.1 ∧ I p.2 q.2) ((impl₁ t).run s₁) ((impl₂ t).run s₂))
    (mx : OracleComp spec α) :
    ∀ (s₁ : σ₁) (s₂ : σ₂), I s₁ s₂ →
      CplExp (fun p q => p.1 = q.1 ∧ I p.2 q.2)
        ((simulateQ impl₁ mx).run s₁) ((simulateQ impl₂ mx).run s₂) := by
  induction mx using OracleComp.inductionOn with
  | pure a =>
    intro s₁ s₂ hs
    simp only [simulateQ_pure, StateT.run_pure]
    exact CplExp_pure ⟨rfl, hs⟩
  | query_bind t mx ih =>
    intro s₁ s₂ hs
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    refine CplExp_bind (himpl t s₁ s₂ hs) ?_
    rintro ⟨u₁, s₁'⟩ ⟨u₂, s₂'⟩ ⟨h1, h2⟩
    simp only at h1 h2
    subst h1
    exact ih u₁ s₁' s₂' h2

private theorem CplExp_simulateQ_sendRecv {S : Setup} {σ₁ σ₂ α : Type}
    (impl₁ : QueryImpl (authSpec S) (StateT σ₁ ProbComp))
    (impl₂ : QueryImpl (authSpec S) (StateT σ₂ ProbComp))
    (I : Nat → Nat → σ₁ → σ₂ → Prop)
    (himpl : ∀ (gq : AuthQuery S) (E D : Nat) (s₁ : σ₁) (s₂ : σ₂), I E D s₁ s₂ →
      (isAuthSendQuery (.inr gq) → 0 < E) →
      (isAuthRecvQuery (.inr gq) → 0 < D) →
      CplExp (fun p q => p.1 = q.1 ∧
          I (if isAuthSendQuery (.inr gq) then E - 1 else E)
            (if isAuthRecvQuery (.inr gq) then D - 1 else D) p.2 q.2)
        ((impl₁ gq).run s₁) ((impl₂ gq).run s₂))
    (oa : OracleComp (unifSpec + authSpec S) α) :
    ∀ (E D : Nat),
      OracleComp.IsQueryBoundP oa isAuthSendQuery E →
      OracleComp.IsQueryBoundP oa isAuthRecvQuery D →
      ∀ (s₁ : σ₁) (s₂ : σ₂), I E D s₁ s₂ →
        CplExp (fun p q => p.1 = q.1 ∧ ∃ E' D', I E' D' p.2 q.2)
          ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ₁ ProbComp) + impl₁) oa).run s₁)
          ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ₂ ProbComp) + impl₂) oa).run s₂) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro E D _ _ s₁ s₂ hs
    simp only [simulateQ_pure, StateT.run_pure]
    exact CplExp_pure ⟨rfl, E, D, hs⟩
  | query_bind t mx ih =>
    intro E D hE hD s₁ s₂ hs
    rw [isQueryBoundP_query_bind_iff] at hE hD
    rcases t with uq | gq
    · simp only [isAuthSendQuery, isAuthRecvQuery, ↓reduceIte] at hE hD
      rw [simulateQ_run_query_inl_m5, simulateQ_run_query_inl_m5]
      exact CplExp_same ($ᵗ Fin (uq + 1)) fun u _ => ih u E D (hE.2 u) (hD.2 u) s₁ s₂ hs
    · have hSendPos : isAuthSendQuery (.inr gq) → 0 < E := fun h =>
        hE.1.elim (fun hn => False.elim (hn h)) id
      have hRecvPos : isAuthRecvQuery (.inr gq) → 0 < D := fun h =>
        hD.1.elim (fun hn => False.elim (hn h)) id
      rw [simulateQ_run_query_inr_m5, simulateQ_run_query_inr_m5]
      refine CplExp_bind (himpl gq E D s₁ s₂ hs hSendPos hRecvPos) ?_
      rintro ⟨u₁, s₁'⟩ ⟨u₂, s₂'⟩ ⟨h1, h2⟩
      simp only at h1 h2; subst h1
      exact ih u₁ (if isAuthSendQuery (.inr gq) then E - 1 else E)
        (if isAuthRecvQuery (.inr gq) then D - 1 else D) (hE.2 u₁) (hD.2 u₁) s₁' s₂' h2

private theorem aeadDec_isSome_imp_macTag_eq (P : Primitives) (hWF : WellFormedPrimitivesδ P)
    (mk : MessageKeys) (ad ct : Bytes)
    (h : (P.aeadDec mk ad ct).isSome = true) :
    24 ≤ ct.length ∧
      (etmTag ct == (hmacSha256Ref P mk.macKey (aeadMacInput ad (etmBody ct))).take 8) = true := by
  have hLen := ha_dec_length P hWF mk ad ct h
  refine ⟨hLen, ?_⟩
  rw [hWF.aeadDec_eq_ref] at h
  unfold aes256CbcHmacDecRef at h
  simp only [ge_iff_le, hLen, ↓reduceIte] at h
  split_ifs at h with hTag
  · exact beq_iff_eq.mpr (by simpa [etmTag, etmBody] using hTag)
  · simp at h

private theorem isQueryBoundP_prfHmacPrimQ_prim' (op : PrimQuery) :
    OracleComp.IsQueryBoundP (prfHmacPrimQ op) (fun q => isPrimQuery q = true) 1 :=
  isQueryBoundP_embedPrim_prim (primBounded_primQ op)

private theorem isQueryBoundP_prfHmacUnif_prim' {α : Type} (mx : ProbComp α) :
    OracleComp.IsQueryBoundP (prfHmacUnif mx) (fun q => isPrimQuery q = true) 0 :=
  isQueryBoundP_embedPrim_prim (primBounded_embedUnif mx 0)

private theorem isQueryBoundP_prfHmacEvalQ_prim' (x : Bytes) :
    OracleComp.IsQueryBoundP (prfHmacEvalQ x) (fun q => isPrimQuery q = true) 0 := by
  unfold prfHmacEvalQ
  rw [show liftM (OracleSpec.query (spec := PrfHmacSimSpec) (Sum.inr (.eval x))) =
      (liftM (OracleSpec.query (spec := PrfHmacSimSpec) (Sum.inr (.eval x))) >>= pure) by simp]
  rw [isQueryBoundP_query_bind_iff]
  refine ⟨Or.inl (by simp [isPrimQuery]), fun _ => ?_⟩
  simp only [isPrimQuery, Bool.false_eq_true, ↓reduceIte]
  exact isQueryBoundP_pure _ _ 0

private theorem isQueryBoundP_prfHmacEvalQ_right' (x : Bytes) :
    OracleComp.IsQueryBoundP (prfHmacEvalQ x) (fun q => q.isRight = true) 1 := by
  unfold prfHmacEvalQ
  rw [show liftM (OracleSpec.query (spec := PrfHmacSimSpec) (Sum.inr (.eval x))) =
      (liftM (OracleSpec.query (spec := PrfHmacSimSpec) (Sum.inr (.eval x))) >>= pure) by simp]
  rw [isQueryBoundP_query_bind_iff]
  refine ⟨Or.inr (by omega), fun _ => ?_⟩
  simp only [Sum.isRight_inr, ↓reduceIte]
  exact isQueryBoundP_pure _ _ 0

private theorem sim_prfFull_embedPrim' (P : Primitives) (bit : Bool) (k : Bytes) {α : Type}
    (oa : OracleComp PrimBaseSpec α) (c : List (Bytes × Bytes)) :
    (simulateQ (prfFullImpl P bit k) (embedPrim oa)).run c =
      (fun a => (a, c)) <$> simulateQ (primBaseImpl P) oa := by
  unfold prfFullImpl
  exact simulateQ_embedPrim_run P (prfEvalImpl P bit k) oa c

private theorem sim_prfFull_unif' (P : Primitives) (bit : Bool) (k : Bytes) {α : Type}
    (mx : ProbComp α) (c : List (Bytes × Bytes)) :
    (simulateQ (prfFullImpl P bit k) (prfHmacUnif mx)).run c =
      (fun a => (a, c)) <$> mx := by
  unfold prfHmacUnif
  rw [sim_prfFull_embedPrim', simulateQ_embedUnif]

private theorem sim_prfFull_primQ_spqrInitRecv (P : Primitives) (bit : Bool) (k : Bytes)
    (pqrKey msg : Bytes) (c : List (Bytes × Bytes)) :
    (simulateQ (prfFullImpl P bit k) (prfHmacPrimQ (.spqrInitRecv pqrKey msg))).run c =
      pure (P.spqrInitRecv pqrKey msg, c) := by
  unfold prfHmacPrimQ
  rw [sim_prfFull_embedPrim', simulateQ_primQ_spqrInitRecv_m5, map_pure]

private theorem sim_prfFull_evalQ_true (P : Primitives) (k x : Bytes)
    (c : List (Bytes × Bytes)) :
    (simulateQ (prfFullImpl P true k) (prfHmacEvalQ x)).run c =
      pure (hmacSha256Ref P k x, c) := by
  unfold prfHmacEvalQ prfFullImpl prfEvalImpl
  simp [simulateQ_query, QueryImpl.add_apply_inr]

private theorem sim_prfFull_evalQ_false (P : Primitives) (k x : Bytes)
    (c : List (Bytes × Bytes)) :
    (simulateQ (prfFullImpl P false k) (prfHmacEvalQ x)).run c =
      match c.find? (fun (m, _) => m == x) with
      | some (_, t) => pure (t, c)
      | none => sampleBytes32 >>= fun t => pure (t, (x, t) :: c) := by
  unfold prfHmacEvalQ prfFullImpl prfEvalImpl
  simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
    QueryImpl.add_apply_inr, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
    pure_bind]
  cases c.find? (fun (m, _) => m == x) with
  | none =>
    simp [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set]
  | some p => rcases p with ⟨_, _⟩; simp [StateT.run_pure]

private theorem simQ_auth_inl {S : Setup} {σ α : Type}
    (step : AuthQuery S → σ → ProbComp (AuthResponse × σ))
    (uq : ℕ) (mx : (unifSpec + authSpec S).Range (Sum.inl uq) → OracleComp (unifSpec + authSpec S) α)
    (st : σ) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) +
      (fun q => StateT.mk (step q))) (liftM (OracleSpec.query (Sum.inl uq)) >>= mx)).run st =
      (($ᵗ Fin (uq + 1)) >>= fun u =>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) +
          (fun q => StateT.mk (step q))) (mx u)).run st) :=
  simulateQ_run_query_inl_m5 (spec := authSpec S) (fun q => StateT.mk (step q)) uq mx st

private theorem simQ_auth_inr {S : Setup} {σ α : Type}
    (step : AuthQuery S → σ → ProbComp (AuthResponse × σ))
    (gq : AuthQuery S) (mx : (unifSpec + authSpec S).Range (Sum.inr gq) → OracleComp (unifSpec + authSpec S) α)
    (st : σ) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) +
      (fun q => StateT.mk (step q))) (liftM (OracleSpec.query (Sum.inr gq)) >>= mx)).run st =
      (step gq st >>= fun x =>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) +
          (fun q => StateT.mk (step q))) (mx x.1)).run x.2) :=
  simulateQ_run_query_inr_m5 (spec := authSpec S) (fun q => StateT.mk (step q)) gq mx st

private def cacheAuthAdvKeysHyb {S : Setup} (P : Primitives) (h : AuthHybridState S) :
    AuthHybridState S :=
  { h with base := { h.base with advKeys := h.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) } }

private theorem authM5RecvTag_finishPure_cacheHyb {S : Setup} (checkAuth : Bool) (P : Primitives)
    (tag : AuthM5RecvTag S) (schedRes : AuthM5RecvScheduleRes S) :
    (tag.mapHst (cacheAuthAdvKeysHyb P)).finishPure checkAuth P schedRes =
      Prod.map id (cacheAuthAdvKeysM5 P) (tag.finishPure checkAuth P schedRes) :=
  authM5RecvTag_finishPure_cache checkAuth P tag schedRes

private theorem hdEps_ne_top : hdEps ≠ ⊤ := by
  unfold hdEps; exact ENNReal.inv_ne_top.mpr (by norm_num)

private theorem authM5RecvTag_mapHst_lengths {S : Setup} {P : Primitives}
    (f : AuthHybridState S → AuthHybridState S)
    (hf : ∀ h, (f h).base.principals = h.base.principals ∧
      (f h).base.sentOPKEvents = h.base.sentOPKEvents ∧
      (f h).base.sentNoOPKEvents = h.base.sentNoOPKEvents)
    (tag : AuthM5RecvTag S) {mst : AuthM5State S}
    (hBase : tag.hstDec.base = mst.hyb.base) (hV : ValidAuthM5 S P mst) :
    (tag.mapHst f).hstDec.base.principals.length ≤ S.N_dh ∧
    (tag.mapHst f).hstDec.base.sentOPKEvents.length ≤ S.N_dh ∧
    (tag.mapHst f).hstDec.base.sentNoOPKEvents.length ≤ S.N_dh := by
  have hF : (tag.mapHst f).hstDec = f tag.hstDec := by cases tag <;> rfl
  obtain ⟨h0, h1, h2⟩ := hf tag.hstDec
  rw [hF, h0, h1, h2, hBase]
  exact ⟨hV.principals_le, hV.sentOPKEvents_le, hV.sentNoOPKEvents_le⟩

private theorem evalAuthM5Other_strip {S : Setup} (P : Primitives) (q : AuthQuery S)
    (mst : AuthM5State S)
    (hOther : ¬ isAuthSendQuery (.inr q) ∧ ¬ isAuthRecvQuery (.inr q)) :
    Prod.map id (cacheAuthAdvKeysM5 P) <$> authM5Step .g4_fn false S P q (stripMonAMst P mst) =
      Prod.map id (stripMonAMst P) <$> authM5Step .g4_fn false S P q mst := by
  unfold stripMonAMst
  cases q with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hOther.1 trivial)
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hOther.2 trivial)
  | initPrin u =>
    unfold authM5Step pqxdhAuthImpl1KeyG; dsimp only [cacheAuthAdvKeysM5]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind, map_bind]
    cases mst.hyb.base.principals.any (fun (idx, _) => idx == u.val)
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
      exact bind_congr fun _ => by simp [cacheAuthAdvKeysM5, List.map_map, Function.comp_def]
    · simp [cacheAuthAdvKeysM5, List.map_map, Function.comp_def]
  | corruptIK u =>
    unfold authM5Step pqxdhAuthImpl1KeyG; dsimp only [cacheAuthAdvKeysM5]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind, map_bind]
    cases mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) <;>
      simp [cacheAuthAdvKeysM5, List.map_map, Function.comp_def]
  | genSPK u j =>
    unfold authM5Step pqxdhAuthImpl1KeyG; dsimp only [cacheAuthAdvKeysM5]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind, map_bind]
    cases mst.hyb.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none => simp [cacheAuthAdvKeysM5, List.map_map, Function.comp_def]
      | some up =>
        rcases up with ⟨_, uEntry⟩; dsimp only
        simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
          StateT.run_pure, bind_assoc, pure_bind]
        exact bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => by
          simp [cacheAuthAdvKeysM5, List.map_map, Function.comp_def]
    · simp [cacheAuthAdvKeysM5, List.map_map, Function.comp_def]
  | genOPK k j o =>
    unfold authM5Step pqxdhAuthImpl1KeyG; dsimp only [cacheAuthAdvKeysM5]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind, map_bind]
    cases mst.hyb.base.opkEntries.any (fun (idx, _) => idx == (k.val, j.val, o.val))
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
      exact bind_congr fun _ => by simp [cacheAuthAdvKeysM5, List.map_map, Function.comp_def]
    · simp [cacheAuthAdvKeysM5, List.map_map, Function.comp_def]
  | registerKey sk =>
    unfold authM5Step pqxdhAuthImpl1KeyG registerAdvKey; dsimp only [cacheAuthAdvKeysM5]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind, map_bind]
    cases (sk.length != 32) <;> simp [cacheAuthAdvKeysM5, List.map_map, Function.comp_def]
  | roQuery _ | roRootQuery _ _ =>
    unfold authM5Step pqxdhAuthImpl1KeyG; dsimp only [cacheAuthAdvKeysM5]
    simp only [Bool.false_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
      StateT.run_get, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
      map_bind, bind_assoc, pure_bind]
    exact bind_congr fun _ => by simp [cacheAuthAdvKeysM5, List.map_map, Function.comp_def]
  | revealDhSecrets =>
    unfold authM5Step pqxdhAuthImpl1KeyG; simp [cacheAuthAdvKeysM5, List.map_map, Function.comp_def]

private theorem authM5Step_other_fields {S : Setup} (P : Primitives) (q : AuthQuery S)
    (mst : AuthM5State S)
    (hOther : ¬ isAuthSendQuery (.inr q) ∧ ¬ isAuthRecvQuery (.inr q)) :
    ∀ x ∈ support (authM5Step .g4_fn false S P q mst),
      x.2.hyb.base.usedSendSessions = mst.hyb.base.usedSendSessions ∧
      x.2.hyb.idealSessions = mst.hyb.idealSessions := by
  intro x hx
  unfold authM5Step at hx
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hx
  cases q with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hOther.1 trivial)
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hOther.2 trivial)
  | initPrin u =>
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨⟨resp, st'⟩, hq, rfl⟩
    unfold pqxdhAuthImpl1KeyG at hq; dsimp only at hq
    rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
    cases hA : mst.hyb.base.principals.any (fun (idx, _) => idx == u.val)
    · simp only [hA, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, pure_bind, MonadAttach.mem_support_bind,
        support_pure, Set.mem_singleton_iff] at hq
      rcases hq with ⟨_, ⟨_, _, rfl⟩, hEq⟩; rw [(Prod.mk.inj hEq).2]; exact ⟨rfl, rfl⟩
    · simp only [hA, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq
      rw [(Prod.mk.inj hq).2]; exact ⟨rfl, rfl⟩
  | corruptIK u =>
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨⟨resp, st'⟩, hq, rfl⟩
    unfold pqxdhAuthImpl1KeyG at hq; dsimp only at hq
    rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
    cases hF : mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none =>
      simp only [hF, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq
      rw [(Prod.mk.inj hq).2]; exact ⟨rfl, rfl⟩
    | some _ =>
      simp only [hF, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
        support_pure, Set.mem_singleton_iff] at hq
      rw [(Prod.mk.inj hq).2]; exact ⟨rfl, rfl⟩
  | genSPK u j =>
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨⟨resp, st'⟩, hq, rfl⟩
    unfold pqxdhAuthImpl1KeyG at hq; dsimp only at hq
    rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
    cases hA : mst.hyb.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))
    · simp only [hA, Bool.false_eq_true, ↓reduceIte] at hq
      cases hF : mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none =>
        simp only [hF, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq
        rw [(Prod.mk.inj hq).2]; exact ⟨rfl, rfl⟩
      | some _ =>
        simp only [hF, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
          StateT.run_pure, pure_bind, MonadAttach.mem_support_bind, support_pure,
          Set.mem_singleton_iff] at hq
        rcases hq with ⟨_, ⟨_, _, rfl⟩, _, _, _, _, _, _, hEq⟩
        rw [(Prod.mk.inj hEq).2]; exact ⟨rfl, rfl⟩
    · simp only [hA, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq
      rw [(Prod.mk.inj hq).2]; exact ⟨rfl, rfl⟩
  | genOPK k j o =>
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨⟨resp, st'⟩, hq, rfl⟩
    unfold pqxdhAuthImpl1KeyG at hq; dsimp only at hq
    rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
    cases hA : mst.hyb.base.opkEntries.any (fun (idx, _) => idx == (k.val, j.val, o.val))
    · simp only [hA, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, pure_bind, MonadAttach.mem_support_bind,
        support_pure, Set.mem_singleton_iff] at hq
      rcases hq with ⟨_, ⟨_, _, rfl⟩, hEq⟩; rw [(Prod.mk.inj hEq).2]; exact ⟨rfl, rfl⟩
    · simp only [hA, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq
      rw [(Prod.mk.inj hq).2]; exact ⟨rfl, rfl⟩
  | registerKey pk =>
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨⟨resp, st'⟩, hq, rfl⟩
    unfold pqxdhAuthImpl1KeyG at hq; dsimp only at hq
    rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
    cases hReg : registerAdvKey P mst.hyb.base.advKeys pk with
    | none =>
      simp only [hReg, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq
      rw [(Prod.mk.inj hq).2]; exact ⟨rfl, rfl⟩
    | some _ =>
      simp only [hReg, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
        support_pure, Set.mem_singleton_iff] at hq
      rw [(Prod.mk.inj hq).2]; exact ⟨rfl, rfl⟩
  | roQuery _ =>
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨⟨resp, st'⟩, hq, rfl⟩
    unfold pqxdhAuthImpl1KeyG at hq; dsimp only at hq
    rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
      monadLift_self, StateT.run_set, StateT.run_pure, pure_bind, MonadAttach.mem_support_bind,
      support_pure, Set.mem_singleton_iff] at hq
    rcases hq with ⟨_, _, hEq⟩; rw [(Prod.mk.inj hEq).2]; exact ⟨rfl, rfl⟩
  | roRootQuery _ _ =>
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨⟨resp, st'⟩, hq, rfl⟩
    unfold pqxdhAuthImpl1KeyG at hq; dsimp only at hq
    rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
      monadLift_self, StateT.run_set, StateT.run_pure, pure_bind, MonadAttach.mem_support_bind,
      support_pure, Set.mem_singleton_iff] at hq
    rcases hq with ⟨_, _, hEq⟩; rw [(Prod.mk.inj hEq).2]; exact ⟨rfl, rfl⟩
  | revealDhSecrets =>
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨⟨resp, st'⟩, hq, rfl⟩
    unfold pqxdhAuthImpl1KeyG at hq; dsimp only at hq
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hq
    rw [(Prod.mk.inj hq).2]; exact ⟨rfl, rfl⟩

/-! ## Section 1: Branch-B `PrfHmac` arm (`prfHmacBArm`, `prfHmacBExp`) -/

/-- State for the Branch-B per-MK-birth `PrfHmac` arm. -/
structure AuthM5PrfBState (S : Setup) where
  mst           : AuthM5State S
  nonB2RootKeys : List Bytes := []
  bornMkKeys    : List (MkKey S) := []
  targetMkKey?  : Option (MkKey S) := none
  forgedMk      : Bool := false

@[expose] def AuthM5PrfBState.empty (S : Setup) (secb : Bool) : AuthM5PrfBState S :=
  { mst := AuthM5State.empty S secb }

/-- Tests the truncated 8-byte HMAC tag via `prfHmacEvalQ` when visiting MK birth index `j_mk`. -/
@[expose] def evalMkBirthTagChal {S : Setup} (j_mk : Nat)
    (bornMkKeys : List (MkKey S)) (targetMkKey? : Option (MkKey S))
    (mkKey : MkKey S) (ad aeadCt : Bytes) :
    OracleComp PrfHmacSimSpec (List (MkKey S) × Option (MkKey S) × Bool) :=
  if bornMkKeys.contains mkKey then
    if targetMkKey? == some mkKey then
      if 24 ≤ aeadCt.length then
        prfHmacEvalQ (aeadMacInput ad (etmBody aeadCt)) >>= fun tag =>
        pure (bornMkKeys, targetMkKey?, etmTag aeadCt == tag.take 8)
      else
        pure (bornMkKeys, targetMkKey?, false)
    else
      pure (bornMkKeys, targetMkKey?, false)
  else
    let bornMk' := mkKey :: bornMkKeys
    if bornMkKeys.length == j_mk then
      if 24 ≤ aeadCt.length then
        prfHmacEvalQ (aeadMacInput ad (etmBody aeadCt)) >>= fun tag =>
        pure (bornMk', some mkKey, etmTag aeadCt == tag.take 8)
      else
        pure (bornMk', some mkKey, false)
    else
      pure (bornMk', targetMkKey?, false)

/-- Receive schedule for `prfHmacBArm` (≤ 1 `prfHmacSpec` query, ≤ 5 primitive queries). -/
@[expose] def evalAuthM5PrfBRecvSchedulePrim {S : Setup} (j_mk : Nat)
    (bSt : AuthM5PrfBState S) (p : PreparedAuthM5Recv S) :
    OracleComp PrfHmacSimSpec
      (AuthM5RecvScheduleRes S × List Bytes × List (MkKey S) × Option (MkKey S) × Bool) :=
  let mst := bSt.mst
  let st := p.hstDec.base
  match p.matchedSess? with
  | some s =>
    let drKey := s.drKey
    if p.sameEph then
      prfHmacPrimQ (.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg) >>= fun sp? =>
      match sp? with
      | none =>
        pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
          bSt.nonB2RootKeys, bSt.bornMkKeys, bSt.targetMkKey?, false)
      | some (_, spqrSalt?) =>
        if sameSaltKey spqrSalt? s.spqrSalt? && p.ad == s.ad && p.msg.aeadCt == s.aeadCt then
          pure ((some (drKey, s.rk1, s.ck1_1, s.msgPlain),
            st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            bSt.nonB2RootKeys, bSt.bornMkKeys, bSt.targetMkKey?, false)
        else
          pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            bSt.nonB2RootKeys, bSt.bornMkKeys, bSt.targetMkKey?, false)
    else
      let bk : BKey S := .inl (s.sid, p.dhRatchet)
      prfHmacUnif (evalIdealRootCache mst.idealRootCache s.sid p.dhRatchet) >>= fun (_, irc') =>
      prfHmacPrimQ (.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg) >>= fun sp? =>
      match sp? with
      | none =>
        pure ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
          bSt.nonB2RootKeys, bSt.bornMkKeys, bSt.targetMkKey?, false)
      | some (_, spqrSalt?) =>
        let mkKey : MkKey S := (bk, effectiveHkdfSaltBytes spqrSalt?)
        evalMkBirthTagChal j_mk bSt.bornMkKeys bSt.targetMkKey? mkKey p.ad p.msg.aeadCt >>= fun (bornMk', tk', fMk) =>
        pure ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
          bSt.nonB2RootKeys, bornMk', tk', fMk)
  | none =>
    prfHmacUnif (AuthSubHops1to3.evalHkdfRoPure st.roCache p.secrets) >>= fun (drKey, roCache') =>
    prfHmacUnif (AuthSubHops1to3.evalRootKdfRoPure st.rootRoCache drKey.rootKey p.dhRatchet) >>= fun ((rk1, ck1_0), rootRoCache') =>
    if p.isUncorruptedHonestSender then
      if bSt.nonB2RootKeys.contains drKey.rootKey then
        pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
          bSt.nonB2RootKeys, bSt.bornMkKeys, bSt.targetMkKey?, false)
      else
        let bk : BKey S := .inr (drKey.rootKey, p.dhRatchet)
        prfHmacPrimQ (.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg) >>= fun sp? =>
        match sp? with
        | none =>
          pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            bSt.nonB2RootKeys, bSt.bornMkKeys, bSt.targetMkKey?, false)
        | some (_, spqrSalt?) =>
          let mkKey : MkKey S := (bk, effectiveHkdfSaltBytes spqrSalt?)
          evalMkBirthTagChal j_mk bSt.bornMkKeys bSt.targetMkKey? mkKey p.ad p.msg.aeadCt >>= fun (bornMk', tk', fMk) =>
          pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            bSt.nonB2RootKeys, bornMk', tk', fMk)
    else
      let nonB2' := drKey.rootKey :: bSt.nonB2RootKeys
      embedPrim (evalCorruptedTailMuPrim drKey rk1 ck1_0 p) >>= fun opt =>
      pure ((opt, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
        nonB2', bSt.bornMkKeys, bSt.targetMkKey?, false)

/-- Single-query step of `prfHmacBArm S j_mk`. -/
@[expose] def prfHmacBStep (S : Setup) (j_mk : Nat) (q : AuthQuery S)
    (bSt : AuthM5PrfBState S) :
    OracleComp PrfHmacSimSpec (AuthResponse × AuthM5PrfBState S) :=
  match q with
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then pure (.noneResp, bSt)
    else
      embedPrim (prepareAuthM5SendPrim false false S (.sendOPK u i) u bundle m0 m1 bSt.mst) >>= fun p? =>
      match p? with
      | none => pure (.noneResp, bSt)
      | some p =>
        embedPrim (finishUnifSendPrim p bSt.mst bSt.nonB2RootKeys) >>= fun (resp, mst', nonB2') =>
        pure (resp, { bSt with mst := mst', nonB2RootKeys := nonB2' })
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then pure (.noneResp, bSt)
    else
      embedPrim (prepareAuthM5SendPrim false false S (.sendNoOPK u i) u bundle m0 m1 bSt.mst) >>= fun p? =>
      match p? with
      | none => pure (.noneResp, bSt)
      | some p =>
        embedPrim (finishUnifSendPrim p bSt.mst bSt.nonB2RootKeys) >>= fun (resp, mst', nonB2') =>
        pure (resp, { bSt with mst := mst', nonB2RootKeys := nonB2' })
  | .recvOPK k j o msg =>
    embedPrim (prepareAuthM5RecvOPKPrim false S k j o msg bSt.mst) >>= fun p? =>
    match p? with
    | none => pure (.noneResp, bSt)
    | some p =>
      evalAuthM5PrfBRecvSchedulePrim j_mk bSt p >>= fun (schedRes, nonB2', bornMk', tk', fMk) =>
      embedPrim (p.tag.finishPrim false schedRes) >>= fun (resp, mst') =>
      pure (resp, {
        mst := mst', nonB2RootKeys := nonB2', bornMkKeys := bornMk',
        targetMkKey? := tk', forgedMk := bSt.forgedMk || fMk })
  | .recvNoOPK k j l msg =>
    embedPrim (prepareAuthM5RecvNoOPKPrim false S k j l msg bSt.mst) >>= fun p? =>
    match p? with
    | none => pure (.noneResp, bSt)
    | some p =>
      evalAuthM5PrfBRecvSchedulePrim j_mk bSt p >>= fun (schedRes, nonB2', bornMk', tk', fMk) =>
      embedPrim (p.tag.finishPrim false schedRes) >>= fun (resp, mst') =>
      pure (resp, {
        mst := mst', nonB2RootKeys := nonB2', bornMkKeys := bornMk',
        targetMkKey? := tk', forgedMk := bSt.forgedMk || fMk })
  | .roRootQuery rk dh =>
    embedPrim (stepAuthM5OtherPrim false S (.roRootQuery rk dh) bSt.mst) >>= fun (resp, mst') =>
    pure (resp, { bSt with mst := mst', nonB2RootKeys := rk :: bSt.nonB2RootKeys })
  | q_other =>
    embedPrim (stepAuthM5OtherPrim false S q_other bSt.mst) >>= fun (resp, mst') =>
    pure (resp, { bSt with mst := mst' })

/-- Single-MK-birth Branch-B `PrfHmac` arm (`j_mk < S.N_recv_tot`). -/
@[expose] def prfHmacBArm (S : Setup) (j_mk : Nat) (A : AuthAdversary S) :
    OracleComp PrfHmacSimSpec Bool := do
  let secb ← prfHmacUnif ($ᵗ Bool)
  let (_, finalSt) ← runWithChalStepM5 (prfHmacBStep S j_mk) A.run (AuthM5PrfBState.empty S secb)
  return finalSt.forgedMk

/-- `ProbComp` execution of `prfHmacBArm` against `PrfHmac` oracle bit `bit`. -/
@[expose] def prfHmacBExp (bit : Bool) (S : Setup) (P : Primitives) (j_mk : Nat)
    (A : AuthAdversary S) : ProbComp Bool := do
  let k ← sampleBytes32
  let (z, _) ← (simulateQ (prfFullImpl P bit k) (prfHmacBArm S j_mk A)).run []
  return z

/-! ### Query bounds for `prfHmacBArm` -/

private theorem isQueryBoundP_evalMkBirthTagChal_prim {S : Setup} (j_mk : Nat)
    (born : List (MkKey S)) (tk? : Option (MkKey S)) (mkKey : MkKey S) (ad ct : Bytes) :
    OracleComp.IsQueryBoundP (evalMkBirthTagChal j_mk born tk? mkKey ad ct)
      (fun q => isPrimQuery q = true) 0 := by
  unfold evalMkBirthTagChal; dsimp only
  split_ifs
  all_goals
    first
    | exact isQueryBoundP_pure _ _ 0
    | exact (isQueryBoundP_bind (isQueryBoundP_prfHmacEvalQ_prim' _)
        (fun _ _ => isQueryBoundP_pure _ _ 0)).mono (by omega)

private theorem isQueryBoundP_evalMkBirthTagChal_right {S : Setup} (j_mk : Nat)
    (born : List (MkKey S)) (tk? : Option (MkKey S)) (mkKey : MkKey S) (ad ct : Bytes) :
    OracleComp.IsQueryBoundP (evalMkBirthTagChal j_mk born tk? mkKey ad ct)
      (fun q => q.isRight = true) 1 := by
  unfold evalMkBirthTagChal; dsimp only
  split_ifs
  all_goals
    first
    | exact (isQueryBoundP_pure _ _ 0).mono (by omega)
    | exact (isQueryBoundP_bind (isQueryBoundP_prfHmacEvalQ_right' _)
        (fun _ _ => isQueryBoundP_pure _ _ 0)).mono (by omega)

private theorem isQueryBoundP_evalAuthM5PrfBRecvSchedulePrim_gen {S : Setup} (j_mk : Nat)
    (bSt : AuthM5PrfBState S) (p : PreparedAuthM5Recv S)
    (pred : PrfHmacSimSpec.Domain → Prop) [DecidablePred pred]
    (kPrim kTag kCorr kTot : Nat)
    (hUnif : ∀ {α : Type} (u : ProbComp α), OracleComp.IsQueryBoundP (prfHmacUnif u) pred 0)
    (hPrim : ∀ (q : PrimQuery), OracleComp.IsQueryBoundP (prfHmacPrimQ q) pred kPrim)
    (hTag : ∀ (mkKey : MkKey S), OracleComp.IsQueryBoundP
        (evalMkBirthTagChal j_mk bSt.bornMkKeys bSt.targetMkKey? mkKey p.ad p.msg.aeadCt) pred kTag)
    (hCorr : ∀ drKey rk1 ck1_0, OracleComp.IsQueryBoundP (embedPrim (spec := prfHmacSpec)
        (evalCorruptedTailMuPrim drKey rk1 ck1_0 p)) pred kCorr)
    (hk1 : kPrim + kTag ≤ kTot) (hk2 : kCorr ≤ kTot) :
    OracleComp.IsQueryBoundP (evalAuthM5PrfBRecvSchedulePrim j_mk bSt p) pred kTot := by
  have hPure : ∀ {α : Type} (a : α) (n : Nat), OracleComp.IsQueryBoundP (pure a : OracleComp PrfHmacSimSpec α) pred n :=
    fun _ _ => (isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)
  unfold evalAuthM5PrfBRecvSchedulePrim; dsimp only
  cases p.matchedSess? with
  | some s =>
    dsimp only; cases p.sameEph
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine isQueryBoundP_bind_le kTot (hUnif _) (fun _ =>
        isQueryBoundP_bind_le kTag (hPrim _) (fun sp? => ?_) (by omega)) (by omega)
      cases sp? with
      | none => exact hPure _ _
      | some _ => exact (isQueryBoundP_bind (hTag _) (fun _ _ => hPure _ 0)).mono (by omega)
    · simp only [↓reduceIte]
      refine isQueryBoundP_bind_le 0 (hPrim _) (fun sp? => ?_) (by omega)
      cases sp? with
      | none => exact hPure _ 0
      | some _ => dsimp only; split_ifs <;> exact hPure _ 0
  | none =>
    dsimp only
    refine isQueryBoundP_bind_le kTot (hUnif _) (fun _ => isQueryBoundP_bind_le kTot (hUnif _) (fun _ => ?_) (by omega)) (by omega)
    cases p.isUncorruptedHonestSender
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (isQueryBoundP_bind (hCorr ..) (fun _ _ => hPure _ 0)).mono (by omega)
    · simp only [↓reduceIte]; split_ifs
      · exact hPure _ _
      · refine isQueryBoundP_bind_le kTag (hPrim _) (fun sp? => ?_) (by omega)
        cases sp? with
        | none => exact hPure _ _
        | some _ => exact (isQueryBoundP_bind (hTag _) (fun _ _ => hPure _ 0)).mono (by omega)

private theorem isQueryBoundP_evalAuthM5PrfBRecvSchedulePrim_prim {S : Setup} (j_mk : Nat)
    (bSt : AuthM5PrfBState S) (p : PreparedAuthM5Recv S) :
    OracleComp.IsQueryBoundP (evalAuthM5PrfBRecvSchedulePrim j_mk bSt p)
      (fun q => isPrimQuery q = true) 5 :=
  isQueryBoundP_evalAuthM5PrfBRecvSchedulePrim_gen j_mk bSt p _ 1 0 5 5
    (fun _ => isQueryBoundP_prfHmacUnif_prim' _) (fun _ => isQueryBoundP_prfHmacPrimQ_prim' _)
    (fun _ => isQueryBoundP_evalMkBirthTagChal_prim ..)
    (fun _ _ _ => isQueryBoundP_embedPrim_prim (primBounded_evalCorruptedTailMuPrim ..))
    (by omega) (by omega)

private theorem isQueryBoundP_evalAuthM5PrfBRecvSchedulePrim_right {S : Setup} (j_mk : Nat)
    (bSt : AuthM5PrfBState S) (p : PreparedAuthM5Recv S) :
    OracleComp.IsQueryBoundP (evalAuthM5PrfBRecvSchedulePrim j_mk bSt p)
      (fun q => q.isRight = true) 1 :=
  isQueryBoundP_evalAuthM5PrfBRecvSchedulePrim_gen j_mk bSt p _ 0 1 0 1
    (fun _ => isQueryBoundP_embedPrim_right _) (fun _ => isQueryBoundP_embedPrim_right _)
    (fun _ => isQueryBoundP_evalMkBirthTagChal_right ..) (fun _ _ _ => isQueryBoundP_embedPrim_right _)
    (by omega) (by omega)

theorem isQueryBoundP_prfHmacBArm_right (S : Setup) (b : QueryBudget) (j_mk : Nat)
    (A : BoundedAdv (AuthAdversary S) b) :
    OracleComp.IsQueryBoundP (prfHmacBArm S j_mk A.1)
      (fun q => q.isRight = true) S.N_recv_tot := by
  unfold prfHmacBArm
  refine isQueryBoundP_bind_le S.N_recv_tot (isQueryBoundP_embedPrim_right _) (fun secb => ?_) (by omega)
  have hRun := isQueryBoundP_runWithChalStepM5_right_pred
    (prfHmacBStep S j_mk) isAuthRecvQuery
    (fun q bSt hRecv => by
      unfold prfHmacBStep
      cases q with
      | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
        dsimp only
        refine isQueryBoundP_bind_le 1 (isQueryBoundP_embedPrim_right _) (fun p? => ?_) (by omega)
        cases p? with
        | none => exact (isQueryBoundP_pure _ _ 0).mono (by omega)
        | some p =>
          exact (isQueryBoundP_bind (isQueryBoundP_evalAuthM5PrfBRecvSchedulePrim_right j_mk bSt p)
            (fun r _ => isQueryBoundP_bind (isQueryBoundP_embedPrim_right _)
              (fun _ _ => isQueryBoundP_pure _ _ 0))).mono (by omega)
      | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | initPrin _ | corruptIK _ | genSPK _ _
      | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
        exact False.elim hRecv)
    (fun q bSt hNotRecv => by
      unfold prfHmacBStep
      cases q with
      | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hNotRecv trivial)
      | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
        dsimp only; split_ifs
        · exact isQueryBoundP_pure _ _ 0
        · refine isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_right _) (fun p? => ?_) (by omega)
          cases p? with
          | none => exact isQueryBoundP_pure _ _ 0
          | some _ =>
            exact (isQueryBoundP_bind (isQueryBoundP_embedPrim_right _)
              (fun _ _ => isQueryBoundP_pure _ _ 0)).mono (by omega)
      | roRootQuery _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
      | roQuery _ | revealDhSecrets =>
        exact (isQueryBoundP_bind (isQueryBoundP_embedPrim_right _)
          (fun _ _ => isQueryBoundP_pure _ _ 0)).mono (by omega))
    A.1.run S.N_recv_tot A.2.2.2.1 (AuthM5PrfBState.empty S secb)
  exact (isQueryBoundP_bind hRun (fun _ _ => isQueryBoundP_pure _ _ 0)).mono (by omega)

theorem isQueryBoundP_prfHmacBArm_prim (S : Setup) (b : QueryBudget) (j_mk : Nat)
    (A : BoundedAdv (AuthAdversary S) b) :
    OracleComp.IsQueryBoundP (prfHmacBArm S j_mk A.1)
      (fun q => isPrimQuery q = true) (primQueryBudget S b) := by
  unfold prfHmacBArm
  refine isQueryBoundP_bind_le (primQueryBudget S b) (isQueryBoundP_prfHmacUnif_prim' _) (fun secb => ?_) (by omega)
  have hStep : ∀ (q : AuthQuery S) (bSt : AuthM5PrfBState S),
      OracleComp.IsQueryBoundP (prfHmacBStep S j_mk q bSt)
        (fun q => isPrimQuery q = true) (S.N_dh * 26 + 18) := by
    intro q bSt
    have hRecvTail : ∀ (p : PreparedAuthM5Recv S), OracleComp.IsQueryBoundP
        (evalAuthM5PrfBRecvSchedulePrim j_mk bSt p >>= fun x =>
          embedPrim (p.tag.finishPrim false x.1) >>= fun x_1 =>
          pure (x_1.1, ({
            mst := x_1.2, nonB2RootKeys := x.2.1, bornMkKeys := x.2.2.1,
            targetMkKey? := x.2.2.2.1, forgedMk := bSt.forgedMk || x.2.2.2.2 } : AuthM5PrfBState S)))
        (fun q => isPrimQuery q = true) (5 + S.N_dh * 12) := fun p =>
      (isQueryBoundP_bind (isQueryBoundP_evalAuthM5PrfBRecvSchedulePrim_prim j_mk bSt p)
        (fun x _ => isQueryBoundP_bind
          (isQueryBoundP_embedPrim_prim (primBounded_authM5RecvTag_finishPrim false p.tag x.1))
          (fun _ _ => isQueryBoundP_pure _ _ 0))).mono (by omega)
    unfold prfHmacBStep
    cases q with
    | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
      dsimp only; split_ifs
      · exact (isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)
      · refine isQueryBoundP_bind_le 5
          (isQueryBoundP_embedPrim_prim (primBounded_prepareAuthM5SendPrim false false S _ u bundle m0 m1 bSt.mst))
          (fun p? => ?_) (by omega)
        cases p? with
        | none => exact (isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)
        | some p =>
          exact (isQueryBoundP_bind (isQueryBoundP_embedPrim_prim (primBounded_finishUnifSendPrim p bSt.mst bSt.nonB2RootKeys))
            (fun _ _ => isQueryBoundP_pure _ _ 0)).mono (by omega)
    | recvOPK k j o msg =>
      dsimp only
      refine isQueryBoundP_bind_le (5 + S.N_dh * 12)
        (isQueryBoundP_embedPrim_prim (primBounded_prepareAuthM5RecvOPKPrim false S k j o msg bSt.mst))
        (fun p? => by cases p? with | none => exact (isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _) | some p => exact hRecvTail p)
        (by omega)
    | recvNoOPK k j l msg =>
      dsimp only
      refine isQueryBoundP_bind_le (5 + S.N_dh * 12)
        (isQueryBoundP_embedPrim_prim (primBounded_prepareAuthM5RecvNoOPKPrim false S k j l msg bSt.mst))
        (fun p? => by cases p? with | none => exact (isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _) | some p => exact hRecvTail p)
        (by omega)
    | roRootQuery _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
    | roQuery _ | revealDhSecrets =>
      exact (isQueryBoundP_bind
        (isQueryBoundP_embedPrim_prim (primBounded_stepAuthM5OtherPrim false S _ bSt.mst))
        (fun _ _ => isQueryBoundP_pure _ _ 0)).mono (by omega)
  have hRun := isQueryBoundP_runWithChalStepM5_prim (prfHmacBStep S j_mk) (S.N_dh * 26 + 18) hStep
    A.1.run b.q_total A.2.2.2.2.2.1 (AuthM5PrfBState.empty S secb)
  have hBudget := primQueryBudget_ge_m5 S b
  exact (isQueryBoundP_bind hRun (fun _ _ => isQueryBoundP_pure _ _ 0)).mono (by omega)

/-! ### Real-branch domination `prob_mkBirth_le_prfHmacBExp_real` -/

/-- Eager version of `evalAuthM5MkBirthRecvSchedule` using a pre-sampled `mk0 : MessageKeys`. -/
private def evalAuthM5MkBirthEagerRecvSchedule {S : Setup} (P : Primitives) (j_mk : Nat)
    (mk0 : MessageKeys) (mSt : AuthM5MkBirthState S) (p : PreparedAuthM5Recv S) :
    ProbComp (AuthM5RecvScheduleRes S × List Bytes × List (MkKey S) ×
      Option (MkKey S) × Option MessageKeys × Bool) :=
  let mst := mSt.mst
  let st := p.hstDec.base
  match p.matchedSess? with
  | some s =>
    let drKey := s.drKey
    if p.sameEph then
      match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
      | none =>
        pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
          mSt.nonB2RootKeys, mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, false)
      | some (_, spqrSalt?) =>
        if sameSaltKey spqrSalt? s.spqrSalt? && p.ad == s.ad && p.msg.aeadCt == s.aeadCt then
          pure ((some (drKey, s.rk1, s.ck1_1, s.msgPlain),
            st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            mSt.nonB2RootKeys, mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, false)
        else
          pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            mSt.nonB2RootKeys, mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, false)
    else
      let bk : BKey S := .inl (s.sid, p.dhRatchet)
      evalIdealRootCache mst.idealRootCache s.sid p.dhRatchet >>= fun (_, irc') =>
      match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
      | none =>
        pure ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
          mSt.nonB2RootKeys, mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, false)
      | some (_, spqrSalt?) =>
        let mkKey : MkKey S := (bk, effectiveHkdfSaltBytes spqrSalt?)
        if mSt.bornMkKeys.contains mkKey then
          if mSt.targetMkKey? == some mkKey then
            let fMk := match mSt.targetMk? with
              | some mk => (P.aeadDec mk p.ad p.msg.aeadCt).isSome
              | none => false
            pure ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
              mSt.nonB2RootKeys, mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, fMk)
          else
            pure ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
              mSt.nonB2RootKeys, mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, false)
        else
          let bornMk' := mkKey :: mSt.bornMkKeys
          if mSt.bornMkKeys.length == j_mk then
            let fMk := (P.aeadDec mk0 p.ad p.msg.aeadCt).isSome
            pure ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
              mSt.nonB2RootKeys, bornMk', some mkKey, some mk0, fMk)
          else
            pure ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
              mSt.nonB2RootKeys, bornMk', mSt.targetMkKey?, mSt.targetMk?, false)
  | none =>
    evalHkdfOrRo true P st.roCache p.secrets >>= fun (drKey, roCache') =>
    evalRootKdfOrRo true P st.rootRoCache drKey.rootKey p.dhRatchet >>= fun ((rk1, ck1_0), rootRoCache') =>
    if p.isUncorruptedHonestSender then
      if mSt.nonB2RootKeys.contains drKey.rootKey then
        pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
          mSt.nonB2RootKeys, mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, false)
      else
        let bk : BKey S := .inr (drKey.rootKey, p.dhRatchet)
        match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
        | none =>
          pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            mSt.nonB2RootKeys, mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, false)
        | some (_, spqrSalt?) =>
          let mkKey : MkKey S := (bk, effectiveHkdfSaltBytes spqrSalt?)
          if mSt.bornMkKeys.contains mkKey then
            if mSt.targetMkKey? == some mkKey then
              let fMk := match mSt.targetMk? with
                | some mk => (P.aeadDec mk p.ad p.msg.aeadCt).isSome
                | none => false
              pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
                mSt.nonB2RootKeys, mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, fMk)
            else
              pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
                mSt.nonB2RootKeys, mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, false)
          else
            let bornMk' := mkKey :: mSt.bornMkKeys
            if mSt.bornMkKeys.length == j_mk then
              let fMk := (P.aeadDec mk0 p.ad p.msg.aeadCt).isSome
              pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
                mSt.nonB2RootKeys, bornMk', some mkKey, some mk0, fMk)
            else
              pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
                mSt.nonB2RootKeys, bornMk', mSt.targetMkKey?, mSt.targetMk?, false)
    else
      let nonB2' := drKey.rootKey :: mSt.nonB2RootKeys
      let mkSeed := P.chainKdfSeed ck1_0
      let ck1_1 := P.chainKdfNext ck1_0
      match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
      | none =>
        pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
          nonB2', mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, false)
      | some (_, spqrSalt?) =>
        match P.aeadDec (P.deriveMsgKeys mkSeed spqrSalt?) p.ad p.msg.aeadCt with
        | none =>
          pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            nonB2', mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, false)
        | some pt =>
          pure ((some (drKey, rk1, ck1_1, pt),
            roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            nonB2', mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, false)

private def authM5MkBirthEagerStep (S : Setup) (P : Primitives) (j_mk : Nat) (mk0 : MessageKeys)
    (q : AuthQuery S) (mSt : AuthM5MkBirthState S) : ProbComp (AuthResponse × AuthM5MkBirthState S) :=
  match q with
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then pure (.noneResp, mSt)
    else
      prepareAuthM5SendPure false false P (.sendOPK u i) u bundle m0 m1 mSt.mst >>= fun p? =>
      match p? with
      | none => pure (.noneResp, mSt)
      | some p =>
        finishUnifSendPure P p mSt.mst mSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
        pure (resp, { mSt with mst := mst', nonB2RootKeys := nonB2' })
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then pure (.noneResp, mSt)
    else
      prepareAuthM5SendPure false false P (.sendNoOPK u i) u bundle m0 m1 mSt.mst >>= fun p? =>
      match p? with
      | none => pure (.noneResp, mSt)
      | some p =>
        finishUnifSendPure P p mSt.mst mSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
        pure (resp, { mSt with mst := mst', nonB2RootKeys := nonB2' })
  | .recvOPK k j o msg =>
    match prepareAuthM5RecvOPKPure false P k j o msg mSt.mst with
    | none => pure (.noneResp, mSt)
    | some p =>
      evalAuthM5MkBirthEagerRecvSchedule P j_mk mk0 mSt p >>= fun (schedRes, nonB2', bornMk', tk', mk', fMk) =>
      let (resp, mst') := p.tag.finishPure false P schedRes
      pure (resp, {
        mst := mst', nonB2RootKeys := nonB2', bornMkKeys := bornMk',
        targetMkKey? := tk', targetMk? := mk', forgedMk := mSt.forgedMk || fMk })
  | .recvNoOPK k j l msg =>
    match prepareAuthM5RecvNoOPKPure false P k j l msg mSt.mst with
    | none => pure (.noneResp, mSt)
    | some p =>
      evalAuthM5MkBirthEagerRecvSchedule P j_mk mk0 mSt p >>= fun (schedRes, nonB2', bornMk', tk', mk', fMk) =>
      let (resp, mst') := p.tag.finishPure false P schedRes
      pure (resp, {
        mst := mst', nonB2RootKeys := nonB2', bornMkKeys := bornMk',
        targetMkKey? := tk', targetMk? := mk', forgedMk := mSt.forgedMk || fMk })
  | .roRootQuery rk dh =>
    authM5Step .g4_fn false S P (.roRootQuery rk dh) mSt.mst >>= fun (resp, mst') =>
    pure (resp, { mSt with mst := mst', nonB2RootKeys := rk :: mSt.nonB2RootKeys })
  | q_other =>
    authM5Step .g4_fn false S P q_other mSt.mst >>= fun (resp, mst') =>
    pure (resp, { mSt with mst := mst' })

private def runAuthM5MkBirthEager (S : Setup) (P : Primitives) (A : AuthAdversary S)
    (j_mk : Nat) (mk0 : MessageKeys) : ProbComp Bool := do
  let secb ← $ᵗ Bool
  let impl :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MkBirthState S) ProbComp) +
    (fun q => StateT.mk (authM5MkBirthEagerStep S P j_mk mk0 q))
  let (_, finalSt) ← (simulateQ impl A.run).run (AuthM5MkBirthState.empty S secb)
  return finalSt.forgedMk

private theorem evalAuthM5MkBirthEager_eq_of_gt {S : Setup} (P : Primitives) (j_mk : Nat)
    (mk0 : MessageKeys) (mSt : AuthM5MkBirthState S) (hGt : j_mk < mSt.bornMkKeys.length)
    (p : PreparedAuthM5Recv S) :
    evalAuthM5MkBirthEagerRecvSchedule P j_mk mk0 mSt p =
      evalAuthM5MkBirthRecvSchedule P j_mk mSt p := by
  have hNe : (mSt.bornMkKeys.length == j_mk) = false := beq_false_of_ne (by omega)
  unfold evalAuthM5MkBirthEagerRecvSchedule evalAuthM5MkBirthRecvSchedule; dsimp only
  cases p.matchedSess? with
  | some s =>
    dsimp only; cases p.sameEph
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine bind_congr fun _ => ?_
      cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
      | none => rfl
      | some sp =>
        rcases sp with ⟨_, _⟩; dsimp only
        simp only [hNe, Bool.false_eq_true, ↓reduceIte]; rfl
    · rfl
  | none =>
    refine bind_congr fun ⟨drKey, _⟩ => bind_congr fun _ => ?_
    cases p.isUncorruptedHonestSender
    · rfl
    · simp only [↓reduceIte]
      cases mSt.nonB2RootKeys.contains drKey.rootKey
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
        | none => rfl
        | some sp =>
          rcases sp with ⟨_, _⟩; dsimp only
          simp only [hNe, Bool.false_eq_true, ↓reduceIte]; rfl
      · rfl

private theorem evalAuthM5MkBirthRecvSchedule_len_le {S : Setup} (P : Primitives) (j_mk : Nat)
    (mSt : AuthM5MkBirthState S) (p : PreparedAuthM5Recv S) :
    ∀ x ∈ support (evalAuthM5MkBirthRecvSchedule P j_mk mSt p),
      mSt.bornMkKeys.length ≤ x.2.2.1.length := by
  intro x hx
  unfold evalAuthM5MkBirthRecvSchedule at hx; dsimp only at hx
  cases hM : p.matchedSess? with
  | some s =>
    rw [hM] at hx; dsimp only at hx
    cases hSE : p.sameEph
    · rw [hSE] at hx; simp only [Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind] at hx
      rcases hx with ⟨_, _, hx⟩
      cases hSp : P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
      | none => rw [hSp] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact le_rfl
      | some sp =>
        rcases sp with ⟨_, spqrSalt?⟩; rw [hSp] at hx; dsimp only at hx
        split_ifs at hx
        all_goals
          first
          | (simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; simp)
          | (simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx;
             rcases hx with ⟨_, _, rfl⟩; simp)
    · rw [hSE] at hx; simp only [↓reduceIte] at hx
      cases hSp : P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
      | none => rw [hSp] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact le_rfl
      | some sp =>
        rcases sp with ⟨_, _⟩; rw [hSp] at hx; dsimp only at hx
        split_ifs at hx <;> (simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact le_rfl)
  | none =>
    rw [hM] at hx; dsimp only at hx
    rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨⟨drKey, _⟩, _, hx⟩
    rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
    cases hU : p.isUncorruptedHonestSender
    · rw [hU] at hx; simp only [Bool.false_eq_true, ↓reduceIte] at hx
      cases hSp : P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
      | none => rw [hSp] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact le_rfl
      | some sp =>
        rcases sp with ⟨_, _⟩; rw [hSp] at hx; dsimp only at hx
        cases hD : P.aeadDec _ _ _ <;>
          (rw [hD] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact le_rfl)
    · rw [hU] at hx; simp only [↓reduceIte] at hx
      cases hC : mSt.nonB2RootKeys.contains drKey.rootKey
      · rw [hC] at hx; simp only [Bool.false_eq_true, ↓reduceIte] at hx
        cases hSp : P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
        | none => rw [hSp] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact le_rfl
        | some sp =>
          rcases sp with ⟨_, spqrSalt?⟩; rw [hSp] at hx; dsimp only at hx
          split_ifs at hx
          all_goals
            first
            | (simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; simp)
            | (simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx;
               rcases hx with ⟨_, _, rfl⟩; simp)
      · rw [hC] at hx; simp only [↓reduceIte, support_pure, Set.mem_singleton_iff] at hx; subst hx; exact le_rfl

private theorem evalDist_mkBirth_eq_eager (S : Setup) (P : Primitives) (A : AuthAdversary S)
    (j_mk : Nat) :
    𝒟[runAuthM5MkBirth S P A j_mk] =
      𝒟[sampleMessageKeys80 >>= fun mk0 => runAuthM5MkBirthEager S P A j_mk mk0] := by
  unfold runAuthM5MkBirth runAuthM5MkBirthEager
  rw [OracleComp.evalDist_bind_bind_swap sampleMessageKeys80 ($ᵗ Bool)]
  refine OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool) _ _ fun secb _ => ?_
  let fullE : MessageKeys → QueryImpl (unifSpec + authSpec S) (StateT (AuthM5MkBirthState S) ProbComp) := fun mk0 =>
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MkBirthState S) ProbComp) +
    (fun q => StateT.mk (authM5MkBirthEagerStep S P j_mk mk0 q))
  let fullL : QueryImpl (unifSpec + authSpec S) (StateT (AuthM5MkBirthState S) ProbComp) :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MkBirthState S) ProbComp) +
    (fun q => StateT.mk (authM5MkBirthStep S P j_mk q))
  have hAfter : ∀ {α : Type} (oa : OracleComp (unifSpec + authSpec S) α)
      (mSt : AuthM5MkBirthState S), j_mk < mSt.bornMkKeys.length → ∀ mk0,
      (simulateQ (fullE mk0) oa).run mSt = (simulateQ fullL oa).run mSt := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure a => intro _ _ _; rfl
    | query_bind t mx ih =>
      intro mSt hGt mk0
      rcases t with uq | gq
      · dsimp only [fullE, fullL]
        rw [simQ_auth_inl, simQ_auth_inl]
        exact bind_congr fun u => ih u mSt hGt mk0
      · dsimp only [fullE, fullL]
        rw [simQ_auth_inr, simQ_auth_inr]
        have hStepEq : authM5MkBirthEagerStep S P j_mk mk0 gq mSt = authM5MkBirthStep S P j_mk gq mSt := by
          unfold authM5MkBirthEagerStep authM5MkBirthStep
          cases gq with
          | recvOPK k j o msg =>
            dsimp only
            cases prepareAuthM5RecvOPKPure false P k j o msg mSt.mst with
            | none => rfl
            | some p => dsimp only; rw [evalAuthM5MkBirthEager_eq_of_gt P j_mk mk0 mSt hGt p]
          | recvNoOPK k j l msg =>
            dsimp only
            cases prepareAuthM5RecvNoOPKPure false P k j l msg mSt.mst with
            | none => rfl
            | some p => dsimp only; rw [evalAuthM5MkBirthEager_eq_of_gt P j_mk mk0 mSt hGt p]
          | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | initPrin _ | corruptIK _ | genSPK _ _
          | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets => rfl
        rw [hStepEq]
        refine bind_congr_of_support _ _ _ fun x hx => ih x.1 x.2 ?_ mk0
        cases gq with
        | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
          unfold authM5MkBirthStep at hx; dsimp only at hx
          split at hx
          · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hGt
          · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
            rcases hx with ⟨r, hr, rfl⟩
            exact lt_of_lt_of_le hGt (evalAuthM5MkBirthRecvSchedule_len_le P j_mk mSt _ r hr)
        | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
          unfold authM5MkBirthStep at hx; dsimp only at hx
          split_ifs at hx
          · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hGt
          · rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨p?, _, hx⟩
            cases p? with
            | none => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hGt
            | some _ =>
              simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
              rcases hx with ⟨_, _, rfl⟩; exact hGt
        | roRootQuery _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
        | roQuery _ | revealDhSecrets =>
          unfold authM5MkBirthStep at hx; dsimp only at hx
          simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
          rcases hx with ⟨_, _, rfl⟩; exact hGt
  have hMain : ∀ {α : Type} (oa : OracleComp (unifSpec + authSpec S) α)
      (mSt : AuthM5MkBirthState S),
      𝒟[(simulateQ fullL oa).run mSt >>= fun x => pure x.2.forgedMk] =
        𝒟[sampleMessageKeys80 >>= fun mk0 => (simulateQ (fullE mk0) oa).run mSt >>= fun x => pure x.2.forgedMk] := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure a =>
      intro mSt
      simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      exact (OracleComp.evalDist_bind_const sampleMessageKeys80 _).symm
    | query_bind t mx ih =>
      intro mSt
      rcases t with uq | gq
      · dsimp only [fullE, fullL]
        simp only [simQ_auth_inl, bind_assoc]
        rw [OracleComp.evalDist_bind_bind_swap sampleMessageKeys80]
        exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun u _ => ih u mSt
      · have hSameStep : (∀ mk0, authM5MkBirthEagerStep S P j_mk mk0 gq mSt = authM5MkBirthStep S P j_mk gq mSt) →
            𝒟[(simulateQ fullL (liftM (OracleSpec.query (Sum.inr gq)) >>= mx)).run mSt >>= fun x => pure x.2.forgedMk] =
            𝒟[sampleMessageKeys80 >>= fun mk0 =>
              (simulateQ (fullE mk0) (liftM (OracleSpec.query (Sum.inr gq)) >>= mx)).run mSt >>= fun x => pure x.2.forgedMk] := by
          intro hEq
          dsimp only [fullE, fullL]
          rw [simQ_auth_inr]
          simp only [simQ_auth_inr, bind_assoc, hEq]
          rw [OracleComp.evalDist_bind_bind_swap sampleMessageKeys80]
          exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun x _ => ih x.1 x.2
        have hRecv : ∀ (p : PreparedAuthM5Recv S),
            𝒟[(evalAuthM5MkBirthRecvSchedule P j_mk mSt p >>= fun r =>
                let (resp, mst') := p.tag.finishPure false P r.1
                (simulateQ fullL (mx resp)).run
                  { mst := mst', nonB2RootKeys := r.2.1, bornMkKeys := r.2.2.1,
                    targetMkKey? := r.2.2.2.1, targetMk? := r.2.2.2.2.1,
                    forgedMk := mSt.forgedMk || r.2.2.2.2.2 } >>= fun x => pure x.2.forgedMk)] =
            𝒟[sampleMessageKeys80 >>= fun mk0 =>
              (evalAuthM5MkBirthEagerRecvSchedule P j_mk mk0 mSt p >>= fun r =>
                let (resp, mst') := p.tag.finishPure false P r.1
                (simulateQ (fullE mk0) (mx resp)).run
                  { mst := mst', nonB2RootKeys := r.2.1, bornMkKeys := r.2.2.1,
                    targetMkKey? := r.2.2.2.1, targetMk? := r.2.2.2.2.1,
                    forgedMk := mSt.forgedMk || r.2.2.2.2.2 } >>= fun x => pure x.2.forgedMk)] := by
          intro p
          have hStepBirth : ∀ (res : AuthM5RecvScheduleRes S) (mkKey : MkKey S),
              𝒟[((if mSt.bornMkKeys.contains mkKey then
                    if mSt.targetMkKey? == some mkKey then
                      let fMk := match mSt.targetMk? with | some mk => (P.aeadDec mk p.ad p.msg.aeadCt).isSome | none => false
                      pure (res, mSt.nonB2RootKeys, mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, fMk)
                    else pure (res, mSt.nonB2RootKeys, mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, false)
                  else
                    let bornMk' := mkKey :: mSt.bornMkKeys
                    if mSt.bornMkKeys.length == j_mk then
                      sampleMessageKeys80 >>= fun mk0 =>
                        pure (res, mSt.nonB2RootKeys, bornMk', some mkKey, some mk0,
                            (P.aeadDec mk0 p.ad p.msg.aeadCt).isSome)
                    else pure (res, mSt.nonB2RootKeys, bornMk', mSt.targetMkKey?, mSt.targetMk?, false)) >>= fun r =>
                  let (resp, mst') := p.tag.finishPure false P r.1
                  (simulateQ fullL (mx resp)).run
                    { mst := mst', nonB2RootKeys := r.2.1, bornMkKeys := r.2.2.1,
                      targetMkKey? := r.2.2.2.1, targetMk? := r.2.2.2.2.1,
                      forgedMk := mSt.forgedMk || r.2.2.2.2.2 } >>= fun x => pure x.2.forgedMk)] =
              𝒟[sampleMessageKeys80 >>= fun mk0 =>
                ((if mSt.bornMkKeys.contains mkKey then
                    if mSt.targetMkKey? == some mkKey then
                      let fMk := match mSt.targetMk? with | some mk => (P.aeadDec mk p.ad p.msg.aeadCt).isSome | none => false
                      pure (res, mSt.nonB2RootKeys, mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, fMk)
                    else pure (res, mSt.nonB2RootKeys, mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, false)
                  else
                    let bornMk' := mkKey :: mSt.bornMkKeys
                    if mSt.bornMkKeys.length == j_mk then
                      pure (res, mSt.nonB2RootKeys, bornMk', some mkKey, some mk0,
                          (P.aeadDec mk0 p.ad p.msg.aeadCt).isSome)
                    else pure (res, mSt.nonB2RootKeys, bornMk', mSt.targetMkKey?, mSt.targetMk?, false)) >>= fun r =>
                  let (resp, mst') := p.tag.finishPure false P r.1
                  (simulateQ (fullE mk0) (mx resp)).run
                    { mst := mst', nonB2RootKeys := r.2.1, bornMkKeys := r.2.2.1,
                      targetMkKey? := r.2.2.2.1, targetMk? := r.2.2.2.2.1,
                      forgedMk := mSt.forgedMk || r.2.2.2.2.2 } >>= fun x => pure x.2.forgedMk)] := by
            intro res mkKey
            cases mSt.bornMkKeys.contains mkKey
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases hLen : (mSt.bornMkKeys.length == j_mk)
              · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]; exact ih _ _
              · simp only [↓reduceIte, bind_assoc, pure_bind]
                refine OracleComp.evalDist_bind_congr_of_support sampleMessageKeys80 _ _ fun mk0 _ => ?_
                have hGt' : j_mk < (mkKey :: mSt.bornMkKeys).length := by have := beq_iff_eq.mp hLen; simp; omega
                rw [hAfter (mx _) _ hGt' mk0]
            · simp only [↓reduceIte]
              cases (mSt.targetMkKey? == some mkKey) <;> (simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]; exact ih _ _)
          unfold evalAuthM5MkBirthRecvSchedule evalAuthM5MkBirthEagerRecvSchedule; dsimp only
          cases p.matchedSess? with
          | some s =>
            dsimp only
            cases p.sameEph
            · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc]
              rw [OracleComp.evalDist_bind_bind_swap sampleMessageKeys80]
              refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨_, irc'⟩ _ => ?_
              cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
              | none => simp only [pure_bind]; exact ih _ _
              | some sp => rcases sp with ⟨_, spqrSalt?⟩; exact hStepBirth _ _
            · simp only [↓reduceIte]
              cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
              | none => simp only [pure_bind]; exact ih _ _
              | some sp =>
                rcases sp with ⟨_, spqrSalt?⟩; dsimp only
                split_ifs <;> (simp only [pure_bind]; exact ih _ _)
          | none =>
            simp only [bind_assoc]
            rw [OracleComp.evalDist_bind_bind_swap sampleMessageKeys80]
            refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨drKey, roCache'⟩ _ => ?_
            rw [OracleComp.evalDist_bind_bind_swap sampleMessageKeys80]
            refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩ _ => ?_
            cases p.isUncorruptedHonestSender
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
              | none => simp only [pure_bind]; exact ih _ _
              | some sp =>
                rcases sp with ⟨_, spqrSalt?⟩; dsimp only
                cases P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) p.ad p.msg.aeadCt <;>
                  (simp only [pure_bind]; exact ih _ _)
            · simp only [↓reduceIte]
              cases mSt.nonB2RootKeys.contains drKey.rootKey
              · simp only [Bool.false_eq_true, ↓reduceIte]
                cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
                | none => simp only [pure_bind]; exact ih _ _
                | some sp => rcases sp with ⟨_, spqrSalt?⟩; exact hStepBirth _ _
              · simp only [↓reduceIte, pure_bind]; exact ih _ _
        cases gq with
        | recvOPK k j o msg =>
          dsimp only [fullE, fullL]
          rw [simQ_auth_inr]; simp only [simQ_auth_inr, bind_assoc]
          unfold authM5MkBirthStep authM5MkBirthEagerStep; dsimp only
          cases prepareAuthM5RecvOPKPure false P k j o msg mSt.mst with
          | none => simp only [pure_bind]; exact ih _ _
          | some p => simp only [bind_assoc, pure_bind]; exact hRecv p
        | recvNoOPK k j l msg =>
          dsimp only [fullE, fullL]
          rw [simQ_auth_inr]; simp only [simQ_auth_inr, bind_assoc]
          unfold authM5MkBirthStep authM5MkBirthEagerStep; dsimp only
          cases prepareAuthM5RecvNoOPKPure false P k j l msg mSt.mst with
          | none => simp only [pure_bind]; exact ih _ _
          | some p => simp only [bind_assoc, pure_bind]; exact hRecv p
        | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | initPrin _ | corruptIK _ | genSPK _ _
        | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
          exact hSameStep (fun _ => rfl)
  exact hMain A.run (AuthM5MkBirthState.empty S secb)

private structure MkBirthRealRel {S : Setup} (P : Primitives) (mk0 : MessageKeys)
    (mSt : AuthM5MkBirthState S) (bSt : AuthM5PrfBState S) : Prop where
  mst_eq      : bSt.mst = cacheAuthAdvKeysM5 P mSt.mst
  nonB2_eq    : bSt.nonB2RootKeys = mSt.nonB2RootKeys
  born_eq     : bSt.bornMkKeys = mSt.bornMkKeys
  tk_eq       : bSt.targetMkKey? = mSt.targetMkKey?
  tmk_eq      : mSt.targetMkKey?.isSome = true → mSt.targetMk? = some mk0
  forged_imp  : mSt.forgedMk = true → bSt.forgedMk = true
  valid       : ValidAuthM5 S P mSt.mst

/-- **Branch-B real domination:** For every MK birth index `j_mk`, the AEAD forgery probability in
    `runAuthM5MkBirth` is at most the MAC-tag forgery probability in `prfHmacBExp true`. -/
theorem prob_mkBirth_le_prfHmacBExp_real (S : Setup) (P : Primitives)
    (hWF : WellFormedPrimitivesδ P) (A : AuthAdversary S) (j_mk : Nat) :
    (𝒟[runAuthM5MkBirth S P A j_mk] {true}).toReal ≤
      (𝒟[prfHmacBExp true S P j_mk A] {true}).toReal := by
  have hENN : 𝒟[runAuthM5MkBirth S P A j_mk] {true} ≤ 𝒟[prfHmacBExp true S P j_mk A] {true} := by
    rw [evalDist_mkBirth_eq_eager S P A j_mk]
    have hRhs : 𝒟[prfHmacBExp true S P j_mk A] =
        𝒟[sampleMessageKeys80 >>= fun mk0 =>
          ($ᵗ Bool) >>= fun secb =>
            (simulateQ
              ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5PrfBState S) ProbComp) +
                (fun q => StateT.mk fun bSt =>
                  (simulateQ (prfFullImpl P true mk0.macKey) (prfHmacBStep S j_mk q bSt)).run [] >>= fun z =>
                    pure z.1)) A.run).run (AuthM5PrfBState.empty S secb) >>= fun x =>
              pure x.2.forgedMk] := by
      unfold prfHmacBExp prfHmacBArm sampleMessageKeys80
      simp only [bind_assoc, pure_bind]
      rw [← OracleComp.evalDist_bind_const sampleBytes32]
      refine OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun ck _ => ?_
      refine OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun k _ => ?_
      rw [← OracleComp.evalDist_bind_const (word128ToBytes <$> ($ᵗ BitVec 128))]
      refine OracleComp.evalDist_bind_congr_of_support (word128ToBytes <$> ($ᵗ BitVec 128)) _ _ fun iv _ => ?_
      rw [simulateQ_bind, StateT.run_bind, sim_prfFull_unif', bind_map_left, bind_assoc]
      refine OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool) _ _ fun secb _ => ?_
      rw [simulateQ_bind, StateT.run_bind, prfFullImpl,
        simulateQ_runWithChalStepM5 P (prfEvalImpl P true k) (prfHmacBStep S j_mk) A.run
          (AuthM5PrfBState.empty S secb) []]
      simp only [bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure]
      have hDropC : ∀ (oa : OracleComp (unifSpec + authSpec S) Bool) (bSt : AuthM5PrfBState S)
          (c : List (Bytes × Bytes)),
          (simulateQ
            ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5PrfBState S × List (Bytes × Bytes)) ProbComp) +
              (fun gq => StateT.mk fun s =>
                (simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × Bytes)) ProbComp) + prfEvalImpl P true k)
                  (prfHmacBStep S j_mk gq s.1)).run s.2 >>= fun z =>
                  pure (z.1.1, (z.1.2, z.2)))) oa).run (bSt, c) >>= (fun x => pure x.2.1.forgedMk) =
          (simulateQ
            ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5PrfBState S) ProbComp) +
              (fun gq => StateT.mk fun s =>
                (simulateQ (prfFullImpl P true k) (prfHmacBStep S j_mk gq s)).run [] >>= fun z =>
                  pure z.1)) oa).run bSt >>= (fun x => pure x.2.forgedMk) := by
        have hStepC : ∀ (gq : AuthQuery S) (bSt : AuthM5PrfBState S) (c : List (Bytes × Bytes)),
            (simulateQ (prfFullImpl P true k) (prfHmacBStep S j_mk gq bSt)).run c =
              (fun z => (z.1, c)) <$> (simulateQ (prfFullImpl P true k) (prfHmacBStep S j_mk gq bSt)).run [] := by
          have hStepGen : ∀ {α : Type} (oc : OracleComp PrfHmacSimSpec α) (c : List (Bytes × Bytes)),
              (simulateQ (prfFullImpl P true k) oc).run c =
                (fun z => (z.1, c)) <$> (simulateQ (prfFullImpl P true k) oc).run [] := by
            intro α oc
            induction oc using OracleComp.inductionOn with
            | pure a => intro c; simp [simulateQ_pure, StateT.run_pure]
            | query_bind q cont ih =>
              intro c
              rcases q with pq | hq
              · simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, OracleQuery.input_query,
                  OracleQuery.cont_query, id_map, prfFullImpl, QueryImpl.add_apply_inl,
                  QueryImpl.liftTarget_apply, StateT.run_monadLift, monadLift_self, map_bind,
                  bind_assoc, pure_bind]
                exact bind_congr fun u => ih u c
              · rcases hq with ⟨x⟩
                simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
                  OracleQuery.cont_query, id_map, prfFullImpl, QueryImpl.add_apply_inr,
                  prfEvalImpl, ↓reduceIte, pure_bind]
                exact ih _ c
          intro gq bSt c; exact hStepGen _ c
        intro oa bSt c
        exact (simulateQ_proj_inv_obs_m5 (proj := Prod.fst) (Inv := fun _ => True)
          (impl1 := fun gq => StateT.mk fun s =>
            (simulateQ (prfFullImpl P true k) (prfHmacBStep S j_mk gq s.1)).run s.2 >>= fun z =>
              pure (z.1.1, (z.1.2, z.2)))
          (impl2 := fun gq => StateT.mk fun s =>
            (simulateQ (prfFullImpl P true k) (prfHmacBStep S j_mk gq s)).run [] >>= fun z =>
              pure z.1)
          (fun gq s _ => ⟨by
            simp only [StateT.run_mk, hStepC gq s.1 s.2, bind_map_left, map_bind]
            refine bind_congr fun z => by simp, fun _ _ => trivial⟩)
          oa (bSt, c) trivial (fun x => pure x.2.1.forgedMk) (fun x => pure x.2.forgedMk)
          (fun _ _ => rfl)).symm
      exact congrArg evalDist (hDropC A.run (AuthM5PrfBState.empty S secb) [])
    rw [hRhs]
    unfold runAuthM5MkBirthEager
    rw [evalDist_bind_true_eq_probExpect_gen, evalDist_bind_true_eq_probExpect_gen]
    refine probExpect_mono_of_support sampleMessageKeys80 _ _ fun mk0 _ => ?_
    rw [evalDist_bind_true_eq_probExpect_gen, evalDist_bind_true_eq_probExpect_gen]
    refine probExpect_mono_of_support ($ᵗ Bool) _ _ fun secb _ => ?_
    have hStep : ∀ (gq : AuthQuery S) (mSt : AuthM5MkBirthState S) (bSt : AuthM5PrfBState S),
        MkBirthRealRel P mk0 mSt bSt →
        CplExp (fun p q => p.1 = q.1 ∧ MkBirthRealRel P mk0 p.2 q.2)
          (authM5MkBirthEagerStep S P j_mk mk0 gq mSt)
          ((simulateQ (prfFullImpl P true mk0.macKey) (prfHmacBStep S j_mk gq bSt)).run [] >>= fun z => pure z.1) := by
      intro gq mSt bSt hR
      have hSend : ∀ (sid : SessionId S) (hSid : IsSendSessionId S sid)
          (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes),
          CplExp (fun p q => p.1 = q.1 ∧ MkBirthRealRel P mk0 p.2 q.2)
            (prepareAuthM5SendPure false false P sid u bundle m0 m1 mSt.mst >>= fun p? =>
              match p? with
              | none => pure (.noneResp, mSt)
              | some p =>
                finishUnifSendPure P p mSt.mst mSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
                pure (resp, { mSt with mst := mst', nonB2RootKeys := nonB2' }))
            ((simulateQ (prfFullImpl P true mk0.macKey)
                (embedPrim (prepareAuthM5SendPrim false false S sid u bundle m0 m1 bSt.mst) >>= fun p? =>
                  match p? with
                  | none => pure (.noneResp, bSt)
                  | some p =>
                    embedPrim (finishUnifSendPrim p bSt.mst bSt.nonB2RootKeys) >>= fun (resp, mst', nonB2') =>
                    pure (resp, { bSt with mst := mst', nonB2RootKeys := nonB2' }))).run [] >>= fun z => pure z.1) := by
        intro sid hSid u bundle m0 m1
        rw [simulateQ_bind, StateT.run_bind, sim_prfFull_embedPrim', hR.mst_eq,
          simulateQ_prepareAuthM5SendPrim false false S P sid u bundle m0 m1 (cacheAuthAdvKeysM5 P mSt.mst)
            (validAuthM5_cacheAuthAdvKeysM5 P mSt.mst hR.valid) (validAdvKeysPow8_cacheAuthAdvKeysM5 P mSt.mst),
          prepareAuthM5SendPure_cache, bind_map_left, bind_assoc]
        refine CplExp_same (prepareAuthM5SendPure false false P sid u bundle m0 m1 mSt.mst) fun p? hp? => ?_
        cases p? with
        | none =>
          simp only [simulateQ_pure, StateT.run_pure, pure_bind]
          exact CplExp_pure ⟨rfl, hR⟩
        | some p =>
          have ⟨hPSid, hNotUsed⟩ := prepareAuthM5SendPure_notUsed false false P sid u bundle m0 m1 mSt.mst hp?
          rw [simulateQ_bind, StateT.run_bind, sim_prfFull_embedPrim',
            simulateQ_finishUnifSendPrim, hR.nonB2_eq, finishUnifSendPure_cache,
            bind_map_left, bind_map_left, bind_assoc]
          refine CplExp_same (finishUnifSendPure P p mSt.mst mSt.nonB2RootKeys) fun x hx => ?_
          simp only [simulateQ_pure, StateT.run_pure, pure_bind, Prod.map]
          have hVx := finishUnifSendPure_valid P p mSt.mst mSt.nonB2RootKeys hR.valid (hPSid ▸ hSid) (hPSid ▸ hNotUsed) x hx
          exact CplExp_pure ⟨rfl, ⟨rfl, rfl, hR.born_eq, hR.tk_eq, hR.tmk_eq, hR.forged_imp, hVx⟩⟩
      have hRecv : ∀ (p : PreparedAuthM5Recv S)
          (hBase : p.hstDec.base = mSt.mst.hyb.base)
          (hTagV : ∀ res, ValidAuthM5 S P (p.tag.finishPure false P res).2)
          (hTagBase : p.tag.hstDec.base = mSt.mst.hyb.base),
          let pC : PreparedAuthM5Recv S :=
            { p with hstDec := cacheAuthAdvKeysHyb P p.hstDec,
                     tag := p.tag.mapHst (cacheAuthAdvKeysHyb P) }
          CplExp (fun a b => a.1 = b.1 ∧ MkBirthRealRel P mk0 a.2 b.2)
            (evalAuthM5MkBirthEagerRecvSchedule P j_mk mk0 mSt p >>= fun (schedRes, nonB2', bornMk', tk', mk', fMk) =>
              let (resp, mst') := p.tag.finishPure false P schedRes
              pure (resp, {
                mst := mst', nonB2RootKeys := nonB2', bornMkKeys := bornMk',
                targetMkKey? := tk', targetMk? := mk', forgedMk := mSt.forgedMk || fMk }))
            ((simulateQ (prfFullImpl P true mk0.macKey)
                (evalAuthM5PrfBRecvSchedulePrim j_mk bSt pC >>= fun (schedRes, nonB2', bornMk', tk', fMk) =>
                  embedPrim (pC.tag.finishPrim false schedRes) >>= fun (resp, mst') =>
                  pure (resp, {
                    mst := mst', nonB2RootKeys := nonB2', bornMkKeys := bornMk',
                    targetMkKey? := tk', forgedMk := bSt.forgedMk || fMk }))).run [] >>= fun z => pure z.1) := by
        intro p hBase hTagV hTagBase
        dsimp only
        have hFinStep : ∀ (res : AuthM5RecvScheduleRes S) (nonB2' : List Bytes)
            (bornMk' : List (MkKey S)) (tk' : Option (MkKey S)) (mk' : Option MessageKeys)
            (f1 f2 : Bool),
            (tk'.isSome = true → mk' = some mk0) →
            (f1 = true → f2 = true) →
            CplExp (fun a b => a.1 = b.1 ∧ MkBirthRealRel P mk0 a.2 b.2)
              (pure ((p.tag.finishPure false P res).1,
                { mst := (p.tag.finishPure false P res).2, nonB2RootKeys := nonB2',
                  bornMkKeys := bornMk', targetMkKey? := tk', targetMk? := mk',
                  forgedMk := mSt.forgedMk || f1 }))
              ((simulateQ (prfFullImpl P true mk0.macKey)
                  (embedPrim ((p.tag.mapHst (cacheAuthAdvKeysHyb P)).finishPrim false res))).run [] >>= fun x =>
                pure (x.1.1, {
                  mst := x.1.2, nonB2RootKeys := nonB2', bornMkKeys := bornMk',
                  targetMkKey? := tk', forgedMk := bSt.forgedMk || f2 })) := by
          intro res nonB2' bornMk' tk' mk' f1 f2 hMk' hImp
          rw [sim_prfFull_embedPrim']
          have hTagLen := authM5RecvTag_mapHst_lengths (cacheAuthAdvKeysHyb P) (fun _ => ⟨rfl, rfl,
              rfl⟩) p.tag hTagBase hR.valid
          rw [simulateQ_authM5RecvTag_finishPrim false P _ res hTagLen.1 hTagLen.2.1 hTagLen.2.2,
            authM5RecvTag_finishPure_cacheHyb false P p.tag res, map_pure, pure_bind]
          refine CplExp_pure ⟨rfl, ⟨rfl, rfl, rfl, rfl, hMk', ?_, hTagV res⟩⟩
          intro hF; simp only [Bool.or_eq_true] at hF ⊢
          exact hF.elim (fun h => Or.inl (hR.forged_imp h)) (fun h => Or.inr (hImp h))
        have hMkTag : ∀ (res : AuthM5RecvScheduleRes S) (mkKey : MkKey S),
            CplExp (fun a b => a.1 = b.1 ∧ MkBirthRealRel P mk0 a.2 b.2)
              ((if mSt.bornMkKeys.contains mkKey then
                  if mSt.targetMkKey? == some mkKey then
                    let fMk := match mSt.targetMk? with | some mk => (P.aeadDec mk p.ad p.msg.aeadCt).isSome | none => false
                    pure (res, mSt.nonB2RootKeys, mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, fMk)
                  else
                    pure (res, mSt.nonB2RootKeys, mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, false)
                else
                  let bornMk' := mkKey :: mSt.bornMkKeys
                  if mSt.bornMkKeys.length == j_mk then
                    let fMk := (P.aeadDec mk0 p.ad p.msg.aeadCt).isSome
                    pure (res, mSt.nonB2RootKeys, bornMk', some mkKey, some mk0, fMk)
                  else
                    pure (res, mSt.nonB2RootKeys, bornMk', mSt.targetMkKey?, mSt.targetMk?, false)) >>=
                fun (schedRes, nonB2', bornMk', tk', mk', fMk) =>
                  let (resp, mst') := p.tag.finishPure false P schedRes
                  pure (resp, {
                    mst := mst', nonB2RootKeys := nonB2', bornMkKeys := bornMk',
                    targetMkKey? := tk', targetMk? := mk', forgedMk := mSt.forgedMk || fMk }))
              ((simulateQ (prfFullImpl P true mk0.macKey)
                  (evalMkBirthTagChal j_mk mSt.bornMkKeys mSt.targetMkKey? mkKey p.ad p.msg.aeadCt >>= fun (bornMk', tk', fMk) =>
                    pure (res, mSt.nonB2RootKeys, bornMk', tk', fMk))).run [] >>= fun p1 =>
                (simulateQ (prfFullImpl P true mk0.macKey)
                  (embedPrim ((p.tag.mapHst (cacheAuthAdvKeysHyb P)).finishPrim false p1.1.1) >>= fun (resp, mst') =>
                    pure (resp, {
                      mst := mst', nonB2RootKeys := p1.1.2.1, bornMkKeys := p1.1.2.2.1,
                      targetMkKey? := p1.1.2.2.2.1, forgedMk := bSt.forgedMk || p1.1.2.2.2.2 }))).run p1.2 >>= fun z =>
                pure z.1) := by
          intro res mkKey
          have hCheckLen : ∀ (born' : List (MkKey S)) (tk' : Option (MkKey S)),
              CplExp (fun a b => a.1 = b.1 ∧ MkBirthRealRel P mk0 a.2 b.2)
                (let (resp, mst') := p.tag.finishPure false P res
                 pure (resp, {
                   mst := mst', nonB2RootKeys := mSt.nonB2RootKeys, bornMkKeys := born',
                   targetMkKey? := tk', targetMk? := some mk0,
                   forgedMk := mSt.forgedMk || (P.aeadDec mk0 p.ad p.msg.aeadCt).isSome }))
                ((simulateQ (prfFullImpl P true mk0.macKey)
                    ((if 24 ≤ p.msg.aeadCt.length then
                        prfHmacEvalQ (aeadMacInput p.ad (etmBody p.msg.aeadCt)) >>= fun tag =>
                        pure (born', tk', etmTag p.msg.aeadCt == tag.take 8)
                      else pure (born', tk', false)) >>= fun (bornMk', tk', fMk) =>
                      pure (res, mSt.nonB2RootKeys, bornMk', tk', fMk))).run [] >>= fun p1 =>
                  (simulateQ (prfFullImpl P true mk0.macKey)
                    (embedPrim ((p.tag.mapHst (cacheAuthAdvKeysHyb P)).finishPrim false p1.1.1) >>= fun (resp, mst') =>
                      pure (resp, {
                        mst := mst', nonB2RootKeys := p1.1.2.1, bornMkKeys := p1.1.2.2.1,
                        targetMkKey? := p1.1.2.2.2.1, forgedMk :=
                          bSt.forgedMk || p1.1.2.2.2.2 }))).run p1.2 >>= fun z =>
                  pure z.1) := by
            intro born' tk'
            by_cases hLen : 24 ≤ p.msg.aeadCt.length
            · simp only [hLen, ↓reduceIte, simulateQ_bind, StateT.run_bind, sim_prfFull_evalQ_true,
                simulateQ_pure, StateT.run_pure, pure_bind, bind_assoc]
              exact hFinStep res mSt.nonB2RootKeys born' tk' (some mk0)
                (P.aeadDec mk0 p.ad p.msg.aeadCt).isSome _ (fun _ => rfl)
                (fun h => (aeadDec_isSome_imp_macTag_eq P hWF mk0 p.ad p.msg.aeadCt h).2)
            · simp only [hLen, ↓reduceIte, simulateQ_bind, StateT.run_bind, simulateQ_pure,
                StateT.run_pure, pure_bind, bind_assoc]
              exact hFinStep res mSt.nonB2RootKeys born' tk' (some mk0)
                (P.aeadDec mk0 p.ad p.msg.aeadCt).isSome false (fun _ => rfl)
                (fun h => False.elim (hLen (ha_dec_length P hWF mk0 p.ad p.msg.aeadCt h)))
          unfold evalMkBirthTagChal
          cases hC : mSt.bornMkKeys.contains mkKey
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases hL : (mSt.bornMkKeys.length == j_mk)
            · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind,
                simulateQ_pure, StateT.run_pure, pure_bind, bind_assoc]
              exact hFinStep res mSt.nonB2RootKeys (mkKey :: mSt.bornMkKeys) mSt.targetMkKey? mSt.targetMk?
                false false hR.tmk_eq (fun h => h)
            · simp only [↓reduceIte, pure_bind]; exact hCheckLen (mkKey :: mSt.bornMkKeys) (some mkKey)
          · simp only [↓reduceIte]
            cases hT : (mSt.targetMkKey? == some mkKey)
            · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind,
                simulateQ_pure, StateT.run_pure, pure_bind, bind_assoc]
              exact hFinStep res mSt.nonB2RootKeys mSt.bornMkKeys mSt.targetMkKey? mSt.targetMk?
                false false hR.tmk_eq (fun h => h)
            · simp only [↓reduceIte, pure_bind]
              have hMk0 : mSt.targetMk? = some mk0 := hR.tmk_eq (by simp [beq_iff_eq.mp hT])
              rw [hMk0]; exact hCheckLen mSt.bornMkKeys mSt.targetMkKey?
        unfold evalAuthM5MkBirthEagerRecvSchedule evalAuthM5PrfBRecvSchedulePrim
        dsimp only
        have hHstBase : (cacheAuthAdvKeysHyb P p.hstDec).base.roCache = p.hstDec.base.roCache ∧
            (cacheAuthAdvKeysHyb P p.hstDec).base.rootRoCache = p.hstDec.base.rootRoCache := ⟨rfl, rfl⟩
        rw [hHstBase.1, hHstBase.2, hR.mst_eq, hR.nonB2_eq, hR.born_eq, hR.tk_eq]
        have hIrc : (cacheAuthAdvKeysM5 P mSt.mst).idealRootCache = mSt.mst.idealRootCache := rfl
        have hMkc : (cacheAuthAdvKeysM5 P mSt.mst).mkSaltCache = mSt.mst.mkSaltCache := rfl
        rw [hIrc, hMkc]
        cases p.matchedSess? with
        | some s =>
          dsimp only
          cases p.sameEph
          · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind,
              sim_prfFull_unif', bind_map_left, bind_assoc]
            refine CplExp_same (evalIdealRootCache mSt.mst.idealRootCache s.sid p.dhRatchet) fun x _ => ?_
            rw [sim_prfFull_primQ_spqrInitRecv, pure_bind]
            cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
            | none =>
              simp only [pure_bind, simulateQ_pure, StateT.run_pure]
              exact hFinStep _ _ _ _ _ false false hR.tmk_eq (fun h => h)
            | some sp =>
              rcases sp with ⟨_, spqrSalt?⟩; dsimp only
              simpa only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, pure_bind, bind_assoc] using
                hMkTag (none, p.hstDec.base.roCache, p.hstDec.base.rootRoCache, x.2, mSt.mst.mkSaltCache)
                  (.inl (s.sid, p.dhRatchet), effectiveHkdfSaltBytes spqrSalt?)
          · simp only [↓reduceIte, simulateQ_bind, StateT.run_bind, bind_assoc]
            rw [sim_prfFull_primQ_spqrInitRecv, pure_bind]
            cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
            | none =>
              simp only [pure_bind, simulateQ_pure, StateT.run_pure]
              exact hFinStep _ _ _ _ _ false false hR.tmk_eq (fun h => h)
            | some sp =>
              rcases sp with ⟨_, spqrSalt?⟩; dsimp only
              split_ifs <;>
                (simp only [pure_bind, simulateQ_pure, StateT.run_pure];
                 exact hFinStep _ _ _ _ _ false false hR.tmk_eq (fun h => h))
        | none =>
          simp only [evalHkdfOrRo, evalRootKdfOrRo, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            simulateQ_bind, StateT.run_bind, sim_prfFull_unif', bind_map_left, bind_assoc]
          refine CplExp_same (AuthSubHops1to3.evalHkdfRoPure p.hstDec.base.roCache p.secrets) fun ⟨drKey, roCache'⟩ _ => ?_
          refine CplExp_same (AuthSubHops1to3.evalRootKdfRoPure p.hstDec.base.rootRoCache drKey.rootKey p.dhRatchet) fun ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩ _ => ?_
          cases p.isUncorruptedHonestSender
          · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind,
              sim_prfFull_embedPrim', simulateQ_evalCorruptedTailMuPrim, map_pure, pure_bind,
              simulateQ_pure, StateT.run_pure]
            cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
            | none =>
              simp only [pure_bind]
              rw [← sim_prfFull_embedPrim']
              exact hFinStep _ _ _ _ _ false false hR.tmk_eq (fun h => h)
            | some sp =>
              rcases sp with ⟨_, spqrSalt?⟩; dsimp only
              cases P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) p.ad p.msg.aeadCt <;>
                (simp only [pure_bind]; rw [← sim_prfFull_embedPrim'];
                 exact hFinStep _ _ _ _ _ false false hR.tmk_eq (fun h => h))
          · simp only [↓reduceIte]
            cases mSt.nonB2RootKeys.contains drKey.rootKey
            · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind, bind_assoc]
              rw [sim_prfFull_primQ_spqrInitRecv, pure_bind]
              cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
              | none =>
                simp only [pure_bind, simulateQ_pure, StateT.run_pure]
                exact hFinStep _ _ _ _ _ false false hR.tmk_eq (fun h => h)
              | some sp =>
                rcases sp with ⟨_, spqrSalt?⟩; dsimp only
                simpa only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, pure_bind, bind_assoc] using
                  hMkTag (none, roCache', rootRoCache', mSt.mst.idealRootCache, mSt.mst.mkSaltCache)
                    (.inr (drKey.rootKey, p.dhRatchet), effectiveHkdfSaltBytes spqrSalt?)
            · simp only [↓reduceIte, pure_bind, simulateQ_pure, StateT.run_pure]
              exact hFinStep _ _ _ _ _ false false hR.tmk_eq (fun h => h)
      have hOther : ∀ (q : AuthQuery S) (nbM nbB : List Bytes),
          ¬ isAuthSendQuery (.inr q) ∧ ¬ isAuthRecvQuery (.inr q) → nbB = nbM →
          CplExp (fun p q => p.1 = q.1 ∧ MkBirthRealRel P mk0 p.2 q.2)
            (authM5Step .g4_fn false S P q mSt.mst >>= fun (resp, mst') => pure (resp,
                { mSt with mst := mst', nonB2RootKeys := nbM }))
            ((simulateQ (prfFullImpl P true mk0.macKey)
                (embedPrim (stepAuthM5OtherPrim false S q bSt.mst) >>= fun (resp, mst') =>
                  pure (resp, { bSt with mst := mst', nonB2RootKeys := nbB }))).run [] >>= fun z => pure z.1) := by
        intro q nbM nbB hOth hNb
        rw [simulateQ_bind, StateT.run_bind, sim_prfFull_embedPrim', hR.mst_eq,
          simulateQ_stepAuthM5OtherPrim false P .g4_fn q mSt.mst hOth, bind_map_left, bind_map_left, bind_assoc]
        refine CplExp_same (authM5Step .g4_fn false S P q mSt.mst) fun x hx => ?_
        simp only [simulateQ_pure, StateT.run_pure, pure_bind, Prod.map]
        exact CplExp_pure ⟨rfl, ⟨rfl, hNb, hR.born_eq, hR.tk_eq, hR.tmk_eq, hR.forged_imp,
          authM5Step_other_preserves_valid .g4_fn false P q mSt.mst hOth hR.valid x hx⟩⟩
      unfold authM5MkBirthEagerStep prfHmacBStep
      cases gq with
      | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
        dsimp only; split
        · simp only [simulateQ_pure, StateT.run_pure, pure_bind]; exact CplExp_pure ⟨rfl, hR⟩
        · refine hSend _ ?_ u bundle m0 m1; trivial
      | recvOPK k j o msg =>
        dsimp only
        rw [simulateQ_bind, StateT.run_bind, sim_prfFull_embedPrim', hR.mst_eq,
          simulateQ_prepareAuthM5RecvOPKPrim false S P k j o msg (cacheAuthAdvKeysM5 P mSt.mst)
            (validAuthM5_cacheAuthAdvKeysM5 P mSt.mst hR.valid) (validAdvKeysPow8_cacheAuthAdvKeysM5 P mSt.mst),
          prepareAuthM5RecvOPKPure_cache, map_pure, pure_bind]
        cases hPrep : prepareAuthM5RecvOPKPure false P k j o msg mSt.mst with
        | none => simp only [Option.map_none, simulateQ_pure, StateT.run_pure, pure_bind]; exact CplExp_pure ⟨rfl, hR⟩
        | some p =>
          dsimp only [Option.map_some]
          have ⟨hTagHst, hVP⟩ := prepareAuthM5RecvOPKPure_valid false P k j o msg mSt.mst hR.valid hPrep
          have hFlds := prepareAuthM5RecvOPKPure_fieldsA P k j o msg mSt.mst hPrep
          exact hRecv p hFlds.hstBase
            (fun res => authM5RecvTag_finishPure_preserves_valid false P p.tag res (by rw [hTagHst]; exact hVP))
            hFlds.tagBase
      | recvNoOPK k j l msg =>
        dsimp only
        rw [simulateQ_bind, StateT.run_bind, sim_prfFull_embedPrim', hR.mst_eq,
          simulateQ_prepareAuthM5RecvNoOPKPrim false S P k j l msg (cacheAuthAdvKeysM5 P mSt.mst)
            (validAuthM5_cacheAuthAdvKeysM5 P mSt.mst hR.valid) (validAdvKeysPow8_cacheAuthAdvKeysM5 P mSt.mst),
          prepareAuthM5RecvNoOPKPure_cache, map_pure, pure_bind]
        cases hPrep : prepareAuthM5RecvNoOPKPure false P k j l msg mSt.mst with
        | none => simp only [Option.map_none, simulateQ_pure, StateT.run_pure, pure_bind]; exact CplExp_pure ⟨rfl, hR⟩
        | some p =>
          dsimp only [Option.map_some]
          have ⟨hTagHst, hVP⟩ := prepareAuthM5RecvNoOPKPure_valid false P k j l msg mSt.mst hR.valid hPrep
          have hFlds := prepareAuthM5RecvNoOPKPure_fieldsA P k j l msg mSt.mst hPrep
          exact hRecv p hFlds.hstBase
            (fun res => authM5RecvTag_finishPure_preserves_valid false P p.tag res (by rw [hTagHst]; exact hVP))
            hFlds.tagBase
      | roRootQuery rk dh =>
        exact hOther (.roRootQuery rk dh) (rk :: mSt.nonB2RootKeys) (rk :: bSt.nonB2RootKeys)
          ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩ (by rw [hR.nonB2_eq])
      | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
      | roQuery _ | revealDhSecrets =>
        exact hOther _ mSt.nonB2RootKeys bSt.nonB2RootKeys
          ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩ hR.nonB2_eq
    have hCpl := CplExp_simulateQ
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MkBirthState S) ProbComp) +
        (fun q => StateT.mk (authM5MkBirthEagerStep S P j_mk mk0 q)))
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5PrfBState S) ProbComp) +
        (fun q => StateT.mk fun bSt =>
          (simulateQ (prfFullImpl P true mk0.macKey) (prfHmacBStep S j_mk q bSt)).run [] >>= fun z => pure z.1))
      (MkBirthRealRel P mk0)
      (fun t s1 s2 hI => by
        rcases t with uq | gq
        · change CplExp _ (($ᵗ Fin (uq + 1)) >>= fun u => pure (u, s1)) (($ᵗ Fin (uq + 1)) >>= fun u => pure (u, s2))
          exact CplExp_same ($ᵗ Fin (uq + 1)) fun u _ => CplExp_pure ⟨rfl, hI⟩
        · exact hStep gq s1 s2 hI)
      A.run (AuthM5MkBirthState.empty S secb) (AuthM5PrfBState.empty S secb)
      ⟨rfl, rfl, rfl, rfl, by simp [AuthM5MkBirthState.empty], fun h => by simp [AuthM5MkBirthState.empty] at h,
       validAuthM5_empty S P secb⟩
    rw [evalDist_bind_true_eq_probExpect_gen, evalDist_bind_true_eq_probExpect_gen]
    exact hCpl (fun a => 𝒟[(pure a.2.forgedMk : ProbComp Bool)] {true})
      (fun b => 𝒟[(pure b.2.forgedMk : ProbComp Bool)] {true})
      (fun a b h => by
        cases hf : a.2.forgedMk
        · simp
        · simp [h.2.forged_imp hf])
  exact ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) hENN

/-! ## Section 2: Joint Disjointness on `G4_joint` (`runAuthM5JointCounts`) -/

/-- State for the shared `G4_unifSend` execution tracking mutually exclusive Branch-A attempt count
    `cntA` and Branch-B `(mkIdx, macInput, tag8)` check list `pendB`. -/
structure AuthM5JointState (S : Setup) where
  mst           : AuthM5State S
  nonB2RootKeys : List Bytes := []
  bornMkKeys    : List (MkKey S × Nat) := []
  cntA          : Nat := 0
  pendB         : List (Nat × Bytes × Bytes) := []

@[expose] def AuthM5JointState.empty (S : Setup) (secb : Bool) : AuthM5JointState S :=
  { mst := AuthM5State.empty S secb }

/-- Receive schedule for `runAuthM5JointCounts`: increments `cntA` on Branch A1/A2 and prepends to
    `pendB` (with `24 ≤ ct.length`) on Branch B1/B2 — mutually exclusive on every receive. -/
@[expose] def evalAuthM5JointRecvSchedule {S : Setup} (P : Primitives)
    (jSt : AuthM5JointState S) (p : PreparedAuthM5Recv S) :
    ProbComp (AuthM5RecvScheduleRes S × List Bytes × List (MkKey S × Nat) ×
      Nat × List (Nat × Bytes × Bytes)) :=
  let mst := jSt.mst
  let st := p.hstDec.base
  match p.matchedSess? with
  | some s =>
    let drKey := s.drKey
    if p.sameEph then
      match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
      | none =>
        pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
          jSt.nonB2RootKeys, jSt.bornMkKeys, jSt.cntA, jSt.pendB)
      | some (_, spqrSalt?) =>
        if sameSaltKey spqrSalt? s.spqrSalt? && p.ad == s.ad && p.msg.aeadCt == s.aeadCt then
          pure ((some (drKey, s.rk1, s.ck1_1, s.msgPlain),
            st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            jSt.nonB2RootKeys, jSt.bornMkKeys, jSt.cntA, jSt.pendB)
        else
          pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            jSt.nonB2RootKeys, jSt.bornMkKeys, jSt.cntA + 1, jSt.pendB)
    else
      let bk : BKey S := .inl (s.sid, p.dhRatchet)
      evalIdealRootCache mst.idealRootCache s.sid p.dhRatchet >>= fun (_, irc') =>
      match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
      | none =>
        pure ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
          jSt.nonB2RootKeys, jSt.bornMkKeys, jSt.cntA, jSt.pendB)
      | some (_, spqrSalt?) =>
        let mkKey : MkKey S := (bk, effectiveHkdfSaltBytes spqrSalt?)
        let (mkIdx, bornMk') := recordMkKey jSt.bornMkKeys mkKey
        let pendB' :=
          if 24 ≤ p.msg.aeadCt.length then
            (mkIdx, aeadMacInput p.ad (etmBody p.msg.aeadCt), etmTag p.msg.aeadCt) :: jSt.pendB
          else jSt.pendB
        pure ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
          jSt.nonB2RootKeys, bornMk', jSt.cntA, pendB')
  | none =>
    evalHkdfOrRo true P st.roCache p.secrets >>= fun (drKey, roCache') =>
    evalRootKdfOrRo true P st.rootRoCache drKey.rootKey p.dhRatchet >>= fun ((rk1, ck1_0), rootRoCache') =>
    if p.isUncorruptedHonestSender then
      if jSt.nonB2RootKeys.contains drKey.rootKey then
        pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
          jSt.nonB2RootKeys, jSt.bornMkKeys, jSt.cntA, jSt.pendB)
      else
        let bk : BKey S := .inr (drKey.rootKey, p.dhRatchet)
        match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
        | none =>
          pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            jSt.nonB2RootKeys, jSt.bornMkKeys, jSt.cntA, jSt.pendB)
        | some (_, spqrSalt?) =>
          let mkKey : MkKey S := (bk, effectiveHkdfSaltBytes spqrSalt?)
          let (mkIdx, bornMk') := recordMkKey jSt.bornMkKeys mkKey
          let pendB' :=
            if 24 ≤ p.msg.aeadCt.length then
              (mkIdx, aeadMacInput p.ad (etmBody p.msg.aeadCt), etmTag p.msg.aeadCt) :: jSt.pendB
            else jSt.pendB
          pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            jSt.nonB2RootKeys, bornMk', jSt.cntA, pendB')
    else
      let nonB2' := drKey.rootKey :: jSt.nonB2RootKeys
      let mkSeed := P.chainKdfSeed ck1_0
      let ck1_1 := P.chainKdfNext ck1_0
      match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
      | none =>
        pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
          nonB2', jSt.bornMkKeys, jSt.cntA, jSt.pendB)
      | some (_, spqrSalt?) =>
        match P.aeadDec (P.deriveMsgKeys mkSeed spqrSalt?) p.ad p.msg.aeadCt with
        | none =>
          pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            nonB2', jSt.bornMkKeys, jSt.cntA, jSt.pendB)
        | some pt =>
          pure ((some (drKey, rk1, ck1_1, pt),
            roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            nonB2', jSt.bornMkKeys, jSt.cntA, jSt.pendB)

@[expose] def authM5JointStep (S : Setup) (P : Primitives) (q : AuthQuery S)
    (jSt : AuthM5JointState S) : ProbComp (AuthResponse × AuthM5JointState S) :=
  match q with
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then pure (.noneResp, jSt)
    else
      prepareAuthM5SendPure false false P (.sendOPK u i) u bundle m0 m1 jSt.mst >>= fun p? =>
      match p? with
      | none => pure (.noneResp, jSt)
      | some p =>
        finishUnifSendPure P p jSt.mst jSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
        pure (resp, { jSt with mst := mst', nonB2RootKeys := nonB2' })
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then pure (.noneResp, jSt)
    else
      prepareAuthM5SendPure false false P (.sendNoOPK u i) u bundle m0 m1 jSt.mst >>= fun p? =>
      match p? with
      | none => pure (.noneResp, jSt)
      | some p =>
        finishUnifSendPure P p jSt.mst jSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
        pure (resp, { jSt with mst := mst', nonB2RootKeys := nonB2' })
  | .recvOPK k j o msg =>
    match prepareAuthM5RecvOPKPure false P k j o msg jSt.mst with
    | none => pure (.noneResp, jSt)
    | some p =>
      evalAuthM5JointRecvSchedule P jSt p >>= fun (schedRes, nonB2', bornMk', cntA', pendB') =>
      let (resp, mst') := p.tag.finishPure false P schedRes
      pure (resp, {
        mst := mst', nonB2RootKeys := nonB2', bornMkKeys := bornMk',
        cntA := cntA', pendB := pendB' })
  | .recvNoOPK k j l msg =>
    match prepareAuthM5RecvNoOPKPure false P k j l msg jSt.mst with
    | none => pure (.noneResp, jSt)
    | some p =>
      evalAuthM5JointRecvSchedule P jSt p >>= fun (schedRes, nonB2', bornMk', cntA', pendB') =>
      let (resp, mst') := p.tag.finishPure false P schedRes
      pure (resp, {
        mst := mst', nonB2RootKeys := nonB2', bornMkKeys := bornMk',
        cntA := cntA', pendB := pendB' })
  | .roRootQuery rk dh =>
    authM5Step .g4_fn false S P (.roRootQuery rk dh) jSt.mst >>= fun (resp, mst') =>
    pure (resp, { jSt with mst := mst', nonB2RootKeys := rk :: jSt.nonB2RootKeys })
  | q_other =>
    authM5Step .g4_fn false S P q_other jSt.mst >>= fun (resp, mst') =>
    pure (resp, { jSt with mst := mst' })

@[expose] def runAuthM5JointCounts (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    ProbComp (AuthM5JointState S) := do
  let secb ← $ᵗ Bool
  let impl :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5JointState S) ProbComp) +
    (fun q => StateT.mk (authM5JointStep S P q))
  let (_, finalSt) ← (simulateQ impl A.run).run (AuthM5JointState.empty S secb)
  return finalSt

/-! ### `recordMkKey` spec & support budget invariant on `runAuthM5JointCounts` -/

private theorem recordMkKey_spec' {S : Setup} (born : List (MkKey S × Nat)) (mkKey : MkKey S)
    (hLt : ∀ p ∈ born, p.2 < born.length)
    (hBij : ∀ k1 i1 k2 i2, (k1, i1) ∈ born → (k2, i2) ∈ born → (k1 = k2 ↔ i1 = i2)) :
    let r := recordMkKey born mkKey
    r.1 < r.2.length ∧
    r.2.length ≤ born.length + 1 ∧
    (∀ p ∈ r.2, p.2 < r.2.length) ∧
    (∀ k1 i1 k2 i2, (k1, i1) ∈ r.2 → (k2, i2) ∈ r.2 → (k1 = k2 ↔ i1 = i2)) ∧
    r.2.map Prod.fst = (if (born.map Prod.fst).contains mkKey then born.map Prod.fst else mkKey :: born.map Prod.fst) ∧
    (∀ j, (r.2.find? (fun p => p.2 == j)).map Prod.fst =
      if (born.map Prod.fst).contains mkKey then (born.find? (fun p => p.2 == j)).map Prod.fst
      else if born.length == j then some mkKey else (born.find? (fun p => p.2 == j)).map Prod.fst) ∧
    (∀ j, (r.1 == j) = ((r.2.find? (fun p => p.2 == j)).map Prod.fst == some mkKey)) := by
  unfold recordMkKey
  cases hF : born.find? (fun p => p.1 == mkKey) with
  | some p =>
    rcases p with ⟨k0, idx⟩
    have hMem : (k0, idx) ∈ born := List.mem_of_find?_eq_some hF
    have hEq : k0 = mkKey := by have h := List.find?_some hF; exact beq_iff_eq.mp h
    subst hEq
    have hCont : (born.map Prod.fst).contains k0 = true :=
      List.contains_iff_mem.mpr (List.mem_map.mpr ⟨(k0, idx), hMem, rfl⟩)
    refine ⟨hLt _ hMem, by simp, hLt, hBij, by simp only [hCont, ↓reduceIte],
      fun j => by simp only [hCont, ↓reduceIte], fun j => ?_⟩
    by_cases hJ : idx = j
    · subst hJ
      have hFind : ∃ p', born.find? (fun p => p.2 == idx) = some p' :=
        Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨(k0, idx), hMem, by simp⟩)
      rcases hFind with ⟨⟨k', i'⟩, hF'⟩
      have hMem' := List.mem_of_find?_eq_some hF'
      have hi' : i' = idx := by have h := List.find?_some hF'; exact beq_iff_eq.mp h
      have hk' : k' = k0 := (hBij k' i' k0 idx hMem' hMem).mpr hi'
      subst hk'; simp [hF']
    · have hNe : (idx == j) = false := beq_false_of_ne hJ
      rw [hNe]
      cases hG : born.find? (fun p => p.2 == j) with
      | none => simp
      | some q =>
        have hqMem := List.mem_of_find?_eq_some hG
        have hqJ : q.2 = j := by have h := List.find?_some hG; exact beq_iff_eq.mp h
        have hqNe : q.1 ≠ k0 := fun h => hJ ((hBij q.1 q.2 k0 idx hqMem hMem).mp h |>.symm.trans hqJ)
        simp [hqNe]
  | none =>
    have hNotMem : ∀ p ∈ born, p.1 ≠ mkKey := fun p hp hEq =>
      List.find?_eq_none.mp hF p hp (beq_iff_eq.mpr hEq)
    have hNotCont : (born.map Prod.fst).contains mkKey = false := by
      rw [Bool.eq_false_iff]; intro h
      rcases List.mem_map.mp (List.contains_iff_mem.mp h) with ⟨p, hp, hEq⟩
      exact hNotMem p hp hEq
    refine ⟨by simp, by simp, ?_, ?_, by simp only [List.map_cons, hNotCont, Bool.false_eq_true, ↓reduceIte], fun j => ?_, fun j => ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · simp
      · have := hLt p hp'; simp; omega
    · intro k1 i1 k2 i2 h1 h2
      rcases List.mem_cons.mp h1 with h1' | h1' <;> rcases List.mem_cons.mp h2 with h2' | h2'
      · cases h1'; cases h2'; simp
      · cases h1'
        have hne1 : mkKey ≠ k2 := (hNotMem _ h2').symm
        have hne2 : born.length ≠ i2 := Nat.ne_of_gt (hLt _ h2')
        simp [hne1, hne2]
      · cases h2'
        have hne1 : k1 ≠ mkKey := hNotMem _ h1'
        have hne2 : i1 ≠ born.length := Nat.ne_of_lt (hLt _ h1')
        simp [hne1, hne2]
      · exact hBij k1 i1 k2 i2 h1' h2'
    · simp only [hNotCont, Bool.false_eq_true, ↓reduceIte, List.find?_cons]
      cases (born.length == j) <;> simp
    · simp only [List.find?_cons]
      by_cases hC : born.length = j
      · subst hC; simp
      · have hNe : (born.length == j) = false := beq_false_of_ne hC
        simp only [hNe]
        cases hG : born.find? (fun p => p.2 == j) with
        | none => simp
        | some q =>
          have hqMem := List.mem_of_find?_eq_some hG
          have hqNe : q.1 ≠ mkKey := hNotMem q hqMem
          simp [hqNe]

private theorem sum_countP_eq_length_of_lt (N : Nat) (l : List (Nat × Bytes × Bytes))
    (hLt : ∀ e ∈ l, e.1 < N) :
    ∑ j ∈ Finset.range N, l.countP (fun e => e.1 == j) = l.length := by
  induction l with
  | nil => simp
  | cons e es ih =>
    have heLt : e.1 < N := hLt e List.mem_cons_self
    have hesLt : ∀ x ∈ es, x.1 < N := fun x hx => hLt x (List.mem_cons_of_mem _ hx)
    simp only [List.countP_cons, List.length_cons]
    rw [Finset.sum_add_distrib, ih hesLt]
    have hOne : ∑ j ∈ Finset.range N, (if (e.1 == j) = true then 1 else 0) = 1 := by
      simp only [beq_iff_eq]
      rw [Finset.sum_ite_eq (Finset.range N) e.1 (fun _ => 1)]
      simp [Finset.mem_range.mpr heLt]
    rw [hOne]

private theorem support_runAuthM5JointCounts_budget (S : Setup) (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    ∀ jSt ∈ support (runAuthM5JointCounts S P A.1),
      jSt.cntA + ∑ j_mk ∈ Finset.range S.N_recv_tot, jSt.pendB.countP (fun e => e.1 == j_mk) ≤ S.N_recv_tot := by
  let Inv : Nat → AuthM5JointState S → Prop := fun D jSt =>
    jSt.cntA + jSt.pendB.length + D ≤ S.N_recv_tot ∧
    jSt.bornMkKeys.length + D ≤ S.N_recv_tot ∧
    (∀ p ∈ jSt.bornMkKeys, p.2 < jSt.bornMkKeys.length) ∧
    (∀ k1 i1 k2 i2, (k1, i1) ∈ jSt.bornMkKeys → (k2, i2) ∈ jSt.bornMkKeys → (k1 = k2 ↔ i1 = i2)) ∧
    (∀ e ∈ jSt.pendB, e.1 < jSt.bornMkKeys.length)
  have hStep : ∀ (gq : AuthQuery S) (D : Nat) (jSt : AuthM5JointState S),
      Inv D jSt → (isAuthRecvQuery (.inr gq) → 0 < D) →
      ∀ x ∈ support (authM5JointStep S P gq jSt),
        Inv (if isAuthRecvQuery (.inr gq) then D - 1 else D) x.2 := by
    intro gq D jSt ⟨hSum, hBornLen, hLt, hBij, hPendLt⟩ hPos x hx
    have hRecvHelper : ∀ (p : PreparedAuthM5Recv S), 0 < D →
        ∀ r ∈ support (evalAuthM5JointRecvSchedule P jSt p),
          Inv (D - 1) {
            mst := (p.tag.finishPure false P r.1).2,
            nonB2RootKeys := r.2.1, bornMkKeys := r.2.2.1,
            cntA := r.2.2.2.1, pendB := r.2.2.2.2 } := by
      intro p hD r hr
      have hKeep : ∀ (mst' : AuthM5State S) (nonB2' : List Bytes) (dc : Nat), dc ≤ 1 →
          Inv (D - 1) { mst := mst', nonB2RootKeys := nonB2', bornMkKeys := jSt.bornMkKeys, cntA := jSt.cntA + dc, pendB := jSt.pendB } :=
        fun _ _ _ hdc => ⟨by dsimp only; omega, by dsimp only; omega, hLt, hBij, hPendLt⟩
      have hRecordInv : ∀ (mkKey : MkKey S) (mst' : AuthM5State S) (nonB2' : List Bytes),
          let rk := recordMkKey jSt.bornMkKeys mkKey
          let pendB' := if 24 ≤ p.msg.aeadCt.length then
              (rk.1, aeadMacInput p.ad (etmBody p.msg.aeadCt), etmTag p.msg.aeadCt) :: jSt.pendB
            else jSt.pendB
          Inv (D - 1) { mst := mst', nonB2RootKeys := nonB2', bornMkKeys := rk.2, cntA := jSt.cntA, pendB := pendB' } := by
        intro mkKey mst' nonB2'
        have hRec := recordMkKey_spec' jSt.bornMkKeys mkKey hLt hBij
        dsimp only at hRec; rcases hRec with ⟨hIdxLt, hLenLe, hLt', hBij', _, _, _⟩
        have hLenGe : jSt.bornMkKeys.length ≤ (recordMkKey jSt.bornMkKeys mkKey).2.length := by
          unfold recordMkKey; cases jSt.bornMkKeys.find? _ <;> simp
        refine ⟨by dsimp only; split_ifs <;> (try simp only [List.length_cons]) <;> omega, by dsimp only; omega, hLt', hBij', ?_⟩
        intro e he; dsimp only at he; split_ifs at he
        · rcases List.mem_cons.mp he with rfl | he'
          · exact hIdxLt
          · exact lt_of_lt_of_le (hPendLt e he') hLenGe
        · exact lt_of_lt_of_le (hPendLt e he) hLenGe
      unfold evalAuthM5JointRecvSchedule at hr; dsimp only at hr
      cases hM : p.matchedSess? with
      | some s =>
        rw [hM] at hr; dsimp only at hr; cases hSE : p.sameEph
        · rw [hSE] at hr; simp only [Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind] at hr; rcases hr with ⟨_, _, hr⟩
          cases hSp : P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
          | none => rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hKeep _ _ 0 (by omega)
          | some psp => rcases psp with ⟨_, spqrSalt?⟩; rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr
                        exact hRecordInv (.inl (s.sid, p.dhRatchet), effectiveHkdfSaltBytes spqrSalt?) _ _
        · rw [hSE] at hr; simp only [↓reduceIte] at hr
          cases hSp : P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
          | none => rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hKeep _ _ 0 (by omega)
          | some psp => rcases psp with ⟨_, _⟩; rw [hSp] at hr; dsimp only at hr; split_ifs at hr <;>
                        (simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; first | exact hKeep _ _ 0 (by omega) | exact hKeep _ _ 1 (by omega))
      | none =>
        rw [hM] at hr; dsimp only at hr; simp only [MonadAttach.mem_support_bind] at hr
        rcases hr with ⟨⟨drKey, _⟩, _, _, _, hr⟩; cases hU : p.isUncorruptedHonestSender
        · rw [hU] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
          cases hSp : P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
          | none => rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hKeep _ _ 0 (by omega)
          | some psp => rcases psp with ⟨_, _⟩; rw [hSp] at hr; dsimp only at hr; cases hDec : P.aeadDec _ _ _ <;>
                        (rw [hDec] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hKeep _ _ 0 (by omega))
        · rw [hU] at hr; simp only [↓reduceIte] at hr; cases hC : jSt.nonB2RootKeys.contains drKey.rootKey
          · rw [hC] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
            cases hSp : P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
            | none => rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hKeep _ _ 0 (by omega)
            | some psp => rcases psp with ⟨_, spqrSalt?⟩; rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr
                          exact hRecordInv (.inr (drKey.rootKey, p.dhRatchet), effectiveHkdfSaltBytes spqrSalt?) _ _
          · rw [hC] at hr; simp only [↓reduceIte, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hKeep _ _ 0 (by omega)
    cases gq with
    | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
      simp only [isAuthRecvQuery, ↓reduceIte]
      have hD : 0 < D := hPos trivial
      unfold authM5JointStep at hx; dsimp only at hx
      split at hx
      · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx
        exact ⟨by dsimp only; omega, by dsimp only; omega, hLt, hBij, hPendLt⟩
      · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
        rcases hx with ⟨r, hr, rfl⟩; exact hRecvHelper _ hD r hr
    | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
      simp only [isAuthRecvQuery, ↓reduceIte]
      unfold authM5JointStep at hx; dsimp only at hx
      split_ifs at hx
      · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx
        exact ⟨hSum, hBornLen, hLt, hBij, hPendLt⟩
      · rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨p?, _, hx⟩
        cases p? with
        | none =>
          simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx
          exact ⟨hSum, hBornLen, hLt, hBij, hPendLt⟩
        | some _ =>
          simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
          rcases hx with ⟨_, _, rfl⟩
          exact ⟨hSum, hBornLen, hLt, hBij, hPendLt⟩
    | roRootQuery _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
    | roQuery _ | revealDhSecrets =>
      simp only [isAuthRecvQuery, ↓reduceIte]
      unfold authM5JointStep at hx; dsimp only at hx
      simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨_, _, rfl⟩
      exact ⟨hSum, hBornLen, hLt, hBij, hPendLt⟩
  have hRun : ∀ (oa : OracleComp (unifSpec + authSpec S) Bool) (D : Nat),
      OracleComp.IsQueryBoundP oa isAuthRecvQuery D →
      ∀ jSt, Inv D jSt →
        ∀ z ∈ support ((simulateQ
            ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5JointState S) ProbComp) +
              (fun q => StateT.mk (authM5JointStep S P q))) oa).run jSt),
          ∃ D', Inv D' z.2 := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure a =>
      intro D _ jSt hI z hz
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact ⟨D, hI⟩
    | query_bind t mx ih =>
      intro D hD jSt hI z hz
      rw [isQueryBoundP_query_bind_iff] at hD
      rcases t with uq | gq
      · simp only [isAuthRecvQuery, ↓reduceIte] at hD
        rw [simQ_auth_inl, MonadAttach.mem_support_bind] at hz
        rcases hz with ⟨u, _, hz⟩
        exact ih u D (hD.2 u) jSt hI z hz
      · have hPos : isAuthRecvQuery (.inr gq) → 0 < D := fun h =>
          hD.1.elim (fun hn => False.elim (hn h)) id
        rw [simQ_auth_inr, MonadAttach.mem_support_bind] at hz
        rcases hz with ⟨y, hy, hz⟩
        exact ih y.1 (if isAuthRecvQuery (.inr gq) then D - 1 else D) (hD.2 y.1) y.2
          (hStep gq D jSt hI hPos y hy) z hz
  intro jSt hjSt
  unfold runAuthM5JointCounts at hjSt
  simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hjSt
  rcases hjSt with ⟨secb, _, z, hz, rfl⟩
  obtain ⟨D', hSum, hBornLen, _, _, hPendLt⟩ := hRun A.1.run S.N_recv_tot A.2.2.2.1
    (AuthM5JointState.empty S secb)
    ⟨by simp [AuthM5JointState.empty], by simp [AuthM5JointState.empty],
     by simp [AuthM5JointState.empty], by simp [AuthM5JointState.empty],
     by simp [AuthM5JointState.empty]⟩ z hz
  have hAllLt : ∀ e ∈ z.2.pendB, e.1 < S.N_recv_tot := fun e he =>
    lt_of_lt_of_le (hPendLt e he) (by omega)
  rw [sum_countP_eq_length_of_lt S.N_recv_tot z.2.pendB hAllLt]
  omega

/-! ### Branch-B ideal-RF tail bound via `evalOnlineRf` and `runAuthM5JointCounts` -/

/-- Evaluates a sequence of `(macInput, tag8)` forgery checks against a lazy random function. -/
private def evalOnlineRf : List (Bytes × Bytes) → List (Bytes × Bytes) → ProbComp Bool
  | [], _ => pure false
  | (x, tg) :: rest, cache =>
    match cache.find? (fun p => p.1 == x) with
    | some (_, t) => do
      let r ← evalOnlineRf rest cache
      pure ((tg == t.take 8) || r)
    | none => do
      let t ← sampleBytes32
      let r ← evalOnlineRf rest ((x, t) :: cache)
      pure ((tg == t.take 8) || r)

private theorem evalOnlineRf_cons_cache (x t : Bytes) :
    ∀ (L : List (Bytes × Bytes)) (c1 c2 : List (Bytes × Bytes)),
      (∀ k, c1.find? (fun p => p.1 == k) =
        if k == x then some (x, t) else c2.find? (fun p => p.1 == k)) →
      𝒟[evalOnlineRf L c1] =
        𝒟[evalOnlineRf (L.filter (fun e => e.1 != x)) c2 >>= fun r =>
          pure (L.any (fun e => e.1 == x && e.2 == t.take 8) || r)]
  | [], c1, c2, _ => by simp [evalOnlineRf]
  | (x', tg') :: rest, c1, c2, hC => by
    have hEq := hC x'
    conv_lhs => unfold evalOnlineRf
    rw [hEq]
    by_cases hx : x' = x
    · subst hx
      simp only [beq_self_eq_true, ↓reduceIte, bne_self_eq_false, List.filter_cons,
        Bool.false_eq_true, List.any_cons, Bool.true_and]
      have hIH := evalOnlineRf_cons_cache x' t rest c1 c2 hC
      rw [evalDist_bind_eq_of_evalDist_eq hIH, bind_assoc]
      refine OracleComp.evalDist_bind_congr_of_support (β := Bool) (evalOnlineRf (rest.filter (fun e => e.1 != x')) c2) _ _ fun r _ => ?_
      simp only [pure_bind, Bool.or_assoc]
    · have hBeqF : (x' == x) = false := beq_false_of_ne hx
      have hBneT : (x' != x) = true := by simp [bne, hBeqF]
      simp only [hBeqF, Bool.false_eq_true, ↓reduceIte, List.filter_cons, hBneT,
        List.any_cons, Bool.false_and, Bool.false_or]
      cases hF : c2.find? (fun p => p.1 == x') with
      | some p =>
        rcases p with ⟨_, t'⟩; dsimp only
        have hIH := evalOnlineRf_cons_cache x t rest c1 c2 hC
        conv_rhs => unfold evalOnlineRf
        simp only [hF, bind_assoc]
        rw [evalDist_bind_eq_of_evalDist_eq hIH, bind_assoc]
        refine OracleComp.evalDist_bind_congr_of_support (β := Bool) (evalOnlineRf (rest.filter (fun e => e.1 != x)) c2) _ _ fun r _ => ?_
        simp only [pure_bind, Bool.or_left_comm]
      | none =>
        conv_rhs => unfold evalOnlineRf
        simp only [hF, bind_assoc]
        refine OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun t' _ => ?_
        have hC' : ∀ k, ((x', t') :: c1).find? (fun p => p.1 == k) =
            if k == x then some (x, t) else ((x', t') :: c2).find? (fun p => p.1 == k) := by
          intro k
          simp only [List.find?_cons]
          by_cases hk : k = x'
          · subst hk; simp [hBeqF]
          · have hNe1 : (x' == k) = false := beq_false_of_ne (Ne.symm hk)
            simp only [hNe1]; exact hC k
        have hIH := evalOnlineRf_cons_cache x t rest ((x', t') :: c1) ((x', t') :: c2) hC'
        rw [evalDist_bind_eq_of_evalDist_eq hIH, bind_assoc]
        refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun r _ => ?_
        simp only [pure_bind, Bool.or_left_comm]

private theorem probExpect_any_hit_le (x : Bytes) :
    ∀ L : List (Bytes × Bytes),
      probExpect sampleBytes32 (fun t => hdInd (L.any (fun e => e.1 == x && e.2 == t.take 8))) ≤
        (L.countP (fun e => e.1 == x) : ℝ≥0∞) * hdEps
  | [] => by simp [hdInd]
  | (x', tg') :: rest => by
    have ih := probExpect_any_hit_le x rest
    have hHead : probExpect sampleBytes32
        (fun t => if (x' == x) = true then (if t.take 8 = tg' then 1 else 0) else 0) ≤
        (if (x' == x) = true then 1 else 0) * hdEps := by
      by_cases hc : (x' == x) = true
      · simp only [hc, ↓reduceIte, one_mul]; exact hd_tag_bound tg'
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, zero_mul]; exact le_of_eq (probExpect_const _ 0)
    calc probExpect sampleBytes32 (fun t => hdInd (((x', tg') :: rest).any (fun e => e.1 == x && e.2 == t.take 8)))
        ≤ probExpect sampleBytes32 (fun t =>
            (if (x' == x) = true then (if t.take 8 = tg' then 1 else 0) else 0) +
            hdInd (rest.any (fun e => e.1 == x && e.2 == t.take 8))) := by
          apply hd_probExpect_mono; intro t
          simp only [List.any_cons]
          generalize rest.any (fun e => e.1 == x && e.2 == t.take 8) = c
          have hb : (tg' == t.take 8) = decide (t.take 8 = tg') := by
            by_cases h : t.take 8 = tg'
            · rw [h]; simp
            · have h' : ¬ tg' = t.take 8 := fun h'' => h h''.symm
              simp [h, h']
          rw [hb]
          generalize (x' == x) = a
          by_cases h2 : t.take 8 = tg' <;> cases a <;> cases c <;> simp [hdInd, h2]
      _ = _ := hd_probExpect_add _ _ _
      _ ≤ (if (x' == x) = true then 1 else 0) * hdEps + (rest.countP (fun e => e.1 == x) : ℝ≥0∞) * hdEps :=
          add_le_add hHead ih
      _ = _ := by
          simp only [List.countP_cons]; push_cast
          split_ifs <;> simp [add_mul, add_comm]

private theorem length_filter_bne_add_countP (x : Bytes) :
    ∀ L : List (Bytes × Bytes),
      (L.filter (fun e => e.1 != x)).length + L.countP (fun e => e.1 == x) = L.length
  | [] => rfl
  | (x', tg') :: rest => by
    have ih := length_filter_bne_add_countP x rest
    simp only [List.filter_cons, List.countP_cons, List.length_cons]
    cases h : (x' == x)
    · have hB : (x' != x) = true := by simp [bne, h]
      simp only [hB, ↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
    · have hB : (x' != x) = false := by simp [bne, h]
      simp only [hB, Bool.false_eq_true, ↓reduceIte]; omega

private theorem prob_evalOnlineRf_le :
    ∀ (n : Nat) (L : List (Bytes × Bytes)), L.length ≤ n →
      𝒟[evalOnlineRf L []] {true} ≤ (L.length : ℝ≥0∞) * hdEps
  | 0, [], _ => by simp [evalOnlineRf]
  | 0, _ :: _, h => by simp at h
  | n + 1, [], _ => by simp [evalOnlineRf]
  | n + 1, (x, tg) :: rest, hLen => by
    have hRestLen : (rest.filter (fun e => e.1 != x)).length ≤ n := by
      have := List.length_filter_le (fun e : Bytes × Bytes => e.1 != x) rest
      simp only [List.length_cons] at hLen; omega
    have hDist : 𝒟[evalOnlineRf ((x, tg) :: rest) []] =
        𝒟[sampleBytes32 >>= fun t =>
          evalOnlineRf (rest.filter (fun e => e.1 != x)) [] >>= fun r =>
            pure ((((x, tg) :: rest).any (fun e => e.1 == x && e.2 == t.take 8)) || r)] := by
      conv_lhs => unfold evalOnlineRf
      simp only [List.find?_nil]
      refine OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun t _ => ?_
      have hC := evalOnlineRf_cons_cache x t rest [(x, t)] [] (fun k => by
        simp only [List.find?_cons, List.find?_nil]
        by_cases hk : k = x
        · subst hk; simp
        · have h1 : (x == k) = false := beq_false_of_ne (Ne.symm hk)
          have h2 : (k == x) = false := beq_false_of_ne hk
          simp [h1, h2])
      rw [evalDist_bind_eq_of_evalDist_eq hC, bind_assoc]
      refine OracleComp.evalDist_bind_congr_of_support (β := Bool) (evalOnlineRf (rest.filter (fun e => e.1 != x)) []) _ _ fun r _ => ?_
      simp only [pure_bind, List.any_cons, beq_self_eq_true, Bool.true_and, Bool.or_assoc]
    rw [hDist]
    have hExp : ∀ (mx : ProbComp Bool), 𝒟[mx] {true} = probExpect mx hdInd := fun mx => by
      conv_lhs => rw [← bind_pure mx]
      rw [evalDist_bind_true_eq_probExpect_gen]
      congr 1; funext b; cases b <;> simp [hdInd]
    rw [hExp]
    simp only [probExpect_bind, probExpect_pure]
    calc probExpect sampleBytes32 (fun t =>
            probExpect (evalOnlineRf (rest.filter (fun e => e.1 != x)) [])
              (fun r => hdInd (((x, tg) :: rest).any (fun e => e.1 == x && e.2 == t.take 8) || r)))
        ≤ probExpect sampleBytes32 (fun t =>
            hdInd (((x, tg) :: rest).any (fun e => e.1 == x && e.2 == t.take 8)) +
            probExpect (evalOnlineRf (rest.filter (fun e => e.1 != x)) []) hdInd) := by
          apply hd_probExpect_mono; intro t
          calc _ ≤ probExpect (evalOnlineRf (rest.filter (fun e => e.1 != x)) [])
                (fun r => hdInd (((x, tg) :: rest).any (fun e => e.1 == x && e.2 == t.take 8)) + hdInd r) :=
                hd_probExpect_mono _ _ _ (fun r => hdInd_or_le _ _)
            _ = _ := hd_probExpect_const_add _ _ _
      _ = _ := hd_probExpect_add _ _ _
      _ ≤ (((x, tg) :: rest).countP (fun e => e.1 == x) : ℝ≥0∞) * hdEps +
            ((rest.filter (fun e => e.1 != x)).length : ℝ≥0∞) * hdEps := by
          rw [probExpect_const]
          exact add_le_add (probExpect_any_hit_le x ((x, tg) :: rest))
            (by rw [← hExp]; exact prob_evalOnlineRf_le n _ hRestLen)
      _ = (((x, tg) :: rest).length : ℝ≥0∞) * hdEps := by
          rw [← add_mul]
          congr 1
          have hCnt := length_filter_bne_add_countP x rest
          simp only [List.countP_cons, beq_self_eq_true, ↓reduceIte, List.length_cons]
          norm_cast; omega

private theorem authM5JointStep_pendB_append {S : Setup} (P : Primitives) (q : AuthQuery S)
    (jSt : AuthM5JointState S) (l : List (Nat × Bytes × Bytes)) :
    authM5JointStep S P q { jSt with pendB := l } =
      (fun x => (x.1, { x.2 with pendB := x.2.pendB ++ l })) <$>
        authM5JointStep S P q { jSt with pendB := [] } := by
  have hRecv : ∀ (p : PreparedAuthM5Recv S),
      evalAuthM5JointRecvSchedule P { jSt with pendB := l } p =
        (fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2 ++ l)) <$>
          evalAuthM5JointRecvSchedule P { jSt with pendB := [] } p := by
    intro p
    unfold evalAuthM5JointRecvSchedule; dsimp only
    cases p.matchedSess? with
    | some s =>
      dsimp only; cases p.sameEph
      · simp only [Bool.false_eq_true, ↓reduceIte, map_bind]
        refine bind_congr fun _ => ?_
        cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
        | none => simp
        | some sp => rcases sp with ⟨_, _⟩; dsimp only; split_ifs <;> simp
      · simp only [↓reduceIte]
        cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
        | none => simp
        | some sp => rcases sp with ⟨_, _⟩; dsimp only; split_ifs <;> simp
    | none =>
      simp only [map_bind]
      refine bind_congr fun ⟨drKey, _⟩ => bind_congr fun _ => ?_
      cases p.isUncorruptedHonestSender
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
        | none => simp
        | some sp => rcases sp with ⟨_, _⟩; dsimp only; cases P.aeadDec _ _ _ <;> simp
      · simp only [↓reduceIte]
        cases jSt.nonB2RootKeys.contains drKey.rootKey
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
          | none => simp
          | some sp => rcases sp with ⟨_, _⟩; dsimp only; split_ifs <;> simp
        · simp
  unfold authM5JointStep
  cases q with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
    dsimp only; split_ifs
    · simp
    · simp only [map_bind]
      refine bind_congr fun p? => ?_
      cases p? with | none => simp | some _ => simp
  | recvOPK k j o msg =>
    dsimp only
    cases prepareAuthM5RecvOPKPure false P k j o msg jSt.mst with
    | none => simp
    | some p => dsimp only; rw [hRecv p, bind_map_left, map_bind]; refine bind_congr fun _ => by simp
  | recvNoOPK k j l' msg =>
    dsimp only
    cases prepareAuthM5RecvNoOPKPure false P k j l' msg jSt.mst with
    | none => simp
    | some p => dsimp only; rw [hRecv p, bind_map_left, map_bind]; refine bind_congr fun _ => by simp
  | roRootQuery _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | revealDhSecrets =>
    dsimp only; simp

private theorem simulateQ_joint_pendB_append {S : Setup} (P : Primitives) {α : Type}
    (oa : OracleComp (unifSpec + authSpec S) α) (jSt : AuthM5JointState S)
    (l : List (Nat × Bytes × Bytes)) :
    let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5JointState S) ProbComp) +
      (fun q => StateT.mk (authM5JointStep S P q))
    (simulateQ impl oa).run { jSt with pendB := l } =
      (fun y => (y.1, { y.2 with pendB := y.2.pendB ++ l })) <$>
        (simulateQ impl oa).run { jSt with pendB := [] } := by
  intro impl
  induction oa using OracleComp.inductionOn generalizing jSt l with
  | pure a => simp [simulateQ_pure, StateT.run_pure]
  | query_bind t mx ih =>
    rcases t with uq | gq
    · dsimp only [impl]
      rw [simQ_auth_inl, simQ_auth_inl, map_bind]
      exact bind_congr fun u => ih u jSt l
    · dsimp only [impl]
      rw [simQ_auth_inr, simQ_auth_inr]
      rw [authM5JointStep_pendB_append P gq jSt l, bind_map_left, map_bind]
      refine bind_congr fun y => ?_
      have h1 := ih y.1 y.2 (y.2.pendB ++ l)
      have h2 := ih y.1 y.2 y.2.pendB
      rw [h1, h2]
      simp only [Functor.map_map, List.append_assoc]

private structure JointBRel {S : Setup} (P : Primitives) (j_mk : Nat)
    (bSt : AuthM5PrfBState S) (jSt : AuthM5JointState S) : Prop where
  mst_eq      : bSt.mst = cacheAuthAdvKeysM5 P jSt.mst
  nonB2_eq    : bSt.nonB2RootKeys = jSt.nonB2RootKeys
  born_eq     : bSt.bornMkKeys = jSt.bornMkKeys.map Prod.fst
  tk_eq       : bSt.targetMkKey? = (jSt.bornMkKeys.find? (fun p => p.2 == j_mk)).map Prod.fst
  born_lt     : ∀ p ∈ jSt.bornMkKeys, p.2 < jSt.bornMkKeys.length
  born_bij    : ∀ k1 i1 k2 i2, (k1, i1) ∈ jSt.bornMkKeys → (k2, i2) ∈ jSt.bornMkKeys → (k1 = k2 ↔ i1 = i2)
  valid       : ValidAuthM5 S P jSt.mst

private theorem evalDist_prfHmacBExp_false_eq_joint (S : Setup) (P : Primitives)
    (A : AuthAdversary S) (j_mk : Nat) :
    𝒟[prfHmacBExp false S P j_mk A] =
      𝒟[runAuthM5JointCounts S P A >>= fun jSt =>
        evalOnlineRf ((jSt.pendB.filter (fun e => e.1 == j_mk)).reverse.map Prod.snd) []] := by
  unfold prfHmacBExp prfHmacBArm runAuthM5JointCounts
  have hDropK : ∀ k : Bytes,
      𝒟[(simulateQ (prfFullImpl P false k)
        (prfHmacUnif ($ᵗ Bool) >>= fun secb =>
          runWithChalStepM5 (prfHmacBStep S j_mk) A.run (AuthM5PrfBState.empty S secb) >>= fun res =>
            pure res.2.forgedMk)).run [] >>= fun z => pure z.1] =
      𝒟[($ᵗ Bool) >>= fun secb =>
        (simulateQ
          ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5JointState S) ProbComp) +
            (fun q => StateT.mk (authM5JointStep S P q))) A.run).run (AuthM5JointState.empty S secb) >>= fun y =>
          evalOnlineRf ((y.2.pendB.filter (fun e => e.1 == j_mk)).reverse.map Prod.snd) []] := by
    intro k
    rw [simulateQ_bind, StateT.run_bind, sim_prfFull_unif', bind_map_left, bind_assoc]
    refine OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool) _ _ fun secb _ => ?_
    rw [simulateQ_bind, StateT.run_bind, prfFullImpl,
      simulateQ_runWithChalStepM5 P (prfEvalImpl P false k) (prfHmacBStep S j_mk) A.run
        (AuthM5PrfBState.empty S secb) []]
    simp only [bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure]
    let fullB : QueryImpl (unifSpec + authSpec S) (StateT (AuthM5PrfBState S × List (Bytes × Bytes)) ProbComp) :=
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5PrfBState S × List (Bytes × Bytes)) ProbComp) +
      (fun gq => StateT.mk fun s =>
        (simulateQ (prfFullImpl P false k) (prfHmacBStep S j_mk gq s.1)).run s.2 >>= fun z =>
          pure (z.1.1, (z.1.2, z.2)))
    let fullJ : QueryImpl (unifSpec + authSpec S) (StateT (AuthM5JointState S) ProbComp) :=
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5JointState S) ProbComp) +
      (fun gq => StateT.mk (authM5JointStep S P gq))
    have hMain : ∀ {α : Type} (oa : OracleComp (unifSpec + authSpec S) α)
        (bSt : AuthM5PrfBState S) (cache : List (Bytes × Bytes)) (jSt : AuthM5JointState S),
        JointBRel P j_mk bSt jSt → jSt.pendB = [] →
        𝒟[(simulateQ fullB oa).run (bSt, cache) >>= fun x => pure x.2.1.forgedMk] =
        𝒟[(simulateQ fullJ oa).run jSt >>= fun y =>
          evalOnlineRf ((y.2.pendB.filter (fun e => e.1 == j_mk)).reverse.map Prod.snd) cache >>= fun r =>
            pure (bSt.forgedMk || r)] := by
      intro α oa
      induction oa using OracleComp.inductionOn with
      | pure a =>
        intro bSt cache jSt _ hEmpty
        simp [simulateQ_pure, StateT.run_pure, hEmpty, evalOnlineRf]
      | query_bind t mx ih =>
        intro bSt cache jSt hR hEmpty
        rcases t with uq | gq
        · dsimp only [fullB, fullJ]
          rw [simQ_auth_inl, simQ_auth_inl, bind_assoc, bind_assoc]
          exact OracleComp.evalDist_bind_congr_of_support ($ᵗ Fin (uq + 1)) _ _ fun u _ =>
            ih u bSt cache jSt hR hEmpty
        · dsimp only [fullB, fullJ]
          rw [simQ_auth_inr, simQ_auth_inr]
          simp only [bind_assoc, pure_bind]
          conv_lhs => rw [← bind_assoc]
          have hSend : ∀ (sid : SessionId S) (hSid : IsSendSessionId S sid)
              (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes),
              𝒟[((simulateQ (prfFullImpl P false k)
                  (embedPrim (prepareAuthM5SendPrim false false S sid u bundle m0 m1 bSt.mst) >>= fun p? =>
                    match p? with
                    | none => pure (.noneResp, bSt)
                    | some p =>
                      embedPrim (finishUnifSendPrim p bSt.mst bSt.nonB2RootKeys) >>= fun (resp, mst', nonB2') =>
                      pure (resp, { bSt with mst := mst', nonB2RootKeys := nonB2' }))).run cache >>= fun z =>
                    (simulateQ fullB (mx z.1.1)).run (z.1.2, z.2)) >>= fun x => pure x.2.1.forgedMk] =
              𝒟[(prepareAuthM5SendPure false false P sid u bundle m0 m1 jSt.mst >>= fun p? =>
                  match p? with
                  | none => pure (.noneResp, jSt)
                  | some p =>
                    finishUnifSendPure P p jSt.mst jSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
                    pure (resp, { jSt with mst := mst', nonB2RootKeys := nonB2' })) >>= fun x =>
                  (simulateQ fullJ (mx x.1)).run x.2 >>= fun y =>
                    evalOnlineRf ((y.2.pendB.filter (fun e => e.1 == j_mk)).reverse.map Prod.snd) cache >>= fun r =>
                      pure (bSt.forgedMk || r)] := by
            intro sid hSid u bundle m0 m1
            rw [simulateQ_bind, StateT.run_bind, sim_prfFull_embedPrim', hR.mst_eq,
              simulateQ_prepareAuthM5SendPrim false false S P sid u bundle m0 m1 (cacheAuthAdvKeysM5 P jSt.mst)
                (validAuthM5_cacheAuthAdvKeysM5 P jSt.mst hR.valid) (validAdvKeysPow8_cacheAuthAdvKeysM5 P jSt.mst),
              prepareAuthM5SendPure_cache, bind_map_left]
            simp only [bind_assoc]
            refine OracleComp.evalDist_bind_congr_of_support (β := Bool)
              (prepareAuthM5SendPure false false P sid u bundle m0 m1 jSt.mst) _ _ fun p? hp? => ?_
            cases p? with
            | none =>
              simp only [simulateQ_pure, StateT.run_pure, pure_bind]
              exact ih .noneResp bSt cache jSt hR hEmpty
            | some p =>
              have ⟨hPSid, hNotUsed⟩ := prepareAuthM5SendPure_notUsed false false P sid u bundle m0 m1 jSt.mst hp?
              rw [simulateQ_bind, StateT.run_bind, sim_prfFull_embedPrim',
                simulateQ_finishUnifSendPrim, hR.nonB2_eq, finishUnifSendPure_cache,
                bind_map_left, bind_map_left]
              simp only [bind_assoc]
              refine OracleComp.evalDist_bind_congr_of_support (β := Bool)
                (finishUnifSendPure P p jSt.mst jSt.nonB2RootKeys) _ _ fun x hx => ?_
              simp only [simulateQ_pure, StateT.run_pure, pure_bind, Prod.map]
              have hVx := finishUnifSendPure_valid P p jSt.mst jSt.nonB2RootKeys hR.valid (hPSid ▸ hSid) (hPSid ▸ hNotUsed) x hx
              exact ih x.1 { bSt with mst := cacheAuthAdvKeysM5 P x.2.1, nonB2RootKeys := x.2.2 } cache
                { jSt with mst := x.2.1, nonB2RootKeys := x.2.2 }
                ⟨rfl, rfl, hR.born_eq, hR.tk_eq, hR.born_lt, hR.born_bij, hVx⟩ hEmpty
          have hRecv : ∀ (p : PreparedAuthM5Recv S)
              (hTagV : ∀ res, ValidAuthM5 S P (p.tag.finishPure false P res).2)
              (hTagBase : p.tag.hstDec.base = jSt.mst.hyb.base),
              let pC : PreparedAuthM5Recv S :=
                { p with hstDec := cacheAuthAdvKeysHyb P p.hstDec,
                         tag := p.tag.mapHst (cacheAuthAdvKeysHyb P) }
              𝒟[((simulateQ (prfFullImpl P false k)
                  (evalAuthM5PrfBRecvSchedulePrim j_mk bSt pC >>= fun (schedRes, nonB2', bornMk', tk', fMk) =>
                    embedPrim (pC.tag.finishPrim false schedRes) >>= fun (resp, mst') =>
                    pure (resp, {
                      mst := mst', nonB2RootKeys := nonB2', bornMkKeys := bornMk',
                      targetMkKey? := tk', forgedMk := bSt.forgedMk || fMk }))).run cache >>= fun z =>
                    (simulateQ fullB (mx z.1.1)).run (z.1.2, z.2)) >>= fun x => pure x.2.1.forgedMk] =
              𝒟[(evalAuthM5JointRecvSchedule P jSt p >>= fun (schedRes, nonB2', bornMk', cntA', pendB') =>
                  let (resp, mst') := p.tag.finishPure false P schedRes
                  pure (resp, {
                    mst := mst', nonB2RootKeys := nonB2', bornMkKeys := bornMk',
                    cntA := cntA', pendB := pendB' })) >>= fun x =>
                  (simulateQ fullJ (mx x.1)).run x.2 >>= fun y =>
                    evalOnlineRf ((y.2.pendB.filter (fun e => e.1 == j_mk)).reverse.map Prod.snd) cache >>= fun r =>
                      pure (bSt.forgedMk || r)] := by
            intro p hTagV hTagBase
            dsimp only
            have hTagLen := authM5RecvTag_mapHst_lengths (cacheAuthAdvKeysHyb P) (fun _ => ⟨rfl, rfl,
                rfl⟩) p.tag hTagBase hR.valid
            have hFinNoPend : ∀ (res : AuthM5RecvScheduleRes S) (nonB2' : List Bytes)
                (bornMk' : List (MkKey S × Nat)) (cntA' : Nat)
                (hLt' : ∀ q ∈ bornMk', q.2 < bornMk'.length)
                (hBij' : ∀ k1 i1 k2 i2, (k1, i1) ∈ bornMk' → (k2, i2) ∈ bornMk' → (k1 = k2 ↔ i1 = i2)),
                𝒟[(simulateQ (prfFullImpl P false k)
                    (embedPrim ((p.tag.mapHst (cacheAuthAdvKeysHyb P)).finishPrim false res))).run cache >>= fun x =>
                    (simulateQ fullB (mx x.1.1)).run
                      ({ mst := x.1.2, nonB2RootKeys := nonB2', bornMkKeys := bornMk'.map Prod.fst,
                         targetMkKey? := (bornMk'.find? (fun q => q.2 == j_mk)).map Prod.fst,
                         forgedMk := bSt.forgedMk || false }, x.2) >>= fun x => pure x.2.1.forgedMk] =
                𝒟[(simulateQ fullJ (mx (p.tag.finishPure false P res).1)).run
                    { mst := (p.tag.finishPure false P res).2, nonB2RootKeys := nonB2',
                      bornMkKeys := bornMk', cntA := cntA', pendB := jSt.pendB } >>= fun y =>
                    evalOnlineRf ((y.2.pendB.filter (fun e => e.1 == j_mk)).reverse.map Prod.snd) cache >>= fun r =>
                      pure (bSt.forgedMk || r)] := by
              intro res nonB2' bornMk' cntA' hLt' hBij'
              rw [sim_prfFull_embedPrim',
                simulateQ_authM5RecvTag_finishPrim false P _ res hTagLen.1 hTagLen.2.1 hTagLen.2.2,
                authM5RecvTag_finishPure_cacheHyb false P p.tag res, map_pure, pure_bind, Bool.or_false]
              exact ih (p.tag.finishPure false P res).1
                { mst := cacheAuthAdvKeysM5 P (p.tag.finishPure false P res).2,
                  nonB2RootKeys := nonB2', bornMkKeys := bornMk'.map Prod.fst,
                  targetMkKey? := (bornMk'.find? (fun q => q.2 == j_mk)).map Prod.fst,
                  forgedMk := bSt.forgedMk } cache
                { mst := (p.tag.finishPure false P res).2, nonB2RootKeys := nonB2',
                  bornMkKeys := bornMk', cntA := cntA', pendB := jSt.pendB }
                ⟨rfl, rfl, rfl, rfl, hLt', hBij', hTagV res⟩ hEmpty
            have hFinMk : ∀ (res : AuthM5RecvScheduleRes S) (mkKey : MkKey S),
                let (mkIdx, bornMk') := recordMkKey jSt.bornMkKeys mkKey
                let pendB' :=
                  if 24 ≤ p.msg.aeadCt.length then
                    (mkIdx, aeadMacInput p.ad (etmBody p.msg.aeadCt), etmTag p.msg.aeadCt) :: jSt.pendB
                  else jSt.pendB
                𝒟[((simulateQ (prfFullImpl P false k)
                    (evalMkBirthTagChal j_mk (jSt.bornMkKeys.map Prod.fst)
                        ((jSt.bornMkKeys.find? (fun q => q.2 == j_mk)).map Prod.fst) mkKey p.ad p.msg.aeadCt >>=
                      fun (bm', tk', fMk) =>
                        embedPrim ((p.tag.mapHst (cacheAuthAdvKeysHyb P)).finishPrim false res) >>= fun (resp, mst') =>
                        pure (resp, {
                          mst := mst', nonB2RootKeys := jSt.nonB2RootKeys, bornMkKeys := bm',
                          targetMkKey? := tk', forgedMk := bSt.forgedMk || fMk }))).run cache >>= fun z =>
                      (simulateQ fullB (mx z.1.1)).run (z.1.2, z.2)) >>= fun x => pure x.2.1.forgedMk] =
                𝒟[(simulateQ fullJ (mx (p.tag.finishPure false P res).1)).run
                    { mst := (p.tag.finishPure false P res).2, nonB2RootKeys := jSt.nonB2RootKeys,
                      bornMkKeys := bornMk', cntA := jSt.cntA, pendB := pendB' } >>= fun y =>
                    evalOnlineRf ((y.2.pendB.filter (fun e => e.1 == j_mk)).reverse.map Prod.snd) cache >>= fun r =>
                      pure (bSt.forgedMk || r)] := by
              intro res mkKey
              dsimp only
              have hRec := recordMkKey_spec' jSt.bornMkKeys mkKey hR.born_lt hR.born_bij
              dsimp only at hRec
              rcases hRec with ⟨_, _, hLt', hBij', hMapEq, hTkEq, hIdxEq⟩
              set rMk := recordMkKey jSt.bornMkKeys mkKey
              set jSt0 : AuthM5JointState S :=
                { mst := (p.tag.finishPure false P res).2, nonB2RootKeys := jSt.nonB2RootKeys,
                  bornMkKeys := rMk.2, cntA := jSt.cntA, pendB := [] }
              have hEvalAt : ∀ (hit : Bool),
                  hit = (rMk.1 == j_mk) →
                  𝒟[((simulateQ (prfFullImpl P false k)
                      ((if hit then
                          if 24 ≤ p.msg.aeadCt.length then
                            prfHmacEvalQ (aeadMacInput p.ad (etmBody p.msg.aeadCt)) >>= fun tag =>
                            pure (rMk.2.map Prod.fst, (rMk.2.find? (fun q => q.2 == j_mk)).map Prod.fst, etmTag p.msg.aeadCt == tag.take 8)
                          else pure (rMk.2.map Prod.fst, (rMk.2.find? (fun q => q.2 == j_mk)).map Prod.fst, false)
                        else pure (rMk.2.map Prod.fst, (rMk.2.find? (fun q => q.2 == j_mk)).map Prod.fst, false)) >>=
                        fun (bm', tk', fMk) =>
                          embedPrim ((p.tag.mapHst (cacheAuthAdvKeysHyb P)).finishPrim false res) >>= fun (resp, mst') =>
                          pure (resp, {
                            mst := mst', nonB2RootKeys := jSt.nonB2RootKeys, bornMkKeys := bm',
                            targetMkKey? := tk', forgedMk := bSt.forgedMk || fMk }))).run cache >>= fun z =>
                      (simulateQ fullB (mx z.1.1)).run (z.1.2, z.2)) >>= fun x => pure x.2.1.forgedMk] =
                  𝒟[(simulateQ fullJ (mx (p.tag.finishPure false P res).1)).run
                      { jSt0 with pendB := if 24 ≤ p.msg.aeadCt.length then
                          [(rMk.1, aeadMacInput p.ad (etmBody p.msg.aeadCt), etmTag p.msg.aeadCt)] else [] } >>= fun y =>
                      evalOnlineRf ((y.2.pendB.filter (fun e => e.1 == j_mk)).reverse.map Prod.snd) cache >>= fun r =>
                        pure (bSt.forgedMk || r)] := by
                intro hit hHit
                by_cases hLen : 24 ≤ p.msg.aeadCt.length
                · simp only [hLen, ↓reduceIte]
                  rw [simulateQ_joint_pendB_append P (mx (p.tag.finishPure false P res).1) jSt0
                    [(rMk.1, aeadMacInput p.ad (etmBody p.msg.aeadCt), etmTag p.msg.aeadCt)],
                    bind_map_left]
                  cases hH : hit
                  · rw [hH] at hHit
                    have hIdxF : (rMk.1 == j_mk) = false := hHit.symm
                    simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind,
                      simulateQ_pure, StateT.run_pure, pure_bind, sim_prfFull_embedPrim',
                      simulateQ_authM5RecvTag_finishPrim false P _ res hTagLen.1 hTagLen.2.1 hTagLen.2.2,
                      authM5RecvTag_finishPure_cacheHyb false P p.tag res, map_pure, Bool.or_false]
                    have hFilt : ∀ l : List (Nat × Bytes × Bytes),
                        ((l ++ [(rMk.1, aeadMacInput p.ad (etmBody p.msg.aeadCt), etmTag p.msg.aeadCt)]).filter
                          (fun e => e.1 == j_mk)) = l.filter (fun e => e.1 == j_mk) := fun l => by
                      simp [List.filter_append, hIdxF]
                    simp_rw [hFilt]
                    exact ih (p.tag.finishPure false P res).1
                      { mst := cacheAuthAdvKeysM5 P (p.tag.finishPure false P res).2,
                        nonB2RootKeys := jSt.nonB2RootKeys,
                        bornMkKeys := rMk.2.map Prod.fst,
                        targetMkKey? := (rMk.2.find? (fun q => q.2 == j_mk)).map Prod.fst,
                        forgedMk := bSt.forgedMk } cache jSt0
                      ⟨rfl, rfl, rfl, rfl, hLt', hBij', hTagV res⟩ rfl
                  · rw [hH] at hHit
                    have hIdxT : (rMk.1 == j_mk) = true := hHit.symm
                    set xMac := aeadMacInput p.ad (etmBody p.msg.aeadCt)
                    set tg8 := etmTag p.msg.aeadCt
                    have hFilt : ∀ l : List (Nat × Bytes × Bytes),
                        (((l ++ [(rMk.1, xMac, tg8)]).filter (fun e => e.1 == j_mk)).reverse.map Prod.snd) =
                          (xMac, tg8) :: ((l.filter (fun e => e.1 == j_mk)).reverse.map Prod.snd) := fun l => by
                      simp [List.filter_append, hIdxT]
                    simp_rw [hFilt]
                    simp only [↓reduceIte, simulateQ_bind, StateT.run_bind, sim_prfFull_evalQ_false, bind_assoc]
                    cases hF : cache.find? (fun (m, _) => m == xMac) with
                    | some cp =>
                      rcases cp with ⟨_, t⟩; dsimp only
                      simp only [pure_bind, simulateQ_pure, StateT.run_pure, sim_prfFull_embedPrim',
                        simulateQ_authM5RecvTag_finishPrim false P _ res hTagLen.1 hTagLen.2.1 hTagLen.2.2,
                        authM5RecvTag_finishPure_cacheHyb false P p.tag res, map_pure, Prod.map, id_eq]
                      rw [ih (p.tag.finishPure false P res).1
                        { mst := cacheAuthAdvKeysM5 P (p.tag.finishPure false P res).2,
                          nonB2RootKeys := jSt.nonB2RootKeys,
                          bornMkKeys := rMk.2.map Prod.fst,
                          targetMkKey? := (rMk.2.find? (fun q => q.2 == j_mk)).map Prod.fst,
                          forgedMk := bSt.forgedMk || (tg8 == t.take 8) } cache jSt0
                        ⟨rfl, rfl, rfl, rfl, hLt', hBij', hTagV res⟩ rfl]
                      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun y _ => ?_
                      simp only [evalOnlineRf, hF, bind_assoc]
                      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun r _ => ?_
                      simp only [pure_bind, Bool.or_assoc]
                    | none =>
                      simp only [bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure,
                        sim_prfFull_embedPrim',
                        simulateQ_authM5RecvTag_finishPrim false P _ res hTagLen.1 hTagLen.2.1 hTagLen.2.2,
                        authM5RecvTag_finishPure_cacheHyb false P p.tag res, map_pure, Prod.map, id_eq]
                      have hEachT : ∀ t : Bytes,
                          𝒟[(simulateQ fullB (mx (p.tag.finishPure false P res).1)).run
                              ({ mst := cacheAuthAdvKeysM5 P (p.tag.finishPure false P res).2,
                                 nonB2RootKeys := jSt.nonB2RootKeys,
                                 bornMkKeys := rMk.2.map Prod.fst,
                                 targetMkKey? := (rMk.2.find? (fun q => q.2 == j_mk)).map Prod.fst,
                                 forgedMk := bSt.forgedMk || (tg8 == t.take 8) }, (xMac, t) :: cache) >>=
                              fun x => pure x.2.1.forgedMk] =
                          𝒟[(simulateQ fullJ (mx (p.tag.finishPure false P res).1)).run jSt0 >>= fun y =>
                              evalOnlineRf ((y.2.pendB.filter (fun e => e.1 == j_mk)).reverse.map Prod.snd) ((xMac, t) :: cache) >>= fun r =>
                                pure ((bSt.forgedMk || (tg8 == t.take 8)) || r)] := fun t =>
                        ih (p.tag.finishPure false P res).1
                          { mst := cacheAuthAdvKeysM5 P (p.tag.finishPure false P res).2,
                            nonB2RootKeys := jSt.nonB2RootKeys,
                            bornMkKeys := rMk.2.map Prod.fst,
                            targetMkKey? := (rMk.2.find? (fun q => q.2 == j_mk)).map Prod.fst,
                            forgedMk := bSt.forgedMk || (tg8 == t.take 8) } ((xMac, t) :: cache) jSt0
                          ⟨rfl, rfl, rfl, rfl, hLt', hBij', hTagV res⟩ rfl
                      rw [OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ (fun t _ => hEachT t),
                        OracleComp.evalDist_bind_bind_swap sampleBytes32]
                      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun y _ => ?_
                      simp only [evalOnlineRf, hF, bind_assoc]
                      refine OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun t _ => ?_
                      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun r _ => ?_
                      simp only [pure_bind, Bool.or_assoc]
                · simp only [hLen, ↓reduceIte, ite_self, simulateQ_bind, StateT.run_bind,
                    simulateQ_pure, StateT.run_pure, pure_bind, sim_prfFull_embedPrim',
                    simulateQ_authM5RecvTag_finishPrim false P _ res hTagLen.1 hTagLen.2.1 hTagLen.2.2,
                    authM5RecvTag_finishPure_cacheHyb false P p.tag res, map_pure, Bool.or_false]
                  exact ih (p.tag.finishPure false P res).1
                    { mst := cacheAuthAdvKeysM5 P (p.tag.finishPure false P res).2,
                      nonB2RootKeys := jSt.nonB2RootKeys,
                      bornMkKeys := rMk.2.map Prod.fst,
                      targetMkKey? := (rMk.2.find? (fun q => q.2 == j_mk)).map Prod.fst,
                      forgedMk := bSt.forgedMk } cache jSt0
                    ⟨rfl, rfl, rfl, rfl, hLt', hBij', hTagV res⟩ rfl
              have hStepEq : evalMkBirthTagChal j_mk (jSt.bornMkKeys.map Prod.fst)
                  ((jSt.bornMkKeys.find? (fun q => q.2 == j_mk)).map Prod.fst) mkKey p.ad p.msg.aeadCt =
                  (if (rMk.1 == j_mk) then
                    if 24 ≤ p.msg.aeadCt.length then
                      prfHmacEvalQ (aeadMacInput p.ad (etmBody p.msg.aeadCt)) >>= fun tag =>
                      pure (rMk.2.map Prod.fst, (rMk.2.find? (fun q => q.2 == j_mk)).map Prod.fst, etmTag p.msg.aeadCt == tag.take 8)
                    else pure (rMk.2.map Prod.fst, (rMk.2.find? (fun q => q.2 == j_mk)).map Prod.fst, false)
                  else pure (rMk.2.map Prod.fst, (rMk.2.find? (fun q => q.2 == j_mk)).map Prod.fst, false)) := by
                unfold evalMkBirthTagChal
                have hLenMap : (jSt.bornMkKeys.map Prod.fst).length = jSt.bornMkKeys.length := List.length_map ..
                rw [hLenMap]
                have hIdxJ := hIdxEq j_mk
                have hTkJ := hTkEq j_mk
                cases hC : (jSt.bornMkKeys.map Prod.fst).contains mkKey
                · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hMapEq hTkJ ⊢
                  rw [hIdxJ, hTkJ, hMapEq]
                  cases hL : (jSt.bornMkKeys.length == j_mk)
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    have hNotSome : ((jSt.bornMkKeys.find? (fun q => q.2 == j_mk)).map Prod.fst == some mkKey) = false := by
                      cases hG : jSt.bornMkKeys.find? (fun q => q.2 == j_mk) with
                      | none => rfl
                      | some q =>
                        have hqMem := List.mem_of_find?_eq_some hG
                        have hNe : q.1 ≠ mkKey := fun hEq => by
                          have hIn : (jSt.bornMkKeys.map Prod.fst).contains mkKey = true :=
                            List.contains_iff_mem.mpr (List.mem_map.mpr ⟨q, hqMem, hEq⟩)
                          rw [hC] at hIn; cases hIn
                        simp [hNe]
                    simp [hNotSome]
                  · simp
                · simp only [hC, ↓reduceIte] at hMapEq hTkJ ⊢
                  rw [hIdxJ, hTkJ, hMapEq]
              rw [hStepEq, hEmpty]
              exact hEvalAt (rMk.1 == j_mk) rfl
            unfold evalAuthM5PrfBRecvSchedulePrim evalAuthM5JointRecvSchedule
            dsimp only
            have hHstBase : (cacheAuthAdvKeysHyb P p.hstDec).base.roCache = p.hstDec.base.roCache ∧
                (cacheAuthAdvKeysHyb P p.hstDec).base.rootRoCache = p.hstDec.base.rootRoCache := ⟨rfl, rfl⟩
            rw [hHstBase.1, hHstBase.2, hR.mst_eq, hR.nonB2_eq, hR.born_eq, hR.tk_eq]
            have hIrc : (cacheAuthAdvKeysM5 P jSt.mst).idealRootCache = jSt.mst.idealRootCache := rfl
            have hMkc : (cacheAuthAdvKeysM5 P jSt.mst).mkSaltCache = jSt.mst.mkSaltCache := rfl
            rw [hIrc, hMkc]
            cases p.matchedSess? with
            | some s =>
              dsimp only; cases p.sameEph
              · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind,
                  sim_prfFull_unif', bind_map_left, bind_assoc]
                refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun x _ => ?_
                rw [sim_prfFull_primQ_spqrInitRecv, pure_bind]
                cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
                | none =>
                  simp only [pure_bind, simulateQ_pure, StateT.run_pure]
                  exact hFinNoPend _ _ _ _ hR.born_lt hR.born_bij
                | some sp =>
                  rcases sp with ⟨_, spqrSalt?⟩; dsimp only
                  simpa only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
                    pure_bind, bind_assoc] using
                    hFinMk (none, p.hstDec.base.roCache, p.hstDec.base.rootRoCache, x.2, jSt.mst.mkSaltCache)
                      (.inl (s.sid, p.dhRatchet), effectiveHkdfSaltBytes spqrSalt?)
              · simp only [↓reduceIte, simulateQ_bind, StateT.run_bind, bind_assoc]
                rw [sim_prfFull_primQ_spqrInitRecv, pure_bind]
                cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
                | none =>
                  simp only [pure_bind, simulateQ_pure, StateT.run_pure]
                  exact hFinNoPend _ _ _ _ hR.born_lt hR.born_bij
                | some sp =>
                  rcases sp with ⟨_, spqrSalt?⟩; dsimp only
                  split_ifs <;>
                    (simp only [pure_bind, simulateQ_pure, StateT.run_pure];
                     exact hFinNoPend _ _ _ _ hR.born_lt hR.born_bij)
            | none =>
              simp only [evalHkdfOrRo, evalRootKdfOrRo, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                simulateQ_bind, StateT.run_bind, sim_prfFull_unif', bind_map_left, bind_assoc]
              refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨drKey, roCache'⟩ _ => ?_
              refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩ _ => ?_
              cases p.isUncorruptedHonestSender
              · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind,
                  sim_prfFull_embedPrim', simulateQ_evalCorruptedTailMuPrim, map_pure, pure_bind,
                  simulateQ_pure, StateT.run_pure]
                cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
                | none =>
                  simp only [pure_bind]
                  rw [← sim_prfFull_embedPrim']
                  exact hFinNoPend _ _ _ _ hR.born_lt hR.born_bij
                | some sp =>
                  rcases sp with ⟨_, spqrSalt?⟩; dsimp only
                  cases P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) p.ad p.msg.aeadCt <;>
                    (simp only [pure_bind]; rw [← sim_prfFull_embedPrim'];
                     exact hFinNoPend _ _ _ _ hR.born_lt hR.born_bij)
              · simp only [↓reduceIte]
                cases jSt.nonB2RootKeys.contains drKey.rootKey
                · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind, bind_assoc]
                  rw [sim_prfFull_primQ_spqrInitRecv, pure_bind]
                  cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
                  | none =>
                    simp only [pure_bind, simulateQ_pure, StateT.run_pure]
                    exact hFinNoPend _ _ _ _ hR.born_lt hR.born_bij
                  | some sp =>
                    rcases sp with ⟨_, spqrSalt?⟩; dsimp only
                    simpa only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
                      pure_bind, bind_assoc] using
                      hFinMk (none, roCache', rootRoCache', jSt.mst.idealRootCache, jSt.mst.mkSaltCache)
                        (.inr (drKey.rootKey, p.dhRatchet), effectiveHkdfSaltBytes spqrSalt?)
                · simp only [↓reduceIte, pure_bind, simulateQ_pure, StateT.run_pure]
                  exact hFinNoPend _ _ _ _ hR.born_lt hR.born_bij
          have hOther : ∀ (q : AuthQuery S) (nbB nbJ : List Bytes),
              ¬ isAuthSendQuery (.inr q) ∧ ¬ isAuthRecvQuery (.inr q) → nbB = nbJ →
              𝒟[((simulateQ (prfFullImpl P false k)
                  (embedPrim (stepAuthM5OtherPrim false S q bSt.mst) >>= fun (resp, mst') =>
                    pure (resp, { bSt with mst := mst', nonB2RootKeys := nbB }))).run cache >>= fun z =>
                    (simulateQ fullB (mx z.1.1)).run (z.1.2, z.2)) >>= fun x => pure x.2.1.forgedMk] =
              𝒟[(authM5Step .g4_fn false S P q jSt.mst >>= fun (resp, mst') =>
                  pure (resp, { jSt with mst := mst', nonB2RootKeys := nbJ })) >>= fun x =>
                  (simulateQ fullJ (mx x.1)).run x.2 >>= fun y =>
                    evalOnlineRf ((y.2.pendB.filter (fun e => e.1 == j_mk)).reverse.map Prod.snd) cache >>= fun r =>
                      pure (bSt.forgedMk || r)] := by
            intro q nbB nbJ hOth hNb
            rw [simulateQ_bind, StateT.run_bind, sim_prfFull_embedPrim', hR.mst_eq,
              simulateQ_stepAuthM5OtherPrim false P .g4_fn q jSt.mst hOth, bind_map_left, bind_map_left]
            simp only [bind_assoc]
            refine OracleComp.evalDist_bind_congr_of_support (β := Bool)
              (authM5Step .g4_fn false S P q jSt.mst) _ _ fun x hx => ?_
            simp only [simulateQ_pure, StateT.run_pure, pure_bind, Prod.map]
            have hVx := authM5Step_other_preserves_valid .g4_fn false P q jSt.mst hOth hR.valid x hx
            exact ih x.1 { bSt with mst := cacheAuthAdvKeysM5 P x.2, nonB2RootKeys := nbB } cache
              { jSt with mst := x.2, nonB2RootKeys := nbJ }
              ⟨rfl, hNb, hR.born_eq, hR.tk_eq, hR.born_lt, hR.born_bij, hVx⟩ hEmpty
          unfold prfHmacBStep authM5JointStep
          cases gq with
          | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
            dsimp only; split
            · simp only [simulateQ_pure, StateT.run_pure, pure_bind]; exact ih .noneResp bSt cache jSt hR hEmpty
            · refine hSend _ ?_ u bundle m0 m1; trivial
          | recvOPK k j o msg =>
            dsimp only
            rw [simulateQ_bind, StateT.run_bind, sim_prfFull_embedPrim', hR.mst_eq,
              simulateQ_prepareAuthM5RecvOPKPrim false S P k j o msg (cacheAuthAdvKeysM5 P jSt.mst)
                (validAuthM5_cacheAuthAdvKeysM5 P jSt.mst hR.valid) (validAdvKeysPow8_cacheAuthAdvKeysM5 P jSt.mst),
              prepareAuthM5RecvOPKPure_cache, map_pure, pure_bind]
            cases hPrep : prepareAuthM5RecvOPKPure false P k j o msg jSt.mst with
            | none => simp only [Option.map_none, simulateQ_pure, StateT.run_pure, pure_bind]; exact ih .noneResp bSt cache jSt hR hEmpty
            | some p =>
              dsimp only [Option.map_some]
              have ⟨hTagHst, hVP⟩ := prepareAuthM5RecvOPKPure_valid false P k j o msg jSt.mst hR.valid hPrep
              have hFlds := prepareAuthM5RecvOPKPure_fieldsA P k j o msg jSt.mst hPrep
              exact hRecv p (fun res => authM5RecvTag_finishPure_preserves_valid false P p.tag res (by rw [hTagHst]; exact hVP)) hFlds.tagBase
          | recvNoOPK k j l msg =>
            dsimp only
            rw [simulateQ_bind, StateT.run_bind, sim_prfFull_embedPrim', hR.mst_eq,
              simulateQ_prepareAuthM5RecvNoOPKPrim false S P k j l msg (cacheAuthAdvKeysM5 P jSt.mst)
                (validAuthM5_cacheAuthAdvKeysM5 P jSt.mst hR.valid) (validAdvKeysPow8_cacheAuthAdvKeysM5 P jSt.mst),
              prepareAuthM5RecvNoOPKPure_cache, map_pure, pure_bind]
            cases hPrep : prepareAuthM5RecvNoOPKPure false P k j l msg jSt.mst with
            | none => simp only [Option.map_none, simulateQ_pure, StateT.run_pure, pure_bind]; exact ih .noneResp bSt cache jSt hR hEmpty
            | some p =>
              dsimp only [Option.map_some]
              have ⟨hTagHst, hVP⟩ := prepareAuthM5RecvNoOPKPure_valid false P k j l msg jSt.mst hR.valid hPrep
              have hFlds := prepareAuthM5RecvNoOPKPure_fieldsA P k j l msg jSt.mst hPrep
              exact hRecv p (fun res => authM5RecvTag_finishPure_preserves_valid false P p.tag res (by rw [hTagHst]; exact hVP)) hFlds.tagBase
          | roRootQuery rk dh =>
            exact hOther (.roRootQuery rk dh) (rk :: bSt.nonB2RootKeys) (rk :: jSt.nonB2RootKeys)
              ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩ (by rw [hR.nonB2_eq])
          | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
          | roQuery _ | revealDhSecrets =>
            exact hOther _ bSt.nonB2RootKeys jSt.nonB2RootKeys
              ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩ hR.nonB2_eq
    have hRes := hMain A.run (AuthM5PrfBState.empty S secb) [] (AuthM5JointState.empty S secb)
      ⟨rfl, rfl, rfl, rfl, by simp [AuthM5JointState.empty], by simp [AuthM5JointState.empty],
       validAuthM5_empty S P secb⟩ rfl
    dsimp only [fullB, fullJ, prfFullImpl] at hRes
    simpa only [AuthM5PrfBState.empty, Bool.false_or, bind_pure] using hRes
  rw [OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ (fun k _ => hDropK k),
    OracleComp.evalDist_bind_const sampleBytes32]
  simp only [bind_assoc, pure_bind]

private theorem prob_prfHmacBExp_false_le_expect_cntB (S : Setup) (P : Primitives)
    (A : AuthAdversary S) (j_mk : Nat) :
    𝒟[prfHmacBExp false S P j_mk A] {true} ≤
      probExpect (runAuthM5JointCounts S P A)
        (fun jSt => ((jSt.pendB.countP (fun e => e.1 == j_mk) : ℕ) : ℝ≥0∞) * hdEps) := by
  rw [evalDist_prfHmacBExp_false_eq_joint S P A j_mk, evalDist_bind_true_eq_probExpect_gen]
  refine probExpect_mono_of_support (runAuthM5JointCounts S P A) _ _ fun jSt _ => ?_
  have hLe := prob_evalOnlineRf_le
    ((jSt.pendB.filter (fun e => e.1 == j_mk)).reverse.map Prod.snd).length _ le_rfl
  refine hLe.trans_eq ?_
  simp only [List.length_map, List.length_reverse, List.countP_eq_length_filter]

/-! ### Branch-A ideal-RF tail bound via `pGame` and `runAuthM5JointCounts` -/

private theorem pOuter_embedPrimMu_run (P : Primitives) (defer : ℕ → Prop) [DecidablePred defer]
    {α : Type} (oa : OracleComp PrimBaseSpec α) (st : PrfHmacMuState) :
    (simulateQ (pOuter P gen80 defer (fun _ _ => sampleBytes32)) (embedPrimMu oa)).run st =
      (fun a => (a, st)) <$> simulateQ (primBaseImpl P) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [embedPrimMu, simulateQ_pure, StateT.run_pure]
  | query_bind q k ih =>
    change (simulateQ (pOuter P gen80 defer (fun _ _ => sampleBytes32))
      (liftM (OracleSpec.query (spec := AeadMuIntSimSpec) (Sum.inl q)) >>=
        fun u => embedPrimMu (k u))).run st = _
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, pOuter, StateT.run_mk, map_bind, bind_assoc, pure_bind]
    exact bind_congr fun u => ih u

private theorem pOuter_unifMu_run (P : Primitives) (defer : ℕ → Prop) [DecidablePred defer]
    {α : Type} (mx : ProbComp α) (st : PrfHmacMuState) :
    (simulateQ (pOuter P gen80 defer (fun _ _ => sampleBytes32)) (unifMu mx)).run st =
      (fun a => (a, st)) <$> mx := by
  unfold unifMu
  rw [pOuter_embedPrimMu_run, simulateQ_embedUnif]

private theorem pOuter_primMuQ_spqrInitSend_run (P : Primitives) (defer : ℕ → Prop) [DecidablePred defer]
    (k c : Bytes) (st : PrfHmacMuState) :
    (simulateQ (pOuter P gen80 defer (fun _ _ => sampleBytes32)) (primMuQ (.spqrInitSend k c))).run st =
      pure (P.spqrInitSend k c, st) := by
  unfold primMuQ
  rw [pOuter_embedPrimMu_run, simulateQ_primQ_spqrInitSend_m5, map_pure]

private theorem pOuter_primMuQ_spqrInitRecv_run (P : Primitives) (defer : ℕ → Prop) [DecidablePred defer]
    (k m : Bytes) (st : PrfHmacMuState) :
    (simulateQ (pOuter P gen80 defer (fun _ _ => sampleBytes32)) (primMuQ (.spqrInitRecv k m))).run st =
      pure (P.spqrInitRecv k m, st) := by
  unfold primMuQ
  rw [pOuter_embedPrimMu_run, simulateQ_primQ_spqrInitRecv_m5, map_pure]

private theorem simulateQ_runWithMuStep_pOuter {S : Setup} (P : Primitives)
    (defer : ℕ → Prop) [DecidablePred defer] {α : Type}
    (step : (q : AuthQuery S) → AuthM5MuAState S → OracleComp AeadMuIntSimSpec ((authSpec S).Range q × AuthM5MuAState S))
    (oa : OracleComp (unifSpec + authSpec S) α) (muSt : AuthM5MuAState S) (st : PrfHmacMuState) :
    (simulateQ (pOuter P gen80 defer (fun _ _ => sampleBytes32)) (runWithMuStep step oa muSt)).run st =
      (fun p => ((p.1, p.2.1), p.2.2)) <$>
        (simulateQ
          ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MuAState S × PrfHmacMuState) ProbComp) +
            (fun q => StateT.mk fun s =>
              (simulateQ (pOuter P gen80 defer (fun _ _ => sampleBytes32)) (step q s.1)).run s.2 >>= fun z =>
                pure (z.1.1, (z.1.2, z.2)))) oa).run (muSt, st) := by
  induction oa using OracleComp.inductionOn generalizing muSt st with
  | pure a => simp only [runWithMuStep_pure, simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind t k ih =>
    rcases t with n | gq
    · rw [runWithMuStep_query_inl]
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, pOuter, StateT.run_mk, QueryImpl.add_apply_inl,
        QueryImpl.liftTarget_apply, primBaseImpl, QueryImpl.ofLift_apply, StateT.run_monadLift,
        monadLift_self, map_bind, bind_assoc, pure_bind]
      exact bind_congr fun u => ih u muSt st
    · rw [runWithMuStep_query_inr]
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, QueryImpl.add_apply_inr, map_bind]
      change ((simulateQ (pOuter P gen80 defer (fun _ _ => sampleBytes32)) (step gq muSt)).run st >>= fun p =>
          (simulateQ (pOuter P gen80 defer (fun _ _ => sampleBytes32)) (runWithMuStep step (k p.1.1) p.1.2)).run p.2) =
        (((simulateQ (pOuter P gen80 defer (fun _ _ => sampleBytes32)) (step gq muSt)).run st >>= fun z =>
          pure (z.1.1, (z.1.2, z.2))) >>= fun a =>
          (fun p => ((p.1, p.2.1), p.2.2)) <$>
            (simulateQ
              ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MuAState S × PrfHmacMuState) ProbComp) +
                (fun q => StateT.mk fun s =>
                  (simulateQ (pOuter P gen80 defer (fun _ _ => sampleBytes32)) (step q s.1)).run s.2 >>= fun z =>
                    pure (z.1.1, (z.1.2, z.2)))) (k a.1)).run a.2)
      rw [bind_assoc]
      refine bind_congr fun z => ?_
      simp only [pure_bind]
      exact ih z.1.1 z.1.2 z.2

private theorem pFinish_unif_eq_hdFin (pending : List (ℕ × Bytes × Bytes)) :
    ∀ pts : List (ℕ × Bytes), pFinish (fun _ _ => sampleBytes32) pending pts = hdFin pending pts
  | [] => rfl
  | (r, x) :: pts => by simp only [pFinish, hdFin, pFinish_unif_eq_hdFin pending pts]

private theorem prfHmacPendingHit_eq_false_of_lt (pending : List (ℕ × Bytes × Bytes))
    (r : ℕ) (x t : Bytes) (hLt : ∀ e ∈ pending, e.1 < r) :
    prfHmacPendingHit pending r x t = false := by
  unfold prfHmacPendingHit
  rw [List.any_eq_false]
  intro e he
  have hNe : (e.1 == r) = false := beq_false_of_ne (Nat.ne_of_lt (hLt e he))
  simp [hNe]

private theorem filter_pending_eq_self_of_lt (pending : List (ℕ × Bytes × Bytes))
    (r : ℕ) (x : Bytes) (hLt : ∀ e ∈ pending, e.1 < r) :
    pending.filter (fun e => !(e.1 == r && e.2.1 == x)) = pending := by
  rw [List.filter_eq_self]
  intro e he
  have hNe : (e.1 == r) = false := beq_false_of_ne (Nat.ne_of_lt (hLt e he))
  simp [hNe]

private structure JointARel {S : Setup} (P : Primitives) (E D : Nat)
    (muSt : AuthM5MuAState S) (st : PrfHmacMuState) (jSt : AuthM5JointState S) : Prop where
  mst_eq      : muSt.mst = stripMonAMst P jSt.mst
  valid       : ValidAuthM5 S P jSt.mst
  bad_false   : st.bad = false
  pend_le     : st.pending.length ≤ jSt.cntA
  keys_budget : st.keys.length + E + D ≤ S.N_sess_tot
  ranks_lt    : ∀ e ∈ st.keys, e.2.1 < st.keys.length
  pend_lt     : ∀ e ∈ st.pending, e.1 < st.keys.length
  send_lt     : ∀ e ∈ muSt.sendKeys, e.2 < muSt.nextKey ∧ jSt.mst.hyb.base.usedSendSessions.contains e.1 = true
  salt_lt     : ∀ e ∈ muSt.saltKeys, e.2 < muSt.nextKey
  fresh_ge    : ∀ idx, muSt.nextKey ≤ idx → st.keys.lookup idx = none ∧ st.chal.lookup idx = none
  ideal_map   : ∀ s ∈ jSt.mst.hyb.idealSessions,
    ∃ idx r mk, muSt.sendKeys.lookup s.sid = some idx ∧
      st.keys.lookup idx = some (r, mk) ∧
      st.chal.lookup idx = some (s.ad, s.aeadCt)
  salt_map    : ∀ k idx, muSt.saltKeys.lookup k = some idx →
    st.chal.lookup idx = none ∧ ∃ r mk, st.keys.lookup idx = some (r, mk)

set_option maxHeartbeats 400000 in
private theorem gProb_last_monA_le_expect_cntA (S : Setup) (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (hSess : 0 < S.N_sess_tot) :
    gProb P false (fun r => r ≤ S.N_sess_tot - 1) unifTag (aeadMuIntReductionAuthM5_A S b A) ≤
      (probExpect (runAuthM5JointCounts S P A.1) (fun jSt => (jSt.cntA : ℝ≥0∞) * hdEps)).toReal := by
  set B := aeadMuIntReductionAuthM5_A S b A
  set defer : ℕ → Prop := fun r => r ≤ S.N_sess_tot - 1
  have hPGame := gProb_eq_pGame P false defer unifTag (fun _ _ _ => sampleBytes32)
    (fun k r x c => by unfold unifTag; exact sim_prfFull_unif' P false k sampleBytes32 c) B
  rw [hPGame, OracleComp.evalDist_bind_const sampleBytes32]
  have hRhsNeTop : probExpect (runAuthM5JointCounts S P A.1) (fun jSt => (jSt.cntA : ℝ≥0∞) * hdEps) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top S.N_recv_tot) hdEps_ne_top) ?_
    refine probExpect_const_le_of_support _ _ _ fun jSt hjSt => ?_
    have hB := support_runAuthM5JointCounts_budget S P b A jSt hjSt
    have hLe : jSt.cntA ≤ S.N_recv_tot := by omega
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hLe) zero_le
  refine ENNReal.toReal_mono hRhsNeTop ?_
  unfold pGame B aeadMuIntReductionAuthM5_A runAuthM5JointCounts
  dsimp only
  rw [simulateQ_bind, StateT.run_bind, pOuter_unifMu_run, bind_map_left, bind_assoc]
  rw [evalDist_bind_true_eq_probExpect_gen, probExpect_bind]
  refine probExpect_mono_of_support ($ᵗ Bool) _ _ fun secb _ => ?_
  rw [simulateQ_bind, StateT.run_bind, simulateQ_runWithMuStep_pOuter, bind_map_left, bind_assoc]
  simp only [simulateQ_pure, StateT.run_pure, pure_bind]
  have hStep : ∀ (gq : AuthQuery S) (E D : Nat) (s1 : AuthM5MuAState S × PrfHmacMuState)
      (jSt : AuthM5JointState S),
      JointARel P E D s1.1 s1.2 jSt →
      (isAuthSendQuery (.inr gq) → 0 < E) →
      (isAuthRecvQuery (.inr gq) → 0 < D) →
      CplExp (fun p q => p.1 = q.1 ∧
          JointARel P (if isAuthSendQuery (.inr gq) then E - 1 else E)
            (if isAuthRecvQuery (.inr gq) then D - 1 else D) p.2.1 p.2.2 q.2)
        ((simulateQ (pOuter P gen80 defer (fun _ _ => sampleBytes32)) (stepAuthM5MuAPrim S gq s1.1)).run s1.2 >>= fun z =>
          pure (z.1.1, (z.1.2, z.2)))
        (authM5JointStep S P gq jSt) := by
    intro gq E D ⟨muSt, st⟩ jSt hR hSendPos hRecvPos
    dsimp only at hR ⊢
    have hSend : ∀ (sid : SessionId S) (hSid : IsSendSessionId S sid) (hE : 0 < E)
        (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes),
        CplExp (fun p q => p.1 = q.1 ∧ JointARel P (E - 1) D p.2.1 p.2.2 q.2)
          ((simulateQ (pOuter P gen80 defer (fun _ _ => sampleBytes32))
              (embedPrimMu (prepareAuthM5SendPrim false false S sid u bundle m0 m1 muSt.mst) >>= fun p? =>
                match p? with
                | none => pure (.noneResp, muSt)
                | some p =>
                  if p.isIdealSend then
                    let mstPersisted : AuthM5State S :=
                      { muSt.mst with
                        hyb := { muSt.mst.hyb with
                          base := { muSt.mst.hyb.base with roCache := p.roCache', rootRoCache := p.rootRoCache' } } }
                    unifMu sampleBytes32 >>= fun mkSeed =>
                    unifMu sampleBytes32 >>= fun ck1_1 =>
                    primMuQ (.spqrInitSend p.drKey.pqrKey p.spqrCoins) >>= fun sp? =>
                    match sp? with
                    | none => pure (.noneResp, { muSt with mst := mstPersisted })
                    | some (_pqrStA, spqrSalt?, pqRatchetMsg) =>
                      let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
                      let idx := muSt.nextKey
                      encOnceMuQ idx ad p.msgPlain >>= fun ct? =>
                      match ct? with
                      | none => pure (.noneResp, { muSt with mst := mstPersisted })
                      | some aeadCt =>
                        let r := finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal?
                          p.isFreshPeer true p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt
                          p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0
                          mkSeed ck1_1 spqrSalt? pqRatchetMsg dummyMsgKeysA ad aeadCt p.msgPlain
                          p.roCache' p.rootRoCache' muSt.mst
                        pure (r.1, {
                          mst := r.2, sendKeys := (p.sid, idx) :: muSt.sendKeys,
                          saltKeys := muSt.saltKeys, nextKey := idx + 1 })
                  else
                    embedPrimMu (finishNonIdealSendPrim p muSt.mst) >>= fun (resp, mst') =>
                    pure (resp, { muSt with mst := mst' }))).run st >>= fun z =>
            pure (z.1.1, (z.1.2, z.2)))
          (prepareAuthM5SendPure false false P sid u bundle m0 m1 jSt.mst >>= fun p? =>
            match p? with
            | none => pure (.noneResp, jSt)
            | some p =>
              finishUnifSendPure P p jSt.mst jSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
              pure (resp, { jSt with mst := mst', nonB2RootKeys := nonB2' })) := by
      intro sid hSid hE u bundle m0 m1
      have hRelDec : JointARel P (E - 1) D muSt st jSt :=
        { hR with keys_budget := by have := hR.keys_budget; omega }
      rw [simulateQ_bind, StateT.run_bind, pOuter_embedPrimMu_run, hR.mst_eq,
        simulateQ_prepareAuthM5SendPrim false false S P sid u bundle m0 m1 (stripMonAMst P jSt.mst)
          (stripMonAMst_valid P jSt.mst hR.valid) (stripMonAMst_adv P jSt.mst),
        prepareAuthM5SendPure_strip, bind_map_left, bind_assoc]
      refine CplExp_same (prepareAuthM5SendPure false false P sid u bundle m0 m1 jSt.mst) fun p? hp? => ?_
      cases p? with
      | none =>
        simp only [simulateQ_pure, StateT.run_pure, pure_bind]
        exact CplExp_pure ⟨rfl, hRelDec⟩
      | some p =>
        have ⟨hPSid, hNotUsed⟩ := prepareAuthM5SendPure_notUsed false false P sid u bundle m0 m1 jSt.mst hp?
        have hStripPers :
            ({ stripMonAMst P jSt.mst with
                hyb := { (stripMonAMst P jSt.mst).hyb with
                  base := { (stripMonAMst P jSt.mst).hyb.base with
                    roCache := p.roCache', rootRoCache := p.rootRoCache' } } } : AuthM5State S) =
              stripMonAMst P { jSt.mst with
                hyb := { jSt.mst.hyb with
                  base := { jSt.mst.hyb.base with
                    roCache := p.roCache', rootRoCache := p.rootRoCache' } } } := rfl
        unfold finishUnifSendPure; dsimp only
        cases hIdeal : p.isIdealSend
        · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, simulateQ_bind, StateT.run_bind,
            pOuter_embedPrimMu_run, simulateQ_finishNonIdealSendPrim]
          cases hSp : P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
          | none =>
            simp only [simulateQ_pure, StateT.run_pure, pure_bind]
            exact CplExp_pure ⟨rfl, { hRelDec with mst_eq := hStripPers, valid := hR.valid.withCaches _ _ _ _ }⟩
          | some sp =>
            rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
            simp only [simulateQ_pure, StateT.run_pure, pure_bind]
            have hFinStrip :
                (finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer false p.bundle p.m0 p.m1
                  p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey
                  p.rk1 p.ck1_0 (P.chainKdfSeed p.ck1_0) (P.chainKdfNext p.ck1_0) spqrSalt? pqRatchetMsg
                  (P.deriveMsgKeys (P.chainKdfSeed p.ck1_0) spqrSalt?)
                  (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg)
                  (P.aeadEnc (P.deriveMsgKeys (P.chainKdfSeed p.ck1_0) spqrSalt?)
                    (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg) p.msgPlain)
                  p.msgPlain p.roCache' p.rootRoCache' (stripMonAMst P jSt.mst)) =
                Prod.map id (stripMonAMst P)
                  (finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer false p.bundle p.m0 p.m1
                    p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey
                    p.rk1 p.ck1_0 (P.chainKdfSeed p.ck1_0) (P.chainKdfNext p.ck1_0) spqrSalt? pqRatchetMsg
                    (P.deriveMsgKeys (P.chainKdfSeed p.ck1_0) spqrSalt?)
                    (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg)
                    (P.aeadEnc (P.deriveMsgKeys (P.chainKdfSeed p.ck1_0) spqrSalt?)
                      (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg) p.msgPlain)
                    p.msgPlain p.roCache' p.rootRoCache' jSt.mst) := by
              unfold finishAuthM5SendNoP stripMonAMst cacheAuthAdvKeysM5
              cases p.peerPrincipal? <;> cases p.bundle.opkB? <;> rfl
            rw [hFinStrip]
            refine CplExp_pure ⟨rfl,
              { hRelDec with
                mst_eq := rfl,
                valid := by
                  rw [finishAuthM5SendNoP_eq P, hPSid]
                  exact hR.valid.finishSend sid hSid hNotUsed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
                send_lt := fun e he => ⟨(hR.send_lt e he).1, by
                  unfold finishAuthM5SendNoP; dsimp only; split_ifs <;>
                    exact List.contains_iff_mem.mpr (List.mem_cons_of_mem _ (List.contains_iff_mem.mp (hR.send_lt e he).2))⟩,
                ideal_map := by
                  unfold finishAuthM5SendNoP; simp only [Bool.false_eq_true, ↓reduceIte]
                  split_ifs <;> exact hR.ideal_map }⟩
        · simp only [↓reduceIte, bind_assoc, simulateQ_bind, StateT.run_bind, pOuter_unifMu_run,
            bind_map_left, pure_bind]
          refine CplExp_same sampleBytes32 fun mkSeed _ => CplExp_same sampleBytes32 fun ck1_1 _ => ?_
          rw [pOuter_primMuQ_spqrInitSend_run, pure_bind]
          cases hSp : P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
          | none =>
            simp only [pure_bind, simulateQ_pure, StateT.run_pure]
            exact CplExp_pure ⟨rfl, { hRelDec with mst_eq := hStripPers, valid := hR.valid.withCaches _ _ _ _ }⟩
          | some sp =>
            rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
            set ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
            have hFresh := hR.fresh_ge muSt.nextKey le_rfl
            have hDefR : defer st.keys.length := by
              change st.keys.length ≤ S.N_sess_tot - 1
              have := hR.keys_budget; omega
            have hEncRun :
                (simulateQ (pOuter P gen80 defer (fun _ _ => sampleBytes32))
                    (encOnceMuQ muSt.nextKey ad p.msgPlain)).run st =
                  sampleMessageKeys80 >>= fun mk =>
                    let ct0 := P.aeadEnc mk ad p.msgPlain
                    sampleBytes32 >>= fun t =>
                      let ct' := etmBody ct0 ++ t.take 8
                      pure (some ct',
                        { keys := (muSt.nextKey, (st.keys.length, mk)) :: st.keys,
                          chal := (muSt.nextKey, (ad, ct')) :: st.chal,
                          pending := st.pending,
                          bad := false }) := by
              unfold encOnceMuQ
              simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
                pOuter, StateT.run_mk, pStep, hFresh.2, pKey, hFresh.1, gen80, pEncRest, hDefR,
                ↓reduceIte, bind_assoc, pure_bind]
              refine bind_congr fun mk => bind_congr fun t => ?_
              have hFilt := filter_pending_eq_self_of_lt st.pending st.keys.length
                (aeadMacInput ad (etmBody (P.aeadEnc mk ad p.msgPlain))) hR.pend_lt
              have hHit := prfHmacPendingHit_eq_false_of_lt st.pending st.keys.length
                (aeadMacInput ad (etmBody (P.aeadEnc mk ad p.msgPlain))) t hR.pend_lt
              simp only [hFilt, hHit, hR.bad_false, Bool.or_false]
            rw [simulateQ_bind, StateT.run_bind, hEncRun]
            simp only [bind_assoc]
            refine CplExp_same sampleMessageKeys80 fun mk _ => CplExp_same sampleBytes32 fun t _ => ?_
            simp only [pure_bind, simulateQ_pure, StateT.run_pure]
            set aeadCt := etmBody (P.aeadEnc mk ad p.msgPlain) ++ t.take 8
            have hFinStrip :
                (finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer true p.bundle p.m0 p.m1
                  p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey
                  p.rk1 p.ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg dummyMsgKeysA ad aeadCt p.msgPlain
                  p.roCache' p.rootRoCache' (stripMonAMst P jSt.mst)) =
                Prod.map id (stripMonAMst P)
                  (finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer true p.bundle p.m0 p.m1
                    p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey
                    p.rk1 p.ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt p.msgPlain
                    p.roCache' p.rootRoCache' jSt.mst) := by
              unfold finishAuthM5SendNoP stripMonAMst cacheAuthAdvKeysM5 eraseIdealSessionMk
              cases p.peerPrincipal? <;> cases p.bundle.opkB? <;> rfl
            rw [hFinStrip]
            refine CplExp_pure ⟨rfl,
              { mst_eq := rfl,
                valid := by
                  rw [finishAuthM5SendNoP_eq P, hPSid]
                  exact hR.valid.finishSend sid hSid hNotUsed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
                bad_false := rfl,
                pend_le := hR.pend_le,
                keys_budget := by dsimp only; simp only [List.length_cons]; have := hR.keys_budget; omega,
                ranks_lt := fun e he => by
                  rcases List.mem_cons.mp he with rfl | he'
                  · simp
                  · exact Nat.lt_succ_of_lt (hR.ranks_lt e he'),
                pend_lt := fun e he => Nat.lt_succ_of_lt (hR.pend_lt e he),
                send_lt := fun e he => by
                  rcases List.mem_cons.mp he with rfl | he'
                  · refine ⟨Nat.lt_succ_self _, ?_⟩
                    unfold finishAuthM5SendNoP; dsimp only; split_ifs <;>
                      exact List.contains_iff_mem.mpr (List.mem_cons_self ..)
                  · refine ⟨Nat.lt_succ_of_lt (hR.send_lt e he').1, ?_⟩
                    unfold finishAuthM5SendNoP; dsimp only; split_ifs <;>
                      exact List.contains_iff_mem.mpr (List.mem_cons_of_mem _ (List.contains_iff_mem.mp (hR.send_lt e he').2)),
                salt_lt := fun e he => Nat.lt_succ_of_lt (hR.salt_lt e he),
                fresh_ge := fun idx hGe => by
                  dsimp only at hGe
                  have hNe : idx ≠ muSt.nextKey := by omega
                  have hOld := hR.fresh_ge idx (by omega)
                  exact ⟨by rw [lookup_cons_ne_m5 hNe]; exact hOld.1, by rw [lookup_cons_ne_m5 hNe]; exact hOld.2⟩,
                ideal_map := fun s hs => by
                  unfold finishAuthM5SendNoP at hs; dsimp only at hs
                  cases hPeer : p.peerPrincipal?.isSome <;>
                    simp only [hPeer, Bool.false_eq_true, ↓reduceIte] at hs
                  all_goals
                    rcases List.mem_cons.mp hs with rfl | hs''
                    · exact ⟨muSt.nextKey, st.keys.length, mk, by simp, by simp, by simp⟩
                    · obtain ⟨idx, r, mk', hL1, hL2, hL3⟩ := hR.ideal_map s hs''
                      have hMem1 := mem_of_lookup_eq_some_m5 hL1
                      have hLt := (hR.send_lt _ hMem1).1
                      have hSidNe : s.sid ≠ p.sid := fun hEq => by
                        rw [hEq, hPSid] at hMem1
                        have hC := (hR.send_lt _ hMem1).2; rw [hNotUsed] at hC; cases hC
                      exact ⟨idx, r, mk',
                        by rw [lookup_cons_ne_m5 hSidNe]; exact hL1,
                        by rw [lookup_cons_ne_m5 (Nat.ne_of_lt hLt)]; exact hL2,
                        by rw [lookup_cons_ne_m5 (Nat.ne_of_lt hLt)]; exact hL3⟩,
                salt_map := fun k idx hLk => by
                  obtain ⟨hC0, r0, mk0, hK0⟩ := hR.salt_map k idx hLk
                  have hLt := hR.salt_lt _ (mem_of_lookup_eq_some_m5 hLk)
                  exact ⟨by rw [lookup_cons_ne_m5 (Nat.ne_of_lt hLt)]; exact hC0,
                    r0, mk0, by rw [lookup_cons_ne_m5 (Nat.ne_of_lt hLt)]; exact hK0⟩ }⟩
    have hRecv : ∀ (p : PreparedAuthM5Recv S) (hD : 0 < D)
        (hFlds : PrepRecvFields P jSt.mst p)
        (hTagV : ∀ res, ValidAuthM5 S P (p.tag.finishPure false P res).2),
        CplExp (fun a b => a.1 = b.1 ∧ JointARel P E (D - 1) a.2.1 a.2.2 b.2)
          ((simulateQ (pOuter P gen80 defer (fun _ _ => sampleBytes32))
              (evalAuthM5MonARecvScheduleMuPrim muSt (stripMonAPrep P p) >>= fun (schedRes, saltKeys', nextKey') =>
                embedPrimMu ((stripMonAPrep P p).tag.finishPrim false schedRes) >>= fun (resp, mst') =>
                pure (resp, { mst := mst', sendKeys := muSt.sendKeys, saltKeys := saltKeys', nextKey := nextKey' }))).run st >>= fun z =>
            pure (z.1.1, (z.1.2, z.2)))
          (evalAuthM5JointRecvSchedule P jSt p >>= fun (schedRes, nonB2', bornMk', cntA', pendB') =>
            let (resp, mst') := p.tag.finishPure false P schedRes
            pure (resp, {
              mst := mst', nonB2RootKeys := nonB2', bornMkKeys := bornMk',
              cntA := cntA', pendB := pendB' })) := by
      intro p hD hFlds hTagV
      have hFinStep : ∀ (opt : Option (DRKey × Bytes × Bytes × Bytes))
          (rc : List (Bytes × DRKey)) (rrc : List ((Bytes × Bytes) × Bytes × Bytes))
          (irc : List ((SessionId S × Bytes) × Bytes × Bytes))
          (mkc : List ((SessionId S × List.Vector UInt8 32) × MessageKeys))
          (saltKeys' : List ((SessionId S × List.Vector UInt8 32) × Nat))
          (nextKey' : Nat) (st' : PrfHmacMuState)
          (nonB2' : List Bytes) (bornMk' : List (MkKey S × Nat))
          (cntA' : Nat) (pendB' : List (Nat × Bytes × Bytes)),
          st'.bad = false →
          st'.pending.length ≤ cntA' →
          st'.keys.length + E + (D - 1) ≤ S.N_sess_tot →
          (∀ e ∈ st'.keys, e.2.1 < st'.keys.length) →
          (∀ e ∈ st'.pending, e.1 < st'.keys.length) →
          (∀ e ∈ muSt.sendKeys, e.2 < nextKey' ∧ jSt.mst.hyb.base.usedSendSessions.contains e.1 = true) →
          (∀ e ∈ saltKeys', e.2 < nextKey') →
          (∀ idx, nextKey' ≤ idx → st'.keys.lookup idx = none ∧ st'.chal.lookup idx = none) →
          (∀ s ∈ jSt.mst.hyb.idealSessions, ∃ idx r mk, muSt.sendKeys.lookup s.sid = some idx ∧
            st'.keys.lookup idx = some (r, mk) ∧ st'.chal.lookup idx = some (s.ad, s.aeadCt)) →
          (∀ k idx, saltKeys'.lookup k = some idx → st'.chal.lookup idx = none ∧ ∃ r mk, st'.keys.lookup idx = some (r, mk)) →
          CplExp (fun a b => a.1 = b.1 ∧ JointARel P E (D - 1) a.2.1 a.2.2 b.2)
            ((simulateQ (pOuter P gen80 defer (fun _ _ => sampleBytes32))
                (embedPrimMu ((p.tag.mapHst (stripMonAHyb P)).finishPrim false (opt, rc, rrc, irc, [])))).run st' >>= fun x =>
              pure (x.1.1, ({ mst := x.1.2, sendKeys := muSt.sendKeys, saltKeys := saltKeys', nextKey := nextKey' }, x.2)))
            (pure ((p.tag.finishPure false P (opt, rc, rrc, irc, mkc)).1,
              { mst := (p.tag.finishPure false P (opt, rc, rrc, irc, mkc)).2,
                nonB2RootKeys := nonB2', bornMkKeys := bornMk', cntA := cntA', pendB := pendB' })) := by
        intro opt rc rrc irc mkc saltKeys' nextKey' st' nonB2' bornMk' cntA' pendB'
          hBad hPLe hKB hRLt hPLt hSLt hSkLt hFr hIdM hSkM
        rw [pOuter_embedPrimMu_run, bind_map_left]
        have hTagLen := authM5RecvTag_mapHst_lengths (stripMonAHyb P) (fun _ => ⟨rfl, rfl,
            rfl⟩) p.tag hFlds.tagBase hR.valid
        rw [simulateQ_authM5RecvTag_finishPrim false P _ _ hTagLen.1 hTagLen.2.1 hTagLen.2.2,
          authM5RecvTag_finishPure_strip P p.tag opt rc rrc irc mkc, pure_bind]
        exact CplExp_pure ⟨rfl,
          { mst_eq := rfl, valid := hTagV _, bad_false := hBad, pend_le := hPLe,
            keys_budget := hKB, ranks_lt := hRLt, pend_lt := hPLt,
            send_lt := fun e he => by rw [hFlds.tagUsed _]; exact hSLt e he,
            salt_lt := hSkLt, fresh_ge := hFr,
            ideal_map := by rw [hFlds.tagIdeal _]; exact hIdM,
            salt_map := hSkM }⟩
      have hFinUnch : ∀ opt rc rrc irc nonB2' bornMk' pendB',
          CplExp (fun a b => a.1 = b.1 ∧ JointARel P E (D - 1) a.2.1 a.2.2 b.2)
            ((simulateQ (pOuter P gen80 defer (fun _ _ => sampleBytes32))
                (embedPrimMu ((p.tag.mapHst (stripMonAHyb P)).finishPrim false (opt, rc, rrc, irc,
                    [])))).run st >>= fun x =>
              pure (x.1.1, ({ mst := x.1.2, sendKeys := muSt.sendKeys, saltKeys := muSt.saltKeys, nextKey := muSt.nextKey }, x.2)))
            (pure ((p.tag.finishPure false P (opt, rc, rrc, irc, jSt.mst.mkSaltCache)).1,
              { mst := (p.tag.finishPure false P (opt, rc, rrc, irc, jSt.mst.mkSaltCache)).2,
                nonB2RootKeys := nonB2', bornMkKeys := bornMk', cntA := jSt.cntA, pendB := pendB' })) :=
        fun opt rc rrc irc nonB2' bornMk' pendB' =>
          hFinStep opt rc rrc irc jSt.mst.mkSaltCache muSt.saltKeys muSt.nextKey st nonB2' bornMk' jSt.cntA pendB'
            hR.bad_false hR.pend_le (by have := hR.keys_budget; omega)
            hR.ranks_lt hR.pend_lt hR.send_lt hR.salt_lt hR.fresh_ge hR.ideal_map hR.salt_map
      have hTryForgeExisting : ∀ (idx r : Nat) (mk : MessageKeys),
          st.keys.lookup idx = some (r, mk) → st.chal.lookup idx ≠ some (p.ad, p.msg.aeadCt) →
          CplExp (fun a b => a.1 = b.1 ∧ JointARel P E (D - 1) a.2.1 a.2.2 b.2)
            ((simulateQ (pOuter P gen80 defer (fun _ _ => sampleBytes32))
                (tryForgeMuQ idx p.ad p.msg.aeadCt >>= fun _ =>
                  pure ((none, p.hstDec.base.roCache, p.hstDec.base.rootRoCache, jSt.mst.idealRootCache,
                    ([] : List ((SessionId S × List.Vector UInt8 32) × MessageKeys))), muSt.saltKeys, muSt.nextKey))).run st >>= fun p1 =>
              (simulateQ (pOuter P gen80 defer (fun _ _ => sampleBytes32))
                (embedPrimMu ((p.tag.mapHst (stripMonAHyb P)).finishPrim false p1.1.1) >>= fun (resp, mst') =>
                  pure (resp, { mst := mst', sendKeys := muSt.sendKeys, saltKeys := p1.1.2.1, nextKey := p1.1.2.2 }))).run p1.2 >>= fun z =>
              pure (z.1.1, (z.1.2, z.2)))
            (pure ((p.tag.finishPure false P (none, p.hstDec.base.roCache, p.hstDec.base.rootRoCache,
                  jSt.mst.idealRootCache, jSt.mst.mkSaltCache)).1,
              { mst := (p.tag.finishPure false P (none, p.hstDec.base.roCache, p.hstDec.base.rootRoCache,
                  jSt.mst.idealRootCache, jSt.mst.mkSaltCache)).2,
                nonB2RootKeys := jSt.nonB2RootKeys, bornMkKeys := jSt.bornMkKeys,
                cntA := jSt.cntA + 1, pendB := jSt.pendB })) := by
        intro idx r mk hKeyEq hNeChal
        have hrLt : r < st.keys.length := hR.ranks_lt _ (mem_of_lookup_eq_some_m5 hKeyEq)
        have hDefR : defer r := by change r ≤ S.N_sess_tot - 1; have := hR.keys_budget; omega
        have hTryRun :
            (simulateQ (pOuter P gen80 defer (fun _ _ => sampleBytes32))
                (tryForgeMuQ idx p.ad p.msg.aeadCt)).run st =
              pure (false,
                if pFresh st.chal idx p.ad p.msg.aeadCt = true ∧ 24 ≤ p.msg.aeadCt.length then
                  { st with pending := (r, aeadMacInput p.ad (etmBody p.msg.aeadCt), etmTag p.msg.aeadCt) :: st.pending }
                else st) := by
          unfold tryForgeMuQ
          simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
            pOuter, StateT.run_mk, pStep, hNeChal, ↓reduceIte, pKey, hKeyEq, pForgeRest, hDefR, pure_bind]
          split_ifs <;> rfl
        simp only [simulateQ_bind, StateT.run_bind, hTryRun, pure_bind, simulateQ_pure, StateT.run_pure, bind_assoc]
        split_ifs
        · exact hFinStep none _ _ _ jSt.mst.mkSaltCache muSt.saltKeys muSt.nextKey
            { st with pending := (r, aeadMacInput p.ad (etmBody p.msg.aeadCt), etmTag p.msg.aeadCt) :: st.pending }
            jSt.nonB2RootKeys jSt.bornMkKeys (jSt.cntA + 1) jSt.pendB
            hR.bad_false (by simp only [List.length_cons]; have := hR.pend_le; omega)
            (by dsimp only; have := hR.keys_budget; omega)
            hR.ranks_lt (fun e he => by
              rcases List.mem_cons.mp he with rfl | he'
              · exact hrLt
              · exact hR.pend_lt e he')
            hR.send_lt hR.salt_lt hR.fresh_ge hR.ideal_map hR.salt_map
        · exact hFinStep none _ _ _ jSt.mst.mkSaltCache muSt.saltKeys muSt.nextKey st
            jSt.nonB2RootKeys jSt.bornMkKeys (jSt.cntA + 1) jSt.pendB
            hR.bad_false (by have := hR.pend_le; omega) (by have := hR.keys_budget; omega)
            hR.ranks_lt hR.pend_lt hR.send_lt hR.salt_lt hR.fresh_ge hR.ideal_map hR.salt_map
      have hIrcStrip : muSt.mst.idealRootCache = jSt.mst.idealRootCache := by rw [hR.mst_eq]; rfl
      have hMkcStrip : muSt.mst.mkSaltCache = [] := by rw [hR.mst_eq]; rfl
      have hBaseStrip : (stripMonAHyb P p.hstDec).base.roCache = p.hstDec.base.roCache ∧
          (stripMonAHyb P p.hstDec).base.rootRoCache = p.hstDec.base.rootRoCache := ⟨rfl, rfl⟩
      unfold evalAuthM5MonARecvScheduleMuPrim evalAuthM5JointRecvSchedule stripMonAPrep
      dsimp only [stripMonAHyb]
      rw [hIrcStrip, hMkcStrip]
      cases hM : p.matchedSess? with
      | some s =>
        have hsMem : s ∈ jSt.mst.hyb.idealSessions := List.mem_of_find?_eq_some (hFlds.matched.symm.trans hM)
        dsimp only [Option.map_some, eraseIdealSessionMk]
        cases p.sameEph
        · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind, pOuter_unifMu_run,
            bind_map_left, bind_assoc]
          refine CplExp_same (evalIdealRootCache jSt.mst.idealRootCache s.sid p.dhRatchet) fun x _ => ?_
          cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
          | none => simp only [pure_bind, simulateQ_pure, StateT.run_pure]; exact hFinUnch none _ _ x.2 _ _ _
          | some sp => rcases sp with ⟨_, _⟩; simp only [pure_bind, simulateQ_pure, StateT.run_pure]; exact hFinUnch none _ _ x.2 _ _ _
        · simp only [↓reduceIte, simulateQ_bind, StateT.run_bind, bind_assoc]
          rw [pOuter_primMuQ_spqrInitRecv_run, pure_bind]
          cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
          | none => simp only [pure_bind, simulateQ_pure, StateT.run_pure]; exact hFinUnch none _ _ _ _ _ _
          | some sp =>
            rcases sp with ⟨_, spqrSalt?⟩; dsimp only
            cases hSalt : sameSaltKey spqrSalt? s.spqrSalt?
            · -- Branch A2 (`¬sameSaltKey`):
              simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              set effSalt := effectiveHkdfSaltBytes spqrSalt?
              cases hLk : muSt.saltKeys.lookup (s.sid, effSalt) with
              | some idx =>
                obtain ⟨hChalNone, r, mk, hKeyEq⟩ := hR.salt_map (s.sid, effSalt) idx hLk
                have hTry := hTryForgeExisting idx r mk hKeyEq (by rw [hChalNone]; simp)
                simpa only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, pure_bind,
                    bind_assoc] using hTry
              | none =>
                have hFr := hR.fresh_ge muSt.nextKey le_rfl
                have hDefR : defer st.keys.length := by
                  change st.keys.length ≤ S.N_sess_tot - 1; have := hR.keys_budget; omega
                have hNeChal : st.chal.lookup muSt.nextKey ≠ some (p.ad, p.msg.aeadCt) := by rw [hFr.2]; simp
                have hTryRun :
                    (simulateQ (pOuter P gen80 defer (fun _ _ => sampleBytes32))
                        (tryForgeMuQ muSt.nextKey p.ad p.msg.aeadCt)).run st =
                      sampleMessageKeys80 >>= fun mk =>
                        let st1 := { st with keys := (muSt.nextKey, (st.keys.length, mk)) :: st.keys }
                        pure (false,
                          if pFresh st1.chal muSt.nextKey p.ad p.msg.aeadCt = true ∧ 24 ≤ p.msg.aeadCt.length then
                            { st1 with pending := (st.keys.length, aeadMacInput p.ad (etmBody p.msg.aeadCt), etmTag p.msg.aeadCt) :: st.pending }
                          else st1) := by
                  unfold tryForgeMuQ
                  simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
                    pOuter, StateT.run_mk, pStep, hNeChal, ↓reduceIte, pKey, hFr.1, gen80, pForgeRest, hDefR,
                    bind_assoc, pure_bind]
                  refine bind_congr fun mk => ?_
                  split_ifs <;> rfl
                simp only [simulateQ_bind, StateT.run_bind, hTryRun, bind_assoc]
                refine CplExp_left_const sampleMessageKeys80 fun mk _ => ?_
                simp only [pure_bind, simulateQ_pure, StateT.run_pure]
                have hFr' : ∀ idx, muSt.nextKey + 1 ≤ idx →
                    ((muSt.nextKey, (st.keys.length, mk)) :: st.keys).lookup idx = none ∧ st.chal.lookup idx = none :=
                  fun idx hi => ⟨by rw [lookup_cons_ne_m5 (by omega)]; exact (hR.fresh_ge idx (by omega)).1,
                    (hR.fresh_ge idx (by omega)).2⟩
                have hId' : ∀ s0 ∈ jSt.mst.hyb.idealSessions,
                    ∃ idx r mk', muSt.sendKeys.lookup s0.sid = some idx ∧
                      ((muSt.nextKey, (st.keys.length, mk)) :: st.keys).lookup idx = some (r, mk') ∧
                      st.chal.lookup idx = some (s0.ad, s0.aeadCt) := fun s0 hs0 => by
                  obtain ⟨i0, r0, mk0, h1, h2, h3⟩ := hR.ideal_map s0 hs0
                  have hLt := (hR.send_lt _ (mem_of_lookup_eq_some_m5 h1)).1
                  exact ⟨i0, r0, mk0, h1, by rw [lookup_cons_ne_m5 (Nat.ne_of_lt hLt)]; exact h2, h3⟩
                have hSk' : ∀ k0 i0, (((s.sid, effSalt), muSt.nextKey) :: muSt.saltKeys).lookup k0 = some i0 →
                    st.chal.lookup i0 = none ∧ ∃ r0 mk0, ((muSt.nextKey, (st.keys.length, mk)) :: st.keys).lookup i0 = some (r0, mk0) := by
                  intro k0 i0 hLk0
                  by_cases hkEq : k0 = (s.sid, effSalt)
                  · subst hkEq; simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hLk0
                    subst hLk0; exact ⟨hFr.2, st.keys.length, mk, by simp⟩
                  · rw [lookup_cons_ne_m5 hkEq] at hLk0
                    obtain ⟨hC0, r0, mk0, hK0⟩ := hR.salt_map k0 i0 hLk0
                    have hLt := hR.salt_lt _ (mem_of_lookup_eq_some_m5 hLk0)
                    exact ⟨hC0, r0, mk0, by rw [lookup_cons_ne_m5 (Nat.ne_of_lt hLt)]; exact hK0⟩
                have hSkLt' : ∀ e ∈ ((s.sid, effSalt), muSt.nextKey) :: muSt.saltKeys, e.2 < muSt.nextKey + 1 := fun e he => by
                  rcases List.mem_cons.mp he with rfl | he'
                  · exact Nat.lt_succ_self _
                  · exact Nat.lt_succ_of_lt (hR.salt_lt e he')
                have hRanks' : ∀ e ∈ (muSt.nextKey, (st.keys.length, mk)) :: st.keys, e.2.1 < st.keys.length + 1 := fun e he => by
                  rcases List.mem_cons.mp he with rfl | he'
                  · exact Nat.lt_succ_self _
                  · exact Nat.lt_succ_of_lt (hR.ranks_lt e he')
                split_ifs
                · exact hFinStep none _ _ _ jSt.mst.mkSaltCache (((s.sid, effSalt), muSt.nextKey) :: muSt.saltKeys)
                    (muSt.nextKey + 1)
                    { keys := (muSt.nextKey, (st.keys.length, mk)) :: st.keys, chal := st.chal,
                      pending := (st.keys.length, aeadMacInput p.ad (etmBody p.msg.aeadCt),
                          etmTag p.msg.aeadCt) :: st.pending,
                      bad := st.bad }
                    jSt.nonB2RootKeys jSt.bornMkKeys (jSt.cntA + 1) jSt.pendB
                    hR.bad_false (by simp only [List.length_cons]; have := hR.pend_le; omega)
                    (by simp only [List.length_cons]; have := hR.keys_budget; omega)
                    hRanks'
                    (fun e he => by
                      rcases List.mem_cons.mp he with rfl | he'
                      · simp
                      · exact Nat.lt_succ_of_lt (hR.pend_lt e he'))
                    (fun e he => ⟨Nat.lt_succ_of_lt (hR.send_lt e he).1, (hR.send_lt e he).2⟩)
                    hSkLt' hFr' hId' hSk'
                · exact hFinStep none _ _ _ jSt.mst.mkSaltCache (((s.sid, effSalt), muSt.nextKey) :: muSt.saltKeys)
                    (muSt.nextKey + 1)
                    { st with keys := (muSt.nextKey, (st.keys.length, mk)) :: st.keys }
                    jSt.nonB2RootKeys jSt.bornMkKeys (jSt.cntA + 1) jSt.pendB
                    hR.bad_false (by dsimp only; have := hR.pend_le; omega)
                    (by simp only [List.length_cons]; have := hR.keys_budget; omega)
                    hRanks' (fun e he => Nat.lt_succ_of_lt (hR.pend_lt e he))
                    (fun e he => ⟨Nat.lt_succ_of_lt (hR.send_lt e he).1, (hR.send_lt e he).2⟩)
                    hSkLt' hFr' hId' hSk'
            · simp only [Bool.true_and, ↓reduceIte]
              by_cases hRep : (p.ad == s.ad && p.msg.aeadCt == s.aeadCt) = true
              · simp only [hRep, ↓reduceIte, pure_bind, simulateQ_pure, StateT.run_pure]
                exact hFinUnch (some (s.drKey, s.rk1, s.ck1_1, s.msgPlain)) _ _ _ _ _ _
              · -- Branch A1 (`sameSaltKey`, not replay):
                have hRepF : (p.ad == s.ad && p.msg.aeadCt == s.aeadCt) = false := Bool.eq_false_iff.mpr hRep
                simp only [hRepF, Bool.false_eq_true, ↓reduceIte]
                obtain ⟨idx, r, mk, hIdxS, hKeyEq, hChalEq⟩ := hR.ideal_map s hsMem
                rw [hIdxS]; dsimp only
                have hTry := hTryForgeExisting idx r mk hKeyEq (by
                  rw [hChalEq]; intro hEq; injection hEq with hPair; injection hPair with h1 h2; exact hRep (by simp [h1, h2]))
                simpa only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, pure_bind, bind_assoc] using hTry
      | none =>
        dsimp only [Option.map_none]
        simp only [evalHkdfOrRo, evalRootKdfOrRo, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          simulateQ_bind, StateT.run_bind, pOuter_unifMu_run, bind_map_left, bind_assoc]
        refine CplExp_same (AuthSubHops1to3.evalHkdfRoPure p.hstDec.base.roCache p.secrets) fun ⟨drKey, roCache'⟩ _ => ?_
        refine CplExp_same (AuthSubHops1to3.evalRootKdfRoPure p.hstDec.base.rootRoCache drKey.rootKey p.dhRatchet) fun ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩ _ => ?_
        cases p.isUncorruptedHonestSender
        · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind,
            pOuter_embedPrimMu_run, simulateQ_evalCorruptedTailMuPrim, map_pure, pure_bind,
            simulateQ_pure, StateT.run_pure]
          cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
          | none => simp only [pure_bind]; rw [← pOuter_embedPrimMu_run P defer]; exact hFinUnch none roCache' rootRoCache' _ _ _ _
          | some sp =>
            rcases sp with ⟨_, spqrSalt?⟩; dsimp only
            cases P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) p.ad p.msg.aeadCt with
            | none => simp only [pure_bind]; rw [← pOuter_embedPrimMu_run P defer]; exact hFinUnch none roCache' rootRoCache' _ _ _ _
            | some pt => simp only [pure_bind]; rw [← pOuter_embedPrimMu_run P defer]; exact hFinUnch (some (drKey, rk1, P.chainKdfNext ck1_0, pt)) roCache' rootRoCache' _ _ _ _
        · simp only [↓reduceIte, simulateQ_pure, StateT.run_pure, pure_bind]
          cases jSt.nonB2RootKeys.contains drKey.rootKey
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
            | none => simp only [pure_bind]; exact hFinUnch none roCache' rootRoCache' _ _ _ _
            | some sp => rcases sp with ⟨_, _⟩; simp only [pure_bind]; exact hFinUnch none roCache' rootRoCache' _ _ _ _
          · simp only [↓reduceIte, pure_bind]; exact hFinUnch none roCache' rootRoCache' _ _ _ _
    have hOther : ∀ (q : AuthQuery S) (nonB2' : List Bytes),
        ¬ isAuthSendQuery (.inr q) ∧ ¬ isAuthRecvQuery (.inr q) →
        CplExp (fun p q => p.1 = q.1 ∧ JointARel P E D p.2.1 p.2.2 q.2)
          ((simulateQ (pOuter P gen80 defer (fun _ _ => sampleBytes32))
              (embedPrimMu (stepAuthM5OtherPrim false S q muSt.mst) >>= fun (resp, mst') =>
                pure (resp, { muSt with mst := mst' }))).run st >>= fun z =>
            pure (z.1.1, (z.1.2, z.2)))
          (authM5Step .g4_fn false S P q jSt.mst >>= fun (resp, mst') =>
            pure (resp, { jSt with mst := mst', nonB2RootKeys := nonB2' })) := by
      intro q nonB2' hOth
      rw [simulateQ_bind, StateT.run_bind, pOuter_embedPrimMu_run, hR.mst_eq,
        ← stripMonAMst_cache P jSt.mst,
        simulateQ_stepAuthM5OtherPrim false P .g4_fn q (stripMonAMst P jSt.mst) hOth,
        evalAuthM5Other_strip P q jSt.mst hOth,
        bind_map_left, bind_map_left, bind_assoc]
      refine CplExp_same (authM5Step .g4_fn false S P q jSt.mst) fun x hx => ?_
      simp only [simulateQ_pure, StateT.run_pure, pure_bind, Prod.map]
      have hVx := authM5Step_other_preserves_valid .g4_fn false P q jSt.mst hOth hR.valid x hx
      have ⟨hUsed, hId⟩ := authM5Step_other_fields P q jSt.mst hOth x hx
      exact CplExp_pure ⟨rfl,
        { hR with
          mst_eq := rfl, valid := hVx,
          send_lt := fun e he => by rw [hUsed]; exact hR.send_lt e he,
          ideal_map := by rw [hId]; exact hR.ideal_map }⟩
    unfold stepAuthM5MuAPrim authM5JointStep
    cases gq with
    | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
      simp only [isAuthSendQuery, isAuthRecvQuery, ↓reduceIte]
      have hE : 0 < E := hSendPos trivial
      split
      · simp only [simulateQ_pure, StateT.run_pure, pure_bind]
        exact CplExp_pure ⟨rfl, { hR with keys_budget := by dsimp only; have := hR.keys_budget; omega }⟩
      · refine hSend _ ?_ hE u bundle m0 m1; trivial
    | recvOPK k j o msg =>
      simp only [isAuthSendQuery, isAuthRecvQuery, ↓reduceIte]
      have hD : 0 < D := hRecvPos trivial
      rw [simulateQ_bind, StateT.run_bind, pOuter_embedPrimMu_run, hR.mst_eq,
        simulateQ_prepareAuthM5RecvOPKPrim false S P k j o msg (stripMonAMst P jSt.mst)
          (stripMonAMst_valid P jSt.mst hR.valid) (stripMonAMst_adv P jSt.mst),
        prepareAuthM5RecvOPKPure_strip, map_pure, pure_bind]
      cases hPrep : prepareAuthM5RecvOPKPure false P k j o msg jSt.mst with
      | none =>
        simp only [Option.map_none, simulateQ_pure, StateT.run_pure, pure_bind]
        exact CplExp_pure ⟨rfl, { hR with keys_budget := by dsimp only; have := hR.keys_budget; omega }⟩
      | some p =>
        dsimp only [Option.map_some]
        have ⟨hTagHst, hVP⟩ := prepareAuthM5RecvOPKPure_valid false P k j o msg jSt.mst hR.valid hPrep
        have hFlds := prepareAuthM5RecvOPKPure_fieldsA P k j o msg jSt.mst hPrep
        exact hRecv p hD hFlds (fun res => authM5RecvTag_finishPure_preserves_valid false P p.tag res (by rw [hTagHst]; exact hVP))
    | recvNoOPK k j l msg =>
      simp only [isAuthSendQuery, isAuthRecvQuery, ↓reduceIte]
      have hD : 0 < D := hRecvPos trivial
      rw [simulateQ_bind, StateT.run_bind, pOuter_embedPrimMu_run, hR.mst_eq,
        simulateQ_prepareAuthM5RecvNoOPKPrim false S P k j l msg (stripMonAMst P jSt.mst)
          (stripMonAMst_valid P jSt.mst hR.valid) (stripMonAMst_adv P jSt.mst),
        prepareAuthM5RecvNoOPKPure_strip, map_pure, pure_bind]
      cases hPrep : prepareAuthM5RecvNoOPKPure false P k j l msg jSt.mst with
      | none =>
        simp only [Option.map_none, simulateQ_pure, StateT.run_pure, pure_bind]
        exact CplExp_pure ⟨rfl, { hR with keys_budget := by dsimp only; have := hR.keys_budget; omega }⟩
      | some p =>
        dsimp only [Option.map_some]
        have ⟨hTagHst, hVP⟩ := prepareAuthM5RecvNoOPKPure_valid false P k j l msg jSt.mst hR.valid hPrep
        have hFlds := prepareAuthM5RecvNoOPKPure_fieldsA P k j l msg jSt.mst hPrep
        exact hRecv p hD hFlds (fun res => authM5RecvTag_finishPure_preserves_valid false P p.tag res (by rw [hTagHst]; exact hVP))
    | roRootQuery rk dh =>
      simp only [isAuthSendQuery, isAuthRecvQuery, ↓reduceIte]
      exact hOther (.roRootQuery rk dh) (rk :: jSt.nonB2RootKeys) ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
    | roQuery _ | revealDhSecrets =>
      simp only [isAuthSendQuery, isAuthRecvQuery, ↓reduceIte]
      exact hOther _ jSt.nonB2RootKeys ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩
  have hCpl := CplExp_simulateQ_sendRecv
    (fun q => StateT.mk fun s : AuthM5MuAState S × PrfHmacMuState =>
      (simulateQ (pOuter P gen80 defer (fun _ _ => sampleBytes32)) (stepAuthM5MuAPrim S q s.1)).run s.2 >>= fun z =>
        pure (z.1.1, (z.1.2, z.2)))
    (fun q => StateT.mk (authM5JointStep S P q))
    (fun E D s1 jSt => JointARel P E D s1.1 s1.2 jSt)
    hStep A.1.run S.N_send_tot S.N_recv_tot A.2.2.1 A.2.2.2.1
    (AuthM5MuAState.empty S secb, {}) (AuthM5JointState.empty S secb)
    { mst_eq := rfl, valid := validAuthM5_empty S P secb, bad_false := rfl, pend_le := Nat.zero_le _,
      keys_budget := by change 0 + S.N_send_tot + S.N_recv_tot ≤ S.N_send_tot + S.N_recv_tot; omega,
      ranks_lt := by simp, pend_lt := by simp, send_lt := by simp [AuthM5MuAState.empty],
      salt_lt := by simp [AuthM5MuAState.empty], fresh_ge := fun _ _ => ⟨rfl, rfl⟩,
      ideal_map := by simp [AuthM5JointState.empty, AuthM5State.empty, AuthHybridState.empty],
      salt_map := by simp [AuthM5MuAState.empty] }
  rw [evalDist_bind_true_eq_probExpect_gen, probExpect_bind]
  simp only [probExpect_pure]
  refine hCpl
    (fun p => 𝒟[pFinish (fun _ _ => sampleBytes32) p.2.2.pending (pendPts p.2.2.pending) >>= fun hit =>
      pure (p.2.2.bad || hit)] {true})
    (fun q => (q.2.cntA : ℝ≥0∞) * hdEps)
    (fun p q ⟨_, E', D', hRel⟩ => ?_)
  rw [hRel.bad_false, pFinish_unif_eq_hdFin]
  simp only [Bool.false_or, bind_pure]
  have hExp : 𝒟[hdFin p.2.2.pending (pendPts p.2.2.pending)] {true} =
      probExpect (hdFin p.2.2.pending (pendPts p.2.2.pending)) hdInd := by
    conv_lhs => rw [← bind_pure (hdFin p.2.2.pending (pendPts p.2.2.pending))]
    rw [evalDist_bind_true_eq_probExpect_gen]
    congr 1; funext b; cases b <;> simp [hdInd]
  rw [hExp]
  refine (hd_fin_bound p.2.2.pending (pendPts p.2.2.pending)).trans ?_
  have hCntLe := hd_cnt_sum_le (pendPts p.2.2.pending) (List.nodup_dedup _) p.2.2.pending
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCntLe.trans hRel.pend_le) zero_le

/-- **Joint ideal-RF forgery tail bound:** Because Branch A and Branch B are pointwise disjoint on
    every receive of `G4_unifSend`, their combined ideal-RF guessing probabilities sum to at most
    `S.N_recv_tot / 2^64`. -/
theorem joint_ideal_rf_tail_le (S : Setup) (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (hSess : 0 < S.N_sess_tot) :
    gProb P false (fun r => r ≤ S.N_sess_tot - 1) unifTag (aeadMuIntReductionAuthM5_A S b A) +
      ∑ j_mk ∈ Finset.range S.N_recv_tot, (𝒟[prfHmacBExp false S P j_mk A.1] {true}).toReal ≤
      (S.N_recv_tot : ℝ) / (2 : ℝ) ^ 64 := by
  have hA := gProb_last_monA_le_expect_cntA S P b A hSess
  have hBTop : probExpect (runAuthM5JointCounts S P A.1)
      (fun jSt => ∑ j_mk ∈ Finset.range S.N_recv_tot,
        ((jSt.pendB.countP (fun e => e.1 == j_mk) : ℕ) : ℝ≥0∞) * hdEps) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top S.N_recv_tot) hdEps_ne_top) ?_
    refine probExpect_const_le_of_support _ _ _ fun jSt hjSt => ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum]
    have hBud := support_runAuthM5JointCounts_budget S P b A jSt hjSt
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : ∑ j_mk ∈ Finset.range S.N_recv_tot, jSt.pendB.countP (fun e => e.1 == j_mk) ≤ S.N_recv_tot)) zero_le
  have hB : ∑ j_mk ∈ Finset.range S.N_recv_tot, (𝒟[prfHmacBExp false S P j_mk A.1] {true}).toReal ≤
      (probExpect (runAuthM5JointCounts S P A.1)
        (fun jSt => ∑ j_mk ∈ Finset.range S.N_recv_tot,
          ((jSt.pendB.countP (fun e => e.1 == j_mk) : ℕ) : ℝ≥0∞) * hdEps)).toReal := by
    rw [← ENNReal.toReal_sum (fun _ _ => MeasureTheory.measure_ne_top _ _)]
    refine ENNReal.toReal_mono hBTop ?_
    rw [probExpect_finset_sum]
    exact Finset.sum_le_sum fun j_mk _ => prob_prfHmacBExp_false_le_expect_cntB S P A.1 j_mk
  have hATop : probExpect (runAuthM5JointCounts S P A.1) (fun jSt => (jSt.cntA : ℝ≥0∞) * hdEps) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top S.N_recv_tot) hdEps_ne_top) ?_
    refine probExpect_const_le_of_support _ _ _ fun jSt hjSt => ?_
    have hBud := support_runAuthM5JointCounts_budget S P b A jSt hjSt
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : jSt.cntA ≤ S.N_recv_tot)) zero_le
  have hSumLe :
      probExpect (runAuthM5JointCounts S P A.1) (fun jSt => (jSt.cntA : ℝ≥0∞) * hdEps) +
      probExpect (runAuthM5JointCounts S P A.1)
        (fun jSt => ∑ j_mk ∈ Finset.range S.N_recv_tot,
          ((jSt.pendB.countP (fun e => e.1 == j_mk) : ℕ) : ℝ≥0∞) * hdEps) ≤
      (S.N_recv_tot : ℝ≥0∞) * hdEps := by
    rw [← hd_probExpect_add]
    refine probExpect_const_le_of_support _ _ _ fun jSt hjSt => ?_
    rw [← Finset.sum_mul, ← add_mul, ← Nat.cast_sum, ← Nat.cast_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast support_runAuthM5JointCounts_budget S P b A jSt hjSt) zero_le
  have hReal : ((S.N_recv_tot : ℝ≥0∞) * hdEps).toReal = (S.N_recv_tot : ℝ) / (2 : ℝ) ^ 64 := by
    unfold hdEps
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat, div_eq_mul_inv]
  have hComb :
      (probExpect (runAuthM5JointCounts S P A.1) (fun jSt => (jSt.cntA : ℝ≥0∞) * hdEps)).toReal +
      (probExpect (runAuthM5JointCounts S P A.1)
        (fun jSt => ∑ j_mk ∈ Finset.range S.N_recv_tot,
          ((jSt.pendB.countP (fun e => e.1 == j_mk) : ℕ) : ℝ≥0∞) * hdEps)).toReal ≤
      (S.N_recv_tot : ℝ) / (2 : ℝ) ^ 64 := by
    rw [← ENNReal.toReal_add hATop hBTop, ← hReal]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hdEps_ne_top) hSumLe
  linarith

/-! ## Section 3: Joint `2 * S.N_sess_tot`-arm `prfHmacReductionAuthM5` and `G3.8_send → G4_fn` -/

/-- Joint `2 * S.N_sess_tot`-arm `PrfHmacAdv` multiplexing:
    - `idx < S.N_sess_tot`: Branch-A `prfAfterRun idx (aeadMuIntReductionAuthM5_A S b A)`
    - `S.N_sess_tot ≤ idx < S.N_sess_tot + S.N_send_tot`: ideal-send tag arm `prfHmacSendTagArm`
    - `S.N_sess_tot + S.N_send_tot ≤ idx < 2 * S.N_sess_tot`: Branch-B arm `prfHmacBArm`. -/
@[expose] def prfHmacReductionAuthM5 (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : PrfHmacAdv where
  run :=
    prfHmacUnif (sampleIndexRange (2 * S.N_sess_tot)) >>= fun idx =>
      if idx < S.N_sess_tot then
        prfAfterRun idx (aeadMuIntReductionAuthM5_A S b A)
      else if idx < S.N_sess_tot + S.N_send_tot then
        prfHmacSendTagArm S (idx - S.N_sess_tot) A.1
      else if idx < 2 * S.N_sess_tot then
        prfHmacBArm S (idx - S.N_sess_tot - S.N_send_tot) A.1
      else
        pure false
  q_prf := S.N_recv_tot + 1
  q_prim := primQueryBudget S b

theorem prfHmacReductionAuthM5_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    (prfHmacReductionAuthM5 S b A).Bounded := by
  have hB := aeadMuIntReductionAuthM5_A_bounded S b A
  have hQ : (aeadMuIntReductionAuthM5_A S b A).q_enc + (aeadMuIntReductionAuthM5_A S b A).q_dec =
      S.N_sess_tot := rfl
  constructor
  · unfold prfHmacReductionAuthM5; dsimp only
    refine isQueryBoundP_bind_le (S.N_recv_tot + 1) (isQueryBoundP_embedPrim_right (embedUnif _)) (fun idx => ?_) (by omega)
    split_ifs with h1 h2 h3
    · exact isQueryBoundP_prfAfterRun_prf idx _ hB (by rw [hQ]; exact h1)
    · exact (isQueryBoundP_prfHmacSendTagArm_right S (idx - S.N_sess_tot) A.1).mono (by omega)
    · exact (isQueryBoundP_prfHmacBArm_right S b (idx - S.N_sess_tot - S.N_send_tot) A).mono (by omega)
    · exact (isQueryBoundP_pure _ false 0).mono (Nat.zero_le _)
  · unfold prfHmacReductionAuthM5; dsimp only
    refine isQueryBoundP_bind_le (primQueryBudget S b) (isQueryBoundP_prfHmacUnif_prim' _) (fun idx => ?_) (by omega)
    split_ifs with h1 h2 h3
    · have hP := isQueryBoundP_prfAfterRun_prim idx (aeadMuIntReductionAuthM5_A S b A) hB
      have hPrimLe : (aeadMuIntReductionAuthM5_A S b A).q_prim +
          (aeadMuIntReductionAuthM5_A S b A).q_enc + (aeadMuIntReductionAuthM5_A S b A).q_dec ≤
          primQueryBudget S b := by
        change b.q_total * (S.N_dh * 26 + 18) + S.N_send_tot + S.N_recv_tot ≤ primQueryBudget S b
        unfold primQueryBudget
        have h1' : S.N_dh * 26 + 18 ≤ 16 * (5 * S.N_dh + S.N_sess_tot + 12) := by omega
        have h2' : S.N_send_tot + S.N_recv_tot ≤ 16 * (5 * S.N_dh + S.N_sess_tot + 12) := by
          change S.N_sess_tot ≤ _; omega
        have h3' : b.q_total * (S.N_dh * 26 + 18) ≤
            b.q_total * (16 * (5 * S.N_dh + S.N_sess_tot + 12)) := Nat.mul_le_mul_left _ h1'
        calc b.q_total * (S.N_dh * 26 + 18) + S.N_send_tot + S.N_recv_tot
            = b.q_total * (S.N_dh * 26 + 18) + (S.N_send_tot + S.N_recv_tot) := by omega
          _ ≤ b.q_total * (16 * (5 * S.N_dh + S.N_sess_tot + 12)) +
              16 * (5 * S.N_dh + S.N_sess_tot + 12) := Nat.add_le_add h3' h2'
          _ = 16 * (b.q_total + 1) * (5 * S.N_dh + S.N_sess_tot + 12) := by ring
      exact hP.mono hPrimLe
    · exact isQueryBoundP_prfHmacSendTagArm_prim S b (idx - S.N_sess_tot) A
    · exact isQueryBoundP_prfHmacBArm_prim S b (idx - S.N_sess_tot - S.N_send_tot) A
    · exact (isQueryBoundP_pure _ false 0).mono (Nat.zero_le _)

private theorem sum_range_split3 (a b c : Nat) (f : Nat → ℝ) :
    ∑ i ∈ Finset.range (a + b + c), f i =
      ∑ i ∈ Finset.range a, f i +
      ∑ i ∈ Finset.range b, f (a + i) +
      ∑ i ∈ Finset.range c, f (a + b + i) := by
  rw [Finset.sum_range_add, Finset.sum_range_add]

/-- **Hop `G3.8_send → G4_fn` (complete Audit M5 forgery elimination bound):**
    Assembles Case-A (`DH1`) `GapDhWithSign`, Case-B2 root-KDF RO collision, recv-side `PrfChainKey`
    and `PrfMsgKeys`, the joint `2 * S.N_sess_tot`-arm `PrfHmac` reduction `prfHmacReductionAuthM5`,
    and the joint `S.N_recv_tot / 2^64` ideal-RF guessing tail. -/
theorem authM5_hop_G3_8_G4_fn_le (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (A : BoundedAdv (AuthAdversary S) b) :
    |authM5Adv .g3_8_send S P A.1 - authM5Adv .g4_fn S P A.1| ≤
      2 * ((S.N_spk_tot : ℝ) * (S.N_id : ℝ) *
        GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgAuth1KeyGapDhRecvAdv S b A)) +
      2 * ((S.N_recv_tot : ℝ) * ((b.q_roRoot : ℝ) + (S.N_sess_tot : ℝ)) / (2 : ℝ) ^ 256) +
      2 * ((S.N_recv_tot : ℝ) * (PrfChainKey P (prfCkRecvReductionAuth1Key S b A)).toReal) +
      2 * ((S.N_recv_tot : ℝ) * (PrfMsgKeys P (prfMkRecvReductionAuth1Key S b A)).toReal) +
      2 * (2 * (S.N_sess_tot : ℝ) * (PrfHmac P (prfHmacReductionAuthM5 S b A)).toReal +
        (S.N_recv_tot : ℝ) / (2 : ℝ) ^ 64) := by
  have hMon := authM5_g3_8_to_monA_monB_le S b P hP A
  have hMonA := aeadMuIntCtxt_monA_le_sum_prfW S P hP b A
  have hSendTag := authM5_monB_to_unifSend_eq S P hP A.1
  have hSlot := authM5_monB_unifSend_le S P hP.toWellFormedPrimitivesδ b A
  have hSessEq : S.N_sess_tot = S.N_send_tot + S.N_recv_tot := rfl
  rcases Nat.eq_zero_or_pos S.N_sess_tot with hZero | hPos
  · have hS0 : S.N_send_tot = 0 := by omega
    have hR0 : S.N_recv_tot = 0 := by omega
    simp only [hZero, hS0, hR0, Finset.range_zero, Finset.sum_empty, lt_irrefl, ↓reduceIte,
      add_zero, Nat.cast_zero, zero_mul, zero_div] at hMon hMonA hSendTag hSlot ⊢
    have hPrfNN : 0 ≤ (PrfHmac P (prfHmacReductionAuthM5 S b A)).toReal := ENNReal.toReal_nonneg
    linarith
  · simp only [hPos, ↓reduceIte] at hMonA
    have hMkLe : ∑ j_mk ∈ Finset.range S.N_recv_tot, (𝒟[runAuthM5MkBirth S P A.1 j_mk] {true}).toReal ≤
        ∑ j_mk ∈ Finset.range S.N_recv_tot,
          ((𝒟[prfHmacBExp true S P j_mk A.1] {true}).toReal -
           (𝒟[prfHmacBExp false S P j_mk A.1] {true}).toReal) +
        ∑ j_mk ∈ Finset.range S.N_recv_tot, (𝒟[prfHmacBExp false S P j_mk A.1] {true}).toReal := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j_mk _ => ?_
      have h1 := prob_mkBirth_le_prfHmacBExp_real S P hP.toWellFormedPrimitivesδ A.1 j_mk
      linarith
    have hTail := joint_ideal_rf_tail_le S P b A hPos
    -- Express the combined `2 * S.N_sess_tot` PRF sum in terms of `PrfHmac P (prfHmacReductionAuthM5 S b A)`:
    let armExp (bit : Bool) (idx : Nat) : ProbComp Bool :=
      if idx < S.N_sess_tot then
        prfW P bit (aeadMuIntReductionAuthM5_A S b A) idx
      else if idx < S.N_sess_tot + S.N_send_tot then
        prfHmacSendTagExp bit S P (idx - S.N_sess_tot) A.1
      else if idx < 2 * S.N_sess_tot then
        prfHmacBExp bit S P (idx - S.N_sess_tot - S.N_send_tot) A.1
      else
        pure false
    let fBranch (bit : Bool) : ProbComp Bool :=
      sampleIndexRange (2 * S.N_sess_tot) >>= armExp bit
    have hPrfEq : (PrfHmac P (prfHmacReductionAuthM5 S b A)).toReal =
        |(𝒟[fBranch true] {true}).toReal - (𝒟[fBranch false] {true}).toReal| := by
      unfold PrfHmac
      rw [prfHmacExp_eq]
      have hDist :
          𝒟[do let bit ← $ᵗ Bool; let k ← sampleBytes32
               let (b', _) ← (simulateQ (prfFullImpl P bit k) (prfHmacReductionAuthM5 S b A).run).run []
               return (b' == bit)] =
          𝒟[do let bit ← $ᵗ Bool; let b' ← fBranch bit; return (b' == bit)] := by
        refine OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool) _ _ fun bit _ => ?_
        have hBranch :
            𝒟[sampleBytes32 >>= fun k =>
                (simulateQ (prfFullImpl P bit k) (prfHmacReductionAuthM5 S b A).run).run [] >>= fun z =>
                  pure z.1] =
            𝒟[fBranch bit] := by
          unfold prfHmacReductionAuthM5 fBranch; dsimp only
          have hSwap :
              (sampleBytes32 >>= fun k =>
                (simulateQ (prfFullImpl P bit k)
                  (prfHmacUnif (sampleIndexRange (2 * S.N_sess_tot)) >>= fun idx =>
                    if idx < S.N_sess_tot then prfAfterRun idx (aeadMuIntReductionAuthM5_A S b A)
                    else if idx < S.N_sess_tot + S.N_send_tot then prfHmacSendTagArm S (idx - S.N_sess_tot) A.1
                    else if idx < 2 * S.N_sess_tot then prfHmacBArm S (idx - S.N_sess_tot - S.N_send_tot) A.1
                    else pure false)).run [] >>= fun z => pure z.1) =
              (sampleBytes32 >>= fun k =>
                sampleIndexRange (2 * S.N_sess_tot) >>= fun idx =>
                  (simulateQ (prfFullImpl P bit k)
                    (if idx < S.N_sess_tot then prfAfterRun idx (aeadMuIntReductionAuthM5_A S b A)
                     else if idx < S.N_sess_tot + S.N_send_tot then prfHmacSendTagArm S (idx - S.N_sess_tot) A.1
                     else if idx < 2 * S.N_sess_tot then prfHmacBArm S (idx - S.N_sess_tot - S.N_send_tot) A.1
                     else pure false)).run [] >>= fun z => pure z.1) := by
            refine bind_congr fun k => ?_
            rw [simulateQ_bind, StateT.run_bind, sim_prfFull_unif', bind_map_left, bind_assoc]
          rw [hSwap, OracleComp.evalDist_bind_bind_swap sampleBytes32 (sampleIndexRange (2 * S.N_sess_tot))]
          refine OracleComp.evalDist_bind_congr_of_support (sampleIndexRange (2 * S.N_sess_tot)) _ _ fun idx _ => ?_
          dsimp only [armExp]
          split_ifs
          · rfl
          · rfl
          · rfl
          · simp only [simulateQ_pure, StateT.run_pure, pure_bind]
            exact OracleComp.evalDist_bind_const sampleBytes32 (pure false)
        have hL :
            𝒟[sampleBytes32 >>= fun k =>
                (simulateQ (prfFullImpl P bit k) (prfHmacReductionAuthM5 S b A).run).run [] >>= fun z =>
                  pure (z.1 == bit)] =
            𝒟[(sampleBytes32 >>= fun k =>
                (simulateQ (prfFullImpl P bit k) (prfHmacReductionAuthM5 S b A).run).run [] >>= fun z =>
                  pure z.1) >>= fun b' => pure (b' == bit)] := by
          simp only [bind_assoc, pure_bind]
        rw [hL, evalDist_bind_eq_of_evalDist_eq hBranch]
      rw [hDist, evalDist_bool_coin_eq_abs_sub fBranch]
    have h2Pos : 0 < 2 * S.N_sess_tot := by omega
    have h2RPos : (0 : ℝ) < (2 * S.N_sess_tot : ℝ) := by exact_mod_cast h2Pos
    have hFT := evalDist_sampleIndexRange_bind_true (2 * S.N_sess_tot) h2Pos (armExp true)
    have hFF := evalDist_sampleIndexRange_bind_true (2 * S.N_sess_tot) h2Pos (armExp false)
    have hSumEq :
        ∑ idx ∈ Finset.range (2 * S.N_sess_tot),
          ((𝒟[armExp true idx] {true}).toReal - (𝒟[armExp false idx] {true}).toReal) =
        (∑ r ∈ Finset.range S.N_sess_tot,
          ((𝒟[prfW P true (aeadMuIntReductionAuthM5_A S b A) r] {true}).toReal -
           (𝒟[prfW P false (aeadMuIntReductionAuthM5_A S b A) r] {true}).toReal)) +
        (∑ sIdx ∈ Finset.range S.N_send_tot,
          ((𝒟[prfHmacSendTagExp true S P sIdx A.1] {true}).toReal -
           (𝒟[prfHmacSendTagExp false S P sIdx A.1] {true}).toReal)) +
        (∑ j_mk ∈ Finset.range S.N_recv_tot,
          ((𝒟[prfHmacBExp true S P j_mk A.1] {true}).toReal -
           (𝒟[prfHmacBExp false S P j_mk A.1] {true}).toReal)) := by
      have hTwo : 2 * S.N_sess_tot = S.N_sess_tot + S.N_send_tot + S.N_recv_tot := by omega
      rw [hTwo, sum_range_split3]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun r hr => ?_
          have hLt : r < S.N_sess_tot := Finset.mem_range.mp hr
          simp only [armExp, hLt, ↓reduceIte]
        · refine Finset.sum_congr rfl fun sIdx hs => ?_
          have hLt : sIdx < S.N_send_tot := Finset.mem_range.mp hs
          have h1 : ¬ (S.N_sess_tot + sIdx < S.N_sess_tot) := by omega
          have h2 : S.N_sess_tot + sIdx < S.N_sess_tot + S.N_send_tot := by omega
          have hSub : S.N_sess_tot + sIdx - S.N_sess_tot = sIdx := by omega
          simp only [armExp, h1, h2, hSub, ↓reduceIte]
      · refine Finset.sum_congr rfl fun j_mk hj => ?_
        have hLt : j_mk < S.N_recv_tot := Finset.mem_range.mp hj
        have h1 : ¬ (S.N_sess_tot + S.N_send_tot + j_mk < S.N_sess_tot) := by omega
        have h2 : ¬ (S.N_sess_tot + S.N_send_tot + j_mk < S.N_sess_tot + S.N_send_tot) := by omega
        have h3 : S.N_sess_tot + S.N_send_tot + j_mk < 2 * S.N_sess_tot := by omega
        have hSub : S.N_sess_tot + S.N_send_tot + j_mk - S.N_sess_tot - S.N_send_tot = j_mk := by omega
        simp only [armExp, h1, h2, h3, hSub, ↓reduceIte]
    have hPrfSumLe :
        (∑ r ∈ Finset.range S.N_sess_tot,
          ((𝒟[prfW P true (aeadMuIntReductionAuthM5_A S b A) r] {true}).toReal -
           (𝒟[prfW P false (aeadMuIntReductionAuthM5_A S b A) r] {true}).toReal)) +
        (∑ sIdx ∈ Finset.range S.N_send_tot,
          ((𝒟[prfHmacSendTagExp true S P sIdx A.1] {true}).toReal -
           (𝒟[prfHmacSendTagExp false S P sIdx A.1] {true}).toReal)) +
        (∑ j_mk ∈ Finset.range S.N_recv_tot,
          ((𝒟[prfHmacBExp true S P j_mk A.1] {true}).toReal -
           (𝒟[prfHmacBExp false S P j_mk A.1] {true}).toReal)) ≤
        2 * (S.N_sess_tot : ℝ) * (PrfHmac P (prfHmacReductionAuthM5 S b A)).toReal := by
      rw [← hSumEq, hPrfEq]
      have hDiff : (𝒟[fBranch true] {true}).toReal - (𝒟[fBranch false] {true}).toReal =
          (∑ idx ∈ Finset.range (2 * S.N_sess_tot),
            ((𝒟[armExp true idx] {true}).toReal - (𝒟[armExp false idx] {true}).toReal)) /
          (2 * (S.N_sess_tot : ℝ)) := by
        dsimp only [fBranch]
        rw [hFT, hFF, ← sub_div, ← Finset.sum_sub_distrib]
        congr 1; push_cast; ring
      have hLeAbs : (𝒟[fBranch true] {true}).toReal - (𝒟[fBranch false] {true}).toReal ≤
          |(𝒟[fBranch true] {true}).toReal - (𝒟[fBranch false] {true}).toReal| := le_abs_self _
      conv_lhs at hLeAbs => rw [hDiff]
      rw [div_le_iff₀ h2RPos] at hLeAbs
      linarith
    linarith

end Proofs.SignalPqxdh.Security
