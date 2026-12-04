/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthLegWP  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-!
# Sound Weakest-Precondition Evaluator `MkLegWP` for `mapComp tlPrfMk` (`AuthMkSimWP`)

Untrusted, proofs only (`Computational/Proofs/`, `std3` axioms only).

Proves `compQFit A Q (mapComp tlPrfMk c) (embedEnv ρ)` and `gsupp` postconditions simultaneously
for any `c : Comp pqxdhOps LegacyCosted.pqPrfMkIface Γ t` without unfolding `mapComp`, and reduces
`liftPrimComp` directly to `AuthLegWP.LegWP`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimWP

open OracleComp OracleSpec
open _root_.ReductionDsl (Comp Env Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh.Costed (pqPrfMkIface)
open _root_.SignalPqxdh.LegacyCosted (PSamp pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (liftPrimComp)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiPrfMk embedEnv embedTy embedVal mapAuthPrimQuery
  mapComp mapExpr_eval mapSamp projVal projVal_embedVal embedVal_projVal tlPrfMk)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_coins_subset gsupp_findML_mem
  gsupp_query_inr_subset mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (word256ToBytes_length)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthLegacyBridge (sampleIndex_support_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthLegWP (LegWP SampOk pullAns)

/-- Pullback of any `AnsPred pqPrfMkIface` onto `LegacyCosted.pqPrfMkIface.Tag`. -/
@[expose] def pullMkAns (A : AnsPred pqPrfMkIface) :
    (g : SignalPqxdh.LegacyCosted.pqPrfMkIface.Tag) →
    (SignalPqxdh.LegacyCosted.pqPrfMkIface.dom g).denote →
    (SignalPqxdh.LegacyCosted.pqPrfMkIface.cod g).denote → Prop
  | .inl t, x, y => pullAns (fun t' x' y' => A (.inl t') x' y') t x y
  | .inr s, x, y => A (.inr s) (embedVal _ x) (embedVal _ y)

/-- Pullback of any query-domain predicate `Q` on `pqPrfMkIface.Tag` onto legacy tags. -/
@[expose] def pullMkDom (Q : ∀ g : pqPrfMkIface.Tag, (pqPrfMkIface.dom g).denote → Prop) :
    (g : SignalPqxdh.LegacyCosted.pqPrfMkIface.Tag) →
    (SignalPqxdh.LegacyCosted.pqPrfMkIface.dom g).denote → Prop
  | .inl .x25519, x => Q (.inl (.inl .x25519)) x
  | .inl .x25519Base, x => Q (.inl (.inl .x25519Base)) x
  | .inl .isCanonical, x => Q (.inl (.inl .isCanonical)) x
  | .inl .pow8, x => Q (.inl (.inl .pow8)) x
  | .inl .sigPkGen, x => Q (.inl (.inl .sigPkGen)) x
  | .inl (.sigSign m), x => Q (.inl (.inl (.sigSign m))) x
  | .inl (.sigVerify m), x => Q (.inl (.inl (.sigVerify m))) x
  | .inl .kemKeyGen, x => Q (.inl (.inl .kemKeyGen)) x
  | .inl .kemEncaps, x => Q (.inl (.inl .kemEncaps)) x
  | .inl .kemDecaps, x => Q (.inl (.inl .kemDecaps)) x
  | .inl (.hkdfDerive96 w), x => Q (.inl (.inl (.hkdfDerive96 w))) x
  | .inl .rootCreateChain, x => Q (.inl (.inr .rootCreateChain)) x
  | .inl .chainKdfSeed, x => Q (.inl (.inr .chainKdfSeed)) x
  | .inl .chainKdfNext, x => Q (.inl (.inr .chainKdfNext)) x
  | .inl (.spqrInitSend p c), x => Q (.inl (.inr (.spqrInitSend p c))) x
  | .inl (.spqrInitRecv p c), x => Q (.inl (.inr (.spqrInitRecv p c))) x
  | .inl (.deriveMsgKeys s), x => Q (.inl (.inr (.deriveMsgKeys s))) (embedVal _ x)
  | .inl (.aeadEnc a m c), x => Q (.inl (.inr (.aeadEnc a m c))) x
  | .inl (.aeadDec a c m), x => Q (.inl (.inr (.aeadDec a c m))) x
  | .inr s, x => Q (.inr s) (embedVal _ x)

/-- Weakest-precondition over-approximation for `Comp pqxdhOps LegacyCosted.pqPrfMkIface`. -/
@[expose] def MkLegWP
    (gAns : ∀ g : SignalPqxdh.LegacyCosted.pqPrfMkIface.Tag,
      (SignalPqxdh.LegacyCosted.pqPrfMkIface.dom g).denote →
      (SignalPqxdh.LegacyCosted.pqPrfMkIface.cod g).denote → Prop)
    (gQ : ∀ g : SignalPqxdh.LegacyCosted.pqPrfMkIface.Tag,
      (SignalPqxdh.LegacyCosted.pqPrfMkIface.dom g).denote → Prop) :
    {Γ : List (Ty pqSig)} → {t : Ty pqSig} →
    Comp pqxdhOps SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t → Env Γ → (t.denote → Prop) → Prop
  | _, _, .ret e, ρ, P => P (e.eval ρ)
  | _, _, .sample s _, _, P => ∀ x : s.ty.denote, SampOk s x → P x
  | _, _, .query g e, ρ, P =>
      gQ g (e.eval ρ) ∧ ∀ y, gAns g (e.eval ρ) y → P y
  | _, _, .bind c k, ρ, P =>
      MkLegWP gAns gQ c ρ (fun x => MkLegWP gAns gQ k (.cons x ρ) P)
  | _, _, .ite b c d, ρ, P =>
      if b.eval ρ then MkLegWP gAns gQ c ρ P else MkLegWP gAns gQ d ρ P
  | _, _, .caseOpt e n s, ρ, P =>
      match e.eval ρ with
      | none => MkLegWP gAns gQ n ρ P
      | some x => MkLegWP gAns gQ s (.cons x ρ) P
  | _, _, .caseSum e l r, ρ, P =>
      match e.eval ρ with
      | .inl x => MkLegWP gAns gQ l (.cons x ρ) P
      | .inr x => MkLegWP gAns gQ r (.cons x ρ) P
  | _, _, .findM _ l p, ρ, P =>
      (∀ x ∈ l.eval ρ, MkLegWP gAns gQ p (.cons x ρ) (fun _ => True)) ∧
      P none ∧ (∀ x ∈ l.eval ρ, P (some x))
  | _, _, .anyM _ l p, ρ, P =>
      (∀ x ∈ l.eval ρ, MkLegWP gAns gQ p (.cons x ρ) (fun _ => True)) ∧
      P false ∧ P true
  | _, _, .mapM _ l f, ρ, P =>
      (∀ x ∈ l.eval ρ, MkLegWP gAns gQ f (.cons x ρ) (fun _ => True)) ∧ (∀ ys, P ys)
  | _, _, .consumeFirstM _ l p _, ρ, P =>
      (∀ x ∈ l.eval ρ, MkLegWP gAns gQ p (.cons x ρ) (fun _ => True)) ∧ (∀ y, P y)
  | _, _, .iter _ _ body, ρ, P =>
      (∀ a, MkLegWP gAns gQ body (.cons a ρ) (fun _ => True)) ∧ (∀ y, P y)
  | _, _, .foldM _ l _ f, ρ, P =>
      (∀ x ∈ l.eval ρ, ∀ acc, MkLegWP gAns gQ f (.cons x (.cons acc ρ)) (fun _ => True)) ∧
      (∀ y, P y)

theorem MkLegWP.mono {gAns gQ} {Γ : List (Ty pqSig)} {t : Ty pqSig} :
    (c : Comp pqxdhOps SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t) →
    {ρ : Env Γ} → {P Q : t.denote → Prop} →
    (∀ x, P x → Q x) → MkLegWP gAns gQ c ρ P → MkLegWP gAns gQ c ρ Q
  | .ret _, _, _, _, hPQ, h => hPQ _ h
  | .sample _ _, _, _, _, hPQ, h => fun x hx => hPQ _ (h x hx)
  | .query _ _, _, _, _, hPQ, h => ⟨h.1, fun y hy => hPQ _ (h.2 y hy)⟩
  | .bind c k, _, _, _, hPQ, h => MkLegWP.mono c (fun _ hx => MkLegWP.mono k hPQ hx) h
  | .ite b c d, ρ, _, _, hPQ, h => by
      dsimp only [MkLegWP] at h ⊢
      split_ifs with hb
      · exact MkLegWP.mono c hPQ (by simpa [hb] using h)
      · exact MkLegWP.mono d hPQ (by simpa [hb] using h)
  | .caseOpt e n s, ρ, _, _, hPQ, h => by
      dsimp only [MkLegWP] at h ⊢
      cases he : e.eval ρ with
      | none => exact MkLegWP.mono n hPQ (by simpa [he] using h)
      | some x => exact MkLegWP.mono s hPQ (by simpa [he] using h)
  | .caseSum e l r, ρ, _, _, hPQ, h => by
      dsimp only [MkLegWP] at h ⊢
      cases he : e.eval ρ with
      | inl x => exact MkLegWP.mono l hPQ (by simpa [he] using h)
      | inr x => exact MkLegWP.mono r hPQ (by simpa [he] using h)
  | .findM _ _ _, _, _, _, hPQ, h => ⟨h.1, hPQ _ h.2.1, fun x hx => hPQ _ (h.2.2 x hx)⟩
  | .anyM _ _ _, _, _, _, hPQ, h => ⟨h.1, hPQ _ h.2.1, hPQ _ h.2.2⟩
  | .mapM _ _ _, _, _, _, hPQ, h => ⟨h.1, fun ys => hPQ _ (h.2 ys)⟩
  | .consumeFirstM _ _ _ _, _, _, _, hPQ, h => ⟨h.1, fun y => hPQ _ (h.2 y)⟩
  | .iter _ _ _, _, _, _, hPQ, h => ⟨h.1, fun y => hPQ _ (h.2 y)⟩
  | .foldM _ _ _ _, _, _, _, hPQ, h => ⟨h.1, fun y => hPQ _ (h.2 y)⟩

/-- `MkLegWP` reduces `liftPrimComp c` directly to `AuthLegWP.LegWP`! -/
theorem mkLegWP_liftPrimComp {gAns gQ}
    {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqPrimIface Γ t) :
    ∀ (ρ : Env Γ) (P : t.denote → Prop),
      LegWP (fun t0 x y => gAns (.inl t0) x y) (fun t0 x => gQ (.inl t0) x) c ρ P →
      MkLegWP gAns gQ (liftPrimComp (C := SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c) ρ P := by
  induction c with
  | ret _ | sample _ _ | query _ _ => intro _ _ h; exact h
  | bind c k ihc ihk =>
    intro ρ P h
    exact MkLegWP.mono (liftPrimComp c) (fun x hx => ihk (.cons x ρ) P hx) (ihc ρ _ h)
  | ite b c d ihc ihd =>
    intro ρ P h
    dsimp only [LegWP, liftPrimComp, MkLegWP] at h ⊢
    split_ifs with hb
    · exact ihc ρ P (by simpa [hb] using h)
    · exact ihd ρ P (by simpa [hb] using h)
  | caseOpt e n s ihn ihs =>
    intro ρ P h
    dsimp only [LegWP, liftPrimComp, MkLegWP] at h ⊢
    cases he : e.eval ρ with
    | none => exact ihn ρ P (by simpa [he] using h)
    | some x => exact ihs (.cons x ρ) P (by simpa [he] using h)
  | caseSum e l r ihl ihr =>
    intro ρ P h
    dsimp only [LegWP, liftPrimComp, MkLegWP] at h ⊢
    cases he : e.eval ρ with
    | inl x => exact ihl (.cons x ρ) P (by simpa [he] using h)
    | inr x => exact ihr (.cons x ρ) P (by simpa [he] using h)
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
    intro ρ _ h
    exact ⟨fun x hx => ih (.cons x ρ) _ (h.1 x hx), h.2⟩
  | iter _ _ _ ih =>
    intro ρ _ h
    exact ⟨fun a => ih (.cons a ρ) _ (h.1 a), h.2⟩
  | foldM _ _ _ _ ih =>
    intro ρ _ h
    exact ⟨fun x hx acc => ih (.cons x (.cons acc ρ)) _ (h.1 x hx acc), h.2⟩

private theorem gsupp_mapSamp_prfMk_ok (A : AnsPred pqPrfMkIface) {Γ : List (Ty pqAtomicSig)}
    (ρ : Env Γ) (s : PSamp) {y : (embedTy s.ty).denote}
    (hy : y ∈ gsupp pqPrfMkIface A (wireEval (mapSamp aiPrfMk s) ρ)) :
    SampOk s (projVal s.ty y) := by
  cases s with
  | bool => trivial
  | index k => exact sampleIndex_support_le k y (gsupp_coins_subset A _ hy)
  | bytes32 =>
    obtain ⟨v, _, hy⟩ := mem_gsupp_bind hy
    rw [mem_gsupp_pure hy]
    exact word256ToBytes_length v
  | random64 =>
    obtain ⟨v1, _, hy⟩ := mem_gsupp_bind hy
    obtain ⟨v0, _, hy⟩ := mem_gsupp_bind hy
    rw [mem_gsupp_pure hy]
    have h1 : (SignalPqxdh.word256ToBytes v1).length = 32 := word256ToBytes_length v1
    have h0 : (SignalPqxdh.word256ToBytes v0).length = 32 := word256ToBytes_length v0
    change (SignalPqxdh.word256ToBytes v1 ++ SignalPqxdh.word256ToBytes v0).length = 64
    rw [List.length_append, h1, h0]
  | drKey96 =>
    obtain ⟨v2, _, hy⟩ := mem_gsupp_bind hy
    obtain ⟨v1, _, hy⟩ := mem_gsupp_bind hy
    obtain ⟨v0, _, hy⟩ := mem_gsupp_bind hy
    rw [mem_gsupp_pure hy]
    exact ⟨word256ToBytes_length v2, word256ToBytes_length v1, word256ToBytes_length v0⟩
  | msgKeys80 =>
    obtain ⟨v2, _, hy⟩ := mem_gsupp_bind hy
    obtain ⟨v1, _, hy⟩ := mem_gsupp_bind hy
    obtain ⟨v0, _, hy⟩ := mem_gsupp_bind hy
    rw [mem_gsupp_pure hy]
    have hb16 : (pqAtomicOps.eval .bv128ToBytes16 v0).length = 16 := by
      change (ReductionDsl.toLEBytes 16 v0).length = 16
      unfold ReductionDsl.toLEBytes; exact List.length_ofFn
    refine ⟨word256ToBytes_length v2, word256ToBytes_length v1, ?_⟩
    change (List.map (fun b : BitVec 8 => UInt8.ofBitVec b)
      (pqAtomicOps.eval .bv128ToBytes16 v0)).length = 16
    rw [List.length_map, hb16]

private theorem compQFit_mapSamp_prfMk (A : AnsPred pqPrfMkIface)
    (Q : ∀ g : pqPrfMkIface.Tag, (pqPrfMkIface.dom g).denote → Prop)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) (s : PSamp) :
    compQFit A Q (mapSamp aiPrfMk s) ρ := by
  cases s <;> simp [mapSamp, compQFit]

/-- **Soundness of `MkLegWP`:** proves `compQFit A Q (mapComp tlPrfMk c) (embedEnv ρ)` AND
`∀ y ∈ gsupp ..., P (projVal t y)` simultaneously with zero `mapComp` unfolding! -/
theorem mkLegWP_sound (A : AnsPred pqPrfMkIface)
    (Q : ∀ g : pqPrfMkIface.Tag, (pqPrfMkIface.dom g).denote → Prop) :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig}
      (c : Comp pqxdhOps SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t)
      (ρ : Env Γ) (P : t.denote → Prop),
      MkLegWP (pullMkAns A) (pullMkDom Q) c ρ P →
      compQFit A Q (mapComp tlPrfMk c) (embedEnv ρ) ∧
        ∀ y ∈ gsupp pqPrfMkIface A (wireEval (mapComp tlPrfMk c) (embedEnv ρ)),
          P (projVal t y)
  | _, t, .ret e, ρ, P, h => by
      refine ⟨trivial, fun y hy => ?_⟩
      rw [mem_gsupp_pure hy, mapExpr_eval, projVal_embedVal]
      exact h
  | _, _, .sample s _, ρ, P, h =>
      ⟨compQFit_mapSamp_prfMk A Q (embedEnv ρ) s,
       fun y hy => h _ (gsupp_mapSamp_prfMk_ok A (embedEnv ρ) s hy)⟩
  | _, _, .query g e, ρ, P, h => by
      obtain ⟨hQ, hAns⟩ := h
      have hme := mapExpr_eval e ρ
      rcases g with t0 | s
      · cases t0 with
        | kemEncaps | kemDecaps | aeadDec _ _ _ =>
          dsimp only [mapComp, tlPrfMk, mapAuthPrimQuery, compQFit, wireEval] at *
          erw [hme]
          refine ⟨hQ, fun y hy => ?_⟩
          have hA := Set.mem_ofPred_eq.mp (gsupp_query_inr_subset A _ _ hy)
          cases y <;> exact hAns _ hA
        | spqrInitSend _ _ =>
          dsimp only [mapComp, tlPrfMk, mapAuthPrimQuery, compQFit, wireEval] at *
          erw [hme]
          refine ⟨hQ, fun y hy => ?_⟩
          have hA := Set.mem_ofPred_eq.mp (gsupp_query_inr_subset A _ _ hy)
          rcases y with _ | ⟨_, _ | _, _⟩ <;> exact hAns _ hA
        | spqrInitRecv _ _ =>
          dsimp only [mapComp, tlPrfMk, mapAuthPrimQuery, compQFit, wireEval] at *
          erw [hme]
          refine ⟨hQ, fun y hy => ?_⟩
          have hA := Set.mem_ofPred_eq.mp (gsupp_query_inr_subset A _ _ hy)
          rcases y with _ | ⟨_, _ | _⟩ <;> exact hAns _ hA
        | _ =>
          dsimp only [mapComp, tlPrfMk, mapAuthPrimQuery, compQFit, wireEval] at *
          erw [hme]
          refine ⟨hQ, fun y hy => ?_⟩
          have hA := Set.mem_ofPred_eq.mp (gsupp_query_inr_subset A _ _ hy)
          simpa only [projVal, embedVal_projVal] using hAns (projVal _ y) hA
      · dsimp only [mapComp, tlPrfMk, compQFit, wireEval]
        erw [hme]
        refine ⟨hQ, fun y hy => ?_⟩
        have hA := Set.mem_ofPred_eq.mp (gsupp_query_inr_subset A (.inr s) _ hy)
        have hA' : A (.inr s) (embedVal _ (e.eval ρ)) (embedVal _ (projVal _ y)) := by
          simpa only [embedVal_projVal] using hA
        exact hAns (projVal _ y) hA'
  | _, t, .bind c k, ρ, P, h => by
      obtain ⟨hqc, hpc⟩ := mkLegWP_sound A Q c ρ _ h
      refine ⟨⟨hqc, fun x hx => ?_⟩, fun y hy => ?_⟩
      · have hk := (mkLegWP_sound A Q k (.cons (projVal _ x) ρ) P (hpc x hx)).1
        simpa only [embedEnv, embedVal_projVal] using hk
      · obtain ⟨x, hx, hy'⟩ := mem_gsupp_bind hy
        have hk := (mkLegWP_sound A Q k (.cons (projVal _ x) ρ) P (hpc x hx)).2
        simp only [embedEnv, embedVal_projVal] at hk
        exact hk y hy'
  | _, t, .ite b c d, ρ, P, h => by
      dsimp only [MkLegWP] at h
      dsimp only [mapComp, compQFit, wireEval]
      rw [mapExpr_eval]
      cases hb : b.eval ρ
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact mkLegWP_sound A Q d ρ P h
      · simp only [hb, ↓reduceIte] at h ⊢
        exact mkLegWP_sound A Q c ρ P h
  | _, t, .caseOpt e n s, ρ, P, h => by
      dsimp only [MkLegWP] at h
      dsimp only [mapComp, compQFit, wireEval]
      rw [mapExpr_eval]
      cases he : e.eval ρ with
      | none =>
          simp only [he, embedVal] at h ⊢
          exact mkLegWP_sound A Q n ρ P h
      | some x =>
          simp only [he, embedVal] at h ⊢
          exact mkLegWP_sound A Q s (.cons x ρ) P h
  | _, t, .caseSum e l r, ρ, P, h => by
      dsimp only [MkLegWP] at h
      dsimp only [mapComp, compQFit, wireEval]
      rw [mapExpr_eval]
      cases he : e.eval ρ with
      | inl x =>
          simp only [he, embedVal] at h ⊢
          exact mkLegWP_sound A Q l (.cons x ρ) P h
      | inr x =>
          simp only [he, embedVal] at h ⊢
          exact mkLegWP_sound A Q r (.cons x ρ) P h
  | _, _, .findM K l p, ρ, P, h => by
      obtain ⟨hp, hnone, hsome⟩ := h
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · rw [mapExpr_eval, embedVal] at hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hy)
        exact (mkLegWP_sound A Q p (.cons x ρ) _ (hp x hx)).1
      · rcases y with _ | y0
        · exact hnone
        · have hy0 := gsupp_findML_mem A _ _ _ hy
          rw [mapExpr_eval, embedVal] at hy0
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hy0)
          simpa only [projVal, projVal_embedVal] using hsome x hx
  | _, _, .anyM K l p, ρ, P, h => by
      obtain ⟨hp, hf, ht⟩ := h
      refine ⟨fun y hy => ?_, fun y _ => by cases y <;> [exact hf; exact ht]⟩
      rw [mapExpr_eval, embedVal] at hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hy)
      exact (mkLegWP_sound A Q p (.cons x ρ) _ (hp x hx)).1
  | _, _, .mapM K l f, ρ, P, h => by
      obtain ⟨hf, hP⟩ := h
      refine ⟨fun y hy => ?_, fun y _ => hP _⟩
      rw [mapExpr_eval, embedVal] at hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hy)
      exact (mkLegWP_sound A Q f (.cons x ρ) _ (hf x hx)).1
  | _, _, .consumeFirstM K l p _, ρ, P, h => by
      obtain ⟨hp, hP⟩ := h
      refine ⟨fun y hy => ?_, fun y _ => hP _⟩
      rw [mapExpr_eval, embedVal] at hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hy)
      exact (mkLegWP_sound A Q p (.cons x ρ) _ (hp x hx)).1
  | _, _, .iter _ _ body, ρ, P, h => by
      obtain ⟨hb, hP⟩ := h
      refine ⟨fun _ _ a _ => ?_, fun y _ => hP _⟩
      have hbody := (mkLegWP_sound A Q body (.cons (projVal _ a) ρ) _ (hb (projVal _ a))).1
      simpa only [embedEnv, embedVal_projVal] using hbody
  | _, _, .foldM K l _ f, ρ, P, h => by
      obtain ⟨hf, hP⟩ := h
      refine ⟨fun j _ y hj acc _ => ?_, fun y _ => hP _⟩
      rw [mapExpr_eval, embedVal] at hj
      have hmem := List.mem_of_getElem? hj
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmem
      have hbody := (mkLegWP_sound A Q f (.cons x (.cons (projVal _ acc) ρ)) _
        (hf x hx (projVal _ acc))).1
      simpa only [embedEnv, embedVal_projVal] using hbody

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimWP
