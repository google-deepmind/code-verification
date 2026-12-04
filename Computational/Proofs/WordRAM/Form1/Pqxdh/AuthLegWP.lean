/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthLegacyBridge  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-!
# Sound Weakest-Precondition Evaluator `LegWP` for Lifted Legacy `pqPrimIface` Computations (`AuthLegWP`)

Untrusted, proof-side only (`std3` axioms only).

Eliminates ALL `mapComp` / `mapExpr` / `embedVal` / `wireEval` / `gsupp` kernel expansion when
proving `compQFit (AuthDomShort B_spqr B_pt B_ct)` AND state/output invariants on legacy
`Comp pqxdhOps pqPrimIface` reductions lifted by `mapComp tlAuthPrim` (`Auth.shcr`, `Auth.cpa`,
`Auth.ck`).

One structural theorem (`legWP_sound`) proves simultaneously for ANY `c : Comp pqxdhOps pqPrimIface Γ t`:
- `compQFit A (AuthDomShort B_spqr B_pt B_ct) (mapComp tlAuthPrim c) (embedEnv ρ)`
- `∀ y ∈ gsupp pqAuthPrimIface A (wireEval (mapComp tlAuthPrim c) (embedEnv ρ)), P (projVal t y)`

All arm proofs run purely on `Comp pqxdhOps pqPrimIface` expressions with zero `whnf` blowup.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthLegWP

open _root_.ReductionDsl (Comp Env Expr Ty pqAtomicSig)
open _root_.SignalPqxdh.Costed (pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (PSamp PTag pqPrimIface pqSig pqxdhOps)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedEnv embedTy embedVal mapComp mapExpr_eval
  projVal projVal_embedVal embedVal_projVal tlAuthPrim)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_findML_mem gsupp_query_inr_subset
  mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (DrKey32 NoVarLenPrimB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthLegacyBridge (compQFit_mapSamp
  gsupp_mapSamp_bytes32 gsupp_mapSamp_drKey96 gsupp_mapSamp_index gsupp_mapSamp_msgKeys80
  gsupp_mapSamp_random64)

/-- Sound support predicate for the 6 legacy `PSamp` samplers lifted via `mapSamp aiAuthPrim`. -/
@[expose] def SampOk : (s : PSamp) → s.ty.denote → Prop
  | .bool, _ => True
  | .index N, n => n ≤ N
  | .bytes32, bs => bs.length = 32
  | .random64, bs => bs.length = 64
  | .drKey96, dk => DrKey32 dk
  | .msgKeys80, mk => mk.1.length = 32 ∧ mk.2.1.length = 32 ∧ mk.2.2.length = 16

/-- Pullback of any `AnsPred pqAuthPrimIface` onto legacy `PTag`. -/
@[expose] def pullAns (A : AnsPred pqAuthPrimIface) :
    (g : PTag) → g.dom.denote → g.cod.denote → Prop
  | .x25519, x, y => A (.inl .x25519) x y
  | .x25519Base, x, y => A (.inl .x25519Base) x y
  | .isCanonical, x, y => A (.inl .isCanonical) x y
  | .pow8, x, y => A (.inl .pow8) x y
  | .sigPkGen, x, y => A (.inl .sigPkGen) x y
  | .sigSign m, x, y => A (.inl (.sigSign m)) x y
  | .sigVerify m, x, y => A (.inl (.sigVerify m)) x y
  | .kemKeyGen, x, y => A (.inl .kemKeyGen) x y
  | .kemEncaps, x, y => A (.inl .kemEncaps) x y
  | .kemDecaps, x, y => A (.inl .kemDecaps) x y
  | .hkdfDerive96 w, x, y => A (.inl (.hkdfDerive96 w)) x y
  | .rootCreateChain, x, y => A (.inr .rootCreateChain) x y
  | .chainKdfSeed, x, y => A (.inr .chainKdfSeed) x y
  | .chainKdfNext, x, y => A (.inr .chainKdfNext) x y
  | .spqrInitSend p c, x, y => A (.inr (.spqrInitSend p c)) x y
  | .spqrInitRecv p c, x, y => A (.inr (.spqrInitRecv p c)) x y
  | .deriveMsgKeys s, x, y => A (.inr (.deriveMsgKeys s)) (embedVal _ x) y
  | .aeadEnc a m c, x, y => A (.inr (.aeadEnc a m c)) x y
  | .aeadDec a c m, x, y => A (.inr (.aeadDec a c m)) x y

/-- Legacy `AuthDomShort` query precondition on `PTag`. -/
@[expose] def LegDomShort (B_spqr B_pt B_ct : ℕ) : (g : PTag) → g.dom.denote → Prop
  | .spqrInitSend _ _, (k, r) => k.length ≤ 32 ∧ r.length ≤ 32
  | .spqrInitRecv _ _, (k, m) => k.length ≤ 32 ∧ m.length ≤ B_spqr
  | .aeadEnc _ _ _, (_, _, pt) => pt.length ≤ B_pt
  | .aeadDec _ _ _, (_, _, ct) => ct.length ≤ B_ct
  | _, _ => True

/-- Weakest-precondition over-approximation for `Comp pqxdhOps pqPrimIface`.
Avoids all `mapComp` / `mapExpr` / `embedVal` / `wireEval` / `gsupp` unfolding! -/
@[expose] def LegWP (gAns : ∀ g : PTag, g.dom.denote → g.cod.denote → Prop)
    (gQ : ∀ g : PTag, g.dom.denote → Prop) :
    {Γ : List (Ty pqSig)} → {t : Ty pqSig} →
    Comp pqxdhOps pqPrimIface Γ t → Env Γ → (t.denote → Prop) → Prop
  | _, _, .ret e, ρ, P => P (e.eval ρ)
  | _, _, .sample s _, _, P => ∀ x : s.ty.denote, SampOk s x → P x
  | _, _, .query g e, ρ, P =>
      gQ g (e.eval ρ) ∧ ∀ y : g.cod.denote, gAns g (e.eval ρ) y → P y
  | _, _, .bind c k, ρ, P =>
      LegWP gAns gQ c ρ (fun x => LegWP gAns gQ k (.cons x ρ) P)
  | _, _, .ite b c d, ρ, P =>
      if b.eval ρ then LegWP gAns gQ c ρ P else LegWP gAns gQ d ρ P
  | _, _, .caseOpt e n s, ρ, P =>
      match e.eval ρ with
      | none => LegWP gAns gQ n ρ P
      | some x => LegWP gAns gQ s (.cons x ρ) P
  | _, _, .caseSum e l r, ρ, P =>
      match e.eval ρ with
      | .inl x => LegWP gAns gQ l (.cons x ρ) P
      | .inr x => LegWP gAns gQ r (.cons x ρ) P
  | _, _, .findM _ l p, ρ, P =>
      (∀ x ∈ l.eval ρ, LegWP gAns gQ p (.cons x ρ) (fun _ => True)) ∧
      P none ∧ (∀ x ∈ l.eval ρ, P (some x))
  | _, _, .anyM _ l p, ρ, P =>
      (∀ x ∈ l.eval ρ, LegWP gAns gQ p (.cons x ρ) (fun _ => True)) ∧
      P false ∧ P true
  | _, _, .mapM _ l f, ρ, P =>
      (∀ x ∈ l.eval ρ, LegWP gAns gQ f (.cons x ρ) (fun _ => True)) ∧
      (∀ ys, P ys)
  | _, _, .consumeFirstM _ l p _, ρ, P =>
      (∀ x ∈ l.eval ρ, LegWP gAns gQ p (.cons x ρ) (fun _ => True)) ∧
      (∀ y, P y)
  | _, _, .iter _ _ body, ρ, P =>
      (∀ a, LegWP gAns gQ body (.cons a ρ) (fun _ => True)) ∧ (∀ y, P y)
  | _, _, .foldM _ l _ f, ρ, P =>
      (∀ x ∈ l.eval ρ, ∀ acc, LegWP gAns gQ f (.cons x (.cons acc ρ)) (fun _ => True)) ∧
      (∀ y, P y)

theorem LegWP.mono {gAns : ∀ g : PTag, g.dom.denote → g.cod.denote → Prop}
    {gQ : ∀ g : PTag, g.dom.denote → Prop}
    {Γ : List (Ty pqSig)} {t : Ty pqSig} :
    (c : Comp pqxdhOps pqPrimIface Γ t) → {ρ : Env Γ} → {P Q : t.denote → Prop} →
    (∀ x, P x → Q x) → LegWP gAns gQ c ρ P → LegWP gAns gQ c ρ Q
  | .ret _, _, _, _, hPQ, h => hPQ _ h
  | .sample _ _, _, _, _, hPQ, h => fun x hx => hPQ _ (h x hx)
  | .query _ _, _, _, _, hPQ, h => ⟨h.1, fun y hy => hPQ _ (h.2 y hy)⟩
  | .bind c k, ρ, P, Q, hPQ, h =>
      LegWP.mono c (fun x hx => LegWP.mono k hPQ hx) h
  | .ite b c d, ρ, P, Q, hPQ, h => by
      dsimp only [LegWP] at h ⊢
      split_ifs with hb
      · exact LegWP.mono c hPQ (by simpa [hb] using h)
      · exact LegWP.mono d hPQ (by simpa [hb] using h)
  | .caseOpt e n s, ρ, P, Q, hPQ, h => by
      dsimp only [LegWP] at h ⊢
      cases he : e.eval ρ with
      | none => exact LegWP.mono n hPQ (by simpa [he] using h)
      | some x => exact LegWP.mono s hPQ (by simpa [he] using h)
  | .caseSum e l r, ρ, P, Q, hPQ, h => by
      dsimp only [LegWP] at h ⊢
      cases he : e.eval ρ with
      | inl x => exact LegWP.mono l hPQ (by simpa [he] using h)
      | inr x => exact LegWP.mono r hPQ (by simpa [he] using h)
  | .findM _ _ _, _, _, _, hPQ, h => ⟨h.1, hPQ _ h.2.1, fun x hx => hPQ _ (h.2.2 x hx)⟩
  | .anyM _ _ _, _, _, _, hPQ, h => ⟨h.1, hPQ _ h.2.1, hPQ _ h.2.2⟩
  | .mapM _ _ _, _, _, _, hPQ, h => ⟨h.1, fun ys => hPQ _ (h.2 ys)⟩
  | .consumeFirstM _ _ _ _, _, _, _, hPQ, h => ⟨h.1, fun y => hPQ _ (h.2 y)⟩
  | .iter _ _ _, _, _, _, hPQ, h => ⟨h.1, fun y => hPQ _ (h.2 y)⟩
  | .foldM _ _ _ _, _, _, _, hPQ, h => ⟨h.1, fun y => hPQ _ (h.2 y)⟩

/-- Any `c` with `NoVarLenPrimB c = true` automatically satisfies `LegWP gAns (LegDomShort ...) c ρ (fun _ => True)`! -/
theorem legWP_triv_of_noVarLen (gAns : ∀ g : PTag, g.dom.denote → g.cod.denote → Prop)
    (B_spqr B_pt B_ct : ℕ) :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqPrimIface Γ t) (ρ : Env Γ),
      NoVarLenPrimB c = true → LegWP gAns (LegDomShort B_spqr B_pt B_ct) c ρ (fun _ => True)
  | _, _, .ret _, _, _ => trivial
  | _, _, .sample _ _, _, _ => fun _ _ => trivial
  | _, _, .query g _, ρ, hg => by
      refine ⟨?_, fun _ _ => trivial⟩
      cases g with
      | spqrInitSend _ _ | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ =>
          exact Bool.noConfusion hg
      | _ => trivial
  | _, _, .bind c k, ρ, h => by
      simp only [NoVarLenPrimB, Bool.and_eq_true] at h
      exact LegWP.mono c (fun x _ => legWP_triv_of_noVarLen gAns B_spqr B_pt B_ct k (.cons x ρ) h.2)
        (legWP_triv_of_noVarLen gAns B_spqr B_pt B_ct c ρ h.1)
  | _, _, .ite b c d, ρ, h => by
      simp only [NoVarLenPrimB, Bool.and_eq_true] at h
      dsimp only [LegWP]
      split_ifs
      · exact legWP_triv_of_noVarLen gAns B_spqr B_pt B_ct c ρ h.1
      · exact legWP_triv_of_noVarLen gAns B_spqr B_pt B_ct d ρ h.2
  | _, _, .caseOpt e n s, ρ, h => by
      simp only [NoVarLenPrimB, Bool.and_eq_true] at h
      dsimp only [LegWP]
      cases e.eval ρ with
      | none => exact legWP_triv_of_noVarLen gAns B_spqr B_pt B_ct n ρ h.1
      | some x => exact legWP_triv_of_noVarLen gAns B_spqr B_pt B_ct s (.cons x ρ) h.2
  | _, _, .caseSum e l r, ρ, h => by
      simp only [NoVarLenPrimB, Bool.and_eq_true] at h
      dsimp only [LegWP]
      cases e.eval ρ with
      | inl x => exact legWP_triv_of_noVarLen gAns B_spqr B_pt B_ct l (.cons x ρ) h.1
      | inr x => exact legWP_triv_of_noVarLen gAns B_spqr B_pt B_ct r (.cons x ρ) h.2
  | _, _, .findM _ _ p, ρ, h =>
      ⟨fun x _ => legWP_triv_of_noVarLen gAns B_spqr B_pt B_ct p (.cons x ρ) h,
       trivial, fun _ _ => trivial⟩
  | _, _, .anyM _ _ p, ρ, h =>
      ⟨fun x _ => legWP_triv_of_noVarLen gAns B_spqr B_pt B_ct p (.cons x ρ) h,
       trivial, trivial⟩
  | _, _, .mapM _ _ f, ρ, h =>
      ⟨fun x _ => legWP_triv_of_noVarLen gAns B_spqr B_pt B_ct f (.cons x ρ) h,
       fun _ => trivial⟩
  | _, _, .consumeFirstM _ _ p _, ρ, h =>
      ⟨fun x _ => legWP_triv_of_noVarLen gAns B_spqr B_pt B_ct p (.cons x ρ) h,
       fun _ => trivial⟩
  | _, _, .iter _ _ body, ρ, h =>
      ⟨fun a => legWP_triv_of_noVarLen gAns B_spqr B_pt B_ct body (.cons a ρ) h,
       fun _ => trivial⟩
  | _, _, .foldM _ _ _ f, ρ, h =>
      ⟨fun x _ acc => legWP_triv_of_noVarLen gAns B_spqr B_pt B_ct f (.cons x (.cons acc ρ)) h,
       fun _ => trivial⟩

private theorem projVal_sampOk (A : AnsPred pqAuthPrimIface)
    {Γ : List (Ty pqAtomicSig)} (s : PSamp) (ρ : Env Γ)
    {y : (embedTy s.ty).denote}
    (hy : y ∈ gsupp pqAuthPrimIface A
      (wireEval (Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp
        Computational.Proofs.SignalPqxdh.AtomicLift.aiAuthPrim s) ρ)) :
    SampOk s (projVal s.ty y) := by
  cases s with
  | bool => trivial
  | index N => exact gsupp_mapSamp_index A N ρ hy
  | bytes32 => exact gsupp_mapSamp_bytes32 A ρ hy
  | random64 => exact gsupp_mapSamp_random64 A ρ hy
  | drKey96 => exact gsupp_mapSamp_drKey96 A ρ hy
  | msgKeys80 => exact gsupp_mapSamp_msgKeys80 A ρ hy

private theorem query_sound (A : AnsPred pqAuthPrimIface) (B_spqr B_pt B_ct : ℕ)
    {Γ : List (Ty pqSig)} (g : PTag) (e : Expr pqxdhOps Γ g.dom) (ρ : Env Γ)
    (hq : LegDomShort B_spqr B_pt B_ct g (e.eval ρ)) :
    compQFit A (AuthDomShort B_spqr B_pt B_ct)
      (mapComp tlAuthPrim (Comp.query (I := pqPrimIface) g e)) (embedEnv ρ) ∧
    ∀ y ∈ gsupp pqAuthPrimIface A
      (wireEval (mapComp tlAuthPrim (Comp.query (I := pqPrimIface) g e)) (embedEnv ρ)),
      pullAns A g (e.eval ρ) (projVal g.cod y) := by
  cases g with
  | x25519 =>
      refine ⟨trivial, fun y hy => ?_⟩
      have h := gsupp_query_inr_subset A (.inl .x25519)
        ((Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval (embedEnv ρ)) hy
      rw [mapExpr_eval e ρ] at h; exact h
  | x25519Base =>
      refine ⟨trivial, fun y hy => ?_⟩
      have h := gsupp_query_inr_subset A (.inl .x25519Base)
        ((Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval (embedEnv ρ)) hy
      rw [mapExpr_eval e ρ] at h; exact h
  | isCanonical =>
      refine ⟨trivial, fun y hy => ?_⟩
      have h := gsupp_query_inr_subset A (.inl .isCanonical)
        ((Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval (embedEnv ρ)) hy
      rw [mapExpr_eval e ρ] at h; exact h
  | pow8 =>
      refine ⟨trivial, fun y hy => ?_⟩
      have h := gsupp_query_inr_subset A (.inl .pow8)
        ((Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval (embedEnv ρ)) hy
      rw [mapExpr_eval e ρ] at h; exact h
  | sigPkGen =>
      refine ⟨trivial, fun y hy => ?_⟩
      have h := gsupp_query_inr_subset A (.inl .sigPkGen)
        ((Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval (embedEnv ρ)) hy
      rw [mapExpr_eval e ρ] at h; exact h
  | sigSign m =>
      refine ⟨trivial, fun y hy => ?_⟩
      have h := gsupp_query_inr_subset A (.inl (.sigSign m))
        ((Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval (embedEnv ρ)) hy
      rw [mapExpr_eval e ρ] at h; exact h
  | sigVerify m =>
      refine ⟨trivial, fun y hy => ?_⟩
      have h := gsupp_query_inr_subset A (.inl (.sigVerify m))
        ((Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval (embedEnv ρ)) hy
      rw [mapExpr_eval e ρ] at h; exact h
  | kemKeyGen =>
      refine ⟨trivial, fun y hy => ?_⟩
      have h := gsupp_query_inr_subset A (.inl .kemKeyGen)
        ((Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval (embedEnv ρ)) hy
      rw [mapExpr_eval e ρ] at h; exact h
  | kemEncaps =>
      refine ⟨trivial, fun y hy => ?_⟩
      have h := gsupp_query_inr_subset A (.inl .kemEncaps)
        ((Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval (embedEnv ρ)) hy
      rw [mapExpr_eval e ρ] at h
      cases y with
      | none => exact h
      | some p => exact h
  | kemDecaps =>
      refine ⟨trivial, fun y hy => ?_⟩
      have h := gsupp_query_inr_subset A (.inl .kemDecaps)
        ((Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval (embedEnv ρ)) hy
      rw [mapExpr_eval e ρ] at h
      cases y with
      | none => exact h
      | some s => exact h
  | hkdfDerive96 w =>
      refine ⟨trivial, fun y hy => ?_⟩
      have h := gsupp_query_inr_subset A (.inl (.hkdfDerive96 w))
        ((Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval (embedEnv ρ)) hy
      rw [mapExpr_eval e ρ] at h; exact h
  | rootCreateChain =>
      refine ⟨trivial, fun y hy => ?_⟩
      have h := gsupp_query_inr_subset A (.inr .rootCreateChain)
        ((Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval (embedEnv ρ)) hy
      rw [mapExpr_eval e ρ] at h; exact h
  | chainKdfSeed =>
      refine ⟨trivial, fun y hy => ?_⟩
      have h := gsupp_query_inr_subset A (.inr .chainKdfSeed)
        ((Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval (embedEnv ρ)) hy
      rw [mapExpr_eval e ρ] at h; exact h
  | chainKdfNext =>
      refine ⟨trivial, fun y hy => ?_⟩
      have h := gsupp_query_inr_subset A (.inr .chainKdfNext)
        ((Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval (embedEnv ρ)) hy
      rw [mapExpr_eval e ρ] at h; exact h
  | spqrInitSend p c =>
      refine ⟨?_, fun y hy => ?_⟩
      · change ((Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval (embedEnv ρ)).1.length ≤ 32 ∧
          ((Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval (embedEnv ρ)).2.length ≤ 32
        rw [mapExpr_eval e ρ]; exact hq
      · have h := gsupp_query_inr_subset A (.inr (.spqrInitSend p c))
          ((Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval (embedEnv ρ)) hy
        rw [mapExpr_eval e ρ] at h
        rcases y with _ | ⟨st, _ | salt, msg⟩ <;> exact h
  | spqrInitRecv p c =>
      refine ⟨?_, fun y hy => ?_⟩
      · change ((Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval (embedEnv ρ)).1.length ≤ 32 ∧
          ((Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval (embedEnv ρ)).2.length ≤ B_spqr
        rw [mapExpr_eval e ρ]; exact hq
      · have h := gsupp_query_inr_subset A (.inr (.spqrInitRecv p c))
          ((Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval (embedEnv ρ)) hy
        rw [mapExpr_eval e ρ] at h
        rcases y with _ | ⟨st, _ | salt⟩ <;> exact h
  | deriveMsgKeys s =>
      refine ⟨trivial, fun y hy => ?_⟩
      have h := gsupp_query_inr_subset A (.inr (.deriveMsgKeys s))
        ((Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval (embedEnv ρ)) hy
      rw [mapExpr_eval e ρ] at h; exact h
  | aeadEnc a m c =>
      refine ⟨?_, fun y hy => ?_⟩
      · change ((Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval (embedEnv ρ)).2.2.length ≤ B_pt
        rw [mapExpr_eval e ρ]; exact hq
      · have h := gsupp_query_inr_subset A (.inr (.aeadEnc a m c))
          ((Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval (embedEnv ρ)) hy
        rw [mapExpr_eval e ρ] at h; exact h
  | aeadDec a c m =>
      refine ⟨?_, fun y hy => ?_⟩
      · change ((Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval (embedEnv ρ)).2.2.length ≤ B_ct
        rw [mapExpr_eval e ρ]; exact hq
      · have h := gsupp_query_inr_subset A (.inr (.aeadDec a c m))
          ((Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval (embedEnv ρ)) hy
        rw [mapExpr_eval e ρ] at h
        cases y with
        | none => exact h
        | some pt => exact h

/-- **Main Soundness Theorem (`legWP_sound`):** a single proof of `LegWP (pullAns A) (LegDomShort B_spqr B_pt B_ct) c ρ P`
gives BOTH `compQFit A (AuthDomShort B_spqr B_pt B_ct) (mapComp tlAuthPrim c) (embedEnv ρ)` AND
`∀ y ∈ gsupp ... (wireEval (mapComp tlAuthPrim c) (embedEnv ρ)), P (projVal t y)`! -/
theorem legWP_sound (A : AnsPred pqAuthPrimIface) (B_spqr B_pt B_ct : ℕ) :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig}
      (c : Comp pqxdhOps pqPrimIface Γ t) (ρ : Env Γ) {P : t.denote → Prop},
      LegWP (pullAns A) (LegDomShort B_spqr B_pt B_ct) c ρ P →
      compQFit A (AuthDomShort B_spqr B_pt B_ct) (mapComp tlAuthPrim c) (embedEnv ρ) ∧
      ∀ y ∈ gsupp pqAuthPrimIface A (wireEval (mapComp tlAuthPrim c) (embedEnv ρ)),
        P (projVal t y)
  | _, _, .ret e, ρ, _, h => by
      refine ⟨trivial, fun y hy => ?_⟩
      have heq := mem_gsupp_pure hy
      rw [mapExpr_eval e ρ] at heq
      rw [heq, projVal_embedVal]
      exact h
  | _, _, .sample s _, ρ, _, h =>
      ⟨compQFit_mapSamp A (AuthDomShort B_spqr B_pt B_ct) s (embedEnv ρ),
       fun y hy => h (projVal s.ty y) (projVal_sampOk A s (embedEnv ρ) hy)⟩
  | _, _, .query g e, ρ, _, h => by
      have ⟨hq, hg⟩ := query_sound A B_spqr B_pt B_ct g e ρ h.1
      exact ⟨hq, fun y hy => h.2 (projVal g.cod y) (hg y hy)⟩
  | _, _, .bind c k, ρ, _, h => by
      have ⟨hqc, hgc⟩ := legWP_sound A B_spqr B_pt B_ct c ρ h
      refine ⟨⟨hqc, fun x hx => ?_⟩, fun y hy => ?_⟩
      · have hk := (legWP_sound A B_spqr B_pt B_ct k (.cons (projVal _ x) ρ) (hgc x hx)).1
        simpa only [embedEnv, embedVal_projVal] using hk
      · obtain ⟨x, hx, hy'⟩ := mem_gsupp_bind hy
        have hks := (legWP_sound A B_spqr B_pt B_ct k (.cons (projVal _ x) ρ) (hgc x hx)).2
        exact hks y (by simpa only [embedEnv, embedVal_projVal] using hy')
  | _, _, .ite b c d, ρ, _, h => by
      dsimp only [mapComp, compQFit, wireEval, LegWP] at h ⊢
      rw [mapExpr_eval b ρ]
      cases hb : b.eval ρ with
      | true =>
          simp only [embedVal, ↓reduceIte]
          simp only [hb, ↓reduceIte] at h
          exact legWP_sound A B_spqr B_pt B_ct c ρ h
      | false =>
          simp only [embedVal, Bool.false_eq_true, ↓reduceIte]
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
          exact legWP_sound A B_spqr B_pt B_ct d ρ h
  | _, _, .caseOpt e n s, ρ, _, h => by
      dsimp only [mapComp, compQFit, wireEval, LegWP] at h ⊢
      rw [mapExpr_eval e ρ]
      cases he : e.eval ρ with
      | none =>
          simp only [he] at h
          exact legWP_sound A B_spqr B_pt B_ct n ρ h
      | some x =>
          simp only [he] at h
          exact legWP_sound A B_spqr B_pt B_ct s (.cons x ρ) h
  | _, _, .caseSum e l r, ρ, _, h => by
      dsimp only [mapComp, compQFit, wireEval, LegWP] at h ⊢
      rw [mapExpr_eval e ρ]
      cases he : e.eval ρ with
      | inl x =>
          simp only [he] at h
          exact legWP_sound A B_spqr B_pt B_ct l (.cons x ρ) h
      | inr x =>
          simp only [he] at h
          exact legWP_sound A B_spqr B_pt B_ct r (.cons x ρ) h
  | _, _, .findM K l p, ρ, P, h => by
      refine ⟨fun x' hx' => ?_, fun y hy => ?_⟩
      · have hsub := List.mem_of_mem_take hx'
        rw [mapExpr_eval l ρ] at hsub
        simp only [embedVal, List.mem_map] at hsub
        obtain ⟨x, hxmem, rfl⟩ := hsub
        exact (legWP_sound A B_spqr B_pt B_ct p (.cons x ρ) (h.1 x hxmem)).1
      · cases y with
        | none => exact h.2.1
        | some v =>
            have hmem := List.mem_of_mem_take (gsupp_findML_mem A _ _ v hy)
            rw [mapExpr_eval l ρ] at hmem
            simp only [embedVal, List.mem_map] at hmem
            obtain ⟨x, hxmem, hxeq⟩ := hmem
            have heq : projVal _ v = x := by rw [← hxeq, projVal_embedVal]
            change P (some (projVal _ v))
            rw [heq]
            exact h.2.2 x hxmem
  | _, _, .anyM K l p, ρ, _, h => by
      refine ⟨fun x' hx' => ?_, fun y _ => ?_⟩
      · have hsub := List.mem_of_mem_take hx'
        rw [mapExpr_eval l ρ] at hsub
        simp only [embedVal, List.mem_map] at hsub
        obtain ⟨x, hxmem, rfl⟩ := hsub
        exact (legWP_sound A B_spqr B_pt B_ct p (.cons x ρ) (h.1 x hxmem)).1
      · cases y with
        | false => exact h.2.1
        | true => exact h.2.2
  | _, _, .mapM K l f, ρ, _, h => by
      refine ⟨fun x' hx' => ?_, fun y _ => h.2 _⟩
      have hsub := List.mem_of_mem_take hx'
      rw [mapExpr_eval l ρ] at hsub
      simp only [embedVal, List.mem_map] at hsub
      obtain ⟨x, hxmem, rfl⟩ := hsub
      exact (legWP_sound A B_spqr B_pt B_ct f (.cons x ρ) (h.1 x hxmem)).1
  | _, _, .consumeFirstM K l p _, ρ, _, h => by
      refine ⟨fun x' hx' => ?_, fun y _ => h.2 _⟩
      have hsub := List.mem_of_mem_take hx'
      rw [mapExpr_eval l ρ] at hsub
      simp only [embedVal, List.mem_map] at hsub
      obtain ⟨x, hxmem, rfl⟩ := hsub
      exact (legWP_sound A B_spqr B_pt B_ct p (.cons x ρ) (h.1 x hxmem)).1
  | _, _, .iter _ _ body, ρ, _, h =>
      ⟨fun _ _ a _ => by
          have hk := (legWP_sound A B_spqr B_pt B_ct body (.cons (projVal _ a) ρ) (h.1 (projVal _ a))).1
          simpa only [embedEnv, embedVal_projVal] using hk,
       fun _ _ => h.2 _⟩
  | _, _, .foldM K l _ f, ρ, _, h =>
      ⟨fun j _ x' hxj acc _ => by
          have hmem : x' ∈ (Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr l).eval (embedEnv ρ) :=
            List.mem_of_getElem? hxj
          rw [mapExpr_eval l ρ] at hmem
          simp only [embedVal, List.mem_map] at hmem
          obtain ⟨x0, hxmem, hxeq⟩ := hmem
          subst hxeq
          have hk := (legWP_sound A B_spqr B_pt B_ct f (.cons x0 (.cons (projVal _ acc) ρ))
            (h.1 x0 hxmem (projVal _ acc))).1
          simpa only [embedEnv, embedVal_projVal] using hk,
       fun _ _ => h.2 _⟩

/-- One-line weakening helper inside `LegWP.bind` chains (`AuthHs.hkdfOrRoC true`). -/
theorem legWP_hs_hkdfOrRoC_true (gAns : ∀ g : PTag, g.dom.denote → g.cod.denote → Prop)
    (B_spqr B_pt B_ct K : ℕ) {Γ Δ : List (Ty pqSig)}
    (st : ReductionDsl.Var Γ _root_.SignalPqxdh.Security.ReductionDsl.authStateTy)
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ Δ]
    (sec : Expr pqxdhOps Δ (_root_.SignalPqxdh.LegacyCosted.B 192)) (ρ : Env Δ)
    {P : _ → Prop}
    (hHit : ∀ e ∈ (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.stRo
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v st)).eval ρ,
      P (e.2, (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.stRo
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v st)).eval ρ))
    (hMiss : ∀ dk : _root_.SignalPqxdh.Security.ReductionDsl.drKeyTy.denote,
      DrKey32 dk →
      P (dk, (sec.eval ρ, dk) :: (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.stRo
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v st)).eval ρ)) :
    LegWP gAns (LegDomShort B_spqr B_pt B_ct)
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.hkdfOrRoC K true st sec) ρ P := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.hkdfOrRoC
  simp only [↓reduceIte, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
    Comp.letC, Comp.caseOptC, Comp.sampleDrKey96, LegWP, SampOk]
  split
  · exact fun dk hdk => hMiss dk hdk
  · rename_i e hf
    exact hHit e (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))

/-- One-line weakening helper for `AuthHs.rootRoC`. -/
theorem legWP_hs_rootRoC (gAns : ∀ g : PTag, g.dom.denote → g.cod.denote → Prop)
    (B_spqr B_pt B_ct K : ℕ) {Γ Δ : List (Ty pqSig)}
    (st : ReductionDsl.Var Γ _root_.SignalPqxdh.Security.ReductionDsl.authStateTy)
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ Δ]
    (rk dh : Expr pqxdhOps Δ (_root_.SignalPqxdh.LegacyCosted.B 32)) (ρ : Env Δ)
    {P : _ → Prop}
    (hHit : ∀ e ∈ (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.stRoot
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v st)).eval ρ,
      P (e.2, (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.stRoot
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v st)).eval ρ))
    (hMiss : ∀ rk1 ck1 : _root_.SignalPqxdh.Bytes, rk1.length = 32 → ck1.length = 32 →
      P ((rk1, ck1), ((rk.eval ρ, dh.eval ρ), (rk1, ck1)) ::
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.stRoot
          (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v st)).eval ρ)) :
    LegWP gAns (LegDomShort B_spqr B_pt B_ct)
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.rootRoC K st rk dh) ρ P := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.rootRoC
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
    Comp.letC, Comp.caseOptC, Comp.sampleBytes32, LegWP, SampOk]
  split
  · exact fun rk1 hrk1 ck1 hck1 => hMiss rk1 ck1 hrk1 hck1
  · rename_i e hf
    exact hHit e (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))

/-- One-line weakening helper for `AuthPrf.hkdfRoC`. -/
theorem legWP_prf_hkdfRoC (gAns : ∀ g : PTag, g.dom.denote → g.cod.denote → Prop)
    (B_spqr B_pt B_ct K : ℕ) {Γ Δ : List (Ty pqSig)}
    (st : ReductionDsl.Var Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy)
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ Δ]
    (sec : Expr pqxdhOps Δ (_root_.SignalPqxdh.LegacyCosted.B 192)) (ρ : Env Δ)
    {P : _ → Prop}
    (hHit : ∀ e ∈ (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asRoCache
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v st)).eval ρ,
      P (e.2, (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asRoCache
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v st)).eval ρ))
    (hMiss : ∀ dk : _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.drKeyTy.denote,
      DrKey32 dk →
      P (dk, (sec.eval ρ, dk) :: (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asRoCache
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v st)).eval ρ)) :
    LegWP gAns (LegDomShort B_spqr B_pt B_ct)
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hkdfRoC K st sec) ρ P := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hkdfRoC
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, LegWP, SampOk]
  split
  · exact fun dk hdk => hMiss dk hdk
  · rename_i e hf
    exact hHit e (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))

/-- One-line weakening helper for `AuthPrf.rootRoC`. -/
theorem legWP_prf_rootRoC (gAns : ∀ g : PTag, g.dom.denote → g.cod.denote → Prop)
    (B_spqr B_pt B_ct K : ℕ) {Γ Δ : List (Ty pqSig)}
    (st : ReductionDsl.Var Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy)
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ Δ]
    (rk dh : Expr pqxdhOps Δ (_root_.SignalPqxdh.LegacyCosted.B 32)) (ρ : Env Δ)
    {P : _ → Prop}
    (hHit : ∀ e ∈ (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asRootRoCache
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v st)).eval ρ,
      P (e.2, (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asRootRoCache
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v st)).eval ρ))
    (hMiss : ∀ rk1 ck1 : _root_.SignalPqxdh.Bytes, rk1.length = 32 → ck1.length = 32 →
      P ((rk1, ck1), ((rk.eval ρ, dh.eval ρ), (rk1, ck1)) ::
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asRootRoCache
          (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v st)).eval ρ)) :
    LegWP gAns (LegDomShort B_spqr B_pt B_ct)
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.rootRoC K st rk dh) ρ P := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.rootRoC
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, LegWP, SampOk]
  split
  · exact fun rk1 hrk1 ck1 hck1 => hMiss rk1 ck1 hrk1 hck1
  · rename_i e hf
    exact hHit e (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthLegWP
