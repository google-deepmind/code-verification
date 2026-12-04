/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Assembly  -- proof-setup: allow-public-import MapsCongr/DslMaps/v1SessionRedsHaltedClamped appear in public signatures
public import Computational.Proofs.WordRAM.Session.NatFieldsFit  -- proof-setup: allow-public-import natFieldsFit appears in public theorem signatures
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.TargetCodecs
import Computational.Proofs.E2E.RefuseCorrB0Core
import Computational.Proofs.ReductionDsl.Soundness
import LibsignalBinary.Specifications.CryptoGames.FSAEAD.Defs
import LibsignalBinary.Specifications.CryptoGames.SM.Game

/-!
# Concrete adversary classes `qbClasses` and unconditional `adv` / `refuse` / `pres` proofs

Instantiates `MapsCongr.Classes Pt ℓ` with the semantic game-query-bounded classes `qbClasses Pt ℓ n q`
(carrying `AllGameQueriesFit n` on outer session adversaries), together with `Classes.inter` so
additional per-stage predicates (such as `natFieldsFit w` on intermediate game codecs) compose
modularly.

Main results (all unconditional, zero open hypotheses):
* `refuseCorrB0_makesAtMostQueries`, `refuseCorrB0_allGameQueriesFit`: `RefuseB0.refuseCorrB0`
  preserves game-query counts and `AllGameQueriesFit n`.
* `twoStage_queryBound_evalTwoStage1`: evaluating both stages of a `TwoStageCostedReduction` on a
  `q`-query adversary makes at most `R.totalQueries w ws q` target `P`-queries across both stages.
* `qbClasses_adv`, `qbClasses_refuse`, `qbClasses_sessPres`: discharges the `adv`, `refuse`, and
  `pres` fields of `Assembly.SessionRAMLink` for `qbClasses Pt ℓ n q` on `v1SessionRedsHaltedClamped`.
* `natFieldsFit_e2eSession`, `natFieldsFit_extractPtPrf`: `natFieldsFit w` holds unconditionally on
  all `SessG` and `PtPrfG` queries (whose `GameCodec.Q` types contain no `.nat` leaves).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD.Thm5 (slotToHybridHopIndex)
open CryptoGames.LibsignalSM (Fig8Adv)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (Adversary AdversaryComp MakesAtMostQueries Pos RecvResult
  admissibleLastLeakGuesses challQuery corrQuery deliverQuery injectQuery spec transmitQuery)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Fig8AdvDF Fig8Maps FsMaps FsPubAdv PtPrfAdv SessAdv
  SessionMaps SlotAdv refuseCorrB0_eq v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_bounded)
open CryptoVerification.E2E.RefuseB0 (RefuseM RefuseState refuseChall refuseCorr refuseCorrB0
  refuseCorrB0Impl refuseDeliver refuseInject refuseTransmit)
open CryptoVerification.E2E.RefuseCorrB0 (refuseCorrB0_queries)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (FsAdv GRedBounded GTwoStageBounded evalTwoStage1
  fsSlotCount)
open MainSecurity (AllGameQueriesFit BitCodec)
open ReductionDsl (Comp CostedReduction GameCodec Iface Mid Ops Sig TwoStageCostedReduction Ty
  atomicSig e2eSessionCodec extractPtPrfCodec isGameQuery runFuel)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps fig8DslMaps fsDslMaps)
open Computational.Proofs.WordRAM.Session.MapsCongr (Classes Fig8Pres FsPres SessPres)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)

namespace Computational.Proofs.WordRAM.Session.ClassesInst

/-! ## 1. `IsQueryBoundP` helpers and `TwoStageCostedReduction` total-query soundness -/

private theorem isQueryBoundP_congr_pred {ι α : Type} {sp : OracleSpec ι}
    {p₁ p₂ : sp.Domain → Prop} [DecidablePred p₁] [DecidablePred p₂]
    (hp : ∀ i : sp.Domain, p₁ i ↔ p₂ i) {oa : OracleComp sp α} {n : ℕ} :
    oa.IsQueryBoundP p₁ n ↔ oa.IsQueryBoundP p₂ n :=
  isQueryBound_congr
    (fun t _ => by simp only [hp t])
    (fun t b => by
      by_cases h : p₁ t
      · have h2 : p₂ t := (hp t).mp h
        simp [h, h2]
      · have h2 : ¬ p₂ t := mt (hp t).mpr h
        simp [h, h2])

/-- `GRedBounded` at uniform tag weight `1` and sampler weight `0` bounds `.inr` target queries of
`R.eval (fun _ => X) x` by `qOut` whenever `X` makes at most `q` `.inr` game queries. -/
theorem gRedBounded_eval_inr {S : Sig} {O : Ops S} {ιW κ : Type}
    {W : OracleSpec ιW} {I : Iface S (unifSpec + W)} {G : OracleSpec κ}
    {Cd : GameCodec S G} {rIn aOut out : Ty S}
    {R : CostedReduction O I G Cd rIn .unit aOut out} {q qOut B : ℕ}
    {pIn : (unifSpec + G).Domain → Prop} [DecidablePred pIn]
    {pOut : (unifSpec + W).Domain → Prop} [DecidablePred pOut]
    (hR : GRedBounded R (fun _ => 1) (fun _ => 0) q qOut B)
    {X : OracleComp (unifSpec + G) aOut.denote}
    (hX : X.IsQueryBoundP pIn q)
    (hpIn : ∀ t : (unifSpec + G).Domain, isGameQuery t ↔ pIn t)
    (hU : ∀ u, (I.fwdU u).IsQueryBoundP pOut 0) (x : rIn.denote) :
    (R.eval (fun _ => X) x).IsQueryBoundP pOut qOut := by
  have hX' : X.IsQueryBoundP (isGameQuery (G := G)) q :=
    (isQueryBoundP_congr_pred hpIn).mpr hX
  exact (R.queryBound_eval pOut (fun _ => 1) (fun _ => 0)
    (fun _ _ _ => le_rfl) hU (fun _ => X) q (fun _ => hX') x).mono hR.2.2.1

/-- `runFuel` on an adversary making at most `q` game queries makes at most
`q * h.queries w ws` target `P`-queries (uniformly in `fuel`). -/
theorem runFuel_queryBound_of_adv {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G} {σ : Ty S}
    (h : Comp O I [σ, Cd.Q] (.prod Cd.R σ)) (P : ι → Prop) [DecidablePred P]
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (hw : ∀ g x, P (I.enc g x) → 1 ≤ w g)
    (hU : ∀ n, (I.fwdU n).IsQueryBoundP P 0) {α : Type} (dflt : α)
    {oa : OracleComp (unifSpec + G) α} :
    ∀ {q : ℕ}, oa.IsQueryBoundP (isGameQuery (G := G)) q →
      ∀ (fuel : ℕ) (s : σ.denote),
        (runFuel h dflt oa fuel s).IsQueryBoundP P (q * h.queries w ws) := by
  induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro q _ fuel s
    simp [runFuel]
  | query_bind qy mx ih =>
    intro q hq fuel s
    rw [isQueryBoundP_query_bind_iff] at hq
    cases qy with
    | inl n =>
      simp only [isGameQuery, not_false_eq_true, true_or, ↓reduceIte] at hq
      simpa [runFuel] using isQueryBoundP_bind (hU n) (fun u _ => ih u (hq.2 u) fuel s)
    | inr t =>
      simp only [isGameQuery, not_true_eq_false, false_or, ↓reduceIte] at hq
      cases fuel with
      | zero => simp [runFuel]
      | succ f =>
        obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at hq
        simp only [runFuel, construct_query_bind]
        have hh := Comp.queryBound_eval P w ws hw hU h (.cons s (.cons (Cd.qenc t) .nil))
        exact (isQueryBoundP_bind hh (fun p _ => ih (Cd.rdec t p.1) (hq.2 _) f p.2)).mono
          (by rw [Nat.succ_mul]; omega)

private theorem run1_fin_queryBound {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (P : ι → Prop) [DecidablePred P] (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    (hw : ∀ g x, P (I.enc g x) → 1 ≤ w g) (hU : ∀ n, (I.fwdU n).IsQueryBoundP P 0)
    (dflt : aOut.denote)
    (fin : Mid G aOut.denote R.π.denote R.σ.denote ch.denote → OracleComp T out.denote)
    (hDone : ∀ b s', (fin (.done b s')).IsQueryBoundP P
      (max (R.chDone.queries w ws) (R.resume.queries w ws) + R.finish.queries w ws))
    (hPaused : ∀ {q' : ℕ} (t : κ) (c : ch.denote) (p : R.π.denote) (s' : R.σ.denote)
      (mx : (unifSpec + G).Range (.inr t) → OracleComp (unifSpec + G) aOut.denote),
      (∀ u, (mx u).IsQueryBoundP (isGameQuery (G := G)) q') →
      (fin (.paused t c p s' mx)).IsQueryBoundP P
        (q' * max (R.handlePre.queries w ws) (R.handlePost.queries w ws) +
          max (R.chDone.queries w ws) (R.resume.queries w ws) + R.finish.queries w ws))
    {oa : OracleComp (unifSpec + G) aOut.denote} :
    ∀ {q : ℕ}, oa.IsQueryBoundP (isGameQuery (G := G)) q →
      ∀ (f1 : ℕ) (s : R.σ.denote),
        (R.run1 dflt oa f1 s >>= fin).IsQueryBoundP P
          (q * max (R.handlePre.queries w ws) (R.handlePost.queries w ws) +
            max (R.chDone.queries w ws) (R.resume.queries w ws) + R.finish.queries w ws) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro q _ f1 s
    simp only [TwoStageCostedReduction.run1, construct_pure, pure_bind]
    exact (hDone a s).mono (by omega)
  | query_bind qy mx ih =>
    intro q hq f1 s
    rw [isQueryBoundP_query_bind_iff] at hq
    cases qy with
    | inl n =>
      simp only [isGameQuery, not_false_eq_true, true_or, ↓reduceIte] at hq
      rw [show R.run1 dflt (liftM ((unifSpec + G).query (.inl n)) >>= mx) f1 s =
          (I.fwdU n >>= fun u => R.run1 dflt (mx u) f1 s) by
            simp only [TwoStageCostedReduction.run1, construct_query_bind],
        bind_assoc,
        ← Nat.zero_add (q * max (R.handlePre.queries w ws) (R.handlePost.queries w ws) +
          max (R.chDone.queries w ws) (R.resume.queries w ws) + R.finish.queries w ws)]
      exact isQueryBoundP_bind (hU n) fun u _ => ih u (hq.2 u) f1 s
    | inr t =>
      simp only [isGameQuery, not_true_eq_false, false_or, ↓reduceIte] at hq
      cases f1 with
      | zero =>
        simp only [TwoStageCostedReduction.run1, construct_query_bind, pure_bind]
        exact (hDone dflt s).mono (by omega)
      | succ f =>
        obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at hq
        rw [show R.run1 dflt (liftM ((unifSpec + G).query (.inr t)) >>= mx) (f + 1) s =
            (R.handlePre.eval (.cons s (.cons (Cd.qenc t) .nil)) >>= fun res =>
              match res with
              | .inl (v, s') => R.run1 dflt (mx (Cd.rdec t v)) f s'
              | .inr (c, p, s') => pure (.paused t c p s' mx)) by
              simp only [TwoStageCostedReduction.run1, construct_query_bind]
              exact bind_congr fun res => by rcases res with ⟨_, _⟩ | ⟨_, _, _⟩ <;> rfl,
          bind_assoc]
        have hpre := Comp.queryBound_eval P w ws hw hU R.handlePre
          (.cons s (.cons (Cd.qenc t) .nil))
        have hM1 : R.handlePre.queries w ws ≤
            max (R.handlePre.queries w ws) (R.handlePost.queries w ws) := le_max_left _ _
        refine (isQueryBoundP_bind hpre
          (m := q' * max (R.handlePre.queries w ws) (R.handlePost.queries w ws) +
            max (R.chDone.queries w ws) (R.resume.queries w ws) + R.finish.queries w ws)
          fun res _ => ?_).mono (by rw [Nat.succ_mul]; omega)
        rcases res with ⟨v, s'⟩ | ⟨c, p, s'⟩
        · exact ih (Cd.rdec t v) (hq.2 _) f s'
        · simp only [pure_bind]
          exact hPaused t c p s' mx hq.2

/-- Evaluating both stages (`eval1 >>= eval2`) of a `TwoStageCostedReduction` on an adversary
making at most `q` game queries makes at most `R.totalQueries w ws q` target `P`-queries. -/
theorem twoStage_queryBound_eval12 {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (P : ι → Prop) [DecidablePred P] (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    (hw : ∀ g x, P (I.enc g x) → 1 ≤ w g) (hU : ∀ n, (I.fwdU n).IsQueryBoundP P 0)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (q : ℕ)
    (hA : ∀ a, (A a).IsQueryBoundP (isGameQuery (G := G)) q)
    (x : rIn.denote) (y : rIn2.denote) (f1 f2 : ℕ) (dflt : aOut.denote) :
    ((R.eval1 A x f1 dflt) >>= fun cm => R.eval2 cm.2 y f2 dflt).IsQueryBoundP P
      (R.totalQueries w ws q) := by
  unfold TwoStageCostedReduction.eval1 TwoStageCostedReduction.totalQueries
  simp only [bind_assoc]
  refine IsQueryBoundP.mono
    (isQueryBoundP_bind
      (Comp.queryBound_eval P w ws hw hU R.init (.cons x .nil))
      (m := q * max (R.handlePre.queries w ws) (R.handlePost.queries w ws) +
        max (R.chDone.queries w ws) (R.resume.queries w ws) + R.finish.queries w ws)
      (fun as _ => by
        rcases as with ⟨a, s⟩
        dsimp only
        refine run1_fin_queryBound R P w ws hw hU dflt _ (fun b s' => ?_)
          (fun {q'} t c p s' mx hmx => ?_) (hA a) f1 s
        · simp only [bind_assoc, pure_bind, TwoStageCostedReduction.eval2]
          refine (isQueryBoundP_bind
            (Comp.queryBound_eval P w ws hw hU R.chDone (.cons s' (.cons b .nil)))
            (fun _ _ => Comp.queryBound_eval P w ws hw hU R.finish
              (.cons s' (.cons b (.cons y .nil))))).mono ?_
          have : R.chDone.queries w ws ≤ max (R.chDone.queries w ws) (R.resume.queries w ws) :=
            le_max_left _ _
          omega
        · simp only [pure_bind, TwoStageCostedReduction.eval2]
          have hM2 : R.handlePost.queries w ws ≤
              max (R.handlePre.queries w ws) (R.handlePost.queries w ws) := le_max_right _ _
          have hC2 : R.resume.queries w ws ≤
              max (R.chDone.queries w ws) (R.resume.queries w ws) := le_max_right _ _
          have hmul : q' * R.handlePost.queries w ws ≤
              q' * max (R.handlePre.queries w ws) (R.handlePost.queries w ws) :=
            Nat.mul_le_mul_left q' hM2
          refine (isQueryBoundP_bind
            (Comp.queryBound_eval P w ws hw hU R.resume (.cons s' (.cons p (.cons y .nil))))
            (m := q' * R.handlePost.queries w ws + R.finish.queries w ws)
            fun vs _ => isQueryBoundP_bind
              (runFuel_queryBound_of_adv R.handlePost P w ws hw hU dflt
                (hmx (Cd.rdec t vs.1)) f2 vs.2)
              fun bs _ => Comp.queryBound_eval P w ws hw hU R.finish
                (.cons bs.2 (.cons bs.1 (.cons y .nil)))).mono ?_
          omega)) ?_
  omega

/-- `GTwoStageBounded` at uniform tag weight `1` and sampler weight `0` bounds `.inr` target queries
of `evalTwoStage1 R fuel dflt (fun _ => X) x` by `qOut`. -/
theorem gTwoStageBounded_evalTwoStage1_inr {S : Sig} {O : Ops S} {ιW κ : Type}
    {W : OracleSpec ιW} {I : Iface S (unifSpec + W)} {G : OracleSpec κ}
    {Cd : GameCodec S G} {rIn aOut out : Ty S}
    {R : TwoStageCostedReduction O I G Cd rIn .unit aOut .unit .unit out} {q qOut B : ℕ}
    {pIn : (unifSpec + G).Domain → Prop} [DecidablePred pIn]
    {pOut : (unifSpec + W).Domain → Prop} [DecidablePred pOut]
    (hR : GTwoStageBounded R (fun _ => 1) (fun _ => 0) q qOut B)
    {X : OracleComp (unifSpec + G) aOut.denote}
    (hX : X.IsQueryBoundP pIn q)
    (hpIn : ∀ t : (unifSpec + G).Domain, isGameQuery t ↔ pIn t)
    (hU : ∀ u, (I.fwdU u).IsQueryBoundP pOut 0)
    (fuel : ℕ) (dflt : aOut.denote) (x : rIn.denote) :
    (evalTwoStage1 R fuel dflt (fun _ => X) x).IsQueryBoundP pOut qOut := by
  have hX' : X.IsQueryBoundP (isGameQuery (G := G)) q :=
    (isQueryBoundP_congr_pred hpIn).mpr hX
  exact (twoStage_queryBound_eval12 R pOut (fun _ => 1) (fun _ => 0)
    (fun _ _ _ => le_rfl) hU (fun _ => X) q (fun _ => hX') x () fuel fuel dflt).mono hR.2.2.1

/-! ## 2. `RefuseB0.refuseCorrB0` query-count and wire-fit preservation -/

section Refuse

variable {St Msg Coins C : Type}

/-- `RefuseB0.refuseCorrB0` preserves `SM.MakesAtMostQueries`. -/
theorem refuseCorrB0_makesAtMostQueries [DecidableEq C]
    (A : Adversary St Msg Coins C) (q : ℕ) (hq : MakesAtMostQueries A q) :
    MakesAtMostQueries (refuseCorrB0 A) q := by
  rw [refuseCorrB0_eq]
  exact refuseCorrB0_queries A q hq

private theorem allGameQueriesFit_map {ι α β : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    (n : ℕ) (f : α → β) :
    ∀ (oa : OracleComp (unifSpec + G) α), AllGameQueriesFit n oa → AllGameQueriesFit n (f <$> oa) := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _; trivial
  | query_bind qy _ ih =>
    cases qy with
    | inl u =>
      simp only [AllGameQueriesFit, map_bind, construct_query_bind] at ih ⊢
      exact fun h v => ih v (h v)
    | inr t =>
      simp only [AllGameQueriesFit, map_bind, construct_query_bind] at ih ⊢
      exact fun h => ⟨h.1, fun v => ih v (h.2 v)⟩

private theorem stateT_lift_run {m : Type → Type} [Monad m] {σ α : Type} (x : m α) (s : σ) :
    (StateT.lift x : StateT σ m α).run s = (x >>= fun a => pure (a, s)) := rfl

private theorem query_eq_liftM (t : (unifSpec + spec St Msg Coins C).Domain) :
    (query (spec := unifSpec + spec St Msg Coins C) t : AdversaryComp St Msg Coins C _) =
      liftM ((unifSpec + spec St Msg Coins C).query t) := rfl

private theorem allGameQueriesFit_bind {ι α β : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    (n : ℕ) {x : OracleComp (unifSpec + G) α} {k : α → OracleComp (unifSpec + G) β}
    (hx : AllGameQueriesFit n x) (hk : ∀ a, AllGameQueriesFit n (k a)) :
    AllGameQueriesFit n (x >>= k) := by
  induction x using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using hk a
  | query_bind qy _ ih =>
    cases qy with
    | inl u =>
      simp only [AllGameQueriesFit, bind_assoc, construct_query_bind] at hx ih ⊢
      exact fun v => ih v (hx v)
    | inr t =>
      simp only [AllGameQueriesFit, bind_assoc, construct_query_bind] at hx ih ⊢
      exact ⟨hx.1, fun v => ih v (hx.2 v)⟩

private theorem allGameQueriesFit_refuseStep [DecidableEq C]
    [BitCodec (spec St Msg Coins C).Domain] (n : ℕ)
    (o : (spec St Msg Coins C).Domain) (ho : (BitCodec.encode o).length ≤ n)
    (rs : RefuseState C) :
    AllGameQueriesFit n
      ((refuseCorrB0Impl (St := St) (Msg := Msg) (Coins := Coins) (C := C) (.inr o)).run rs) := by
  rcases o with ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
  · change AllGameQueriesFit n
      ((refuseTransmit (St := St) (Msg := Msg) (Coins := Coins) (C := C) (P, m, r)).run rs)
    unfold refuseTransmit transmitQuery
    simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind, query_eq_liftM]
    refine ⟨ho, fun (res : Option C) => ?_⟩
    rcases res with _ | _ <;> trivial
  · change AllGameQueriesFit n
      ((refuseChall (St := St) (Msg := Msg) (Coins := Coins) (C := C) (P, m₀, m₁, r)).run rs)
    unfold refuseChall challQuery
    simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind, query_eq_liftM]
    refine ⟨ho, fun (res : Option C) => ?_⟩
    rcases res with _ | _ <;> trivial
  · change AllGameQueriesFit n
      ((refuseDeliver (St := St) (Msg := Msg) (Coins := Coins) (C := C) (P, c)).run rs)
    unfold refuseDeliver deliverQuery
    simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind, query_eq_liftM]
    refine ⟨ho, fun (res : Option (RecvResult Msg)) => ?_⟩
    rcases res with _ | (_ | _) <;> trivial
  · change AllGameQueriesFit n
      ((refuseInject (St := St) (Msg := Msg) (Coins := Coins) (C := C) (P, c)).run rs)
    unfold refuseInject injectQuery
    simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind, query_eq_liftM]
    refine ⟨ho, fun (res : Option (RecvResult Msg)) => ?_⟩
    rcases res with _ | (_ | _) <;> trivial
  · change AllGameQueriesFit n
      ((refuseCorr (St := St) (Msg := Msg) (Coins := Coins) (C := C) P).run rs)
    unfold refuseCorr corrQuery
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · simp [StateT.run_pure, AllGameQueriesFit]
    · simp only [stateT_lift_run, query_eq_liftM]
      exact ⟨ho, fun _ => trivial⟩

private theorem allGameQueriesFit_simulateQ_refuse [DecidableEq C]
    [BitCodec (spec St Msg Coins C).Domain] (n : ℕ) {α : Type}
    (oa : AdversaryComp St Msg Coins C α) (h : AllGameQueriesFit n oa) :
    ∀ rs : RefuseState C,
      AllGameQueriesFit n
        ((simulateQ
            (refuseCorrB0Impl (St := St) (Msg := Msg) (Coins := Coins) (C := C))
            oa).run rs) := by
  induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro rs
    trivial
  | query_bind qy mx ih =>
    intro rs
    cases qy with
    | inl u =>
      simp only [AllGameQueriesFit, construct_query_bind] at h
      rw [simulateQ_query_bind, StateT.run_bind]
      change AllGameQueriesFit n
        (((StateT.lift (query (spec := unifSpec + spec St Msg Coins C) (.inl u)) :
            RefuseM St Msg Coins C _).run rs) >>=
          fun p => (simulateQ refuseCorrB0Impl (mx p.1)).run p.2)
      simp only [stateT_lift_run, bind_assoc, pure_bind, query_eq_liftM]
      exact fun v => ih v (h v) rs
    | inr o =>
      simp only [AllGameQueriesFit, construct_query_bind] at h
      rw [simulateQ_query_bind, StateT.run_bind]
      exact allGameQueriesFit_bind n (allGameQueriesFit_refuseStep n o h.1 rs)
        (fun p => ih p.1 (h.2 p.1) p.2)

/-- `RefuseB0.refuseCorrB0` preserves `AllGameQueriesFit n`: every game query forwarded to the
underlying `SM.spec` is identical to the adversary's own query, and refused `corr-B` queries emit
no game query. -/
theorem refuseCorrB0_allGameQueriesFit [DecidableEq C]
    [BitCodec (spec St Msg Coins C).Domain] (n : ℕ)
    (A : Adversary St Msg Coins C) (h : AllGameQueriesFit n A) :
    AllGameQueriesFit n (refuseCorrB0 A) := by
  unfold refuseCorrB0
  rw [StateT.run'_eq]
  exact allGameQueriesFit_map n Prod.fst _ (allGameQueriesFit_simulateQ_refuse n A h {})

end Refuse

/-! ## 3. Unconditional `natFieldsFit` for `e2eSessionCodec` and `extractPtPrfCodec` -/

/-- Pointwise conjunction of two `MapsCongr.Classes` bundles. -/
@[expose] def Classes.inter {Pt : Type} {ℓ : ℕ}
    (K₁ K₂ : Classes Pt ℓ) : Classes Pt ℓ where
  sess X := K₁.sess X ∧ K₂.sess X
  f8 X := K₁.f8 X ∧ K₂.f8 X
  df X := K₁.df X ∧ K₂.df X
  fs X := K₁.fs X ∧ K₂.fs X
  pub X := K₁.pub X ∧ K₂.pub X
  slot X := K₁.slot X ∧ K₂.slot X
  prfFam F := K₁.prfFam F ∧ K₂.prfFam F

/-- `SessPres` distributes over `Classes.inter`. -/
theorem SessPres.inter {Pt : Type} {ℓ qep q : ℕ} {K₁ K₂ : Classes Pt ℓ} {M' : SessionMaps Pt ℓ}
    (h₁ : SessPres K₁ qep q M') (h₂ : SessPres K₂ qep q M') :
    SessPres (Classes.inter K₁ K₂) qep q M' where
  fs := {
    pubRed := fun X h => ⟨h₁.fs.pubRed X h.1, h₂.fs.pubRed X h.2⟩
    multiRed := fun la X h => ⟨h₁.fs.multiRed la X h.1, h₂.fs.multiRed la X h.2⟩
    multiRedAuth := fun la X h => ⟨h₁.fs.multiRedAuth la X h.1, h₂.fs.multiRedAuth la X h.2⟩
    slotSaltRed := fun j hj X h => ⟨h₁.fs.slotSaltRed j hj X h.1, h₂.fs.slotSaltRed j hj X h.2⟩
    slotWireRed := fun j hj X h => ⟨h₁.fs.slotWireRed j hj X h.1, h₂.fs.slotWireRed j hj X h.2⟩ }
  fig8 := {
    challSim := fun X h => ⟨h₁.fig8.challSim X h.1, h₂.fig8.challSim X h.2⟩
    privRedB := fun i hi X h => ⟨h₁.fig8.privRedB i hi X h.1, h₂.fig8.privRedB i hi X h.2⟩
    redFSAuth := fun tL htL t ht j hj st la X h =>
      ⟨h₁.fig8.redFSAuth tL htL t ht j hj st la X h.1,
        h₂.fig8.redFSAuth tL htL t ht j hj st la X h.2⟩
    redFSPriv := fun i hi X h => ⟨h₁.fig8.redFSPriv i hi X h.1, h₂.fig8.redFSPriv i hi X h.2⟩
    redFSPrivCoin := fun i hi X h =>
      ⟨h₁.fig8.redFSPrivCoin i hi X h.1, h₂.fig8.redFSPrivCoin i hi X h.2⟩ }
  spkLeakRed X h := ⟨h₁.spkLeakRed X h.1, h₂.spkLeakRed X h.2⟩
  simFig8 X h := ⟨h₁.simFig8 X h.1, h₂.simFig8 X h.2⟩
  simDeliverForge X h := ⟨h₁.simDeliverForge X h.1, h₂.simDeliverForge X h.2⟩
  challSimDF X h := ⟨h₁.challSimDF X h.1, h₂.challSimDF X h.2⟩
  B_fs2 t ht j hj st la X h := ⟨h₁.B_fs2 t ht j hj st la X h.1, h₂.B_fs2 t ht j hj st la X h.2⟩
  B_fs3 t ht j hj st la X h := ⟨h₁.B_fs3 t ht j hj st la X h.1, h₂.B_fs3 t ht j hj st la X h.2⟩
  B_fs_u tL htL par t ht j hj st la X h :=
    ⟨h₁.B_fs_u tL htL par t ht j hj st la X h.1, h₂.B_fs_u tL htL par t ht j hj st la X h.2⟩

/-! ## 5. Concrete query-bounded classes `qbClasses` and unconditional `adv` / `refuse` / `pres` -/

/-- Concrete adversary classes at wire bit bound `n` and session query fuel `q`:
* `sess`: at most `q` game queries and every game query encodes in `≤ n` bits;
* `f8`, `df`: at most `q` game queries;
* `fs`, `pub`, `slot`: at most `min (2 * q) (q + 2)` game queries;
* `prfFam`: for every seed `s`, `F s` makes at most `q + 1` PRF queries. -/
@[expose] def qbClasses (Pt : Type) (ℓ n q : ℕ) : Classes Pt ℓ where
  sess X := MakesAtMostQueries X q ∧ AllGameQueriesFit n X
  f8 X := MakesAtMostQueries X q
  df X := X.IsQueryBoundP (· matches Sum.inr _) q
  fs X := CryptoGames.FSAEAD.MakesAtMostQueries X (min (2 * q) (q + 2))
  pub X := CryptoGames.FSAEAD.MakesAtMostQueries X (min (2 * q) (q + 2))
  slot X := X.IsQueryBoundP (· matches Sum.inr _) (min (2 * q) (q + 2))
  prfFam F := ∀ s : BitVec 256, (F s).IsQueryBoundP (· matches Sum.inr _) (q + 1)

/-- Discharges `SessionRAMLink.adv` for `qbClasses`. -/
theorem qbClasses_adv (Pt : Type) (ℓ n q : ℕ) (X : SessAdv ℓ)
    (hq : MakesAtMostQueries X q) (hfit : AllGameQueriesFit n X) :
    (qbClasses Pt ℓ n q).sess X :=
  ⟨hq, hfit⟩

/-- Discharges `SessionRAMLink.refuse` for `qbClasses`. -/
theorem qbClasses_refuse (Pt : Type) (ℓ n q : ℕ) (X : SessAdv ℓ)
    (h : (qbClasses Pt ℓ n q).sess X) :
    (qbClasses Pt ℓ n q).sess (refuseCorrB0 X) :=
  ⟨refuseCorrB0_makesAtMostQueries X q h.1, refuseCorrB0_allGameQueriesFit n X h.2⟩

private theorem fwdU_inr_zero {ιW : Type} {W : OracleSpec ιW}
    {pOut : (unifSpec + W).Domain → Prop} [DecidablePred pOut]
    (hp0 : ∀ u, ¬ pOut (.inl u)) (u : unifSpec.Domain) :
    (query (spec := unifSpec + W) (.inl u) :
      OracleComp (unifSpec + W) (unifSpec.Range u)).IsQueryBoundP pOut 0 := by
  change (liftM ((unifSpec + W).query (.inl u)) :
    OracleComp (unifSpec + W) _).IsQueryBoundP pOut 0
  rw [isQueryBoundP_query_iff]
  exact fun h => absurd h (hp0 u)

/-- Discharges `FsPres` for any `FsCostedReds` bundle satisfying `fsCostedBounds`. -/
theorem qbClasses_fsPres {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ n q qep : ℕ} {C : Crypto} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {R : CryptoVerification.LibsignalSession.FsCostedReds C protoSignalCodec ℓ encT idOf}
    (hFs : CryptoVerification.LibsignalSession.fsCostedBounds (min (2 * q) (q + 2)) qep R) :
    FsPres (qbClasses Pt ℓ n q) (min (2 * q) (q + 2)) (fsDslMaps (min (2 * q) (q + 2)) R) where
  pubRed X hX :=
    gRedBounded_eval_inr hFs.1 (hX : X.IsQueryBoundP _ _)
      (fun t => by cases t <;> simp [isGameQuery])
      (fwdU_inr_zero fun _ h => by cases h) ()
  multiRed la X hX :=
    gTwoStageBounded_evalTwoStage1_inr (hFs.2.2.1 la) (hX : X.IsQueryBoundP _ _)
      (fun t => by cases t <;> simp [isGameQuery])
      (fwdU_inr_zero fun _ h => by cases h) (min (2 * q) (q + 2)) false ()
  multiRedAuth la X hX :=
    gTwoStageBounded_evalTwoStage1_inr (hFs.2.2.2.2.2.2.2.2 la) (hX : X.IsQueryBoundP _ _)
      (fun t => by cases t <;> simp [isGameQuery])
      (fwdU_inr_zero fun _ h => by cases h) (min (2 * q) (q + 2)) false ()
  slotSaltRed j hj X hX :=
    gRedBounded_eval_inr (hFs.2.2.2.1 j hj) hX
      (fun t => by cases t <;> simp [isGameQuery])
      (fwdU_inr_zero fun _ h => by cases h) ()
  slotWireRed j hj X hX :=
    gRedBounded_eval_inr (hFs.2.2.2.2.2.1 j hj) hX
      (fun t => by cases t <;> simp [isGameQuery])
      (fwdU_inr_zero fun _ h => by cases h) ()

/-- Discharges `Fig8Pres` for any `Fig8CostedReds` bundle satisfying `fig8CostedBounds`. -/
theorem qbClasses_fig8Pres {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ n q qe : ℕ} {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → CryptoVerification.E2E.Bytes} {encT : Pt → PublicKey}
    {idOf : Party → IdentityKey} {lam : Pt}
    {R : CryptoVerification.LibsignalSession.Fig8CostedReds Dh encPt C protoSignalCodec ℓ encT
      idOf lam}
    (hF8 : CryptoVerification.LibsignalSession.fig8CostedBounds q qe R) :
    Fig8Pres (qbClasses Pt ℓ n q) qe q (fig8DslMaps R) where
  challSim X hX :=
    gRedBounded_eval_inr hF8.1 (hX : X.IsQueryBoundP _ _)
      (fun t => by cases t <;> simp [isGameQuery])
      (fwdU_inr_zero fun _ h => by cases h) ()
  privRedB i hi X hX :=
    gRedBounded_eval_inr (hF8.2.1 i hi) (hX : X.IsQueryBoundP _ _)
      (fun t => by cases t <;> simp [isGameQuery])
      (fwdU_inr_zero fun _ h => by cases h) ()
  redFSAuth tL htL t ht j hj stage la X hX :=
    hF8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 tL htL t ht j hj stage la X hX
  redFSPriv i hi X hX :=
    hF8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi X hX
  redFSPrivCoin i hi X hX :=
    hF8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i hi X hX

/-- Discharges `SessPres` for any `SessionCostedReductions` bundle satisfying
`sessionCostedReductionsBounded`. -/
theorem qbClasses_sessPres_of_bounded {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ n qep q : ℕ} {C : Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {idA idB : IdentityKey} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → CryptoVerification.E2E.Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    {R : CryptoVerification.E2E.SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam}
    (hB : CryptoVerification.E2E.sessionCostedReductionsBounded ℓ C K idA idB Dh encPt encT decT
      lam qep q R) :
    SessPres (qbClasses Pt ℓ n q) qep q (dslMaps q R) where
  fs := qbClasses_fsPres hB.2.2.1
  fig8 := qbClasses_fig8Pres hB.2.1
  spkLeakRed X hX s :=
    gRedBounded_eval_inr hB.1.1 (hX.1 : X.IsQueryBoundP _ _)
      (fun t => by cases t <;> simp [isGameQuery])
      (fwdU_inr_zero fun _ h => by cases h) s
  simFig8 X hX :=
    gRedBounded_eval_inr hB.2.2.2.1 (hX.1 : X.IsQueryBoundP _ _)
      (fun t => by cases t <;> simp [isGameQuery])
      (fwdU_inr_zero fun _ h => by cases h) ()
  simDeliverForge X hX :=
    gRedBounded_eval_inr hB.2.2.2.2.1 (hX.1 : X.IsQueryBoundP _ _)
      (fun t => by cases t <;> simp [isGameQuery])
      (fwdU_inr_zero fun _ h => by cases h) ()
  challSimDF X hX :=
    gRedBounded_eval_inr hB.2.2.2.2.2.2.2.1 hX
      (fun t => by cases t <;> simp [isGameQuery])
      (fwdU_inr_zero fun _ h => by cases h) ()
  B_fs2 t ht j hj stage la X hX :=
    (hB.2.2.2.2.2.2.2.2.2.2.2.1 t ht X hX).2 j hj stage la
  B_fs3 t ht j hj stage la X hX :=
    (hB.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht X hX).2 j hj stage la
  B_fs_u tL htL par t ht j hj stage la X hX :=
    (hB.2.2.2.2.2.2.2.2.2.2.2.2.2 tL htL par t ht X hX).2 j hj stage la

/-- **Unconditional `SessionRAMLink.pres` for `qbClasses`** on `v1SessionRedsHaltedClamped`. -/
theorem qbClasses_sessPres {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ n : ℕ) (C : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → CryptoVerification.E2E.Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep q : ℕ) :
    SessPres (qbClasses Pt ℓ n q) qep q
      (dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)) :=
  qbClasses_sessPres_of_bounded
    (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)

end Computational.Proofs.WordRAM.Session.ClassesInst
