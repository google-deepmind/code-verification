/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompileSim

/-!
# Input-Dependent Query-Shape Byte Checker (`AuthSigValLevQ`)

Untrusted proof module (`std3` axioms only). Cap-parametric copy of the `AuthSigValLev` byte-shape
evaluator `evalCompLev`, with the query-answer shape supplied by an arbitrary
`qOut : (g : Tag) → TyLev (dom g) → Option (TyLev (cod g))` that may depend on the argument shape
(e.g. honest `aeadEnc` answers have length `pt + 24`). Soundness (`evalCompLevQ_sound`,
`CheckPostGenQ.sound`) holds over `gsupp` for any `AnsPred A` with `QOutSound L1 L2 L3 L4 A qOut`.
Only `ValLev` (byte lengths) is tracked; `NatLN` / `compFitsW` are out of scope here.
`AuthSigValLev` itself is unchanged.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLevQ

open OracleComp OracleSpec
open _root_.ReductionDsl (Comp Env Expr Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (EnvLev EnvLev_cons EnvLevShp
  evalExprLev evalExprLev_rename evalExprLev_sound qArgLevChk queryOutLev queryOutLev_sound
  sample_valLev_const_zero TyLev tyLevConst tyLevJoin tyLevLeB tyLevNormL4 ValLev valLev_join_left
  valLev_join_right valLev_mono_L123 valLev_normL4 valLev_of_leB valLev_zero_of_normL4)
open _root_.ReductionDsl (foldML iterM)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_consumeFirstML_mem gsupp_findML_mem
  gsupp_mapML_mem gsupp_query_inr_subset mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (iterM_succ_right foldML_append_single)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (dispatchAuthQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (nativeAnsAG auAuthSigDdhCapG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthSigDdhAnsBridge)

/-- Query-answer shape oracle: argument shape `se` to answer shape (`none` = reject). -/
abbrev QOut : Type :=
  (g : pqAuthSigAndDdhIface.Tag) → TyLev (pqAuthSigAndDdhIface.dom g) →
    Option (TyLev (pqAuthSigAndDdhIface.cod g))

/-- Semantic soundness of `qOut` w.r.t. answer predicate `A` at levels `L1 .. L4`. -/
@[expose] def QOutSound (L1 L2 L3 L4 : ℕ) (A : AnsPred pqAuthSigAndDdhIface) (qOut : QOut) : Prop :=
  ∀ (g : pqAuthSigAndDdhIface.Tag) (se : TyLev (pqAuthSigAndDdhIface.dom g))
    (sc : TyLev (pqAuthSigAndDdhIface.cod g)) (x : (pqAuthSigAndDdhIface.dom g).denote)
    (y : (pqAuthSigAndDdhIface.cod g).denote),
    qOut g se = some sc → ValLev L1 L2 L3 L4 (pqAuthSigAndDdhIface.dom g) se x → A g x y →
      ValLev L1 L2 L3 L4 (pqAuthSigAndDdhIface.cod g) sc y

/-- The constant `AuthSigValLev` query shapes as a `QOut` (`evalCompLev = evalCompLevQ qOutConst`). -/
@[expose] def qOutConst (spqrSendCap : ℕ) (tight : Bool) : QOut := fun g se =>
  if qArgLevChk tight g se then some (queryOutLev spqrSendCap g) else none

/-- `evalCompLev` with the query answer shape delegated to `qOut` (`2`-step fixed point on
`iter` and `foldM`). -/
@[expose] def evalCompLevQ (qOut : QOut) :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    EnvLevShp Γ → Comp pqAtomicOps pqAuthSigAndDdhIface Γ t → Option (TyLev t)
  | _, _, sh, .ret e => evalExprLev sh e
  | _, _, sh, .bind c k =>
      match evalCompLevQ qOut sh c with
      | some sc => evalCompLevQ qOut (.cons sc sh) k
      | none => none
  | _, t, sh, .ite b c d =>
      match evalExprLev sh b, evalCompLevQ qOut sh c,
          evalCompLevQ qOut sh d with
      | some _, some sc, some sd => some (tyLevJoin t sc sd)
      | _, _, _ => none
  | _, t, sh, .caseOpt (t := t0) e n s =>
      match evalExprLev sh e with
      | some se =>
          match evalCompLevQ qOut sh n,
              evalCompLevQ qOut (EnvLevShp.cons (t := t0) se sh) s with
          | some sn, some ss => some (tyLevJoin t sn ss)
          | _, _ => none
      | none => none
  | _, t, sh, .caseSum e l r =>
      match evalExprLev sh e with
      | some se =>
          match evalCompLevQ qOut (.cons se.1 sh) l,
              evalCompLevQ qOut (.cons se.2 sh) r with
          | some sl, some sr => some (tyLevJoin t sl sr)
          | _, _ => none
      | none => none
  | _, _, sh, .sample s e =>
      match evalExprLev sh e with
      | some _ => some (tyLevConst (.const 0) (pqAuthSigAndDdhIface.smp.sTy s))
      | none => none
  | _, _, sh, .query g e =>
      match evalExprLev sh e with
      | some se =>
          qOut g se
      | none => none
  | _, t, sh, .iter _ e body =>
      match evalExprLev sh e with
      | some se =>
          match evalCompLevQ qOut (.cons se sh) body with
          | some s1 =>
              let inv := tyLevJoin t se s1
              match evalCompLevQ qOut (.cons inv sh) body with
              | some s2 => if tyLevLeB t s2 inv then some inv else none
              | none => none
          | none => none
      | none => none
  | _, _, sh, .findM (t := t0) _ l p =>
      match evalExprLev sh l with
      | some sl =>
          match evalCompLevQ qOut (EnvLevShp.cons (t := t0) sl sh) p with
          | some _ => some (sl : TyLev (.opt t0))
          | none => none
      | none => none
  | _, _, sh, .anyM (t := t0) _ l p =>
      match evalExprLev sh l with
      | some sl =>
          match evalCompLevQ qOut (EnvLevShp.cons (t := t0) sl sh) p with
          | some _ => some ()
          | none => none
      | none => none
  | _, _, sh, .mapM (t := t0) (u := u0) _ l f =>
      match evalExprLev sh l with
      | some sl =>
          match evalCompLevQ qOut (EnvLevShp.cons (t := t0) sl sh) f with
          | some sf => some (sf : TyLev (.list u0))
          | none => none
      | none => none
  | _, _, sh, .consumeFirstM (t := t0) _ l p mk =>
      match evalExprLev sh l with
      | some sl =>
          match evalCompLevQ qOut (EnvLevShp.cons (t := t0) sl sh) p,
              evalExprLev (EnvLevShp.cons (t := t0) sl sh) mk with
          | some _, some sm => some ((), tyLevJoin t0 (sl : TyLev t0) sm)
          | _, _ => none
      | none => none
  | _, b, sh, .foldM (t := t0) _ l z f =>
      match evalExprLev sh l, evalExprLev sh z with
      | some sl, some sz =>
          match evalCompLevQ qOut (EnvLevShp.cons (t := t0) sl (.cons sz sh)) f with
          | some s1 =>
              let inv := tyLevJoin b sz s1
              match evalCompLevQ qOut (EnvLevShp.cons (t := t0) sl (.cons inv sh)) f with
              | some s2 => if tyLevLeB b s2 inv then some inv else none
              | none => none
          | none => none
      | _, _ => none

/-- Post-shape check: `evalCompLevQ` result, `L4`-normalised, is below `post`. -/
@[expose] def checkCompPostQ (qOut : QOut) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (sh : EnvLevShp Γ) (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) (post : TyLev t) : Bool :=
  match evalCompLevQ qOut sh c with
  | some sc => tyLevLeB t (tyLevNormL4 t sc) post
  | none => false

theorem evalCompLevQ_sound_aux {L1 L2 L3 L4 : ℕ} (hL200 : L1 + L2 + L3 + L4 ≤ 2 ^ 194)
    (hsum : L1 + L2 + L3 ≤ L4) (A : AnsPred pqAuthSigAndDdhIface) (qOut : QOut)
    (hQ : QOutSound L1 L2 L3 L4 A qOut) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t)
      (sh : EnvLevShp Γ) {sc : TyLev t} (ρ : Env Γ),
      evalCompLevQ qOut sh c = some sc →
      EnvLev L1 L2 L3 L4 sh ρ →
      (∀ v ∈ gsupp pqAuthSigAndDdhIface A (wireEval c ρ),
        ValLev L1 L2 L3 L4 t sc v) ∧
      compQFit A (fun _ _ => True) c ρ := by
  intro Γ t c
  induction c with
  | ret e =>
      intro sh sc ρ hc hρ
      dsimp only [evalCompLevQ] at hc
      refine ⟨fun v hv => ?_, trivial⟩
      have heq : v = e.eval ρ := mem_gsupp_pure hv
      rw [heq]
      exact evalExprLev_sound hL200 hsum e sh ρ hc hρ
  | bind c k ihc ihk =>
      intro sh sc ρ hc hρ
      dsimp only [evalCompLevQ] at hc
      rcases hc0 : evalCompLevQ qOut sh c with _ | s0
      · rw [hc0] at hc; cases hc
      · rw [hc0] at hc; dsimp only at hc
        obtain ⟨hvc, hqc⟩ := ihc sh ρ hc0 hρ
        refine ⟨fun v hv => ?_, hqc, fun x hx => (ihk (.cons s0 sh) (.cons x ρ) hc ⟨hvc x hx, hρ⟩).2⟩
        obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv
        exact (ihk (.cons s0 sh) (.cons x ρ) hc ⟨hvc x hx, hρ⟩).1 v hv'
  | ite b c d ihc ihd =>
      intro sh sc ρ hc hρ
      dsimp only [evalCompLevQ] at hc
      rcases hb : evalExprLev sh b with _ | sb
      · rw [hb] at hc; cases hc
      · rcases hc1 : evalCompLevQ qOut sh c with _ | s1
        · rw [hb, hc1] at hc; cases hc
        · rcases hd1 : evalCompLevQ qOut sh d with _ | s2
          · rw [hb, hc1, hd1] at hc; cases hc
          · rw [hb, hc1, hd1] at hc; injection hc with hc; subst hc
            simp only [wireEval, compQFit]
            cases hbv : b.eval ρ
            · simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨hvd, hqd⟩ := ihd sh ρ hd1 hρ
              exact ⟨fun v hv => valLev_join_right hsum _ s1 s2 (hvd v hv), hqd⟩
            · simp only [↓reduceIte]
              obtain ⟨hvc, hqc⟩ := ihc sh ρ hc1 hρ
              exact ⟨fun v hv => valLev_join_left hsum _ s1 s2 (hvc v hv), hqc⟩
  | @caseOpt _ t0 _ e n s0 ihn ihs =>
      intro sh sc ρ hc hρ
      dsimp only [evalCompLevQ] at hc
      rcases he : evalExprLev sh e with _ | se
      · rw [he] at hc; cases hc
      · rw [he] at hc; dsimp only at hc
        rcases hn : evalCompLevQ qOut sh n with _ | sn
        · rw [hn] at hc; cases hc
        · rcases hs : evalCompLevQ qOut (EnvLevShp.cons (t := t0) se sh) s0 with _ | ss
          · rw [hn, hs] at hc; cases hc
          · rw [hn, hs] at hc; injection hc with hc; subst hc
            have hve := evalExprLev_sound hL200 hsum e sh ρ he hρ
            simp only [wireEval, compQFit]
            rcases hex : e.eval ρ with _ | x
            · obtain ⟨hvn, hqn⟩ := ihn sh ρ hn hρ
              exact ⟨fun v hv => valLev_join_left hsum _ sn ss (hvn v hv), hqn⟩
            · rw [hex] at hve
              obtain ⟨hvs, hqs⟩ := ihs (EnvLevShp.cons (t := t0) se sh) (.cons x ρ) hs ⟨hve, hρ⟩
              exact ⟨fun v hv => valLev_join_right hsum _ sn ss (hvs v hv), hqs⟩
  | caseSum e l r ihl ihr =>
      intro sh sc ρ hc hρ
      dsimp only [evalCompLevQ] at hc
      rcases he : evalExprLev sh e with _ | se
      · rw [he] at hc; cases hc
      · rw [he] at hc; dsimp only at hc
        rcases hl : evalCompLevQ qOut (.cons se.1 sh) l with _ | sl
        · rw [hl] at hc; cases hc
        · rcases hr : evalCompLevQ qOut (.cons se.2 sh) r with _ | sr
          · rw [hl, hr] at hc; cases hc
          · rw [hl, hr] at hc; injection hc with hc; subst hc
            have hve := evalExprLev_sound hL200 hsum e sh ρ he hρ
            simp only [wireEval, compQFit]
            rcases hex : e.eval ρ with x | y
            · rw [hex] at hve
              obtain ⟨hvl, hql⟩ := ihl (.cons se.1 sh) (.cons x ρ) hl ⟨hve, hρ⟩
              exact ⟨fun v hv => valLev_join_left hsum _ sl sr (hvl v hv), hql⟩
            · rw [hex] at hve
              obtain ⟨hvr, hqr⟩ := ihr (.cons se.2 sh) (.cons y ρ) hr ⟨hve, hρ⟩
              exact ⟨fun v hv => valLev_join_right hsum _ sl sr (hvr v hv), hqr⟩
  | sample s e =>
      intro sh sc ρ hc _
      dsimp only [evalCompLevQ] at hc
      rcases he : evalExprLev sh e with _ | se
      · rw [he] at hc; cases hc
      · rw [he] at hc; injection hc with hc; subst hc
        exact ⟨fun v _ => sample_valLev_const_zero L1 L2 L3 L4 s (e.eval ρ) v, trivial⟩
  | query g e =>
      intro sh sc ρ hc hρ
      dsimp only [evalCompLevQ] at hc
      rcases he : evalExprLev sh e with _ | se
      · rw [he] at hc; cases hc
      · rw [he] at hc; dsimp only at hc
        have hve := evalExprLev_sound hL200 hsum e sh ρ he hρ
        exact ⟨fun y hy => hQ g se sc (e.eval ρ) y hc hve
            (gsupp_query_inr_subset A g (e.eval ρ) hy), trivial⟩
  | iter n e body ihb =>
      intro sh sc ρ hc hρ
      dsimp only [evalCompLevQ] at hc
      rcases he : evalExprLev sh e with _ | se
      · rw [he] at hc; cases hc
      · rw [he] at hc; dsimp only at hc
        rcases hb1 : evalCompLevQ qOut (.cons se sh) body with _ | s1
        · rw [hb1] at hc; cases hc
        · rw [hb1] at hc; dsimp only at hc
          set inv := tyLevJoin _ se s1
          rcases hb2 : evalCompLevQ qOut (.cons inv sh) body with _ | s2
          · rw [hb2] at hc; cases hc
          · rw [hb2] at hc; dsimp only at hc
            rcases hle : tyLevLeB _ s2 inv with _ | _
            · rw [hle] at hc; cases hc
            · rw [hle] at hc; injection hc with hc; subst hc
              have hve : ValLev L1 L2 L3 L4 _ inv (e.eval ρ) :=
                valLev_join_left hsum _ se s1 (evalExprLev_sound hL200 hsum e sh ρ he hρ)
              have hIter : ∀ j : ℕ, ∀ a ∈ gsupp pqAuthSigAndDdhIface A
                  (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)),
                  ValLev L1 L2 L3 L4 _ inv a := by
                intro j
                induction j with
                | zero =>
                    intro a ha
                    dsimp only [iterM] at ha
                    have heq : a = e.eval ρ := mem_gsupp_pure ha
                    rw [heq]; exact hve
                | succ j ih =>
                    intro a ha
                    rw [iterM_succ_right] at ha
                    obtain ⟨a0, ha0, ha'⟩ := mem_gsupp_bind ha
                    have hva0 := ih a0 ha0
                    exact valLev_of_leB _ s2 inv hle
                      ((ihb (.cons inv sh) (.cons a0 ρ) hb2 ⟨hva0, hρ⟩).1 a ha')
              exact ⟨hIter n, fun j _ a ha =>
                (ihb (.cons inv sh) (.cons a ρ) hb2 ⟨hIter j a ha, hρ⟩).2⟩
  | @findM _ t0 K l p ihp =>
      intro sh sc ρ hc hρ
      dsimp only [evalCompLevQ] at hc
      rcases hl : evalExprLev sh l with _ | sl
      · rw [hl] at hc; cases hc
      · rw [hl] at hc; dsimp only at hc
        rcases hp : evalCompLevQ qOut (EnvLevShp.cons (t := t0) sl sh) p with _ | sp
        · rw [hp] at hc; cases hc
        · rw [hp] at hc; injection hc with hc; subst hc
          have hvl := evalExprLev_sound hL200 hsum l sh ρ hl hρ
          refine ⟨fun v hv => ?_, fun x hx =>
            (ihp (EnvLevShp.cons (t := t0) sl sh) (.cons x ρ) hp
              ⟨hvl x (List.mem_of_mem_take hx), hρ⟩).2⟩
          rcases v with _ | x
          · trivial
          · exact hvl x (List.mem_of_mem_take (gsupp_findML_mem A _ _ x hv))
  | @anyM _ t0 K l p ihp =>
      intro sh sc ρ hc hρ
      dsimp only [evalCompLevQ] at hc
      rcases hl : evalExprLev sh l with _ | sl
      · rw [hl] at hc; cases hc
      · rw [hl] at hc; dsimp only at hc
        rcases hp : evalCompLevQ qOut (EnvLevShp.cons (t := t0) sl sh) p with _ | sp
        · rw [hp] at hc; cases hc
        · rw [hp] at hc; injection hc with hc; subst hc
          have hvl := evalExprLev_sound hL200 hsum l sh ρ hl hρ
          exact ⟨fun _ _ => trivial, fun x hx =>
            (ihp (EnvLevShp.cons (t := t0) sl sh) (.cons x ρ) hp
              ⟨hvl x (List.mem_of_mem_take hx), hρ⟩).2⟩
  | @mapM _ t0 u0 K l f ihf =>
      intro sh sc ρ hc hρ
      dsimp only [evalCompLevQ] at hc
      rcases hl : evalExprLev sh l with _ | sl
      · rw [hl] at hc; cases hc
      · rw [hl] at hc; dsimp only at hc
        rcases hf : evalCompLevQ qOut (EnvLevShp.cons (t := t0) sl sh) f with _ | sf
        · rw [hf] at hc; cases hc
        · rw [hf] at hc; injection hc with hc; subst hc
          have hvl := evalExprLev_sound hL200 hsum l sh ρ hl hρ
          refine ⟨fun ys hys y hy => ?_, fun x hx =>
            (ihf (EnvLevShp.cons (t := t0) sl sh) (.cons x ρ) hf
              ⟨hvl x (List.mem_of_mem_take hx), hρ⟩).2⟩
          obtain ⟨_, hmem⟩ := gsupp_mapML_mem A _ _ _ hys
          obtain ⟨x, hx, hy'⟩ := hmem y hy
          exact (ihf (EnvLevShp.cons (t := t0) sl sh) (.cons x ρ) hf
            ⟨hvl x (List.mem_of_mem_take hx), hρ⟩).1 y hy'
  | @consumeFirstM _ t0 K l p mk ihp =>
      intro sh sc ρ hc hρ
      dsimp only [evalCompLevQ] at hc
      rcases hl : evalExprLev sh l with _ | sl
      · rw [hl] at hc; cases hc
      · rw [hl] at hc; dsimp only at hc
        rcases hp : evalCompLevQ qOut (EnvLevShp.cons (t := t0) sl sh) p with _ | sp
        · rw [hp] at hc; cases hc
        · rcases hm : evalExprLev (EnvLevShp.cons (t := t0) sl sh) mk with _ | sm
          · rw [hp, hm] at hc; cases hc
          · rw [hp, hm] at hc; injection hc with hc; subst hc
            have hvl := evalExprLev_sound hL200 hsum l sh ρ hl hρ
            refine ⟨fun v hv => ⟨trivial, fun y hy => ?_⟩, fun x hx =>
              (ihp (EnvLevShp.cons (t := t0) sl sh) (.cons x ρ) hp
                ⟨hvl x (List.mem_of_mem_take hx), hρ⟩).2⟩
            obtain ⟨_, hmem⟩ := gsupp_consumeFirstML_mem A _ _ _ _ hv
            obtain ⟨x, hx, hy_eq | rfl⟩ := hmem y hy
            · rw [hy_eq]; exact valLev_join_left hsum t0 (sl : TyLev t0) sm (hvl x (List.mem_of_mem_take hx))
            · exact valLev_join_right hsum t0 (sl : TyLev t0) sm
                (evalExprLev_sound hL200 hsum mk (EnvLevShp.cons (t := t0) sl sh) (.cons x ρ) hm
                  ⟨hvl x (List.mem_of_mem_take hx), hρ⟩)
  | @foldM _ t0 b0 K l z f ihf =>
      intro sh sc ρ hc hρ
      dsimp only [evalCompLevQ] at hc
      rcases hl : evalExprLev sh l with _ | sl
      · rw [hl] at hc; cases hc
      · rcases hz : evalExprLev sh z with _ | sz
        · rw [hl, hz] at hc; cases hc
        · rw [hl, hz] at hc; dsimp only at hc
          rcases hf1 : evalCompLevQ qOut
              (EnvLevShp.cons (t := t0) sl (.cons sz sh)) f with _ | s1
          · rw [hf1] at hc; cases hc
          · rw [hf1] at hc; dsimp only at hc
            set inv := tyLevJoin b0 sz s1
            rcases hf2 : evalCompLevQ qOut
                (EnvLevShp.cons (t := t0) sl (.cons inv sh)) f with _ | s2
            · rw [hf2] at hc; cases hc
            · rw [hf2] at hc; dsimp only at hc
              rcases hle : tyLevLeB b0 s2 inv with _ | _
              · rw [hle] at hc; cases hc
              · rw [hle] at hc; injection hc with hc; subst hc
                have hvl := evalExprLev_sound hL200 hsum l sh ρ hl hρ
                have hvz : ValLev L1 L2 L3 L4 b0 inv (z.eval ρ) :=
                  valLev_join_left hsum b0 sz s1 (evalExprLev_sound hL200 hsum z sh ρ hz hρ)
                have hFold : ∀ xs : List t0.denote,
                    (∀ x ∈ xs, ValLev L1 L2 L3 L4 t0 (sl : TyLev t0) x) →
                    ∀ acc ∈ gsupp pqAuthSigAndDdhIface A
                      (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) xs),
                    ValLev L1 L2 L3 L4 b0 inv acc := by
                  intro xs
                  induction xs using List.reverseRecOn with
                  | nil =>
                      intro _ acc hacc
                      dsimp only [foldML] at hacc
                      have heq : acc = z.eval ρ := mem_gsupp_pure hacc
                      rw [heq]; exact hvz
                  | append_singleton xs x ih =>
                      intro hxs acc hacc
                      rw [foldML_append_single] at hacc
                      obtain ⟨acc0, hacc0, hacc'⟩ := mem_gsupp_bind hacc
                      have hv0 := ih (fun y hy => hxs y (List.mem_append_left _ hy)) acc0 hacc0
                      have hvx := hxs x (List.mem_append_right _ (by simp))
                      exact valLev_of_leB b0 s2 inv hle
                        ((ihf (EnvLevShp.cons (t := t0) sl (.cons inv sh))
                          (.cons x (.cons acc0 ρ)) hf2 ⟨hvx, hv0, hρ⟩).1 acc hacc')
                refine ⟨hFold ((l.eval ρ).take K) (fun x hx => hvl x (List.mem_of_mem_take hx)),
                  fun j _ x hx acc hacc => ?_⟩
                have hvx : ValLev L1 L2 L3 L4 t0 (sl : TyLev t0) x :=
                  hvl x (List.mem_of_getElem? hx)
                have hvacc : ValLev L1 L2 L3 L4 b0 inv acc :=
                  hFold ((l.eval ρ).take j) (fun y hy => hvl y (List.mem_of_mem_take hy)) acc hacc
                exact (ihf (EnvLevShp.cons (t := t0) sl (.cons inv sh))
                  (.cons x (.cons acc ρ)) hf2 ⟨hvx, hvacc, hρ⟩).2

/-- `evalCompLevQ` soundness over `gsupp A` under `QOutSound`. -/
theorem evalCompLevQ_sound {L1 L2 L3 L4 : ℕ} (hL200 : L1 + L2 + L3 + L4 ≤ 2 ^ 194)
    (hsum : L1 + L2 + L3 ≤ L4) (A : AnsPred pqAuthSigAndDdhIface) (qOut : QOut)
    (hQ : QOutSound L1 L2 L3 L4 A qOut)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t)
    (sh : EnvLevShp Γ) {sc : TyLev t} (ρ : Env Γ)
    (hc : evalCompLevQ qOut sh c = some sc) (hρ : EnvLev L1 L2 L3 L4 sh ρ) :
    ∀ v ∈ gsupp pqAuthSigAndDdhIface A (wireEval c ρ), ValLev L1 L2 L3 L4 t sc v :=
  (evalCompLevQ_sound_aux hL200 hsum A qOut hQ c sh ρ hc hρ).1

theorem checkCompPostQ_sound {L1 L2 L3 L4 : ℕ} (hL200 : L1 + L2 + L3 + L4 ≤ 2 ^ 194)
    (hsum : L1 + L2 + L3 ≤ L4) (A : AnsPred pqAuthSigAndDdhIface) (qOut : QOut)
    (hQ : QOutSound L1 L2 L3 L4 A qOut)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t)
    (sh : EnvLevShp Γ) (post : TyLev t) (ρ : Env Γ)
    (hchk : checkCompPostQ qOut sh c post = true) (hρ : EnvLev L1 L2 L3 L4 sh ρ) :
    ∀ v ∈ gsupp pqAuthSigAndDdhIface A (wireEval c ρ), ValLev 0 0 0 L4 t post v := by
  unfold checkCompPostQ at hchk
  rcases hc : evalCompLevQ qOut sh c with _ | sc
  · rw [hc] at hchk; cases hchk
  · rw [hc] at hchk
    intro v hv
    exact valLev_of_leB t _ post hchk
      (valLev_zero_of_normL4 t sc (valLev_normL4 hsum t sc
        (evalCompLevQ_sound hL200 hsum A qOut hQ c sh ρ hc hρ v hv)))

/-- Structured `checkCompPostQ` certificate tree (`bind` / `letExpr` / `ite` / `caseSum`). -/
inductive CheckPostGenQ (qOut : QOut) :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    EnvLevShp Γ → Comp pqAtomicOps pqAuthSigAndDdhIface Γ t → TyLev t → Prop
  | leaf {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {sh : EnvLevShp Γ}
      {c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t} {post : TyLev t} :
      checkCompPostQ qOut sh c post = true → CheckPostGenQ qOut sh c post
  | bind {Γ : List (Ty pqAtomicSig)} {t0 t : Ty pqAtomicSig} {sh : EnvLevShp Γ}
      {c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t0}
      {k : Comp pqAtomicOps pqAuthSigAndDdhIface (t0 :: Γ) t}
      {mid : TyLev t0} {post : TyLev t} :
      CheckPostGenQ qOut sh c mid →
      CheckPostGenQ qOut (.cons mid sh) k post →
      CheckPostGenQ qOut sh (.bind c k) post
  | letExpr {Γ : List (Ty pqAtomicSig)} {t0 t : Ty pqAtomicSig} {sh : EnvLevShp Γ}
      {e : Expr pqAtomicOps Γ t0} {se : TyLev t0}
      {k : Comp pqAtomicOps pqAuthSigAndDdhIface (t0 :: Γ) t} {post : TyLev t} :
      evalExprLev sh e = some se →
      CheckPostGenQ qOut (.cons se sh) k post →
      CheckPostGenQ qOut sh (.bind (.ret e) k) post
  | ite {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {sh : EnvLevShp Γ}
      {b : Expr pqAtomicOps Γ .bool}
      {c d : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t} {post : TyLev t} :
      evalExprLev sh b = some () →
      CheckPostGenQ qOut sh c post →
      CheckPostGenQ qOut sh d post →
      CheckPostGenQ qOut sh (.ite b c d) post
  | caseSum {Γ : List (Ty pqAtomicSig)} {t1 t2 t : Ty pqAtomicSig} {sh : EnvLevShp Γ}
      {e : Expr pqAtomicOps Γ (.sum t1 t2)} {s1 : TyLev t1} {s2 : TyLev t2}
      {l : Comp pqAtomicOps pqAuthSigAndDdhIface (t1 :: Γ) t}
      {r : Comp pqAtomicOps pqAuthSigAndDdhIface (t2 :: Γ) t} {post : TyLev t} :
      evalExprLev sh e = some (s1, s2) →
      CheckPostGenQ qOut (.cons s1 sh) l post →
      CheckPostGenQ qOut (.cons s2 sh) r post →
      CheckPostGenQ qOut sh (.caseSum e l r) post

/-- `qOutConst` is sound for `nativeAnsAG` under the `AuthSigValLev` cap premises. -/
theorem qOutConst_sound {L1 L2 L3 L4 spqrSendCap : ℕ} (tight : Bool)
    {capG : pqAuthSigAndDdhIface.Tag → ℕ}
    (hSend : ∀ p c, capG (.inl (.inr (.spqrInitSend p c))) ≤ spqrSendCap * 9)
    (hAll : ∀ g, capG g ≤ auAuthSigDdhCapG authAnsCap g) :
    QOutSound L1 L2 L3 L4 (nativeAnsAG pqAuthSigDdhAnsBridge capG)
      (qOutConst spqrSendCap tight) := by
  intro g se sc x y hq _ hy
  unfold qOutConst at hq
  split at hq
  · cases hq; exact queryOutLev_sound hSend hAll g x y hy
  · cases hq

private theorem envLevShp_get_liftRenQ {Γ Δ : List (Ty pqAtomicSig)} (t0 : Ty pqAtomicSig)
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (s0 : TyLev t0) (shΓ : EnvLevShp Γ) (shΔ : EnvLevShp Δ)
    (h : ∀ {a} (v : Var Γ a), shΔ.get (ξ v) = shΓ.get v) :
    ∀ {a} (v : Var (t0 :: Γ) a),
      (EnvLevShp.cons (t := t0) s0 shΔ).get
        (Computational.Proofs.SignalPqxdh.AtomicLift.liftRen ξ v) =
      (EnvLevShp.cons (t := t0) s0 shΓ).get v
  | _, .zero => rfl
  | _, .succ v => h v

theorem evalCompLevQ_rename (qOut : QOut)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    ∀ {Δ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Γ a → Var Δ a)
      (shΓ : EnvLevShp Γ) (shΔ : EnvLevShp Δ),
      (∀ {a} (v : Var Γ a), shΔ.get (ξ v) = shΓ.get v) →
      evalCompLevQ qOut shΔ (compRename ξ c) = evalCompLevQ qOut shΓ c := by
  induction c with
  | ret e => intro Δ ξ shΓ shΔ h; exact evalExprLev_rename e ξ shΓ shΔ h
  | @bind _ t0 _ c k ihc ihk =>
      intro Δ ξ shΓ shΔ h
      dsimp only [compRename, evalCompLevQ]
      rw [ihc ξ shΓ shΔ h]
      cases evalCompLevQ qOut shΓ c with
      | none => rfl
      | some sc =>
        exact ihk _ (.cons sc shΓ) (.cons sc shΔ) (envLevShp_get_liftRenQ t0 ξ sc shΓ shΔ h)
  | ite b c d ihc ihd =>
      intro Δ ξ shΓ shΔ h
      dsimp only [compRename, evalCompLevQ]
      rw [evalExprLev_rename b ξ shΓ shΔ h, ihc ξ shΓ shΔ h, ihd ξ shΓ shΔ h]
  | @caseOpt _ t0 _ e n s ihn ihs =>
      intro Δ ξ shΓ shΔ h
      dsimp only [compRename, evalCompLevQ]
      rw [evalExprLev_rename e ξ shΓ shΔ h]
      cases evalExprLev shΓ e with
      | none => rfl
      | some se =>
        dsimp only
        rw [ihn ξ shΓ shΔ h, ihs _ (EnvLevShp.cons (t := t0) se shΓ)
          (EnvLevShp.cons (t := t0) se shΔ) (envLevShp_get_liftRenQ t0 ξ se shΓ shΔ h)]
  | @caseSum _ t1 t2 _ e l r ihl ihr =>
      intro Δ ξ shΓ shΔ h
      dsimp only [compRename, evalCompLevQ]
      rw [evalExprLev_rename e ξ shΓ shΔ h]
      cases evalExprLev shΓ e with
      | none => rfl
      | some se =>
        dsimp only
        rw [ihl _ (.cons se.1 shΓ) (.cons se.1 shΔ) (envLevShp_get_liftRenQ t1 ξ se.1 shΓ shΔ h),
            ihr _ (.cons se.2 shΓ) (.cons se.2 shΔ) (envLevShp_get_liftRenQ t2 ξ se.2 shΓ shΔ h)]
  | sample _ e | query _ e =>
      intro Δ ξ shΓ shΔ h
      dsimp only [compRename, evalCompLevQ]
      rw [evalExprLev_rename e ξ shΓ shΔ h]
  | @iter _ t0 _ e body ihb =>
      intro Δ ξ shΓ shΔ h
      dsimp only [compRename, evalCompLevQ]
      rw [evalExprLev_rename e ξ shΓ shΔ h]
      cases evalExprLev shΓ e with
      | none => rfl
      | some se =>
        dsimp only
        rw [ihb _ (.cons se shΓ) (.cons se shΔ) (envLevShp_get_liftRenQ t0 ξ se shΓ shΔ h)]
        cases evalCompLevQ qOut (.cons se shΓ) body with
        | none => rfl
        | some s1 =>
          dsimp only
          rw [ihb _ (.cons (tyLevJoin t0 se s1) shΓ) (.cons (tyLevJoin t0 se s1) shΔ)
            (envLevShp_get_liftRenQ t0 ξ (tyLevJoin t0 se s1) shΓ shΔ h)]
  | @findM _ t0 _ l p ihp | @anyM _ t0 _ l p ihp | @mapM _ t0 _ _ l p ihp =>
      intro Δ ξ shΓ shΔ h
      dsimp only [compRename, evalCompLevQ]
      rw [evalExprLev_rename l ξ shΓ shΔ h]
      cases evalExprLev shΓ l with
      | none => rfl
      | some sl =>
        dsimp only
        rw [ihp _ (EnvLevShp.cons (t := t0) sl shΓ) (EnvLevShp.cons (t := t0) sl shΔ)
          (envLevShp_get_liftRenQ t0 ξ sl shΓ shΔ h)]
  | @consumeFirstM _ t0 _ l p mk ihp =>
      intro Δ ξ shΓ shΔ h
      dsimp only [compRename, evalCompLevQ]
      rw [evalExprLev_rename l ξ shΓ shΔ h]
      cases evalExprLev shΓ l with
      | none => rfl
      | some sl =>
        dsimp only
        rw [ihp _ (EnvLevShp.cons (t := t0) sl shΓ) (EnvLevShp.cons (t := t0) sl shΔ)
          (envLevShp_get_liftRenQ t0 ξ sl shΓ shΔ h),
          evalExprLev_rename mk _ (EnvLevShp.cons (t := t0) sl shΓ)
          (EnvLevShp.cons (t := t0) sl shΔ) (envLevShp_get_liftRenQ t0 ξ sl shΓ shΔ h)]
  | @foldM _ t0 b0 _ l z f ihf =>
      intro Δ ξ shΓ shΔ h
      dsimp only [compRename, evalCompLevQ]
      rw [evalExprLev_rename l ξ shΓ shΔ h, evalExprLev_rename z ξ shΓ shΔ h]
      cases evalExprLev shΓ l with
      | none => rfl
      | some sl =>
        cases evalExprLev shΓ z with
        | none => rfl
        | some sz =>
          dsimp only
          rw [ihf _ (EnvLevShp.cons (t := t0) sl (.cons sz shΓ))
            (EnvLevShp.cons (t := t0) sl (.cons sz shΔ))
            (envLevShp_get_liftRenQ t0 _ sl _ _ (envLevShp_get_liftRenQ b0 ξ sz shΓ shΔ h))]
          cases evalCompLevQ qOut (EnvLevShp.cons (t := t0) sl (.cons sz shΓ)) f with
          | none => rfl
          | some s1 =>
            dsimp only
            rw [ihf _ (EnvLevShp.cons (t := t0) sl (.cons (tyLevJoin b0 sz s1) shΓ))
              (EnvLevShp.cons (t := t0) sl (.cons (tyLevJoin b0 sz s1) shΔ))
              (envLevShp_get_liftRenQ t0 _ sl _ _
                (envLevShp_get_liftRenQ b0 ξ (tyLevJoin b0 sz s1) shΓ shΔ h))]

theorem checkCompPostQ_rename (qOut : QOut)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t)
    {Δ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Γ a → Var Δ a)
    (shΓ : EnvLevShp Γ) (shΔ : EnvLevShp Δ)
    (h : ∀ {a} (v : Var Γ a), shΔ.get (ξ v) = shΓ.get v) (post : TyLev t) :
    checkCompPostQ qOut shΔ (compRename ξ c) post = checkCompPostQ qOut shΓ c post := by
  unfold checkCompPostQ
  rw [evalCompLevQ_rename qOut c ξ shΓ shΔ h]

theorem CheckPostGenQ.rename {qOut : QOut}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {shΓ : EnvLevShp Γ}
    {c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t} {post : TyLev t}
    (hc : CheckPostGenQ qOut shΓ c post) :
    ∀ {Δ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Γ a → Var Δ a) (shΔ : EnvLevShp Δ),
      (∀ {a} (v : Var Γ a), shΔ.get (ξ v) = shΓ.get v) →
      CheckPostGenQ qOut shΔ (compRename ξ c) post := by
  induction hc with
  | @leaf _ _ sh0 c0 post0 h =>
      intro Δ ξ shΔ hξ
      exact .leaf (by rw [checkCompPostQ_rename qOut c0 ξ sh0 shΔ hξ post0]; exact h)
  | @bind _ t0 _ _ _ _ mid _ _ _ ihc ihk =>
      intro Δ ξ shΔ hξ
      exact .bind (ihc ξ shΔ hξ)
        (ihk _ (.cons mid shΔ) (envLevShp_get_liftRenQ t0 ξ mid _ shΔ hξ))
  | @letExpr _ t0 _ _ _ se _ _ he _ ihk =>
      intro Δ ξ shΔ hξ
      exact .letExpr (by rw [evalExprLev_rename _ ξ _ shΔ hξ]; exact he)
        (ihk _ (.cons se shΔ) (envLevShp_get_liftRenQ t0 ξ se _ shΔ hξ))
  | ite hb _ _ ihc ihd =>
      intro Δ ξ shΔ hξ
      exact .ite (by rw [evalExprLev_rename _ ξ _ shΔ hξ]; exact hb) (ihc ξ shΔ hξ) (ihd ξ shΔ hξ)
  | @caseSum _ t1 t2 _ _ _ s1 s2 _ _ _ he _ _ ihl ihr =>
      intro Δ ξ shΔ hξ
      exact .caseSum (by rw [evalExprLev_rename _ ξ _ shΔ hξ]; exact he)
        (ihl _ (.cons s1 shΔ) (envLevShp_get_liftRenQ t1 ξ s1 _ shΔ hξ))
        (ihr _ (.cons s2 shΔ) (envLevShp_get_liftRenQ t2 ξ s2 _ shΔ hξ))

/-- `CheckPostGenQ` soundness over `gsupp A` under `QOutSound` (byte lengths only). -/
theorem CheckPostGenQ.sound {L1 L2 L3 L4 : ℕ} (hL200 : L1 + L2 + L3 + L4 ≤ 2 ^ 194)
    (hsum : L1 + L2 + L3 ≤ L4) (A : AnsPred pqAuthSigAndDdhIface) {qOut : QOut}
    (hQ : QOutSound L1 L2 L3 L4 A qOut)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {sh : EnvLevShp Γ} {c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t} {post : TyLev t}
    (hchk : CheckPostGenQ qOut sh c post) :
    ∀ (ρ : Env Γ), EnvLev L1 L2 L3 L4 sh ρ →
      ∀ v ∈ gsupp pqAuthSigAndDdhIface A (wireEval c ρ), ValLev 0 0 0 L4 t post v := by
  induction hchk with
  | leaf h =>
      intro ρ hlev
      exact checkCompPostQ_sound hL200 hsum A qOut hQ _ _ _ ρ h hlev
  | @bind _ t0 _ _ c k mid _ _ _ ihc ihk =>
      intro ρ hlev v hv
      obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv
      exact ihk (.cons x ρ)
        (EnvLev_cons (valLev_mono_L123 L1 L2 L3 L4 t0 mid (ihc ρ hlev x hx)) hlev) v hv'
  | letExpr he _ ihk =>
      intro ρ hlev v hv
      obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv
      rw [mem_gsupp_pure hx] at hv'
      exact ihk _ (EnvLev_cons (evalExprLev_sound hL200 hsum _ _ ρ he hlev) hlev) v hv'
  | @ite _ _ _ b _ _ _ _ _ _ ihc ihd =>
      intro ρ hlev v hv
      simp only [wireEval] at hv
      cases hbv : Expr.eval b ρ
      · simp only [hbv, Bool.false_eq_true, ↓reduceIte] at hv
        exact ihd ρ hlev v hv
      · simp only [hbv, ↓reduceIte] at hv
        exact ihc ρ hlev v hv
  | @caseSum _ _ _ _ _ e _ _ _ _ _ he _ _ ihl ihr =>
      intro ρ hlev v hv
      have hve := evalExprLev_sound hL200 hsum _ _ ρ he hlev
      simp only [wireEval] at hv
      rcases hex : Expr.eval e ρ with x | y
      · rw [hex] at hve hv
        exact ihl (.cons x ρ) (EnvLev_cons hve hlev) v hv
      · rw [hex] at hve hv
        exact ihr (.cons y ρ) (EnvLev_cons hve hlev) v hv

/-- Splits `CheckPostGenQ` across `dispatchAuthQ` (any state type) and strips the `compRename`s. -/
theorem checkPostGenQ_dispatchAuthQ {qOut : QOut}
    {out σ : Ty pqAtomicSig} {stShp : TyLev σ}
    {qShp : TyLev Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authQueryAtomicTy}
    {post : TyLev out}
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12}
    (h1 : CheckPostGenQ qOut (.cons qShp.1 (.cons stShp (.cons qShp .nil))) a1 post)
    (h2 : CheckPostGenQ qOut (.cons qShp.2.1 (.cons stShp (.cons qShp .nil))) a2 post)
    (h3 : CheckPostGenQ qOut (.cons qShp.2.2.1 (.cons stShp (.cons qShp .nil))) a3 post)
    (h4 : CheckPostGenQ qOut (.cons qShp.2.2.2.1 (.cons stShp (.cons qShp .nil))) a4 post)
    (h5 : CheckPostGenQ qOut (.cons qShp.2.2.2.2.1 (.cons stShp (.cons qShp .nil))) a5 post)
    (h6 : CheckPostGenQ qOut (.cons qShp.2.2.2.2.2.1 (.cons stShp (.cons qShp .nil))) a6 post)
    (h7 : CheckPostGenQ qOut (.cons qShp.2.2.2.2.2.2.1 (.cons stShp (.cons qShp .nil))) a7 post)
    (h8 : CheckPostGenQ qOut (.cons qShp.2.2.2.2.2.2.2.1 (.cons stShp (.cons qShp .nil))) a8 post)
    (h9 : CheckPostGenQ qOut (.cons qShp.2.2.2.2.2.2.2.2.1 (.cons stShp (.cons qShp .nil))) a9 post)
    (h10 : CheckPostGenQ qOut (.cons qShp.2.2.2.2.2.2.2.2.2.1 (.cons stShp (.cons qShp .nil))) a10 post)
    (h11 : CheckPostGenQ qOut (.cons qShp.2.2.2.2.2.2.2.2.2.2.1 (.cons stShp (.cons qShp .nil))) a11 post)
    (h12 : CheckPostGenQ qOut (.cons qShp.2.2.2.2.2.2.2.2.2.2.2 (.cons stShp (.cons qShp .nil))) a12 post) :
    CheckPostGenQ qOut (.cons stShp (.cons qShp .nil))
      (dispatchAuthQ .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) post := by
  dsimp only [dispatchAuthQ]
  refine .caseSum rfl h1 (.caseSum rfl ?_ (.caseSum rfl ?_
    (.caseSum rfl ?_ (.caseSum rfl ?_ (.caseSum rfl ?_
    (.caseSum rfl ?_ (.caseSum rfl ?_ (.caseSum rfl ?_
    (.caseSum rfl ?_ (.caseSum rfl ?_ ?_))))))))))
  · exact h2.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
  · exact h3.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
  · exact h4.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
  · exact h5.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
  · exact h6.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
  · exact h7.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
  · exact h8.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
  · exact h9.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
  · exact h10.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
  · exact h11.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
  · exact h12.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLevQ
