/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase2 -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-!
# Parametric Reflective `evalCompGen_sound` & Rename Invariance for `Auth.ck` & `Auth.mk` (`AuthCkSimBase3`, `#17`/`#18`)

Untrusted proof module (`std3` axioms only). Proves `evalCompGen_capOk`, `evalCompGen_sound`,
`evalExprCk_rename`, `evalCompGen_rename`, `exprCapsOK_rename`, `compCapsOKGen_rename`, and
`exprCapsOK_mapExpr` once parametrically, then instantiates both `Auth.ck` (`evalCompCk_sound`) and
`Auth.mk` (`evalCompMk_sound`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase3

open OracleComp OracleSpec
open _root_.MainSecurity (Fits)
open _root_.ReductionDsl (Comp Env Expr Iface Ops PB Sig Ty Var foldML iterM pqAtomicOps
  pqAtomicSamplers pqAtomicSig)
open _root_.SignalPqxdh (Bytes)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthPrimIface pqPrfMkIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename exprRename liftRen mapExpr)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp opFitsK wireEval)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_coins_subset gsupp_consumeFirstML_mem
  gsupp_findML_mem gsupp_mapML_mem gsupp_query_inr_subset mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (foldML_append_single iterM_succ_right)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.DesComb (layEnc_opt_some layEnc_prod)
open Computational.Proofs.WordRAM.Native.PqLay (pbLay ptagLay)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (authPTagLay fmTagLay msgKeysLay
  pqPrfMkAnsBridge pqPrfMkCodLay)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK (AuthPTagArgLen)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK (AuthPrfMkArgLen)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthMkDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach (sEnc_pbytes_len)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auPTagCapG auPrfMkCapG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase1 (AuCkShortDom0 AuMkShortDom BLen
  EnvCkShift EnvCkShp LN TyCk ValCkShift auCkRawAns auCkTightCapG auCkTightRawAns auMkRawAns
  auMkTightCapG auMkTightRawAns envCkCapOk envCkShift_mono_sh tyCkCapOk tyCkCapOk_join tyCkJoin
  valCkShift_join_left valCkShift_join_right valCkShift_mono_sh valCkShift_of_leB valCkShift_rel
  valCkShift_stepHB valCkShift_to_incH valCkShift_valFitsW)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase2 (CompCapsOK CompCapsOKGen CompCapsOKMk
  ExprCapsOK envCkCapOk_cons evalCompCk evalCompGen evalCompMk evalExprCk evalExprCk_capOk
  evalExprCk_sound exprNatLit? qArgCkChk qArgMkChk queryOutCk queryOutMk sampCapOK sampleOutCk tyCkInc2H2)

section CompSoundness

set_option linter.unusedSimpArgs false

private theorem valCkShift_to_inc2H2 {L1 L2 L3 L4 M0 Mst H Lq j : ℕ} (hj : j ≤ 1 + H)
    (t : Ty pqAtomicSig) (inv : TyCk t) {v : t.denote}
    (hv : ValCkShift L1 L2 L3 L4 M0 Mst H Lq (2 * j) t inv v) :
    ValCkShift L1 L2 L3 L4 M0 Mst H Lq 0 t (tyCkInc2H2 t inv) v := by
  refine valCkShift_rel (RB := Eq) (RN := fun x y => y = (x.inc 2).incH 2)
    (fun _ _ h => h ▸ le_rfl)
    (fun x _ hy => by
      subst hy; simp only [LN.inc, LN.incH, LN.eval, Nat.add_mul]
      have := Nat.mul_le_mul_left 2 hj; omega)
    t inv (tyCkInc2H2 t inv) ?_ hv
  clear v hv; revert inv
  induction t with
  | base s => intro inv; cases s <;> first | rfl | trivial
  | unit | bool => intros; trivial
  | nat => intro _; rfl
  | opt _ ih | tbl _ ih => intro inv; exact ih inv
  | prod _ _ iht ihu | sum _ _ iht ihu => intro inv; exact ⟨iht inv.1, ihu inv.2⟩
  | list _ ih => intro inv; exact ⟨rfl, ih inv.2⟩

/-! ## §1. Generic `evalCompGen_capOk` & `evalCompGen_sound` -/

theorem evalCompGen_capOk {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {sOut : (s : I.smp.Samp) → TyCk (I.smp.sTy s)}
    {qOut : (g : I.Tag) → TyCk (I.cod g)}
    {qChk : (g : I.Tag) → TyCk (I.dom g) → Bool}
    (hsCap : ∀ s, tyCkCapOk (I.smp.sTy s) (sOut s) = true)
    (hqCap : ∀ g, tyCkCapOk (I.cod g) (qOut g) = true) {oneLip : Bool} :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t)
      (sh : EnvCkShp Γ) {s : TyCk t},
      envCkCapOk sh = true → evalCompGen sOut qOut qChk oneLip sh c = some s → tyCkCapOk t s = true
  | _, _, .ret e, sh, _, hc, he => evalExprCk_capOk e sh hc he
  | _, _, .bind c k, sh, _, hc, he => by
      rcases hc0 : evalCompGen sOut qOut qChk oneLip sh c with _ | sc <;> simp [evalCompGen, hc0] at he
      exact evalCompGen_capOk hsCap hqCap k (.cons _ sh)
        (envCkCapOk_cons (evalCompGen_capOk hsCap hqCap c sh hc hc0) hc) he
  | _, t, .ite b c d, sh, _, hc, he => by
      rcases hb : evalExprCk false oneLip sh b with _ | _ <;>
        rcases hc0 : evalCompGen sOut qOut qChk oneLip sh c with _ | sc <;>
        rcases hd : evalCompGen sOut qOut qChk oneLip sh d with _ | sd <;>
        simp [evalCompGen, hb, hc0, hd] at he
      cases he; exact tyCkCapOk_join t sc sd (evalCompGen_capOk hsCap hqCap c sh hc hc0)
        (evalCompGen_capOk hsCap hqCap d sh hc hd)
  | _, t, .caseOpt (t := t0) e n s0, sh, _, hc, he => by
      rcases he0 : evalExprCk false oneLip sh e with _ | se <;> simp [evalCompGen, he0] at he
      have hce : tyCkCapOk t0 se = true := evalExprCk_capOk e sh hc he0
      rcases hn : evalCompGen sOut qOut qChk oneLip sh n with _ | sn <;>
        rcases hs : evalCompGen sOut qOut qChk oneLip (.cons (show TyCk t0 from se) sh) s0 with _ | ss <;>
        simp [hn, hs] at he
      cases he; exact tyCkCapOk_join t sn ss (evalCompGen_capOk hsCap hqCap n sh hc hn)
        (evalCompGen_capOk hsCap hqCap s0 (.cons _ sh) (envCkCapOk_cons hce hc) hs)
  | _, t, .caseSum e l r, sh, _, hc, he => by
      rcases he0 : evalExprCk false oneLip sh e with _ | se <;> simp [evalCompGen, he0] at he
      have hce := Bool.and_eq_true_iff.1 (evalExprCk_capOk e sh hc he0)
      rcases hl : evalCompGen sOut qOut qChk oneLip (.cons se.1 sh) l with _ | sl <;>
        rcases hr : evalCompGen sOut qOut qChk oneLip (.cons se.2 sh) r with _ | sr <;>
        simp [hl, hr] at he
      cases he; exact tyCkCapOk_join t sl sr
        (evalCompGen_capOk hsCap hqCap l (.cons _ sh) (envCkCapOk_cons hce.1 hc) hl)
        (evalCompGen_capOk hsCap hqCap r (.cons _ sh) (envCkCapOk_cons hce.2 hc) hr)
  | _, _, .sample sm e, sh, _, _, he => by
      rcases he0 : evalExprCk false oneLip sh e with _ | _ <;> simp [evalCompGen, he0] at he
      cases he; exact hsCap sm
  | _, _, .query g e, sh, _, _, he => by
      rcases he0 : evalExprCk false oneLip sh e with _ | se <;> simp [evalCompGen, he0] at he
      exact he.2 ▸ hqCap g
  | _, t, .iter _ e body, sh, _, _, he => by
      dsimp only [evalCompGen] at he; split_ifs at he
      rcases he0 : evalExprCk false false sh e with _ | se <;> simp [he0] at he
      rcases hb1 : evalCompGen sOut qOut qChk true (.cons se sh) body with _ | s1 <;> simp [hb1] at he
      rcases hb2 : evalCompGen sOut qOut qChk true (.cons (tyCkJoin t se s1) sh) body with _ | s2 <;> simp [hb2] at he
      exact he.2 ▸ he.1.2
  | _, _, .findM _ l p, sh, _, hc, he => by
      rcases hl : evalExprCk false oneLip sh l with _ | sl <;> simp [evalCompGen, hl] at he
      rcases hp : evalCompGen sOut qOut qChk oneLip (.cons sl.2 sh) p with _ | _ <;> simp [hp] at he
      subst he; exact (Bool.and_eq_true_iff.1 (evalExprCk_capOk l sh hc hl)).2
  | _, _, .anyM _ _ _, _, _, _, _ => by cases ‹Unit›; rfl
  | _, _, .mapM _ l f, sh, _, hc, he => by
      rcases hl : evalExprCk false oneLip sh l with _ | sl <;> simp [evalCompGen, hl] at he
      obtain ⟨sf, hf, rfl⟩ := he
      have hcl := Bool.and_eq_true_iff.1 (evalExprCk_capOk l sh hc hl)
      exact Bool.and_eq_true_iff.2 ⟨hcl.1, evalCompGen_capOk hsCap hqCap f (.cons _ sh) (envCkCapOk_cons hcl.2 hc) hf⟩
  | _, _, .consumeFirstM (t := u) _ l p mk, sh, _, hc, he => by
      rcases hl : evalExprCk false oneLip sh l with _ | sl <;> simp [evalCompGen, hl] at he
      have hcl := Bool.and_eq_true_iff.1 (evalExprCk_capOk l sh hc hl)
      rcases hp : evalCompGen sOut qOut qChk oneLip (.cons sl.2 sh) p with _ | _ <;>
        rcases hm : evalExprCk false oneLip (.cons sl.2 sh) mk with _ | sm <;> simp [hp, hm] at he
      cases he; exact Bool.and_eq_true_iff.2 ⟨rfl, Bool.and_eq_true_iff.2 ⟨hcl.1, tyCkCapOk_join u sl.2 sm hcl.2
        (evalExprCk_capOk mk (.cons _ sh) (envCkCapOk_cons hcl.2 hc) hm)⟩⟩
  | _, b, .foldM _ l z f, sh, _, hc, he => by
      dsimp only [evalCompGen] at he; split_ifs at he
      rcases hl : evalExprCk false false sh l with _ | sl <;>
        rcases hz : evalExprCk false false sh z with _ | sz <;> simp [hl, hz] at he
      have hcl := Bool.and_eq_true_iff.1 (evalExprCk_capOk l sh hc hl)
      have hcz := evalExprCk_capOk z sh hc hz
      split_ifs at he with hlenH
      · rcases hf1 : evalCompGen sOut qOut qChk true (.cons sl.2 (.cons sz sh)) f with _ | s1 <;>
          simp [hf1] at he
        rcases hf2 : evalCompGen sOut qOut qChk true (.cons sl.2 (.cons (tyCkJoin b sz s1) sh)) f with _ | _ <;>
          simp [hf2] at he
        exact he.2 ▸ he.1.2
      · rcases hf1 : evalCompGen sOut qOut qChk false (.cons sl.2 (.cons sz sh)) f with _ | s1 <;>
          simp [hf1] at he
        rcases hf2 : evalCompGen sOut qOut qChk false (.cons sl.2 (.cons (tyCkJoin b sz s1) sh)) f with _ | _ <;>
          simp [hf2] at he
        exact he.2 ▸ tyCkCapOk_join b sz s1 hcz
          (evalCompGen_capOk hsCap hqCap f (.cons _ (.cons _ sh)) (envCkCapOk_cons hcl.2 (envCkCapOk_cons hcz hc)) hf1)

theorem evalCompGen_sound {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w L1 L2 L3 L4 M0 Mst H Lq : ℕ}
    {A : AnsPred I} {Q : (g : I.Tag) → (I.dom g).denote → Prop}
    {sCap : I.smp.Samp → Prop}
    {sOut : (s : I.smp.Samp) → TyCk (I.smp.sTy s)}
    {qOut : (g : I.Tag) → TyCk (I.cod g)}
    {qChk : (g : I.Tag) → TyCk (I.dom g) → Bool}
    (hsCap : ∀ s, tyCkCapOk (I.smp.sTy s) (sOut s) = true)
    (hqCap : ∀ g, tyCkCapOk (I.cod g) (qOut g) = true)
    (hsSnd : ∀ (sh0 : ℕ) (s : I.smp.Samp), sCap s →
      ∀ (a : (I.smp.sDom s).denote) {x : (I.smp.sTy s).denote},
        x ∈ support (I.smp.samp s a) →
        ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 (I.smp.sTy s) (sOut s) x)
    (hqOutSnd : ∀ (sh0 : ℕ) (g : I.Tag) (x : (I.dom g).denote) (y : (I.cod g).denote),
      A g x y → ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 (I.cod g) (qOut g) y)
    (hqChkSnd : ∀ (sh0 : ℕ) (g : I.Tag) (se : TyCk (I.dom g)),
      qChk g se = true → ∀ (x : (I.dom g).denote),
        ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 (I.dom g) se x → Q g x)
    (hsum : L1 + L2 + L3 + L4 ≤ Lq) (hM0 : 4294967296 ≤ M0) (hH : H ≤ 400)
    (hOpFit : Fits w (opFitsK * w * (16 * ((4000000 + 8 * Lq) / 32 + 6) + 2)))
    (hB : Fits w (9 * (4000000 + 8 * Lq) + 513))
    (hN : Fits w (4000000 + 8 * M0 + 4 * Mst + 4 * H + 8 * Lq))
    (hlog192 : ∀ k, k ≤ 4000000 + 8 * M0 + 4 * Mst + 4 * H + 8 * Lq → Nat.log 2 k < 192) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t)
      {oneLip : Bool} (sh : EnvCkShp Γ) {s : TyCk t} (ρ : Env Γ) {sh0 : ℕ},
      (oneLip = false → sh0 = 0) → sh0 ≤ M0 →
      envCkCapOk sh = true → CompCapsOKGen sCap M0 H c →
      evalCompGen sOut qOut qChk oneLip sh c = some s →
      EnvCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 sh ρ →
      compFitsW w sEnc A c ρ ∧
      compQFit A Q c ρ ∧
      (∀ v ∈ gsupp I A (wireEval c ρ), ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 t s v) := by
  have fitM0 : ∀ {k}, k ≤ M0 → Fits w k := fun hk => fits_mono (by omega) hN
  have eSnd := @evalExprCk_sound w L1 L2 L3 L4 M0 Mst H Lq hsum hM0 hH hOpFit hB hN hlog192
  intro Γ t c; induction c with
  | ret e =>
      intro ol sh s ρ _ hol hsh hc hcap he hρ
      obtain ⟨hve, hfe⟩ := eSnd e sh ρ hol hsh hc hcap he hρ
      exact ⟨hfe, trivial, fun v hv => mem_gsupp_pure hv ▸ hve⟩
  | bind c k ihc ihk =>
      intro ol sh s ρ _ hol hsh hc hcap he hρ
      rcases hc0 : evalCompGen sOut qOut qChk ol sh c with _ | sc <;> simp [evalCompGen, hc0] at he
      have hscCap := evalCompGen_capOk hsCap hqCap c sh hc hc0
      obtain ⟨hfc, hqc, hgc⟩ := ihc sh ρ hol hsh hc hcap.1 hc0 hρ
      have hstep := fun x (hx : x ∈ gsupp I A (wireEval c ρ)) =>
        ihk (.cons sc sh) (.cons x ρ) hol hsh (envCkCapOk_cons hscCap hc) hcap.2 he ⟨hgc x hx, hρ⟩
      refine ⟨⟨hfc, fun x hx => ⟨valCkShift_valFitsW hsum hsh hB hN hlog192 _ sc hscCap (hgc x hx),
          (hstep x hx).1⟩⟩,
        ⟨hqc, fun x hx => (hstep x hx).2.1⟩, fun v hv => ?_⟩
      obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv
      exact (hstep x hx).2.2 v hv'
  | ite b c d ihc ihd =>
      intro ol sh s ρ _ hol hsh hc hcap he hρ
      rcases hb : evalExprCk false ol sh b with _ | _ <;>
        rcases hc0 : evalCompGen sOut qOut qChk ol sh c with _ | sc <;>
        rcases hd : evalCompGen sOut qOut qChk ol sh d with _ | sd <;> simp [evalCompGen, hb, hc0, hd] at he
      cases he
      have hfb := (eSnd b sh ρ hol hsh hc hcap.1 hb hρ).2
      dsimp only [compFitsW, compQFit, wireEval]
      split_ifs with hbv
      · obtain ⟨hfc, hqc, hgc⟩ := ihc sh ρ hol hsh hc hcap.2.1 hc0 hρ
        exact ⟨⟨hfb, hfc⟩, hqc, fun v hv => valCkShift_join_left _ sc sd (hgc v hv)⟩
      · obtain ⟨hfd, hqd, hgd⟩ := ihd sh ρ hol hsh hc hcap.2.2 hd hρ
        exact ⟨⟨hfb, hfd⟩, hqd, fun v hv => valCkShift_join_right _ sc sd (hgd v hv)⟩
  | @caseOpt _ t0 _ e n s0 ihn ihs =>
      intro ol sh s ρ _ hol hsh hc hcap he hρ
      rcases he0 : evalExprCk false ol sh e with _ | se <;> simp [evalCompGen, he0] at he
      have hce : tyCkCapOk t0 se = true := evalExprCk_capOk e sh hc he0
      rcases hn : evalCompGen sOut qOut qChk ol sh n with _ | sn <;>
        rcases hs : evalCompGen sOut qOut qChk ol (.cons (show TyCk t0 from se) sh) s0 with _ | ss <;>
        simp [hn, hs] at he
      cases he
      obtain ⟨hve, hfe⟩ := eSnd e sh ρ hol hsh hc hcap.1 he0 hρ
      dsimp only [compFitsW, compQFit, wireEval]
      rcases hx : e.eval ρ with _ | x
      · obtain ⟨hfn, hqn, hgn⟩ := ihn sh ρ hol hsh hc hcap.2.1 hn hρ
        exact ⟨⟨hfe, hfn⟩, hqn, fun v hv => valCkShift_join_left _ sn ss (hgn v hv)⟩
      · rw [hx] at hve
        obtain ⟨hfs, hqs, hgs⟩ := ihs (.cons (show TyCk t0 from se) sh) (.cons x ρ) hol hsh
          (envCkCapOk_cons hce hc) hcap.2.2 hs ⟨hve, hρ⟩
        exact ⟨⟨hfe, hfs⟩, hqs, fun v hv => valCkShift_join_right _ sn ss (hgs v hv)⟩
  | caseSum e l r ihl ihr =>
      intro ol sh s ρ _ hol hsh hc hcap he hρ
      rcases he0 : evalExprCk false ol sh e with _ | se <;> simp [evalCompGen, he0] at he
      have hce := Bool.and_eq_true_iff.1 (evalExprCk_capOk e sh hc he0)
      rcases hl : evalCompGen sOut qOut qChk ol (.cons se.1 sh) l with _ | sl <;>
        rcases hr : evalCompGen sOut qOut qChk ol (.cons se.2 sh) r with _ | sr <;> simp [hl, hr] at he
      cases he
      obtain ⟨hve, hfe⟩ := eSnd e sh ρ hol hsh hc hcap.1 he0 hρ
      dsimp only [compFitsW, compQFit, wireEval]
      rcases hx : e.eval ρ with x | y
      · rw [hx] at hve
        obtain ⟨hfl, hql, hgl⟩ := ihl (.cons se.1 sh) (.cons x ρ) hol hsh
          (envCkCapOk_cons hce.1 hc) hcap.2.1 hl ⟨hve, hρ⟩
        exact ⟨⟨hfe, hfl⟩, hql, fun v hv => valCkShift_join_left _ sl sr (hgl v hv)⟩
      · rw [hx] at hve
        obtain ⟨hfr, hqr, hgr⟩ := ihr (.cons se.2 sh) (.cons y ρ) hol hsh
          (envCkCapOk_cons hce.2 hc) hcap.2.2 hr ⟨hve, hρ⟩
        exact ⟨⟨hfe, hfr⟩, hqr, fun v hv => valCkShift_join_right _ sl sr (hgr v hv)⟩
  | sample sm e =>
      intro ol sh s ρ sh0 hol hsh hc hcap he hρ
      rcases he0 : evalExprCk false ol sh e with _ | _ <;> simp [evalCompGen, he0] at he
      cases he
      obtain ⟨_, hfe⟩ := eSnd e sh ρ hol hsh hc hcap.2 he0 hρ
      have hsm := fun x (hx : x ∈ support (I.smp.samp sm (e.eval ρ))) =>
        hsSnd sh0 sm hcap.1 (e.eval ρ) hx
      refine ⟨⟨hfe, fun x hx => valCkShift_valFitsW hsum hsh hB hN hlog192 _ _
          (hsCap sm) (hsm x hx)⟩, trivial, fun v hv => ?_⟩
      exact hsm v (gsupp_coins_subset A _ hv)
  | query g e =>
      intro ol sh s ρ sh0 hol hsh hc hcap he hρ
      rcases he0 : evalExprCk false ol sh e with _ | se <;> simp [evalCompGen, he0] at he
      obtain ⟨hchk, rfl⟩ := he
      obtain ⟨hve, hfe⟩ := eSnd e sh ρ hol hsh hc hcap he0 hρ
      have hqout := fun y hy => hqOutSnd sh0 g (e.eval ρ) y hy
      exact ⟨⟨hfe, fun y hy => valCkShift_valFitsW hsum hsh hB hN hlog192 _ _
          (hqCap g) (hqout y hy)⟩,
        hqChkSnd sh0 g se hchk (e.eval ρ) hve,
        fun y hy => hqout y (gsupp_query_inr_subset A g (e.eval ρ) hy)⟩
  | @iter _ t0 n e body ihb =>
      intro ol sh s ρ sh0 hol hsh hc hcap he hρ
      dsimp only [evalCompGen] at he; split_ifs at he with h1
      have rfl0 := hol (Bool.eq_false_iff.2 h1); subst rfl0
      rcases he0 : evalExprCk false false sh e with _ | se <;> simp [he0] at he
      rcases hb1 : evalCompGen sOut qOut qChk true (.cons se sh) body with _ | s1 <;> simp [hb1] at he
      set inv := tyCkJoin t0 se s1
      rcases hb2 : evalCompGen sOut qOut qChk true (.cons inv sh) body with _ | s2 <;> simp [hb2] at he
      obtain ⟨⟨hstB, _⟩, rfl⟩ := he
      have hnH : n ≤ H := hcap.1
      have hce := evalExprCk_capOk e sh hc he0
      have hcinv := tyCkCapOk_join t0 se s1 hce
        (evalCompGen_capOk hsCap hqCap body (.cons _ sh) (envCkCapOk_cons hce hc) hb1)
      obtain ⟨hve0, hfe⟩ := eSnd e sh ρ (fun _ => rfl) hsh hc hcap.2.2.1 he0 hρ
      have hve : ValCkShift L1 L2 L3 L4 M0 Mst H Lq 0 t0 inv (e.eval ρ) :=
        valCkShift_join_left t0 se s1 hve0
      have hiter : ∀ j ≤ n, ∀ a ∈ gsupp I A
          (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)),
          ValCkShift L1 L2 L3 L4 M0 Mst H Lq (1 * j) t0 inv a := by
        intro j; induction j with
        | zero => intro _ a ha; exact mem_gsupp_pure ha ▸ hve
        | succ j ih =>
            intro hjn a ha
            rw [iterM_succ_right] at ha
            obtain ⟨a0, ha0, ha1⟩ := mem_gsupp_bind ha
            have hv0 := ih (by omega) a0 ha0
            have hρ' := envCkShift_mono_sh (Nat.zero_le (1 * j)) sh ρ hρ
            have hsh' : 1 * j ≤ M0 := by omega
            have hv2 := (ihb (.cons inv sh) (.cons a0 ρ) (by intro h; nomatch h) hsh'
              (envCkCapOk_cons hcinv hc) hcap.2.2.2 hb2 ⟨hv0, hρ'⟩).2.2 a ha1
            exact valCkShift_stepHB t0 inv s2 hstB hv2
      have hstep := fun j (hj : j < n) a (ha : a ∈ gsupp I A
          (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ))) => by
        have hva := hiter j (Nat.le_of_lt hj) a ha
        have hsh' : 1 * j ≤ M0 := by omega
        have hρ' := envCkShift_mono_sh (Nat.zero_le (1 * j)) sh ρ hρ
        exact And.intro (valCkShift_valFitsW hsum hsh' hB hN hlog192 t0 inv hcinv hva)
          (ihb (.cons inv sh) (.cons a ρ) (by intro h; nomatch h) hsh'
            (envCkCapOk_cons hcinv hc) hcap.2.2.2 hb2 ⟨hva, hρ'⟩)
      exact ⟨⟨fitM0 hcap.2.1, hfe, fun j hj a ha => ⟨(hstep j hj a ha).1, (hstep j hj a ha).2.1⟩⟩,
        fun j hj a ha => (hstep j hj a ha).2.2.1,
        fun v hv => valCkShift_to_incH hnH t0 inv (hiter n le_rfl v hv)⟩
  | findM K l p ihp =>
      intro ol sh s ρ _ hol hsh hc hcap he hρ
      rcases hl : evalExprCk false ol sh l with _ | sl <;> simp [evalCompGen, hl] at he
      rcases hp : evalCompGen sOut qOut qChk ol (.cons sl.2 sh) p with _ | _ <;> simp [hp] at he
      subst he
      have hcl := Bool.and_eq_true_iff.1 (evalExprCk_capOk l sh hc hl)
      obtain ⟨hvl, hfl⟩ := eSnd l sh ρ hol hsh hc hcap.2.1 hl hρ
      have hstep := fun x (hx : x ∈ (l.eval ρ).take K) =>
        ihp (.cons sl.2 sh) (.cons x ρ) hol hsh (envCkCapOk_cons hcl.2 hc)
          hcap.2.2 hp ⟨hvl.2 x (List.mem_of_mem_take hx), hρ⟩
      refine ⟨⟨fitM0 hcap.1, hfl, fun x hx => (hstep x hx).1⟩,
        fun x hx => (hstep x hx).2.1, fun v hv => ?_⟩
      rcases v with _ | x; · trivial
      exact hvl.2 x (List.mem_of_mem_take
        (gsupp_findML_mem A (fun x => wireEval p (.cons x ρ)) ((l.eval ρ).take K) x hv))
  | anyM K l p ihp =>
      intro ol sh s ρ _ hol hsh hc hcap he hρ
      rcases hl : evalExprCk false ol sh l with _ | sl <;> simp [evalCompGen, hl] at he
      rcases hp : evalCompGen sOut qOut qChk ol (.cons sl.2 sh) p with _ | _ <;> simp [hp] at he
      have hcl := Bool.and_eq_true_iff.1 (evalExprCk_capOk l sh hc hl)
      obtain ⟨hvl, hfl⟩ := eSnd l sh ρ hol hsh hc hcap.2.1 hl hρ
      have hstep := fun x (hx : x ∈ (l.eval ρ).take K) =>
        ihp (.cons sl.2 sh) (.cons x ρ) hol hsh (envCkCapOk_cons hcl.2 hc)
          hcap.2.2 hp ⟨hvl.2 x (List.mem_of_mem_take hx), hρ⟩
      exact ⟨⟨fitM0 hcap.1, hfl, fun x hx => (hstep x hx).1⟩,
        fun x hx => (hstep x hx).2.1, fun _ _ => trivial⟩
  | mapM K l f ihf =>
      intro ol sh s ρ _ hol hsh hc hcap he hρ
      rcases hl : evalExprCk false ol sh l with _ | sl <;> simp [evalCompGen, hl] at he
      obtain ⟨sf, hf, rfl⟩ := he
      have hcl := Bool.and_eq_true_iff.1 (evalExprCk_capOk l sh hc hl)
      obtain ⟨hvl, hfl⟩ := eSnd l sh ρ hol hsh hc hcap.2.1 hl hρ
      have hstep := fun x (hx : x ∈ (l.eval ρ).take K) =>
        ihf (.cons sl.2 sh) (.cons x ρ) hol hsh (envCkCapOk_cons hcl.2 hc)
          hcap.2.2 hf ⟨hvl.2 x (List.mem_of_mem_take hx), hρ⟩
      refine ⟨⟨fitM0 hcap.1, hfl, fun x hx => (hstep x hx).1⟩,
        fun x hx => (hstep x hx).2.1, fun ys hys => ?_⟩
      obtain ⟨hlen, hmem⟩ :=
        gsupp_mapML_mem A (fun x => wireEval f (.cons x ρ)) ((l.eval ρ).take K) ys hys
      refine ⟨by rw [hlen]; exact le_trans (List.length_take_le' _ _) hvl.1, fun y hy => ?_⟩
      obtain ⟨x, hx, hyx⟩ := hmem y hy; exact (hstep x hx).2.2 y hyx
  | @consumeFirstM _ u K l p mk ihp =>
      intro ol sh s ρ _ hol hsh hc hcap he hρ
      rcases hl : evalExprCk false ol sh l with _ | sl <;> simp [evalCompGen, hl] at he
      have hcl := Bool.and_eq_true_iff.1 (evalExprCk_capOk l sh hc hl)
      rcases hp : evalCompGen sOut qOut qChk ol (.cons sl.2 sh) p with _ | _ <;>
        rcases hm : evalExprCk false ol (.cons sl.2 sh) mk with _ | sm <;> simp [hp, hm] at he
      cases he
      obtain ⟨hvl, hfl⟩ := eSnd l sh ρ hol hsh hc hcap.2.1 hl hρ
      have hstepP := fun x (hx : x ∈ (l.eval ρ).take K) =>
        ihp (.cons sl.2 sh) (.cons x ρ) hol hsh (envCkCapOk_cons hcl.2 hc)
          hcap.2.2.1 hp ⟨hvl.2 x (List.mem_of_mem_take hx), hρ⟩
      have hstepM := fun x (hx : x ∈ (l.eval ρ).take K) =>
        eSnd mk (.cons sl.2 sh) (.cons x ρ) hol hsh (envCkCapOk_cons hcl.2 hc)
          hcap.2.2.2 hm ⟨hvl.2 x (List.mem_of_mem_take hx), hρ⟩
      refine ⟨⟨fitM0 hcap.1, hfl, fun x hx => ⟨(hstepP x hx).1, (hstepM x hx).2⟩⟩,
        fun x hx => (hstepP x hx).2.1, fun v hv => ⟨trivial, ?_⟩⟩
      obtain ⟨hlen, hmem⟩ :=
        gsupp_consumeFirstML_mem A (fun x => wireEval p (.cons x ρ))
          (fun x => mk.eval (.cons x ρ)) ((l.eval ρ).take K) v hv
      refine ⟨by rw [hlen]; exact le_trans (List.length_take_le' _ _) hvl.1, fun y hy => ?_⟩
      rcases hmem y hy with ⟨x, hx, hy0 | hyx⟩
      · rw [hy0]; exact valCkShift_join_left u sl.2 sm (hvl.2 x (List.mem_of_mem_take hx))
      · rw [hyx]; exact valCkShift_join_right u sl.2 sm (hstepM x hx).1
  | @foldM _ t0 b0 K l z f ihf =>
      intro ol sh s ρ sh0 hol hsh hc hcap he hρ
      dsimp only [evalCompGen] at he; split_ifs at he with h1
      have rfl0 := hol (Bool.eq_false_iff.2 h1); subst rfl0
      rcases hl : evalExprCk false false sh l with _ | sl <;>
        rcases hz : evalExprCk false false sh z with _ | sz <;> simp [hl, hz] at he
      have hcl := Bool.and_eq_true_iff.1 (evalExprCk_capOk l sh hc hl)
      have hcz := evalExprCk_capOk z sh hc hz
      obtain ⟨hvl, hfl⟩ := eSnd l sh ρ (fun _ => rfl) hsh hc hcap.2.1 hl hρ
      obtain ⟨hvz0, hfz⟩ := eSnd z sh ρ (fun _ => rfl) hsh hc hcap.2.2.1 hz hρ
      split_ifs at he with hlenH
      · rcases hf1 : evalCompGen sOut qOut qChk true (.cons sl.2 (.cons sz sh)) f with _ | s1 <;> simp [hf1] at he
        set inv := tyCkJoin b0 sz s1
        rcases hf2 : evalCompGen sOut qOut qChk true (.cons sl.2 (.cons inv sh)) f with _ | s2 <;> simp [hf2] at he
        obtain ⟨⟨hstB, _⟩, rfl⟩ := he
        have hcinv := tyCkCapOk_join b0 sz s1 hcz
          (evalCompGen_capOk hsCap hqCap f (.cons _ (.cons _ sh)) (envCkCapOk_cons hcl.2 (envCkCapOk_cons hcz hc)) hf1)
        have hvz : ValCkShift L1 L2 L3 L4 M0 Mst H Lq 0 b0 inv (z.eval ρ) :=
          valCkShift_join_left b0 sz s1 hvz0
        have hlen_le_H : ((l.eval ρ).take K).length ≤ 1 + H := by
          have h1' : ((l.eval ρ).take K).length ≤ sl.1.eval M0 Mst H Lq + 0 :=
            le_trans (List.length_take_le' K (l.eval ρ)) hvl.1
          have h2' := LN.eval_le_of_leB hlenH M0 Mst H Lq
          dsimp only [LN.eval] at h1' h2'; omega
        have hfold : ∀ (xs : List t0.denote), xs.length ≤ 1 + H →
            (∀ x ∈ xs, ValCkShift L1 L2 L3 L4 M0 Mst H Lq 0 t0 sl.2 x) →
            ∀ acc ∈ gsupp I A
              (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) xs),
            ValCkShift L1 L2 L3 L4 M0 Mst H Lq (2 * xs.length) b0 inv acc := by
          intro xs; induction xs using List.reverseRecOn with
          | nil => intro _ _ acc ha; exact mem_gsupp_pure ha ▸ hvz
          | append_singleton xs x ih =>
              intro hxl hxs acc ha
              rw [foldML_append_single] at ha
              obtain ⟨acc0, ha0, ha1⟩ := mem_gsupp_bind ha
              have hxs_len : xs.length < 1 + H := by simp at hxl; omega
              have hv0 := ih (Nat.le_of_lt hxs_len) (fun y hy => hxs y (List.mem_append_left _ hy)) acc0 ha0
              have hx := valCkShift_mono_sh (Nat.zero_le (2 * xs.length)) t0 sl.2
                (hxs x (List.mem_append_right _ (List.mem_singleton.2 rfl)))
              have hρ' := envCkShift_mono_sh (Nat.zero_le (2 * xs.length)) sh ρ hρ
              have hsh' : 2 * xs.length ≤ M0 := by omega
              have hv2 := (ihf (.cons sl.2 (.cons inv sh)) (.cons x (.cons acc0 ρ))
                (by intro h; nomatch h) hsh'
                (envCkCapOk_cons hcl.2 (envCkCapOk_cons hcinv hc))
                hcap.2.2.2 hf2 ⟨hx, hv0, hρ'⟩).2.2 acc ha1
              simpa only [List.length_append, List.length_singleton, Nat.mul_add, Nat.mul_one] using
                valCkShift_stepHB b0 inv s2 hstB hv2
        have hstep := fun j (hj : j < K) x (hx : (l.eval ρ)[j]? = some x) acc
            (ha : acc ∈ gsupp I A (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
              (z.eval ρ) ((l.eval ρ).take j))) => by
          have hj_len : j < (l.eval ρ).length := (List.getElem?_eq_some_iff.1 hx).1
          have htj_lt : ((l.eval ρ).take j).length < 1 + H := by
            have htK : ((l.eval ρ).take K).length = min K (l.eval ρ).length := List.length_take
            rw [List.length_take]; omega
          let shJ := 2 * ((l.eval ρ).take j).length
          have hshJ : shJ ≤ M0 := by dsimp [shJ]; omega
          have hva : ValCkShift L1 L2 L3 L4 M0 Mst H Lq shJ b0 inv acc :=
            hfold ((l.eval ρ).take j) (Nat.le_of_lt htj_lt)
              (fun y hy => hvl.2 y (List.mem_of_mem_take hy)) acc ha
          have hvx := valCkShift_mono_sh (Nat.zero_le shJ) t0 sl.2 (hvl.2 x (List.mem_of_getElem? hx))
          have hρ' := envCkShift_mono_sh (Nat.zero_le shJ) sh ρ hρ
          exact And.intro (valCkShift_valFitsW hsum hshJ hB hN hlog192 b0 inv hcinv hva)
            (ihf (.cons sl.2 (.cons inv sh)) (.cons x (.cons acc ρ)) (by intro h; nomatch h) hshJ
              (envCkCapOk_cons hcl.2 (envCkCapOk_cons hcinv hc))
              hcap.2.2.2 hf2 ⟨hvx, hva, hρ'⟩)
        exact ⟨⟨fitM0 hcap.1, hfl, hfz, fun j hj x hx acc ha =>
            ⟨(hstep j hj x hx acc ha).1, (hstep j hj x hx acc ha).2.1⟩⟩,
          fun j hj x hx acc ha => (hstep j hj x hx acc ha).2.2.1,
          fun acc ha => valCkShift_to_inc2H2 hlen_le_H b0 inv
            (hfold ((l.eval ρ).take K) hlen_le_H (fun y hy => hvl.2 y (List.mem_of_mem_take hy)) acc ha)⟩
      · rcases hf1 : evalCompGen sOut qOut qChk false (.cons sl.2 (.cons sz sh)) f with _ | s1 <;> simp [hf1] at he
        set inv := tyCkJoin b0 sz s1
        rcases hf2 : evalCompGen sOut qOut qChk false (.cons sl.2 (.cons inv sh)) f with _ | s2 <;> simp [hf2] at he
        obtain ⟨hleB, rfl⟩ := he
        have hcinv := tyCkCapOk_join b0 sz s1 hcz
          (evalCompGen_capOk hsCap hqCap f (.cons _ (.cons _ sh)) (envCkCapOk_cons hcl.2 (envCkCapOk_cons hcz hc)) hf1)
        have hvz : ValCkShift L1 L2 L3 L4 M0 Mst H Lq 0 b0 inv (z.eval ρ) :=
          valCkShift_join_left b0 sz s1 hvz0
        have hfold : ∀ (xs : List t0.denote),
            (∀ x ∈ xs, ValCkShift L1 L2 L3 L4 M0 Mst H Lq 0 t0 sl.2 x) →
            ∀ acc ∈ gsupp I A
              (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) xs),
            ValCkShift L1 L2 L3 L4 M0 Mst H Lq 0 b0 inv acc := by
          intro xs; induction xs using List.reverseRecOn with
          | nil => intro _ acc ha; exact mem_gsupp_pure ha ▸ hvz
          | append_singleton xs x ih =>
              intro hxs acc ha
              rw [foldML_append_single] at ha
              obtain ⟨acc0, ha0, ha1⟩ := mem_gsupp_bind ha
              have hv0 := ih (fun y hy => hxs y (List.mem_append_left _ hy)) acc0 ha0
              have hx := hxs x (List.mem_append_right _ (List.mem_singleton.2 rfl))
              have hv2 := (ihf (.cons sl.2 (.cons inv sh)) (.cons x (.cons acc0 ρ)) (fun _ => rfl) hsh
                (envCkCapOk_cons hcl.2 (envCkCapOk_cons hcinv hc))
                hcap.2.2.2 hf2 ⟨hx, hv0, hρ⟩).2.2 acc ha1
              exact valCkShift_of_leB b0 s2 inv hleB hv2
        have hstep := fun j (_ : j < K) x (hx : (l.eval ρ)[j]? = some x) acc
            (ha : acc ∈ gsupp I A (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
              (z.eval ρ) ((l.eval ρ).take j))) => by
          have hva := hfold ((l.eval ρ).take j) (fun y hy => hvl.2 y (List.mem_of_mem_take hy)) acc ha
          have hvx := hvl.2 x (List.mem_of_getElem? hx)
          exact And.intro (valCkShift_valFitsW hsum hsh hB hN hlog192 b0 inv hcinv hva)
            (ihf (.cons sl.2 (.cons inv sh)) (.cons x (.cons acc ρ)) (fun _ => rfl) hsh
              (envCkCapOk_cons hcl.2 (envCkCapOk_cons hcinv hc))
              hcap.2.2.2 hf2 ⟨hvx, hva, hρ⟩)
        exact ⟨⟨fitM0 hcap.1, hfl, hfz, fun j hj x hx acc ha =>
            ⟨(hstep j hj x hx acc ha).1, (hstep j hj x hx acc ha).2.1⟩⟩,
          fun j hj x hx acc ha => (hstep j hj x hx acc ha).2.2.1,
          hfold ((l.eval ρ).take K) (fun y hy => hvl.2 y (List.mem_of_mem_take hy))⟩

/-! ## §2. `Auth.ck` & `Auth.mk` Specializations -/

private theorem sampleOutCk_capOk (s : pqAtomicSamplers.Samp) :
    tyCkCapOk (pqAtomicSamplers.sTy s) (sampleOutCk s) = true := by
  cases s with
  | bool => rfl
  | index _ => rfl
  | base b => cases b <;> rfl

private theorem sampleOutCk_sound {L1 L2 L3 L4 M0 Mst H Lq sh0 : ℕ}
    (s : pqAtomicSamplers.Samp) (hs : sampCapOK M0 s)
    (a : (pqAtomicSamplers.sDom s).denote)
    {x : (pqAtomicSamplers.sTy s).denote} (hx : x ∈ support (pqAtomicSamplers.samp s a)) :
    ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 (pqAtomicSamplers.sTy s) (sampleOutCk s) x := by
  cases s with
  | bool => trivial
  | index k =>
      have hsc : k ≤ M0 := hs
      dsimp only [pqAtomicSamplers, _root_.ReductionDsl.atomicBaseSamplers,
        _root_.ReductionDsl.unifSamplers, _root_.ReductionDsl.sampleIndex] at hx
      simp only [ValCkShift, sampleOutCk, LN.lit0, LN.eval, Nat.one_mul, Nat.zero_mul,
        Nat.zero_add, Nat.add_zero]
      split_ifs at hx with hk0
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
        obtain ⟨i, _, rfl⟩ := hx
        exact le_trans (le_trans (Nat.le_of_lt i.isLt) hsc) (Nat.le_add_right M0 sh0)
      · simp only [support_pure, Set.mem_singleton_iff] at hx
        subst hx; exact Nat.zero_le (M0 + sh0)
  | base b => cases b <;> rfl

private theorem queryOutCk_capOk {spqrSendCap : ℕ} (hsp : spqrSendCap ≤ 932068) (g : AuthPTag) :
    tyCkCapOk g.cod (queryOutCk spqrSendCap g) = true := by
  rcases g with pt | ft
  · cases pt <;> rfl
  · cases ft with
    | spqrInitSend _ _ =>
        have hc : (BLen.const spqrSendCap).okCap =
          (decide (spqrSendCap ≤ 4000000) && true && true && true && true && true) := rfl
        change ((BLen.const spqrSendCap).okCap &&
          ((BLen.const spqrSendCap).okCap && (BLen.const spqrSendCap).okCap)) = true
        rw [hc]; simp; omega
    | _ => rfl

private theorem queryOutMk_capOk {spqrSendCap : ℕ} (hsp : spqrSendCap ≤ 932068)
    (g : pqPrfMkIface.Tag) :
    tyCkCapOk (pqPrfMkIface.cod g) (queryOutMk spqrSendCap g) = true := by
  rcases g with g | _
  · exact queryOutCk_capOk hsp g
  · rfl

@[expose] def AnsCkBounded (spqrSendCap : ℕ) (A : AnsPred pqAuthPrimIface) : Prop :=
  ∀ g x y, A g x y →
    (layEnc sEnc (authPTagLay g) y).length ≤
      match g with
      | .inr (.spqrInitSend _ _) => 9 * spqrSendCap + 8
      | .inl .kemKeyGen | .inl .kemEncaps => 262144
      | .inl _ | .inr .rootCreateChain | .inr .chainKdfSeed
      | .inr .chainKdfNext | .inr (.deriveMsgKeys _) => 131072
      | .inr _ => 8388608

theorem ansCkBounded_raw : AnsCkBounded 932068 auCkRawAns := by
  intro g x y hy
  rcases g with pt | ft
  · cases pt <;> exact hy.trans (by simp [auAuthPrimCapG, auPTagCapG, authAnsCap])
  · cases ft <;> exact hy.trans (by simp [auAuthPrimCapG, auPTagCapG, authAnsCap])

theorem ansCkBounded_tight : AnsCkBounded 30000 auCkTightRawAns := by
  intro g x y hy
  rcases g with pt | ft
  · cases pt <;> exact hy.trans (by simp [auCkTightCapG, auAuthPrimCapG, auPTagCapG, authAnsCap])
  · cases ft <;> exact hy.trans (by simp [auCkTightCapG, auAuthPrimCapG, auPTagCapG, authAnsCap])

@[expose] def ansMkCap (spqrSendCap : ℕ) : pqPrfMkIface.Tag → ℕ
  | .inl (.inr (.spqrInitSend _ _)) => 9 * spqrSendCap + 8
  | .inl (.inl .kemKeyGen) | .inl (.inl .kemEncaps) => 262144
  | .inl (.inl _) | .inl (.inr .rootCreateChain) | .inl (.inr .chainKdfSeed)
  | .inl (.inr .chainKdfNext) | .inl (.inr (.deriveMsgKeys _)) | .inr _ => 131072
  | .inl (.inr _) => 8388608

@[expose] def AnsMkBounded (spqrSendCap : ℕ) (A : AnsPred pqPrfMkIface) : Prop :=
  ∀ g x y, A g x y → (layEnc sEnc (pqPrfMkAnsBridge.codLay g) y).length ≤ ansMkCap spqrSendCap g

theorem ansMkBounded_raw : AnsMkBounded 932068 auMkRawAns := by
  intro g x y hy
  rcases g with (pt | ft) | s
  · cases pt <;> exact hy.trans (by simp [ansMkCap, auPrfMkCapG, auPTagCapG, authAnsCap])
  · cases ft <;> exact hy.trans (by simp [ansMkCap, auPrfMkCapG, auPTagCapG, authAnsCap])
  · exact hy.trans (by simp [ansMkCap, auPrfMkCapG, authAnsCap])

theorem ansMkBounded_tight : AnsMkBounded 30000 auMkTightRawAns := by
  intro g x y hy
  rcases g with (pt | ft) | s
  · cases pt <;> exact hy.trans (by simp [ansMkCap, auMkTightCapG, auPrfMkCapG, auPTagCapG, authAnsCap])
  · cases ft <;> exact hy.trans (by simp [ansMkCap, auMkTightCapG, auPrfMkCapG, auPTagCapG, authAnsCap])
  · exact hy.trans (by simp [ansMkCap, auMkTightCapG, auPrfMkCapG, authAnsCap])

private theorem pbytes_len_of_pbLay {k : ℕ+} {bs : Bytes} {cap : ℕ}
    (h : (layEnc (S := pqAtomicSig) sEnc (pbLay k) bs).length ≤ cap) :
    bs.length ≤ cap / 9 := by
  have := sEnc_pbytes_len k bs
  simp only [pbLay, layEnc] at h
  omega

private theorem queryOutCk_sound {L1 L2 L3 L4 M0 Mst H Lq sh0 spqrSendCap : ℕ}
    {A : AnsPred pqAuthPrimIface} (hA : AnsCkBounded spqrSendCap A)
    (g : AuthPTag) (x : g.dom.denote) (y : g.cod.denote) (hy : A g x y) :
    ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 g.cod (queryOutCk spqrSendCap g) y := by
  have hlen := hA g x y hy
  have c14 : ∀ {k : ℕ+} {bs : Bytes}, (layEnc (S := pqAtomicSig) sEnc (pbLay k) bs).length ≤ 131072 →
      bs.length ≤ (BLen.const 14564).eval L1 L2 L3 L4 Lq := fun h => by
    have := pbytes_len_of_pbLay h; simp [BLen.const, BLen.eval]; omega
  have c29 : ∀ {k : ℕ+} {bs : Bytes}, (layEnc (S := pqAtomicSig) sEnc (pbLay k) bs).length ≤ 262144 →
      bs.length ≤ (BLen.const 29128).eval L1 L2 L3 L4 Lq := fun h => by
    have := pbytes_len_of_pbLay h; simp [BLen.const, BLen.eval]; omega
  have c93 : ∀ {k : ℕ+} {bs : Bytes}, (layEnc (S := pqAtomicSig) sEnc (pbLay k) bs).length ≤ 8388608 →
      bs.length ≤ (BLen.const 932068).eval L1 L2 L3 L4 Lq := fun h => by
    have := pbytes_len_of_pbLay h; simp [BLen.const, BLen.eval]; omega
  rcases g with pt | ft
  · cases pt with
    | isCanonical | sigVerify _ => trivial
    | x25519 | x25519Base | pow8 | sigPkGen | sigSign _ =>
        simp only [AnsCkBounded, authPTagLay, ptagLay] at hlen; exact c14 hlen
    | hkdfDerive96 _ =>
        simp only [AnsCkBounded, authPTagLay, ptagLay, layEnc, List.length_append] at hlen
        exact ⟨c14 (by omega), c14 (by omega), c14 (by omega)⟩
    | kemDecaps =>
        rcases (y : Option Bytes) with _ | bs
        · trivial
        · have hlen' := hA (.inl .kemDecaps) x (some bs) hy
          simp only [AnsCkBounded, authPTagLay, ptagLay] at hlen'
          rw [layEnc_opt_some (pbLay 32) bs, List.length_cons] at hlen'
          exact c14 (by omega)
    | kemKeyGen =>
        simp only [AnsCkBounded, authPTagLay, ptagLay] at hlen
        rw [layEnc_prod _ _ y, List.length_append] at hlen
        exact ⟨c29 (le_trans (Nat.le_add_right _ _) hlen), c29 (le_trans (Nat.le_add_left _ _) hlen)⟩
    | kemEncaps =>
        rcases (y : Option (Bytes × Bytes)) with _ | ⟨a, b⟩
        · trivial
        · have hlen' := hA (.inl .kemEncaps) x (some (a, b)) hy
          simp only [AnsCkBounded, authPTagLay, ptagLay] at hlen'
          rw [layEnc_opt_some ((pbLay 32).prod (pbLay 1568)) (a, b),
            layEnc_prod (pbLay 32) (pbLay 1568) (a, b), List.length_cons, List.length_append] at hlen'
          exact ⟨c29 (by omega), c29 (by omega)⟩
  · cases ft with
    | rootCreateChain =>
        simp only [AnsCkBounded, authPTagLay, fmTagLay] at hlen
        rw [layEnc_prod _ _ y, List.length_append] at hlen
        exact ⟨c14 (le_trans (Nat.le_add_right _ _) hlen), c14 (le_trans (Nat.le_add_left _ _) hlen)⟩
    | chainKdfSeed | chainKdfNext =>
        simp only [AnsCkBounded, authPTagLay, fmTagLay] at hlen; exact c14 hlen
    | deriveMsgKeys _ =>
        simp only [AnsCkBounded, authPTagLay, fmTagLay, msgKeysLay] at hlen
        rw [layEnc_prod _ _ y, layEnc_prod _ _ y.2, List.length_append, List.length_append] at hlen
        exact ⟨c14 (by omega), c14 (by omega), c14 (by omega)⟩
    | spqrInitSend p c =>
        rcases (y : Option (Bytes × Option Bytes × Bytes)) with _ | ⟨a, k?, b⟩
        · trivial
        · have hlen' := hA (.inr (.spqrInitSend p c)) x (some (a, k?, b)) hy
          simp only [AnsCkBounded, authPTagLay, fmTagLay] at hlen'
          rw [layEnc_opt_some ((pbLay p).prod ((pbLay 32).opt.prod (pbLay c))) (a, k?, b),
            layEnc_prod (pbLay p) ((pbLay 32).opt.prod (pbLay c)) (a, k?, b),
            layEnc_prod (pbLay 32).opt (pbLay c) (k?, b),
            List.length_cons, List.length_append, List.length_append] at hlen'
          dsimp only at hlen'
          have ha := pbytes_len_of_pbLay (k := p) (bs := a) (cap := 9 * spqrSendCap + 8) (by omega)
          have hb := pbytes_len_of_pbLay (k := c) (bs := b) (cap := 9 * spqrSendCap + 8) (by omega)
          have hk : ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 (.opt (PB 32)) (.const spqrSendCap) k? := by
            rcases k? with _ | kb
            · trivial
            · rw [layEnc_opt_some (pbLay 32) kb, List.length_cons] at hlen'
              have := pbytes_len_of_pbLay (k := 32) (bs := kb) (cap := 9 * spqrSendCap + 8) (by omega)
              change kb.length ≤ spqrSendCap + 0 * L1 + 0 * L2 + 0 * L3 + 0 * L4 + 0 * Lq
              omega
          change a.length ≤ spqrSendCap + 0 * L1 + 0 * L2 + 0 * L3 + 0 * L4 + 0 * Lq ∧
            ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 (.opt (PB 32)) (.const spqrSendCap) k? ∧
            b.length ≤ spqrSendCap + 0 * L1 + 0 * L2 + 0 * L3 + 0 * L4 + 0 * Lq
          exact ⟨by omega, hk, by omega⟩
    | spqrInitRecv p c =>
        rcases (y : Option (Bytes × Option Bytes)) with _ | ⟨a, k?⟩
        · trivial
        · have hlen' := hA (.inr (.spqrInitRecv p c)) x (some (a, k?)) hy
          simp only [AnsCkBounded, authPTagLay, fmTagLay] at hlen'
          rw [layEnc_opt_some ((pbLay p).prod (pbLay 32).opt) (a, k?),
            layEnc_prod (pbLay p) (pbLay 32).opt (a, k?), List.length_cons, List.length_append] at hlen'
          refine ⟨c93 (by omega), ?_⟩
          rcases k? with _ | kb
          · trivial
          · rw [layEnc_opt_some (pbLay 32) kb, List.length_cons] at hlen'
            exact c93 (by omega)
    | aeadEnc _ _ _ =>
        simp only [AnsCkBounded, authPTagLay, fmTagLay] at hlen; exact c93 hlen
    | aeadDec a c m =>
        rcases (y : Option Bytes) with _ | bs
        · trivial
        · have hlen' := hA (.inr (.aeadDec a c m)) x (some bs) hy
          simp only [AnsCkBounded, authPTagLay, fmTagLay] at hlen'
          rw [layEnc_opt_some (pbLay m) bs, List.length_cons] at hlen'
          exact c93 (by omega)

private theorem queryOutMk_sound {L1 L2 L3 L4 M0 Mst H Lq sh0 spqrSendCap : ℕ}
    {A : AnsPred pqPrfMkIface} (hA : AnsMkBounded spqrSendCap A)
    (g : pqPrfMkIface.Tag) (x : (pqPrfMkIface.dom g).denote) (y : (pqPrfMkIface.cod g).denote)
    (hy : A g x y) :
    ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 (pqPrfMkIface.cod g) (queryOutMk spqrSendCap g) y := by
  rcases g with g | s
  · refine queryOutCk_sound (A := fun g' x' y' => A (.inl g') x' y') ?_ g x y hy
    intro g' x' y' hy'
    have h := hA (.inl g') x' y' hy'
    rcases g' with pt | ft <;> [cases pt; cases ft] <;> exact h
  · have hlen := hA (.inr s) x y hy
    simp only [ansMkCap, pqPrfMkAnsBridge, pqPrfMkCodLay, msgKeysLay] at hlen
    let y' : (Ty.prod (PB 32) (.prod (PB 32) (PB 16))).denote := y
    change (layEnc sEnc ((pbLay 32).prod ((pbLay 32).prod (pbLay 16))) y').length ≤ 131072 at hlen
    rw [layEnc_prod _ _ y', layEnc_prod _ _ y'.2, List.length_append, List.length_append] at hlen
    have c14 : ∀ {k : ℕ+} {bs : Bytes}, (layEnc (S := pqAtomicSig) sEnc (pbLay k) bs).length ≤ 131072 →
        bs.length ≤ (BLen.const 14564).eval L1 L2 L3 L4 Lq := fun h => by
      have := pbytes_len_of_pbLay h; simp [BLen.const, BLen.eval]; omega
    exact ⟨c14 (k := 32) (bs := y'.1) (by omega), c14 (k := 32) (bs := y'.2.1) (by omega),
      c14 (k := 16) (bs := y'.2.2) (by omega)⟩

@[expose] def AuCkQProp (Lq : ℕ) (tight : Bool) (g : AuthPTag) (x : g.dom.denote) : Prop :=
  AuthPTagArgLen (4000000 + 8 * Lq) g x ∧
  (Lq ≤ 131072 → AuthDomShort 131072 131072 131072 g x) ∧
  (Lq ≤ 117000 → tight = true → AuCkShortDom0 g x)

@[expose] def AuMkQProp (Lq : ℕ) (tight : Bool) (g : pqPrfMkIface.Tag)
    (x : (pqPrfMkIface.dom g).denote) : Prop :=
  AuthPrfMkArgLen (4000000 + 8 * Lq) g x ∧
  (Lq ≤ 131072 → AuthMkDomShort 131072 131072 131072 g x) ∧
  (Lq ≤ 117000 → tight = true → AuMkShortDom g x)

private theorem bnd_normLq {L1 L2 L3 L4 Lq c k : ℕ} (hsum : L1 + L2 + L3 + L4 ≤ Lq)
    {sh : BLen} {bs : Bytes}
    (hb : sh.normLq.leB ⟨c, 0, 0, 0, 0, k⟩ = true) (hv : bs.length ≤ sh.eval L1 L2 L3 L4 Lq) :
    bs.length ≤ c + k * Lq := by
  have h1 := le_trans hv (BLen.eval_le_normLq hsum _)
  have h2 := BLen.eval_le_of_leB hb L1 L2 L3 L4 Lq
  have heq : (BLen.mk c 0 0 0 0 k).eval L1 L2 L3 L4 Lq = c + k * Lq := by
    simp only [BLen.eval, Nat.zero_mul, Nat.add_zero]
  rw [heq] at h2
  exact le_trans h1 h2

private theorem qArgCkChk_sound {L1 L2 L3 L4 M0 Mst H Lq sh0 : ℕ}
    (hsum : L1 + L2 + L3 + L4 ≤ Lq) {tight : Bool} (g : AuthPTag) (se : TyCk g.dom)
    (hchk : qArgCkChk tight g se = true) (x : g.dom.denote)
    (hx : ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 g.dom se x) :
    AuCkQProp Lq tight g x := by
  rcases g with pt | ft
  · cases pt with
    | sigSign _ | sigVerify _ =>
        have hm := bnd_normLq hsum hchk hx.2.1
        exact ⟨by dsimp [AuthPTagArgLen]; omega, fun _ => trivial, fun _ _ => trivial⟩
    | hkdfDerive96 _ =>
        have hm := bnd_normLq hsum hchk hx
        exact ⟨by dsimp [AuthPTagArgLen]; omega, fun _ => trivial, fun _ _ => trivial⟩
    | _ => exact ⟨trivial, fun _ => trivial, fun _ _ => trivial⟩
  · cases ft with
    | rootCreateChain | chainKdfSeed | chainKdfNext =>
        exact ⟨trivial, fun _ => trivial, fun _ _ => trivial⟩
    | deriveMsgKeys _ =>
        refine ⟨?_, fun _ => trivial, fun _ _ => trivial⟩
        dsimp only [AuthPTagArgLen]
        rcases x with ⟨_, _ | bs⟩
        · intro _ hmem; cases hmem
        · intro bs' hmem
          cases Option.mem_def.mp hmem
          have hs := bnd_normLq hsum hchk hx.2; omega
    | spqrInitSend _ _ =>
        simp only [qArgCkChk, Bool.and_eq_true] at hchk
        have hk := bnd_normLq hsum hchk.1 hx.1; have hr := bnd_normLq hsum hchk.2 hx.2
        exact ⟨trivial, fun _ => ⟨by omega, by omega⟩, fun _ _ => ⟨by omega, by omega⟩⟩
    | spqrInitRecv _ _ =>
        rcases x with ⟨k, m⟩
        simp only [qArgCkChk, Bool.and_eq_true] at hchk
        have hk : k.length ≤ 32 + 0 * Lq := bnd_normLq hsum hchk.1 hx.1
        have hm : m.length ≤ 0 + 1 * Lq := bnd_normLq hsum hchk.2 hx.2
        exact ⟨by dsimp only [AuthPTagArgLen]; omega,
          fun hLq => ⟨by omega, by omega⟩, fun hLq _ => ⟨by omega, by omega⟩⟩
    | aeadEnc _ _ _ =>
        rcases x with ⟨⟨ck, mk, iv⟩, ad, pt⟩
        simp only [qArgCkChk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hchk
        have had : ad.length ≤ 1000000 + 2 * Lq := bnd_normLq hsum hchk.1.1 hx.2.1
        have hpt : pt.length ≤ 0 + 1 * Lq := bnd_normLq hsum hchk.1.2 hx.2.2
        refine ⟨by dsimp only [AuthPTagArgLen]; exact ⟨by omega, by omega⟩,
          fun hLq => by dsimp only [AuthDomShort]; omega, fun hLq ht => ?_⟩
        rcases hchk.2 with hfalse | ht'
        · rw [ht] at hfalse; nomatch hfalse
        · have hck : ck.length ≤ 16384 + 0 * Lq := bnd_normLq hsum ht'.1.1.1 hx.1.1
          have hmk : mk.length ≤ 16384 + 0 * Lq := bnd_normLq hsum ht'.1.1.2 hx.1.2.1
          have hiv : iv.length ≤ 16384 + 0 * Lq := bnd_normLq hsum ht'.1.2 hx.1.2.2
          have had' : ad.length ≤ 63000 + 1 * Lq := bnd_normLq hsum ht'.2 hx.2.1
          dsimp only [AuCkShortDom0]
          exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    | aeadDec _ _ _ =>
        rcases x with ⟨⟨ck, mk, iv⟩, ad, ct⟩
        simp only [qArgCkChk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hchk
        have had : ad.length ≤ 1000000 + 2 * Lq := bnd_normLq hsum hchk.1.1 hx.2.1
        have hct : ct.length ≤ 0 + 1 * Lq := bnd_normLq hsum hchk.1.2 hx.2.2
        refine ⟨by dsimp only [AuthPTagArgLen]; exact ⟨by omega, by omega⟩,
          fun hLq => by dsimp only [AuthDomShort]; omega, fun hLq ht => ?_⟩
        rcases hchk.2 with hfalse | ht'
        · rw [ht] at hfalse; nomatch hfalse
        · have hck : ck.length ≤ 16384 + 0 * Lq := bnd_normLq hsum ht'.1.1.1 hx.1.1
          have hmk : mk.length ≤ 16384 + 0 * Lq := bnd_normLq hsum ht'.1.1.2 hx.1.2.1
          have hiv : iv.length ≤ 16384 + 0 * Lq := bnd_normLq hsum ht'.1.2 hx.1.2.2
          have had' : ad.length ≤ 63000 + 1 * Lq := bnd_normLq hsum ht'.2 hx.2.1
          dsimp only [AuCkShortDom0]
          exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem qArgMkChk_sound {L1 L2 L3 L4 M0 Mst H Lq sh0 : ℕ}
    (hsum : L1 + L2 + L3 + L4 ≤ Lq) {tight : Bool} (g : pqPrfMkIface.Tag)
    (se : TyCk (pqPrfMkIface.dom g))
    (hchk : qArgMkChk tight g se = true) (x : (pqPrfMkIface.dom g).denote)
    (hx : ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 (pqPrfMkIface.dom g) se x) :
    AuMkQProp Lq tight g x := by
  rcases g with g | s
  · exact qArgCkChk_sound hsum g se hchk x hx
  · refine ⟨?_, fun _ => trivial, fun _ _ => trivial⟩
    dsimp only [AuthPrfMkArgLen]
    rcases x with _ | bs
    · trivial
    · have hs := bnd_normLq hsum hchk hx; omega

theorem evalCompCk_sound {w L1 L2 L3 L4 M0 Mst H Lq spqrSendCap : ℕ} {tight : Bool}
    {A : AnsPred pqAuthPrimIface} (hsp : spqrSendCap ≤ 932068) (hA : AnsCkBounded spqrSendCap A)
    (hsum : L1 + L2 + L3 + L4 ≤ Lq) (hM0 : 4294967296 ≤ M0) (hH : H ≤ 400)
    (hOpFit : Fits w (opFitsK * w * (16 * ((4000000 + 8 * Lq) / 32 + 6) + 2)))
    (hB : Fits w (9 * (4000000 + 8 * Lq) + 513))
    (hN : Fits w (4000000 + 8 * M0 + 4 * Mst + 4 * H + 8 * Lq))
    (hlog192 : ∀ k, k ≤ 4000000 + 8 * M0 + 4 * Mst + 4 * H + 8 * Lq → Nat.log 2 k < 192)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqAuthPrimIface Γ t)
    {oneLip : Bool} (sh : EnvCkShp Γ) {s : TyCk t} (ρ : Env Γ) {sh0 : ℕ}
    (hol : oneLip = false → sh0 = 0) (hsh : sh0 ≤ M0)
    (hc : envCkCapOk sh = true) (hcap : CompCapsOK M0 H c)
    (he : evalCompCk spqrSendCap tight oneLip sh c = some s)
    (hρ : EnvCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 sh ρ) :
    compFitsW w sEnc A c ρ ∧
    compQFit A (AuCkQProp Lq tight) c ρ ∧
    (∀ v ∈ gsupp pqAuthPrimIface A (wireEval c ρ), ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 t s v) :=
  evalCompGen_sound sampleOutCk_capOk (queryOutCk_capOk hsp)
    (fun _ s hs a _ hx => sampleOutCk_sound s hs a hx)
    (fun _ g x y hy => queryOutCk_sound hA g x y hy)
    (fun _ g se hchk x hx => qArgCkChk_sound hsum g se hchk x hx)
    hsum hM0 hH hOpFit hB hN hlog192 c sh ρ hol hsh hc hcap he hρ

theorem evalCompMk_sound {w L1 L2 L3 L4 M0 Mst H Lq spqrSendCap : ℕ} {tight : Bool}
    {A : AnsPred pqPrfMkIface} (hsp : spqrSendCap ≤ 932068) (hA : AnsMkBounded spqrSendCap A)
    (hsum : L1 + L2 + L3 + L4 ≤ Lq) (hM0 : 4294967296 ≤ M0) (hH : H ≤ 400)
    (hOpFit : Fits w (opFitsK * w * (16 * ((4000000 + 8 * Lq) / 32 + 6) + 2)))
    (hB : Fits w (9 * (4000000 + 8 * Lq) + 513))
    (hN : Fits w (4000000 + 8 * M0 + 4 * Mst + 4 * H + 8 * Lq))
    (hlog192 : ∀ k, k ≤ 4000000 + 8 * M0 + 4 * Mst + 4 * H + 8 * Lq → Nat.log 2 k < 192)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqPrfMkIface Γ t)
    {oneLip : Bool} (sh : EnvCkShp Γ) {s : TyCk t} (ρ : Env Γ) {sh0 : ℕ}
    (hol : oneLip = false → sh0 = 0) (hsh : sh0 ≤ M0)
    (hc : envCkCapOk sh = true) (hcap : CompCapsOKMk M0 H c)
    (he : evalCompMk spqrSendCap tight oneLip sh c = some s)
    (hρ : EnvCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 sh ρ) :
    compFitsW w sEnc A c ρ ∧
    compQFit A (AuMkQProp Lq tight) c ρ ∧
    (∀ v ∈ gsupp pqPrfMkIface A (wireEval c ρ), ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 t s v) :=
  evalCompGen_sound sampleOutCk_capOk (queryOutMk_capOk hsp)
    (fun _ s hs a _ hx => sampleOutCk_sound s hs a hx)
    (fun _ g x y hy => queryOutMk_sound hA g x y hy)
    (fun _ g se hchk x hx => qArgMkChk_sound hsum g se hchk x hx)
    hsum hM0 hH hOpFit hB hN hlog192 c sh ρ hol hsh hc hcap he hρ

/-! ## §3. Shared Rename Invariance & `exprCapsOK_mapExpr` -/

private theorem exprNatLit?_rename {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (e : Expr pqAtomicOps Γ t) :
    exprNatLit? (exprRename ξ e) = exprNatLit? e := by
  cases e <;> rfl

theorem envCkShp_get_liftRen {Γ Δ : List (Ty pqAtomicSig)} (t0 : Ty pqAtomicSig)
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (s0 : TyCk t0) (sh : EnvCkShp Γ) (sh' : EnvCkShp Δ)
    (hξ : ∀ {a} (v : Var Γ a), sh'.get (ξ v) = sh.get v) :
    ∀ {a} (v : Var (t0 :: Γ) a),
      (EnvCkShp.cons (t := t0) s0 sh').get (liftRen ξ v) =
        (EnvCkShp.cons (t := t0) s0 sh).get v
  | _, .zero => rfl
  | _, .succ v => hξ v

theorem evalExprCk_rename {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) :
    ∀ {litConst oneLip : Bool} {Δ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Γ a → Var Δ a)
      (sh : EnvCkShp Γ) (sh' : EnvCkShp Δ),
      (∀ {a} (v : Var Γ a), sh'.get (ξ v) = sh.get v) →
      evalExprCk litConst oneLip sh' (exprRename ξ e) = evalExprCk litConst oneLip sh e := by
  induction e with
  | var v => intro _ _ _ ξ sh sh' hξ; simp [exprRename, evalExprCk, hξ v]
  | unit | bool _ | nat _ | none | nil | mulK _ _ => intro _ _ _ _ _ _ _; rfl
  | add a b iha ihb =>
      intro lc ol _ ξ sh sh' hξ
      dsimp only [exprRename, evalExprCk]
      rw [exprNatLit?_rename ξ b]
      cases exprNatLit? b with
      | none =>
          dsimp only; split_ifs
          · rfl
          · rw [iha ξ sh sh' hξ, ihb ξ sh sh' hξ]
      | some _ => dsimp only; rw [iha ξ sh sh' hξ]
  | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | tget a b iha ihb =>
      intro lc ol _ ξ sh sh' hξ
      dsimp only [exprRename, evalExprCk]
      rw [iha ξ sh sh' hξ, ihb ξ sh sh' hξ]
  | appendL _ a b iha ihb =>
      intro lc ol _ ξ sh sh' hξ
      dsimp only [exprRename, evalExprCk]
      split_ifs; · rfl
      rw [iha ξ sh sh' hξ, ihb ξ sh sh' hξ]
  | divK _ a iha | modK _ a iha | not a iha | len a iha | fst a iha | snd a iha
  | some a iha | op _ a iha | tconst a iha =>
      intro lc ol _ ξ sh sh' hξ
      dsimp only [exprRename, evalExprCk]
      rw [iha ξ sh sh' hξ]
  | inl a iha | inr a iha =>
      intro lc ol _ ξ sh sh' hξ
      dsimp only [exprRename, evalExprCk]
      split_ifs; · rw [iha ξ sh sh' hξ]
      · rfl
  | ite c a b ihc iha ihb | tset c a b ihc iha ihb =>
      intro lc ol _ ξ sh sh' hξ
      dsimp only [exprRename, evalExprCk]
      rw [ihc ξ sh sh' hξ, iha ξ sh sh' hξ, ihb ξ sh sh' hξ]
  | @caseOpt _ t0 _ e n s ihe ihn ihs =>
      intro lc ol _ ξ sh sh' hξ
      dsimp only [exprRename, evalExprCk]
      rw [ihe ξ sh sh' hξ]
      cases evalExprCk lc ol sh e with
      | none => rfl
      | some se =>
          dsimp only
          rw [ihn ξ sh sh' hξ, ihs (liftRen ξ) (EnvCkShp.cons (t := t0) se sh)
            (EnvCkShp.cons (t := t0) se sh') (envCkShp_get_liftRen t0 ξ se sh sh' hξ)]
  | @caseSum _ t1 t2 _ e l r ihe ihl ihr =>
      intro lc ol _ ξ sh sh' hξ
      dsimp only [exprRename, evalExprCk]
      rw [ihe ξ sh sh' hξ]
      cases evalExprCk lc ol sh e with
      | none => rfl
      | some se =>
          dsimp only
          rw [ihl (liftRen ξ) (.cons se.1 sh) (.cons se.1 sh')
              (envCkShp_get_liftRen t1 ξ se.1 sh sh' hξ),
            ihr (liftRen ξ) (.cons se.2 sh) (.cons se.2 sh')
              (envCkShp_get_liftRen t2 ξ se.2 sh sh' hξ)]
  | @letE _ t0 _ e b ihe ihb =>
      intro lc ol _ ξ sh sh' hξ
      dsimp only [exprRename, evalExprCk]
      rw [ihe ξ sh sh' hξ]
      cases evalExprCk lc ol sh e with
      | none => rfl
      | some se =>
          exact ihb (liftRen ξ) (.cons se sh) (.cons se sh') (envCkShp_get_liftRen t0 ξ se sh sh' hξ)
  | @findB _ t0 _ l p ihl ihp | @anyB _ t0 _ l p ihl ihp | @mapB _ t0 _ _ l p ihl ihp =>
      intro lc ol _ ξ sh sh' hξ
      dsimp only [exprRename, evalExprCk]
      rw [ihl ξ sh sh' hξ]
      cases evalExprCk lc ol sh l with
      | none => rfl
      | some sl =>
          dsimp only
          rw [ihp (liftRen ξ) (.cons sl.2 sh) (.cons sl.2 sh')
            (envCkShp_get_liftRen t0 ξ sl.2 sh sh' hξ)]
  | @foldrB _ t0 u0 _ l z f ihl ihz ihf =>
      intro lc ol _ ξ sh sh' hξ
      dsimp only [exprRename, evalExprCk]
      split_ifs; · rfl
      rw [ihl ξ sh sh' hξ, ihz ξ sh sh' hξ]
      cases evalExprCk lc false sh l with
      | none => rfl
      | some sl =>
          cases evalExprCk lc false sh z with
          | none => rfl
          | some sz =>
              dsimp only
              rw [ihf (liftRen (liftRen ξ)) (.cons sl.2 (.cons sz sh)) (.cons sl.2 (.cons sz sh'))
                (envCkShp_get_liftRen t0 _ sl.2 _ _ (envCkShp_get_liftRen u0 ξ sz sh sh' hξ))]
              cases evalExprCk true true (.cons sl.2 (.cons sz sh)) f with
              | none => rfl
              | some s1 =>
                  dsimp only
                  rw [ihf (liftRen (liftRen ξ)) (.cons sl.2 (.cons (tyCkJoin u0 sz s1) sh))
                    (.cons sl.2 (.cons (tyCkJoin u0 sz s1) sh'))
                    (envCkShp_get_liftRen t0 _ sl.2 _ _
                      (envCkShp_get_liftRen u0 ξ (tyCkJoin u0 sz s1) sh sh' hξ))]

theorem evalCompGen_rename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {sOut : (s : I.smp.Samp) → TyCk (I.smp.sTy s)}
    {qOut : (g : I.Tag) → TyCk (I.cod g)}
    {qChk : (g : I.Tag) → TyCk (I.dom g) → Bool}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t) :
    ∀ {oneLip : Bool} {Δ : List (Ty pqAtomicSig)}
      (ξ : ∀ {a}, Var Γ a → Var Δ a) (sh : EnvCkShp Γ) (sh' : EnvCkShp Δ),
      (∀ {a} (v : Var Γ a), sh'.get (ξ v) = sh.get v) →
      evalCompGen sOut qOut qChk oneLip sh' (compRename ξ c) =
        evalCompGen sOut qOut qChk oneLip sh c := by
  induction c with
  | ret e | sample _ e | query _ e =>
      intro _ _ ξ sh sh' hξ
      dsimp only [compRename, evalCompGen]
      rw [evalExprCk_rename e ξ sh sh' hξ]
  | @bind _ t0 _ c k ihc ihk =>
      intro ol _ ξ sh sh' hξ
      dsimp only [compRename, evalCompGen]
      rw [ihc ξ sh sh' hξ]
      cases evalCompGen sOut qOut qChk ol sh c with
      | none => rfl
      | some sc =>
          exact ihk (liftRen ξ) (.cons sc sh) (.cons sc sh') (envCkShp_get_liftRen t0 ξ sc sh sh' hξ)
  | ite b c d ihc ihd =>
      intro _ _ ξ sh sh' hξ
      dsimp only [compRename, evalCompGen]
      rw [evalExprCk_rename b ξ sh sh' hξ, ihc ξ sh sh' hξ, ihd ξ sh sh' hξ]
  | @caseOpt _ t0 _ e n s ihn ihs =>
      intro ol _ ξ sh sh' hξ
      dsimp only [compRename, evalCompGen]
      rw [evalExprCk_rename e ξ sh sh' hξ]
      cases evalExprCk false ol sh e with
      | none => rfl
      | some se =>
          dsimp only
          rw [ihn ξ sh sh' hξ, ihs (liftRen ξ) (EnvCkShp.cons (t := t0) se sh)
            (EnvCkShp.cons (t := t0) se sh') (envCkShp_get_liftRen t0 ξ se sh sh' hξ)]
  | @caseSum _ t1 t2 _ e l r ihl ihr =>
      intro ol _ ξ sh sh' hξ
      dsimp only [compRename, evalCompGen]
      rw [evalExprCk_rename e ξ sh sh' hξ]
      cases evalExprCk false ol sh e with
      | none => rfl
      | some se =>
          dsimp only
          rw [ihl (liftRen ξ) (.cons se.1 sh) (.cons se.1 sh')
              (envCkShp_get_liftRen t1 ξ se.1 sh sh' hξ),
            ihr (liftRen ξ) (.cons se.2 sh) (.cons se.2 sh')
              (envCkShp_get_liftRen t2 ξ se.2 sh sh' hξ)]
  | @iter _ t0 _ e body ihb =>
      intro ol _ ξ sh sh' hξ
      dsimp only [compRename, evalCompGen]
      split_ifs; · rfl
      rw [evalExprCk_rename e ξ sh sh' hξ]
      cases evalExprCk false false sh e with
      | none => rfl
      | some se =>
          dsimp only
          rw [ihb (liftRen ξ) (.cons se sh) (.cons se sh') (envCkShp_get_liftRen t0 ξ se sh sh' hξ)]
          cases evalCompGen sOut qOut qChk true (.cons se sh) body with
          | none => rfl
          | some s1 =>
              dsimp only
              rw [ihb (liftRen ξ) (.cons (tyCkJoin t0 se s1) sh) (.cons (tyCkJoin t0 se s1) sh')
                (envCkShp_get_liftRen t0 ξ (tyCkJoin t0 se s1) sh sh' hξ)]
  | @findM _ t0 _ l p ihp | @anyM _ t0 _ l p ihp | @mapM _ t0 _ _ l p ihp =>
      intro ol _ ξ sh sh' hξ
      dsimp only [compRename, evalCompGen]
      rw [evalExprCk_rename l ξ sh sh' hξ]
      cases evalExprCk false ol sh l with
      | none => rfl
      | some sl =>
          dsimp only
          rw [ihp (liftRen ξ) (.cons sl.2 sh) (.cons sl.2 sh')
            (envCkShp_get_liftRen t0 ξ sl.2 sh sh' hξ)]
  | @consumeFirstM _ t0 _ l p mk ihp =>
      intro ol _ ξ sh sh' hξ
      dsimp only [compRename, evalCompGen]
      rw [evalExprCk_rename l ξ sh sh' hξ]
      cases evalExprCk false ol sh l with
      | none => rfl
      | some sl =>
          dsimp only
          rw [ihp (liftRen ξ) (.cons sl.2 sh) (.cons sl.2 sh')
              (envCkShp_get_liftRen t0 ξ sl.2 sh sh' hξ),
            evalExprCk_rename mk (liftRen ξ) (.cons sl.2 sh) (.cons sl.2 sh')
              (envCkShp_get_liftRen t0 ξ sl.2 sh sh' hξ)]
  | @foldM _ t0 b0 _ l z f ihf =>
      intro ol _ ξ sh sh' hξ
      dsimp only [compRename, evalCompGen]
      split_ifs; · rfl
      rw [evalExprCk_rename l ξ sh sh' hξ, evalExprCk_rename z ξ sh sh' hξ]
      cases evalExprCk false false sh l with
      | none => rfl
      | some sl =>
          cases evalExprCk false false sh z with
          | none => rfl
          | some sz =>
              dsimp only
              split_ifs
              · rw [ihf (liftRen (liftRen ξ)) (.cons sl.2 (.cons sz sh)) (.cons sl.2 (.cons sz sh'))
                  (envCkShp_get_liftRen t0 _ sl.2 _ _ (envCkShp_get_liftRen b0 ξ sz sh sh' hξ))]
                cases evalCompGen sOut qOut qChk true (.cons sl.2 (.cons sz sh)) f with
                | none => rfl
                | some s1 =>
                    dsimp only
                    rw [ihf (liftRen (liftRen ξ)) (.cons sl.2 (.cons (tyCkJoin b0 sz s1) sh))
                      (.cons sl.2 (.cons (tyCkJoin b0 sz s1) sh'))
                      (envCkShp_get_liftRen t0 _ sl.2 _ _
                        (envCkShp_get_liftRen b0 ξ (tyCkJoin b0 sz s1) sh sh' hξ))]
              · rw [ihf (liftRen (liftRen ξ)) (.cons sl.2 (.cons sz sh)) (.cons sl.2 (.cons sz sh'))
                  (envCkShp_get_liftRen t0 _ sl.2 _ _ (envCkShp_get_liftRen b0 ξ sz sh sh' hξ))]
                cases evalCompGen sOut qOut qChk false (.cons sl.2 (.cons sz sh)) f with
                | none => rfl
                | some s1 =>
                    dsimp only
                    rw [ihf (liftRen (liftRen ξ)) (.cons sl.2 (.cons (tyCkJoin b0 sz s1) sh))
                      (.cons sl.2 (.cons (tyCkJoin b0 sz s1) sh'))
                      (envCkShp_get_liftRen t0 _ sl.2 _ _
                        (envCkShp_get_liftRen b0 ξ (tyCkJoin b0 sz s1) sh sh' hξ))]

theorem exprCapsOK_rename {S₀ : Sig} {O : Ops S₀} {M0 : ℕ} :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} (ξ : ∀ {a}, Var Γ a → Var Δ a) (e : Expr O Γ t),
      ExprCapsOK M0 (exprRename ξ e) ↔ ExprCapsOK M0 e
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _ | _, _, _, _, .none
  | _, _, _, _, .nil | _, _, _, _, .nat _ => Iff.rfl
  | _, _, _, ξ, .add a b | _, _, _, ξ, .sub a b | _, _, _, ξ, .lt a b | _, _, _, ξ, .eqN a b
  | _, _, _, ξ, .and a b | _, _, _, ξ, .pair a b | _, _, _, ξ, .cons a b | _, _, _, ξ, .take a b
  | _, _, _, ξ, .tget a b => and_congr (exprCapsOK_rename ξ a) (exprCapsOK_rename ξ b)
  | _, _, _, ξ, .mulK _ a | _, _, _, ξ, .divK _ a | _, _, _, ξ, .modK _ a =>
      and_congr Iff.rfl (exprCapsOK_rename ξ a)
  | _, _, _, ξ, .not a | _, _, _, ξ, .fst a | _, _, _, ξ, .snd a | _, _, _, ξ, .inl a
  | _, _, _, ξ, .inr a | _, _, _, ξ, .some a | _, _, _, ξ, .len a
  | _, _, _, ξ, .tconst a | _, _, _, ξ, .op _ a => exprCapsOK_rename ξ a
  | _, _, _, ξ, .ite c a b | _, _, _, ξ, .tset c a b =>
      and_congr (exprCapsOK_rename ξ c) (and_congr (exprCapsOK_rename ξ a) (exprCapsOK_rename ξ b))
  | _, _, _, ξ, .caseOpt c a b =>
      and_congr (exprCapsOK_rename ξ c) (and_congr (exprCapsOK_rename ξ a) (exprCapsOK_rename (liftRen ξ) b))
  | _, _, _, ξ, .caseSum c a b =>
      and_congr (exprCapsOK_rename ξ c) (and_congr (exprCapsOK_rename (liftRen ξ) a) (exprCapsOK_rename (liftRen ξ) b))
  | _, _, _, ξ, .letE e b => and_congr (exprCapsOK_rename ξ e) (exprCapsOK_rename (liftRen ξ) b)
  | _, _, _, ξ, .appendL _ a b =>
      and_congr Iff.rfl (and_congr (exprCapsOK_rename ξ a) (exprCapsOK_rename ξ b))
  | _, _, _, ξ, .findB _ l p | _, _, _, ξ, .anyB _ l p | _, _, _, ξ, .mapB _ l p =>
      and_congr Iff.rfl (and_congr (exprCapsOK_rename ξ l) (exprCapsOK_rename (liftRen ξ) p))
  | _, _, _, ξ, .foldrB _ l z f =>
      and_congr Iff.rfl (and_congr (exprCapsOK_rename ξ l)
        (and_congr (exprCapsOK_rename ξ z) (exprCapsOK_rename (liftRen (liftRen ξ)) f)))

theorem compCapsOKGen_rename {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {sCap : I.smp.Samp → Prop} {M0 H : ℕ} :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} (ξ : ∀ {a}, Var Γ a → Var Δ a)
      (c : Comp O I Γ t), CompCapsOKGen sCap M0 H (compRename ξ c) ↔ CompCapsOKGen sCap M0 H c
  | _, _, _, ξ, .ret e | _, _, _, ξ, .query _ e => exprCapsOK_rename ξ e
  | _, _, _, ξ, .sample _ e => and_congr Iff.rfl (exprCapsOK_rename ξ e)
  | _, _, _, ξ, .bind c k => and_congr (compCapsOKGen_rename ξ c) (compCapsOKGen_rename (liftRen ξ) k)
  | _, _, _, ξ, .ite b c d =>
      and_congr (exprCapsOK_rename ξ b) (and_congr (compCapsOKGen_rename ξ c) (compCapsOKGen_rename ξ d))
  | _, _, _, ξ, .caseOpt e n s =>
      and_congr (exprCapsOK_rename ξ e)
        (and_congr (compCapsOKGen_rename ξ n) (compCapsOKGen_rename (liftRen ξ) s))
  | _, _, _, ξ, .caseSum e l r =>
      and_congr (exprCapsOK_rename ξ e)
        (and_congr (compCapsOKGen_rename (liftRen ξ) l) (compCapsOKGen_rename (liftRen ξ) r))
  | _, _, _, ξ, .iter _ e b =>
      and_congr Iff.rfl (and_congr Iff.rfl (and_congr (exprCapsOK_rename ξ e) (compCapsOKGen_rename (liftRen ξ) b)))
  | _, _, _, ξ, .findM _ l p | _, _, _, ξ, .anyM _ l p | _, _, _, ξ, .mapM _ l p =>
      and_congr Iff.rfl (and_congr (exprCapsOK_rename ξ l) (compCapsOKGen_rename (liftRen ξ) p))
  | _, _, _, ξ, .consumeFirstM _ l p mk =>
      and_congr Iff.rfl (and_congr (exprCapsOK_rename ξ l)
        (and_congr (compCapsOKGen_rename (liftRen ξ) p) (exprCapsOK_rename (liftRen ξ) mk)))
  | _, _, _, ξ, .foldM _ l z f =>
      and_congr Iff.rfl (and_congr (exprCapsOK_rename ξ l)
        (and_congr (exprCapsOK_rename ξ z) (compCapsOKGen_rename (liftRen (liftRen ξ)) f)))

theorem exprCapsOK_mapExpr {M0 : ℕ} (h32 : 4294967296 ≤ M0) :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig} (e : Expr pqxdhOps Γ t),
      ExprCapsOK M0 e → ExprCapsOK M0 (mapExpr e)
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .none, _ | _, _, .nil, _ => trivial
  | _, _, .nat _, h => h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .tget a b, h => ⟨exprCapsOK_mapExpr h32 a h.1, exprCapsOK_mapExpr h32 b h.2⟩
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h => ⟨h.1, exprCapsOK_mapExpr h32 a h.2⟩
  | _, _, .not a, h | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h => exprCapsOK_mapExpr h32 a h
  | _, _, .ite c a b, h | _, _, .caseOpt c a b, h | _, _, .caseSum c a b, h | _, _, .tset c a b, h =>
      ⟨exprCapsOK_mapExpr h32 c h.1, exprCapsOK_mapExpr h32 a h.2.1, exprCapsOK_mapExpr h32 b h.2.2⟩
  | _, _, .letE e b, h => ⟨exprCapsOK_mapExpr h32 e h.1, exprCapsOK_mapExpr h32 b h.2⟩
  | _, _, .appendL _ a b, h => ⟨h.1, exprCapsOK_mapExpr h32 a h.2.1, exprCapsOK_mapExpr h32 b h.2.2⟩
  | _, _, .findB _ l p, h | _, _, .anyB _ l p, h | _, _, .mapB _ l p, h =>
      ⟨h.1, exprCapsOK_mapExpr h32 l h.2.1, exprCapsOK_mapExpr h32 p h.2.2⟩
  | _, _, .foldrB _ l z f, h =>
      ⟨h.1, exprCapsOK_mapExpr h32 l h.2.1, exprCapsOK_mapExpr h32 z h.2.2.1, exprCapsOK_mapExpr h32 f h.2.2.2⟩
  | _, _, .op o a, h => by
      have ha := exprCapsOK_mapExpr h32 a h
      rcases o with o1 | o2 <;> [cases o1; cases o2] <;> exact ha

end CompSoundness

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase3
