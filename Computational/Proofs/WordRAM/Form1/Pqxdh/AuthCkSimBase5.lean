/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4 -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXArms
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-!
# Canonical `canonAuCkR` Phase `compFitsW`, `compQFit`, & `AuCkReach` Closers (`AuthCkSimBase5`, `#17`)

Untrusted proof module (`std3` axioms only). Transfers the reflective `evalCompCk` bounds of
`AuthCkSimBase1`–`AuthCkSimBase4` across `canonAuthPrimC` and `reSampC` onto `(canonAuCkR S b w hw0)`'s
`init`, `handle`, and `finish` phases.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase5

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits ShortAnsAt)
open _root_.ReductionDsl (Comp Env Expr Iface Ops PB Sig Ty Var anyML consumeFirstML findML foldML
  iterM mapML pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes PrimQuery QueryBudget Setup)
open _root_.SignalPqxdh.Costed (AuthPTag FirstMsgPTag authCodec authRT pqAuthPrimIface)
open _root_.SignalPqxdh.Security (authQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame ckWire)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename exprRename_eval liftRen)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authQueryAtomicTy authRecvQAtomicTy authSendQAtomicTy dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (prfCk1KeyKindProgH
  prfCkKindFinishC prfCkKindHandleC prfCkKindInitC)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (foldML_append_single iterM_succ_right)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp opFitsK wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (authPTagLay pqAuthPrimAnsBridge
  pqAuthPrimCodLay)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_nat_len_le)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange ansBridgeReSamp
  canonAuthPTagQuery canonAuthPrimC mapQueryComp tightWidths widenAeadDom widenPBE_eval
  widenSpqrRecvDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (ckH_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK (WidenRoom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK (canonAuthPTagQuery_gsupp_raw
  compFitsW_canonAuthPrimReSamp gsupp_canonAuthPrimReSamp_subset)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCanonDomShort (compQFit_canonPrimReSamp_authDomShortG
  pqBaseSampFn_support_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer (gsupp_coins_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (compQFit_reSampC_iff
  mem_gsupp_bind_iff mem_gsupp_pure_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE_eval clampFixedVal
  clampFixedVal_bounded clampIn1 clampPhase1 needsClamp redQueriesIn_clampIn1 renClamp1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCkR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (authNIO pqPrimAnsBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes (canonAuCk_handle_noDhSecrets
  shortAnsAt_wireSec_iff_layEnc)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase1 (AuCkShortDom0 BLen EnvCkShift LN
  ParamAuthSide TyCk ValCk auAuthPrimCapG_canon_eq auCkRawAns auCkTightCapG auCkTightCapG_canon_eq
  auCkTightRawAns ckM0 ckM0_bounds envCkCapOk tyCkCapOk tyCkLeB tyCkRel_eq tyCkStepStB
  valCkShift_of_leB valCkShift_rel valCk_stepSt valCk_weaken_L)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase2 (CompCapsOK envCkCapOk_cons evalCompCk)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase3 (ansCkBounded_raw ansCkBounded_tight
  evalCompCk_sound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4a0 (CkStTy ckQShp ckQShp_capOk ckRespShp
  ckRespShp_norm ckStShp ckStShp_capOk ckStShp_norm ck_finish_loose_ok ck_finish_tight_ok
  ck_init_clamp_eval_ok ck_init_raw_eval_ok compCapsOK_rename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4a (AuCkReach CkArmStepCert
  ck_handle_per_arm_ok)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4 (authQ_valCk ckRespRoBound
  ckRespRoBound_norm ckRespRoBound_stepSt ck_handle_arms_loose_ok ck_handle_arms_tight_ok
  ck_prog_caps_ok ck_rdec_encode_len_le ck_ro_arms_roBound ck_ro_rdec_encode_len_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXArms (prfCkKindHandleC_eq)

section PhaseClosers

set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.constructorNameAsVariable false

/-! ## §1. Guarded `compQFit` + `gsupp` Transfer Across `mapQueryComp` & `AuCkShortDom0` -/

theorem compQFit_mapQueryComp_guarded {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (U : I.Tag → Prop) (A A' : AnsPred I)
    (Q Q' : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (hqLeaf : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag), U g →
      ∀ (e : Expr pqAtomicOps Γ (I.dom g)) (ρ : Env Γ), Q g (e.eval ρ) →
        gsupp I A' (wireEval (fQ g e) ρ) ⊆ gsupp I A (wireEval (.query g e) ρ) ∧
        compQFit A' Q' (fQ g e) ρ) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      QueriesIn U c → ∀ (ρ : Env Γ), compQFit A Q c ρ →
        gsupp I A' (wireEval (mapQueryComp @fQ c) ρ) ⊆ gsupp I A (wireEval c ρ) ∧
        compQFit A' Q' (mapQueryComp @fQ c) ρ := by
  intro Γ t c; induction c with
  | ret _ => intro _ _ _; exact ⟨fun _ h => h, trivial⟩
  | sample _ _ =>
      intro _ _ _
      exact ⟨fun _ h => (gsupp_coins_eq _ _).superset ((gsupp_coins_eq _ _).subset h), trivial⟩
  | query g e => intro hU ρ hq; exact hqLeaf g hU e ρ hq
  | bind c k ihc ihk =>
      intro hU ρ hq
      obtain ⟨gsubC, qfC⟩ := ihc hU.1 ρ hq.1
      refine ⟨fun v hv => ?_, qfC, fun x hx => (ihk hU.2 (.cons x ρ) (hq.2 x (gsubC hx))).2⟩
      obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv
      have hx0 := gsubC hx
      exact (mem_gsupp_bind_iff A _ _ _).mpr ⟨x, hx0, (ihk hU.2 (.cons x ρ) (hq.2 x hx0)).1 hv'⟩
  | ite b c d ihc ihd =>
      intro hU ρ hq; dsimp only [mapQueryComp, compQFit, wireEval] at hq ⊢
      split_ifs at hq ⊢ <;> [exact ihc hU.1 ρ hq; exact ihd hU.2 ρ hq]
  | caseOpt e n s ihn ihs =>
      intro hU ρ hq; dsimp only [mapQueryComp, compQFit, wireEval] at hq ⊢
      rcases hx : e.eval ρ with _ | x <;> simp only [hx] at hq ⊢
      · exact ihn hU.1 ρ hq
      · exact ihs hU.2 (.cons x ρ) hq
  | caseSum e l r ihl ihr =>
      intro hU ρ hq; dsimp only [mapQueryComp, compQFit, wireEval] at hq ⊢
      rcases hx : e.eval ρ with x | y <;> simp only [hx] at hq ⊢
      · exact ihl hU.1 (.cons x ρ) hq
      · exact ihr hU.2 (.cons y ρ) hq
  | iter n e body ihb =>
      intro hU ρ hq
      have hsub : ∀ j ≤ n,
          gsupp I A' (iterM (fun x => wireEval (mapQueryComp @fQ body) (.cons x ρ)) j (e.eval ρ)) ⊆
          gsupp I A (iterM (fun x => wireEval body (.cons x ρ)) j (e.eval ρ)) := by
        intro j; induction j with
        | zero => intro _ y hy; exact (mem_gsupp_pure_iff A).mpr (mem_gsupp_pure hy)
        | succ j ih =>
            intro hjn y hy; rw [iterM_succ_right] at hy ⊢
            obtain ⟨a, ha, hy'⟩ := mem_gsupp_bind hy
            have ha0 := ih (by omega) ha
            exact (mem_gsupp_bind_iff A _ _ _).mpr ⟨a, ha0, (ihb hU (.cons a ρ) (hq j (by omega) a ha0)).1 hy'⟩
      exact ⟨hsub n le_rfl,
        fun j hj a ha => (ihb hU (.cons a ρ) (hq j hj a (hsub j (Nat.le_of_lt hj) ha))).2⟩
  | findM K l p ihp =>
      intro hU ρ hq
      refine ⟨?_, fun x hx => (ihp hU (.cons x ρ) (hq x hx)).2⟩
      suffices ∀ xs, (∀ x ∈ xs, x ∈ (l.eval ρ).take K) →
          gsupp I A' (findML (fun x => wireEval (mapQueryComp @fQ p) (.cons x ρ)) xs) ⊆
          gsupp I A (findML (fun x => wireEval p (.cons x ρ)) xs) from this _ (fun _ h => h)
      intro xs; induction xs with
      | nil => intro _ y hy; exact (mem_gsupp_pure_iff A).mpr (mem_gsupp_pure hy)
      | cons x xs ih =>
          intro hxs y hy; dsimp only [findML] at hy ⊢
          obtain ⟨b, hb, hy'⟩ := mem_gsupp_bind hy
          have hb0 := (ihp hU (.cons x ρ) (hq x (hxs x List.mem_cons_self))).1 hb
          refine (mem_gsupp_bind_iff A _ _ _).mpr ⟨b, hb0, ?_⟩
          cases b
          · exact ih (fun z hz => hxs z (List.mem_cons_of_mem x hz)) hy'
          · exact (mem_gsupp_pure_iff A).mpr (mem_gsupp_pure hy')
  | anyM K l p ihp =>
      intro hU ρ hq
      refine ⟨?_, fun x hx => (ihp hU (.cons x ρ) (hq x hx)).2⟩
      suffices ∀ xs, (∀ x ∈ xs, x ∈ (l.eval ρ).take K) →
          gsupp I A' (anyML (fun x => wireEval (mapQueryComp @fQ p) (.cons x ρ)) xs) ⊆
          gsupp I A (anyML (fun x => wireEval p (.cons x ρ)) xs) from this _ (fun _ h => h)
      intro xs; induction xs with
      | nil => intro _ y hy; exact (mem_gsupp_pure_iff A).mpr (mem_gsupp_pure hy)
      | cons x xs ih =>
          intro hxs y hy; dsimp only [anyML] at hy ⊢
          obtain ⟨b, hb, hy'⟩ := mem_gsupp_bind hy
          have hb0 := (ihp hU (.cons x ρ) (hq x (hxs x List.mem_cons_self))).1 hb
          refine (mem_gsupp_bind_iff A _ _ _).mpr ⟨b, hb0, ?_⟩
          cases b
          · exact ih (fun z hz => hxs z (List.mem_cons_of_mem x hz)) hy'
          · exact (mem_gsupp_pure_iff A).mpr (mem_gsupp_pure hy')
  | mapM K l f ihf =>
      intro hU ρ hq
      refine ⟨?_, fun x hx => (ihf hU (.cons x ρ) (hq x hx)).2⟩
      suffices ∀ xs, (∀ x ∈ xs, x ∈ (l.eval ρ).take K) →
          gsupp I A' (mapML (fun x => wireEval (mapQueryComp @fQ f) (.cons x ρ)) xs) ⊆
          gsupp I A (mapML (fun x => wireEval f (.cons x ρ)) xs) from this _ (fun _ h => h)
      intro xs; induction xs with
      | nil => intro _ y hy; exact (mem_gsupp_pure_iff A).mpr (mem_gsupp_pure hy)
      | cons x xs ih =>
          intro hxs y hy; dsimp only [mapML] at hy ⊢
          obtain ⟨v, hv, hy'⟩ := mem_gsupp_bind hy
          obtain ⟨vs, hvs, hy''⟩ := mem_gsupp_bind hy'
          have hv0 := (ihf hU (.cons x ρ) (hq x (hxs x List.mem_cons_self))).1 hv
          have hvs0 := ih (fun z hz => hxs z (List.mem_cons_of_mem x hz)) hvs
          exact (mem_gsupp_bind_iff A _ _ _).mpr ⟨v, hv0,
            (mem_gsupp_bind_iff A _ _ _).mpr ⟨vs, hvs0,
              (mem_gsupp_pure_iff A).mpr (mem_gsupp_pure hy'')⟩⟩
  | consumeFirstM K l p mk ihp =>
      intro hU ρ hq
      refine ⟨?_, fun x hx => (ihp hU (.cons x ρ) (hq x hx)).2⟩
      suffices ∀ xs, (∀ x ∈ xs, x ∈ (l.eval ρ).take K) →
          gsupp I A' (consumeFirstML (fun x => wireEval (mapQueryComp @fQ p) (.cons x ρ))
            (fun x => mk.eval (.cons x ρ)) xs) ⊆
          gsupp I A (consumeFirstML (fun x => wireEval p (.cons x ρ))
            (fun x => mk.eval (.cons x ρ)) xs) from this _ (fun _ h => h)
      intro xs; induction xs with
      | nil => intro _ y hy; exact (mem_gsupp_pure_iff A).mpr (mem_gsupp_pure hy)
      | cons x xs ih =>
          intro hxs y hy; dsimp only [consumeFirstML] at hy ⊢
          obtain ⟨b, hb, hy'⟩ := mem_gsupp_bind hy
          have hb0 := (ihp hU (.cons x ρ) (hq x (hxs x List.mem_cons_self))).1 hb
          refine (mem_gsupp_bind_iff A _ _ _).mpr ⟨b, hb0, ?_⟩
          cases b
          · obtain ⟨r, hr, hy''⟩ := mem_gsupp_bind hy'
            exact (mem_gsupp_bind_iff A _ _ _).mpr
              ⟨r, ih (fun z hz => hxs z (List.mem_cons_of_mem x hz)) hr,
               (mem_gsupp_pure_iff A).mpr (mem_gsupp_pure hy'')⟩
          · exact (mem_gsupp_pure_iff A).mpr (mem_gsupp_pure hy')
  | foldM K l z f ihf =>
      intro hU ρ hq
      have hsub : ∀ j ≤ K,
          gsupp I A' (foldML (fun x acc => wireEval (mapQueryComp @fQ f) (.cons x (.cons acc ρ)))
            (z.eval ρ) ((l.eval ρ).take j)) ⊆
          gsupp I A (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
            (z.eval ρ) ((l.eval ρ).take j)) := by
        intro j; induction j with
        | zero =>
            intro _ y hy; simp only [List.take_zero, foldML] at hy ⊢
            exact (mem_gsupp_pure_iff A).mpr (mem_gsupp_pure hy)
        | succ j ih =>
            intro hjK y hy
            rcases hget : (l.eval ρ)[j]? with _ | x
            · rw [List.take_add_one, hget, Option.toList, List.append_nil] at hy ⊢; exact ih (by omega) hy
            · rw [List.take_add_one, hget, Option.toList, foldML_append_single] at hy ⊢
              obtain ⟨acc, hacc, hy'⟩ := mem_gsupp_bind hy
              have hacc0 := ih (by omega) hacc
              exact (mem_gsupp_bind_iff A _ _ _).mpr ⟨acc, hacc0,
                (ihf hU (.cons x (.cons acc ρ)) (hq j (by omega) x hget acc hacc0)).1 hy'⟩
      exact ⟨hsub K le_rfl,
        fun j hj x hx acc ha =>
          (ihf hU (.cons x (.cons acc ρ)) (hq j hj x hx acc (hsub j (Nat.le_of_lt hj) ha))).2⟩

private theorem gsupp_wireEval_query_sub {Γ : List (Ty pqAtomicSig)}
    {A₁ A₂ : AnsPred pqAuthPrimIface} (g' : AuthPTag) (e' : Expr pqAtomicOps Γ g'.dom) (ρ' : Env Γ)
    (h : ∀ z, A₁ g' (e'.eval ρ') z → A₂ g' (e'.eval ρ') z) :
    gsupp pqAuthPrimIface A₁ (wireEval (Comp.query (I := pqAuthPrimIface) g' e') ρ') ⊆
      gsupp pqAuthPrimIface A₂ (wireEval (Comp.query (I := pqAuthPrimIface) g' e') ρ') :=
  fun z hz =>
    mem_gsupp_query (I := pqAuthPrimIface) A₂ g' (e'.eval ρ') z
      (h z (gsupp_query_inr_subset (I := pqAuthPrimIface) A₁ g' (e'.eval ρ') hz))

theorem canonAuCk_shortDom_transfer {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (hR : QueriesIn (AuthPTagInRange tightWidths) c)
    (ρ : Env Γ) (hq : compQFit auCkTightRawAns AuCkShortDom0 c ρ) :
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    compQFit
      (fun g x y =>
        ShortAnsAt (wireSpec (kiPrJ w hw0))
          (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧
          nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
            (auAuthPrimCapG authAnsCap) g x y)
      AuCkShortDom0 (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths c)) ρ := by
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  let A_raw : AnsPred pqAuthPrimIface := fun g x y =>
    (layEnc sEnc (authPTagLay g) y).length ≤ pqPrimAnsBudget (pqAuthPrimAnsBridge.toQ g x) ∧
    auCkRawAns g x y
  have hiff : ∀ g x y,
      (ShortAnsAt (wireSpec (kiPrJ w hw0))
          (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧
        nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
          (auAuthPrimCapG authAnsCap) g x y) ↔ A_raw g x y := by
    intro g x y
    have hs := shortAnsAt_wireSec_iff_layEnc (kiPrWS w hw0)
      (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
      (fun _ _ _ => rfl) (fun _ _ => rfl) pqPrimAnsBudget g x y
    exact and_congr hs Iff.rfl
  have hEq : (fun g x y => ShortAnsAt (wireSpec (kiPrJ w hw0))
      (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧
      nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
        (auAuthPrimCapG authAnsCap) g x y) = A_raw :=
    funext fun g => funext fun x => funext fun y => propext (hiff g x y)
  refine hEq.symm ▸ (compQFit_reSampC_iff (pqBaseSampFn w hw0) (pqBaseSampFn_support_eq w hw0)
    A_raw AuCkShortDom0 (canonAuthPrimC tightWidths c) ρ).mpr ?_
  refine (compQFit_mapQueryComp_guarded
    (fun g e => canonAuthPTagQuery tightWidths (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
    (AuthPTagInRange tightWidths) auCkTightRawAns A_raw AuCkShortDom0 AuCkShortDom0
    (fun g hg e ρ' hdom => ⟨?_, ?_⟩) c hR ρ hq).2
  · intro y hy
    have hsub : gsupp pqAuthPrimIface A_raw
        (wireEval (canonAuthPTagQuery tightWidths
          (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e) ρ') ⊆
        gsupp pqAuthPrimIface auCkTightRawAns
        (wireEval (canonAuthPTagQuery tightWidths
          (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e) ρ') := by
      rcases g with pt | ft
      · cases pt <;>
        { dsimp only [canonAuthPTagQuery]
          exact gsupp_wireEval_query_sub _ _ _ fun _ h => h.2 }
      · cases ft with
        | spqrInitSend p c =>
            have hbud : ∀ (x0 : Bytes × Bytes), x0.1.length ≤ 32 ∧ x0.2.length ≤ 32 → ∀ z,
                A_raw (.inr (.spqrInitSend tightWidths.spqrP tightWidths.spqrC)) x0 z →
                auCkTightRawAns (.inr (.spqrInitSend tightWidths.spqrP tightWidths.spqrC)) x0 z := by
              intro x0 ⟨hk, hr⟩ z ⟨hz1, _⟩
              have h14 : (BitCodec.encode (14 : ℕ)).length ≤ 12 := by
                have h1 := encode_nat_len_le 14
                have h2 : Nat.log 2 (14 + 1) < 5 := Nat.log_lt_of_lt_pow (by decide) (by decide)
                omega
              have hqe : (BitCodec.encode (PrimQuery.spqrInitSend x0.1 x0.2)).length ≤ 600 := by
                change (BitCodec.encode (14 : ℕ) ++ BitCodec.encode x0.1 ++
                  BitCodec.encode x0.2).length ≤ 600
                rw [List.length_append, List.length_append, bytes_encode_length, bytes_encode_length]
                omega
              dsimp only [A_raw, authPTagLay, pqAuthPrimCodLay, auCkTightRawAns, nativeAnsAG,
                auCkTightCapG, pqPrimAnsBudget, pqAuthPrimAnsBridge, AuthPTag.enc,
                FirstMsgPTag.enc] at hz1 ⊢
              omega
            dsimp only [canonAuthPTagQuery]
            split_ifs with h
            · obtain ⟨rfl, rfl⟩ := h
              dsimp only
              exact gsupp_wireEval_query_sub _ _ _ (hbud (e.eval ρ') hdom)
            · intro z hz; obtain ⟨z0, hz0, hz1⟩ := mem_gsupp_bind hz
              exact (mem_gsupp_bind_iff auCkTightRawAns _ _ _).mpr
                ⟨z0, gsupp_wireEval_query_sub _ _ _ (hbud (e.eval ρ') hdom) hz0,
                 (mem_gsupp_pure_iff auCkTightRawAns).mpr (mem_gsupp_pure hz1)⟩
        | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ =>
            dsimp only [canonAuthPTagQuery]
            exact gsupp_wireEval_query_sub _ _ _ fun _ h => h.2
        | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ =>
            dsimp only [canonAuthPTagQuery]
            split_ifs
            · subst_vars
              exact gsupp_wireEval_query_sub _ _ _ fun _ h => h.2
            · intro z hz; obtain ⟨z0, hz0, hz1⟩ := mem_gsupp_bind hz
              exact (mem_gsupp_bind_iff auCkTightRawAns _ _ _).mpr
                ⟨z0, gsupp_wireEval_query_sub _ _ _ (fun _ h => h.2) hz0,
                 (mem_gsupp_pure_iff auCkTightRawAns).mpr (mem_gsupp_pure hz1)⟩
    exact canonAuthPTagQuery_gsupp_raw pqAuthPrimAnsBridge tightWidths auCkTightCapG id
      (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e')
      (fun t' e' ρ'' z hz => gsupp_query_inr_subset auCkTightRawAns t' _ hz)
      (fun t' e' ρ'' z hz => mem_gsupp_query auCkTightRawAns t' _ z hz)
      (fun t' => le_of_eq (auCkTightCapG_canon_eq tightWidths t')) g hg e ρ' (hsub hy)
  · rcases g with pt | ft
    · cases pt <;> trivial
    · cases ft with
      | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ => trivial
      | spqrInitSend p c =>
          dsimp only [canonAuthPTagQuery]; split_ifs with h
          · obtain ⟨rfl, rfl⟩ := h; exact hdom
          · exact ⟨hdom, fun _ _ => trivial⟩
      | spqrInitRecv p c =>
          have hev : (widenSpqrRecvDom c tightWidths.spqrRecvC e).eval ρ' = e.eval ρ' := by
            unfold widenSpqrRecvDom; split_ifs with h; · cases h; rfl
            · simp only [Expr.eval, Env.get, widenPBE_eval hg.2]
          dsimp only [canonAuthPTagQuery]; split_ifs with hp
          · subst hp; change AuCkShortDom0 (.inr (.spqrInitRecv _ _)) _; rwa [hev]
          · refine ⟨?_, fun _ _ => trivial⟩; change AuCkShortDom0 (.inr (.spqrInitRecv _ _)) _; rwa [hev]
      | aeadEnc a m c =>
          have hev : (widenAeadDom a m tightWidths.encA tightWidths.encM e).eval ρ' = e.eval ρ' := by
            unfold widenAeadDom; split_ifs with h; · obtain ⟨rfl, rfl⟩ := h; rfl
            · simp only [Expr.eval, Env.get, widenPBE_eval hg.1, widenPBE_eval hg.2.1]
          dsimp only [canonAuthPTagQuery]; split_ifs with hc
          · subst hc; change AuCkShortDom0 (.inr (.aeadEnc _ _ _)) _; rwa [hev]
          · refine ⟨?_, fun _ _ => trivial⟩; change AuCkShortDom0 (.inr (.aeadEnc _ _ _)) _; rwa [hev]
      | aeadDec a c m =>
          have hev : (widenAeadDom a c tightWidths.decA tightWidths.decC e).eval ρ' = e.eval ρ' := by
            unfold widenAeadDom; split_ifs with h; · obtain ⟨rfl, rfl⟩ := h; rfl
            · simp only [Expr.eval, Env.get, widenPBE_eval hg.1, widenPBE_eval hg.2.1]
          dsimp only [canonAuthPTagQuery]; split_ifs with hm
          · subst hm; change AuCkShortDom0 (.inr (.aeadDec _ _ _)) _; rwa [hev]
          · refine ⟨?_, fun _ _ => trivial⟩; change AuCkShortDom0 (.inr (.aeadDec _ _ _)) _; rwa [hev]

/-! ## §2. `wireEval_compRename` & Query-Free `init` Helpers -/

private theorem wireEval_compRename {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ Δ : List (Ty S₀)} {t : Ty S₀}
    (c : Comp O I Γ t) (ξ : ∀ {a}, Var Γ a → Var Δ a) (ρ : Env Γ) (ρ' : Env Δ)
    (hρ : ∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v) :
    wireEval (compRename ξ c) ρ' = wireEval c ρ := by
  induction c generalizing Δ with
  | ret e => simp [compRename, wireEval, exprRename_eval e ξ ρ ρ' hρ]
  | bind c k ihc ihk =>
      simp only [compRename, wireEval, ihc ξ ρ ρ' hρ]; congr 1; ext x
      refine ihk (liftRen ξ) (.cons x ρ) (.cons x ρ') fun v => ?_
      cases v <;> simp [liftRen, Env.get, hρ]
  | ite b c d ihc ihd =>
      simp [compRename, wireEval, exprRename_eval b ξ ρ ρ' hρ, ihc ξ ρ ρ' hρ, ihd ξ ρ ρ' hρ]
  | caseOpt e n s ihn ihs =>
      simp only [compRename, wireEval, exprRename_eval e ξ ρ ρ' hρ]
      cases e.eval ρ with
      | none => exact ihn ξ ρ ρ' hρ
      | some x =>
          refine ihs (liftRen ξ) (.cons x ρ) (.cons x ρ') fun v => ?_
          cases v <;> simp [liftRen, Env.get, hρ]
  | caseSum e l r ihl ihr =>
      simp only [compRename, wireEval, exprRename_eval e ξ ρ ρ' hρ]
      cases e.eval ρ with
      | inl x =>
          refine ihl (liftRen ξ) (.cons x ρ) (.cons x ρ') fun v => ?_
          cases v <;> simp [liftRen, Env.get, hρ]
      | inr y =>
          refine ihr (liftRen ξ) (.cons y ρ) (.cons y ρ') fun v => ?_
          cases v <;> simp [liftRen, Env.get, hρ]
  | sample s e => dsimp [compRename, wireEval]; rw [exprRename_eval e ξ ρ ρ' hρ]
  | query g e => dsimp [compRename, wireEval]; rw [exprRename_eval e ξ ρ ρ' hρ]
  | iter n e body ihb =>
      simp only [compRename, wireEval, exprRename_eval e ξ ρ ρ' hρ]; congr 1; ext x
      refine ihb (liftRen ξ) (.cons x ρ) (.cons x ρ') fun v => ?_
      cases v <;> simp [liftRen, Env.get, hρ]
  | findM K l p ihp =>
      simp only [compRename, wireEval, exprRename_eval l ξ ρ ρ' hρ]; congr 1; ext x
      refine ihp (liftRen ξ) (.cons x ρ) (.cons x ρ') fun v => ?_
      cases v <;> simp [liftRen, Env.get, hρ]
  | anyM K l p ihp =>
      simp only [compRename, wireEval, exprRename_eval l ξ ρ ρ' hρ]; congr 1; ext x
      refine ihp (liftRen ξ) (.cons x ρ) (.cons x ρ') fun v => ?_
      cases v <;> simp [liftRen, Env.get, hρ]
  | mapM K l f ihf =>
      simp only [compRename, wireEval, exprRename_eval l ξ ρ ρ' hρ]; congr 1; ext x
      refine ihf (liftRen ξ) (.cons x ρ) (.cons x ρ') fun v => ?_
      cases v <;> simp [liftRen, Env.get, hρ]
  | consumeFirstM K l p mk ihp =>
      simp only [compRename, wireEval, exprRename_eval l ξ ρ ρ' hρ]; congr 1
      · ext x; refine ihp (liftRen ξ) (.cons x ρ) (.cons x ρ') fun v => ?_
        cases v <;> simp [liftRen, Env.get, hρ]
      · ext x; refine exprRename_eval mk (liftRen ξ) (.cons x ρ) (.cons x ρ') fun v => ?_
        cases v <;> simp [liftRen, Env.get, hρ]
  | foldM K l z f ihf =>
      simp only [compRename, wireEval, exprRename_eval l ξ ρ ρ' hρ, exprRename_eval z ξ ρ ρ' hρ]
      congr 1; ext x acc
      refine ihf (liftRen (liftRen ξ)) (.cons x (.cons acc ρ)) (.cons x (.cons acc ρ')) fun v => ?_
      cases v with
      | zero => rfl
      | succ v => cases v <;> simp [liftRen, Env.get, hρ]

@[expose] def noQueriesB {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T} :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Comp O I Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query _ _ => false
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      noQueriesB c && noQueriesB k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => noQueriesB b

theorem compQFit_of_noQueriesB {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t),
      noQueriesB c = true → ∀ ρ : Env Γ, compQFit A Q c ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .query _ _, h, _ => nomatch h
  | _, _, .bind c k, h, ρ => by
      simp only [noQueriesB, Bool.and_eq_true] at h
      exact ⟨compQFit_of_noQueriesB A Q c h.1 ρ,
        fun x _ => compQFit_of_noQueriesB A Q k h.2 (.cons x ρ)⟩
  | _, _, .ite b c d, h, ρ => by
      simp only [noQueriesB, Bool.and_eq_true] at h; dsimp only [compQFit]
      split_ifs <;> [exact compQFit_of_noQueriesB A Q c h.1 ρ; exact compQFit_of_noQueriesB A Q d h.2 ρ]
  | _, _, .caseOpt e n s, h, ρ => by
      simp only [noQueriesB, Bool.and_eq_true] at h; dsimp only [compQFit]
      rcases e.eval ρ with _ | x
      · exact compQFit_of_noQueriesB A Q n h.1 ρ
      · exact compQFit_of_noQueriesB A Q s h.2 (.cons x ρ)
  | _, _, .caseSum e l r, h, ρ => by
      simp only [noQueriesB, Bool.and_eq_true] at h; dsimp only [compQFit]
      rcases e.eval ρ with x | y
      · exact compQFit_of_noQueriesB A Q l h.1 (.cons x ρ)
      · exact compQFit_of_noQueriesB A Q r h.2 (.cons y ρ)
  | _, _, .iter _ _ b, h, ρ => fun _ _ a _ => compQFit_of_noQueriesB A Q b h (.cons a ρ)
  | _, _, .findM _ _ b, h, ρ | _, _, .anyM _ _ b, h, ρ | _, _, .mapM _ _ b, h, ρ
  | _, _, .consumeFirstM _ _ b _, h, ρ => fun x _ => compQFit_of_noQueriesB A Q b h (.cons x ρ)
  | _, _, .foldM _ _ _ b, h, ρ => fun _ _ x _ acc _ =>
      compQFit_of_noQueriesB A Q b h (.cons x (.cons acc ρ))

theorem compQFit_mono_q {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (A : AnsPred I) {Q Q' : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (hQ : ∀ g x, Q g x → Q' g x) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t) (ρ : Env Γ),
      compQFit A Q c ρ → compQFit A Q' c ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .query g e, ρ, h => hQ g (e.eval ρ) h
  | _, _, .bind c k, ρ, h =>
      ⟨compQFit_mono_q A hQ c ρ h.1, fun x hx => compQFit_mono_q A hQ k (.cons x ρ) (h.2 x hx)⟩
  | _, _, .ite b c d, ρ, h => by
      dsimp only [compQFit] at h ⊢
      split_ifs at h ⊢ <;> [exact compQFit_mono_q A hQ c ρ h; exact compQFit_mono_q A hQ d ρ h]
  | _, _, .caseOpt e n s, ρ, h => by
      dsimp only [compQFit] at h ⊢
      rcases hx : e.eval ρ with _ | x <;> simp only [hx] at h ⊢
      · exact compQFit_mono_q A hQ n ρ h
      · exact compQFit_mono_q A hQ s (.cons x ρ) h
  | _, _, .caseSum e l r, ρ, h => by
      dsimp only [compQFit] at h ⊢
      rcases hx : e.eval ρ with x | y <;> simp only [hx] at h ⊢
      · exact compQFit_mono_q A hQ l (.cons x ρ) h
      · exact compQFit_mono_q A hQ r (.cons y ρ) h
  | _, _, .iter _ _ b, ρ, h => fun j hj a ha => compQFit_mono_q A hQ b (.cons a ρ) (h j hj a ha)
  | _, _, .findM _ _ b, ρ, h | _, _, .anyM _ _ b, ρ, h | _, _, .mapM _ _ b, ρ, h
  | _, _, .consumeFirstM _ _ b _, ρ, h => fun x hx => compQFit_mono_q A hQ b (.cons x ρ) (h x hx)
  | _, _, .foldM _ _ _ b, ρ, h => fun j hj x hx acc ha =>
      compQFit_mono_q A hQ b (.cons x (.cons acc ρ)) (h j hj x hx acc ha)

/-! ## §3. Ready-to-Use Canonical `canonAuCkR` Phase Theorems (`init`, `handle`, `finish`) -/

private theorem noQueriesB_canonAuCk_init (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    noQueriesB (canonAuCkR S b w hw0).init = true := by kernel_rfl

private theorem wireEval_clampPhase1_pair {σ : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface [.prod (PB 32) (PB 32)] (.prod .unit σ))
    (x : Bytes × Bytes) :
    wireEval (clampPhase1 c) (.cons (t := .prod (PB 32) (PB 32)) x .nil) =
      wireEval c (.cons (t := .prod (PB 32) (PB 32)) (clampFixedVal (.prod (PB 32) (PB 32)) x) .nil) := by
  simp only [clampPhase1, needsClamp, Bool.or_self, ↓reduceIte, wireEval]
  rw [pure_bind, clampFixedE_eval]
  exact wireEval_compRename c renClamp1
    (.cons (t := .prod (PB 32) (PB 32)) (clampFixedVal (.prod (PB 32) (PB 32)) x) .nil)
    (.cons (t := .prod (PB 32) (PB 32)) (clampFixedVal (.prod (PB 32) (PB 32)) x)
      (.cons (t := .prod (PB 32) (PB 32)) x .nil))
    fun v => by cases v with | zero => rfl | succ v' => cases v'

private theorem compCapsOK_dispatchAuthQ_elim {M0 H : ℕ} {σ : Ty pqAtomicSig}
    {Γ0 : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    {a1 a2 : Comp pqAtomicOps pqAuthPrimIface (.nat :: σ :: authQueryAtomicTy :: Γ0) out}
    {a3 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat .nat :: σ :: authQueryAtomicTy :: Γ0) out}
    {a4 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat (.prod .nat .nat) :: σ :: authQueryAtomicTy :: Γ0) out}
    {a5 a6 : Comp pqAtomicOps pqAuthPrimIface (authSendQAtomicTy :: σ :: authQueryAtomicTy :: Γ0) out}
    {a7 a8 : Comp pqAtomicOps pqAuthPrimIface (authRecvQAtomicTy :: σ :: authQueryAtomicTy :: Γ0) out}
    {a9 : Comp pqAtomicOps pqAuthPrimIface (PB 192 :: σ :: authQueryAtomicTy :: Γ0) out}
    {a10 : Comp pqAtomicOps pqAuthPrimIface (.prod (PB 32) (PB 32) :: σ :: authQueryAtomicTy :: Γ0) out}
    {a11 : Comp pqAtomicOps pqAuthPrimIface (.unit :: σ :: authQueryAtomicTy :: Γ0) out}
    {a12 : Comp pqAtomicOps pqAuthPrimIface (PB 32 :: σ :: authQueryAtomicTy :: Γ0) out}
    (h : CompCapsOK M0 H (dispatchAuthQ (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)) :
    CompCapsOK M0 H a1 ∧ CompCapsOK M0 H a2 ∧ CompCapsOK M0 H a3 ∧ CompCapsOK M0 H a4 ∧
    CompCapsOK M0 H a5 ∧ CompCapsOK M0 H a6 ∧ CompCapsOK M0 H a7 ∧ CompCapsOK M0 H a8 ∧
    CompCapsOK M0 H a9 ∧ CompCapsOK M0 H a10 ∧ CompCapsOK M0 H a11 ∧ CompCapsOK M0 H a12 := by
  simp only [dispatchAuthQ, CompCapsOK, AuthCkSimBase2.CompCapsOKGen, AuthCkSimBase2.ExprCapsOK, Expr.v0, compCapsOK_rename, true_and] at h
  exact h

private theorem wireEval_caseSum_v1_inl {Γ : List (Ty pqAtomicSig)} {a c d out : Ty pqAtomicSig}
    (l : Comp pqAtomicOps pqAuthPrimIface (a :: d :: .sum a c :: Γ) out)
    (r : Comp pqAtomicOps pqAuthPrimIface (c :: d :: .sum a c :: Γ) out)
    (y : d.denote) (x : a.denote) (ρ : Env Γ) :
    wireEval (.caseSum (.var (.succ .zero)) l r) (.cons y (.cons (Sum.inl x) ρ)) =
      wireEval l (.cons x (.cons y (.cons (Sum.inl x) ρ))) := rfl

private theorem wireEval_caseSum_v1_inr {Γ : List (Ty pqAtomicSig)} {a c d out : Ty pqAtomicSig}
    (l : Comp pqAtomicOps pqAuthPrimIface (a :: d :: .sum a c :: Γ) out)
    (r : Comp pqAtomicOps pqAuthPrimIface (c :: d :: .sum a c :: Γ) out)
    (y : d.denote) (x : c.denote) (ρ : Env Γ) :
    wireEval (.caseSum (.var (.succ .zero)) l r) (.cons y (.cons (Sum.inr x) ρ)) =
      wireEval r (.cons x (.cons y (.cons (Sum.inr x) ρ))) := rfl

private theorem wireEval_caseSum_v0_inl {Γ : List (Ty pqAtomicSig)} {a c out : Ty pqAtomicSig}
    (l : Comp pqAtomicOps pqAuthPrimIface (a :: .sum a c :: Γ) out)
    (r : Comp pqAtomicOps pqAuthPrimIface (c :: .sum a c :: Γ) out)
    (x : a.denote) (ρ : Env Γ) :
    wireEval (.caseSum .v0 l r) (.cons (Sum.inl x) ρ) =
      wireEval l (.cons x (.cons (Sum.inl x) ρ)) := rfl

private theorem wireEval_caseSum_v0_inr {Γ : List (Ty pqAtomicSig)} {a c out : Ty pqAtomicSig}
    (l : Comp pqAtomicOps pqAuthPrimIface (a :: .sum a c :: Γ) out)
    (r : Comp pqAtomicOps pqAuthPrimIface (c :: .sum a c :: Γ) out)
    (x : c.denote) (ρ : Env Γ) :
    wireEval (.caseSum .v0 l r) (.cons (Sum.inr x) ρ) =
      wireEval r (.cons x (.cons (Sum.inr x) ρ)) := rfl

private theorem wireEval_compRename3 {a b c out : Ty pqAtomicSig} {Δ : List (Ty pqAtomicSig)}
    (arm : Comp pqAtomicOps pqAuthPrimIface [a, b, c] out)
    (ξ : ∀ {u}, Var [a, b, c] u → Var Δ u) (ρ' : Env Δ) :
    wireEval (compRename ξ arm) ρ' =
      wireEval arm (.cons (ρ'.get (ξ .zero))
        (.cons (ρ'.get (ξ (.succ .zero))) (.cons (ρ'.get (ξ (.succ (.succ .zero)))) .nil))) :=
  wireEval_compRename arm ξ _ ρ' fun v => by
    cases v with
    | zero => rfl
    | succ v => cases v with
      | zero => rfl
      | succ v => cases v with
        | zero => rfl
        | succ v => nomatch v

private theorem valCk_cast_shp {L1 L2 L3 L4 M0 Mst H Lq : ℕ} (t : Ty pqAtomicSig)
    {s1 s2 : TyCk t} (h : s1 = s2) {v : t.denote}
    (hv : ValCk L1 L2 L3 L4 M0 Mst H Lq t s1 v) :
    ValCk L1 L2 L3 L4 M0 Mst H Lq t s2 v :=
  h ▸ hv

private theorem tyCkStepStB_cast_shp (t : Ty pqAtomicSig) (o : TyCk t) {s1 s2 : TyCk t}
    (h : s1 = s2) (hs : tyCkStepStB t o s2 = true) :
    tyCkStepStB t o s1 = true :=
  h.symm ▸ hs

private theorem gsupp_dispatchAuthQ_step {M0 Mst H L1 L2 L3 L4 Lq : ℕ} {S : Setup}
    {P : (Ty.prod authRT CkStTy).denote → Prop}
    (s : CkStTy.denote) (t : AuthQuery S)
    (hq : ValCk L1 L2 L3 L4 M0 Mst H Lq authQueryAtomicTy (ckQShp S) ((authCodec S).qenc t))
    (a1 a2 : Comp pqAtomicOps pqAuthPrimIface (.nat :: [CkStTy, authQueryAtomicTy]) (.prod authRT CkStTy))
    (a3 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat .nat :: [CkStTy, authQueryAtomicTy]) (.prod authRT CkStTy))
    (a4 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat (.prod .nat .nat) :: [CkStTy, authQueryAtomicTy]) (.prod authRT CkStTy))
    (a5 a6 : Comp pqAtomicOps pqAuthPrimIface (authSendQAtomicTy :: [CkStTy, authQueryAtomicTy]) (.prod authRT CkStTy))
    (a7 a8 : Comp pqAtomicOps pqAuthPrimIface (authRecvQAtomicTy :: [CkStTy, authQueryAtomicTy]) (.prod authRT CkStTy))
    (a9 : Comp pqAtomicOps pqAuthPrimIface (PB 192 :: [CkStTy, authQueryAtomicTy]) (.prod authRT CkStTy))
    (a10 : Comp pqAtomicOps pqAuthPrimIface (.prod (PB 32) (PB 32) :: [CkStTy, authQueryAtomicTy]) (.prod authRT CkStTy))
    (a11 : Comp pqAtomicOps pqAuthPrimIface (.unit :: [CkStTy, authQueryAtomicTy]) (.prod authRT CkStTy))
    (a12 : Comp pqAtomicOps pqAuthPrimIface (PB 32 :: [CkStTy, authQueryAtomicTy]) (.prod authRT CkStTy))
    (c1 : CkArmStepCert (ckQShp S).1 (.cons ckStShp (.cons (ckQShp S) .nil)) a1)
    (c2 : CkArmStepCert (ckQShp S).2.1 (.cons ckStShp (.cons (ckQShp S) .nil)) a2)
    (c3 : CkArmStepCert (ckQShp S).2.2.1 (.cons ckStShp (.cons (ckQShp S) .nil)) a3)
    (c4 : CkArmStepCert (ckQShp S).2.2.2.1 (.cons ckStShp (.cons (ckQShp S) .nil)) a4)
    (c5 : CkArmStepCert (ckQShp S).2.2.2.2.1 (.cons ckStShp (.cons (ckQShp S) .nil)) a5)
    (c6 : CkArmStepCert (ckQShp S).2.2.2.2.2.1 (.cons ckStShp (.cons (ckQShp S) .nil)) a6)
    (c7 : CkArmStepCert (ckQShp S).2.2.2.2.2.2.1 (.cons ckStShp (.cons (ckQShp S) .nil)) a7)
    (c8 : CkArmStepCert (ckQShp S).2.2.2.2.2.2.2.1 (.cons ckStShp (.cons (ckQShp S) .nil)) a8)
    (c9 : CkArmStepCert (ckQShp S).2.2.2.2.2.2.2.2.1 (.cons ckStShp (.cons (ckQShp S) .nil)) a9)
    (c10 : CkArmStepCert (ckQShp S).2.2.2.2.2.2.2.2.2.1 (.cons ckStShp (.cons (ckQShp S) .nil)) a10)
    (c11 : CkArmStepCert (ckQShp S).2.2.2.2.2.2.2.2.2.2.1 (.cons ckStShp (.cons (ckQShp S) .nil)) a11)
    (c12 : CkArmStepCert (ckQShp S).2.2.2.2.2.2.2.2.2.2.2 (.cons ckStShp (.cons (ckQShp S) .nil)) a12)
    (hcD : CompCapsOK M0 H (dispatchAuthQ (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12))
    (hLeaf : ∀ {a : Ty pqAtomicSig} {sa : TyCk a}
      {arm : Comp pqAtomicOps pqAuthPrimIface (a :: [CkStTy, authQueryAtomicTy]) (.prod authRT CkStTy)},
      CkArmStepCert sa (.cons ckStShp (.cons (ckQShp S) .nil)) arm →
      tyCkCapOk a sa = true → CompCapsOK M0 H arm →
      ∀ (x : a.denote), ValCk L1 L2 L3 L4 M0 Mst H Lq a sa x →
      ∀ u ∈ gsupp pqAuthPrimIface auCkRawAns
        (wireEval arm (.cons x (.cons s (.cons (t := authQueryAtomicTy) ((authCodec S).qenc t) .nil)))), P u) :
    ∀ u ∈ gsupp pqAuthPrimIface auCkRawAns
      (wireEval (dispatchAuthQ (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)
        (.cons s (.cons (t := authQueryAtomicTy) ((authCodec S).qenc t) .nil))), P u := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12⟩ := compCapsOK_dispatchAuthQ_elim hcD
  have hcQ := ckQShp_capOk S
  obtain ⟨o1, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨o2, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨o3, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨o4, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨o5, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨o6, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨o7, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨o8, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨o9, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨o10, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨o11, o12⟩ := Bool.and_eq_true_iff.1 hcQ
  intro u hu
  cases t with
  | initPrin i =>
      unfold dispatchAuthQ at hu
      dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc] at hu
      rw [wireEval_caseSum_v1_inl] at hu
      exact hLeaf c1 o1 k1 _ hq u hu
  | corruptIK i =>
      unfold dispatchAuthQ at hu
      dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc] at hu
      rw [wireEval_caseSum_v1_inr, wireEval_caseSum_v0_inl, wireEval_compRename3] at hu
      exact hLeaf c2 o2 k2 _ hq u hu
  | genSPK i j =>
      unfold dispatchAuthQ at hu
      dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc] at hu
      rw [wireEval_caseSum_v1_inr] at hu; iterate 1 rw [wireEval_caseSum_v0_inr] at hu
      rw [wireEval_caseSum_v0_inl, wireEval_compRename3] at hu
      exact hLeaf c3 o3 k3 _ hq u hu
  | genOPK i j o =>
      unfold dispatchAuthQ at hu
      dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc] at hu
      rw [wireEval_caseSum_v1_inr] at hu; iterate 2 rw [wireEval_caseSum_v0_inr] at hu
      rw [wireEval_caseSum_v0_inl, wireEval_compRename3] at hu
      exact hLeaf c4 o4 k4 _ hq u hu
  | sendOPK i s0 bu m0 m1 =>
      unfold dispatchAuthQ at hu
      dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc] at hu
      rw [wireEval_caseSum_v1_inr] at hu; iterate 3 rw [wireEval_caseSum_v0_inr] at hu
      rw [wireEval_caseSum_v0_inl, wireEval_compRename3] at hu
      exact hLeaf c5 o5 k5 _ hq u hu
  | sendNoOPK i s0 bu m0 m1 =>
      unfold dispatchAuthQ at hu
      dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc] at hu
      rw [wireEval_caseSum_v1_inr] at hu; iterate 4 rw [wireEval_caseSum_v0_inr] at hu
      rw [wireEval_caseSum_v0_inl, wireEval_compRename3] at hu
      exact hLeaf c6 o6 k6 _ hq u hu
  | recvOPK i j o msg =>
      unfold dispatchAuthQ at hu
      dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc] at hu
      rw [wireEval_caseSum_v1_inr] at hu; iterate 5 rw [wireEval_caseSum_v0_inr] at hu
      rw [wireEval_caseSum_v0_inl, wireEval_compRename3] at hu
      exact hLeaf c7 o7 k7 _ hq u hu
  | recvNoOPK i j l msg =>
      unfold dispatchAuthQ at hu
      dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc] at hu
      rw [wireEval_caseSum_v1_inr] at hu; iterate 6 rw [wireEval_caseSum_v0_inr] at hu
      rw [wireEval_caseSum_v0_inl, wireEval_compRename3] at hu
      exact hLeaf c8 o8 k8 _ hq u hu
  | roQuery sec =>
      unfold dispatchAuthQ at hu
      dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc] at hu
      rw [wireEval_caseSum_v1_inr] at hu; iterate 7 rw [wireEval_caseSum_v0_inr] at hu
      rw [wireEval_caseSum_v0_inl, wireEval_compRename3] at hu
      exact hLeaf c9 o9 k9 _ hq u hu
  | roRootQuery rk dh =>
      unfold dispatchAuthQ at hu
      dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc] at hu
      rw [wireEval_caseSum_v1_inr] at hu; iterate 8 rw [wireEval_caseSum_v0_inr] at hu
      rw [wireEval_caseSum_v0_inl, wireEval_compRename3] at hu
      exact hLeaf c10 o10 k10 _ hq u hu
  | revealDhSecrets =>
      unfold dispatchAuthQ at hu
      dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc] at hu
      rw [wireEval_caseSum_v1_inr] at hu; iterate 9 rw [wireEval_caseSum_v0_inr] at hu
      rw [wireEval_caseSum_v0_inl, wireEval_compRename3] at hu
      exact hLeaf c11 o11 k11 _ hq u hu
  | registerKey sk =>
      unfold dispatchAuthQ at hu
      dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc] at hu
      rw [wireEval_caseSum_v1_inr] at hu; iterate 10 rw [wireEval_caseSum_v0_inr] at hu
      rw [wireEval_compRename3] at hu
      exact hLeaf c12 o12 k12 _ hq u hu

private theorem gsupp_dispatchAuthQ_ro_step {L1 L2 L3 L4 M0 Mst H Lq : ℕ} {S : Setup}
    {P : (Ty.prod authRT CkStTy).denote → Prop}
    (s : CkStTy.denote) (t : AuthQuery S) (hk1 : authQueryKind t = 1)
    (hq : ValCk L1 L2 L3 L4 M0 Mst H Lq authQueryAtomicTy (ckQShp S) ((authCodec S).qenc t))
    (a1 a2 : Comp pqAtomicOps pqAuthPrimIface (.nat :: [CkStTy, authQueryAtomicTy]) (.prod authRT CkStTy))
    (a3 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat .nat :: [CkStTy, authQueryAtomicTy]) (.prod authRT CkStTy))
    (a4 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat (.prod .nat .nat) :: [CkStTy, authQueryAtomicTy]) (.prod authRT CkStTy))
    (a5 a6 : Comp pqAtomicOps pqAuthPrimIface (authSendQAtomicTy :: [CkStTy, authQueryAtomicTy]) (.prod authRT CkStTy))
    (a7 a8 : Comp pqAtomicOps pqAuthPrimIface (authRecvQAtomicTy :: [CkStTy, authQueryAtomicTy]) (.prod authRT CkStTy))
    (a9 : Comp pqAtomicOps pqAuthPrimIface (PB 192 :: [CkStTy, authQueryAtomicTy]) (.prod authRT CkStTy))
    (a10 : Comp pqAtomicOps pqAuthPrimIface (.prod (PB 32) (PB 32) :: [CkStTy, authQueryAtomicTy]) (.prod authRT CkStTy))
    (a11 : Comp pqAtomicOps pqAuthPrimIface (.unit :: [CkStTy, authQueryAtomicTy]) (.prod authRT CkStTy))
    (a12 : Comp pqAtomicOps pqAuthPrimIface (PB 32 :: [CkStTy, authQueryAtomicTy]) (.prod authRT CkStTy))
    (r9 : ∃ o, evalCompCk 932068 false false
      (.cons (ckQShp S).2.2.2.2.2.2.2.2.1 (.cons ckStShp (.cons (ckQShp S) .nil))) a9 = some o ∧
      tyCkLeB authRT o.1 ckRespRoBound = true)
    (r10 : ∃ o, evalCompCk 932068 false false
      (.cons (ckQShp S).2.2.2.2.2.2.2.2.2.1 (.cons ckStShp (.cons (ckQShp S) .nil))) a10 = some o ∧
      tyCkLeB authRT o.1 ckRespRoBound = true)
    (hcD : CompCapsOK M0 H (dispatchAuthQ (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12))
    (hRoLeaf : ∀ {a : Ty pqAtomicSig} {sa : TyCk a}
      {arm : Comp pqAtomicOps pqAuthPrimIface (a :: [CkStTy, authQueryAtomicTy]) (.prod authRT CkStTy)},
      (∃ o, evalCompCk 932068 false false (.cons sa (.cons ckStShp (.cons (ckQShp S) .nil))) arm = some o ∧
        tyCkLeB authRT o.1 ckRespRoBound = true) →
      tyCkCapOk a sa = true → CompCapsOK M0 H arm →
      ∀ (x : a.denote), ValCk L1 L2 L3 L4 M0 Mst H Lq a sa x →
      ∀ u ∈ gsupp pqAuthPrimIface auCkRawAns
        (wireEval arm (.cons x (.cons s (.cons (t := authQueryAtomicTy) ((authCodec S).qenc t) .nil)))), P u) :
    ∀ u ∈ gsupp pqAuthPrimIface auCkRawAns
      (wireEval (dispatchAuthQ (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)
        (.cons s (.cons (t := authQueryAtomicTy) ((authCodec S).qenc t) .nil))), P u := by
  obtain ⟨_, _, _, _, _, _, _, _, k9, k10, _, _⟩ := compCapsOK_dispatchAuthQ_elim hcD
  have hcQ := ckQShp_capOk S
  obtain ⟨_, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨_, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨_, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨_, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨_, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨_, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨_, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨_, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨o9, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨o10, _⟩ := Bool.and_eq_true_iff.1 hcQ
  intro u hu
  cases t with
  | roQuery sec =>
      unfold dispatchAuthQ at hu
      dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc] at hu
      rw [wireEval_caseSum_v1_inr] at hu; iterate 7 rw [wireEval_caseSum_v0_inr] at hu
      rw [wireEval_caseSum_v0_inl, wireEval_compRename3] at hu
      exact hRoLeaf r9 o9 k9 sec hq u hu
  | roRootQuery rk dh =>
      unfold dispatchAuthQ at hu
      dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc] at hu
      rw [wireEval_caseSum_v1_inr] at hu; iterate 8 rw [wireEval_caseSum_v0_inr] at hu
      rw [wireEval_caseSum_v0_inl, wireEval_compRename3] at hu
      exact hRoLeaf r10 o10 k10 (rk, dh) hq u hu
  | _ => simp [authQueryKind] at hk1

private theorem auCkReach_iff {S : Setup} {b : QueryBudget} {n k : ℕ} {s : CkStTy.denote} :
    AuCkReach S b n k s ↔
      k ≤ b.q_total ∧
      ValCk 0 0 0 0 (ckM0 b)
        (k * (4 + 3 * avlHeightCap (AuthKindFuels.ofBudget S b).K_cap))
        (avlHeightCap (AuthKindFuels.ofBudget S b).K_cap) (n / 9) CkStTy ckStShp s :=
  Iff.rfl

private theorem blen_eval_mono_lq {L1 L2 L3 L4 Lq₁ Lq₂ : ℕ} (h : Lq₁ ≤ Lq₂) (x : BLen) :
    x.eval L1 L2 L3 L4 Lq₁ ≤ x.eval L1 L2 L3 L4 Lq₂ :=
  Nat.add_le_add_left (Nat.mul_le_mul_left x.kq h) _

private theorem ln_eval_mono_lq {M0 Mst H Lq₁ Lq₂ : ℕ} (h : Lq₁ ≤ Lq₂) (l : LN) :
    l.eval M0 Mst H Lq₁ ≤ l.eval M0 Mst H Lq₂ :=
  Nat.add_le_add_left (Nat.mul_le_mul_left l.klq h) _

theorem valCk_mono_lq {L1 L2 L3 L4 M0 Mst H Lq₁ Lq₂ : ℕ} (hLq : Lq₁ ≤ Lq₂)
    (t : Ty pqAtomicSig) (inv : TyCk t) {v : t.denote}
    (hv : ValCk L1 L2 L3 L4 M0 Mst H Lq₁ t inv v) :
    ValCk L1 L2 L3 L4 M0 Mst H Lq₂ t inv v :=
  valCkShift_rel (RB := Eq) (RN := Eq)
    (fun x _ hy => hy ▸ blen_eval_mono_lq hLq x)
    (fun l _ hy => hy ▸ ln_eval_mono_lq hLq l)
    t inv inv (tyCkRel_eq t inv) hv

theorem auCkReach_mono_qcap {S : Setup} {b : QueryBudget} {q₁ q₂ k : ℕ} {s : CkStTy.denote}
    (hq : q₁ ≤ q₂) (h : AuCkReach S b q₁ k s) : AuCkReach S b q₂ k s :=
  ⟨h.1, valCk_mono_lq (Nat.div_le_div_right hq) CkStTy ckStShp h.2⟩

theorem compQFit_true {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (A : AnsPred I) : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps I Γ t) (ρ : Env Γ), compQFit A (fun _ _ => True) c ρ
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => trivial
  | _, _, .bind c k, ρ => ⟨compQFit_true A c ρ, fun x _ => compQFit_true A k (.cons x ρ)⟩
  | _, _, .ite b c d, ρ => by
      dsimp only [compQFit]; split_ifs <;> [exact compQFit_true A c ρ; exact compQFit_true A d ρ]
  | _, _, .caseOpt e n s, ρ => by
      dsimp only [compQFit]
      rcases e.eval ρ with _ | x <;> [exact compQFit_true A n ρ; exact compQFit_true A s (.cons x ρ)]
  | _, _, .caseSum e l r, ρ => by
      dsimp only [compQFit]
      rcases e.eval ρ with x | y <;> [exact compQFit_true A l (.cons x ρ); exact compQFit_true A r (.cons y ρ)]
  | _, _, .iter _ _ body, ρ => fun _ _ a _ => compQFit_true A body (.cons a ρ)
  | _, _, .findM _ _ p, ρ | _, _, .anyM _ _ p, ρ | _, _, .mapM _ _ p, ρ
  | _, _, .consumeFirstM _ _ p _, ρ => fun x _ => compQFit_true A p (.cons x ρ)
  | _, _, .foldM _ _ _ f, ρ => fun _ _ x _ acc _ => compQFit_true A f (.cons x (.cons acc ρ))

private theorem headroom_at_qcap {S : Setup} {b : QueryBudget} {w n q_cap k : ℕ}
    (hs : ParamAuthSide S b w n) (hqn : q_cap ≤ n) (hk : k ≤ b.q_total) :
    let H := avlHeightCap (AuthKindFuels.ofBudget S b).K_cap
    let Mst := k * (4 + 3 * H)
    let Lq := q_cap / 9
    let B_bytes := 4000000 + 8 * Lq
    let B_nat := 4000000 + 8 * ckM0 b + 4 * Mst + 4 * H + 8 * Lq
    WidenRoom w B_bytes ∧
    WidenRoom w (authAnsCap / 9) ∧
    Fits w (opFitsK * w * (16 * (B_bytes / 32 + 6) + 2)) ∧
    Fits w (9 * B_bytes + 513) ∧
    Fits w B_nat ∧
    (∀ m, m ≤ B_nat → Nat.log 2 m < 192) := by
  intro H Mst Lq B_bytes B_nat
  obtain ⟨hWR0, hWA, hOp0, hB0, hN0, hlog192_0⟩ := hs.headroom
  have hLq : Lq ≤ n / 9 := Nat.div_le_div_right hqn
  have hBb : B_bytes ≤ 4000000 + 8 * (n / 9) := by dsimp only [B_bytes]; omega
  have hDb : B_bytes / 32 ≤ (4000000 + 8 * (n / 9)) / 32 := Nat.div_le_div_right hBb
  have hMstLe : Mst ≤ b.q_total * (4 + 3 * H) := Nat.mul_le_mul_right (4 + 3 * H) hk
  have hBn : B_nat ≤ 4000000 + 8 * ckM0 b + 4 * (b.q_total * (4 + 3 * H)) + 4 * H + 8 * (n / 9) := by
    dsimp only [B_nat] at *; omega
  exact ⟨hWR0.mono hBb, hWA,
    fits_mono (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 16 (Nat.add_le_add_right hDb 6)) 2)) hOp0,
    fits_mono (by omega) hB0,
    fits_mono hBn hN0,
    fun m hm => hlog192_0 m (le_trans hm hBn)⟩

attribute [local irreducible] prfCkKindInitC prfCkKindHandleC prfCkKindFinishC AuCkReach
  _root_.SignalPqxdh.Costed.authQenc _root_.SignalPqxdh.Costed.authRdec

theorem canonAuCk_init_qfit_reach {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : ParamAuthSide S b w n) (x : Bytes × Bytes) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    (∀ (A : AnsPred (kiPrJ w hw0)) (Q : ∀ g : AuthPTag, g.dom.denote → Prop),
      compQFit (I := kiPrJ w hw0) A Q (canonAuCkR S b w hw0).init (.cons x .nil)) ∧
    (∀ (q_cap : ℕ), ∀ v ∈ gsupp (kiPrJ w hw0)
        (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
          (auAuthPrimCapG authAnsCap))
        (wireEval (canonAuCkR S b w hw0).init (.cons x .nil)),
      AuCkReach S b q_cap 0 v.2) := by
  intro hw0
  have hnq := noQueriesB_canonAuCk_init S b w hw0
  refine ⟨fun A Q => compQFit_of_noQueriesB A Q _ hnq (.cons x .nil), fun q_cap v hv => ?_⟩
  obtain ⟨_, _, hOp, hB, hN0, hlog192⟩ := headroom_at_qcap hs (Nat.zero_le n) (Nat.zero_le b.q_total)
  obtain ⟨h32, _⟩ := ckM0_bounds hs
  have hcaps := (ck_prog_caps_ok hs).1
  have hfs : ∀ sm u, support (pqBaseSampFn w hw0 sm u) ⊆ support (pqAuthPrimIface.smp.samp sm u) :=
    fun sm u => (pqBaseSampFn_support_eq w hw0 sm u).subset
  have hInR := (redQueriesIn_clampIn1 _ _ (ckH_inRange S b)).init
  have hv0 := gsupp_canonAuthPrimReSamp_subset (pqBaseSampFn w hw0) hfs tightWidths
    (auAuthPrimCapG authAnsCap) (fun t => le_of_eq (auAuthPrimCapG_canon_eq tightWidths authAnsCap t))
    (clampIn1 (prfCk1KeyKindProgH S b)).init hInR (.cons x .nil) hv
  let x' := clampFixedVal (.prod (PB 32) (PB 32)) x
  have hwe : wireEval (clampIn1 (prfCk1KeyKindProgH S b)).init (.cons (t := .prod (PB 32) (PB 32)) x .nil) =
      wireEval (prfCk1KeyKindProgH S b).init (.cons (t := .prod (PB 32) (PB 32)) x' .nil) :=
    wireEval_clampPhase1_pair (prfCk1KeyKindProgH S b).init x
  rw [hwe] at hv0
  obtain ⟨out, heval, hle⟩ := ck_init_raw_eval_ok S b
  have ⟨hxb1, hxb2⟩ := clampFixedVal_bounded (.prod (PB 32) (PB 32)) x
  have hxb1' : x'.1.length ≤ 32 := hxb1
  have hxb2' : x'.2.length ≤ 32 := hxb2
  have hEnv0 : EnvCkShift 0 0 0 0 (ckM0 b)
      (0 * (4 + 3 * avlHeightCap (AuthKindFuels.ofBudget S b).K_cap))
      (avlHeightCap (AuthKindFuels.ofBudget S b).K_cap) (0 / 9) 0
      (.cons (t := .prod (PB 32) (PB 32)) (.const 32, .const 32) .nil)
      (.cons (t := .prod (PB 32) (PB 32)) x' .nil) :=
    ⟨⟨by dsimp only [AuthCkSimBase1.ValCkShift, ValCk, BLen.const, BLen.eval]; omega,
      by dsimp only [AuthCkSimBase1.ValCkShift, ValCk, BLen.const, BLen.eval]; omega⟩, trivial⟩
  have hsnd0 := (evalCompCk_sound le_rfl ansCkBounded_raw (Nat.zero_le _) h32 hs.avlH_le
    hOp hB hN0 hlog192 (prfCk1KeyKindProgH S b).init _ _
    (fun _ => rfl) (Nat.zero_le _) rfl hcaps heval hEnv0).2.2 v hv0
  exact auCkReach_mono_qcap (Nat.zero_le q_cap)
    (auCkReach_iff.mpr ⟨Nat.zero_le _, valCkShift_of_leB CkStTy out.2 ckStShp hle hsnd0.2⟩)

theorem canonAuCk_init_fitsW {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : ParamAuthSide S b w n) (x : Bytes × Bytes)
    (hx : ((ckWire (authGame S)).cIn.encode x).length ≤ authNIO n) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    compFitsW (I := kiPrJ w hw0) w sEnc
      (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
        (auAuthPrimCapG authAnsCap))
      (canonAuCkR S b w hw0).init (.cons x .nil) := by
  intro hw0
  obtain ⟨hWR, hWA, hOp, hB, hN, hlog192⟩ := hs.headroom
  obtain ⟨h32, _⟩ := ckM0_bounds hs
  have hcaps := (ck_prog_caps_ok hs).2.1
  obtain ⟨out, heval, _⟩ := ck_init_clamp_eval_ok S b
  have henc : (BitCodec.encode x.1 ++ BitCodec.encode x.2).length ≤ authNIO n := hx
  rw [List.length_append, bytes_encode_length, bytes_encode_length] at henc
  have hnIO : authNIO n ≤ 1048576 + n := by
    unfold authNIO; exact max_le (by omega) (Nat.le_add_right _ _)
  have hx1 : x.1.length ≤ 1200000 + n / 9 := by omega
  have hx2 : x.2.length ≤ 1200000 + n / 9 := by omega
  have hEnv : EnvCkShift 0 0 0 0 (ckM0 b)
      (b.q_total * (4 + 3 * avlHeightCap (AuthKindFuels.ofBudget S b).K_cap))
      (avlHeightCap (AuthKindFuels.ofBudget S b).K_cap) (n / 9) 0
      (.cons (t := .prod (PB 32) (PB 32)) (⟨1200000, 0, 0, 0, 0, 1⟩, ⟨1200000, 0, 0, 0, 0, 1⟩) .nil)
      (.cons (t := .prod (PB 32) (PB 32)) x .nil) :=
    ⟨⟨by dsimp only [AuthCkSimBase1.ValCkShift, ValCk, BLen.eval]; omega,
      by dsimp only [AuthCkSimBase1.ValCkShift, ValCk, BLen.eval]; omega⟩, trivial⟩
  have ⟨hfw, hqf, _⟩ := evalCompCk_sound le_rfl ansCkBounded_raw (Nat.zero_le _) h32 hs.avlH_le
    hOp hB hN hlog192 (clampIn1 (prfCk1KeyKindProgH S b)).init _ _ (fun _ => rfl) (Nat.zero_le _)
    (by kernel_rfl) hcaps heval hEnv
  have hfs : ∀ sm u, support (pqBaseSampFn w hw0 sm u) ⊆ support (pqAuthPrimIface.smp.samp sm u) :=
    fun sm u => (pqBaseSampFn_support_eq w hw0 sm u).subset
  exact compFitsW_canonAuthPrimReSamp (pqBaseSampFn w hw0) hfs tightWidths
    (auAuthPrimCapG authAnsCap) (fun t => le_of_eq (auAuthPrimCapG_canon_eq tightWidths authAnsCap t))
    hWR (fun t => hWA.mono (Nat.div_le_div_right
      (Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.auPTagCapG_le (Nat.le_of_ble_eq_true rfl) _)))
    (clampIn1 (prfCk1KeyKindProgH S b)).init
    (redQueriesIn_clampIn1 _ _ (ckH_inRange S b)).init (.cons x .nil)
    (compQFit_mono_q auCkRawAns (fun _ _ h => h.1) _ _ hqf) hfw

theorem canonAuCk_handle_ok {S : Setup} {b : QueryBudget} {w n q_cap k : ℕ}
    (hs : ParamAuthSide S b w n) (hqn : q_cap ≤ n) (hk : k < b.q_total)
    {s : CkStTy.denote} (hR : AuCkReach S b q_cap k s)
    (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ q_cap) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let ρ := Env.cons s (.cons ((authCodec S).qenc t) .nil)
    compFitsW (I := kiPrJ w hw0) w sEnc
      (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
        (auAuthPrimCapG authAnsCap))
      (canonAuCkR S b w hw0).handle ρ ∧
    compQFit (I := kiPrJ w hw0)
      (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
        (auAuthPrimCapG authAnsCap))
      (fun _ _ => True)
      (canonAuCkR S b w hw0).handle ρ ∧
    (∀ v ∈ gsupp (kiPrJ w hw0)
        (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
          (auAuthPrimCapG authAnsCap))
        (wireEval (canonAuCkR S b w hw0).handle ρ),
      NoDhSecretsAuth v.1 ∧
      AuCkReach S b q_cap (k + 1) v.2 ∧
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 20000000 ∧
      (authQueryKind t = 1 → (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 3000)) ∧
    (q_cap ≤ 2 ^ 20 →
      compQFit (I := kiPrJ w hw0)
        (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
          (auAuthPrimCapG authAnsCap))
        (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
        (canonAuCkR S b w hw0).handle ρ ∧
      compQFit (I := kiPrJ w hw0)
        (fun g x y =>
          ShortAnsAt (wireSpec (kiPrJ w hw0))
            (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧
            nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
              (auAuthPrimCapG authAnsCap) g x y)
        AuCkShortDom0 (canonAuCkR S b w hw0).handle ρ) := by
  intro hw0; letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec; intro ρ
  let F := AuthKindFuels.ofBudget S b
  let H := avlHeightCap F.K_cap
  let Mst := k * (4 + 3 * H)
  obtain ⟨hWR, hWA, hOp, hB, hN, hlog192⟩ := headroom_at_qcap hs hqn (Nat.le_of_lt hk)
  obtain ⟨h32, _⟩ := ckM0_bounds hs
  have hcaps := (ck_prog_caps_ok hs).2.2.1
  obtain ⟨L1, L2, L3, L4, hLsum, hqVal⟩ := authQ_valCk (Mst := Mst) hs t ht
  have hsVal : ValCk L1 L2 L3 L4 (ckM0 b) Mst H (q_cap / 9) CkStTy ckStShp s :=
    valCk_cast_shp CkStTy ckStShp_norm
      (valCk_weaken_L (L1 := L1) (L2 := L2) (L3 := L3) (L4 := L4) CkStTy ckStShp
        (valCk_cast_shp CkStTy ckStShp_norm.symm (auCkReach_iff.mp hR).2))
  have hEnv : EnvCkShift L1 L2 L3 L4 (ckM0 b) Mst H (q_cap / 9) 0
      (.cons ckStShp (.cons (ckQShp S) .nil)) ρ := ⟨hsVal, hqVal, trivial⟩
  have hEnvCap : envCkCapOk (.cons ckStShp (.cons (ckQShp S) .nil)) = true :=
    Bool.and_eq_true_iff.2 ⟨ckStShp_capOk, Bool.and_eq_true_iff.2 ⟨ckQShp_capOk S, rfl⟩⟩
  have hsomeL := ck_handle_arms_loose_ok S F
  rcases heval : evalCompCk 932068 false false (.cons ckStShp (.cons (ckQShp S) .nil))
    (prfCkKindHandleC S F) with _ | out
  · rw [heval] at hsomeL; nomatch hsomeL
  have ⟨hfw, hqf, _⟩ := evalCompCk_sound le_rfl ansCkBounded_raw hLsum h32 hs.avlH_le
    hOp hB hN hlog192 (prfCk1KeyKindProgH S b).handle _ ρ (fun _ => rfl) (Nat.zero_le _)
    hEnvCap hcaps heval hEnv
  have hfs : ∀ sm u, support (pqBaseSampFn w hw0 sm u) ⊆ support (pqAuthPrimIface.smp.samp sm u) :=
    fun sm u => (pqBaseSampFn_support_eq w hw0 sm u).subset
  have hInR := (ckH_inRange S b).handle
  have hsub := gsupp_canonAuthPrimReSamp_subset (pqBaseSampFn w hw0) hfs tightWidths
    (auAuthPrimCapG authAnsCap) (fun g => le_of_eq (auAuthPrimCapG_canon_eq tightWidths authAnsCap g))
    (prfCk1KeyKindProgH S b).handle hInR ρ
  refine ⟨compFitsW_canonAuthPrimReSamp (pqBaseSampFn w hw0) hfs tightWidths
      (auAuthPrimCapG authAnsCap) (fun g => le_of_eq (auAuthPrimCapG_canon_eq tightWidths authAnsCap g))
      hWR (fun g => hWA.mono (Nat.div_le_div_right
        (Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.auPTagCapG_le (Nat.le_of_ble_eq_true rfl) _)))
      (prfCk1KeyKindProgH S b).handle hInR ρ
      (compQFit_mono_q auCkRawAns (fun _ _ h => h.1) _ _ hqf) hfw,
    compQFit_true _ _ ρ,
    fun v hv => ?_, fun hn20 => ⟨?_, ?_⟩⟩
  · have hv0 := hsub hv
    have hno := canonAuCk_handle_noDhSecrets S b w hw0 _ s ((authCodec S).qenc t) v hv
    -- Per-branch `gsupp` step-state soundness across `dispatchAuthQ` (without joining `L_i` and `Lq`).
    have hLeaf : ∀ {a : Ty pqAtomicSig} {sa : TyCk a}
        {arm : Comp pqAtomicOps pqAuthPrimIface (a :: [CkStTy, (authCodec S).Q]) (.prod authRT CkStTy)},
        CkArmStepCert sa (.cons ckStShp (.cons (ckQShp S) .nil)) arm →
        tyCkCapOk a sa = true → CompCapsOK (ckM0 b) H arm →
        ∀ (x : a.denote), ValCk L1 L2 L3 L4 (ckM0 b) Mst H (q_cap / 9) a sa x →
        ∀ u ∈ gsupp pqAuthPrimIface auCkRawAns (wireEval arm (.cons x ρ)),
          ValCk 0 0 0 0 (ckM0 b) (Mst + (4 + 3 * H)) H (q_cap / 9) authRT ckRespShp u.1 ∧
          ValCk 0 0 0 0 (ckM0 b) ((k + 1) * (4 + 3 * H)) H (q_cap / 9) CkStTy ckStShp u.2 := by
      rintro a sa arm ⟨o, ho, hsr, hss⟩ hca hcapA x hx u hu
      have huShp := (evalCompCk_sound le_rfl ansCkBounded_raw hLsum h32 hs.avlH_le
        hOp hB hN hlog192 arm _ (.cons x ρ) (fun _ => rfl) (Nat.zero_le _)
        (envCkCapOk_cons hca hEnvCap) hcapA ho ⟨hx, hEnv⟩).2.2 u hu
      have hrCk : ValCk 0 0 0 0 (ckM0 b) (Mst + (4 + 3 * H)) H (q_cap / 9) authRT ckRespShp u.1 :=
        valCk_cast_shp authRT ckRespShp_norm
          (valCk_stepSt hLsum authRT o.1 ckRespShp
            (tyCkStepStB_cast_shp authRT o.1 ckRespShp_norm hsr) huShp.1)
      have hsCk0 : ValCk 0 0 0 0 (ckM0 b) (Mst + (4 + 3 * H)) H (q_cap / 9) CkStTy ckStShp u.2 :=
        valCk_cast_shp CkStTy ckStShp_norm
          (valCk_stepSt hLsum CkStTy o.2 ckStShp
            (tyCkStepStB_cast_shp CkStTy o.2 ckStShp_norm hss) huShp.2)
      have hMstEq : Mst + (4 + 3 * H) = (k + 1) * (4 + 3 * H) := by dsimp [Mst]; ring
      exact ⟨hrCk, hMstEq ▸ hsCk0⟩
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := ck_handle_per_arm_ok S F
    have hcaps' : CompCapsOK (ckM0 b) H (prfCkKindHandleC S F) := hcaps
    have hv0' : v ∈ gsupp pqAuthPrimIface auCkRawAns (wireEval (prfCkKindHandleC S F) ρ) := hv0
    rw [prfCkKindHandleC_eq] at hcaps' hv0'
    have ⟨hrCk, hsCk⟩ := gsupp_dispatchAuthQ_step s t hqVal _ _ _ _ _ _ _ _ _ _ _ _
      c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 hcaps' hLeaf v hv0'
    refine ⟨hno, auCkReach_iff.mpr ⟨by omega, hsCk⟩, ck_rdec_encode_len_le t hno hrCk, fun hk1 => ?_⟩
    -- On `authQueryKind t = 1`, `t` is `.roQuery sec` or `.roRootQuery rk dh`.
    have hRoLeaf : ∀ {a : Ty pqAtomicSig} {sa : TyCk a}
        {arm : Comp pqAtomicOps pqAuthPrimIface (a :: [CkStTy, (authCodec S).Q]) (.prod authRT CkStTy)},
        (∃ o, evalCompCk 932068 false false (.cons sa (.cons ckStShp (.cons (ckQShp S) .nil))) arm = some o ∧
          tyCkLeB authRT o.1 ckRespRoBound = true) →
        tyCkCapOk a sa = true → CompCapsOK (ckM0 b) H arm →
        ∀ (x : a.denote), ValCk L1 L2 L3 L4 (ckM0 b) Mst H (q_cap / 9) a sa x →
        ∀ u ∈ gsupp pqAuthPrimIface auCkRawAns (wireEval arm (.cons x ρ)),
          ValCk 0 0 0 0 (ckM0 b) (Mst + (4 + 3 * H)) H (q_cap / 9) authRT ckRespRoBound u.1 := by
      rintro a sa arm ⟨o, ho, hle⟩ hca hcapA x hx u hu
      have hvA := (evalCompCk_sound le_rfl ansCkBounded_raw hLsum h32 hs.avlH_le
        hOp hB hN hlog192 arm _ (.cons x ρ) (fun _ => rfl) (Nat.zero_le _)
        (envCkCapOk_cons hca hEnvCap) hcapA ho ⟨hx, hEnv⟩).2.2 u hu
      exact valCk_cast_shp authRT ckRespRoBound_norm
        (valCk_stepSt hLsum authRT ckRespRoBound ckRespRoBound ckRespRoBound_stepSt
          (valCkShift_of_leB authRT o.1 ckRespRoBound hle hvA.1))
    obtain ⟨hRoB0, hRtB0⟩ := ck_ro_arms_roBound S F
    have hbRo : ValCk 0 0 0 0 (ckM0 b) (Mst + (4 + 3 * H)) H (q_cap / 9) authRT ckRespRoBound v.1 :=
      gsupp_dispatchAuthQ_ro_step s t hk1 hqVal _ _ _ _ _ _ _ _ _ _ _ _
        hRoB0 hRtB0 hcaps' hRoLeaf v hv0'
    exact ck_ro_rdec_encode_len_le t hno hbRo
  · have hLq : q_cap / 9 ≤ 131072 := by omega
    exact compQFit_canonPrimReSamp_authDomShortG tightWidths hw0
      (auAuthPrimCapG authAnsCap) (auAuthPrimCapG authAnsCap)
      (fun g _ => le_of_eq (auAuthPrimCapG_canon_eq tightWidths authAnsCap g))
      (2 ^ 17) (2 ^ 17) (2 ^ 17) (prfCk1KeyKindProgH S b).handle hInR ρ
      (compQFit_mono_q auCkRawAns (fun _ _ h => h.2.1 hLq) _ _ hqf)
  · have hLq : q_cap / 9 ≤ 117000 := by omega
    have hsome := ck_handle_arms_tight_ok S F
    rcases heT : evalCompCk 30000 true false (.cons ckStShp (.cons (ckQShp S) .nil))
      (prfCkKindHandleC S F) with _ | outT
    · rw [heT] at hsome; nomatch hsome
    · have hqfT := (evalCompCk_sound (Nat.le_of_ble_eq_true rfl) ansCkBounded_tight hLsum h32 hs.avlH_le
        hOp hB hN hlog192 (prfCk1KeyKindProgH S b).handle _ ρ (fun _ => rfl) (Nat.zero_le _)
        hEnvCap hcaps heT hEnv).2.1
      exact canonAuCk_shortDom_transfer hw0 (prfCk1KeyKindProgH S b).handle hInR ρ
        (compQFit_mono_q auCkTightRawAns (fun _ _ h => h.2.2 hLq rfl) _ _ hqfT)

theorem canonAuCk_finish_ok {S : Setup} {b : QueryBudget} {w n q_cap k : ℕ}
    (hs : ParamAuthSide S b w n) (hqn : q_cap ≤ n)
    {s : CkStTy.denote} (hR : AuCkReach S b q_cap k s) (c₀ : Bool) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let ρ := Env.cons s (.cons c₀ .nil)
    compFitsW (I := kiPrJ w hw0) w sEnc
      (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
        (auAuthPrimCapG authAnsCap))
      (canonAuCkR S b w hw0).finish ρ ∧
    compQFit (I := kiPrJ w hw0)
      (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
        (auAuthPrimCapG authAnsCap))
      (fun _ _ => True)
      (canonAuCkR S b w hw0).finish ρ ∧
    (q_cap ≤ 2 ^ 20 →
      compQFit (I := kiPrJ w hw0)
        (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
          (auAuthPrimCapG authAnsCap))
        (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
        (canonAuCkR S b w hw0).finish ρ ∧
      compQFit (I := kiPrJ w hw0)
        (fun g x y =>
          ShortAnsAt (wireSpec (kiPrJ w hw0))
            (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧
            nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
              (auAuthPrimCapG authAnsCap) g x y)
        AuCkShortDom0 (canonAuCkR S b w hw0).finish ρ) := by
  intro hw0; letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec; intro ρ
  let H := avlHeightCap (AuthKindFuels.ofBudget S b).K_cap
  let Mst := k * (4 + 3 * H)
  obtain ⟨hWR, hWA, hOp, hB, hN, hlog192⟩ := headroom_at_qcap hs hqn (auCkReach_iff.mp hR).1
  obtain ⟨h32, _⟩ := ckM0_bounds hs
  have hcaps := (ck_prog_caps_ok hs).2.2.2
  have hEnv : EnvCkShift 0 0 0 0 (ckM0 b) Mst H (q_cap / 9) 0
      (.cons ckStShp (.cons (t := .bool) () .nil)) ρ :=
    ⟨(auCkReach_iff.mp hR).2, trivial, trivial⟩
  have hEnvCap : envCkCapOk (.cons ckStShp (.cons (t := .bool) () .nil)) = true :=
    Bool.and_eq_true_iff.2 ⟨ckStShp_capOk, rfl⟩
  have hsomeL := ck_finish_loose_ok S b
  rcases heL : evalCompCk 932068 false false (.cons ckStShp (.cons () .nil))
    (prfCk1KeyKindProgH S b).finish with _ | outL
  · rw [heL] at hsomeL; nomatch hsomeL
  have ⟨hfw, hqf, _⟩ := evalCompCk_sound le_rfl ansCkBounded_raw (Nat.zero_le _) h32 hs.avlH_le
    hOp hB hN hlog192 (prfCk1KeyKindProgH S b).finish _ ρ (fun _ => rfl) (Nat.zero_le _)
    hEnvCap hcaps heL hEnv
  have hfs : ∀ sm u, support (pqBaseSampFn w hw0 sm u) ⊆ support (pqAuthPrimIface.smp.samp sm u) :=
    fun sm u => (pqBaseSampFn_support_eq w hw0 sm u).subset
  have hInR := (ckH_inRange S b).finish
  refine ⟨compFitsW_canonAuthPrimReSamp (pqBaseSampFn w hw0) hfs tightWidths
      (auAuthPrimCapG authAnsCap) (fun g => le_of_eq (auAuthPrimCapG_canon_eq tightWidths authAnsCap g))
      hWR (fun g => hWA.mono (Nat.div_le_div_right
        (Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.auPTagCapG_le (Nat.le_of_ble_eq_true rfl) _)))
      (prfCk1KeyKindProgH S b).finish hInR ρ
      (compQFit_mono_q auCkRawAns (fun _ _ h => h.1) _ _ hqf) hfw,
    compQFit_true _ _ ρ,
    fun hn20 => ⟨?_, ?_⟩⟩
  · have hLq : q_cap / 9 ≤ 131072 := by omega
    exact compQFit_canonPrimReSamp_authDomShortG tightWidths hw0
      (auAuthPrimCapG authAnsCap) (auAuthPrimCapG authAnsCap)
      (fun g _ => le_of_eq (auAuthPrimCapG_canon_eq tightWidths authAnsCap g))
      (2 ^ 17) (2 ^ 17) (2 ^ 17) (prfCk1KeyKindProgH S b).finish hInR ρ
      (compQFit_mono_q auCkRawAns (fun _ _ h => h.2.1 hLq) _ _ hqf)
  · have hLq : q_cap / 9 ≤ 117000 := by omega
    have hsomeT := ck_finish_tight_ok S b
    rcases heT : evalCompCk 30000 true false (.cons ckStShp (.cons () .nil))
      (prfCk1KeyKindProgH S b).finish with _ | outT
    · rw [heT] at hsomeT; nomatch hsomeT
    have hqfT := (evalCompCk_sound (Nat.le_of_ble_eq_true rfl) ansCkBounded_tight (Nat.zero_le _) h32 hs.avlH_le
      hOp hB hN hlog192 (prfCk1KeyKindProgH S b).finish _ ρ (fun _ => rfl) (Nat.zero_le _)
      hEnvCap hcaps heT hEnv).2.1
    exact canonAuCk_shortDom_transfer hw0 (prfCk1KeyKindProgH S b).finish hInR ρ
      (compQFit_mono_q auCkTightRawAns (fun _ _ h => h.2.2 hLq rfl) _ _ hqfT)

end PhaseClosers

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase5
