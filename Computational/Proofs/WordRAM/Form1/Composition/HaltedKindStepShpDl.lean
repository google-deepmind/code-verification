/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`DlArmShp`, `ArmShpIn`, `ArmShpPost`, `gsShpK`, `gsWFW_sat_ghostSt` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp
-- proof-setup: allow-public-import (`drOO`, `liftDrC` in exported helper signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem
-- proof-setup: allow-public-import (`e2eGsTy`, `e2eAcceptE` in exported helper signatures)
public import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppRen
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# Deliver arm shape (`HaltedKindStepShpDl`, `#66` Track B)

Untrusted, proofs only. Proves `dlArmShp : DlArmShp S ℓ Pt MP w hWin cap` for
`haltedDrDlArmC`, together with shared shape helpers reused across the other arm walks:
* `KESuppNF.pair_reassoc` and `pair_armShpIn_reassoc` (reassociating `.pair gsE (.pair shE argE)`);
* `KESuppNF.caseSum` (`qFree`-agnostic `Expr.caseSum` rule);
* `sat_gsShpK_mono`, `sat_e2eDeleteE`, and `sat_e2eAcceptE` (pure value-level shape preservation
  for `e2eDeleteE` and `e2eAcceptE`, shared with `IjArmShp`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpDl

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Setup keyIndSpec)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Comp Env Expr Iface Sig Ty Var atomicE2EOps atomicSig e2eKeyIndTargetIface)
open _root_.CryptoGames.SM (leN maxAccGet maxAccSet maxN otherE pGet pSet posEpoch posIdx posTy)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (eq_of_mem_gsupp_retW)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl wireEval_renameM)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (b64Take48ToB32E e2eEmbed
  honestWireEntryT kemCoinsT kemOnDeliverPostE kemSentEntryT kemTrackT listNthOptB
  stepKemFailDeliverE trE_c trE_e trE_sentB trE_st)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drDlArmC)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eAcceptE e2eDeleteE e2eGsB
  e2eGsChall e2eGsComp e2eGsCorrs e2eGsEpoch e2eGsIdx e2eGsLeaks e2eGsMaxAcc e2eGsMk e2eGsSt
  e2eGsTL e2eGsTrans e2eGsTy e2eGsWin e2eInTransitE e2eRecCt e2eRecPos recvResultAccE
  recvResultRejE smRRecvE)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2ECoinComp liftE2EExpr)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (dlCoreUnlifted e2eDlArgT e2eR1T
  e2eR2T e2eTTop gsAtomicTy haltedDrDlArmC runLiftedDlCore wk5Ren)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (kemOnDeliverPostAtomicE sessHTy)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (lowerKindE
  lowerKindE_pair_nq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (kindSessHShp
  kindUniformShp kindUniformShp_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (lowerKindE_caseSum_nq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (CSuppNF KESuppNF KSuppNF
  env_eta_cons eval_v0_envHd kESuppNF_iff_cSuppNF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr (KESuppNF.letE
  KESuppNF.of_qFree eval_mem_supp_of_qFree mem_supp_of_qFree)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong (KESuppNF.caseOpt
  KESuppNF.pair KSuppNF.caseOpt KSuppNF.ite KSuppNF.ret)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem (drOO)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem (GsWFW ShTrackWF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (ArmShpIn ArmShpPost
  DlArmShp gsShpK gsWFW_sat_ghostSt)

/-! ## §1. Shared `KESuppNF` pair reassociation and `Expr.caseSum` -/

section PairAndCaseSum

private theorem mem_gsupp_bind_of_mem {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {A : AnsPred I} {α β : Type} {oa : OracleComp (unifSpec + wireSpec I) α}
    {f : α → OracleComp (unifSpec + wireSpec I) β} {x : α} {y : β}
    (hx : x ∈ gsupp I A oa) (hy : y ∈ gsupp I A (f x)) : y ∈ gsupp I A (oa >>= f) := by
  simp only [gsupp, Set.mem_ofPred_eq, simulateQ_bind, OptionT.run_bind, Option.elimM] at hx hy ⊢
  exact (mem_support_bind_iff _ _ _).2 ⟨some x, hx, hy⟩

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  {w : ℕ} {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

set_option hygiene false in
local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

set_option hygiene false in
local notation "KT" => modelRawTbl ℓ Pt (keyIndSpec S) MP

/-- Guarded support of `.pair ea eb` is the Cartesian product of the supports of `ea` and `eb`. -/
theorem mem_supp_pair_iff {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (ea : Expr KO Γ a) (eb : Expr KO Γ b) (ρ : Env Γ) (z : (Ty.prod a b).denote) :
    z ∈ gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindE S ℓ MP w hw (.pair ea eb)) ρ) ↔
      z.1 ∈ gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindE S ℓ MP w hw ea) ρ) ∧
      z.2 ∈ gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindE S ℓ MP w hw eb) ρ) := by
  by_cases hq : qFree KT (.pair ea eb) = true
  · obtain ⟨hqa, hqb⟩ := Bool.and_eq_true_iff.1 hq
    constructor
    · intro hz
      rw [mem_supp_of_qFree hq hz]
      exact ⟨eval_mem_supp_of_qFree hqa ρ, eval_mem_supp_of_qFree hqb ρ⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨za, zb⟩ := z
      dsimp only at h1 h2
      rw [mem_supp_of_qFree hqa h1, mem_supp_of_qFree hqb h2]
      exact eval_mem_supp_of_qFree hq ρ
  · rw [lowerKindE_pair_nq S ℓ MP w hw ea eb (Bool.eq_false_iff.2 hq)]
    constructor
    · intro hz
      obtain ⟨xa, hxa, hrest⟩ := mem_gsupp_bind hz
      obtain ⟨xb, hxb, hret⟩ := mem_gsupp_bind hrest
      have hwk : wireEval (lowerKindE S ℓ MP w hw eb).wk1 (.cons xa ρ) =
          wireEval (lowerKindE S ℓ MP w hw eb) ρ :=
        wireEval_renameM (lowerKindE S ℓ MP w hw eb) (fun ⦃_⦄ v => .succ v) ρ (.cons xa ρ)
          fun _ _ => rfl
      rw [hwk] at hxb
      have heq := eq_of_mem_gsupp_retW A hret
      simp only [Expr.eval, Env.get] at heq
      rw [heq]
      exact ⟨hxa, hxb⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨za, zb⟩ := z
      dsimp only at h1 h2
      refine mem_gsupp_bind_of_mem h1 ?_
      have hwk : wireEval (lowerKindE S ℓ MP w hw eb).wk1 (.cons za ρ) =
          wireEval (lowerKindE S ℓ MP w hw eb) ρ :=
        wireEval_renameM (lowerKindE S ℓ MP w hw eb) (fun ⦃_⦄ v => .succ v) ρ (.cons za ρ)
          fun _ _ => rfl
      refine mem_gsupp_bind_of_mem (by rw [hwk]; exact h2) ?_
      simp [wireEval, gsupp, Expr.eval]

/-- Reassociate a support fact on `.pair ea eb` to `.pair ea (.pair eb ec)`. -/
theorem KESuppNF.pair_reassoc {Γ : List (Ty (atomicSig ℓ Pt))} {a b c : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {ea : Expr KO Γ a} {eb : Expr KO Γ b} (ec : Expr KO Γ c)
    {R : Env Γ → (Ty.prod a b).denote → Prop}
    (hab : KESuppNF S ℓ MP w hw A P (.pair ea eb) R) :
    KESuppNF S ℓ MP w hw A P (.pair ea (.pair eb ec)) (fun ρ z => R ρ (z.1, z.2.1)) := by
  intro ρ hP z hz
  obtain ⟨hza, hzbc⟩ := (mem_supp_pair_iff ea (.pair eb ec) ρ z).1 hz
  obtain ⟨hzb, -⟩ := (mem_supp_pair_iff eb ec ρ z.2).1 hzbc
  exact hab ρ hP (z.1, z.2.1) ((mem_supp_pair_iff ea eb ρ (z.1, z.2.1)).2 ⟨hza, hzb⟩)

/-- Reassociate `ArmShpIn` from `.pair gsE shE` to `.pair gsE (.pair shE argE)`. -/
theorem pair_armShpIn_reassoc {k : ℕ} {Γ : List (Ty (atomicSig ℓ Pt))}
    {c : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {gsE : Expr KO Γ (gsAtomicTy ℓ Pt)} {shE : Expr KO Γ (sessHTy ℓ Pt)}
    (argE : Expr KO Γ c)
    (hin : KESuppNF S ℓ MP w hw A P (.pair gsE shE) (fun _ x => ArmShpIn ℓ k x.1 x.2)) :
    KESuppNF S ℓ MP w hw A P (.pair gsE (.pair shE argE))
      (fun _ z => ArmShpIn ℓ k z.1 z.2.1) :=
  KESuppNF.pair_reassoc argE hin

/-- **`Expr.caseSum`** (`qFree`-agnostic). -/
theorem KESuppNF.caseSum {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {ee : Expr KO Γ (.sum a b)} {el : Expr KO (a :: Γ) t}
    {er : Expr KO (b :: Γ) t} {Re : Env Γ → (a.denote ⊕ b.denote) → Prop}
    {R : Env Γ → t.denote → Prop}
    (he : KESuppNF S ℓ MP w hw A P ee Re)
    (hl : KESuppNF S ℓ MP w hw A (fun ρ' => P (envTl ρ') ∧ Re (envTl ρ') (.inl (envHd ρ'))) el
      (fun ρ' y => R (envTl ρ') y))
    (hr : KESuppNF S ℓ MP w hw A (fun ρ' => P (envTl ρ') ∧ Re (envTl ρ') (.inr (envHd ρ'))) er
      (fun ρ' y => R (envTl ρ') y)) :
    KESuppNF S ℓ MP w hw A P (.caseSum ee el er) R := by
  by_cases hq : qFree KT (.caseSum ee el er) = true
  · intro ρ hP y hy
    obtain ⟨hqel, hqr⟩ := Bool.and_eq_true_iff.1 hq
    obtain ⟨hqe, hql⟩ := Bool.and_eq_true_iff.1 hqel
    rw [mem_supp_of_qFree hq hy]
    have hRe := he ρ hP _ (eval_mem_supp_of_qFree hqe ρ)
    rcases hee : ee.eval ρ with x | x
    · rw [hee] at hRe
      have hev : (Expr.caseSum ee el er).eval ρ = el.eval (.cons x ρ) := by
        simp only [Expr.eval, hee]
      rw [hev]
      exact hl (.cons x ρ) ⟨hP, hRe⟩ _ (eval_mem_supp_of_qFree hql _)
    · rw [hee] at hRe
      have hev : (Expr.caseSum ee el er).eval ρ = er.eval (.cons x ρ) := by
        simp only [Expr.eval, hee]
      rw [hev]
      exact hr (.cons x ρ) ⟨hP, hRe⟩ _ (eval_mem_supp_of_qFree hqr _)
  · refine kESuppNF_iff_cSuppNF.2 ?_
    rw [lowerKindE_caseSum_nq S ℓ MP w hw ee el er (Bool.eq_false_iff.2 hq)]
    refine CSuppNF.bind (kESuppNF_iff_cSuppNF.1 he) (CSuppNF.caseSum ?_ ?_)
    · refine (kESuppNF_iff_cSuppNF.1 hl).wkUnder.conseq (fun ρ'' hp => ⟨hp.1.1, ?_⟩)
        fun _ _ _ h => h
      have h2 := hp.2
      rw [eval_v0_envHd] at h2
      exact h2 ▸ hp.1.2
    · refine (kESuppNF_iff_cSuppNF.1 hr).wkUnder.conseq (fun ρ'' hp => ⟨hp.1.1, ?_⟩)
        fun _ _ _ h => h
      have h2 := hp.2
      rw [eval_v0_envHd] at h2
      exact h2 ▸ hp.1.2

end PairAndCaseSum

/-! ## §2. Shared `gsShpK`, `e2eDeleteE`, and `e2eAcceptE` shape lemmas -/

section GsBookkeepingShp

/-- Monotonicity of `gsShpK` in the step bound `k`. -/
theorem sat_gsShpK_mono {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {gs : (gsAtomicTy ℓ Pt).denote}
    (h : Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k₁) gs) :
    Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k₂) gs :=
  sat_mono (aEnc ℓ Pt) _ _ _ gs
    (kindUniformShp_le le_rfl le_rfl hk (Nat.add_le_add_right hk (2 ^ 32)) _) h

private theorem foldr_filter_len_and_mem {α : Type} (p : α → List α → Bool) :
    ∀ ys : List α,
      (ys.foldr (fun x acc => if p x acc = true then x :: acc else acc) []).length ≤ ys.length ∧
      ∀ z ∈ ys.foldr (fun x acc => if p x acc = true then x :: acc else acc) [], z ∈ ys
  | [] => ⟨le_rfl, fun _ h => nomatch h⟩
  | x :: ys => by
    obtain ⟨ihL, ihM⟩ := foldr_filter_len_and_mem p ys
    dsimp only [List.foldr]
    split_ifs
    · refine ⟨Nat.succ_le_succ ihL, fun z hz => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (ihM z hz)
    · exact ⟨ihL.trans (Nat.le_succ _), fun z hz => List.mem_cons_of_mem x (ihM z hz)⟩

private theorem sat_list_foldr_filter {S₀ : Sig} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {t : Ty S₀} {k : ℕ} {sh : Shp t} {xs : List t.denote}
    (hxs : Sat enc (.list t) (k, sh) xs) (q : ℕ) (p : t.denote → List t.denote → Bool) :
    Sat enc (.list t) (k, sh)
      ((xs.take q).foldr (fun x acc => if p x acc = true then x :: acc else acc) []) := by
  obtain ⟨hL, hM⟩ := foldr_filter_len_and_mem p (xs.take q)
  exact ⟨hL.trans ((List.length_take_le' q xs).trans hxs.1),
    fun z hz => hxs.2 z (List.mem_of_mem_take (hM z hz))⟩

private theorem env_get_zero {S₀ : Sig} {Γ : List (Ty S₀)} {t : Ty S₀}
    (x : t.denote) (ρ : Env Γ) : (Env.cons x ρ).get .zero = x := rfl

private theorem env_get_succ {S₀ : Sig} {Γ : List (Ty S₀)} {t u : Ty S₀}
    (x : u.denote) (ρ : Env Γ) (v : Var Γ t) : (Env.cons x ρ).get (.succ v) = ρ.get v := rfl

private theorem eval_lift_letE_pair {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {a b c : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    (ea : Expr (drOO ℓ MP) Γ a) (eb : Expr (drOO ℓ MP) Γ b)
    (body : Expr (drOO ℓ MP) (.prod a b :: Γ) c) (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    (liftE2EExpr (Pt := Pt) (.letE (.pair ea eb) body)).eval ρ =
      (liftE2EExpr (Pt := Pt) body).eval
        (.cons (t := liftTy (Pt := Pt) (.prod a b))
          ((liftE2EExpr (Pt := Pt) ea).eval ρ, (liftE2EExpr (Pt := Pt) eb).eval ρ) ρ) := rfl

/-- `e2eDeleteE` preserves `Sat (gsShpK ℓ Pt k)` at the same step bound `k`. -/
theorem sat_e2eDeleteE {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
    {k : ℕ} (q : ℕ) {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (sE : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ))
    (posE : Expr (drOO ℓ MP) Γ posTy)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hgs0 : Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) ((liftE2EExpr (Pt := Pt) sE).eval ρ)) :
    Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k)
      ((liftE2EExpr (Pt := Pt) (e2eDeleteE q sE posE)).eval ρ) := by
  unfold e2eDeleteE
  rw [eval_lift_letE_pair]
  generalize (liftE2EExpr (Pt := Pt) sE).eval ρ = s0 at hgs0 ⊢
  generalize (liftE2EExpr (Pt := Pt) posE).eval ρ = pos0
  dsimp only [e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL,
    e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
    liftE2EExpr, Expr.eval, Expr.v0, Expr.v1, Expr.v2, liftVar, Env.get]
  exact ⟨hgs0.1, hgs0.2.1, hgs0.2.2.1, hgs0.2.2.2.1, hgs0.2.2.2.2.1, hgs0.2.2.2.2.2.1,
    sat_list_foldr_filter hgs0.2.2.2.2.2.2.1 q _,
    sat_list_foldr_filter hgs0.2.2.2.2.2.2.2.1 q _,
    sat_list_foldr_filter hgs0.2.2.2.2.2.2.2.2.1 q _,
    hgs0.2.2.2.2.2.2.2.2.2.1, hgs0.2.2.2.2.2.2.2.2.2.2.1, hgs0.2.2.2.2.2.2.2.2.2.2.2⟩

/-- `e2eAcceptE` maps `Sat (gsShpK ℓ Pt k)` on `sE`, bounded position `(pEpoch, pIdx)`, and
`GsWFW (k + 1)` on the output game state to `Sat (gsShpK ℓ Pt (k + 1))`. -/
theorem sat_e2eAcceptE {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
    {k : ℕ} (hk : k + 1 ≤ 2 ^ 144) (q : ℕ)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (sE : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ))
    (pE : Expr (drOO ℓ MP) Γ .bool)
    (stE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.GhostStT)
    (posE : Expr (drOO ℓ MP) Γ posTy)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hgs0 : Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) ((liftE2EExpr (Pt := Pt) sE).eval ρ))
    (hposEp : ((liftE2EExpr (Pt := Pt) posE).eval ρ).2.1 ≤ (k + 1) + 2 ^ 32)
    (hposIdx : ((liftE2EExpr (Pt := Pt) posE).eval ρ).2.2 ≤ (k + 1) + 2 ^ 32)
    (hWFW : GsWFW (k + 1) ((liftE2EExpr (Pt := Pt) (e2eAcceptE q sE pE stE posE)).eval ρ)) :
    Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1))
      ((liftE2EExpr (Pt := Pt) (e2eAcceptE q sE pE stE posE)).eval ρ) := by
  have hs1 : Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1))
      ((liftE2EExpr (Pt := Pt) (e2eDeleteE q sE posE)).eval ρ) :=
    sat_gsShpK_mono (Nat.le_succ k) (sat_e2eDeleteE q sE posE ρ hgs0)
  have hp2 : (liftE2EExpr (Pt := Pt) (.pair pE (.pair stE posE))).eval ρ =
      ((liftE2EExpr (Pt := Pt) pE).eval ρ,
       ((liftE2EExpr (Pt := Pt) stE).eval ρ, (liftE2EExpr (Pt := Pt) posE).eval ρ)) := rfl
  unfold e2eAcceptE at hWFW ⊢
  rw [eval_lift_letE_pair, hp2] at hWFW ⊢
  generalize (liftE2EExpr (Pt := Pt) (e2eDeleteE q sE posE)).eval ρ = s1 at hs1 hWFW ⊢
  generalize (liftE2EExpr (Pt := Pt) pE).eval ρ = p0 at hWFW ⊢
  generalize (liftE2EExpr (Pt := Pt) stE).eval ρ = st0 at hWFW ⊢
  generalize (liftE2EExpr (Pt := Pt) posE).eval ρ = pos0 at hposEp hposIdx hWFW ⊢
  obtain ⟨-, hb, hwin, ⟨hepA, hepB⟩, hidx, htL, htrans, hchall, hcomp, ⟨hmaA, hmaB⟩,
    hleaks, hcorrs⟩ := hs1
  change s1.2.2.2.1.1 ≤ (k + 1) + 2 ^ 32 at hepA
  change s1.2.2.2.1.2 ≤ (k + 1) + 2 ^ 32 at hepB
  change ∀ t, s1.2.2.2.2.2.2.2.2.2.1.1 t ≤ (k + 1) + 2 ^ 32 at hmaA
  change ∀ t, s1.2.2.2.2.2.2.2.2.2.1.2 t ≤ (k + 1) + 2 ^ 32 at hmaB
  refine ⟨⟨gsWFW_sat_ghostSt hk hWFW.1, gsWFW_sat_ghostSt hk hWFW.2⟩, ?_⟩
  dsimp only [e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL,
    e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
    maxAccSet, maxAccGet, pSet, pGet, posEpoch, posIdx, maxN, leN,
    liftE2EExpr, liftCtx, liftTy, Expr.eval, Expr.v0, Expr.v1, Expr.v2, liftVar,
    env_get_zero, env_get_succ]
  refine ⟨hb, hwin, ?_, hidx, htL, htrans, hchall, hcomp, ?_, hleaks, hcorrs⟩
  · cases p0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> refine ⟨?_, ?_⟩ <;>
      change _ ≤ (k + 1) + 2 ^ 32 <;> (try split_ifs) <;> omega
  · cases p0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> refine ⟨fun t => ?_, fun t => ?_⟩
    · change _ ≤ (k + 1) + 2 ^ 32
      dsimp only
      have := hmaA t; have := hmaA pos0.2.1; split_ifs <;> omega
    · exact hmaB t
    · exact hmaA t
    · change _ ≤ (k + 1) + 2 ^ 32
      dsimp only
      have := hmaB t; have := hmaB pos0.2.1; split_ifs <;> omega

end GsBookkeepingShp

/-! ## §3. Tracker deliver tail (`kemOnDeliverPostAtomicE`) -/

section TrackerDeliver

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  {w : ℕ} {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

set_option hygiene false in
local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

private theorem kT {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (c : Comp KO (e2eKeyIndTargetIface S ℓ Pt) Γ t) :
    KSuppNF S ℓ MP w hw A P c (fun _ _ => True) := fun _ _ _ _ => trivial

private theorem kET {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr KO Γ t) : KESuppNF S ℓ MP w hw A P e (fun _ _ => True) := fun _ _ _ _ => trivial

/-- Type of the `(sentB, (sendCtr, cand))` tail of `kemTrackT ℓ Pt`. -/
abbrev KemTailTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (.list (kemSentEntryT ℓ Pt))
    (.prod (.prod (.tbl .nat) (.tbl .nat))
      (.opt (.prod (_root_.ReductionDsl.BV512 (ℓ := ℓ) (Pt := Pt))
        (_root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt)))))

/-- `kindUniformShp` on the `(sentB, (sendCtr, cand))` tail of a tracker `tr` at step `k`. -/
@[expose] def KemTailShp (ℓ k : ℕ) {Pt : Type} [BitCodec Pt]
    (tr : (kemTrackT ℓ Pt).denote) : Prop :=
  Sat (aEnc ℓ Pt) (KemTailTy ℓ Pt)
    (kindUniformShp (2 * ℓ + 130000) (18 * ℓ + 2 ^ 21) k (k + 2 ^ 32) (KemTailTy ℓ Pt))
    tr.2.2.2

theorem kemTailShp_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {tr : (kemTrackT ℓ Pt).denote}
    (h : KemTailShp ℓ k₁ tr) : KemTailShp ℓ k₂ tr :=
  sat_mono (aEnc ℓ Pt) (KemTailTy ℓ Pt) _ _ tr.2.2.2
    (kindUniformShp_le le_rfl le_rfl hk (Nat.add_le_add_right hk (2 ^ 32)) _) h

private theorem sat_u64_kem (x : BitVec 64) :
    Sat (aEnc ℓ Pt) (_root_.ReductionDsl.U64 (ℓ := ℓ) (Pt := Pt))
      (2 * ℓ + 130000, 18 * ℓ + 2 ^ 21) x :=
  ⟨by show 1 ≤ 2 * ℓ + 130000; omega,
   by change (BitCodec.encode x).length ≤ 18 * ℓ + 2 ^ 21; rw [encode_bv_length]; omega⟩

private theorem sat_bv256_kem (x : BitVec 256) :
    Sat (aEnc ℓ Pt) (_root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt))
      (2 * ℓ + 130000, 18 * ℓ + 2 ^ 21) x :=
  ⟨by show 1 ≤ 2 * ℓ + 130000; omega,
   by change (BitCodec.encode x).length ≤ 18 * ℓ + 2 ^ 21; rw [encode_bv_length]; omega⟩

private theorem sat_bv512_kem (x : BitVec 512) :
    Sat (aEnc ℓ Pt) (_root_.ReductionDsl.BV512 (ℓ := ℓ) (Pt := Pt))
      (2 * ℓ + 130000, 18 * ℓ + 2 ^ 21) x :=
  ⟨by show 2 ≤ 2 * ℓ + 130000; omega,
   by change (BitCodec.encode x).length ≤ 18 * ℓ + 2 ^ 21; rw [encode_bv_length]; omega⟩

private theorem sat_kemCoins_any (c : (kemCoinsT ℓ Pt).denote) :
    Sat (aEnc ℓ Pt) (kemCoinsT ℓ Pt)
      (kindUniformShp (2 * ℓ + 130000) (18 * ℓ + 2 ^ 21) 0 0 (kemCoinsT ℓ Pt)) c := by
  rcases c with ⟨⟩ | (s | ⟨s, r⟩)
  · exact trivial
  · exact sat_bv512_kem s
  · exact ⟨sat_bv512_kem s, sat_bv256_kem r⟩

private theorem sat_v1_of_len_le17 (bs : Bytes) (h : bs.length ≤ 2 ^ 17) :
    Sat (aEnc ℓ Pt) (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32)
      (2 * ℓ + 130000, 18 * ℓ + 2 ^ 21) bs :=
  ⟨by show (bs.length + 32 - 1) / 32 ≤ 2 * ℓ + 130000; omega,
   by show (aEnc ℓ Pt (.bytes 32) bs).length ≤ 18 * ℓ + 2 ^ 21; rw [aEnc_bytes_length]; omega⟩

private theorem sat_honestWire_of_len (bs : Bytes) (h : bs.length ≤ 2 * ℓ + 130000) :
    Sat (aEnc ℓ Pt) (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32)
      (2 * ℓ + 130000, 9 * (2 * ℓ + 130000) + 1) bs :=
  ⟨by show (bs.length + 32 - 1) / 32 ≤ 2 * ℓ + 130000; omega,
   by show (aEnc ℓ Pt (.bytes 32) bs).length ≤ 9 * (2 * ℓ + 130000) + 1
      rw [aEnc_bytes_length]; omega⟩

/-- Combine `KemTailShp ℓ (k + 1)`, bounded `honestWires` length, and `ShTrackWF ℓ` into
`Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ (k + 1))`. -/
theorem sat_kindSessHShp_of_tail_and_wf {k : ℕ} {tr : (kemTrackT ℓ Pt).denote}
    {hwL : List (honestWireEntryT ℓ Pt).denote}
    (htail : KemTailShp ℓ (k + 1) tr) (hhwLen : hwL.length ≤ k + 1)
    (hwf : ShTrackWF ℓ (tr, hwL)) :
    Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ (k + 1)) (tr, hwL) :=
  ⟨⟨sat_u64_kem tr.1,
    sat_mono (aEnc ℓ Pt) (kemCoinsT ℓ Pt) _ _ tr.2.1
      (kindUniformShp_le le_rfl le_rfl (Nat.zero_le _) (Nat.zero_le _) _)
      (sat_kemCoins_any tr.2.1),
    ⟨sat_v1_of_len_le17 tr.2.2.1.1 hwf.1.1, sat_v1_of_len_le17 tr.2.2.1.2 hwf.1.2⟩,
    htail⟩,
   ⟨hhwLen, fun e he => ⟨sat_honestWire_of_len e.1 (hwf.2 e he), trivial⟩⟩⟩

/-- `stepKemFailDeliverE` preserves `KemTailShp ℓ k` (since `rest2 = tr.2.2.2` is untouched). -/
private theorem stepKemFailDeliver_tailShp (L k : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (trE : Expr KO Γ (kemTrackT ℓ Pt)) (qBE : Expr KO Γ .bool)
    (jE : Expr KO Γ .nat) (htr : KESuppNF S ℓ MP w hw A P trE (fun _ tr => KemTailShp ℓ k tr)) :
    KESuppNF S ℓ MP w hw A P
      (stepKemFailDeliverE (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) L trE qBE jE)
      (fun _ tr' => KemTailShp ℓ k tr') := by
  unfold stepKemFailDeliverE
  refine KESuppNF.letE
    (Ra := fun _ (x : (Ty.prod (kemTrackT ℓ Pt) (.prod .bool .nat)).denote) => KemTailShp ℓ k x.1)
    (KESuppNF.pair htr (kET _) fun _ _ _ _ h _ => h) ?_
  refine KESuppNF.caseOpt (Re := fun _ _ => True) (kET _) ?_ ?_
  · refine KESuppNF.of_qFree rfl fun ρ hp => ?_
    rw [env_eta_cons ρ]
    exact hp.1.2
  · refine KESuppNF.caseOpt (Re := fun _ _ => True) (kET _) ?_ ?_
    · refine KESuppNF.of_qFree rfl fun ρ hp => ?_
      rw [env_eta_cons ρ, env_eta_cons (envTl ρ)]
      exact hp.1.1.2
    · refine KESuppNF.of_qFree rfl fun ρ hp => ?_
      rw [env_eta_cons ρ, env_eta_cons (envTl ρ), env_eta_cons (envTl (envTl ρ))]
      exact hp.1.1.2

/-- `kemOnDeliverPostAtomicE` preserves `KemTailShp ℓ k`. -/
theorem kemOnDeliverPost_tailShp (L k : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (qBE : Expr KO Γ .bool) (jOptE : Expr KO Γ (.opt .nat))
    (rrOptE : Expr KO Γ (.opt (_root_.ReductionDsl.recvResultT (ℓ := ℓ) (Pt := Pt))))
    (trE : Expr KO Γ (kemTrackT ℓ Pt))
    (htr : KESuppNF S ℓ MP w hw A P trE (fun _ tr => KemTailShp ℓ k tr)) :
    KESuppNF S ℓ MP w hw A P
      (kemOnDeliverPostAtomicE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) L qBE jOptE rrOptE trE)
      (fun _ tr' => KemTailShp ℓ k tr') := by
  unfold kemOnDeliverPostAtomicE kemOnDeliverPostE
  refine KESuppNF.letE
    (Ra := fun _ (x : (Ty.prod .bool (.prod (.opt .nat)
      (.prod (.opt (_root_.ReductionDsl.recvResultT (ℓ := ℓ) (Pt := Pt)))
        (kemTrackT ℓ Pt)))).denote) => KemTailShp ℓ k x.2.2.2)
    (KESuppNF.pair (Ra := fun _ _ => True)
      (Rb := fun _ (y : (Ty.prod (.opt .nat)
        (.prod (.opt (_root_.ReductionDsl.recvResultT (ℓ := ℓ) (Pt := Pt)))
          (kemTrackT ℓ Pt))).denote) => KemTailShp ℓ k y.2.2)
      (kET _)
      (KESuppNF.pair (Ra := fun _ _ => True)
        (Rb := fun _ (z : (Ty.prod (.opt (_root_.ReductionDsl.recvResultT (ℓ := ℓ) (Pt := Pt)))
          (kemTrackT ℓ Pt)).denote) => KemTailShp ℓ k z.2)
        (kET _)
        (KESuppNF.pair (Ra := fun _ _ => True) (Rb := fun _ tr => KemTailShp ℓ k tr)
          (kET _) htr fun _ _ _ _ _ h => h)
        fun _ _ _ _ _ h => h)
      fun _ _ _ _ _ h => h) ?_
  refine KESuppNF.caseOpt (Re := fun _ _ => True) (kET _) ?_ ?_
  · refine KESuppNF.of_qFree rfl fun ρ hp => ?_
    rw [env_eta_cons ρ]
    exact hp.1.2
  · refine KESuppNF.caseSum (Re := fun _ _ => True) (kET _) ?_ ?_
    · refine KESuppNF.of_qFree rfl fun ρ hp => ?_
      rw [env_eta_cons ρ, env_eta_cons (envTl ρ), env_eta_cons (envTl (envTl ρ))]
      exact hp.1.1.2
    · refine KESuppNF.caseOpt (Re := fun _ _ => True) (kET _) ?_ ?_
      · refine KESuppNF.of_qFree rfl fun ρ hp => ?_
        rw [env_eta_cons ρ, env_eta_cons (envTl ρ), env_eta_cons (envTl (envTl ρ))]
        exact hp.1.1.1.2
      · refine stepKemFailDeliver_tailShp L k _ _ _ (KESuppNF.of_qFree rfl fun ρ hp => ?_)
        rw [env_eta_cons ρ, env_eta_cons (envTl ρ), env_eta_cons (envTl (envTl ρ)),
          env_eta_cons (envTl (envTl (envTl ρ)))]
        exact hp.1.1.1.2

end TrackerDeliver

/-! ## §4. Lifted `dlCoreUnlifted` and `DlArmShp` -/

section DlArm

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  {w : ℕ} {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

/-- Variable lookup through `wk5Ren` reads the five-entry prefix. -/
theorem get_wk5Ren {S₀ : Sig} {a b c d e : Ty S₀} {Γ : List (Ty S₀)}
    (ρ' : Env (a :: b :: c :: d :: e :: Γ)) :
    ∀ ⦃u⦄ (v : Var [a, b, c, d, e] u),
      ρ'.get (wk5Ren v) =
        (Env.cons (envHd ρ') (.cons (envHd (envTl ρ'))
          (.cons (envHd (envTl (envTl ρ')))
            (.cons (envHd (envTl (envTl (envTl ρ'))))
              (.cons (envHd (envTl (envTl (envTl (envTl ρ'))))) .nil))))).get v
  | _, .zero => by rw [env_eta_cons ρ']; rfl
  | _, .succ .zero => by rw [env_eta_cons ρ', env_eta_cons (envTl ρ')]; rfl
  | _, .succ (.succ .zero) => by
      rw [env_eta_cons ρ', env_eta_cons (envTl ρ'), env_eta_cons (envTl (envTl ρ'))]; rfl
  | _, .succ (.succ (.succ .zero)) => by
      rw [env_eta_cons ρ', env_eta_cons (envTl ρ'), env_eta_cons (envTl (envTl ρ')),
        env_eta_cons (envTl (envTl (envTl ρ')))]; rfl
  | _, .succ (.succ (.succ (.succ .zero))) => by
      rw [env_eta_cons ρ', env_eta_cons (envTl ρ'), env_eta_cons (envTl (envTl ρ')),
        env_eta_cons (envTl (envTl (envTl ρ'))),
        env_eta_cons (envTl (envTl (envTl (envTl ρ'))))]; rfl

omit [BitCodec Pt] in
private theorem inTransit_mem {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (q : ℕ) (sE : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (qPE : Expr (drOO ℓ MP) Γ .bool)
    (cE : Expr (drOO ℓ MP) Γ (CryptoVerification.E2E.Costed.B 32))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    {r : (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecTy ℓ)).denote}
    (hr : (liftE2EExpr (Pt := Pt) (e2eInTransitE q sE qPE cE)).eval ρ = some r) :
    r ∈ ((liftE2EExpr (Pt := Pt) sE).eval ρ).2.2.2.2.2.2.1 := by
  dsimp only [e2eInTransitE, e2eGsTrans, liftE2EExpr, Expr.eval, Expr.v0, liftVar, Env.get] at hr
  exact List.mem_of_mem_take (List.mem_of_find?_eq_some hr)

/-- Shape walk of the lifted `dlCoreUnlifted`: maps `Sat (gsShpK ℓ Pt k)` on the input game state
to `GsWFW (k + 1) y.2 → Sat (gsShpK ℓ Pt (k + 1)) y.2`. -/
theorem dlCore_shp {k : ℕ} (hk : k + 1 ≤ 2 ^ 144) (q : ℕ) :
    KSuppNF S ℓ MP w hw A
      (fun ρ5 : Env (liftCtx (Pt := Pt) [e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) =>
        Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) (envHd (envTl (envTl (envTl ρ5)))).1)
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (dlCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q))
      (fun _ y => GsWFW (k + 1) y.2 → Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt (k + 1)) y.2) := by
  simp only [dlCoreUnlifted, drDlArmC, liftE2ECoinComp]
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt)
        (liftTy (Pt := Pt) (e2eDlArgT ℓ))).denote) =>
      Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) x.1)
    (KESuppNF.of_qFree rfl fun ρ h => ?_) ?_
  · rw [env_eta_cons ρ, env_eta_cons (envTl ρ), env_eta_cons (envTl (envTl ρ)),
      env_eta_cons (envTl (envTl (envTl ρ)))]
    exact h
  refine KSuppNF.ite (Rb := fun _ _ => True) (kET _) ?_ ?_
  · refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp _ => ?_)
    rw [env_eta_cons ρ]
    exact sat_gsShpK_mono (Nat.le_succ k) hp.1.2
  · refine KSuppNF.caseOpt
      (Re := fun _ (o : Option (liftTy (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecTy ℓ)).denote) =>
        ∀ r, o = some r → r.1.2.1 ≤ k + 2 ^ 32 ∧ r.1.2.2 ≤ k + 2 ^ 32)
      (KESuppNF.of_qFree rfl fun ρ hp r hr => ?_) ?_ ?_
    · have hmem : r ∈ (envHd ρ).1.2.2.2.2.2.2.1 := by
        have hr' := hr
        rw [env_eta_cons ρ] at hr'
        exact inTransit_mem q (.fst .v0) (otherE (.fst (.snd .v0))) (.snd (.snd .v0))
          (.cons (envHd ρ) (envTl ρ)) hr'
      have hrec := hp.1.2.2.2.2.2.2.2.1.2 r hmem
      exact ⟨hrec.1.2.1, hrec.1.2.2⟩
    · refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp _ => ?_)
      rw [env_eta_cons ρ]
      exact sat_gsShpK_mono (Nat.le_succ k) hp.1.1.2
    · refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
      refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
      refine KSuppNF.caseOpt (Re := fun _ _ => True) (kET _) ?_ ?_
      · refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp _ => ?_)
        rw [env_eta_cons ρ, env_eta_cons (envTl ρ), env_eta_cons (envTl (envTl ρ)),
          env_eta_cons (envTl (envTl (envTl ρ)))]
        exact sat_gsShpK_mono (Nat.le_succ k) hp.1.1.1.1.1.2
      · refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp hWFW => ?_)
        obtain ⟨hep, hidx⟩ := hp.1.1.1.2 (envHd (envTl (envTl (envTl ρ)))) rfl
        have hhx : Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k)
            (envHd (envTl (envTl (envTl (envTl ρ))))).1 := hp.1.1.1.1.1.2
        rw [env_eta_cons ρ, env_eta_cons (envTl ρ), env_eta_cons (envTl (envTl ρ)),
          env_eta_cons (envTl (envTl (envTl ρ))),
          env_eta_cons (envTl (envTl (envTl (envTl ρ))))] at hWFW ⊢
        exact sat_e2eAcceptE (MP := MP) hk q (.fst .v4) (.fst (.snd .v4)) (.fst .v0)
          (e2eRecPos .v3) _ hhx (hep.trans (Nat.add_le_add_right (Nat.le_succ k) (2 ^ 32)))
          (hidx.trans (Nat.add_le_add_right (Nat.le_succ k) (2 ^ 32))) hWFW

/-- `runLiftedDlCore`: dummy-frame `ret` chain followed by `wk5Ren` transport of `dlCore_shp`. -/
theorem runLiftedDlCore_shp {k : ℕ} (hk : k + 1 ≤ 2 ^ 144) (q : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {gsE : Expr (_root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      Γ (gsAtomicTy ℓ Pt)}
    {dlArgE : Expr (_root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      Γ (.prod .bool (_root_.ReductionDsl.B 32))}
    (hgs : KESuppNF S ℓ MP w hw A P gsE (fun _ gs => Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) gs)) :
    KSuppNF S ℓ MP w hw A P (runLiftedDlCore (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE dlArgE)
      (fun _ y => GsWFW (k + 1) y.2 → Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt (k + 1)) y.2) := by
  unfold runLiftedDlCore
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) =>
      Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) x.1)
    (KESuppNF.pair (Ra := fun _ gs => Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) gs)
      (Rb := fun _ _ => True) hgs (kET dlArgE) fun _ _ _ _ h _ => h) ?_
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) =>
      Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) x.1)
    (KESuppNF.of_qFree rfl fun ρ h => ?_) ?_
  · rw [env_eta_cons ρ]
    exact h.2
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) =>
      Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) x.1)
    (KESuppNF.of_qFree rfl fun ρ h => ?_) ?_
  · rw [env_eta_cons ρ]
    exact h.2
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True)
    (KESuppNF.of_qFree rfl fun _ _ => trivial) ?_
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True)
    (KESuppNF.of_qFree rfl fun _ _ => trivial) ?_
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True)
    (KESuppNF.of_qFree rfl fun _ _ => trivial) ?_
  refine HaltedKindKSuppRen.KSuppNF.renComp wk5Ren (dlCore_shp hk q) fun ρ' h => ?_
  exact ⟨.cons (envHd ρ') (.cons (envHd (envTl ρ'))
    (.cons (envHd (envTl (envTl ρ')))
      (.cons (envHd (envTl (envTl (envTl ρ'))))
        (.cons (envHd (envTl (envTl (envTl (envTl ρ'))))) .nil)))),
    h.1.1.1.2, get_wk5Ren ρ', fun _ hy => hy⟩

/-- **Deliver arm shape (`DlArmShp`).** -/
theorem dlArmShp {hWin : RAMWordWindow w} {cap : ℕ} :
    DlArmShp S ℓ Pt MP w hWin cap := by
  intro k q _ hk Γ P gsE shE argE hin
  unfold haltedDrDlArmC
  refine HaltedKindKSupp.KSuppNF.bind
    (KSuppNF.ret (pair_armShpIn_reassoc argE hin)) ?_
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (KSuppNF.ret (kET _)) ?_
  refine HaltedKindKSupp.KSuppNF.bind
    (runLiftedDlCore_shp hk q (KESuppNF.of_qFree rfl fun ρ hp => ?_)) ?_
  · rw [env_eta_cons ρ, env_eta_cons (envTl ρ)]
    exact hp.1.2.1.1
  · refine KSuppNF.ret
      (KESuppNF.pair (Ra := fun _ _ => True)
        (Rb := fun _ (z : (Ty.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt)).denote) =>
          (GsWFW (k + 1) z.1 → Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt (k + 1)) z.1) ∧
          (ShTrackWF ℓ z.2 → Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ (k + 1)) z.2))
        (kET _)
        (KESuppNF.pair
          (Ra := fun _ gs' => GsWFW (k + 1) gs' → Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt (k + 1)) gs')
          (Rb := fun _ (sh' : (sessHTy ℓ Pt).denote) =>
            ShTrackWF ℓ sh' → Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ (k + 1)) sh')
          (KESuppNF.of_qFree rfl fun ρ hp => ?_)
          (KESuppNF.pair
            (Ra := fun _ tr' => KemTailShp ℓ k tr')
            (Rb := fun _ (hwL : List (honestWireEntryT ℓ Pt).denote) => hwL.length ≤ k)
            (kemOnDeliverPost_tailShp q k _ _ _ _ (KESuppNF.of_qFree rfl fun ρ hp => ?_))
            (KESuppNF.of_qFree rfl fun ρ hp => ?_)
            fun _ tr' hwL _ htail hhwLen hwf =>
              sat_kindSessHShp_of_tail_and_wf (kemTailShp_mono (Nat.le_succ k) htail)
                (hhwLen.trans (Nat.le_succ k)) hwf)
          fun _ _ _ _ h1 h2 => ⟨h1, h2⟩)
        fun _ _ _ _ _ h => h)
    · rw [env_eta_cons ρ]
      exact hp.2
    · rw [env_eta_cons ρ, env_eta_cons (envTl ρ), env_eta_cons (envTl (envTl ρ))]
      exact hp.1.1.2.2.1.1.2.2.2
    · rw [env_eta_cons ρ, env_eta_cons (envTl ρ), env_eta_cons (envTl (envTl ρ))]
      exact hp.1.1.2.2.1.2.1

end DlArm

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpDl
