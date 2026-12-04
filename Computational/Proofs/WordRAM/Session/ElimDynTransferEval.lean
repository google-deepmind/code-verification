/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.ElimDynTransferBase -- proof-setup: allow-public-import eDepth, cDepth, renameM/inlR lemmas appear in public signatures
import Computational.Proofs.WordRAM.Session.FsSimLWireBase
import Computational.Specifications.Session.ACD19.Ratchet.LibsignalSim

/-!
# Dynamic `(idA, idB)` Compiler Transfer — `PureOpEmb`, `wireEval`, `compNodes`, `cost`, & `compQFit` (`ElimDynTransferEval`)

**Not trusted.** Proves `PureOpEmb` instances and lifted `elimDynExpr` / `elimDynComp` transfers
for `eDepth`, `cDepth`, `wireEval`, `compNodes`, `cost`, and `compQFit`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes idsOf)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction Env Expr GameCodec IdKey Iface Ops Sig
  TwoStageCostedReduction Ty Var atomicFig8Ops atomicFsOps atomicPureOps atomicSessionOps atomicSig
  fsaeadPubCodec fsaeadPubTargetIface fsaeadRatchetCodec get_liftRen liftRen slotOtccaCodec
  slotOtccaTargetIface wireOtccaTargetIface)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQTbl RestQ SampQTbl
  TEmbed guardQ inlRed inlRed2 liftC liftE liftRed liftRed2 qFree withOpQ)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries compQFit)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra exprLen exprReq foldrX
  loopX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCode asmExtCodeC
  concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW gsupp opFitsK
  wireCoins wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC queries_reSampC reSampC
  reSampI reSampR reSampR2)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.DynIdBase (DynIdOp IdsT PureOpLift appendEnv botVar
  defaultIdKey dynExtOps dynInTy elimDynComp elimDynExpr elimDynRed elimDynRed2 instDynComp
  instDynExpr instDynExpr_cost instDynRed instDynRed2 noLIdsC noLIdsE pureOpLiftFig8 pureOpLiftFs
  pureOpLiftSession qFree_elimDynExpr_eq ren2 ren3 ren4 wkBotVar)

open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (cDepth cDepth_renameM
  compNodes_renameM compQFit_lift1_wk1 compQFit_lift1_wk3 compQFit_lift2_wk2 compQFit_lift2_wk3
  compQFit_wk1 compQFit_wk2 cons_appendEnv eDepth env_get_succ env_get_zero postE_eDepth
  postE_eval_any postE_exprNodes wireEval_consume_mk_append wireEval_consume_p_append
  wireEval_lift1_wk1 wireEval_lift1_wk1_append wireEval_lift2_wk2_append wireEval_lift2_wk3_append
  wireEval_wk1 wireEval_wk2)

namespace Computational.Proofs.WordRAM.Session.ElimDynTransferEval

/-! ### `maxLIdsE` / `maxLIdsC`, `PureOpEmb`, and Lifted `elimDynExpr` / `elimDynComp` Transfer -/

/-- Worst-case number of `.lIds66` nodes executed along any branch of `e` (`0` when `noLIdsE = true`). -/
@[expose] def maxLIdsE {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
    Expr (dynExtOps O) Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 0
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => maxLIdsE a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .letE a b => maxLIdsE a + maxLIdsE b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b =>
      maxLIdsE c + max (maxLIdsE a) (maxLIdsE b)
  | _, _, .tset c a b => maxLIdsE c + maxLIdsE a + maxLIdsE b
  | _, _, .findB K l p | _, _, .anyB K l p | _, _, .mapB K l p => maxLIdsE l + K * maxLIdsE p
  | _, _, .foldrB K l z f => maxLIdsE l + maxLIdsE z + K * maxLIdsE f
  | _, _, .op (Sum.inl _) a | _, _, .op (Sum.inr (.idKey _)) a => maxLIdsE a
  | _, _, .op (Sum.inr (.lIds66 _)) a => maxLIdsE a + 1

/-- Worst-case number of `.lIds66` nodes executed along any branch of `c` (`0` when `noLIdsC = true`). -/
@[expose] def maxLIdsC {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
    Comp (dynExtOps O) I Γ t → ℕ
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => maxLIdsE e
  | _, _, .bind c k => maxLIdsC c + maxLIdsC k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      maxLIdsE b + max (maxLIdsC c) (maxLIdsC d)
  | _, _, .iter n e body | _, _, .findM n e body | _, _, .anyM n e body | _, _, .mapM n e body =>
      maxLIdsE e + n * maxLIdsC body
  | _, _, .consumeFirstM K l p mk => maxLIdsE l + K * (maxLIdsC p + maxLIdsE mk)
  | _, _, .foldM K l z f => maxLIdsE l + maxLIdsE z + K * maxLIdsC f

theorem maxLIdsE_eq_zero_of_noLIds {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t),
      noLIdsE e = true → maxLIdsE e = 0 := by
  intro Γ t e
  induction e with
  | op o a iha =>
    rcases o with _ | (_ | _)
    · exact iha
    · exact iha
    · intro h; exact nomatch h
  | _ => intro h; simp only [noLIdsE, Bool.and_eq_true] at h; simp [maxLIdsE, *]

theorem maxLIdsC_eq_zero_of_noLIds {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      noLIdsC c = true → maxLIdsC c = 0 := by
  intro Γ t c
  induction c with
  | _ =>
    intro h
    simp only [noLIdsC, Bool.and_eq_true] at h
    simp [maxLIdsC, maxLIdsE_eq_zero_of_noLIds, *]

/-- Direct operator embedding witness for a `PureOpLift ℓ Pt O`. -/
structure PureOpEmb (ℓ : ℕ) (Pt : Type) (O : Ops (atomicSig ℓ Pt)) (L : PureOpLift ℓ Pt O) where
  toOp : AtomicPureOp → O.Op
  hdom : ∀ p, O.dom (toOp p) = p.dom ℓ Pt
  hcod : ∀ p, O.cod (toOp p) = p.cod ℓ Pt
  mkPure_eq : ∀ (p : AtomicPureOp) {Γ : List (Ty (atomicSig ℓ Pt))}
    (a : Expr O Γ (p.dom ℓ Pt)),
    L.mkPure p a = hcod p ▸ Expr.op (toOp p) (hdom p ▸ a)

@[expose] def pureOpEmbFs (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] (C : Crypto)
    (encT : Pt → PublicKey) : PureOpEmb ℓ Pt (atomicFsOps ℓ Pt C encT) (pureOpLiftFs ℓ Pt C encT) where
  toOp := Sum.inl; hdom _ := rfl; hcod _ := rfl; mkPure_eq _ {_} _ := rfl

@[expose] def pureOpEmbFig8 (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] (C : Crypto)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) :
    PureOpEmb ℓ Pt (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) where
  toOp p := Sum.inl (Sum.inl p); hdom _ := rfl; hcod _ := rfl; mkPure_eq _ {_} _ := rfl

@[expose] def pureOpEmbSession (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    PureOpEmb ℓ Pt (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) where
  toOp p := Sum.inl (Sum.inl (Sum.inl (Sum.inl p)))
  hdom _ := rfl; hcod _ := rfl; mkPure_eq _ {_} _ := rfl

theorem liftE_of_qFree {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
    (hq : qFree tbl e = true) :
    liftE I Emb tbl stbl e = .ret e := by
  cases e with
  | op o a =>
    have hq' : qFree tbl (.op o a) = true := hq
    simp only [qFree, Bool.and_eq_true, Bool.not_eq_true'] at hq
    simp only [liftE, hq.1, Bool.false_eq_true, ↓reduceDIte, guardQ, hq', ↓reduceIte]
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | _ => simp only [liftE, guardQ, hq, ↓reduceIte]

private theorem guardQ_rel {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {I' : Iface S T'} (tbl : OpQTbl O T') {Γ₁ Γ₂ : List (Ty S)} {t : Ty S}
    {e₁ : Expr O Γ₁ t} {e₂ : Expr O Γ₂ t} {c₁ : Comp O I' Γ₁ t} {c₂ : Comp O I' Γ₂ t}
    (R : Comp O I' Γ₁ t → Comp O I' Γ₂ t → Prop)
    (hq : qFree tbl e₁ = qFree tbl e₂)
    (hT : R (.ret e₁) (.ret e₂))
    (hF : R c₁ c₂) :
    R (guardQ tbl e₁ c₁) (guardQ tbl e₂ c₂) := by
  unfold guardQ; rw [hq]; cases qFree tbl e₂ <;> simpa using ‹_›

private theorem guardQ_wireEval {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {I' : Iface S T'} (tbl : OpQTbl O T') {Γ₁ Γ₂ : List (Ty S)} {t : Ty S}
    {e₁ : Expr O Γ₁ t} {e₂ : Expr O Γ₂ t} {c₁ : Comp O I' Γ₁ t} {c₂ : Comp O I' Γ₂ t}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hq : qFree tbl e₁ = qFree tbl e₂)
    (hT : wireEval (I := I') (.ret e₁) ρ₁ = wireEval (I := I') (.ret e₂) ρ₂)
    (hF : wireEval c₁ ρ₁ = wireEval c₂ ρ₂) :
    wireEval (guardQ tbl e₁ c₁) ρ₁ = wireEval (guardQ tbl e₂ c₂) ρ₂ := by
  unfold guardQ; rw [hq]; cases qFree tbl e₂ <;> simpa using ‹_›

private theorem guardQ_compQFit {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {I' : Iface S T'} (tbl : OpQTbl O T') {Γ₁ Γ₂ : List (Ty S)} {t : Ty S}
    {A : AnsPred I'} {Q : ∀ g : I'.Tag, (I'.dom g).denote → Prop}
    {e₁ : Expr O Γ₁ t} {e₂ : Expr O Γ₂ t} {c₁ : Comp O I' Γ₁ t} {c₂ : Comp O I' Γ₂ t}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hq : qFree tbl e₁ = qFree tbl e₂)
    (hF : compQFit A Q c₁ ρ₁ ↔ compQFit A Q c₂ ρ₂) :
    compQFit A Q (guardQ tbl e₁ c₁) ρ₁ ↔ compQFit A Q (guardQ tbl e₂ c₂) ρ₂ := by
  unfold guardQ; rw [hq]; cases qFree tbl e₂
  · simpa using hF
  · simp [compQFit]

private theorem cast_op_qFree {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') {Γ : List (Ty S)} (o : O.Op) {d c : Ty S}
    (hd : O.dom o = d) (hc : O.cod o = c) (a : Expr O Γ d) (ho : (tbl o).isSome = false) :
    qFree tbl (hc ▸ Expr.op o (hd ▸ a)) = qFree tbl a := by
  subst hd; subst hc; simp [qFree, ho]

private theorem cast_op_liftE_not_qFree {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') {Γ Γ' : List (Ty S)} (o : O.Op) {d c : Ty S}
    (hd : O.dom o = d) (hc : O.cod o = c) (hΓ : d :: Γ = Γ')
    (a : Expr O Γ d) (z : Expr O Γ' d) (hz : z = hΓ ▸ .var .zero)
    (ho : (tbl o).isSome = false) (ha : qFree tbl a = false) :
    liftE I Emb tbl stbl (hc ▸ Expr.op o (hd ▸ a)) =
      .bind (liftE I Emb tbl stbl a) (.ret (hΓ ▸ (hc ▸ Expr.op o (hd ▸ z)))) := by
  subst hd; subst hc; subst hΓ; subst hz; simp [liftE, guardQ, qFree, ho, ha]

private theorem cast_op_eDepth {S : Sig} {O : Ops S} {Γ : List (Ty S)}
    (o : O.Op) {d c : Ty S} (hd : O.dom o = d) (hc : O.cod o = c) (a : Expr O Γ d) :
    eDepth (hc ▸ Expr.op o (hd ▸ a)) = eDepth a + 1 := by subst hd; subst hc; rfl

private theorem cast_op_exprNodes {S : Sig} {O : Ops S} {Γ : List (Ty S)}
    (o : O.Op) {d c : Ty S} (hd : O.dom o = d) (hc : O.cod o = c) (a : Expr O Γ d) :
    exprNodes (hc ▸ Expr.op o (hd ▸ a)) = 1 + exprNodes a := by subst hd; subst hc; rfl

private theorem eDepth_mkPure {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L) (p : AtomicPureOp)
    {Γ : List (Ty (atomicSig ℓ Pt))} (a : Expr O Γ (p.dom ℓ Pt)) :
    eDepth (L.mkPure p a) = eDepth a + 1 := by
  rw [emb.mkPure_eq p a]; exact cast_op_eDepth (emb.toOp p) (emb.hdom p) (emb.hcod p) a

private theorem exprNodes_mkPure {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L) (p : AtomicPureOp)
    {Γ : List (Ty (atomicSig ℓ Pt))} (a : Expr O Γ (p.dom ℓ Pt)) :
    exprNodes (L.mkPure p a) = 1 + exprNodes a := by
  rw [emb.mkPure_eq p a]; exact cast_op_exprNodes (emb.toOp p) (emb.hdom p) (emb.hcod p) a

theorem cast_op_exprExtra {S : Sig} {O : Ops S} (E : ExtCode O) {Γ : List (Ty S)}
    (o : O.Op) {d c : Ty S} (hd : O.dom o = d) (hc : O.cod o = c) (a : Expr O Γ d) (ρ : Env Γ) :
    exprExtra E (hc ▸ Expr.op o (hd ▸ a)) ρ =
      exprExtra E a ρ + E.opX o (hd ▸ a.eval ρ) := by subst hd; subst hc; rfl

theorem cast_op_exprFitsW {S : Sig} {O : Ops S} (w : ℕ)
    (enc : (b : S.Base) → S.den b → List Bool) {Γ : List (Ty S)}
    (o : O.Op) {d c : Ty S} (hd : O.dom o = d) (hc : O.cod o = c) (a : Expr O Γ d) (ρ : Env Γ) :
    exprFitsW w enc (hc ▸ Expr.op o (hd ▸ a)) ρ ↔
      exprFitsW w enc a ρ ∧ ValFitsW w enc c (hc ▸ O.eval o (hd ▸ a.eval ρ)) ∧
        Fits w (opFitsK * w * ((d.io (a.eval ρ) + c.io (hc ▸ O.eval o (hd ▸ a.eval ρ))) + 1)) := by
  subst hd; subst hc; rfl

theorem cast_op_eval {S : Sig} {O : Ops S} {Γ : List (Ty S)}
    (o : O.Op) {d c : Ty S} (hd : O.dom o = d) (hc : O.cod o = c) (a : Expr O Γ d) (ρ : Env Γ) :
    (hc ▸ Expr.op o (hd ▸ a)).eval ρ = hc ▸ O.eval o (hd ▸ a.eval ρ) := by subst hd; subst hc; rfl

theorem emb_qFree_pure {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L)
    {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T')
    (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false) (p : AtomicPureOp) :
    qFree tbl (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true := by
  rw [emb.mkPure_eq, cast_op_qFree tbl (emb.toOp p) (emb.hdom p) (emb.hcod p) _ (hTbl p)]; rfl

private theorem eDepth_pos {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    1 ≤ eDepth e := by cases e <;> simp only [eDepth] <;> omega

private theorem cDepth_pos {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), 2 ≤ cDepth c := by
  intro _ _ c
  induction c with
  | ret e | sample _ e | query _ e => have := eDepth_pos e; dsimp only [cDepth]; omega
  | _ => dsimp only [cDepth]; omega

private theorem exprNodes_pos {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    1 ≤ exprNodes e := by cases e <;> simp only [exprNodes] <;> omega

private theorem compNodes_pos {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), 2 ≤ compNodes c := by
  intro _ _ c
  induction c with
  | ret e | sample _ e | query _ e => have := exprNodes_pos e; dsimp only [compNodes]; omega
  | _ => dsimp only [compNodes]; omega

section WithOpQHelpers

variable {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')

private theorem cDepth_withOpQ_query_s (s : I.smp.Samp) (hs : (stbl s).isSome = true)
    {Γ : List (Ty S)} (e : Expr O Γ (I.smp.sDom s)) :
    cDepth (Comp.query (I := withOpQ I Emb tbl stbl) (.inr (.inl ⟨s, hs⟩)) e) =
      1 + eDepth (t := I.smp.sDom s) e := by dsimp only [cDepth, withOpQ, Sum.elim]; omega

private theorem cDepth_withOpQ_sample (s : I.smp.Samp) {Γ : List (Ty S)}
    (e : Expr O Γ (I.smp.sDom s)) :
    cDepth (Comp.sample (I := withOpQ I Emb tbl stbl) s e) =
      1 + eDepth (t := I.smp.sDom s) e := by dsimp only [cDepth, withOpQ, Sum.elim]; omega

private theorem cDepth_withOpQ_query_g (g : I.Tag) {Γ : List (Ty S)} (e : Expr O Γ (I.dom g)) :
    cDepth (Comp.query (I := withOpQ I Emb tbl stbl) (.inr (.inr g)) e) =
      1 + eDepth (t := I.dom g) e := by dsimp only [cDepth, withOpQ, Sum.elim]; omega

private theorem compNodes_withOpQ_query_s (s : I.smp.Samp) (hs : (stbl s).isSome = true)
    {Γ : List (Ty S)} (e : Expr O Γ (I.smp.sDom s)) :
    compNodes (Comp.query (I := withOpQ I Emb tbl stbl) (.inr (.inl ⟨s, hs⟩)) e) =
      1 + exprNodes (t := I.smp.sDom s) e := rfl

private theorem compNodes_withOpQ_sample (s : I.smp.Samp) {Γ : List (Ty S)}
    (e : Expr O Γ (I.smp.sDom s)) :
    compNodes (Comp.sample (I := withOpQ I Emb tbl stbl) s e) =
      1 + exprNodes (t := I.smp.sDom s) e := rfl

private theorem compNodes_withOpQ_query_g (g : I.Tag) {Γ : List (Ty S)} (e : Expr O Γ (I.dom g)) :
    compNodes (Comp.query (I := withOpQ I Emb tbl stbl) (.inr (.inr g)) e) =
      1 + exprNodes (t := I.dom g) e := rfl

private theorem cost_withOpQ_query_s (s : I.smp.Samp) (hs : (stbl s).isSome = true)
    {Γ : List (Ty S)} (e : Expr O Γ (I.smp.sDom s)) :
    (Comp.query (I := withOpQ I Emb tbl stbl) (.inr (.inl ⟨s, hs⟩)) e).cost =
      Expr.cost (t := I.smp.sDom s) e + I.smp.sCost s := rfl

private theorem cost_withOpQ_sample (s : I.smp.Samp) {Γ : List (Ty S)}
    (e : Expr O Γ (I.smp.sDom s)) :
    (Comp.sample (I := withOpQ I Emb tbl stbl) s e).cost =
      Expr.cost (t := I.smp.sDom s) e + I.smp.sCost s := rfl

private theorem cost_withOpQ_query_g (g : I.Tag) {Γ : List (Ty S)} (e : Expr O Γ (I.dom g)) :
    (Comp.query (I := withOpQ I Emb tbl stbl) (.inr (.inr g)) e).cost =
      Expr.cost (t := I.dom g) e + I.qCost g := rfl

private theorem eDepth_withOpQ_postE (o : O.Op) (ho : (tbl o).isSome = true) (Γ : List (Ty S)) :
    eDepth (t := O.cod o) (Γ := (withOpQ I Emb tbl stbl).cod (.inl ⟨o, ho⟩) :: O.dom o :: Γ)
      (((tbl o).get ho).postE Γ) = eDepth ((tbl o).get ho).post :=
  postE_eDepth ((tbl o).get ho) Γ

private theorem exprNodes_withOpQ_postE (o : O.Op) (ho : (tbl o).isSome = true) (Γ : List (Ty S)) :
    exprNodes (t := O.cod o) (Γ := (withOpQ I Emb tbl stbl).cod (.inl ⟨o, ho⟩) :: O.dom o :: Γ)
      (((tbl o).get ho).postE Γ) = exprNodes ((tbl o).get ho).post :=
  postE_exprNodes ((tbl o).get ho) Γ

private theorem cost_withOpQ_postE (o : O.Op) (ho : (tbl o).isSome = true) (Γ : List (Ty S)) :
    Expr.cost (t := O.cod o) (Γ := (withOpQ I Emb tbl stbl).cod (.inl ⟨o, ho⟩) :: O.dom o :: Γ)
      (((tbl o).get ho).postE Γ) = ((tbl o).get ho).post.cost :=
  Computational.Proofs.ReductionDsl.OpQuery.OpQ.postE_cost ((tbl o).get ho) Γ

end WithOpQHelpers

@[expose] def lidsRhsExpr {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O)
    (odd : Bool) (Γ : List (Ty (atomicSig ℓ Pt))) :
    Expr O (.unit :: (Γ ++ [IdsT ℓ Pt])) (ReductionDsl.B 66) :=
  let vIds : Expr O (.unit :: (Γ ++ [IdsT ℓ Pt])) (IdsT ℓ Pt) := .var (.succ (botVar Γ))
  let s1 := if odd then Expr.fst vIds else Expr.snd vIds
  let s2 := if odd then Expr.snd vIds else Expr.fst vIds
  L.mkPure (.bytesCat 33 33) (.pair (L.mkPure .idKeySerialize s1) (L.mkPure .idKeySerialize s2))

private theorem eDepth_lidsRhsExpr {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L) (odd : Bool)
    (Γ : List (Ty (atomicSig ℓ Pt))) :
    eDepth (lidsRhsExpr L odd Γ) = 5 := by
  unfold lidsRhsExpr; cases odd <;>
    (dsimp only [↓reduceIte, Bool.false_eq_true]; erw [eDepth_mkPure emb (.bytesCat 33 33)]
     dsimp only [eDepth]; rw [eDepth_mkPure emb .idKeySerialize, eDepth_mkPure emb .idKeySerialize]; rfl)

private theorem exprNodes_lidsRhsExpr {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L) (odd : Bool)
    (Γ : List (Ty (atomicSig ℓ Pt))) :
    exprNodes (lidsRhsExpr L odd Γ) = 8 := by
  unfold lidsRhsExpr; cases odd <;>
    (dsimp only [↓reduceIte, Bool.false_eq_true]; erw [exprNodes_mkPure emb (.bytesCat 33 33)]
     dsimp only [exprNodes]; rw [exprNodes_mkPure emb .idKeySerialize, exprNodes_mkPure emb .idKeySerialize]; rfl)

private theorem cost_lidsRhsExpr {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) (odd : Bool) (Γ : List (Ty (atomicSig ℓ Pt))) :
    (lidsRhsExpr L odd Γ).cost ≤ 140 := by
  unfold lidsRhsExpr; cases odd <;>
    (simp only [↓reduceIte, Bool.false_eq_true]; erw [L.cost_mkPure (.bytesCat 33 33)]
     dsimp only [Expr.cost]; rw [L.cost_mkPure .idKeySerialize, L.cost_mkPure .idKeySerialize]
     simp only [Expr.cost, AtomicPureOp.cost, PNat.val_ofNat]; omega)

theorem qFree_lidsRhsExpr {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T')
    (hPure : ∀ p : AtomicPureOp, qFree tbl (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    (odd : Bool) (Γ : List (Ty (atomicSig ℓ Pt))) :
    qFree tbl (lidsRhsExpr L odd Γ) = true := by
  unfold lidsRhsExpr; dsimp only []
  erw [L.qFree_mkPure tbl hPure (.bytesCat 33 33)]
  change (qFree tbl (L.mkPure .idKeySerialize _) && qFree tbl (L.mkPure .idKeySerialize _)) = true
  rw [L.qFree_mkPure tbl hPure .idKeySerialize, L.qFree_mkPure tbl hPure .idKeySerialize]
  cases odd <;> rfl

/-- Pure `eDepth` bound: `elimDynExpr` increases `eDepth` by at most `4 *` (`2 *` if `noLIdsE`). -/
theorem eDepth_elimDynExpr_le {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L) (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t),
      eDepth (elimDynExpr L e) ≤ 4 * eDepth (instDynExpr L idA idB e) := by
  intro Γ t e
  induction e with
  | @op Γ₀ o a iha =>
    rcases o with o | (isB | odd)
    · simp only [elimDynExpr, instDynExpr, eDepth]; omega
    · dsimp only [elimDynExpr, instDynExpr]
      rw [eDepth, eDepth_mkPure emb, eDepth_mkPure emb]
      cases isB <;> simp only [↓reduceIte, Bool.false_eq_true, eDepth] <;> omega
    · have hpos := eDepth_pos (instDynExpr L idA idB a)
      change eDepth (.letE (elimDynExpr L a) (lidsRhsExpr L odd _)) ≤ _
      dsimp only [instDynExpr]
      rw [eDepth, eDepth_lidsRhsExpr emb, eDepth_mkPure emb (.bytesLit 66 _)]; omega
  | _ => simp only [elimDynExpr, instDynExpr, eDepth]; omega

/-- Pure `exprNodes` bound: `elimDynExpr` increases `exprNodes` by at most `9 *`. -/
theorem exprNodes_elimDynExpr_le {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L) (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t),
      exprNodes (elimDynExpr L e) ≤ 9 * exprNodes (instDynExpr L idA idB e) := by
  intro Γ t e
  induction e with
  | @op Γ₀ o a iha =>
    rcases o with o | (isB | odd)
    · simp only [elimDynExpr, instDynExpr, exprNodes]; omega
    · dsimp only [elimDynExpr, instDynExpr]
      rw [exprNodes, exprNodes_mkPure emb, exprNodes_mkPure emb]
      cases isB <;> simp only [↓reduceIte, Bool.false_eq_true, exprNodes] <;> omega
    · have hpos := exprNodes_pos (instDynExpr L idA idB a)
      change exprNodes (.letE (elimDynExpr L a) (lidsRhsExpr L odd _)) ≤ _
      dsimp only [instDynExpr]
      rw [exprNodes, exprNodes_lidsRhsExpr emb, exprNodes_mkPure emb (.bytesLit 66 _)]; omega
  | _ => simp only [elimDynExpr, instDynExpr, exprNodes]; omega

theorem liftE_mkPure_not_qFree {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L)
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false)
    (p : AtomicPureOp) {Γ : List (Ty (atomicSig ℓ Pt))} (a : Expr O Γ (p.dom ℓ Pt))
    (ha : qFree tbl a = false) :
    liftE I Emb tbl stbl (L.mkPure p a) =
      .bind (liftE I Emb tbl stbl a) (.ret (L.mkPure p (.var .zero))) := by
  rw [emb.mkPure_eq p a, emb.mkPure_eq p (.var .zero)]
  exact cast_op_liftE_not_qFree I Emb tbl stbl (emb.toOp p) (emb.hdom p) (emb.hcod p) rfl a
    (.var .zero) rfl (hTbl p) ha

theorem liftE_letE_rhs_qFree {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {Γ : List (Ty S)} {u v : Ty S} (a : Expr O Γ u) (b : Expr O (u :: Γ) v)
    (ha : qFree tbl a = false) (hb : qFree tbl b = true) :
    liftE I Emb tbl stbl (.letE a b) = .bind (liftE I Emb tbl stbl a) (.ret b) := by
  simp [liftE, guardQ, qFree, ha, hb, liftE_of_qFree I Emb tbl stbl b hb]

/-- Pure expression `.cost` transfer with exact `+ 12 * maxLIdsE e` (`+ 0` when `noLIdsE e = true`). -/
theorem cost_elimDynExpr_le_add {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t),
      (elimDynExpr L e).cost ≤ (instDynExpr L idA idB e).cost + 12 * maxLIdsE e := by
  intro Γ t e
  rw [DynIdBase.instDynExpr_cost]
  induction e with
  | findB K _ p ih1 ih2 | anyB K _ p ih1 ih2 | mapB K _ p ih1 ih2 =>
    have hm : K * ((elimDynExpr L p).cost + 1) ≤ K * (p.cost + 1) + 12 * (K * maxLIdsE p) := by
      have := Nat.mul_le_mul_left K (Nat.add_le_add_right ih2 1); nlinarith
    simp only [elimDynExpr, Expr.cost, maxLIdsE]; omega
  | foldrB K _ _ f ih1 ih2 ih3 =>
    have hm : K * ((elimDynExpr L f).cost + 1) ≤ K * (f.cost + 1) + 12 * (K * maxLIdsE f) := by
      have := Nat.mul_le_mul_left K (Nat.add_le_add_right ih3 1); nlinarith
    simp only [elimDynExpr, Expr.cost, maxLIdsE]; omega
  | @op Γ₀ o a ih =>
    rcases o with o | (isB | odd)
    · simp only [elimDynExpr, Expr.cost, dynExtOps, maxLIdsE]; omega
    · cases isB <;>
        simp only [elimDynExpr, ↓reduceIte, Bool.false_eq_true, Expr.cost, dynExtOps, maxLIdsE] <;>
        omega
    · change (Expr.letE (elimDynExpr L a) (lidsRhsExpr L odd Γ₀)).cost ≤ _
      dsimp only [Expr.cost, dynExtOps, maxLIdsE]
      have hlr := cost_lidsRhsExpr L odd Γ₀; omega
  | _ => simp only [elimDynExpr, Expr.cost, maxLIdsE]; omega

section LiftedTransfers

variable {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} {L : PureOpLift ℓ Pt O}
  (emb : PureOpEmb ℓ Pt O L) {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
  (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false)

include emb hTbl

/-- Lifted `cDepth` bound: `liftE` on `elimDynExpr` is `≤ 4 * cDepth (liftE (instDynExpr ...))`. -/
theorem cDepth_liftE_elimDynExpr_le (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t),
      cDepth (liftE I Emb tbl stbl (elimDynExpr L e)) ≤
        4 * cDepth (liftE I Emb tbl stbl (instDynExpr L idA idB e)) := by
  have hPure := emb_qFree_pure emb tbl hTbl
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil =>
    simp only [elimDynExpr, instDynExpr, liftE, cDepth, eDepth]; omega
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih | inl a ih
  | inr a ih | some a ih | len a ih | tconst a ih =>
    have ha := eDepth_elimDynExpr_le emb idA idB a
    dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_rel tbl (fun x y => cDepth x ≤ 4 * cDepth y)
      (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB a]) ?_ ?_ <;>
      (simp only [cDepth, eDepth]; omega)
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb | letE a b iha ihb | findB _ a b iha ihb | anyB _ a b iha ihb
  | mapB _ a b iha ihb =>
    have ha := eDepth_elimDynExpr_le emb idA idB a
    have hb := eDepth_elimDynExpr_le emb idA idB b
    dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_rel tbl (fun x y => cDepth x ≤ 4 * cDepth y)
      (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB]) ?_ ?_ <;>
      (simp only [cDepth, eDepth, Comp.wk1, cDepth_renameM]; omega)
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb
  | foldrB _ c a b ihc iha ihb | tset c a b ihc iha ihb =>
    have hc := eDepth_elimDynExpr_le emb idA idB c
    have ha := eDepth_elimDynExpr_le emb idA idB a
    have hb := eDepth_elimDynExpr_le emb idA idB b
    dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_rel tbl (fun x y => cDepth x ≤ 4 * cDepth y)
      (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB]) ?_ ?_ <;>
      (simp only [cDepth, eDepth, Comp.wk1, Comp.wk2, cDepth_renameM]; omega)
  | @op Γ₀ o a iha =>
    rcases o with o | (isB | odd)
    · dsimp only [dynExtOps] at a iha ⊢
      dsimp only [elimDynExpr, instDynExpr, liftE]
      by_cases ho : (tbl o).isSome = true
      · simp only [ho, ↓reduceDIte, cDepth, eDepth_withOpQ_postE I Emb tbl stbl o ho, eDepth]; omega
      · simp only [ho, Bool.false_eq_true, ↓reduceDIte]
        have ha := eDepth_elimDynExpr_le emb idA idB a
        refine guardQ_rel tbl (fun x y => cDepth x ≤ 4 * cDepth y)
          (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB a]) ?_ ?_ <;>
          (simp only [cDepth, eDepth]; omega)
    · by_cases hq : qFree tbl (instDynExpr L idA idB (.op (Sum.inr (.idKey isB)) a)) = true
      · rw [liftE_of_qFree I Emb tbl stbl _ ((qFree_elimDynExpr_eq L tbl hPure idA idB _).trans hq),
            liftE_of_qFree I Emb tbl stbl _ hq]
        have := eDepth_elimDynExpr_le emb idA idB (.op (Sum.inr (.idKey isB)) a)
        dsimp only [cDepth]; omega
      · have hqF := Bool.eq_false_iff.mpr hq
        have haF : qFree tbl (instDynExpr L idA idB a) = false := by
          dsimp only [instDynExpr] at hqF
          rwa [L.qFree_mkPure tbl hPure, L.qFree_mkPure tbl hPure] at hqF
        dsimp only [elimDynExpr, instDynExpr]
        rw [liftE_letE_rhs_qFree I Emb tbl stbl _ _
              ((qFree_elimDynExpr_eq L tbl hPure idA idB a).trans haF) (by cases isB <;> rfl),
            liftE_mkPure_not_qFree emb I Emb tbl stbl hTbl .idKeyOfPbytes _
              (by rwa [L.qFree_mkPure tbl hPure]),
            liftE_mkPure_not_qFree emb I Emb tbl stbl hTbl _ _ haF]
        have hpos := cDepth_pos (liftE I Emb tbl stbl (instDynExpr L idA idB a))
        dsimp only [cDepth]; rw [eDepth_mkPure emb, eDepth_mkPure emb]
        cases isB <;> simp only [↓reduceIte, Bool.false_eq_true, eDepth] <;> omega
    · by_cases hq : qFree tbl (instDynExpr L idA idB (.op (Sum.inr (.lIds66 odd)) a)) = true
      · rw [liftE_of_qFree I Emb tbl stbl _ ((qFree_elimDynExpr_eq L tbl hPure idA idB _).trans hq),
            liftE_of_qFree I Emb tbl stbl _ hq]
        have := eDepth_elimDynExpr_le emb idA idB (.op (Sum.inr (.lIds66 odd)) a)
        dsimp only [cDepth]; omega
      · have hqF := Bool.eq_false_iff.mpr hq
        have haF : qFree tbl (instDynExpr L idA idB a) = false := by
          dsimp only [instDynExpr] at hqF; rwa [L.qFree_mkPure tbl hPure] at hqF
        change cDepth (liftE I Emb tbl stbl (.letE (elimDynExpr L a) (lidsRhsExpr L odd _))) ≤ _
        dsimp only [instDynExpr]
        rw [liftE_letE_rhs_qFree I Emb tbl stbl _ _
              ((qFree_elimDynExpr_eq L tbl hPure idA idB a).trans haF)
              (qFree_lidsRhsExpr L tbl hPure odd _),
            liftE_mkPure_not_qFree emb I Emb tbl stbl hTbl _ _ haF]
        have hpos := cDepth_pos (liftE I Emb tbl stbl (instDynExpr L idA idB a))
        dsimp only [cDepth]
        rw [eDepth_lidsRhsExpr emb, eDepth_mkPure emb (.bytesLit 66 _), eDepth]; omega

theorem cDepth_liftC_elimDynComp_le (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      cDepth (liftC I Emb tbl stbl (elimDynComp L c)) ≤
        4 * cDepth (liftC I Emb tbl stbl (instDynComp L idA idB c)) := by
  have hPure := emb_qFree_pure emb tbl hTbl
  intro Γ t c
  induction c with
  | ret e => exact cDepth_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl idA idB e
  | bind _ _ ihc ihk => simp only [elimDynComp, instDynComp, liftC, cDepth]; omega
  | sample s e =>
    have := eDepth_elimDynExpr_le emb idA idB e
    have := cDepth_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl idA idB e
    dsimp only [elimDynComp, instDynComp, liftC]
    rw [qFree_elimDynExpr_eq L tbl hPure idA idB e]
    by_cases hs : (stbl s).isSome = true
    · simp only [hs, ↓reduceDIte]
      by_cases hq : qFree tbl (instDynExpr L idA idB e) = true
      · simp only [hq, ↓reduceIte]; erw [cDepth_withOpQ_query_s, cDepth_withOpQ_query_s]; omega
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, cDepth, eDepth]; omega
    · simp only [hs, Bool.false_eq_true, ↓reduceDIte]
      by_cases hq : qFree tbl (instDynExpr L idA idB e) = true
      · simp only [hq, ↓reduceIte]; erw [cDepth_withOpQ_sample, cDepth_withOpQ_sample]; omega
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, cDepth, eDepth]; omega
  | query g e =>
    have := eDepth_elimDynExpr_le emb idA idB e
    have := cDepth_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl idA idB e
    dsimp only [elimDynComp, instDynComp, liftC]
    rw [qFree_elimDynExpr_eq L tbl hPure idA idB e]
    by_cases hq : qFree tbl (instDynExpr L idA idB e) = true
    · simp only [hq, ↓reduceIte]; erw [cDepth_withOpQ_query_g, cDepth_withOpQ_query_g]; omega
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, cDepth, eDepth]; omega
  | ite b _ _ _ _ | caseOpt b _ _ _ _ | caseSum b _ _ _ _
  | iter _ b _ _ | findM _ b _ _ | anyM _ b _ _ | mapM _ b _ _ =>
    have := eDepth_elimDynExpr_le emb idA idB b
    have := cDepth_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl idA idB b
    dsimp only [elimDynComp, instDynComp, liftC]
    rw [qFree_elimDynExpr_eq L tbl hPure idA idB b]
    by_cases hq : qFree tbl (instDynExpr L idA idB b) = true
    · simp only [hq, ↓reduceIte, cDepth]; omega
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, cDepth, Comp.wk1, cDepth_renameM, eDepth]; omega
  | consumeFirstM _ l _ mk _ | foldM _ l mk _ _ =>
    have := eDepth_elimDynExpr_le emb idA idB l
    have := eDepth_elimDynExpr_le emb idA idB mk
    have := cDepth_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl idA idB l
    have := cDepth_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl idA idB mk
    dsimp only [elimDynComp, instDynComp, liftC]
    rw [qFree_elimDynExpr_eq L tbl hPure idA idB l, qFree_elimDynExpr_eq L tbl hPure idA idB mk]
    by_cases hq : (qFree tbl (instDynExpr L idA idB l) && qFree tbl (instDynExpr L idA idB mk)) = true
    · simp only [hq, ↓reduceIte, cDepth]; omega
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, cDepth, Comp.wk1, cDepth_renameM, eDepth]; omega

/-- Lifted `wireEval` equality: `liftE` on `elimDynExpr L e` in `appendEnv ρ (.cons (idA, idB) .nil)`
is syntactically identical in `OracleComp` to `liftE` on `instDynExpr L idA idB e` in `ρ`. -/
theorem wireEval_liftE_elimDynExpr_eq (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t)
      (ρ : Env Γ),
      wireEval (liftE I Emb tbl stbl (elimDynExpr L e)) (appendEnv ρ (.cons (idA, idB) .nil)) =
        wireEval (liftE I Emb tbl stbl (instDynExpr L idA idB e)) ρ := by
  have hPure := emb_qFree_pure emb tbl hTbl
  intro Γ t e
  induction e with
  | var _ => intro ρ; simp only [elimDynExpr, instDynExpr, liftE, wireEval, Expr.eval, DynIdBase.appendEnv_get_wkBotVar]
  | unit | bool _ | nat _ | none | nil => intro _; rfl
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih | inl a ih
  | inr a ih | some a ih | len a ih | tconst a ih =>
    intro ρ; dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_wireEval tbl
      (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB a])
      (by simp only [wireEval, Expr.eval, DynIdBase.elimDynExpr_eval L idA idB a ρ])
      (by simp only [wireEval, ih ρ]; rfl)
  | letE a b iha ihb =>
    intro ρ; dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_wireEval tbl
      (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB])
      (congrArg pure (DynIdBase.elimDynExpr_eval L idA idB (.letE a b) ρ)) ?_
    simp only [wireEval, iha ρ]; exact bind_congr fun x => ihb (.cons x ρ)
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
    intro ρ; dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_wireEval tbl
      (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB])
      (by simp only [wireEval, Expr.eval, DynIdBase.elimDynExpr_eval L idA idB a ρ,
            DynIdBase.elimDynExpr_eval L idA idB b ρ]) ?_
    simp only [wireEval, iha ρ]
    refine bind_congr fun _ => ?_; rw [wireEval_wk1, wireEval_wk1, ihb ρ]; rfl
  | ite c a b ihc iha ihb =>
    intro ρ; dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_wireEval tbl
      (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB])
      (by simp only [wireEval, Expr.eval, DynIdBase.elimDynExpr_eval L idA idB c ρ,
            DynIdBase.elimDynExpr_eval L idA idB a ρ, DynIdBase.elimDynExpr_eval L idA idB b ρ]) ?_
    simp only [wireEval, ihc ρ]
    refine bind_congr fun bv => ?_
    cases bv <;> simp only [Expr.eval, env_get_zero, Comp.wk1, Bool.false_eq_true, ↓reduceIte, wireEval_wk1]
    · exact ihb ρ
    · exact iha ρ
  | caseOpt c a b ihc iha ihb =>
    intro ρ; dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_wireEval tbl
      (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB])
      (congrArg pure (DynIdBase.elimDynExpr_eval L idA idB (.caseOpt c a b) ρ)) ?_
    simp only [wireEval, ihc ρ]
    refine bind_congr fun ov => ?_
    cases ov with
    | none => dsimp only [wireEval, Expr.eval, env_get_zero, env_get_succ, Comp.wk1]; rw [wireEval_wk1, wireEval_wk1]; exact iha ρ
    | some xv => dsimp only [wireEval, Expr.eval, env_get_zero, env_get_succ]; rw [wireEval_lift1_wk1, wireEval_lift1_wk1]; exact ihb (.cons xv ρ)
  | caseSum c a b ihc iha ihb =>
    intro ρ; dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_wireEval tbl
      (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB])
      (congrArg pure (DynIdBase.elimDynExpr_eval L idA idB (.caseSum c a b) ρ)) ?_
    simp only [wireEval, ihc ρ]
    refine bind_congr fun sv => ?_
    cases sv with
    | inl xv => dsimp only [wireEval, Expr.eval, env_get_zero, env_get_succ]; rw [wireEval_lift1_wk1, wireEval_lift1_wk1]; exact iha (.cons xv ρ)
    | inr yv => dsimp only [wireEval, Expr.eval, env_get_zero, env_get_succ]; rw [wireEval_lift1_wk1, wireEval_lift1_wk1]; exact ihb (.cons yv ρ)
  | findB K a b iha ihb | anyB K a b iha ihb | mapB K a b iha ihb =>
    intro ρ; dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_wireEval tbl
      (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB]) ?_ ?_
    · first
      | exact congrArg pure (DynIdBase.elimDynExpr_eval L idA idB (.findB K a b) ρ)
      | exact congrArg pure (DynIdBase.elimDynExpr_eval L idA idB (.anyB K a b) ρ)
      | exact congrArg pure (DynIdBase.elimDynExpr_eval L idA idB (.mapB K a b) ρ)
    · simp only [wireEval, iha ρ]
      refine bind_congr fun xs => ?_
      dsimp only [Expr.eval, env_get_zero, env_get_succ]
      rw [wireEval_lift1_wk1_append _ (liftE I Emb tbl stbl (instDynExpr L idA idB b)) xs ρ _
        (fun x => ihb (.cons x ρ))]
  | foldrB K a b c iha ihb ihc =>
    intro ρ; dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_wireEval tbl
      (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB])
      (congrArg pure (DynIdBase.elimDynExpr_eval L idA idB (.foldrB K a b c) ρ)) ?_
    simp only [wireEval, iha ρ]
    refine bind_congr fun xs => bind_congr fun rev => ?_
    dsimp only [Comp.wk2]; rw [wireEval_wk2, wireEval_wk2, ihb ρ]
    refine bind_congr fun zv => ?_
    dsimp only [Expr.eval, env_get_zero, env_get_succ]
    rw [wireEval_lift2_wk3_append _ (liftE I Emb tbl stbl (instDynExpr L idA idB c)) zv rev xs ρ _
      (fun x acc => ihc (.cons x (.cons acc ρ)))]
  | tset c a b ihc iha ihb =>
    intro ρ; dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_wireEval tbl
      (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB])
      (congrArg pure (DynIdBase.elimDynExpr_eval L idA idB (.tset c a b) ρ)) ?_
    simp only [wireEval, ihc ρ]
    refine bind_congr fun _ => ?_; rw [wireEval_wk1, wireEval_wk1, iha ρ]
    refine bind_congr fun _ => ?_; rw [wireEval_wk2, wireEval_wk2, ihb ρ]; rfl
  | op o a iha =>
    intro ρ
    rcases o with o | (isB | odd)
    · dsimp only [dynExtOps] at a iha ⊢
      dsimp only [elimDynExpr, instDynExpr, liftE]
      by_cases ho : (tbl o).isSome = true
      · simp only [ho, ↓reduceDIte, wireEval, iha ρ]
        refine bind_congr fun xv => ?_
        dsimp only [Expr.eval, env_get_zero, env_get_succ]
        exact bind_congr fun rv => congrArg pure
          ((postE_eval_any ((tbl o).get ho) rv xv _).trans (postE_eval_any ((tbl o).get ho) rv xv ρ).symm)
      · simp only [ho, Bool.false_eq_true, ↓reduceDIte]
        refine guardQ_wireEval tbl
          (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB a])
          (by simp only [wireEval, Expr.eval, DynIdBase.elimDynExpr_eval L idA idB a ρ])
          (by simp only [wireEval, iha ρ]; rfl)
    · by_cases hq : qFree tbl (instDynExpr L idA idB (.op (Sum.inr (.idKey isB)) a)) = true
      · rw [liftE_of_qFree I Emb tbl stbl _ ((qFree_elimDynExpr_eq L tbl hPure idA idB _).trans hq),
            liftE_of_qFree I Emb tbl stbl _ hq]
        simp only [wireEval, DynIdBase.elimDynExpr_eval L idA idB (.op (Sum.inr (.idKey isB)) a) ρ]
      · have hqF := Bool.eq_false_iff.mpr hq
        have haF : qFree tbl (instDynExpr L idA idB a) = false := by
          dsimp only [instDynExpr] at hqF
          rwa [L.qFree_mkPure tbl hPure, L.qFree_mkPure tbl hPure] at hqF
        dsimp only [elimDynExpr, instDynExpr]
        rw [liftE_letE_rhs_qFree I Emb tbl stbl _ _
              ((qFree_elimDynExpr_eq L tbl hPure idA idB a).trans haF) (by cases isB <;> rfl),
            liftE_mkPure_not_qFree emb I Emb tbl stbl hTbl .idKeyOfPbytes _
              (by rwa [L.qFree_mkPure tbl hPure]),
            liftE_mkPure_not_qFree emb I Emb tbl stbl hTbl _ _ haF]
        simp only [wireEval, bind_assoc, pure_bind, iha ρ]
        refine bind_congr fun ⟨⟩ => congrArg pure ?_
        have hId := DynIdBase.elimDynExpr_eval L idA idB
          (.op (Sum.inr (.idKey isB))
            (show Expr (dynExtOps O) _ ((dynExtOps O).dom (Sum.inr (.idKey isB))) from .unit)) ρ
        dsimp only [elimDynExpr, instDynExpr, Expr.eval, env_get_zero, env_get_succ] at hId
        simp only [L.eval_mkPure, Expr.eval, env_get_zero] at hId ⊢; exact hId
    · by_cases hq : qFree tbl (instDynExpr L idA idB (.op (Sum.inr (.lIds66 odd)) a)) = true
      · rw [liftE_of_qFree I Emb tbl stbl _ ((qFree_elimDynExpr_eq L tbl hPure idA idB _).trans hq),
            liftE_of_qFree I Emb tbl stbl _ hq]
        simp only [wireEval, DynIdBase.elimDynExpr_eval L idA idB (.op (Sum.inr (.lIds66 odd)) a) ρ]
      · have hqF := Bool.eq_false_iff.mpr hq
        have haF : qFree tbl (instDynExpr L idA idB a) = false := by
          dsimp only [instDynExpr] at hqF; rwa [L.qFree_mkPure tbl hPure] at hqF
        change wireEval (liftE I Emb tbl stbl (.letE (elimDynExpr L a) (lidsRhsExpr L odd _))) _ = _
        dsimp only [instDynExpr]
        rw [liftE_letE_rhs_qFree I Emb tbl stbl _ _
              ((qFree_elimDynExpr_eq L tbl hPure idA idB a).trans haF)
              (qFree_lidsRhsExpr L tbl hPure odd _),
            liftE_mkPure_not_qFree emb I Emb tbl stbl hTbl _ _ haF]
        simp only [wireEval, iha ρ]
        refine bind_congr fun ⟨⟩ => congrArg pure ?_
        have hLIds := DynIdBase.elimDynExpr_eval L idA idB
          (.op (Sum.inr (.lIds66 odd))
            (show Expr (dynExtOps O) _ ((dynExtOps O).dom (Sum.inr (.lIds66 odd))) from .unit)) ρ
        change (Expr.letE .unit (lidsRhsExpr L odd _)).eval _ = _ at hLIds
        dsimp only [instDynExpr, Expr.eval, env_get_zero] at hLIds ⊢
        simp only [L.eval_mkPure, Expr.eval, env_get_zero] at hLIds ⊢; exact hLIds

theorem wireEval_liftC_elimDynComp_eq (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t)
      (ρ : Env Γ),
      wireEval (liftC I Emb tbl stbl (elimDynComp L c)) (appendEnv ρ (.cons (idA, idB) .nil)) =
        wireEval (liftC I Emb tbl stbl (instDynComp L idA idB c)) ρ := by
  have hPure := emb_qFree_pure emb tbl hTbl
  intro Γ t c
  induction c with
  | ret e => exact wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB e
  | bind c _ ihc ihk =>
    intro ρ; simp only [elimDynComp, instDynComp, liftC, wireEval, ihc ρ]
    exact bind_congr fun x => ihk (.cons x ρ)
  | ite b _ _ ihc ihd =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC]
    rw [qFree_elimDynExpr_eq L tbl hPure idA idB b]
    cases qFree tbl (instDynExpr L idA idB b)
    · simp only [Bool.false_eq_true, ↓reduceIte, wireEval,
        wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB b ρ]
      refine bind_congr fun bv => ?_
      cases bv <;> simp only [Expr.eval, env_get_zero, Comp.wk1, Bool.false_eq_true, ↓reduceIte, wireEval_wk1]
      · exact ihd ρ
      · exact ihc ρ
    · simp only [↓reduceIte, wireEval, DynIdBase.elimDynExpr_eval L idA idB b ρ]
      split_ifs <;> [exact ihc ρ; exact ihd ρ]
  | caseOpt b _ _ ihc ihd =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC]
    rw [qFree_elimDynExpr_eq L tbl hPure idA idB b]
    cases qFree tbl (instDynExpr L idA idB b)
    · simp only [Bool.false_eq_true, ↓reduceIte, wireEval,
        wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB b ρ]
      refine bind_congr fun ov => ?_
      cases ov with
      | none => dsimp only [wireEval, Expr.eval, env_get_zero, env_get_succ, Comp.wk1]; rw [wireEval_wk1, wireEval_wk1]; exact ihc ρ
      | some xv => dsimp only [wireEval, Expr.eval, env_get_zero, env_get_succ]; rw [wireEval_lift1_wk1, wireEval_lift1_wk1]; exact ihd (.cons xv ρ)
    · simp only [↓reduceIte, wireEval, DynIdBase.elimDynExpr_eval L idA idB b ρ]
      cases (instDynExpr L idA idB b).eval ρ with
      | none => exact ihc ρ
      | some xv => exact ihd (.cons xv ρ)
  | caseSum b _ _ ihc ihd =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC]
    rw [qFree_elimDynExpr_eq L tbl hPure idA idB b]
    cases qFree tbl (instDynExpr L idA idB b)
    · simp only [Bool.false_eq_true, ↓reduceIte, wireEval,
        wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB b ρ]
      refine bind_congr fun sv => ?_
      cases sv with
      | inl xv => dsimp only [wireEval, Expr.eval, env_get_zero, env_get_succ]; rw [wireEval_lift1_wk1, wireEval_lift1_wk1]; exact ihc (.cons xv ρ)
      | inr yv => dsimp only [wireEval, Expr.eval, env_get_zero, env_get_succ]; rw [wireEval_lift1_wk1, wireEval_lift1_wk1]; exact ihd (.cons yv ρ)
    · simp only [↓reduceIte, wireEval, DynIdBase.elimDynExpr_eval L idA idB b ρ]
      cases (instDynExpr L idA idB b).eval ρ with
      | inl xv => exact ihc (.cons xv ρ)
      | inr yv => exact ihd (.cons yv ρ)
  | sample s e =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC]
    rw [qFree_elimDynExpr_eq L tbl hPure idA idB e]
    by_cases hs : (stbl s).isSome = true
    · simp only [hs, ↓reduceDIte]
      cases qFree tbl (instDynExpr L idA idB e)
      · simp only [Bool.false_eq_true, ↓reduceIte, wireEval,
          wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB e ρ]
        exact bind_congr fun _ => by dsimp only [Expr.eval, env_get_zero]; rfl
      · simp only [↓reduceIte, wireEval]; erw [DynIdBase.elimDynExpr_eval L idA idB e ρ]; rfl
    · simp only [hs, Bool.false_eq_true, ↓reduceDIte]
      cases qFree tbl (instDynExpr L idA idB e)
      · simp only [Bool.false_eq_true, ↓reduceIte, wireEval,
          wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB e ρ]
        exact bind_congr fun _ => by dsimp only [Expr.eval, env_get_zero]; rfl
      · simp only [↓reduceIte, wireEval]; erw [DynIdBase.elimDynExpr_eval L idA idB e ρ]; rfl
  | query _ e =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC]
    rw [qFree_elimDynExpr_eq L tbl hPure idA idB e]
    cases qFree tbl (instDynExpr L idA idB e)
    · simp only [Bool.false_eq_true, ↓reduceIte, wireEval,
        wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB e ρ]
      exact bind_congr fun _ => by dsimp only [Expr.eval, env_get_zero]; rfl
    · simp only [↓reduceIte, wireEval]; erw [DynIdBase.elimDynExpr_eval L idA idB e ρ]; rfl
  | iter _ e body ih | findM _ e body ih | anyM _ e body ih | mapM _ e body ih =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC]
    rw [qFree_elimDynExpr_eq L tbl hPure idA idB e]
    cases qFree tbl (instDynExpr L idA idB e)
    · simp only [Bool.false_eq_true, ↓reduceIte, wireEval,
        wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB e ρ]
      refine bind_congr fun ev => ?_
      dsimp only [Expr.eval, env_get_zero, env_get_succ]
      rw [wireEval_lift1_wk1_append _ (liftC I Emb tbl stbl (instDynComp L idA idB body)) ev ρ _
        (fun a => ih (.cons a ρ))]
    · simp only [↓reduceIte, wireEval, DynIdBase.elimDynExpr_eval L idA idB e ρ]
      have hb : (fun a => wireEval (liftC I Emb tbl stbl (elimDynComp L body))
            (.cons a (appendEnv ρ (.cons (idA, idB) .nil)))) =
          fun a => wireEval (liftC I Emb tbl stbl (instDynComp L idA idB body)) (.cons a ρ) :=
        funext fun a => ih (.cons a ρ)
      rw [hb]
  | consumeFirstM _ l p mk ih =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC]
    rw [qFree_elimDynExpr_eq L tbl hPure idA idB l, qFree_elimDynExpr_eq L tbl hPure idA idB mk]
    by_cases hq : (qFree tbl (instDynExpr L idA idB l) && qFree tbl (instDynExpr L idA idB mk)) = true
    · simp only [hq, ↓reduceIte, wireEval, DynIdBase.elimDynExpr_eval L idA idB l ρ]
      have hp : (fun x => wireEval (liftC I Emb tbl stbl (elimDynComp L p))
            (.cons x (appendEnv ρ (.cons (idA, idB) .nil)))) =
          fun x => wireEval (liftC I Emb tbl stbl (instDynComp L idA idB p)) (.cons x ρ) :=
        funext fun x => ih (.cons x ρ)
      have hmk : (fun x => (elimDynExpr L mk).eval
            (.cons x (appendEnv ρ (.cons (idA, idB) .nil)))) =
          fun x => (instDynExpr L idA idB mk).eval (.cons x ρ) :=
        funext fun x => DynIdBase.elimDynExpr_eval L idA idB mk (.cons x ρ)
      rw [hp, hmk]
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, wireEval,
        wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB l ρ]
      refine bind_congr fun xs => ?_
      dsimp only [Expr.eval, env_get_zero, env_get_succ]
      rw [wireEval_consume_mk_append _ (liftE I Emb tbl stbl (instDynExpr L idA idB mk)) xs ρ _
        (fun x => wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB mk (.cons x ρ))]
      refine bind_congr fun prs => ?_
      rw [wireEval_consume_p_append _ (liftC I Emb tbl stbl (instDynComp L idA idB p)) prs xs ρ _
        (fun x => ih (.cons x ρ))]
  | foldM _ l z body ih =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC]
    rw [qFree_elimDynExpr_eq L tbl hPure idA idB l, qFree_elimDynExpr_eq L tbl hPure idA idB z]
    by_cases hq : (qFree tbl (instDynExpr L idA idB l) && qFree tbl (instDynExpr L idA idB z)) = true
    · simp only [hq, ↓reduceIte, wireEval, DynIdBase.elimDynExpr_eval L idA idB l ρ,
        DynIdBase.elimDynExpr_eval L idA idB z ρ]
      have hb : (fun x acc => wireEval (liftC I Emb tbl stbl (elimDynComp L body))
            (.cons x (.cons acc (appendEnv ρ (.cons (idA, idB) .nil))))) =
          fun x acc => wireEval (liftC I Emb tbl stbl (instDynComp L idA idB body))
            (.cons x (.cons acc ρ)) :=
        funext fun x => funext fun acc => ih (.cons x (.cons acc ρ))
      rw [hb]
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, wireEval,
        wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB l ρ]
      refine bind_congr fun xs => ?_
      dsimp only [Comp.wk1]
      rw [wireEval_wk1, wireEval_wk1, wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB z ρ]
      refine bind_congr fun zv => ?_
      dsimp only [Expr.eval, env_get_zero, env_get_succ]
      rw [wireEval_lift2_wk2_append _ (liftC I Emb tbl stbl (instDynComp L idA idB body)) zv xs ρ _
        (fun x acc => ih (.cons x (.cons acc ρ)))]

/-- Lifted `compNodes` bound: `liftE` on `elimDynExpr` is `≤ 9 * compNodes (liftE (instDynExpr ...))`. -/
theorem compNodes_liftE_elimDynExpr_le (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t),
      compNodes (liftE I Emb tbl stbl (elimDynExpr L e)) ≤
        9 * compNodes (liftE I Emb tbl stbl (instDynExpr L idA idB e)) := by
  have hPure := emb_qFree_pure emb tbl hTbl
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil =>
    simp only [elimDynExpr, instDynExpr, liftE, compNodes, exprNodes]; omega
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih | inl a ih
  | inr a ih | some a ih | len a ih | tconst a ih =>
    have ha := exprNodes_elimDynExpr_le emb idA idB a
    dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_rel tbl (fun x y => compNodes x ≤ 9 * compNodes y)
      (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB a]) ?_ ?_ <;>
      (simp only [compNodes, exprNodes]; omega)
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb | letE a b iha ihb | findB _ a b iha ihb | anyB _ a b iha ihb
  | mapB _ a b iha ihb =>
    have ha := exprNodes_elimDynExpr_le emb idA idB a
    have hb := exprNodes_elimDynExpr_le emb idA idB b
    dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_rel tbl (fun x y => compNodes x ≤ 9 * compNodes y)
      (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB]) ?_ ?_ <;>
      (simp only [compNodes, exprNodes, Comp.wk1, compNodes_renameM]; omega)
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb
  | foldrB _ c a b ihc iha ihb | tset c a b ihc iha ihb =>
    have hc := exprNodes_elimDynExpr_le emb idA idB c
    have ha := exprNodes_elimDynExpr_le emb idA idB a
    have hb := exprNodes_elimDynExpr_le emb idA idB b
    dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_rel tbl (fun x y => compNodes x ≤ 9 * compNodes y)
      (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB]) ?_ ?_ <;>
      (simp only [compNodes, exprNodes, Comp.wk1, Comp.wk2, compNodes_renameM]; omega)
  | @op Γ₀ o a iha =>
    rcases o with o | (isB | odd)
    · dsimp only [dynExtOps] at a iha ⊢
      dsimp only [elimDynExpr, instDynExpr, liftE]
      by_cases ho : (tbl o).isSome = true
      · simp only [ho, ↓reduceDIte, compNodes, exprNodes_withOpQ_postE I Emb tbl stbl o ho, exprNodes]; omega
      · simp only [ho, Bool.false_eq_true, ↓reduceDIte]
        have ha := exprNodes_elimDynExpr_le emb idA idB a
        refine guardQ_rel tbl (fun x y => compNodes x ≤ 9 * compNodes y)
          (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB a]) ?_ ?_ <;>
          (simp only [compNodes, exprNodes]; omega)
    · by_cases hq : qFree tbl (instDynExpr L idA idB (.op (Sum.inr (.idKey isB)) a)) = true
      · rw [liftE_of_qFree I Emb tbl stbl _ ((qFree_elimDynExpr_eq L tbl hPure idA idB _).trans hq),
            liftE_of_qFree I Emb tbl stbl _ hq]
        have := exprNodes_elimDynExpr_le emb idA idB (.op (Sum.inr (.idKey isB)) a)
        dsimp only [compNodes]; omega
      · have hqF := Bool.eq_false_iff.mpr hq
        have haF : qFree tbl (instDynExpr L idA idB a) = false := by
          dsimp only [instDynExpr] at hqF
          rwa [L.qFree_mkPure tbl hPure, L.qFree_mkPure tbl hPure] at hqF
        dsimp only [elimDynExpr, instDynExpr]
        rw [liftE_letE_rhs_qFree I Emb tbl stbl _ _
              ((qFree_elimDynExpr_eq L tbl hPure idA idB a).trans haF) (by cases isB <;> rfl),
            liftE_mkPure_not_qFree emb I Emb tbl stbl hTbl .idKeyOfPbytes _
              (by rwa [L.qFree_mkPure tbl hPure]),
            liftE_mkPure_not_qFree emb I Emb tbl stbl hTbl _ _ haF]
        dsimp only [compNodes]; rw [exprNodes_mkPure emb, exprNodes_mkPure emb]
        cases isB <;> simp only [↓reduceIte, Bool.false_eq_true, exprNodes] <;> omega
    · by_cases hq : qFree tbl (instDynExpr L idA idB (.op (Sum.inr (.lIds66 odd)) a)) = true
      · rw [liftE_of_qFree I Emb tbl stbl _ ((qFree_elimDynExpr_eq L tbl hPure idA idB _).trans hq),
            liftE_of_qFree I Emb tbl stbl _ hq]
        have := exprNodes_elimDynExpr_le emb idA idB (.op (Sum.inr (.lIds66 odd)) a)
        dsimp only [compNodes]; omega
      · have hqF := Bool.eq_false_iff.mpr hq
        have haF : qFree tbl (instDynExpr L idA idB a) = false := by
          dsimp only [instDynExpr] at hqF; rwa [L.qFree_mkPure tbl hPure] at hqF
        change compNodes (liftE I Emb tbl stbl (.letE (elimDynExpr L a) (lidsRhsExpr L odd _))) ≤ _
        dsimp only [instDynExpr]
        rw [liftE_letE_rhs_qFree I Emb tbl stbl _ _
              ((qFree_elimDynExpr_eq L tbl hPure idA idB a).trans haF)
              (qFree_lidsRhsExpr L tbl hPure odd _),
            liftE_mkPure_not_qFree emb I Emb tbl stbl hTbl _ _ haF]
        have hpos := compNodes_pos (liftE I Emb tbl stbl (instDynExpr L idA idB a))
        dsimp only [compNodes]
        rw [exprNodes_lidsRhsExpr emb, exprNodes_mkPure emb (.bytesLit 66 _), exprNodes]; omega

theorem compNodes_liftC_elimDynComp_le (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      compNodes (liftC I Emb tbl stbl (elimDynComp L c)) ≤
        9 * compNodes (liftC I Emb tbl stbl (instDynComp L idA idB c)) := by
  have hPure := emb_qFree_pure emb tbl hTbl
  intro Γ t c
  induction c with
  | ret e => exact compNodes_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl idA idB e
  | bind _ _ ihc ihk => simp only [elimDynComp, instDynComp, liftC, compNodes]; omega
  | sample s e =>
    have := exprNodes_elimDynExpr_le emb idA idB e
    have := compNodes_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl idA idB e
    dsimp only [elimDynComp, instDynComp, liftC]
    rw [qFree_elimDynExpr_eq L tbl hPure idA idB e]
    by_cases hs : (stbl s).isSome = true
    · simp only [hs, ↓reduceDIte]
      by_cases hq : qFree tbl (instDynExpr L idA idB e) = true
      · simp only [hq, ↓reduceIte]; erw [compNodes_withOpQ_query_s, compNodes_withOpQ_query_s]; omega
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, compNodes, exprNodes]; omega
    · simp only [hs, Bool.false_eq_true, ↓reduceDIte]
      by_cases hq : qFree tbl (instDynExpr L idA idB e) = true
      · simp only [hq, ↓reduceIte]; erw [compNodes_withOpQ_sample, compNodes_withOpQ_sample]; omega
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, compNodes, exprNodes]; omega
  | query g e =>
    have := exprNodes_elimDynExpr_le emb idA idB e
    have := compNodes_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl idA idB e
    dsimp only [elimDynComp, instDynComp, liftC]
    rw [qFree_elimDynExpr_eq L tbl hPure idA idB e]
    by_cases hq : qFree tbl (instDynExpr L idA idB e) = true
    · simp only [hq, ↓reduceIte]; erw [compNodes_withOpQ_query_g, compNodes_withOpQ_query_g]; omega
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, compNodes, exprNodes]; omega
  | ite b _ _ _ _ | caseOpt b _ _ _ _ | caseSum b _ _ _ _
  | iter _ b _ _ | findM _ b _ _ | anyM _ b _ _ | mapM _ b _ _ =>
    have := exprNodes_elimDynExpr_le emb idA idB b
    have := compNodes_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl idA idB b
    dsimp only [elimDynComp, instDynComp, liftC]
    rw [qFree_elimDynExpr_eq L tbl hPure idA idB b]
    by_cases hq : qFree tbl (instDynExpr L idA idB b) = true
    · simp only [hq, ↓reduceIte, compNodes]; omega
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, compNodes, Comp.wk1, compNodes_renameM, exprNodes]; omega
  | consumeFirstM _ l _ mk _ | foldM _ l mk _ _ =>
    have := exprNodes_elimDynExpr_le emb idA idB l
    have := exprNodes_elimDynExpr_le emb idA idB mk
    have := compNodes_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl idA idB l
    have := compNodes_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl idA idB mk
    dsimp only [elimDynComp, instDynComp, liftC]
    rw [qFree_elimDynExpr_eq L tbl hPure idA idB l, qFree_elimDynExpr_eq L tbl hPure idA idB mk]
    by_cases hq : (qFree tbl (instDynExpr L idA idB l) && qFree tbl (instDynExpr L idA idB mk)) = true
    · simp only [hq, ↓reduceIte, compNodes]; omega
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, compNodes, Comp.wk1, compNodes_renameM, exprNodes]; omega

/-- Lifted `liftE` `.cost` transfer with exact `+ 12 * maxLIdsE e` (`+ 0` when `noLIdsE e = true`). -/
theorem cost_liftE_elimDynExpr_le (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t),
      (liftE I Emb tbl stbl (elimDynExpr L e)).cost ≤
        (liftE I Emb tbl stbl (instDynExpr L idA idB e)).cost + 12 * maxLIdsE e := by
  have hPure := emb_qFree_pure emb tbl hTbl
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil =>
    simp only [elimDynExpr, instDynExpr, liftE, Comp.cost, Expr.cost, maxLIdsE]; omega
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih | inl a ih
  | inr a ih | some a ih | len a ih | tconst a ih =>
    have ha := cost_elimDynExpr_le_add L idA idB a
    dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_rel tbl (fun x y => x.cost ≤ y.cost + 12 * maxLIdsE _)
      (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB a]) ?_ ?_ <;>
      (simp only [Comp.cost, Expr.cost, maxLIdsE]; omega)
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb | letE a b iha ihb =>
    have ha := cost_elimDynExpr_le_add L idA idB a
    have hb := cost_elimDynExpr_le_add L idA idB b
    dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_rel tbl (fun x y => x.cost ≤ y.cost + 12 * maxLIdsE _)
      (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB]) ?_ ?_ <;>
      (simp only [Comp.cost, Expr.cost, maxLIdsE, Comp.wk1, FsSimLWireBase.compCost_renameM_eq]; omega)
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb
  | tset c a b ihc iha ihb =>
    have hc := cost_elimDynExpr_le_add L idA idB c
    have ha := cost_elimDynExpr_le_add L idA idB a
    have hb := cost_elimDynExpr_le_add L idA idB b
    dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_rel tbl (fun x y => x.cost ≤ y.cost + 12 * maxLIdsE _)
      (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB]) ?_ ?_ <;>
      (simp only [Comp.cost, Expr.cost, maxLIdsE, Comp.wk1, Comp.wk2, FsSimLWireBase.compCost_renameM_eq]; omega)
  | findB K a b iha ihb | anyB K a b iha ihb | mapB K a b iha ihb =>
    have hca := cost_elimDynExpr_le_add L idA idB a
    have hcb := cost_elimDynExpr_le_add L idA idB b
    dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_rel tbl (fun x y => x.cost ≤ y.cost + 12 * maxLIdsE _)
      (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB]) ?_ ?_
    · have hm : K * ((elimDynExpr L b).cost + 1) ≤
          K * ((instDynExpr L idA idB b).cost + 1) + 12 * (K * maxLIdsE b) := by
        have := Nat.mul_le_mul_left K (Nat.add_le_add_right hcb 1); nlinarith
      simp only [Comp.cost, Expr.cost, maxLIdsE]; omega
    · have hm : K * ((liftE I Emb tbl stbl (elimDynExpr L b)).cost + 1) ≤
          K * ((liftE I Emb tbl stbl (instDynExpr L idA idB b)).cost + 1) + 12 * (K * maxLIdsE b) := by
        have := Nat.mul_le_mul_left K (Nat.add_le_add_right ihb 1); nlinarith
      simp only [Comp.cost, FsSimLWireBase.compCost_renameM_eq, Expr.cost, maxLIdsE]; omega
  | foldrB K a b c iha ihb ihc =>
    have hca := cost_elimDynExpr_le_add L idA idB a
    have hcb := cost_elimDynExpr_le_add L idA idB b
    have hcc := cost_elimDynExpr_le_add L idA idB c
    dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_rel tbl (fun x y => x.cost ≤ y.cost + 12 * maxLIdsE _)
      (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB]) ?_ ?_
    · have hm : K * ((elimDynExpr L c).cost + 1) ≤
          K * ((instDynExpr L idA idB c).cost + 1) + 12 * (K * maxLIdsE c) := by
        have := Nat.mul_le_mul_left K (Nat.add_le_add_right hcc 1); nlinarith
      simp only [Comp.cost, Expr.cost, maxLIdsE]; omega
    · have hm : K * ((liftE I Emb tbl stbl (elimDynExpr L c)).cost + 1) ≤
          K * ((liftE I Emb tbl stbl (instDynExpr L idA idB c)).cost + 1) + 12 * (K * maxLIdsE c) := by
        have := Nat.mul_le_mul_left K (Nat.add_le_add_right ihc 1); nlinarith
      simp only [Comp.cost, Comp.wk2, FsSimLWireBase.compCost_renameM_eq, Expr.cost, maxLIdsE]; omega
  | @op Γ₀ o a iha =>
    rcases o with o | (isB | odd)
    · dsimp only [dynExtOps] at a iha ⊢
      dsimp only [elimDynExpr, instDynExpr, liftE]
      by_cases ho : (tbl o).isSome = true
      · simp only [ho, ↓reduceDIte, Comp.cost, maxLIdsE, cost_withOpQ_postE I Emb tbl stbl o ho, Expr.cost]; omega
      · simp only [ho, Bool.false_eq_true, ↓reduceDIte]
        have ha := cost_elimDynExpr_le_add L idA idB a
        refine guardQ_rel tbl (fun x y => x.cost ≤ y.cost + 12 * maxLIdsE _)
          (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB a]) ?_ ?_ <;>
          (simp only [Comp.cost, Expr.cost, maxLIdsE]; omega)
    · by_cases hq : qFree tbl (instDynExpr L idA idB (.op (Sum.inr (.idKey isB)) a)) = true
      · rw [liftE_of_qFree I Emb tbl stbl _ ((qFree_elimDynExpr_eq L tbl hPure idA idB _).trans hq),
            liftE_of_qFree I Emb tbl stbl _ hq]
        have := cost_elimDynExpr_le_add L idA idB (.op (Sum.inr (.idKey isB)) a)
        dsimp only [Comp.cost]; omega
      · have hqF := Bool.eq_false_iff.mpr hq
        have haF : qFree tbl (instDynExpr L idA idB a) = false := by
          dsimp only [instDynExpr] at hqF
          rwa [L.qFree_mkPure tbl hPure, L.qFree_mkPure tbl hPure] at hqF
        dsimp only [dynExtOps] at a iha
        dsimp only [elimDynExpr, instDynExpr]
        rw [liftE_letE_rhs_qFree I Emb tbl stbl _ _
              ((qFree_elimDynExpr_eq L tbl hPure idA idB a).trans haF) (by cases isB <;> rfl),
            liftE_mkPure_not_qFree emb I Emb tbl stbl hTbl .idKeyOfPbytes _
              (by rwa [L.qFree_mkPure tbl hPure]),
            liftE_mkPure_not_qFree emb I Emb tbl stbl hTbl _ _ haF]
        dsimp only [Comp.cost, maxLIdsE]; rw [L.cost_mkPure, L.cost_mkPure]
        cases isB <;> simp only [↓reduceIte, Bool.false_eq_true, Expr.cost, AtomicPureOp.cost, PNat.val_ofNat] <;> omega
    · by_cases hq : qFree tbl (instDynExpr L idA idB (.op (Sum.inr (.lIds66 odd)) a)) = true
      · rw [liftE_of_qFree I Emb tbl stbl _ ((qFree_elimDynExpr_eq L tbl hPure idA idB _).trans hq),
            liftE_of_qFree I Emb tbl stbl _ hq]
        have := cost_elimDynExpr_le_add L idA idB (.op (Sum.inr (.lIds66 odd)) a)
        dsimp only [Comp.cost]; omega
      · have hqF := Bool.eq_false_iff.mpr hq
        have haF : qFree tbl (instDynExpr L idA idB a) = false := by
          dsimp only [instDynExpr] at hqF; rwa [L.qFree_mkPure tbl hPure] at hqF
        have hlidsLen : (CryptoGames.Ratchet.LibsignalInst.lIds (idsOf idA idB)
            (if odd then 1 else 0)).toList.length = 66 :=
          (CryptoGames.Ratchet.LibsignalInst.lIds (idsOf idA idB) (if odd then 1 else 0)).toList_length
        dsimp only [dynExtOps] at a iha
        change (liftE I Emb tbl stbl (.letE (elimDynExpr L a) (lidsRhsExpr L odd Γ₀))).cost ≤ _
        dsimp only [instDynExpr, maxLIdsE]
        rw [liftE_letE_rhs_qFree I Emb tbl stbl _ _
              ((qFree_elimDynExpr_eq L tbl hPure idA idB a).trans haF)
              (qFree_lidsRhsExpr L tbl hPure odd Γ₀),
            liftE_mkPure_not_qFree emb I Emb tbl stbl hTbl _ _ haF]
        dsimp only [Comp.cost]
        have hlr := cost_lidsRhsExpr L odd Γ₀
        rw [L.cost_mkPure (.bytesLit 66 _)]
        simp only [Expr.cost, AtomicPureOp.cost, PNat.val_ofNat, hlidsLen]; omega

theorem cost_liftC_elimDynComp_le (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      (liftC I Emb tbl stbl (elimDynComp L c)).cost ≤
        (liftC I Emb tbl stbl (instDynComp L idA idB c)).cost + 12 * maxLIdsC c := by
  have hPure := emb_qFree_pure emb tbl hTbl
  intro Γ t c
  induction c with
  | ret e => exact cost_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl idA idB e
  | bind _ _ ihc ihk => simp only [elimDynComp, instDynComp, liftC, Comp.cost, maxLIdsC]; omega
  | sample s e =>
    have := cost_elimDynExpr_le_add L idA idB e
    have := cost_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl idA idB e
    dsimp only [elimDynComp, instDynComp, liftC]
    rw [qFree_elimDynExpr_eq L tbl hPure idA idB e]
    by_cases hs : (stbl s).isSome = true
    · simp only [hs, ↓reduceDIte]
      by_cases hq : qFree tbl (instDynExpr L idA idB e) = true
      · simp only [hq, ↓reduceIte, maxLIdsC]; erw [cost_withOpQ_query_s, cost_withOpQ_query_s]; omega
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.cost, Expr.cost, maxLIdsC]; omega
    · simp only [hs, Bool.false_eq_true, ↓reduceDIte]
      by_cases hq : qFree tbl (instDynExpr L idA idB e) = true
      · simp only [hq, ↓reduceIte, maxLIdsC]; erw [cost_withOpQ_sample, cost_withOpQ_sample]; omega
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.cost, Expr.cost, maxLIdsC]; omega
  | query g e =>
    have := cost_elimDynExpr_le_add L idA idB e
    have := cost_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl idA idB e
    dsimp only [elimDynComp, instDynComp, liftC]
    rw [qFree_elimDynExpr_eq L tbl hPure idA idB e]
    by_cases hq : qFree tbl (instDynExpr L idA idB e) = true
    · simp only [hq, ↓reduceIte, maxLIdsC]; erw [cost_withOpQ_query_g, cost_withOpQ_query_g]; omega
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.cost, Expr.cost, maxLIdsC]; omega
  | ite b _ _ _ _ | caseOpt b _ _ _ _ | caseSum b _ _ _ _ =>
    have := cost_elimDynExpr_le_add L idA idB b
    have := cost_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl idA idB b
    dsimp only [elimDynComp, instDynComp, liftC]
    rw [qFree_elimDynExpr_eq L tbl hPure idA idB b]
    by_cases hq : qFree tbl (instDynExpr L idA idB b) = true
    · simp only [hq, ↓reduceIte, Comp.cost, maxLIdsC]; omega
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.cost, Comp.wk1,
        FsSimLWireBase.compCost_renameM_eq, Expr.cost, maxLIdsC]; omega
  | iter n e body ih | findM n e body ih | anyM n e body ih | mapM n e body ih =>
    have := cost_elimDynExpr_le_add L idA idB e
    have := cost_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl idA idB e
    have hm : n * ((liftC I Emb tbl stbl (elimDynComp L body)).cost + 1) ≤
        n * ((liftC I Emb tbl stbl (instDynComp L idA idB body)).cost + 1) + 12 * (n * maxLIdsC body) := by
      have := Nat.mul_le_mul_left n (Nat.add_le_add_right ih 1); nlinarith
    dsimp only [elimDynComp, instDynComp, liftC]
    rw [qFree_elimDynExpr_eq L tbl hPure idA idB e]
    by_cases hq : qFree tbl (instDynExpr L idA idB e) = true
    · simp only [hq, ↓reduceIte, Comp.cost, maxLIdsC]; omega
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.cost, FsSimLWireBase.compCost_renameM_eq,
        Expr.cost, maxLIdsC]; omega
  | consumeFirstM K l p mk ih =>
    have := cost_elimDynExpr_le_add L idA idB l
    have hmkE := cost_elimDynExpr_le_add L idA idB mk
    have := cost_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl idA idB l
    have hmkC := cost_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl idA idB mk
    dsimp only [elimDynComp, instDynComp, liftC]
    rw [qFree_elimDynExpr_eq L tbl hPure idA idB l, qFree_elimDynExpr_eq L tbl hPure idA idB mk]
    by_cases hq : (qFree tbl (instDynExpr L idA idB l) && qFree tbl (instDynExpr L idA idB mk)) = true
    · have hm : K * ((liftC I Emb tbl stbl (elimDynComp L p)).cost + (elimDynExpr L mk).cost + 1) ≤
          K * ((liftC I Emb tbl stbl (instDynComp L idA idB p)).cost +
            (instDynExpr L idA idB mk).cost + 1) + 12 * (K * (maxLIdsC p + maxLIdsE mk)) := by
        have := Nat.mul_le_mul_left K (Nat.add_le_add_right (Nat.add_le_add ih hmkE) 1); nlinarith
      simp only [hq, ↓reduceIte, Comp.cost, maxLIdsC]; omega
    · have hmMk : K * (((liftE I Emb tbl stbl (elimDynExpr L mk)).cost + 4) + 1) ≤
          K * (((liftE I Emb tbl stbl (instDynExpr L idA idB mk)).cost + 4) + 1) +
            12 * (K * maxLIdsE mk) := by
        have := Nat.mul_le_mul_left K (Nat.add_le_add_right (Nat.add_le_add_right hmkC 4) 1); nlinarith
      have hmP : K * ((2 + (liftC I Emb tbl stbl (elimDynComp L p)).cost + 1) + 4 + 1) ≤
          K * ((2 + (liftC I Emb tbl stbl (instDynComp L idA idB p)).cost + 1) + 4 + 1) +
            12 * (K * maxLIdsC p) := by
        have := Nat.mul_le_mul_left K (Nat.add_le_add_right (Nat.add_le_add_right
          (Nat.add_le_add_right (Nat.add_le_add_left ih 2) 1) 4) 1); nlinarith
      simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.cost,
        FsSimLWireBase.compCost_renameM_eq, Expr.cost, maxLIdsC]; nlinarith
  | foldM K l z body ih =>
    have := cost_elimDynExpr_le_add L idA idB l
    have := cost_elimDynExpr_le_add L idA idB z
    have := cost_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl idA idB l
    have := cost_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl idA idB z
    have hm : K * ((liftC I Emb tbl stbl (elimDynComp L body)).cost + 1) ≤
        K * ((liftC I Emb tbl stbl (instDynComp L idA idB body)).cost + 1) + 12 * (K * maxLIdsC body) := by
      have := Nat.mul_le_mul_left K (Nat.add_le_add_right ih 1); nlinarith
    dsimp only [elimDynComp, instDynComp, liftC]
    rw [qFree_elimDynExpr_eq L tbl hPure idA idB l, qFree_elimDynExpr_eq L tbl hPure idA idB z]
    by_cases hq : (qFree tbl (instDynExpr L idA idB l) && qFree tbl (instDynExpr L idA idB z)) = true
    · simp only [hq, ↓reduceIte, Comp.cost, maxLIdsC]; omega
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.cost, Comp.wk1,
        FsSimLWireBase.compCost_renameM_eq, Expr.cost, maxLIdsC]; omega

/-- Lifted `compQFit` equivalence across `elimDynExpr` / `instDynExpr`. -/
theorem compQFit_liftE_elimDynExpr_iff
    (A : AnsPred (withOpQ I Emb tbl stbl))
    (Q : ∀ g : (withOpQ I Emb tbl stbl).Tag, ((withOpQ I Emb tbl stbl).dom g).denote → Prop)
    (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t)
      (ρ : Env Γ),
      compQFit A Q (liftE I Emb tbl stbl (elimDynExpr L e)) (appendEnv ρ (.cons (idA, idB) .nil)) ↔
        compQFit A Q (liftE I Emb tbl stbl (instDynExpr L idA idB e)) ρ := by
  have hPure := emb_qFree_pure emb tbl hTbl
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; simp [elimDynExpr, instDynExpr, liftE, compQFit]
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih | inl a ih
  | inr a ih | some a ih | len a ih | tconst a ih =>
    intro ρ; dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_compQFit tbl
      (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB a])
      (by simp only [compQFit, wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB a ρ, ih ρ])
  | letE a b iha ihb =>
    intro ρ; dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_compQFit tbl
      (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB]) ?_
    simp only [compQFit, wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB a ρ]
    exact and_congr (iha ρ) (forall_congr' fun x => imp_congr_right fun _ => ihb (.cons x ρ))
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
    intro ρ; dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_compQFit tbl
      (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB]) ?_
    simp only [compQFit, wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB a ρ, iha ρ]
    refine and_congr_right fun _ => forall_congr' fun _ => imp_congr_right fun _ => ?_
    simp only [Comp.wk1, wireEval_wk1, compQFit_wk1, ihb ρ, imp_true_iff, and_true]
  | ite c a b ihc iha ihb =>
    intro ρ; dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_compQFit tbl
      (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB]) ?_
    simp only [compQFit, wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB c ρ, ihc ρ]
    refine and_congr_right fun _ => forall_congr' fun _ => imp_congr_right fun _ => ?_
    dsimp only [Expr.eval, env_get_zero, env_get_succ, Comp.wk1]
    split_ifs <;> simp only [compQFit_wk1, iha ρ, ihb ρ]
  | caseOpt c a b ihc iha ihb =>
    intro ρ; dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_compQFit tbl
      (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB]) ?_
    simp only [compQFit, wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB c ρ, ihc ρ]
    refine and_congr_right fun _ => forall_congr' fun ov => imp_congr_right fun _ => ?_
    cases ov with
    | none => dsimp only [Expr.eval, env_get_zero, env_get_succ, Comp.wk1]; rw [compQFit_wk1, compQFit_wk1]; exact iha ρ
    | some xv => dsimp only [Expr.eval, env_get_zero, env_get_succ]; rw [compQFit_lift1_wk1, compQFit_lift1_wk1]; exact ihb (.cons xv ρ)
  | caseSum c a b ihc iha ihb =>
    intro ρ; dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_compQFit tbl
      (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB]) ?_
    simp only [compQFit, wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB c ρ, ihc ρ]
    refine and_congr_right fun _ => forall_congr' fun sv => imp_congr_right fun _ => ?_
    cases sv with
    | inl xv => dsimp only [Expr.eval, env_get_zero, env_get_succ]; rw [compQFit_lift1_wk1, compQFit_lift1_wk1]; exact iha (.cons xv ρ)
    | inr yv => dsimp only [Expr.eval, env_get_zero, env_get_succ]; rw [compQFit_lift1_wk1, compQFit_lift1_wk1]; exact ihb (.cons yv ρ)
  | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb =>
    intro ρ; dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_compQFit tbl
      (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB]) ?_
    simp only [compQFit, wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB a ρ, iha ρ]
    refine and_congr_right fun _ => forall_congr' fun _ => imp_congr_right fun _ =>
      forall_congr' fun x => imp_congr_right fun _ => ?_
    rw [compQFit_lift1_wk1, compQFit_lift1_wk1]; exact ihb (.cons x ρ)
  | foldrB _ a b c iha ihb ihc =>
    intro ρ; dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_compQFit tbl
      (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB]) ?_
    simp only [compQFit, wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB a ρ, iha ρ]
    refine and_congr_right fun _ => forall_congr' fun xs => imp_congr_right fun _ =>
      and_congr_right fun _ => forall_congr' fun rev => imp_congr_right fun _ => ?_
    simp only [Comp.wk2, wireEval_wk2, compQFit_wk2,
      wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB b ρ, ihb ρ]
    refine and_congr_right fun _ => forall_congr' fun zv => imp_congr_right fun _ => ?_
    dsimp only [Expr.eval, env_get_zero, env_get_succ]
    rw [wireEval_lift2_wk3_append _ (liftE I Emb tbl stbl (instDynExpr L idA idB c)) zv rev xs ρ _
      (fun x acc =>
        wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB c (.cons x (.cons acc ρ)))]
    refine forall_congr' fun _ => imp_congr_right fun _ => forall_congr' fun x =>
      imp_congr_right fun _ => forall_congr' fun acc => imp_congr_right fun _ => ?_
    rw [compQFit_lift2_wk3, compQFit_lift2_wk3]; exact ihc (.cons x (.cons acc ρ))
  | tset c a b ihc iha ihb =>
    intro ρ; dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_compQFit tbl
      (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB]) ?_
    simp only [compQFit, wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB c ρ, ihc ρ]
    refine and_congr_right fun _ => forall_congr' fun _ => imp_congr_right fun _ => ?_
    simp only [Comp.wk1, Comp.wk2, wireEval_wk1, compQFit_wk1,
      wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB a ρ, iha ρ]
    refine and_congr_right fun _ => forall_congr' fun _ => imp_congr_right fun _ => ?_
    simp only [wireEval_wk2, compQFit_wk2,
      wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB b ρ, ihb ρ]
  | op o a iha =>
    intro ρ
    rcases o with o | (isB | odd)
    · dsimp only [dynExtOps] at a iha ⊢
      dsimp only [elimDynExpr, instDynExpr, liftE]
      by_cases ho : (tbl o).isSome = true
      · simp only [ho, ↓reduceDIte, compQFit,
          wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB a ρ]
        refine and_congr (iha ρ) (forall_congr' fun _ => imp_congr_right fun _ => ?_)
        dsimp only [Expr.eval, env_get_zero]; rfl
      · simp only [ho, Bool.false_eq_true, ↓reduceDIte]
        refine guardQ_compQFit tbl
          (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB a])
          (by simp only [compQFit, wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB a ρ, iha ρ])
    · by_cases hq : qFree tbl (instDynExpr L idA idB (.op (Sum.inr (.idKey isB)) a)) = true
      · rw [liftE_of_qFree I Emb tbl stbl _ ((qFree_elimDynExpr_eq L tbl hPure idA idB _).trans hq),
            liftE_of_qFree I Emb tbl stbl _ hq]; rfl
      · have hqF := Bool.eq_false_iff.mpr hq
        have haF : qFree tbl (instDynExpr L idA idB a) = false := by
          dsimp only [instDynExpr] at hqF
          rwa [L.qFree_mkPure tbl hPure, L.qFree_mkPure tbl hPure] at hqF
        dsimp only [elimDynExpr, instDynExpr]
        rw [liftE_letE_rhs_qFree I Emb tbl stbl _ _
              ((qFree_elimDynExpr_eq L tbl hPure idA idB a).trans haF) (by cases isB <;> rfl),
            liftE_mkPure_not_qFree emb I Emb tbl stbl hTbl .idKeyOfPbytes _
              (by rwa [L.qFree_mkPure tbl hPure]),
            liftE_mkPure_not_qFree emb I Emb tbl stbl hTbl _ _ haF]
        simp only [compQFit, iha ρ, imp_true_iff, and_true]
    · by_cases hq : qFree tbl (instDynExpr L idA idB (.op (Sum.inr (.lIds66 odd)) a)) = true
      · rw [liftE_of_qFree I Emb tbl stbl _ ((qFree_elimDynExpr_eq L tbl hPure idA idB _).trans hq),
            liftE_of_qFree I Emb tbl stbl _ hq]; rfl
      · have hqF := Bool.eq_false_iff.mpr hq
        have haF : qFree tbl (instDynExpr L idA idB a) = false := by
          dsimp only [instDynExpr] at hqF; rwa [L.qFree_mkPure tbl hPure] at hqF
        change compQFit A Q (liftE I Emb tbl stbl (.letE (elimDynExpr L a) (lidsRhsExpr L odd _))) _ ↔ _
        dsimp only [instDynExpr]
        rw [liftE_letE_rhs_qFree I Emb tbl stbl _ _
              ((qFree_elimDynExpr_eq L tbl hPure idA idB a).trans haF)
              (qFree_lidsRhsExpr L tbl hPure odd _),
            liftE_mkPure_not_qFree emb I Emb tbl stbl hTbl _ _ haF]
        simp only [compQFit, iha ρ, imp_true_iff, and_true]

theorem compQFit_liftC_elimDynComp_iff
    (A : AnsPred (withOpQ I Emb tbl stbl))
    (Q : ∀ g : (withOpQ I Emb tbl stbl).Tag, ((withOpQ I Emb tbl stbl).dom g).denote → Prop)
    (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t)
      (ρ : Env Γ),
      compQFit A Q (liftC I Emb tbl stbl (elimDynComp L c)) (appendEnv ρ (.cons (idA, idB) .nil)) ↔
        compQFit A Q (liftC I Emb tbl stbl (instDynComp L idA idB c)) ρ := by
  have hPure := emb_qFree_pure emb tbl hTbl
  intro Γ t c
  induction c with
  | ret e => exact compQFit_liftE_elimDynExpr_iff emb I Emb tbl stbl hTbl A Q idA idB e
  | bind c _ ihc ihk =>
    intro ρ
    simp only [elimDynComp, instDynComp, liftC, compQFit,
      wireEval_liftC_elimDynComp_eq emb I Emb tbl stbl hTbl idA idB c ρ]
    exact and_congr (ihc ρ) (forall_congr' fun x => imp_congr_right fun _ => ihk (.cons x ρ))
  | ite b _ _ ihc ihd =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC]
    rw [qFree_elimDynExpr_eq L tbl hPure idA idB b]
    cases qFree tbl (instDynExpr L idA idB b)
    · simp only [Bool.false_eq_true, ↓reduceIte, compQFit,
        wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB b ρ,
        compQFit_liftE_elimDynExpr_iff emb I Emb tbl stbl hTbl A Q idA idB b ρ]
      refine and_congr_right fun _ => forall_congr' fun _ => imp_congr_right fun _ => ?_
      dsimp only [Expr.eval, env_get_zero, env_get_succ, Comp.wk1]
      split_ifs <;> simp only [compQFit_wk1, ihc ρ, ihd ρ]
    · simp only [↓reduceIte, compQFit, DynIdBase.elimDynExpr_eval L idA idB b ρ]
      split_ifs <;> [exact ihc ρ; exact ihd ρ]
  | caseOpt b _ _ ihc ihd =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC]
    rw [qFree_elimDynExpr_eq L tbl hPure idA idB b]
    cases qFree tbl (instDynExpr L idA idB b)
    · simp only [Bool.false_eq_true, ↓reduceIte, compQFit,
        wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB b ρ,
        compQFit_liftE_elimDynExpr_iff emb I Emb tbl stbl hTbl A Q idA idB b ρ]
      refine and_congr_right fun _ => forall_congr' fun ov => imp_congr_right fun _ => ?_
      cases ov with
      | none => dsimp only [Expr.eval, env_get_zero, env_get_succ, Comp.wk1]; rw [compQFit_wk1, compQFit_wk1]; exact ihc ρ
      | some xv => dsimp only [Expr.eval, env_get_zero, env_get_succ]; rw [compQFit_lift1_wk1, compQFit_lift1_wk1]; exact ihd (.cons xv ρ)
    · simp only [↓reduceIte, compQFit, DynIdBase.elimDynExpr_eval L idA idB b ρ]
      cases (instDynExpr L idA idB b).eval ρ with
      | none => exact ihc ρ
      | some xv => exact ihd (.cons xv ρ)
  | caseSum b _ _ ihc ihd =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC]
    rw [qFree_elimDynExpr_eq L tbl hPure idA idB b]
    cases qFree tbl (instDynExpr L idA idB b)
    · simp only [Bool.false_eq_true, ↓reduceIte, compQFit,
        wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB b ρ,
        compQFit_liftE_elimDynExpr_iff emb I Emb tbl stbl hTbl A Q idA idB b ρ]
      refine and_congr_right fun _ => forall_congr' fun sv => imp_congr_right fun _ => ?_
      cases sv with
      | inl xv => dsimp only [Expr.eval, env_get_zero, env_get_succ]; rw [compQFit_lift1_wk1, compQFit_lift1_wk1]; exact ihc (.cons xv ρ)
      | inr yv => dsimp only [Expr.eval, env_get_zero, env_get_succ]; rw [compQFit_lift1_wk1, compQFit_lift1_wk1]; exact ihd (.cons yv ρ)
    · simp only [↓reduceIte, compQFit, DynIdBase.elimDynExpr_eval L idA idB b ρ]
      cases (instDynExpr L idA idB b).eval ρ with
      | inl xv => exact ihc (.cons xv ρ)
      | inr yv => exact ihd (.cons yv ρ)
  | sample s e =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC]
    rw [qFree_elimDynExpr_eq L tbl hPure idA idB e]
    by_cases hs : (stbl s).isSome = true
    · simp only [hs, ↓reduceDIte]
      cases qFree tbl (instDynExpr L idA idB e)
      · simp only [Bool.false_eq_true, ↓reduceIte, compQFit,
          wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB e ρ,
          compQFit_liftE_elimDynExpr_iff emb I Emb tbl stbl hTbl A Q idA idB e ρ]
        refine and_congr_right fun _ => forall_congr' fun _ => imp_congr_right fun _ => ?_
        dsimp only [Expr.eval, env_get_zero]; rfl
      · simp only [↓reduceIte, compQFit]; erw [DynIdBase.elimDynExpr_eval L idA idB e ρ]; rfl
    · simp only [hs, Bool.false_eq_true, ↓reduceDIte]
      cases qFree tbl (instDynExpr L idA idB e)
      · simp only [Bool.false_eq_true, ↓reduceIte, compQFit,
          compQFit_liftE_elimDynExpr_iff emb I Emb tbl stbl hTbl A Q idA idB e ρ,
          imp_true_iff, and_true]
      · simp only [↓reduceIte, compQFit]
  | query _ e =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC]
    rw [qFree_elimDynExpr_eq L tbl hPure idA idB e]
    cases qFree tbl (instDynExpr L idA idB e)
    · simp only [Bool.false_eq_true, ↓reduceIte, compQFit,
        wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB e ρ,
        compQFit_liftE_elimDynExpr_iff emb I Emb tbl stbl hTbl A Q idA idB e ρ]
      refine and_congr_right fun _ => forall_congr' fun _ => imp_congr_right fun _ => ?_
      dsimp only [Expr.eval, env_get_zero]; rfl
    · simp only [↓reduceIte, compQFit]; erw [DynIdBase.elimDynExpr_eval L idA idB e ρ]; rfl
  | iter _ e body ih =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC]
    rw [qFree_elimDynExpr_eq L tbl hPure idA idB e]
    cases qFree tbl (instDynExpr L idA idB e)
    · simp only [Bool.false_eq_true, ↓reduceIte, compQFit,
        wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB e ρ,
        compQFit_liftE_elimDynExpr_iff emb I Emb tbl stbl hTbl A Q idA idB e ρ]
      refine and_congr_right fun _ => forall_congr' fun ev => imp_congr_right fun _ => ?_
      dsimp only [Expr.eval, env_get_zero, env_get_succ]
      rw [wireEval_lift1_wk1_append _ (liftC I Emb tbl stbl (instDynComp L idA idB body)) ev ρ _
        (fun a => wireEval_liftC_elimDynComp_eq emb I Emb tbl stbl hTbl idA idB body (.cons a ρ))]
      refine forall_congr' fun _ => imp_congr_right fun _ => forall_congr' fun a =>
        imp_congr_right fun _ => ?_
      rw [compQFit_lift1_wk1, compQFit_lift1_wk1]; exact ih (.cons a ρ)
    · have hbw : (fun a => wireEval (liftC I Emb tbl stbl (elimDynComp L body))
            (.cons a (appendEnv ρ (.cons (idA, idB) .nil)))) =
          fun a => wireEval (liftC I Emb tbl stbl (instDynComp L idA idB body)) (.cons a ρ) :=
        funext fun a => wireEval_liftC_elimDynComp_eq emb I Emb tbl stbl hTbl idA idB body (.cons a ρ)
      simp only [↓reduceIte, compQFit, DynIdBase.elimDynExpr_eval L idA idB e ρ, hbw]
      exact forall_congr' fun _ => imp_congr_right fun _ => forall_congr' fun a =>
        imp_congr_right fun _ => ih (.cons a ρ)
  | findM _ l _ ih | anyM _ l _ ih | mapM _ l _ ih =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC]
    rw [qFree_elimDynExpr_eq L tbl hPure idA idB l]
    cases qFree tbl (instDynExpr L idA idB l)
    · simp only [Bool.false_eq_true, ↓reduceIte, compQFit,
        wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB l ρ,
        compQFit_liftE_elimDynExpr_iff emb I Emb tbl stbl hTbl A Q idA idB l ρ]
      refine and_congr_right fun _ => forall_congr' fun _ => imp_congr_right fun _ =>
        forall_congr' fun x => imp_congr_right fun _ => ?_
      rw [compQFit_lift1_wk1, compQFit_lift1_wk1]; exact ih (.cons x ρ)
    · simp only [↓reduceIte, compQFit, DynIdBase.elimDynExpr_eval L idA idB l ρ]
      exact forall_congr' fun x => imp_congr_right fun _ => ih (.cons x ρ)
  | consumeFirstM _ l _ mk ih =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC]
    rw [qFree_elimDynExpr_eq L tbl hPure idA idB l, qFree_elimDynExpr_eq L tbl hPure idA idB mk]
    by_cases hq : (qFree tbl (instDynExpr L idA idB l) && qFree tbl (instDynExpr L idA idB mk)) = true
    · simp only [hq, ↓reduceIte, compQFit, DynIdBase.elimDynExpr_eval L idA idB l ρ]
      exact forall_congr' fun x => imp_congr_right fun _ => ih (.cons x ρ)
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, compQFit,
        wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB l ρ,
        compQFit_liftE_elimDynExpr_iff emb I Emb tbl stbl hTbl A Q idA idB l ρ]
      refine and_congr_right fun _ => forall_congr' fun xs => imp_congr_right fun _ => ?_
      dsimp only [wireEval, Expr.eval, env_get_zero, env_get_succ]
      rw [wireEval_consume_mk_append _ (liftE I Emb tbl stbl (instDynExpr L idA idB mk)) xs ρ _
        (fun x => wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB mk (.cons x ρ))]
      refine and_congr ?_ (forall_congr' fun _ => imp_congr_right fun _ => ?_)
      · refine forall_congr' fun x => imp_congr_right fun _ => ?_
        rw [compQFit_lift1_wk1, compQFit_lift1_wk1, wireEval_lift1_wk1, wireEval_lift1_wk1,
          cons_appendEnv, wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB mk (.cons x ρ)]
        exact and_congr_left fun _ =>
          compQFit_liftE_elimDynExpr_iff emb I Emb tbl stbl hTbl A Q idA idB mk (.cons x ρ)
      · refine and_congr ?_ (by simp)
        refine forall_congr' fun _ => imp_congr_right fun _ =>
          and_congr_right fun _ => forall_congr' fun x' => imp_congr_right fun _ => ?_
        rw [compQFit_lift1_wk3, compQFit_lift1_wk3]; exact ih (.cons x' ρ)
  | foldM _ l z body ih =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC]
    rw [qFree_elimDynExpr_eq L tbl hPure idA idB l, qFree_elimDynExpr_eq L tbl hPure idA idB z]
    by_cases hq : (qFree tbl (instDynExpr L idA idB l) && qFree tbl (instDynExpr L idA idB z)) = true
    · have hbw : (fun x acc => wireEval (liftC I Emb tbl stbl (elimDynComp L body))
            (.cons x (.cons acc (appendEnv ρ (.cons (idA, idB) .nil))))) =
          fun x acc => wireEval (liftC I Emb tbl stbl (instDynComp L idA idB body))
            (.cons x (.cons acc ρ)) :=
        funext fun x => funext fun acc =>
          wireEval_liftC_elimDynComp_eq emb I Emb tbl stbl hTbl idA idB body (.cons x (.cons acc ρ))
      simp only [hq, ↓reduceIte, compQFit, DynIdBase.elimDynExpr_eval L idA idB l ρ,
        DynIdBase.elimDynExpr_eval L idA idB z ρ, hbw]
      exact forall_congr' fun _ => imp_congr_right fun _ => forall_congr' fun x =>
        imp_congr_right fun _ => forall_congr' fun acc => imp_congr_right fun _ =>
          ih (.cons x (.cons acc ρ))
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, compQFit,
        wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB l ρ,
        compQFit_liftE_elimDynExpr_iff emb I Emb tbl stbl hTbl A Q idA idB l ρ]
      refine and_congr_right fun _ => forall_congr' fun xs => imp_congr_right fun _ => ?_
      simp only [Comp.wk1, wireEval_wk1, compQFit_wk1,
        wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB z ρ,
        compQFit_liftE_elimDynExpr_iff emb I Emb tbl stbl hTbl A Q idA idB z ρ]
      refine and_congr_right fun _ => forall_congr' fun zv => imp_congr_right fun _ => ?_
      dsimp only [Expr.eval, env_get_zero, env_get_succ]
      rw [wireEval_lift2_wk2_append _ (liftC I Emb tbl stbl (instDynComp L idA idB body)) zv xs ρ _
        (fun x acc =>
          wireEval_liftC_elimDynComp_eq emb I Emb tbl stbl hTbl idA idB body (.cons x (.cons acc ρ)))]
      refine forall_congr' fun _ => imp_congr_right fun _ => forall_congr' fun x =>
        imp_congr_right fun _ => forall_congr' fun acc => imp_congr_right fun _ => ?_
      rw [compQFit_lift2_wk2, compQFit_lift2_wk2]; exact ih (.cons x (.cons acc ρ))

end LiftedTransfers

end Computational.Proofs.WordRAM.Session.ElimDynTransferEval
