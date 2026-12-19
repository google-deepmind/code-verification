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
meta import Lean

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
open MainSecurity (Fits)
open _root_.ReductionDsl (AtomicPureOp Comp Env Expr Iface Ops Sig Ty atomicFig8Ops atomicFsOps
  atomicSessionOps atomicSig)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed guardQ liftC liftE qFree
  withOpQ)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW opFitsK wireEval)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT PureOpLift appendEnv botVar dynExtOps
  elimDynComp elimDynExpr instDynComp instDynExpr noLIdsC noLIdsE pureOpLiftFig8 pureOpLiftFs
  pureOpLiftSession qFree_elimDynExpr_eq)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (cDepth cDepth_renameM
  compNodes_renameM compQFit_lift1_wk1 compQFit_lift1_wk3 compQFit_lift2_wk2 compQFit_lift2_wk3
  compQFit_wk1 compQFit_wk2 cons_appendEnv eDepth env_get_succ env_get_zero postE_eDepth
  postE_eval_any postE_exprNodes wireEval_consume_mk_append wireEval_consume_p_append
  wireEval_lift1_wk1 wireEval_lift1_wk1_append wireEval_lift2_wk2_append wireEval_lift2_wk3_append
  wireEval_wk1 wireEval_wk2)

namespace Computational.Proofs.WordRAM.Session.ElimDynTransferEval

section PmOmega
open Lean Meta Elab Tactic

private meta def isArithType (e : Expr) : Bool :=
  let b := e.getForallBody
  b.isAppOf ``Eq || b.isAppOf ``Ne || b.isAppOf ``LE.le || b.isAppOf ``LT.lt ||
  b.isAppOf ``GE.ge || b.isAppOf ``GT.gt || b.isAppOf ``And || b.isAppOf ``Or ||
  b.isAppOf ``Not || b.isAppOf ``False

private meta def collectFVars (e : Expr) : Std.HashSet FVarId :=
  (Lean.collectFVars {} e).fvarIds.foldl (init := {}) fun s id => s.insert id

private meta def hasIntersection (a b : Std.HashSet FVarId) : Bool :=
  a.fold (init := false) fun acc k => acc || b.contains k

private meta def fvarsSubset (a b : Std.HashSet FVarId) : Bool :=
  a.fold (init := true) fun acc k => acc && b.contains k

private meta def tryPrunedOmega (keep : Std.HashSet FVarId) : TacticM Bool := do
  let s ← saveState
  try
    let g ← getMainGoal
    let lctx ← g.withContext getLCtx
    let mut toClear : Array FVarId := #[]
    for ldecl in lctx do
      if !ldecl.isImplementationDetail && !keep.contains ldecl.fvarId then
        toClear := toClear.push ldecl.fvarId
    let g' ← g.tryClearMany toClear
    replaceMainGoal [g']
    evalTactic (← `(tactic| omega))
    return true
  catch _ =>
    restoreState s
    return false

private meta def pmOmegaCore : TacticM Unit := do
  let g ← getMainGoal
  let (seed0, allArith) ← g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    let seed0 := collectFVars tgt
    let lctx ← getLCtx
    let mut allArith : Array (FVarId × Std.HashSet FVarId) := #[]
    for ldecl in lctx do
      if !ldecl.isImplementationDetail then
        let ty ← instantiateMVars ldecl.type
        if isArithType ty then
          allArith := allArith.push (ldecl.fvarId, collectFVars ty)
    return (seed0, allArith)
  if ← tryPrunedOmega seed0 then return
  let mut t1s := seed0
  for (id, fvs) in allArith do
    if fvarsSubset fvs seed0 then t1s := t1s.insert id
  if ← tryPrunedOmega t1s then return
  let mut t1a := t1s
  for (id, fvs) in allArith do
    if hasIntersection fvs seed0 then t1a := t1a.insert id
  if ← tryPrunedOmega t1a then return
  let mut t1 := t1a
  for (id, fvs) in allArith do
    if hasIntersection fvs seed0 then
      t1 := t1.insert id
      for v in fvs do t1 := t1.insert v
  if ← tryPrunedOmega t1 then return
  let mut t2 := t1
  for (id, fvs) in allArith do
    if hasIntersection fvs t1 then
      t2 := t2.insert id
      for v in fvs do t2 := t2.insert v
  if ← tryPrunedOmega t2 then return
  evalTactic (← `(tactic| omega))

end PmOmega

local elab "pm_omega" : tactic => pmOmegaCore

/-! ### `maxLIdsE` / `maxLIdsC`, `PureOpEmb`, and Pure `elimDynExpr` Bounds -/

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
  intro Γ t e; induction e with
  | op o _ iha => rcases o with _ | (_ | _) <;> [exact iha; exact iha; exact fun h => nomatch h]
  | _ => intro h; simp only [noLIdsE, Bool.and_eq_true] at h; simp [maxLIdsE, *]

theorem maxLIdsC_eq_zero_of_noLIds {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      noLIdsC c = true → maxLIdsC c = 0 := by
  intro Γ t c; induction c with
  | _ =>
    intro h; simp only [noLIdsC, Bool.and_eq_true] at h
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
    (R : Comp O I' Γ₁ t → Comp O I' Γ₂ t → Prop) (hq : qFree tbl e₁ = qFree tbl e₂)
    (hT : R (.ret e₁) (.ret e₂)) (hF : R c₁ c₂) :
    R (guardQ tbl e₁ c₁) (guardQ tbl e₂ c₂) := by
  unfold guardQ; rw [hq]; cases qFree tbl e₂ <;> simpa using ‹_›

private theorem guardQ_compQFit {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {I' : Iface S T'} (tbl : OpQTbl O T') {Γ₁ Γ₂ : List (Ty S)} {t : Ty S}
    {A : AnsPred I'} {Q : ∀ g : I'.Tag, (I'.dom g).denote → Prop}
    {e₁ : Expr O Γ₁ t} {e₂ : Expr O Γ₂ t} {c₁ : Comp O I' Γ₁ t} {c₂ : Comp O I' Γ₂ t}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂} (hq : qFree tbl e₁ = qFree tbl e₂)
    (hF : compQFit A Q c₁ ρ₁ ↔ compQFit A Q c₂ ρ₂) :
    compQFit A Q (guardQ tbl e₁ c₁) ρ₁ ↔ compQFit A Q (guardQ tbl e₂ c₂) ρ₂ :=
  guardQ_rel tbl (fun x y => compQFit A Q x ρ₁ ↔ compQFit A Q y ρ₂) hq (by simp [compQFit]) hF

private theorem cast_op_qFree {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') {Γ : List (Ty S)} (o : O.Op) {d c : Ty S}
    (hd : O.dom o = d) (hc : O.cod o = c) (a : Expr O Γ d) (ho : (tbl o).isSome = false) :
    qFree tbl (hc ▸ Expr.op o (hd ▸ a)) = qFree tbl a := by
  subst hd; subst hc; simp [qFree, ho]

private theorem cast_op_liftE_not_qFree {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') {Γ Γ' : List (Ty S)} (o : O.Op) {d c : Ty S}
    (hd : O.dom o = d) (hc : O.cod o = c) (hΓ : d :: Γ = Γ') (a : Expr O Γ d)
    (z : Expr O Γ' d) (hz : z = hΓ ▸ .var .zero) (ho : (tbl o).isSome = false)
    (ha : qFree tbl a = false) :
    liftE I Emb tbl stbl (hc ▸ Expr.op o (hd ▸ a)) =
      .bind (liftE I Emb tbl stbl a) (.ret (hΓ ▸ (hc ▸ Expr.op o (hd ▸ z)))) := by
  subst hd; subst hc; subst hΓ; subst hz; simp [liftE, guardQ, qFree, ho, ha]

private theorem cast_op_eDepth {S : Sig} {O : Ops S} {Γ : List (Ty S)}
    (o : O.Op) {d c : Ty S} (hd : O.dom o = d) (hc : O.cod o = c) (a : Expr O Γ d) :
    eDepth (hc ▸ Expr.op o (hd ▸ a)) = eDepth a + 1 := by subst hd; subst hc; rfl

private theorem cast_op_exprNodes {S : Sig} {O : Ops S} {Γ : List (Ty S)}
    (o : O.Op) {d c : Ty S} (hd : O.dom o = d) (hc : O.cod o = c) (a : Expr O Γ d) :
    exprNodes (hc ▸ Expr.op o (hd ▸ a)) = 1 + exprNodes a := by subst hd; subst hc; rfl

private def szE (isD : Bool) {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) : ℕ :=
  if isD then eDepth e else exprNodes e

private def szC (isD : Bool) {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) : ℕ :=
  if isD then cDepth c else compNodes c

private def szK (isD : Bool) : ℕ := if isD then 4 else 9

private theorem szK_ge_one (isD : Bool) : 1 ≤ szK isD := by cases isD <;> decide

private theorem sz_le_mul (isD : Bool) (n : ℕ) : n ≤ szK isD * n := by
  cases isD <;> (simp only [szK, Bool.false_eq_true, ↓reduceIte]; omega)

private theorem sz_add1_le (isD : Bool) {a b : ℕ} (h : a ≤ szK isD * b) :
    1 + a ≤ szK isD * (1 + b) := by
  cases isD <;> (simp only [szK, Bool.false_eq_true, ↓reduceIte] at h ⊢; omega)

private theorem sz_add1r_le (isD : Bool) {a b : ℕ} (h : a ≤ szK isD * b) :
    a + 1 ≤ szK isD * (b + 1) := by
  cases isD <;> (simp only [szK, Bool.false_eq_true, ↓reduceIte] at h ⊢; omega)

private theorem sz_bin_d {a₁ b₁ a₂ b₂ : ℕ} (h₁ : a₁ ≤ 4 * b₁) (h₂ : a₂ ≤ 4 * b₂) :
    max a₁ a₂ + 1 ≤ 4 * (max b₁ b₂ + 1) := by omega
private theorem sz_bin_n {a₁ b₁ a₂ b₂ : ℕ} (h₁ : a₁ ≤ 9 * b₁) (h₂ : a₂ ≤ 9 * b₂) :
    1 + a₁ + a₂ ≤ 9 * (1 + b₁ + b₂) := by omega
private theorem sz_sum2_d {a₁ b₁ a₂ b₂ : ℕ} (h₁ : a₁ ≤ 4 * b₁) (h₂ : a₂ ≤ 4 * b₂) :
    a₁ + a₂ + 1 ≤ 4 * (b₁ + b₂ + 1) := by omega
private theorem sz_sum3_d {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (h₁ : a₁ ≤ 4 * b₁) (h₂ : a₂ ≤ 4 * b₂) (h₃ : a₃ ≤ 4 * b₃) :
    a₁ + a₂ + a₃ + 1 ≤ 4 * (b₁ + b₂ + b₃ + 1) := by omega
private theorem sz_tern_d {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (h₁ : a₁ ≤ 4 * b₁) (h₂ : a₂ ≤ 4 * b₂) (h₃ : a₃ ≤ 4 * b₃) :
    max a₁ (max a₂ a₃) + 1 ≤ 4 * (max b₁ (max b₂ b₃) + 1) := by omega
private theorem sz_tern_n {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (h₁ : a₁ ≤ 9 * b₁) (h₂ : a₂ ≤ 9 * b₂) (h₃ : a₃ ≤ 9 * b₃) :
    1 + a₁ + a₂ + a₃ ≤ 9 * (1 + b₁ + b₂ + b₃) := by omega

private theorem sz_bin_le (isD : Bool) {a₁ b₁ a₂ b₂ : ℕ}
    (h₁ : a₁ ≤ szK isD * b₁) (h₂ : a₂ ≤ szK isD * b₂) :
    (if isD then max a₁ a₂ + 1 else 1 + a₁ + a₂) ≤
      szK isD * (if isD then max b₁ b₂ + 1 else 1 + b₁ + b₂) := by
  cases isD <;> (simp only [szK, Bool.false_eq_true, ↓reduceIte] at h₁ h₂ ⊢; omega)

private theorem sz_tern_le (isD : Bool) {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (h₁ : a₁ ≤ szK isD * b₁) (h₂ : a₂ ≤ szK isD * b₂) (h₃ : a₃ ≤ szK isD * b₃) :
    (if isD then max a₁ (max a₂ a₃) + 1 else 1 + a₁ + a₂ + a₃) ≤
      szK isD * (if isD then max b₁ (max b₂ b₃) + 1 else 1 + b₁ + b₂ + b₃) := by
  cases isD <;> (simp only [szK, Bool.false_eq_true, ↓reduceIte] at h₁ h₂ h₃ ⊢; omega)

private theorem sz_c_bind_le (isD : Bool) {a₁ b₁ a₂ b₂ : ℕ}
    (h₁ : a₁ ≤ szK isD * b₁) (h₂ : a₂ ≤ szK isD * b₂) :
    (if isD then max a₁ a₂ + 1 else 1 + a₁ + a₂) ≤
      szK isD * (if isD then max b₁ b₂ + 1 else 1 + b₁ + b₂) := by
  cases isD <;> (simp only [szK, Bool.false_eq_true, ↓reduceIte] at h₁ h₂ ⊢; omega)

private theorem sz_c_branch_le (isD : Bool) {e₁ e₂ a₁ a₂ b₁ b₂ : ℕ}
    (he : e₁ ≤ szK isD * e₂) (ha : a₁ ≤ szK isD * a₂) (hb : b₁ ≤ szK isD * b₂) :
    (if isD then max e₁ (max a₁ b₁) + 1 else 1 + e₁ + a₁ + b₁) ≤
      szK isD * (if isD then max e₂ (max a₂ b₂) + 1 else 1 + e₂ + a₂ + b₂) := by
  cases isD <;> (simp only [szK, Bool.false_eq_true, ↓reduceIte] at he ha hb ⊢; omega)

private theorem sz_c_consume_le (isD : Bool) {l₁ l₂ p₁ p₂ m₁ m₂ : ℕ}
    (hl : l₁ ≤ szK isD * l₂) (hp : p₁ ≤ szK isD * p₂) (hm : m₁ ≤ szK isD * m₂) :
    (if isD then max l₁ (max p₁ m₁) + 1 else 1 + l₁ + p₁ + m₁) ≤
      szK isD * (if isD then max l₂ (max p₂ m₂) + 1 else 1 + l₂ + p₂ + m₂) := by
  cases isD <;> (simp only [szK, Bool.false_eq_true, ↓reduceIte] at hl hp hm ⊢; omega)

private theorem sz_un_le (isD : Bool) {a₁ b₁ : ℕ} (h : a₁ ≤ szK isD * b₁) :
    (if isD then a₁ + 1 else 1 + a₁) ≤ szK isD * (if isD then b₁ + 1 else 1 + b₁) := by
  cases isD <;> (simp only [szK, Bool.false_eq_true, ↓reduceIte] at h ⊢; omega)

private theorem szE_mkPure (isD : Bool) {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L) (p : AtomicPureOp)
    {Γ : List (Ty (atomicSig ℓ Pt))} (a : Expr O Γ (p.dom ℓ Pt)) :
    szE isD (L.mkPure p a) = szE isD a + 1 := by
  rw [emb.mkPure_eq p a]; cases isD
  · simp only [szE, Bool.false_eq_true, ↓reduceIte]
    rw [cast_op_exprNodes (emb.toOp p) (emb.hdom p) (emb.hcod p) a, Nat.add_comm]
  · simp only [szE, ↓reduceIte]
    exact cast_op_eDepth (emb.toOp p) (emb.hdom p) (emb.hcod p) a

private theorem szE_pos (isD : Bool) {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) : 1 ≤ szE isD e := by
  cases isD with
  | true =>
    cases e <;> dsimp only [szE, ↓reduceIte, eDepth] <;> exact Nat.succ_pos _
  | false =>
    cases e <;> dsimp only [szE, Bool.false_eq_true, ↓reduceIte, exprNodes] <;>
      first | exact Nat.le_refl 1 | exact Nat.le_add_right 1 _ | exact Nat.le_trans (Nat.le_add_right 1 _) (Nat.le_add_right _ _) | exact Nat.le_trans (Nat.le_add_right 1 _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

private theorem szC_pos (isD : Bool) {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} : ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), 2 ≤ szC isD c := by
  intro _ _ c; induction c with
  | ret e | sample _ e | query _ e =>
    have := szE_pos isD e
    cases isD <;> simp only [szC, szE, Bool.false_eq_true, ↓reduceIte, cDepth, compNodes] at this ⊢ <;> pm_omega
  | _ => cases isD <;> simp only [szC, Bool.false_eq_true, ↓reduceIte, cDepth, compNodes] at * <;> pm_omega

private theorem szC_renameM (isD : Bool) {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u) (c : Comp O I Γ t) :
    szC isD (c.renameM ξ) = szC isD c := by
  cases isD <;> simp only [szC, Bool.false_eq_true, ↓reduceIte, cDepth_renameM, compNodes_renameM]

private theorem postE_szE (isD : Bool) {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {o : O.Op} (io : Computational.Proofs.ReductionDsl.OpQuery.OpQ O T' o) (Γ : List (Ty S)) :
    szE isD (io.postE Γ) = szE isD (io.postE []) := by
  cases isD <;> simp only [szE, Bool.false_eq_true, ↓reduceIte, postE_eDepth, postE_exprNodes]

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

@[expose] def lidsRhsExpr {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O)
    (odd : Bool) (Γ : List (Ty (atomicSig ℓ Pt))) :
    Expr O (.unit :: (Γ ++ [IdsT ℓ Pt])) (ReductionDsl.B 66) :=
  let vIds : Expr O (.unit :: (Γ ++ [IdsT ℓ Pt])) (IdsT ℓ Pt) := .var (.succ (botVar Γ))
  let s1 := if odd then Expr.fst vIds else Expr.snd vIds
  let s2 := if odd then Expr.snd vIds else Expr.fst vIds
  L.mkPure (.bytesCat 33 33) (.pair (L.mkPure .idKeySerialize s1) (L.mkPure .idKeySerialize s2))

private theorem szE_lidsRhsExpr (isD : Bool) {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L) (odd : Bool)
    (Γ : List (Ty (atomicSig ℓ Pt))) :
    szE isD (lidsRhsExpr L odd Γ) = if isD then 5 else 8 := by
  unfold lidsRhsExpr; cases odd <;>
    (dsimp only [↓reduceIte, Bool.false_eq_true]; erw [szE_mkPure isD emb (.bytesCat 33 33)]
     have h1 := szE_mkPure isD emb .idKeySerialize (Γ := .unit :: (Γ ++ [IdsT ℓ Pt]))
     cases isD <;>
       (simp only [szE, Bool.false_eq_true, ↓reduceIte, eDepth, exprNodes] at h1 ⊢
        rw [h1, h1]; rfl))

private theorem cost_lidsRhsExpr {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) (odd : Bool) (Γ : List (Ty (atomicSig ℓ Pt))) :
    (lidsRhsExpr L odd Γ).cost ≤ 140 := by
  unfold lidsRhsExpr; cases odd <;>
    (simp only [↓reduceIte, Bool.false_eq_true]; erw [L.cost_mkPure (.bytesCat 33 33)]
     dsimp only [Expr.cost]; rw [L.cost_mkPure .idKeySerialize, L.cost_mkPure .idKeySerialize]
     simp only [Expr.cost, AtomicPureOp.cost, PNat.val_ofNat]; pm_omega)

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

private theorem szE_elimDynExpr_le (isD : Bool) {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L) (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t),
      szE isD (elimDynExpr L e) ≤ szK isD * szE isD (instDynExpr L idA idB e) := by
  intro Γ t e; induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact sz_le_mul isD _
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
    cases isD with
    | true => exact sz_add1r_le true ih
    | false => exact sz_add1_le false ih
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb | letE _ _ iha ihb =>
    cases isD with
    | true => exact sz_bin_d iha ihb
    | false => exact sz_bin_n iha ihb
  | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
    cases isD with
    | true => exact sz_sum2_d iha ihb
    | false => exact sz_bin_n iha ihb
  | ite _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb
  | tset _ _ _ ihc iha ihb =>
    cases isD with
    | true => exact sz_tern_d ihc iha ihb
    | false => exact sz_tern_n ihc iha ihb
  | foldrB _ _ _ _ ihc iha ihb =>
    cases isD with
    | true => exact sz_sum3_d ihc iha ihb
    | false => exact sz_tern_n ihc iha ihb
  | @op Γ₀ o a iha =>
    rcases o with o | (isB | odd)
    · cases isD with
      | true => exact sz_add1r_le true iha
      | false => exact sz_add1_le false iha
    · dsimp only [elimDynExpr, instDynExpr]
      rw [szE_mkPure isD emb, szE_mkPure isD emb]
      cases isB <;> cases isD <;>
        simp only [szE, szK, Bool.false_eq_true, ↓reduceIte, eDepth, exprNodes] at iha ⊢ <;> pm_omega
    · have := szE_pos isD (instDynExpr L idA idB a)
      change szE isD (.letE (elimDynExpr L a) (lidsRhsExpr L odd _)) ≤ _
      dsimp only [instDynExpr]; rw [szE_mkPure isD emb (.bytesLit 66 _)]
      have hl := szE_lidsRhsExpr isD emb odd Γ₀
      cases isD <;> simp only [szE, szK, Bool.false_eq_true, ↓reduceIte, eDepth, exprNodes] at iha this hl ⊢ <;> pm_omega

/-- Pure `eDepth` bound: `elimDynExpr` increases `eDepth` by at most `4 *`. -/
theorem eDepth_elimDynExpr_le {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L) (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t),
      eDepth (elimDynExpr L e) ≤ 4 * eDepth (instDynExpr L idA idB e) :=
  szE_elimDynExpr_le true emb idA idB

/-- Pure `exprNodes` bound: `elimDynExpr` increases `exprNodes` by at most `9 *`. -/
theorem exprNodes_elimDynExpr_le {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L) (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t),
      exprNodes (elimDynExpr L e) ≤ 9 * exprNodes (instDynExpr L idA idB e) :=
  szE_elimDynExpr_le false emb idA idB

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

private theorem mul_le_add12 (K a b c d : ℕ) (h : a ≤ b + 12 * c) :
    K * (a + d) ≤ K * (b + d) + 12 * (K * c) := by
  have := Nat.mul_le_mul_left K (Nat.add_le_add_right h d); nlinarith

private theorem nat_add12_1 {a b m c : ℕ} (h : a ≤ b + 12 * m) : a + c ≤ b + c + 12 * m := by omega
private theorem nat_add12_2 {a₁ b₁ m₁ a₂ b₂ m₂ c : ℕ}
    (h₁ : a₁ ≤ b₁ + 12 * m₁) (h₂ : a₂ ≤ b₂ + 12 * m₂) :
    a₁ + a₂ + c ≤ b₁ + b₂ + c + 12 * (m₁ + m₂) := by omega
private theorem nat_add12_max {c₁ c₂ mc a₁ a₂ ma b₁ b₂ mb k : ℕ}
    (hc : c₁ ≤ c₂ + 12 * mc) (ha : a₁ ≤ a₂ + 12 * ma) (hb : b₁ ≤ b₂ + 12 * mb) :
    c₁ + max a₁ b₁ + k ≤ c₂ + max a₂ b₂ + k + 12 * (mc + max ma mb) := by omega
private theorem nat_add12_3 {c₁ c₂ mc a₁ a₂ ma b₁ b₂ mb k : ℕ}
    (hc : c₁ ≤ c₂ + 12 * mc) (ha : a₁ ≤ a₂ + 12 * ma) (hb : b₁ ≤ b₂ + 12 * mb) :
    c₁ + a₁ + b₁ + k ≤ c₂ + a₂ + b₂ + k + 12 * (mc + ma + mb) := by omega
private theorem nat_add12_loop {K a₁ a₂ ma b₁ b₂ mb k : ℕ}
    (ha : a₁ ≤ a₂ + 12 * ma) (hb : b₁ ≤ b₂ + 12 * mb) :
    a₁ + K * (b₁ + 1) + k ≤ a₂ + K * (b₂ + 1) + k + 12 * (ma + K * mb) := by
  have := mul_le_add12 K b₁ b₂ mb 1 hb; omega
private theorem nat_add12_fold {K a₁ a₂ ma b₁ b₂ mb c₁ c₂ mc k : ℕ}
    (ha : a₁ ≤ a₂ + 12 * ma) (hb : b₁ ≤ b₂ + 12 * mb) (hc : c₁ ≤ c₂ + 12 * mc) :
    a₁ + b₁ + K * (c₁ + 1) + k ≤ a₂ + b₂ + K * (c₂ + 1) + k + 12 * (ma + mb + K * mc) := by
  have := mul_le_add12 K c₁ c₂ mc 1 hc; omega

/-- Pure expression `.cost` transfer with exact `+ 12 * maxLIdsE e` (`+ 0` when `noLIdsE e = true`). -/
theorem cost_elimDynExpr_le_add {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t),
      (elimDynExpr L e).cost ≤ (instDynExpr L idA idB e).cost + 12 * maxLIdsE e := by
  intro Γ t e; rw [DynIdBase.instDynExpr_cost]
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact Nat.le_refl _
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact nat_add12_1 ih
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2
  | tget _ _ ih1 ih2 | letE _ _ ih1 ih2 => exact nat_add12_2 ih1 ih2
  | appendL _ _ _ ih1 ih2 => exact nat_add12_1 (nat_add12_2 ih1 ih2)
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3 =>
    exact nat_add12_max ih1 ih2 ih3
  | tset _ _ _ ih1 ih2 ih3 => exact nat_add12_3 ih1 ih2 ih3
  | findB K _ _ ih1 ih2 | anyB K _ _ ih1 ih2 | mapB K _ _ ih1 ih2 =>
    exact nat_add12_loop (K := K) ih1 ih2
  | foldrB K _ _ _ ih1 ih2 ih3 => exact nat_add12_fold (K := K) ih1 ih2 ih3
  | @op Γ₀ o a ih =>
    rcases o with o | (isB | odd)
    · exact nat_add12_1 ih
    · cases isB <;>
        simp only [elimDynExpr, ↓reduceIte, Bool.false_eq_true, Expr.cost, dynExtOps, maxLIdsE] <;>
        pm_omega
    · change (Expr.letE (elimDynExpr L a) (lidsRhsExpr L odd Γ₀)).cost ≤ _
      dsimp only [Expr.cost, dynExtOps, maxLIdsE]; have := cost_lidsRhsExpr L odd Γ₀; pm_omega

private theorem qfit_bind_iff {α : Type} {P₁ P₂ : Prop} {S : Set α} {Q₁ Q₂ : α → Prop}
    (hP : P₁ ↔ P₂) (hQ : ∀ x, Q₁ x ↔ Q₂ x) :
    (P₁ ∧ ∀ x ∈ S, Q₁ x) ↔ (P₂ ∧ ∀ x ∈ S, Q₂ x) :=
  and_congr hP (forall_congr' fun x => imp_congr_right fun _ => hQ x)

/-! ### Lifted Transfers (`cDepth`, `wireEval`, `compNodes`, `cost`, `compQFit`) -/

section LiftedTransfers

variable {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} {L : PureOpLift ℓ Pt O}
  (emb : PureOpEmb ℓ Pt O L) {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
  (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false)

include emb hTbl

private theorem liftE_elimDyn_idKey_false (idA idB : IdentityKey) (isB : Bool)
    {Γ : List (Ty (atomicSig ℓ Pt))} (a : Expr (dynExtOps O) Γ .unit)
    (hq : qFree tbl (instDynExpr L idA idB (.op (Sum.inr (.idKey isB)) a)) = false) :
    liftE I Emb tbl stbl (elimDynExpr L (.op (Sum.inr (.idKey isB)) a)) =
      .bind (liftE I Emb tbl stbl (elimDynExpr L a))
        (.ret (if isB then .snd (.var (.succ (botVar Γ))) else .fst (.var (.succ (botVar Γ))))) ∧
    liftE I Emb tbl stbl (instDynExpr L idA idB (.op (Sum.inr (.idKey isB)) a)) =
      .bind (.bind (liftE I Emb tbl stbl (instDynExpr L idA idB a))
        (.ret (L.mkPure (.pbytesLit 32
          (CryptoVerification.E2E.vecU8 (if isB then idB else idA).publicKey.bytes)) (.var .zero))))
        (.ret (L.mkPure .idKeyOfPbytes (.var .zero))) := by
  have hPure := emb_qFree_pure emb tbl hTbl
  have haF : qFree tbl (instDynExpr L idA idB a) = false := by
    dsimp only [instDynExpr] at hq
    rwa [L.qFree_mkPure tbl hPure, L.qFree_mkPure tbl hPure] at hq
  refine ⟨?_, ?_⟩
  · exact liftE_letE_rhs_qFree I Emb tbl stbl _ _
      ((qFree_elimDynExpr_eq L tbl hPure idA idB a).trans haF) (by cases isB <;> rfl)
  · dsimp only [instDynExpr]
    rw [liftE_mkPure_not_qFree emb I Emb tbl stbl hTbl .idKeyOfPbytes _
          (by rwa [L.qFree_mkPure tbl hPure]),
        liftE_mkPure_not_qFree emb I Emb tbl stbl hTbl _ _ haF]

private theorem liftE_elimDyn_lIds66_false (idA idB : IdentityKey) (odd : Bool)
    {Γ : List (Ty (atomicSig ℓ Pt))} (a : Expr (dynExtOps O) Γ .unit)
    (hq : qFree tbl (instDynExpr L idA idB (.op (Sum.inr (.lIds66 odd)) a)) = false) :
    liftE I Emb tbl stbl (elimDynExpr L (.op (Sum.inr (.lIds66 odd)) a)) =
      .bind (liftE I Emb tbl stbl (elimDynExpr L a)) (.ret (lidsRhsExpr L odd Γ)) ∧
    liftE I Emb tbl stbl (instDynExpr L idA idB (.op (Sum.inr (.lIds66 odd)) a)) =
      .bind (liftE I Emb tbl stbl (instDynExpr L idA idB a))
        (.ret (L.mkPure (.bytesLit 66
          (CryptoGames.Ratchet.LibsignalInst.lIds (idsOf idA idB) (if odd then 1 else 0)).toList)
          (.var .zero))) := by
  have hPure := emb_qFree_pure emb tbl hTbl
  have haF : qFree tbl (instDynExpr L idA idB a) = false := by
    dsimp only [instDynExpr] at hq; rwa [L.qFree_mkPure tbl hPure] at hq
  refine ⟨?_, ?_⟩
  · change liftE I Emb tbl stbl (.letE (elimDynExpr L a) (lidsRhsExpr L odd Γ)) = _
    exact liftE_letE_rhs_qFree I Emb tbl stbl _ _
      ((qFree_elimDynExpr_eq L tbl hPure idA idB a).trans haF)
      (qFree_lidsRhsExpr L tbl hPure odd Γ)
  · dsimp only [instDynExpr]
    exact liftE_mkPure_not_qFree emb I Emb tbl stbl hTbl _ _ haF

omit emb hTbl in
private theorem szC_withOpQ_qs (isD : Bool) (s : I.smp.Samp) (hs : (stbl s).isSome = true)
    {Γ : List (Ty (atomicSig ℓ Pt))} (e : Expr O Γ (I.smp.sDom s)) :
    szC isD (Comp.query (I := withOpQ I Emb tbl stbl) (.inr (.inl ⟨s, hs⟩)) e) = 1 + szE isD e := by
  cases isD <;> (simp only [szC, szE, Bool.false_eq_true, ↓reduceIte, cDepth, compNodes, withOpQ, Sum.elim]; try omega)

omit emb hTbl in
private theorem szC_withOpQ_sp (isD : Bool) (s : I.smp.Samp)
    {Γ : List (Ty (atomicSig ℓ Pt))} (e : Expr O Γ (I.smp.sDom s)) :
    szC isD (Comp.sample (I := withOpQ I Emb tbl stbl) s e) = 1 + szE isD e := by
  cases isD <;> (simp only [szC, szE, Bool.false_eq_true, ↓reduceIte, cDepth, compNodes, withOpQ, Sum.elim]; try omega)

omit emb hTbl in
private theorem szC_withOpQ_qg (isD : Bool) (g : I.Tag)
    {Γ : List (Ty (atomicSig ℓ Pt))} (e : Expr O Γ (I.dom g)) :
    szC isD (Comp.query (I := withOpQ I Emb tbl stbl) (.inr (.inr g)) e) = 1 + szE isD e := by
  cases isD <;> (simp only [szC, szE, Bool.false_eq_true, ↓reduceIte, cDepth, compNodes, withOpQ, Sum.elim]; try omega)

omit emb hTbl in
private theorem cost_withOpQ_qs (s : I.smp.Samp) (hs : (stbl s).isSome = true)
    {Γ : List (Ty (atomicSig ℓ Pt))} (e : Expr O Γ (I.smp.sDom s)) :
    (Comp.query (I := withOpQ I Emb tbl stbl) (.inr (.inl ⟨s, hs⟩)) e).cost =
      e.cost + I.smp.sCost s := rfl

omit emb hTbl in
private theorem cost_withOpQ_sp (s : I.smp.Samp)
    {Γ : List (Ty (atomicSig ℓ Pt))} (e : Expr O Γ (I.smp.sDom s)) :
    (Comp.sample (I := withOpQ I Emb tbl stbl) s e).cost = e.cost + I.smp.sCost s := rfl

omit emb hTbl in
private theorem cost_withOpQ_qg (g : I.Tag)
    {Γ : List (Ty (atomicSig ℓ Pt))} (e : Expr O Γ (I.dom g)) :
    (Comp.query (I := withOpQ I Emb tbl stbl) (.inr (.inr g)) e).cost = e.cost + I.qCost g := rfl

omit emb hTbl in
private theorem szC_ret_le (isD : Bool) {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {e₁ : Expr O Γ₁ t} {e₂ : Expr O Γ₂ t} (hE : szE isD e₁ ≤ szK isD * szE isD e₂) :
    szC isD (Comp.ret (I := withOpQ I Emb tbl stbl) e₁) ≤
      szK isD * szC isD (Comp.ret (I := withOpQ I Emb tbl stbl) e₂) := by
  cases isD with
  | true => exact sz_add1r_le true hE
  | false => exact sz_add1_le false hE

omit emb hTbl in
private theorem szC_bind_le (isD : Bool) {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} {u v : Ty (atomicSig ℓ Pt)}
    {c₁ : Comp O (withOpQ I Emb tbl stbl) Γ₁ u} {c₂ : Comp O (withOpQ I Emb tbl stbl) Γ₂ u}
    {k₁ : Comp O (withOpQ I Emb tbl stbl) (u :: Γ₁) v} {k₂ : Comp O (withOpQ I Emb tbl stbl) (u :: Γ₂) v}
    (hc : szC isD c₁ ≤ szK isD * szC isD c₂) (hk : szC isD k₁ ≤ szK isD * szC isD k₂) :
    szC isD (.bind c₁ k₁) ≤ szK isD * szC isD (.bind c₂ k₂) := by
  cases isD <;> exact sz_c_bind_le _ hc hk

omit emb hTbl in
private theorem szC_guardQ_unary (isD : Bool) {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} {u v : Ty (atomicSig ℓ Pt)}
    {f₁ : Expr O Γ₁ v} {f₂ : Expr O Γ₂ v}
    {c₁ : Comp O (withOpQ I Emb tbl stbl) Γ₁ u} {c₂ : Comp O (withOpQ I Emb tbl stbl) Γ₂ u}
    {r₁ : Expr O (u :: Γ₁) v} {r₂ : Expr O (u :: Γ₂) v}
    (hq : qFree tbl f₁ = qFree tbl f₂)
    (hE : szE isD f₁ ≤ szK isD * szE isD f₂)
    (hC : szC isD c₁ ≤ szK isD * szC isD c₂)
    (hR : szE isD r₁ = szE isD r₂) :
    szC isD (guardQ tbl f₁ (.bind c₁ (.ret r₁))) ≤
      szK isD * szC isD (guardQ tbl f₂ (.bind c₂ (.ret r₂))) :=
  guardQ_rel tbl (fun x y => szC isD x ≤ szK isD * szC isD y) hq
    (szC_ret_le I Emb tbl stbl isD hE)
    (szC_bind_le I Emb tbl stbl isD hC (szC_ret_le I Emb tbl stbl isD (hR ▸ sz_le_mul isD _)))

omit emb hTbl in
private theorem szC_guardQ_bin (isD : Bool) {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} {u₁ u₂ v : Ty (atomicSig ℓ Pt)}
    {f₁ : Expr O Γ₁ v} {f₂ : Expr O Γ₂ v}
    {c₁ : Comp O (withOpQ I Emb tbl stbl) Γ₁ u₁} {c₂ : Comp O (withOpQ I Emb tbl stbl) Γ₂ u₁}
    {d₁ : Comp O (withOpQ I Emb tbl stbl) Γ₁ u₂} {d₂ : Comp O (withOpQ I Emb tbl stbl) Γ₂ u₂}
    {r₁ : Expr O (u₂ :: u₁ :: Γ₁) v} {r₂ : Expr O (u₂ :: u₁ :: Γ₂) v}
    (hq : qFree tbl f₁ = qFree tbl f₂)
    (hE : szE isD f₁ ≤ szK isD * szE isD f₂)
    (hC : szC isD c₁ ≤ szK isD * szC isD c₂)
    (hD : szC isD d₁ ≤ szK isD * szC isD d₂)
    (hR : szE isD r₁ = szE isD r₂) :
    szC isD (guardQ tbl f₁ (.bind c₁ (.bind d₁.wk1 (.ret r₁)))) ≤
      szK isD * szC isD (guardQ tbl f₂ (.bind c₂ (.bind d₂.wk1 (.ret r₂)))) := by
  refine guardQ_rel tbl (fun x y => szC isD x ≤ szK isD * szC isD y) hq
    (szC_ret_le I Emb tbl stbl isD hE) ?_
  refine szC_bind_le I Emb tbl stbl isD hC (szC_bind_le I Emb tbl stbl isD ?_
    (szC_ret_le I Emb tbl stbl isD (hR ▸ sz_le_mul isD _)))
  dsimp only [Comp.wk1]; rw [szC_renameM, szC_renameM]; exact hD

private theorem szC_liftE_elimDynExpr_le (isD : Bool) (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t),
      szC isD (liftE I Emb tbl stbl (elimDynExpr L e)) ≤
        szK isD * szC isD (liftE I Emb tbl stbl (instDynExpr L idA idB e)) := by
  have hPure := emb_qFree_pure emb tbl hTbl
  intro Γ t e; induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact sz_le_mul isD _
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih | inl a ih
  | inr a ih | some a ih | len a ih | tconst a ih =>
    exact szC_guardQ_unary I Emb tbl stbl isD
      (qFree_elimDynExpr_eq L tbl hPure idA idB a)
      (by have ha := szE_elimDynExpr_le isD emb idA idB a; cases isD <;> (simp only [szE, Bool.false_eq_true, ↓reduceIte, eDepth, exprNodes] at ha ⊢; first | exact sz_add1r_le true ha | exact sz_add1_le false ha))
      ih rfl
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
    exact szC_guardQ_bin I Emb tbl stbl isD
      (congrArg₂ (· && ·) (qFree_elimDynExpr_eq L tbl hPure idA idB a) (qFree_elimDynExpr_eq L tbl hPure idA idB b))
      (by
        cases isD with
        | true => exact sz_bin_d (szE_elimDynExpr_le true emb idA idB a) (szE_elimDynExpr_le true emb idA idB b)
        | false => exact sz_bin_n (szE_elimDynExpr_le false emb idA idB a) (szE_elimDynExpr_le false emb idA idB b))
      iha ihb rfl
  | letE a b iha ihb =>
    exact guardQ_rel tbl (fun x y => szC isD x ≤ szK isD * szC isD y)
      (qFree_elimDynExpr_eq L tbl hPure idA idB (.letE a b))
      (szC_ret_le I Emb tbl stbl isD (szE_elimDynExpr_le isD emb idA idB (.letE a b)))
      (szC_bind_le I Emb tbl stbl isD iha ihb)
  | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb =>
    refine guardQ_rel tbl (fun x y => szC isD x ≤ szK isD * szC isD y)
      (congrArg₂ (· && ·) (qFree_elimDynExpr_eq L tbl hPure idA idB a) (qFree_elimDynExpr_eq L tbl hPure idA idB b))
      (szC_ret_le I Emb tbl stbl isD (by
        cases isD with
        | true => exact sz_sum2_d (szE_elimDynExpr_le true emb idA idB a) (szE_elimDynExpr_le true emb idA idB b)
        | false => exact sz_bin_n (szE_elimDynExpr_le false emb idA idB a) (szE_elimDynExpr_le false emb idA idB b)))
      (szC_bind_le I Emb tbl stbl isD iha ?_)
    have h1 := sz_le_mul isD 1
    cases isD <;>
      (simp only [szC, Bool.false_eq_true, ↓reduceIte, cDepth, compNodes, eDepth, exprNodes,
        cDepth_renameM, compNodes_renameM] at ihb ⊢
       exact sz_c_bind_le _ h1 ihb)
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb =>
    refine guardQ_rel tbl (fun x y => szC isD x ≤ szK isD * szC isD y)
      (congrArg₂ (· && ·)
        (congrArg₂ (· && ·) (qFree_elimDynExpr_eq L tbl hPure idA idB c) (qFree_elimDynExpr_eq L tbl hPure idA idB a))
        (qFree_elimDynExpr_eq L tbl hPure idA idB b))
      (szC_ret_le I Emb tbl stbl isD (by
        cases isD with
        | true =>
          exact sz_tern_d (szE_elimDynExpr_le true emb idA idB c)
            (szE_elimDynExpr_le true emb idA idB a) (szE_elimDynExpr_le true emb idA idB b)
        | false =>
          exact sz_tern_n (szE_elimDynExpr_le false emb idA idB c)
            (szE_elimDynExpr_le false emb idA idB a) (szE_elimDynExpr_le false emb idA idB b)))
      (szC_bind_le I Emb tbl stbl isD ihc ?_)
    have h1 := sz_le_mul isD 1
    cases isD <;>
      (simp only [szC, Bool.false_eq_true, ↓reduceIte, cDepth, compNodes, eDepth, exprNodes,
        Comp.wk1, cDepth_renameM, compNodes_renameM] at iha ihb ⊢
       exact sz_c_branch_le _ h1 iha ihb)
  | tset c a b ihc iha ihb =>
    refine guardQ_rel tbl (fun x y => szC isD x ≤ szK isD * szC isD y)
      (qFree_elimDynExpr_eq L tbl hPure idA idB (.tset c a b))
      (szC_ret_le I Emb tbl stbl isD (szE_elimDynExpr_le isD emb idA idB (.tset c a b)))
      (szC_bind_le I Emb tbl stbl isD ihc (szC_bind_le I Emb tbl stbl isD ?_ (szC_bind_le I Emb tbl stbl isD ?_
        (szC_ret_le I Emb tbl stbl isD (sz_le_mul isD _)))))
    · dsimp only [Comp.wk1]; rw [szC_renameM, szC_renameM]; exact iha
    · dsimp only [Comp.wk2]; rw [szC_renameM, szC_renameM]; exact ihb
  | foldrB K c a b ihc iha ihb =>
    refine guardQ_rel tbl (fun x y => szC isD x ≤ szK isD * szC isD y)
      (qFree_elimDynExpr_eq L tbl hPure idA idB (.foldrB K c a b))
      (szC_ret_le I Emb tbl stbl isD (szE_elimDynExpr_le isD emb idA idB (.foldrB K c a b)))
      (szC_bind_le I Emb tbl stbl isD ihc (szC_bind_le I Emb tbl stbl isD
        (sz_le_mul isD _) (szC_bind_le I Emb tbl stbl isD ?_ ?_)))
    · dsimp only [Comp.wk2]; rw [szC_renameM, szC_renameM]; exact iha
    · have h1 := sz_le_mul isD 1
      cases isD <;>
        (simp only [szC, Bool.false_eq_true, ↓reduceIte, cDepth, compNodes, eDepth, exprNodes,
          cDepth_renameM, compNodes_renameM] at ihb ⊢
         exact sz_c_branch_le _ h1 h1 ihb)
  | @op Γ₀ o a iha =>
    rcases o with o | (isB | odd)
    · dsimp only [dynExtOps] at a iha ⊢; dsimp only [elimDynExpr, instDynExpr, liftE]
      by_cases ho : (tbl o).isSome = true
      · simp only [ho, ↓reduceDIte]
        have hp1 := postE_szE isD ((tbl o).get ho) (Γ₀ ++ [IdsT ℓ Pt])
        have hp2 := postE_szE isD ((tbl o).get ho) Γ₀
        cases isD <;>
          (simp only [szC, szE, szK, Bool.false_eq_true, ↓reduceIte, cDepth, compNodes, eDepth, exprNodes] at iha hp1 hp2 ⊢
           erw [hp1, hp2]; pm_omega)
      · simp only [ho, Bool.false_eq_true, ↓reduceDIte]
        exact szC_guardQ_unary I Emb tbl stbl isD
          (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB a])
          (by
            have ha := szE_elimDynExpr_le isD emb idA idB a
            cases isD with
            | true => exact sz_add1r_le true ha
            | false => exact sz_add1_le false ha) iha rfl
    · cases hq : qFree tbl (instDynExpr L idA idB (.op (Sum.inr (.idKey isB)) a)) with
      | true =>
        rw [liftE_of_qFree I Emb tbl stbl _ ((qFree_elimDynExpr_eq L tbl hPure idA idB _).trans hq),
            liftE_of_qFree I Emb tbl stbl _ hq]
        exact szC_ret_le I Emb tbl stbl isD (szE_elimDynExpr_le isD emb idA idB (.op (Sum.inr (.idKey isB)) a))
      | false =>
        obtain ⟨h1, h2⟩ := liftE_elimDyn_idKey_false emb I Emb tbl stbl hTbl idA idB isB a hq
        rw [h1, h2]; have hpos := szC_pos isD (liftE I Emb tbl stbl (instDynExpr L idA idB a))
        have hm1 := szE_mkPure isD emb .idKeyOfPbytes
          (Γ := (AtomicPureOp.idKeyOfPbytes.dom ℓ Pt) :: Γ₀) (.var .zero)
        have hm2 := szE_mkPure isD emb (.pbytesLit 32
          (CryptoVerification.E2E.vecU8 (if isB then idB else idA).publicKey.bytes))
          (Γ := .unit :: Γ₀) (.var .zero)
        cases isB <;> cases isD <;>
          (simp only [szC, szE, szK, Bool.false_eq_true, ↓reduceIte, cDepth, compNodes, eDepth, exprNodes] at iha hpos hm1 hm2 ⊢
           erw [hm1, hm2]; pm_omega)
    · cases hq : qFree tbl (instDynExpr L idA idB (.op (Sum.inr (.lIds66 odd)) a)) with
      | true =>
        rw [liftE_of_qFree I Emb tbl stbl _ ((qFree_elimDynExpr_eq L tbl hPure idA idB _).trans hq),
            liftE_of_qFree I Emb tbl stbl _ hq]
        exact szC_ret_le I Emb tbl stbl isD (szE_elimDynExpr_le isD emb idA idB (.op (Sum.inr (.lIds66 odd)) a))
      | false =>
        obtain ⟨h1, h2⟩ := liftE_elimDyn_lIds66_false emb I Emb tbl stbl hTbl idA idB odd a hq
        rw [h1, h2]; have hpos := szC_pos isD (liftE I Emb tbl stbl (instDynExpr L idA idB a))
        have hl := szE_lidsRhsExpr isD emb odd Γ₀
        have hm := szE_mkPure isD emb (.bytesLit 66
          (CryptoGames.Ratchet.LibsignalInst.lIds (idsOf idA idB) (if odd then 1 else 0)).toList)
          (Γ := .unit :: Γ₀) (.var .zero)
        cases isD <;>
          (simp only [szC, szE, szK, Bool.false_eq_true, ↓reduceIte, cDepth, compNodes, eDepth, exprNodes] at iha hpos hl hm ⊢
           rw [hl, hm]; pm_omega)

private theorem szC_liftC_elimDynComp_le (isD : Bool) (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      szC isD (liftC I Emb tbl stbl (elimDynComp L c)) ≤
        szK isD * szC isD (liftC I Emb tbl stbl (instDynComp L idA idB c)) := by
  have hPure := emb_qFree_pure emb tbl hTbl
  intro Γ t c; induction c with
  | ret e => exact szC_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl isD idA idB e
  | bind _ _ ihc ihk => exact szC_bind_le I Emb tbl stbl isD ihc ihk
  | sample s e =>
    have he := szE_elimDynExpr_le isD emb idA idB e
    have hce := szC_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl isD idA idB e
    dsimp only [elimDynComp, instDynComp, liftC]; rw [qFree_elimDynExpr_eq L tbl hPure idA idB e]
    by_cases hs : (stbl s).isSome = true <;> by_cases hq : qFree tbl (instDynExpr L idA idB e) = true <;>
      simp only [hs, hq, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
    · erw [szC_withOpQ_qs I Emb tbl stbl isD, szC_withOpQ_qs I Emb tbl stbl isD]
      exact sz_add1_le isD he
    · exact szC_bind_le I Emb tbl stbl isD hce (by
        erw [szC_withOpQ_qs I Emb tbl stbl isD]
        exact sz_le_mul isD _)
    · erw [szC_withOpQ_sp I Emb tbl stbl isD, szC_withOpQ_sp I Emb tbl stbl isD]
      exact sz_add1_le isD he
    · exact szC_bind_le I Emb tbl stbl isD hce (by
        erw [szC_withOpQ_sp I Emb tbl stbl isD]
        exact sz_le_mul isD _)
  | query _ e =>
    have he := szE_elimDynExpr_le isD emb idA idB e
    have hce := szC_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl isD idA idB e
    dsimp only [elimDynComp, instDynComp, liftC]; rw [qFree_elimDynExpr_eq L tbl hPure idA idB e]
    by_cases hq : qFree tbl (instDynExpr L idA idB e) = true <;>
      simp only [hq, ↓reduceIte, Bool.false_eq_true]
    · erw [szC_withOpQ_qg I Emb tbl stbl isD, szC_withOpQ_qg I Emb tbl stbl isD]
      exact sz_add1_le isD he
    · exact szC_bind_le I Emb tbl stbl isD hce (by
        erw [szC_withOpQ_qg I Emb tbl stbl isD]
        exact sz_le_mul isD _)
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
    have hb := szE_elimDynExpr_le isD emb idA idB b
    have hcb := szC_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl isD idA idB b
    dsimp only [elimDynComp, instDynComp, liftC]; rw [qFree_elimDynExpr_eq L tbl hPure idA idB b]
    split_ifs
    · cases isD <;> (simp only [szC, szE, Bool.false_eq_true, ↓reduceIte, cDepth, compNodes] at hb ih1 ih2 ⊢; exact sz_c_branch_le _ hb ih1 ih2)
    · refine szC_bind_le I Emb tbl stbl isD hcb ?_
      have h1 := sz_le_mul isD 1
      cases isD <;>
        (simp only [szC, Bool.false_eq_true, ↓reduceIte, cDepth, compNodes, eDepth, exprNodes,
          Comp.wk1, cDepth_renameM, compNodes_renameM] at ih1 ih2 ⊢
         exact sz_c_branch_le _ h1 ih1 ih2)
  | iter _ b _ ih | findM _ b _ ih | anyM _ b _ ih | mapM _ b _ ih =>
    have hb := szE_elimDynExpr_le isD emb idA idB b
    have hcb := szC_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl isD idA idB b
    dsimp only [elimDynComp, instDynComp, liftC]; rw [qFree_elimDynExpr_eq L tbl hPure idA idB b]
    split_ifs
    · cases isD <;> (simp only [szC, szE, Bool.false_eq_true, ↓reduceIte, cDepth, compNodes] at hb ih ⊢; exact sz_c_bind_le _ hb ih)
    · refine szC_bind_le I Emb tbl stbl isD hcb ?_
      have h1 := sz_le_mul isD 1
      cases isD <;>
        (simp only [szC, Bool.false_eq_true, ↓reduceIte, cDepth, compNodes, eDepth, exprNodes,
          cDepth_renameM, compNodes_renameM] at ih ⊢
         exact sz_c_bind_le _ h1 ih)
  | consumeFirstM _ l _ mk ih =>
    have hl := szE_elimDynExpr_le isD emb idA idB l; have hm := szE_elimDynExpr_le isD emb idA idB mk
    have hcl := szC_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl isD idA idB l
    have hcm := szC_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl isD idA idB mk
    dsimp only [elimDynComp, instDynComp, liftC]
    rw [qFree_elimDynExpr_eq L tbl hPure idA idB l, qFree_elimDynExpr_eq L tbl hPure idA idB mk]
    split_ifs
    · cases isD <;> (simp only [szC, szE, Bool.false_eq_true, ↓reduceIte, cDepth, compNodes] at hl hm ih ⊢; exact sz_c_consume_le _ hl ih hm)
    · refine szC_bind_le I Emb tbl stbl isD hcl (szC_bind_le I Emb tbl stbl isD ?_ (szC_bind_le I Emb tbl stbl isD ?_
        (szC_ret_le I Emb tbl stbl isD (sz_le_mul isD _))))
      · have h1 := sz_le_mul isD 1
        cases isD <;>
          (simp only [szC, Bool.false_eq_true, ↓reduceIte, cDepth, compNodes, eDepth, exprNodes,
            cDepth_renameM, compNodes_renameM] at hcm ⊢
           exact sz_c_bind_le _ h1 (sz_c_bind_le _ hcm (sz_le_mul _ _)))
      · have h1 := sz_le_mul isD 1
        cases isD <;>
          (simp only [szC, Bool.false_eq_true, ↓reduceIte, cDepth, compNodes, eDepth, exprNodes,
            cDepth_renameM, compNodes_renameM] at ih ⊢
           exact sz_c_consume_le _ h1 (sz_c_bind_le _ (sz_le_mul _ _) ih) (sz_le_mul _ _))
  | foldM _ l mk _ ih =>
    have hl := szE_elimDynExpr_le isD emb idA idB l; have hm := szE_elimDynExpr_le isD emb idA idB mk
    have hcl := szC_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl isD idA idB l
    have hcm := szC_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl isD idA idB mk
    dsimp only [elimDynComp, instDynComp, liftC]
    rw [qFree_elimDynExpr_eq L tbl hPure idA idB l, qFree_elimDynExpr_eq L tbl hPure idA idB mk]
    split_ifs
    · cases isD <;> (simp only [szC, szE, Bool.false_eq_true, ↓reduceIte, cDepth, compNodes] at hl hm ih ⊢; exact sz_c_branch_le _ hl hm ih)
    · refine szC_bind_le I Emb tbl stbl isD hcl (szC_bind_le I Emb tbl stbl isD ?_ ?_)
      · dsimp only [Comp.wk1]; rw [szC_renameM, szC_renameM]; exact hcm
      · have h1 := sz_le_mul isD 1
        cases isD <;>
          (simp only [szC, Bool.false_eq_true, ↓reduceIte, cDepth, compNodes, eDepth, exprNodes,
            cDepth_renameM, compNodes_renameM] at ih ⊢
           exact sz_c_branch_le _ h1 h1 ih)

/-- Lifted `cDepth` bound: `liftE` on `elimDynExpr` is `≤ 4 * cDepth (liftE (instDynExpr ...))`. -/
theorem cDepth_liftE_elimDynExpr_le (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t),
      cDepth (liftE I Emb tbl stbl (elimDynExpr L e)) ≤
        4 * cDepth (liftE I Emb tbl stbl (instDynExpr L idA idB e)) :=
  szC_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl true idA idB

theorem cDepth_liftC_elimDynComp_le (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      cDepth (liftC I Emb tbl stbl (elimDynComp L c)) ≤
        4 * cDepth (liftC I Emb tbl stbl (instDynComp L idA idB c)) :=
  szC_liftC_elimDynComp_le emb I Emb tbl stbl hTbl true idA idB

/-- Lifted `compNodes` bound: `liftE` on `elimDynExpr` is `≤ 9 * compNodes (liftE (instDynExpr ...))`. -/
theorem compNodes_liftE_elimDynExpr_le (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t),
      compNodes (liftE I Emb tbl stbl (elimDynExpr L e)) ≤
        9 * compNodes (liftE I Emb tbl stbl (instDynExpr L idA idB e)) :=
  szC_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl false idA idB

theorem compNodes_liftC_elimDynComp_le (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      compNodes (liftC I Emb tbl stbl (elimDynComp L c)) ≤
        9 * compNodes (liftC I Emb tbl stbl (instDynComp L idA idB c)) :=
  szC_liftC_elimDynComp_le emb I Emb tbl stbl hTbl false idA idB

omit emb hTbl in
private theorem wireEval_guardQ_unary {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} {u v : Ty (atomicSig ℓ Pt)}
    {f₁ : Expr O Γ₁ v} {f₂ : Expr O Γ₂ v}
    {c₁ : Comp O (withOpQ I Emb tbl stbl) Γ₁ u} {c₂ : Comp O (withOpQ I Emb tbl stbl) Γ₂ u}
    {r₁ : Expr O (u :: Γ₁) v} {r₂ : Expr O (u :: Γ₂) v}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hq : qFree tbl f₁ = qFree tbl f₂)
    (hEv : f₁.eval ρ₁ = f₂.eval ρ₂)
    (hC : wireEval c₁ ρ₁ = wireEval c₂ ρ₂)
    (hR : ∀ x, r₁.eval (.cons x ρ₁) = r₂.eval (.cons x ρ₂)) :
    wireEval (guardQ tbl f₁ (.bind c₁ (.ret r₁))) ρ₁ =
      wireEval (guardQ tbl f₂ (.bind c₂ (.ret r₂))) ρ₂ :=
  guardQ_rel tbl (fun x y => wireEval x ρ₁ = wireEval y ρ₂) hq (congrArg pure hEv)
    (by simp only [wireEval, hC]; exact bind_congr fun x => congrArg pure (hR x))

omit emb hTbl in
private theorem wireEval_guardQ_bin {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} {u₁ u₂ v : Ty (atomicSig ℓ Pt)}
    {f₁ : Expr O Γ₁ v} {f₂ : Expr O Γ₂ v}
    {c₁ : Comp O (withOpQ I Emb tbl stbl) Γ₁ u₁} {c₂ : Comp O (withOpQ I Emb tbl stbl) Γ₂ u₁}
    {d₁ : Comp O (withOpQ I Emb tbl stbl) Γ₁ u₂} {d₂ : Comp O (withOpQ I Emb tbl stbl) Γ₂ u₂}
    {r₁ : Expr O (u₂ :: u₁ :: Γ₁) v} {r₂ : Expr O (u₂ :: u₁ :: Γ₂) v}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hq : qFree tbl f₁ = qFree tbl f₂)
    (hEv : f₁.eval ρ₁ = f₂.eval ρ₂)
    (hC : wireEval c₁ ρ₁ = wireEval c₂ ρ₂)
    (hD : wireEval d₁ ρ₁ = wireEval d₂ ρ₂)
    (hR : ∀ x y, r₁.eval (.cons y (.cons x ρ₁)) = r₂.eval (.cons y (.cons x ρ₂))) :
    wireEval (guardQ tbl f₁ (.bind c₁ (.bind d₁.wk1 (.ret r₁)))) ρ₁ =
      wireEval (guardQ tbl f₂ (.bind c₂ (.bind d₂.wk1 (.ret r₂)))) ρ₂ := by
  refine guardQ_rel tbl (fun x y => wireEval x ρ₁ = wireEval y ρ₂) hq (congrArg pure hEv) ?_
  simp only [wireEval, hC]
  refine bind_congr fun x => ?_
  rw [wireEval_wk1, wireEval_wk1, hD]
  exact bind_congr fun y => congrArg pure (hR x y)

/-- Lifted `wireEval` equality: `liftE` on `elimDynExpr L e` in `appendEnv ρ (.cons (idA, idB) .nil)`
is syntactically identical in `OracleComp` to `liftE` on `instDynExpr L idA idB e` in `ρ`. -/
theorem wireEval_liftE_elimDynExpr_eq (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t)
      (ρ : Env Γ),
      wireEval (liftE I Emb tbl stbl (elimDynExpr L e)) (appendEnv ρ (.cons (idA, idB) .nil)) =
        wireEval (liftE I Emb tbl stbl (instDynExpr L idA idB e)) ρ := by
  have hPure := emb_qFree_pure emb tbl hTbl
  intro Γ t e; induction e with
  | var _ =>
    intro ρ
    simp only [elimDynExpr, instDynExpr, liftE, wireEval, Expr.eval, DynIdBase.appendEnv_get_wkBotVar]
  | unit | bool _ | nat _ | none | nil => intro _; rfl
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih | inl a ih
  | inr a ih | some a ih | len a ih | tconst a ih =>
    intro ρ
    exact wireEval_guardQ_unary I Emb tbl stbl
      (qFree_elimDynExpr_eq L tbl hPure idA idB a)
      (by simp only [Expr.eval, DynIdBase.elimDynExpr_eval L idA idB a ρ]) (ih ρ) (fun _ => rfl)
  | letE a b iha ihb =>
    intro ρ; dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_rel tbl (fun x y => wireEval x _ = wireEval y _)
      (qFree_elimDynExpr_eq L tbl hPure idA idB (.letE a b))
      (congrArg pure (DynIdBase.elimDynExpr_eval L idA idB (.letE a b) ρ)) ?_
    simp only [wireEval, iha ρ]; exact bind_congr fun x => ihb (.cons x ρ)
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
    intro ρ
    exact wireEval_guardQ_bin I Emb tbl stbl
      (congrArg₂ (· && ·) (qFree_elimDynExpr_eq L tbl hPure idA idB a) (qFree_elimDynExpr_eq L tbl hPure idA idB b))
      (by simp only [Expr.eval, DynIdBase.elimDynExpr_eval L idA idB a ρ,
            DynIdBase.elimDynExpr_eval L idA idB b ρ]) (iha ρ) (ihb ρ) (fun _ _ => rfl)
  | ite c a b ihc iha ihb =>
    intro ρ; dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_rel tbl (fun x y => wireEval x _ = wireEval y _)
      (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB])
      (congrArg pure (DynIdBase.elimDynExpr_eval L idA idB (.ite c a b) ρ)) ?_
    simp only [wireEval, ihc ρ]
    refine bind_congr fun bv => ?_
    cases bv <;> simp only [Expr.eval, env_get_zero, Comp.wk1, Bool.false_eq_true, ↓reduceIte, wireEval_wk1]
    · exact ihb ρ
    · exact iha ρ
  | caseOpt c a b ihc iha ihb =>
    intro ρ; dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_rel tbl (fun x y => wireEval x _ = wireEval y _)
      (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB])
      (congrArg pure (DynIdBase.elimDynExpr_eval L idA idB (.caseOpt c a b) ρ)) ?_
    simp only [wireEval, ihc ρ]
    refine bind_congr fun ov => ?_
    cases ov with
    | none => dsimp only [wireEval, Expr.eval, env_get_zero, Comp.wk1]; rw [wireEval_wk1, wireEval_wk1]; exact iha ρ
    | some xv => dsimp only [wireEval, Expr.eval, env_get_zero]; rw [wireEval_lift1_wk1, wireEval_lift1_wk1]; exact ihb (.cons xv ρ)
  | caseSum c a b ihc iha ihb =>
    intro ρ; dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_rel tbl (fun x y => wireEval x _ = wireEval y _)
      (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB])
      (congrArg pure (DynIdBase.elimDynExpr_eval L idA idB (.caseSum c a b) ρ)) ?_
    simp only [wireEval, ihc ρ]
    refine bind_congr fun sv => ?_
    cases sv with
    | inl xv => dsimp only [wireEval, Expr.eval, env_get_zero]; rw [wireEval_lift1_wk1, wireEval_lift1_wk1]; exact iha (.cons xv ρ)
    | inr yv => dsimp only [wireEval, Expr.eval, env_get_zero]; rw [wireEval_lift1_wk1, wireEval_lift1_wk1]; exact ihb (.cons yv ρ)
  | findB K a b iha ihb | anyB K a b iha ihb | mapB K a b iha ihb =>
    intro ρ; dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_rel tbl (fun x y => wireEval x _ = wireEval y _)
      (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB]) ?_ ?_
    · first
      | exact congrArg pure (DynIdBase.elimDynExpr_eval L idA idB (.findB K a b) ρ)
      | exact congrArg pure (DynIdBase.elimDynExpr_eval L idA idB (.anyB K a b) ρ)
      | exact congrArg pure (DynIdBase.elimDynExpr_eval L idA idB (.mapB K a b) ρ)
    · simp only [wireEval, iha ρ]
      refine bind_congr fun xs => ?_; dsimp only [Expr.eval, env_get_zero]
      rw [wireEval_lift1_wk1_append _ (liftE I Emb tbl stbl (instDynExpr L idA idB b)) xs ρ _
        (fun x => ihb (.cons x ρ))]
  | foldrB K a b c iha ihb ihc =>
    intro ρ; dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_rel tbl (fun x y => wireEval x _ = wireEval y _)
      (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB])
      (congrArg pure (DynIdBase.elimDynExpr_eval L idA idB (.foldrB K a b c) ρ)) ?_
    simp only [wireEval, iha ρ]
    refine bind_congr fun xs => bind_congr fun rev => ?_
    dsimp only [Comp.wk2]; rw [wireEval_wk2, wireEval_wk2, ihb ρ]
    refine bind_congr fun zv => ?_; dsimp only [Expr.eval, env_get_zero, env_get_succ]
    rw [wireEval_lift2_wk3_append _ (liftE I Emb tbl stbl (instDynExpr L idA idB c)) zv rev xs ρ _
      (fun x acc => ihc (.cons x (.cons acc ρ)))]
  | tset c a b ihc iha ihb =>
    intro ρ; dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_rel tbl (fun x y => wireEval x _ = wireEval y _)
      (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB])
      (congrArg pure (DynIdBase.elimDynExpr_eval L idA idB (.tset c a b) ρ)) ?_
    simp only [wireEval, ihc ρ]
    refine bind_congr fun _ => ?_; rw [wireEval_wk1, wireEval_wk1, iha ρ]
    refine bind_congr fun _ => ?_; rw [wireEval_wk2, wireEval_wk2, ihb ρ]; rfl
  | op o a iha =>
    intro ρ; rcases o with o | (isB | odd)
    · dsimp only [dynExtOps] at a iha ⊢; dsimp only [elimDynExpr, instDynExpr, liftE]
      by_cases ho : (tbl o).isSome = true
      · simp only [ho, ↓reduceDIte, wireEval, iha ρ]
        refine bind_congr fun xv => ?_; dsimp only [Expr.eval, env_get_zero]
        exact bind_congr fun rv => congrArg pure
          ((postE_eval_any ((tbl o).get ho) rv xv _).trans (postE_eval_any ((tbl o).get ho) rv xv ρ).symm)
      · simp only [ho, Bool.false_eq_true, ↓reduceDIte]
        refine guardQ_rel tbl (fun x y => wireEval x _ = wireEval y _)
          (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB a])
          (by simp only [wireEval, Expr.eval, DynIdBase.elimDynExpr_eval L idA idB a ρ])
          (by simp only [wireEval, iha ρ]; rfl)
    · cases hq : qFree tbl (instDynExpr L idA idB (.op (Sum.inr (.idKey isB)) a)) with
      | true =>
        rw [liftE_of_qFree I Emb tbl stbl _ ((qFree_elimDynExpr_eq L tbl hPure idA idB _).trans hq),
            liftE_of_qFree I Emb tbl stbl _ hq]
        simp only [wireEval, DynIdBase.elimDynExpr_eval L idA idB (.op (Sum.inr (.idKey isB)) a) ρ]
      | false =>
        obtain ⟨h1, h2⟩ := liftE_elimDyn_idKey_false emb I Emb tbl stbl hTbl idA idB isB a hq
        rw [h1, h2]; simp only [wireEval, bind_assoc, pure_bind, iha ρ]
        refine bind_congr fun ⟨⟩ => congrArg pure ?_
        have hId := DynIdBase.elimDynExpr_eval L idA idB
          (.op (Sum.inr (.idKey isB))
            (show Expr (dynExtOps O) _ ((dynExtOps O).dom (Sum.inr (.idKey isB))) from .unit)) ρ
        dsimp only [elimDynExpr, instDynExpr, Expr.eval, env_get_zero, env_get_succ] at hId
        simp only [L.eval_mkPure, Expr.eval, env_get_zero] at hId ⊢; exact hId
    · cases hq : qFree tbl (instDynExpr L idA idB (.op (Sum.inr (.lIds66 odd)) a)) with
      | true =>
        rw [liftE_of_qFree I Emb tbl stbl _ ((qFree_elimDynExpr_eq L tbl hPure idA idB _).trans hq),
            liftE_of_qFree I Emb tbl stbl _ hq]
        simp only [wireEval, DynIdBase.elimDynExpr_eval L idA idB (.op (Sum.inr (.lIds66 odd)) a) ρ]
      | false =>
        obtain ⟨h1, h2⟩ := liftE_elimDyn_lIds66_false emb I Emb tbl stbl hTbl idA idB odd a hq
        rw [h1, h2]; simp only [wireEval, iha ρ]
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
  have hqE : ∀ {Γ t} (e : Expr (dynExtOps O) Γ t),
      qFree tbl (elimDynExpr L e) = qFree tbl (instDynExpr L idA idB e) :=
    fun e => qFree_elimDynExpr_eq L tbl hPure idA idB e
  have hW : ∀ {Γ t} (e : Expr (dynExtOps O) Γ t) (ρ : Env Γ),
      wireEval (liftE I Emb tbl stbl (elimDynExpr L e)) (appendEnv ρ (.cons (idA, idB) .nil)) =
        wireEval (liftE I Emb tbl stbl (instDynExpr L idA idB e)) ρ :=
    fun e ρ => wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB e ρ
  have hE : ∀ {Γ t} (e : Expr (dynExtOps O) Γ t) (ρ : Env Γ),
      (elimDynExpr L e).eval (appendEnv ρ (.cons (idA, idB) .nil)) = (instDynExpr L idA idB e).eval ρ :=
    fun e ρ => DynIdBase.elimDynExpr_eval L idA idB e ρ
  intro Γ t c; induction c with
  | ret e => exact hW e
  | bind _ _ ihc ihk =>
    intro ρ; simp only [elimDynComp, instDynComp, liftC, wireEval, ihc ρ]
    exact bind_congr fun x => ihk (.cons x ρ)
  | ite b _ _ ihc ihd =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC]; rw [hqE b]
    cases qFree tbl (instDynExpr L idA idB b)
    · simp only [Bool.false_eq_true, ↓reduceIte, wireEval, hW b ρ]
      refine bind_congr fun bv => ?_
      cases bv <;> simp only [Expr.eval, env_get_zero, Comp.wk1, Bool.false_eq_true, ↓reduceIte, wireEval_wk1]
      · exact ihd ρ
      · exact ihc ρ
    · simp only [↓reduceIte, wireEval, hE b ρ]
      split_ifs <;> [exact ihc ρ; exact ihd ρ]
  | caseOpt b _ _ ihc ihd =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC]; rw [hqE b]
    cases qFree tbl (instDynExpr L idA idB b)
    · simp only [Bool.false_eq_true, ↓reduceIte, wireEval, hW b ρ]
      refine bind_congr fun ov => ?_
      cases ov with
      | none => dsimp only [wireEval, Expr.eval, env_get_zero, Comp.wk1]; rw [wireEval_wk1, wireEval_wk1]; exact ihc ρ
      | some xv => dsimp only [wireEval, Expr.eval, env_get_zero]; rw [wireEval_lift1_wk1, wireEval_lift1_wk1]; exact ihd (.cons xv ρ)
    · simp only [↓reduceIte, wireEval, hE b ρ]
      cases (instDynExpr L idA idB b).eval ρ with | none => exact ihc ρ | some xv => exact ihd (.cons xv ρ)
  | caseSum b _ _ ihc ihd =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC]; rw [hqE b]
    cases qFree tbl (instDynExpr L idA idB b)
    · simp only [Bool.false_eq_true, ↓reduceIte, wireEval, hW b ρ]
      refine bind_congr fun sv => ?_
      cases sv with
      | inl xv => dsimp only [wireEval, Expr.eval, env_get_zero]; rw [wireEval_lift1_wk1, wireEval_lift1_wk1]; exact ihc (.cons xv ρ)
      | inr yv => dsimp only [wireEval, Expr.eval, env_get_zero]; rw [wireEval_lift1_wk1, wireEval_lift1_wk1]; exact ihd (.cons yv ρ)
    · simp only [↓reduceIte, wireEval, hE b ρ]
      cases (instDynExpr L idA idB b).eval ρ with | inl xv => exact ihc (.cons xv ρ) | inr yv => exact ihd (.cons yv ρ)
  | sample s e =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC]; rw [hqE e]
    by_cases hs : (stbl s).isSome = true <;>
      (simp only [hs, ↓reduceDIte, Bool.false_eq_true]; cases qFree tbl (instDynExpr L idA idB e)
       · simp only [Bool.false_eq_true, ↓reduceIte, wireEval, hW e ρ]
         exact bind_congr fun _ => by dsimp only [Expr.eval, env_get_zero]; rfl
       · simp only [↓reduceIte, wireEval]; erw [hE e ρ]; rfl)
  | query _ e =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC]; rw [hqE e]
    cases qFree tbl (instDynExpr L idA idB e)
    · simp only [Bool.false_eq_true, ↓reduceIte, wireEval, hW e ρ]
      exact bind_congr fun _ => by dsimp only [Expr.eval, env_get_zero]; rfl
    · simp only [↓reduceIte, wireEval]; erw [hE e ρ]; rfl
  | iter _ e body ih | findM _ e body ih | anyM _ e body ih | mapM _ e body ih =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC]; rw [hqE e]
    cases qFree tbl (instDynExpr L idA idB e)
    · simp only [Bool.false_eq_true, ↓reduceIte, wireEval, hW e ρ]
      refine bind_congr fun ev => ?_; dsimp only [Expr.eval, env_get_zero]
      rw [wireEval_lift1_wk1_append _ (liftC I Emb tbl stbl (instDynComp L idA idB body)) ev ρ _
        (fun a => ih (.cons a ρ))]
    · have hb : (fun a => wireEval (liftC I Emb tbl stbl (elimDynComp L body))
            (.cons a (appendEnv ρ (.cons (idA, idB) .nil)))) =
          fun a => wireEval (liftC I Emb tbl stbl (instDynComp L idA idB body)) (.cons a ρ) :=
        funext fun a => ih (.cons a ρ)
      simp only [↓reduceIte, wireEval, hE e ρ, hb]
  | consumeFirstM _ l p mk ih =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC]; rw [hqE l, hqE mk]
    by_cases hq : (qFree tbl (instDynExpr L idA idB l) && qFree tbl (instDynExpr L idA idB mk)) = true
    · have hp : (fun x => wireEval (liftC I Emb tbl stbl (elimDynComp L p))
            (.cons x (appendEnv ρ (.cons (idA, idB) .nil)))) =
          fun x => wireEval (liftC I Emb tbl stbl (instDynComp L idA idB p)) (.cons x ρ) :=
        funext fun x => ih (.cons x ρ)
      have hmk : (fun x => (elimDynExpr L mk).eval (.cons x (appendEnv ρ (.cons (idA, idB) .nil)))) =
          fun x => (instDynExpr L idA idB mk).eval (.cons x ρ) := funext fun x => hE mk (.cons x ρ)
      simp only [hq, ↓reduceIte, wireEval, hE l ρ, hp, hmk]
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, wireEval, hW l ρ]
      refine bind_congr fun xs => ?_; dsimp only [Expr.eval, env_get_zero, env_get_succ]
      rw [wireEval_consume_mk_append _ (liftE I Emb tbl stbl (instDynExpr L idA idB mk)) xs ρ _
        (fun x => hW mk (.cons x ρ))]
      refine bind_congr fun prs => ?_
      rw [wireEval_consume_p_append _ (liftC I Emb tbl stbl (instDynComp L idA idB p)) prs xs ρ _
        (fun x => ih (.cons x ρ))]
  | foldM _ l z body ih =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC]; rw [hqE l, hqE z]
    by_cases hq : (qFree tbl (instDynExpr L idA idB l) && qFree tbl (instDynExpr L idA idB z)) = true
    · have hb : (fun x acc => wireEval (liftC I Emb tbl stbl (elimDynComp L body))
            (.cons x (.cons acc (appendEnv ρ (.cons (idA, idB) .nil))))) =
          fun x acc => wireEval (liftC I Emb tbl stbl (instDynComp L idA idB body)) (.cons x (.cons acc ρ)) :=
        funext fun x => funext fun acc => ih (.cons x (.cons acc ρ))
      simp only [hq, ↓reduceIte, wireEval, hE l ρ, hE z ρ, hb]
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, wireEval, hW l ρ]
      refine bind_congr fun xs => ?_; dsimp only [Comp.wk1]
      rw [wireEval_wk1, wireEval_wk1, hW z ρ]
      refine bind_congr fun zv => ?_; dsimp only [Expr.eval, env_get_zero, env_get_succ]
      rw [wireEval_lift2_wk2_append _ (liftC I Emb tbl stbl (instDynComp L idA idB body)) zv xs ρ _
        (fun x acc => ih (.cons x (.cons acc ρ)))]

omit emb hTbl in
private theorem cost_guardQ_unary {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} {u v : Ty (atomicSig ℓ Pt)}
    {f₁ : Expr O Γ₁ v} {f₂ : Expr O Γ₂ v}
    {c₁ : Comp O (withOpQ I Emb tbl stbl) Γ₁ u} {c₂ : Comp O (withOpQ I Emb tbl stbl) Γ₂ u}
    {r₁ : Expr O (u :: Γ₁) v} {r₂ : Expr O (u :: Γ₂) v} {m : ℕ}
    (hq : qFree tbl f₁ = qFree tbl f₂)
    (hE : f₁.cost ≤ f₂.cost + 12 * m)
    (hC : c₁.cost ≤ c₂.cost + 12 * m)
    (hR : r₁.cost = r₂.cost) :
    (guardQ tbl f₁ (.bind c₁ (.ret r₁))).cost ≤
      (guardQ tbl f₂ (.bind c₂ (.ret r₂))).cost + 12 * m :=
  guardQ_rel tbl (fun x y => x.cost ≤ y.cost + 12 * m) hq
    (nat_add12_1 hE)
    (by dsimp only [Comp.cost]; rw [hR]; exact nat_add12_1 (nat_add12_1 hC))

omit emb hTbl in
private theorem cost_guardQ_bin {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} {u₁ u₂ v : Ty (atomicSig ℓ Pt)}
    {f₁ : Expr O Γ₁ v} {f₂ : Expr O Γ₂ v}
    {c₁ : Comp O (withOpQ I Emb tbl stbl) Γ₁ u₁} {c₂ : Comp O (withOpQ I Emb tbl stbl) Γ₂ u₁}
    {d₁ : Comp O (withOpQ I Emb tbl stbl) Γ₁ u₂} {d₂ : Comp O (withOpQ I Emb tbl stbl) Γ₂ u₂}
    {r₁ : Expr O (u₂ :: u₁ :: Γ₁) v} {r₂ : Expr O (u₂ :: u₁ :: Γ₂) v} {m₁ m₂ : ℕ}
    (hq : qFree tbl f₁ = qFree tbl f₂)
    (hE : f₁.cost ≤ f₂.cost + 12 * (m₁ + m₂))
    (hC : c₁.cost ≤ c₂.cost + 12 * m₁)
    (hD : d₁.cost ≤ d₂.cost + 12 * m₂)
    (hR : r₁.cost = r₂.cost) :
    (guardQ tbl f₁ (.bind c₁ (.bind d₁.wk1 (.ret r₁)))).cost ≤
      (guardQ tbl f₂ (.bind c₂ (.bind d₂.wk1 (.ret r₂)))).cost + 12 * (m₁ + m₂) := by
  refine guardQ_rel tbl (fun x y => x.cost ≤ y.cost + 12 * (m₁ + m₂)) hq (nat_add12_1 hE) ?_
  dsimp only [Comp.cost, Comp.wk1]
  rw [FsSimLWireBase.compCost_renameM_eq, FsSimLWireBase.compCost_renameM_eq, hR]
  have := nat_add12_2 hC hD (c := r₂.cost + 1 + 1 + 1); pm_omega

/-- Lifted `liftE` `.cost` transfer with exact `+ 12 * maxLIdsE e` (`+ 0` when `noLIdsE e = true`). -/
theorem cost_liftE_elimDynExpr_le (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t),
      (liftE I Emb tbl stbl (elimDynExpr L e)).cost ≤
        (liftE I Emb tbl stbl (instDynExpr L idA idB e)).cost + 12 * maxLIdsE e := by
  have hPure := emb_qFree_pure emb tbl hTbl
  intro Γ t e; induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact Nat.le_refl _
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih | inl a ih
  | inr a ih | some a ih | len a ih | tconst a ih =>
    exact cost_guardQ_unary I Emb tbl stbl
      (qFree_elimDynExpr_eq L tbl hPure idA idB a)
      (nat_add12_1 (cost_elimDynExpr_le_add L idA idB a)) ih rfl
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb
  | tget a b iha ihb =>
    exact cost_guardQ_bin I Emb tbl stbl
      (congrArg₂ (· && ·) (qFree_elimDynExpr_eq L tbl hPure idA idB a) (qFree_elimDynExpr_eq L tbl hPure idA idB b))
      (nat_add12_2 (cost_elimDynExpr_le_add L idA idB a) (cost_elimDynExpr_le_add L idA idB b))
      iha ihb rfl
  | appendL _ a b iha ihb =>
    exact cost_guardQ_bin I Emb tbl stbl
      (congrArg₂ (· && ·) (qFree_elimDynExpr_eq L tbl hPure idA idB a) (qFree_elimDynExpr_eq L tbl hPure idA idB b))
      (nat_add12_1 (nat_add12_2 (cost_elimDynExpr_le_add L idA idB a) (cost_elimDynExpr_le_add L idA idB b)))
      iha ihb rfl
  | letE a b iha ihb =>
    exact guardQ_rel tbl (fun x y => x.cost ≤ y.cost + 12 * _)
      (qFree_elimDynExpr_eq L tbl hPure idA idB (.letE a b))
      (nat_add12_1 (cost_elimDynExpr_le_add L idA idB (.letE a b)))
      (nat_add12_2 iha ihb)
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb =>
    refine guardQ_rel tbl (fun x y => x.cost ≤ y.cost + 12 * _)
      (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB c,
            qFree_elimDynExpr_eq L tbl hPure idA idB a, qFree_elimDynExpr_eq L tbl hPure idA idB b])
      (nat_add12_1 (nat_add12_max (cost_elimDynExpr_le_add L idA idB c)
        (cost_elimDynExpr_le_add L idA idB a) (cost_elimDynExpr_le_add L idA idB b))) ?_
    dsimp only [Comp.cost, Comp.wk1, Expr.cost, maxLIdsE]
    try rw [FsSimLWireBase.compCost_renameM_eq, FsSimLWireBase.compCost_renameM_eq]
    try rw [FsSimLWireBase.compCost_renameM_eq, FsSimLWireBase.compCost_renameM_eq]
    have := nat_add12_max ihc iha ihb (k := 3); pm_omega
  | tset c a b ihc iha ihb =>
    refine guardQ_rel tbl (fun x y => x.cost ≤ y.cost + 12 * _)
      (qFree_elimDynExpr_eq L tbl hPure idA idB (.tset c a b))
      (nat_add12_1 (cost_elimDynExpr_le_add L idA idB (.tset c a b))) ?_
    dsimp only [Comp.cost, Comp.wk1, Comp.wk2, Expr.cost, maxLIdsE]
    rw [FsSimLWireBase.compCost_renameM_eq, FsSimLWireBase.compCost_renameM_eq,
      FsSimLWireBase.compCost_renameM_eq, FsSimLWireBase.compCost_renameM_eq]
    have := nat_add12_3 ihc iha ihb (k := 8); pm_omega
  | findB K a b iha ihb | anyB K a b iha ihb | mapB K a b iha ihb =>
    refine guardQ_rel tbl (fun x y => x.cost ≤ y.cost + 12 * _)
      (congrArg₂ (· && ·) (qFree_elimDynExpr_eq L tbl hPure idA idB a) (qFree_elimDynExpr_eq L tbl hPure idA idB b))
      (nat_add12_1 (nat_add12_loop (K := K) (cost_elimDynExpr_le_add L idA idB a) (cost_elimDynExpr_le_add L idA idB b))) ?_
    dsimp only [Comp.cost, Expr.cost, maxLIdsE]
    rw [FsSimLWireBase.compCost_renameM_eq, FsSimLWireBase.compCost_renameM_eq]
    have := nat_add12_loop (K := K) iha ihb (k := 3); pm_omega
  | foldrB K a b c iha ihb ihc =>
    refine guardQ_rel tbl (fun x y => x.cost ≤ y.cost + 12 * _)
      (qFree_elimDynExpr_eq L tbl hPure idA idB (.foldrB K a b c))
      (nat_add12_1 (cost_elimDynExpr_le_add L idA idB (.foldrB K a b c))) ?_
    dsimp only [Comp.cost, Comp.wk2, Expr.cost, maxLIdsE]
    rw [FsSimLWireBase.compCost_renameM_eq, FsSimLWireBase.compCost_renameM_eq,
      FsSimLWireBase.compCost_renameM_eq, FsSimLWireBase.compCost_renameM_eq]
    have := nat_add12_fold (K := K) iha ihb ihc (k := 8); pm_omega
  | @op Γ₀ o a iha =>
    rcases o with o | (isB | odd)
    · dsimp only [dynExtOps] at a iha ⊢; dsimp only [elimDynExpr, instDynExpr, liftE]
      by_cases ho : (tbl o).isSome = true
      · simp only [ho, ↓reduceDIte, Comp.cost, maxLIdsE, Expr.cost]
        erw [Computational.Proofs.ReductionDsl.OpQuery.OpQ.postE_cost ((tbl o).get ho),
          Computational.Proofs.ReductionDsl.OpQuery.OpQ.postE_cost ((tbl o).get ho)]; pm_omega
      · simp only [ho, Bool.false_eq_true, ↓reduceDIte]
        exact cost_guardQ_unary I Emb tbl stbl
          (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB a])
          (nat_add12_1 (cost_elimDynExpr_le_add L idA idB a)) iha rfl
    · cases hq : qFree tbl (instDynExpr L idA idB (.op (Sum.inr (.idKey isB)) a)) with
      | true =>
        rw [liftE_of_qFree I Emb tbl stbl _ ((qFree_elimDynExpr_eq L tbl hPure idA idB _).trans hq),
            liftE_of_qFree I Emb tbl stbl _ hq]
        exact nat_add12_1 (cost_elimDynExpr_le_add L idA idB (.op (Sum.inr (.idKey isB)) a))
      | false =>
        obtain ⟨h1, h2⟩ := liftE_elimDyn_idKey_false emb I Emb tbl stbl hTbl idA idB isB a hq
        dsimp only [dynExtOps] at a iha; rw [h1, h2]
        dsimp only [Comp.cost, maxLIdsE]; rw [L.cost_mkPure, L.cost_mkPure]
        cases isB <;> simp only [↓reduceIte, Bool.false_eq_true, Expr.cost, AtomicPureOp.cost, PNat.val_ofNat] <;> pm_omega
    · cases hq : qFree tbl (instDynExpr L idA idB (.op (Sum.inr (.lIds66 odd)) a)) with
      | true =>
        rw [liftE_of_qFree I Emb tbl stbl _ ((qFree_elimDynExpr_eq L tbl hPure idA idB _).trans hq),
            liftE_of_qFree I Emb tbl stbl _ hq]
        exact nat_add12_1 (cost_elimDynExpr_le_add L idA idB (.op (Sum.inr (.lIds66 odd)) a))
      | false =>
        obtain ⟨h1, h2⟩ := liftE_elimDyn_lIds66_false emb I Emb tbl stbl hTbl idA idB odd a hq
        have hlidsLen := (CryptoGames.Ratchet.LibsignalInst.lIds (idsOf idA idB) (if odd then 1 else 0)).toList_length
        dsimp only [dynExtOps] at a iha; rw [h1, h2]; dsimp only [Comp.cost, maxLIdsE]
        have := cost_lidsRhsExpr L odd Γ₀; rw [L.cost_mkPure (.bytesLit 66 _)]
        simp only [Expr.cost, AtomicPureOp.cost, PNat.val_ofNat, hlidsLen]; pm_omega

theorem cost_liftC_elimDynComp_le (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      (liftC I Emb tbl stbl (elimDynComp L c)).cost ≤
        (liftC I Emb tbl stbl (instDynComp L idA idB c)).cost + 12 * maxLIdsC c := by
  have hPure := emb_qFree_pure emb tbl hTbl
  intro Γ t c; induction c with
  | ret e => exact cost_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl idA idB e
  | bind _ _ ihc ihk => exact nat_add12_2 ihc ihk
  | sample s e =>
    have he := cost_elimDynExpr_le_add L idA idB e
    have hce := cost_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl idA idB e
    dsimp only [elimDynComp, instDynComp, liftC]; rw [qFree_elimDynExpr_eq L tbl hPure idA idB e]
    by_cases hs : (stbl s).isSome = true <;> by_cases hq : qFree tbl (instDynExpr L idA idB e) = true <;>
      simp only [hs, hq, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, maxLIdsC]
    · erw [cost_withOpQ_qs I Emb tbl stbl, cost_withOpQ_qs I Emb tbl stbl]; exact nat_add12_1 he
    · simp only [Comp.cost, Expr.cost]; pm_omega
    · erw [cost_withOpQ_sp I Emb tbl stbl, cost_withOpQ_sp I Emb tbl stbl]; exact nat_add12_1 he
    · simp only [Comp.cost, Expr.cost]; pm_omega
  | query _ e =>
    have he := cost_elimDynExpr_le_add L idA idB e
    have hce := cost_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl idA idB e
    dsimp only [elimDynComp, instDynComp, liftC]; rw [qFree_elimDynExpr_eq L tbl hPure idA idB e]
    by_cases hq : qFree tbl (instDynExpr L idA idB e) = true <;>
      simp only [hq, ↓reduceIte, Bool.false_eq_true, maxLIdsC]
    · erw [cost_withOpQ_qg I Emb tbl stbl, cost_withOpQ_qg I Emb tbl stbl]; exact nat_add12_1 he
    · simp only [Comp.cost, Expr.cost]; pm_omega
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
    have hb := cost_elimDynExpr_le_add L idA idB b
    have hcb := cost_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl idA idB b
    dsimp only [elimDynComp, instDynComp, liftC]; rw [qFree_elimDynExpr_eq L tbl hPure idA idB b]
    split_ifs
    · exact nat_add12_max hb ih1 ih2
    · dsimp only [Comp.cost, Comp.wk1, Expr.cost, maxLIdsC]
      try rw [FsSimLWireBase.compCost_renameM_eq, FsSimLWireBase.compCost_renameM_eq]
      try rw [FsSimLWireBase.compCost_renameM_eq, FsSimLWireBase.compCost_renameM_eq]
      have := nat_add12_max hcb ih1 ih2 (k := 3); pm_omega
  | iter n e _ ih | findM n e _ ih | anyM n e _ ih | mapM n e _ ih =>
    have he := cost_elimDynExpr_le_add L idA idB e
    have hce := cost_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl idA idB e
    dsimp only [elimDynComp, instDynComp, liftC]; rw [qFree_elimDynExpr_eq L tbl hPure idA idB e]
    split_ifs
    · exact nat_add12_loop (K := n) he ih
    · dsimp only [Comp.cost, Expr.cost, maxLIdsC]
      rw [FsSimLWireBase.compCost_renameM_eq, FsSimLWireBase.compCost_renameM_eq]
      have := nat_add12_loop (K := n) hce ih (k := 3); pm_omega
  | consumeFirstM K l p mk ih =>
    have := cost_elimDynExpr_le_add L idA idB l; have hmkE := cost_elimDynExpr_le_add L idA idB mk
    have := cost_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl idA idB l
    have hmkC := cost_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl idA idB mk
    dsimp only [elimDynComp, instDynComp, liftC]
    rw [qFree_elimDynExpr_eq L tbl hPure idA idB l, qFree_elimDynExpr_eq L tbl hPure idA idB mk]
    by_cases hq : (qFree tbl (instDynExpr L idA idB l) && qFree tbl (instDynExpr L idA idB mk)) = true
    · have hm : K * ((liftC I Emb tbl stbl (elimDynComp L p)).cost + (elimDynExpr L mk).cost + 1) ≤
          K * ((liftC I Emb tbl stbl (instDynComp L idA idB p)).cost +
            (instDynExpr L idA idB mk).cost + 1) + 12 * (K * (maxLIdsC p + maxLIdsE mk)) := by
        have := Nat.mul_le_mul_left K (Nat.add_le_add_right (Nat.add_le_add ih hmkE) 1); nlinarith
      simp only [hq, ↓reduceIte, Comp.cost, maxLIdsC]; pm_omega
    · have := mul_le_add12 K _ _ _ 5 hmkC; have := mul_le_add12 K _ _ _ 8 ih
      simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.cost,
        FsSimLWireBase.compCost_renameM_eq, Expr.cost, maxLIdsC]; nlinarith
  | foldM K l z _ ih =>
    have hl := cost_elimDynExpr_le_add L idA idB l; have hz := cost_elimDynExpr_le_add L idA idB z
    have hcl := cost_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl idA idB l
    have hcz := cost_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl idA idB z
    dsimp only [elimDynComp, instDynComp, liftC]
    rw [qFree_elimDynExpr_eq L tbl hPure idA idB l, qFree_elimDynExpr_eq L tbl hPure idA idB z]
    split_ifs
    · exact nat_add12_fold (K := K) hl hz ih
    · dsimp only [Comp.cost, Comp.wk1, Expr.cost, maxLIdsC]
      rw [FsSimLWireBase.compCost_renameM_eq, FsSimLWireBase.compCost_renameM_eq,
        FsSimLWireBase.compCost_renameM_eq, FsSimLWireBase.compCost_renameM_eq]
      have := nat_add12_fold (K := K) hcl hcz ih (k := 5); pm_omega

omit emb hTbl in
private theorem compQFit_guardQ_unary
    {A : AnsPred (withOpQ I Emb tbl stbl)}
    {Q : ∀ g : (withOpQ I Emb tbl stbl).Tag, ((withOpQ I Emb tbl stbl).dom g).denote → Prop}
    {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} {u v : Ty (atomicSig ℓ Pt)}
    {f₁ : Expr O Γ₁ v} {f₂ : Expr O Γ₂ v}
    {c₁ : Comp O (withOpQ I Emb tbl stbl) Γ₁ u} {c₂ : Comp O (withOpQ I Emb tbl stbl) Γ₂ u}
    {r₁ : Expr O (u :: Γ₁) v} {r₂ : Expr O (u :: Γ₂) v}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hq : qFree tbl f₁ = qFree tbl f₂)
    (hW : wireEval c₁ ρ₁ = wireEval c₂ ρ₂)
    (hQ : compQFit A Q c₁ ρ₁ ↔ compQFit A Q c₂ ρ₂) :
    compQFit A Q (guardQ tbl f₁ (.bind c₁ (.ret r₁))) ρ₁ ↔
      compQFit A Q (guardQ tbl f₂ (.bind c₂ (.ret r₂))) ρ₂ :=
  guardQ_compQFit tbl hq (by simp only [compQFit, hW, hQ])

omit emb hTbl in
private theorem compQFit_guardQ_bin
    {A : AnsPred (withOpQ I Emb tbl stbl)}
    {Q : ∀ g : (withOpQ I Emb tbl stbl).Tag, ((withOpQ I Emb tbl stbl).dom g).denote → Prop}
    {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} {u₁ u₂ v : Ty (atomicSig ℓ Pt)}
    {f₁ : Expr O Γ₁ v} {f₂ : Expr O Γ₂ v}
    {c₁ : Comp O (withOpQ I Emb tbl stbl) Γ₁ u₁} {c₂ : Comp O (withOpQ I Emb tbl stbl) Γ₂ u₁}
    {d₁ : Comp O (withOpQ I Emb tbl stbl) Γ₁ u₂} {d₂ : Comp O (withOpQ I Emb tbl stbl) Γ₂ u₂}
    {r₁ : Expr O (u₂ :: u₁ :: Γ₁) v} {r₂ : Expr O (u₂ :: u₁ :: Γ₂) v}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hq : qFree tbl f₁ = qFree tbl f₂)
    (hW : wireEval c₁ ρ₁ = wireEval c₂ ρ₂)
    (hQc : compQFit A Q c₁ ρ₁ ↔ compQFit A Q c₂ ρ₂)
    (hQd : compQFit A Q d₁ ρ₁ ↔ compQFit A Q d₂ ρ₂) :
    compQFit A Q (guardQ tbl f₁ (.bind c₁ (.bind d₁.wk1 (.ret r₁)))) ρ₁ ↔
      compQFit A Q (guardQ tbl f₂ (.bind c₂ (.bind d₂.wk1 (.ret r₂)))) ρ₂ := by
  refine guardQ_compQFit tbl hq ?_
  simp only [compQFit, hW]; refine qfit_bind_iff hQc fun _ => ?_
  simp only [Comp.wk1, wireEval_wk1, compQFit_wk1, hQd, imp_true_iff, and_true]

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
  have hqE : ∀ {Γ t} (e : Expr (dynExtOps O) Γ t),
      qFree tbl (elimDynExpr L e) = qFree tbl (instDynExpr L idA idB e) :=
    fun e => qFree_elimDynExpr_eq L tbl hPure idA idB e
  have hW : ∀ {Γ t} (e : Expr (dynExtOps O) Γ t) (ρ : Env Γ),
      wireEval (liftE I Emb tbl stbl (elimDynExpr L e)) (appendEnv ρ (.cons (idA, idB) .nil)) =
        wireEval (liftE I Emb tbl stbl (instDynExpr L idA idB e)) ρ :=
    fun e ρ => wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB e ρ
  intro Γ t e; induction e with
  | var _ | unit | bool _ | nat _ | none | nil =>
    intro _; exact Iff.rfl
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih | inl a ih
  | inr a ih | some a ih | len a ih | tconst a ih =>
    intro ρ; exact compQFit_guardQ_unary I Emb tbl stbl (hqE a) (hW a ρ) (ih ρ)
  | letE a b iha ihb =>
    intro ρ; dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_compQFit tbl (hqE (.letE a b)) ?_
    simp only [compQFit, hW a ρ]; exact qfit_bind_iff (iha ρ) fun x => ihb (.cons x ρ)
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
    intro ρ; exact compQFit_guardQ_bin I Emb tbl stbl (congrArg₂ (· && ·) (hqE a) (hqE b)) (hW a ρ) (iha ρ) (ihb ρ)
  | ite c _ _ ihc iha ihb =>
    intro ρ; dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_compQFit tbl (by simp only [qFree, hqE]) ?_
    simp only [compQFit, hW c ρ]; refine qfit_bind_iff (ihc ρ) fun _ => ?_
    dsimp only [Expr.eval, env_get_zero, Comp.wk1]; split_ifs <;> simp only [compQFit_wk1, iha ρ, ihb ρ]
  | caseOpt c _ _ ihc iha ihb =>
    intro ρ; dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_compQFit tbl (by simp only [qFree, hqE]) ?_
    simp only [compQFit, hW c ρ]; refine qfit_bind_iff (ihc ρ) fun ov => ?_
    cases ov with
    | none => dsimp only [Expr.eval, env_get_zero, Comp.wk1]; rw [compQFit_wk1, compQFit_wk1]; exact iha ρ
    | some xv => dsimp only [Expr.eval, env_get_zero]; rw [compQFit_lift1_wk1, compQFit_lift1_wk1]; exact ihb (.cons xv ρ)
  | caseSum c _ _ ihc iha ihb =>
    intro ρ; dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_compQFit tbl (by simp only [qFree, hqE]) ?_
    simp only [compQFit, hW c ρ]; refine qfit_bind_iff (ihc ρ) fun sv => ?_
    cases sv with
    | inl xv => dsimp only [Expr.eval, env_get_zero]; rw [compQFit_lift1_wk1, compQFit_lift1_wk1]; exact iha (.cons xv ρ)
    | inr yv => dsimp only [Expr.eval, env_get_zero]; rw [compQFit_lift1_wk1, compQFit_lift1_wk1]; exact ihb (.cons yv ρ)
  | findB _ a _ iha ihb | anyB _ a _ iha ihb | mapB _ a _ iha ihb =>
    intro ρ; dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_compQFit tbl (by simp only [qFree, hqE]) ?_
    simp only [compQFit, hW a ρ]
    refine qfit_bind_iff (iha ρ) fun _ => forall_congr' fun x => imp_congr_right fun _ => ?_
    rw [compQFit_lift1_wk1, compQFit_lift1_wk1]; exact ihb (.cons x ρ)
  | foldrB _ a b c iha ihb ihc =>
    intro ρ; dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_compQFit tbl (by simp only [qFree, hqE]) ?_
    simp only [compQFit, hW a ρ]
    refine qfit_bind_iff (iha ρ) fun xs => qfit_bind_iff Iff.rfl fun rev => ?_
    simp only [Comp.wk2, wireEval_wk2, compQFit_wk2, hW b ρ]
    refine qfit_bind_iff (ihb ρ) fun zv => ?_; dsimp only [Expr.eval, env_get_zero, env_get_succ]
    rw [wireEval_lift2_wk3_append _ (liftE I Emb tbl stbl (instDynExpr L idA idB c)) zv rev xs ρ _
      (fun x acc => hW c (.cons x (.cons acc ρ)))]
    refine forall_congr' fun _ => imp_congr_right fun _ => forall_congr' fun x =>
      imp_congr_right fun _ => forall_congr' fun acc => imp_congr_right fun _ => ?_
    rw [compQFit_lift2_wk3, compQFit_lift2_wk3]; exact ihc (.cons x (.cons acc ρ))
  | tset c a b ihc iha ihb =>
    intro ρ; dsimp only [elimDynExpr, instDynExpr, liftE]
    refine guardQ_compQFit tbl (by simp only [qFree, hqE]) ?_
    simp only [compQFit, hW c ρ]; refine qfit_bind_iff (ihc ρ) fun _ => ?_
    simp only [Comp.wk1, Comp.wk2, wireEval_wk1, compQFit_wk1, hW a ρ]
    refine qfit_bind_iff (iha ρ) fun _ => ?_
    simp only [wireEval_wk2, compQFit_wk2, hW b ρ, ihb ρ]
  | op o a iha =>
    intro ρ; rcases o with o | (isB | odd)
    · dsimp only [dynExtOps] at a iha ⊢; dsimp only [elimDynExpr, instDynExpr, liftE]
      by_cases ho : (tbl o).isSome = true
      · simp only [ho, ↓reduceDIte, compQFit, hW a ρ]
        exact qfit_bind_iff (iha ρ) fun _ => by dsimp only [Expr.eval, env_get_zero]; rfl
      · simp only [ho, Bool.false_eq_true, ↓reduceDIte]
        refine guardQ_compQFit tbl (by simp only [qFree, hqE a])
          (by simp only [compQFit, hW a ρ, iha ρ])
    · cases hq : qFree tbl (instDynExpr L idA idB (.op (Sum.inr (.idKey isB)) a)) with
      | true => rw [liftE_of_qFree I Emb tbl stbl _ ((hqE _).trans hq), liftE_of_qFree I Emb tbl stbl _ hq]; rfl
      | false =>
        obtain ⟨h1, h2⟩ := liftE_elimDyn_idKey_false emb I Emb tbl stbl hTbl idA idB isB a hq
        rw [h1, h2]; simp only [compQFit, iha ρ, imp_true_iff, and_true]
    · cases hq : qFree tbl (instDynExpr L idA idB (.op (Sum.inr (.lIds66 odd)) a)) with
      | true => rw [liftE_of_qFree I Emb tbl stbl _ ((hqE _).trans hq), liftE_of_qFree I Emb tbl stbl _ hq]; rfl
      | false =>
        obtain ⟨h1, h2⟩ := liftE_elimDyn_lIds66_false emb I Emb tbl stbl hTbl idA idB odd a hq
        rw [h1, h2]; simp only [compQFit, iha ρ, imp_true_iff, and_true]

theorem compQFit_liftC_elimDynComp_iff
    (A : AnsPred (withOpQ I Emb tbl stbl))
    (Q : ∀ g : (withOpQ I Emb tbl stbl).Tag, ((withOpQ I Emb tbl stbl).dom g).denote → Prop)
    (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t)
      (ρ : Env Γ),
      compQFit A Q (liftC I Emb tbl stbl (elimDynComp L c)) (appendEnv ρ (.cons (idA, idB) .nil)) ↔
        compQFit A Q (liftC I Emb tbl stbl (instDynComp L idA idB c)) ρ := by
  have hPure := emb_qFree_pure emb tbl hTbl
  have hqE : ∀ {Γ t} (e : Expr (dynExtOps O) Γ t),
      qFree tbl (elimDynExpr L e) = qFree tbl (instDynExpr L idA idB e) :=
    fun e => qFree_elimDynExpr_eq L tbl hPure idA idB e
  have hW : ∀ {Γ t} (e : Expr (dynExtOps O) Γ t) (ρ : Env Γ),
      wireEval (liftE I Emb tbl stbl (elimDynExpr L e)) (appendEnv ρ (.cons (idA, idB) .nil)) =
        wireEval (liftE I Emb tbl stbl (instDynExpr L idA idB e)) ρ :=
    fun e ρ => wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB e ρ
  have hWC : ∀ {Γ t} (c : Comp (dynExtOps O) I Γ t) (ρ : Env Γ),
      wireEval (liftC I Emb tbl stbl (elimDynComp L c)) (appendEnv ρ (.cons (idA, idB) .nil)) =
        wireEval (liftC I Emb tbl stbl (instDynComp L idA idB c)) ρ :=
    fun c ρ => wireEval_liftC_elimDynComp_eq emb I Emb tbl stbl hTbl idA idB c ρ
  have hQ : ∀ {Γ t} (e : Expr (dynExtOps O) Γ t) (ρ : Env Γ),
      compQFit A Q (liftE I Emb tbl stbl (elimDynExpr L e)) (appendEnv ρ (.cons (idA, idB) .nil)) ↔
        compQFit A Q (liftE I Emb tbl stbl (instDynExpr L idA idB e)) ρ :=
    fun e ρ => compQFit_liftE_elimDynExpr_iff emb I Emb tbl stbl hTbl A Q idA idB e ρ
  have hE : ∀ {Γ t} (e : Expr (dynExtOps O) Γ t) (ρ : Env Γ),
      (elimDynExpr L e).eval (appendEnv ρ (.cons (idA, idB) .nil)) = (instDynExpr L idA idB e).eval ρ :=
    fun e ρ => DynIdBase.elimDynExpr_eval L idA idB e ρ
  intro Γ t c; induction c with
  | ret e => exact hQ e
  | bind c _ ihc ihk =>
    intro ρ; simp only [elimDynComp, instDynComp, liftC, compQFit, hWC c ρ]
    exact qfit_bind_iff (ihc ρ) fun x => ihk (.cons x ρ)
  | ite b _ _ ihc ihd =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC]; rw [hqE b]
    cases qFree tbl (instDynExpr L idA idB b)
    · simp only [Bool.false_eq_true, ↓reduceIte, compQFit, hW b ρ]
      refine qfit_bind_iff (hQ b ρ) fun _ => ?_
      dsimp only [Expr.eval, env_get_zero, Comp.wk1]; split_ifs <;> simp only [compQFit_wk1, ihc ρ, ihd ρ]
    · simp only [↓reduceIte, compQFit, hE b ρ]; split_ifs <;> [exact ihc ρ; exact ihd ρ]
  | caseOpt b _ _ ihc ihd =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC]; rw [hqE b]
    cases qFree tbl (instDynExpr L idA idB b)
    · simp only [Bool.false_eq_true, ↓reduceIte, compQFit, hW b ρ]
      refine qfit_bind_iff (hQ b ρ) fun ov => ?_
      cases ov with
      | none => dsimp only [Expr.eval, env_get_zero, Comp.wk1]; rw [compQFit_wk1, compQFit_wk1]; exact ihc ρ
      | some xv => dsimp only [Expr.eval, env_get_zero]; rw [compQFit_lift1_wk1, compQFit_lift1_wk1]; exact ihd (.cons xv ρ)
    · simp only [↓reduceIte, compQFit, hE b ρ]
      cases (instDynExpr L idA idB b).eval ρ with | none => exact ihc ρ | some xv => exact ihd (.cons xv ρ)
  | caseSum b _ _ ihc ihd =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC]; rw [hqE b]
    cases qFree tbl (instDynExpr L idA idB b)
    · simp only [Bool.false_eq_true, ↓reduceIte, compQFit, hW b ρ]
      refine qfit_bind_iff (hQ b ρ) fun sv => ?_
      cases sv with
      | inl xv => dsimp only [Expr.eval, env_get_zero]; rw [compQFit_lift1_wk1, compQFit_lift1_wk1]; exact ihc (.cons xv ρ)
      | inr yv => dsimp only [Expr.eval, env_get_zero]; rw [compQFit_lift1_wk1, compQFit_lift1_wk1]; exact ihd (.cons yv ρ)
    · simp only [↓reduceIte, compQFit, hE b ρ]
      cases (instDynExpr L idA idB b).eval ρ with | inl xv => exact ihc (.cons xv ρ) | inr yv => exact ihd (.cons yv ρ)
  | sample s e =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC]; rw [hqE e]
    by_cases hs : (stbl s).isSome = true
    · simp only [hs, ↓reduceDIte]; cases qFree tbl (instDynExpr L idA idB e)
      · simp only [Bool.false_eq_true, ↓reduceIte, compQFit, hW e ρ]
        exact qfit_bind_iff (hQ e ρ) fun _ => by dsimp only [Expr.eval, env_get_zero]; rfl
      · simp only [↓reduceIte, compQFit]; erw [hE e ρ]; rfl
    · simp only [hs, Bool.false_eq_true, ↓reduceDIte]; cases qFree tbl (instDynExpr L idA idB e)
      · simp only [Bool.false_eq_true, ↓reduceIte, compQFit, hQ e ρ, imp_true_iff, and_true]
      · simp only [↓reduceIte, compQFit]
  | query _ e =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC]; rw [hqE e]
    cases qFree tbl (instDynExpr L idA idB e)
    · simp only [Bool.false_eq_true, ↓reduceIte, compQFit, hW e ρ]
      exact qfit_bind_iff (hQ e ρ) fun _ => by dsimp only [Expr.eval, env_get_zero]; rfl
    · simp only [↓reduceIte, compQFit]; erw [hE e ρ]; rfl
  | iter _ e body ih =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC]; rw [hqE e]
    cases qFree tbl (instDynExpr L idA idB e)
    · simp only [Bool.false_eq_true, ↓reduceIte, compQFit, hW e ρ]
      refine qfit_bind_iff (hQ e ρ) fun ev => ?_; dsimp only [Expr.eval, env_get_zero]
      rw [wireEval_lift1_wk1_append _ (liftC I Emb tbl stbl (instDynComp L idA idB body)) ev ρ _
        (fun a => hWC body (.cons a ρ))]
      refine forall_congr' fun _ => imp_congr_right fun _ => forall_congr' fun a => imp_congr_right fun _ => ?_
      rw [compQFit_lift1_wk1, compQFit_lift1_wk1]; exact ih (.cons a ρ)
    · have hbw : (fun a => wireEval (liftC I Emb tbl stbl (elimDynComp L body))
            (.cons a (appendEnv ρ (.cons (idA, idB) .nil)))) =
          fun a => wireEval (liftC I Emb tbl stbl (instDynComp L idA idB body)) (.cons a ρ) :=
        funext fun a => hWC body (.cons a ρ)
      simp only [↓reduceIte, compQFit, hE e ρ, hbw]
      exact forall_congr' fun _ => imp_congr_right fun _ => forall_congr' fun a =>
        imp_congr_right fun _ => ih (.cons a ρ)
  | findM _ l _ ih | anyM _ l _ ih | mapM _ l _ ih =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC]; rw [hqE l]
    cases qFree tbl (instDynExpr L idA idB l)
    · simp only [Bool.false_eq_true, ↓reduceIte, compQFit, hW l ρ]
      refine qfit_bind_iff (hQ l ρ) fun _ => forall_congr' fun x => imp_congr_right fun _ => ?_
      rw [compQFit_lift1_wk1, compQFit_lift1_wk1]; exact ih (.cons x ρ)
    · simp only [↓reduceIte, compQFit, hE l ρ]
      exact forall_congr' fun x => imp_congr_right fun _ => ih (.cons x ρ)
  | consumeFirstM _ l _ mk ih =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC]; rw [hqE l, hqE mk]
    by_cases hq : (qFree tbl (instDynExpr L idA idB l) && qFree tbl (instDynExpr L idA idB mk)) = true
    · simp only [hq, ↓reduceIte, compQFit, hE l ρ]
      exact forall_congr' fun x => imp_congr_right fun _ => ih (.cons x ρ)
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, compQFit, hW l ρ]
      refine qfit_bind_iff (hQ l ρ) fun xs => ?_; dsimp only [wireEval, Expr.eval, env_get_zero, env_get_succ]
      rw [wireEval_consume_mk_append _ (liftE I Emb tbl stbl (instDynExpr L idA idB mk)) xs ρ _
        (fun x => hW mk (.cons x ρ))]
      refine qfit_bind_iff ?_ fun _ => and_congr ?_ (by simp)
      · refine forall_congr' fun x => imp_congr_right fun _ => ?_
        rw [compQFit_lift1_wk1, compQFit_lift1_wk1, wireEval_lift1_wk1, wireEval_lift1_wk1,
          cons_appendEnv, hW mk (.cons x ρ)]
        exact and_congr_left fun _ => hQ mk (.cons x ρ)
      · refine forall_congr' fun _ => imp_congr_right fun _ => qfit_bind_iff Iff.rfl fun x' => ?_
        rw [compQFit_lift1_wk3, compQFit_lift1_wk3]; exact ih (.cons x' ρ)
  | foldM _ l z body ih =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC]; rw [hqE l, hqE z]
    by_cases hq : (qFree tbl (instDynExpr L idA idB l) && qFree tbl (instDynExpr L idA idB z)) = true
    · have hbw : (fun x acc => wireEval (liftC I Emb tbl stbl (elimDynComp L body))
            (.cons x (.cons acc (appendEnv ρ (.cons (idA, idB) .nil))))) =
          fun x acc => wireEval (liftC I Emb tbl stbl (instDynComp L idA idB body)) (.cons x (.cons acc ρ)) :=
        funext fun x => funext fun acc => hWC body (.cons x (.cons acc ρ))
      simp only [hq, ↓reduceIte, compQFit, hE l ρ, hE z ρ, hbw]
      exact forall_congr' fun _ => imp_congr_right fun _ => forall_congr' fun x =>
        imp_congr_right fun _ => forall_congr' fun acc => imp_congr_right fun _ =>
          ih (.cons x (.cons acc ρ))
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, compQFit, hW l ρ]
      refine qfit_bind_iff (hQ l ρ) fun xs => ?_
      simp only [Comp.wk1, wireEval_wk1, compQFit_wk1, hW z ρ]
      refine qfit_bind_iff (hQ z ρ) fun zv => ?_; dsimp only [Expr.eval, env_get_zero, env_get_succ]
      rw [wireEval_lift2_wk2_append _ (liftC I Emb tbl stbl (instDynComp L idA idB body)) zv xs ρ _
        (fun x acc => hWC body (.cons x (.cons acc ρ)))]
      refine forall_congr' fun _ => imp_congr_right fun _ => forall_congr' fun x =>
        imp_congr_right fun _ => forall_congr' fun acc => imp_congr_right fun _ => ?_
      rw [compQFit_lift2_wk2, compQFit_lift2_wk2]; exact ih (.cons x (.cons acc ρ))

end LiftedTransfers

end Computational.Proofs.WordRAM.Session.ElimDynTransferEval
