/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeHoistRefine -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhEvalEq -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.StepSim -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase -- proof-setup: allow-public-import

/-!
# Refinement `a1g2KindProgH ≈ a1g2KindProg`, `a1s2KindProgH ≈ a1s2KindProg` (E8/B5 Auth refine)

Under `primElimL sigAndDdhSpec P` and `CryptoWellFormedPrimitivesδ P`, the hoisted one-key `Auth`
programs (`a1g2KindProgH`, `a1s2KindProgH`) refine their unhoisted counterparts (`a1g2KindProg`,
`a1s2KindProg`) via `AuthCoinDropRel` on challenger base-point inputs:
* `a1sSendCheckLegCH` agrees with `a1sSendCheckLegC` via `extract_elim`;
* `a1gGenSpk2LegCH` agrees with `a1gGenSpk2LegC` because `spkPk` (`x25519Base`) has length `32`
  and `(P.kemKeyGen seed).1` has length `1568`;
* `fgSend2ShadowCH` agrees with `fgSend2ShadowC` when `sendBundleOkB5E` holds, and rejects with
  `aNone` when `sendBundleOkB5E` fails (matching `fgSend2ShadowC` up to dropping the four unused
  `sampleBytes32C` draws before `sigVerify` / `kemEncaps` rejection).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHRefine

open OracleSpec OracleComp
open _root_.SignalPqxdh (Bytes Primitives CryptoWellFormedPrimitivesδ PrimBaseSpec Setup QueryBudget
  AuthQuery authSpec sigAndDdhSpec gapDhOracleSpec xeddsaVerifyRef)
open _root_.ReductionDsl (Sig Ty Var Expr Comp Env Ops Iface GameCodec CostedReduction handlerImpl
  pqAtomicSig pqAtomicOps PB)
open _root_.ReductionDsl renaming B → AtomB
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface pqGapDhIface pqSigAndDdhIface
  gapDhDdhOracle sigAndDdhOracle ChallengerOracle pqChalIface B U32 PTag PSamp bundleV preKeyMsgV)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface authCodec)
open _root_.SignalPqxdh.Security (embedPrim)
open _root_.SignalPqxdh.Security.FgGapDh1Key (liftGdhToSign)
open _root_.SignalPqxdh.Security.ReductionDsl (authStateTy authRespTy preKeyBundleTy drKeyTy fgPosTy
  fgPatchEntryTy principalEntryTy spkBundleEntryTy)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (liftBase)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp liftGdhComp_eval
  liftGdhToSign_bind liftGdhToSign_query_inl liftGdhToSign_query_inr sigChalQ_dsl)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (Ext v letV bindV caseOptV findMV anyMV eAny
  eFind eMap eCaseOpt nat3Eq isSomeE sendGuardE encEC encKEM stPrin stSpks stOpks stUsedO stUsedN
  stUpd peIkAPk sbMk sbSpkPk oeOpkPk oeUpd buIkB buSpkB buSpkSig buOpkB buPqspkB buPqspkSig rs
  fgSimTy sendQTy recvQTy a1gParams2Ty a1sStTy a1sRS rootEntryTy patchKeyTy fsBase fsL fsRootL fsRaw
  fsLog fsResp fsPows fsUpd pa2V mkSecretPosC mkPairPosC twoSideC ddhEqC reRk rePos reRk1 reCk a1sG
  a1sTp a1sTpk a1sMk emptySimE emptyAuthStE findHonestC isGameSpkC isGameOpkC isAdvPowsC
  koskBundleOkPowsC resolveSigPkC corruptB genOpkB onBaseF fgRegisterC fgGenSpk2C a1gInitPrin2C
  a1gGenSpk2C a1g2InitDsl a1sInit2Dsl fgInit2Dsl)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  embedTy embedVal projVal embedVal_projVal projVal_embedVal embedEnv
  exprRename exprRename_eval compRename compRename_eval
  mapExpr mapExpr_eval mapComp mapComp_eval comp_queries_zero_of_zero tlAuthSigDdh)
open Computational.Proofs.ReductionDsl.QueryEmul (CRel CElim)
open Computational.Proofs.ReductionDsl.StepSim (mem_support_simulateQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim
  (primVal primElim0 primElimL)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndHoistRefine
  (simulateQ_findML simulateQ_anyML)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeHoistRefine
  (findHonest_elim koskBundleOkPows_elim resolveSigPk_elim extract_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
  (avlTy avlPathItemTy aop avlSearchB192C avlSearchPair32C avlInsertAtPathC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (AuthKindFuels wk1 wk2 liftExpr1 liftExpr2 dispatchAuthQ
   authQueryAtomicTy authSendQAtomicTy authRecvQAtomicTy authRespAtomicTy aNoneAtomicE
   aRootKdfAtomicE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
  (dispatchAuthQEval dispatchAuthQ_eval_qenc)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (sessAuxLegTy
  fgAuthShadowAuxTy a1g2ShadowStTy a1s2ShadowStTy fgCoreOutTy auxSessSliceE auxPutSessSliceE
  emptyFgAuthShadowAuxE liftCs1 liftGdh1 fgSend2ShadowC fgRecvShadowC fgRecvShadowB a1gInitPrin2LegC
  fgCorruptLegC a1gGenSpk2LegC fgGenOpkLegC fgRegisterLegC a1sSendCheckLegC a1gHaltGuard2E
  simPrependLogE simPrependRawAndLogE simPrependFgAndLogE simPrependRootE fgCoreArm_roQuery
  fgCoreArm_roRootQuery fgCoreArm_initPrin fgCoreArm_corrupt fgCoreArm_genSPK fgCoreArm_genOPK
  fgCoreArm_send fgCoreArm_recv fgCoreArm_revealDh fgCoreArm_registerKey a1gWrapCoreArm a1sIsFrozenE
  a1sCaseAPa2AtomicE a1sSimAtomicE a1sSigBAtomicE a1sPutSimSigBE a1sDelegateCoreArm
  a1sWrapNonSendArm a1sArm_send seqFgEntryTy seqRootEntryTy patchWithShadowC rootPatchWithShadowC
  rootSessScanC auxFgSessE auxFgCtrE auxFgRoAvlE auxFgRootSessE auxFgRootCtrE auxRawAvlE fgAuxMkE
  liftGdh0 fgExtract2K a1g2KindInit a1g2KindHandle a1g2KindProg a1s2KindInit a1s2KindHandle
  a1s2KindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (
  sendBundleOkB5E fgGenSpk2CH a1gGenSpk2CH a1gGenSpk2LegCH
  fgSend2ShadowCH a1sSendCheckLegCH
  fgCoreArm_genSPKH a1gArm_genSPKH a1sArm_genSPKH
  fgCoreArm_sendH a1gArm_sendH a1sArm_sendH
  roRootBoth32E fgCoreArm_roRootQueryH a1gArm_roRootQueryH a1sArm_roRootQueryH
  a1g2KindHandleH a1s2KindHandleH a1g2KindProgH a1s2KindProgH)

/-! ## 1. Coin-drop relation and query-bound transfer -/

@[expose] def coinImplX {ι : Type} (X : OracleSpec.{0, 0} ι) :
    QueryImpl unifSpec (OracleComp (PrimBaseSpec + X)) :=
  QueryImpl.mk fun n => query (spec := PrimBaseSpec + X) (.inl (.inl n))

private theorem coinImplX_apply {ι : Type} (X : OracleSpec.{0, 0} ι) (n : ℕ) :
    coinImplX X n = liftM (OracleSpec.query (spec := PrimBaseSpec + X) (.inl (.inl n))) := rfl

/-- Relational refinement allowing the right-hand (unhoisted) computation to draw unused uniform
coins via `coinImplX X` before returning the same result as the left-hand (hoisted) computation. -/
inductive AuthCoinDropRel {ι : Type} {X : OracleSpec.{0, 0} ι} :
    {α : Type} → OracleComp (PrimBaseSpec + X) α → OracleComp (PrimBaseSpec + X) α → Prop
  | refl {α : Type} (m : OracleComp (PrimBaseSpec + X) α) : AuthCoinDropRel m m
  | dropUnif {α β : Type} (u : ProbComp β) (m₁ m₂ : OracleComp (PrimBaseSpec + X) α) :
      AuthCoinDropRel m₁ m₂ → AuthCoinDropRel m₁ (simulateQ (coinImplX X) u >>= fun _ => m₂)
  | bind {α β : Type} (c : OracleComp (PrimBaseSpec + X) β)
      (k₁ k₂ : β → OracleComp (PrimBaseSpec + X) α) :
      (∀ x ∈ support c, AuthCoinDropRel (k₁ x) (k₂ x)) →
      AuthCoinDropRel (c >>= k₁) (c >>= k₂)
  | trans {α : Type} (m₁ m₂ m₃ : OracleComp (PrimBaseSpec + X) α) :
      AuthCoinDropRel m₁ m₂ → AuthCoinDropRel m₂ m₃ → AuthCoinDropRel m₁ m₃

theorem AuthCoinDropRel.of_eq {ι : Type} {X : OracleSpec.{0, 0} ι} {α : Type}
    {m₁ m₂ : OracleComp (PrimBaseSpec + X) α} (h : m₁ = m₂) : AuthCoinDropRel m₁ m₂ :=
  h ▸ AuthCoinDropRel.refl m₁

theorem AuthCoinDropRel.map {ι : Type} {X : OracleSpec.{0, 0} ι} {α β : Type} (f : α → β)
    {m₁ m₂ : OracleComp (PrimBaseSpec + X) α} (h : AuthCoinDropRel m₁ m₂) :
    AuthCoinDropRel (f <$> m₁) (f <$> m₂) := by
  induction h with
  | refl m => exact .refl (f <$> m)
  | dropUnif u m₁ m₂ _ ih => rw [map_bind]; exact .dropUnif u (f <$> m₁) (f <$> m₂) ih
  | bind c k₁ k₂ _ ih => rw [map_bind, map_bind]; exact .bind c _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

theorem AuthCoinDropRel.bind_left {ι : Type} {X : OracleSpec.{0, 0} ι} {α β : Type}
    {c₁ c₂ : OracleComp (PrimBaseSpec + X) β}
    (hc : AuthCoinDropRel c₁ c₂) (k : β → OracleComp (PrimBaseSpec + X) α) :
    AuthCoinDropRel (c₁ >>= k) (c₂ >>= k) := by
  induction hc with
  | refl c => exact .refl (c >>= k)
  | dropUnif u m₁ m₂ _ ih => rw [bind_assoc]; exact .dropUnif u _ _ ih
  | bind c g₁ g₂ _ ih => rw [bind_assoc, bind_assoc]; exact .bind c _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

private theorem isQueryBoundP_dropUnif {ι : Type} {X : OracleSpec.{0, 0} ι} {α β : Type}
    (p : (PrimBaseSpec + X).Domain → Prop) [DecidablePred p]
    (hp : ∀ n : ℕ, ¬ p (.inl (.inl n)))
    (u : ProbComp β) (m : OracleComp (PrimBaseSpec + X) α) (N : ℕ)
    (h : IsQueryBoundP (simulateQ (coinImplX X) u >>= fun _ => m) p N) :
    IsQueryBoundP m p N := by
  induction u using OracleComp.inductionOn generalizing N with
  | pure b => simpa using h
  | query_bind k mx ih =>
    simp only [simulateQ_bind, simulateQ_query, coinImplX_apply, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, bind_assoc, isQueryBoundP_query_bind_iff] at h
    have h0 := h.2 (0 : Fin (k + 1))
    simp only [hp k, ↓reduceIte] at h0
    exact ih (0 : Fin (k + 1)) N h0

private theorem isQueryBoundP_bind_rel {ι : Type} {X : OracleSpec.{0, 0} ι} {α β : Type}
    (p : (PrimBaseSpec + X).Domain → Prop) [DecidablePred p]
    (c : OracleComp (PrimBaseSpec + X) β)
    (k₁ k₂ : β → OracleComp (PrimBaseSpec + X) α)
    (hk : ∀ x ∈ support c, ∀ n, IsQueryBoundP (k₂ x) p n → IsQueryBoundP (k₁ x) p n) :
    ∀ N, IsQueryBoundP (c >>= k₂) p N → IsQueryBoundP (c >>= k₁) p N := by
  induction c using OracleComp.inductionOn with
  | pure x =>
    intro N h
    simp only [pure_bind] at h ⊢
    exact hk x (by simp) N h
  | query_bind q mx ih =>
    intro N h
    simp only [bind_assoc] at h ⊢
    rw [isQueryBoundP_query_bind_iff] at h ⊢
    refine ⟨h.1, fun u => ih u (fun x hx => hk x ?_) _ (h.2 u)⟩
    rw [mem_support_bind_iff]
    exact ⟨u, mem_support_query q u, hx⟩

/-- `AuthCoinDropRel` transfers any query bound whose predicate ignores uniform coin queries. -/
theorem isQueryBoundP_of_authCoinDropRel {ι : Type} {X : OracleSpec.{0, 0} ι} {α : Type}
    (p : (PrimBaseSpec + X).Domain → Prop) [DecidablePred p]
    (hp : ∀ n : ℕ, ¬ p (.inl (.inl n)))
    {m₁ m₂ : OracleComp (PrimBaseSpec + X) α} (hRel : AuthCoinDropRel m₁ m₂)
    {N : ℕ} (hBound : IsQueryBoundP m₂ p N) : IsQueryBoundP m₁ p N := by
  induction hRel generalizing N with
  | refl _ => exact hBound
  | dropUnif u _ _ _ ih => exact ih (isQueryBoundP_dropUnif p hp u _ N hBound)
  | bind c k₁ k₂ _ ih => exact isQueryBoundP_bind_rel p c k₁ k₂ (fun x hx n hb => ih x hx hb) N hBound
  | trans _ _ _ _ _ ih1 ih2 => exact ih1 (ih2 hBound)

/-! ## 2. Interface and expression bridges -/

private theorem embedPrim_query_bind' {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (q : PrimBaseSpec.Domain) (k : PrimBaseSpec.Range q → OracleComp PrimBaseSpec α) :
    embedPrim (spec := spec) (liftM (OracleSpec.query q) >>= k) =
      (liftM (OracleSpec.query (spec := PrimBaseSpec + spec) (Sum.inl q)) >>=
        fun u => embedPrim (spec := spec) (k u)) := rfl

private theorem primElimL_inl_inl {ι : Type} (X : OracleSpec.{0, 0} ι) (P : Primitives) (n : ℕ) :
    primElimL X P (.inl (.inl n)) = liftM (OracleSpec.query (spec := PrimBaseSpec + X) (.inl (.inl n))) := rfl

private theorem primElimL_inl_inr {ι : Type} (X : OracleSpec.{0, 0} ι) (P : Primitives) (q : SignalPqxdh.PrimQuery) :
    primElimL X P (.inl (.inr q)) = pure (primVal P q) := rfl

private theorem primElim0_inl (P : Primitives) (n : ℕ) :
    primElim0 P (.inl n) = liftM (OracleSpec.query (spec := PrimBaseSpec) (.inl n)) := rfl

private theorem primElim0_inr (P : Primitives) (q : SignalPqxdh.PrimQuery) :
    primElim0 P (.inr q) = pure (primVal P q) := rfl

theorem embedPrim_elim {ι : Type} {X : OracleSpec.{0, 0} ι} (P : Primitives) {α : Type}
    (x : OracleComp PrimBaseSpec α) :
    simulateQ (primElimL X P) (embedPrim (spec := X) x) =
      embedPrim (spec := X) (simulateQ (primElim0 P) x) := by
  induction x using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    rw [embedPrim_query_bind']
    rcases t with n | q
    · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        monadLift_self, primElimL_inl_inl, primElim0_inl, ih]
      rfl
    · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        monadLift_self, primElimL_inl_inr, primElim0_inr, pure_bind, ih]

theorem liftGdhToSign_elim (P : Primitives) {α : Type}
    (x : OracleComp _root_.SignalPqxdh.Security.FgGapDh.GdhSimSpec α) :
    simulateQ (primElimL sigAndDdhSpec P) (liftGdhToSign x) =
      liftGdhToSign (simulateQ (primElimL gapDhOracleSpec P) x) := by
  induction x using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    rcases t with (n | q) | dq
    · simp only [liftGdhToSign_bind, liftGdhToSign_query_inl, simulateQ_bind, ih]
      congr 1
    · simp only [liftGdhToSign_bind, liftGdhToSign_query_inl, simulateQ_bind, ih]
      rfl
    · simp only [liftGdhToSign_bind, liftGdhToSign_query_inr, simulateQ_bind, ih]
      congr 1

theorem mem_support_liftGdhToSign {α : Type}
    {c : OracleComp _root_.SignalPqxdh.Security.FgGapDh.GdhSimSpec α} {x : α}
    (hx : x ∈ support (liftGdhToSign c)) : x ∈ support c := by
  induction c using OracleComp.inductionOn with
  | pure a => simpa [liftGdhToSign] using hx
  | query_bind t k ih =>
    rcases t with bq | dq
    · simp only [liftGdhToSign_bind, liftGdhToSign_query_inl, mem_support_bind_iff] at hx ⊢
      obtain ⟨u, _, hx'⟩ := hx
      exact ⟨u, mem_support_query _ u, ih u hx'⟩
    · simp only [liftGdhToSign_bind, liftGdhToSign_query_inr, mem_support_bind_iff] at hx ⊢
      obtain ⟨u, _, hx'⟩ := hx
      exact ⟨u, mem_support_query _ u, ih u hx'⟩

private theorem mem_support_embedPrim {ι : Type} {X : OracleSpec.{0, 0} ι} {α : Type}
    {c : OracleComp PrimBaseSpec α} {x : α}
    (hx : x ∈ support (embedPrim (spec := X) c)) : x ∈ support c := by
  induction c using OracleComp.inductionOn with
  | pure a => simpa [embedPrim] using hx
  | query_bind t k ih =>
    rw [embedPrim_query_bind', mem_support_bind_iff] at hx
    obtain ⟨u, _, hx'⟩ := hx
    rw [mem_support_bind_iff]
    exact ⟨u, mem_support_query t u, ih u hx'⟩

/-- Membership in the support of a mapped `OracleComp`. -/
theorem mem_support_map_iff' {ι : Type} {Sp : OracleSpec ι} {α β : Type}
    (f : α → β) (mx : OracleComp Sp α) {y : β} :
    y ∈ support (f <$> mx) ↔ ∃ x ∈ support mx, f x = y := by
  rw [map_eq_bind_pure_comp, mem_support_bind_iff]
  simp [Function.comp, eq_comm]

private theorem liftGdhToSign_coinImplX {β : Type} (u : ProbComp β) :
    liftGdhToSign (simulateQ (coinImplX gapDhOracleSpec) u) =
      simulateQ (coinImplX sigAndDdhSpec) u := by
  induction u using OracleComp.inductionOn with
  | pure b => rfl
  | query_bind n k ih =>
    simp only [simulateQ_bind, simulateQ_query, coinImplX_apply, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, liftGdhToSign_bind]
    exact congrArg _ (funext ih)

/-- Lift `AuthCoinDropRel` from `gapDhOracleSpec` to `sigAndDdhSpec` via `liftGdhToSign`. -/
private theorem liftGdhToSign_coinDropRel {α : Type}
    {m₁ m₂ : OracleComp (PrimBaseSpec + gapDhOracleSpec) α}
    (h : AuthCoinDropRel m₁ m₂) :
    AuthCoinDropRel (liftGdhToSign m₁) (liftGdhToSign m₂) := by
  induction h with
  | refl m => exact .refl _
  | dropUnif u m₁ m₂ _ ih =>
    rw [liftGdhToSign_bind, liftGdhToSign_coinImplX]
    exact .dropUnif u _ _ ih
  | bind c k₁ k₂ _ ih =>
    rw [liftGdhToSign_bind, liftGdhToSign_bind]
    exact .bind (liftGdhToSign c) _ _ fun x hx => ih x (mem_support_liftGdhToSign hx)
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

private theorem liftBase_eq_liftChal {C : ChallengerOracle} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    liftBase (C := C) c = Comp.liftChal (C := C) c := by
  induction c <;> simp only [liftBase, Comp.liftChal, *]
  all_goals rfl

private theorem liftCs1_eval {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqSigAndDdhIface [a] out)
    (argE : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (liftCs1 c argE).eval ρ =
      embedVal out <$> c.eval (.cons (projVal a (argE.eval ρ)) .nil) := by
  simp only [liftCs1, Comp.eval, pure_bind]
  refine (compRename_eval (mapComp tlAuthSigDdh c) wk1
    (embedEnv (.cons (projVal a (argE.eval ρ)) .nil)) (.cons (argE.eval ρ) ρ) ?_).trans ?_
  · intro _ vr
    cases vr with
    | zero => exact (embedVal_projVal a (argE.eval ρ)).symm
    | succ v' => nomatch v'
  · exact mapComp_eval tlAuthSigDdh c (comp_queries_zero_of_zero (fun _ => rfl) c) _

theorem liftGdh1_eval {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [a] out)
    (argE : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (liftGdh1 c argE).eval ρ =
      embedVal out <$> liftGdhToSign (c.eval (.cons (projVal a (argE.eval ρ)) .nil)) := by
  simp only [liftGdh1, liftCs1_eval, liftGdhComp_eval]
  rfl

private theorem liftExpr1_eval {a b : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a] b) (argE : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (liftExpr1 e argE).eval ρ =
      embedVal b (e.eval (.cons (projVal a (argE.eval ρ)) .nil)) := by
  simp only [liftExpr1, Expr.eval]
  rw [exprRename_eval (mapExpr e) wk1 (.cons (argE.eval ρ) .nil) (.cons (argE.eval ρ) ρ)
    (fun v => by cases v with | zero => rfl | succ w => cases w)]
  have hx : argE.eval ρ = embedVal a (projVal a (argE.eval ρ)) :=
    (embedVal_projVal a (argE.eval ρ)).symm
  conv_lhs => rw [hx]
  exact mapExpr_eval e (.cons (projVal a (argE.eval ρ)) .nil)

private theorem liftExpr2_eval {a b c : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a, b] c)
    (arg0 : Expr pqAtomicOps Γ (embedTy a))
    (arg1 : Expr pqAtomicOps Γ (embedTy b)) (ρ : Env Γ) :
    (liftExpr2 e arg0 arg1).eval ρ =
      embedVal c (e.eval (.cons (projVal a (arg0.eval ρ))
        (.cons (projVal b (arg1.eval ρ)) .nil))) := by
  simp only [liftExpr2, Expr.eval]
  have harg0 : (exprRename Var.succ arg0).eval (.cons (arg1.eval ρ) ρ) = arg0.eval ρ :=
    exprRename_eval arg0 Var.succ ρ (.cons (arg1.eval ρ) ρ) (fun _ => rfl)
  rw [harg0]
  rw [exprRename_eval (mapExpr e) wk2 (.cons (arg0.eval ρ) (.cons (arg1.eval ρ) .nil))
    (.cons (arg0.eval ρ) (.cons (arg1.eval ρ) ρ))
    (fun v => by
      cases v with
      | zero => rfl
      | succ w => cases w with | zero => rfl | succ u => cases u)]
  have hx0 : arg0.eval ρ = embedVal a (projVal a (arg0.eval ρ)) :=
    (embedVal_projVal a (arg0.eval ρ)).symm
  have hx1 : arg1.eval ρ = embedVal b (projVal b (arg1.eval ρ)) :=
    (embedVal_projVal b (arg1.eval ρ)).symm
  conv_lhs => rw [hx0, hx1]
  exact mapExpr_eval e (.cons (projVal a (arg0.eval ρ)) (.cons (projVal b (arg1.eval ρ)) .nil))

private theorem exprRename_succ_eval {Γ : List (Ty pqAtomicSig)} {a t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (x : a.denote) (ρ : Env Γ) :
    (exprRename Var.succ e).eval (.cons x ρ) = e.eval ρ :=
  exprRename_eval e Var.succ ρ (.cons x ρ) (fun _ => rfl)

private theorem compRename_succ_eval {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)} {a t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) (x : a.denote) (ρ : Env Γ) :
    (compRename Var.succ c).eval (.cons x ρ) = c.eval ρ :=
  compRename_eval c Var.succ ρ (.cons x ρ) (fun _ => rfl)

theorem liftChal_celim {C : ChallengerOracle} (P : Primitives) {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {c' c : Comp pqxdhOps pqPrimIface Γ t}
    (h : ∀ ρ, simulateQ (primElim0 P) (c'.eval ρ) = simulateQ (primElim0 P) (c.eval ρ)) :
    CElim (I := pqChalIface C) (primElimL C.spec P)
      (Comp.liftChal (C := C) c') (Comp.liftChal (C := C) c) :=
  .atom fun ρ => by
    rw [Comp.eval_liftChal, Comp.eval_liftChal, embedPrim_elim, embedPrim_elim, h ρ]

theorem liftCs1_celim (P : Primitives) {a out : Ty pqSig} {Δ : List (Ty pqAtomicSig)}
    {c' c : Comp pqxdhOps pqSigAndDdhIface [a] out} (h : CElim (primElimL sigAndDdhSpec P) c' c)
    (argE : Expr pqAtomicOps Δ (embedTy a)) :
    CElim (primElimL sigAndDdhSpec P) (liftCs1 c' argE) (liftCs1 c argE) :=
  .atom fun ρ => by
    change simulateQ (primElimL sigAndDdhSpec P) ((liftCs1 c' argE).eval ρ) =
      simulateQ (primElimL sigAndDdhSpec P) ((liftCs1 c argE).eval ρ)
    rw [liftCs1_eval, liftCs1_eval, simulateQ_map, simulateQ_map, h.eval _]

theorem a1sSendCheckLeg_celim (S : Setup) (F : AuthKindFuels) (P : Primitives) :
    CElim (primElimL sigAndDdhSpec P) (a1sSendCheckLegCH S F) (a1sSendCheckLegC S F) := by
  unfold a1sSendCheckLegCH a1sSendCheckLegC
  repeat' (first
    | with_reducible exact CElim.refl _
    | (rw [liftBase_eq_liftChal, liftBase_eq_liftChal]
       exact liftChal_celim (C := sigAndDdhOracle) P fun ρ => extract_elim S _ P _ _ _ _ ρ)
    | apply CElim.bind)

/-! ## 3. Base-point invariants and primitive-elimination helpers -/

@[expose] def AuthBaseStInv (P : Primitives) (st : authStateTy.denote) : Prop :=
  (∀ kv ∈ st.2.2.1, ∃ sk, kv.2.2.1 = P.x25519Base sk) ∧
  (∀ kv ∈ st.2.2.2.1, ∃ sk, kv.2.2.1 = P.x25519Base sk) ∧
  (∀ kv ∈ st.2.2.2.2.1, ∃ sk, kv.2.2.1 = P.x25519Base sk)

@[expose] def AuthSimBaseInv (P : Primitives) (sim : fgSimTy.denote) : Prop :=
  AuthBaseStInv P sim.1 ∧
  ∀ wp ∈ sim.2.2.2.2.2.2, ∃ sk, wp.2 = P.pow8 (P.x25519Base sk)

@[expose] def AuthParamsBaseInv (P : Primitives) (pa : a1gParams2Ty.denote) : Prop :=
  (∃ sk, pa.1 = P.x25519Base sk) ∧ (∃ sk, pa.2.1 = P.x25519Base sk)

@[expose] def A1gShadowInv (P : Primitives) (s : a1g2ShadowStTy.denote) : Prop :=
  AuthParamsBaseInv P (projVal a1gParams2Ty s.1.1.1) ∧
  AuthSimBaseInv P (projVal fgSimTy s.1.1.2)

@[expose] def A1sShadowInv (P : Primitives) (s : a1s2ShadowStTy.denote) : Prop :=
  (∃ sk, s.1.2.2.1 = P.x25519Base sk) ∧
  AuthSimBaseInv P (projVal fgSimTy s.1.1.1.2)

private theorem env_get_cons_step {τ σ : Ty pqSig} {Γ₀ Δ₀ : List (Ty pqSig)} [h : Ext Γ₀ Δ₀]
    (x : Var Γ₀ τ) (a : σ.denote) (ρ : Env Δ₀) :
    Env.get (.cons a ρ) ((@Ext.step Γ₀ Δ₀ σ h).wk x) = Env.get ρ (h.wk x) := rfl

/-- Evaluating a shifted `v x` in a cons-extended environment drops the head binding. -/
theorem v_eval_cons {τ σ : Ty pqSig} {Γ₀ Δ₀ : List (Ty pqSig)} [h : Ext Γ₀ Δ₀]
    (x : Var Γ₀ τ) (a : σ.denote) (ρ : Env Δ₀) :
    (@v Γ₀ (σ :: Δ₀) τ (@Ext.step Γ₀ Δ₀ σ h) x).eval (.cons a ρ) =
      (@v Γ₀ Δ₀ τ h x).eval ρ := rfl

/-- Evaluating the head variable `v .zero` returns the head binding. -/
theorem v_zero_eval {τ : Ty pqSig} {Δ₀ : List (Ty pqSig)}
    (a : τ.denote) (ρ : Env Δ₀) :
    (@v (τ :: Δ₀) (τ :: Δ₀) τ (@Ext.refl (τ :: Δ₀)) .zero).eval (.cons a ρ) = a := rfl

private theorem eval_bytesBeq32 {Γ₀ : List (Ty pqSig)}
    (a b : Expr pqxdhOps Γ₀ (B 32)) (ρ : Env Γ₀) :
    (Expr.bytesBeq a b).eval ρ = (a.eval ρ == b.eval ρ) := rfl

/-- Evaluation rule for `Comp.bind`. -/
theorem comp_bind_eval {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι}
    {I : Iface Sg T} {Γ : List (Ty Sg)} {α β : Ty Sg}
    (c : Comp O I Γ α) (k : Comp O I (α :: Γ) β) (ρ : Env Γ) :
    (Comp.bind c k).eval ρ = (c.eval ρ >>= fun a => k.eval (.cons a ρ)) := rfl

/-- Evaluation rule for `Comp.ite`. -/
theorem comp_ite_eval {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι}
    {I : Iface Sg T} {Γ : List (Ty Sg)} {α : Ty Sg}
    (b : Expr O Γ .bool) (t e : Comp O I Γ α) (ρ : Env Γ) :
    (Comp.ite b t e).eval ρ = if b.eval ρ then t.eval ρ else e.eval ρ := rfl

private theorem comp_caseOpt_eval {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι}
    {I : Iface Sg T} {Γ : List (Ty Sg)} {α β : Ty Sg}
    (o : Expr O Γ (.opt α)) (kn : Comp O I Γ β) (ks : Comp O I (α :: Γ) β) (ρ : Env Γ) :
    (Comp.caseOpt o kn ks).eval ρ =
      match o.eval ρ with
      | none => kn.eval ρ
      | some a => ks.eval (.cons a ρ) := by
  dsimp only [Comp.eval]
  cases o.eval ρ
  · rfl
  · rfl

/-- Evaluation rule for `Comp.ret`. -/
theorem comp_ret_eval {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι}
    {I : Iface Sg T} {Γ : List (Ty Sg)} {α : Ty Sg}
    (e : Expr O Γ α) (ρ : Env Γ) :
    (Comp.ret (I := I) e).eval ρ = pure (e.eval ρ) := rfl

private theorem eval_encEC_take32' {Γ₀ : List (Ty pqSig)}
    (e : Expr pqxdhOps Γ₀ (B 32)) (ρ : Env Γ₀) (h : (e.eval ρ).length = 32) :
    (encEC (.bytesTakeK 32 e)).eval ρ = (encEC e).eval ρ :=
  congrArg (_root_.SignalPqxdh.TAG_EC_DJB :: ·) (List.take_of_length_le h.le)

private theorem eval_encKEM_take1568' {Γ₀ : List (Ty pqSig)}
    (e : Expr pqxdhOps Γ₀ (B 1568)) (ρ : Env Γ₀) (h : (e.eval ρ).length = 1568) :
    (encKEM (.bytesTakeK 1568 e)).eval ρ = (encKEM e).eval ρ :=
  congrArg (_root_.SignalPqxdh.TAG_KYBER_1024 :: ·) (List.take_of_length_le h.le)

private theorem query_eval_congr {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₀ : List (Ty pqSig)} (g : I.Tag) (e₁ e₂ : Expr pqxdhOps Γ₀ (I.dom g)) (ρ : Env Γ₀)
    (h : e₁.eval ρ = e₂.eval ρ) :
    (Comp.query g e₁).eval ρ = (Comp.query g e₂).eval ρ := by
  dsimp only [Comp.eval]
  rw [h]

private theorem queryPrimC_primElimL (P : Primitives) {C : ChallengerOracle} {Γ₀ : List (Ty pqSig)}
    (g : PTag) (e : Expr pqxdhOps Γ₀ g.dom) (ρ : Env Γ₀) :
    simulateQ (primElimL C.spec P) ((Comp.queryPrimC (C := C) g e).eval ρ) =
      pure (g.dec (e.eval ρ) (primVal P (g.enc (e.eval ρ)))) := by
  simp [Comp.queryPrimC, Comp.eval, pqChalIface, primElimL]

/-- Pure primitive elimination for `Comp.queryPrimC` over `gapDhDdhOracle`. -/
theorem queryPrimC_gdh_elim (P : Primitives) {Γ₀ : List (Ty pqSig)}
    (g : PTag) (e : Expr pqxdhOps Γ₀ g.dom) (ρ : Env Γ₀) :
    simulateQ (primElimL gapDhOracleSpec P)
      ((Comp.queryPrimC (C := gapDhDdhOracle) g e).eval ρ) =
      pure (g.dec (e.eval ρ) (primVal P (g.enc (e.eval ρ)))) :=
  queryPrimC_primElimL P (C := gapDhDdhOracle) g e ρ

/-- Pure primitive elimination for `Comp.queryPrim` under `primElim0`. -/
theorem queryPrim_primElim0 (P : Primitives) {Γ₀ : List (Ty pqSig)}
    (g : PTag) (e : Expr pqxdhOps Γ₀ g.dom) (ρ : Env Γ₀) :
    simulateQ (primElim0 P) ((Comp.queryPrim g e).eval ρ) =
      pure (g.dec (e.eval ρ) (primVal P (g.enc (e.eval ρ)))) := by
  simp [Comp.queryPrim, Comp.eval, pqPrimIface, primElim0]

private theorem sampleBytes32C_gdh_elim (P : Primitives) {Γ₀ : List (Ty pqSig)} (ρ : Env Γ₀) :
    simulateQ (primElimL gapDhOracleSpec P)
      ((Comp.sampleBytes32C (C := gapDhDdhOracle)).eval ρ) =
      simulateQ (coinImplX gapDhOracleSpec) (pqPrimIface.smp.samp PSamp.bytes32 ()) := by
  simp only [Comp.sampleBytes32C, Comp.eval, Expr.eval]
  change simulateQ (primElimL gapDhOracleSpec P)
      (simulateQ (QueryImpl.mk (pqChalIface gapDhDdhOracle).fwdU)
        (pqPrimIface.smp.samp PSamp.bytes32 ())) = _
  generalize pqPrimIface.smp.samp PSamp.bytes32 () = u
  induction u using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind n k ih =>
    simp only [simulateQ_bind, simulateQ_query, pqChalIface,
      OracleQuery.input_query, OracleQuery.cont_query, id_map, coinImplX_apply]
    exact congrArg _ (funext ih)

private theorem sigVerify_len_64 {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {pk msg sig : Bytes} (hv : P.sigVerify pk msg sig = true) : sig.length = 64 := by
  rw [hP.sigVerify_eq_xeddsaVerifyRef] at hv
  unfold xeddsaVerifyRef at hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  split_ifs at hv with hif
  exact hif.1.2

private theorem findML_eq_pure {α : Type} {f : α → OracleComp PrimBaseSpec Bool} (g : α → Bool)
    (hf : ∀ x, f x = pure (g x)) :
    ∀ l : List α, _root_.ReductionDsl.findML f l = pure (l.find? g)
  | [] => rfl
  | x :: xs => by
    simp only [_root_.ReductionDsl.findML, hf x, pure_bind, List.find?]
    cases g x
    · exact findML_eq_pure g hf xs
    · rfl

private theorem anyML_eq_pure {α : Type} {f : α → OracleComp PrimBaseSpec Bool} (g : α → Bool)
    (hf : ∀ x, f x = pure (g x)) :
    ∀ l : List α, _root_.ReductionDsl.anyML f l = pure (l.any g)
  | [] => rfl
  | x :: xs => by
    simp only [_root_.ReductionDsl.anyML, hf x, pure_bind, List.any_cons]
    cases g x
    · simpa using anyML_eq_pure g hf xs
    · simp

theorem findHonestC_primElim0 (P : Primitives) (S : Setup) (K : ℕ)
    {Γ₁ Δ₀ : List (Ty pqSig)} [Ext Γ₁ Δ₀]
    (st : Var Γ₁ authStateTy) (ik : Expr pqxdhOps Δ₀ (B 32)) (ρ : Env Δ₀) :
    simulateQ (primElim0 P) ((findHonestC S K st ik).eval ρ) =
      pure ((((v st).eval ρ).2.2.1.take (min K S.N_dh)).find?
        fun e => P.pow8 (ik.eval ρ) == P.pow8 e.2.2.1) := by
  simp only [findHonestC, letV, bindV, findMV, Comp.letC, Comp.findBoundedM, Comp.eval,
    pure_bind, simulateQ_bind, simulateQ_findML, stPrin, peIkAPk]
  exact findML_eq_pure _ (fun e => by
    rw [queryPrim_primElim0, pure_bind, queryPrim_primElim0, pure_bind, simulateQ_pure]
    simp only [PTag.dec, PTag.enc, primVal, eval_bytesBeq32, v, Expr.eval, env_get_cons_step]
    rfl) _

theorem resolveSigPkC_primElimL (P : Primitives) (S : Setup) (K : ℕ)
    {Γ₁ Δ₀ : List (Ty pqSig)} [Ext Γ₁ Δ₀]
    (st : Var Γ₁ authStateTy) (ik : Expr pqxdhOps Δ₀ (B 32)) (ρ : Env Δ₀) :
    ∃ spk : Bytes,
      simulateQ (primElimL gapDhOracleSpec P)
        ((Comp.liftChal (C := gapDhDdhOracle) (resolveSigPkC S K st ik)).eval ρ) = pure spk := by
  rw [Comp.eval_liftChal, embedPrim_elim]
  simp only [resolveSigPkC, letV, bindV, Comp.letC, Comp.eval, pure_bind, simulateQ_bind]
  rw [findHonestC_primElim0, pure_bind, simulateQ_pure]
  exact ⟨_, rfl⟩

private theorem isAdvPowsC_primElim0 (P : Primitives) (K : ℕ)
    {Γ₁ Δ₀ : List (Ty pqSig)} [Ext Γ₁ Δ₀]
    (pows : Var Γ₁ (.list (.prod (B 32) (B 32)))) (pk : Expr pqxdhOps Δ₀ (B 32)) (ρ : Env Δ₀) :
    simulateQ (primElim0 P) ((isAdvPowsC K pows pk).eval ρ) =
      pure ((((v pows).eval ρ).take K).any fun kv => kv.2 == P.pow8 (pk.eval ρ)) := by
  simp only [isAdvPowsC, bindV, Comp.eval, simulateQ_bind, simulateQ_pure,
    eAny, Expr.anyBounded, eval_bytesBeq32, v, Expr.eval, env_get_cons_step]
  rfl

private theorem anyMV_pow8_primElim0 (P : Primitives) (K : ℕ) {Δ₀ : List (Ty pqSig)} {τ : Ty pqSig}
    (lE : Expr pqxdhOps (B 32 :: Δ₀) (.list τ)) (pk : Expr pqxdhOps Δ₀ (B 32))
    (proj : ∀ {Δ}, Expr pqxdhOps Δ τ → Expr pqxdhOps Δ (B 32)) (ρ : Env Δ₀)
    (hProj : ∀ (a : τ.denote) (ρ' : Env (B 32 :: Δ₀)),
      (proj (.var .zero)).eval (.cons a ρ') = (proj (.var .zero)).eval (.cons a .nil)) :
    simulateQ (primElim0 P)
        ((letV pk fun pkV => anyMV K lE fun e =>
          bindV (.queryPrim .pow8 (proj (v e))) fun p1 =>
          bindV (.queryPrim .pow8 (v pkV)) fun p2 =>
          .ret (.bytesBeq (v p1) (v p2))).eval ρ) =
      pure (((lE.eval (.cons (pk.eval ρ) ρ)).take K).any
        fun e => P.pow8 ((proj (.var .zero)).eval (.cons e .nil)) == P.pow8 (pk.eval ρ)) := by
  simp only [letV, bindV, anyMV, Comp.letC, Comp.anyBoundedM, Comp.eval,
    pure_bind, simulateQ_bind, simulateQ_anyML]
  exact anyML_eq_pure _ (fun e => by
    rw [queryPrim_primElim0, pure_bind, queryPrim_primElim0, pure_bind, simulateQ_pure]
    simp only [PTag.dec, PTag.enc, primVal, eval_bytesBeq32, v, Expr.eval, env_get_cons_step]
    change pure (P.pow8 ((proj (.var .zero)).eval (.cons e (.cons (pk.eval ρ) ρ))) ==
      P.pow8 (pk.eval ρ)) = _
    rw [hProj e (.cons (pk.eval ρ) ρ)]) _

/-- Evaluation rule for `Expr.boolAnd`. -/
private theorem boolAnd_eval {Γ₀ : List (Ty pqSig)} (a b : Expr pqxdhOps Γ₀ .bool) (ρ : Env Γ₀) :
    (Expr.boolAnd a b).eval ρ = (a.eval ρ && b.eval ρ) := by
  simp only [Expr.eval]

/-- Evaluation rule for `Expr.boolOr`. -/
theorem boolOr_eval {Γ₀ : List (Ty pqSig)} (a b : Expr pqxdhOps Γ₀ .bool) (ρ : Env Γ₀) :
    (Expr.boolOr a b).eval ρ = (a.eval ρ || b.eval ρ) := by
  simp only [Expr.eval]
  cases a.eval ρ <;> rfl

/-- Evaluation rule for `isSomeE`. -/
theorem isSomeE_eval {τ : Ty pqSig} {Γ₀ : List (Ty pqSig)}
    (e : Expr pqxdhOps Γ₀ (.opt τ)) (ρ : Env Γ₀) :
    (isSomeE e).eval ρ = (e.eval ρ).isSome := by
  simp only [isSomeE, Expr.eval]
  cases e.eval ρ <;> rfl

theorem koskBundleOkPowsC_primElimL {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (S : Setup) (K : ℕ) {Γ₁ Γ₂ Γ₃ Δ₀ : List (Ty pqSig)} [Ext Γ₁ Δ₀] [Ext Γ₂ Δ₀] [Ext Γ₃ Δ₀]
    (st : Var Γ₁ authStateTy) (pows : Var Γ₂ (.list (.prod (B 32) (B 32))))
    (bu : Var Γ₃ preKeyBundleTy) (ρ : Env Δ₀)
    (hSt : AuthBaseStInv P ((v st).eval ρ))
    (hPows : ∀ wp ∈ (v pows).eval ρ, ∃ sk, wp.2 = P.pow8 (P.x25519Base sk)) :
    ∃ ok : Bool,
      simulateQ (primElimL gapDhOracleSpec P)
        ((Comp.liftChal (C := gapDhDdhOracle) (koskBundleOkPowsC S K st pows bu)).eval ρ) =
          pure ok ∧
      (ok = true →
        ((v bu).eval ρ).1.length = 32 ∧
        ((v bu).eval ρ).2.2.1.length = 32 ∧
        ∀ o, ((v bu).eval ρ).2.2.2.2.1 = some o → o.2.length = 32) := by
  rw [Comp.eval_liftChal, embedPrim_elim]
  have hAnyLen : ∀ {α : Type} {l : List α} {k : ℕ} {f : α → Bytes} {pk : Bytes},
      (∀ x ∈ l, ∃ sk, f x = P.pow8 (P.x25519Base sk)) →
      (l.take k).any (fun x => f x == P.pow8 pk) = true → pk.length = 32 := by
    intro α l k f pk hInv hAny
    obtain ⟨kv, hmem, heq⟩ := List.any_eq_true.mp hAny
    obtain ⟨sk, hsk⟩ := hInv kv (List.mem_of_mem_take hmem)
    exact hP.pow8_base_len pk sk (by rw [← hsk]; exact (beq_iff_eq.mp heq).symm)
  have hPrinLen : ∀ {pk : Bytes}
      {e : (Ty.nat.prod principalEntryTy).denote},
      (((v st).eval ρ).2.2.1.take (min K S.N_dh)).find?
        (fun e => P.pow8 pk == P.pow8 e.2.2.1) = some e → pk.length = 32 := by
    intro pk e hFind
    obtain ⟨sk, hsk⟩ := hSt.1 _ (List.mem_of_mem_take (List.mem_of_find?_eq_some hFind))
    have hp := List.find?_some (p := fun x : (Ty.nat.prod principalEntryTy).denote =>
      P.pow8 pk == P.pow8 x.2.2.1) hFind
    exact hP.pow8_base_len pk sk (by rw [← hsk]; exact beq_iff_eq.mp hp)
  have hIkSpk :
      ((((((v st).eval ρ).2.2.1.take (min K S.N_dh)).find?
        (fun e => P.pow8 ((v bu).eval ρ).1 == P.pow8 e.2.2.1)).isSome) ||
       (((v pows).eval ρ).take K).any (fun kv => kv.2 == P.pow8 ((v bu).eval ρ).1)) = true →
      ((((v st).eval ρ).2.2.2.1.take (min K S.N_dh)).any
        (fun e => P.pow8 e.2.2.1 == P.pow8 ((v bu).eval ρ).2.2.1) ||
       (((v pows).eval ρ).take K).any (fun kv => kv.2 == P.pow8 ((v bu).eval ρ).2.2.1)) = true →
      ((v bu).eval ρ).1.length = 32 ∧ ((v bu).eval ρ).2.2.1.length = 32 :=
    fun h12 h34 =>
      ⟨(Bool.or_eq_true _ _ |>.mp h12).elim
          (fun hF =>
            let ⟨_, hf⟩ := Option.isSome_iff_exists.mp hF
            hPrinLen hf)
          (hAnyLen hPows),
       (Bool.or_eq_true _ _ |>.mp h34).elim
          (hAnyLen fun kv hkv =>
            let ⟨sk, hs⟩ := hSt.2.1 kv hkv
            ⟨sk, congrArg P.pow8 hs⟩)
          (hAnyLen hPows)⟩
  simp only [koskBundleOkPowsC, bindV, caseOptV, Comp.caseOptC, Comp.eval, simulateQ_bind]
  rw [findHonestC_primElim0, pure_bind, isAdvPowsC_primElim0, pure_bind]
  dsimp only [isGameSpkC]
  rw [anyMV_pow8_primElim0 P (min K S.N_dh) _ _ (fun e => sbSpkPk (.snd e)) _ fun _ _ => rfl,
    pure_bind, isAdvPowsC_primElim0, pure_bind]
  conv in (buOpkB (v bu)).eval _ => change (Env.get ρ (Ext.wk bu)).2.2.2.2.1
  cases hOpt : (Env.get ρ (Ext.wk bu)).2.2.2.2.1 with
  | none =>
    rw [simulateQ_pure]
    refine ⟨_, rfl, fun hok => ?_⟩
    simp only [boolAnd_eval, boolOr_eval, isSomeE_eval, Bool.and_eq_true] at hok
    simp only [v, Expr.eval, env_get_cons_step] at hok
    have ⟨hik, hspk⟩ := hIkSpk hok.1.1 hok.1.2
    exact ⟨hik, hspk, fun o ho => by simp [v, Expr.eval, hOpt] at ho⟩
  | some oVal =>
    simp only [simulateQ_bind]
    dsimp only [isGameOpkC]
    rw [anyMV_pow8_primElim0 P (min K S.N_dh) _ _ (fun e => oeOpkPk (.snd e)) _ fun _ _ => rfl,
      pure_bind, isAdvPowsC_primElim0, pure_bind, simulateQ_pure]
    refine ⟨_, rfl, fun hok => ?_⟩
    simp only [boolAnd_eval, boolOr_eval, isSomeE_eval, Bool.and_eq_true] at hok
    simp only [v, Expr.eval, env_get_cons_step] at hok
    have ⟨hik, hspk⟩ := hIkSpk hok.1.1 hok.1.2
    refine ⟨hik, hspk, fun o ho => ?_⟩
    simp only [v, Expr.eval, hOpt, Option.some.injEq] at ho
    subst ho
    exact (Bool.or_eq_true _ _ |>.mp hok.2).elim
      (hAnyLen fun kv hkv =>
        let ⟨sk, hs⟩ := hSt.2.2 kv hkv
        ⟨sk, congrArg P.pow8 hs⟩)
      (hAnyLen hPows)

/-! ## 4. Leg-level refinements (`a1gGenSpk2LegCH`, `fgSend2ShadowCH`) -/

/-- Evaluation rule for `letV` when `e.eval ρ = a`. -/
theorem letV_eval_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₀ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig}
    (e : Expr pqxdhOps Γ₀ τ₁) (a : τ₁.denote) {ρ : Env Γ₀} (ha : e.eval ρ = a)
    (k : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₀) τ₂) :
    (letV e k).eval ρ = (k .zero).eval (.cons a ρ) := by
  dsimp only [letV, Comp.letC, Comp.eval]
  rw [pure_bind, ha]

/-- Evaluation rule for `bindV`. -/
theorem bindV_eval_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₀ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig}
    (c : Comp pqxdhOps I Γ₀ τ₁)
    (k : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₀) τ₂) (ρ : Env Γ₀) :
    (bindV c k).eval ρ = (c.eval ρ >>= fun a => (k .zero).eval (.cons a ρ)) := rfl

/-- Evaluation rule for `Comp.iteC`. -/
private theorem iteC_eval_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₀ : List (Ty pqSig)} {τ : Ty pqSig}
    (b : Expr pqxdhOps Γ₀ .bool) (t e : Comp pqxdhOps I Γ₀ τ) (ρ : Env Γ₀) :
    (Comp.iteC b t e).eval ρ = if b.eval ρ then t.eval ρ else e.eval ρ := rfl

/-- Evaluation rule for `caseOptV`. -/
theorem caseOptV_eval_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₀ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig}
    (o : Expr pqxdhOps Γ₀ (.opt τ₁))
    (kn : Comp pqxdhOps I Γ₀ τ₂)
    (ks : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₀) τ₂) (ρ : Env Γ₀) :
    (caseOptV o kn ks).eval ρ =
      match o.eval ρ with
      | none => kn.eval ρ
      | some a => (ks .zero).eval (.cons a ρ) := by
  dsimp only [caseOptV, Comp.caseOptC, Comp.eval]
  cases o.eval ρ <;> rfl

/-- Congruence under `simulateQ` for `letV` across possibly distinct environments. -/
theorem sim_letV_eq_diff {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {ι' : Type} {T' : OracleSpec ι'} {φ : QueryImpl T (OracleComp T')}
    {Γ₁ Γ₂ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig}
    {e₁ : Expr pqxdhOps Γ₁ τ₁} {k₁ : Var (τ₁ :: Γ₁) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₁) τ₂}
    {ρ₁ : Env Γ₁}
    {e₂ : Expr pqxdhOps Γ₂ τ₁} {k₂ : Var (τ₁ :: Γ₂) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₂) τ₂}
    {ρ₂ : Env Γ₂}
    (he : e₁.eval ρ₁ = e₂.eval ρ₂)
    (hk : ∀ a : τ₁.denote, a = e₂.eval ρ₂ →
      simulateQ φ ((k₁ .zero).eval (.cons a ρ₁)) = simulateQ φ ((k₂ .zero).eval (.cons a ρ₂))) :
    simulateQ φ ((letV e₁ k₁).eval ρ₁) = simulateQ φ ((letV e₂ k₂).eval ρ₂) := by
  rw [letV_eval_eq e₁ (e₂.eval ρ₂) he k₁, letV_eval_eq e₂ (e₂.eval ρ₂) rfl k₂]
  exact hk (e₂.eval ρ₂) rfl

/-- Congruence under `simulateQ` for `Comp.iteC` across possibly distinct environments. -/
theorem sim_iteC_eq_diff {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {ι' : Type} {T' : OracleSpec ι'} {φ : QueryImpl T (OracleComp T')}
    {Γ₁ Γ₂ : List (Ty pqSig)} {τ : Ty pqSig}
    {b₁ : Expr pqxdhOps Γ₁ .bool} {t₁ e₁ : Comp pqxdhOps I Γ₁ τ} {ρ₁ : Env Γ₁}
    {b₂ : Expr pqxdhOps Γ₂ .bool} {t₂ e₂ : Comp pqxdhOps I Γ₂ τ} {ρ₂ : Env Γ₂}
    (hb : b₁.eval ρ₁ = b₂.eval ρ₂)
    (ht : b₂.eval ρ₂ = true → simulateQ φ (t₁.eval ρ₁) = simulateQ φ (t₂.eval ρ₂))
    (he : b₂.eval ρ₂ = false → simulateQ φ (e₁.eval ρ₁) = simulateQ φ (e₂.eval ρ₂)) :
    simulateQ φ ((Comp.iteC b₁ t₁ e₁).eval ρ₁) = simulateQ φ ((Comp.iteC b₂ t₂ e₂).eval ρ₂) := by
  rw [iteC_eval_eq, iteC_eval_eq, hb]
  cases h : b₂.eval ρ₂
  · exact he h
  · exact ht h

/-- Congruence under `simulateQ` for `caseOptV` across possibly distinct environments. -/
theorem sim_caseOptV_eq_diff {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {ι' : Type} {T' : OracleSpec ι'} {φ : QueryImpl T (OracleComp T')}
    {Γ₁ Γ₂ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig}
    {o₁ : Expr pqxdhOps Γ₁ (.opt τ₁)} {n₁ : Comp pqxdhOps I Γ₁ τ₂}
    {s₁ : Var (τ₁ :: Γ₁) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₁) τ₂} {ρ₁ : Env Γ₁}
    {o₂ : Expr pqxdhOps Γ₂ (.opt τ₁)} {n₂ : Comp pqxdhOps I Γ₂ τ₂}
    {s₂ : Var (τ₁ :: Γ₂) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₂) τ₂} {ρ₂ : Env Γ₂}
    (ho : o₁.eval ρ₁ = o₂.eval ρ₂)
    (hn : simulateQ φ (n₁.eval ρ₁) = simulateQ φ (n₂.eval ρ₂))
    (hs : ∀ a : τ₁.denote,
      simulateQ φ ((s₁ .zero).eval (.cons a ρ₁)) = simulateQ φ ((s₂ .zero).eval (.cons a ρ₂))) :
    simulateQ φ ((caseOptV o₁ n₁ s₁).eval ρ₁) = simulateQ φ ((caseOptV o₂ n₂ s₂).eval ρ₂) := by
  rw [caseOptV_eval_eq, caseOptV_eval_eq, ho]
  cases o₂.eval ρ₂
  · exact hn
  · exact hs _

/-- Congruence under `simulateQ` for `bindV` across possibly distinct environments. -/
theorem sim_bindV_eq_diff {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {ι' : Type} {T' : OracleSpec ι'} {φ : QueryImpl T (OracleComp T')}
    {Γ₁ Γ₂ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig}
    {c₁ : Comp pqxdhOps I Γ₁ τ₁} {k₁ : Var (τ₁ :: Γ₁) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₁) τ₂}
    {ρ₁ : Env Γ₁}
    {c₂ : Comp pqxdhOps I Γ₂ τ₁} {k₂ : Var (τ₁ :: Γ₂) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₂) τ₂}
    {ρ₂ : Env Γ₂}
    (hc : simulateQ φ (c₁.eval ρ₁) = simulateQ φ (c₂.eval ρ₂))
    (hk : ∀ a : τ₁.denote,
      simulateQ φ ((k₁ .zero).eval (.cons a ρ₁)) = simulateQ φ ((k₂ .zero).eval (.cons a ρ₂))) :
    simulateQ φ ((bindV c₁ k₁).eval ρ₁) = simulateQ φ ((bindV c₂ k₂).eval ρ₂) := by
  rw [bindV_eval_eq, bindV_eval_eq, simulateQ_bind, simulateQ_bind, hc]
  exact congrArg _ (funext hk)

/-- Congruence under `simulateQ` for `letV` on the same environment. -/
theorem sim_letV_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {ι' : Type} {T' : OracleSpec ι'} {φ : QueryImpl T (OracleComp T')}
    {Γ₀ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig} {e : Expr pqxdhOps Γ₀ τ₁}
    {k₁ k₂ : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₀) τ₂} {ρ : Env Γ₀}
    (hk : ∀ a : τ₁.denote, a = e.eval ρ →
      simulateQ φ ((k₁ .zero).eval (.cons a ρ)) = simulateQ φ ((k₂ .zero).eval (.cons a ρ))) :
    simulateQ φ ((letV e k₁).eval ρ) = simulateQ φ ((letV e k₂).eval ρ) :=
  sim_letV_eq_diff rfl hk

/-- Congruence under `simulateQ` for `Comp.iteC` on the same environment. -/
theorem sim_iteC_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {ι' : Type} {T' : OracleSpec ι'} {φ : QueryImpl T (OracleComp T')}
    {Γ₀ : List (Ty pqSig)} {τ : Ty pqSig}
    {b : Expr pqxdhOps Γ₀ .bool} {t₁ e₁ t₂ e₂ : Comp pqxdhOps I Γ₀ τ} {ρ : Env Γ₀}
    (ht : simulateQ φ (t₁.eval ρ) = simulateQ φ (t₂.eval ρ))
    (he : simulateQ φ (e₁.eval ρ) = simulateQ φ (e₂.eval ρ)) :
    simulateQ φ ((Comp.iteC b t₁ e₁).eval ρ) = simulateQ φ ((Comp.iteC b t₂ e₂).eval ρ) :=
  sim_iteC_eq_diff rfl (fun _ => ht) (fun _ => he)

/-- Congruence under `simulateQ` for `caseOptV` on the same environment. -/
theorem sim_caseOptV_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {ι' : Type} {T' : OracleSpec ι'} {φ : QueryImpl T (OracleComp T')}
    {Γ₀ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig} {o : Expr pqxdhOps Γ₀ (.opt τ₁)}
    {n₁ n₂ : Comp pqxdhOps I Γ₀ τ₂}
    {s₁ s₂ : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₀) τ₂} {ρ : Env Γ₀}
    (hn : simulateQ φ (n₁.eval ρ) = simulateQ φ (n₂.eval ρ))
    (hs : ∀ a : τ₁.denote,
      simulateQ φ ((s₁ .zero).eval (.cons a ρ)) = simulateQ φ ((s₂ .zero).eval (.cons a ρ))) :
    simulateQ φ ((caseOptV o n₁ s₁).eval ρ) = simulateQ φ ((caseOptV o n₂ s₂).eval ρ) :=
  sim_caseOptV_eq_diff rfl hn hs

/-- Congruence under `simulateQ` for `bindV` on the same environment. -/
theorem sim_bindV_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {ι' : Type} {T' : OracleSpec ι'} {φ : QueryImpl T (OracleComp T')}
    {Γ₀ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig} {c₁ c₂ : Comp pqxdhOps I Γ₀ τ₁}
    {k₁ k₂ : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₀) τ₂} {ρ : Env Γ₀}
    (hc : simulateQ φ (c₁.eval ρ) = simulateQ φ (c₂.eval ρ))
    (hk : ∀ a : τ₁.denote,
      simulateQ φ ((k₁ .zero).eval (.cons a ρ)) = simulateQ φ ((k₂ .zero).eval (.cons a ρ))) :
    simulateQ φ ((bindV c₁ k₁).eval ρ) = simulateQ φ ((bindV c₂ k₂).eval ρ) :=
  sim_bindV_eq_diff hc hk

private theorem sim_bindV_prim {P : Primitives} {C : ChallengerOracle} {Γ₀ : List (Ty pqSig)}
    {g : PTag} {e : Expr pqxdhOps Γ₀ g.dom} {τ₂ : Ty pqSig}
    {k₁ k₂ : Var (g.cod :: Γ₀) g.cod → Comp pqxdhOps (pqChalIface C) (g.cod :: Γ₀) τ₂}
    {ρ : Env Γ₀}
    (hk : ∀ a : g.cod.denote, a = g.dec (e.eval ρ) (primVal P (g.enc (e.eval ρ))) →
      simulateQ (primElimL C.spec P) ((k₁ .zero).eval (.cons a ρ)) =
        simulateQ (primElimL C.spec P) ((k₂ .zero).eval (.cons a ρ))) :
    simulateQ (primElimL C.spec P) ((bindV (.queryPrimC (C := C) g e) k₁).eval ρ) =
      simulateQ (primElimL C.spec P) ((bindV (.queryPrimC (C := C) g e) k₂).eval ρ) := by
  rw [bindV_eval_eq, bindV_eval_eq, simulateQ_bind, simulateQ_bind,
    queryPrimC_primElimL, pure_bind, pure_bind]
  exact hk _ rfl

/-- Step a right-side `letV` inside `AuthCoinDropRel` universally over the bound value. -/
theorem rel_letV_R_gen {P : Primitives} {Γ₀ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig}
    {m₁ : OracleComp (PrimBaseSpec + gapDhOracleSpec) τ₂.denote}
    {e : Expr pqxdhOps Γ₀ τ₁}
    {k₂ : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps pqGapDhIface (τ₁ :: Γ₀) τ₂} {ρ : Env Γ₀}
    (hk : ∀ a : τ₁.denote, AuthCoinDropRel m₁
      (simulateQ (primElimL gapDhOracleSpec P) ((k₂ .zero).eval (.cons a ρ)))) :
    AuthCoinDropRel m₁
      (simulateQ (primElimL gapDhOracleSpec P) ((letV e k₂).eval ρ)) := by
  rw [letV_eval_eq e (e.eval ρ) rfl k₂]
  exact hk (e.eval ρ)

/-- Close `AuthCoinDropRel m₁ (simulateQ φ ((Comp.ret e).eval ρ))` when `m₁ = pure (e.eval ρ)`. -/
theorem rel_ret_R {P : Primitives} {Γ₀ : List (Ty pqSig)} {τ : Ty pqSig}
    {m₁ : OracleComp (PrimBaseSpec + gapDhOracleSpec) τ.denote}
    {e : Expr pqxdhOps Γ₀ τ} {ρ : Env Γ₀} (h : m₁ = pure (e.eval ρ)) :
    AuthCoinDropRel m₁
      (simulateQ (primElimL gapDhOracleSpec P) ((Comp.ret (I := pqGapDhIface) e).eval ρ)) := by
  rw [h, comp_ret_eval, simulateQ_pure]
  exact .refl _

/-- Case-split on a right-side `caseOptV` inside `AuthCoinDropRel`. -/
theorem rel_caseOptV_R {P : Primitives} {Γ₀ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig}
    {m₁ : OracleComp (PrimBaseSpec + gapDhOracleSpec) τ₂.denote}
    {o : Expr pqxdhOps Γ₀ (.opt τ₁)} {kn : Comp pqxdhOps pqGapDhIface Γ₀ τ₂}
    {ks : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps pqGapDhIface (τ₁ :: Γ₀) τ₂} {ρ : Env Γ₀}
    (hn : AuthCoinDropRel m₁ (simulateQ (primElimL gapDhOracleSpec P) (kn.eval ρ)))
    (hs : ∀ a : τ₁.denote,
      AuthCoinDropRel m₁ (simulateQ (primElimL gapDhOracleSpec P) ((ks .zero).eval (.cons a ρ)))) :
    AuthCoinDropRel m₁ (simulateQ (primElimL gapDhOracleSpec P) ((caseOptV o kn ks).eval ρ)) := by
  rw [caseOptV_eval_eq]
  cases o.eval ρ
  · exact hn
  · exact hs _

/-- Step a right-side `bindV (Comp.liftChal c₂)` when `c₂` evaluates to `pure a` under `primElim0`. -/
theorem rel_bindV_liftChalPureR {P : Primitives} {Γ₀ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig}
    {m₁ : OracleComp (PrimBaseSpec + gapDhOracleSpec) τ₂.denote}
    {c₂ : Comp pqxdhOps pqPrimIface Γ₀ τ₁}
    {k₂ : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps pqGapDhIface (τ₁ :: Γ₀) τ₂} {ρ : Env Γ₀}
    {a : τ₁.denote} (hc : simulateQ (primElim0 P) (c₂.eval ρ) = pure a)
    (hk : AuthCoinDropRel m₁
      (simulateQ (primElimL gapDhOracleSpec P) ((k₂ .zero).eval (.cons a ρ)))) :
    AuthCoinDropRel m₁
      (simulateQ (primElimL gapDhOracleSpec P)
        ((bindV (Comp.liftChal (C := gapDhDdhOracle) c₂) k₂).eval ρ)) := by
  rw [bindV_eval_eq, simulateQ_bind, Comp.eval_liftChal, embedPrim_elim, hc,
    show embedPrim (spec := gapDhOracleSpec) (pure a) = pure a from rfl, pure_bind]
  exact hk

/-- Step a right-side `bindV (Comp.liftChal (koskBundleOkPowsC ...))` inside `AuthCoinDropRel`,
providing the 32-byte key-length facts whenever `ok = true`. -/
theorem rel_bindV_koskR {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (S : Setup) (K : ℕ) {Γ₁ Γ₂ Γ₃ Δ₀ : List (Ty pqSig)} [Ext Γ₁ Δ₀] [Ext Γ₂ Δ₀] [Ext Γ₃ Δ₀]
    {st : Var Γ₁ authStateTy} {pows : Var Γ₂ (.list (.prod (B 32) (B 32)))}
    {bu : Var Γ₃ preKeyBundleTy} {τ : Ty pqSig}
    {m₁ : OracleComp (PrimBaseSpec + gapDhOracleSpec) τ.denote}
    {k₂ : Var (.bool :: Δ₀) .bool → Comp pqxdhOps pqGapDhIface (.bool :: Δ₀) τ} {ρ : Env Δ₀}
    (hSt : AuthBaseStInv P ((v st).eval ρ))
    (hPows : ∀ wp ∈ (v pows).eval ρ, ∃ sk, wp.2 = P.pow8 (P.x25519Base sk))
    (hk : ∀ ok : Bool,
      (ok = true →
        ((v bu).eval ρ).1.length = 32 ∧ ((v bu).eval ρ).2.2.1.length = 32 ∧
        ∀ o, ((v bu).eval ρ).2.2.2.2.1 = some o → o.2.length = 32) →
      AuthCoinDropRel m₁
        (simulateQ (primElimL gapDhOracleSpec P) ((k₂ .zero).eval (.cons ok ρ)))) :
    AuthCoinDropRel m₁
      (simulateQ (primElimL gapDhOracleSpec P)
        ((bindV (Comp.liftChal (C := gapDhDdhOracle) (koskBundleOkPowsC S K st pows bu)) k₂).eval
          ρ)) := by
  obtain ⟨ok, hOkEval, hOkLen⟩ := koskBundleOkPowsC_primElimL hP S K st pows bu ρ hSt hPows
  rw [bindV_eval_eq, simulateQ_bind, hOkEval, pure_bind]
  exact hk ok hOkLen

/-- Step `letV` on both sides of `AuthCoinDropRel` on the same environment. -/
theorem rel_letV {P : Primitives} {Γ₀ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig}
    {e : Expr pqxdhOps Γ₀ τ₁}
    {k₁ k₂ : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps pqGapDhIface (τ₁ :: Γ₀) τ₂} {ρ : Env Γ₀}
    (a : τ₁.denote) (ha : e.eval ρ = a)
    (hk : AuthCoinDropRel
      (simulateQ (primElimL gapDhOracleSpec P) ((k₁ .zero).eval (.cons a ρ)))
      (simulateQ (primElimL gapDhOracleSpec P) ((k₂ .zero).eval (.cons a ρ)))) :
    AuthCoinDropRel
      (simulateQ (primElimL gapDhOracleSpec P) ((letV e k₁).eval ρ))
      (simulateQ (primElimL gapDhOracleSpec P) ((letV e k₂).eval ρ)) := by
  rw [letV_eval_eq e a ha k₁, letV_eval_eq e a ha k₂]
  exact hk

/-- Case-split on a left-side `Comp.iteC` inside `AuthCoinDropRel`. -/
theorem rel_iteC_L {P : Primitives} {Γ₀ : List (Ty pqSig)} {τ : Ty pqSig}
    {b : Expr pqxdhOps Γ₀ .bool}
    {t₁ e₁ : Comp pqxdhOps pqGapDhIface Γ₀ τ}
    {m₂ : OracleComp (PrimBaseSpec + gapDhOracleSpec) τ.denote} {ρ : Env Γ₀}
    (ht : b.eval ρ = true →
      AuthCoinDropRel (simulateQ (primElimL gapDhOracleSpec P) (t₁.eval ρ)) m₂)
    (he : b.eval ρ = false →
      AuthCoinDropRel (simulateQ (primElimL gapDhOracleSpec P) (e₁.eval ρ)) m₂) :
    AuthCoinDropRel
      (simulateQ (primElimL gapDhOracleSpec P) ((Comp.iteC b t₁ e₁).eval ρ)) m₂ := by
  rw [iteC_eval_eq]
  cases hb : b.eval ρ
  · exact he hb
  · exact ht hb

/-- Step a right-side `letV` inside `AuthCoinDropRel`. -/
theorem rel_letV_R {P : Primitives} {Γ₀ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig}
    {m₁ : OracleComp (PrimBaseSpec + gapDhOracleSpec) τ₂.denote}
    {e : Expr pqxdhOps Γ₀ τ₁}
    {k₂ : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps pqGapDhIface (τ₁ :: Γ₀) τ₂} {ρ : Env Γ₀}
    (a : τ₁.denote) (ha : e.eval ρ = a)
    (hk : AuthCoinDropRel m₁
      (simulateQ (primElimL gapDhOracleSpec P) ((k₂ .zero).eval (.cons a ρ)))) :
    AuthCoinDropRel m₁
      (simulateQ (primElimL gapDhOracleSpec P) ((letV e k₂).eval ρ)) := by
  rw [letV_eval_eq e a ha k₂]
  exact hk

/-- Case-split on a right-side `Comp.iteC` inside `AuthCoinDropRel`. -/
theorem rel_iteC_R {P : Primitives} {Γ₀ : List (Ty pqSig)} {τ : Ty pqSig}
    {m₁ : OracleComp (PrimBaseSpec + gapDhOracleSpec) τ.denote}
    {b : Expr pqxdhOps Γ₀ .bool}
    {t₂ e₂ : Comp pqxdhOps pqGapDhIface Γ₀ τ} {ρ : Env Γ₀}
    (ht : b.eval ρ = true →
      AuthCoinDropRel m₁ (simulateQ (primElimL gapDhOracleSpec P) (t₂.eval ρ)))
    (he : b.eval ρ = false →
      AuthCoinDropRel m₁ (simulateQ (primElimL gapDhOracleSpec P) (e₂.eval ρ))) :
    AuthCoinDropRel m₁
      (simulateQ (primElimL gapDhOracleSpec P) ((Comp.iteC b t₂ e₂).eval ρ)) := by
  rw [iteC_eval_eq]
  cases hb : b.eval ρ
  · exact he hb
  · exact ht hb

private theorem rel_bindV_coinR {P : Primitives} {Γ₀ : List (Ty pqSig)} {τ₂ : Ty pqSig}
    {m₁ : OracleComp (PrimBaseSpec + gapDhOracleSpec) τ₂.denote}
    {k : Var ((B 32) :: Γ₀) (B 32) → Comp pqxdhOps pqGapDhIface ((B 32) :: Γ₀) τ₂} {ρ : Env Γ₀}
    (hk : ∀ a : (B 32).denote,
      AuthCoinDropRel m₁ (simulateQ (primElimL gapDhOracleSpec P) ((k .zero).eval (.cons a ρ)))) :
    AuthCoinDropRel m₁
      (simulateQ (primElimL gapDhOracleSpec P)
        ((bindV (.sampleBytes32C (C := gapDhDdhOracle)) k).eval ρ)) := by
  rw [bindV_eval_eq, simulateQ_bind, sampleBytes32C_gdh_elim]
  exact .trans _ _ _ (.dropUnif _ _ _ (.refl m₁)) (.bind _ _ _ fun a _ => hk a)

/-- Peel four `sampleBytes32C` binds on the right of `AuthCoinDropRel` when the continuation
evaluates to `m₁` for every quadruple of 32-byte draws. -/
theorem rel_bindV_coin4R {P : Primitives} {Γ₀ : List (Ty pqSig)} {τ₂ : Ty pqSig}
    {m₁ : OracleComp (PrimBaseSpec + gapDhOracleSpec) τ₂.denote}
    {k : Var ((B 32) :: Γ₀) (B 32) →
         Var ((B 32) :: (B 32) :: Γ₀) (B 32) →
         Var ((B 32) :: (B 32) :: (B 32) :: Γ₀) (B 32) →
         Var ((B 32) :: (B 32) :: (B 32) :: (B 32) :: Γ₀) (B 32) →
         Comp pqxdhOps pqGapDhIface ((B 32) :: (B 32) :: (B 32) :: (B 32) :: Γ₀) τ₂}
    {ρ : Env Γ₀}
    (hk : ∀ a₁ a₂ a₃ a₄ : (B 32).denote,
      simulateQ (primElimL gapDhOracleSpec P)
        ((k .zero .zero .zero .zero).eval (.cons a₄ (.cons a₃ (.cons a₂ (.cons a₁ ρ))))) = m₁) :
    AuthCoinDropRel m₁
      (simulateQ (primElimL gapDhOracleSpec P)
        ((bindV (.sampleBytes32C (C := gapDhDdhOracle)) fun a₁ =>
          bindV (.sampleBytes32C (C := gapDhDdhOracle)) fun a₂ =>
          bindV (.sampleBytes32C (C := gapDhDdhOracle)) fun a₃ =>
          bindV (.sampleBytes32C (C := gapDhDdhOracle)) fun a₄ =>
          k a₁ a₂ a₃ a₄).eval ρ)) :=
  rel_bindV_coinR fun a₁ => rel_bindV_coinR fun a₂ =>
    rel_bindV_coinR fun a₃ => rel_bindV_coinR fun a₄ => .of_eq (hk a₁ a₂ a₃ a₄).symm

private theorem spkPk_len_32 {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {isT : Bool} {paV skRaw : Bytes} (hV : ∃ sk, paV = P.x25519Base sk) :
    (if isT then paV else P.x25519Base skRaw).length = 32 := by
  split_ifs
  · obtain ⟨sk, rfl⟩ := hV
    exact hP.x25519Base_len sk
  · exact hP.x25519Base_len skRaw

private theorem fgGenSpk2_elim {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (K : ℕ)
    {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    (pa : Var Γ₁ a1gParams2Ty) (sim : Var Γ₂ fgSimTy) (x : Var Γ₃ (.prod .nat .nat))
    (ρ : Env Δ) (hV : ∃ sk, ((v pa).eval ρ).2.1 = P.x25519Base sk) :
    simulateQ (primElimL gapDhOracleSpec P) ((fgGenSpk2CH K pa sim x).eval ρ) =
      simulateQ (primElimL gapDhOracleSpec P) ((fgGenSpk2C K pa sim x).eval ρ) := by
  unfold fgGenSpk2CH fgGenSpk2C
  refine sim_letV_eq fun _ _ => ?_
  refine sim_iteC_eq rfl ?_
  refine sim_caseOptV_eq rfl fun _ => ?_
  refine sim_letV_eq fun isT _ => ?_
  refine sim_bindV_eq rfl fun skRaw => ?_
  refine sim_bindV_prim (C := gapDhDdhOracle) fun pkRaw hpkRaw => ?_
  refine sim_letV_eq fun _ _ => ?_
  refine sim_letV_eq fun spkPk hspkPk => ?_
  have hSpkLen : spkPk.length = 32 := by
    rw [show spkPk = if isT then ((v pa).eval ρ).2.1 else P.x25519Base skRaw by
      rw [hspkPk, hpkRaw]
      rfl]
    exact spkPk_len_32 hP hV
  refine sim_bindV_eq rfl fun _ => ?_
  refine sim_bindV_eq ?_ fun _ => ?_
  · refine congrArg _ (query_eval_congr (I := pqGapDhIface) (Sum.inl (.sigSign 33)) _ _ _ ?_)
    dsimp only [Expr.eval]
    rw [eval_encEC_take32' _ _ (by exact hSpkLen)]
  refine sim_bindV_eq rfl fun seed => ?_
  refine sim_bindV_prim (C := gapDhDdhOracle) fun kp hkp => ?_
  have hKemLen : kp.1.length = 1568 := by
    rw [show kp = P.kemKeyGen seed by
      rw [hkp]
      rfl]
    exact (hP.kemKeyGen_valid seed).1
  refine sim_bindV_eq rfl fun _ => ?_
  refine sim_bindV_eq ?_ fun _ => rfl
  refine congrArg _ (query_eval_congr (I := pqGapDhIface) (Sum.inl (.sigSign 1569)) _ _ _ ?_)
  dsimp only [Expr.eval]
  rw [eval_encKEM_take1568' _ _ (by exact hKemLen)]

private theorem a1gGenSpk2_elim {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (K : ℕ)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (pa : Var Γ₁ a1gParams2Ty) (sim : Var Γ₂ fgSimTy) (sigB : Var Γ₃ .nat)
    (x : Var Γ₄ (.prod .nat .nat)) (ρ : Env Δ)
    (hV : ∃ sk, ((v pa).eval ρ).2.1 = P.x25519Base sk) :
    simulateQ (primElimL sigAndDdhSpec P) ((a1gGenSpk2CH K pa sim sigB x).eval ρ) =
      simulateQ (primElimL sigAndDdhSpec P) ((a1gGenSpk2C K pa sim sigB x).eval ρ) := by
  unfold a1gGenSpk2CH a1gGenSpk2C
  refine sim_letV_eq fun _ _ => ?_
  refine sim_iteC_eq rfl ?_
  refine sim_caseOptV_eq rfl fun _ => ?_
  refine sim_iteC_eq rfl ?_
  refine sim_letV_eq fun isT _ => ?_
  refine sim_bindV_eq rfl fun skRaw => ?_
  refine sim_bindV_prim (C := sigAndDdhOracle) fun pkRaw hpkRaw => ?_
  refine sim_letV_eq fun _ _ => ?_
  refine sim_letV_eq fun spkPk hspkPk => ?_
  have hSpkLen : spkPk.length = 32 := by
    rw [show spkPk = if isT then ((v pa).eval ρ).2.1 else P.x25519Base skRaw by
      rw [hspkPk, hpkRaw]
      rfl]
    exact spkPk_len_32 hP hV
  refine sim_bindV_eq ?_ fun _ => ?_
  · dsimp only [sigChalQ_dsl]
    exact congrArg _ (query_eval_congr (I := pqSigAndDdhIface) (Sum.inr (Sum.inl 33)) _ _ _
      (eval_encEC_take32' _ _ hSpkLen))
  refine sim_bindV_eq rfl fun seed => ?_
  refine sim_bindV_prim (C := sigAndDdhOracle) fun kp hkp => ?_
  have hKemLen : kp.1.length = 1568 := by
    rw [show kp = P.kemKeyGen seed by
      rw [hkp]
      rfl]
    exact (hP.kemKeyGen_valid seed).1
  refine sim_bindV_eq ?_ fun _ => rfl
  dsimp only [sigChalQ_dsl]
  exact congrArg _ (query_eval_congr (I := pqSigAndDdhIface) (Sum.inr (Sum.inl 1569)) _ _ _
    (eval_encKEM_take1568' _ _ hKemLen))

theorem a1gGenSpk2Leg_elim {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (F : AuthKindFuels)
    (ρ : Env [.prod a1gParams2Ty (.prod fgSimTy (.prod .nat (.prod .nat .nat)))])
    (hPa : AuthParamsBaseInv P (ρ.get .zero).1) :
    simulateQ (primElimL sigAndDdhSpec P) ((a1gGenSpk2LegCH F).eval ρ) =
      simulateQ (primElimL sigAndDdhSpec P) ((a1gGenSpk2LegC F).eval ρ) := by
  unfold a1gGenSpk2LegCH a1gGenSpk2LegC
  refine sim_letV_eq fun pa hpa => ?_
  refine sim_letV_eq fun sim _ => ?_
  refine sim_letV_eq fun sigB _ => ?_
  refine sim_letV_eq fun x _ => ?_
  have hV : ∃ sk, pa.2.1 = P.x25519Base sk := by
    have hp : pa = (ρ.get .zero).1 := hpa
    rw [hp]; exact hPa.2
  refine sim_iteC_eq ?_ ?_
  · exact a1gGenSpk2_elim hP F.K_on _ _ _ _ _ hV
  · refine sim_bindV_eq ?_ fun _ => rfl
    rw [liftGdhComp_eval, liftGdhComp_eval, liftGdhToSign_elim, liftGdhToSign_elim]
    exact congrArg _ (fgGenSpk2_elim hP F.K_on _ _ _ _ hV)

/-- Evaluation formula for `sendBundleOkB5E` as a conjunction of fixed-width byte-length checks. -/
theorem sendBundleOkB5E_eval {Γ₀ : List (Ty pqSig)} (opk : Bool)
    (bu : Expr pqxdhOps Γ₀ preKeyBundleTy) (ρ : Env Γ₀) :
    (sendBundleOkB5E opk bu).eval ρ =
      (decide ((bu.eval ρ).1.length = 32) &&
       decide ((bu.eval ρ).2.2.1.length = 32) &&
       (if opk then
          match (bu.eval ρ).2.2.2.2.1 with
          | none => false
          | some o => decide (o.2.length = 32)
        else true) &&
       decide ((bu.eval ρ).2.2.2.2.2.2.1.length = 1568) &&
       decide ((bu.eval ρ).2.2.2.1.length = 64) &&
       decide ((bu.eval ρ).2.2.2.2.2.2.2.length = 64)) := by
  unfold sendBundleOkB5E
  rw [boolAnd_eval, boolAnd_eval, boolAnd_eval, boolAnd_eval, boolAnd_eval]
  cases opk
  · rfl
  · simp only [↓reduceIte, eCaseOpt, Expr.eval]
    cases (bu.eval ρ).2.2.2.2.1
    · rfl
    · rfl

private theorem sendBundleOkB5E_bad3_of_false (opk : Bool) (bu : preKeyBundleTy.denote)
    (hSG : (if opk then !bu.2.2.2.2.1.isSome else bu.2.2.2.2.1.isSome) = false)
    (hB5 : (decide (bu.1.length = 32) && decide (bu.2.2.1.length = 32) &&
      (if opk then
        match bu.2.2.2.2.1 with
        | none => false
        | some o => decide (o.2.length = 32)
       else true) &&
      decide (bu.2.2.2.2.2.2.1.length = 1568) && decide (bu.2.2.2.1.length = 64) &&
      decide (bu.2.2.2.2.2.2.2.length = 64)) = false)
    (hIk32 : bu.1.length = 32) (hSpk32 : bu.2.2.1.length = 32)
    (hOpk32 : ∀ o, bu.2.2.2.2.1 = some o → o.2.length = 32) :
    bu.2.2.2.2.2.2.1.length ≠ 1568 ∨ bu.2.2.2.1.length ≠ 64 ∨ bu.2.2.2.2.2.2.2.length ≠ 64 := by
  by_cases h1 : bu.2.2.2.2.2.2.1.length = 1568
  · by_cases h2 : bu.2.2.2.1.length = 64
    · by_cases h3 : bu.2.2.2.2.2.2.2.length = 64
      · exfalso
        simp [hIk32, hSpk32, h1, h2, h3] at hB5
        cases opk with
        | false => simp at hB5
        | true =>
          cases hOpt : bu.2.2.2.2.1 with
          | none => simp [hOpt] at hSG
          | some o =>
            have ho := hOpk32 o hOpt
            simp [hOpt, ho] at hB5
      · exact Or.inr (Or.inr h3)
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1

/-- Extract `e.eval ρ = false` from `(Expr.boolNot e).eval ρ = true`. -/
theorem of_boolNot_eval_true {Γ₀ : List (Ty pqSig)} {e : Expr pqxdhOps Γ₀ .bool} {ρ : Env Γ₀}
    (h : (Expr.boolNot e).eval ρ = true) : e.eval ρ = false :=
  of_decide_eq_true h

/-- Extract `e.eval ρ = true` from `(Expr.boolNot e).eval ρ = false`. -/
theorem of_boolNot_eval_false {Γ₀ : List (Ty pqSig)} {e : Expr pqxdhOps Γ₀ .bool} {ρ : Env Γ₀}
    (h : (Expr.boolNot e).eval ρ = false) : e.eval ρ = true := by
  change decide (e.eval ρ = false) = false at h
  cases he : e.eval ρ
  · simp [he] at h
  · rfl

/-- Shared B5 rejection equality (after peeling the four `sampleBytes32C` draws via
`rel_bindV_coin4R`): when a bundle fails one of the `1568`/`64`/`64` width checks, `resolveSigPkC`
followed by two `sigVerify` checks and `kemEncaps` always returns `pure vRet`. -/
theorem sendB5_bad_len_reject {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (S : Setup) (K : ℕ) {Γ₁ Γ₂ Γ₃ Δ₀ : List (Ty pqSig)}
    {st : Var Γ₁ authStateTy} {bu : Var Γ₂ preKeyBundleTy} {coinsV : Var Γ₃ (B 32)}
    [Ext Γ₁ Δ₀] [Ext Γ₂ Δ₀] [Ext Γ₃ Δ₀] {τ : Ty pqSig}
    {retE₁ : Expr pqxdhOps ((PTag.sigVerify 1569).cod :: (PTag.sigVerify 33).cod :: B 32 :: Δ₀) τ}
    {retE₂ : Expr pqxdhOps (PTag.kemEncaps.cod :: (PTag.sigVerify 1569).cod ::
      (PTag.sigVerify 33).cod :: B 32 :: Δ₀) τ}
    {kRest : Var (.prod (B 32) (B 1568) :: PTag.kemEncaps.cod :: (PTag.sigVerify 1569).cod ::
      (PTag.sigVerify 33).cod :: B 32 :: Δ₀) (.prod (B 32) (B 1568)) →
      Comp pqxdhOps pqGapDhIface (.prod (B 32) (B 1568) :: PTag.kemEncaps.cod ::
        (PTag.sigVerify 1569).cod :: (PTag.sigVerify 33).cod :: B 32 :: Δ₀) τ}
    {ρ : Env Δ₀} {vRet : τ.denote}
    (hBad3 : ((v bu).eval ρ).2.2.2.2.2.2.1.length ≠ 1568 ∨
      ((v bu).eval ρ).2.2.2.1.length ≠ 64 ∨ ((v bu).eval ρ).2.2.2.2.2.2.2.length ≠ 64)
    (hRet₁ : ∀ spk v1 v2, retE₁.eval (.cons v2 (.cons v1 (.cons spk ρ))) = vRet)
    (hRet₂ : ∀ spk v1 v2 enc, retE₂.eval (.cons enc (.cons v2 (.cons v1 (.cons spk ρ)))) = vRet) :
    simulateQ (primElimL gapDhOracleSpec P)
      ((bindV (Comp.liftChal (C := gapDhDdhOracle) (resolveSigPkC S K st (buIkB (v bu)))) fun spk =>
        bindV (.queryPrimC (.sigVerify 33)
            (.pair (v spk) (.pair (encEC (buSpkB (v bu))) (buSpkSig (v bu))))) fun v1 =>
        bindV (.queryPrimC (.sigVerify 1569)
            (.pair (v spk) (.pair (encKEM (buPqspkB (v bu))) (buPqspkSig (v bu))))) fun v2 =>
        .iteC (.boolNot (.boolAnd (v v1) (v v2))) (.ret retE₁) <|
        bindV (.queryPrimC .kemEncaps (.pair (buPqspkB (v bu)) (v coinsV))) fun enc =>
        caseOptV (v enc) (.ret retE₂) kRest).eval ρ) = pure vRet := by
  set buVal := (v bu).eval ρ
  set coinsVal := (v coinsV).eval ρ
  obtain ⟨spk, hSpk⟩ := resolveSigPkC_primElimL P S K st (buIkB (v bu)) ρ
  rw [bindV_eval_eq, simulateQ_bind, hSpk, pure_bind,
    bindV_eval_eq, simulateQ_bind, queryPrimC_gdh_elim, pure_bind,
    bindV_eval_eq, simulateQ_bind, queryPrimC_gdh_elim, pure_bind, iteC_eval_eq]
  split_ifs with hNotV
  · dsimp only [Comp.eval]
    rw [simulateQ_pure, hRet₁]
  · have hv :
        P.sigVerify spk (_root_.SignalPqxdh.TAG_EC_DJB :: buVal.2.2.1) buVal.2.2.2.1 = true ∧
        P.sigVerify spk (_root_.SignalPqxdh.TAG_KYBER_1024 :: buVal.2.2.2.2.2.2.1)
          buVal.2.2.2.2.2.2.2 = true := by
      have hAnd := of_boolNot_eval_false (Bool.eq_false_iff.mpr hNotV)
      rw [boolAnd_eval] at hAnd
      exact Bool.and_eq_true _ _ |>.mp hAnd
    have hpqNe : buVal.2.2.2.2.2.2.1.length ≠ 1568 :=
      hBad3.elim id fun h =>
        h.elim (absurd (sigVerify_len_64 hP hv.1)) (absurd (sigVerify_len_64 hP hv.2))
    rw [bindV_eval_eq, simulateQ_bind, queryPrimC_gdh_elim, pure_bind, caseOptV_eval_eq,
      v_zero_eval]
    dsimp only [PTag.dec, PTag.enc, primVal, buPqspkB, Expr.eval]
    simp only [v_eval_cons]
    rw [show ((v bu).eval ρ).2.2.2.2.2.2.1 = buVal.2.2.2.2.2.2.1 from rfl,
      show (v coinsV).eval ρ = coinsVal from rfl,
      hP.kemEncaps_len_reject buVal.2.2.2.2.2.2.1 coinsVal hpqNe]
    dsimp only [Comp.eval]
    rw [simulateQ_pure, hRet₂]

/-- Lift a `primElim0` equality through `Comp.liftChal (C := gapDhDdhOracle)` under `primElimL`. -/
theorem liftChal_elim_gdh (P : Primitives) {Γ₀ : List (Ty pqSig)} {τ : Ty pqSig}
    {c₁ c₂ : Comp pqxdhOps pqPrimIface Γ₀ τ} {ρ : Env Γ₀}
    (h : simulateQ (primElim0 P) (c₁.eval ρ) = simulateQ (primElim0 P) (c₂.eval ρ)) :
    simulateQ (primElimL gapDhOracleSpec P) ((Comp.liftChal (C := gapDhDdhOracle) c₁).eval ρ) =
      simulateQ (primElimL gapDhOracleSpec P) ((Comp.liftChal (C := gapDhDdhOracle) c₂).eval ρ) := by
  rw [Comp.eval_liftChal, Comp.eval_liftChal, embedPrim_elim, embedPrim_elim, h]

/-- Dispatch the `ok`-check `Comp.iteC` after `rel_bindV_koskR` on a B5-failing bundle: when
`ok = false` the rejection branch is discharged by `hFalse`; when `ok = true` the continuation
receives the 3-way width failure (`1568`/`64`/`64`) implied by `sendBundleOkB5E_bad3_of_false`. -/
theorem rel_kosk_b5_split {P : Primitives} {Γ₀ : List (Ty pqSig)} {τ : Ty pqSig}
    (opk ok : Bool) {bu : preKeyBundleTy.denote}
    {bE : Expr pqxdhOps Γ₀ .bool} {tE eE : Comp pqxdhOps pqGapDhIface Γ₀ τ}
    {ρ : Env Γ₀} {m₁ : OracleComp (PrimBaseSpec + gapDhOracleSpec) τ.denote}
    (hSG : (if opk then !bu.2.2.2.2.1.isSome else bu.2.2.2.2.1.isSome) = false)
    (hB5 : (decide (bu.1.length = 32) && decide (bu.2.2.1.length = 32) &&
      (if opk then
        match bu.2.2.2.2.1 with
        | none => false
        | some o => decide (o.2.length = 32)
       else true) &&
      decide (bu.2.2.2.2.2.2.1.length = 1568) && decide (bu.2.2.2.1.length = 64) &&
      decide (bu.2.2.2.2.2.2.2.length = 64)) = false)
    (hOkLen : ok = true →
      bu.1.length = 32 ∧ bu.2.2.1.length = 32 ∧
      ∀ o, bu.2.2.2.2.1 = some o → o.2.length = 32)
    (hb : bE.eval ρ = !ok)
    (hFalse : AuthCoinDropRel m₁ (simulateQ (primElimL gapDhOracleSpec P) (tE.eval ρ)))
    (hTrue : (bu.2.2.2.2.2.2.1.length ≠ 1568 ∨
        bu.2.2.2.1.length ≠ 64 ∨ bu.2.2.2.2.2.2.2.length ≠ 64) →
      AuthCoinDropRel m₁ (simulateQ (primElimL gapDhOracleSpec P) (eE.eval ρ))) :
    AuthCoinDropRel m₁
      (simulateQ (primElimL gapDhOracleSpec P) ((Comp.iteC bE tE eE).eval ρ)) := by
  rw [iteC_eval_eq, hb]
  cases ok with
  | false => exact hFalse
  | true =>
    obtain ⟨hIk32, hSpk32, hOpk32⟩ := hOkLen rfl
    exact hTrue (sendBundleOkB5E_bad3_of_false opk bu hSG hB5 hIk32 hSpk32 hOpk32)

theorem fgSend2Shadow_coinDrop {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (ρ : Env [.prod a1gParams2Ty (.prod fgSimTy (.prod sessAuxLegTy sendQTy))])
    (hSim : AuthSimBaseInv P (ρ.get .zero).2.1) :
    AuthCoinDropRel
      (simulateQ (primElimL gapDhOracleSpec P) ((fgSend2ShadowCH S F opk).eval ρ))
      (simulateQ (primElimL gapDhOracleSpec P) ((fgSend2ShadowC S F opk).eval ρ)) := by
  unfold fgSend2ShadowCH fgSend2ShadowC
  set inpVal := ρ.get .zero
  refine rel_letV inpVal.1 rfl ?_
  refine rel_letV inpVal.2.1 rfl ?_
  refine rel_letV inpVal.2.2.1 rfl ?_
  refine rel_letV inpVal.2.2.2 rfl ?_
  refine rel_iteC_L
    (fun hSG => rel_iteC_R (fun _ => .refl _) fun hF => absurd (hSG.symm.trans hF) (by decide))
    fun hSG => rel_iteC_R (fun hT => absurd (hT.symm.trans hSG) (by decide)) fun _ => ?_
  refine rel_iteC_L (fun hNotB5 => ?_) (fun hNotB5 => ?_)
  · -- `sendBundleOkB5E = false`: LHS returns `aNone`; RHS returns `aNone` after ≤ 4 coin draws
    have hB5 := of_boolNot_eval_true hNotB5
    rw [sendBundleOkB5E_eval] at hB5
    set buVal := inpVal.2.2.2.2.2.1
    have hSG' : (if opk then !buVal.2.2.2.2.1.isSome else buVal.2.2.2.2.1.isSome) = false := by
      cases opk
      · simpa [sendGuardE, isSomeE_eval, buOpkB, v, Expr.eval, buVal] using hSG
      · simpa [sendGuardE, isSomeE_eval, buOpkB, v, Expr.eval, buVal] using hSG
    conv_lhs =>
      dsimp only [Comp.eval, Expr.eval, v_eval_cons, v_zero_eval]
      rw [simulateQ_pure]
    refine rel_letV_R inpVal.2.1.1 rfl ?_
    refine rel_letV_R inpVal.2.1.2.2.2.2.2.2 rfl ?_
    refine rel_letV_R buVal rfl ?_
    refine rel_letV_R_gen fun _ => ?_
    refine rel_letV_R_gen fun _ => ?_
    refine rel_letV_R_gen fun _ => ?_
    refine rel_iteC_R (fun _ => rel_ret_R rfl) fun _ => ?_
    refine rel_iteC_R (fun _ => rel_ret_R rfl) fun _ => ?_
    refine rel_caseOptV_R (rel_ret_R rfl) fun _ => ?_
    refine rel_bindV_liftChalPureR (findHonestC_primElim0 P S F.K_on _ _ _) ?_
    refine rel_letV_R_gen fun _ => ?_
    refine rel_iteC_R (fun _ => rel_ret_R rfl) fun _ => ?_
    refine rel_bindV_koskR hP S F.K_on hSim.1 hSim.2 fun ok hOkLen => ?_
    refine rel_kosk_b5_split opk ok hSG' hB5 hOkLen rfl (rel_ret_R rfl) fun hBad3 => ?_
    refine rel_letV_R_gen fun _ => ?_
    refine rel_bindV_coin4R fun _ _ _ _ => ?_
    exact sendB5_bad_len_reject hP S F.K_on hBad3 (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
  · -- `sendBundleOkB5E = true`: both sides have identical `simulateQ` evaluations
    have hB5' := of_boolNot_eval_false hNotB5
    rw [sendBundleOkB5E_eval] at hB5'
    simp only [Bool.and_eq_true] at hB5'
    have hSpkLen : inpVal.2.2.2.2.2.1.2.2.1.length = 32 := of_decide_eq_true hB5'.1.1.1.1.2
    have hPqLen : inpVal.2.2.2.2.2.1.2.2.2.2.2.2.1.length = 1568 := of_decide_eq_true hB5'.1.1.2
    refine AuthCoinDropRel.of_eq ?_
    refine sim_letV_eq fun st _ => ?_
    refine sim_letV_eq fun pows _ => ?_
    refine sim_letV_eq fun bu hbu => ?_
    have hbuEq : bu = inpVal.2.2.2.2.2.1 := hbu
    subst hbuEq
    refine sim_letV_eq fun _ _ => ?_
    refine sim_letV_eq fun _ _ => ?_
    refine sim_letV_eq fun _ _ => ?_
    refine sim_iteC_eq rfl ?_
    refine sim_iteC_eq rfl ?_
    refine sim_caseOptV_eq rfl fun _ => ?_
    refine sim_bindV_eq (liftChal_elim_gdh P (findHonest_elim S F.K_on P _ _ _)) fun _ => ?_
    refine sim_letV_eq fun _ _ => ?_
    refine sim_iteC_eq rfl ?_
    refine sim_bindV_eq (liftChal_elim_gdh P (koskBundleOkPows_elim S F.K_on P _ _ _ _)) fun _ => ?_
    refine sim_iteC_eq rfl ?_
    refine sim_letV_eq fun _ _ => ?_
    refine sim_bindV_eq rfl fun _ => ?_
    refine sim_bindV_eq rfl fun _ => ?_
    refine sim_bindV_eq rfl fun _ => ?_
    refine sim_bindV_eq rfl fun _ => ?_
    refine sim_bindV_eq (liftChal_elim_gdh P (resolveSigPk_elim S F.K_on P _ _ _)) fun _ => ?_
    refine sim_bindV_eq ?_ fun _ => ?_
    · refine congrArg _ (query_eval_congr (I := pqGapDhIface) (Sum.inl (.sigVerify 33)) _ _ _ ?_)
      dsimp only [Expr.eval]
      rw [eval_encEC_take32' _ _ (by exact hSpkLen)]
    refine sim_bindV_eq ?_ fun _ => rfl
    refine congrArg _ (query_eval_congr (I := pqGapDhIface) (Sum.inl (.sigVerify 1569)) _ _ _ ?_)
    dsimp only [Expr.eval]
    rw [eval_encKEM_take1568' _ _ (by exact hPqLen)]

/-! ## 5. Full shadow invariants and preservation on unhoisted legs -/

@[expose] def posIs32 : fgPosTy.denote → Bool
  | Sum.inl (z, _) => decide (z.length = 32)
  | Sum.inr _ => true

@[expose] def scrubRootEntry (e : rootEntryTy.denote) : rootEntryTy.denote :=
  if decide (e.1.length = 32) && posIs32 e.2.1 then e
  else ([], (Sum.inl ([], false), e.2.2))

@[expose] def scrubSim (sim : fgSimTy.denote) : fgSimTy.denote :=
  (sim.1, (sim.2.1, (sim.2.2.1.map scrubRootEntry, sim.2.2.2)))

@[expose] def scrubSimAtom (simA : (embedTy fgSimTy).denote) : (embedTy fgSimTy).denote :=
  embedVal fgSimTy (scrubSim (projVal fgSimTy simA))

def scrubCoreOut (r : fgCoreOutTy.denote) : fgCoreOutTy.denote :=
  (r.1, ((scrubSimAtom r.2.1.1, r.2.1.2), r.2.2))

@[expose] def scrubA1gSt (s : a1g2ShadowStTy.denote) : a1g2ShadowStTy.denote :=
  (((s.1.1.1, scrubSimAtom s.1.1.2), s.1.2), s.2)

def scrubA1sSt (s : a1s2ShadowStTy.denote) : a1s2ShadowStTy.denote :=
  ((((s.1.1.1.1, scrubSimAtom s.1.1.1.2), s.1.1.2), s.1.2), s.2)

@[expose] def AuthSimFullInv (P : Primitives) (sim : fgSimTy.denote) : Prop :=
  AuthSimBaseInv P sim ∧
  (∀ e ∈ sim.2.1, e.2.2.2.2.2.1.length = 32) ∧
  (∀ e ∈ sim.2.2.1, ∀ z c, e.2.1 = Sum.inl (z, c) → c = true → z.length = 32)

@[expose] def AuxRootSess32Inv (aux : fgAuthShadowAuxTy.denote) : Prop :=
  ∀ se ∈ projVal (.list seqRootEntryTy) aux.2.2.2.1,
    se.2.1.length = 32 ∧ posIs32 se.2.2.1 = true

@[expose] def A1gFullShadowInv (P : Primitives) (s : a1g2ShadowStTy.denote) : Prop :=
  AuthParamsBaseInv P (projVal a1gParams2Ty s.1.1.1) ∧
  AuthSimFullInv P (projVal fgSimTy s.1.1.2) ∧
  AuxRootSess32Inv s.2

@[expose] def A1sFullShadowInv (P : Primitives) (s : a1s2ShadowStTy.denote) : Prop :=
  (∃ sk, s.1.2.2.1 = P.x25519Base sk) ∧
  AuthSimFullInv P (projVal fgSimTy s.1.1.1.2) ∧
  AuxRootSess32Inv s.2

/-- Structural return-leaf predicate checker for `Comp` tracking support of the final `bind`
before a leaf `Comp.ret`. -/
@[expose] def CompRetInLast {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι}
    {I : Iface Sg T} {β : Ty Sg} (Q : β.denote → Prop) :
    {Γ : List (Ty Sg)} → Comp O I Γ β → Env Γ → Prop
  | _, .ret e, ρ => Q (e.eval ρ)
  | _, .bind c (.ret e2), ρ => ∀ a ∈ support (c.eval ρ), Q (e2.eval (.cons a ρ))
  | _, .bind _ k, ρ => ∀ a, CompRetInLast Q k (.cons a ρ)
  | _, .ite _ t e, ρ => CompRetInLast Q t ρ ∧ CompRetInLast Q e ρ
  | _, .caseOpt _ kn ks, ρ => CompRetInLast Q kn ρ ∧ ∀ a, CompRetInLast Q ks (.cons a ρ)
  | _, .caseSum _ kl kr, ρ =>
      (∀ a, CompRetInLast Q kl (.cons a ρ)) ∧ (∀ b, CompRetInLast Q kr (.cons b ρ))
  | _, c, ρ => ∀ x ∈ support (c.eval ρ), Q x

private theorem supp_of_compRetInLast {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι}
    {I : Iface Sg T} {β : Ty Sg} {Q : β.denote → Prop} :
    ∀ {Γ : List (Ty Sg)} (c : Comp O I Γ β) (ρ : Env Γ),
      CompRetInLast Q c ρ → ∀ x ∈ support (c.eval ρ), Q x
  | _, .ret e, ρ, h => fun _ hx => by
      simp only [Comp.eval, support_pure, Set.mem_singleton_iff] at hx
      exact hx ▸ h
  | _, .bind c (.ret e2), ρ, h => fun _ hx => by
      simp only [Comp.eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      exact h a ha
  | _, .bind c (.bind _ _), ρ, h | _, .bind c (.ite _ _ _), ρ, h
  | _, .bind c (.caseOpt _ _ _), ρ, h | _, .bind c (.caseSum _ _ _), ρ, h
  | _, .bind c (.sample _ _), ρ, h | _, .bind c (.query _ _), ρ, h
  | _, .bind c (.iter _ _ _), ρ, h | _, .bind c (.findM _ _ _), ρ, h
  | _, .bind c (.anyM _ _ _), ρ, h | _, .bind c (.mapM _ _ _), ρ, h
  | _, .bind c (.consumeFirstM _ _ _ _), ρ, h | _, .bind c (.foldM _ _ _ _), ρ, h => fun x hx => by
      rw [comp_bind_eval, mem_support_bind_iff] at hx
      obtain ⟨a, _, hx'⟩ := hx
      exact supp_of_compRetInLast _ (.cons a ρ) (h a) x hx'
  | _, .ite b t e, ρ, h => fun x hx => by
      simp only [Comp.eval] at hx
      split_ifs at hx
      · exact supp_of_compRetInLast t ρ h.1 x hx
      · exact supp_of_compRetInLast e ρ h.2 x hx
  | _, .caseOpt o kn ks, ρ, h => fun x hx => by
      simp only [Comp.eval] at hx
      cases ho : o.eval ρ with
      | none =>
        rw [ho] at hx
        exact supp_of_compRetInLast kn ρ h.1 x hx
      | some _ =>
        rw [ho] at hx
        exact supp_of_compRetInLast ks (.cons _ ρ) (h.2 _) x hx
  | _, .caseSum s kl kr, ρ, h => fun x hx => by
      simp only [Comp.eval] at hx
      cases hs : s.eval ρ with
      | inl _ =>
        rw [hs] at hx
        exact supp_of_compRetInLast kl (.cons _ ρ) (h.1 _) x hx
      | inr _ =>
        rw [hs] at hx
        exact supp_of_compRetInLast kr (.cons _ ρ) (h.2 _) x hx
  | _, .sample _ _, _, h | _, .query _ _, _, h | _, .iter _ _ _, _, h
  | _, .findM _ _ _, _, h | _, .anyM _ _ _, _, h | _, .mapM _ _ _, _, h
  | _, .consumeFirstM _ _ _ _, _, h | _, .foldM _ _ _ _, _, h => h

/-- Wrapper preventing `repeat' apply And.intro` from splitting leaf propositions in `CompRetInLast`. -/
structure BoxP (p : Prop) : Prop where
  /-- The boxed witness proof. -/
  val : p

/-- Boxed soundness of `CompRetInLast` for support membership of `c.eval ρ`. -/
private theorem supp_of_compRetInLast_box {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι}
    {I : Iface Sg T} {β : Ty Sg} {Q : β.denote → Prop} {Γ : List (Ty Sg)}
    (c : Comp O I Γ β) (ρ : Env Γ)
    (h : CompRetInLast (fun x => BoxP (Q x)) c ρ) :
    ∀ x ∈ support (c.eval ρ), Q x :=
  fun x hx => (supp_of_compRetInLast c ρ h x hx).val

private theorem mem_letV {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {ι' : Type} {T' : OracleSpec ι'} {φ : QueryImpl T (OracleComp T')}
    {Γ₀ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig} {r : τ₂.denote}
    {e : Expr pqxdhOps Γ₀ τ₁}
    {k : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₀) τ₂} {ρ : Env Γ₀}
    (h : r ∈ support (simulateQ φ ((letV e k).eval ρ))) :
    ∃ a : τ₁.denote, a = e.eval ρ ∧ r ∈ support (simulateQ φ ((k .zero).eval (.cons a ρ))) :=
  ⟨e.eval ρ, rfl, by rwa [letV_eval_eq e (e.eval ρ) rfl k] at h⟩

private theorem mem_caseOptV {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {ι' : Type} {T' : OracleSpec ι'} {φ : QueryImpl T (OracleComp T')}
    {Γ₀ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig} {r : τ₂.denote}
    {o : Expr pqxdhOps Γ₀ (.opt τ₁)}
    {kn : Comp pqxdhOps I Γ₀ τ₂}
    {ks : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₀) τ₂} {ρ : Env Γ₀}
    (h : r ∈ support (simulateQ φ ((caseOptV o kn ks).eval ρ))) :
    r ∈ support (simulateQ φ (kn.eval ρ)) ∨
      ∃ a : τ₁.denote, r ∈ support (simulateQ φ ((ks .zero).eval (.cons a ρ))) := by
  rw [caseOptV_eval_eq] at h
  cases ho : o.eval ρ <;> rw [ho] at h
  · exact Or.inl h
  · exact Or.inr ⟨_, h⟩

private theorem mem_ret_sim {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι} {I : Iface Sg T}
    {ι' : Type} {T' : OracleSpec ι'} {φ : QueryImpl T (OracleComp T')}
    {Γ₀ : List (Ty Sg)} {τ : Ty Sg} {r : τ.denote}
    {e : Expr O Γ₀ τ} {ρ : Env Γ₀}
    (h : r ∈ support (simulateQ φ ((Comp.ret (I := I) e).eval ρ))) : r = e.eval ρ := by
  simpa only [Comp.eval, simulateQ_pure, support_pure, Set.mem_singleton_iff] using h

private theorem mem_bindV {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {ι' : Type} {T' : OracleSpec ι'} {φ : QueryImpl T (OracleComp T')}
    {Γ₀ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig} {r : τ₂.denote}
    {m : Comp pqxdhOps I Γ₀ τ₁}
    {k : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₀) τ₂} {ρ : Env Γ₀}
    (h : r ∈ support (simulateQ φ ((bindV m k).eval ρ))) :
    ∃ a ∈ support (simulateQ φ (m.eval ρ)), r ∈ support (simulateQ φ ((k .zero).eval (.cons a ρ))) := by
  rw [bindV_eval_eq, simulateQ_bind, mem_support_bind_iff] at h
  exact h

private theorem initPrinLeg_pres (P : Primitives) (F : AuthKindFuels)
    (inp : (Ty.prod a1gParams2Ty (.prod fgSimTy .nat)).denote)
    (hPa : AuthParamsBaseInv P inp.1) (hSim : AuthSimFullInv P inp.2.1) :
    ∀ r ∈ support (simulateQ (primElimL gapDhOracleSpec P)
        ((a1gInitPrin2LegC F).eval (.cons inp .nil))),
      AuthSimFullInv P r.2 := by
  intro r hr
  unfold a1gInitPrin2LegC a1gInitPrin2C at hr
  rw [letV_eval_eq _ inp.1 rfl, letV_eval_eq _ inp.2.1 rfl, letV_eval_eq _ inp.2.2 rfl,
    letV_eval_eq _ inp.2.1.1 rfl, iteC_eval_eq] at hr
  split_ifs at hr
  · exact (mem_ret_sim hr) ▸ hSim
  · obtain ⟨isT, -, hr⟩ := mem_letV hr
    obtain ⟨s0, -, hr⟩ := mem_bindV hr
    obtain ⟨pk0, hpk0, hr⟩ := mem_bindV hr
    rw [queryPrimC_gdh_elim, support_pure, Set.mem_singleton_iff] at hpk0
    subst hpk0
    obtain ⟨_, -, hr⟩ := mem_letV hr
    obtain ⟨ikPk, hikPk, hr⟩ := mem_letV hr
    rw [mem_ret_sim hr]
    refine ⟨⟨⟨fun kv hkv => (List.mem_cons.mp hkv).elim (fun h => ?_) (hSim.1.1.1 kv),
      hSim.1.1.2.1, hSim.1.1.2.2⟩, hSim.1.2⟩, hSim.2.1, hSim.2.2⟩
    subst h
    change ∃ sk, ikPk = P.x25519Base sk
    cases isT
    · exact ⟨s0, hikPk⟩
    · exact hikPk ▸ hPa.1

private theorem corruptLeg_pres (P : Primitives) (F : AuthKindFuels)
    (inp : (Ty.prod fgSimTy .nat).denote) (hSim : AuthSimFullInv P inp.1) :
    ∀ r ∈ support (simulateQ (primElimL gapDhOracleSpec P)
        ((fgCorruptLegC F).eval (.cons inp .nil))), AuthSimFullInv P r.2 := by
  intro r hr
  unfold fgCorruptLegC onBaseF corruptB at hr
  rw [letV_eval_eq _ inp.1 rfl, letV_eval_eq _ inp.2 rfl, bindV_eval_eq,
    simulateQ_bind, Comp.eval_liftChal, embedPrim_elim, mem_support_bind_iff] at hr
  obtain ⟨r0, hr0, hr⟩ := hr
  have hr0' := mem_support_embedPrim hr0
  rw [mem_ret_sim hr]
  rw [letV_eval_eq _ inp.1.1 rfl] at hr0'
  rcases mem_caseOptV hr0' with hr0' | ⟨_, hr0'⟩
  · exact (mem_ret_sim hr0') ▸ hSim
  · rw [mem_ret_sim hr0']
    refine ⟨⟨⟨fun kv hkv => ?_, hSim.1.1.2.1, hSim.1.1.2.2⟩, hSim.1.2⟩, hSim.2.1, hSim.2.2⟩
    simp only [rs, stUpd, eMap, Expr.mapBounded, stPrin, Expr.eval,
      v_eval_cons, v_zero_eval, List.mem_map] at hkv
    obtain ⟨x, hx, rfl⟩ := hkv
    obtain ⟨sk, hsk⟩ := hSim.1.1.1 x (List.mem_of_mem_take hx)
    split_ifs
    · exact ⟨sk, hsk⟩
    · exact ⟨sk, hsk⟩

private theorem authSimFullInv_cons_spk {P : Primitives} {pa : a1gParams2Ty.denote}
    {sim : fgSimTy.denote} (isT : Bool) (skRaw : Bytes)
    (hPa : AuthParamsBaseInv P pa) (hSim : AuthSimFullInv P sim)
    {k : (Ty.nat.prod .nat).denote} {entry : spkBundleEntryTy.denote}
    (hspkPk : entry.2.1 = if isT then pa.2.1 else P.x25519Base skRaw) :
    ∀ kv ∈ (k, entry) :: sim.1.2.2.2.1, ∃ sk, kv.2.2.1 = P.x25519Base sk := by
  intro kv hkv
  refine (List.mem_cons.mp hkv).elim (fun h => ?_) (hSim.1.1.2.1 kv)
  subst h
  change ∃ sk, entry.2.1 = P.x25519Base sk
  cases isT
  · exact ⟨skRaw, hspkPk⟩
  · exact hspkPk ▸ hPa.2

private theorem genSpkLeg_pres (P : Primitives) (F : AuthKindFuels)
    (inp : (Ty.prod a1gParams2Ty (.prod fgSimTy (.prod .nat (.prod .nat .nat)))).denote)
    (hPa : AuthParamsBaseInv P inp.1) (hSim : AuthSimFullInv P inp.2.1) :
    ∀ r ∈ support (simulateQ (primElimL sigAndDdhSpec P)
        ((a1gGenSpk2LegC F).eval (.cons inp .nil))),
      AuthSimFullInv P r.2.1 := by
  have hFinish : ∀ (isT : Bool) (skRaw spkPk : Bytes)
      (hspkPk : spkPk = if isT then inp.1.2.1 else P.x25519Base skRaw)
      (k : (Ty.nat.prod .nat).denote) (e : spkBundleEntryTy.denote),
      e.2.1 = spkPk →
      AuthSimFullInv P
        ((inp.2.1.1.1, (inp.2.1.1.2.1, (inp.2.1.1.2.2.1,
          ((k, e) :: inp.2.1.1.2.2.2.1, inp.2.1.1.2.2.2.2)))), inp.2.1.2) :=
    fun isT skRaw _ hspkPk _ _ he =>
      ⟨⟨⟨hSim.1.1.1, authSimFullInv_cons_spk isT skRaw hPa hSim (he.trans hspkPk),
        hSim.1.1.2.2⟩, hSim.1.2⟩, hSim.2.1, hSim.2.2⟩
  intro r hr
  unfold a1gGenSpk2LegC at hr
  rw [letV_eval_eq _ inp.1 rfl, letV_eval_eq _ inp.2.1 rfl,
    letV_eval_eq _ inp.2.2.1 rfl, letV_eval_eq _ inp.2.2.2 rfl, iteC_eval_eq] at hr
  split_ifs at hr
  · unfold a1gGenSpk2C at hr
    rw [letV_eval_eq _ inp.2.1.1 rfl, iteC_eval_eq] at hr
    split_ifs at hr
    · exact (mem_ret_sim hr) ▸ hSim
    · rcases mem_caseOptV hr with hr | ⟨_, hr⟩
      · exact (mem_ret_sim hr) ▸ hSim
      · rw [iteC_eval_eq] at hr
        split_ifs at hr
        · exact (mem_ret_sim hr) ▸ hSim
        · obtain ⟨isT, -, hr⟩ := mem_letV hr
          obtain ⟨skRaw, -, hr⟩ := mem_bindV hr
          obtain ⟨pkRaw, hpk, hr⟩ := mem_bindV hr
          rw [show simulateQ (primElimL sigAndDdhSpec P) _ = _ from queryPrimC_primElimL P (C := sigAndDdhOracle) _ _ _,
            support_pure, Set.mem_singleton_iff] at hpk
          subst hpk
          obtain ⟨_, -, hr⟩ := mem_letV hr
          obtain ⟨spkPk, hspkPk, hr⟩ := mem_letV hr
          iterate 4 obtain ⟨_, -, hr⟩ := mem_bindV hr
          rw [mem_ret_sim hr]
          exact hFinish isT skRaw spkPk (by
            cases isT
            all_goals
              simpa only [pa2V, PTag.dec, PTag.enc, primVal, Expr.eval, v_eval_cons,
                v_zero_eval, Bool.false_eq_true, ↓reduceIte] using hspkPk) _ _ rfl
  · obtain ⟨r0, hr0, hr⟩ := mem_bindV hr
    rw [mem_ret_sim hr]
    rw [liftGdhComp_eval, liftGdhToSign_elim] at hr0
    have hr0' := mem_support_liftGdhToSign hr0
    unfold fgGenSpk2C at hr0'
    rw [letV_eval_eq _ inp.2.1.1 rfl, iteC_eval_eq] at hr0'
    split_ifs at hr0'
    · exact (mem_ret_sim hr0') ▸ hSim
    · rcases mem_caseOptV hr0' with hr0' | ⟨_, hr0'⟩
      · exact (mem_ret_sim hr0') ▸ hSim
      · obtain ⟨isT, -, hr0'⟩ := mem_letV hr0'
        obtain ⟨skRaw, -, hr0'⟩ := mem_bindV hr0'
        obtain ⟨pkRaw, hpk, hr0'⟩ := mem_bindV hr0'
        rw [queryPrimC_gdh_elim, support_pure, Set.mem_singleton_iff] at hpk
        subst hpk
        obtain ⟨_, -, hr0'⟩ := mem_letV hr0'
        obtain ⟨spkPk, hspkPk, hr0'⟩ := mem_letV hr0'
        iterate 6 obtain ⟨_, -, hr0'⟩ := mem_bindV hr0'
        rw [mem_ret_sim hr0']
        dsimp only [fsUpd, stUpd, fsBase, fsL, fsRootL, fsPows, stPrin, stSpks, stOpks, sbMk,
          Expr.eval, v_eval_cons, v_zero_eval]
        exact hFinish isT skRaw spkPk (by
          cases isT
          all_goals
            simpa only [pa2V, PTag.dec, PTag.enc, primVal, Expr.eval, v_eval_cons,
              v_zero_eval, Bool.false_eq_true, ↓reduceIte] using hspkPk) _ _ rfl

private theorem genOpkLeg_pres (P : Primitives) (F : AuthKindFuels)
    (inp : (Ty.prod fgSimTy (.prod .nat (.prod .nat .nat))).denote)
    (hSim : AuthSimFullInv P inp.1) :
    ∀ r ∈ support (simulateQ (primElimL gapDhOracleSpec P)
        ((fgGenOpkLegC F).eval (.cons inp .nil))),
      AuthSimFullInv P r.2 := by
  intro r hr
  unfold fgGenOpkLegC onBaseF genOpkB at hr
  rw [letV_eval_eq _ inp.1 rfl, letV_eval_eq _ inp.2 rfl, bindV_eval_eq,
    simulateQ_bind, Comp.eval_liftChal, embedPrim_elim, mem_support_bind_iff] at hr
  obtain ⟨r0, hr0, hr⟩ := hr
  have hr0' := mem_support_embedPrim hr0
  rw [mem_ret_sim hr]
  rw [letV_eval_eq _ inp.1.1 rfl, iteC_eval_eq] at hr0'
  split_ifs at hr0'
  · exact (mem_ret_sim hr0') ▸ hSim
  · obtain ⟨sk, -, hr0'⟩ := mem_bindV hr0'
    obtain ⟨pk, hpk, hr0'⟩ := mem_bindV hr0'
    rw [queryPrim_primElim0, support_pure, Set.mem_singleton_iff] at hpk
    subst hpk
    rw [mem_ret_sim hr0']
    exact ⟨⟨⟨hSim.1.1.1, hSim.1.1.2.1, fun kv hkv =>
      (List.mem_cons.mp hkv).elim (fun h => h ▸ ⟨sk, rfl⟩) (hSim.1.1.2.2 kv)⟩, hSim.1.2⟩,
      hSim.2.1, hSim.2.2⟩

private theorem registerLeg_pres (P : Primitives)
    (inp : (Ty.prod fgSimTy (B 32)).denote) (hSim : AuthSimFullInv P inp.1) :
    ∀ r ∈ support (simulateQ (primElimL gapDhOracleSpec P)
        (fgRegisterLegC.eval (.cons inp .nil))),
      AuthSimFullInv P r.2 := by
  intro r hr
  unfold fgRegisterLegC fgRegisterC at hr
  rw [letV_eval_eq _ inp.1 rfl, letV_eval_eq _ inp.2 rfl, iteC_eval_eq] at hr
  split_ifs at hr
  · exact (mem_ret_sim hr) ▸ hSim
  · obtain ⟨pk, hpk, hr⟩ := mem_bindV hr
    obtain ⟨w, hw, hr⟩ := mem_bindV hr
    rw [queryPrimC_gdh_elim, support_pure, Set.mem_singleton_iff] at hpk
    rw [queryPrimC_gdh_elim, support_pure, Set.mem_singleton_iff] at hw
    rw [mem_ret_sim hr]
    simp only [AuthSimFullInv, AuthSimBaseInv, AuthBaseStInv, Expr.eval, v_eval_cons, v_zero_eval]
    refine ⟨⟨hSim.1.1, fun wp hwp => (List.mem_cons.mp hwp).elim (fun h => ?_) (hSim.1.2 wp)⟩,
      hSim.2.1, hSim.2.2⟩
    subst h
    simp only [v_zero_eval] at hpk hw ⊢
    rw [hw, hpk]
    exact ⟨inp.2, rfl⟩

private theorem authBaseStInv_consumeOpk {P : Primitives} {st : authStateTy.denote}
    (hSt : AuthBaseStInv P st) (K : ℕ)
    (p : (Ty.prod (.prod .nat (.prod .nat .nat)) (.prod (B 32) (.prod (B 32) .bool))).denote →
      Bool) :
    ∀ kv ∈ (st.2.2.2.2.1.take K).map fun e => if p e then (e.1, (e.2.1, (e.2.2.1, true))) else e,
      ∃ sk, kv.2.2.1 = P.x25519Base sk := by
  intro kv hkv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hkv
  obtain ⟨sk, hsk⟩ := hSt.2.2 x (List.mem_of_mem_take hx)
  split_ifs
  · exact ⟨sk, hsk⟩
  · exact ⟨sk, hsk⟩

/-- Transfer `AuthSimFullInv P` across a `sim'` matching `sim` on its four invariant fields
(`base`, `fgL`, `rootL`, `pows`). -/
theorem authSimFullInv_of_eq_fields {P : Primitives} {sim' sim : fgSimTy.denote}
    (hSim : AuthSimFullInv P sim)
    (h1 : sim'.1 = sim.1) (h2 : sim'.2.1 = sim.2.1)
    (h3 : sim'.2.2.1 = sim.2.2.1) (h4 : sim'.2.2.2.2.2.2 = sim.2.2.2.2.2.2) :
    AuthSimFullInv P sim' :=
  ⟨⟨h1 ▸ hSim.1.1, h4 ▸ hSim.1.2⟩, h2 ▸ hSim.2.1, h3 ▸ hSim.2.2⟩

/-- Receive-leg state update expression consuming the matching OPK entry when `opk = true`
and recording `(kjo, kc.2)` in `usedO`/`usedN` and `kyb`. -/
abbrev recvStUpdE (F : AuthKindFuels) (opk : Bool) {Γk Δ : List (Ty pqSig)}
    (stE : Expr pqxdhOps Δ authStateTy)
    (kjo : Var Γk (.prod .nat (.prod .nat .nat))) [Ext Γk Δ]
    (kcE : Expr pqxdhOps Δ (.prod .bool (.list (.prod .nat (.prod U32 (.prod U32 (B 32))))))) :
    Expr pqxdhOps Δ authStateTy :=
  if opk then
    stUpd stE
      (opks := eMap F.K_on (stOpks stE) fun e =>
        .ite (nat3Eq (.fst (v e)) (v kjo))
          (.pair (.fst (v e)) (oeUpd (.snd (v e)) (consumed := .litBool true))) (v e))
      (usedO := .listCons (v kjo) (stUsedO stE)) (kyb := .snd kcE)
  else
    stUpd stE (usedN := .listCons (v kjo) (stUsedN stE)) (kyb := .snd kcE)

/-- Preserve `AuthBaseStInv P` across `recvStUpdE`. -/
theorem authBaseStInv_recvUpd {P : Primitives} (F : AuthKindFuels) (opk : Bool)
    {Γk Δ : List (Ty pqSig)} {stE : Expr pqxdhOps Δ authStateTy}
    {kjo : Var Γk (.prod .nat (.prod .nat .nat))} [Ext Γk Δ]
    {kcE : Expr pqxdhOps Δ (.prod .bool (.list (.prod .nat (.prod U32 (.prod U32 (B 32))))))}
    {ρ : Env Δ} (hSt : AuthBaseStInv P (stE.eval ρ)) :
    AuthBaseStInv P ((recvStUpdE F opk stE kjo kcE).eval ρ) := by
  cases opk
  · exact hSt
  · exact ⟨hSt.1, hSt.2.1, authBaseStInv_consumeOpk hSt F.K_on _⟩

abbrev AuthSpecC := _root_.SignalPqxdh.Costed.sigAndDdhOracle.spec

private theorem mem_sim_liftCs1C {P : Primitives} {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    {c : Comp pqxdhOps pqSigAndDdhIface [a] out}
    {argE : Expr pqAtomicOps Γ (embedTy a)} {ρ : Env Γ} {w : (embedTy out).denote}
    (hw : w ∈ support (simulateQ (primElimL AuthSpecC P) ((liftCs1 c argE).eval ρ))) :
    ∃ rL ∈ support (simulateQ (primElimL sigAndDdhSpec P)
        (c.eval (.cons (projVal a (argE.eval ρ)) .nil))),
      embedVal out rL = w := by
  have hw' : w ∈ support (simulateQ (primElimL sigAndDdhSpec P) ((liftCs1 c argE).eval ρ)) := hw
  rw [liftCs1_eval, simulateQ_map, mem_support_map_iff'] at hw'
  exact hw'

private theorem mem_sim_liftGdh1C {P : Primitives} {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    {c : Comp pqxdhOps pqGapDhIface [a] out}
    {argE : Expr pqAtomicOps Γ (embedTy a)} {ρ : Env Γ} {w : (embedTy out).denote}
    (hw : w ∈ support (simulateQ (primElimL AuthSpecC P) ((liftGdh1 c argE).eval ρ))) :
    ∃ rL ∈ support (simulateQ (primElimL gapDhOracleSpec P)
        (c.eval (.cons (projVal a (argE.eval ρ)) .nil))),
      embedVal out rL = w := by
  have hw' : w ∈ support (simulateQ (primElimL sigAndDdhSpec P) ((liftGdh1 c argE).eval ρ)) := hw
  rw [liftGdh1_eval, simulateQ_map, liftGdhToSign_elim, mem_support_map_iff'] at hw'
  obtain ⟨rL, hrL, hEq⟩ := hw'
  exact ⟨rL, mem_support_liftGdhToSign hrL, hEq⟩

theorem rel_sim_liftGdh1C {P : Primitives} {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    {c₁ c₂ : Comp pqxdhOps pqGapDhIface [a] out}
    (argE : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ)
    (h : AuthCoinDropRel
      (simulateQ (primElimL gapDhOracleSpec P)
        (c₁.eval (.cons (projVal a (argE.eval ρ)) .nil)))
      (simulateQ (primElimL gapDhOracleSpec P)
        (c₂.eval (.cons (projVal a (argE.eval ρ)) .nil)))) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P) ((liftGdh1 c₁ argE).eval ρ))
      (simulateQ (primElimL AuthSpecC P) ((liftGdh1 c₂ argE).eval ρ)) := by
  change AuthCoinDropRel
    (simulateQ (primElimL sigAndDdhSpec P) ((liftGdh1 c₁ argE).eval ρ))
    (simulateQ (primElimL sigAndDdhSpec P) ((liftGdh1 c₂ argE).eval ρ))
  rw [liftGdh1_eval, liftGdh1_eval, simulateQ_map, simulateQ_map,
    liftGdhToSign_elim, liftGdhToSign_elim]
  exact (liftGdhToSign_coinDropRel h).map _

theorem mem_mapCompC {a out : Ty pqSig}
    (c : Comp pqxdhOps pqSigAndDdhIface [a] out)
    {x : (embedTy a).denote} {w : (embedTy out).denote}
    (hw : w ∈ support ((mapComp tlAuthSigDdh c).eval (.cons x .nil))) :
    ∃ rL ∈ support (c.eval (.cons (projVal a x) .nil)), embedVal out rL = w := by
  have hw' : w ∈ support (embedVal out <$> c.eval (.cons (projVal a x) .nil)) := by
    have hEq := mapComp_eval tlAuthSigDdh c
      (comp_queries_zero_of_zero (fun _ => rfl) c) (.cons (projVal a x) .nil)
    have hEnv : embedEnv (.cons (projVal a x) .nil) = (.cons x .nil : Env [embedTy a]) := by
      dsimp only [embedEnv]; rw [embedVal_projVal]
    rw [hEnv] at hEq
    exact hEq ▸ hw
  rwa [mem_support_map_iff'] at hw'

/-! ### `fsRootL` 32-byte scrubbing homomorphism and context congruence helpers -/

private theorem list_take_map {α β : Type} (f : α → β) :
    ∀ (n : ℕ) (l : List α), (l.map f).take n = (l.take n).map f
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: xs => congrArg (f x :: ·) (list_take_map f n xs)

/-- Pointwise congruence for `OracleComp` bind. -/
theorem bind_congr_eq {ι : Type} {S : OracleSpec ι} {α β : Type}
    {c₁ c₂ : OracleComp S α} {k₁ k₂ : α → OracleComp S β}
    (hc : c₁ = c₂) (hk : ∀ a, k₁ a = k₂ a) :
    (c₁ >>= k₁) = (c₂ >>= k₂) :=
  hc ▸ congrArg (c₂ >>= ·) (funext hk)

private theorem map_bind_congr_raw {ι : Type} {S : OracleSpec ι} {α β γ : Type} (f : β → γ)
    {c₁ c₂ : OracleComp S α} {k₁ : α → OracleComp S γ} {k₂ : α → OracleComp S β}
    (hc : c₁ = c₂) (hk : ∀ a, k₁ a = f <$> k₂ a) :
    (c₁ >>= k₁) = f <$> (c₂ >>= k₂) := by
  subst hc
  rw [map_eq_bind_pure_comp, bind_assoc]
  exact congrArg (c₁ >>= ·) (funext fun a => by rw [hk a, map_eq_bind_pure_comp])

/-- Naturality of `liftGdhToSign` with respect to `Functor.map`. -/
private theorem liftGdhToSign_map {α β : Type} (f : α → β)
    (m : OracleComp (PrimBaseSpec + gapDhOracleSpec) α) :
    liftGdhToSign (f <$> m) = f <$> liftGdhToSign m := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp, liftGdhToSign_bind]
  rfl

/-- Direct evaluation rule for `letV` without an explicit value equality argument. -/
theorem letV_eval {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₀ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig}
    (e : Expr pqxdhOps Γ₀ τ₁)
    (k : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₀) τ₂) (ρ : Env Γ₀) :
    (letV e k).eval ρ = (k .zero).eval (.cons (e.eval ρ) ρ) := by
  dsimp only [letV, Comp.letC, Comp.eval]
  exact pure_bind _ _

private theorem liftGdh0_eval {out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [] out) (ρ : Env Γ) :
    (liftGdh0 c).eval ρ = embedVal out <$> liftGdhToSign (c.eval .nil) :=
  ((compRename_eval (mapComp tlAuthSigDdh (liftGdhComp c)) AuthGapDhK.wk0 (embedEnv .nil) ρ
    (fun {_} vr => nomatch vr)).trans
    (mapComp_eval tlAuthSigDdh (liftGdhComp c)
      (comp_queries_zero_of_zero (fun _ => rfl) _) .nil)).trans
    (congrArg (embedVal out <$> ·) (liftGdhComp_eval c .nil))

private theorem caseSumV_eval_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₀ : List (Ty pqSig)} {τ₁ τ₂ τ₃ : Ty pqSig}
    (s : Expr pqxdhOps Γ₀ (.sum τ₁ τ₂))
    (kl : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₀) τ₃)
    (kr : Var (τ₂ :: Γ₀) τ₂ → Comp pqxdhOps I (τ₂ :: Γ₀) τ₃) (ρ : Env Γ₀) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseSumV s kl kr).eval ρ =
      match s.eval ρ with
      | Sum.inl a => (kl .zero).eval (.cons a ρ)
      | Sum.inr b => (kr .zero).eval (.cons b ρ) := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseSumV, Comp.caseSumC, Comp.eval]
  cases s.eval ρ <;> rfl

private theorem isCanonical_false_of_len_ne_32 {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {dh : Bytes} (hne : dh.length ≠ 32) :
    P.isCanonical dh = false := by
  rw [hP.isCanonical_eq_isCanonicalRef]
  unfold _root_.SignalPqxdh.isCanonicalRef
  simp [hne]

theorem isCanonical_len_32 {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {dh : Bytes} (hc : P.isCanonical dh = true) :
    dh.length = 32 := by
  by_contra hne
  rw [isCanonical_false_of_len_ne_32 hP hne] at hc
  cases hc

theorem scrubRootEntry_of_32 {e : rootEntryTy.denote}
    (hrk : e.1.length = 32) (hp : posIs32 e.2.1 = true) :
    scrubRootEntry e = e := by
  simp [scrubRootEntry, hrk, hp]

theorem scrubRootEntry_snd_snd (e : rootEntryTy.denote) :
    (scrubRootEntry e).2.2 = e.2.2 := by
  unfold scrubRootEntry
  split_ifs <;> rfl

theorem projVal_scrubSimAtom (simA : (embedTy fgSimTy).denote) :
    projVal fgSimTy (scrubSimAtom simA) = scrubSim (projVal fgSimTy simA) :=
  projVal_embedVal fgSimTy _

theorem scrubSimAtom_embedVal (sim : fgSimTy.denote) :
    scrubSimAtom (embedVal fgSimTy sim) = embedVal fgSimTy (scrubSim sim) := by
  unfold scrubSimAtom
  rw [projVal_embedVal]

theorem scrubSim_fst (s : fgSimTy.denote) : (scrubSim s).1 = s.1 := rfl
theorem scrubSim_snd_fst (s : fgSimTy.denote) : (scrubSim s).2.1 = s.2.1 := rfl
theorem scrubSim_snd_snd_fst (s : fgSimTy.denote) :
    (scrubSim s).2.2.1 = s.2.2.1.map scrubRootEntry := rfl
theorem scrubSim_snd_snd_snd (s : fgSimTy.denote) : (scrubSim s).2.2.2 = s.2.2.2 := rfl
theorem scrubSim_mk (s : fgSimTy.denote) :
    scrubSim s = (s.1, (s.2.1, (s.2.2.1.map scrubRootEntry, s.2.2.2))) := rfl
theorem scrubSim_emptySimE (secb : Bool) :
    scrubSim ((emptySimE (.litBool secb)).eval (.nil : Env [])) =
      (emptySimE (.litBool secb)).eval (.nil : Env []) := rfl
theorem authSimBaseInv_scrubSim {P : Primitives} {sim : fgSimTy.denote}
    (h : AuthSimBaseInv P sim) : AuthSimBaseInv P (scrubSim sim) := h

attribute [local irreducible] scrubSimAtom scrubSim

section CeScrubAuto

private theorem ckx_step_wk {Γ Δ : List (Ty pqSig)} {σ τ : Ty pqSig} [h : Ext Γ Δ] (x : Var Γ τ) :
    (Ext.step (σ := σ) (Γ := Γ) (Δ := Δ)).wk x = .succ (h.wk x) := rfl

/-- `Env.get` on `.succ` drops the head binding. -/
theorem ckx_get_succ {Sg : Sig} {Γ : List (Ty Sg)} {σ τ : Ty Sg} (x : Var Γ τ) (a : σ.denote)
    (env : Env Γ) : Env.get (.cons a env) (.succ x) = Env.get env x := by simp [Env.get]

private theorem ckx_refl_wk {Γ : List (Ty pqSig)} {τ : Ty pqSig} (x : Var Γ τ) :
    (Ext.refl (Γ := Γ)).wk x = x := rfl

/-- `Env.get` on `.zero` returns the head binding. -/
theorem ckx_get_zero {Sg : Sig} {Γ : List (Ty Sg)} {σ : Ty Sg} (a : σ.denote) (env : Env Γ) :
    Env.get (.cons a env) .zero = a := by simp [Env.get]

/-- Variable renaming collapsing `[a, a]` onto the head variable of `a :: Γ`. -/
@[expose] def renDup {Sg : Sig} {a : Ty Sg} {Γ : List (Ty Sg)} :
    ∀ {τ}, Var [a, a] τ → Var (a :: Γ) τ
  | _, .zero => .zero
  | _, .succ .zero => .zero

/-- Variable renaming collapsing `[a, b, a]` onto `.zero` and `vb` in `a :: Γ`. -/
@[expose] def renPairDup {Sg : Sig} {a b : Ty Sg} {Γ : List (Ty Sg)} (vb : Var Γ b) :
    ∀ {τ}, Var [a, b, a] τ → Var (a :: Γ) τ
  | _, .zero => .zero
  | _, .succ .zero => .succ vb
  | _, .succ (.succ .zero) => .zero

/-- Cross-context evaluation congruence dropping the tail environment when a computation depends
only on the head variable (matching a canonical `[a, a]` template via `renDup`). -/
theorem comp_eval_drop_tail {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι}
    {I : Iface Sg T} {a t : Ty Sg} {Γ : List (Ty Sg)}
    {c₁ : Comp O I (a :: Γ) t} {c₂ : Comp O I [a, a] t}
    (h : compRename renDup c₂ = c₁) (x : a.denote) (ρ : Env Γ) :
    c₁.eval (.cons x ρ) = c₂.eval (.cons x (.cons x .nil)) := by
  rw [← h]
  exact compRename_eval c₂ renDup (.cons x (.cons x .nil)) (.cons x ρ)
    (fun {_} v => by
      cases v with
      | zero => rfl
      | succ w =>
        cases w with
        | zero => rfl
        | succ u => nomatch u)

/-- Cross-context evaluation congruence dropping the tail environment when a computation depends
only on the head variable and one extra variable `vb` (matching a `[a, b, a]` template). -/
theorem comp_eval_drop_tail2 {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι}
    {I : Iface Sg T} {a b t : Ty Sg} {Γ : List (Ty Sg)}
    (vb : Var Γ b) {c₁ : Comp O I (a :: Γ) t} {c₂ : Comp O I [a, b, a] t}
    (h : compRename (renPairDup vb) c₂ = c₁) (x : a.denote) (ρ : Env Γ) :
    c₁.eval (.cons x ρ) = c₂.eval (.cons x (.cons (ρ.get vb) (.cons x .nil))) := by
  rw [← h]
  exact compRename_eval c₂ (renPairDup vb) (.cons x (.cons (ρ.get vb) (.cons x .nil))) (.cons x ρ)
    (fun {_} v => by
      cases v with
      | zero => rfl
      | succ w =>
        cases w with
        | zero => rfl
        | succ u =>
          cases u with
          | zero => rfl
          | succ z => nomatch z)

/-- Cross-context evaluation congruence for `eAny`. -/
theorem eAny_eval_congr {K : ℕ} {τ : Ty pqSig} {Γ₁ Γ₂ : List (Ty pqSig)}
    {l₁ : Expr pqxdhOps Γ₁ (.list τ)} {l₂ : Expr pqxdhOps Γ₂ (.list τ)}
    {p₁ : Var (τ :: Γ₁) τ → Expr pqxdhOps (τ :: Γ₁) .bool}
    {p₂ : Var (τ :: Γ₂) τ → Expr pqxdhOps (τ :: Γ₂) .bool}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hl : l₁.eval ρ₁ = l₂.eval ρ₂)
    (hp : ∀ x, (p₁ .zero).eval (.cons x ρ₁) = (p₂ .zero).eval (.cons x ρ₂)) :
    (eAny K l₁ p₁).eval ρ₁ = (eAny K l₂ p₂).eval ρ₂ := by
  dsimp only [eAny, Expr.anyBounded, Expr.eval]
  rw [hl, funext hp]

/-- Cross-context evaluation congruence for `eFind`. -/
theorem eFind_eval_congr {K : ℕ} {τ : Ty pqSig} {Γ₁ Γ₂ : List (Ty pqSig)}
    {l₁ : Expr pqxdhOps Γ₁ (.list τ)} {l₂ : Expr pqxdhOps Γ₂ (.list τ)}
    {p₁ : Var (τ :: Γ₁) τ → Expr pqxdhOps (τ :: Γ₁) .bool}
    {p₂ : Var (τ :: Γ₂) τ → Expr pqxdhOps (τ :: Γ₂) .bool}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hl : l₁.eval ρ₁ = l₂.eval ρ₂)
    (hp : ∀ x, (p₁ .zero).eval (.cons x ρ₁) = (p₂ .zero).eval (.cons x ρ₂)) :
    (eFind K l₁ p₁).eval ρ₁ = (eFind K l₂ p₂).eval ρ₂ := by
  dsimp only [eFind, Expr.findBounded, Expr.eval]
  rw [hl, funext hp]

private theorem ddhEqC_eval_congr {Δ₁ Δ₂ : List (Ty pqSig)}
    {a₁ b₁ : Expr pqxdhOps Δ₁ fgPosTy} {a₂ b₂ : Expr pqxdhOps Δ₂ fgPosTy}
    {ρ₁ : Env Δ₁} {ρ₂ : Env Δ₂}
    (ha : a₁.eval ρ₁ = a₂.eval ρ₂) (hb : b₁.eval ρ₁ = b₂.eval ρ₂) :
    (ddhEqC a₁ b₁).eval ρ₁ = (ddhEqC a₂ b₂).eval ρ₂ := by
  have h1 : ∀ {Δ : List (Ty pqSig)} (a b : Expr pqxdhOps Δ fgPosTy) (ρ : Env Δ),
      (ddhEqC a b).eval ρ = (ddhEqC (.fst (.var .zero)) (.snd (.var .zero))).eval
        (.cons (a.eval ρ, b.eval ρ) .nil) := by
    intro Δ a b ρ
    unfold ddhEqC
    rw [letV_eval, letV_eval]
    refine comp_eval_drop_tail ?_ _ _
    rfl
  rw [h1 a₁ b₁ ρ₁, h1 a₂ b₂ ρ₂, ha, hb]

end CeScrubAuto

private theorem oracleComp_bind_congr_supp {ι : Type} {S : OracleSpec.{0, 0} ι} {α β : Type}
    (m : OracleComp S α) {k₁ k₂ : α → OracleComp S β}
    (h : ∀ a ∈ support m, k₁ a = k₂ a) : (m >>= k₁) = (m >>= k₂) := by
  induction m using OracleComp.inductionOn with
  | pure a => simp [h a (by simp)]
  | query_bind q mx ih =>
    simp only [bind_assoc]
    refine congrArg _ (funext fun u => ih u fun a ha => h a ?_)
    rw [mem_support_bind_iff]
    exact ⟨u, mem_support_query q u, ha⟩

private theorem sim_map_bind_eq {ι₁ ι₂ : Type} {S₁ : OracleSpec.{0} ι₁} {S₂ : OracleSpec.{0, 0} ι₂}
    {φ : QueryImpl S₁ (OracleComp S₂)} {α β γ : Type} (f : β → γ)
    {c₁ c₂ : OracleComp S₁ α} {k₁ : α → OracleComp S₁ γ} {k₂ : α → OracleComp S₁ β}
    (hc : simulateQ φ c₁ = simulateQ φ c₂)
    (hk : ∀ a ∈ support (simulateQ φ c₂), simulateQ φ (k₁ a) = f <$> simulateQ φ (k₂ a)) :
    simulateQ φ (c₁ >>= k₁) = f <$> simulateQ φ (c₂ >>= k₂) := by
  rw [simulateQ_bind, simulateQ_bind, hc, map_eq_bind_pure_comp, bind_assoc]
  exact oracleComp_bind_congr_supp (simulateQ φ c₂) fun a ha => by
    rw [hk a ha, map_eq_bind_pure_comp]

private theorem sim_map_bind_map {ι₁ ι₂ : Type} {S₁ : OracleSpec.{0} ι₁} {S₂ : OracleSpec.{0, 0} ι₂}
    {φ : QueryImpl S₁ (OracleComp S₂)} {α₁ α₂ β γ : Type} (g : α₂ → α₁) (f : β → γ)
    {c₁ : OracleComp S₁ α₁} {c₂ : OracleComp S₁ α₂}
    {k₁ : α₁ → OracleComp S₁ γ} {k₂ : α₂ → OracleComp S₁ β}
    (hc : simulateQ φ c₁ = g <$> simulateQ φ c₂)
    (hk : ∀ a ∈ support (simulateQ φ c₂), simulateQ φ (k₁ (g a)) = f <$> simulateQ φ (k₂ a)) :
    simulateQ φ (c₁ >>= k₁) = f <$> simulateQ φ (c₂ >>= k₂) := by
  rw [simulateQ_bind, simulateQ_bind, hc, map_eq_bind_pure_comp, map_eq_bind_pure_comp,
    bind_assoc, bind_assoc]
  exact oracleComp_bind_congr_supp (simulateQ φ c₂) fun a ha => by
    change simulateQ φ (k₁ (g a)) = _
    rw [hk a ha, map_eq_bind_pure_comp]

private theorem findML_map_opt {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
    (p : β → m Bool) (g : α → β) :
    ∀ l : List α,
      _root_.ReductionDsl.findML p (l.map g) =
        Option.map g <$> _root_.ReductionDsl.findML (fun x => p (g x)) l
  | [] => by simp [_root_.ReductionDsl.findML]
  | x :: xs => by
    simp only [List.map_cons, _root_.ReductionDsl.findML, findML_map_opt p g xs,
      map_eq_bind_pure_comp, bind_assoc, Function.comp_def]
    refine congrArg (p (g x) >>= ·) (funext fun b => ?_)
    cases b <;> simp

private theorem findML_congr_mem {m : Type → Type} [Monad m] {α : Type}
    {p₁ p₂ : α → m Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p₁ x = p₂ x) →
      _root_.ReductionDsl.findML p₁ l = _root_.ReductionDsl.findML p₂ l
  | [], _ => rfl
  | x :: xs, h => by
    simp only [_root_.ReductionDsl.findML, h x List.mem_cons_self]
    refine congrArg (p₂ x >>= ·) (funext fun b => ?_)
    cases b
    · exact findML_congr_mem fun y hy => h y (List.mem_cons_of_mem x hy)
    · rfl

private theorem findML_false {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    {p : α → m Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = pure false) →
      _root_.ReductionDsl.findML p l = pure none
  | [], _ => rfl
  | x :: xs, h => by
    simp only [_root_.ReductionDsl.findML, h x List.mem_cons_self, pure_bind]
    exact findML_false fun y hy => h y (List.mem_cons_of_mem x hy)

private theorem mem_support_findML_some {ι : Type} {S : OracleSpec ι} {α : Type}
    {p : α → OracleComp S Bool} :
    ∀ {l : List α} {a : α},
      some a ∈ support (_root_.ReductionDsl.findML p l) → a ∈ l
  | [], _, h => by simp [_root_.ReductionDsl.findML] at h
  | x :: xs, a, h => by
    simp only [_root_.ReductionDsl.findML, mem_support_bind_iff] at h
    obtain ⟨b, _, h⟩ := h
    cases b
    · exact List.mem_cons_of_mem x (mem_support_findML_some h)
    · simp only [↓reduceIte, support_pure, Set.mem_singleton_iff, Option.some.injEq] at h
      exact h ▸ List.mem_cons_self

private theorem raw_sampleDrKey96C_rk_len_32 {Γ₀ : List (Ty pqSig)} (ρ : Env Γ₀)
    {dk : drKeyTy.denote}
    (hdk0 : dk ∈ support ((Comp.sampleDrKey96C (C := gapDhDdhOracle)).eval ρ)) :
    dk.1.length = 32 := by
  simp only [Comp.sampleDrKey96C, Comp.eval, pqChalIface] at hdk0
  have hdk1 := mem_support_simulateQ _ _ hdk0
  simp only [_root_.SignalPqxdh.LegacyCosted.pqSamplers, PSamp.run,
    _root_.SignalPqxdh.sampleDRKey96, _root_.SignalPqxdh.sampleBytes32,
    mem_support_map_iff', mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hdk1
  obtain ⟨_, ⟨_, ⟨w1, _, rfl⟩, _, _, _, _, rfl⟩, rfl⟩ := hdk1
  exact List.length_ofFn

private theorem liftGdh0_sampleDrKey96C_rk_len_32 {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ)
    {dk : (embedTy drKeyTy).denote}
    (hdk : dk ∈ support ((liftGdh0 (Γ := Γ) .sampleDrKey96C).eval ρ)) :
    (projVal drKeyTy dk).1.length = 32 := by
  have hEq := liftGdh0_eval (Γ := Γ) .sampleDrKey96C ρ
  have hdk' : dk ∈ support (embedVal drKeyTy <$>
      liftGdhToSign ((Comp.sampleDrKey96C (C := gapDhDdhOracle)).eval .nil)) :=
    hEq ▸ hdk
  rw [mem_support_map_iff'] at hdk'
  obtain ⟨rL, hrL, rfl⟩ := hdk'
  rw [projVal_embedVal]
  exact raw_sampleDrKey96C_rk_len_32 .nil (mem_support_liftGdhToSign hrL)

/-- Pure primitive elimination for `mkSecretPosC` under `primElimL gapDhOracleSpec P`. -/
theorem mkSecretPosC_primElimL_eval {P : Primitives} {Δ : List (Ty pqSig)}
    (zE : Expr pqxdhOps Δ (B 32)) (ρ : Env Δ) :
    simulateQ (primElimL gapDhOracleSpec P) ((mkSecretPosC zE).eval ρ) =
      pure (Sum.inl (zE.eval ρ, P.isCanonical (zE.eval ρ))) := by
  unfold mkSecretPosC
  rw [letV_eval, bindV_eval_eq, simulateQ_bind, queryPrimC_gdh_elim, pure_bind]
  rfl

theorem twoSideC_supp_posIs32 {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {Δ : List (Ty pqSig)} (qE : Expr pqxdhOps Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.quadTy)
    (ρ : Env Δ) {pos : fgPosTy.denote}
    (hpos : pos ∈ support (simulateQ (primElimL gapDhOracleSpec P) ((twoSideC qE).eval ρ))) :
    posIs32 pos = true := by
  unfold twoSideC at hpos
  rw [letV_eval, iteC_eval_eq] at hpos
  split_ifs at hpos
  · rw [bindV_eval_eq, simulateQ_bind, queryPrimC_gdh_elim, pure_bind,
      mkSecretPosC_primElimL_eval, support_pure, Set.mem_singleton_iff] at hpos
    subst hpos
    dsimp only [posIs32, PTag.dec, PTag.enc, primVal, v_zero_eval]
    exact decide_eq_true (hP.x25519_len _ _)
  · rw [iteC_eval_eq] at hpos
    split_ifs at hpos
    · rw [bindV_eval_eq, simulateQ_bind, queryPrimC_gdh_elim, pure_bind,
        mkSecretPosC_primElimL_eval, support_pure, Set.mem_singleton_iff] at hpos
      subst hpos
      dsimp only [posIs32, PTag.dec, PTag.enc, primVal, v_zero_eval]
      exact decide_eq_true (hP.x25519_len _ _)
    · unfold mkPairPosC at hpos
      obtain ⟨p, -, hpos⟩ := mem_letV hpos
      rw [bindV_eval_eq, simulateQ_bind, queryPrimC_gdh_elim, pure_bind,
        bindV_eval_eq, simulateQ_bind, queryPrimC_gdh_elim, pure_bind] at hpos
      dsimp only [Comp.eval] at hpos
      rw [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hpos
      subst hpos
      rfl

theorem patchWithShadowC_supp_rk32 {P : Primitives} (K_ro : ℕ)
    {Γ₁ Δ : List (Ty pqSig)} (k : Var Γ₁ patchKeyTy) [Ext Γ₁ Δ]
    (fgLE : Expr pqxdhOps Δ (.list fgPatchEntryTy))
    (fgSessE : Expr pqxdhOps Δ (.list seqFgEntryTy))
    (fgCtrE : Expr pqxdhOps Δ .nat) (ρ : Env Δ)
    (hFgL : ∀ e ∈ fgLE.eval ρ, e.2.2.2.2.2.1.length = 32)
    {dr : (Ty.prod drKeyTy
      (.prod (.list fgPatchEntryTy) (.prod (.list seqFgEntryTy) .nat))).denote}
    (hdr : dr ∈ support (simulateQ (primElimL gapDhOracleSpec P)
      ((patchWithShadowC K_ro k fgLE fgSessE fgCtrE).eval ρ))) :
    dr.1.1.length = 32 ∧ ∀ e ∈ dr.2.1, e.2.2.2.2.2.1.length = 32 := by
  unfold patchWithShadowC at hdr
  obtain ⟨st0, hst0, hdr⟩ := mem_letV hdr
  rw [bindV_eval_eq, simulateQ_bind, mem_support_bind_iff] at hdr
  obtain ⟨fOpt, hfOpt, hdr⟩ := hdr
  rw [caseOptV_eval_eq] at hdr
  dsimp only [Expr.eval, v_zero_eval] at hdr
  cases fOpt with
  | none =>
    simp only at hdr
    rw [bindV_eval_eq, simulateQ_bind, mem_support_bind_iff] at hdr
    obtain ⟨dk, hdk, hdr⟩ := hdr
    have hdkLen := raw_sampleDrKey96C_rk_len_32 _ (mem_support_simulateQ _ _ hdk)
    obtain ⟨newE, hnewE, hdr⟩ := mem_letV hdr
    rw [comp_ret_eval, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hdr
    subst hdr
    have hst01 : st0.1 = fgLE.eval ρ := by rw [hst0]; rfl
    have hnewDk : newE.2.2.2.2.2.1 = dk.1 := by rw [hnewE]; rfl
    refine ⟨hdkLen, fun e he => ?_⟩
    simp only [Expr.eval, v_eval_cons, v_zero_eval, hst01] at he
    rcases List.mem_cons.mp he with rfl | hmem
    · rw [hnewDk]; exact hdkLen
    · exact hFgL e hmem
  | some eFound =>
    simp only at hdr
    simp only [findMV, Comp.findBoundedM, Comp.eval, simulateQ_findML, Expr.eval, v_zero_eval] at hfOpt
    have heMem : eFound ∈ st0.1 :=
      List.mem_of_mem_take (mem_support_findML_some hfOpt)
    rw [comp_ret_eval, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hdr
    subst hdr
    have hst01 : st0.1 = fgLE.eval ρ := by rw [hst0]; rfl
    rw [hst01] at heMem
    exact ⟨hFgL eFound heMem, by dsimp only [Expr.eval, v_eval_cons, v_zero_eval]; rw [hst01]; exact hFgL⟩

private theorem ddhEqC_false_of_ne_32 {P : Primitives} {Δ : List (Ty pqSig)}
    (p1E p2E : Expr pqxdhOps Δ fgPosTy) (ρ : Env Δ)
    (h : (∃ z, p1E.eval ρ = Sum.inl (z, false) ∧ z.length ≠ 32 ∧ posIs32 (p2E.eval ρ) = true) ∨
      (∃ z, p2E.eval ρ = Sum.inl (z, false) ∧ z.length ≠ 32 ∧ posIs32 (p1E.eval ρ) = true)) :
    simulateQ (primElimL gapDhOracleSpec P) ((ddhEqC p1E p2E).eval ρ) = pure false := by
  unfold ddhEqC
  rw [letV_eval_eq _ (p1E.eval ρ, p2E.eval ρ) rfl, caseSumV_eval_eq]
  dsimp only [Expr.eval, v_zero_eval]
  rcases h with ⟨z1, h1, hz1ne, hp2⟩ | ⟨z2, h2, hz2ne, hp1⟩
  · rw [h1]
    dsimp only
    rw [caseSumV_eval_eq]
    dsimp only [Expr.eval, v_eval_cons, v_zero_eval]
    rcases h2 : p2E.eval ρ with ⟨z2, c2⟩ | q2
    · have hz2 : z2.length = 32 := by
        rw [h2] at hp2
        simpa [posIs32] using hp2
      dsimp only [Comp.eval, Expr.eval, eval_bytesBeq32, v_eval_cons, v_zero_eval]
      rw [simulateQ_pure]
      exact congrArg pure (beq_false_of_ne fun hEq => hz1ne (hEq ▸ hz2))
    · dsimp only
      rw [iteC_eval_eq]
      rfl
  · rcases h1 : p1E.eval ρ with ⟨z1, c1⟩ | q1
    · have hz1 : z1.length = 32 := by
        rw [h1] at hp1
        simpa [posIs32] using hp1
      dsimp only
      rw [caseSumV_eval_eq]
      dsimp only [Expr.eval, v_eval_cons, v_zero_eval]
      rw [h2]
      dsimp only [Comp.eval, Expr.eval, eval_bytesBeq32, v_eval_cons, v_zero_eval]
      rw [simulateQ_pure]
      exact congrArg pure (beq_false_of_ne fun hEq => hz2ne (hEq.symm ▸ hz1))
    · dsimp only
      rw [caseSumV_eval_eq]
      dsimp only [Expr.eval, v_eval_cons, v_zero_eval]
      rw [h2]
      dsimp only
      rw [iteC_eval_eq]
      rfl

private theorem sim_findMV_eval {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {ι' : Type} {T' : OracleSpec ι'} (φ : QueryImpl T (OracleComp T'))
    (K : ℕ) {Γ₀ : List (Ty pqSig)} {τ : Ty pqSig}
    (lE : Expr pqxdhOps Γ₀ (.list τ))
    (p : Var (τ :: Γ₀) τ → Comp pqxdhOps I (τ :: Γ₀) .bool) (ρ : Env Γ₀) :
    simulateQ φ ((findMV K lE p).eval ρ) =
      _root_.ReductionDsl.findML (fun x => simulateQ φ ((p .zero).eval (.cons x ρ)))
        ((lE.eval ρ).take K) := by
  dsimp only [findMV, Comp.findBoundedM, Comp.eval]
  exact simulateQ_findML φ _ _

private abbrev rootPatchArgTy : Ty pqSig :=
  .prod (B 32) (.prod fgPosTy (.prod (.list rootEntryTy) (.prod (.list seqRootEntryTy) .nat)))

theorem rootPatchWithShadowC_scrub_and_supp {P : Primitives} (K_ro : ℕ)
    {Δ₁ Δ₂ : List (Ty pqSig)}
    (rkE₁ : Expr pqxdhOps Δ₁ (B 32)) (posE₁ : Expr pqxdhOps Δ₁ fgPosTy)
    (rootLE₁ : Expr pqxdhOps Δ₁ (.list rootEntryTy))
    (rootSessE₁ : Expr pqxdhOps Δ₁ (.list seqRootEntryTy))
    (rootCtrE₁ : Expr pqxdhOps Δ₁ .nat) (ρ₁ : Env Δ₁)
    (rkE₂ : Expr pqxdhOps Δ₂ (B 32)) (posE₂ : Expr pqxdhOps Δ₂ fgPosTy)
    (rootLE₂ : Expr pqxdhOps Δ₂ (.list rootEntryTy))
    (rootSessE₂ : Expr pqxdhOps Δ₂ (.list seqRootEntryTy))
    (rootCtrE₂ : Expr pqxdhOps Δ₂ .nat) (ρ₂ : Env Δ₂)
    (hrkEq : rkE₁.eval ρ₁ = rkE₂.eval ρ₂)
    (hposEq : posE₁.eval ρ₁ = posE₂.eval ρ₂)
    (hrootLEq : rootLE₁.eval ρ₁ = (rootLE₂.eval ρ₂).map scrubRootEntry)
    (hsessEq : rootSessE₁.eval ρ₁ = rootSessE₂.eval ρ₂)
    (hctrEq : rootCtrE₁.eval ρ₁ = rootCtrE₂.eval ρ₂)
    (hrk32 : (rkE₂.eval ρ₂).length = 32)
    (hpos32 : posIs32 (posE₂.eval ρ₂) = true)
    (hCanon : ∀ e ∈ rootLE₂.eval ρ₂, ∀ z c, e.2.1 = Sum.inl (z, c) → c = true → z.length = 32)
    (hSess : ∀ se ∈ rootSessE₂.eval ρ₂, se.2.1.length = 32 ∧ posIs32 se.2.2.1 = true) :
    simulateQ (primElimL gapDhOracleSpec P)
        ((rootPatchWithShadowC K_ro rkE₁ posE₁ rootLE₁ rootSessE₁ rootCtrE₁).eval ρ₁) =
      ((fun r => (r.1, (r.2.1.map scrubRootEntry, r.2.2))) <$>
        simulateQ (primElimL gapDhOracleSpec P)
          ((rootPatchWithShadowC K_ro rkE₂ posE₂ rootLE₂ rootSessE₂ rootCtrE₂).eval ρ₂)) ∧
    ∀ rkOut ∈ support (simulateQ (primElimL gapDhOracleSpec P)
        ((rootPatchWithShadowC K_ro rkE₂ posE₂ rootLE₂ rootSessE₂ rootCtrE₂).eval ρ₂)),
      (∀ e ∈ rkOut.2.1, ∀ z c, e.2.1 = Sum.inl (z, c) → c = true → z.length = 32) ∧
      (∀ se ∈ rkOut.2.2.1, se.2.1.length = 32 ∧ posIs32 se.2.2.1 = true) := by
  set rk := rkE₂.eval ρ₂
  set posR := posE₂.eval ρ₂
  set rootL := rootLE₂.eval ρ₂
  set rootSess := rootSessE₂.eval ρ₂
  set rootCtr := rootCtrE₂.eval ρ₂
  set a₁ : rootPatchArgTy.denote := (rk, (posR, (rootL.map scrubRootEntry, (rootSess, rootCtr))))
  set a₂ : rootPatchArgTy.denote := (rk, (posR, (rootL, (rootSess, rootCtr))))
  unfold rootPatchWithShadowC
  rw [letV_eval_eq _ a₁
        (by simp [Expr.eval, hrkEq, hposEq, hrootLEq, hsessEq, hctrEq, rk, posR, rootL, rootSess, rootCtr, a₁]),
      letV_eval_eq _ a₂ rfl]
  let predC (Δ : List (Ty pqSig)) (eV : Var (rootEntryTy :: rootPatchArgTy :: Δ) rootEntryTy) :
      Comp pqxdhOps pqGapDhIface (rootEntryTy :: rootPatchArgTy :: Δ) .bool :=
    .iteC (.boolNot (.bytesBeq (.fst (v (.zero : Var (rootPatchArgTy :: Δ) _))) (reRk (v eV))))
      (.ret (.litBool false))
      (ddhEqC (.fst (.snd (v (.zero : Var (rootPatchArgTy :: Δ) _)))) (rePos (v eV)))
  let pBody : rootEntryTy.denote → OracleComp (PrimBaseSpec + gapDhOracleSpec) Bool :=
    fun e => simulateQ (primElimL gapDhOracleSpec P) ((predC Δ₂ .zero).eval (.cons e (.cons a₂ ρ₂)))
  have hpEq1 : ∀ e,
      simulateQ (primElimL gapDhOracleSpec P) ((predC Δ₁ .zero).eval (.cons e (.cons a₁ ρ₁))) = pBody e :=
    fun e => congrArg (simulateQ (primElimL gapDhOracleSpec P)) (by
      dsimp only [predC]
      rw [iteC_eval_eq, iteC_eval_eq]
      exact ite_congr rfl (fun _ => rfl) (fun _ => ddhEqC_eval_congr rfl rfl))
  have hNeRk : ∀ e' : rootEntryTy.denote, rk ≠ e'.1 → pBody e' = pure false := fun e' hne => by
    dsimp only [pBody, predC]
    rw [iteC_eval_eq]
    split_ifs with hC
    · rfl
    · exact absurd (by
        dsimp only [Expr.eval, eval_bytesBeq32, reRk, v_eval_cons, v_zero_eval, a₂]
        rw [beq_false_of_ne hne]
        rfl) hC
  have hpScrub : ∀ e ∈ rootL.take K_ro, pBody (scrubRootEntry e) = pBody e := by
    intro e heMem
    by_cases h32 : (decide (e.1.length = 32) && posIs32 e.2.1) = true
    · simp only [scrubRootEntry, h32, ↓reduceIte]
    · simp only [Bool.not_eq_true] at h32
      rw [hNeRk _ (by
        unfold scrubRootEntry
        rw [h32]
        intro hEq
        rw [hEq] at hrk32
        simp at hrk32)]
      symm
      by_cases hrkE : e.1.length = 32
      · have hposFalse : posIs32 e.2.1 = false := by
          simp [hrkE] at h32
          exact h32
        dsimp only [pBody, predC]
        rw [iteC_eval_eq]
        split_ifs
        · rfl
        · rcases h2 : e.2.1 with ⟨z2, c2⟩ | q2
          · cases c2 with
            | false =>
              exact ddhEqC_false_of_ne_32 _ _ _ (.inr ⟨z2, h2, by simpa [posIs32, h2] using hposFalse, hpos32⟩)
            | true =>
              exact False.elim ((by simpa [posIs32, h2] using hposFalse : z2.length ≠ 32)
                (hCanon e (List.mem_of_mem_take heMem) z2 true h2 rfl))
          · simp [posIs32, h2] at hposFalse
      · exact hNeRk e fun hEq => hrkE (hEq ▸ hrk32)
  refine ⟨?_, ?_⟩
  · rw [bindV_eval_eq, bindV_eval_eq]
    refine sim_map_bind_map (Option.map scrubRootEntry) _ (by
      rw [sim_findMV_eval, sim_findMV_eval]
      dsimp only [Expr.eval, v_zero_eval, a₁, a₂]
      rw [list_take_map scrubRootEntry K_ro rootL,
        show (fun x => simulateQ (primElimL gapDhOracleSpec P)
            ((predC Δ₁ .zero).eval (.cons x (.cons a₁ ρ₁)))) = pBody from funext hpEq1,
        findML_map_opt pBody scrubRootEntry (rootL.take K_ro), findML_congr_mem hpScrub]) fun fOpt _ => ?_
    cases fOpt with
    | none =>
      rw [caseOptV_eval_eq, caseOptV_eval_eq]
      dsimp only [Option.map, Expr.eval, v_zero_eval]
      rw [bindV_eval_eq, bindV_eval_eq, simulateQ_bind, simulateQ_bind,
        sampleBytes32C_gdh_elim, sampleBytes32C_gdh_elim]
      refine map_bind_congr_raw _ rfl fun rk1 => ?_
      rw [bindV_eval_eq, bindV_eval_eq, simulateQ_bind, simulateQ_bind,
        sampleBytes32C_gdh_elim, sampleBytes32C_gdh_elim]
      refine map_bind_congr_raw _ rfl fun ck1 => ?_
      rw [letV_eval, letV_eval, comp_ret_eval, comp_ret_eval, simulateQ_pure, simulateQ_pure, map_pure]
      dsimp only [Expr.eval, v_eval_cons, v_zero_eval, a₁, a₂]
      rw [List.map_cons, scrubRootEntry_of_32 hrk32 hpos32]
    | some eFound =>
      rw [caseOptV_eval_eq, caseOptV_eval_eq]
      dsimp only [Option.map, Expr.eval, v_zero_eval]
      rw [comp_ret_eval, comp_ret_eval, simulateQ_pure, simulateQ_pure, map_pure]
      dsimp only [Expr.eval, reRk1, reCk, v_eval_cons, v_zero_eval, a₁, a₂]
      rw [show ((scrubRootEntry eFound).2.2.1, (scrubRootEntry eFound).2.2.2) =
          (eFound.2.2.1, eFound.2.2.2) by rw [scrubRootEntry_snd_snd eFound]]
  · intro rkOut hrkOut
    obtain ⟨fOpt, _, hrkOut⟩ := mem_bindV hrkOut
    rcases mem_caseOptV hrkOut with hrkOut | ⟨_, hrkOut⟩
    · obtain ⟨rk1, _, hrkOut⟩ := mem_bindV hrkOut
      obtain ⟨ck1, _, hrkOut⟩ := mem_bindV hrkOut
      obtain ⟨newRE, hnewRE, hrkOut⟩ := mem_letV hrkOut
      rw [mem_ret_sim hrkOut]
      have hnewEq : newRE = (rk, (posR, (rk1, ck1))) := hnewRE
      subst hnewEq
      refine ⟨fun e he => ?_, fun se hse => ?_⟩
      · simp only [Expr.eval, v_eval_cons, v_zero_eval, a₂] at he
        rcases List.mem_cons.mp he with rfl | hmem
        · intro z c hEq _
          simpa [posIs32] using (hEq ▸ hpos32 : posIs32 (Sum.inl (z, c)) = true)
        · exact hCanon e hmem
      · simp only [Expr.eval, v_eval_cons, v_zero_eval, a₂] at hse
        exact (List.mem_cons.mp hse).elim (fun h => h ▸ ⟨hrk32, hpos32⟩) (hSess se)
    · rw [mem_ret_sim hrkOut]
      exact ⟨hCanon, hSess⟩

/-! ### Gap `(ii)`: `fgCoreArm_roRootQueryH` vs `fgCoreArm_roRootQuery` -/

private abbrev rootScanArgTy : Ty pqSig :=
  .prod (.prod (B 32) fgPosTy) (.prod .nat (.list seqRootEntryTy))

private theorem rootSessScanC_none_of_not_both32 {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (K_on : ℕ)
    (rk : Bytes) (dh : Bytes) (minIdx : ℕ) (rootSess : List seqRootEntryTy.denote)
    (hNot32 : (decide (rk.length = 32) && decide (dh.length = 32)) = false)
    (hSess : ∀ se ∈ rootSess, se.2.1.length = 32 ∧ posIs32 se.2.2.1 = true) :
    let scanArg : rootScanArgTy.denote :=
      ((rk, (Sum.inl (dh, P.isCanonical dh) : fgPosTy.denote)), (minIdx, rootSess))
    simulateQ (primElimL gapDhOracleSpec P)
      ((rootSessScanC K_on).eval (.cons scanArg .nil)) =
      pure none := by
  intro scanArg
  unfold rootSessScanC
  rw [letV_eval_eq _ rk rfl,
      letV_eval_eq _ (Sum.inl (dh, P.isCanonical dh) : fgPosTy.denote) rfl,
      letV_eval_eq _ minIdx rfl,
      sim_findMV_eval]
  change _root_.ReductionDsl.findML _ (rootSess.take K_on) = pure none
  refine findML_false fun se hseMem => ?_
  obtain ⟨hseRk, hsePos⟩ := hSess se (List.mem_of_mem_take hseMem)
  let ρse : Env [seqRootEntryTy, .nat, fgPosTy, B 32, rootScanArgTy] :=
    .cons se (.cons minIdx
      (.cons (Sum.inl (dh, P.isCanonical dh) : fgPosTy.denote)
        (.cons rk (.cons scanArg .nil))))
  rw [comp_ite_eval]
  split_ifs
  · exact simulateQ_pure _ false
  · rw [letV_eval_eq _ se.2 rfl, iteC_eval_eq]
    by_cases hrk : rk.length = 32
    · have hdh : dh.length ≠ 32 := by simp [hrk] at hNot32; exact hNot32
      have hCanFalse : P.isCanonical dh = false := isCanonical_false_of_len_ne_32 hP hdh
      split_ifs
      · exact simulateQ_pure _ false
      · exact ddhEqC_false_of_ne_32 _ _ _ (.inl ⟨dh,
          by
            dsimp only [Expr.eval, v_eval_cons, v_zero_eval, ρse]
            rw [hCanFalse], hdh, hsePos⟩)
    · split_ifs with hC
      · exact simulateQ_pure _ false
      · exact absurd (by
          dsimp only [Expr.eval, eval_bytesBeq32, reRk, v_eval_cons, v_zero_eval, ρse]
          rw [beq_false_of_ne fun (hEq : rk = se.2.1) => hrk (hEq ▸ hseRk)]
          rfl) hC

private theorem avlSearchB192C_eval_congr {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ₁ Γ₂ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    {tblE₁ : Expr pqAtomicOps Γ₁ (avlTy (AtomB 192) V)}
    {keyE₁ : Expr pqAtomicOps Γ₁ (AtomB 192)} {ρ₁ : Env Γ₁}
    {tblE₂ : Expr pqAtomicOps Γ₂ (avlTy (AtomB 192) V)}
    {keyE₂ : Expr pqAtomicOps Γ₂ (AtomB 192)} {ρ₂ : Env Γ₂}
    (htbl : tblE₁.eval ρ₁ = tblE₂.eval ρ₂) (hkey : keyE₁.eval ρ₁ = keyE₂.eval ρ₂) :
    (avlSearchB192C (I := I) cap tblE₁ keyE₁).eval ρ₁ =
      (avlSearchB192C (I := I) cap tblE₂ keyE₂).eval ρ₂ := by
  have h1 : ∀ {Γ : List (Ty pqAtomicSig)}
      (tblE : Expr pqAtomicOps Γ (avlTy (AtomB 192) V))
      (keyE : Expr pqAtomicOps Γ (AtomB 192)) (ρ : Env Γ),
      (avlSearchB192C (I := I) cap tblE keyE).eval ρ =
        (avlSearchB192C (I := I) cap (.fst (.var .zero)) (.snd (.var .zero))).eval
          (.cons (tblE.eval ρ, keyE.eval ρ) .nil) := by
    intro Γ tblE keyE ρ
    unfold avlSearchB192C
    rw [comp_bind_eval, comp_bind_eval, comp_ret_eval, comp_ret_eval, pure_bind, pure_bind]
    refine comp_eval_drop_tail ?_ _ _
    rfl
  rw [h1 tblE₁ keyE₁ ρ₁, h1 tblE₂ keyE₂ ρ₂, htbl, hkey]

private theorem avlSearchPair32C_eval_congr {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ₁ Γ₂ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    {tblE₁ : Expr pqAtomicOps Γ₁ (avlTy (.prod (AtomB 32) (AtomB 32)) V)}
    {keyE₁ : Expr pqAtomicOps Γ₁ (.prod (AtomB 32) (AtomB 32))} {ρ₁ : Env Γ₁}
    {tblE₂ : Expr pqAtomicOps Γ₂ (avlTy (.prod (AtomB 32) (AtomB 32)) V)}
    {keyE₂ : Expr pqAtomicOps Γ₂ (.prod (AtomB 32) (AtomB 32))} {ρ₂ : Env Γ₂}
    (htbl : tblE₁.eval ρ₁ = tblE₂.eval ρ₂) (hkey : keyE₁.eval ρ₁ = keyE₂.eval ρ₂) :
    (avlSearchPair32C (I := I) cap tblE₁ keyE₁).eval ρ₁ =
      (avlSearchPair32C (I := I) cap tblE₂ keyE₂).eval ρ₂ := by
  have h1 : ∀ {Γ : List (Ty pqAtomicSig)}
      (tblE : Expr pqAtomicOps Γ (avlTy (.prod (AtomB 32) (AtomB 32)) V))
      (keyE : Expr pqAtomicOps Γ (.prod (AtomB 32) (AtomB 32))) (ρ : Env Γ),
      (avlSearchPair32C (I := I) cap tblE keyE).eval ρ =
        (avlSearchPair32C (I := I) cap (.fst (.var .zero)) (.snd (.var .zero))).eval
          (.cons (tblE.eval ρ, keyE.eval ρ) .nil) := by
    intro Γ tblE keyE ρ
    unfold avlSearchPair32C
    rw [comp_bind_eval, comp_bind_eval, comp_ret_eval, comp_ret_eval, pure_bind, pure_bind]
    refine comp_eval_drop_tail ?_ _ _
    rfl
  rw [h1 tblE₁ keyE₁ ρ₁, h1 tblE₂ keyE₂ ρ₂, htbl, hkey]

private theorem avlInsertAtPathC_eval_congr {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ₁ Γ₂ : List (Ty pqAtomicSig)} {K V : Ty pqAtomicSig}
    {tblE₁ : Expr pqAtomicOps Γ₁ (avlTy K V)}
    {pathE₁ : Expr pqAtomicOps Γ₁ (.list avlPathItemTy)}
    {keyE₁ : Expr pqAtomicOps Γ₁ K} {valE₁ : Expr pqAtomicOps Γ₁ V} {ρ₁ : Env Γ₁}
    {tblE₂ : Expr pqAtomicOps Γ₂ (avlTy K V)}
    {pathE₂ : Expr pqAtomicOps Γ₂ (.list avlPathItemTy)}
    {keyE₂ : Expr pqAtomicOps Γ₂ K} {valE₂ : Expr pqAtomicOps Γ₂ V} {ρ₂ : Env Γ₂}
    (htbl : tblE₁.eval ρ₁ = tblE₂.eval ρ₂) (hpath : pathE₁.eval ρ₁ = pathE₂.eval ρ₂)
    (hkey : keyE₁.eval ρ₁ = keyE₂.eval ρ₂) (hval : valE₁.eval ρ₁ = valE₂.eval ρ₂) :
    (avlInsertAtPathC (I := I) cap tblE₁ pathE₁ keyE₁ valE₁).eval ρ₁ =
      (avlInsertAtPathC (I := I) cap tblE₂ pathE₂ keyE₂ valE₂).eval ρ₂ := by
  have h1 : ∀ {Γ : List (Ty pqAtomicSig)}
      (tblE : Expr pqAtomicOps Γ (avlTy K V)) (pathE : Expr pqAtomicOps Γ (.list avlPathItemTy))
      (keyE : Expr pqAtomicOps Γ K) (valE : Expr pqAtomicOps Γ V) (ρ : Env Γ),
      (avlInsertAtPathC (I := I) cap tblE pathE keyE valE).eval ρ =
        (avlInsertAtPathC (I := I) cap (.fst (.fst (.var .zero))) (.snd (.fst (.var .zero)))
          (.fst (.snd (.var .zero))) (.snd (.snd (.var .zero)))).eval
          (.cons ((tblE.eval ρ, pathE.eval ρ), (keyE.eval ρ, valE.eval ρ)) .nil) := by
    intro Γ tblE pathE keyE valE ρ
    unfold avlInsertAtPathC
    rw [comp_bind_eval, comp_bind_eval, comp_ret_eval, comp_ret_eval, pure_bind, pure_bind]
    refine comp_eval_drop_tail ?_ _ _
    rfl
  rw [h1 tblE₁ pathE₁ keyE₁ valE₁ ρ₁, h1 tblE₂ pathE₂ keyE₂ valE₂ ρ₂, htbl, hpath, hkey, hval]

attribute [local irreducible]
  avlSearchB192C
  avlSearchPair32C
  avlInsertAtPathC

private theorem roRootBoth32E_eval {Δ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Δ (.prod (PB 32) (PB 32))) (ρ' : Env Δ) :
    (roRootBoth32E e).eval ρ' =
      (decide ((e.eval ρ').1.length = 32) && decide ((e.eval ρ').2.length = 32)) := rfl

/-- Honest-path exact equality: whenever `rk` and `dh` both have length `32`,
`fgCoreArm_roRootQueryH` evaluates identically to `fgCoreArm_roRootQuery`. -/
theorem fgCoreArm_roRootQueryH_eval_eq_of_both32 (F : AuthKindFuels)
    {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) (ρ : Env Γ)
    (hrk : (inpE.eval ρ).1.length = 32) (hdh : (inpE.eval ρ).2.length = 32) :
    (fgCoreArm_roRootQueryH F simE sigBE auxE inpE).eval ρ =
      (fgCoreArm_roRootQuery F simE sigBE auxE inpE).eval ρ := by
  have hBoth : (decide ((inpE.eval ρ).1.length = 32) && decide ((inpE.eval ρ).2.length = 32)) = true := by
    simp [hrk, hdh]
  have hTakeRk : (inpE.eval ρ).1.take 32 = (inpE.eval ρ).1 := List.take_of_length_le hrk.le
  have hTakeDh : (inpE.eval ρ).2.take 32 = (inpE.eval ρ).2 := List.take_of_length_le hdh.le
  unfold fgCoreArm_roRootQueryH fgCoreArm_roRootQuery
  rw [comp_bind_eval, comp_bind_eval, comp_ret_eval, pure_bind, pure_bind, comp_bind_eval, comp_bind_eval]
  refine bind_congr_eq ?_ fun posV => ?_
  · rw [comp_ite_eval, roRootBoth32E_eval]
    change (if decide ((inpE.eval ρ).1.length = 32) && decide ((inpE.eval ρ).2.length = 32) then _ else _) = _
    rw [hBoth]
    simp only [↓reduceIte]
    rw [liftGdh1_eval, liftGdh1_eval]
    exact congrArg (fun z => embedVal _ <$> liftGdhToSign ((mkSecretPosC (.var .vz)).eval (.cons z .nil))) hTakeDh
  · rw [comp_bind_eval, comp_bind_eval]
    refine bind_congr_eq rfl fun sr => ?_
    rw [comp_bind_eval, comp_bind_eval]
    refine bind_congr_eq ?_ fun scanOpt => ?_
    · rw [comp_ite_eval, roRootBoth32E_eval]
      change (if decide ((inpE.eval ρ).1.length = 32) && decide ((inpE.eval ρ).2.length = 32) then _ else _) = _
      rw [hBoth]
      simp only [↓reduceIte]
      rw [liftGdh1_eval, liftGdh1_eval]
      refine congrArg (fun z => embedVal _ <$> liftGdhToSign ((rootSessScanC F.K_on).eval (.cons z .nil))) ?_
      change (((inpE.eval ρ).1.take 32, _), _) = (((inpE.eval ρ).1, _), _)
      rw [hTakeRk]
    · rw [comp_caseOpt_eval]; (conv_rhs => rw [comp_caseOpt_eval])
      dsimp only [Expr.eval, Expr.v0]; simp only [ckx_get_zero]
      cases scanOpt with
      | some _ => rfl
      | none =>
        rw [comp_caseOpt_eval]; (conv_rhs => rw [comp_caseOpt_eval])
        dsimp only [Expr.eval, Expr.v1]; simp only [ckx_get_succ, ckx_get_zero]
        cases sr.1 with
        | some _ => rfl
        | none =>
          rw [comp_bind_eval, comp_bind_eval]
          refine bind_congr_eq rfl fun pair64 => ?_
          rw [comp_bind_eval, comp_bind_eval]
          refine bind_congr_eq rfl fun newAvl => ?_
          rw [comp_ret_eval, comp_ret_eval]
          dsimp only [Expr.eval]
          refine congrArg (fun s => (pure (_, ((s, _), _)) :
            OracleComp (PrimBaseSpec + AuthSpecC) fgCoreOutTy.denote)) ?_
          unfold simPrependRootE
          rw [liftExpr2_eval, liftExpr2_eval]
          refine congrArg (embedVal fgSimTy) ?_
          dsimp only [fsUpd, fsBase, fsL, fsRootL, fsRaw, fsLog, fsResp, fsPows, Var.vz, Var.vs, Expr.eval]
          simp only [ckx_get_succ, ckx_get_zero]
          refine Prod.ext rfl (Prod.ext rfl (Prod.ext (congrArg (· :: _) ?_) rfl))
          rw [roRootBoth32E_eval]
          change ((if decide ((inpE.eval ρ).1.length = 32) && decide ((inpE.eval ρ).2.length = 32)
            then (inpE.eval ρ).1.take 32 else []), _) = ((inpE.eval ρ).1, _)
          rw [hBoth]
          simp only [↓reduceIte, hTakeRk]

private theorem liftGdh1_mkSecretPosC_eval {P : Primitives} {Δ : List (Ty pqAtomicSig)}
    (dhE : Expr pqAtomicOps Δ (PB 32)) (ρ' : Env Δ) (dh : Bytes) (hdhE : dhE.eval ρ' = dh) :
    simulateQ (primElimL AuthSpecC P) ((liftGdh1 (mkSecretPosC (.var .vz)) dhE).eval ρ') =
      pure (embedVal fgPosTy (Sum.inl (dh, P.isCanonical dh))) := by
  change simulateQ (primElimL sigAndDdhSpec P) ((liftGdh1 (mkSecretPosC (.var .vz)) dhE).eval ρ') = _
  rw [liftGdh1_eval, simulateQ_map, liftGdhToSign_elim, mkSecretPosC_primElimL_eval]
  have hp : projVal (B 32) (dhE.eval ρ') = dh := hdhE
  simp only [Expr.eval, Env.get, hp, liftGdhToSign]
  rfl

private abbrev CoreArmStep (P : Primitives) {Γ : List (Ty pqAtomicSig)}
    (coreH core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) (ρ₁ ρ₂ : Env Γ) : Prop :=
  AuthCoinDropRel
    (simulateQ (primElimL AuthSpecC P) (coreH.eval ρ₁))
    (scrubCoreOut <$> simulateQ (primElimL AuthSpecC P) (core.eval ρ₂)) ∧
  ∀ r ∈ support (simulateQ (primElimL AuthSpecC P) (core.eval ρ₂)),
    AuthSimFullInv P (projVal fgSimTy r.2.1.1) ∧ AuxRootSess32Inv r.2.2

set_option linter.constructorNameAsVariable false in
private theorem fgCoreArm_roRootQuery_pres {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (F : AuthKindFuels)
    {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) (ρ₂ : Env Γ)
    (hSimInv : AuthSimFullInv P (projVal fgSimTy (simE.eval ρ₂)))
    (hAuxInv : AuxRootSess32Inv (auxE.eval ρ₂)) :
    ∀ r ∈ support (simulateQ (primElimL AuthSpecC P)
        ((fgCoreArm_roRootQuery F simE sigBE auxE inpE).eval ρ₂)),
      AuthSimFullInv P (projVal fgSimTy r.2.1.1) ∧ AuxRootSess32Inv r.2.2 := by
  set simA := simE.eval ρ₂
  set aux := auxE.eval ρ₂
  set inp := inpE.eval ρ₂
  let kpE : Expr pqAtomicOps Γ (.prod (AtomB 32) (AtomB 32)) :=
    .letE inpE (.pair (aop (.pbytesToBytes 32) (.fst .v0)) (aop (.pbytesToBytes 32) (.snd .v0)))
  let tup₂ := (simA, (sigBE.eval ρ₂, (aux, (inp, kpE.eval ρ₂))))
  have ht₂ : (Expr.pair simE (.pair sigBE (.pair auxE (.pair inpE kpE)))).eval ρ₂ = tup₂ := rfl
  intro r hr
  unfold fgCoreArm_roRootQuery at hr
  rw [comp_bind_eval, comp_ret_eval, pure_bind, ht₂, comp_bind_eval, simulateQ_bind,
    liftGdh1_mkSecretPosC_eval _ _ inp.2 rfl, pure_bind] at hr
  have hrRaw := mem_support_simulateQ (primElimL AuthSpecC P) _ hr
  clear hr
  revert r hrRaw
  apply supp_of_compRetInLast_box
  dsimp only [CompRetInLast]
  repeat' first | apply And.intro | intro _
  · rename_i sr scanOpt pair64 newAvl _
    refine ⟨⟨⟨hSimInv.1, hSimInv.2.1, ?_⟩, hAuxInv⟩⟩
    intro e he z c hEq hcTrue
    dsimp only [simPrependRootE, Expr.eval, Expr.v1, Expr.v4, Expr.v5, Env.get,
      auxFgSessE, auxFgCtrE, auxFgRoAvlE, auxFgRootSessE, auxFgRootCtrE, auxRawAvlE,
      fgAuxMkE, tup₂] at he
    rw [liftExpr2_eval, projVal_embedVal] at he
    have hPosProj : projVal fgPosTy (embedVal fgPosTy (Sum.inl (inp.2, P.isCanonical inp.2))) =
        Sum.inl (inp.2, P.isCanonical inp.2) := projVal_embedVal fgPosTy _
    dsimp only [fsUpd, fsRootL, Var.vz, Var.vs, Expr.eval] at he
    simp only [ckx_get_succ, ckx_get_zero] at he
    change e ∈ (inp.1, (projVal fgPosTy _, projVal (.prod (B 32) (B 32)) pair64)) :: _ at he
    rw [hPosProj] at he
    rcases List.mem_cons.mp he with rfl | hmem
    · simp only [Sum.inl.injEq, Prod.mk.injEq] at hEq
      obtain ⟨rfl, hCan⟩ := hEq
      exact isCanonical_len_32 hP (hcTrue ▸ hCan)
    · exact hSimInv.2.2 e hmem z c hEq hcTrue
  · exact ⟨⟨hSimInv, hAuxInv⟩⟩
  · exact ⟨⟨hSimInv, hAuxInv⟩⟩

set_option linter.constructorNameAsVariable false in
private theorem fgCoreArm_roRootQueryH_scrub_and_pres {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (F : AuthKindFuels)
    {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) (ρ₁ ρ₂ : Env Γ)
    (hSimScrub : simE.eval ρ₁ = scrubSimAtom (simE.eval ρ₂))
    (hSigB : sigBE.eval ρ₁ = sigBE.eval ρ₂)
    (hAuxEq : auxE.eval ρ₁ = auxE.eval ρ₂)
    (hInpEq : inpE.eval ρ₁ = inpE.eval ρ₂)
    (hSimInv : AuthSimFullInv P (projVal fgSimTy (simE.eval ρ₂)))
    (hAuxInv : AuxRootSess32Inv (auxE.eval ρ₂)) :
    CoreArmStep P (fgCoreArm_roRootQueryH F simE sigBE auxE inpE)
      (fgCoreArm_roRootQuery F simE sigBE auxE inpE) ρ₁ ρ₂ := by
  set simA := simE.eval ρ₂
  set sigB := sigBE.eval ρ₂
  set aux := auxE.eval ρ₂
  set inp := inpE.eval ρ₂
  let kpE : Expr pqAtomicOps Γ (.prod (AtomB 32) (AtomB 32)) :=
    .letE inpE (.pair (aop (.pbytesToBytes 32) (.fst .v0)) (aop (.pbytesToBytes 32) (.snd .v0)))
  let kp := kpE.eval ρ₂
  have hKpEq : kpE.eval ρ₁ = kp := by
    simp only [kpE, kp, Expr.eval, Expr.v0, Env.get, hInpEq]
    rfl
  let tupTy : Ty pqAtomicSig :=
    .prod (embedTy fgSimTy)
      (.prod .nat (.prod fgAuthShadowAuxTy
        (.prod (.prod (PB 32) (PB 32)) (.prod (AtomB 32) (AtomB 32)))))
  let tup₁ : tupTy.denote := (scrubSimAtom simA, (sigB, (aux, (inp, kp))))
  let tup₂ : tupTy.denote := (simA, (sigB, (aux, (inp, kp))))
  let posR : (embedTy fgPosTy).denote := embedVal fgPosTy (Sum.inl (inp.2, P.isCanonical inp.2))
  let both : Bool := decide (inp.1.length = 32) && decide (inp.2.length = 32)
  let posL : (embedTy fgPosTy).denote :=
    if both then posR else embedVal fgPosTy (Sum.inl ([], false))
  have ht₁ : (Expr.pair simE (.pair sigBE (.pair auxE (.pair inpE kpE)))).eval ρ₁ = tup₁ := by
    dsimp only [Expr.eval, tup₁, simA, sigB, aux, inp]
    rw [hSimScrub, hSigB, hAuxEq, hInpEq, hKpEq]
  have ht₂ : (Expr.pair simE (.pair sigBE (.pair auxE (.pair inpE kpE)))).eval ρ₂ = tup₂ := rfl
  refine ⟨.of_eq ?_, fgCoreArm_roRootQuery_pres hP F simE sigBE auxE inpE ρ₂ hSimInv hAuxInv⟩
  have hRetHit : ∀ {Δ : List (Ty pqAtomicSig)} {ρa ρb : Env Δ}
      {pE : Expr pqAtomicOps Δ (embedTy (.prod (B 32) (B 32)))}
      {sE : Expr pqAtomicOps Δ (embedTy fgSimTy)}
      {bE : Expr pqAtomicOps Δ .nat} {aE : Expr pqAtomicOps Δ fgAuthShadowAuxTy},
      pE.eval ρa = pE.eval ρb → sE.eval ρa = scrubSimAtom (sE.eval ρb) →
      bE.eval ρa = bE.eval ρb → aE.eval ρa = aE.eval ρb →
      simulateQ (primElimL AuthSpecC P)
        ((Comp.ret (I := pqAuthSigAndDdhIface)
          (.pair (aRootKdfAtomicE pE) (.pair (.pair sE bE) aE))).eval ρa) =
      scrubCoreOut <$> simulateQ (primElimL AuthSpecC P)
        ((Comp.ret (I := pqAuthSigAndDdhIface)
          (.pair (aRootKdfAtomicE pE) (.pair (.pair sE bE) aE))).eval ρb) := by
    intro _ _ _ _ _ _ _ hp hs hb ha
    rw [comp_ret_eval, comp_ret_eval, simulateQ_pure, simulateQ_pure, map_pure]
    dsimp only [aRootKdfAtomicE, Expr.eval, scrubCoreOut]
    rw [liftExpr1_eval, liftExpr1_eval, hp, hs, hb, ha]
  unfold fgCoreArm_roRootQueryH fgCoreArm_roRootQuery
  rw [comp_bind_eval, comp_bind_eval, comp_ret_eval, comp_ret_eval, pure_bind, pure_bind,
    ht₁, ht₂, comp_bind_eval, comp_bind_eval, simulateQ_bind, simulateQ_bind,
    liftGdh1_mkSecretPosC_eval _ _ inp.2 rfl, pure_bind]
  refine (congrArg (· >>= _) (a₂ := pure posL) (by
    rw [comp_ite_eval, roRootBoth32E_eval]
    change simulateQ (primElimL AuthSpecC P) (if both then _ else _) = pure posL
    dsimp only [posL]
    cases hB : both with
    | false => rfl
    | true =>
      have hdh32 : inp.2.length = 32 := (Bool.and_eq_true _ _ |>.mp hB |> fun h => of_decide_eq_true h.2)
      exact liftGdh1_mkSecretPosC_eval _ _ inp.2 (List.take_of_length_le hdh32.le))).trans ?_
  rw [pure_bind, comp_bind_eval, comp_bind_eval]
  refine sim_map_bind_eq scrubCoreOut
    (congrArg (simulateQ (primElimL AuthSpecC P)) (avlSearchPair32C_eval_congr F.K_cap rfl rfl))
    fun sr _ => ?_
  rw [comp_bind_eval, comp_bind_eval]
  refine sim_map_bind_eq scrubCoreOut ?_ fun scanOpt _ => ?_
  · rw [comp_ite_eval, roRootBoth32E_eval]
    change simulateQ (primElimL AuthSpecC P) (if both then _ else _) = _
    cases hB : both with
    | true =>
      have hrk32 : inp.1.length = 32 := (Bool.and_eq_true _ _ |>.mp hB |> fun h => of_decide_eq_true h.1)
      have hPL : posL = posR := by
        dsimp only [posL]
        rw [hB]
        rfl
      simp only [↓reduceIte, hPL]
      refine congrArg (simulateQ (primElimL AuthSpecC P)) ?_
      rw [liftGdh1_eval, liftGdh1_eval]
      refine congrArg (fun z => embedVal _ <$> liftGdhToSign ((rootSessScanC F.K_on).eval (.cons z .nil))) ?_
      change ((inp.1.take 32, _), _) = ((inp.1, _), _)
      rw [List.take_of_length_le hrk32.le]
      rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, comp_ret_eval, simulateQ_pure]
      symm
      change simulateQ (primElimL sigAndDdhSpec P) ((liftGdh1 (rootSessScanC F.K_on) _).eval _) = _
      rw [liftGdh1_eval, simulateQ_map, liftGdhToSign_elim]
      have hArg : projVal rootScanArgTy
          ((Expr.pair (.pair (.fst (.fst (.snd (.snd (.snd .v2))))) .v1)
            (.pair (Expr.caseOpt (.fst .v0) (.nat 0) (.add (.snd .v0) (.nat 1)))
              (auxFgRootSessE (.fst (.snd (.snd .v2)))))).eval
            (.cons sr (.cons posR (.cons tup₂ ρ₂)))) =
          ((inp.1, Sum.inl (inp.2, P.isCanonical inp.2)),
            ((Expr.caseOpt (O := pqAtomicOps) (.fst .v0) (.nat 0) (.add (.snd .v0) (.nat 1))).eval (.cons sr .nil),
             projVal (.list seqRootEntryTy) aux.2.2.2.1)) := by
        simp only [auxFgRootSessE, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get, tup₂, posR]
        change ((inp.1, projVal fgPosTy (embedVal fgPosTy _)), _) = _
        rw [projVal_embedVal]
        cases sr.1
        · rfl
        · rfl
      rw [hArg, rootSessScanC_none_of_not_both32 hP F.K_on inp.1 inp.2 _ _ hB hAuxInv]
      rfl
  · rw [comp_caseOpt_eval]
    conv_rhs => rw [comp_caseOpt_eval]
    simp only [Expr.eval, Expr.v0, Env.get]
    cases scanOpt with
    | some _ => exact hRetHit rfl rfl rfl rfl
    | none =>
      rw [comp_caseOpt_eval]; (conv_rhs => rw [comp_caseOpt_eval])
      simp only [Expr.eval, Expr.v1, Env.get]
      cases sr.1 with
      | some _ => exact hRetHit rfl rfl rfl rfl
      | none =>
        rw [comp_bind_eval, comp_bind_eval]
        refine sim_map_bind_eq scrubCoreOut (by rw [liftGdh0_eval, liftGdh0_eval]) fun pair64 _ => ?_
        rw [comp_bind_eval, comp_bind_eval]
        refine sim_map_bind_eq scrubCoreOut
          (congrArg _ (avlInsertAtPathC_eval_congr F.K_cap rfl rfl rfl rfl)) fun newAvl _ => ?_
        rw [comp_ret_eval, comp_ret_eval, simulateQ_pure, simulateQ_pure, map_pure]
        simp only [aRootKdfAtomicE, Expr.eval, Expr.v4, Expr.v5, Env.get,
          auxFgSessE, auxFgCtrE, auxFgRoAvlE, auxFgRootSessE, auxFgRootCtrE, auxRawAvlE,
          fgAuxMkE, scrubCoreOut, tup₁, tup₂]
        rw [liftExpr1_eval, liftExpr1_eval]
        dsimp only [Expr.eval]
        simp only [ckx_get_succ, ckx_get_zero]
        unfold simPrependRootE
        refine congrArg (fun s => (pure (_, ((s, _), _)) :
          OracleComp (PrimBaseSpec + AuthSpecC) fgCoreOutTy.denote)) ?_
        rw [liftExpr2_eval, liftExpr2_eval, scrubSimAtom_embedVal]
        refine congrArg (embedVal fgSimTy) ?_
        dsimp only [fsUpd, fsBase, fsL, fsRootL, fsRaw, fsLog, fsResp, fsPows, Var.vz, Var.vs, Expr.eval]
        simp only [ckx_get_succ, ckx_get_zero, projVal_scrubSimAtom, scrubSim_mk, List.map_cons]
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext (congrArg (· :: _) ?_) rfl))
        rw [roRootBoth32E_eval]
        change ((if both then inp.1.take 32 else []), (projVal fgPosTy posL, _)) =
          scrubRootEntry (inp.1, (projVal fgPosTy posR, _))
        dsimp only [posL, posR, scrubRootEntry, posIs32]
        rw [projVal_embedVal]
        cases hB : both with
        | true =>
          have hrk32 : inp.1.length = 32 := (Bool.and_eq_true _ _ |>.mp hB |> fun h => of_decide_eq_true h.1)
          change (inp.1.take 32, (projVal fgPosTy (embedVal fgPosTy _), _)) = (if both then _ else _)
          rw [hB]
          simp only [↓reduceIte, List.take_of_length_le hrk32.le, projVal_embedVal]
        | false =>
          change ([], (projVal fgPosTy (embedVal fgPosTy (Sum.inl ([], false))), _)) = (if both then _ else _)
          rw [hB]
          simp only [Bool.false_eq_true, ↓reduceIte, projVal_embedVal]

/-! ### Unified `ScrubMask` + `EnvRel` + `compMapOk` congruence and scrubbing engine -/

/-- Return type of `rootPatchWithShadowC`. -/
abbrev rkOutTy : Ty pqSig :=
  .prod (.prod (B 32) (B 32))
    (.prod (.list rootEntryTy) (.prod (.list seqRootEntryTy) .nat))

/-- Scrub the `rootL` list component of a `rootPatchWithShadowC` result. -/
@[expose] def scrubRkOut (r : rkOutTy.denote) : rkOutTy.denote :=
  (r.1, (r.2.1.map scrubRootEntry, r.2.2))

private def scrubA1sLegSt (s : a1sStTy.denote) : a1sStTy.denote :=
  (((s.1.1.1, scrubSim s.1.1.2), s.1.2), s.2)

/-- Structural scrubbing mask for any `pqSig` expression or value:
`eq` enforces exact equality, `rootL` maps `scrubRootEntry` over a `rootEntryTy` list,
`pair`/`sum` act componentwise, `bot` is empty, and `skip` is unconstrained. -/
inductive ScrubMask
  | bot
  | eq
  | rootL
  | pair (l r : ScrubMask)
  | sum (l r : ScrubMask)
  | skip

/-- Fast structural test for `ScrubMask.eq`. -/
@[expose] def ScrubMask.isEq : ScrubMask → Bool
  | .eq => true
  | _ => false

/-- Fast structural equality on `ScrubMask` (avoids `DecidableEq` kernel overhead). -/
@[expose] def ScrubMask.beq : ScrubMask → ScrubMask → Bool
  | .bot, .bot | .eq, .eq | .rootL, .rootL | .skip, .skip => true
  | .pair l1 r1, .pair l2 r2 => l1.beq l2 && r1.beq r2
  | .sum l1 r1, .sum l2 r2 => l1.beq l2 && r1.beq r2
  | _, _ => false

private theorem ScrubMask.eq_of_beq : ∀ {a b : ScrubMask}, a.beq b = true → a = b := by
  intro a b h
  induction a generalizing b with
  | pair l r ihl ihr =>
    cases b with
    | pair l' r' =>
      simp only [ScrubMask.beq, Bool.and_eq_true] at h
      exact congrArg₂ _ (ihl h.1) (ihr h.2)
    | _ => cases h
  | sum l r ihl ihr =>
    cases b with
    | sum l' r' =>
      simp only [ScrubMask.beq, Bool.and_eq_true] at h
      exact congrArg₂ _ (ihl h.1) (ihr h.2)
    | _ => cases h
  | bot =>
    cases b with
    | bot => rfl
    | _ => cases h
  | eq =>
    cases b with
    | eq => rfl
    | _ => cases h
  | rootL =>
    cases b with
    | rootL => rfl
    | _ => cases h
  | skip =>
    cases b with
    | skip => rfl
    | _ => cases h

/-- Canonical `ScrubMask` for `fgSimTy` (`scrubSim`). -/
@[expose] def simMask : ScrubMask := .pair .eq (.pair .eq (.pair .rootL .eq))

/-- Canonical `ScrubMask` for `rkOutTy` (`scrubRkOut`). -/
@[expose] def rkOutMask : ScrubMask := .pair .eq (.pair .rootL .eq)

private def a1sMask : ScrubMask := .pair (.pair (.pair .eq simMask) .eq) .eq

private def pairSimMask : ScrubMask := .pair .eq simMask

/-- Canonical `ScrubMask` for `(.prod α (.prod fgSimTy β))` (`fun r => (r.1, (scrubSim r.2.1, r.2.2))`). -/
@[expose] def midSimMask : ScrubMask := .pair .eq (.pair simMask .eq)

/-- Smart product constructor collapsing `(.eq, .eq)` and `(.skip, .skip)`. -/
@[expose] def ScrubMask.mkPair : ScrubMask → ScrubMask → ScrubMask
  | .eq, .eq => .eq
  | .skip, .skip => .skip
  | l, r => .pair l r

/-- First projection of a `ScrubMask`. -/
@[expose] def ScrubMask.fst : ScrubMask → ScrubMask
  | .eq => .eq
  | .pair l _ => l
  | _ => .skip

/-- Second projection of a `ScrubMask`. -/
@[expose] def ScrubMask.snd : ScrubMask → ScrubMask
  | .eq => .eq
  | .pair _ r => r
  | _ => .skip

/-- Upper bound of two `ScrubMask`s across conditional branches. -/
@[expose] def ScrubMask.join (a b : ScrubMask) : ScrubMask :=
  if a.beq b then a
  else match a, b with
  | .bot, b => b
  | a, .bot => a
  | _, _ => .skip

/-- Type-indexed subtyping test between `ScrubMask`s. -/
@[expose] def ScrubMask.sub : Ty pqSig → ScrubMask → ScrubMask → Bool
  | _, .bot, _ => true
  | _, _, .skip => true
  | _, .eq, .eq => true
  | _, .rootL, .rootL => true
  | .prod t u, .eq, .pair l r => ScrubMask.sub t .eq l && ScrubMask.sub u .eq r
  | .sum t u, .eq, .sum l r => ScrubMask.sub t .eq l && ScrubMask.sub u .eq r
  | .prod t u, .pair l1 r1, .pair l2 r2 => ScrubMask.sub t l1 l2 && ScrubMask.sub u r1 r2
  | .sum t u, .sum l1 r1, .sum l2 r2 => ScrubMask.sub t l1 l2 && ScrubMask.sub u r1 r2
  | _, _, _ => false

/-- Relational interpretation of a `ScrubMask` on two values of type `τ.denote`. -/
@[expose] def ScrubMask.Rel : ScrubMask → {τ : Ty pqSig} → τ.denote → τ.denote → Prop
  | .bot, _, _, _ => False
  | .eq, _, x, y => x = y
  | .skip, _, _, _ => True
  | .rootL, τ, x, y => ∃ h : τ = .list rootEntryTy, h ▸ x = (h ▸ y).map scrubRootEntry
  | .pair l r, .prod _ _, x, y => l.Rel x.1 y.1 ∧ r.Rel x.2 y.2
  | .sum l _, .sum _ _, .inl x, .inl y => l.Rel x y
  | .sum _ r, .sum _ _, .inr x, .inr y => r.Rel x y
  | _, _, _, _ => False

private theorem ScrubMask.rel_eq_of_isEq {a : ScrubMask} {τ : Ty pqSig} {x y : τ.denote}
    (heq : a.isEq = true) (h : a.Rel x y) : x = y := by
  cases a with
  | eq => exact h
  | _ => cases heq

private theorem ScrubMask.mkPair_rel {a b : ScrubMask} {τ₁ τ₂ : Ty pqSig}
    {x₁ y₁ : τ₁.denote} {x₂ y₂ : τ₂.denote}
    (h1 : a.Rel x₁ y₁) (h2 : b.Rel x₂ y₂) :
    (a.mkPair b).Rel (τ := .prod τ₁ τ₂) (x₁, x₂) (y₁, y₂) := by
  cases a with
  | eq =>
    cases b with
    | eq => exact Prod.ext h1 h2
    | _ => exact ⟨h1, h2⟩
  | skip =>
    cases b with
    | skip => exact trivial
    | _ => exact ⟨h1, h2⟩
  | _ => exact ⟨h1, h2⟩

private theorem ScrubMask.fst_rel {a : ScrubMask} {τ₁ τ₂ : Ty pqSig}
    {x y : (Ty.prod τ₁ τ₂).denote} (h : a.Rel x y) : a.fst.Rel x.1 y.1 := by
  cases a with
  | eq => exact congrArg Prod.fst h
  | pair _ _ => exact h.1
  | skip => exact trivial
  | rootL => exact absurd h.1 (fun heq => by cases heq)
  | bot | sum _ _ => exact False.elim h

private theorem ScrubMask.snd_rel {a : ScrubMask} {τ₁ τ₂ : Ty pqSig}
    {x y : (Ty.prod τ₁ τ₂).denote} (h : a.Rel x y) : a.snd.Rel x.2 y.2 := by
  cases a with
  | eq => exact congrArg Prod.snd h
  | pair _ _ => exact h.2
  | skip => exact trivial
  | rootL => exact absurd h.1 (fun heq => by cases heq)
  | bot | sum _ _ => exact False.elim h

private theorem ScrubMask.join_left {a b : ScrubMask} {τ : Ty pqSig} {x y : τ.denote}
    (h : a.Rel x y) : (a.join b).Rel x y := by
  unfold ScrubMask.join
  split_ifs
  · exact h
  · cases a with
    | bot => exact False.elim h
    | _ =>
      cases b with
      | bot => exact h
      | _ => exact trivial

private theorem ScrubMask.join_right {a b : ScrubMask} {τ : Ty pqSig} {x y : τ.denote}
    (h : b.Rel x y) : (a.join b).Rel x y := by
  unfold ScrubMask.join
  split_ifs with heqb
  · rw [ScrubMask.eq_of_beq heqb]
    exact h
  · cases a with
    | bot => exact h
    | _ =>
      cases b with
      | bot => exact False.elim h
      | _ => exact trivial

/-- Soundness of `ScrubMask.sub` with respect to `ScrubMask.Rel`. -/
theorem ScrubMask.sub_rel {τ : Ty pqSig} {a b : ScrubMask} {x y : τ.denote}
    (hsub : ScrubMask.sub τ a b = true) (h : a.Rel x y) : b.Rel x y := by
  induction τ generalizing a b with
  | prod t u iht ihu =>
    cases a with
    | bot => exact False.elim h
    | skip =>
      cases b with
      | skip => exact trivial
      | _ => cases hsub
    | eq =>
      cases b with
      | skip => exact trivial
      | eq => exact h
      | pair l r =>
        simp only [ScrubMask.sub, Bool.and_eq_true] at hsub
        exact ⟨iht hsub.1 (congrArg Prod.fst h), ihu hsub.2 (congrArg Prod.snd h)⟩
      | _ => cases hsub
    | rootL =>
      cases b with
      | skip => exact trivial
      | rootL => exact h
      | _ => cases hsub
    | pair l1 r1 =>
      cases b with
      | skip => exact trivial
      | pair l2 r2 =>
        simp only [ScrubMask.sub, Bool.and_eq_true] at hsub
        exact ⟨iht hsub.1 h.1, ihu hsub.2 h.2⟩
      | _ => cases hsub
    | sum _ _ => exact False.elim h
  | sum t u iht ihu =>
    cases a with
    | bot => exact False.elim h
    | skip =>
      cases b with
      | skip => exact trivial
      | _ => cases hsub
    | eq =>
      cases b with
      | skip => exact trivial
      | eq => exact h
      | sum l r =>
        simp only [ScrubMask.sub, Bool.and_eq_true] at hsub
        subst h
        cases x with
        | inl _ => exact iht hsub.1 rfl
        | inr _ => exact ihu hsub.2 rfl
      | _ => cases hsub
    | rootL =>
      cases b with
      | skip => exact trivial
      | rootL => exact h
      | _ => cases hsub
    | pair _ _ => exact False.elim h
    | sum l1 r1 =>
      cases b with
      | skip => exact trivial
      | sum l2 r2 =>
        simp only [ScrubMask.sub, Bool.and_eq_true] at hsub
        cases x with
        | inl _ =>
          cases y with
          | inl _ => exact iht hsub.1 h
          | inr _ => exact False.elim h
        | inr _ =>
          cases y with
          | inl _ => exact False.elim h
          | inr _ => exact ihu hsub.2 h
      | _ => cases hsub
  | _ =>
    cases a with
    | bot => exact False.elim h
    | skip =>
      cases b with
      | skip => exact trivial
      | _ => cases hsub
    | eq =>
      cases b with
      | skip => exact trivial
      | eq => exact h
      | _ => cases hsub
    | rootL =>
      cases b with
      | skip => exact trivial
      | rootL => exact h
      | _ => cases hsub
    | pair _ _ => exact False.elim h
    | sum _ _ => exact False.elim h

/-- `simMask.Rel` holds for `(scrubSim s, s)`. -/
theorem simMask_rel_scrub (s : fgSimTy.denote) : simMask.Rel (scrubSim s) s :=
  ⟨scrubSim_fst s, scrubSim_snd_fst s, ⟨rfl, scrubSim_snd_snd_fst s⟩, scrubSim_snd_snd_snd s⟩

private theorem eq_scrubSim_of_simMask {x y : fgSimTy.denote} (h : simMask.Rel x y) :
    x = scrubSim y := by
  rcases h with ⟨h1, h2, ⟨_, h3⟩, h4⟩
  rw [scrubSim_mk]
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))

private theorem rkOutMask_rel_scrub (r : rkOutTy.denote) : rkOutMask.Rel (scrubRkOut r) r :=
  ⟨rfl, ⟨rfl, rfl⟩, rfl⟩

private theorem eq_pairSim_of_mask {α : Ty pqSig} {x y : (Ty.prod α fgSimTy).denote}
    (h : pairSimMask.Rel x y) : x = Prod.map id scrubSim y :=
  Prod.ext h.1 (eq_scrubSim_of_simMask h.2)

/-- Extract `x = (y.1, (scrubSim y.2.1, y.2.2))` from `midSimMask.Rel x y`. -/
theorem eq_midSim_of_mask {α β : Ty pqSig} {x y : (Ty.prod α (.prod fgSimTy β)).denote}
    (h : midSimMask.Rel x y) : x = (y.1, (scrubSim y.2.1, y.2.2)) :=
  Prod.ext h.1 (Prod.ext (eq_scrubSim_of_simMask h.2.1) h.2.2)

private theorem eq_sumA1s_of_mask {x y : (Ty.sum a1sRS .unit).denote}
    (h : (ScrubMask.sum (.pair .eq a1sMask) .eq).Rel x y) :
    x = Sum.map (Prod.map id scrubA1sLegSt) id y := by
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      rcases h with ⟨hr, ⟨⟨⟨hg, hsim⟩, hsig⟩, hrest⟩⟩
      exact congrArg Sum.inl
        (Prod.ext hr (Prod.ext (Prod.ext (Prod.ext hg (eq_scrubSim_of_simMask hsim)) hsig) hrest))
    | inr y => exact False.elim h
  | inr x =>
    cases y with
    | inl y => exact False.elim h
    | inr y => exact congrArg Sum.inr h

/-- Pointwise environment relation indexed by a `ScrubMask` list. -/
inductive EnvRel : {Δ : List (Ty pqSig)} → List ScrubMask → Env Δ → Env Δ → Prop
  | nil : EnvRel [] .nil .nil
  | cons {Δ : List (Ty pqSig)} {σ : Ty pqSig} {k : ScrubMask} {m : List ScrubMask}
      {a₁ a₂ : σ.denote} {ρ₁ ρ₂ : Env Δ} :
      k.Rel a₁ a₂ → EnvRel m ρ₁ ρ₂ → EnvRel (k :: m) (.cons a₁ ρ₁) (.cons a₂ ρ₂)

/-- Push an equal binding onto `EnvRel`. -/
theorem EnvRel.cons_eq {Δ : List (Ty pqSig)} {σ : Ty pqSig} {m : List ScrubMask}
    {ρ₁ ρ₂ : Env Δ} (h : EnvRel m ρ₁ ρ₂) (a : σ.denote) :
    EnvRel (.eq :: m) (.cons a ρ₁) (.cons a ρ₂) :=
  h.cons (k := .eq) rfl

/-- Look up the `ScrubMask` assigned to de Bruijn variable `x`. -/
@[expose] def getMask : {Δ : List (Ty pqSig)} → {τ : Ty pqSig} →
    List ScrubMask → Var Δ τ → ScrubMask
  | _ :: _, _, k :: _, .zero => k
  | _ :: _, _, _ :: m, .succ x => getMask m x
  | _, _, [], _ => .skip

/-- Abstractly evaluate a `pqxdhOps` expression to its resulting `ScrubMask`. -/
@[expose] def exprMask : {Δ : List (Ty pqSig)} → {τ : Ty pqSig} →
    List ScrubMask → Expr pqxdhOps Δ τ → ScrubMask
  | _, _, m, .var x => getMask m x
  | _, _, _, .unit | _, _, _, .bool _ | _, _, _, .nat _ | _, _, _, .none | _, _, _, .nil => .eq
  | _, _, m, .fst a => (exprMask m a).fst
  | _, _, m, .snd a => (exprMask m a).snd
  | _, _, m, .pair a b => (exprMask m a).mkPair (exprMask m b)
  | _, _, m, .inl a =>
      let ka := exprMask m a
      if ka.isEq then .eq else .sum ka .bot
  | _, _, m, .inr b =>
      let kb := exprMask m b
      if kb.isEq then .eq else .sum .bot kb
  | _, _, m, .some a | _, _, m, .not a | _, _, m, .mulK _ a | _, _, m, .divK _ a
  | _, _, m, .modK _ a | _, _, m, .op _ a | _, _, m, .len a | _, _, m, .tconst a =>
      if (exprMask m a).isEq then .eq else .skip
  | _, _, m, .add a b | _, _, m, .sub a b | _, _, m, .lt a b | _, _, m, .eqN a b
  | _, _, m, .and a b | _, _, m, .cons a b | _, _, m, .take a b
  | _, _, m, .appendL _ a b | _, _, m, .tget a b =>
      if (exprMask m a).isEq && (exprMask m b).isEq then .eq else .skip
  | _, _, m, .ite c a b =>
      if (exprMask m c).isEq then (exprMask m a).join (exprMask m b) else .skip
  | _, _, m, .tset c a b =>
      if (exprMask m c).isEq && (exprMask m a).isEq && (exprMask m b).isEq then .eq else .skip
  | _, _, m, .letE e b => exprMask (exprMask m e :: m) b
  | _, _, m, .caseOpt e n s =>
      if (exprMask m e).isEq then (exprMask m n).join (exprMask (.eq :: m) s) else .skip
  | _, _, m, .caseSum e l r =>
      if (exprMask m e).isEq then (exprMask (.eq :: m) l).join (exprMask (.eq :: m) r) else .skip
  | _, _, m, .findB _ l p | _, _, m, .anyB _ l p | _, _, m, .mapB _ l p =>
      if (exprMask m l).isEq && (exprMask (.eq :: m) p).isEq then .eq else .skip
  | _, _, m, .foldrB _ l z f =>
      if (exprMask m l).isEq && (exprMask m z).isEq && (exprMask (.eq :: .eq :: m) f).isEq
      then .eq else .skip

/-- Decidable checker for computations whose evaluation is identical under `EnvRel m ρ₁ ρ₂`. -/
@[expose] def compOk {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} :
    {Δ : List (Ty pqSig)} → {τ : Ty pqSig} → List ScrubMask → Comp pqxdhOps I Δ τ → Bool
  | _, _, m, .ret e | _, _, m, .sample _ e | _, _, m, .query _ e => (exprMask m e).isEq
  | _, _, m, .bind c k =>
      match c with
      | .ret e => compOk (exprMask m e :: m) k
      | c' => compOk m c' && compOk (.eq :: m) k
  | _, _, m, .ite b c d => (exprMask m b).isEq && compOk m c && compOk m d
  | _, _, m, .caseOpt e n s => (exprMask m e).isEq && compOk m n && compOk (.eq :: m) s
  | _, _, m, .caseSum e l r => (exprMask m e).isEq && compOk (.eq :: m) l && compOk (.eq :: m) r
  | _, _, m, .iter _ e b | _, _, m, .findM _ e b | _, _, m, .anyM _ e b | _, _, m, .mapM _ e b =>
      (exprMask m e).isEq && compOk (.eq :: m) b
  | _, _, m, .consumeFirstM _ l p mk =>
      (exprMask m l).isEq && compOk (.eq :: m) p && (exprMask (.eq :: m) mk).isEq
  | _, _, m, .foldM _ l z f =>
      (exprMask m l).isEq && (exprMask m z).isEq && compOk (.eq :: .eq :: m) f

/-- Check whether expression `e` satisfies `target` under `m`, splitting `.inl`/`.inr` directly
against `.sum` targets without retaining sum masks for closed injections. -/
@[expose] def exprTargetOk {Δ : List (Ty pqSig)} :
    {τ : Ty pqSig} → ScrubMask → List ScrubMask → Expr pqxdhOps Δ τ → Bool
  | .sum t _, .sum l _, m, .inl a => ScrubMask.sub t (exprMask m a) l
  | .sum _ u, .sum _ r, m, .inr b => ScrubMask.sub u (exprMask m b) r
  | τ, target, m, e => ScrubMask.sub τ (exprMask m e) target

/-- Decidable checker for `c.eval ρ₁ = f <$> c.eval ρ₂` under `EnvRel m ρ₁ ρ₂`, where every
return leaf satisfies `target.Rel`. Pure `letV` bindings propagate their computed `ScrubMask`. -/
@[expose] def compMapOk {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {τ : Ty pqSig}
    (target : ScrubMask) :
    {Δ : List (Ty pqSig)} → List ScrubMask → Comp pqxdhOps I Δ τ → Bool
  | _, m, .ret e => exprTargetOk target m e
  | _, m, .bind c k =>
      match c with
      | .ret e => compMapOk target (exprMask m e :: m) k
      | c' => compOk m c' && compMapOk target (.eq :: m) k
  | _, m, .ite b t e =>
      (exprMask m b).isEq && compMapOk target m t && compMapOk target m e
  | _, m, .caseOpt o n s =>
      (exprMask m o).isEq && compMapOk target m n && compMapOk target (.eq :: m) s
  | _, m, .caseSum s l r =>
      (exprMask m s).isEq && compMapOk target (.eq :: m) l && compMapOk target (.eq :: m) r
  | _, _, _ => false

private theorem EnvRel.get_rel {Δ : List (Ty pqSig)} {m : List ScrubMask} {ρ₁ ρ₂ : Env Δ}
    (h : EnvRel m ρ₁ ρ₂) :
    ∀ {τ : Ty pqSig} (x : Var Δ τ), (getMask m x).Rel (ρ₁.get x) (ρ₂.get x) := by
  induction h with
  | nil =>
    intro _ x
    nomatch x
  | cons ha _ ih =>
    intro _ x
    cases x with
    | zero =>
      rw [ckx_get_zero, ckx_get_zero]
      exact ha
    | succ x' =>
      rw [ckx_get_succ, ckx_get_succ]
      exact ih x'

/-- Soundness of `exprMask`: every expression evaluates to `ScrubMask.Rel`-related values. -/
theorem EnvRel.expr_rel {Δ : List (Ty pqSig)} {τ : Ty pqSig} {m : List ScrubMask}
    {ρ₁ ρ₂ : Env Δ} (h : EnvRel m ρ₁ ρ₂) (e : Expr pqxdhOps Δ τ) :
    (exprMask m e).Rel (e.eval ρ₁) (e.eval ρ₂) := by
  induction e generalizing m with
  | var x => exact h.get_rel x
  | unit | bool _ | nat _ | none | nil => rfl
  | fst a ih => exact ScrubMask.fst_rel (ih h)
  | snd a ih => exact ScrubMask.snd_rel (ih h)
  | pair a b iha ihb => exact ScrubMask.mkPair_rel (iha h) (ihb h)
  | inl a ih =>
    dsimp only [exprMask]
    split_ifs with heq
    · exact congrArg Sum.inl (ScrubMask.rel_eq_of_isEq heq (ih h))
    · exact ih h
  | inr b ih =>
    dsimp only [exprMask]
    split_ifs with heq
    · exact congrArg Sum.inr (ScrubMask.rel_eq_of_isEq heq (ih h))
    · exact ih h
  | some a ih | not a ih | mulK _ a ih | divK _ a ih | modK _ a ih | len a ih
  | op _ a ih | tconst a ih =>
    dsimp only [exprMask]
    split_ifs with heq
    · dsimp only [ScrubMask.Rel]
      simp only [Expr.eval, ScrubMask.rel_eq_of_isEq heq (ih h)]
    · exact trivial
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb
  | and a b iha ihb | cons a b iha ihb | take a b iha ihb
  | appendL _ a b iha ihb | tget a b iha ihb =>
    dsimp only [exprMask]
    split_ifs with heq
    · simp only [Bool.and_eq_true] at heq
      dsimp only [ScrubMask.Rel]
      simp only [Expr.eval, ScrubMask.rel_eq_of_isEq heq.1 (iha h),
        ScrubMask.rel_eq_of_isEq heq.2 (ihb h)]
    · exact trivial
  | ite c a b ihc iha ihb =>
    dsimp only [exprMask]
    split_ifs with heq
    · dsimp only [Expr.eval]
      rw [ScrubMask.rel_eq_of_isEq heq (ihc h)]
      split_ifs
      · exact ScrubMask.join_left (iha h)
      · exact ScrubMask.join_right (ihb h)
    · exact trivial
  | tset c a b ihc iha ihb =>
    dsimp only [exprMask]
    split_ifs with heq
    · simp only [Bool.and_eq_true] at heq
      dsimp only [ScrubMask.Rel]
      funext _
      simp only [Expr.eval, ScrubMask.rel_eq_of_isEq heq.1.1 (ihc h),
        ScrubMask.rel_eq_of_isEq heq.1.2 (iha h), ScrubMask.rel_eq_of_isEq heq.2 (ihb h)]
    · exact trivial
  | letE e b ihe ihb => exact ihb (h.cons (ihe h))
  | caseOpt e n s ihe ihn ihs =>
    dsimp only [exprMask]
    split_ifs with heq
    · dsimp only [Expr.eval]
      rw [ScrubMask.rel_eq_of_isEq heq (ihe h)]
      cases e.eval ρ₂ with
      | none => exact ScrubMask.join_left (ihn h)
      | some x => exact ScrubMask.join_right (ihs (h.cons_eq x))
    · exact trivial
  | caseSum e l r ihe ihl ihr =>
    dsimp only [exprMask]
    split_ifs with heq
    · dsimp only [Expr.eval]
      rw [ScrubMask.rel_eq_of_isEq heq (ihe h)]
      cases e.eval ρ₂ with
      | inl x => exact ScrubMask.join_left (ihl (h.cons_eq x))
      | inr y => exact ScrubMask.join_right (ihr (h.cons_eq y))
    · exact trivial
  | findB K l p ihl ihp | anyB K l p ihl ihp | mapB K l p ihl ihp =>
    dsimp only [exprMask]
    split_ifs with heq
    · simp only [Bool.and_eq_true] at heq
      dsimp only [ScrubMask.Rel, Expr.eval]
      rw [ScrubMask.rel_eq_of_isEq heq.1 (ihl h),
        show (fun x => p.eval (.cons x ρ₁)) = (fun x => p.eval (.cons x ρ₂)) from
          funext fun x => ScrubMask.rel_eq_of_isEq heq.2 (ihp (h.cons_eq x))]
    · exact trivial
  | foldrB K l z f ihl ihz ihf =>
    dsimp only [exprMask]
    split_ifs with heq
    · simp only [Bool.and_eq_true] at heq
      dsimp only [ScrubMask.Rel, Expr.eval]
      rw [ScrubMask.rel_eq_of_isEq heq.1.1 (ihl h), ScrubMask.rel_eq_of_isEq heq.1.2 (ihz h),
        show (fun x acc => f.eval (.cons x (.cons acc ρ₁))) =
            (fun x acc => f.eval (.cons x (.cons acc ρ₂))) from
          funext fun x => funext fun acc =>
            ScrubMask.rel_eq_of_isEq heq.2 (ihf ((h.cons_eq acc).cons_eq x))]
    · exact trivial

/-- Expression equality from `(exprMask m e).isEq = true`. -/
theorem EnvRel.expr_eval {Δ : List (Ty pqSig)} {τ : Ty pqSig} {m : List ScrubMask}
    {ρ₁ ρ₂ : Env Δ} (h : EnvRel m ρ₁ ρ₂) (e : Expr pqxdhOps Δ τ)
    (hok : (exprMask m e).isEq = true) : e.eval ρ₁ = e.eval ρ₂ :=
  ScrubMask.rel_eq_of_isEq hok (h.expr_rel e)

/-- Computation equality from `compOk m c = true`. -/
theorem EnvRel.comp_eval {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Δ : List (Ty pqSig)} {τ : Ty pqSig} {m : List ScrubMask}
    {ρ₁ ρ₂ : Env Δ} (h : EnvRel m ρ₁ ρ₂) (c : Comp pqxdhOps I Δ τ) (hok : compOk m c = true) :
    c.eval ρ₁ = c.eval ρ₂ := by
  induction c generalizing m with
  | ret e | sample _ e =>
    simp only [Comp.eval, h.expr_eval e hok]
  | query g e =>
    simp only [Comp.eval]
    rw [h.expr_eval e hok]
  | bind c k ihc ihk =>
    cases c with
    | ret e =>
      simp only [compOk] at hok
      rw [comp_bind_eval, comp_bind_eval, comp_ret_eval, comp_ret_eval, pure_bind, pure_bind]
      exact ihk (h.cons (h.expr_rel e)) hok
    | _ =>
      have hok' : compOk m _ = true ∧ compOk (.eq :: m) k = true := Bool.and_eq_true _ _ |>.mp hok
      rw [comp_bind_eval, comp_bind_eval]
      exact bind_congr_eq (ihc h hok'.1) fun x => ihk (h.cons_eq x) hok'.2
  | ite b c d ihc ihd =>
    simp only [compOk, Bool.and_eq_true] at hok
    simp only [Comp.eval, h.expr_eval b hok.1.1, ihc h hok.1.2, ihd h hok.2]
  | caseOpt e n s ihn ihs =>
    simp only [compOk, Bool.and_eq_true] at hok
    simp only [Comp.eval, h.expr_eval e hok.1.1]
    cases e.eval ρ₂ with
    | none => exact ihn h hok.1.2
    | some x => exact ihs (h.cons_eq x) hok.2
  | caseSum e l r ihl ihr =>
    simp only [compOk, Bool.and_eq_true] at hok
    simp only [Comp.eval, h.expr_eval e hok.1.1]
    cases e.eval ρ₂ with
    | inl x => exact ihl (h.cons_eq x) hok.1.2
    | inr y => exact ihr (h.cons_eq y) hok.2
  | iter n e b ihb | findM n e b ihb | anyM n e b ihb | mapM n e b ihb =>
    simp only [compOk, Bool.and_eq_true] at hok
    simp only [Comp.eval, h.expr_eval e hok.1]
    have hfn : (fun x => b.eval (.cons x ρ₁)) = (fun x => b.eval (.cons x ρ₂)) :=
      funext fun x => ihb (h.cons_eq x) hok.2
    rw [hfn]
  | consumeFirstM K l p mk ihp =>
    simp only [compOk, Bool.and_eq_true] at hok
    simp only [Comp.eval, h.expr_eval l hok.1.1]
    have hfn1 : (fun x => p.eval (.cons x ρ₁)) = (fun x => p.eval (.cons x ρ₂)) :=
      funext fun x => ihp (h.cons_eq x) hok.1.2
    have hfn2 : (fun x => mk.eval (.cons x ρ₁)) = (fun x => mk.eval (.cons x ρ₂)) :=
      funext fun x => (h.cons_eq x).expr_eval mk hok.2
    rw [hfn1, hfn2]
  | foldM K l z f ihf =>
    simp only [compOk, Bool.and_eq_true] at hok
    simp only [Comp.eval, h.expr_eval l hok.1.1, h.expr_eval z hok.1.2]
    have hfn : (fun x acc => f.eval (.cons x (.cons acc ρ₁))) = (fun x acc => f.eval (.cons x (.cons acc ρ₂))) := by
      funext x acc
      exact ihf ((h.cons_eq acc).cons_eq x) hok.2
    rw [hfn]

private theorem EnvRel.expr_target_rel {Δ : List (Ty pqSig)} {τ : Ty pqSig}
    {target : ScrubMask} {m : List ScrubMask} {ρ₁ ρ₂ : Env Δ} (h : EnvRel m ρ₁ ρ₂)
    (e : Expr pqxdhOps Δ τ) (hok : exprTargetOk target m e = true) :
    target.Rel (e.eval ρ₁) (e.eval ρ₂) := by
  unfold exprTargetOk at hok
  split at hok
  · dsimp only [Expr.eval, ScrubMask.Rel]
    exact ScrubMask.sub_rel hok (h.expr_rel _)
  · dsimp only [Expr.eval, ScrubMask.Rel]
    exact ScrubMask.sub_rel hok (h.expr_rel _)
  · exact ScrubMask.sub_rel hok (h.expr_rel _)

/-- Map-level scrubbing congruence from `compMapOk target m c = true`. -/
theorem EnvRel.comp_map_eval {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {τ : Ty pqSig}
    {target : ScrubMask} {f : τ.denote → τ.denote}
    {Δ : List (Ty pqSig)} {m : List ScrubMask} {ρ₁ ρ₂ : Env Δ} (h : EnvRel m ρ₁ ρ₂)
    (hTarget : ∀ {x y : τ.denote}, target.Rel x y → x = f y)
    (c : Comp pqxdhOps I Δ τ) (hok : compMapOk target m c = true) :
    c.eval ρ₁ = f <$> c.eval ρ₂ := by
  induction c generalizing m with
  | ret e =>
    rw [comp_ret_eval, comp_ret_eval, map_pure]
    exact congrArg pure (hTarget (h.expr_target_rel e hok))
  | bind c k _ ihk =>
    cases c with
    | ret e =>
      simp only [compMapOk] at hok
      rw [comp_bind_eval, comp_bind_eval, comp_ret_eval, comp_ret_eval, pure_bind, pure_bind]
      exact ihk (h.cons (h.expr_rel e)) hTarget hok
    | _ =>
      have hok' : compOk m _ = true ∧ compMapOk target (.eq :: m) k = true :=
        Bool.and_eq_true _ _ |>.mp hok
      rw [comp_bind_eval, comp_bind_eval]
      exact map_bind_congr_raw f (h.comp_eval _ hok'.1) fun x => ihk (h.cons_eq x) hTarget hok'.2
  | ite b t e iht ihe =>
    simp only [compMapOk, Bool.and_eq_true] at hok
    rw [comp_ite_eval, comp_ite_eval, h.expr_eval b hok.1.1]
    split_ifs
    · exact iht h hTarget hok.1.2
    · exact ihe h hTarget hok.2
  | caseOpt o n s ihn ihs =>
    simp only [compMapOk, Bool.and_eq_true] at hok
    rw [comp_caseOpt_eval, comp_caseOpt_eval, h.expr_eval o hok.1.1]
    cases o.eval ρ₂ with
    | none => exact ihn h hTarget hok.1.2
    | some x => exact ihs (h.cons_eq x) hTarget hok.2
  | caseSum s l r ihl ihr =>
    simp only [compMapOk, Bool.and_eq_true] at hok
    simp only [Comp.eval, h.expr_eval s hok.1.1]
    cases s.eval ρ₂ with
    | inl x => exact ihl (h.cons_eq x) hTarget hok.1.2
    | inr y => exact ihr (h.cons_eq y) hTarget hok.2
  | sample _ _ | query _ _ | iter _ _ _ | findM _ _ _ | anyM _ _ _
  | mapM _ _ _ | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
    cases hok

/-- Combined scrubbing equality and support invariant for two `OracleComp`s. -/
@[expose] def ScrubAndSupp {ι : Type} {S : OracleSpec.{0, 0} ι} {α β : Type}
    (f : α → β) (Q : α → Prop) (m₁ : OracleComp S β) (m₂ : OracleComp S α) : Prop :=
  m₁ = f <$> m₂ ∧ ∀ x ∈ support m₂, Q x

/-- Same-computation pure-bind step whose expression evaluates to concrete mask `kMask`,
abstracting the bound values `a₁ a₂` so unreduced expressions never enter `Env`. -/
theorem scrubAndSupp_letV_mask {ι : Type} {T : OracleSpec.{0} ι} {I : Iface pqSig T}
    {ι' : Type} {T' : OracleSpec.{0, 0} ι'} {φ : QueryImpl T (OracleComp T')}
    {Δ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig} {m : List ScrubMask}
    {ρ₁ ρ₂ : Env Δ} (hEnv : EnvRel m ρ₁ ρ₂)
    (f : τ₂.denote → τ₂.denote) (Q : τ₂.denote → Prop)
    (kMask : ScrubMask) {e : Expr pqxdhOps Δ τ₁}
    (hkMask : exprMask m e = kMask)
    {k : Comp pqxdhOps I (τ₁ :: Δ) τ₂}
    (hk : ∀ a₁ a₂, EnvRel (kMask :: m) (.cons a₁ ρ₁) (.cons a₂ ρ₂) → a₂ = e.eval ρ₂ →
      ScrubAndSupp f Q
        (simulateQ φ (k.eval (.cons a₁ ρ₁)))
        (simulateQ φ (k.eval (.cons a₂ ρ₂)))) :
    ScrubAndSupp f Q
      (simulateQ φ ((Comp.bind (.ret e) k).eval ρ₁))
      (simulateQ φ ((Comp.bind (.ret e) k).eval ρ₂)) := by
  rw [comp_bind_eval, comp_bind_eval, comp_ret_eval, comp_ret_eval, pure_bind, pure_bind]
  exact hk (e.eval ρ₁) (e.eval ρ₂) (hEnv.cons (hkMask ▸ hEnv.expr_rel e)) rfl

/-- Same-computation `Comp.ite` step for `ScrubAndSupp`. -/
theorem scrubAndSupp_iteC {ι : Type} {T : OracleSpec.{0} ι} {I : Iface pqSig T}
    {ι' : Type} {T' : OracleSpec.{0, 0} ι'} {φ : QueryImpl T (OracleComp T')}
    {Δ : List (Ty pqSig)} {τ : Ty pqSig} {ρ₁ ρ₂ : Env Δ}
    (f : τ.denote → τ.denote) (Q : τ.denote → Prop)
    {b : Expr pqxdhOps Δ .bool} {t e : Comp pqxdhOps I Δ τ}
    (hb : b.eval ρ₁ = b.eval ρ₂)
    (ht : b.eval ρ₂ = true → ScrubAndSupp f Q (simulateQ φ (t.eval ρ₁)) (simulateQ φ (t.eval ρ₂)))
    (he : b.eval ρ₂ = false → ScrubAndSupp f Q (simulateQ φ (e.eval ρ₁)) (simulateQ φ (e.eval ρ₂))) :
    ScrubAndSupp f Q
      (simulateQ φ ((Comp.ite b t e).eval ρ₁)) (simulateQ φ ((Comp.ite b t e).eval ρ₂)) := by
  rw [comp_ite_eval, comp_ite_eval, hb]
  cases h : b.eval ρ₂
  · exact he h
  · exact ht h

/-- Same-computation `Comp.caseOpt` step for `ScrubAndSupp` under `EnvRel`. -/
theorem scrubAndSupp_caseOptV {ι : Type} {T : OracleSpec.{0} ι} {I : Iface pqSig T}
    {ι' : Type} {T' : OracleSpec.{0, 0} ι'} {φ : QueryImpl T (OracleComp T')}
    {Δ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig} {m : List ScrubMask}
    {ρ₁ ρ₂ : Env Δ} (hEnv : EnvRel m ρ₁ ρ₂)
    (f : τ₂.denote → τ₂.denote) (Q : τ₂.denote → Prop)
    {o : Expr pqxdhOps Δ (.opt τ₁)} {n : Comp pqxdhOps I Δ τ₂}
    {s : Comp pqxdhOps I (τ₁ :: Δ) τ₂}
    (ho : o.eval ρ₁ = o.eval ρ₂)
    (hn : ScrubAndSupp f Q (simulateQ φ (n.eval ρ₁)) (simulateQ φ (n.eval ρ₂)))
    (hs : ∀ a, EnvRel (.eq :: m) (.cons a ρ₁) (.cons a ρ₂) →
      ScrubAndSupp f Q
        (simulateQ φ (s.eval (.cons a ρ₁)))
        (simulateQ φ (s.eval (.cons a ρ₂)))) :
    ScrubAndSupp f Q
      (simulateQ φ ((Comp.caseOpt o n s).eval ρ₁))
      (simulateQ φ ((Comp.caseOpt o n s).eval ρ₂)) := by
  rw [comp_caseOpt_eval, comp_caseOpt_eval, ho]
  cases o.eval ρ₂ with
  | none => exact hn
  | some a => exact hs a (hEnv.cons_eq a)

/-- Same-computation `Comp.bind` step for `ScrubAndSupp` under `EnvRel` when the bound computation
evaluates identically at `ρ₁` and `ρ₂`. -/
theorem scrubAndSupp_bindV {ι : Type} {T : OracleSpec.{0} ι} {I : Iface pqSig T}
    {ι' : Type} {T' : OracleSpec.{0, 0} ι'} {φ : QueryImpl T (OracleComp T')}
    {Δ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig} {m : List ScrubMask}
    {ρ₁ ρ₂ : Env Δ} (hEnv : EnvRel m ρ₁ ρ₂)
    (f : τ₂.denote → τ₂.denote) (Q : τ₂.denote → Prop)
    {c : Comp pqxdhOps I Δ τ₁} {k : Comp pqxdhOps I (τ₁ :: Δ) τ₂}
    (hc : c.eval ρ₁ = c.eval ρ₂)
    (hk : ∀ a ∈ support (simulateQ φ (c.eval ρ₂)),
      EnvRel (.eq :: m) (.cons a ρ₁) (.cons a ρ₂) →
      ScrubAndSupp f Q
        (simulateQ φ (k.eval (.cons a ρ₁)))
        (simulateQ φ (k.eval (.cons a ρ₂)))) :
    ScrubAndSupp f Q
      (simulateQ φ ((Comp.bind c k).eval ρ₁))
      (simulateQ φ ((Comp.bind c k).eval ρ₂)) := by
  rw [comp_bind_eval, comp_bind_eval]
  refine ⟨sim_map_bind_eq f (congrArg (simulateQ φ) hc)
      fun a ha => (hk a ha (hEnv.cons_eq a)).1, fun x hx => ?_⟩
  rw [simulateQ_bind, mem_support_bind_iff] at hx
  obtain ⟨a, ha, hx⟩ := hx
  exact (hk a ha (hEnv.cons_eq a)).2 x hx

/-- `rootPatchWithShadowC` step for `ScrubAndSupp` under `EnvRel`, pushing `rkOutMask`. -/
theorem scrubAndSupp_rootPatch_env {P : Primitives} {Δ : List (Ty pqSig)} {τ : Ty pqSig}
    {m : List ScrubMask} {ρ₁ ρ₂ : Env Δ} (hEnv : EnvRel m ρ₁ ρ₂)
    (K_ro : ℕ) (f : τ.denote → τ.denote) (Q : τ.denote → Prop)
    {rkE : Expr pqxdhOps Δ (B 32)} {posE : Expr pqxdhOps Δ fgPosTy}
    {rootLE : Expr pqxdhOps Δ (.list rootEntryTy)}
    {rootSessE : Expr pqxdhOps Δ (.list seqRootEntryTy)}
    {rootCtrE : Expr pqxdhOps Δ .nat}
    {k : Comp pqxdhOps pqGapDhIface (rkOutTy :: Δ) τ}
    (hrkOk : (exprMask m rkE).isEq = true)
    (hposOk : (exprMask m posE).isEq = true)
    (hrootLOk : exprMask m rootLE = .rootL)
    (hsessOk : (exprMask m rootSessE).isEq = true)
    (hctrOk : (exprMask m rootCtrE).isEq = true)
    (hrk32 : (rkE.eval ρ₂).length = 32)
    (hpos32 : posIs32 (posE.eval ρ₂) = true)
    (hCanon : ∀ e ∈ rootLE.eval ρ₂, ∀ z c, e.2.1 = Sum.inl (z, c) → c = true → z.length = 32)
    (hSess : ∀ se ∈ rootSessE.eval ρ₂, se.2.1.length = 32 ∧ posIs32 se.2.2.1 = true)
    (hk : ∀ rkOut,
      EnvRel (rkOutMask :: m) (.cons (scrubRkOut rkOut) ρ₁) (.cons rkOut ρ₂) →
      (∀ e ∈ rkOut.2.1, ∀ z c, e.2.1 = Sum.inl (z, c) → c = true → z.length = 32) →
      (∀ se ∈ rkOut.2.2.1, se.2.1.length = 32 ∧ posIs32 se.2.2.1 = true) →
      ScrubAndSupp f Q
        (simulateQ (primElimL gapDhOracleSpec P) (k.eval (.cons (scrubRkOut rkOut) ρ₁)))
        (simulateQ (primElimL gapDhOracleSpec P) (k.eval (.cons rkOut ρ₂)))) :
    ScrubAndSupp f Q
      (simulateQ (primElimL gapDhOracleSpec P)
        ((Comp.bind (rootPatchWithShadowC K_ro rkE posE rootLE rootSessE rootCtrE) k).eval ρ₁))
      (simulateQ (primElimL gapDhOracleSpec P)
        ((Comp.bind (rootPatchWithShadowC K_ro rkE posE rootLE rootSessE rootCtrE) k).eval ρ₂)) := by
  have hRootEq : rootLE.eval ρ₁ = (rootLE.eval ρ₂).map scrubRootEntry := by
    have hr := hEnv.expr_rel rootLE
    rw [hrootLOk] at hr
    rcases hr with ⟨_, hr⟩
    exact hr
  have hRp := rootPatchWithShadowC_scrub_and_supp (P := P) K_ro
    rkE posE rootLE rootSessE rootCtrE ρ₁ rkE posE rootLE rootSessE rootCtrE ρ₂
    (hEnv.expr_eval rkE hrkOk) (hEnv.expr_eval posE hposOk) hRootEq
    (hEnv.expr_eval rootSessE hsessOk) (hEnv.expr_eval rootCtrE hctrOk)
    hrk32 hpos32 hCanon hSess
  rw [comp_bind_eval, comp_bind_eval]
  refine ⟨sim_map_bind_map scrubRkOut f hRp.1 fun rkOut hrkOut =>
      let ⟨hc, hs⟩ := hRp.2 rkOut hrkOut
      (hk rkOut (hEnv.cons (rkOutMask_rel_scrub rkOut)) hc hs).1, fun x hx => ?_⟩
  rw [simulateQ_bind, mem_support_bind_iff] at hx
  obtain ⟨rkOut, hrkOut, hx⟩ := hx
  let ⟨hc, hs⟩ := hRp.2 rkOut hrkOut
  exact (hk rkOut (hEnv.cons (rkOutMask_rel_scrub rkOut)) hc hs).2 x hx

/-- Combine a raw `Comp.eval` map congruence and a raw `CompRetInLast` support proof into
`ScrubAndSupp` under `simulateQ`. -/
theorem scrubAndSupp_of_raw_compRetInLast {P : Primitives} {Δ : List (Ty pqSig)} {τ : Ty pqSig}
    {f : τ.denote → τ.denote} {Q : τ.denote → Prop}
    {c : Comp pqxdhOps pqGapDhIface Δ τ} {ρ₁ ρ₂ : Env Δ}
    (hMap : c.eval ρ₁ = f <$> c.eval ρ₂)
    (hRet : CompRetInLast (fun x => BoxP (Q x)) c ρ₂) :
    ScrubAndSupp f Q
      (simulateQ (primElimL gapDhOracleSpec P) (c.eval ρ₁))
      (simulateQ (primElimL gapDhOracleSpec P) (c.eval ρ₂)) :=
  ⟨by rw [hMap, simulateQ_map],
   fun x hx => supp_of_compRetInLast_box c ρ₂ hRet x (mem_support_simulateQ _ _ hx)⟩

/-- Decidable checker for `n` linear spine steps (`.bind`, `.ite` aborting on `then`, `.caseOpt`
aborting on `none`), verifying `compOk`/`exprMask` on the spine and `compMapOk target` on every
abort branch in a single `rfl` with O(1) proof-term size. -/
@[expose] def sasPrefixOk {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {τ : Ty pqSig}
    (target : ScrubMask) : ℕ → {Δ : List (Ty pqSig)} → List ScrubMask → Comp pqxdhOps I Δ τ → Bool
  | 0, _, _, _ => true
  | n + 1, _, m, .bind c k => compOk m c && sasPrefixOk target n (.eq :: m) k
  | n + 1, _, m, .ite b t e =>
      (exprMask m b).isEq && compMapOk target m t && sasPrefixOk target n m e
  | n + 1, _, m, .caseOpt o kn ks =>
      (exprMask m o).isEq && compMapOk target m kn && sasPrefixOk target n (.eq :: m) ks
  | _ + 1, _, _, _ => false

/-- Remaining `ScrubAndSupp` goal after walking `n` linear spine steps under `EnvRel`, requiring
`CompRetInLast` on each abort branch and `ScrubAndSupp` only at depth `n`. -/
@[expose] def SasGoal (P : Primitives) {τ : Ty pqSig}
    (f : τ.denote → τ.denote) (Q : τ.denote → Prop) :
    ℕ → {Δ : List (Ty pqSig)} → List ScrubMask → Comp pqxdhOps pqGapDhIface Δ τ →
      Env Δ → Env Δ → Prop
  | 0, _, m, c, ρ₁, ρ₂ =>
      EnvRel m ρ₁ ρ₂ →
      ScrubAndSupp f Q
        (simulateQ (primElimL gapDhOracleSpec P) (c.eval ρ₁))
        (simulateQ (primElimL gapDhOracleSpec P) (c.eval ρ₂))
  | n + 1, _, m, .bind _ k, ρ₁, ρ₂ =>
      ∀ a, SasGoal P f Q n (.eq :: m) k (.cons a ρ₁) (.cons a ρ₂)
  | n + 1, _, m, .ite _ t e, ρ₁, ρ₂ =>
      CompRetInLast (fun x => BoxP (Q x)) t ρ₂ ∧ SasGoal P f Q n m e ρ₁ ρ₂
  | n + 1, _, m, .caseOpt _ kn ks, ρ₁, ρ₂ =>
      CompRetInLast (fun x => BoxP (Q x)) kn ρ₂ ∧
      ∀ a, SasGoal P f Q n (.eq :: m) ks (.cons a ρ₁) (.cons a ρ₂)
  | _ + 1, _, _, _, _, _ => True

/-- Advance `n` linear spine steps of a same-computation `ScrubAndSupp` goal in O(1) proof-term
size using `sasPrefixOk`. -/
theorem scrubAndSupp_sasStepN {P : Primitives} {τ : Ty pqSig}
    {target : ScrubMask} {f : τ.denote → τ.denote}
    (hTarget : ∀ {x y : τ.denote}, target.Rel x y → x = f y)
    (Q : τ.denote → Prop) :
    ∀ (n : ℕ) {Δ : List (Ty pqSig)} (m : List ScrubMask)
      (c : Comp pqxdhOps pqGapDhIface Δ τ) {ρ₁ ρ₂ : Env Δ},
      EnvRel m ρ₁ ρ₂ →
      sasPrefixOk target n m c = true →
      SasGoal P f Q n m c ρ₁ ρ₂ →
      ScrubAndSupp f Q
        (simulateQ (primElimL gapDhOracleSpec P) (c.eval ρ₁))
        (simulateQ (primElimL gapDhOracleSpec P) (c.eval ρ₂))
  | 0, _, _, _, _, _, hEnv, _, hGoal => hGoal hEnv
  | n + 1, _, m, .bind c k, ρ₁, ρ₂, hEnv, hok, hGoal => by
      simp only [sasPrefixOk, Bool.and_eq_true] at hok
      rw [comp_bind_eval, comp_bind_eval]
      refine ⟨sim_map_bind_eq f (congrArg _ (hEnv.comp_eval c hok.1)) fun a _ =>
          (scrubAndSupp_sasStepN hTarget Q n (.eq :: m) k (hEnv.cons_eq a) hok.2 (hGoal a)).1,
        fun x hx => ?_⟩
      rw [simulateQ_bind, mem_support_bind_iff] at hx
      obtain ⟨a, _, hx⟩ := hx
      exact (scrubAndSupp_sasStepN hTarget Q n (.eq :: m) k (hEnv.cons_eq a) hok.2 (hGoal a)).2 x hx
  | n + 1, _, m, .ite b t e, ρ₁, ρ₂, hEnv, hok, hGoal => by
      simp only [sasPrefixOk, Bool.and_eq_true] at hok
      rw [comp_ite_eval, comp_ite_eval, hEnv.expr_eval b hok.1.1]
      split_ifs
      · exact scrubAndSupp_of_raw_compRetInLast (hEnv.comp_map_eval hTarget t hok.1.2) hGoal.1
      · exact scrubAndSupp_sasStepN hTarget Q n m e hEnv hok.2 hGoal.2
  | n + 1, _, m, .caseOpt o kn ks, ρ₁, ρ₂, hEnv, hok, hGoal => by
      simp only [sasPrefixOk, Bool.and_eq_true] at hok
      rw [comp_caseOpt_eval, comp_caseOpt_eval, hEnv.expr_eval o hok.1.1]
      cases o.eval ρ₂ with
      | none => exact scrubAndSupp_of_raw_compRetInLast (hEnv.comp_map_eval hTarget kn hok.1.2) hGoal.1
      | some a =>
          exact scrubAndSupp_sasStepN hTarget Q n (.eq :: m) ks (hEnv.cons_eq a) hok.2 (hGoal.2 a)
  | _ + 1, _, _, .ret _, _, _, _, hok, _ | _ + 1, _, _, .sample _ _, _, _, _, hok, _
  | _ + 1, _, _, .query _ _, _, _, _, hok, _ | _ + 1, _, _, .caseSum _ _ _, _, _, _, hok, _
  | _ + 1, _, _, .iter _ _ _, _, _, _, hok, _ | _ + 1, _, _, .findM _ _ _, _, _, _, hok, _
  | _ + 1, _, _, .anyM _ _ _, _, _, _, hok, _ | _ + 1, _, _, .mapM _ _ _, _, _, _, hok, _
  | _ + 1, _, _, .consumeFirstM _ _ _ _, _, _, _, hok, _
  | _ + 1, _, _, .foldM _ _ _ _, _, _, _, hok, _ => by cases hok

/-- Peel a head `letV` on both sides of `ScrubAndSupp` without scanning the continuation AST. -/
theorem sas_letV {P : Primitives} {Γ₀ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig}
    {f : τ₂.denote → τ₂.denote} {Q : τ₂.denote → Prop}
    {e : Expr pqxdhOps Γ₀ τ₁}
    {k : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps pqGapDhIface (τ₁ :: Γ₀) τ₂} {ρ₁ ρ₂ : Env Γ₀}
    (a₁ a₂ : τ₁.denote) (h₁ : e.eval ρ₁ = a₁) (h₂ : e.eval ρ₂ = a₂)
    (hk : ScrubAndSupp f Q
      (simulateQ (primElimL gapDhOracleSpec P) ((k .zero).eval (.cons a₁ ρ₁)))
      (simulateQ (primElimL gapDhOracleSpec P) ((k .zero).eval (.cons a₂ ρ₂)))) :
    ScrubAndSupp f Q
      (simulateQ (primElimL gapDhOracleSpec P) ((letV e k).eval ρ₁))
      (simulateQ (primElimL gapDhOracleSpec P) ((letV e k).eval ρ₂)) := by
  rw [letV_eval_eq e a₁ h₁ k, letV_eval_eq e a₂ h₂ k]
  exact hk

/-- Return type of `fgSend2ShadowC` and `fgRecvShadowB` session legs. -/
abbrev sessOutTy : Ty pqSig := .prod authRespTy (.prod fgSimTy sessAuxLegTy)

/-- Scrub the `fgSimTy` component of a `sessOutTy` value. -/
@[expose] def scrubSessOut (r : sessOutTy.denote) : sessOutTy.denote :=
  (r.1, (scrubSim r.2.1, r.2.2))

/-- Full shadow invariant (`AuthSimFullInv` plus `rootSess` 32-byte lengths) carried by `sessOutTy`. -/
@[expose] def SessFullInv (P : Primitives) (r : sessOutTy.denote) : Prop :=
  AuthSimFullInv P r.2.1 ∧
  ∀ se ∈ r.2.2.2.2.1, se.2.1.length = 32 ∧ posIs32 se.2.2.1 = true

/-! ### Remaining core arms (`roQuery`, `revealDh`, `initPrin`, `corrupt`, `genOPK`,
`registerKey`, `genSPK`, `send`, `recv`) -/

private theorem liftExpr2_sim_scrub {τ : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [fgSimTy, τ] fgSimTy)
    (hok : ScrubMask.sub fgSimTy (exprMask [simMask, .eq] e) simMask = true)
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (argE : Expr pqAtomicOps Γ (embedTy τ)) (ρ₁ ρ₂ : Env Γ)
    (hSim : simE.eval ρ₁ = scrubSimAtom (simE.eval ρ₂)) (hArg : argE.eval ρ₁ = argE.eval ρ₂) :
    (liftExpr2 e simE argE).eval ρ₁ = scrubSimAtom ((liftExpr2 e simE argE).eval ρ₂) := by
  rw [liftExpr2_eval, liftExpr2_eval, hSim, hArg, projVal_scrubSimAtom, scrubSimAtom_embedVal]
  refine congrArg (embedVal fgSimTy) (eq_scrubSim_of_simMask (ScrubMask.sub_rel hok ?_))
  exact (EnvRel.nil.cons (k := .eq) rfl |>.cons (simMask_rel_scrub _)).expr_rel e

private theorem simPrependFgAndLogE_fullInv {P : Primitives} {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (pkSecDkE : Expr pqAtomicOps Γ
      (.prod (embedTy patchKeyTy) (.prod (PB 192) (embedTy drKeyTy)))) (ρ : Env Γ)
    (hSim : AuthSimFullInv P (projVal fgSimTy (simE.eval ρ)))
    (hDk : (projVal drKeyTy (pkSecDkE.eval ρ).2.2).1.length = 32) :
    AuthSimFullInv P (projVal fgSimTy ((simPrependFgAndLogE simE pkSecDkE).eval ρ)) := by
  unfold simPrependFgAndLogE
  rw [liftExpr2_eval, projVal_embedVal]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [fsUpd, fsBase, Var.vz, Var.vs, Expr.eval]
    simp only [ckx_get_succ, ckx_get_zero]
    exact hSim.1
  · intro e he
    dsimp only [fsUpd, fsL, Var.vz, Var.vs, Expr.eval] at he
    simp only [ckx_get_succ, ckx_get_zero] at he
    exact (List.mem_cons.mp he).elim (fun h => h ▸ hDk) (hSim.2.1 e)
  · dsimp only [fsUpd, fsRootL, Var.vz, Var.vs, Expr.eval]
    simp only [ckx_get_zero]
    exact hSim.2.2

private theorem simPrependLogE_fullInv {P : Primitives} {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (secE : Expr pqAtomicOps Γ (PB 192)) (ρ : Env Γ)
    (hSim : AuthSimFullInv P (projVal fgSimTy (simE.eval ρ))) :
    AuthSimFullInv P (projVal fgSimTy ((simPrependLogE simE secE).eval ρ)) := by
  unfold simPrependLogE
  rw [liftExpr2_eval, projVal_embedVal]
  exact hSim

private theorem simPrependRawAndLogE_fullInv {P : Primitives} {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (secDkE : Expr pqAtomicOps Γ (.prod (PB 192) (embedTy drKeyTy))) (ρ : Env Γ)
    (hSim : AuthSimFullInv P (projVal fgSimTy (simE.eval ρ))) :
    AuthSimFullInv P (projVal fgSimTy ((simPrependRawAndLogE simE secDkE).eval ρ)) := by
  unfold simPrependRawAndLogE
  rw [liftExpr2_eval, projVal_embedVal]
  exact hSim

attribute [local irreducible] AuthGapDhK.roParsedPrePosC AuthGapDhK.fgSessScanC
  AuthCoreK.aDrKeyAtomicE AuthGapDhK.simPrependLogE
  AuthGapDhK.simPrependRawAndLogE AuthGapDhK.simPrependFgAndLogE in
private theorem fgCoreArm_roQuery_pres (P : Primitives) (F : AuthKindFuels)
    {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (secE : Expr pqAtomicOps Γ (PB 192)) (ρ₂ : Env Γ)
    (hSimInv : AuthSimFullInv P (projVal fgSimTy (simE.eval ρ₂)))
    (hAuxInv : AuxRootSess32Inv (auxE.eval ρ₂)) :
    ∀ r ∈ support (simulateQ (primElimL AuthSpecC P)
        ((fgCoreArm_roQuery F simE sigBE auxE secE).eval ρ₂)),
      AuthSimFullInv P (projVal fgSimTy r.2.1.1) ∧ AuxRootSess32Inv r.2.2 := by
  intro r hr0
  have hr := mem_support_simulateQ (primElimL AuthSpecC P) _ hr0
  clear hr0
  unfold fgCoreArm_roQuery at hr
  rw [comp_bind_eval, comp_ret_eval, pure_bind, comp_bind_eval, mem_support_bind_iff] at hr
  obtain ⟨pkOpt, _, hr⟩ := hr
  rw [comp_caseOpt_eval] at hr
  dsimp only [Expr.eval, Expr.v0] at hr
  simp only [ckx_get_zero] at hr
  cases pkOpt with
  | none =>
    revert r hr
    apply supp_of_compRetInLast_box
    dsimp only [CompRetInLast]
    repeat' first | apply And.intro | intro _
    · exact ⟨⟨simPrependRawAndLogE_fullInv _ _ _ hSimInv, hAuxInv⟩⟩
    · exact ⟨⟨simPrependLogE_fullInv _ _ _ hSimInv, hAuxInv⟩⟩
  | some pkA =>
    dsimp only [] at hr
    rw [comp_bind_eval, mem_support_bind_iff] at hr
    obtain ⟨sr, _, hr⟩ := hr
    rw [comp_bind_eval, mem_support_bind_iff] at hr
    obtain ⟨scanOpt, _, hr⟩ := hr
    rw [comp_caseOpt_eval] at hr
    dsimp only [Expr.eval, Expr.v0] at hr
    simp only [ckx_get_zero] at hr
    cases scanOpt with
    | some _ =>
      dsimp only [] at hr
      rw [comp_ret_eval, support_pure, Set.mem_singleton_iff] at hr
      subst hr
      exact ⟨simPrependLogE_fullInv _ _ _ hSimInv, hAuxInv⟩
    | none =>
      dsimp only [] at hr
      rw [comp_caseOpt_eval] at hr
      dsimp only [Expr.eval, Expr.v1] at hr
      simp only [ckx_get_succ, ckx_get_zero] at hr
      cases hsr : sr.1 with
      | some _ =>
        rw [hsr] at hr
        dsimp only [] at hr
        rw [comp_ret_eval, support_pure, Set.mem_singleton_iff] at hr
        subst hr
        exact ⟨simPrependLogE_fullInv _ _ _ hSimInv, hAuxInv⟩
      | none =>
        rw [hsr] at hr
        dsimp only [] at hr
        rw [comp_bind_eval, mem_support_bind_iff] at hr
        obtain ⟨dk, hdk, hr⟩ := hr
        rw [comp_bind_eval, mem_support_bind_iff] at hr
        obtain ⟨_, _, hr⟩ := hr
        rw [comp_ret_eval, support_pure, Set.mem_singleton_iff] at hr
        subst hr
        exact ⟨simPrependFgAndLogE_fullInv _ _ _ hSimInv (liftGdh0_sampleDrKey96C_rk_len_32 _ hdk),
          hAuxInv⟩

set_option linter.constructorNameAsVariable false in
attribute [local irreducible] AuthGapDhK.roParsedPrePosC AuthGapDhK.fgSessScanC in
private theorem fgCoreArm_roQuery_scrub_and_pres (P : Primitives) (F : AuthKindFuels)
    {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (secE : Expr pqAtomicOps Γ (PB 192)) (ρ₁ ρ₂ : Env Γ)
    (hSimScrub : simE.eval ρ₁ = scrubSimAtom (simE.eval ρ₂))
    (hSigB : sigBE.eval ρ₁ = sigBE.eval ρ₂)
    (hAuxEq : auxE.eval ρ₁ = auxE.eval ρ₂)
    (hSecEq : secE.eval ρ₁ = secE.eval ρ₂)
    (hSimInv : AuthSimFullInv P (projVal fgSimTy (simE.eval ρ₂)))
    (hAuxInv : AuxRootSess32Inv (auxE.eval ρ₂)) :
    CoreArmStep P (fgCoreArm_roQuery F simE sigBE auxE secE)
      (fgCoreArm_roQuery F simE sigBE auxE secE) ρ₁ ρ₂ := by
  let secB192E := aop (.pbytesToBytes 192) secE
  let tupTy : Ty pqAtomicSig :=
    .prod (embedTy fgSimTy)
      (.prod .nat (.prod fgAuthShadowAuxTy (.prod (PB 192) (AtomB 192))))
  let tup₁ : tupTy.denote :=
    (scrubSimAtom (simE.eval ρ₂), (sigBE.eval ρ₂, (auxE.eval ρ₂, (secE.eval ρ₂, secB192E.eval ρ₂))))
  let tup₂ : tupTy.denote :=
    (simE.eval ρ₂, (sigBE.eval ρ₂, (auxE.eval ρ₂, (secE.eval ρ₂, secB192E.eval ρ₂))))
  have hSecB192Eq : secB192E.eval ρ₁ = secB192E.eval ρ₂ := by
    dsimp only [secB192E, aop, Expr.eval]
    rw [hSecEq]
  have ht₁ : (Expr.pair simE (.pair sigBE (.pair auxE (.pair secE secB192E)))).eval ρ₁ = tup₁ := by
    dsimp only [Expr.eval, tup₁]
    rw [hSimScrub, hSigB, hAuxEq, hSecEq, hSecB192Eq]
  have ht₂ : (Expr.pair simE (.pair sigBE (.pair auxE (.pair secE secB192E)))).eval ρ₂ = tup₂ := rfl
  refine ⟨.of_eq ((congrArg (simulateQ (primElimL AuthSpecC P)) ?_).trans
      (simulateQ_map (primElimL AuthSpecC P) _ scrubCoreOut)),
    fgCoreArm_roQuery_pres P F simE sigBE auxE secE ρ₂ hSimInv hAuxInv⟩
  have hRet : ∀ {Δ : List (Ty pqAtomicSig)} {ρa ρb : Env Δ}
      {dkE : Expr pqAtomicOps Δ (embedTy drKeyTy)} {τ : Ty pqSig}
      {e : Expr pqxdhOps [fgSimTy, τ] fgSimTy} {sE : Expr pqAtomicOps Δ (embedTy fgSimTy)}
      {argE : Expr pqAtomicOps Δ (embedTy τ)} {bE : Expr pqAtomicOps Δ .nat}
      {aE : Expr pqAtomicOps Δ fgAuthShadowAuxTy},
      dkE.eval ρa = dkE.eval ρb → ScrubMask.sub fgSimTy (exprMask [simMask, .eq] e) simMask = true →
      sE.eval ρa = scrubSimAtom (sE.eval ρb) → argE.eval ρa = argE.eval ρb →
      bE.eval ρa = bE.eval ρb → aE.eval ρa = aE.eval ρb →
      (Comp.ret (I := pqAuthSigAndDdhIface)
        (.pair (AuthCoreK.aDrKeyAtomicE dkE) (.pair (.pair (liftExpr2 e sE argE) bE) aE))).eval ρa =
        scrubCoreOut <$> (Comp.ret (I := pqAuthSigAndDdhIface)
          (.pair (AuthCoreK.aDrKeyAtomicE dkE) (.pair (.pair (liftExpr2 e sE argE) bE) aE))).eval ρb := by
    intro _ _ _ _ _ _ _ _ _ _ hdk hok hs harg hb ha
    rw [comp_ret_eval, comp_ret_eval, map_pure]
    dsimp only [AuthCoreK.aDrKeyAtomicE, Expr.eval, scrubCoreOut]
    rw [liftExpr1_eval, liftExpr1_eval, hdk, liftExpr2_sim_scrub _ hok _ _ _ _ hs harg, hb, ha]
  unfold fgCoreArm_roQuery
  rw [comp_bind_eval, comp_bind_eval, comp_ret_eval, comp_ret_eval, pure_bind, pure_bind,
    ht₁, ht₂, comp_bind_eval, comp_bind_eval]
  refine map_bind_congr_raw scrubCoreOut (by
    rw [liftGdh1_eval, liftGdh1_eval]
    rfl) fun pkOpt => ?_
  rw [comp_caseOpt_eval]
  conv_rhs => rw [comp_caseOpt_eval]
  cases pkOpt with
  | none =>
    rw [comp_bind_eval, comp_bind_eval]
    refine map_bind_congr_raw scrubCoreOut (avlSearchB192C_eval_congr F.K_cap rfl rfl) fun sr => ?_
    rw [comp_caseOpt_eval]
    conv_rhs => rw [comp_caseOpt_eval]
    rcases sr with ⟨_ | v0, srPath⟩
    · rw [comp_bind_eval, comp_bind_eval]
      refine map_bind_congr_raw scrubCoreOut (by rw [liftGdh0_eval, liftGdh0_eval]) fun _ => ?_
      rw [comp_bind_eval, comp_bind_eval]
      exact map_bind_congr_raw scrubCoreOut (avlInsertAtPathC_eval_congr F.K_cap rfl rfl rfl rfl) fun _ =>
        hRet rfl rfl rfl rfl rfl rfl
    · exact hRet rfl rfl rfl rfl rfl rfl
  | some pkA =>
    rw [comp_bind_eval, comp_bind_eval]
    refine map_bind_congr_raw scrubCoreOut (avlSearchB192C_eval_congr F.K_cap rfl rfl) fun sr => ?_
    rw [comp_bind_eval, comp_bind_eval]
    refine map_bind_congr_raw scrubCoreOut (by
      rw [liftGdh1_eval, liftGdh1_eval]
      rfl) fun scanOpt => ?_
    rw [comp_caseOpt_eval]
    conv_rhs => rw [comp_caseOpt_eval]
    cases scanOpt with
    | some _ => exact hRet rfl rfl rfl rfl rfl rfl
    | none =>
      rw [comp_caseOpt_eval]
      conv_rhs => rw [comp_caseOpt_eval]
      rcases sr with ⟨_ | v0, srPath⟩
      · rw [comp_bind_eval, comp_bind_eval]
        refine map_bind_congr_raw scrubCoreOut (by rw [liftGdh0_eval, liftGdh0_eval]) fun _ => ?_
        rw [comp_bind_eval, comp_bind_eval]
        exact map_bind_congr_raw scrubCoreOut (avlInsertAtPathC_eval_congr F.K_cap rfl rfl rfl rfl) fun _ =>
          hRet rfl rfl rfl rfl rfl rfl
      · exact hRet rfl rfl rfl rfl rfl rfl

private theorem fgCoreArm_revealDh_scrub_and_pres (P : Primitives)
    {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy) (ρ₁ ρ₂ : Env Γ)
    (hSimScrub : simE.eval ρ₁ = scrubSimAtom (simE.eval ρ₂))
    (hSigB : sigBE.eval ρ₁ = sigBE.eval ρ₂)
    (hAuxEq : auxE.eval ρ₁ = auxE.eval ρ₂)
    (hSimInv : AuthSimFullInv P (projVal fgSimTy (simE.eval ρ₂)))
    (hAuxInv : AuxRootSess32Inv (auxE.eval ρ₂)) :
    CoreArmStep P (fgCoreArm_revealDh simE sigBE auxE)
      (fgCoreArm_revealDh simE sigBE auxE) ρ₁ ρ₂ := by
  refine ⟨.of_eq ?_, fun r hr => ?_⟩
  · unfold fgCoreArm_revealDh
    rw [comp_ret_eval, comp_ret_eval, simulateQ_pure, simulateQ_pure, map_pure]
    dsimp only [aNoneAtomicE, Expr.eval, scrubCoreOut]
    rw [hSimScrub, hSigB, hAuxEq]
  · rw [mem_ret_sim hr]
    exact ⟨hSimInv, hAuxInv⟩

/-- Combine `AuthCoinDropRel` and `ScrubAndSupp` on a `pqGapDhIface` leg into a `liftGdh1`-level
`AuthCoinDropRel` (mapped by `scrubW`) and support preservation (`Q (projVal out w)`). -/
theorem liftGdh1_rel_and_supp {P : Primitives} {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    {cH c : Comp pqxdhOps pqGapDhIface [a] out}
    (argE : Expr pqAtomicOps Γ (embedTy a)) (ρ₁ ρ₂ : Env Γ) (a₁ a₂ : a.denote)
    (f : out.denote → out.denote) (scrubW : (embedTy out).denote → (embedTy out).denote)
    (Q : out.denote → Prop)
    (hInp₁ : projVal a (argE.eval ρ₁) = a₁) (hInp₂ : projVal a (argE.eval ρ₂) = a₂)
    (hComm : ∀ r, embedVal out (f r) = scrubW (embedVal out r))
    (hDrop : AuthCoinDropRel
      (simulateQ (primElimL gapDhOracleSpec P) (cH.eval (.cons a₁ .nil)))
      (simulateQ (primElimL gapDhOracleSpec P) (c.eval (.cons a₁ .nil))))
    (hSS : ScrubAndSupp f Q
      (simulateQ (primElimL gapDhOracleSpec P) (c.eval (.cons a₁ .nil)))
      (simulateQ (primElimL gapDhOracleSpec P) (c.eval (.cons a₂ .nil)))) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P) ((liftGdh1 cH argE).eval ρ₁))
      (scrubW <$> simulateQ (primElimL AuthSpecC P) ((liftGdh1 c argE).eval ρ₂)) ∧
    ∀ w ∈ support (simulateQ (primElimL AuthSpecC P) ((liftGdh1 c argE).eval ρ₂)),
      Q (projVal out w) := by
  refine ⟨?_, fun w hw => ?_⟩
  · change AuthCoinDropRel (X := sigAndDdhSpec)
      (simulateQ (primElimL sigAndDdhSpec P) ((liftGdh1 cH argE).eval ρ₁))
      (scrubW <$> simulateQ (primElimL sigAndDdhSpec P) ((liftGdh1 c argE).eval ρ₂))
    rw [liftGdh1_eval, liftGdh1_eval, simulateQ_map, simulateQ_map,
      liftGdhToSign_elim, liftGdhToSign_elim, hInp₁, hInp₂, Functor.map_map,
      show (fun a => scrubW (embedVal out a)) = embedVal out ∘ f from funext fun r => (hComm r).symm]
    have h := (liftGdhToSign_coinDropRel (.trans _ _ _ hDrop (.of_eq hSS.1))).map (embedVal out)
    rwa [liftGdhToSign_map, Functor.map_map] at h
  · obtain ⟨rL, hrL, rfl⟩ := mem_sim_liftGdh1C hw
    rw [projVal_embedVal]
    exact hSS.2 rL (hInp₂ ▸ hrL)

private theorem coreArm_bindRet_step {P : Primitives} {Γ : List (Ty pqAtomicSig)}
    {pTy wTy : Ty pqAtomicSig} (preE : Expr pqAtomicOps Γ pTy)
    (liftH liftC : Comp pqAtomicOps pqAuthSigAndDdhIface (pTy :: Γ) wTy)
    (postE : Expr pqAtomicOps (wTy :: pTy :: Γ) fgCoreOutTy) (ρ₁ ρ₂ : Env Γ)
    (scrubW : wTy.denote → wTy.denote) (InvW : wTy.denote → Prop)
    (hRel : AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P) (liftH.eval (.cons (preE.eval ρ₁) ρ₁)))
      (scrubW <$> simulateQ (primElimL AuthSpecC P) (liftC.eval (.cons (preE.eval ρ₂) ρ₂))))
    (hSupp : ∀ w ∈ support (simulateQ (primElimL AuthSpecC P)
        (liftC.eval (.cons (preE.eval ρ₂) ρ₂))), InvW w)
    (hPostScrub : ∀ w,
      postE.eval (.cons (scrubW w) (.cons (preE.eval ρ₁) ρ₁)) =
        scrubCoreOut (postE.eval (.cons w (.cons (preE.eval ρ₂) ρ₂))))
    (hPostInv : ∀ w, InvW w →
      AuthSimFullInv P (projVal fgSimTy (postE.eval (.cons w (.cons (preE.eval ρ₂) ρ₂))).2.1.1) ∧
      AuxRootSess32Inv (postE.eval (.cons w (.cons (preE.eval ρ₂) ρ₂))).2.2) :
    CoreArmStep P
      (.bind (.ret preE) (.bind liftH (.ret postE)))
      (.bind (.ret preE) (.bind liftC (.ret postE))) ρ₁ ρ₂ := by
  refine ⟨?_, fun r hr => ?_⟩
  · rw [comp_bind_eval, comp_bind_eval, comp_ret_eval, comp_ret_eval, pure_bind, pure_bind,
      comp_bind_eval, comp_bind_eval, simulateQ_bind, simulateQ_bind]
    refine .trans _ _ _ (hRel.bind_left _) (.of_eq ?_)
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, comp_ret_eval, simulateQ_pure,
      Function.comp_def]
    exact bind_congr_eq rfl fun w => congrArg pure (hPostScrub w)
  · rw [comp_bind_eval, comp_ret_eval, pure_bind, comp_bind_eval, simulateQ_bind,
      mem_support_bind_iff] at hr
    obtain ⟨w, hw, hr⟩ := hr
    rw [mem_ret_sim hr]
    exact hPostInv w (hSupp w hw)

private theorem coreArm_liftGdh1_mapOk {P : Primitives} {a : Ty pqSig}
    {Γ : List (Ty pqAtomicSig)} (k : ScrubMask)
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (legC : Comp pqxdhOps pqGapDhIface [a] (.prod authRespTy fgSimTy))
    (argE : Expr pqAtomicOps (.prod .nat fgAuthShadowAuxTy :: Γ) (embedTy a))
    (ρ₁ ρ₂ : Env Γ) (a₁ a₂ : a.denote)
    (hSigB : sigBE.eval ρ₁ = sigBE.eval ρ₂) (hAuxEq : auxE.eval ρ₁ = auxE.eval ρ₂)
    (hAux : AuxRootSess32Inv (auxE.eval ρ₂))
    (hInp₁ : projVal a (argE.eval (.cons ((sigBE.pair auxE).eval ρ₁) ρ₁)) = a₁)
    (hInp₂ : projVal a (argE.eval (.cons ((sigBE.pair auxE).eval ρ₂) ρ₂)) = a₂)
    (hArgRel : k.Rel a₁ a₂)
    (hMapOk : compMapOk pairSimMask [k] legC = true)
    (hPres : ∀ rL ∈ support (simulateQ (primElimL gapDhOracleSpec P) (legC.eval (.cons a₂ .nil))),
      AuthSimFullInv P rL.2) :
    let postE : Expr pqAtomicOps
      (embedTy (.prod authRespTy fgSimTy) :: .prod .nat fgAuthShadowAuxTy :: Γ) fgCoreOutTy :=
      .pair (.fst .v0) (.pair (.pair (.snd .v0) (.fst .v1)) (.snd .v1))
    CoreArmStep P
      (.bind (.ret (.pair sigBE auxE)) (.bind (liftGdh1 legC argE) (.ret postE)))
      (.bind (.ret (.pair sigBE auxE)) (.bind (liftGdh1 legC argE) (.ret postE))) ρ₁ ρ₂ := by
  have hScrub := (EnvRel.nil.cons hArgRel).comp_map_eval eq_pairSim_of_mask legC hMapOk
  have ⟨hRel, hSupp⟩ := liftGdh1_rel_and_supp (P := P) (cH := legC) (c := legC) argE
    (.cons ((sigBE.pair auxE).eval ρ₁) ρ₁) (.cons ((sigBE.pair auxE).eval ρ₂) ρ₂) a₁ a₂
    (Prod.map id scrubSim) (fun w => (w.1, scrubSimAtom w.2)) (fun r => AuthSimFullInv P r.2)
    hInp₁ hInp₂ (fun r => congrArg (embedVal authRespTy r.1, ·) (scrubSimAtom_embedVal r.2).symm)
    (.refl _) ⟨by rw [hScrub, simulateQ_map], hPres⟩
  exact coreArm_bindRet_step (.pair sigBE auxE) (liftGdh1 legC argE) (liftGdh1 legC argE) _ ρ₁ ρ₂
    _ _ hRel hSupp
    (fun w => by
      dsimp only [Expr.eval, Expr.v0, Expr.v1, scrubCoreOut]
      simp only [ckx_get_succ, ckx_get_zero, hSigB, hAuxEq])
    (fun w hw => ⟨hw, hAux⟩)

private theorem fgCoreArm_initPrin_scrub_and_pres (P : Primitives) (F : AuthKindFuels)
    {Γ : List (Ty pqAtomicSig)}
    (paE : Expr pqAtomicOps Γ (embedTy a1gParams2Ty))
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (uE : Expr pqAtomicOps Γ .nat) (ρ₁ ρ₂ : Env Γ)
    (hPaEq : paE.eval ρ₁ = paE.eval ρ₂)
    (hSimScrub : simE.eval ρ₁ = scrubSimAtom (simE.eval ρ₂))
    (hSigB : sigBE.eval ρ₁ = sigBE.eval ρ₂)
    (hAuxEq : auxE.eval ρ₁ = auxE.eval ρ₂)
    (hUEq : uE.eval ρ₁ = uE.eval ρ₂)
    (hPa : AuthParamsBaseInv P (projVal a1gParams2Ty (paE.eval ρ₂)))
    (hSimInv : AuthSimFullInv P (projVal fgSimTy (simE.eval ρ₂)))
    (hAuxInv : AuxRootSess32Inv (auxE.eval ρ₂)) :
    CoreArmStep P (fgCoreArm_initPrin F paE simE sigBE auxE uE)
      (fgCoreArm_initPrin F paE simE sigBE auxE uE) ρ₁ ρ₂ := by
  dsimp only [fgCoreArm_initPrin]
  exact coreArm_liftGdh1_mapOk (.pair .eq (.pair simMask .eq)) sigBE auxE (a1gInitPrin2LegC F) _ ρ₁ ρ₂
    (projVal a1gParams2Ty (paE.eval ρ₂), (scrubSim (projVal fgSimTy (simE.eval ρ₂)), uE.eval ρ₂))
    (projVal a1gParams2Ty (paE.eval ρ₂), (projVal fgSimTy (simE.eval ρ₂), uE.eval ρ₂))
    hSigB hAuxEq hAuxInv
    (by
      dsimp only [Expr.eval]
      rw [exprRename_succ_eval, exprRename_succ_eval, exprRename_succ_eval]
      change (projVal a1gParams2Ty (paE.eval ρ₁), (projVal fgSimTy (simE.eval ρ₁), uE.eval ρ₁)) = _
      rw [hPaEq, hSimScrub, projVal_scrubSimAtom, hUEq])
    (by
      dsimp only [Expr.eval]
      rw [exprRename_succ_eval, exprRename_succ_eval, exprRename_succ_eval]
      rfl)
    ⟨rfl, simMask_rel_scrub _, rfl⟩ rfl (initPrinLeg_pres P F _ hPa hSimInv)

private theorem fgCoreArm_pairLeg_scrub_and_pres {P : Primitives} {τ : Ty pqSig}
    {Γ : List (Ty pqAtomicSig)}
    (legC : Comp pqxdhOps pqGapDhIface [.prod fgSimTy τ] (.prod authRespTy fgSimTy))
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (xE : Expr pqAtomicOps Γ (embedTy τ)) (ρ₁ ρ₂ : Env Γ)
    (hSimScrub : simE.eval ρ₁ = scrubSimAtom (simE.eval ρ₂))
    (hSigB : sigBE.eval ρ₁ = sigBE.eval ρ₂)
    (hAuxEq : auxE.eval ρ₁ = auxE.eval ρ₂)
    (hXEq : xE.eval ρ₁ = xE.eval ρ₂)
    (hAuxInv : AuxRootSess32Inv (auxE.eval ρ₂))
    (hMapOk : compMapOk pairSimMask [.pair simMask .eq] legC = true)
    (hFullPres : ∀ rL ∈ support (simulateQ (primElimL gapDhOracleSpec P)
        (legC.eval (.cons (projVal fgSimTy (simE.eval ρ₂), projVal τ (xE.eval ρ₂)) .nil))),
      AuthSimFullInv P rL.2) :
    let c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy :=
      .bind (.ret (.pair sigBE auxE))
        (.bind (liftGdh1 legC (.pair (exprRename Var.succ simE) (exprRename Var.succ xE)))
          (.ret (.pair (.fst .v0) (.pair (.pair (.snd .v0) (.fst .v1)) (.snd .v1)))))
    CoreArmStep P c c ρ₁ ρ₂ :=
  coreArm_liftGdh1_mapOk (.pair simMask .eq) sigBE auxE legC _ ρ₁ ρ₂
    (scrubSim (projVal fgSimTy (simE.eval ρ₂)), projVal τ (xE.eval ρ₂))
    (projVal fgSimTy (simE.eval ρ₂), projVal τ (xE.eval ρ₂))
    hSigB hAuxEq hAuxInv
    (by
      dsimp only [Expr.eval]
      rw [exprRename_succ_eval, exprRename_succ_eval]
      change (projVal fgSimTy (simE.eval ρ₁), projVal τ (xE.eval ρ₁)) = _
      rw [hSimScrub, projVal_scrubSimAtom, hXEq])
    (by
      dsimp only [Expr.eval]
      rw [exprRename_succ_eval, exprRename_succ_eval]
      rfl)
    ⟨simMask_rel_scrub _, rfl⟩ hMapOk hFullPres

private theorem a1gGenSpk2LegC_raw_scrub (F : AuthKindFuels)
    (pa : a1gParams2Ty.denote) (sim : fgSimTy.denote) (sigB : (Ty.nat : Ty pqSig).denote)
    (x : (Ty.prod .nat .nat : Ty pqSig).denote) :
    (a1gGenSpk2LegC F).eval
        (Env.cons (t := .prod a1gParams2Ty (.prod fgSimTy (.prod .nat (.prod .nat .nat))))
          (pa, (scrubSim sim, (sigB, x))) .nil) =
      (fun r => (r.1, (scrubSim r.2.1, r.2.2))) <$>
        (a1gGenSpk2LegC F).eval
          (Env.cons (t := .prod a1gParams2Ty (.prod fgSimTy (.prod .nat (.prod .nat .nat))))
            (pa, (sim, (sigB, x))) .nil) := by
  let inpTy : Ty pqSig := .prod a1gParams2Ty (.prod fgSimTy (.prod .nat (.prod .nat .nat)))
  have hEnv0 : EnvRel [.pair .eq (.pair simMask .eq)]
      (Env.cons (t := inpTy) (pa, (scrubSim sim, (sigB, x))) .nil)
      (Env.cons (t := inpTy) (pa, (sim, (sigB, x))) .nil) :=
    EnvRel.nil.cons ⟨rfl, simMask_rel_scrub sim, rfl⟩
  unfold a1gGenSpk2LegC
  rw [letV_eval_eq _ pa rfl, letV_eval_eq _ pa rfl,
    letV_eval_eq _ (scrubSim sim) rfl, letV_eval_eq _ sim rfl,
    letV_eval_eq _ sigB rfl, letV_eval_eq _ sigB rfl,
    letV_eval_eq _ x rfl, letV_eval_eq _ x rfl]
  have hEnv := (((hEnv0.cons_eq pa).cons (simMask_rel_scrub sim)).cons_eq sigB).cons_eq x
  rw [iteC_eval_eq, iteC_eval_eq, hEnv.expr_eval _ rfl]
  split_ifs
  · exact hEnv.comp_map_eval eq_midSim_of_mask _ rfl
  · rw [bindV_eval_eq, bindV_eval_eq, liftGdhComp_eval, liftGdhComp_eval,
      hEnv.comp_map_eval eq_pairSim_of_mask _ rfl, liftGdhToSign_map]
    simp only [map_eq_bind_pure_comp, bind_assoc]
    refine bind_congr_eq rfl fun r => ?_
    simp only [pure_bind, comp_ret_eval, Function.comp_def]
    dsimp only [Expr.eval, v, Var.vz, Var.vs, Prod.map, id_eq]
    simp only [ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero]

private theorem fgCoreArm_genSPKH_scrub_and_pres {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (F : AuthKindFuels)
    {Γ : List (Ty pqAtomicSig)}
    (paE : Expr pqAtomicOps Γ (embedTy a1gParams2Ty))
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (xE : Expr pqAtomicOps Γ (.prod .nat .nat)) (ρ₁ ρ₂ : Env Γ)
    (hPaEq : paE.eval ρ₁ = paE.eval ρ₂)
    (hSimScrub : simE.eval ρ₁ = scrubSimAtom (simE.eval ρ₂))
    (hSigB : sigBE.eval ρ₁ = sigBE.eval ρ₂)
    (hAuxEq : auxE.eval ρ₁ = auxE.eval ρ₂)
    (hXEq : xE.eval ρ₁ = xE.eval ρ₂)
    (hPa : AuthParamsBaseInv P (projVal a1gParams2Ty (paE.eval ρ₂)))
    (hSimInv : AuthSimFullInv P (projVal fgSimTy (simE.eval ρ₂)))
    (hAuxInv : AuxRootSess32Inv (auxE.eval ρ₂)) :
    CoreArmStep P (fgCoreArm_genSPKH F paE simE sigBE auxE xE)
      (fgCoreArm_genSPK F paE simE sigBE auxE xE) ρ₁ ρ₂ := by
  unfold fgCoreArm_genSPKH fgCoreArm_genSPK
  let pa := projVal a1gParams2Ty (paE.eval ρ₂)
  let sim := projVal fgSimTy (simE.eval ρ₂)
  let sigB : (Ty.nat : Ty pqSig).denote := sigBE.eval ρ₂
  let x : (Ty.prod .nat .nat : Ty pqSig).denote := xE.eval ρ₂
  have hInp₁ : projVal (.prod a1gParams2Ty (.prod fgSimTy (.prod .nat (.prod .nat .nat))))
      (((exprRename Var.succ paE).pair ((exprRename Var.succ simE).pair
        ((exprRename Var.succ sigBE).pair (exprRename Var.succ xE)))).eval (.cons (auxE.eval ρ₁) ρ₁)) =
      (pa, (scrubSim sim, (sigB, x))) := by
    dsimp only [Expr.eval]
    rw [exprRename_succ_eval, exprRename_succ_eval, exprRename_succ_eval, exprRename_succ_eval]
    change (projVal a1gParams2Ty (paE.eval ρ₁),
      (projVal fgSimTy (simE.eval ρ₁), (sigBE.eval ρ₁, xE.eval ρ₁))) = _
    rw [hPaEq, hSimScrub, projVal_scrubSimAtom, hSigB, hXEq]
  have hInp₂ : projVal (.prod a1gParams2Ty (.prod fgSimTy (.prod .nat (.prod .nat .nat))))
      (((exprRename Var.succ paE).pair ((exprRename Var.succ simE).pair
        ((exprRename Var.succ sigBE).pair (exprRename Var.succ xE)))).eval (.cons (auxE.eval ρ₂) ρ₂)) =
      (pa, (sim, (sigB, x))) := by
    dsimp only [Expr.eval]
    rw [exprRename_succ_eval, exprRename_succ_eval, exprRename_succ_eval, exprRename_succ_eval]
    rfl
  refine coreArm_bindRet_step auxE _ _ _ ρ₁ ρ₂
    (fun w => (w.1, (scrubSimAtom w.2.1, w.2.2))) (fun w => AuthSimFullInv P (projVal fgSimTy w.2.1))
    (.of_eq ?_) (fun w hw => ?_)
    (fun w => by
      dsimp only [Expr.eval, Expr.v0, Expr.v1, scrubCoreOut]
      simp only [ckx_get_succ, ckx_get_zero, hAuxEq])
    (fun w hw => ⟨hw, hAuxInv⟩)
  · change simulateQ (primElimL sigAndDdhSpec P) ((liftCs1 (a1gGenSpk2LegCH F) _).eval _) =
      _ <$> simulateQ (primElimL sigAndDdhSpec P) ((liftCs1 (a1gGenSpk2LegC F) _).eval _)
    rw [liftCs1_eval, liftCs1_eval, simulateQ_map, simulateQ_map, hInp₁, hInp₂,
      a1gGenSpk2Leg_elim hP F (.cons (pa, (scrubSim sim, (sigB, x))) .nil) hPa,
      a1gGenSpk2LegC_raw_scrub, simulateQ_map, Functor.map_map, Functor.map_map]
    refine congrArg (· <$> _) (funext fun rL => ?_)
    change (embedVal authRespTy rL.1, (embedVal fgSimTy (scrubSim rL.2.1), rL.2.2)) =
      (embedVal authRespTy rL.1, (scrubSimAtom (embedVal fgSimTy rL.2.1), rL.2.2))
    rw [scrubSimAtom_embedVal]
  · obtain ⟨rL, hrL, rfl⟩ := mem_sim_liftCs1C hw
    change AuthSimFullInv P (projVal fgSimTy (embedVal fgSimTy rL.2.1))
    rw [projVal_embedVal]
    exact genSpkLeg_pres P F (pa, (sim, (sigB, x))) hPa hSimInv rL (hInp₂ ▸ hrL)

private theorem fgSend2ShadowC_scrub_and_pres {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (pa : a1gParams2Ty.denote) (sim : fgSimTy.denote)
    (saux : sessAuxLegTy.denote) (x : sendQTy.denote)
    (hSim : AuthSimFullInv P sim)
    (hSess : ∀ se ∈ saux.2.2.1, se.2.1.length = 32 ∧ posIs32 se.2.2.1 = true) :
    ScrubAndSupp scrubSessOut (SessFullInv P)
      (simulateQ (primElimL gapDhOracleSpec P)
        ((fgSend2ShadowC S F opk).eval (Env.cons (t := .prod a1gParams2Ty (.prod fgSimTy (.prod sessAuxLegTy sendQTy)))
          (pa, (scrubSim sim, (saux, x))) .nil)))
      (simulateQ (primElimL gapDhOracleSpec P)
        ((fgSend2ShadowC S F opk).eval (Env.cons (t := .prod a1gParams2Ty (.prod fgSimTy (.prod sessAuxLegTy sendQTy)))
          (pa, (sim, (saux, x))) .nil))) := by
  let inpTy : Ty pqSig := .prod a1gParams2Ty (.prod fgSimTy (.prod sessAuxLegTy sendQTy))
  have hEnv : EnvRel [.pair .eq (.pair simMask .eq)]
      (Env.cons (t := inpTy) (pa, (scrubSim sim, (saux, x))) .nil)
      (Env.cons (t := inpTy) (pa, (sim, (saux, x))) .nil) :=
    EnvRel.nil.cons ⟨rfl, simMask_rel_scrub sim, rfl⟩
  unfold fgSend2ShadowC
  refine sas_letV pa pa rfl rfl <| sas_letV (scrubSim sim) sim rfl rfl <|
    sas_letV saux saux rfl rfl <| sas_letV x x rfl rfl ?_
  have hEnv := (((hEnv.cons_eq pa).cons (simMask_rel_scrub sim)).cons_eq saux).cons_eq x
  refine scrubAndSupp_sasStepN eq_midSim_of_mask (SessFullInv P) 1 _ _ hEnv (by
    cases opk
    · rfl
    · rfl) ?_
  dsimp only [letV, bindV, caseOptV, Comp.letC, Comp.iteC, Comp.caseOptC, SasGoal, CompRetInLast]
  refine ⟨⟨⟨hSim, hSess⟩⟩, fun hEnv => ?_⟩
  refine scrubAndSupp_letV_mask hEnv scrubSessOut (SessFullInv P) .eq rfl
    fun _ st hEnv hst => ?_
  have hStEq : st = sim.1 := hst
  subst hStEq
  refine scrubAndSupp_sasStepN eq_midSim_of_mask (SessFullInv P) 33 _ _ hEnv (by
    cases opk
    · rfl
    · rfl) ?_
  dsimp only [letV, bindV, caseOptV, Comp.letC, Comp.iteC, Comp.caseOptC, SasGoal, CompRetInLast,
    SessFullInv, Expr.eval, v_eval_cons, v_zero_eval]
  repeat' first | refine ⟨⟨⟨hSim, hSess⟩⟩, ?_⟩ | intro _
  rename_i hEnv
  refine scrubAndSupp_bindV hEnv scrubSessOut (SessFullInv P) (hEnv.comp_eval _ rfl) fun dr hdr hEnv => ?_
  obtain ⟨hdrRk32, hdrFgL⟩ : dr.1.1.length = 32 ∧ ∀ e ∈ dr.2.1, e.2.2.2.2.2.1.length = 32 :=
    patchWithShadowC_supp_rk32 F.K_ro _ _ _ _ _
      (by
        dsimp only [fsL, Expr.eval, v_eval_cons, v_zero_eval]
        exact hSim.2.1) hdr
  refine scrubAndSupp_bindV hEnv scrubSessOut (SessFullInv P) (hEnv.comp_eval _ rfl) fun _ _ hEnv => ?_
  refine scrubAndSupp_bindV hEnv scrubSessOut (SessFullInv P) (hEnv.comp_eval _ rfl) fun dhR hdhR hEnv => ?_
  rw [queryPrimC_gdh_elim, support_pure, Set.mem_singleton_iff] at hdhR
  have hdhR32 : dhR.length = 32 := by
    rw [hdhR]
    exact hP.x25519_len _ _
  refine scrubAndSupp_bindV hEnv scrubSessOut (SessFullInv P) (hEnv.comp_eval _ rfl) fun posR hposR hEnv => ?_
  rw [mkSecretPosC_primElimL_eval, support_pure, Set.mem_singleton_iff] at hposR
  have hposR32 : posIs32 posR = true := by
    rw [hposR]
    exact decide_eq_true hdhR32
  refine scrubAndSupp_rootPatch_env hEnv F.K_ro scrubSessOut (SessFullInv P)
    rfl rfl rfl rfl rfl hdrRk32 hposR32 hSim.2.2 hSess fun rkOut hEnv hNewCanon hNewSess => ?_
  refine scrubAndSupp_of_raw_compRetInLast (hEnv.comp_map_eval eq_midSim_of_mask _ rfl) ?_
  dsimp only [letV, bindV, caseOptV, Comp.letC, Comp.iteC, Comp.caseOptC, CompRetInLast]
  repeat' first | apply And.intro | intro _
  all_goals (
    refine ⟨?_⟩
    dsimp only [SessFullInv, AuthSimFullInv, AuthSimBaseInv, AuthBaseStInv,
      fsUpd, stUpd, fsBase, stPrin, stSpks, stOpks, fsPows, Expr.eval, v_eval_cons, v_zero_eval]
    exact ⟨⟨hSim.1, hdrFgL, hNewCanon⟩, hNewSess⟩)

private theorem fgRecvShadowB_scrub_and_pres {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (sim : fgSimTy.denote) (saux : sessAuxLegTy.denote) (x : recvQTy.denote)
    (hSim : AuthSimFullInv P sim)
    (hSess : ∀ se ∈ saux.2.2.1, se.2.1.length = 32 ∧ posIs32 se.2.2.1 = true) :
    ScrubAndSupp scrubSessOut (SessFullInv P)
      (simulateQ (primElimL gapDhOracleSpec P)
        ((fgRecvShadowB S F opk).eval (Env.cons (t := .prod fgSimTy (.prod sessAuxLegTy recvQTy))
          (scrubSim sim, (saux, x)) .nil)))
      (simulateQ (primElimL gapDhOracleSpec P)
        ((fgRecvShadowB S F opk).eval (Env.cons (t := .prod fgSimTy (.prod sessAuxLegTy recvQTy))
          (sim, (saux, x)) .nil))) := by
  let inpTy : Ty pqSig := .prod fgSimTy (.prod sessAuxLegTy recvQTy)
  have hEnv0 : EnvRel [.pair simMask .eq]
      (Env.cons (t := inpTy) (scrubSim sim, (saux, x)) .nil)
      (Env.cons (t := inpTy) (sim, (saux, x)) .nil) :=
    EnvRel.nil.cons ⟨simMask_rel_scrub sim, rfl⟩
  unfold fgRecvShadowB
  refine sas_letV (scrubSim sim) sim rfl rfl <| sas_letV saux saux rfl rfl <| sas_letV x x rfl rfl ?_
  have hEnv := ((hEnv0.cons (simMask_rel_scrub sim)).cons_eq saux).cons_eq x
  refine scrubAndSupp_sasStepN eq_midSim_of_mask (SessFullInv P) 1 _ _ hEnv rfl ?_
  dsimp only [letV, bindV, caseOptV, Comp.letC, Comp.iteC, Comp.caseOptC, SasGoal, CompRetInLast]
  refine ⟨⟨⟨hSim, hSess⟩⟩, fun hEnv => ?_⟩
  refine scrubAndSupp_letV_mask hEnv scrubSessOut (SessFullInv P) simMask rfl
    fun _ sim' hEnv hsim' => ?_
  have hSim' : AuthSimFullInv P sim' :=
    authSimFullInv_of_eq_fields hSim
      (by
        rw [hsim']
        rfl)
      (by
        rw [hsim']
        rfl)
      (by
        rw [hsim']
        rfl)
      (by
        rw [hsim']
        rfl)
  clear hsim'
  unfold fgRecvShadowC
  refine scrubAndSupp_letV_mask hEnv scrubSessOut (SessFullInv P) .eq rfl
    fun _ st hEnv hst => ?_
  have hStEq : st = sim'.1 := hst
  subst hStEq
  refine scrubAndSupp_sasStepN eq_midSim_of_mask (SessFullInv P) 25 _ _ hEnv (by
    cases opk
    · rfl
    · rfl) ?_
  dsimp only [letV, bindV, caseOptV, Comp.letC, Comp.iteC, Comp.caseOptC, SasGoal, CompRetInLast,
    SessFullInv, Expr.eval, v_eval_cons, v_zero_eval]
  repeat' first | refine ⟨⟨⟨hSim', hSess⟩⟩, ?_⟩ | intro _
  rename_i hEnv
  refine scrubAndSupp_bindV hEnv scrubSessOut (SessFullInv P) (hEnv.comp_eval _ rfl) fun dkL hdkL hEnv => ?_
  obtain ⟨hdrRk32, hdrFgL⟩ : dkL.1.1.length = 32 ∧ ∀ e ∈ dkL.2.1, e.2.2.2.2.2.1.length = 32 :=
    patchWithShadowC_supp_rk32 F.K_ro _ _ _ _ _
      (by
        dsimp only [fsL, Expr.eval, v_eval_cons, v_zero_eval]
        exact hSim'.2.1) hdkL
  refine scrubAndSupp_bindV hEnv scrubSessOut (SessFullInv P) (hEnv.comp_eval _ rfl) fun posR hposR hEnv => ?_
  have hposR32 := twoSideC_supp_posIs32 hP _ _ hposR
  refine scrubAndSupp_rootPatch_env hEnv F.K_ro scrubSessOut (SessFullInv P)
    rfl rfl rfl rfl rfl hdrRk32 hposR32 hSim'.2.2 hSess fun rkOut hEnv hNewCanon hNewSess => ?_
  refine scrubAndSupp_of_raw_compRetInLast
    (by
      cases opk
      · exact hEnv.comp_map_eval eq_midSim_of_mask _ rfl
      · exact hEnv.comp_map_eval eq_midSim_of_mask _ rfl) ?_
  dsimp only [letV, bindV, caseOptV, Comp.letC, Comp.iteC, Comp.caseOptC, CompRetInLast]
  repeat' first
    | refine ⟨⟨⟨⟨hSim'.1, hdrFgL, hNewCanon⟩, hNewSess⟩⟩, ?_⟩
    | intro _
  rename_i st' hst'
  simp only [Comp.eval, support_pure, Set.mem_singleton_iff] at hst'
  subst hst'
  exact ⟨⟨⟨⟨authBaseStInv_recvUpd F opk hSim'.1.1, hSim'.1.2⟩, hdrFgL, hNewCanon⟩, hNewSess⟩⟩

set_option linter.constructorNameAsVariable false in
/-- Evaluation formula for `auxPutSessSliceE` updating the session-shadow fields of `fgAuthShadowAuxTy`. -/
theorem auxPutSessSliceE_eval {Γ : List (Ty pqAtomicSig)}
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (sauxE : Expr pqAtomicOps Γ (embedTy sessAuxLegTy)) (ρ : Env Γ) :
    (auxPutSessSliceE auxE sauxE).eval ρ =
      let a := auxE.eval ρ
      let sl := sauxE.eval ρ
      (sl.1, (sl.2.1, (a.2.2.1, (sl.2.2.1, (sl.2.2.2, (a.2.2.2.2.2.1, a.2.2.2.2.2.2)))))) := by
  dsimp only [auxPutSessSliceE, fgAuxMkE, auxFgRoAvlE,
    AuthGapDhK.auxFgRootRoAvlE, auxRawAvlE, Expr.eval, Expr.v0]
  simp only [ckx_get_zero]

private theorem auxSessSliceE_eval_eq {Γ : List (Ty pqAtomicSig)}
    {auxE₁ auxE₂ : Expr pqAtomicOps Γ fgAuthShadowAuxTy} {ρ₁ ρ₂ : Env Γ}
    (h : auxE₁.eval ρ₁ = auxE₂.eval ρ₂) :
    (auxSessSliceE auxE₁).eval ρ₁ = (auxSessSliceE auxE₂).eval ρ₂ := by
  simp only [auxSessSliceE, auxFgSessE, auxFgCtrE, auxFgRootSessE, auxFgRootCtrE,
    Expr.eval, Expr.v0, Env.get, h]

attribute [local irreducible] fgSend2ShadowC fgSend2ShadowCH fgRecvShadowB

set_option linter.constructorNameAsVariable false in
private theorem coreArm_sessSlice_scrub_and_pres {P : Primitives} {Γ : List (Ty pqAtomicSig)}
    {a : Ty pqSig}
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (cH c : Comp pqxdhOps pqGapDhIface [a] sessOutTy)
    (argE : Expr pqAtomicOps (.prod .nat fgAuthShadowAuxTy :: Γ) (embedTy a))
    (ρ₁ ρ₂ : Env Γ) (a₁ a₂ : a.denote)
    (hSigB : sigBE.eval ρ₁ = sigBE.eval ρ₂) (hAuxEq : auxE.eval ρ₁ = auxE.eval ρ₂)
    (hInp₁ : projVal a (argE.eval (.cons ((sigBE.pair auxE).eval ρ₁) ρ₁)) = a₁)
    (hInp₂ : projVal a (argE.eval (.cons ((sigBE.pair auxE).eval ρ₂) ρ₂)) = a₂)
    (hDrop : AuthCoinDropRel
      (simulateQ (primElimL gapDhOracleSpec P) (cH.eval (.cons a₁ .nil)))
      (simulateQ (primElimL gapDhOracleSpec P) (c.eval (.cons a₁ .nil))))
    (hSS : ScrubAndSupp scrubSessOut (SessFullInv P)
      (simulateQ (primElimL gapDhOracleSpec P) (c.eval (.cons a₁ .nil)))
      (simulateQ (primElimL gapDhOracleSpec P) (c.eval (.cons a₂ .nil)))) :
    let wrap (body : Comp pqxdhOps pqGapDhIface [a] sessOutTy) : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy :=
      .bind (.ret (.pair sigBE auxE))
        (.bind (liftGdh1 body argE)
          (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.fst .v1)) (auxPutSessSliceE (.snd .v1) (.snd
              (.snd .v0)))))))
    CoreArmStep P (wrap cH) (wrap c) ρ₁ ρ₂ := by
  have ⟨hRel, hSupp⟩ := liftGdh1_rel_and_supp (P := P) argE
    (.cons ((sigBE.pair auxE).eval ρ₁) ρ₁) (.cons ((sigBE.pair auxE).eval ρ₂) ρ₂) a₁ a₂
    scrubSessOut (fun w => (w.1, (scrubSimAtom w.2.1, w.2.2))) (SessFullInv P)
    hInp₁ hInp₂
    (fun r => congrArg (fun s => (embedVal authRespTy r.1, (s, embedVal sessAuxLegTy r.2.2)))
      (scrubSimAtom_embedVal r.2.1).symm)
    hDrop hSS
  exact coreArm_bindRet_step (.pair sigBE auxE) (liftGdh1 cH argE) (liftGdh1 c argE) _ ρ₁ ρ₂
    _ _ hRel hSupp
    (fun w => by
      dsimp only [Expr.eval, Expr.v0, Expr.v1, scrubCoreOut]
      rw [auxPutSessSliceE_eval, auxPutSessSliceE_eval]
      simp only [Expr.eval, ckx_get_succ, ckx_get_zero, hSigB, hAuxEq])
    (fun w hw => by
      dsimp only [Expr.eval, Expr.v0, Expr.v1]
      rw [auxPutSessSliceE_eval]
      exact ⟨hw.1, hw.2⟩)

set_option linter.constructorNameAsVariable false in
private theorem fgCoreArm_sendH_scrub_and_pres {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)}
    (paE : Expr pqAtomicOps Γ (embedTy a1gParams2Ty))
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (xE : Expr pqAtomicOps Γ authSendQAtomicTy) (ρ₁ ρ₂ : Env Γ)
    (hPaEq : paE.eval ρ₁ = paE.eval ρ₂)
    (hSimScrub : simE.eval ρ₁ = scrubSimAtom (simE.eval ρ₂))
    (hSigB : sigBE.eval ρ₁ = sigBE.eval ρ₂)
    (hAuxEq : auxE.eval ρ₁ = auxE.eval ρ₂)
    (hXEq : xE.eval ρ₁ = xE.eval ρ₂)
    (hSimInv : AuthSimFullInv P (projVal fgSimTy (simE.eval ρ₂)))
    (hAuxInv : AuxRootSess32Inv (auxE.eval ρ₂)) :
    CoreArmStep P (fgCoreArm_sendH S F opk paE simE sigBE auxE xE)
      (fgCoreArm_send S F opk paE simE sigBE auxE xE) ρ₁ ρ₂ := by
  let saux := projVal sessAuxLegTy ((auxSessSliceE (.snd Expr.v0)).eval (.cons (sigBE.eval ρ₂, auxE.eval ρ₂) ρ₂))
  exact coreArm_sessSlice_scrub_and_pres sigBE auxE (fgSend2ShadowCH S F opk) (fgSend2ShadowC S F opk) _ ρ₁ ρ₂
    (projVal a1gParams2Ty (paE.eval ρ₂), (scrubSim (projVal fgSimTy (simE.eval ρ₂)), (saux, projVal sendQTy
        (xE.eval ρ₂))))
    (projVal a1gParams2Ty (paE.eval ρ₂), (projVal fgSimTy (simE.eval ρ₂), (saux, projVal sendQTy (xE.eval ρ₂))))
    hSigB hAuxEq
    (by
      dsimp only [Expr.eval]
      rw [exprRename_succ_eval, exprRename_succ_eval, exprRename_succ_eval]
      change (projVal a1gParams2Ty (paE.eval ρ₁), (projVal fgSimTy (simE.eval ρ₁),
        (projVal sessAuxLegTy ((auxSessSliceE (.snd Expr.v0)).eval (.cons (sigBE.eval ρ₁, auxE.eval ρ₁) ρ₁)),
            projVal sendQTy (xE.eval ρ₁)))) = _
      rw [hPaEq, hSimScrub, projVal_scrubSimAtom, hXEq,
        auxSessSliceE_eval_eq (auxE₂ := .snd Expr.v0) (ρ₂ := .cons (sigBE.eval ρ₂, auxE.eval ρ₂) ρ₂) hAuxEq])
    (by dsimp only [Expr.eval]; rw [exprRename_succ_eval, exprRename_succ_eval, exprRename_succ_eval]; rfl)
    (fgSend2Shadow_coinDrop hP S F opk _ (authSimBaseInv_scrubSim hSimInv.1))
    (fgSend2ShadowC_scrub_and_pres hP S F opk _ _ _ _ hSimInv hAuxInv)

set_option linter.constructorNameAsVariable false in
private theorem fgCoreArm_recv_scrub_and_pres {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (xE : Expr pqAtomicOps Γ authRecvQAtomicTy)
    (ρ₁ ρ₂ : Env Γ)
    (hSimScrub : simE.eval ρ₁ = scrubSimAtom (simE.eval ρ₂))
    (hSigB : sigBE.eval ρ₁ = sigBE.eval ρ₂)
    (hAuxEq : auxE.eval ρ₁ = auxE.eval ρ₂)
    (hXEq : xE.eval ρ₁ = xE.eval ρ₂)
    (hSimInv : AuthSimFullInv P (projVal fgSimTy (simE.eval ρ₂)))
    (hAuxInv : AuxRootSess32Inv (auxE.eval ρ₂)) :
    CoreArmStep P (fgCoreArm_recv S F opk simE sigBE auxE xE)
      (fgCoreArm_recv S F opk simE sigBE auxE xE) ρ₁ ρ₂ := by
  let saux := projVal sessAuxLegTy ((auxSessSliceE (.snd Expr.v0)).eval (.cons (sigBE.eval ρ₂, auxE.eval ρ₂) ρ₂))
  exact coreArm_sessSlice_scrub_and_pres sigBE auxE (fgRecvShadowB S F opk) (fgRecvShadowB S F opk) _ ρ₁ ρ₂
    (scrubSim (projVal fgSimTy (simE.eval ρ₂)), (saux, projVal recvQTy (xE.eval ρ₂)))
    (projVal fgSimTy (simE.eval ρ₂), (saux, projVal recvQTy (xE.eval ρ₂)))
    hSigB hAuxEq
    (by dsimp only [Expr.eval]; rw [exprRename_succ_eval, exprRename_succ_eval]
        change (projVal fgSimTy (simE.eval ρ₁),
          (projVal sessAuxLegTy ((auxSessSliceE (.snd Expr.v0)).eval (.cons (sigBE.eval ρ₁, auxE.eval ρ₁) ρ₁)),
              projVal recvQTy (xE.eval ρ₁))) = _
        rw [hSimScrub, projVal_scrubSimAtom, hXEq,
          auxSessSliceE_eval_eq (auxE₂ := .snd Expr.v0) (ρ₂ := .cons (sigBE.eval ρ₂, auxE.eval ρ₂) ρ₂) hAuxEq])
    (by dsimp only [Expr.eval]; rw [exprRename_succ_eval, exprRename_succ_eval]; rfl)
    (.refl _)
    (fgRecvShadowB_scrub_and_pres hP S F opk _ _ _ hSimInv hAuxInv)

/-! ## 6. Arm wrappers and handle-level `AuthCoinDropRel` + invariant preservation -/

attribute [local irreducible]
  fgCoreArm_roQuery fgCoreArm_roRootQuery fgCoreArm_roRootQueryH
  fgCoreArm_initPrin fgCoreArm_genSPK fgCoreArm_genSPKH
  fgCoreArm_send fgCoreArm_sendH fgCoreArm_recv fgCoreArm_revealDh

theorem a1gHaltGuard2E_scrub_eq (K_on : ℕ) {Γ : List (Ty pqAtomicSig)}
    (paE : Expr pqAtomicOps Γ (embedTy a1gParams2Ty))
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (ρ₁ ρ₂ : Env Γ)
    (hPa : paE.eval ρ₁ = paE.eval ρ₂)
    (hSim : simE.eval ρ₁ = scrubSimAtom (simE.eval ρ₂)) :
    (a1gHaltGuard2E K_on paE simE).eval ρ₁ = (a1gHaltGuard2E K_on paE simE).eval ρ₂ := by
  rw [a1gHaltGuard2E, liftExpr2_eval, liftExpr2_eval, hPa, hSim, projVal_scrubSimAtom]
  exact congrArg (embedVal .bool)
    (((EnvRel.nil.cons (simMask_rel_scrub _)).cons_eq _).expr_eval _ rfl)

private theorem a1sPutSimSigBE_eval {Γ : List (Ty pqAtomicSig)}
    (sLegE : Expr pqAtomicOps Γ (embedTy a1sStTy))
    (simSigBE : Expr pqAtomicOps Γ (.prod (embedTy fgSimTy) .nat)) (ρ : Env Γ) :
    (a1sPutSimSigBE sLegE simSigBE).eval ρ =
      ((((sLegE.eval ρ).1.1.1, (simSigBE.eval ρ).1), (simSigBE.eval ρ).2), (sLegE.eval ρ).2) := by
  rw [a1sPutSimSigBE, liftExpr2_eval]
  have h1 := embedVal_projVal _ (sLegE.eval ρ).1.1.1
  have h2 := embedVal_projVal fgSimTy (simSigBE.eval ρ).1
  have h3 := embedVal_projVal (B 32) (sLegE.eval ρ).2.2.1
  have h4 := embedVal_projVal _ (sLegE.eval ρ).2.2.2
  change ((((embedVal _ (projVal _ (sLegE.eval ρ).1.1.1),
      embedVal fgSimTy (projVal fgSimTy (simSigBE.eval ρ).1)), (simSigBE.eval ρ).2),
    ((sLegE.eval ρ).2.1,
      (embedVal (B 32) (projVal (B 32) (sLegE.eval ρ).2.2.1),
       embedVal _ (projVal _ (sLegE.eval ρ).2.2.2))))) = _
  rw [h1, h2, h3, h4]

private abbrev WrapArmStep (P : Primitives) {σ : Ty pqAtomicSig}
    (scrubSt : σ.denote → σ.denote) (Inv : σ.denote → Prop)
    {Γ : List (Ty pqAtomicSig)}
    (armH arm : Comp pqAtomicOps pqAuthSigAndDdhIface Γ (.prod authRespAtomicTy σ))
    (ρ₁ ρ₂ : Env Γ) : Prop :=
  AuthCoinDropRel
    (simulateQ (primElimL AuthSpecC P) (armH.eval ρ₁))
    (Prod.map id scrubSt <$> simulateQ (primElimL AuthSpecC P) (arm.eval ρ₂)) ∧
  ∀ p ∈ support (simulateQ (primElimL AuthSpecC P) (arm.eval ρ₂)), Inv p.2

private theorem guardedCoreArm_step {P : Primitives} {σ : Ty pqAtomicSig}
    (scrubSt : σ.denote → σ.denote) (Inv : σ.denote → Prop)
    {Γ : List (Ty pqAtomicSig)} (guardE : Expr pqAtomicOps Γ .bool)
    (stE : Expr pqAtomicOps Γ σ)
    (coreH core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy)
    (postStE : Expr pqAtomicOps (fgCoreOutTy :: .prod σ .unit :: Γ) σ) (ρ₁ ρ₂ : Env Γ)
    (hGuard : guardE.eval ρ₁ = guardE.eval ρ₂)
    (hStScrub : stE.eval ρ₁ = scrubSt (stE.eval ρ₂))
    (hInv : Inv (stE.eval ρ₂))
    (hCore : CoreArmStep P coreH core ρ₁ ρ₂)
    (hPostScrub : ∀ r : fgCoreOutTy.denote,
      postStE.eval (.cons (scrubCoreOut r) (.cons (scrubSt (stE.eval ρ₂), ()) ρ₁)) =
        scrubSt (postStE.eval (.cons r (.cons (stE.eval ρ₂, ()) ρ₂))))
    (hPostInv : ∀ r : fgCoreOutTy.denote,
      AuthSimFullInv P (projVal fgSimTy r.2.1.1) → AuxRootSess32Inv r.2.2 →
      Inv (postStE.eval (.cons r (.cons (stE.eval ρ₂, ()) ρ₂)))) :
    let wrap (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) :=
      Comp.ite guardE (.ret (.pair aNoneAtomicE stE))
        (.bind (.ret (.pair stE .unit)) (.bind (compRename Var.succ c) (.ret (.pair (.fst .v0) postStE))))
    WrapArmStep P scrubSt Inv (wrap coreH) (wrap core) ρ₁ ρ₂ := by
  dsimp only [WrapArmStep]
  rw [comp_ite_eval, comp_ite_eval, hGuard]
  split_ifs
  · refine ⟨.of_eq ?_, fun p hp => ?_⟩
    · rw [comp_ret_eval, comp_ret_eval, simulateQ_pure, simulateQ_pure, map_pure]
      dsimp only [Expr.eval, aNoneAtomicE, Prod.map, id_eq]
      rw [hStScrub]
    · rw [mem_ret_sim hp]
      exact hInv
  · rw [comp_bind_eval, comp_bind_eval, comp_ret_eval, comp_ret_eval, pure_bind, pure_bind,
      comp_bind_eval, comp_bind_eval, compRename_succ_eval, compRename_succ_eval,
      simulateQ_bind, simulateQ_bind]
    refine ⟨.trans _ _ _ (hCore.1.bind_left _) (.of_eq ?_), fun p hp => ?_⟩
    · simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, comp_ret_eval, simulateQ_pure,
        Function.comp_def]
      refine bind_congr_eq rfl fun r => ?_
      dsimp only [Expr.eval, Expr.v0, Prod.map, id_eq]
      rw [ckx_get_zero, ckx_get_zero, hStScrub, hPostScrub r]
      rfl
    · rw [mem_support_bind_iff] at hp
      obtain ⟨r, hr, hp⟩ := hp
      rw [mem_ret_sim hp]
      obtain ⟨hSim', hAux'⟩ := hCore.2 r hr
      exact hPostInv r hSim' hAux'

private theorem a1gWrapCoreArm_step (P : Primitives) (F : AuthKindFuels)
    {Γ : List (Ty pqAtomicSig)} (stE : Expr pqAtomicOps Γ a1g2ShadowStTy)
    (coreH core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) (ρ₁ ρ₂ : Env Γ)
    (hStScrub : stE.eval ρ₁ = scrubA1gSt (stE.eval ρ₂))
    (hInv : A1gFullShadowInv P (stE.eval ρ₂))
    (hCore : CoreArmStep P coreH core ρ₁ ρ₂) :
    WrapArmStep P scrubA1gSt (A1gFullShadowInv P)
      (a1gWrapCoreArm F stE coreH) (a1gWrapCoreArm F stE core) ρ₁ ρ₂ := by
  dsimp only [a1gWrapCoreArm]
  refine guardedCoreArm_step scrubA1gSt (A1gFullShadowInv P) _ stE coreH core _ ρ₁ ρ₂
    ?_ hStScrub hInv hCore ?_ ?_
  · exact a1gHaltGuard2E_scrub_eq F.K_on _ _ ρ₁ ρ₂
      (by
        dsimp only [Expr.eval]
        rw [hStScrub]
        rfl)
      (by
        dsimp only [Expr.eval]
        rw [hStScrub]
        rfl)
  · intro r
    simp only [Expr.eval, Expr.v0, Expr.v1, Env.get, scrubCoreOut, scrubA1gSt]
  · intro r hSim' hAux'
    exact ⟨hInv.1, hSim', hAux'⟩

private theorem a1sCaseAPa2AtomicE_inv (P : Primitives) {Γ : List (Ty pqAtomicSig)}
    (sLegE : Expr pqAtomicOps Γ (embedTy a1sStTy)) (ρ : Env Γ)
    (htpk : ∃ sk, (sLegE.eval ρ).2.2.1 = P.x25519Base sk) :
    AuthParamsBaseInv P (projVal a1gParams2Ty ((a1sCaseAPa2AtomicE sLegE).eval ρ)) := by
  rw [a1sCaseAPa2AtomicE, liftExpr1_eval, projVal_embedVal]
  exact ⟨htpk, htpk⟩

private theorem a1sCaseAPa2AtomicE_scrub_eq {Γ : List (Ty pqAtomicSig)}
    (sLegE : Expr pqAtomicOps Γ (embedTy a1sStTy)) (ρ₁ ρ₂ : Env Γ)
    (h : sLegE.eval ρ₁ = ((((sLegE.eval ρ₂).1.1.1, scrubSimAtom (sLegE.eval ρ₂).1.1.2),
      (sLegE.eval ρ₂).1.2), (sLegE.eval ρ₂).2)) :
    (a1sCaseAPa2AtomicE sLegE).eval ρ₁ = (a1sCaseAPa2AtomicE sLegE).eval ρ₂ := by
  rw [a1sCaseAPa2AtomicE, liftExpr1_eval, liftExpr1_eval, h]
  rfl

private theorem a1sIsFrozenE_scrub_eq {Γ : List (Ty pqAtomicSig)}
    (sLegE : Expr pqAtomicOps Γ (embedTy a1sStTy)) (ρ₁ ρ₂ : Env Γ)
    (h : sLegE.eval ρ₁ = ((((sLegE.eval ρ₂).1.1.1, scrubSimAtom (sLegE.eval ρ₂).1.1.2),
      (sLegE.eval ρ₂).1.2), (sLegE.eval ρ₂).2)) :
    (a1sIsFrozenE sLegE).eval ρ₁ = (a1sIsFrozenE sLegE).eval ρ₂ := by
  rw [a1sIsFrozenE, liftExpr1_eval, liftExpr1_eval, h]
  rfl

private theorem a1sDelegateCoreArm_step (P : Primitives) (F : AuthKindFuels)
    {Γ : List (Ty pqAtomicSig)} (stE : Expr pqAtomicOps Γ a1s2ShadowStTy)
    (coreH core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) (ρ₁ ρ₂ : Env Γ)
    (hStScrub : stE.eval ρ₁ = scrubA1sSt (stE.eval ρ₂))
    (hInv : A1sFullShadowInv P (stE.eval ρ₂))
    (hCore : CoreArmStep P coreH core ρ₁ ρ₂) :
    WrapArmStep P scrubA1sSt (A1sFullShadowInv P)
      (a1sDelegateCoreArm F stE coreH) (a1sDelegateCoreArm F stE core) ρ₁ ρ₂ := by
  dsimp only [a1sDelegateCoreArm]
  refine guardedCoreArm_step scrubA1sSt (A1sFullShadowInv P) _ stE coreH core _ ρ₁ ρ₂
    ?_ hStScrub hInv hCore ?_ ?_
  · exact a1gHaltGuard2E_scrub_eq F.K_on _ _ ρ₁ ρ₂
      (a1sCaseAPa2AtomicE_scrub_eq (.fst stE) ρ₁ ρ₂
        (by
          dsimp only [Expr.eval]
          rw [hStScrub]
          rfl))
      (by
        dsimp only [a1sSimAtomicE, Expr.eval]
        rw [hStScrub]
        rfl)
  · intro r
    dsimp only [Expr.eval]
    rw [a1sPutSimSigBE_eval, a1sPutSimSigBE_eval]
    simp only [Expr.eval, Expr.v0, Expr.v1, Env.get, scrubCoreOut, scrubA1sSt]
  · intro r hSim' hAux'
    dsimp only [Expr.eval]
    rw [a1sPutSimSigBE_eval]
    simp only [Expr.eval, Expr.v0, Expr.v1, Env.get]
    exact ⟨hInv.1, hSim', hAux'⟩

private theorem a1sWrapNonSendArm_step (P : Primitives) (F : AuthKindFuels)
    {Γ : List (Ty pqAtomicSig)} (stE : Expr pqAtomicOps Γ a1s2ShadowStTy)
    (coreH core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) (ρ₁ ρ₂ : Env Γ)
    (hStScrub : stE.eval ρ₁ = scrubA1sSt (stE.eval ρ₂))
    (hInv : A1sFullShadowInv P (stE.eval ρ₂))
    (hCore : CoreArmStep P coreH core ρ₁ ρ₂) :
    WrapArmStep P scrubA1sSt (A1sFullShadowInv P)
      (a1sWrapNonSendArm F stE coreH) (a1sWrapNonSendArm F stE core) ρ₁ ρ₂ := by
  unfold a1sWrapNonSendArm
  dsimp only [WrapArmStep]
  rw [comp_ite_eval, comp_ite_eval,
    a1sIsFrozenE_scrub_eq (.fst stE) ρ₁ ρ₂ (by
      dsimp only [Expr.eval]
      rw [hStScrub]
      rfl)]
  split_ifs
  · refine ⟨.of_eq ?_, fun p hp => ?_⟩
    · rw [comp_ret_eval, comp_ret_eval, simulateQ_pure, simulateQ_pure, map_pure]
      dsimp only [Expr.eval, aNoneAtomicE, Prod.map, id_eq]
      rw [hStScrub]
    · rw [mem_ret_sim hp]
      exact hInv
  · exact a1sDelegateCoreArm_step P F stE coreH core ρ₁ ρ₂ hStScrub hInv hCore

attribute [local irreducible] a1gWrapCoreArm a1sDelegateCoreArm a1sWrapNonSendArm

theorem a1gArm_initPrin_step_q (P : Primitives) (F : AuthKindFuels)
    (xVal : (Ty.nat : Ty pqAtomicSig).denote) (s : a1g2ShadowStTy.denote) (qVal : authQueryAtomicTy.denote)
    (hInv : A1gFullShadowInv P s) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_initPrin F).eval (.cons xVal (.cons (scrubA1gSt s) (.cons qVal .nil)))))
      (Prod.map id scrubA1gSt <$> simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_initPrin F).eval (.cons xVal (.cons s (.cons qVal .nil))))) ∧
    ∀ p ∈ support (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_initPrin F).eval (.cons xVal (.cons s (.cons qVal .nil))))),
      A1gFullShadowInv P p.2 := by
  dsimp only [AuthGapDhK.a1gArm_initPrin]
  exact a1gWrapCoreArm_step P F .v1 _ _ _ _ rfl hInv
    (fgCoreArm_initPrin_scrub_and_pres P F (.fst (.fst (.fst .v1))) (.snd (.fst (.fst .v1)))
      (.snd (.fst .v1)) (.snd .v1) .v0 _ _ rfl rfl rfl rfl rfl hInv.1 hInv.2.1 hInv.2.2)

theorem a1gArm_corrupt_step_q (P : Primitives) (F : AuthKindFuels)
    (xVal : (Ty.nat : Ty pqAtomicSig).denote) (s : a1g2ShadowStTy.denote) (qVal : authQueryAtomicTy.denote)
    (hInv : A1gFullShadowInv P s) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_corrupt F).eval (.cons xVal (.cons (scrubA1gSt s) (.cons qVal .nil)))))
      (Prod.map id scrubA1gSt <$> simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_corrupt F).eval (.cons xVal (.cons s (.cons qVal .nil))))) ∧
    ∀ p ∈ support (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_corrupt F).eval (.cons xVal (.cons s (.cons qVal .nil))))),
      A1gFullShadowInv P p.2 := by
  dsimp only [AuthGapDhK.a1gArm_corrupt]
  refine a1gWrapCoreArm_step P F .v1 _ _ _ _ rfl hInv ?_
  dsimp only [fgCoreArm_corrupt]
  exact fgCoreArm_pairLeg_scrub_and_pres (fgCorruptLegC F) (.snd (.fst (.fst .v1))) (.snd (.fst .v1))
    (.snd .v1) .v0 _ _ rfl rfl rfl rfl hInv.2.2 rfl (corruptLeg_pres P F _ hInv.2.1)

theorem a1gArm_genSPK_step_q {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (F : AuthKindFuels)
    (xVal : (Ty.prod .nat .nat : Ty pqAtomicSig).denote) (s : a1g2ShadowStTy.denote) (qVal : authQueryAtomicTy.denote)
    (hInv : A1gFullShadowInv P s) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P)
        ((a1gArm_genSPKH F).eval (.cons xVal (.cons (scrubA1gSt s) (.cons qVal .nil)))))
      (Prod.map id scrubA1gSt <$> simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_genSPK F).eval (.cons xVal (.cons s (.cons qVal .nil))))) ∧
    ∀ p ∈ support (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_genSPK F).eval (.cons xVal (.cons s (.cons qVal .nil))))),
      A1gFullShadowInv P p.2 := by
  dsimp only [a1gArm_genSPKH, AuthGapDhK.a1gArm_genSPK]
  exact a1gWrapCoreArm_step P F .v1 _ _ _ _ rfl hInv
    (fgCoreArm_genSPKH_scrub_and_pres hP F (.fst (.fst (.fst .v1))) (.snd (.fst (.fst .v1)))
      (.snd (.fst .v1)) (.snd .v1) .v0 _ _ rfl rfl rfl rfl rfl hInv.1 hInv.2.1 hInv.2.2)

theorem a1gArm_genOPK_step_q (P : Primitives) (F : AuthKindFuels)
    (xVal : (Ty.prod .nat (.prod .nat .nat) : Ty pqAtomicSig).denote) (s : a1g2ShadowStTy.denote)
    (qVal : authQueryAtomicTy.denote) (hInv : A1gFullShadowInv P s) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_genOPK F).eval (.cons xVal (.cons (scrubA1gSt s) (.cons qVal .nil)))))
      (Prod.map id scrubA1gSt <$> simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_genOPK F).eval (.cons xVal (.cons s (.cons qVal .nil))))) ∧
    ∀ p ∈ support (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_genOPK F).eval (.cons xVal (.cons s (.cons qVal .nil))))),
      A1gFullShadowInv P p.2 := by
  dsimp only [AuthGapDhK.a1gArm_genOPK]
  refine a1gWrapCoreArm_step P F .v1 _ _ _ _ rfl hInv ?_
  dsimp only [fgCoreArm_genOPK]
  exact fgCoreArm_pairLeg_scrub_and_pres (fgGenOpkLegC F) (.snd (.fst (.fst .v1))) (.snd (.fst .v1))
    (.snd .v1) .v0 _ _ rfl rfl rfl rfl hInv.2.2 rfl (genOpkLeg_pres P F _ hInv.2.1)

theorem a1gArm_ro_step_q (P : Primitives) (F : AuthKindFuels)
    (xVal : (PB 192 : Ty pqAtomicSig).denote) (s : a1g2ShadowStTy.denote) (qVal : authQueryAtomicTy.denote)
    (hInv : A1gFullShadowInv P s) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_roQuery F).eval (.cons xVal (.cons (scrubA1gSt s) (.cons qVal .nil)))))
      (Prod.map id scrubA1gSt <$> simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_roQuery F).eval (.cons xVal (.cons s (.cons qVal .nil))))) ∧
    ∀ p ∈ support (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_roQuery F).eval (.cons xVal (.cons s (.cons qVal .nil))))),
      A1gFullShadowInv P p.2 := by
  dsimp only [AuthGapDhK.a1gArm_roQuery]
  exact a1gWrapCoreArm_step P F .v1 _ _ _ _ rfl hInv
    (fgCoreArm_roQuery_scrub_and_pres P F (.snd (.fst (.fst .v1))) (.snd (.fst .v1))
      (.snd .v1) .v0 _ _ rfl rfl rfl rfl hInv.2.1 hInv.2.2)

theorem a1gArm_roRoot_step_q {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (F : AuthKindFuels)
    (xVal : (Ty.prod (PB 32) (PB 32) : Ty pqAtomicSig).denote) (s : a1g2ShadowStTy.denote)
    (qVal : authQueryAtomicTy.denote) (hInv : A1gFullShadowInv P s) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P)
        ((a1gArm_roRootQueryH F).eval (.cons xVal (.cons (scrubA1gSt s) (.cons qVal .nil)))))
      (Prod.map id scrubA1gSt <$> simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_roRootQuery F).eval (.cons xVal (.cons s (.cons qVal .nil))))) ∧
    ∀ p ∈ support (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_roRootQuery F).eval (.cons xVal (.cons s (.cons qVal .nil))))),
      A1gFullShadowInv P p.2 := by
  dsimp only [a1gArm_roRootQueryH, AuthGapDhK.a1gArm_roRootQuery]
  exact a1gWrapCoreArm_step P F .v1 _ _ _ _ rfl hInv
    (fgCoreArm_roRootQueryH_scrub_and_pres hP F (.snd (.fst (.fst .v1))) (.snd (.fst .v1))
      (.snd .v1) .v0 _ _ rfl rfl rfl rfl hInv.2.1 hInv.2.2)

theorem a1gArm_revealDh_step_q (P : Primitives) (F : AuthKindFuels)
    (xVal : (Ty.unit : Ty pqAtomicSig).denote) (s : a1g2ShadowStTy.denote) (qVal : authQueryAtomicTy.denote)
    (hInv : A1gFullShadowInv P s) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_revealDh F).eval (.cons xVal (.cons (scrubA1gSt s) (.cons qVal .nil)))))
      (Prod.map id scrubA1gSt <$> simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_revealDh F).eval (.cons xVal (.cons s (.cons qVal .nil))))) ∧
    ∀ p ∈ support (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_revealDh F).eval (.cons xVal (.cons s (.cons qVal .nil))))),
      A1gFullShadowInv P p.2 := by
  dsimp only [AuthGapDhK.a1gArm_revealDh]
  exact a1gWrapCoreArm_step P F .v1 _ _ _ _ rfl hInv
    (fgCoreArm_revealDh_scrub_and_pres P (.snd (.fst (.fst .v1))) (.snd (.fst .v1))
      (.snd .v1) _ _ rfl rfl rfl hInv.2.1 hInv.2.2)

theorem a1gArm_register_step_q (P : Primitives) (F : AuthKindFuels)
    (xVal : (PB 32 : Ty pqAtomicSig).denote) (s : a1g2ShadowStTy.denote) (qVal : authQueryAtomicTy.denote)
    (hInv : A1gFullShadowInv P s) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_registerKey F).eval (.cons xVal (.cons (scrubA1gSt s) (.cons qVal .nil)))))
      (Prod.map id scrubA1gSt <$> simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_registerKey F).eval (.cons xVal (.cons s (.cons qVal .nil))))) ∧
    ∀ p ∈ support (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_registerKey F).eval (.cons xVal (.cons s (.cons qVal .nil))))),
      A1gFullShadowInv P p.2 := by
  dsimp only [AuthGapDhK.a1gArm_registerKey]
  refine a1gWrapCoreArm_step P F .v1 _ _ _ _ rfl hInv ?_
  dsimp only [fgCoreArm_registerKey]
  exact fgCoreArm_pairLeg_scrub_and_pres fgRegisterLegC (.snd (.fst (.fst .v1))) (.snd (.fst .v1))
    (.snd .v1) .v0 _ _ rfl rfl rfl rfl hInv.2.2 rfl (registerLeg_pres P _ hInv.2.1)

/-- Case-by-case evaluation of `dispatchAuthQEval` on every `AuthQuery S` constructor. -/
theorem dispatchAuthQEval_match {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {S : Setup} {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    (ρ : Env Γ) (t : AuthQuery S)
    (a1 a2 : Comp pqAtomicOps I (.nat :: Γ) out)
    (a3 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out)
    (a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out)
    (a5 a6 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out)
    (a7 a8 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out)
    (a9 : Comp pqAtomicOps I (PB 192 :: Γ) out)
    (a10 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out)
    (a11 : Comp pqAtomicOps I (.unit :: Γ) out)
    (a12 : Comp pqAtomicOps I (PB 32 :: Γ) out) :
    dispatchAuthQEval (I := I) (S := S) (out := out) ρ t a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =
      match t with
      | .initPrin u => a1.eval (.cons u.val ρ)
      | .corruptIK u => a2.eval (.cons u.val ρ)
      | .genSPK u j => a3.eval (.cons (u.val, j.val) ρ)
      | .genOPK u j o => a4.eval (.cons (u.val, (j.val, o.val)) ρ)
      | .sendOPK u i bu m0 m1 =>
          a5.eval (.cons (embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1))))) ρ)
      | .sendNoOPK u i bu m0 m1 =>
          a6.eval (.cons (embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1))))) ρ)
      | .recvOPK k j o msg =>
          a7.eval (.cons (embedVal recvQTy (k.val, (j.val, (o.val, preKeyMsgV msg)))) ρ)
      | .recvNoOPK k j l msg =>
          a8.eval (.cons (embedVal recvQTy (k.val, (j.val, (l.val, preKeyMsgV msg)))) ρ)
      | .roQuery sec => a9.eval (.cons sec ρ)
      | .roRootQuery rk dh => a10.eval (.cons (rk, dh) ρ)
      | .revealDhSecrets => a11.eval (.cons () ρ)
      | .registerKey sk => a12.eval (.cons sk ρ) := by
  cases t <;> (dsimp only [dispatchAuthQEval]; rw [_root_.Computational.Proofs.SignalPqxdh.AtomicLift.authQenc_eq]; rfl)

theorem a1g2KindHandleH_step {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (S : Setup) (b : QueryBudget) (s : a1g2ShadowStTy.denote) (t : AuthQuery S)
    (hInv : A1gFullShadowInv P s) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P)
        ((a1g2KindHandleH S b).eval (.cons (scrubA1gSt s) (.cons ((authCodec S).qenc t) .nil))))
      (Prod.map id scrubA1gSt <$> simulateQ (primElimL AuthSpecC P)
        ((a1g2KindHandle S b).eval (.cons s (.cons ((authCodec S).qenc t) .nil)))) ∧
    ∀ p ∈ support (simulateQ (primElimL AuthSpecC P)
        ((a1g2KindHandle S b).eval (.cons s (.cons ((authCodec S).qenc t) .nil)))),
      A1gFullShadowInv P p.2 := by
  dsimp only [a1g2KindHandleH, a1g2KindHandle]
  rw [dispatchAuthQ_eval_qenc _ _ t rfl, dispatchAuthQ_eval_qenc _ _ t rfl,
      dispatchAuthQEval_match, dispatchAuthQEval_match]
  set qVal : authQueryAtomicTy.denote := (authCodec S).qenc t
  let F := AuthKindFuels.ofBudget S b
  cases t with
  | initPrin u => with_reducible exact a1gArm_initPrin_step_q P F u.val s qVal hInv
  | corruptIK u => with_reducible exact a1gArm_corrupt_step_q P F u.val s qVal hInv
  | genSPK u j => with_reducible exact a1gArm_genSPK_step_q hP F (u.val, j.val) s qVal hInv
  | genOPK u j o => with_reducible exact a1gArm_genOPK_step_q P F (u.val, (j.val, o.val)) s qVal hInv
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
      dsimp only [a1gArm_sendH, AuthGapDhK.a1gArm_send]
      exact a1gWrapCoreArm_step P F .v1 _ _ _ _ rfl hInv
        (fgCoreArm_sendH_scrub_and_pres hP S F _ (.fst (.fst (.fst .v1))) (.snd (.fst (.fst .v1)))
          (.snd (.fst .v1)) (.snd .v1) .v0 _ _ rfl rfl rfl rfl rfl hInv.2.1 hInv.2.2)
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
      dsimp only [AuthGapDhK.a1gArm_recv]
      exact a1gWrapCoreArm_step P F .v1 _ _ _ _ rfl hInv
        (fgCoreArm_recv_scrub_and_pres hP S F _ (.snd (.fst (.fst .v1))) (.snd (.fst .v1))
          (.snd .v1) .v0 _ _ rfl rfl rfl rfl hInv.2.1 hInv.2.2)
  | roQuery sec => with_reducible exact a1gArm_ro_step_q P F sec s qVal hInv
  | roRootQuery rk dh => with_reducible exact a1gArm_roRoot_step_q hP F (rk, dh) s qVal hInv
  | revealDhSecrets => with_reducible exact a1gArm_revealDh_step_q P F () s qVal hInv
  | registerKey sk => with_reducible exact a1gArm_register_step_q P F sk s qVal hInv

private theorem a1sSendCheckLegC_raw_scrub (S : Setup) (F : AuthKindFuels)
    (s : a1sStTy.denote) (x : sendQTy.denote) :
    (a1sSendCheckLegC S F).eval (Env.cons (t := .prod a1sStTy sendQTy) (scrubA1sLegSt s, x) .nil) =
      Sum.map (Prod.map id scrubA1sLegSt) id <$>
        (a1sSendCheckLegC S F).eval (Env.cons (t := .prod a1sStTy sendQTy) (s, x) .nil) := by
  have hEnv : EnvRel [.pair a1sMask .eq]
      (Env.cons (t := .prod a1sStTy sendQTy) (scrubA1sLegSt s, x) .nil)
      (Env.cons (t := .prod a1sStTy sendQTy) (s, x) .nil) :=
    EnvRel.nil.cons ⟨⟨⟨⟨rfl, simMask_rel_scrub s.1.1.2⟩, rfl⟩, rfl⟩, rfl⟩
  unfold a1sSendCheckLegC
  exact hEnv.comp_map_eval eq_sumA1s_of_mask _ rfl

attribute [local irreducible] a1sSendCheckLegC

private theorem comp_caseSum_eval {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι}
    {I : Iface Sg T} {Γ : List (Ty Sg)} {a b out : Ty Sg}
    (e : Expr O Γ (.sum a b)) (c₁ : Comp O I (a :: Γ) out) (c₂ : Comp O I (b :: Γ) out)
    (ρ : Env Γ) :
    (Comp.caseSum e c₁ c₂).eval ρ =
      match e.eval ρ with
      | .inl x => c₁.eval (.cons x ρ)
      | .inr y => c₂.eval (.cons y ρ) := rfl

set_option linter.constructorNameAsVariable false in
private theorem a1sArm_send_step {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (xVal : authSendQAtomicTy.denote) (s : a1s2ShadowStTy.denote)
    (qVal₁ qVal₂ : authQueryAtomicTy.denote)
    (hInv : A1sFullShadowInv P s) :
    let ρ₁ := Env.cons xVal (.cons (scrubA1sSt s) (.cons qVal₁ .nil))
    let ρ₂ := Env.cons xVal (.cons s (.cons qVal₂ .nil))
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P) ((a1sArm_sendH S F opk).eval ρ₁))
      (Prod.map id scrubA1sSt <$>
        simulateQ (primElimL AuthSpecC P) ((a1sArm_send S F opk).eval ρ₂)) ∧
    ∀ p ∈ support (simulateQ (primElimL AuthSpecC P) ((a1sArm_send S F opk).eval ρ₂)),
      A1sFullShadowInv P p.2 := by
  intro ρ₁ ρ₂
  unfold a1sArm_sendH a1sArm_send
  rw [comp_ite_eval, comp_ite_eval,
    a1sIsFrozenE_scrub_eq (.fst Expr.v1) ρ₁ ρ₂ rfl]
  split_ifs
  · refine ⟨.of_eq ?_, fun p hp => (mem_ret_sim hp) ▸ hInv⟩
    rw [comp_ret_eval, comp_ret_eval, simulateQ_pure, simulateQ_pure, map_pure]
    rfl
  · rw [comp_bind_eval, comp_bind_eval, simulateQ_bind, simulateQ_bind]
    have hChk1 :
        simulateQ (primElimL AuthSpecC P)
          ((liftCs1 (a1sSendCheckLegCH S F) (.pair (.fst Expr.v1) Expr.v0)).eval ρ₁) =
        simulateQ (primElimL AuthSpecC P)
          ((liftCs1 (a1sSendCheckLegC S F) (.pair (.fst Expr.v1) Expr.v0)).eval ρ₁) :=
      (liftCs1_celim P (a1sSendCheckLeg_celim S F P) (.pair (.fst Expr.v1) Expr.v0)).eval ρ₁
    rw [hChk1]
    let fChk : (embedTy (.sum a1sRS .unit)).denote → (embedTy (.sum a1sRS .unit)).denote :=
      Sum.map (fun r => (r.1, (((r.2.1.1.1, scrubSimAtom r.2.1.1.2), r.2.1.2), r.2.2))) id
    have hChkScrub :
        simulateQ (primElimL AuthSpecC P)
          ((liftCs1 (a1sSendCheckLegC S F) (.pair (.fst Expr.v1) Expr.v0)).eval ρ₁) =
        fChk <$>
          simulateQ (primElimL AuthSpecC P)
            ((liftCs1 (a1sSendCheckLegC S F) (.pair (.fst Expr.v1) Expr.v0)).eval ρ₂) := by
      change simulateQ (primElimL sigAndDdhSpec P) _ = fChk <$> simulateQ (primElimL sigAndDdhSpec P) _
      rw [liftCs1_eval, liftCs1_eval]
      have hArg₁ : projVal (.prod a1sStTy sendQTy)
          (((Expr.fst (O := pqAtomicOps) Expr.v1).pair Expr.v0).eval ρ₁) =
          (scrubA1sLegSt (projVal a1sStTy s.1), projVal sendQTy xVal) := by
        change ((((_, projVal fgSimTy (scrubSimAtom s.1.1.1.2)), _), _), _) = _
        rw [projVal_scrubSimAtom]
        rfl
      rw [hArg₁, show projVal (.prod a1sStTy sendQTy)
          (((Expr.fst (O := pqAtomicOps) Expr.v1).pair Expr.v0).eval ρ₂) =
          (projVal a1sStTy s.1, projVal sendQTy xVal) from rfl,
        a1sSendCheckLegC_raw_scrub, Functor.map_map, simulateQ_map, simulateQ_map, Functor.map_map]
      refine congrArg (· <$> _) (funext fun c => ?_)
      cases c with
      | inr _ => rfl
      | inl r =>
        change Sum.inl (embedVal authRespTy r.1,
            (((embedVal _ r.2.1.1.1, embedVal fgSimTy (scrubSim r.2.1.1.2)), r.2.1.2), embedVal _ r.2.2)) =
          Sum.inl (embedVal authRespTy r.1,
            (((embedVal _ r.2.1.1.1, scrubSimAtom (embedVal fgSimTy r.2.1.1.2)), r.2.1.2), embedVal _ r.2.2))
        rw [scrubSimAtom_embedVal]
    have hDel : ∀ u0 : (Ty.unit : Ty pqAtomicSig).denote,
        let cInr : (embedTy (.sum a1sRS .unit)).denote := Sum.inr u0
        WrapArmStep P scrubA1sSt (A1sFullShadowInv P)
          (a1sDelegateCoreArm F .v3 (fgCoreArm_sendH S F opk (a1sCaseAPa2AtomicE (.fst .v3))
            (a1sSimAtomicE (.fst .v3)) (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2))
          (a1sDelegateCoreArm F .v3 (fgCoreArm_send S F opk (a1sCaseAPa2AtomicE (.fst .v3))
            (a1sSimAtomicE (.fst .v3)) (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2))
          (Env.cons u0 (.cons cInr ρ₁)) (Env.cons u0 (.cons cInr ρ₂)) := fun _ =>
      a1sDelegateCoreArm_step P F .v3 _ _ _ _ rfl hInv
        (fgCoreArm_sendH_scrub_and_pres hP S F opk (a1sCaseAPa2AtomicE (.fst .v3))
          (a1sSimAtomicE (.fst .v3)) (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2 _ _
          (a1sCaseAPa2AtomicE_scrub_eq (.fst .v3) _ _ rfl) rfl rfl rfl rfl hInv.2.1 hInv.2.2)
    rw [hChkScrub]
    refine ⟨?_, fun p hp => ?_⟩
    · simp only [map_eq_bind_pure_comp, bind_assoc]
      refine .bind _ _ _ fun c _ => ?_
      cases c with
      | inl _ =>
        dsimp only [Function.comp_def, fChk]
        rw [pure_bind, Sum.map_inl]
        simp only [Comp.eval, Expr.eval, Expr.v0, Expr.v3,
          Env.get,
          scrubA1sSt, Prod.map, id_eq, ρ₁, ρ₂]
        rw [simulateQ_pure, simulateQ_pure, pure_bind]
        exact .refl _
      | inr u0 =>
        dsimp only [Function.comp_def, fChk]
        rw [pure_bind, Sum.map_inr, id_eq, comp_caseSum_eval, comp_caseSum_eval]
        dsimp only [Expr.eval, Expr.v0]
        simp only [ckx_get_zero]
        rw [show (fun x => pure (Prod.map id scrubA1sSt x)) = pure ∘ Prod.map id scrubA1sSt from rfl,
          ← map_eq_bind_pure_comp]
        with_reducible exact (hDel u0).1
    · rw [mem_support_bind_iff] at hp
      obtain ⟨c, hc, hp⟩ := hp
      obtain ⟨cL, hcL1, hEq⟩ := mem_sim_liftCs1C hc
      rw [comp_caseSum_eval] at hp
      dsimp only [Expr.eval, Expr.v0] at hp
      simp only [ckx_get_zero] at hp
      cases c with
      | inr u0 => with_reducible exact (hDel u0).2 p hp
      | inl r0 =>
        rw [mem_ret_sim hp]
        cases cL with
        | inr _ => cases hEq
        | inl r =>
          obtain rfl := Sum.inl.inj hEq
          have hInl : ∀ c0 ∈ support ((a1sSendCheckLegC S F).eval
              (.cons (projVal a1sStTy s.1, projVal sendQTy xVal) .nil)),
              ∀ r' : a1sRS.denote, c0 = Sum.inl r' →
                r'.2.2.2.1 = projVal (B 32) s.1.2.2.1 ∧ r'.2.1.1.2 = projVal fgSimTy s.1.1.1.2 := by
            unfold a1sSendCheckLegC
            rw [letV_eval_eq _ (projVal a1sStTy s.1) rfl]
            apply supp_of_compRetInLast_box
            dsimp only [letV, bindV, Comp.letC, Comp.iteC, CompRetInLast]
            repeat' first | apply And.intro | intro _
            · exact ⟨fun _ h => by
                cases h
                dsimp only [Expr.eval, a1sMk, a1sG, a1sTp, a1sTpk, v, Var.vz, Var.vs]
                simp only [ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero]
                exact ⟨rfl, rfl⟩⟩
            · exact ⟨fun _ h => nomatch h⟩
          obtain ⟨hPk, hSim⟩ := hInl _ (mem_support_simulateQ _ _ hcL1) r rfl
          refine ⟨?_, ?_, hInv.2.2⟩
          · change ∃ sk, embedVal (B 32) r.2.2.2.1 = P.x25519Base sk
            rw [hPk, embedVal_projVal]
            exact hInv.1
          · change AuthSimFullInv P (projVal fgSimTy (embedVal fgSimTy r.2.1.1.2))
            rw [projVal_embedVal, hSim]
            exact hInv.2.1

section A1sArms
attribute [local irreducible] a1sCaseAPa2AtomicE

private theorem a1sArm_pairLeg_step {P : Primitives} {τ : Ty pqSig} (F : AuthKindFuels)
    (legC : Comp pqxdhOps pqGapDhIface [.prod fgSimTy τ] (.prod authRespTy fgSimTy))
    (x : (embedTy τ).denote) (s : a1s2ShadowStTy.denote) (qVal : authQueryAtomicTy.denote)
    (hInv : A1sFullShadowInv P s)
    (hMapOk : compMapOk pairSimMask [.pair simMask .eq] legC = true)
    (hPres : ∀ rL ∈ support (simulateQ (primElimL gapDhOracleSpec P)
        (legC.eval (.cons (projVal fgSimTy s.1.1.1.2, projVal τ x) .nil))),
      AuthSimFullInv P rL.2) :
    let core := Comp.bind (.ret (.pair (a1sSigBAtomicE (.fst .v1)) (.snd .v1)))
      (.bind (liftGdh1 legC (.pair (exprRename Var.succ (a1sSimAtomicE (.fst .v1)))
          (exprRename Var.succ .v0)))
        (.ret (.pair (.fst .v0) (.pair (.pair (.snd .v0) (.fst .v1)) (.snd .v1)))))
    WrapArmStep P scrubA1sSt (A1sFullShadowInv P)
      (a1sWrapNonSendArm F .v1 core) (a1sWrapNonSendArm F .v1 core)
      (.cons x (.cons (scrubA1sSt s) (.cons qVal .nil))) (.cons x (.cons s (.cons qVal .nil))) :=
  a1sWrapNonSendArm_step P F .v1 _ _ _ _ rfl hInv
    (fgCoreArm_pairLeg_scrub_and_pres legC (a1sSimAtomicE (.fst .v1))
      (a1sSigBAtomicE (.fst .v1)) (.snd .v1) .v0 _ _ rfl rfl rfl rfl hInv.2.2 hMapOk hPres)

private theorem a1s2KindHandleH_step {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (S : Setup) (b : QueryBudget) (s : a1s2ShadowStTy.denote) (t : AuthQuery S)
    (hInv : A1sFullShadowInv P s) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P)
        ((a1s2KindHandleH S b).eval (.cons (scrubA1sSt s) (.cons ((authCodec S).qenc t) .nil))))
      (Prod.map id scrubA1sSt <$> simulateQ (primElimL AuthSpecC P)
        ((a1s2KindHandle S b).eval (.cons s (.cons ((authCodec S).qenc t) .nil)))) ∧
    ∀ p ∈ support (simulateQ (primElimL AuthSpecC P)
        ((a1s2KindHandle S b).eval (.cons s (.cons ((authCodec S).qenc t) .nil)))),
      A1sFullShadowInv P p.2 := by
  dsimp only [a1s2KindHandleH, a1s2KindHandle]
  rw [dispatchAuthQ_eval_qenc _ _ t rfl, dispatchAuthQ_eval_qenc _ _ t rfl,
      dispatchAuthQEval_match, dispatchAuthQEval_match]
  set qVal : authQueryAtomicTy.denote := (authCodec S).qenc t
  let F := AuthKindFuels.ofBudget S b
  cases t with
  | initPrin _ =>
      dsimp only [AuthGapDhK.a1sArm_initPrin]
      exact a1sWrapNonSendArm_step P F .v1 _ _ _ _ rfl hInv
        (fgCoreArm_initPrin_scrub_and_pres P F (a1sCaseAPa2AtomicE (.fst .v1))
          (a1sSimAtomicE (.fst .v1)) (a1sSigBAtomicE (.fst .v1)) (.snd .v1) .v0 _ _
          (a1sCaseAPa2AtomicE_scrub_eq (.fst .v1) _ _ rfl) rfl rfl rfl rfl
          (a1sCaseAPa2AtomicE_inv P _ _ hInv.1) hInv.2.1 hInv.2.2)
  | corruptIK u =>
      dsimp only [AuthGapDhK.a1sArm_corrupt, fgCoreArm_corrupt]
      exact a1sArm_pairLeg_step F (fgCorruptLegC F) u.val s qVal hInv
        rfl (corruptLeg_pres P F _ hInv.2.1)
  | genSPK _ _ =>
      dsimp only [a1sArm_genSPKH, AuthGapDhK.a1sArm_genSPK]
      exact a1sWrapNonSendArm_step P F .v1 _ _ _ _ rfl hInv
        (fgCoreArm_genSPKH_scrub_and_pres hP F (a1sCaseAPa2AtomicE (.fst .v1))
          (a1sSimAtomicE (.fst .v1)) (a1sSigBAtomicE (.fst .v1)) (.snd .v1) .v0 _ _
          (a1sCaseAPa2AtomicE_scrub_eq (.fst .v1) _ _ rfl) rfl rfl rfl rfl
          (a1sCaseAPa2AtomicE_inv P _ _ hInv.1) hInv.2.1 hInv.2.2)
  | genOPK u j o =>
      dsimp only [AuthGapDhK.a1sArm_genOPK, fgCoreArm_genOPK]
      exact a1sArm_pairLeg_step F (fgGenOpkLegC F) (u.val, (j.val, o.val)) s qVal hInv
        rfl (genOpkLeg_pres P F _ hInv.2.1)
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
      with_reducible exact a1sArm_send_step hP S F _ _ s qVal qVal hInv
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
      dsimp only [AuthGapDhK.a1sArm_recv]
      exact a1sWrapNonSendArm_step P F .v1 _ _ _ _ rfl hInv
        (fgCoreArm_recv_scrub_and_pres hP S F _ (a1sSimAtomicE (.fst .v1))
          (a1sSigBAtomicE (.fst .v1)) (.snd .v1) .v0 _ _ rfl rfl rfl rfl hInv.2.1 hInv.2.2)
  | roQuery _ =>
      dsimp only [AuthGapDhK.a1sArm_roQuery]
      exact a1sWrapNonSendArm_step P F .v1 _ _ _ _ rfl hInv
        (fgCoreArm_roQuery_scrub_and_pres P F (a1sSimAtomicE (.fst .v1))
          (a1sSigBAtomicE (.fst .v1)) (.snd .v1) .v0 _ _ rfl rfl rfl rfl hInv.2.1 hInv.2.2)
  | roRootQuery _ _ =>
      dsimp only [a1sArm_roRootQueryH, AuthGapDhK.a1sArm_roRootQuery]
      exact a1sWrapNonSendArm_step P F .v1 _ _ _ _ rfl hInv
        (fgCoreArm_roRootQueryH_scrub_and_pres hP F (a1sSimAtomicE (.fst .v1))
          (a1sSigBAtomicE (.fst .v1)) (.snd .v1) .v0 _ _ rfl rfl rfl rfl hInv.2.1 hInv.2.2)
  | revealDhSecrets =>
      dsimp only [AuthGapDhK.a1sArm_revealDh]
      exact a1sWrapNonSendArm_step P F .v1 _ _ _ _ rfl hInv
        (fgCoreArm_revealDh_scrub_and_pres P (a1sSimAtomicE (.fst .v1))
          (a1sSigBAtomicE (.fst .v1)) (.snd .v1) _ _ rfl rfl rfl hInv.2.1 hInv.2.2)
  | registerKey sk =>
      dsimp only [AuthGapDhK.a1sArm_registerKey, fgCoreArm_registerKey]
      exact a1sArm_pairLeg_step F fgRegisterLegC sk s qVal hInv
        rfl (registerLeg_pres P _ hInv.2.1)
end A1sArms

/-! ## 7. Init/Finish invariants and program-level `AuthCoinDropRel` -/

/-- `emptySimE` satisfies `AuthSimFullInv P` for any secret bit `secb`. -/
private theorem emptySim_fullInv (P : Primitives) (secb : Bool) :
    AuthSimFullInv P ((emptySimE (.litBool secb)).eval (.nil : Env [])) := by
  refine ⟨?_, ⟨fun _ h => by simp [emptySimE, Expr.eval] at h,
    fun _ h => by simp [emptySimE, Expr.eval] at h⟩⟩
  simp [AuthSimBaseInv, AuthBaseStInv, emptySimE, emptyAuthStE, Expr.eval]

/-- Extract the underlying DSL support witness from an atomic init computation of the form
`Comp.bind (mapComp tlAuthSigDdh c) (.ret retE)`. -/
theorem mem_init_mapComp {P : Primitives} {a out : Ty pqSig} {β : Ty pqAtomicSig}
    (c : Comp pqxdhOps pqSigAndDdhIface [a] out)
    (retE : Expr pqAtomicOps [embedTy out, embedTy a] β)
    {x : (embedTy a).denote} {as : β.denote}
    (has : as ∈ support (simulateQ (primElimL AuthSpecC P)
      ((Comp.bind (mapComp tlAuthSigDdh c) (.ret retE)).eval (.cons x .nil)))) :
    ∃ rL ∈ support (c.eval (.cons (projVal a x) .nil)),
      as = retE.eval (.cons (embedVal out rL) (.cons x .nil)) := by
  have has0 : as ∈ support ((Comp.bind (mapComp tlAuthSigDdh c) (.ret retE)).eval (.cons x .nil)) :=
    mem_support_simulateQ (primElimL sigAndDdhSpec P) _ has
  rw [comp_bind_eval, mem_support_bind_iff] at has0
  obtain ⟨_, hmap, has0⟩ := has0
  obtain ⟨rL, hrL, rfl⟩ := mem_mapCompC c hmap
  rw [comp_ret_eval, support_pure, Set.mem_singleton_iff] at has0
  exact ⟨rL, hrL, has0⟩

/-- Establish `A1gFullShadowInv P` and `scrubA1gSt` idempotence for any initial `a1g2ShadowStTy`
built from `fgInit2Dsl`-style challenger parameters `(uv.1, uv.2, role, spk?)`, `emptySimE secb`,
and empty shadow-aux state. -/
theorem a1gShadowSt_init_inv (P : Primitives)
    (uv : (Ty.prod (PB 32) (PB 32) : Ty pqAtomicSig).denote)
    (hUV : (∃ u, uv.1 = P.x25519Base u) ∧ (∃ v, uv.2 = P.x25519Base v))
    (pa : a1gParams2Ty.denote) (sim : fgSimTy.denote) (sigB : ℕ) (secb : Bool)
    (hPa : pa.1 = uv.1 ∧ pa.2.1 = uv.2) (hSim : sim = (emptySimE (.litBool secb)).eval .nil) :
    let st : a1g2ShadowStTy.denote :=
      (((embedVal a1gParams2Ty pa, embedVal fgSimTy sim), sigB),
        emptyFgAuthShadowAuxE.eval (.nil : Env []))
    A1gFullShadowInv P st ∧ scrubA1gSt st = st := by
  refine ⟨⟨?_, ?_, fun _ h => nomatch h⟩, ?_⟩
  · change AuthParamsBaseInv P (projVal a1gParams2Ty (embedVal a1gParams2Ty pa))
    rw [projVal_embedVal]
    exact ⟨hPa.1 ▸ hUV.1, hPa.2 ▸ hUV.2⟩
  · change AuthSimFullInv P (projVal fgSimTy (embedVal fgSimTy sim))
    rw [projVal_embedVal, hSim]
    exact emptySim_fullInv P secb
  · dsimp only [scrubA1gSt]
    change (((embedVal a1gParams2Ty pa, scrubSimAtom (embedVal fgSimTy sim)), _), _) = _
    rw [hSim, scrubSimAtom_embedVal, scrubSim_emptySimE]

private theorem a1g2KindInit_inv (P : Primitives) (S : Setup) (b : QueryBudget)
    (uv : (Ty.prod (PB 32) (PB 32) : Ty pqAtomicSig).denote)
    (hUV : (∃ u, uv.1 = P.x25519Base u) ∧ (∃ v, uv.2 = P.x25519Base v)) :
    ∀ as ∈ support (simulateQ (primElimL AuthSpecC P)
        ((a1g2KindInit S b).eval (.cons uv .nil))),
      A1gFullShadowInv P as.2 ∧ scrubA1gSt as.2 = as.2 := by
  intro as has
  dsimp only [a1g2KindInit] at has
  obtain ⟨rL, hrL, rfl⟩ := mem_init_mapComp (a1g2InitDsl S b.q_total) _ has
  unfold a1g2InitDsl fgInit2Dsl at hrL
  rw [bindV_eval_eq, liftGdhComp_eval, mem_support_bind_iff] at hrL
  obtain ⟨r0, hr0, hrL⟩ := hrL
  rw [comp_ret_eval, support_pure, Set.mem_singleton_iff] at hrL
  have hr0' := mem_support_liftGdhToSign hr0
  rw [bindV_eval_eq, mem_support_bind_iff] at hr0'
  obtain ⟨role, -, hr0'⟩ := hr0'
  rw [bindV_eval_eq, mem_support_bind_iff] at hr0'
  obtain ⟨spk?, -, hr0'⟩ := hr0'
  rw [bindV_eval_eq, mem_support_bind_iff] at hr0'
  obtain ⟨secb, -, hr0'⟩ := hr0'
  rw [comp_ret_eval, support_pure, Set.mem_singleton_iff] at hr0'
  exact a1gShadowSt_init_inv P uv hUV rL.2.1.1 rL.2.1.2 rL.2.2 secb
    (by
      rw [hrL, hr0']
      exact ⟨rfl, rfl⟩)
    (by
      rw [hrL, hr0']
      rfl)

private theorem a1s2KindInit_inv (P : Primitives) (S : Setup) (b : QueryBudget)
    (pk : (PB 32 : Ty pqAtomicSig).denote) (hpk : ∃ sk, pk = P.x25519Base sk) :
    ∀ as ∈ support (simulateQ (primElimL AuthSpecC P)
        ((a1s2KindInit S b).eval (.cons pk .nil))),
      A1sFullShadowInv P as.2 ∧ scrubA1sSt as.2 = as.2 := by
  intro as has
  dsimp only [a1s2KindInit] at has
  obtain ⟨rL, hrL, rfl⟩ := mem_init_mapComp (a1sInit2Dsl S b.q_total) _ has
  unfold a1sInit2Dsl at hrL
  rw [bindV_eval_eq, mem_support_bind_iff] at hrL
  obtain ⟨k, -, hrL⟩ := hrL
  rw [bindV_eval_eq, mem_support_bind_iff] at hrL
  obtain ⟨secb, -, hrL⟩ := hrL
  rw [letV_eval, comp_ret_eval, support_pure, Set.mem_singleton_iff] at hrL
  have hrLSim : rL.2.1.1.2 = (emptySimE (.litBool secb)).eval .nil := by
    rw [hrL]
    rfl
  have hrLPk : rL.2.2.2.1 = projVal (B 32) pk := by
    rw [hrL]
    rfl
  dsimp only [Expr.eval, Expr.v0]
  simp only [ckx_get_zero]
  refine ⟨⟨?_, ?_, fun _ h => nomatch h⟩, ?_⟩
  · change ∃ sk, embedVal (B 32) rL.2.2.2.1 = P.x25519Base sk
    rw [hrLPk, embedVal_projVal]
    exact hpk
  · change AuthSimFullInv P (projVal fgSimTy (embedVal fgSimTy rL.2.1.1.2))
    rw [projVal_embedVal, hrLSim]
    exact emptySim_fullInv P secb
  · dsimp only [scrubA1sSt]
    change ((((_, scrubSimAtom (embedVal fgSimTy rL.2.1.1.2)), _), _), _) =
      ((((_, embedVal fgSimTy rL.2.1.1.2), _), _), _)
    rw [hrLSim, scrubSimAtom_embedVal, scrubSim_emptySimE]
    rfl

private theorem fgExtract2K_scrub_eq (S : Setup) (F : AuthKindFuels)
    (pa : a1gParams2Ty.denote) (sim : fgSimTy.denote) :
    (fgExtract2K S F).eval
        (Env.cons (t := .prod a1gParams2Ty fgSimTy) (pa, scrubSim sim) .nil) =
      (fgExtract2K S F).eval
        (Env.cons (t := .prod a1gParams2Ty fgSimTy) (pa, sim) .nil) :=
  (EnvRel.nil.cons (k := .pair .eq simMask)
    (show (ScrubMask.pair .eq simMask).Rel (τ := .prod a1gParams2Ty fgSimTy)
        (pa, scrubSim sim) (pa, sim) from
      ⟨rfl, simMask_rel_scrub sim⟩)).comp_eval (fgExtract2K S F) rfl

theorem a1g2KindFinish_scrub_eq (S : Setup) (b : QueryBudget)
    (s : a1g2ShadowStTy.denote) (bOut : Bool) :
    (AuthGapDhK.a1g2KindFinish S b).eval (.cons (scrubA1gSt s) (.cons bOut .nil)) =
      (AuthGapDhK.a1g2KindFinish S b).eval (.cons s (.cons bOut .nil)) := by
  unfold AuthGapDhK.a1g2KindFinish
  rw [liftGdh1_eval, liftGdh1_eval]
  simp only [Expr.eval, Expr.v0, Env.get, scrubA1gSt]
  refine congrArg (fun m => embedVal _ <$> liftGdhToSign m) ?_
  change (fgExtract2K S _).eval
      (Env.cons (t := .prod a1gParams2Ty fgSimTy)
        (projVal a1gParams2Ty s.1.1.1, projVal fgSimTy (scrubSimAtom s.1.1.2)) .nil) =
    (fgExtract2K S _).eval
      (Env.cons (t := .prod a1gParams2Ty fgSimTy)
        (projVal a1gParams2Ty s.1.1.1, projVal fgSimTy s.1.1.2) .nil)
  rw [projVal_scrubSimAtom, fgExtract2K_scrub_eq]

private theorem handlerImpl_run_inl {Sg : Sig} {O : Ops Sg} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface Sg T} {G : OracleSpec κ} {C : GameCodec Sg G}
    {σ : Ty Sg} (h : Comp O I [σ, C.Q] (.prod C.R σ)) (num : ℕ)
    {α : Type} (mx : Fin (num + 1) → OracleComp (unifSpec + G) α) (s : σ.denote) :
    (simulateQ (handlerImpl (C := C) h) (liftM ((unifSpec + G).query (.inl num)) >>= mx)).run s =
      (I.fwdU num >>= fun u => (simulateQ (handlerImpl (C := C) h) (mx u)).run s) := by
  simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
    monadLift_self, handlerImpl, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, id_eq]
  rfl

private theorem handlerImpl_run_inr {Sg : Sig} {O : Ops Sg} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface Sg T} {G : OracleSpec κ} {C : GameCodec Sg G}
    {σ : Ty Sg} (h : Comp O I [σ, C.Q] (.prod C.R σ)) (t : κ)
    {α : Type} (mx : G t → OracleComp (unifSpec + G) α) (s : σ.denote) :
    (simulateQ (handlerImpl (C := C) h) (liftM ((unifSpec + G).query (.inr t)) >>= mx)).run s =
      (h.eval (.cons s (.cons (C.qenc t) .nil)) >>= fun p =>
        (simulateQ (handlerImpl (C := C) h) (mx (C.rdec t p.1))).run p.2) := by
  simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
    monadLift_self, handlerImpl, StateT.run_bind, StateT.run_mk, bind_assoc, pure_bind, id_eq]

private theorem simulateQ_handlerImpl_coinDrop_scrub {Sg : Sig} {O : Ops Sg} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface Sg T} {G : OracleSpec κ} {C : GameCodec Sg G}
    {ιX : Type} {X : OracleSpec.{0, 0} ιX}
    (φ : QueryImpl T (OracleComp (PrimBaseSpec + X))) {σ : Ty Sg}
    (h' h : Comp O I [σ, C.Q] (.prod C.R σ))
    (scrubSt : σ.denote → σ.denote) (Inv : σ.denote → Prop)
    (hStep : ∀ (s : σ.denote) (t : κ), Inv s →
      AuthCoinDropRel
        (simulateQ φ (h.eval (.cons (scrubSt s) (.cons (C.qenc t) .nil))))
        (Prod.map id scrubSt <$> simulateQ φ (h'.eval (.cons s (.cons (C.qenc t) .nil)))) ∧
      ∀ p ∈ support (simulateQ φ (h'.eval (.cons s (.cons (C.qenc t) .nil)))), Inv p.2)
    {α : Type} (oa : OracleComp (unifSpec + G) α) :
    ∀ (s : σ.denote), Inv s →
      AuthCoinDropRel
        (simulateQ φ ((simulateQ (handlerImpl (C := C) h) oa).run (scrubSt s)))
        (Prod.map id scrubSt <$> simulateQ φ ((simulateQ (handlerImpl (C := C) h') oa).run s)) ∧
      ∀ bs ∈ support (simulateQ φ ((simulateQ (handlerImpl (C := C) h') oa).run s)),
        Inv bs.2 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s hInv
    refine ⟨.of_eq ?_, fun bs hbs => ?_⟩
    · simp only [simulateQ_pure, StateT.run_pure, map_pure, Prod.map, id_eq]
    · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hbs
      exact hbs ▸ hInv
  | query_bind q mx ih =>
    intro s hInv
    cases q with
    | inl num =>
      rw [handlerImpl_run_inl, handlerImpl_run_inl, simulateQ_bind, simulateQ_bind]
      refine ⟨?_, fun bs hbs => ?_⟩
      · simp only [map_eq_bind_pure_comp, bind_assoc]
        refine .bind _ _ _ fun u _ => ?_
        rw [← map_eq_bind_pure_comp]
        exact (ih u s hInv).1
      · rw [mem_support_bind_iff] at hbs
        obtain ⟨u, _, hbs⟩ := hbs
        exact (ih u s hInv).2 bs hbs
    | inr t =>
      obtain ⟨hRel, hPres⟩ := hStep s t hInv
      rw [handlerImpl_run_inr, handlerImpl_run_inr, simulateQ_bind, simulateQ_bind]
      refine ⟨?_, fun bs hbs => ?_⟩
      · refine .trans _ _ _ (hRel.bind_left _) ?_
        rw [map_eq_bind_pure_comp, bind_assoc]
        simp only [pure_bind, Function.comp_def, Prod.map, id_eq]
        rw [map_eq_bind_pure_comp, bind_assoc]
        refine .bind _ _ _ fun p hp => ?_
        rw [← map_eq_bind_pure_comp]
        exact (ih (C.rdec t p.1) p.2 (hPres p hp)).1
      · rw [mem_support_bind_iff] at hbs
        obtain ⟨p, hp, hbs⟩ := hbs
        exact (ih (C.rdec t p.1) p.2 (hPres p hp)).2 bs hbs

theorem costedReduction_auth_elim_scrub (S : Setup) (P : Primitives)
    {rIn σ out : Ty pqAtomicSig}
    (init : Comp pqAtomicOps pqAuthSigAndDdhIface [rIn] (.prod .unit σ))
    (handleH handle : Comp pqAtomicOps pqAuthSigAndDdhIface [σ, (authCodec S).Q] (.prod (authCodec S).R σ))
    (finish : Comp pqAtomicOps pqAuthSigAndDdhIface [σ, .bool] out)
    (scrubSt : σ.denote → σ.denote) (Inv : σ.denote → Prop)
    (A : (Ty.unit : Ty pqAtomicSig).denote →
      OracleComp (unifSpec + authSpec S) (Ty.bool : Ty pqAtomicSig).denote)
    (x : rIn.denote)
    (hInit : ∀ as ∈ support (simulateQ (primElimL AuthSpecC P) (init.eval (.cons x .nil))),
      Inv as.2 ∧ scrubSt as.2 = as.2)
    (hStep : ∀ (s : σ.denote) (t : AuthQuery S), Inv s →
      AuthCoinDropRel
        (simulateQ (primElimL AuthSpecC P)
          (handleH.eval (.cons (scrubSt s) (.cons ((authCodec S).qenc t) .nil))))
        (Prod.map id scrubSt <$> simulateQ (primElimL AuthSpecC P)
          (handle.eval (.cons s (.cons ((authCodec S).qenc t) .nil)))) ∧
      ∀ p ∈ support (simulateQ (primElimL AuthSpecC P)
          (handle.eval (.cons s (.cons ((authCodec S).qenc t) .nil)))),
        Inv p.2)
    (hFin : ∀ (s : σ.denote) (bOut : Bool),
      finish.eval (.cons (scrubSt s) (.cons bOut .nil)) =
        finish.eval (.cons s (.cons bOut .nil))) :
    let progH : CostedReduction pqAtomicOps pqAuthSigAndDdhIface (authSpec S) (authCodec S)
      rIn .unit .bool out :=
      { σ := σ, init := init, handle := handleH, finish := finish }
    let prog : CostedReduction pqAtomicOps pqAuthSigAndDdhIface (authSpec S) (authCodec S)
      rIn .unit .bool out :=
      { σ := σ, init := init, handle := handle, finish := finish }
    AuthCoinDropRel
      (simulateQ (primElimL sigAndDdhSpec P) (progH.eval A x))
      (simulateQ (primElimL sigAndDdhSpec P) (prog.eval A x)) := by
  intro progH prog
  dsimp only [progH, prog, CostedReduction.eval, CostedReduction.impl]
  change AuthCoinDropRel
    (simulateQ (primElimL AuthSpecC P) _)
    (simulateQ (primElimL AuthSpecC P) _)
  rw [simulateQ_bind, simulateQ_bind]
  refine .bind _ _ _ fun as has => ?_
  obtain ⟨hInv0, hScrub0⟩ := hInit as has
  rw [simulateQ_bind, simulateQ_bind]
  conv_lhs => rw [← hScrub0]
  have hRun := (simulateQ_handlerImpl_coinDrop_scrub (primElimL AuthSpecC P)
    handle handleH scrubSt Inv hStep (A as.1) as.2 hInv0).1
  refine .trans _ _ _ (hRun.bind_left _) (.of_eq ?_)
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Prod.map, id_eq]
  refine bind_congr_eq rfl fun bs => ?_
  rw [hFin bs.2 bs.1]

/-- **Advantage side** (`a1g2`): `AuthCoinDropRel` after pure primitive elimination on challenger
base-point inputs. -/
theorem a1g2KindProgH_elim (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P)
    (A : (Ty.unit : Ty pqAtomicSig).denote →
      OracleComp (unifSpec + authSpec S) (Ty.bool : Ty pqAtomicSig).denote)
    (x : (Ty.prod (PB 32) (PB 32) : Ty pqAtomicSig).denote)
    (hUV : (∃ u, x.1 = P.x25519Base u) ∧ (∃ v, x.2 = P.x25519Base v)) :
    AuthCoinDropRel
      (simulateQ (primElimL sigAndDdhSpec P) ((a1g2KindProgH S b).eval A x))
      (simulateQ (primElimL sigAndDdhSpec P) ((a1g2KindProg S b).eval A x)) :=
  costedReduction_auth_elim_scrub S P
    (a1g2KindInit S b) (a1g2KindHandleH S b) (a1g2KindHandle S b)
    (AuthGapDhK.a1g2KindFinish S b) scrubA1gSt (A1gFullShadowInv P) A x
    (a1g2KindInit_inv P S b x hUV) (a1g2KindHandleH_step hP S b)
    (a1g2KindFinish_scrub_eq S b)

/-- **Advantage side** (`a1s2`): `AuthCoinDropRel` after pure primitive elimination on challenger
base-point inputs. -/
theorem a1s2KindProgH_elim (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P)
    (A : (Ty.unit : Ty pqAtomicSig).denote →
      OracleComp (unifSpec + authSpec S) (Ty.bool : Ty pqAtomicSig).denote)
    (x : (PB 32 : Ty pqAtomicSig).denote) (hpk : ∃ sk, x = P.x25519Base sk) :
    AuthCoinDropRel
      (simulateQ (primElimL sigAndDdhSpec P) ((a1s2KindProgH S b).eval A x))
      (simulateQ (primElimL sigAndDdhSpec P) ((a1s2KindProg S b).eval A x)) :=
  costedReduction_auth_elim_scrub S P
    (a1s2KindInit S b) (a1s2KindHandleH S b) (a1s2KindHandle S b)
    AuthGapDhK.a1s2KindFinish scrubA1sSt (A1sFullShadowInv P) A x
    (a1s2KindInit_inv P S b x hpk) (a1s2KindHandleH_step hP S b) fun s bOut => by
      unfold AuthGapDhK.a1s2KindFinish
      rw [comp_ret_eval, comp_ret_eval, liftExpr1_eval, liftExpr1_eval]
      refine congrArg (fun v => pure (embedVal (.prod (B 1569) (B 64)) v)) ?_
      simp only [eCaseOpt, Expr.eval, v, ckx_refl_wk, ckx_get_zero, Expr.v0, scrubA1sSt]
      rfl

/-- Pull an environment back along a variable renaming. -/
@[expose] def envPull {S : _root_.ReductionDsl.Sig} {Δ : List (Ty S)} :
    {Γ : List (Ty S)} → (∀ {a}, Var Γ a → Var Δ a) → Env Δ → Env Γ
  | [], _, _ => .nil
  | _ :: _, ξ, ρ' => .cons (ρ'.get (ξ .zero)) (envPull (fun v => ξ (.succ v)) ρ')

theorem envPull_get {S : _root_.ReductionDsl.Sig} {Δ : List (Ty S)} :
    ∀ {Γ : List (Ty S)} (ξ : ∀ {a}, Var Γ a → Var Δ a) (ρ' : Env Δ) {a : Ty S} (v : Var Γ a),
      ρ'.get (ξ v) = (envPull ξ ρ').get v
  | _ :: _, _, _, _, .zero => rfl
  | _ :: _, ξ, ρ', _, .succ v => envPull_get (fun v => ξ (.succ v)) ρ' v

section Lifts

variable {S : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S} {ι : Type}
  {T : OracleSpec.{0} ι} {I : _root_.ReductionDsl.Iface S T}

theorem compRename_crel {skip : ι → Prop} {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) {c' c : Comp O I Γ t} (h : CRel skip c' c) :
    CRel skip (compRename ξ c') (compRename ξ c) :=
  .atom fun ρ' => by
    rw [compRename_eval c' ξ (envPull ξ ρ') ρ' (envPull_get ξ ρ'),
      compRename_eval c ξ (envPull ξ ρ') ρ' (envPull_get ξ ρ')]
    exact h.eval _

theorem compRename_celim {φ : QueryImpl T (OracleComp T)} {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) {c' c : Comp O I Γ t} (h : CElim φ c' c) :
    CElim φ (compRename ξ c') (compRename ξ c) :=
  .atom fun ρ' => by
    rw [compRename_eval c' ξ (envPull ξ ρ') ρ' (envPull_get ξ ρ'),
      compRename_eval c ξ (envPull ξ ρ') ρ' (envPull_get ξ ρ')]
    exact h.eval _

end Lifts

section Dispatch

variable {ι : Type} {T : OracleSpec.{0} ι} {I : _root_.ReductionDsl.Iface pqAtomicSig T}
  {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}

theorem dispatchAuthQ_crel {skip : ι → Prop} (qE : Expr pqAtomicOps Γ authQueryAtomicTy)
    {a1' a1 a2' a2 : Comp pqAtomicOps I (.nat :: Γ) out}
    {a3' a3 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out}
    {a4' a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out}
    {a5' a5 a6' a6 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out}
    {a7' a7 a8' a8 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out}
    {a9' a9 : Comp pqAtomicOps I (_root_.ReductionDsl.PB 192 :: Γ) out}
    {a10' a10 : Comp pqAtomicOps I (.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32) :: Γ) out}
    {a11' a11 : Comp pqAtomicOps I (.unit :: Γ) out}
    {a12' a12 : Comp pqAtomicOps I (_root_.ReductionDsl.PB 32 :: Γ) out}
    (h1 : CRel skip a1' a1) (h2 : CRel skip a2' a2) (h3 : CRel skip a3' a3)
    (h4 : CRel skip a4' a4) (h5 : CRel skip a5' a5) (h6 : CRel skip a6' a6)
    (h7 : CRel skip a7' a7) (h8 : CRel skip a8' a8) (h9 : CRel skip a9' a9)
    (h10 : CRel skip a10' a10) (h11 : CRel skip a11' a11) (h12 : CRel skip a12' a12) :
    CRel skip (dispatchAuthQ qE a1' a2' a3' a4' a5' a6' a7' a8' a9' a10' a11' a12')
      (dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) := by
  unfold dispatchAuthQ
  exact .caseSum _ h1 (.caseSum _ (compRename_crel _ h2) (.caseSum _ (compRename_crel _ h3)
    (.caseSum _ (compRename_crel _ h4) (.caseSum _ (compRename_crel _ h5)
    (.caseSum _ (compRename_crel _ h6) (.caseSum _ (compRename_crel _ h7)
    (.caseSum _ (compRename_crel _ h8) (.caseSum _ (compRename_crel _ h9)
    (.caseSum _ (compRename_crel _ h10) (.caseSum _ (compRename_crel _ h11)
      (compRename_crel _ h12)))))))))))

theorem dispatchAuthQ_celim {φ : QueryImpl T (OracleComp T)}
    (qE : Expr pqAtomicOps Γ authQueryAtomicTy)
    {a1' a1 a2' a2 : Comp pqAtomicOps I (.nat :: Γ) out}
    {a3' a3 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out}
    {a4' a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out}
    {a5' a5 a6' a6 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out}
    {a7' a7 a8' a8 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out}
    {a9' a9 : Comp pqAtomicOps I (_root_.ReductionDsl.PB 192 :: Γ) out}
    {a10' a10 : Comp pqAtomicOps I (.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32) :: Γ) out}
    {a11' a11 : Comp pqAtomicOps I (.unit :: Γ) out}
    {a12' a12 : Comp pqAtomicOps I (_root_.ReductionDsl.PB 32 :: Γ) out}
    (h1 : CElim φ a1' a1) (h2 : CElim φ a2' a2) (h3 : CElim φ a3' a3)
    (h4 : CElim φ a4' a4) (h5 : CElim φ a5' a5) (h6 : CElim φ a6' a6)
    (h7 : CElim φ a7' a7) (h8 : CElim φ a8' a8) (h9 : CElim φ a9' a9)
    (h10 : CElim φ a10' a10) (h11 : CElim φ a11' a11) (h12 : CElim φ a12' a12) :
    CElim φ (dispatchAuthQ qE a1' a2' a3' a4' a5' a6' a7' a8' a9' a10' a11' a12')
      (dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) := by
  unfold dispatchAuthQ
  exact .caseSum _ h1 (.caseSum _ (compRename_celim _ h2) (.caseSum _ (compRename_celim _ h3)
    (.caseSum _ (compRename_celim _ h4) (.caseSum _ (compRename_celim _ h5)
    (.caseSum _ (compRename_celim _ h6) (.caseSum _ (compRename_celim _ h7)
    (.caseSum _ (compRename_celim _ h8) (.caseSum _ (compRename_celim _ h9)
    (.caseSum _ (compRename_celim _ h10) (.caseSum _ (compRename_celim _ h11)
      (compRename_celim _ h12)))))))))))

end Dispatch

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHRefine
