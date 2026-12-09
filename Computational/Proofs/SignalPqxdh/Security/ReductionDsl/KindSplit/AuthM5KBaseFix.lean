/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.PqFixFacts -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.PqFixLift -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.LegFixOkBase
import Computational.Proofs.SignalPqxdh.PqFixRename
import Computational.Proofs.WordRAM.Compile.LenAIRfl

/-!
# `allOpsE pqFixOkE` / `legFixOkE` Lemmas for `AuthM5KBase`

Proves fixed-width operator side conditions for every shared Audit M5 building block in
`AuthM5KBase` — both atomic shadow/lift combinators (`roM5ShadowArmC`, `roRootM5ShadowArmC`,
`syncM5ShadowRespC`, `liftM5Comp1`, `liftM5PrimChal1`) and every shared `pqxdhOps` expression and
computation — so all downstream Stage 2C reductions (`ckSend`, `mkSend`, `ckRecv`, `mkRecv`,
`cpa`, `int`) discharge `allOpsE pqFixOkE = true` modularly in seconds.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseFix

open OracleSpec OracleComp
open _root_.SignalPqxdh (Setup Bytes authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface pqChalIface ChallengerOracle B)
open _root_.ReductionDsl (Ty Var Expr Comp Iface pqAtomicSig pqAtomicOps PB)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  TagLift AtomicIface embedTy mapExpr mapComp)
open _root_.Computational.Proofs.SignalPqxdh.PqFixFacts (pqFixOkE)
open _root_.Computational.Proofs.SignalPqxdh.PqFixLift (
  legFixOkE QueryFixOk mapExpr_allOpsE mapComp_allOpsE mapSamp_allOpsE)
open _root_.Computational.Proofs.SignalPqxdh.PqFixRename (
  exprRename_allOpsE_pqFixOkE compRename_allOpsE_pqFixOkE)
open _root_.Computational.Proofs.SignalPqxdh.LegFixOkBase (
  allOpsE_bind_of allOpsE_cite_of)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext liftPrimComp drKeyTy msgKeysTy authStateTy authHybridStateTy
  sendQTy recvQTy sessionIdTy)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  roAvlTy roRootAvlTy roBothAvlTy roListAtomicTy roRootListAtomicTy authRespAtomicTy
  liftExpr1 liftExpr2 aNoneAtomicE aDrKeyAtomicE aRootKdfAtomicE
  roShadowStepC roRootShadowStepC syncRoBothC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  roCacheLegTy rootRoCacheLegTy idealRootCacheTy m5MkSaltCacheTy authM5StateTy bKeyTy mkKeyTy
  bKeyEq mkKeyEq isTargetB2RootKeyE authM5AtomicTy authM5ShadowStTy
  m5RoCacheE m5RootRoCacheE m5HasWonE m5SetRoCacheE m5SetRootRoCacheE
  roM5ShadowArmC roRootM5ShadowArmC syncM5ShadowRespC liftM5Comp1 liftM5PrimChal1
  m5InitPrin1KeyB m5CorruptB m5GenSpkB m5GenOpkB m5RegisterB
  preparedM5SendTy m5PersistPreparedSendE finishAuthM5SendNoPE prepareAuthM5SendKC
  finishNonIdealSendKC finishUnifSendKC m5RecvSchedResTy preparedM5RecvTy
  prepareAuthM5RecvKC finishAuthM5RecvKC evalIdealRootCacheKC evalMkSaltCacheKC
  evalCorruptedTailKC finishRecvG3_7TailKC evalRecvScheduleG3_7KC
  finalizeAuthM5HybKC finalizeAuthM5ClosedKC)

/-! ## Generic `liftPrimComp` and `liftM5*` transfer -/

theorem liftPrimComp_allOpsE_legFixOkE {C : ChallengerOracle} {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) (h : c.allOpsE legFixOkE = true) :
    (liftPrimComp (C := C) c).allOpsE legFixOkE = true := by
  induction c with
  | ret e => exact h
  | query g e => exact h
  | sample s => exact h
  | bind c k ihc ihk =>
    simp only [liftPrimComp, Comp.allOpsE, Bool.and_eq_true] at h ⊢
    exact ⟨ihc h.1, ihk h.2⟩
  | ite b c₁ c₂ ih₁ ih₂ =>
    simp only [liftPrimComp, Comp.allOpsE, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih₁ h.2.1, ih₂ h.2.2⟩
  | caseOpt e n s ihn ihs =>
    simp only [liftPrimComp, Comp.allOpsE, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ihn h.2.1, ihs h.2.2⟩
  | caseSum e l r ihl ihr =>
    simp only [liftPrimComp, Comp.allOpsE, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ihl h.2.1, ihr h.2.2⟩
  | iter k init step ihs =>
    simp only [liftPrimComp, Comp.allOpsE, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ihs h.2⟩
  | findM k xs p ihp =>
    simp only [liftPrimComp, Comp.allOpsE, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ihp h.2⟩
  | anyM k xs p ihp =>
    simp only [liftPrimComp, Comp.allOpsE, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ihp h.2⟩
  | mapM k xs f ihf =>
    simp only [liftPrimComp, Comp.allOpsE, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ihf h.2⟩
  | consumeFirstM k xs p mk ihp =>
    simp only [liftPrimComp, Comp.allOpsE, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ihp h.2.1, h.2.2⟩
  | foldM k b xs f ihf =>
    simp only [liftPrimComp, Comp.allOpsE, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, h.2.1, ihf h.2.2⟩

theorem liftM5Comp1_allOpsE {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} {A : AtomicIface T} {tl : TagLift I A}
    (htl : QueryFixOk tl) {a r : PT} (c : Comp pqxdhOps I [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a))
    (he : e.allOpsE pqFixOkE = true) (hc : c.allOpsE legFixOkE = true) :
    (liftM5Comp1 tl c e).allOpsE pqFixOkE = true := by
  simp only [liftM5Comp1, Comp.allOpsE, Bool.and_eq_true]
  exact ⟨he, (compRename_allOpsE_pqFixOkE _ _).trans (mapComp_allOpsE htl c hc)⟩

theorem liftM5PrimChal1_allOpsE {C : ChallengerOracle}
    {A : AtomicIface (_root_.SignalPqxdh.PrimBaseSpec + C.spec)}
    {tl : TagLift (pqChalIface C) A} (htl : QueryFixOk tl)
    {a r : PT} (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a))
    (he : e.allOpsE pqFixOkE = true) (hc : c.allOpsE legFixOkE = true) :
    (liftM5PrimChal1 tl c e).allOpsE pqFixOkE = true :=
  liftM5Comp1_allOpsE htl _ e he (liftPrimComp_allOpsE_legFixOkE c hc)

/-! ## Atomic M5 accessors, AVL shadow RO arms, and shadow sync -/

private theorem liftExpr1_allOpsE {a b : PT} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a] b) (argE : Expr pqAtomicOps Γ (embedTy a))
    (he : e.allOpsE legFixOkE = true) (hArg : argE.allOpsE pqFixOkE = true) :
    (liftExpr1 e argE).allOpsE pqFixOkE = true := by
  simp only [liftExpr1, Expr.allOpsE, Bool.and_eq_true]
  exact ⟨hArg, (exprRename_allOpsE_pqFixOkE _ _).trans ((mapExpr_allOpsE e).trans he)⟩

private theorem liftExpr2_allOpsE {a b c : PT} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a, b] c)
    (a0 : Expr pqAtomicOps Γ (embedTy a)) (a1 : Expr pqAtomicOps Γ (embedTy b))
    (he : e.allOpsE legFixOkE = true)
    (h0 : a0.allOpsE pqFixOkE = true) (h1 : a1.allOpsE pqFixOkE = true) :
    (liftExpr2 e a0 a1).allOpsE pqFixOkE = true := by
  simp only [liftExpr2, Expr.allOpsE, Bool.and_eq_true]
  exact ⟨h1, (exprRename_allOpsE_pqFixOkE _ _).trans h0,
    (exprRename_allOpsE_pqFixOkE _ _).trans ((mapExpr_allOpsE e).trans he)⟩

theorem m5RoCacheE_allOpsE {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (h : mstE.allOpsE pqFixOkE = true) :
    (m5RoCacheE mstE).allOpsE pqFixOkE = true :=
  liftExpr1_allOpsE _ mstE rfl h

theorem m5RootRoCacheE_allOpsE {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (h : mstE.allOpsE pqFixOkE = true) :
    (m5RootRoCacheE mstE).allOpsE pqFixOkE = true :=
  liftExpr1_allOpsE _ mstE rfl h

theorem m5HasWonE_allOpsE {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (h : mstE.allOpsE pqFixOkE = true) :
    (m5HasWonE mstE).allOpsE pqFixOkE = true :=
  liftExpr1_allOpsE _ mstE rfl h

theorem m5SetRoCacheE_allOpsE {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (roE : Expr pqAtomicOps Γ roListAtomicTy)
    (h1 : mstE.allOpsE pqFixOkE = true) (h2 : roE.allOpsE pqFixOkE = true) :
    (m5SetRoCacheE mstE roE).allOpsE pqFixOkE = true := by
  unfold m5SetRoCacheE
  exact liftExpr2_allOpsE _ _ _ rfl h2 h1

theorem m5SetRootRoCacheE_allOpsE {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (rootE : Expr pqAtomicOps Γ roRootListAtomicTy)
    (h1 : mstE.allOpsE pqFixOkE = true) (h2 : rootE.allOpsE pqFixOkE = true) :
    (m5SetRootRoCacheE mstE rootE).allOpsE pqFixOkE = true := by
  unfold m5SetRootRoCacheE
  exact liftExpr2_allOpsE _ _ _ rfl h2 h1

theorem roShadowStepC_allOpsE {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ roListAtomicTy) (tblE : Expr pqAtomicOps Γ roAvlTy)
    (secE : Expr pqAtomicOps Γ (PB 192))
    (h1 : roListE.allOpsE pqFixOkE = true) (h2 : tblE.allOpsE pqFixOkE = true)
    (h3 : secE.allOpsE pqFixOkE = true) :
    (roShadowStepC A cap roListE tblE secE).allOpsE pqFixOkE = true := by
  unfold roShadowStepC
  simp only [Comp.allOpsE, Expr.allOpsE, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
    h1, h2, h3, mapSamp_allOpsE, Bool.and_true, Bool.true_and, Bool.and_eq_true]
  refine ⟨rfl, ?_, ?_⟩
  · as_aux_lemma => kernel_rfl
  · as_aux_lemma => kernel_rfl

theorem roRootShadowStepC_allOpsE {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (rootListE : Expr pqAtomicOps Γ roRootListAtomicTy) (tblE : Expr pqAtomicOps Γ roRootAvlTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32)))
    (h1 : rootListE.allOpsE pqFixOkE = true) (h2 : tblE.allOpsE pqFixOkE = true)
    (h3 : inpE.allOpsE pqFixOkE = true) :
    (roRootShadowStepC A cap rootListE tblE inpE).allOpsE pqFixOkE = true := by
  unfold roRootShadowStepC
  simp only [Comp.allOpsE, Expr.allOpsE, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
    h1, h2, h3, mapSamp_allOpsE, Bool.and_true, Bool.true_and, Bool.and_eq_true]
  refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
  · as_aux_lemma => kernel_rfl
  · as_aux_lemma => kernel_rfl

theorem syncRoBothC_allOpsE {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ roListAtomicTy)
    (rootListE : Expr pqAtomicOps Γ roRootListAtomicTy)
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy)
    (h1 : roListE.allOpsE pqFixOkE = true) (h2 : rootListE.allOpsE pqFixOkE = true)
    (h3 : roBothE.allOpsE pqFixOkE = true) :
    (syncRoBothC (I := I) cap roListE rootListE roBothE).allOpsE pqFixOkE = true := by
  unfold syncRoBothC
  simp only [Comp.allOpsE, Expr.allOpsE, Expr.v0, Expr.v1,
    h1, h2, h3, Bool.and_true, Bool.true_and, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · as_aux_lemma => kernel_rfl
  · as_aux_lemma => kernel_rfl

theorem roM5ShadowArmC_allOpsE {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (checkAuth : Bool) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) (secE : Expr pqAtomicOps Γ (PB 192))
    (h1 : msE.allOpsE pqFixOkE = true) (h2 : secE.allOpsE pqFixOkE = true) :
    (roM5ShadowArmC A checkAuth cap msE secE).allOpsE pqFixOkE = true := by
  unfold roM5ShadowArmC
  refine allOpsE_bind_of (by simp only [Comp.allOpsE, Expr.allOpsE, h1, h2, Bool.and_self]) ?_
  cases checkAuth
  · refine allOpsE_bind_of (roShadowStepC_allOpsE A cap _ _ _ (m5RoCacheE_allOpsE _ rfl) rfl rfl) ?_
    simp only [Comp.allOpsE, Expr.allOpsE, Bool.and_eq_true]
    exact ⟨liftExpr1_allOpsE _ _ rfl rfl, m5SetRoCacheE_allOpsE _ _ rfl rfl, rfl, rfl⟩
  · refine allOpsE_cite_of (m5HasWonE_allOpsE _ rfl)
      (by simp only [Comp.allOpsE, Expr.allOpsE, Bool.and_eq_true]; exact ⟨rfl, rfl⟩) ?_
    refine allOpsE_bind_of (roShadowStepC_allOpsE A cap _ _ _ (m5RoCacheE_allOpsE _ rfl) rfl rfl) ?_
    simp only [Comp.allOpsE, Expr.allOpsE, Bool.and_eq_true]
    exact ⟨liftExpr1_allOpsE _ _ rfl rfl, m5SetRoCacheE_allOpsE _ _ rfl rfl, rfl, rfl⟩

theorem roRootM5ShadowArmC_allOpsE {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (checkAuth : Bool) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32)))
    (h1 : msE.allOpsE pqFixOkE = true) (h2 : inpE.allOpsE pqFixOkE = true) :
    (roRootM5ShadowArmC A checkAuth cap msE inpE).allOpsE pqFixOkE = true := by
  unfold roRootM5ShadowArmC
  refine allOpsE_bind_of (by simp only [Comp.allOpsE, Expr.allOpsE, h1, h2, Bool.and_self]) ?_
  cases checkAuth
  · refine allOpsE_bind_of (roRootShadowStepC_allOpsE A cap _ _ _ (m5RootRoCacheE_allOpsE _ rfl) rfl rfl) ?_
    simp only [Comp.allOpsE, Expr.allOpsE, Bool.and_eq_true]
    exact ⟨liftExpr1_allOpsE _ _ rfl rfl, m5SetRootRoCacheE_allOpsE _ _ rfl rfl, rfl, rfl⟩
  · refine allOpsE_cite_of (m5HasWonE_allOpsE _ rfl)
      (by simp only [Comp.allOpsE, Expr.allOpsE, Bool.and_eq_true]; exact ⟨rfl, rfl⟩) ?_
    refine allOpsE_bind_of (roRootShadowStepC_allOpsE A cap _ _ _ (m5RootRoCacheE_allOpsE _ rfl) rfl rfl) ?_
    simp only [Comp.allOpsE, Expr.allOpsE, Bool.and_eq_true]
    exact ⟨liftExpr1_allOpsE _ _ rfl rfl, m5SetRootRoCacheE_allOpsE _ _ rfl rfl, rfl, rfl⟩

theorem syncM5ShadowRespC_allOpsE {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (rsmE : Expr pqAtomicOps Γ (.prod authRespAtomicTy authM5AtomicTy))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy)
    (h1 : rsmE.allOpsE pqFixOkE = true) (h2 : roBothE.allOpsE pqFixOkE = true) :
    (syncM5ShadowRespC (I := I) cap rsmE roBothE).allOpsE pqFixOkE = true := by
  unfold syncM5ShadowRespC
  refine allOpsE_bind_of (by simp only [Comp.allOpsE, Expr.allOpsE, h1, h2, Bool.and_self]) ?_
  refine allOpsE_bind_of
    (syncRoBothC_allOpsE cap _ _ _ (m5RoCacheE_allOpsE _ rfl) (m5RootRoCacheE_allOpsE _ rfl) rfl)
    rfl

/-! ## Shared `pqxdhOps` expression and computation `legFixOkE` lemmas -/

theorem bKeyEq_legFixOkE {Γ : List PT} (a b : Expr pqxdhOps Γ bKeyTy)
    (ha : a.allOpsE legFixOkE = true) (hb : b.allOpsE legFixOkE = true) :
    (bKeyEq a b).allOpsE legFixOkE = true := by
  simp only [bKeyEq, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseSum,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
    Expr.allOpsE, ha, hb, Bool.and_true, Bool.true_and]
  as_aux_lemma => kernel_rfl

theorem mkKeyEq_legFixOkE {Γ : List PT} (a b : Expr pqxdhOps Γ mkKeyTy)
    (ha : a.allOpsE legFixOkE = true) (hb : b.allOpsE legFixOkE = true) :
    (mkKeyEq a b).allOpsE legFixOkE = true := by
  simp only [mkKeyEq, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesBeq,
    Expr.allOpsE, bKeyEq_legFixOkE (.fst a) (.fst b) ha hb, ha, hb,
    Bool.and_true, Bool.true_and]
  rfl

theorem isTargetB2RootKeyE_legFixOkE {Γ : List PT} (tk? : Expr pqxdhOps Γ (.opt bKeyTy))
    (rk : Expr pqxdhOps Γ (B 32))
    (h1 : tk?.allOpsE legFixOkE = true) (h2 : rk.allOpsE legFixOkE = true) :
    (isTargetB2RootKeyE tk? rk).allOpsE legFixOkE = true := by
  simp only [isTargetB2RootKeyE, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseSum,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
    Expr.allOpsE, h1, h2, Bool.and_true, Bool.true_and]
  rfl

theorem m5PersistPreparedSendE_legFixOkE {Γ : List PT}
    (mst : Expr pqxdhOps Γ authM5StateTy) (p : Expr pqxdhOps Γ preparedM5SendTy)
    (h1 : mst.allOpsE legFixOkE = true) (h2 : p.allOpsE legFixOkE = true) :
    (m5PersistPreparedSendE mst p).allOpsE legFixOkE = true := by
  simp only [m5PersistPreparedSendE, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet,
    Expr.allOpsE, h1, h2, Bool.and_true, Bool.true_and]
  as_aux_lemma => kernel_rfl

theorem finishAuthM5SendNoPE_legFixOkE {Γ : List PT}
    (p : Expr pqxdhOps Γ preparedM5SendTy)
    (mkSeed ck1_1 : Expr pqxdhOps Γ (B 32))
    (spqrSalt? : Expr pqxdhOps Γ (.opt (B 32)))
    (pqMsg : Expr pqxdhOps Γ (B authMaxWireLen))
    (mk : Expr pqxdhOps Γ msgKeysTy)
    (ad : Expr pqxdhOps Γ (B 8318))
    (aeadCt : Expr pqxdhOps Γ (B authMaxWireLen))
    (msgPlain : Expr pqxdhOps Γ (B authMaxMsgLen))
    (mst : Expr pqxdhOps Γ authM5StateTy)
    (hp : p.allOpsE legFixOkE = true) (hms : mkSeed.allOpsE legFixOkE = true)
    (hc1 : ck1_1.allOpsE legFixOkE = true) (hsa : spqrSalt?.allOpsE legFixOkE = true)
    (hpq : pqMsg.allOpsE legFixOkE = true) (hmk : mk.allOpsE legFixOkE = true)
    (had : ad.allOpsE legFixOkE = true) (hct : aeadCt.allOpsE legFixOkE = true)
    (hmp : msgPlain.allOpsE legFixOkE = true) (hmst : mst.allOpsE legFixOkE = true) :
    (finishAuthM5SendNoPE p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst).allOpsE
      legFixOkE = true := by
  simp only [finishAuthM5SendNoPE, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet,
    Expr.allOpsE, hp, hms, hc1, hsa, hpq, hmk, had, hct, hmp, hmst,
    Bool.and_true, Bool.true_and]
  as_aux_lemma => kernel_rfl

theorem m5InitPrin1KeyB_legFixOkE (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5InitPrin1KeyB checkAuth K mst u (Δ := Δ)).allOpsE legFixOkE = true := by
  cases checkAuth <;> (as_aux_lemma => kernel_rfl)

theorem m5CorruptB_legFixOkE (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5CorruptB checkAuth K mst u (Δ := Δ)).allOpsE legFixOkE = true := by
  cases checkAuth <;> (as_aux_lemma => kernel_rfl)

theorem m5GenSpkB_legFixOkE (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (uj : Var Γ₂ (.prod .nat .nat)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5GenSpkB checkAuth K mst uj (Δ := Δ)).allOpsE legFixOkE = true := by
  cases checkAuth <;> (as_aux_lemma => kernel_rfl)

theorem m5GenOpkB_legFixOkE (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (ujo : Var Γ₂ (.prod .nat (.prod .nat .nat)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5GenOpkB checkAuth K mst ujo (Δ := Δ)).allOpsE legFixOkE = true := by
  cases checkAuth <;> (as_aux_lemma => kernel_rfl)

theorem m5RegisterB_legFixOkE (checkAuth : Bool) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (sk : Var Γ₂ (B 32)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5RegisterB checkAuth mst sk (Δ := Δ)).allOpsE legFixOkE = true := by
  cases checkAuth <;> (as_aux_lemma => kernel_rfl)

theorem prepareAuthM5SendKC_legFixOkE (checkAuth : Bool) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (idealFreshAead : Expr pqxdhOps Δ .bool)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (hId : idealFreshAead.allOpsE legFixOkE = true) :
    (prepareAuthM5SendKC checkAuth S K_on K_ro opk idealFreshAead mst x).allOpsE legFixOkE = true := by
  unfold prepareAuthM5SendKC
  refine allOpsE_bind_of (by simp only [Comp.allOpsE, hId]) ?_
  cases checkAuth <;> cases opk
  · as_aux_lemma => kernel_rfl
  · as_aux_lemma => kernel_rfl
  · as_aux_lemma => kernel_rfl
  · as_aux_lemma => kernel_rfl

theorem finishNonIdealSendKC_legFixOkE {Γ₁ Γ₂ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (finishNonIdealSendKC p mst (Δ := Δ)).allOpsE legFixOkE = true := by
  as_aux_lemma => kernel_rfl

theorem finishUnifSendKC_legFixOkE {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (nonB2 : Var Γ₃ (.list (B 32)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (finishUnifSendKC p mst nonB2 (Δ := Δ)).allOpsE legFixOkE = true := by
  as_aux_lemma => kernel_rfl

theorem prepareAuthM5RecvKC_legFixOkE (checkAuth : Bool) (S : Setup) (K_on : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (prepareAuthM5RecvKC checkAuth S K_on opk mst x (Δ := Δ)).allOpsE legFixOkE = true := by
  cases checkAuth <;> cases opk
  · as_aux_lemma => kernel_rfl
  · as_aux_lemma => kernel_rfl
  · as_aux_lemma => kernel_rfl
  · as_aux_lemma => kernel_rfl

theorem finishAuthM5RecvKC_legFixOkE (checkAuth : Bool) (S : Setup) (K_on : ℕ)
    {Γ₁ Δ : List PT} (tag : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvFinishTagTy)
    (schedRes : Expr pqxdhOps Δ m5RecvSchedResTy) [Ext Γ₁ Δ]
    (hRes : schedRes.allOpsE legFixOkE = true) :
    (finishAuthM5RecvKC checkAuth S K_on tag schedRes).allOpsE legFixOkE = true := by
  unfold finishAuthM5RecvKC
  refine allOpsE_bind_of (by simp only [Comp.allOpsE, hRes]) ?_
  cases checkAuth <;> (as_aux_lemma => kernel_rfl)

theorem evalIdealRootCacheKC_legFixOkE (K_on : ℕ) {Γ : List PT}
    (irc : Expr pqxdhOps Γ idealRootCacheTy) (sid : Expr pqxdhOps Γ sessionIdTy)
    (dh : Expr pqxdhOps Γ (B 32))
    (h1 : irc.allOpsE legFixOkE = true) (h2 : sid.allOpsE legFixOkE = true)
    (h3 : dh.allOpsE legFixOkE = true) :
    (evalIdealRootCacheKC K_on irc sid dh).allOpsE legFixOkE = true := by
  unfold evalIdealRootCacheKC
  refine allOpsE_bind_of (by simp only [Comp.allOpsE, Expr.allOpsE, h1, h2, h3, Bool.and_self]) ?_
  as_aux_lemma => kernel_rfl

theorem evalMkSaltCacheKC_legFixOkE (K_on : ℕ) {Γ : List PT}
    (mkc : Expr pqxdhOps Γ m5MkSaltCacheTy) (sid : Expr pqxdhOps Γ sessionIdTy)
    (effSalt : Expr pqxdhOps Γ (B 32))
    (h1 : mkc.allOpsE legFixOkE = true) (h2 : sid.allOpsE legFixOkE = true)
    (h3 : effSalt.allOpsE legFixOkE = true) :
    (evalMkSaltCacheKC K_on mkc sid effSalt).allOpsE legFixOkE = true := by
  unfold evalMkSaltCacheKC
  refine allOpsE_bind_of (by simp only [Comp.allOpsE, Expr.allOpsE, h1, h2, h3, Bool.and_self]) ?_
  as_aux_lemma => kernel_rfl

theorem evalCorruptedTailKC_legFixOkE {Γ : List PT}
    (drKey : Expr pqxdhOps Γ drKeyTy) (rk1 ck1_0 : Expr pqxdhOps Γ (B 32))
    (ad : Expr pqxdhOps Γ (B 8318)) (pqMsg aeadCt : Expr pqxdhOps Γ (B authMaxWireLen))
    (h1 : drKey.allOpsE legFixOkE = true) (h2 : rk1.allOpsE legFixOkE = true)
    (h3 : ck1_0.allOpsE legFixOkE = true) (h4 : ad.allOpsE legFixOkE = true)
    (h5 : pqMsg.allOpsE legFixOkE = true) (h6 : aeadCt.allOpsE legFixOkE = true) :
    (evalCorruptedTailKC drKey rk1 ck1_0 ad pqMsg aeadCt).allOpsE legFixOkE = true := by
  unfold evalCorruptedTailKC
  refine allOpsE_bind_of
    (by simp only [Comp.allOpsE, Expr.allOpsE, h1, h2, h3, h4, h5, h6, Bool.and_self]) ?_
  as_aux_lemma => kernel_rfl

theorem finishRecvG3_7TailKC_legFixOkE {Γ : List PT}
    (drKey : Expr pqxdhOps Γ drKeyTy) (rk1 mkSeed ck1_1 : Expr pqxdhOps Γ (B 32))
    (ad : Expr pqxdhOps Γ (B 8318)) (pqMsg aeadCt : Expr pqxdhOps Γ (B authMaxWireLen))
    (roC : Expr pqxdhOps Γ roCacheLegTy) (rootC : Expr pqxdhOps Γ rootRoCacheLegTy)
    (irc : Expr pqxdhOps Γ idealRootCacheTy) (mkc : Expr pqxdhOps Γ m5MkSaltCacheTy)
    (h1 : drKey.allOpsE legFixOkE = true) (h2 : rk1.allOpsE legFixOkE = true)
    (h3 : mkSeed.allOpsE legFixOkE = true) (h4 : ck1_1.allOpsE legFixOkE = true)
    (h5 : ad.allOpsE legFixOkE = true) (h6 : pqMsg.allOpsE legFixOkE = true)
    (h7 : aeadCt.allOpsE legFixOkE = true) (h8 : roC.allOpsE legFixOkE = true)
    (h9 : rootC.allOpsE legFixOkE = true) (h10 : irc.allOpsE legFixOkE = true)
    (h11 : mkc.allOpsE legFixOkE = true) :
    (finishRecvG3_7TailKC drKey rk1 mkSeed ck1_1 ad pqMsg aeadCt roC rootC irc mkc).allOpsE
      legFixOkE = true := by
  unfold finishRecvG3_7TailKC
  refine allOpsE_bind_of
    (by simp only [Comp.allOpsE, Expr.allOpsE, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      Bool.and_self]) ?_
  as_aux_lemma => kernel_rfl

theorem evalRecvScheduleG3_7KC_legFixOkE (K_on K_ro : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (p : Var Γ₂ preparedM5RecvTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (evalRecvScheduleG3_7KC K_on K_ro mst p (Δ := Δ)).allOpsE legFixOkE = true := by
  as_aux_lemma => kernel_rfl

theorem finalizeAuthM5HybKC_legFixOkE (checkAuth : Bool) (S : Setup) (K_on : ℕ) {Γ : List PT} :
    (finalizeAuthM5HybKC checkAuth S K_on (Γ := Γ)).allOpsE legFixOkE = true := by
  cases checkAuth <;> (as_aux_lemma => kernel_rfl)

theorem finalizeAuthM5ClosedKC_legFixOkE (checkAuth : Bool) (S : Setup) (K_on : ℕ) :
    (finalizeAuthM5ClosedKC checkAuth S K_on).allOpsE legFixOkE = true := by
  cases checkAuth <;> (as_aux_lemma => kernel_rfl)

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseFix
