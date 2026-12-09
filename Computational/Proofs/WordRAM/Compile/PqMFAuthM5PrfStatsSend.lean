/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFAuthM5Base  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrf
import Computational.Proofs.WordRAM.Form1.PqOpsShadowAuth
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps

/-!
# Compile Stats, Op-Filter, & `RedQueriesIn` for Audit-M5 `ckSend` & `mkSend` (`PqMFAuthM5PrfStatsSend`)

Untrusted, proofs only (`Computational/Proofs/WordRAM/Compile/`, `std3` axioms only).
Proves `compNB`, `authPhaseB`, `redOpsB pqAuthMFOpB`, and `RedQueriesIn` at `tightWidths` (plus
`PrfMkTagMax 32768` on `mkSend`) for the two hoisted send-side Audit-M5 PRF reductions:
- `prfCkSend1KeyKindProgH`
- `prfMkSend1KeyKindProgH`
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSend

open OracleSpec
open _root_.ReductionDsl (Comp Expr Iface Ops Sig Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthPrimIface pqPrfMkIface)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename mapComp tlAuthPrim tlPrfMk)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend
  (ckSendBaseArmC ckSendArm_roQuery ckSendArm_roRootQuery ckSendKindInitC ckSendKindFinishC
   mkSendBaseArmC mkSendArm_roQuery mkSendArm_roRootQuery mkSendKindInitC mkSendKindFinishC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH
  (ckSendArm_recvH ckSendArm_sendH ckSendKindFinishCH ckSendKindHandleCH ckSendKindInitCH
   mkSendArm_recvH mkSendArm_sendH mkSendKindFinishCH mkSendKindHandleCH mkSendKindInitCH
   prfCkSend1KeyKindProgH prfMkSend1KeyKindProgH)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (redOpsB)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.CompOpsBLemmas (compOpsB_bind compOpsB_rename)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5Base
  (authPhaseB_liftM5Comp1 authPhaseB_liftM5PrimChal1 compNB_liftM5Comp1 compNB_liftM5PrimChal1
   compOpsB_liftM5Comp1 compOpsB_liftM5PrimChal1 qin_liftM5Comp1 qin_roM5ShadowArmC
   qin_roRootM5ShadowArmC qin_syncM5ShadowRespC)
open Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1
  (compNB_dispatchAuthQ compNB_shadowArmC compNB_shadowBindC compNB_shadowFstC compNB_shadowInitC)
open Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd (compNB)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuth
  (authPhaseB authPhaseB_dispatchAuthQ authPhaseB_shadowArmC authPhaseB_shadowBindC
   authPhaseB_shadowFstC authPhaseB_shadowInitC)
open Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrf (qin_dispatchAuthQ)
open Computational.Proofs.WordRAM.Compile.PqQueriesInLift (qin_compRename)
open Computational.Proofs.WordRAM.Compile.SitesBudgetV (compOpsB)
open Computational.Proofs.WordRAM.Form1.PqOpsShadowAuth
  (compOpsB_dispatchAuthQ compOpsB_shadowArmC compOpsB_shadowBindC compOpsB_shadowFstC
   compOpsB_shadowInitC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp
  (AuthPTagInRange PrfMkTagInRange tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (PrfMkTagMax)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (redOpsB_of_sites)

/-! ## §1. Boolean `QueriesIn` Reflector (Fast `kernel_rfl` per Arm) -/

@[expose] def compQueriesB {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (p : I.Tag → Bool) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀}, Comp O I Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query g _ => p g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      compQueriesB p c && compQueriesB p k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compQueriesB p b

theorem queriesIn_of_compQueriesB {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {U : I.Tag → Prop} (p : I.Tag → Bool)
    (hp : ∀ g, p g = true → U g) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t),
      compQueriesB p c = true → QueriesIn U c
  | _, _, .ret _, _ | _, _, .sample _ _, _ => trivial
  | _, _, .query g _, h => hp g h
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h | _, _, .caseSum _ c k, h => by
      simp only [compQueriesB, Bool.and_eq_true] at h
      exact ⟨queriesIn_of_compQueriesB p hp c h.1, queriesIn_of_compQueriesB p hp k h.2⟩
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h =>
      queriesIn_of_compQueriesB p hp b h

@[expose] def m5AuthPTagB : AuthPTag → Bool
  | .inl .x25519 | .inl .x25519Base | .inl .isCanonical | .inl .pow8 | .inl .sigPkGen
  | .inl .kemKeyGen | .inl .kemEncaps | .inl .kemDecaps => true
  | .inl (.sigSign m) | .inl (.sigVerify m) => decide (m.val ≤ tightWidths.sig.val ∧ m.val ≤ 32768)
  | .inl (.hkdfDerive96 m) => decide (m.val ≤ tightWidths.hkdf.val ∧ m.val ≤ 32768)
  | .inr .rootCreateChain | .inr .chainKdfSeed | .inr .chainKdfNext => true
  | .inr (.spqrInitSend p c) =>
      decide (tightWidths.spqrP.val ≤ p.val ∧ tightWidths.spqrC.val ≤ c.val ∧
        p.val ≤ 32768 ∧ c.val ≤ 32768)
  | .inr (.spqrInitRecv p c) =>
      decide (tightWidths.spqrP.val ≤ p.val ∧ c.val ≤ tightWidths.spqrRecvC.val ∧
        p.val ≤ 32768 ∧ c.val ≤ 32768)
  | .inr (.deriveMsgKeys s) => decide (s.val ≤ tightWidths.dmk.val ∧ s.val ≤ 32768)
  | .inr (.aeadEnc a m c) =>
      decide (a.val ≤ tightWidths.encA.val ∧ m.val ≤ tightWidths.encM.val ∧
        tightWidths.encC.val ≤ c.val ∧ a.val ≤ 32768 ∧ m.val ≤ 32768 ∧ c.val ≤ 32768)
  | .inr (.aeadDec a c m) =>
      decide (a.val ≤ tightWidths.decA.val ∧ c.val ≤ tightWidths.decC.val ∧
        tightWidths.decM.val ≤ m.val ∧ a.val ≤ 32768 ∧ c.val ≤ 32768 ∧ m.val ≤ 32768)

@[expose] def m5PrfMkTagB : pqPrfMkIface.Tag → Bool
  | .inl t => m5AuthPTagB t
  | .inr s => decide (s.val ≤ 32768)

theorem m5AuthPTagB_inRange (t : AuthPTag) (h : m5AuthPTagB t = true) :
    AuthPTagInRange tightWidths t := by
  rcases t with t | t <;> cases t <;>
    simp only [m5AuthPTagB, AuthPTagInRange, decide_eq_true_eq] at h ⊢
  all_goals first | trivial | exact h.1 | exact ⟨h.1, h.2.1⟩ | exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem m5PrfMkTagB_inRange (g : pqPrfMkIface.Tag) (h : m5PrfMkTagB g = true) :
    PrfMkTagInRange tightWidths g := by
  rcases g with t | _
  · exact m5AuthPTagB_inRange t h
  · trivial

theorem m5PrfMkTagB_max32768 (g : pqPrfMkIface.Tag) (h : m5PrfMkTagB g = true) :
    PrfMkTagMax 32768 g := by
  rcases g with t | s
  · rcases t with t | t <;> cases t <;>
      simp only [m5PrfMkTagB, m5AuthPTagB, PrfMkTagMax,
        Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst.AuthPTagMax,
        decide_eq_true_eq] at h ⊢
    all_goals first | trivial | exact h.2 | exact ⟨h.2.2.1, h.2.2.2⟩ | exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  · simpa only [m5PrfMkTagB, PrfMkTagMax, decide_eq_true_eq] using h

private theorem qin_shadowInitC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {U : I.Tag → Prop} {u σR sh : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {c : Comp pqAtomicOps I Γ (.prod u σR)} {sh0 : Expr pqAtomicOps (.prod u σR :: Γ) sh}
    (hc : QueriesIn U c) :
    QueriesIn U (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH.shadowInitC c sh0) :=
  ⟨hc, trivial⟩

private theorem qin_shadowFstC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {U : I.Tag → Prop} {σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {c : Comp pqAtomicOps I (σR :: Γ) r} (hc : QueriesIn U c) :
    QueriesIn U (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH.shadowFstC (sh := sh) c) :=
  ⟨trivial, qin_compRename hc⟩

private theorem qin_shadowArmC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {U : I.Tag → Prop} {a σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {arm : Comp pqAtomicOps I (a :: σR :: Γ) (.prod r σR)} (h : QueriesIn U arm) :
    QueriesIn U (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH.shadowArmC (sh := sh) arm) :=
  ⟨trivial, ⟨qin_compRename h, trivial⟩⟩

private theorem qin_shadowBindC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {U : I.Tag → Prop} {a σR sh t r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {pre : Comp pqAtomicOps I (a :: σR :: sh :: Γ) (.prod t sh)}
    {post : Comp pqAtomicOps I (t :: a :: σR :: Γ) (.prod r σR)}
    (h1 : QueriesIn U pre) (h2 : QueriesIn U post) :
    QueriesIn U (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH.shadowBindC pre post) :=
  ⟨trivial, ⟨trivial, ⟨qin_compRename h1, ⟨⟨trivial, qin_compRename h2⟩, trivial⟩⟩⟩⟩

/-! ## §2. `prfCkSend1KeyKindProgH` (`compNB`, `authPhaseB`, `redOpsB`, `RedQueriesIn`) -/

theorem ckSendH_init_nb (S : Setup) (b : QueryBudget) :
    compNB (1000 + 10 + 10) (prfCkSend1KeyKindProgH S b).init = true := by
  simp only [prfCkSend1KeyKindProgH, ckSendKindInitCH]
  exact compNB_shadowInitC (by as_aux_lemma => kernel_rfl) rfl

theorem ckSendH_finish_nb (S : Setup) (b : QueryBudget) :
    compNB (1500 + 10) (prfCkSend1KeyKindProgH S b).finish = true := by
  simp only [prfCkSend1KeyKindProgH, ckSendKindFinishCH]
  exact compNB_shadowFstC (by as_aux_lemma => kernel_rfl)

theorem ckSendH_handle_nb (S : Setup) (b : QueryBudget) :
    compNB (8 * 6000 + 4 * 45000 + 35) (prfCkSend1KeyKindProgH S b).handle = true := by
  simp only [prfCkSend1KeyKindProgH, ckSendKindHandleCH]
  refine compNB_dispatchAuthQ 6000 45000 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact compNB_shadowArmC (K := 5980) (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowArmC (K := 5980) (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowArmC (K := 5980) (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowArmC (K := 5980) (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowBindC (K1 := 40970) (K2 := 4000)
      (compNB_liftM5Comp1 tlAuthPrim (K := 40935) (Ke := 30) (by as_aux_lemma => kernel_rfl)
        (by as_aux_lemma => kernel_rfl))
      (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowBindC (K1 := 40970) (K2 := 4000)
      (compNB_liftM5Comp1 tlAuthPrim (K := 40935) (Ke := 30) (by as_aux_lemma => kernel_rfl)
        (by as_aux_lemma => kernel_rfl))
      (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowBindC (K1 := 40970) (K2 := 4000)
      (compNB_liftM5Comp1 tlAuthPrim (K := 40935) (Ke := 30) (by as_aux_lemma => kernel_rfl)
        (by as_aux_lemma => kernel_rfl))
      (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowBindC (K1 := 40970) (K2 := 4000)
      (compNB_liftM5Comp1 tlAuthPrim (K := 40935) (Ke := 30) (by as_aux_lemma => kernel_rfl)
        (by as_aux_lemma => kernel_rfl))
      (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowArmC (K := 5980) (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowArmC (K := 5980) (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowArmC (K := 5980) (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowArmC (K := 5980) (by as_aux_lemma => kernel_rfl)

theorem ckSendH_init_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (20000 + 200 + 80) 20 20 (prfCkSend1KeyKindProgH S b).init = true := by
  simp only [prfCkSend1KeyKindProgH, ckSendKindInitCH]
  exact authPhaseB_shadowInitC (by as_aux_lemma => kernel_rfl) rfl

theorem ckSendH_finish_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (30000 + 25) 10 15 (prfCkSend1KeyKindProgH S b).finish = true := by
  simp only [prfCkSend1KeyKindProgH, ckSendKindFinishCH]
  exact authPhaseB_shadowFstC (by as_aux_lemma => kernel_rfl)

theorem ckSendH_handle_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (8 * 50000 + 2 * 550000 + 2 * 700000 + 550)
      (8 * 15 + 2 * 50 + 2 * 80)
      (8 * 10 + 2 * 180 + 2 * 260)
      (prfCkSend1KeyKindProgH S b).handle = true := by
  simp only [prfCkSend1KeyKindProgH, ckSendKindHandleCH]
  refine authPhaseB_dispatchAuthQ 50000 15 10 550000 50 180 700000 80 260 rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by as_aux_lemma => kernel_rfl)
  · exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by as_aux_lemma => kernel_rfl)
  · exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by as_aux_lemma => kernel_rfl)
  · exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by as_aux_lemma => kernel_rfl)
  · refine authPhaseB_shadowBindC (L1 := 509840) (S1 := 45) (Q1 := 175)
      (L2 := 40000) (S2 := 5) (Q2 := 5) ?_ (by as_aux_lemma => kernel_rfl)
    exact authPhaseB_liftM5Comp1 tlAuthPrim (L := 509630) (S := 45) (Q := 175) (Le := 200)
      (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl)
  · refine authPhaseB_shadowBindC (L1 := 509840) (S1 := 45) (Q1 := 175)
      (L2 := 40000) (S2 := 5) (Q2 := 5) ?_ (by as_aux_lemma => kernel_rfl)
    exact authPhaseB_liftM5Comp1 tlAuthPrim (L := 509630) (S := 45) (Q := 175) (Le := 200)
      (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl)
  · refine authPhaseB_shadowBindC (L1 := 659840) (S1 := 75) (Q1 := 255)
      (L2 := 40000) (S2 := 5) (Q2 := 5) ?_ (by as_aux_lemma => kernel_rfl)
    exact authPhaseB_liftM5Comp1 tlAuthPrim (L := 659630) (S := 75) (Q := 255) (Le := 200)
      (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl)
  · refine authPhaseB_shadowBindC (L1 := 659840) (S1 := 75) (Q1 := 255)
      (L2 := 40000) (S2 := 5) (Q2 := 5) ?_ (by as_aux_lemma => kernel_rfl)
    exact authPhaseB_liftM5Comp1 tlAuthPrim (L := 659630) (S := 75) (Q := 255) (Le := 200)
      (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl)
  · exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by as_aux_lemma => kernel_rfl)
  · exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by as_aux_lemma => kernel_rfl)
  · exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by as_aux_lemma => kernel_rfl)
  · exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by as_aux_lemma => kernel_rfl)

theorem ckSendH_pqAuthMFOpB (S : Setup) (b : QueryBudget) :
    redOpsB pqAuthMFOpB (prfCkSend1KeyKindProgH S b) = true := by
  refine redOpsB_of_sites ?_ ?_ ?_
  · simp only [prfCkSend1KeyKindProgH, ckSendKindInitCH]
    exact compOpsB_shadowInitC (by as_aux_lemma => kernel_rfl) rfl
  · simp only [prfCkSend1KeyKindProgH, ckSendKindHandleCH]
    refine compOpsB_dispatchAuthQ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact compOpsB_shadowArmC (by as_aux_lemma => kernel_rfl)
    · exact compOpsB_shadowArmC (by as_aux_lemma => kernel_rfl)
    · exact compOpsB_shadowArmC (by as_aux_lemma => kernel_rfl)
    · exact compOpsB_shadowArmC (by as_aux_lemma => kernel_rfl)
    · exact compOpsB_shadowBindC
        (compOpsB_liftM5Comp1 tlAuthPrim pqAuthMFOpB (by as_aux_lemma => kernel_rfl)
          (by as_aux_lemma => kernel_rfl))
        (by as_aux_lemma => kernel_rfl)
    · exact compOpsB_shadowBindC
        (compOpsB_liftM5Comp1 tlAuthPrim pqAuthMFOpB (by as_aux_lemma => kernel_rfl)
          (by as_aux_lemma => kernel_rfl))
        (by as_aux_lemma => kernel_rfl)
    · exact compOpsB_shadowBindC
        (compOpsB_liftM5Comp1 tlAuthPrim pqAuthMFOpB (by as_aux_lemma => kernel_rfl)
          (by as_aux_lemma => kernel_rfl))
        (by as_aux_lemma => kernel_rfl)
    · exact compOpsB_shadowBindC
        (compOpsB_liftM5Comp1 tlAuthPrim pqAuthMFOpB (by as_aux_lemma => kernel_rfl)
          (by as_aux_lemma => kernel_rfl))
        (by as_aux_lemma => kernel_rfl)
    · exact compOpsB_shadowArmC (by as_aux_lemma => kernel_rfl)
    · exact compOpsB_shadowArmC (by as_aux_lemma => kernel_rfl)
    · exact compOpsB_shadowArmC (by as_aux_lemma => kernel_rfl)
    · exact compOpsB_shadowArmC (by as_aux_lemma => kernel_rfl)
  · simp only [prfCkSend1KeyKindProgH, ckSendKindFinishCH]
    exact compOpsB_shadowFstC (by as_aux_lemma => kernel_rfl)

theorem ckSendH_inRange (S : Setup) (b : QueryBudget) :
    RedQueriesIn (AuthPTagInRange tightWidths) (prfCkSend1KeyKindProgH S b) := by
  refine ⟨?_, ?_, ?_⟩
  · exact qin_shadowInitC (queriesIn_of_compQueriesB m5AuthPTagB m5AuthPTagB_inRange _
      (by as_aux_lemma => kernel_rfl))
  · simp only [prfCkSend1KeyKindProgH, ckSendKindHandleCH]
    refine qin_dispatchAuthQ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact qin_shadowArmC (queriesIn_of_compQueriesB m5AuthPTagB m5AuthPTagB_inRange _ (by as_aux_lemma => kernel_rfl))
    · exact qin_shadowArmC (queriesIn_of_compQueriesB m5AuthPTagB m5AuthPTagB_inRange _ (by as_aux_lemma => kernel_rfl))
    · exact qin_shadowArmC (queriesIn_of_compQueriesB m5AuthPTagB m5AuthPTagB_inRange _ (by as_aux_lemma => kernel_rfl))
    · exact qin_shadowArmC (queriesIn_of_compQueriesB m5AuthPTagB m5AuthPTagB_inRange _ (by as_aux_lemma => kernel_rfl))
    · exact qin_shadowBindC
        (qin_liftM5Comp1 tlAuthPrim (queriesIn_of_compQueriesB m5AuthPTagB m5AuthPTagB_inRange _ (by as_aux_lemma => kernel_rfl)))
        (queriesIn_of_compQueriesB m5AuthPTagB m5AuthPTagB_inRange _ (by as_aux_lemma => kernel_rfl))
    · exact qin_shadowBindC
        (qin_liftM5Comp1 tlAuthPrim (queriesIn_of_compQueriesB m5AuthPTagB m5AuthPTagB_inRange _ (by as_aux_lemma => kernel_rfl)))
        (queriesIn_of_compQueriesB m5AuthPTagB m5AuthPTagB_inRange _ (by as_aux_lemma => kernel_rfl))
    · exact qin_shadowBindC
        (qin_liftM5Comp1 tlAuthPrim (queriesIn_of_compQueriesB m5AuthPTagB m5AuthPTagB_inRange _ (by as_aux_lemma => kernel_rfl)))
        (queriesIn_of_compQueriesB m5AuthPTagB m5AuthPTagB_inRange _ (by as_aux_lemma => kernel_rfl))
    · exact qin_shadowBindC
        (qin_liftM5Comp1 tlAuthPrim (queriesIn_of_compQueriesB m5AuthPTagB m5AuthPTagB_inRange _ (by as_aux_lemma => kernel_rfl)))
        (queriesIn_of_compQueriesB m5AuthPTagB m5AuthPTagB_inRange _ (by as_aux_lemma => kernel_rfl))
    · exact qin_shadowArmC (queriesIn_of_compQueriesB m5AuthPTagB m5AuthPTagB_inRange _ (by as_aux_lemma => kernel_rfl))
    · exact qin_shadowArmC (queriesIn_of_compQueriesB m5AuthPTagB m5AuthPTagB_inRange _ (by as_aux_lemma => kernel_rfl))
    · exact qin_shadowArmC trivial
    · exact qin_shadowArmC (queriesIn_of_compQueriesB m5AuthPTagB m5AuthPTagB_inRange _ (by as_aux_lemma => kernel_rfl))
  · exact qin_shadowFstC (queriesIn_of_compQueriesB m5AuthPTagB m5AuthPTagB_inRange _
      (by as_aux_lemma => kernel_rfl))

/-! ## §3. `prfMkSend1KeyKindProgH` (`compNB`, `authPhaseB`, `redOpsB`, `RedQueriesIn`) -/

theorem mkSendH_init_nb (S : Setup) (b : QueryBudget) :
    compNB (1000 + 10 + 10) (prfMkSend1KeyKindProgH S b).init = true := by
  simp only [prfMkSend1KeyKindProgH, mkSendKindInitCH]
  exact compNB_shadowInitC (by as_aux_lemma => kernel_rfl) rfl

theorem mkSendH_finish_nb (S : Setup) (b : QueryBudget) :
    compNB (1500 + 10) (prfMkSend1KeyKindProgH S b).finish = true := by
  simp only [prfMkSend1KeyKindProgH, mkSendKindFinishCH]
  exact compNB_shadowFstC (by as_aux_lemma => kernel_rfl)

theorem mkSendH_handle_nb (S : Setup) (b : QueryBudget) :
    compNB (8 * 6000 + 4 * 50000 + 35) (prfMkSend1KeyKindProgH S b).handle = true := by
  simp only [prfMkSend1KeyKindProgH, mkSendKindHandleCH]
  refine compNB_dispatchAuthQ 6000 50000 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact compNB_shadowArmC (K := 5980) (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowArmC (K := 5980) (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowArmC (K := 5980) (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowArmC (K := 5980) (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowBindC (K1 := 45970) (K2 := 4000)
      (compNB_liftM5Comp1 tlPrfMk (K := 45935) (Ke := 30) (by as_aux_lemma => kernel_rfl)
        (by as_aux_lemma => kernel_rfl))
      (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowBindC (K1 := 45970) (K2 := 4000)
      (compNB_liftM5Comp1 tlPrfMk (K := 45935) (Ke := 30) (by as_aux_lemma => kernel_rfl)
        (by as_aux_lemma => kernel_rfl))
      (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowBindC (K1 := 45970) (K2 := 4000)
      (compNB_liftM5Comp1 tlPrfMk (K := 45935) (Ke := 30) (by as_aux_lemma => kernel_rfl)
        (by as_aux_lemma => kernel_rfl))
      (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowBindC (K1 := 45970) (K2 := 4000)
      (compNB_liftM5Comp1 tlPrfMk (K := 45935) (Ke := 30) (by as_aux_lemma => kernel_rfl)
        (by as_aux_lemma => kernel_rfl))
      (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowArmC (K := 5980) (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowArmC (K := 5980) (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowArmC (K := 5980) (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowArmC (K := 5980) (by as_aux_lemma => kernel_rfl)

theorem mkSendH_init_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (20000 + 200 + 80) 20 20 (prfMkSend1KeyKindProgH S b).init = true := by
  simp only [prfMkSend1KeyKindProgH, mkSendKindInitCH]
  exact authPhaseB_shadowInitC (by as_aux_lemma => kernel_rfl) rfl

theorem mkSendH_finish_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (30000 + 25) 10 15 (prfMkSend1KeyKindProgH S b).finish = true := by
  simp only [prfMkSend1KeyKindProgH, mkSendKindFinishCH]
  exact authPhaseB_shadowFstC (by as_aux_lemma => kernel_rfl)

theorem mkSendH_handle_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (8 * 50000 + 2 * 550000 + 2 * 850000 + 550)
      (8 * 15 + 2 * 50 + 2 * 80)
      (8 * 10 + 2 * 180 + 2 * 300)
      (prfMkSend1KeyKindProgH S b).handle = true := by
  simp only [prfMkSend1KeyKindProgH, mkSendKindHandleCH]
  refine authPhaseB_dispatchAuthQ 50000 15 10 550000 50 180 850000 80 300 rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by as_aux_lemma => kernel_rfl)
  · exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by as_aux_lemma => kernel_rfl)
  · exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by as_aux_lemma => kernel_rfl)
  · exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by as_aux_lemma => kernel_rfl)
  · refine authPhaseB_shadowBindC (L1 := 509840) (S1 := 45) (Q1 := 175)
      (L2 := 40000) (S2 := 5) (Q2 := 5) ?_ (by as_aux_lemma => kernel_rfl)
    exact authPhaseB_liftM5Comp1 tlPrfMk (L := 509630) (S := 45) (Q := 175) (Le := 200)
      (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl)
  · refine authPhaseB_shadowBindC (L1 := 509840) (S1 := 45) (Q1 := 175)
      (L2 := 40000) (S2 := 5) (Q2 := 5) ?_ (by as_aux_lemma => kernel_rfl)
    exact authPhaseB_liftM5Comp1 tlPrfMk (L := 509630) (S := 45) (Q := 175) (Le := 200)
      (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl)
  · refine authPhaseB_shadowBindC (L1 := 809840) (S1 := 75) (Q1 := 295)
      (L2 := 40000) (S2 := 5) (Q2 := 5) ?_ (by as_aux_lemma => kernel_rfl)
    exact authPhaseB_liftM5Comp1 tlPrfMk (L := 809630) (S := 75) (Q := 295) (Le := 200)
      (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl)
  · refine authPhaseB_shadowBindC (L1 := 809840) (S1 := 75) (Q1 := 295)
      (L2 := 40000) (S2 := 5) (Q2 := 5) ?_ (by as_aux_lemma => kernel_rfl)
    exact authPhaseB_liftM5Comp1 tlPrfMk (L := 809630) (S := 75) (Q := 295) (Le := 200)
      (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl)
  · exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by as_aux_lemma => kernel_rfl)
  · exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by as_aux_lemma => kernel_rfl)
  · exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by as_aux_lemma => kernel_rfl)
  · exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by as_aux_lemma => kernel_rfl)

theorem mkSendH_pqAuthMFOpB (S : Setup) (b : QueryBudget) :
    redOpsB pqAuthMFOpB (prfMkSend1KeyKindProgH S b) = true := by
  refine redOpsB_of_sites ?_ ?_ ?_
  · simp only [prfMkSend1KeyKindProgH, mkSendKindInitCH]
    exact compOpsB_shadowInitC (by as_aux_lemma => kernel_rfl) rfl
  · simp only [prfMkSend1KeyKindProgH, mkSendKindHandleCH]
    refine compOpsB_dispatchAuthQ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact compOpsB_shadowArmC (by as_aux_lemma => kernel_rfl)
    · exact compOpsB_shadowArmC (by as_aux_lemma => kernel_rfl)
    · exact compOpsB_shadowArmC (by as_aux_lemma => kernel_rfl)
    · exact compOpsB_shadowArmC (by as_aux_lemma => kernel_rfl)
    · exact compOpsB_shadowBindC
        (compOpsB_liftM5Comp1 tlPrfMk pqAuthMFOpB (by as_aux_lemma => kernel_rfl)
          (by as_aux_lemma => kernel_rfl))
        (by as_aux_lemma => kernel_rfl)
    · exact compOpsB_shadowBindC
        (compOpsB_liftM5Comp1 tlPrfMk pqAuthMFOpB (by as_aux_lemma => kernel_rfl)
          (by as_aux_lemma => kernel_rfl))
        (by as_aux_lemma => kernel_rfl)
    · exact compOpsB_shadowBindC
        (compOpsB_liftM5Comp1 tlPrfMk pqAuthMFOpB (by as_aux_lemma => kernel_rfl)
          (by as_aux_lemma => kernel_rfl))
        (by as_aux_lemma => kernel_rfl)
    · exact compOpsB_shadowBindC
        (compOpsB_liftM5Comp1 tlPrfMk pqAuthMFOpB (by as_aux_lemma => kernel_rfl)
          (by as_aux_lemma => kernel_rfl))
        (by as_aux_lemma => kernel_rfl)
    · exact compOpsB_shadowArmC (by as_aux_lemma => kernel_rfl)
    · exact compOpsB_shadowArmC (by as_aux_lemma => kernel_rfl)
    · exact compOpsB_shadowArmC (by as_aux_lemma => kernel_rfl)
    · exact compOpsB_shadowArmC (by as_aux_lemma => kernel_rfl)
  · simp only [prfMkSend1KeyKindProgH, mkSendKindFinishCH]
    exact compOpsB_shadowFstC (by as_aux_lemma => kernel_rfl)

theorem mkSendH_queriesB (S : Setup) (b : QueryBudget) :
    RedQueriesIn (fun g => m5PrfMkTagB g = true) (prfMkSend1KeyKindProgH S b) := by
  refine ⟨?_, ?_, ?_⟩
  · exact qin_shadowInitC (queriesIn_of_compQueriesB m5PrfMkTagB (fun _ h => h) _
      (by as_aux_lemma => kernel_rfl))
  · simp only [prfMkSend1KeyKindProgH, mkSendKindHandleCH]
    refine qin_dispatchAuthQ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact qin_shadowArmC (queriesIn_of_compQueriesB m5PrfMkTagB (fun _ h => h) _ (by as_aux_lemma => kernel_rfl))
    · exact qin_shadowArmC (queriesIn_of_compQueriesB m5PrfMkTagB (fun _ h => h) _ (by as_aux_lemma => kernel_rfl))
    · exact qin_shadowArmC (queriesIn_of_compQueriesB m5PrfMkTagB (fun _ h => h) _ (by as_aux_lemma => kernel_rfl))
    · exact qin_shadowArmC (queriesIn_of_compQueriesB m5PrfMkTagB (fun _ h => h) _ (by as_aux_lemma => kernel_rfl))
    · exact qin_shadowBindC
        (qin_liftM5Comp1 tlPrfMk (queriesIn_of_compQueriesB m5PrfMkTagB (fun _ h => h) _ (by as_aux_lemma => kernel_rfl)))
        (queriesIn_of_compQueriesB m5PrfMkTagB (fun _ h => h) _ (by as_aux_lemma => kernel_rfl))
    · exact qin_shadowBindC
        (qin_liftM5Comp1 tlPrfMk (queriesIn_of_compQueriesB m5PrfMkTagB (fun _ h => h) _ (by as_aux_lemma => kernel_rfl)))
        (queriesIn_of_compQueriesB m5PrfMkTagB (fun _ h => h) _ (by as_aux_lemma => kernel_rfl))
    · exact qin_shadowBindC
        (qin_liftM5Comp1 tlPrfMk (queriesIn_of_compQueriesB m5PrfMkTagB (fun _ h => h) _ (by as_aux_lemma => kernel_rfl)))
        (queriesIn_of_compQueriesB m5PrfMkTagB (fun _ h => h) _ (by as_aux_lemma => kernel_rfl))
    · exact qin_shadowBindC
        (qin_liftM5Comp1 tlPrfMk (queriesIn_of_compQueriesB m5PrfMkTagB (fun _ h => h) _ (by as_aux_lemma => kernel_rfl)))
        (queriesIn_of_compQueriesB m5PrfMkTagB (fun _ h => h) _ (by as_aux_lemma => kernel_rfl))
    · exact qin_shadowArmC (queriesIn_of_compQueriesB m5PrfMkTagB (fun _ h => h) _ (by as_aux_lemma => kernel_rfl))
    · exact qin_shadowArmC (queriesIn_of_compQueriesB m5PrfMkTagB (fun _ h => h) _ (by as_aux_lemma => kernel_rfl))
    · exact qin_shadowArmC trivial
    · exact qin_shadowArmC (queriesIn_of_compQueriesB m5PrfMkTagB (fun _ h => h) _ (by as_aux_lemma => kernel_rfl))
  · exact qin_shadowFstC (queriesIn_of_compQueriesB m5PrfMkTagB (fun _ h => h) _
      (by as_aux_lemma => kernel_rfl))

theorem mkSendH_inRange (S : Setup) (b : QueryBudget) :
    RedQueriesIn (PrfMkTagInRange tightWidths) (prfMkSend1KeyKindProgH S b) :=
  let h := mkSendH_queriesB S b
  ⟨QueriesIn.mono m5PrfMkTagB_inRange _ h.init,
   QueriesIn.mono m5PrfMkTagB_inRange _ h.handle,
   QueriesIn.mono m5PrfMkTagB_inRange _ h.finish⟩

theorem mkSendH_max32768 (S : Setup) (b : QueryBudget) :
    RedQueriesIn (PrfMkTagMax 32768) (prfMkSend1KeyKindProgH S b) :=
  let h := mkSendH_queriesB S b
  ⟨QueriesIn.mono m5PrfMkTagB_max32768 _ h.init,
   QueriesIn.mono m5PrfMkTagB_max32768 _ h.handle,
   QueriesIn.mono m5PrfMkTagB_max32768 _ h.finish⟩

end Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSend
