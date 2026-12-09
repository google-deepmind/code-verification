/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFAuthM5Base  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSend
import Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrf
import Computational.Proofs.WordRAM.Form1.PqOpsShadowAuth
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps

/-!
# Compile Stats, Op-Filter, & `RedQueriesIn` for Audit-M5 `ckRecv` & `mkRecv` (`PqMFAuthM5PrfStatsSlot`)

Untrusted, proofs only (`Computational/Proofs/WordRAM/Compile/`, `std3` axioms only).
Proves `compNB`, `authPhaseB`, `redOpsB pqAuthMFOpB`, and `RedQueriesIn` at `tightWidths` (plus
`PrfMkTagMax 32768` on `mkRecv`) for the two hoisted slot-PRF Audit-M5 reductions:
- `prfCkRecv1KeyKindProgH`
- `prfMkRecv1KeyKindProgH`
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSlot

open OracleSpec
open _root_.ReductionDsl (Comp Expr Iface Ops Sig Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthPrimIface pqPrfMkIface)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename mapComp tlAuthPrim tlPrfMk)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH
  (ckRecvArm_recvH ckRecvArm_sendH mkRecvArm_recvH mkRecvArm_sendH
   prfCkRecv1KeyKindProgH prfCkRecvKindFinishCH prfCkRecvKindHandleCH prfCkRecvKindInitCH
   prfMkRecv1KeyKindProgH prfMkRecvKindFinishCH prfMkRecvKindHandleCH prfMkRecvKindInitCH)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (redOpsB)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.CompOpsBLemmas (compOpsB_iteD)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5Base
  (authPhaseB_liftM5Comp1 authPhaseB_liftM5PrimChal1 compNB_liftM5Comp1 compNB_liftM5PrimChal1
   compOpsB_liftM5Comp1 compOpsB_liftM5PrimChal1 qin_liftM5Comp1 qin_liftM5PrimChal1)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSend
  (compQueriesB m5AuthPTagB m5AuthPTagB_inRange m5PrfMkTagB m5PrfMkTagB_inRange
   m5PrfMkTagB_max32768 queriesIn_of_compQueriesB)
open Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1
  (compNB_dispatchAuthQ compNB_shadowArmC compNB_shadowBindC compNB_shadowFstC compNB_shadowInitC)
open Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd (compNB exprNB)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuth
  (authPhaseB authPhaseB_dispatchAuthQ authPhaseB_shadowArmC authPhaseB_shadowBindC
   authPhaseB_shadowFstC authPhaseB_shadowInitC exprLenB of_authPhaseB of_exprLenB
   pqAuthTightCompLen)
open Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrf (qin_dispatchAuthQ)
open Computational.Proofs.WordRAM.Compile.PqQueriesInLift (qin_compRename)
open Computational.Proofs.WordRAM.Form1.PqOpsShadowAuth
  (compOpsB_dispatchAuthQ compOpsB_shadowArmC compOpsB_shadowBindC compOpsB_shadowFstC
   compOpsB_shadowInitC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp
  (AuthPTagInRange PrfMkTagInRange tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (PrfMkTagMax)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (compQueries compSamps)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (redOpsB_of_sites)

/-! ## §1. `.ite` & Shadow Combinators -/

private theorem compNB_ite {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (Kc Kt Ke : ℕ) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {c : Expr pqAtomicOps Γ .bool} {a b : Comp pqAtomicOps I Γ t}
    (hc : exprNB Kc c = true) (ht : compNB Kt a = true) (he : compNB Ke b = true) :
    compNB (Kc + Kt + Ke + 1) (.ite c a b) = true := by
  have nc := Nat.le_of_ble_eq_true hc
  have nt := Nat.le_of_ble_eq_true ht
  have ne := Nat.le_of_ble_eq_true he
  exact Nat.ble_eq_true_of_le (by dsimp only [compNodes]; omega)

private theorem authPhaseB_ite {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Lc Lt St Qt Le Se Qe : ℕ} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {c : Expr pqAtomicOps Γ .bool} {a b : Comp pqAtomicOps I Γ t}
    (hc : exprLenB Lc c = true) (ht : authPhaseB Lt St Qt a = true)
    (he : authPhaseB Le Se Qe b = true) :
    authPhaseB (Lc + Lt + Le + 20) (St + Se) (Qt + Qe) (.ite c a b) = true := by
  have lc := of_exprLenB hc
  obtain ⟨lt, st, qt⟩ := of_authPhaseB ht
  obtain ⟨le, se, qe⟩ := of_authPhaseB he
  simp only [authPhaseB, Bool.and_eq_true]
  exact ⟨⟨Nat.ble_eq_true_of_le (by dsimp only [pqAuthTightCompLen]; omega),
          Nat.ble_eq_true_of_le (by dsimp only [compSamps]; omega)⟩,
         Nat.ble_eq_true_of_le (by dsimp only [compQueries]; omega)⟩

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

/-! ## §2. `prfCkRecv1KeyKindProgH` (`compNB`, `authPhaseB`, `redOpsB`, `RedQueriesIn`) -/

theorem ckRecvH_init_nb (S : Setup) (b : QueryBudget) :
    compNB (1000 + 10 + 10) (prfCkRecv1KeyKindProgH S b).init = true := by
  simp only [prfCkRecv1KeyKindProgH, prfCkRecvKindInitCH]
  exact compNB_shadowInitC (by as_aux_lemma => kernel_rfl) rfl

theorem ckRecvH_finish_nb (S : Setup) (b : QueryBudget) :
    compNB (200 + 10) (prfCkRecv1KeyKindProgH S b).finish = true := by
  simp only [prfCkRecv1KeyKindProgH, prfCkRecvKindFinishCH]
  exact compNB_shadowFstC (by as_aux_lemma => kernel_rfl)

theorem ckRecvH_handle_nb (S : Setup) (b : QueryBudget) :
    compNB (20 + 50 + (8 * 6000 + 4 * 52000 + 35) + 1) (prfCkRecv1KeyKindProgH S b).handle = true := by
  dsimp only [prfCkRecv1KeyKindProgH, prfCkRecvKindHandleCH]
  apply compNB_ite 20 50 (8 * 6000 + 4 * 52000 + 35)
  · as_aux_lemma => kernel_rfl
  · as_aux_lemma => kernel_rfl
  refine compNB_dispatchAuthQ 6000 52000 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact compNB_shadowArmC (K := 5980) (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowArmC (K := 5980) (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowArmC (K := 5980) (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowArmC (K := 5980) (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowBindC (K1 := 47970) (K2 := 4000)
      (compNB_liftM5Comp1 tlAuthPrim (K := 47935) (Ke := 30) (by as_aux_lemma => kernel_rfl)
        (by as_aux_lemma => kernel_rfl))
      (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowBindC (K1 := 47970) (K2 := 4000)
      (compNB_liftM5Comp1 tlAuthPrim (K := 47935) (Ke := 30) (by as_aux_lemma => kernel_rfl)
        (by as_aux_lemma => kernel_rfl))
      (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowBindC (K1 := 47970) (K2 := 4000)
      (compNB_liftM5Comp1 tlAuthPrim (K := 47935) (Ke := 30) (by as_aux_lemma => kernel_rfl)
        (by as_aux_lemma => kernel_rfl))
      (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowBindC (K1 := 47970) (K2 := 4000)
      (compNB_liftM5Comp1 tlAuthPrim (K := 47935) (Ke := 30) (by as_aux_lemma => kernel_rfl)
        (by as_aux_lemma => kernel_rfl))
      (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowArmC (K := 5980) (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowArmC (K := 5980) (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowArmC (K := 5980) (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowArmC (K := 5980) (by as_aux_lemma => kernel_rfl)

theorem ckRecvH_init_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (20000 + 200 + 80) 20 20 (prfCkRecv1KeyKindProgH S b).init = true := by
  simp only [prfCkRecv1KeyKindProgH, prfCkRecvKindInitCH]
  exact authPhaseB_shadowInitC (by as_aux_lemma => kernel_rfl) rfl

theorem ckRecvH_finish_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (2000 + 25) 0 0 (prfCkRecv1KeyKindProgH S b).finish = true := by
  simp only [prfCkRecv1KeyKindProgH, prfCkRecvKindFinishCH]
  exact authPhaseB_shadowFstC (by as_aux_lemma => kernel_rfl)

theorem ckRecvH_handle_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (100 + 500 + (8 * 50000 + 2 * 600000 + 2 * 850000 + 550) + 20)
      (0 + (8 * 15 + 2 * 50 + 2 * 90))
      (0 + (8 * 10 + 2 * 180 + 2 * 280))
      (prfCkRecv1KeyKindProgH S b).handle = true := by
  simp only [prfCkRecv1KeyKindProgH, prfCkRecvKindHandleCH]
  refine authPhaseB_ite (Lc := 100) (Lt := 500) (St := 0) (Qt := 0)
    (Le := 8 * 50000 + 2 * 600000 + 2 * 850000 + 550)
    (Se := 8 * 15 + 2 * 50 + 2 * 90) (Qe := 8 * 10 + 2 * 180 + 2 * 280)
    (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl) ?_
  refine authPhaseB_dispatchAuthQ 50000 15 10 600000 50 180 850000 90 280 rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by as_aux_lemma => kernel_rfl)
  · exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by as_aux_lemma => kernel_rfl)
  · exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by as_aux_lemma => kernel_rfl)
  · exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by as_aux_lemma => kernel_rfl)
  · refine authPhaseB_shadowBindC (L1 := 559840) (S1 := 45) (Q1 := 175)
      (L2 := 40000) (S2 := 5) (Q2 := 5) ?_ (by as_aux_lemma => kernel_rfl)
    exact authPhaseB_liftM5Comp1 tlAuthPrim (L := 559630) (S := 45) (Q := 175) (Le := 200)
      (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl)
  · refine authPhaseB_shadowBindC (L1 := 559840) (S1 := 45) (Q1 := 175)
      (L2 := 40000) (S2 := 5) (Q2 := 5) ?_ (by as_aux_lemma => kernel_rfl)
    exact authPhaseB_liftM5Comp1 tlAuthPrim (L := 559630) (S := 45) (Q := 175) (Le := 200)
      (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl)
  · refine authPhaseB_shadowBindC (L1 := 809840) (S1 := 85) (Q1 := 275)
      (L2 := 40000) (S2 := 5) (Q2 := 5) ?_ (by as_aux_lemma => kernel_rfl)
    exact authPhaseB_liftM5Comp1 tlAuthPrim (L := 809630) (S := 85) (Q := 275) (Le := 200)
      (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl)
  · refine authPhaseB_shadowBindC (L1 := 809840) (S1 := 85) (Q1 := 275)
      (L2 := 40000) (S2 := 5) (Q2 := 5) ?_ (by as_aux_lemma => kernel_rfl)
    exact authPhaseB_liftM5Comp1 tlAuthPrim (L := 809630) (S := 85) (Q := 275) (Le := 200)
      (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl)
  · exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by as_aux_lemma => kernel_rfl)
  · exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by as_aux_lemma => kernel_rfl)
  · exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by as_aux_lemma => kernel_rfl)
  · exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by as_aux_lemma => kernel_rfl)

theorem ckRecvH_pqAuthMFOpB (S : Setup) (b : QueryBudget) :
    redOpsB pqAuthMFOpB (prfCkRecv1KeyKindProgH S b) = true := by
  refine redOpsB_of_sites ?_ ?_ ?_
  · simp only [prfCkRecv1KeyKindProgH, prfCkRecvKindInitCH]
    exact compOpsB_shadowInitC (by as_aux_lemma => kernel_rfl) rfl
  · simp only [prfCkRecv1KeyKindProgH, prfCkRecvKindHandleCH]
    refine compOpsB_iteD (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl) ?_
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
  · simp only [prfCkRecv1KeyKindProgH, prfCkRecvKindFinishCH]
    exact compOpsB_shadowFstC (by as_aux_lemma => kernel_rfl)

theorem ckRecvH_inRange (S : Setup) (b : QueryBudget) :
    RedQueriesIn (AuthPTagInRange tightWidths) (prfCkRecv1KeyKindProgH S b) := by
  refine ⟨?_, ?_, ?_⟩
  · exact qin_shadowInitC (queriesIn_of_compQueriesB m5AuthPTagB m5AuthPTagB_inRange _
      (by as_aux_lemma => kernel_rfl))
  · simp only [prfCkRecv1KeyKindProgH, prfCkRecvKindHandleCH]
    refine ⟨trivial, ?_⟩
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
  · exact qin_shadowFstC trivial

/-! ## §3. `prfMkRecv1KeyKindProgH` (`compNB`, `authPhaseB`, `redOpsB`, `RedQueriesIn`) -/

theorem mkRecvH_init_nb (S : Setup) (b : QueryBudget) :
    compNB (1000 + 10 + 10) (prfMkRecv1KeyKindProgH S b).init = true := by
  simp only [prfMkRecv1KeyKindProgH, prfMkRecvKindInitCH]
  exact compNB_shadowInitC (by as_aux_lemma => kernel_rfl) rfl

theorem mkRecvH_finish_nb (S : Setup) (b : QueryBudget) :
    compNB (200 + 10) (prfMkRecv1KeyKindProgH S b).finish = true := by
  simp only [prfMkRecv1KeyKindProgH, prfMkRecvKindFinishCH]
  exact compNB_shadowFstC (by as_aux_lemma => kernel_rfl)

theorem mkRecvH_handle_nb (S : Setup) (b : QueryBudget) :
    compNB (20 + 50 + (8 * 6000 + 4 * 52000 + 35) + 1) (prfMkRecv1KeyKindProgH S b).handle = true := by
  dsimp only [prfMkRecv1KeyKindProgH, prfMkRecvKindHandleCH]
  apply compNB_ite 20 50 (8 * 6000 + 4 * 52000 + 35)
  · as_aux_lemma => kernel_rfl
  · as_aux_lemma => kernel_rfl
  refine compNB_dispatchAuthQ 6000 52000 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact compNB_shadowArmC (K := 5980) (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowArmC (K := 5980) (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowArmC (K := 5980) (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowArmC (K := 5980) (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowBindC (K1 := 47970) (K2 := 4000)
      (compNB_liftM5PrimChal1 tlPrfMk (K := 47935) (Ke := 30) (by as_aux_lemma => kernel_rfl)
        (by as_aux_lemma => kernel_rfl))
      (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowBindC (K1 := 47970) (K2 := 4000)
      (compNB_liftM5PrimChal1 tlPrfMk (K := 47935) (Ke := 30) (by as_aux_lemma => kernel_rfl)
        (by as_aux_lemma => kernel_rfl))
      (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowBindC (K1 := 47970) (K2 := 4000)
      (compNB_liftM5Comp1 tlPrfMk (K := 47935) (Ke := 30) (by as_aux_lemma => kernel_rfl)
        (by as_aux_lemma => kernel_rfl))
      (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowBindC (K1 := 47970) (K2 := 4000)
      (compNB_liftM5Comp1 tlPrfMk (K := 47935) (Ke := 30) (by as_aux_lemma => kernel_rfl)
        (by as_aux_lemma => kernel_rfl))
      (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowArmC (K := 5980) (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowArmC (K := 5980) (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowArmC (K := 5980) (by as_aux_lemma => kernel_rfl)
  · exact compNB_shadowArmC (K := 5980) (by as_aux_lemma => kernel_rfl)

theorem mkRecvH_init_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (20000 + 200 + 80) 20 20 (prfMkRecv1KeyKindProgH S b).init = true := by
  simp only [prfMkRecv1KeyKindProgH, prfMkRecvKindInitCH]
  exact authPhaseB_shadowInitC (by as_aux_lemma => kernel_rfl) rfl

theorem mkRecvH_finish_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (2000 + 25) 0 0 (prfMkRecv1KeyKindProgH S b).finish = true := by
  simp only [prfMkRecv1KeyKindProgH, prfMkRecvKindFinishCH]
  exact authPhaseB_shadowFstC (by as_aux_lemma => kernel_rfl)

theorem mkRecvH_handle_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (100 + 500 + (8 * 50000 + 2 * 600000 + 2 * 850000 + 550) + 20)
      (0 + (8 * 15 + 2 * 50 + 2 * 90))
      (0 + (8 * 10 + 2 * 180 + 2 * 280))
      (prfMkRecv1KeyKindProgH S b).handle = true := by
  simp only [prfMkRecv1KeyKindProgH, prfMkRecvKindHandleCH]
  refine authPhaseB_ite (Lc := 100) (Lt := 500) (St := 0) (Qt := 0)
    (Le := 8 * 50000 + 2 * 600000 + 2 * 850000 + 550)
    (Se := 8 * 15 + 2 * 50 + 2 * 90) (Qe := 8 * 10 + 2 * 180 + 2 * 280)
    (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl) ?_
  refine authPhaseB_dispatchAuthQ 50000 15 10 600000 50 180 850000 90 280 rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by as_aux_lemma => kernel_rfl)
  · exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by as_aux_lemma => kernel_rfl)
  · exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by as_aux_lemma => kernel_rfl)
  · exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by as_aux_lemma => kernel_rfl)
  · refine authPhaseB_shadowBindC (L1 := 559840) (S1 := 45) (Q1 := 175)
      (L2 := 40000) (S2 := 5) (Q2 := 5) ?_ (by as_aux_lemma => kernel_rfl)
    exact authPhaseB_liftM5PrimChal1 tlPrfMk (L := 559630) (S := 45) (Q := 175) (Le := 200)
      (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl)
  · refine authPhaseB_shadowBindC (L1 := 559840) (S1 := 45) (Q1 := 175)
      (L2 := 40000) (S2 := 5) (Q2 := 5) ?_ (by as_aux_lemma => kernel_rfl)
    exact authPhaseB_liftM5PrimChal1 tlPrfMk (L := 559630) (S := 45) (Q := 175) (Le := 200)
      (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl)
  · refine authPhaseB_shadowBindC (L1 := 809840) (S1 := 85) (Q1 := 275)
      (L2 := 40000) (S2 := 5) (Q2 := 5) ?_ (by as_aux_lemma => kernel_rfl)
    exact authPhaseB_liftM5Comp1 tlPrfMk (L := 809630) (S := 85) (Q := 275) (Le := 200)
      (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl)
  · refine authPhaseB_shadowBindC (L1 := 809840) (S1 := 85) (Q1 := 275)
      (L2 := 40000) (S2 := 5) (Q2 := 5) ?_ (by as_aux_lemma => kernel_rfl)
    exact authPhaseB_liftM5Comp1 tlPrfMk (L := 809630) (S := 85) (Q := 275) (Le := 200)
      (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl)
  · exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by as_aux_lemma => kernel_rfl)
  · exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by as_aux_lemma => kernel_rfl)
  · exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by as_aux_lemma => kernel_rfl)
  · exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by as_aux_lemma => kernel_rfl)

theorem mkRecvH_pqAuthMFOpB (S : Setup) (b : QueryBudget) :
    redOpsB pqAuthMFOpB (prfMkRecv1KeyKindProgH S b) = true := by
  refine redOpsB_of_sites ?_ ?_ ?_
  · simp only [prfMkRecv1KeyKindProgH, prfMkRecvKindInitCH]
    exact compOpsB_shadowInitC (by as_aux_lemma => kernel_rfl) rfl
  · simp only [prfMkRecv1KeyKindProgH, prfMkRecvKindHandleCH]
    refine compOpsB_iteD (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl) ?_
    refine compOpsB_dispatchAuthQ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact compOpsB_shadowArmC (by as_aux_lemma => kernel_rfl)
    · exact compOpsB_shadowArmC (by as_aux_lemma => kernel_rfl)
    · exact compOpsB_shadowArmC (by as_aux_lemma => kernel_rfl)
    · exact compOpsB_shadowArmC (by as_aux_lemma => kernel_rfl)
    · exact compOpsB_shadowBindC
        (compOpsB_liftM5PrimChal1 tlPrfMk pqAuthMFOpB (by as_aux_lemma => kernel_rfl)
          (by as_aux_lemma => kernel_rfl))
        (by as_aux_lemma => kernel_rfl)
    · exact compOpsB_shadowBindC
        (compOpsB_liftM5PrimChal1 tlPrfMk pqAuthMFOpB (by as_aux_lemma => kernel_rfl)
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
  · simp only [prfMkRecv1KeyKindProgH, prfMkRecvKindFinishCH]
    exact compOpsB_shadowFstC (by as_aux_lemma => kernel_rfl)

private theorem mkRecvH_queriesB (S : Setup) (b : QueryBudget) :
    RedQueriesIn (fun g => m5PrfMkTagB g = true) (prfMkRecv1KeyKindProgH S b) := by
  refine ⟨?_, ?_, ?_⟩
  · exact qin_shadowInitC (queriesIn_of_compQueriesB m5PrfMkTagB (fun _ h => h) _
      (by as_aux_lemma => kernel_rfl))
  · simp only [prfMkRecv1KeyKindProgH, prfMkRecvKindHandleCH]
    refine ⟨trivial, ?_⟩
    refine qin_dispatchAuthQ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact qin_shadowArmC (queriesIn_of_compQueriesB m5PrfMkTagB (fun _ h => h) _ (by as_aux_lemma => kernel_rfl))
    · exact qin_shadowArmC (queriesIn_of_compQueriesB m5PrfMkTagB (fun _ h => h) _ (by as_aux_lemma => kernel_rfl))
    · exact qin_shadowArmC (queriesIn_of_compQueriesB m5PrfMkTagB (fun _ h => h) _ (by as_aux_lemma => kernel_rfl))
    · exact qin_shadowArmC (queriesIn_of_compQueriesB m5PrfMkTagB (fun _ h => h) _ (by as_aux_lemma => kernel_rfl))
    · exact qin_shadowBindC
        (show QueriesIn _ (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.liftM5Comp1 tlPrfMk
            (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp _) _) from
          qin_liftM5Comp1 tlPrfMk (queriesIn_of_compQueriesB m5PrfMkTagB (fun _ h => h) _ (by as_aux_lemma => kernel_rfl)))
        (queriesIn_of_compQueriesB m5PrfMkTagB (fun _ h => h) _ (by as_aux_lemma => kernel_rfl))
    · exact qin_shadowBindC
        (show QueriesIn _ (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.liftM5Comp1 tlPrfMk
            (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp _) _) from
          qin_liftM5Comp1 tlPrfMk (queriesIn_of_compQueriesB m5PrfMkTagB (fun _ h => h) _ (by as_aux_lemma => kernel_rfl)))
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
  · exact qin_shadowFstC trivial

theorem mkRecvH_inRange (S : Setup) (b : QueryBudget) :
    RedQueriesIn (PrfMkTagInRange tightWidths) (prfMkRecv1KeyKindProgH S b) :=
  let h := mkRecvH_queriesB S b
  ⟨QueriesIn.mono m5PrfMkTagB_inRange _ h.init,
   QueriesIn.mono m5PrfMkTagB_inRange _ h.handle,
   QueriesIn.mono m5PrfMkTagB_inRange _ h.finish⟩

theorem mkRecvH_max32768 (S : Setup) (b : QueryBudget) :
    RedQueriesIn (PrfMkTagMax 32768) (prfMkRecv1KeyKindProgH S b) :=
  let h := mkRecvH_queriesB S b
  ⟨QueriesIn.mono m5PrfMkTagB_max32768 _ h.init,
   QueriesIn.mono m5PrfMkTagB_max32768 _ h.handle,
   QueriesIn.mono m5PrfMkTagB_max32768 _ h.finish⟩

end Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSlot
