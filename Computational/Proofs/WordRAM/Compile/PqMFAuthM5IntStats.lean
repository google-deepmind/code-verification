/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntH  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFAuthM5Base  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFAuthM5CpaStats  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTightAuth  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.WordRAM.Form1.PqOpsShadowAuth

/-!
# Static Node, Tight-Length, Macro-Free Op, and Query-Tag Bounds for `prfHmacM5_1KeyKindProgH`

Untrusted, proofs only (`Computational/Proofs/WordRAM/Compile/`, `std3` axioms only).
Discharges all static compilation predicates for the hoisted Audit-M5 3-arm HMAC-PRF reduction
`prfHmacM5_1KeyKindProgH S b`:
- `compNB` bounds matching `PqMFNodesAuth1.hmH_*_nb`
- `authPhaseB` bounds matching `PqMFTightAuth.hmH_*_pb`
- `redOpsB pqAuthMFOpB` (`intM5H_pqAuthMFOpB`)
- `RedQueriesIn TightPrfHmacTag` and `RedQueriesIn (PrfHmacTagInRange tightWidths)`
  (`intM5H_tight`, `intM5H_inRange`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFAuthM5IntStats

open OracleSpec
open _root_.ReductionDsl (Comp CostedReduction GameCodec Iface Ops Sig Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec pqPrfHmacIface)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntH
  (m5IntRecvArmHC m5IntSendArmHC prfHmacM5FinishHC prfHmacM5HandleHC prfHmacM5InitHC
   prfHmacM5_1KeyKindProgH)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (redOpsB)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.CompOpsBLemmas (compOpsB_bind)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5Base (authPhaseB_liftM5Comp1
  compNB_liftM5Comp1 compOpsB_liftM5Comp1)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5CpaStats (auPTagHmExactB_inRange
  compQueriesB compQueriesB_bind compQueriesB_dispatchAuthQ compQueriesB_liftM5Comp1
  compQueriesB_mapComp compQueriesB_roM5ShadowArmC compQueriesB_roRootM5ShadowArmC
  compQueriesB_shadowArmC compQueriesB_shadowBindC compQueriesB_shadowFstC
  compQueriesB_shadowInitC compQueriesB_syncM5ShadowRespC legPrimExactB queriesIn_mono
  queriesIn_of_compQueriesB)
open Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1 (compNB_dispatchAuthQ compNB_shadowArmC
  compNB_shadowBindC compNB_shadowFstC compNB_shadowInitC)
open Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd (compNB compNB_bind)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuth (authPhaseB authPhaseB_bind
  authPhaseB_dispatchAuthQ authPhaseB_shadowArmC authPhaseB_shadowBindC
  authPhaseB_shadowFstC authPhaseB_shadowInitC)
open Computational.Proofs.WordRAM.Form1.PqOpsShadowAuth (compOpsB_dispatchAuthQ compOpsB_shadowArmC
  compOpsB_shadowBindC compOpsB_shadowFstC compOpsB_shadowInitC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (PrfHmacTagInRange tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (TightPrfHmacExactTag
  auPTagHmExactB tightPrfHmacExactB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (redOpsB_of_sites)

local macro "k_rfl" : tactic => `(tactic| as_aux_lemma => kernel_rfl)

theorem redQueriesIn_mono {S₀ : Sig} {O : Ops S₀} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut out : Ty S₀} {U V : I.Tag → Prop} (hUV : ∀ g, U g → V g)
    {R : CostedReduction O I G Cd rIn aIn aOut out} (h : RedQueriesIn U R) :
    RedQueriesIn V R :=
  ⟨queriesIn_mono hUV h.init, queriesIn_mono hUV h.handle, queriesIn_mono hUV h.finish⟩

/-! ## §1. `compNB` Node Bounds (matching `PqMFNodesAuth1.hmH_*_nb`) -/

local macro "nb_int_send" : tactic => `(tactic| (
  unfold m5IntSendArmHC
  exact compNB_shadowBindC (K1 := 31970) (K2 := 4000)
    (compNB_liftM5Comp1 _ (K := 31935) (Ke := 30) (by k_rfl) (by k_rfl)) (by k_rfl)))

local macro "nb_int_recv" : tactic => `(tactic| (
  unfold m5IntRecvArmHC
  refine compNB_shadowBindC (K1 := 31970) (K2 := 4000) ?_ (by k_rfl)
  exact compNB_bind (K1 := 31959) (K2 := 10)
    (compNB_liftM5Comp1 _ (K := 31924) (Ke := 30) (by k_rfl) (by k_rfl)) (by k_rfl)))

theorem intM5H_init_nb (S : Setup) (b : QueryBudget) :
    compNB (1000 + 10 + 10) (prfHmacM5_1KeyKindProgH S b).init = true := by
  simp only [prfHmacM5_1KeyKindProgH, prfHmacM5InitHC]
  exact compNB_shadowInitC (by k_rfl) rfl

theorem intM5H_finish_nb (S : Setup) (b : QueryBudget) :
    compNB (1000 + 10) (prfHmacM5_1KeyKindProgH S b).finish = true := by
  simp only [prfHmacM5_1KeyKindProgH, prfHmacM5FinishHC]
  exact compNB_shadowFstC (by k_rfl)

theorem intM5H_handle_nb (S : Setup) (b : QueryBudget) :
    compNB (8 * 6000 + 4 * 36000 + 35) (prfHmacM5_1KeyKindProgH S b).handle = true := by
  simp only [prfHmacM5_1KeyKindProgH, prfHmacM5HandleHC]
  refine compNB_dispatchAuthQ 6000 36000 rfl
    (compNB_shadowArmC (K := 5980) (by k_rfl)) (compNB_shadowArmC (K := 5980) (by k_rfl))
    (compNB_shadowArmC (K := 5980) (by k_rfl)) (compNB_shadowArmC (K := 5980) (by k_rfl))
    (by nb_int_send) (by nb_int_send) (by nb_int_recv) (by nb_int_recv)
    (compNB_shadowArmC (K := 5980) (by k_rfl)) (compNB_shadowArmC (K := 5980) (by k_rfl))
    (by k_rfl) (compNB_shadowArmC (K := 5980) (by k_rfl))

/-! ## §2. `authPhaseB` Tight-Length, Sample, and Query Bounds (matching `PqMFTightAuth.hmH_*_pb`) -/

local macro "pb_int_send" : tactic => `(tactic| (
  unfold m5IntSendArmHC
  exact authPhaseB_shadowBindC (L1 := 450310) (S1 := 45) (Q1 := 100)
    (L2 := 39530) (S2 := 10) (Q2 := 15)
    (authPhaseB_liftM5Comp1 _ (L := 450000) (S := 45) (Q := 100) (Le := 300) (by k_rfl) (by k_rfl))
    (by k_rfl)))

local macro "pb_int_recv" : tactic => `(tactic| (
  unfold m5IntRecvArmHC
  refine authPhaseB_shadowBindC (L1 := 451310) (S1 := 46) (Q1 := 101)
    (L2 := 38530) (S2 := 9) (Q2 := 14) ?_ (by k_rfl)
  exact authPhaseB_bind (L1 := 450310) (S1 := 45) (Q1 := 100)
    (L2 := 994) (S2 := 1) (Q2 := 1)
    (authPhaseB_liftM5Comp1 _ (L := 450000) (S := 45) (Q := 100) (Le := 300) (by k_rfl) (by k_rfl))
    (by k_rfl)))

theorem intM5H_init_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (20000 + 200 + 80) 20 20 (prfHmacM5_1KeyKindProgH S b).init = true := by
  simp only [prfHmacM5_1KeyKindProgH, prfHmacM5InitHC]
  exact authPhaseB_shadowInitC (by k_rfl) rfl

theorem intM5H_finish_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (20000 + 25) 10 10 (prfHmacM5_1KeyKindProgH S b).finish = true := by
  simp only [prfHmacM5_1KeyKindProgH, prfHmacM5FinishHC]
  exact authPhaseB_shadowFstC (by k_rfl)

theorem intM5H_handle_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (8 * 50000 + 2 * 490000 + 2 * 490000 + 550)
      (8 * 15 + 2 * 55 + 2 * 55)
      (8 * 10 + 2 * 115 + 2 * 115)
      (prfHmacM5_1KeyKindProgH S b).handle = true := by
  simp only [prfHmacM5_1KeyKindProgH, prfHmacM5HandleHC]
  refine authPhaseB_dispatchAuthQ 50000 15 10 490000 55 115 490000 55 115 rfl
    (authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by k_rfl))
    (authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by k_rfl))
    (authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by k_rfl))
    (authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by k_rfl))
    (by pb_int_send) (by pb_int_send) (by pb_int_recv) (by pb_int_recv)
    (authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by k_rfl))
    (authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by k_rfl))
    (by k_rfl)
    (authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by k_rfl))

/-! ## §3. Macro-Free Op Filter `redOpsB pqAuthMFOpB` -/

theorem intM5H_pqAuthMFOpB (S : Setup) (b : QueryBudget) :
    redOpsB pqAuthMFOpB (prfHmacM5_1KeyKindProgH S b) = true := by
  refine redOpsB_of_sites ?_ ?_ ?_
  · simp only [prfHmacM5_1KeyKindProgH, prfHmacM5InitHC]
    exact compOpsB_shadowInitC (by k_rfl) rfl
  · simp only [prfHmacM5_1KeyKindProgH, prfHmacM5HandleHC]
    refine compOpsB_dispatchAuthQ rfl
      (compOpsB_shadowArmC (by k_rfl)) (compOpsB_shadowArmC (by k_rfl))
      (compOpsB_shadowArmC (by k_rfl)) (compOpsB_shadowArmC (by k_rfl))
      ?_ ?_ ?_ ?_
      (compOpsB_shadowArmC (by k_rfl)) (compOpsB_shadowArmC (by k_rfl))
      (by k_rfl) (compOpsB_shadowArmC (by k_rfl))
    · unfold m5IntSendArmHC
      exact compOpsB_shadowBindC (compOpsB_liftM5Comp1 _ _ rfl (by k_rfl)) (by k_rfl)
    · unfold m5IntSendArmHC
      exact compOpsB_shadowBindC (compOpsB_liftM5Comp1 _ _ rfl (by k_rfl)) (by k_rfl)
    · unfold m5IntRecvArmHC
      exact compOpsB_shadowBindC
        (compOpsB_bind (compOpsB_liftM5Comp1 _ _ rfl (by k_rfl)) rfl) (by k_rfl)
    · unfold m5IntRecvArmHC
      exact compOpsB_shadowBindC
        (compOpsB_bind (compOpsB_liftM5Comp1 _ _ rfl (by k_rfl)) rfl) (by k_rfl)
  · simp only [prfHmacM5_1KeyKindProgH, prfHmacM5FinishHC]
    exact compOpsB_shadowFstC (by k_rfl)

/-! ## §4. `RedQueriesIn` (`TightPrfHmacExactTag`, `PrfHmacTagInRange tightWidths`) -/

theorem tightPrfHmacExactB_inRange {g : pqPrfHmacIface.Tag} (h : TightPrfHmacExactTag g) :
    PrfHmacTagInRange tightWidths g := by
  rcases g with t | m
  · exact auPTagHmExactB_inRange h
  · simp only [TightPrfHmacExactTag, tightPrfHmacExactB, decide_eq_true_eq] at h
    exact le_of_eq h

@[expose] def legHmacExactB : _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface.Tag → Bool
  | .inl t => legPrimExactB t
  | .inr m => decide (m.val = tightWidths.hmac.val)

theorem compQueriesB_tlPrfHmac_exact {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ t)
    (h : compQueriesB legHmacExactB c = true) :
    compQueriesB tightPrfHmacExactB
      (Computational.Proofs.SignalPqxdh.AtomicLift.mapComp
        Computational.Proofs.SignalPqxdh.AtomicLift.tlPrfHmac c) = true :=
  compQueriesB_mapComp Computational.Proofs.SignalPqxdh.AtomicLift.tlPrfHmac
    tightPrfHmacExactB legHmacExactB
    (fun g {_} e hg => by
      rcases g with t | m
      · cases t <;>
          simp only [Computational.Proofs.SignalPqxdh.AtomicLift.tlPrfHmac,
            Computational.Proofs.SignalPqxdh.AtomicLift.mapAuthPrimQuery,
            compQueriesB, tightPrfHmacExactB, auPTagHmExactB, legHmacExactB, legPrimExactB] at hg ⊢ <;>
          exact hg
      · simp only [Computational.Proofs.SignalPqxdh.AtomicLift.tlPrfHmac,
          compQueriesB, tightPrfHmacExactB, legHmacExactB] at hg ⊢
        exact hg)
    c h

private theorem compQueriesB_liftM5PrfHmac1 {a r : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [a] r)
    {Γ : List (Ty pqAtomicSig)}
    (e : _root_.ReductionDsl.Expr pqAtomicOps Γ
      (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy a))
    (hc : compQueriesB legHmacExactB c = true) :
    compQueriesB tightPrfHmacExactB
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.liftM5Comp1
        Computational.Proofs.SignalPqxdh.AtomicLift.tlPrfHmac c e) = true :=
  compQueriesB_liftM5Comp1 Computational.Proofs.SignalPqxdh.AtomicLift.tlPrfHmac tightPrfHmacExactB
    (compQueriesB_tlPrfHmac_exact c hc)

private theorem compQueriesB_liftPrimComp_hm
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t)
    (hc : compQueriesB legPrimExactB c = true) :
    compQueriesB legHmacExactB
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp
        (C := _root_.SignalPqxdh.LegacyCosted.hmacPrfOracle) c) = true := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query _ _ => exact hc
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [compQueriesB, Bool.and_eq_true] at hc
      simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp, compQueriesB,
        ih1 hc.1, ih2 hc.2, Bool.and_self]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih hc

private theorem m5IntBaseArm_exact (S : Setup) {arg : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    {step : ∀ {Γ₁ Γ₂ Δ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ],
      _root_.ReductionDsl.Var Γ₁
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5StateTy →
      _root_.ReductionDsl.Var Γ₂ arg →
      Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
        _root_.SignalPqxdh.LegacyCosted.pqPrimIface Δ
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.RSM5}
    (hs : compQueriesB legPrimExactB
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
        (Γ := [.prod Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5StateTy arg])
        (.fst (.var .zero)) fun mst =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun x =>
       step mst x) = true) :
    compQueriesB tightPrfHmacExactB
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.m5IntBaseArmC
        S (Γ := [(authCodec S).Q]) step) = true := by
  unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.m5IntBaseArmC
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.liftM5PrimChal1
  exact compQueriesB_bind
    (compQueriesB_liftM5PrfHmac1 _ _ (compQueriesB_liftPrimComp_hm _ hs)) rfl

private theorem m5IntSendArm_exact (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compQueriesB tightPrfHmacExactB (m5IntSendArmHC S F opk) = true := by
  unfold m5IntSendArmHC
  refine compQueriesB_shadowBindC (compQueriesB_liftM5PrfHmac1 _ _ ?_)
    (compQueriesB_bind (compQueriesB_syncM5ShadowRespC _ _ _) rfl)
  cases opk <;> k_rfl

private theorem m5IntRecvArm_exact (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compQueriesB tightPrfHmacExactB (m5IntRecvArmHC S F opk) = true := by
  unfold m5IntRecvArmHC
  refine compQueriesB_shadowBindC
    (compQueriesB_bind (compQueriesB_liftM5PrfHmac1 _ _ ?_) rfl)
    (compQueriesB_bind (compQueriesB_syncM5ShadowRespC _ _ _) rfl)
  cases opk <;> k_rfl

private theorem m5IntInit_exact (S : Setup) (b : QueryBudget) :
    compQueriesB tightPrfHmacExactB (prfHmacM5_1KeyKindProgH S b).init = true := by
  simp only [prfHmacM5_1KeyKindProgH, prfHmacM5InitHC]
  refine compQueriesB_shadowInitC ?_
  unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.prfHmacM5InitC
  exact compQueriesB_bind (compQueriesB_tlPrfHmac_exact _ (by k_rfl)) rfl

private theorem m5IntFinish_exact (F : AuthKindFuels) :
    compQueriesB tightPrfHmacExactB (prfHmacM5FinishHC F) = true := by
  unfold prfHmacM5FinishHC
  refine compQueriesB_shadowFstC ?_
  unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.prfHmacM5FinishC
  exact compQueriesB_liftM5PrfHmac1 _ _ (by k_rfl)

theorem intM5H_exact (S : Setup) (b : QueryBudget) :
    RedQueriesIn TightPrfHmacExactTag (prfHmacM5_1KeyKindProgH S b) := by
  let F := AuthKindFuels.ofBudget S b
  refine ⟨queriesIn_of_compQueriesB (m5IntInit_exact S b),
    queriesIn_of_compQueriesB ?_,
    queriesIn_of_compQueriesB (m5IntFinish_exact F)⟩
  simp only [prfHmacM5_1KeyKindProgH, prfHmacM5HandleHC]
  refine compQueriesB_dispatchAuthQ
    (compQueriesB_shadowArmC (m5IntBaseArm_exact S (by k_rfl)))
    (compQueriesB_shadowArmC (m5IntBaseArm_exact S (by k_rfl)))
    (compQueriesB_shadowArmC (m5IntBaseArm_exact S (by k_rfl)))
    (compQueriesB_shadowArmC (m5IntBaseArm_exact S (by k_rfl)))
    (m5IntSendArm_exact S F true) (m5IntSendArm_exact S F false)
    (m5IntRecvArm_exact S F true) (m5IntRecvArm_exact S F false)
    (compQueriesB_shadowArmC (compQueriesB_bind
      (compQueriesB_roM5ShadowArmC Computational.Proofs.SignalPqxdh.AtomicLift.aiPrfHmac
        (p := tightPrfHmacExactB) false F.K_cap _ _) rfl))
    (compQueriesB_shadowArmC (compQueriesB_bind
      (compQueriesB_roRootM5ShadowArmC Computational.Proofs.SignalPqxdh.AtomicLift.aiPrfHmac
        (p := tightPrfHmacExactB) false F.K_cap _ _) rfl))
    rfl
    (compQueriesB_shadowArmC (m5IntBaseArm_exact S (by k_rfl)))

theorem intM5H_inRange (S : Setup) (b : QueryBudget) :
    RedQueriesIn (PrfHmacTagInRange tightWidths) (prfHmacM5_1KeyKindProgH S b) :=
  redQueriesIn_mono (fun _ => tightPrfHmacExactB_inRange) (intM5H_exact S b)

end Computational.Proofs.WordRAM.Compile.PqMFAuthM5IntStats
