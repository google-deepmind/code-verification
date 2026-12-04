/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaHonest -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCaps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaHoles
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe

/-!
# `Auth.cpa` (`AuthCpaCH S` & `AuthCpaQC S`) Conditional Closers (`PqCanonAuthCpaRes`)

Untrusted proof module (`Computational/Proofs/`, standard axioms only). Assembles the `Auth.cpa`
execution (`AuthCpaCH S`) and query-cap (`AuthCpaQC S`) obligations for `canonAuCpaR2 S b w hw`
at `(canonAuthHeadlineReds S b w n).cpa`, factored over the compiled-simulation assumptions:

1. **`AuthCpaQC S` Closers (`…_of_19`, §1):**
   * `au_cpa_queryCap_of_kernelSim2_of_19` (parametric `cap`, `authMinAnsCap n ≤ cap`, **zero
     `n ≤ ramWireMax` assumption**).
   * `authCpaQC_of_kernelSim2_of_19`, `authCpaQC_of_compiledSim2Q_of_19` (single-arm `#19`
     `CompiledSim2Q` → `AuthCpaQC S`, polymorphic in `Q`), and `authCpaQC_of_simHoles_of_19`.
2. **Unconditional Fixed-Phase & Kind-1 `GuardedQueriesWithin` (§2):**
   * `canonAuCpaR2_init_guarded`, `canonAuCpaR2_chDone_guarded`, `canonAuCpaR2_resume_guarded`, and
     `canonAuCpaR2_finish_guarded` proved **unconditionally** (every oracle query in `resume` and
     `finish` has `isVarAuthPTag g = false`, where `AuCpaShortDom0 g x = True`).
   * Combines with `canonAuCpaR2_handlePre_kind1_guarded` and `canonAuCpaR2_handlePost_kind1_guarded`
     from `PqCanonAuthCpaHonest` so `#19` only supplies `qPre` and `qPost` on online (`kk = 0`)
     game queries under the satisfiable short-answer guard `ShortAnsAt ∧ auCpaAns`.
3. **2-Stage `AuthCpaCH S` Closer (`AuCpaPhaseFacts_of_19`, `AuCpaSimCores_of_19`,
   `close_au_cpa_chainHonest_of_19`, `authCpaCH_of_19`, §3):**
   * Preserves `(authGame S).decR t p.1 = (authCodec S).rdec t q.1` across `res` and `post`,
     avoiding both the `Arm2PhaseFacts` `decR` drop and the unsatisfiable un-shortened
     `compQFit (auCpaAns w hw0)` trap.
   * `close_au_cpa_chainHonest_of_19` requires ONLY `authWireMin ≤ n` (zero `n ≤ ramWireMax` guard).
4. **Named Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130 + 2 ^ 18`)
   Satisfiability Witnesses (`§4`, zero `n ≤ ramWireMax` guard on Regime B).**
-/

public section
set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaRes

open Classical (propDecidable)
open OracleComp (IsQueryBoundP)
open _root_.MainSecurity (AllGameQueriesFit BitCodec RAMCfg RAMMacros RAMSnapshot RAMWidthOK
  RAMWordWindow ShortAnsAt TwoStageRAMTransducer ramRunPhase ramWireMax restrictAnsAt stepFuel)
open _root_.ReductionDsl (Comp Env Iface Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary AuthQuery BoundedAdv Bytes QueryBudget Setup SetupFits32
  authSpec primQueryBudget primSpec)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (PTag pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security (authKindCounts)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin cpaWire)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead (cpaFinishC cpaResumeHC)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename embedTy mapComp tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowFstC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (aeadCpa1KeyKindProgH cpaKindFinishC cpaKindResumeC)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.CompileSim (GuardedQueriesWithin PhaseOKG compQFit)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel wireEval1 wireEval2)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI reSampR2)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere supportWhere_mono)
open Computational.Proofs.WordRAM.Form1.KindFuel (phaseOKG_mono withKindFuels2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPTag canonAuthPTagQuery
  canonAuthPrimC canonAuthPrimR2 mapQueryComp pqAuthPrimWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim2 pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthKernelSim (CompiledSim2Q)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCpaR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG isVarAuthPTag
  nativeAnsAG pqECNatAuthPrimG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded CpaIn₂Honest
  PrimAnsHonest UnboundedAuthSide UnitInHonest authNIO cpaChOK pqPrimAnsBudget pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap authPqMFRedsOf
  canonAuCpaNatRC2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQFix pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (Arm2ChainHonest AuthCpaCH AuthCpaQC
  AuthSimHoleHyps canonAuthHeadlineFuels canonAuthHeadlineReds canonAuthHeadlineReds_of_ge64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (RedGenOK2HT canonAuCpaG_redGenOK2HT
  pqCanonWitnessBudgetA pqCanonWitnessBudgetB pqCanonWitnessSetup
  supportWhere_sub_ans_of_guardedQueriesWithin wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (shortAnsAt_wireIso_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (evalRAMPhase_honest_of_haltsAt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (Arm2HonestLeaves Arm2PhaseLeaves
  arm2ChainHonest_of_leaves canonSpace primAnsHonest_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase (phaseOKG_map_id phaseOKG_rel_mono
  preRel_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes
  (evalRAMPhase_honest_of_phaseOKG_short_wireIso ramPhaseHaltsAt_of_phaseOKG_short_wireIso
   ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCaps (au_cpa_queryCaps_cap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsBase (authMinAnsCap
  authMinAnsCap_le_authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaHoles (cpa_chCD)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (NoVarLenPrimB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaHonestQ (AuCpaShortDom0
  auCpaAns auCpaJ auCpaWS auCpa_shortAnsAt_to_auCpaAns
  canonAuCpaR2_chDone_queries_zero canonAuCpaR2_finish_queries_le
  canonAuCpaR2_handlePost_kind1_guarded canonAuCpaR2_handlePost_queries_le
  canonAuCpaR2_handlePre_kind1_guarded canonAuCpaR2_handlePre_queries_le
  canonAuCpaR2_init_queries_zero canonAuCpaR2_resume_queries_le
  cpaIn2Honest_encode_le_authNIO guardedQueriesWithin_of_compQFit_le
  guardedQueriesWithin_of_queries_zero supportWhere_sub_gsupp unitInHonest_cpa_encode_le_authNIO)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkResBase (HonestPrimAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaHonest (CpaHonestPauseTop CpaHonestStTop cpaHonest_chDone cpaHonest_init cpaHonest_post cpaHonest_pre cpaHonest_res)

attribute [local instance] propDecidable

/-! ## 1. `AuthCpaQC S` Closers (`…_of_19`, Conditional on `#19`) -/

section QcClosers
attribute [local irreducible] withKindFuels2 compileRed2B pqAuthEMF pqECNatAuthPrimG
  aeadCpa1KeyKindProgH pqBaseSampFn canonAuCpaNatRC2 canonAuthPrimR2 reSampR2

end QcClosers

/-! ## 2. Unconditional Fixed-Phase (`init`, `chDone`, `resume`, `finish`) `GuardedQueriesWithin` -/

section UnconditionalFixedGuards

private def noVarAuthTagB {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T}
    (ok : I.Tag → Bool) : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig},
      Comp pqAtomicOps I Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query g _ => ok g
  | _, _, .bind c k => noVarAuthTagB ok c && noVarAuthTagB ok k
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d =>
      noVarAuthTagB ok c && noVarAuthTagB ok d
  | _, _, .iter _ _ body | _, _, .findM _ _ body | _, _, .anyM _ _ body
  | _, _, .mapM _ _ body | _, _, .consumeFirstM _ _ body _ | _, _, .foldM _ _ _ body =>
      noVarAuthTagB ok body

private theorem auCpaShortDom0_of_not_var {g : AuthPTag} (hg : (!isVarAuthPTag g) = true)
    (x : (pqAuthPrimIface.dom g).denote) : AuCpaShortDom0 g x := by
  rcases g with g0 | g0
  · trivial
  · cases g0 <;> simp_all [isVarAuthPTag, AuCpaShortDom0]

private theorem compQFit_of_noVarAuthTagB {ι : Type} {T : _root_.OracleSpec ι}
    {I : Iface pqAtomicSig T} {ok : I.Tag → Bool}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (hQ : ∀ g x, ok g = true → Q g x) (A : AnsPred I) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps I Γ t) (ρ : Env Γ),
      noVarAuthTagB ok cm = true → compQFit A Q cm ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .query g e, ρ, h => hQ g (e.eval ρ) h
  | _, _, .bind c k, ρ, h => by
      simp only [noVarAuthTagB, Bool.and_eq_true] at h
      exact ⟨compQFit_of_noVarAuthTagB hQ A c ρ h.1,
        fun x _ => compQFit_of_noVarAuthTagB hQ A k (.cons x ρ) h.2⟩
  | _, _, .ite _ c d, ρ, h => by
      simp only [noVarAuthTagB, Bool.and_eq_true] at h; dsimp only [compQFit]
      split_ifs <;>
        [exact compQFit_of_noVarAuthTagB hQ A c ρ h.1;
         exact compQFit_of_noVarAuthTagB hQ A d ρ h.2]
  | _, _, .caseOpt e c d, ρ, h => by
      simp only [noVarAuthTagB, Bool.and_eq_true] at h; dsimp only [compQFit]
      cases e.eval ρ <;>
        [exact compQFit_of_noVarAuthTagB hQ A c ρ h.1;
         exact compQFit_of_noVarAuthTagB hQ A d _ h.2]
  | _, _, .caseSum e c d, ρ, h => by
      simp only [noVarAuthTagB, Bool.and_eq_true] at h; dsimp only [compQFit]
      cases e.eval ρ <;>
        [exact compQFit_of_noVarAuthTagB hQ A c _ h.1;
         exact compQFit_of_noVarAuthTagB hQ A d _ h.2]
  | _, _, .iter _ _ body, ρ, h =>
      fun _ _ a _ => compQFit_of_noVarAuthTagB hQ A body (.cons a ρ) h
  | _, _, .findM _ _ p, ρ, h | _, _, .anyM _ _ p, ρ, h | _, _, .mapM _ _ p, ρ, h
  | _, _, .consumeFirstM _ _ p _, ρ, h =>
      fun x _ => compQFit_of_noVarAuthTagB hQ A p (.cons x ρ) h
  | _, _, .foldM _ _ _ f, ρ, h =>
      fun _ _ x _ acc _ => compQFit_of_noVarAuthTagB hQ A f (.cons x (.cons acc ρ)) h

private theorem noVarAuthTagB_reSampC (w : ℕ) (hw : 0 < w) (ok : AuthPTag → Bool) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps pqAuthPrimIface Γ t),
      noVarAuthTagB ok cm = true →
      noVarAuthTagB (I := auCpaJ w hw) ok (reSampC (pqBaseSampFn w hw) cm) = true
  | _, _, .ret _, _ | _, _, .sample _ _, _ => rfl
  | _, _, .query _ _, h => h
  | _, _, .bind c k, h | _, _, .ite _ c d, h | _, _, .caseOpt _ c d, h
  | _, _, .caseSum _ c d, h => by
      first
        | (simp only [noVarAuthTagB, Bool.and_eq_true] at h
           simp only [reSampC, noVarAuthTagB, noVarAuthTagB_reSampC w hw ok c h.1,
             noVarAuthTagB_reSampC w hw ok k h.2, Bool.and_self])
        | (simp only [noVarAuthTagB, Bool.and_eq_true] at h
           simp only [reSampC, noVarAuthTagB, noVarAuthTagB_reSampC w hw ok c h.1,
             noVarAuthTagB_reSampC w hw ok d h.2, Bool.and_self])
  | _, _, .iter _ _ body, h | _, _, .findM _ _ body, h | _, _, .anyM _ _ body, h
  | _, _, .mapM _ _ body, h | _, _, .consumeFirstM _ _ body _, h | _, _, .foldM _ _ _ body, h =>
      noVarAuthTagB_reSampC w hw ok body h

private theorem noVarAuthTagB_canonAuthPTagQuery {Γ : List (Ty pqAtomicSig)} (g : AuthPTag)
    (e : _root_.ReductionDsl.Expr pqAtomicOps Γ (pqAuthPrimIface.dom g))
    (h : (!isVarAuthPTag g) = true) :
    noVarAuthTagB (fun g' => !isVarAuthPTag g')
      (canonAuthPTagQuery tightWidths
        (fun t' e' => Comp.query (O := pqAtomicOps) (I := pqAuthPrimIface) t' e') g e) = true := by
  rcases g with g0 | g0 <;> cases g0 <;>
    simp_all [canonAuthPTagQuery, noVarAuthTagB, isVarAuthPTag]

private theorem noVarAuthTagB_mapQueryComp_canon :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps pqAuthPrimIface Γ t),
      noVarAuthTagB (fun g => !isVarAuthPTag g) cm = true →
      noVarAuthTagB (fun g => !isVarAuthPTag g)
        (mapQueryComp (fun {Γ'} g e => canonAuthPTagQuery tightWidths
          (fun t' e' => Comp.query (O := pqAtomicOps) (I := pqAuthPrimIface) (Γ := Γ') t' e') g e)
          cm) = true
  | _, _, .ret _, _ | _, _, .sample _ _, _ => rfl
  | _, _, .query g e, h => noVarAuthTagB_canonAuthPTagQuery g e h
  | _, _, .bind c k, h => by
      simp only [noVarAuthTagB, Bool.and_eq_true] at h
      simp only [mapQueryComp, noVarAuthTagB,
        noVarAuthTagB_mapQueryComp_canon c h.1, noVarAuthTagB_mapQueryComp_canon k h.2,
        Bool.and_self]
  | _, _, .ite _ c d, h | _, _, .caseOpt _ c d, h | _, _, .caseSum _ c d, h => by
      simp only [noVarAuthTagB, Bool.and_eq_true] at h
      simp only [mapQueryComp, noVarAuthTagB,
        noVarAuthTagB_mapQueryComp_canon c h.1, noVarAuthTagB_mapQueryComp_canon d h.2,
        Bool.and_self]
  | _, _, .iter _ _ body, h | _, _, .findM _ _ body, h | _, _, .anyM _ _ body, h
  | _, _, .mapM _ _ body, h | _, _, .consumeFirstM _ _ body _, h | _, _, .foldM _ _ _ body, h =>
      noVarAuthTagB_mapQueryComp_canon body h

private theorem noVarAuthTagB_canonAuthPrimC {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps pqAuthPrimIface Γ t)
    (h : noVarAuthTagB (fun g => !isVarAuthPTag g) cm = true) :
    noVarAuthTagB (fun g => !isVarAuthPTag g) (canonAuthPrimC tightWidths cm) = true :=
  noVarAuthTagB_mapQueryComp_canon cm h

private theorem noVarAuthTagB_compRename {ι : Type} {T : _root_.OracleSpec ι}
    {I : Iface pqAtomicSig T} (ok : I.Tag → Bool) :
    ∀ {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (ξ : ∀ {a}, _root_.ReductionDsl.Var Γ a → _root_.ReductionDsl.Var Δ a)
      (cm : Comp pqAtomicOps I Γ t),
      noVarAuthTagB ok (compRename ξ cm) = noVarAuthTagB ok cm
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => rfl
  | _, _, _, ξ, .bind c k => by
      simp only [compRename, noVarAuthTagB, noVarAuthTagB_compRename ok ξ c,
        noVarAuthTagB_compRename ok _ k]
  | _, _, _, ξ, .ite _ c d | _, _, _, ξ, .caseOpt _ c d | _, _, _, ξ, .caseSum _ c d => by
      simp only [compRename, noVarAuthTagB, noVarAuthTagB_compRename ok _ c,
        noVarAuthTagB_compRename ok _ d]
  | _, _, _, ξ, .iter _ _ body | _, _, _, ξ, .findM _ _ body | _, _, _, ξ, .anyM _ _ body
  | _, _, _, ξ, .mapM _ _ body | _, _, _, ξ, .consumeFirstM _ _ body _
  | _, _, _, ξ, .foldM _ _ _ body =>
      noVarAuthTagB_compRename ok _ body

private theorem noVarAuthTagB_mapComp_of_noVarLenPrimB :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig} (cm : Comp pqxdhOps pqPrimIface Γ t),
      NoVarLenPrimB cm = true →
      noVarAuthTagB (fun g => !isVarAuthPTag g) (mapComp tlAuthPrim cm) = true
  | _, _, .ret _, _ => rfl
  | _, _, .sample s _, _ => by cases s <;> rfl
  | _, _, .query g _, h => by
      dsimp only [mapComp]
      cases g <;> first | rfl | cases h
  | _, _, .bind c k, h => by
      simp only [NoVarLenPrimB, Bool.and_eq_true] at h
      simp only [mapComp, noVarAuthTagB, noVarAuthTagB_mapComp_of_noVarLenPrimB c h.1,
        noVarAuthTagB_mapComp_of_noVarLenPrimB k h.2, Bool.and_self]
  | _, _, .ite _ c d, h | _, _, .caseOpt _ c d, h | _, _, .caseSum _ c d, h => by
      simp only [NoVarLenPrimB, Bool.and_eq_true] at h
      simp only [mapComp, noVarAuthTagB, noVarAuthTagB_mapComp_of_noVarLenPrimB c h.1,
        noVarAuthTagB_mapComp_of_noVarLenPrimB d h.2, Bool.and_self]
  | _, _, .iter _ _ body, h | _, _, .findM _ _ body, h | _, _, .anyM _ _ body, h
  | _, _, .mapM _ _ body, h | _, _, .consumeFirstM _ _ body _, h | _, _, .foldM _ _ _ body, h =>
      noVarAuthTagB_mapComp_of_noVarLenPrimB body h

private theorem noVarLenPrimB_cpaResumeHC :
    NoVarLenPrimB cpaResumeHC = true := rfl

private theorem noVarLenPrimB_cpaFinishC (S : Setup) (K : ℕ) :
    NoVarLenPrimB (cpaFinishC S K) = true := rfl

attribute [local irreducible] cpaResumeHC cpaFinishC

theorem canonAuCpaR2_resume_compQFit (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (A : AnsPred (auCpaJ w hw))
    (s : (canonAuCpaR2 S b w hw).σ.denote) (pv : (canonAuCpaR2 S b w hw).π.denote)
    (x₂ : Option Bytes) :
    compQFit A AuCpaShortDom0 (canonAuCpaR2 S b w hw).resume
      (.cons s (.cons pv (.cons x₂ .nil))) := by
  have hB : noVarAuthTagB (I := auCpaJ w hw) (fun g => !isVarAuthPTag g)
      (reSampC (pqBaseSampFn w hw) (canonAuthPrimC tightWidths (cpaKindResumeC S))) = true := by
    refine noVarAuthTagB_reSampC w hw _ (canonAuthPrimC tightWidths (cpaKindResumeC S))
      (noVarAuthTagB_canonAuthPrimC (cpaKindResumeC S) ?_)
    dsimp only [cpaKindResumeC, noVarAuthTagB]
    rw [noVarAuthTagB_compRename]
    simp only [Bool.true_and, Bool.and_true]
    exact noVarAuthTagB_mapComp_of_noVarLenPrimB cpaResumeHC noVarLenPrimB_cpaResumeHC
  exact compQFit_of_noVarAuthTagB (I := auCpaJ w hw)
    (fun _ x hg => auCpaShortDom0_of_not_var hg x) A (canonAuCpaR2 S b w hw).resume _ hB

theorem canonAuCpaR2_finish_compQFit (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (A : AnsPred (auCpaJ w hw))
    (s : (canonAuCpaR2 S b w hw).σ.denote) (c : Bool) (x₂ : Option Bytes) :
    compQFit A AuCpaShortDom0 (canonAuCpaR2 S b w hw).finish
      (.cons s (.cons c (.cons x₂ .nil))) := by
  let finC := shadowFstC (sh := embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy)
    (cpaKindFinishC S (AuthKindFuels.ofBudget S b))
  have hB : noVarAuthTagB (I := auCpaJ w hw) (fun g => !isVarAuthPTag g)
      (reSampC (pqBaseSampFn w hw) (canonAuthPrimC tightWidths finC)) = true := by
    refine noVarAuthTagB_reSampC w hw _ (canonAuthPrimC tightWidths finC)
      (noVarAuthTagB_canonAuthPrimC finC ?_)
    dsimp only [finC, shadowFstC, noVarAuthTagB]
    rw [noVarAuthTagB_compRename]
    dsimp only [cpaKindFinishC, noVarAuthTagB]
    rw [noVarAuthTagB_compRename]
    simp only [Bool.true_and]
    exact noVarAuthTagB_mapComp_of_noVarLenPrimB _
      (noVarLenPrimB_cpaFinishC S (AuthKindFuels.ofBudget S b).K_on)
  exact compQFit_of_noVarAuthTagB (I := auCpaJ w hw)
    (fun _ x hg => auCpaShortDom0_of_not_var hg x) A (canonAuCpaR2 S b w hw).finish _ hB

attribute [local irreducible] wireEval compQFit GuardedQueriesWithin

theorem canonAuCpaR2_init_guarded (S : Setup) (b : QueryBudget) (q_off w : ℕ) (hw : 0 < w)
    (A : AnsPred (auCpaJ w hw)) (x : Unit) :
    GuardedQueriesWithin (auCpaJ w hw) A AuCpaShortDom0 (fun _ => 1) (pqCanonQFix S b q_off)
      (wireEval (canonAuCpaR2 S b w hw).init (.cons x .nil)) :=
  guardedQueriesWithin_of_queries_zero A AuCpaShortDom0 (pqCanonQFix S b q_off) _ _
    (canonAuCpaR2_init_queries_zero S b w hw)

theorem canonAuCpaR2_chDone_guarded (S : Setup) (b : QueryBudget) (q_off w : ℕ) (hw : 0 < w)
    (A : AnsPred (auCpaJ w hw)) (s : (canonAuCpaR2 S b w hw).σ.denote) (c : Bool) :
    GuardedQueriesWithin (auCpaJ w hw) A AuCpaShortDom0 (fun _ => 1) (pqCanonQFix S b q_off)
      (wireEval (canonAuCpaR2 S b w hw).chDone (.cons s (.cons c .nil))) :=
  guardedQueriesWithin_of_queries_zero A AuCpaShortDom0 (pqCanonQFix S b q_off) _ _
    (canonAuCpaR2_chDone_queries_zero S b w hw)

theorem canonAuCpaR2_resume_guarded (S : Setup) (b : QueryBudget) (q_off w : ℕ) (hw : 0 < w)
    (A : AnsPred (auCpaJ w hw))
    (s : (canonAuCpaR2 S b w hw).σ.denote) (pv : (canonAuCpaR2 S b w hw).π.denote)
    (x₂ : Option Bytes) :
    GuardedQueriesWithin (auCpaJ w hw) A AuCpaShortDom0 (fun _ => 1) (pqCanonQFix S b q_off)
      (wireEval (canonAuCpaR2 S b w hw).resume (.cons s (.cons pv (.cons x₂ .nil)))) :=
  guardedQueriesWithin_of_compQFit_le A AuCpaShortDom0 _ _
    (canonAuCpaR2_resume_queries_le S b q_off w hw)
    (canonAuCpaR2_resume_compQFit S b w hw A s pv x₂)

theorem canonAuCpaR2_finish_guarded (S : Setup) (b : QueryBudget) (q_off w : ℕ) (hw : 0 < w)
    (A : AnsPred (auCpaJ w hw))
    (s : (canonAuCpaR2 S b w hw).σ.denote) (c : Bool) (x₂ : Option Bytes) :
    GuardedQueriesWithin (auCpaJ w hw) A AuCpaShortDom0 (fun _ => 1) (pqCanonQFix S b q_off)
      (wireEval (canonAuCpaR2 S b w hw).finish (.cons s (.cons c (.cons x₂ .nil)))) :=
  guardedQueriesWithin_of_compQFit_le A AuCpaShortDom0 _ _
    (canonAuCpaR2_finish_queries_le S b q_off w hw)
    (canonAuCpaR2_finish_compQFit S b w hw A s c x₂)

end UnconditionalFixedGuards

/-! ## 3. 2-Stage `AuthCpaCH S` Closer (`AuCpaPhaseFacts_of_19`, `AuCpaSimCores_of_19`, `authCpaCH_of_19`) -/

attribute [local irreducible] canonAuCpaR2 aeadCpa1KeyKindProgH pqBaseSampFn
  PhaseOKG compilePhase phaseFuel pqAuthEMF pqECNatAuthPrimG canonAuCpaNatRC2
  wireEval compQFit GuardedQueriesWithin wireEval1 wireEval2

/-- Concrete `0 < w` proof from `64 ≤ w` (avoids deferred `(hw0Of64 hw)` metavariables in
`Membership` synthesis across `auCpaJ` and `canonAuCpaR2`). -/
abbrev hw0Of64 {w : ℕ} (hw : 64 ≤ w) : 0 < w :=
  Nat.lt_of_lt_of_le (by decide : 0 < 64) hw

/-- Canonical 2-stage macro-free `Auth.cpa` transducer at `canonAuthHeadlineFuels`. -/
abbrev canonAuCpaTrans (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
    TwoStageRAMTransducer :=
  (authPqMFRedsOf S b hw n (canonAuthHeadlineFuels S b n)).cpa

/-- Conjoined short-answer + `auCpaAns` predicate on `auCpaJ w hw`: satisfiable across all 19
`AuthPTag`s (`auCpaTightCapG` on `.spqrInitSend` gives `pqMsg ≤ 33,334`B so `ad < 180,000`B). -/
abbrev auCpaShortAns (w : ℕ) (hw : 0 < w) : AnsPred (auCpaJ w hw) :=
  letI := (auCpaWS w hw).domCodec
  letI := (auCpaWS w hw).pairCodec
  fun g x y =>
    ShortAnsAt (wireSpec (auCpaJ w hw)) (pqPrimAnsBudget ∘ (auCpaWS w hw).wireIso.toQ) ⟨g, x⟩ y ∧
      auCpaAns w hw g x y

/-- **Per-phase `PhaseOKG` + `Reach` bundle on `canonAuCpaTrans` (`…_of_19`)**: identical to
`Arm2PhaseFacts` on `canonAuCpaR2`, EXCEPT keeping `(authGame S).decR t p.1 = (authCodec S).rdec t q.1`
in `res` and `post` (which `#19`'s `CompiledSim2Q` / `natRes_phaseOKG_and_touched_at` /
`natPost_phaseOKG_and_touched_at` prove directly) and omitting `cpaChOK n` from `reachCD` (proved
unconditionally here via `PqCanonAuthCpaHoles.cpa_chCD`). -/
structure AuCpaPhaseFacts_of_19 (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) where
  Inv₁ : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs →
    (canonAuCpaR2 S b w (hw0Of64 hw)).σ.denote → Prop
  Reach₁ : ℕ → (Fin 2 → ℕ) → (canonAuCpaR2 S b w (hw0Of64 hw)).σ.denote → Prop
  InvD : Bool → RAMSnapshot numRegs → (canonAuCpaR2 S b w (hw0Of64 hw)).σ.denote → Prop
  ReachD : Bool → (canonAuCpaR2 S b w (hw0Of64 hw)).σ.denote → Prop
  InvP : (Fin 2 → ℕ) → AuthQuery S → RAMSnapshot numRegs →
    (canonAuCpaR2 S b w (hw0Of64 hw)).π.denote →
    (canonAuCpaR2 S b w (hw0Of64 hw)).σ.denote → Prop
  ReachP : (Fin 2 → ℕ) → AuthQuery S →
    (canonAuCpaR2 S b w (hw0Of64 hw)).π.denote →
    (canonAuCpaR2 S b w (hw0Of64 hw)).σ.denote → Prop
  Inv₂ : Option Bytes → ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs →
    (canonAuCpaR2 S b w (hw0Of64 hw)).σ.denote → Prop
  Reach₂ : Option Bytes → ℕ → (Fin 2 → ℕ) →
    (canonAuCpaR2 S b w (hw0Of64 hw)).σ.denote → Prop
  init :
    letI := (auCpaWS w (hw0Of64 hw)).domCodec
    letI := (auCpaWS w (hw0Of64 hw)).pairCodec
    ∀ x : Unit, ((cpaWire (authGame S)).cIn₁.encode x).length ≤ authNIO n →
      PhaseOKG w RAMMacros.none sEnc (auCpaAns w (hw0Of64 hw))
        (canonAuCpaTrans S b hw n).initP (canonAuCpaTrans S b hw n).tInit
        (RAMSnapshot.empty numRegs) ((cpaWire (authGame S)).cIn₁.encode x)
        (canonAuCpaR2 S b w (hw0Of64 hw)).init (.cons x .nil) id
        (fun p q => Inv₁ b.q_total (authKindCounts b) p.2 q.2)
  reachInit :
    ∀ x : Unit, ((cpaWire (authGame S)).cIn₁.encode x).length ≤ authNIO n →
      ∀ v ∈ gsupp (auCpaJ w (hw0Of64 hw)) (auCpaShortAns w (hw0Of64 hw))
        (wireEval (canonAuCpaR2 S b w (hw0Of64 hw)).init (.cons x .nil)),
        Reach₁ b.q_total (authKindCounts b) v.2
  cd :
    letI := (auCpaWS w (hw0Of64 hw)).domCodec
    letI := (auCpaWS w (hw0Of64 hw)).pairCodec
    ∀ k rem snap s, Inv₁ k rem snap s → Reach₁ k rem s → ∀ c : Bool,
      ((cpaWire (authGame S)).cAOut.encode c).length ≤ n →
      PhaseOKG w RAMMacros.none sEnc (auCpaAns w (hw0Of64 hw))
        (canonAuCpaTrans S b hw n).chDoneP (canonAuCpaTrans S b hw n).tCD
        snap ((cpaWire (authGame S)).cAOut.encode c)
        (canonAuCpaR2 S b w (hw0Of64 hw)).chDone (.cons s (.cons c .nil)) id
        (fun p c' => (cpaWire (authGame S)).cCh.decodeOut p.1 = c' ∧ InvD c p.2 s)
  reachCD :
    ∀ k rem s (c : Bool), ((cpaWire (authGame S)).cAOut.encode c).length ≤ n →
      Reach₁ k rem s →
      ∀ v ∈ gsupp (auCpaJ w (hw0Of64 hw)) (auCpaShortAns w (hw0Of64 hw))
        (wireEval (canonAuCpaR2 S b w (hw0Of64 hw)).chDone (.cons s (.cons c .nil))),
        ReachD c s
  done :
    letI := (auCpaWS w (hw0Of64 hw)).domCodec
    letI := (auCpaWS w (hw0Of64 hw)).pairCodec
    ∀ c snap s, InvD c snap s → ReachD c s → ∀ x₂ : Option Bytes,
      ((cpaWire (authGame S)).cIn₂.encode x₂).length ≤ authNIO n →
      PhaseOKG w RAMMacros.none sEnc (auCpaAns w (hw0Of64 hw))
        (canonAuCpaTrans S b hw n).finishP (canonAuCpaTrans S b hw n).tFin
        snap ((cpaWire (authGame S)).cAOut.encode c ++ (cpaWire (authGame S)).cIn₂.encode x₂)
        (canonAuCpaR2 S b w (hw0Of64 hw)).finish (.cons s (.cons c (.cons x₂ .nil))) id
        (fun _ _ => True)
  pre :
    letI := (auCpaWS w (hw0Of64 hw)).domCodec
    letI := (auCpaWS w (hw0Of64 hw)).pairCodec
    ∀ k rem snap s (t : AuthQuery S) (kk : Fin 2), (authGame S).kind t = kk.val →
      0 < rem kk → ((authGame S).encQ t).length ≤ n →
      Inv₁ (k + 1) rem snap s → Reach₁ (k + 1) rem s →
      PhaseOKG w RAMMacros.none sEnc (auCpaAns w (hw0Of64 hw))
        (canonAuCpaTrans S b hw n).handlePreP
        (stepFuel w (canonAuCpaTrans S b hw n).tPre (canonAuCpaTrans S b hw n).tPreK (authGame S) t)
        snap ((authGame S).encQ t)
        (canonAuCpaR2 S b w (hw0Of64 hw)).handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)) id
        (PreRel (canonAuCpaR2 S b w (hw0Of64 hw)) t (authGame S) (cpaWire (authGame S)).cCh
          (Inv₁ k (Function.update rem kk (rem kk - 1)))
          (InvP (Function.update rem kk (rem kk - 1)) t))
  reachPre :
    ∀ k rem s (t : AuthQuery S) (kk : Fin 2), (authGame S).kind t = kk.val →
      0 < rem kk → ((authGame S).encQ t).length ≤ n → Reach₁ (k + 1) rem s →
      ∀ v ∈ gsupp (auCpaJ w (hw0Of64 hw)) (auCpaShortAns w (hw0Of64 hw))
        (wireEval (canonAuCpaR2 S b w (hw0Of64 hw)).handlePre
          (.cons s (.cons ((authCodec S).qenc t) .nil))),
        match v with
        | .inl (_, s') => Reach₁ k (Function.update rem kk (rem kk - 1)) s'
        | .inr (c, pv, s') =>
            cpaChOK n c ∧ ReachP (Function.update rem kk (rem kk - 1)) t pv s'
  res :
    letI := (auCpaWS w (hw0Of64 hw)).domCodec
    letI := (auCpaWS w (hw0Of64 hw)).pairCodec
    ∀ rem t snap pv s, InvP rem t snap pv s → ReachP rem t pv s → ∀ x₂ : Option Bytes,
      ((cpaWire (authGame S)).cIn₂.encode x₂).length ≤ authNIO n →
      PhaseOKG w RAMMacros.none sEnc (auCpaAns w (hw0Of64 hw))
        (canonAuCpaTrans S b hw n).resumeP (canonAuCpaTrans S b hw n).tRes
        snap ((cpaWire (authGame S)).cIn₂.encode x₂)
        (canonAuCpaR2 S b w (hw0Of64 hw)).resume (.cons s (.cons pv (.cons x₂ .nil))) id
        (fun p q =>
          (authGame S).decR t p.1 = (authCodec S).rdec t q.1 ∧
            Inv₂ x₂ b.q_total rem p.2 q.2)
  reachRes :
    ∀ rem t pv s, ReachP rem t pv s → ∀ x₂ : Option Bytes,
      ((cpaWire (authGame S)).cIn₂.encode x₂).length ≤ authNIO n →
      ∀ v ∈ gsupp (auCpaJ w (hw0Of64 hw)) (auCpaShortAns w (hw0Of64 hw))
        (wireEval (canonAuCpaR2 S b w (hw0Of64 hw)).resume
          (.cons s (.cons pv (.cons x₂ .nil)))),
        Reach₂ x₂ b.q_total rem v.2
  postFin :
    letI := (auCpaWS w (hw0Of64 hw)).domCodec
    letI := (auCpaWS w (hw0Of64 hw)).pairCodec
    ∀ x₂ k rem snap s, Inv₂ x₂ k rem snap s → Reach₂ x₂ k rem s → ∀ c : Bool,
      ((cpaWire (authGame S)).cAOut.encode c).length ≤ n →
      PhaseOKG w RAMMacros.none sEnc (auCpaAns w (hw0Of64 hw))
        (canonAuCpaTrans S b hw n).finishP (canonAuCpaTrans S b hw n).tFin
        snap ((cpaWire (authGame S)).cAOut.encode c ++ (cpaWire (authGame S)).cIn₂.encode x₂)
        (canonAuCpaR2 S b w (hw0Of64 hw)).finish (.cons s (.cons c (.cons x₂ .nil))) id
        (fun _ _ => True)
  post :
    letI := (auCpaWS w (hw0Of64 hw)).domCodec
    letI := (auCpaWS w (hw0Of64 hw)).pairCodec
    ∀ x₂ k rem snap s (t : AuthQuery S) (kk : Fin 2), (authGame S).kind t = kk.val →
      0 < rem kk → ((authGame S).encQ t).length ≤ n →
      Inv₂ x₂ (k + 1) rem snap s → Reach₂ x₂ (k + 1) rem s →
      PhaseOKG w RAMMacros.none sEnc (auCpaAns w (hw0Of64 hw))
        (canonAuCpaTrans S b hw n).handlePostP
        (stepFuel w (canonAuCpaTrans S b hw n).tPost (canonAuCpaTrans S b hw n).tPostK
          (authGame S) t)
        snap ((authGame S).encQ t)
        (canonAuCpaR2 S b w (hw0Of64 hw)).handlePost (.cons s (.cons ((authCodec S).qenc t) .nil)) id
        (fun p q =>
          (authGame S).decR t p.1 = (authCodec S).rdec t q.1 ∧
            Inv₂ x₂ k (Function.update rem kk (rem kk - 1)) p.2 q.2)
  reachPost :
    ∀ x₂ k rem s (t : AuthQuery S) (kk : Fin 2), (authGame S).kind t = kk.val →
      0 < rem kk → ((authGame S).encQ t).length ≤ n → Reach₂ x₂ (k + 1) rem s →
      ∀ v ∈ gsupp (auCpaJ w (hw0Of64 hw)) (auCpaShortAns w (hw0Of64 hw))
        (wireEval (canonAuCpaR2 S b w (hw0Of64 hw)).handlePost
          (.cons s (.cons ((authCodec S).qenc t) .nil))),
        Reach₂ x₂ k (Function.update rem kk (rem kk - 1)) v.2

/-- Run-side output predicate of the compiled `handlePre` phase on `cpaWire (authGame S)`:
either a tagged decodable challenge (`true :: chBits`) or a canonical re-encodable `Auth` response
(`false :: respBits`). -/
@[expose] def AuCpaPreOut (S : Setup) (t : AuthQuery S) : List Bool → Prop
  | true :: chBits => ∃ c tail, (cpaWire (authGame S)).cCh.decode chBits = some (c, tail)
  | false :: respBits => respBits = BitCodec.encode ((authGame S).decR t respBits)
  | [] => False

/-- **Complete `#19` simulation-core input bundle for `#9` (`AuCpaSimCores_of_19`)**:
packs `AuCpaPhaseFacts_of_19`, `< canonSpace` touched + output-format facts from
`PqCanonTouchedAt.nat{Init,CD,Fin2,Pre,Res,Post}_phaseOKG_and_touched_at`, and the two online
(`kk = 0`) `compQFit (auCpaShortAns w hw0) AuCpaShortDom0` facts (`qPre`, `qPost`). -/
structure AuCpaSimCores_of_19 (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) where
  phases : AuCpaPhaseFacts_of_19 S b hw n
  tchInit :
    letI := (auCpaWS w (hw0Of64 hw)).domCodec
    letI := (auCpaWS w (hw0Of64 hw)).pairCodec
    let Rcpa := canonAuCpaTrans S b hw n
    let Sp := canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)
    ∀ x : Unit, ((cpaWire (authGame S)).cIn₁.encode x).length ≤ authNIO n →
      ∀ {out : List Bool} {c : RAMCfg numRegs},
        some (out, c) ∈ supportWhere (wireAnsPred (I := auCpaJ w (hw0Of64 hw)) (auCpaAns w (hw0Of64 hw)))
          (ramRunPhase (spec := wireSpec (auCpaJ w (hw0Of64 hw))) w RAMMacros.none
            Rcpa.initP Rcpa.tInit (RAMSnapshot.empty numRegs)
            ((cpaWire (authGame S)).cIn₁.encode x)) →
        ∀ a ∈ c.touched, a < Sp
  tchCD :
    letI := (auCpaWS w (hw0Of64 hw)).domCodec
    letI := (auCpaWS w (hw0Of64 hw)).pairCodec
    let Rcpa := canonAuCpaTrans S b hw n
    let Sp := canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)
    ∀ k rem snap s, phases.Inv₁ k rem snap s → phases.Reach₁ k rem s →
      (∀ a ∈ snap.touched, a < Sp) → ∀ c₀ : Bool,
      ((cpaWire (authGame S)).cAOut.encode c₀).length ≤ n →
      ∀ {out : List Bool} {c : RAMCfg numRegs},
        some (out, c) ∈ supportWhere (wireAnsPred (I := auCpaJ w (hw0Of64 hw)) (auCpaAns w (hw0Of64 hw)))
          (ramRunPhase (spec := wireSpec (auCpaJ w (hw0Of64 hw))) w RAMMacros.none
            Rcpa.chDoneP Rcpa.tCD snap ((cpaWire (authGame S)).cAOut.encode c₀)) →
        (∀ a ∈ c.touched, a < Sp) ∧
          ∃ ch tail, (cpaWire (authGame S)).cCh.decode out = some (ch, tail)
  tchDone :
    letI := (auCpaWS w (hw0Of64 hw)).domCodec
    letI := (auCpaWS w (hw0Of64 hw)).pairCodec
    let Rcpa := canonAuCpaTrans S b hw n
    let Sp := canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)
    ∀ c₀ snap s, phases.InvD c₀ snap s → phases.ReachD c₀ s →
      (∀ a ∈ snap.touched, a < Sp) →
      ((cpaWire (authGame S)).cAOut.encode c₀).length ≤ n →
      ∀ x₂ : Option Bytes, ((cpaWire (authGame S)).cIn₂.encode x₂).length ≤ authNIO n →
      ∀ {out : List Bool} {c : RAMCfg numRegs},
        some (out, c) ∈ supportWhere (wireAnsPred (I := auCpaJ w (hw0Of64 hw)) (auCpaAns w (hw0Of64 hw)))
          (ramRunPhase (spec := wireSpec (auCpaJ w (hw0Of64 hw))) w RAMMacros.none
            Rcpa.finishP Rcpa.tFin snap
            ((cpaWire (authGame S)).cAOut.encode c₀ ++ (cpaWire (authGame S)).cIn₂.encode x₂)) →
        (∀ a ∈ c.touched, a < Sp) ∧
          ∃ o' tail, (cpaWire (authGame S)).cOut.decode out = some (o', tail)
  tchPre :
    letI := (auCpaWS w (hw0Of64 hw)).domCodec
    letI := (auCpaWS w (hw0Of64 hw)).pairCodec
    let Rcpa := canonAuCpaTrans S b hw n
    let Sp := canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)
    ∀ k rem snap s (t : AuthQuery S) (kk : Fin 2), (authGame S).kind t = kk.val →
      0 < rem kk → ((authGame S).encQ t).length ≤ n →
      phases.Inv₁ (k + 1) rem snap s → phases.Reach₁ (k + 1) rem s →
      (∀ a ∈ snap.touched, a < Sp) →
      ∀ {out : List Bool} {c : RAMCfg numRegs},
        some (out, c) ∈ supportWhere (wireAnsPred (I := auCpaJ w (hw0Of64 hw)) (auCpaAns w (hw0Of64 hw)))
          (ramRunPhase (spec := wireSpec (auCpaJ w (hw0Of64 hw))) w RAMMacros.none
            Rcpa.handlePreP (stepFuel w Rcpa.tPre Rcpa.tPreK (authGame S) t) snap
            ((authGame S).encQ t)) →
        (∀ a ∈ c.touched, a < Sp) ∧ AuCpaPreOut S t out
  tchRes :
    letI := (auCpaWS w (hw0Of64 hw)).domCodec
    letI := (auCpaWS w (hw0Of64 hw)).pairCodec
    let Rcpa := canonAuCpaTrans S b hw n
    let Sp := canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)
    ∀ rem t snap pv s, phases.InvP rem t snap pv s → phases.ReachP rem t pv s →
      (∀ a ∈ snap.touched, a < Sp) →
      ∀ x₂ : Option Bytes, ((cpaWire (authGame S)).cIn₂.encode x₂).length ≤ authNIO n →
      ∀ {out : List Bool} {c : RAMCfg numRegs},
        some (out, c) ∈ supportWhere (wireAnsPred (I := auCpaJ w (hw0Of64 hw)) (auCpaAns w (hw0Of64 hw)))
          (ramRunPhase (spec := wireSpec (auCpaJ w (hw0Of64 hw))) w RAMMacros.none
            Rcpa.resumeP Rcpa.tRes snap ((cpaWire (authGame S)).cIn₂.encode x₂)) →
        (∀ a ∈ c.touched, a < Sp) ∧ out = BitCodec.encode ((authGame S).decR t out)
  tchPostFin :
    letI := (auCpaWS w (hw0Of64 hw)).domCodec
    letI := (auCpaWS w (hw0Of64 hw)).pairCodec
    let Rcpa := canonAuCpaTrans S b hw n
    let Sp := canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)
    ∀ x₂ k rem snap s, phases.Inv₂ x₂ k rem snap s → phases.Reach₂ x₂ k rem s →
      (∀ a ∈ snap.touched, a < Sp) → ∀ c₀ : Bool,
      ((cpaWire (authGame S)).cAOut.encode c₀).length ≤ n →
      ∀ {out : List Bool} {c : RAMCfg numRegs},
        some (out, c) ∈ supportWhere (wireAnsPred (I := auCpaJ w (hw0Of64 hw)) (auCpaAns w (hw0Of64 hw)))
          (ramRunPhase (spec := wireSpec (auCpaJ w (hw0Of64 hw))) w RAMMacros.none
            Rcpa.finishP Rcpa.tFin snap
            ((cpaWire (authGame S)).cAOut.encode c₀ ++ (cpaWire (authGame S)).cIn₂.encode x₂)) →
        (∀ a ∈ c.touched, a < Sp) ∧
          ∃ o' tail, (cpaWire (authGame S)).cOut.decode out = some (o', tail)
  tchPost :
    letI := (auCpaWS w (hw0Of64 hw)).domCodec
    letI := (auCpaWS w (hw0Of64 hw)).pairCodec
    let Rcpa := canonAuCpaTrans S b hw n
    let Sp := canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)
    ∀ x₂ k rem snap s (t : AuthQuery S) (kk : Fin 2), (authGame S).kind t = kk.val →
      0 < rem kk → ((authGame S).encQ t).length ≤ n →
      phases.Inv₂ x₂ (k + 1) rem snap s → phases.Reach₂ x₂ (k + 1) rem s →
      (∀ a ∈ snap.touched, a < Sp) →
      ∀ {out : List Bool} {c : RAMCfg numRegs},
        some (out, c) ∈ supportWhere (wireAnsPred (I := auCpaJ w (hw0Of64 hw)) (auCpaAns w (hw0Of64 hw)))
          (ramRunPhase (spec := wireSpec (auCpaJ w (hw0Of64 hw))) w RAMMacros.none
            Rcpa.handlePostP (stepFuel w Rcpa.tPost Rcpa.tPostK (authGame S) t) snap
            ((authGame S).encQ t)) →
        (∀ a ∈ c.touched, a < Sp) ∧ out = BitCodec.encode ((authGame S).decR t out)
  qPre :
    ∀ k rem snap s (t : AuthQuery S), (authGame S).kind t = 0 →
      0 < rem 0 → ((authGame S).encQ t).length ≤ n →
      phases.Inv₁ (k + 1) rem snap s → phases.Reach₁ (k + 1) rem s →
      compQFit (I := auCpaJ w (hw0Of64 hw)) (auCpaShortAns w (hw0Of64 hw)) AuCpaShortDom0
        (canonAuCpaR2 S b w (hw0Of64 hw)).handlePre (.cons s (.cons ((authCodec S).qenc t) .nil))
  qPost :
    ∀ x₂ k rem snap s (t : AuthQuery S), (authGame S).kind t = 0 →
      0 < rem 0 → ((authGame S).encQ t).length ≤ n →
      phases.Inv₂ x₂ (k + 1) rem snap s → phases.Reach₂ x₂ (k + 1) rem s →
      compQFit (I := auCpaJ w (hw0Of64 hw)) (auCpaShortAns w (hw0Of64 hw)) AuCpaShortDom0
        (canonAuCpaR2 S b w (hw0Of64 hw)).handlePost (.cons s (.cons ((authCodec S).qenc t) .nil))

section ChainHonestProof

private theorem cpaWire_cAIn_decode (S : Setup) (bs : List Bool) :
    ∃ a tail, (cpaWire (authGame S)).cAIn.decode bs = some (a, tail) :=
  ⟨(), bs, rfl⟩

set_option linter.style.haveILetI false in
private theorem auCpa_honest_pred_sub_gsupp {w : ℕ} (hw : 0 < w)
    {α : Type} (oa : OracleComp (unifSpec + wireSpec (auCpaJ w hw)) α) :
    letI : BitCodec (wireSpec (auCpaJ w hw)).Domain := (auCpaWS w hw).domCodec
    letI : BitCodec (Σ g : (auCpaJ w hw).Tag, ((auCpaJ w hw).dom g).denote) := (auCpaWS w hw).domCodec
    letI : BitCodec (Σ q : (wireSpec (auCpaJ w hw)).Domain, (wireSpec (auCpaJ w hw)).Range q) :=
      (auCpaWS w hw).pairCodec
    letI : BitCodec (Σ q : (Σ g : (auCpaJ w hw).Tag, ((auCpaJ w hw).dom g).denote),
      (wireSpec (auCpaJ w hw)).Range q) := (auCpaWS w hw).pairCodec
    let e := (auCpaWS w hw).wireIso
    supportWhere (fun q y => ∃ a, PrimAnsHonest (e.toQ q) a ∧ e.ansBack q a = y) oa ⊆
      gsupp (auCpaJ w hw) HonestPrimAns oa := by
  letI : BitCodec (wireSpec (auCpaJ w hw)).Domain := (auCpaWS w hw).domCodec
  letI : BitCodec (Σ g : (auCpaJ w hw).Tag, ((auCpaJ w hw).dom g).denote) := (auCpaWS w hw).domCodec
  letI : BitCodec (Σ q : (wireSpec (auCpaJ w hw)).Domain, (wireSpec (auCpaJ w hw)).Range q) :=
    (auCpaWS w hw).pairCodec
  letI : BitCodec (Σ q : (Σ g : (auCpaJ w hw).Tag, ((auCpaJ w hw).dom g).denote),
    (wireSpec (auCpaJ w hw)).Range q) := (auCpaWS w hw).pairCodec
  intro e
  have hEq : (fun (q : (wireSpec (auCpaJ w hw)).Domain) y =>
      ∃ a, PrimAnsHonest (e.toQ q) a ∧ e.ansBack q a = y) =
      wireAnsPred (I := auCpaJ w hw) HonestPrimAns := by
    funext ⟨g, x⟩ y
    rfl
  rw [hEq]
  exact supportWhere_sub_gsupp (I₁ := auCpaJ w hw) HonestPrimAns oa

set_option linter.style.haveILetI false in
private theorem auCpa_short_sub_gsupp {w Q : ℕ} (hw : 0 < w)
    {α : Type} {oa : OracleComp (unifSpec + wireSpec (auCpaJ w hw)) α}
    (hGQ : GuardedQueriesWithin (auCpaJ w hw) (auCpaShortAns w hw) AuCpaShortDom0 (fun _ => 1) Q oa)
    {v : α}
    (hvW :
      letI := (auCpaWS w hw).domCodec
      letI := (auCpaWS w hw).pairCodec
      v ∈ supportWhere
        (ShortAnsAt (wireSpec (auCpaJ w hw)) (pqPrimAnsBudget ∘ (auCpaWS w hw).wireIso.toQ)) oa) :
    v ∈ gsupp (auCpaJ w hw) (auCpaShortAns w hw) oa := by
  letI : BitCodec (wireSpec (auCpaJ w hw)).Domain := (auCpaWS w hw).domCodec
  letI : BitCodec (Σ g : (auCpaJ w hw).Tag, ((auCpaJ w hw).dom g).denote) := (auCpaWS w hw).domCodec
  letI : BitCodec (Σ q : (wireSpec (auCpaJ w hw)).Domain, (wireSpec (auCpaJ w hw)).Range q) :=
    (auCpaWS w hw).pairCodec
  letI : BitCodec (Σ q : (Σ g : (auCpaJ w hw).Tag, ((auCpaJ w hw).dom g).denote),
    (wireSpec (auCpaJ w hw)).Range q) := (auCpaWS w hw).pairCodec
  have hPA := auCpa_shortAnsAt_to_auCpaAns w hw
  have hvA := supportWhere_sub_ans_of_guardedQueriesWithin (auCpaShortAns w hw) AuCpaShortDom0
    (fun _ => 1) hGQ
    (ShortAnsAt (wireSpec (auCpaJ w hw)) (pqPrimAnsBudget ∘ (auCpaWS w hw).wireIso.toQ))
    (fun g x y hq hp => ⟨hp, hPA g x y hq hp⟩) hvW
  exact supportWhere_sub_gsupp (I₁ := auCpaJ w hw) (auCpaShortAns w hw) oa hvA

set_option linter.style.haveILetI false in
private theorem auCpa_honest_sub_short_gsupp {w Q : ℕ} (hw : 0 < w)
    {α : Type} {oa : OracleComp (unifSpec + wireSpec (auCpaJ w hw)) α}
    (hGQ : GuardedQueriesWithin (auCpaJ w hw) (auCpaShortAns w hw) AuCpaShortDom0 (fun _ => 1) Q oa)
    {v : α}
    (hvW :
      letI := (auCpaWS w hw).domCodec
      letI := (auCpaWS w hw).pairCodec
      let e := (auCpaWS w hw).wireIso
      v ∈ supportWhere (fun q y => ∃ a, PrimAnsHonest (e.toQ q) a ∧ e.ansBack q a = y) oa) :
    v ∈ gsupp (auCpaJ w hw) (auCpaShortAns w hw) oa := by
  letI : BitCodec (wireSpec (auCpaJ w hw)).Domain := (auCpaWS w hw).domCodec
  letI : BitCodec (Σ g : (auCpaJ w hw).Tag, ((auCpaJ w hw).dom g).denote) := (auCpaWS w hw).domCodec
  letI : BitCodec (Σ q : (wireSpec (auCpaJ w hw)).Domain, (wireSpec (auCpaJ w hw)).Range q) :=
    (auCpaWS w hw).pairCodec
  letI : BitCodec (Σ q : (Σ g : (auCpaJ w hw).Tag, ((auCpaJ w hw).dom g).denote),
    (wireSpec (auCpaJ w hw)).Range q) := (auCpaWS w hw).pairCodec
  let e := (auCpaWS w hw).wireIso
  have hvS : v ∈ supportWhere
      (ShortAnsAt (wireSpec (auCpaJ w hw)) (pqPrimAnsBudget ∘ e.toQ)) oa :=
    supportWhere_mono
      (fun q _ ⟨a, ha, haEq⟩ =>
        haEq ▸ (shortAnsAt_wireIso_iff e pqPrimAnsBudget q a).mp (primAnsHonest_shortAnsAt _ a ha))
      oa hvW
  exact auCpa_short_sub_gsupp hw hGQ hvS

private theorem auCpa_hGQ_pre (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ)
    (C : AuCpaSimCores_of_19 S b hw n)
    (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
    (s : (canonAuCpaR2 S b w (hw0Of64 hw)).σ.denote) (t : AuthQuery S) (kk : Fin 2)
    (hk : (authGame S).kind t = kk.val) (hrem : 0 < rem kk) (hlen : ((authGame S).encQ t).length ≤ n)
    (hI : C.phases.Inv₁ (k + 1) rem snap s) (hR : C.phases.Reach₁ (k + 1) rem s) :
    GuardedQueriesWithin (auCpaJ w (hw0Of64 hw)) (auCpaShortAns w (hw0Of64 hw)) AuCpaShortDom0
      (fun _ => 1) (pqCanonQKind S b (b.q_ro + b.q_roRoot) kk)
      (wireEval (canonAuCpaR2 S b w (hw0Of64 hw)).handlePre
        (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  fin_cases kk
  · exact guardedQueriesWithin_of_compQFit_le (auCpaShortAns w (hw0Of64 hw)) AuCpaShortDom0 _ _
      (canonAuCpaR2_handlePre_queries_le S b (b.q_ro + b.q_roRoot) w (hw0Of64 hw))
      (C.qPre k rem snap s t hk hrem hlen hI hR)
  · exact canonAuCpaR2_handlePre_kind1_guarded S b w (hw0Of64 hw)
      (auCpaShortAns w (hw0Of64 hw)) AuCpaShortDom0 _ s t hk

private theorem auCpa_hGQ_post (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ)
    (C : AuCpaSimCores_of_19 S b hw n) (x₂ : Option Bytes)
    (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
    (s : (canonAuCpaR2 S b w (hw0Of64 hw)).σ.denote) (t : AuthQuery S) (kk : Fin 2)
    (hk : (authGame S).kind t = kk.val) (hrem : 0 < rem kk) (hlen : ((authGame S).encQ t).length ≤ n)
    (hI : C.phases.Inv₂ x₂ (k + 1) rem snap s) (hR : C.phases.Reach₂ x₂ (k + 1) rem s) :
    GuardedQueriesWithin (auCpaJ w (hw0Of64 hw)) (auCpaShortAns w (hw0Of64 hw)) AuCpaShortDom0
      (fun _ => 1) (pqCanonQKind S b (b.q_ro + b.q_roRoot) kk)
      (wireEval (canonAuCpaR2 S b w (hw0Of64 hw)).handlePost
        (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  fin_cases kk
  · exact guardedQueriesWithin_of_compQFit_le (auCpaShortAns w (hw0Of64 hw)) AuCpaShortDom0 _ _
      (canonAuCpaR2_handlePost_queries_le S b (b.q_ro + b.q_roRoot) w (hw0Of64 hw))
      (C.qPost x₂ k rem snap s t hk hrem hlen hI hR)
  · exact canonAuCpaR2_handlePost_kind1_guarded S b w (hw0Of64 hw)
      (auCpaShortAns w (hw0Of64 hw)) AuCpaShortDom0 _ s t hk

set_option linter.style.haveILetI false in
/-- **Per-budget 2-stage `Arm2ChainHonest` closer for `#9 PQ-AU-RES-cpa` (`…_of_19`)**:
combines `AuCpaSimCores_of_19` with `PqCanonAuthCpaHonest` (`cpaHonest_init`, `cpaHonest_chDone`,
`cpaHonest_pre`, `cpaHonest_res`, `cpaHonest_post`) and `AuthMkIntRes` bridges to discharge both
worst-case `chain_halts` and honest-run `honestResp` for arbitrary `n ≥ authWireMin` (zero
`n ≤ ramWireMax` assumption!). -/
theorem close_au_cpa_chainHonest_of_19 (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    {n : ℕ} (hn : authWireMin ≤ n) (C : AuCpaSimCores_of_19 S b hw n) :
    Arm2ChainHonest S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      UnitInHonest CpaIn₂Honest (cpaWire (authGame S)) (canonAuCpaTrans S b hw n) (cpaChOK n) := by
  let hw0 : 0 < w := hw0Of64 hw
  have hn9 : 9 ≤ n := le_trans (by unfold authWireMin; decide : 9 ≤ authWireMin) hn
  letI : BitCodec (wireSpec (auCpaJ w hw0)).Domain := (auCpaWS w hw0).domCodec
  letI : BitCodec (Σ g : (auCpaJ w hw0).Tag, ((auCpaJ w hw0).dom g).denote) :=
    (auCpaWS w hw0).domCodec
  letI : BitCodec (Σ q : (wireSpec (auCpaJ w hw0)).Domain, (wireSpec (auCpaJ w hw0)).Range q) :=
    (auCpaWS w hw0).pairCodec
  letI : BitCodec (Σ q : (Σ g : (auCpaJ w hw0).Tag, ((auCpaJ w hw0).dom g).denote),
    (wireSpec (auCpaJ w hw0)).Range q) := (auCpaWS w hw0).pairCodec
  let e := (auCpaWS w hw0).wireIso
  let q_off := b.q_ro + b.q_roRoot
  let nIO := authNIO n
  let Sp := canonSpace S b q_off nIO
  let Rcpa := canonAuCpaTrans S b hw n
  let P := C.phases
  have hPA := auCpa_shortAnsAt_to_auCpaAns w hw0
  -- 1. Worst-case `Arm2PhaseLeaves`
  let L : Arm2PhaseLeaves S b w n nIO q_off (authKindCounts b)
      (pqCanonQFix S b q_off) (pqCanonQFix S b q_off) (pqCanonQFix S b q_off)
      (pqCanonQFix S b q_off) (pqCanonQKind S b q_off) (pqCanonQKind S b q_off)
      (cpaWire (authGame S)) Rcpa (cpaChOK n) :=
    { Good₁ := fun k rem snap =>
        (∀ a ∈ snap.touched, a < Sp) ∧ ∃ s, P.Inv₁ k rem snap s ∧ P.Reach₁ k rem s
      Done := fun c snap =>
        (∀ a ∈ snap.touched, a < Sp) ∧ ((cpaWire (authGame S)).cAOut.encode c).length ≤ n ∧
          ∃ s, P.InvD c snap s ∧ P.ReachD c s
      Paused := fun rem t snap =>
        (∀ a ∈ snap.touched, a < Sp) ∧ ∃ pv s, P.InvP rem t snap pv s ∧ P.ReachP rem t pv s
      Good₂ := fun x₂ k rem snap =>
        (∀ a ∈ snap.touched, a < Sp) ∧ ∃ s, P.Inv₂ x₂ k rem snap s ∧ P.Reach₂ x₂ k rem s
      init := fun x₁ hx₁ =>
        let hGQ := canonAuCpaR2_init_guarded S b q_off w hw0 (auCpaShortAns w hw0) x₁
        ramPhaseHaltsAt_of_phaseOKG_short_wireIso e w RAMMacros.none sEnc (auCpaAns w hw0)
          AuCpaShortDom0 Rcpa.initP Rcpa.tInit (pqCanonQFix S b q_off) Sp pqPrimAnsBudget
          (RAMSnapshot.empty numRegs) ((cpaWire (authGame S)).cIn₁.encode x₁)
          (canonAuCpaR2 S b w hw0).init (.cons x₁ .nil) id _ _
          (P.init x₁ hx₁) hPA hGQ
          (C.tchInit x₁ hx₁)
          (fun out _ v ht hvW _ hrel =>
            ⟨ht, cpaWire_cAIn_decode S out, ht, v.2, hrel,
              P.reachInit x₁ hx₁ v (auCpa_short_sub_gsupp hw0 hGQ hvW)⟩)
      chDone := fun k rem snap ⟨hT, s, hI, hR⟩ c hc =>
        let hGQ := canonAuCpaR2_chDone_guarded S b q_off w hw0 (auCpaShortAns w hw0) s c
        ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out e w RAMMacros.none sEnc (auCpaAns w hw0)
          AuCpaShortDom0 Rcpa.chDoneP Rcpa.tCD (pqCanonQFix S b q_off) Sp pqPrimAnsBudget
          snap ((cpaWire (authGame S)).cAOut.encode c)
          (canonAuCpaR2 S b w hw0).chDone (.cons s (.cons c .nil)) id _
          (fun out => ∃ ch tail, (cpaWire (authGame S)).cCh.decode out = some (ch, tail)) _
          (P.cd k rem snap s hI hR c hc) hPA hGQ
          (C.tchCD k rem snap s hI hR hT c hc)
          (fun out _ v ht ⟨ch, tail, hdec⟩ hvW hvg ⟨hdOut, hID⟩ => by
            have hEq : ch = v := by
              have h0 : (cpaWire (authGame S)).cCh.decodeOut out = ch := by
                simp only [_root_.MainSecurity.WireCodec.decodeOut, hdec]
              exact h0.symm.trans hdOut
            subst hEq
            exact ⟨ht, ⟨ch, tail, hdec, cpa_chCD S b hw0 (auCpaAns w hw0) hn9 s c ch hvg⟩,
              ht, hc, s, hID,
              P.reachCD k rem s c hc hR ch (auCpa_short_sub_gsupp hw0 hGQ hvW)⟩)
      done := fun c snap ⟨hT, hc, s, hI, hR⟩ x₂ hx₂ =>
        ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out e w RAMMacros.none sEnc (auCpaAns w hw0)
          AuCpaShortDom0 Rcpa.finishP Rcpa.tFin (pqCanonQFix S b q_off) Sp pqPrimAnsBudget
          snap ((cpaWire (authGame S)).cAOut.encode c ++ (cpaWire (authGame S)).cIn₂.encode x₂)
          (canonAuCpaR2 S b w hw0).finish (.cons s (.cons c (.cons x₂ .nil))) id _
          (fun out => ∃ o' tail, (cpaWire (authGame S)).cOut.decode out = some (o', tail)) _
          (P.done c snap s hI hR x₂ hx₂) hPA
          (canonAuCpaR2_finish_guarded S b q_off w hw0 (auCpaShortAns w hw0) s c x₂)
          (C.tchDone c snap s hI hR hT hc x₂ hx₂)
          (fun _ _ _ ht hx _ _ _ => ⟨ht, hx⟩)
      pre := fun k rem snap ⟨hT, s, hI, hR⟩ t kk hk hrem hlen =>
        let hGQ := auCpa_hGQ_pre S b hw n C k rem snap s t kk hk hrem hlen hI hR
        ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out e w RAMMacros.none sEnc (auCpaAns w hw0)
          AuCpaShortDom0 Rcpa.handlePreP (stepFuel w Rcpa.tPre Rcpa.tPreK (authGame S) t)
          (pqCanonQKind S b q_off kk) Sp pqPrimAnsBudget
          snap ((authGame S).encQ t)
          (canonAuCpaR2 S b w hw0).handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)) id _
          (AuCpaPreOut S t) _
          (P.pre k rem snap s t kk hk hrem hlen hI hR) hPA hGQ
          (C.tchPre k rem snap s t kk hk hrem hlen hI hR hT)
          (fun out _ v ht hx hvW _ hrel => by
            refine ⟨ht, ?_⟩
            have hR' := P.reachPre k rem s t kk hk hrem hlen hR v
              (auCpa_short_sub_gsupp hw0 hGQ hvW)
            rcases v with ⟨_, s₁⟩ | ⟨ch0, pv, s₁⟩
            · obtain ⟨resp, hout, _, hI₁⟩ := hrel
              have hout' : out = false :: resp := hout
              subst hout'
              exact ⟨hx, ht, s₁, hI₁, hR'⟩
            · obtain ⟨chBits, hout, hdOut, hIP⟩ := hrel
              have hout' : out = true :: chBits := hout
              subst hout'
              obtain ⟨ch, tail, hdec⟩ := hx
              have hEq : ch = ch0 := by
                have h0 : (cpaWire (authGame S)).cCh.decodeOut chBits = ch := by
                  simp only [_root_.MainSecurity.WireCodec.decodeOut, hdec]
                exact h0.symm.trans hdOut
              subst hEq
              exact ⟨⟨ch, tail, hdec, hR'.1⟩, ht, pv, s₁, hIP, hR'.2⟩)
      res := fun rem t snap ⟨hT, pv, s, hI, hR⟩ x₂ hx₂ =>
        let hGQ := canonAuCpaR2_resume_guarded S b q_off w hw0 (auCpaShortAns w hw0) s pv x₂
        ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out e w RAMMacros.none sEnc (auCpaAns w hw0)
          AuCpaShortDom0 Rcpa.resumeP Rcpa.tRes (pqCanonQFix S b q_off) Sp pqPrimAnsBudget
          snap ((cpaWire (authGame S)).cIn₂.encode x₂)
          (canonAuCpaR2 S b w hw0).resume (.cons s (.cons pv (.cons x₂ .nil))) id _
          (fun out => out = BitCodec.encode ((authGame S).decR t out)) _
          (P.res rem t snap pv s hI hR x₂ hx₂) hPA hGQ
          (C.tchRes rem t snap pv s hI hR hT x₂ hx₂)
          (fun _ _ v ht hx hvW _ ⟨_, hI₂⟩ =>
            ⟨ht, hx, ht, v.2, hI₂,
              P.reachRes rem t pv s hR x₂ hx₂ v (auCpa_short_sub_gsupp hw0 hGQ hvW)⟩)
      postFin := fun x₂ k rem snap ⟨hT, s, hI, hR⟩ c hc =>
        ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out e w RAMMacros.none sEnc (auCpaAns w hw0)
          AuCpaShortDom0 Rcpa.finishP Rcpa.tFin (pqCanonQFix S b q_off) Sp pqPrimAnsBudget
          snap ((cpaWire (authGame S)).cAOut.encode c ++ (cpaWire (authGame S)).cIn₂.encode x₂)
          (canonAuCpaR2 S b w hw0).finish (.cons s (.cons c (.cons x₂ .nil))) id _
          (fun out => ∃ o' tail, (cpaWire (authGame S)).cOut.decode out = some (o', tail)) _
          (P.postFin x₂ k rem snap s hI hR c hc) hPA
          (canonAuCpaR2_finish_guarded S b q_off w hw0 (auCpaShortAns w hw0) s c x₂)
          (C.tchPostFin x₂ k rem snap s hI hR hT c hc)
          (fun _ _ _ ht hx _ _ _ => ⟨ht, hx⟩)
      postStep := fun x₂ k rem snap ⟨hT, s, hI, hR⟩ t kk hk hrem hlen =>
        let hGQ := auCpa_hGQ_post S b hw n C x₂ k rem snap s t kk hk hrem hlen hI hR
        ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out e w RAMMacros.none sEnc (auCpaAns w hw0)
          AuCpaShortDom0 Rcpa.handlePostP (stepFuel w Rcpa.tPost Rcpa.tPostK (authGame S) t)
          (pqCanonQKind S b q_off kk) Sp pqPrimAnsBudget
          snap ((authGame S).encQ t)
          (canonAuCpaR2 S b w hw0).handlePost (.cons s (.cons ((authCodec S).qenc t) .nil)) id _
          (fun out => out = BitCodec.encode ((authGame S).decR t out)) _
          (P.post x₂ k rem snap s t kk hk hrem hlen hI hR) hPA hGQ
          (C.tchPost x₂ k rem snap s t kk hk hrem hlen hI hR hT)
          (fun _ _ v ht hx hvW _ ⟨_, hI'⟩ =>
            ⟨ht, hx, ht, v.2, hI',
              P.reachPost x₂ k rem s t kk hk hrem hlen hR v
                (auCpa_short_sub_gsupp hw0 hGQ hvW)⟩) }
  -- 2. Honest-run `Arm2HonestLeaves`
  let LH : Arm2HonestLeaves b w n (authKindCounts b) UnitInHonest CpaIn₂Honest
      (cpaWire (authGame S)) Rcpa (cpaChOK n) :=
    { H₁ := fun k rem snap =>
        (∀ a ∈ snap.touched, a < Sp) ∧
          ∃ s, P.Inv₁ k rem snap s ∧ P.Reach₁ k rem s ∧ @CpaHonestStTop S b w hw0 s
      HP := fun rem ch t snap =>
        (∀ a ∈ snap.touched, a < Sp) ∧ ((authGame S).encQ t).length ≤ n ∧ cpaChOK n ch ∧
          ∃ pv s, P.InvP rem t snap pv s ∧ P.ReachP rem t pv s ∧
            @CpaHonestPauseTop S b w hw0 t ch pv s
      H₂ := fun k rem snap =>
        (∀ a ∈ snap.touched, a < Sp) ∧
          ∃ x₂ : Option Bytes, ((cpaWire (authGame S)).cIn₂.encode x₂).length ≤ nIO ∧
            ∃ s, P.Inv₂ x₂ k rem snap s ∧ P.Reach₂ x₂ k rem s ∧ @CpaHonestStTop S b w hw0 s
      init := fun x₁ _ p₀ hp₀ => by
        have hx₁ := unitInHonest_cpa_encode_le_authNIO (S := S) n x₁
        have hGQ := canonAuCpaR2_init_guarded S b q_off w hw0 (auCpaShortAns w hw0) x₁
        have hT₀ : ∀ a ∈ p₀.2.touched, a < Sp :=
          (evalRAMPhase_honest_of_haltsAt w RAMMacros.none Rcpa.initP Rcpa.tInit
            (pqCanonQFix S b q_off) Sp pqPrimAnsBudget _ _ PrimAnsHonest primAnsHonest_shortAnsAt
            _ (L.init x₁ hx₁) p₀ hp₀).1
        refine ⟨hT₀, ?_⟩
        exact evalRAMPhase_honest_of_phaseOKG_short_wireIso e w RAMMacros.none sEnc
          (auCpaAns w hw0) AuCpaShortDom0 Rcpa.initP Rcpa.tInit (pqCanonQFix S b q_off)
          pqPrimAnsBudget PrimAnsHonest (RAMSnapshot.empty numRegs)
          ((cpaWire (authGame S)).cIn₁.encode x₁)
          (canonAuCpaR2 S b w hw0).init (.cons x₁ .nil) id _
          (fun _ => True)
          (fun _ s₀ => ∃ s, P.Inv₁ b.q_total (authKindCounts b) s₀ s ∧
            P.Reach₁ b.q_total (authKindCounts b) s ∧ @CpaHonestStTop S b w hw0 s)
          (P.init x₁ hx₁) primAnsHonest_shortAnsAt hPA hGQ
          (fun _ => trivial)
          (fun _ _ v _ hvW _ hrel =>
            ⟨v.2, hrel, P.reachInit x₁ hx₁ v (auCpa_honest_sub_short_gsupp hw0 hGQ hvW),
              cpaHonest_init hw0 x₁ v (auCpa_honest_pred_sub_gsupp hw0 _ hvW)⟩)
          p₀ hp₀
      chDone := fun k rem snap ⟨_, s, hI, hR, _⟩ c hc p hp =>
        evalRAMPhase_honest_of_phaseOKG_short_wireIso e w RAMMacros.none sEnc
          (auCpaAns w hw0) AuCpaShortDom0 Rcpa.chDoneP Rcpa.tCD (pqCanonQFix S b q_off)
          pqPrimAnsBudget PrimAnsHonest snap ((cpaWire (authGame S)).cAOut.encode c)
          (canonAuCpaR2 S b w hw0).chDone (.cons s (.cons c .nil)) id _
          (fun _ => True)
          (fun out _ => cpaChOK n ((cpaWire (authGame S)).cCh.decodeOut out))
          (P.cd k rem snap s hI hR c hc) primAnsHonest_shortAnsAt hPA
          (canonAuCpaR2_chDone_guarded S b q_off w hw0 (auCpaShortAns w hw0) s c)
          (fun _ => trivial)
          (fun _ _ v _ hvW _ ⟨hdOut, _⟩ =>
            hdOut.symm ▸ cpaHonest_chDone hw0 hn s c v (auCpa_honest_pred_sub_gsupp hw0 _ hvW))
          p hp
      pre := fun k rem snap ⟨hT, s, hI, hR, hHonSt⟩ t kk hk hrem hlen p hp => by
        have hGQ := auCpa_hGQ_pre S b hw n C k rem snap s t kk hk hrem hlen hI hR
        have hTp : ∀ a ∈ p.2.touched, a < Sp :=
          (evalRAMPhase_honest_of_haltsAt w RAMMacros.none Rcpa.handlePreP
            (stepFuel w Rcpa.tPre Rcpa.tPreK (authGame S) t) (pqCanonQKind S b q_off kk) Sp
            pqPrimAnsBudget _ _ PrimAnsHonest primAnsHonest_shortAnsAt _
            (L.pre k rem snap ⟨hT, s, hI, hR⟩ t kk hk hrem hlen) p hp).1
        have hCore :
            match p.1 with
            | true :: chBits =>
                cpaChOK n ((cpaWire (authGame S)).cCh.decodeOut chBits) ∧
                ((authGame S).encQ t).length ≤ n ∧
                cpaChOK n ((cpaWire (authGame S)).cCh.decodeOut chBits) ∧
                ∃ pv s₁, P.InvP (Function.update rem kk (rem kk - 1)) t p.2 pv s₁ ∧
                  P.ReachP (Function.update rem kk (rem kk - 1)) t pv s₁ ∧
                  @CpaHonestPauseTop S b w hw0 t ((cpaWire (authGame S)).cCh.decodeOut chBits) pv s₁
            | false :: respBits =>
                respBits = BitCodec.encode ((authGame S).decR t respBits) ∧ respBits.length ≤ n ∧
                ∃ s₁, P.Inv₁ k (Function.update rem kk (rem kk - 1)) p.2 s₁ ∧
                  P.Reach₁ k (Function.update rem kk (rem kk - 1)) s₁ ∧
                  @CpaHonestStTop S b w hw0 s₁
            | [] => False :=
          evalRAMPhase_honest_of_phaseOKG_short_wireIso e w RAMMacros.none sEnc
            (auCpaAns w hw0) AuCpaShortDom0 Rcpa.handlePreP
            (stepFuel w Rcpa.tPre Rcpa.tPreK (authGame S) t) (pqCanonQKind S b q_off kk)
            pqPrimAnsBudget PrimAnsHonest snap ((authGame S).encQ t)
            (canonAuCpaR2 S b w hw0).handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)) id _
            (AuCpaPreOut S t)
            (fun out s' =>
              match out with
              | true :: chBits =>
                  cpaChOK n ((cpaWire (authGame S)).cCh.decodeOut chBits) ∧
                  ((authGame S).encQ t).length ≤ n ∧
                  cpaChOK n ((cpaWire (authGame S)).cCh.decodeOut chBits) ∧
                  ∃ pv s₁, P.InvP (Function.update rem kk (rem kk - 1)) t s' pv s₁ ∧
                    P.ReachP (Function.update rem kk (rem kk - 1)) t pv s₁ ∧
                    @CpaHonestPauseTop S b w hw0 t ((cpaWire (authGame S)).cCh.decodeOut chBits) pv s₁
              | false :: respBits =>
                  respBits = BitCodec.encode ((authGame S).decR t respBits) ∧ respBits.length ≤ n ∧
                  ∃ s₁, P.Inv₁ k (Function.update rem kk (rem kk - 1)) s' s₁ ∧
                    P.Reach₁ k (Function.update rem kk (rem kk - 1)) s₁ ∧
                    @CpaHonestStTop S b w hw0 s₁
              | [] => False)
            (P.pre k rem snap s t kk hk hrem hlen hI hR) primAnsHonest_shortAnsAt hPA hGQ
            (fun ho => (C.tchPre k rem snap s t kk hk hrem hlen hI hR hT ho).2)
            (fun out _ v hx hvW _ hrel => by
              have hHon := cpaHonest_pre hw0 hn s t hlen hHonSt v
                (auCpa_honest_pred_sub_gsupp hw0 _ hvW)
              have hR' := P.reachPre k rem s t kk hk hrem hlen hR v
                (auCpa_honest_sub_short_gsupp hw0 hGQ hvW)
              rcases v with ⟨r, s₁⟩ | ⟨ch0, pv, s₁⟩
              · obtain ⟨resp, hout, hdec, hI₁⟩ := hrel
                have hout' : out = false :: resp := hout
                subst hout'
                have hhx : resp = BitCodec.encode ((authGame S).decR t resp) := hx
                have hlenR : resp.length ≤ n := by
                  rw [hhx, hdec]
                  exact hHon.1
                exact ⟨hhx, hlenR, s₁, hI₁, hR', hHon.2⟩
              · obtain ⟨chBits, hout, hdOut, hIP⟩ := hrel
                have hout' : out = true :: chBits := hout
                subst hout'
                dsimp only
                rw [hdOut]
                exact ⟨hHon.1, hlen, hHon.1, pv, s₁, hIP, hR'.2, hHon.2⟩)
            p hp
        rcases hp1 : p.1 with _ | ⟨b0, rest⟩
        · rw [hp1] at hCore; exact hCore
        · cases b0
          · rw [hp1] at hCore
            exact ⟨hCore.1, hCore.2.1, hTp, hCore.2.2⟩
          · rw [hp1] at hCore
            exact ⟨hCore.1, hTp, hCore.2⟩
      res := fun rem ch t snap ⟨hT, hlen, hch, pv, s, hI, hR, hHonP⟩ x₂ hx₂ p₁ hp₁ => by
        have hx₂_len := cpaIn2Honest_encode_le_authNIO (S := S) hch hx₂
        have hGQ := canonAuCpaR2_resume_guarded S b q_off w hw0 (auCpaShortAns w hw0) s pv x₂
        have hTp₁ : ∀ a ∈ p₁.2.touched, a < Sp :=
          (evalRAMPhase_honest_of_haltsAt w RAMMacros.none Rcpa.resumeP Rcpa.tRes
            (pqCanonQFix S b q_off) Sp pqPrimAnsBudget _ _ PrimAnsHonest primAnsHonest_shortAnsAt
            _ (L.res rem t snap ⟨hT, pv, s, hI, hR⟩ x₂ hx₂_len) p₁ hp₁).1
        have hCore :
            p₁.1 = BitCodec.encode ((authGame S).decR t p₁.1) ∧ p₁.1.length ≤ n ∧
              ∃ s₁, P.Inv₂ x₂ b.q_total rem p₁.2 s₁ ∧ P.Reach₂ x₂ b.q_total rem s₁ ∧
                @CpaHonestStTop S b w hw0 s₁ :=
          evalRAMPhase_honest_of_phaseOKG_short_wireIso e w RAMMacros.none sEnc
            (auCpaAns w hw0) AuCpaShortDom0 Rcpa.resumeP Rcpa.tRes (pqCanonQFix S b q_off)
            pqPrimAnsBudget PrimAnsHonest snap ((cpaWire (authGame S)).cIn₂.encode x₂)
            (canonAuCpaR2 S b w hw0).resume (.cons s (.cons pv (.cons x₂ .nil))) id _
            (fun out => out = BitCodec.encode ((authGame S).decR t out))
            (fun out s' => out = BitCodec.encode ((authGame S).decR t out) ∧ out.length ≤ n ∧
              ∃ s₁, P.Inv₂ x₂ b.q_total rem s' s₁ ∧ P.Reach₂ x₂ b.q_total rem s₁ ∧
                @CpaHonestStTop S b w hw0 s₁)
            (P.res rem t snap pv s hI hR x₂ hx₂_len) primAnsHonest_shortAnsAt hPA hGQ
            (fun ho => (C.tchRes rem t snap pv s hI hR hT x₂ hx₂_len ho).2)
            (fun out _ v hx hvW _ ⟨hdec, hI₂⟩ => by
              have hHon := cpaHonest_res hw0 hn t hlen ch pv s hHonP x₂ hx₂ v
                (auCpa_honest_pred_sub_gsupp hw0 _ hvW)
              have hlenR : out.length ≤ n := by rw [hx, hdec]; exact hHon.1
              exact ⟨hx, hlenR, v.2, hI₂,
                P.reachRes rem t pv s hR x₂ hx₂_len v
                  (auCpa_honest_sub_short_gsupp hw0 hGQ hvW),
                hHon.2⟩)
            p₁ hp₁
        exact ⟨hCore.1, hCore.2.1, hTp₁, x₂, hx₂_len, hCore.2.2⟩
      postStep := fun k rem snap ⟨hT, x₂, hx₂_len, s, hI, hR, hHonSt⟩ t kk hk hrem hlen p hp => by
        have hGQ := auCpa_hGQ_post S b hw n C x₂ k rem snap s t kk hk hrem hlen hI hR
        have hTp : ∀ a ∈ p.2.touched, a < Sp :=
          (evalRAMPhase_honest_of_haltsAt w RAMMacros.none Rcpa.handlePostP
            (stepFuel w Rcpa.tPost Rcpa.tPostK (authGame S) t) (pqCanonQKind S b q_off kk) Sp
            pqPrimAnsBudget _ _ PrimAnsHonest primAnsHonest_shortAnsAt _
            (L.postStep x₂ k rem snap ⟨hT, s, hI, hR⟩ t kk hk hrem hlen) p hp).1
        have hCore :
            p.1 = BitCodec.encode ((authGame S).decR t p.1) ∧ p.1.length ≤ n ∧
              ∃ s₁, P.Inv₂ x₂ k (Function.update rem kk (rem kk - 1)) p.2 s₁ ∧
                P.Reach₂ x₂ k (Function.update rem kk (rem kk - 1)) s₁ ∧
                @CpaHonestStTop S b w hw0 s₁ :=
          evalRAMPhase_honest_of_phaseOKG_short_wireIso e w RAMMacros.none sEnc
            (auCpaAns w hw0) AuCpaShortDom0 Rcpa.handlePostP
            (stepFuel w Rcpa.tPost Rcpa.tPostK (authGame S) t) (pqCanonQKind S b q_off kk)
            pqPrimAnsBudget PrimAnsHonest snap ((authGame S).encQ t)
            (canonAuCpaR2 S b w hw0).handlePost (.cons s (.cons ((authCodec S).qenc t) .nil)) id _
            (fun out => out = BitCodec.encode ((authGame S).decR t out))
            (fun out s' => out = BitCodec.encode ((authGame S).decR t out) ∧ out.length ≤ n ∧
              ∃ s₁, P.Inv₂ x₂ k (Function.update rem kk (rem kk - 1)) s' s₁ ∧
                P.Reach₂ x₂ k (Function.update rem kk (rem kk - 1)) s₁ ∧
                @CpaHonestStTop S b w hw0 s₁)
            (P.post x₂ k rem snap s t kk hk hrem hlen hI hR) primAnsHonest_shortAnsAt hPA hGQ
            (fun ho => (C.tchPost x₂ k rem snap s t kk hk hrem hlen hI hR hT ho).2)
            (fun out _ v hx hvW _ ⟨hdec, hI'⟩ => by
              have hHon := cpaHonest_post hw0 hn s t hlen hHonSt v
                (auCpa_honest_pred_sub_gsupp hw0 _ hvW)
              have hlenR : out.length ≤ n := by rw [hx, hdec]; exact hHon.1
              exact ⟨hx, hlenR, v.2, hI',
                P.reachPost x₂ k rem s t kk hk hrem hlen hR v
                  (auCpa_honest_sub_short_gsupp hw0 hGQ hvW),
                hHon.2⟩)
            p hp
        exact ⟨hCore.1, hCore.2.1, hTp, x₂, hx₂_len, hCore.2.2⟩ }
  exact arm2ChainHonest_of_leaves L LH

/-- **Top-level `AuthCpaCH S` closer (`#9`, `…_of_19`):** discharges `AuthCpaCH S` across all
`UnboundedAuthSide S b w n` once `#19` instantiates `AuCpaSimCores_of_19`. -/
theorem authCpaCH_of_19 (S : Setup)
    (hCores : ∀ b w n (hs : UnboundedAuthSide S b w n), AuCpaSimCores_of_19 S b hs.1.1 n) :
    AuthCpaCH S where
  ok b w n hs := by
    rw [canonAuthHeadlineReds_of_ge64 S b hs.1.1 n]
    exact close_au_cpa_chainHonest_of_19 S b hs.1.1 hs.2.1 (hCores b w n hs)

end ChainHonestProof

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaRes
