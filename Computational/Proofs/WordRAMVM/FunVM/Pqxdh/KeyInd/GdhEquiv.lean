/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.BudgetDom
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.KeyIndEquivLib
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrInitEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhRoShadow
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalBase
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCoreHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalPatchHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalRoHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalRoQuery
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalGenSpk
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalOpkRegHandlers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalSessHandlers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitTail
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitHandshake
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptTail
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptHandshake
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCdhScan
public import Computational.Specifications.Assumptions.Assumptions
public import Computational.Specifications.Assumptions.KemCorrect
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveConstants -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhProg -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhQueryBounds -- proof-setup: allow-public-import

/-!
# FunVM KeyInd `Gdh` Exact Advantage Equivalence & Finite Averaging

Proves:
- `gapDhWithSign_gdhFunVMAdv_eq` / `gapDhWithSign_gdhFunVMAdv_ofFlat_eq`: exact distributional
  equivalence (`EvalDistEq`) inside `gapDhWithSignExp P P.isValidDhTriple P.pow8` between
  `gdhFunVMAdv cfg S b A` and the shallow reference reduction `fgKeyInd1KeyActiveRunWithParams` /
  `fgKeyInd1KeyGapDhActiveAdvAtFlat`.
- `exists_best_gdh_params` / `exists_best_gdhFunVMAdv`: finite averaging over
  `idx < fgActiveTotalIndexCount S b.q_on` linking `fgKeyInd1KeyGapDhActiveAdv4` to
  `gdhFunVMAdv (GdhCfg.ofFlat S b idx)`.
-/

set_option maxHeartbeats 400000

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEquiv

open scoped ENNReal
open OracleComp OracleSpec
open _root_.SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ DdhQuery DRKey GapDhWithSign GapDhWithSignAdv HandshakeHdr KeyIndAdversary KeyIndInitiatorEntry KeyIndQuery KeyIndRespEntry KeyIndResponse OpkEntry PreKeyBundleInput PrimBaseSpec PrimQuery Primitives PrincipalEntry QueryBudget SessionId Setup SigQuery SpkBundleEntry gdhPrimQueryBudget gdhQueryBudget gapDhOracleSpec gapDhWithSignExp isGameQuery keyIndSpec primBaseImpl primImpl primSpec sampleBytes32 sampleCoins32 sampleDRKey96 sampleRandom64 sampleScalar32 sigAndDdhSpec sigOracleSpec)
open _root_.SignalPqxdh.Security.FgGapDh (FgPatchEntry FgPoS parseRoSecrets)
open MainSecurity (routeUnifAssoc)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (activeSigBudget fgActiveTotalIndexCount)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow (FgActiveParams FgKeyInd1KeyActiveSimState activeParamsFlat fgKeyInd1KeyActiveFinish fgKeyInd1KeyActiveRunWithParams fgKeyInd1KeyActiveStep fgKeyInd1KeyGapDhActiveAdv4 fgKeyInd1KeyGapDhActiveAdvAtFlat fgKeyInd1KeyGapDhActiveRunAtFlat)
open Computational.Proofs.WordRAMVM.Stdlib.Transducer (runTransducer1 transducer1Impl)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (sampleBytes)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (pow8EqSpec primQueryOp sampleDRKey96VM)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.BudgetDom (isQueryBoundP_queryBind_iff simulateQ_queryBind')
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (SigDdhW ddhOp guardDdhSpec isValidDhTriple_eq_false_of_gt32_xy primSigDdhOp sigSignOp)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (evalDistEq_simulateQ_sampleBoolVM evalDistEq_simulateQ_sampleBytes_32 evalDistEq_simulateQ_sampleBytes_64 evalDistEq_simulateQ_sampleDRKey96VM sampleBoolVM)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (anyPow8Spec checkBundleSigsSpec findHonestPrinSpec isGameOpkSpec isGameSpkSpec sampleKemKeyGenSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers (PartnerFields findPartnerSpec sessionPartnerSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval (isRoQuery)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhProg (GdhCfg effIdx effIdx_eq_iff effMode effMode_eq_zero_iff)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhRoShadow (GdhSimRel IsParsedRoEntry ddhEqOptPure ddhEqPure fgEntryMatchesPure fgFindMatchPure gdhSimRel_empty gdhSimRel_insertParsed gdhSimRel_insertSess gdhSimRel_insertUnparsed gdhSimRel_parsedHit_findMatch gdhSimRel_parsedMiss_findMatch gdhSimRel_pushAdvCands gdhSimRel_sameShadow guardedDdh)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalBase (GdhVMState GdhVMStructInv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCoreHelpers (extractDhForMode gdhKoskBundleOkSpec isAdvPowRegSpec lookupSpkLoopSpec lookupSpkSkSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalKeyHandlers (gdhHandleCorruptIKSpec gdhHandleInitPrinSpec gdhInitSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalGenSpk (gdhHandleGenSPKSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalOpkRegHandlers (gdhHandleGenOPKSpec gdhHandleRegisterKeySpec gdhHandleRevealSpkSkSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalSessHandlers (gdhHandleRevealSessSpec gdhHandleTestSessSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalPatchHelpers (computePosSpec ddhEqOptSpec ddhEqSpec fgEntryMatchesSpec fgFindMatchSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalRoHelpers (pushParsedRoState)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalRoQuery (gdhHandleRoQuerySpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitTail (applyOptFgEntry gdhInitFinishSpec pushInitFgEntry pushInitSessState)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitHandshake (gdhHandleInitiateSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptTail (GdhRespUsedInv gdhAcceptFinishSpec pushAcceptRespState)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptHandshake (gdhAcceptPostSenderSpec gdhHandleAcceptSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalHandle (gdhHandleSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCdhScan (findDdhCandSpec scanInitDh1Spec spkPowsSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalFinish (gdhFinishSpec scanRespDh1Spec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhQueryBounds (gdhFunVMAdv gdhHandleSpec_support_inv gdhInitSpec_support_inv runGdhFunVM)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrInitEval (stripProv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.KeyIndEquivLib
  (isRoStep_le isQB_queryBind_game_inl isQB_queryBind_game_inr
   list_isSome_find?_eq_any parseRoSecrets_len32
   FgPosLen32 FgPosLen32Opt FgEntryLen32 FgListLen32 isValidDhTriple_guarded_eq
   evalDist_unifFin_bind_le_max bind_map_eq evalDistEq_bind_of_support_l mem_support_of_simulateQ simQ_query
   sim_primBase_primQ_val sim_primBase_sec_val sim_primBase_findMPrim
   sim_primBase_secAnyMPrim sim_primBase_findHonestPrincipal sim_primBase_secFindHonestPrincipal
   sim_primBase_resolveSigPk sim_primBase_secIsHonestUncorruptedPeer
   sim_primBase_koskSenderOk
   sim_primBase_partner_sec_eq_fg sim_primBase_findMPrim_sec_eq_fg
   liftPrimToSigDdh lift_findPartnerSpec koskBundleOkPure sim_primBase_koskBundleOk
   simM_findHonestPrinSpec simM_anyPow8Spec simM_checkBundleSigsSpec simM_guardDdhSpec)

public section

/-! ## 1. Oracle Implementations & Sampler `EvalDistEq` Bridges -/

private def gapDhSigImpl (P : Primitives) (u : Bytes) : QueryImpl sigOracleSpec ProbComp :=
  QueryImpl.mk fun (.sign m) => do
    let r ← sampleRandom64
    return P.sigSign u m r

private theorem gapDhSigImpl_apply (P : Primitives) (u m : Bytes) :
    gapDhSigImpl P u (.sign m) = (do let r ← sampleRandom64; return P.sigSign u m r) := rfl

private def gapDhDdhImpl (P : Primitives) : QueryImpl gapDhOracleSpec ProbComp :=
  QueryImpl.mk fun (X, Y, Z) => pure (P.isValidDhTriple X Y Z)

private def gapDhImpl (P : Primitives) (u : Bytes) :
    QueryImpl (PrimBaseSpec + sigAndDdhSpec) ProbComp :=
  primBaseImpl P + (gapDhSigImpl P u + gapDhDdhImpl P)

private def gapDhImplW (P : Primitives) (u : Bytes) :
    QueryImpl (unifSpec + SigDdhW) ProbComp where
  toFun
  | .inl n => (OracleSpec.query (spec := unifSpec) n : ProbComp (Fin (n + 1)))
  | .inr (.inl pq) => primImpl P pq
  | .inr (.inr (.inl sq)) => gapDhSigImpl P u sq
  | .inr (.inr (.inr dq)) => gapDhDdhImpl P dq

private theorem simulateQ_gapDhImpl_routeUnifAssoc (P : Primitives) (u : Bytes) {α : Type}
    (mx : OracleComp (unifSpec + SigDdhW) α) :
    simulateQ (gapDhImpl P u) (simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) mx) =
      simulateQ (gapDhImplW P u) mx := by
  induction mx with
  | pure a => simp only [show PFunctor.FreeM.pure a = pure a from rfl, simulateQ_pure]
  | queryBind q k ih =>
    rw [simulateQ_queryBind', simulateQ_queryBind']
    rcases q with n | pq | sq | dq <;>
      (dsimp only [routeUnifAssoc]; rw [simulateQ_bind, simQ_query]; congr 1; funext r; exact ih r)

private theorem simulateQ_gapDhImplW_sampleBytes (P : Primitives) (u : Bytes) :
    ∀ n : Nat,
      simulateQ (gapDhImplW P u) (sampleBytes (W := SigDdhW) n) =
        simulateQ (primBaseImpl P) (sampleBytes (W := primSpec) n)
  | 0 => by simp only [sampleBytes, simulateQ_pure]
  | n + 1 => by
    dsimp only [sampleBytes]
    rw [simulateQ_bind, simulateQ_bind, simQ_query, simQ_query]
    have hq : gapDhImplW P u (.inl 255) = primBaseImpl P (.inl 255) := rfl
    rw [hq]; congr 1; funext _
    rw [simulateQ_bind, simulateQ_bind, simulateQ_gapDhImplW_sampleBytes P u n]
    simp only [simulateQ_pure]

private theorem evalDistEq_gapDhImplW_sampleBytes_32 (P : Primitives) (u : Bytes) :
    EvalDistEq (simulateQ (gapDhImplW P u) (sampleBytes (W := SigDdhW) 32)) sampleBytes32 := by
  rw [simulateQ_gapDhImplW_sampleBytes]
  exact evalDistEq_simulateQ_sampleBytes_32 P

private theorem evalDistEq_gapDhImplW_sampleBytes_64 (P : Primitives) (u : Bytes) :
    EvalDistEq (simulateQ (gapDhImplW P u) (sampleBytes (W := SigDdhW) 64)) sampleRandom64 := by
  rw [simulateQ_gapDhImplW_sampleBytes]
  exact evalDistEq_simulateQ_sampleBytes_64 P

private theorem evalDistEq_gapDhImplW_sampleDRKey96 (P : Primitives) (u : Bytes) :
    EvalDistEq (simulateQ (gapDhImplW P u) (sampleDRKey96VM (W := SigDdhW))) sampleDRKey96 := by
  have hEq : simulateQ (gapDhImplW P u) (sampleDRKey96VM (W := SigDdhW)) =
      simulateQ (primBaseImpl P) (sampleDRKey96VM (W := primSpec)) := by
    simp only [sampleDRKey96VM, simulateQ_bind, simulateQ_pure, simulateQ_gapDhImplW_sampleBytes]
  rw [hEq]
  exact evalDistEq_simulateQ_sampleDRKey96VM P

private theorem evalDistEq_gapDhImplW_sampleBool (P : Primitives) (u : Bytes) :
    EvalDistEq (simulateQ (gapDhImplW P u) (sampleBoolVM (W := SigDdhW))) ($ᵗ Bool) := by
  have hEq : simulateQ (gapDhImplW P u) (sampleBoolVM (W := SigDdhW)) =
      simulateQ (primBaseImpl P) (sampleBoolVM (W := primSpec)) := by
    simp only [sampleBoolVM, simulateQ_map, simulateQ_gapDhImplW_sampleBytes]
  rw [hEq]
  exact evalDistEq_simulateQ_sampleBoolVM P

/-! ## 1b. `gapDhImpl` & `gapDhImplW` Oracle Collapse Lemmas -/

private theorem liftGdhToSign_pure {α : Type} (a : α) :
    SignalPqxdh.Security.liftGdhToSign (pure a) = pure a := rfl

private theorem liftGdhToSign_queryBind_inl {α : Type} (bq : PrimBaseSpec.Domain)
    (k : PrimBaseSpec.Range bq → OracleComp SignalPqxdh.Security.GdhSimSpec α) :
    SignalPqxdh.Security.liftGdhToSign
      (OracleComp.queryBind (spec := PrimBaseSpec + gapDhOracleSpec) (.inl bq) k) =
      (query (spec := PrimBaseSpec + sigAndDdhSpec) (.inl bq)) >>=
        fun r => SignalPqxdh.Security.liftGdhToSign (k r) := rfl

private theorem liftGdhToSign_queryBind_inr {α : Type} (dq : gapDhOracleSpec.Domain)
    (k : gapDhOracleSpec.Range dq → OracleComp SignalPqxdh.Security.GdhSimSpec α) :
    SignalPqxdh.Security.liftGdhToSign
      (OracleComp.queryBind (spec := PrimBaseSpec + gapDhOracleSpec) (.inr dq) k) =
      (query (spec := PrimBaseSpec + sigAndDdhSpec) (.inr (.inr dq))) >>=
        fun r => SignalPqxdh.Security.liftGdhToSign (k r) := rfl

private theorem liftGdhToSign_bind {α β : Type}
    (mx : OracleComp SignalPqxdh.Security.GdhSimSpec α)
    (k : α → OracleComp SignalPqxdh.Security.GdhSimSpec β) :
    SignalPqxdh.Security.liftGdhToSign (mx >>= k) =
      SignalPqxdh.Security.liftGdhToSign mx >>= fun a => SignalPqxdh.Security.liftGdhToSign (k a) := by
  induction mx with
  | pure a => change SignalPqxdh.Security.liftGdhToSign (k a) = pure a >>= _; rw [pure_bind]
  | queryBind q f ih =>
    have hqb : OracleComp.queryBind q f >>= k = OracleComp.queryBind q (fun r => f r >>= k) := rfl
    cases q <;>
      ((first | rw [hqb, liftGdhToSign_queryBind_inl, liftGdhToSign_queryBind_inl]
              | rw [hqb, liftGdhToSign_queryBind_inr, liftGdhToSign_queryBind_inr]);
       rw [bind_assoc]; congr 1; funext r; exact ih r)

private theorem simulateQ_gapDhImpl_liftGdhToSign_bind (P : Primitives) (u : Bytes) {α β : Type}
    (mx : OracleComp SignalPqxdh.Security.GdhSimSpec α)
    (k : α → OracleComp SignalPqxdh.Security.GdhSimSpec β) :
    simulateQ (gapDhImpl P u) (SignalPqxdh.Security.liftGdhToSign (mx >>= k)) =
      simulateQ (gapDhImpl P u) (SignalPqxdh.Security.liftGdhToSign mx) >>=
        fun a => simulateQ (gapDhImpl P u) (SignalPqxdh.Security.liftGdhToSign (k a)) := by
  rw [liftGdhToSign_bind, simulateQ_bind]

private theorem simulateQ_gapDhImpl_liftGdhToSign_pure (P : Primitives) (u : Bytes) {α : Type}
    (a : α) :
    simulateQ (gapDhImpl P u) (SignalPqxdh.Security.liftGdhToSign (pure a)) = pure a := by
  rw [liftGdhToSign_pure, simulateQ_pure]

private theorem simulateQ_gapDhImpl_liftGdhToSign_inl_query (P : Primitives) (u : Bytes)
    (bq : PrimBaseSpec.Domain) :
    simulateQ (gapDhImpl P u)
      (SignalPqxdh.Security.liftGdhToSign (query (spec := PrimBaseSpec + gapDhOracleSpec) (.inl bq))) =
      primBaseImpl P bq := by
  change simulateQ (gapDhImpl P u)
    (SignalPqxdh.Security.liftGdhToSign (OracleComp.queryBind (spec := PrimBaseSpec + gapDhOracleSpec) (.inl bq) pure)) = _
  rw [liftGdhToSign_queryBind_inl, simulateQ_bind, simQ_query]
  simp only [liftGdhToSign_pure, simulateQ_pure, bind_pure]; rfl

private theorem simulateQ_gapDhImpl_liftGdhToSign_unifGdh (P : Primitives) (u : Bytes) {α : Type}
    (mx : OracleComp unifSpec α) :
    simulateQ (gapDhImpl P u)
      (SignalPqxdh.Security.liftGdhToSign (SignalPqxdh.Security.unifGdh mx)) = mx := by
  induction mx with
  | pure a => exact simulateQ_pure (gapDhImpl P u) a
  | queryBind q k ih =>
    have hstep : SignalPqxdh.Security.unifGdh (OracleComp.queryBind q k) =
        (query (spec := PrimBaseSpec + gapDhOracleSpec) (.inl (.inl q))) >>=
          fun r => SignalPqxdh.Security.unifGdh (k r) := rfl
    rw [hstep, simulateQ_gapDhImpl_liftGdhToSign_bind, simulateQ_gapDhImpl_liftGdhToSign_inl_query]
    change OracleComp.queryBind q (fun r => pure r >>= fun r' => _) = OracleComp.queryBind q k
    simp only [pure_bind]; congr 1; funext r; exact ih r

private theorem simulateQ_gapDhImpl_unifGdhSign (P : Primitives) (u : Bytes) {α : Type}
    (mx : OracleComp unifSpec α) :
    simulateQ (gapDhImpl P u) (SignalPqxdh.Security.unifGdhSign mx) = mx :=
  simulateQ_gapDhImpl_liftGdhToSign_unifGdh P u mx

private theorem simulateQ_gapDhImpl_primGdhSignQ (P : Primitives) (u : Bytes) (q : PrimQuery) :
    simulateQ (gapDhImpl P u) (SignalPqxdh.Security.primGdhSignQ q) = primImpl P q :=
  simQ_query (gapDhImpl P u) (.inl (.inr q))

private theorem simulateQ_gapDhImpl_sigChalQ (P : Primitives) (u : Bytes) (m : Bytes) :
    simulateQ (gapDhImpl P u) (SignalPqxdh.Security.FgGapDh1Key.sigChalQ m) =
      gapDhSigImpl P u (.sign m) :=
  simQ_query (gapDhImpl P u) (.inr (.inl (.sign m)))

private theorem simulateQ_gapDhImpl_liftGdhToSign_primGdhQ (P : Primitives) (u : Bytes)
    (q : PrimQuery) :
    simulateQ (gapDhImpl P u)
      (SignalPqxdh.Security.liftGdhToSign (SignalPqxdh.Security.primGdhQ q)) = primImpl P q :=
  simulateQ_gapDhImpl_liftGdhToSign_inl_query P u (.inr q)

private theorem simulateQ_gapDhImpl_liftGdhToSign_ddhGdhQ (P : Primitives) (u : Bytes)
    (X Y Z : Bytes) :
    simulateQ (gapDhImpl P u)
      (SignalPqxdh.Security.liftGdhToSign (SignalPqxdh.Security.ddhGdhQ X Y Z)) =
      pure (P.isValidDhTriple X Y Z) := by
  change simulateQ (gapDhImpl P u)
    (SignalPqxdh.Security.liftGdhToSign
      (OracleComp.queryBind (spec := PrimBaseSpec + gapDhOracleSpec) (.inr (X, Y, Z)) pure)) = _
  rw [liftGdhToSign_queryBind_inr, simulateQ_bind, simQ_query]
  simp only [liftGdhToSign_pure, simulateQ_pure, bind_pure]; rfl

private theorem simulateQ_gapDhImpl_liftGdhToSign_embedPrim (P : Primitives) (u : Bytes) {α : Type}
    (mx : OracleComp PrimBaseSpec α) :
    simulateQ (gapDhImpl P u)
      (SignalPqxdh.Security.liftGdhToSign
        (SignalPqxdh.Security.embedPrim (spec := gapDhOracleSpec) mx)) =
      simulateQ (primBaseImpl P) mx := by
  induction mx with
  | pure a => change simulateQ (gapDhImpl P u) (pure a) = simulateQ (primBaseImpl P) (pure a); simp only [simulateQ_pure]
  | queryBind q k ih =>
    have hstep : SignalPqxdh.Security.embedPrim (spec := gapDhOracleSpec) (OracleComp.queryBind q k) =
        (query (spec := PrimBaseSpec + gapDhOracleSpec) (.inl q)) >>=
          fun r => SignalPqxdh.Security.embedPrim (spec := gapDhOracleSpec) (k r) := rfl
    rw [hstep, simulateQ_gapDhImpl_liftGdhToSign_bind, simulateQ_queryBind',
      simulateQ_gapDhImpl_liftGdhToSign_inl_query]
    congr 1; funext r; exact ih r

private theorem simulateQ_gapDhImplW_prim (P : Primitives) (u : Bytes) (q : PrimQuery) :
    simulateQ (gapDhImplW P u) (primSigDdhOp q) = primImpl P q :=
  simQ_query (gapDhImplW P u) (.inr (.inl q))

private theorem simulateQ_gapDhImplW_sig (P : Primitives) (u : Bytes) (q : SigQuery) :
    simulateQ (gapDhImplW P u) (sigSignOp q) = gapDhSigImpl P u q :=
  simQ_query (gapDhImplW P u) (.inr (.inr (.inl q)))

private theorem simulateQ_gapDhImplW_ddh (P : Primitives) (u : Bytes) (q : DdhQuery) :
    simulateQ (gapDhImplW P u) (ddhOp q) = pure (P.isValidDhTriple q.1 q.2.1 q.2.2) :=
  simQ_query (gapDhImplW P u) (.inr (.inr (.inr q)))

private theorem simQ_gapDhImplW_liftPrim (P : Primitives) (u : Bytes) {α : Type}
    (mx : OracleComp PrimBaseSpec α) :
    simulateQ (gapDhImplW P u) (simulateQ liftPrimToSigDdh mx) = simulateQ (primBaseImpl P) mx := by
  induction mx with
  | pure a => simp only [show PFunctor.FreeM.pure a = pure a from rfl, simulateQ_pure]
  | queryBind q k ih =>
    rw [simulateQ_queryBind', simulateQ_queryBind']
    cases q with
    | inl n =>
      dsimp only [liftPrimToSigDdh]
      rw [simulateQ_bind, simQ_query]; congr 1; funext x; exact ih x
    | inr pq =>
      dsimp only [liftPrimToSigDdh]
      rw [simulateQ_bind, simulateQ_gapDhImplW_prim]; congr 1; funext x; exact ih x

private theorem gapDhWithSignExp_eq_impl (P : Primitives) (A : GapDhWithSignAdv) :
    gapDhWithSignExp P P.isValidDhTriple P.pow8 A =
      (do
        let u ← sampleScalar32
        let v ← sampleScalar32
        let Z ← simulateQ (gapDhImpl P u) (A.run (P.x25519Base u) (P.x25519Base v))
        return (P.pow8 Z == P.pow8 (P.x25519 u (P.x25519Base v)))) := by
  rfl

/-! ## 2. Finite Averaging (`exists_best_gdh_params`) -/

/-- Finite averaging over `idx < fgActiveTotalIndexCount S b.q_on`: there is a fixed
flat parameter index `idx` whose shallow `GapDhWithSign` advantage is at least that of
the randomized reduction `fgKeyInd1KeyGapDhActiveAdv4`. -/
public theorem exists_best_gdh_params (P : Primitives) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    ∃ idx : Nat, ((fgActiveTotalIndexCount S b.q_on = 0 ∧ idx = 0) ∨
        idx < fgActiveTotalIndexCount S b.q_on) ∧
      GapDhWithSign P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhActiveAdv4 S b A) ≤
        GapDhWithSign P P.isValidDhTriple P.pow8
          (fgKeyInd1KeyGapDhActiveAdvAtFlat idx S b A) := by
  set N := fgActiveTotalIndexCount S b.q_on
  let run (u v : Bytes) (idx : Nat) : ProbComp Bool :=
    simulateQ (gapDhImpl P u)
      (fgKeyInd1KeyGapDhActiveRunAtFlat idx S b A (P.x25519Base u) (P.x25519Base v)) >>=
      fun Z => pure (P.pow8 Z == P.pow8 (P.x25519 u (P.x25519Base v)))
  have hSwap :
      𝒟[gapDhWithSignExp P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhActiveAdv4 S b A)] =
      𝒟[SignalPqxdh.Security.RoKem.sampleIndexRange N >>= fun idx =>
          gapDhWithSignExp P P.isValidDhTriple P.pow8
            (fgKeyInd1KeyGapDhActiveAdvAtFlat idx S b A)] := by
    rw [gapDhWithSignExp_eq_impl]; simp_rw [gapDhWithSignExp_eq_impl]
    dsimp only [fgKeyInd1KeyGapDhActiveAdv4, fgKeyInd1KeyGapDhActiveAdvAtFlat]
    simp_rw [simulateQ_bind, simulateQ_gapDhImpl_unifGdhSign, bind_assoc]
    change 𝒟[sampleScalar32 >>= fun u => sampleScalar32 >>= fun v =>
        SignalPqxdh.Security.RoKem.sampleIndexRange N >>= run u v] =
      𝒟[SignalPqxdh.Security.RoKem.sampleIndexRange N >>= fun idx =>
        sampleScalar32 >>= fun u => sampleScalar32 >>= fun v => run u v idx]
    rw [(EvalDistEq.bind_right sampleScalar32 fun u => evalDistEq_iff_evalDist_eq.mpr
      (evalDist_bind_bind_swap sampleScalar32 (SignalPqxdh.Security.RoKem.sampleIndexRange N) (run u))).evalDist_eq]
    exact evalDist_bind_bind_swap sampleScalar32 (SignalPqxdh.Security.RoKem.sampleIndexRange N) _
  by_cases hN : 0 < N
  · have : NeZero N := ⟨Nat.ne_of_gt hN⟩
    obtain ⟨kMax, _, hMax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N))
      (fun k : Fin N => GapDhWithSign P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhActiveAdvAtFlat k.val S b A))
      ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    refine ⟨kMax.val, Or.inr kMax.isLt, ?_⟩
    dsimp only [GapDhWithSign]; rw [hSwap]
    have hRng : SignalPqxdh.Security.RoKem.sampleIndexRange N = (($ᵗ Fin N) >>= fun k => pure k.val) := by
      dsimp only [SignalPqxdh.Security.RoKem.sampleIndexRange]; simp only [hN, ↓reduceDIte]
    rw [hRng, bind_assoc]; simp only [pure_bind]
    exact evalDist_unifFin_bind_le_max
      (fun idx => gapDhWithSignExp P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhActiveAdvAtFlat idx S b A))
      kMax (fun k => hMax k (Finset.mem_univ k))
  · refine ⟨0, Or.inl ⟨Nat.eq_zero_of_not_pos hN, rfl⟩, ?_⟩
    dsimp only [GapDhWithSign]; rw [hSwap]
    have hRng : SignalPqxdh.Security.RoKem.sampleIndexRange N = pure 0 := by
      dsimp only [SignalPqxdh.Security.RoKem.sampleIndexRange]; simp only [hN, ↓reduceDIte]
    rw [hRng, pure_bind]

/-! ## 3. Coupling Invariant & Pure Helper Equivalence -/

/-- Strip the four unread initiation-time provenance metadata fields (`honestPeer`,
`spkHonest`, `opkHonest`, `pqspkHonest`) on an initiator session entry. -/
private def stripGdhEntry {S : Setup} (s : KeyIndInitiatorEntry S) : KeyIndInitiatorEntry S :=
  { stripProv s with honestPeer := none }

private theorem list_find?_map_stripGdhEntry {S : Setup} (sid : SessionId S) :
    ∀ xs : List (KeyIndInitiatorEntry S),
      (xs.map stripGdhEntry).find? (fun e => e.sid == sid) =
        (xs.find? fun e => e.sid == sid).map stripGdhEntry
  | [] => rfl
  | s :: tl => by
      simp only [List.map_cons, List.find?_cons]
      have hSid : (stripGdhEntry s).sid = s.sid := rfl
      rw [hSid]; cases s.sid == sid <;> [exact list_find?_map_stripGdhEntry sid tl; rfl]

private theorem list_any_map_stripGdhEntry_sid {S : Setup} (sid : SessionId S)
    (xs : List (KeyIndInitiatorEntry S)) :
    (xs.map stripGdhEntry).any (fun e => e.sid == sid) = xs.any (fun e => e.sid == sid) := by
  rw [List.any_map]; rfl

private theorem list_map_stripGdhEntry_tested {S : Setup} (sid : SessionId S)
    (xs : List (KeyIndInitiatorEntry S)) :
    ((xs.map stripGdhEntry).map fun s => if s.sid == sid then { s with tested := true } else s) =
      (xs.map fun s => if s.sid == sid then { s with tested := true } else s).map stripGdhEntry := by
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun s _ => ?_
  dsimp only [Function.comp]
  have hSid : (stripGdhEntry s).sid = s.sid := rfl
  rw [hSid]
  by_cases h : (s.sid == sid) = true <;> (simp only [h, ↓reduceIte]; rfl)

private theorem list_map_stripGdhEntry_revealed {S : Setup} (sid : SessionId S)
    (xs : List (KeyIndInitiatorEntry S)) :
    ((xs.map stripGdhEntry).map fun s => if s.sid == sid then { s with revealed := true } else s) =
      (xs.map fun s => if s.sid == sid then { s with revealed := true } else s).map stripGdhEntry := by
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun s _ => ?_
  dsimp only [Function.comp]
  have hSid : (stripGdhEntry s).sid = s.sid := rfl
  rw [hSid]
  by_cases h : (s.sid == sid) = true <;> (simp only [h, ↓reduceIte]; rfl)

private theorem sim_primBase_findPartner_map_stripGdhEntry {S : Setup} (P : Primitives)
    (r : KeyIndRespEntry S) :
    ∀ xs : List (KeyIndInitiatorEntry S),
      simulateQ (primBaseImpl P)
        (SignalPqxdh.Security.findMPrim (fun s => SignalPqxdh.Security.keyIndPartnerPrim s r)
          (xs.map stripGdhEntry)) =
      Option.map stripGdhEntry <$>
        simulateQ (primBaseImpl P)
          (SignalPqxdh.Security.FgGapDh.findMPrim
            (fun s => SignalPqxdh.Security.FgGapDh.keyIndPartnerPrim s r) xs)
  | [] => by simp [SignalPqxdh.Security.findMPrim, SignalPqxdh.Security.FgGapDh.findMPrim]
  | hd :: tl => by
      have hKp : SignalPqxdh.Security.keyIndPartnerPrim (stripGdhEntry hd) r =
          SignalPqxdh.Security.keyIndPartnerPrim hd r := rfl
      simp only [List.map_cons, SignalPqxdh.Security.findMPrim, SignalPqxdh.Security.FgGapDh.findMPrim,
        simulateQ_bind, hKp, sim_primBase_partner_sec_eq_fg, map_bind]
      refine congrArg _ (funext fun b => ?_)
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact sim_primBase_findPartner_map_stripGdhEntry P r tl
      · simp only [↓reduceIte, simulateQ_pure, map_pure, Option.map_some]

/-- Strip the four unread initiation-time provenance metadata fields on `sessions`. -/
private def stripGdhState {S : Setup} (st : FgKeyInd1KeyActiveSimState S) :
    FgKeyInd1KeyActiveSimState S :=
  { st with st1 := { st.st1 with sim := { st.st1.sim with base :=
      { st.st1.sim.base with sessions := st.st1.sim.base.sessions.map stripGdhEntry } } } }

/-- Main step-to-step coupling invariant between FunVM state `vs` and shallow state `stA`. -/
private structure GdhCoupled (cfg : GdhCfg) (P : Primitives) (U V : Bytes)
    (S : Setup) (mOn mOff : Nat) (vs : GdhVMState S)
    (stA : FgKeyInd1KeyActiveSimState S) : Prop where
  stEq : vs.stA = stripGdhState stA
  structInv : GdhVMStructInv S mOn mOff vs
  respUsed : GdhRespUsedInv vs
  simRel : GdhSimRel cfg P.isCanonical (guardedDdh P.isValidDhTriple) U V vs
  fgLen : FgListLen32 vs.stA.st1.sim.fgL
  fgListLe : vs.stA.st1.sim.fgL.length ≤ mOn + mOff
  sendOpkLe : vs.stA.sendOpkCnt ≤ mOn
  prinKeyEq : ∀ p ∈ vs.stA.st1.sim.base.principals,
    p.2.secIKAsign = p.2.secIKA0 ∧ p.2.ikSignPk = p.2.ikAPk

private theorem guardedDdh_eq_of_len32 {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (X Y Z : Bytes) (hZ : Z.length ≤ 32) :
    guardedDdh P.isValidDhTriple X Y Z = P.isValidDhTriple X Y Z :=
  isValidDhTriple_guarded_eq hP X Y Z hZ

private theorem ddhEqPure_guarded_eq {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {p1 p2 : FgPoS} (h1 : FgPosLen32 p1) (h2 : FgPosLen32 p2) :
    ddhEqPure (guardedDdh P.isValidDhTriple) p1 p2 = ddhEqPure P.isValidDhTriple p1 p2 := by
  cases p1 <;> cases p2
  · rfl
  · rename_i z1 c1 _ _ _ _; dsimp only [ddhEqPure]; cases c1
    · rfl
    · exact guardedDdh_eq_of_len32 hP _ _ z1 h1
  · rename_i _ _ _ _ z2 c2; dsimp only [ddhEqPure]; cases c2
    · rfl
    · exact guardedDdh_eq_of_len32 hP _ _ z2 h2
  · rfl

private theorem ddhEqOptPure_guarded_eq {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {o1 o2 : Option FgPoS} (h1 : FgPosLen32Opt o1) (h2 : FgPosLen32Opt o2) :
    ddhEqOptPure (guardedDdh P.isValidDhTriple) o1 o2 =
      ddhEqOptPure P.isValidDhTriple o1 o2 := by
  cases o1 with
  | none => cases o2 <;> rfl
  | some p1 => cases o2 with | none => rfl | some p2 => exact ddhEqPure_guarded_eq hP (h1 p1 rfl) (h2 p2 rfl)

private theorem fgEntryMatchesPure_guarded_eq {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {pos1 pos2 pos3 : FgPoS} {pos4? : Option FgPoS}
    (ss : Bytes) {e : FgPatchEntry}
    (h1 : FgPosLen32 pos1) (h2 : FgPosLen32 pos2) (h3 : FgPosLen32 pos3)
    (h4 : FgPosLen32Opt pos4?) (he : FgEntryLen32 e) :
    fgEntryMatchesPure (guardedDdh P.isValidDhTriple) pos1 pos2 pos3 pos4? ss e =
      fgEntryMatchesPure P.isValidDhTriple pos1 pos2 pos3 pos4? ss e := by
  dsimp only [fgEntryMatchesPure]
  rw [ddhEqPure_guarded_eq hP h1 he.1, ddhEqPure_guarded_eq hP h2 he.2.1,
    ddhEqPure_guarded_eq hP h3 he.2.2.1, ddhEqOptPure_guarded_eq hP h4 he.2.2.2]

private theorem fgFindMatchPure_guarded_eq {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {pos1 pos2 pos3 : FgPoS} {pos4? : Option FgPoS}
    (ss : Bytes) (h1 : FgPosLen32 pos1) (h2 : FgPosLen32 pos2) (h3 : FgPosLen32 pos3)
    (h4 : FgPosLen32Opt pos4?) :
    ∀ {L : List FgPatchEntry}, FgListLen32 L →
      fgFindMatchPure (guardedDdh P.isValidDhTriple) pos1 pos2 pos3 pos4? ss L =
        fgFindMatchPure P.isValidDhTriple pos1 pos2 pos3 pos4? ss L
  | [], _ => rfl
  | e :: rest, hL => by
    dsimp only [fgFindMatchPure]
    rw [fgEntryMatchesPure_guarded_eq hP ss h1 h2 h3 h4 (hL e List.mem_cons_self),
      fgFindMatchPure_guarded_eq hP ss h1 h2 h3 h4 (fun x hx => hL x (List.mem_cons_of_mem e hx))]

/-! ### 3a. Deterministic Pure Helper Simulation Lemmas -/

private theorem simQ_prim_val (P : Primitives) (u : Bytes) {q : PrimQuery}
    {v : primSpec.Range q} (hv : primImpl P q = pure v) :
    simulateQ (gapDhImplW P u) (primSigDdhOp q) = pure v := by
  rw [simulateQ_gapDhImplW_prim, hv]

private theorem simQ_primQ_rhs_val (P : Primitives) (u : Bytes) {q : PrimQuery}
    {v : primSpec.Range q} (hv : primImpl P q = pure v) :
    simulateQ (gapDhImpl P u)
      (SignalPqxdh.Security.liftGdhToSign (SignalPqxdh.Security.primGdhQ q)) = pure v := by
  rw [simulateQ_gapDhImpl_liftGdhToSign_primGdhQ, hv]

private theorem simQ_primGdhSignQ_val (P : Primitives) (u : Bytes) {q : PrimQuery}
    {v : primSpec.Range q} (hv : primImpl P q = pure v) :
    simulateQ (gapDhImpl P u) (SignalPqxdh.Security.primGdhSignQ q) = pure v := by
  rw [simulateQ_gapDhImpl_primGdhSignQ, hv]

private theorem simQ_guardDdhSpec (P : Primitives) (u X Y Z : Bytes) :
    simulateQ (gapDhImplW P u) (guardDdhSpec ddhOp X Y Z) =
      pure (guardedDdh P.isValidDhTriple X Y Z) :=
  simM_guardDdhSpec P (gapDhImplW P u) (fun X Y Z => simulateQ_gapDhImplW_ddh P u (X, Y, Z)) X Y Z

private theorem simQ_findPartnerSpec {α : Type} (P : Primitives) (u : Bytes)
    (pfOf : α → PartnerFields) (xs : List α) (target : PartnerFields) :
    simulateQ (gapDhImplW P u) (findPartnerSpec primSigDdhOp pfOf xs target) =
      simulateQ (primBaseImpl P) (findPartnerSpec primQueryOp pfOf xs target) := by
  rw [← lift_findPartnerSpec, simQ_gapDhImplW_liftPrim]

private theorem simQ_isAdvPowRegSpec (P : Primitives) (u : Bytes)
    (advPows : List (Bytes × Bytes)) (pk : Bytes) :
    simulateQ (gapDhImplW P u) (isAdvPowRegSpec primSigDdhOp advPows pk) =
      pure (advPows.any fun q => q.2 == P.pow8 pk) := by
  dsimp only [isAdvPowRegSpec]
  simp only [simulateQ_bind, simQ_prim_val P u (q := .pow8 pk) rfl, pure_bind, simulateQ_pure]
  exact congrArg pure (list_isSome_find?_eq_any (fun q : Bytes × Bytes => q.2 == P.pow8 pk) advPows)

private theorem simQ_lookupSpkLoopSpec (P : Primitives) (u : Bytes) (wPk : Bytes)
    (spks : List ((Nat × Nat) × SpkBundleEntry)) :
    simulateQ (gapDhImplW P u) (lookupSpkLoopSpec primSigDdhOp wPk spks) =
      pure ((spks.find? fun e => P.pow8 e.2.spkPk == wPk).map fun e => e.2.spkSk) := by
  induction spks with
  | nil => simp only [lookupSpkLoopSpec, simulateQ_pure, List.find?_nil, Option.map_none]
  | cons hd tl ih =>
    dsimp only [lookupSpkLoopSpec]
    rw [simulateQ_bind, simQ_prim_val P u (q := .pow8 _) rfl, pure_bind]
    simp only [List.find?_cons]
    cases (P.pow8 hd.2.spkPk == wPk)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
    · simp only [↓reduceIte, simulateQ_pure, Option.map_some]

private theorem simQ_lookupSpkSkSpec (P : Primitives) (u : Bytes)
    (spks : List ((Nat × Nat) × SpkBundleEntry)) (advPows : List (Bytes × Bytes))
    (spkPk : Bytes) :
    simulateQ (gapDhImplW P u) (lookupSpkSkSpec primSigDdhOp spks advPows spkPk) =
      pure (match spks.find? fun e => P.pow8 e.2.spkPk == P.pow8 spkPk with
        | some (_, b) => b.spkSk
        | none =>
          match advPows.find? fun q => q.2 == P.pow8 spkPk with
          | some (sk, _) => sk
          | none => []) := by
  dsimp only [lookupSpkSkSpec]
  rw [simulateQ_bind, simQ_prim_val P u (q := .pow8 _) rfl, pure_bind,
    simulateQ_bind, simQ_lookupSpkLoopSpec, pure_bind]
  cases spks.find? (fun e => P.pow8 e.2.spkPk == P.pow8 spkPk) with
  | some _ => simp only [Option.map_some, simulateQ_pure]
  | none =>
    simp only [Option.map_none]
    cases advPows.find? (fun q => q.2 == P.pow8 spkPk) <;> simp only [simulateQ_pure]

private def computePosPure (P : Primitives) (sk1 sk2 pk1 pk2 : Bytes) : FgPoS :=
  if !sk1.isEmpty then
    let z := P.x25519 sk1 pk2; .secret z (P.isCanonical z)
  else if !sk2.isEmpty then
    let z := P.x25519 sk2 pk1; .secret z (P.isCanonical z)
  else
    .pair pk1 pk2 (P.pow8 pk1) (P.pow8 pk2)

private theorem simQ_computePosSpec (P : Primitives) (u : Bytes) (sk1 sk2 pk1 pk2 : Bytes) :
    simulateQ (gapDhImplW P u) (computePosSpec primSigDdhOp sk1 sk2 pk1 pk2) =
      pure (computePosPure P sk1 sk2 pk1 pk2) := by
  dsimp only [computePosSpec, computePosPure]
  split
  · simp only [simulateQ_bind, simQ_prim_val P u (q := .x25519 ..) rfl,
      simQ_prim_val P u (q := .isCanonical _) rfl, pure_bind, simulateQ_pure]
  · split
    · simp only [simulateQ_bind, simQ_prim_val P u (q := .x25519 ..) rfl,
        simQ_prim_val P u (q := .isCanonical _) rfl, pure_bind, simulateQ_pure]
    · simp only [simulateQ_bind, simQ_prim_val P u (q := .pow8 _) rfl, pure_bind, simulateQ_pure]

private theorem computePos_len32 {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (sk1 sk2 pk1 pk2 : Bytes) : FgPosLen32 (computePosPure P sk1 sk2 pk1 pk2) := by
  dsimp only [computePosPure]
  split
  · dsimp only [FgPosLen32]; rw [hP.x25519_len]
  · split
    · dsimp only [FgPosLen32]; rw [hP.x25519_len]
    · trivial

private theorem simQ_ddhEqSpec (P : Primitives) (u : Bytes) (p1 p2 : FgPoS) :
    simulateQ (gapDhImplW P u) (ddhEqSpec ddhOp p1 p2) =
      pure (ddhEqPure (guardedDdh P.isValidDhTriple) p1 p2) := by
  cases p1 with
  | secret z1 c1 =>
    cases p2 with
    | secret z2 c2 => simp only [ddhEqSpec, ddhEqPure, simulateQ_pure]
    | pair pk1 pk2 w1 w2 =>
      dsimp only [ddhEqSpec, ddhEqPure]
      cases c1
      · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_pure]
      · simp only [↓reduceIte, simQ_guardDdhSpec]
  | pair pk1 pk2 w1 w2 =>
    cases p2 with
    | secret z2 c2 =>
      dsimp only [ddhEqSpec, ddhEqPure]
      cases c2
      · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_pure]
      · simp only [↓reduceIte, simQ_guardDdhSpec]
    | pair pk3 pk4 w3 w4 => simp only [ddhEqSpec, ddhEqPure, simulateQ_pure]

private theorem simQ_ddhEqOptSpec (P : Primitives) (u : Bytes) (o1 o2 : Option FgPoS) :
    simulateQ (gapDhImplW P u) (ddhEqOptSpec ddhOp o1 o2) =
      pure (ddhEqOptPure (guardedDdh P.isValidDhTriple) o1 o2) := by
  cases o1 with
  | none => cases o2 <;> simp only [ddhEqOptSpec, ddhEqOptPure, simulateQ_pure]
  | some p1 =>
    cases o2 with
    | none => simp only [ddhEqOptSpec, ddhEqOptPure, simulateQ_pure]
    | some p2 => exact simQ_ddhEqSpec P u p1 p2

private theorem simQ_fgEntryMatchesSpec (P : Primitives) (u : Bytes)
    (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS) (ss : Bytes) (e : FgPatchEntry) :
    simulateQ (gapDhImplW P u) (fgEntryMatchesSpec ddhOp pos1 pos2 pos3 pos4? ss e) =
      pure (fgEntryMatchesPure (guardedDdh P.isValidDhTriple) pos1 pos2 pos3 pos4? ss e) := by
  dsimp only [fgEntryMatchesSpec, fgEntryMatchesPure]
  cases hss : (ss == e.ss)
  · simp only [bne, hss, Bool.not_false, ↓reduceIte, Bool.false_and, simulateQ_pure]
  · simp only [bne, hss, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
      simulateQ_bind, simQ_ddhEqSpec, simQ_ddhEqOptSpec, pure_bind, simulateQ_pure]

private theorem simQ_fgFindMatchSpec (P : Primitives) (u : Bytes)
    (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS) (ss : Bytes) :
    ∀ L : List FgPatchEntry,
      simulateQ (gapDhImplW P u) (fgFindMatchSpec ddhOp pos1 pos2 pos3 pos4? ss L) =
        pure (fgFindMatchPure (guardedDdh P.isValidDhTriple) pos1 pos2 pos3 pos4? ss L)
  | [] => by simp only [fgFindMatchSpec, fgFindMatchPure, simulateQ_pure]
  | e :: rest => by
    dsimp only [fgFindMatchSpec, fgFindMatchPure]
    rw [simulateQ_bind, simQ_fgEntryMatchesSpec, pure_bind]
    cases fgEntryMatchesPure (guardedDdh P.isValidDhTriple) pos1 pos2 pos3 pos4? ss e
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact simQ_fgFindMatchSpec P u pos1 pos2 pos3 pos4? ss rest
    · simp only [↓reduceIte, simulateQ_pure]

private theorem simQ_spkPowsSpec (P : Primitives) (u : Bytes) :
    ∀ spks : List ((Nat × Nat) × SpkBundleEntry),
      simulateQ (gapDhImplW P u) (spkPowsSpec primSigDdhOp spks) =
        pure (spks.map fun e => (e.2.spkSk, P.pow8 e.2.spkPk))
  | [] => by simp only [spkPowsSpec, simulateQ_pure, List.map_nil]
  | (k, b) :: rest => by
    dsimp only [spkPowsSpec, List.map_cons]
    rw [simulateQ_bind, simQ_prim_val P u (q := .pow8 _) rfl, pure_bind, simulateQ_bind,
      simQ_spkPowsSpec P u rest, pure_bind, simulateQ_pure]
    rfl

private theorem simQ_findDdhCandSpec (P : Primitives) (u : Bytes) (U V : Bytes) :
    ∀ zs : List Bytes,
      simulateQ (gapDhImplW P u) (findDdhCandSpec ddhOp U V zs) =
        pure (zs.find? fun z => guardedDdh P.isValidDhTriple U V z)
  | [] => by simp only [findDdhCandSpec, simulateQ_pure, List.find?_nil]
  | z :: zs => by
    dsimp only [findDdhCandSpec, List.find?_cons]
    rw [simulateQ_bind, simQ_guardDdhSpec, pure_bind]
    cases guardedDdh P.isValidDhTriple U V z
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact simQ_findDdhCandSpec P u U V zs
    · simp only [↓reduceIte, simulateQ_pure]

private theorem simQ_scanInitDh1Spec {S : Setup} (P : Primitives) (u : Bytes)
    (spkPows advPows : List (Bytes × Bytes)) (U V : Bytes) :
    ∀ ss : List (KeyIndInitiatorEntry S),
      simulateQ (gapDhImplW P u) (scanInitDh1Spec primSigDdhOp ddhOp spkPows advPows U V ss) =
        pure (ss.findSome? fun s =>
          let spkSk :=
            SignalPqxdh.Security.lookupSpkSkFromPows spkPows advPows (P.pow8 s.peerSpkPk)
          let cand := P.x25519 spkSk s.hdr.ikAPk
          if guardedDdh P.isValidDhTriple U V cand then some cand else none)
  | [] => by simp only [scanInitDh1Spec, simulateQ_pure, List.findSome?_nil]
  | s :: rest => by
    dsimp only [scanInitDh1Spec, List.findSome?_cons]
    rw [simulateQ_bind, simQ_prim_val P u (q := .pow8 _) rfl, pure_bind,
      simulateQ_bind, simQ_prim_val P u (q := .x25519 ..) rfl, pure_bind,
      simulateQ_bind, simQ_guardDdhSpec, pure_bind]
    cases guardedDdh P.isValidDhTriple U V
        (P.x25519
          (SignalPqxdh.Security.lookupSpkSkFromPows spkPows advPows (P.pow8 s.peerSpkPk))
          s.hdr.ikAPk)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact simQ_scanInitDh1Spec P u spkPows advPows U V rest
    · simp only [↓reduceIte, simulateQ_pure]

private theorem simQ_scanRespDh1Spec {S : Setup} (P : Primitives) (u : Bytes)
    (spks : List ((Nat × Nat) × SpkBundleEntry)) (U V : Bytes) :
    ∀ rs : List (KeyIndRespEntry S),
      simulateQ (gapDhImplW P u) (scanRespDh1Spec primSigDdhOp ddhOp spks U V rs) =
        pure (rs.findSome? fun r =>
          let spkSk :=
            match spks.find? (fun e => e.1 == SignalPqxdh.Security.respBundleKey r.sid) with
            | some (_, b) => b.spkSk
            | none => []
          let cand := P.x25519 spkSk r.hdr.ikAPk
          if guardedDdh P.isValidDhTriple U V cand then some cand else none)
  | [] => by simp only [scanRespDh1Spec, simulateQ_pure, List.findSome?_nil]
  | r :: rest => by
    dsimp only [scanRespDh1Spec, List.findSome?_cons]
    cases hFind : spks.find? (fun e => e.1 == SignalPqxdh.Security.respBundleKey r.sid) with
    | none =>
      rw [simulateQ_bind, simQ_prim_val P u (q := .x25519 ..) rfl, pure_bind,
        simulateQ_bind, simQ_guardDdhSpec, pure_bind]
      cases guardedDdh P.isValidDhTriple U V (P.x25519 [] r.hdr.ikAPk)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact simQ_scanRespDh1Spec P u spks U V rest
      · simp only [↓reduceIte, simulateQ_pure]
    | some p =>
      rw [simulateQ_bind, simQ_prim_val P u (q := .x25519 ..) rfl, pure_bind,
        simulateQ_bind, simQ_guardDdhSpec, pure_bind]
      cases guardedDdh P.isValidDhTriple U V (P.x25519 p.2.spkSk r.hdr.ikAPk)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact simQ_scanRespDh1Spec P u spks U V rest
      · simp only [↓reduceIte, simulateQ_pure]

/-! ### 3b. RHS `FgGapDh` Pure Collapse & Agreement Lemmas -/

private theorem simQ_gdhKoskBundleOkSpec_eq (S : Setup) (P : Primitives) (u : Bytes)
    (ps : List (Nat × PrincipalEntry)) (spks : List ((Nat × Nat) × SpkBundleEntry))
    (opks : List ((Nat × Nat × Nat) × OpkEntry)) (advPows : List (Bytes × Bytes))
    (bundle : PreKeyBundleInput)
    (hPs : ps.length ≤ S.N_dh) (hSpks : spks.length ≤ S.N_dh) (hOpks : opks.length ≤ S.N_dh) :
    simulateQ (gapDhImplW P u) (gdhKoskBundleOkSpec primSigDdhOp ps spks opks advPows bundle) =
      simulateQ (primBaseImpl P)
        (SignalPqxdh.Security.FgGapDh.koskBundleOkPrim S ps spks opks advPows bundle) := by
  rw [sim_primBase_koskBundleOk P S ps spks opks advPows bundle hPs hSpks hOpks]
  dsimp only [gdhKoskBundleOkSpec, isGameSpkSpec, isGameOpkSpec, koskBundleOkPure,
    SignalPqxdh.Security.FgGapDh.isAdvRegisteredPows]
  have hOpk : simulateQ (gapDhImplW P u) (match bundle.opkB? with
      | none => pure true
      | some (_, opkPk) => do
        let gOpk ← anyPow8Spec primSigDdhOp (fun x => x.2.opkPk) opks opkPk
        if gOpk then pure true else isAdvPowRegSpec primSigDdhOp advPows opkPk) =
      pure (match bundle.opkB? with
        | none => true
        | some (_, opkPk) => (opks.any fun e => P.pow8 e.2.opkPk == P.pow8 opkPk) ||
            (advPows.any fun q => q.2 == P.pow8 opkPk)) := by
    cases bundle.opkB? with
    | none => rfl
    | some p =>
      simp only [simulateQ_bind, simM_anyPow8Spec P (gapDhImplW P u) (fun _ _ => simQ_prim_val P u), pure_bind]
      cases opks.any fun e => P.pow8 e.2.opkPk == P.pow8 p.2 <;> simp [simQ_isAdvPowRegSpec]
  have hSpk : simulateQ (gapDhImplW P u) (do
      let gSpk ← anyPow8Spec primSigDdhOp (fun e => e.2.spkPk) spks bundle.spkB
      let spkOk ← if gSpk then pure true else isAdvPowRegSpec primSigDdhOp advPows bundle.spkB
      if !spkOk then pure false
      else match bundle.opkB? with
        | none => pure true
        | some (_, opkPk) => do
          let gOpk ← anyPow8Spec primSigDdhOp (fun x => x.2.opkPk) opks opkPk
          if gOpk then pure true else isAdvPowRegSpec primSigDdhOp advPows opkPk) =
      pure (((spks.any fun e => P.pow8 e.2.spkPk == P.pow8 bundle.spkB) ||
          (advPows.any fun q => q.2 == P.pow8 bundle.spkB)) &&
        match bundle.opkB? with
        | none => true
        | some (_, opkPk) => (opks.any fun e => P.pow8 e.2.opkPk == P.pow8 opkPk) ||
            (advPows.any fun q => q.2 == P.pow8 opkPk)) := by
    simp only [simulateQ_bind, simM_anyPow8Spec P (gapDhImplW P u) (fun _ _ => simQ_prim_val P u), pure_bind]
    cases spks.any fun e => P.pow8 e.2.spkPk == P.pow8 bundle.spkB
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, simulateQ_bind, simQ_isAdvPowRegSpec, pure_bind]
      cases advPows.any fun q => q.2 == P.pow8 bundle.spkB
      · simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]; exact hOpk
    · simp only [↓reduceIte, Bool.true_or, Bool.true_and]; exact hOpk
  simp only [simulateQ_bind, simM_findHonestPrinSpec P (gapDhImplW P u) (fun _ _ => simQ_prim_val P u), pure_bind]
  cases (ps.find? fun e => P.pow8 bundle.ikB == P.pow8 e.2.ikAPk).isSome <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, Bool.true_or, simulateQ_bind,
      simQ_isAdvPowRegSpec, pure_bind]
  · cases advPows.any fun q => q.2 == P.pow8 bundle.ikB
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]; exact hSpk
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]; exact hSpk

private theorem simQ_lookupSpkSkPrim_eq (S : Setup) (P : Primitives) (u : Bytes)
    (spks : List ((Nat × Nat) × SpkBundleEntry)) (advPows : List (Bytes × Bytes)) (spkPk : Bytes)
    (hSpks : spks.length ≤ S.N_dh) :
    simulateQ (gapDhImplW P u) (lookupSpkSkSpec primSigDdhOp spks advPows spkPk) =
      simulateQ (primBaseImpl P)
        (SignalPqxdh.Security.FgGapDh.lookupSpkSkPrim S spks advPows spkPk) := by
  rw [simQ_lookupSpkSkSpec]
  dsimp only [SignalPqxdh.Security.FgGapDh.lookupSpkSkPrim]
  rw [simulateQ_bind, sim_primBase_primQ_val P (q := .pow8 _) rfl, pure_bind,
    simulateQ_bind, List.take_of_length_le hSpks,
    sim_primBase_findMPrim P _ (fun e => P.pow8 e.2.spkPk == P.pow8 spkPk)
      (fun e => by simp only [simulateQ_bind, sim_primBase_primQ_val P (q := .pow8 _) rfl, pure_bind, simulateQ_pure]),
    pure_bind]
  cases spks.find? (fun e => P.pow8 e.2.spkPk == P.pow8 spkPk) with
  | some _ => simp only [simulateQ_pure]
  | none => cases advPows.find? (fun q => q.2 == P.pow8 spkPk) <;> simp only [simulateQ_pure]

private theorem simQ_computeTwoSideOrPairPos_eq (P : Primitives) (u : Bytes)
    (sk1 sk2 pk1 pk2 : Bytes) :
    simulateQ (gapDhImpl P u)
      (SignalPqxdh.Security.liftGdhToSign
        (SignalPqxdh.Security.computeTwoSideOrPairPos sk1 sk2 pk1 pk2)) =
      pure (computePosPure P sk1 sk2 pk1 pk2) := by
  dsimp only [SignalPqxdh.Security.computeTwoSideOrPairPos,
    SignalPqxdh.Security.mkSecretPos, SignalPqxdh.Security.mkPairPos, computePosPure]
  split
  · simp only [simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_primQ_rhs_val P u (q := .x25519 ..) rfl,
      simQ_primQ_rhs_val P u (q := .isCanonical _) rfl, simulateQ_gapDhImpl_liftGdhToSign_pure, pure_bind]
  · split
    · simp only [simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_primQ_rhs_val P u (q := .x25519 ..) rfl,
        simQ_primQ_rhs_val P u (q := .isCanonical _) rfl, simulateQ_gapDhImpl_liftGdhToSign_pure, pure_bind]
    · simp only [simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_primQ_rhs_val P u (q := .pow8 _) rfl,
        simulateQ_gapDhImpl_liftGdhToSign_pure, pure_bind]

/-! ## 4. Per-Handler & Loop `EvalDistEq` Coupling -/

private def GdhLightCoupled (cfg : GdhCfg) (P : Primitives) (U V : Bytes)
    {S : Setup} (mOn mOff : Nat) (vs : GdhVMState S)
    (stA : FgKeyInd1KeyActiveSimState S) : Prop :=
  vs.stA = stripGdhState stA ∧
  GdhSimRel cfg P.isCanonical (guardedDdh P.isValidDhTriple) U V vs ∧
  FgListLen32 vs.stA.st1.sim.fgL ∧
  vs.stA.st1.sim.fgL.length ≤ mOn + mOff ∧
  vs.stA.sendOpkCnt ≤ mOn ∧
  (∀ p ∈ vs.stA.st1.sim.base.principals,
    p.2.secIKAsign = p.2.secIKA0 ∧ p.2.ikSignPk = p.2.ikAPk)

private theorem GdhLightCoupled.of_sameShadow_prin {cfg : GdhCfg} {P : Primitives} {U V : Bytes}
    {S : Setup} {mOn mOff : Nat} {vs : GdhVMState S}
    {stA stA' : FgKeyInd1KeyActiveSimState S}
    (hC : GdhCoupled cfg P U V S mOn mOff vs stA)
    {vs' : GdhVMState S}
    (hEq : vs'.stA = stripGdhState stA')
    (hPrin : ∀ p ∈ vs'.stA.st1.sim.base.principals,
      p.2.secIKAsign = p.2.secIKA0 ∧ p.2.ikSignPk = p.2.ikAPk)
    (hUV : vs'.U = vs.U ∧ vs'.V = vs.V ∧ vs'.Up = vs.Up := by exact ⟨rfl, rfl, rfl⟩)
    (hAdv : vs'.advCands = vs.advCands ∧ vs'.stA.st1.sim.advRoLog = vs.stA.st1.sim.advRoLog := by exact ⟨rfl, rfl⟩)
    (hRo : vs'.roCache = vs.roCache ∧ vs'.stA.st1.sim.rawRoCache = vs.stA.st1.sim.rawRoCache := by exact ⟨rfl, rfl⟩)
    (hFg : vs'.stA.st1.sim.fgL = vs.stA.st1.sim.fgL ∧ vs'.fgSessL = vs.fgSessL := by exact ⟨rfl, rfl⟩)
    (hOpk : vs'.stA.sendOpkCnt = vs.stA.sendOpkCnt := by rfl) :
    GdhLightCoupled cfg P U V (mOn + 1) mOff vs' stA' :=
  ⟨hEq, gdhSimRel_sameShadow hC.simRel hUV hAdv hRo hFg,
    hFg.1.symm ▸ hC.fgLen,
    hFg.1.symm ▸ Nat.le_trans hC.fgListLe (Nat.add_le_add_right (Nat.le_succ mOn) mOff),
    hOpk.symm ▸ Nat.le_trans hC.sendOpkLe (Nat.le_succ mOn), hPrin⟩

private theorem GdhLightCoupled.of_sameShadow {cfg : GdhCfg} {P : Primitives} {U V : Bytes}
    {S : Setup} {mOn mOff : Nat} {vs : GdhVMState S}
    {stA stA' : FgKeyInd1KeyActiveSimState S}
    (hC : GdhCoupled cfg P U V S mOn mOff vs stA)
    {vs' : GdhVMState S}
    (hEq : vs'.stA = stripGdhState stA')
    (hUV : vs'.U = vs.U ∧ vs'.V = vs.V ∧ vs'.Up = vs.Up := by exact ⟨rfl, rfl, rfl⟩)
    (hAdv : vs'.advCands = vs.advCands ∧ vs'.stA.st1.sim.advRoLog = vs.stA.st1.sim.advRoLog := by exact ⟨rfl, rfl⟩)
    (hRo : vs'.roCache = vs.roCache ∧ vs'.stA.st1.sim.rawRoCache = vs.stA.st1.sim.rawRoCache := by exact ⟨rfl, rfl⟩)
    (hFg : vs'.stA.st1.sim.fgL = vs.stA.st1.sim.fgL ∧ vs'.fgSessL = vs.fgSessL := by exact ⟨rfl, rfl⟩)
    (hOpk : vs'.stA.sendOpkCnt = vs.stA.sendOpkCnt := by rfl)
    (hPrinEq : vs'.stA.st1.sim.base.principals = vs.stA.st1.sim.base.principals := by rfl) :
    GdhLightCoupled cfg P U V (mOn + 1) mOff vs' stA' :=
  of_sameShadow_prin hC hEq (hPrinEq.symm ▸ hC.prinKeyEq) hUV hAdv hRo hFg hOpk

private structure CoupledStep (cfg : GdhCfg) (P : Primitives) (u U V : Bytes)
    {S : Setup} (b : QueryBudget) (mOn mOff : Nat) (gq : KeyIndQuery S)
    (vs : GdhVMState S) (stA : FgKeyInd1KeyActiveSimState S) : Prop where
  run :
    ∀ {β : Type} (kL : KeyIndResponse × GdhVMState S → ProbComp β)
      (kR : KeyIndResponse × FgKeyInd1KeyActiveSimState S → ProbComp β),
      (∀ resp vs' stA',
        GdhCoupled cfg P U V S
          (if isRoQuery gq then mOn else mOn + 1)
          (if isRoQuery gq then mOff + 1 else mOff) vs' stA' →
        EvalDistEq (kL (resp, vs')) (kR (resp, stA'))) →
      EvalDistEq
        (simulateQ (gapDhImplW P u)
          (gdhHandleSpec primSigDdhOp sigSignOp ddhOp cfg b vs gq) >>= kL)
        (simulateQ (gapDhImpl P u)
          (fgKeyInd1KeyActiveStep (cfg.toParams U V) S b.q_total gq stA) >>= kR)

private theorem coupledStep_of_light {cfg : GdhCfg} {P : Primitives} {u U V : Bytes}
    {S : Setup} {b : QueryBudget} {mOn mOff : Nat} {gq : KeyIndQuery S}
    {vs : GdhVMState S} {stA : FgKeyInd1KeyActiveSimState S}
    (hC : GdhCoupled cfg P U V S mOn mOff vs stA)
    (hLight : ∀ {β : Type}
      (kL : KeyIndResponse × GdhVMState S → ProbComp β)
      (kR : KeyIndResponse × FgKeyInd1KeyActiveSimState S → ProbComp β),
      (∀ resp vs' stA',
        GdhLightCoupled cfg P U V
          (if isRoQuery gq then mOn else mOn + 1)
          (if isRoQuery gq then mOff + 1 else mOff) vs' stA' →
        (resp, vs') ∈ support (simulateQ (gapDhImplW P u)
          (gdhHandleSpec primSigDdhOp sigSignOp ddhOp cfg b vs gq)) →
        EvalDistEq (kL (resp, vs')) (kR (resp, stA'))) →
      EvalDistEq
        (simulateQ (gapDhImplW P u)
          (gdhHandleSpec primSigDdhOp sigSignOp ddhOp cfg b vs gq) >>= kL)
        (simulateQ (gapDhImpl P u)
          (fgKeyInd1KeyActiveStep (cfg.toParams U V) S b.q_total gq stA) >>= kR)) :
    CoupledStep cfg P u U V b mOn mOff gq vs stA := by
  refine ⟨fun kL kR hK => ?_⟩
  apply hLight
  intro resp vs' stA' ⟨hEq, hSim, hFg, hFgLen, hOpk, hPrin⟩ hMemSim
  have hMem : (resp, vs') ∈ support (gdhHandleSpec primSigDdhOp sigSignOp ddhOp cfg b vs gq) :=
    mem_support_of_simulateQ (gapDhImplW P u) _ hMemSim
  have ⟨hSt', hRU'⟩ := gdhHandleSpec_support_inv cfg S b hC.structInv hC.respUsed gq hMem
  exact hK resp vs' stA' ⟨hEq, hSt', hRU', hSim, hFg, hFgLen, hOpk, hPrin⟩

private theorem gdhCoupled_toLight_same_on {cfg : GdhCfg} {P : Primitives} {U V : Bytes}
    {S : Setup} {mOn mOff : Nat} {vs : GdhVMState S} {stA : FgKeyInd1KeyActiveSimState S}
    (hC : GdhCoupled cfg P U V S mOn mOff vs stA) :
    GdhLightCoupled cfg P U V (mOn + 1) mOff vs stA :=
  ⟨hC.stEq, hC.simRel, hC.fgLen,
    Nat.le_trans hC.fgListLe (Nat.add_le_add_right (Nat.le_succ mOn) mOff),
    Nat.le_trans hC.sendOpkLe (Nat.le_succ mOn), hC.prinKeyEq⟩

private theorem coupledStep_of_pure {cfg : GdhCfg} {P : Primitives} {u U V : Bytes}
    {S : Setup} {b : QueryBudget} {mOn mOff : Nat} {gq : KeyIndQuery S}
    {vs vs' : GdhVMState S} {stA stA' : FgKeyInd1KeyActiveSimState S} {resp : KeyIndResponse}
    (hC : GdhCoupled cfg P U V S mOn mOff vs stA)
    (hL : simulateQ (gapDhImplW P u) (gdhHandleSpec primSigDdhOp sigSignOp ddhOp cfg b vs gq) =
      pure (resp, vs'))
    (hR : simulateQ (gapDhImpl P u) (fgKeyInd1KeyActiveStep (cfg.toParams U V) S b.q_total gq stA) =
      pure (resp, stA'))
    (hLight : GdhLightCoupled cfg P U V
      (if isRoQuery gq then mOn else mOn + 1)
      (if isRoQuery gq then mOff + 1 else mOff) vs' stA') :
    CoupledStep cfg P u U V b mOn mOff gq vs stA := by
  refine coupledStep_of_light hC fun kL kR hK => ?_
  rw [hL, hR, pure_bind, pure_bind]
  exact hK resp vs' stA' hLight (by rw [hL, mem_support_pure_iff])

private theorem coupledStep_of_bind4 {cfg : GdhCfg} {P : Primitives} {u U V : Bytes}
    {S : Setup} {b : QueryBudget} {mOn mOff : Nat} {gq : KeyIndQuery S}
    {vs : GdhVMState S} {stA : FgKeyInd1KeyActiveSimState S}
    {α1 α2 α3 α4 : Type}
    {mx1 my1 : ProbComp α1} {mx2 my2 : ProbComp α2} {mx3 my3 : ProbComp α3} {mx4 my4 : ProbComp α4}
    {fResp : α1 → α2 → α3 → α4 → KeyIndResponse}
    {fL : α1 → α2 → α3 → α4 → GdhVMState S}
    {fR : α1 → α2 → α3 → α4 → FgKeyInd1KeyActiveSimState S}
    (hC : GdhCoupled cfg P U V S mOn mOff vs stA)
    (h1 : EvalDistEq mx1 my1) (h2 : EvalDistEq mx2 my2)
    (h3 : EvalDistEq mx3 my3) (h4 : EvalDistEq mx4 my4)
    (hL : simulateQ (gapDhImplW P u) (gdhHandleSpec primSigDdhOp sigSignOp ddhOp cfg b vs gq) =
      mx1 >>= fun a1 => mx2 >>= fun a2 => mx3 >>= fun a3 => mx4 >>= fun a4 =>
        pure (fResp a1 a2 a3 a4, fL a1 a2 a3 a4))
    (hR : simulateQ (gapDhImpl P u) (fgKeyInd1KeyActiveStep (cfg.toParams U V) S b.q_total gq stA) =
      my1 >>= fun a1 => my2 >>= fun a2 => my3 >>= fun a3 => my4 >>= fun a4 =>
        pure (fResp a1 a2 a3 a4, fR a1 a2 a3 a4))
    (hLight : ∀ a1 a2 a3 a4, GdhLightCoupled cfg P U V
      (if isRoQuery gq then mOn else mOn + 1)
      (if isRoQuery gq then mOff + 1 else mOff) (fL a1 a2 a3 a4) (fR a1 a2 a3 a4)) :
    CoupledStep cfg P u U V b mOn mOff gq vs stA := by
  refine coupledStep_of_light hC fun kL kR hK => ?_
  rw [hL, hR]
  simp only [bind_assoc, pure_bind]
  refine evalDistEq_bind_of_support_l h1 fun a1 ha1 =>
    evalDistEq_bind_of_support_l h2 fun a2 ha2 =>
      evalDistEq_bind_of_support_l h3 fun a3 ha3 =>
        evalDistEq_bind_of_support_l h4 fun a4 ha4 => ?_
  refine hK _ _ _ (hLight a1 a2 a3 a4) ?_
  rw [hL]
  exact (mem_support_bind_iff _ _ _).mpr ⟨a1, ha1,
    (mem_support_bind_iff _ _ _).mpr ⟨a2, ha2,
      (mem_support_bind_iff _ _ _).mpr ⟨a3, ha3,
        (mem_support_bind_iff _ _ _).mpr ⟨a4, ha4, by rw [mem_support_pure_iff]⟩⟩⟩⟩

private theorem gdhSimRel_uv {cfg : GdhCfg} {P : Primitives} {U V : Bytes} {S : Setup}
    {vs : GdhVMState S}
    (hRel : GdhSimRel cfg P.isCanonical (guardedDdh P.isValidDhTriple) U V vs) :
    vs.U = (cfg.toParams U V).U ∧ vs.V = (cfg.toParams U V).V ∧
      vs.Up = (cfg.toParams U V).Up := by
  cases hRel with
  | mk hUV _ _ _ _ _ => exact hUV

private theorem coupled_initPrin {cfg : GdhCfg} {P : Primitives} {u U V : Bytes}
    {S : Setup} {b : QueryBudget} {mOn mOff : Nat}
    {vs : GdhVMState S} {stA : FgKeyInd1KeyActiveSimState S}
    (hC : GdhCoupled cfg P U V S mOn mOff vs stA) (hTot : mOn + mOff < b.q_total)
    (uId : Fin S.N_id) :
    CoupledStep cfg P u U V b mOn mOff (.initPrin uId) vs stA := by
  refine coupledStep_of_light hC fun kL kR hK => ?_
  dsimp only [isRoQuery, Bool.false_eq_true, ↓reduceIte] at hK ⊢
  have hUV := gdhSimRel_uv hC.simRel
  have hIdx : (vs.stA.st1.sim.base.principals.length == effIdx cfg.prinIdx b) =
      (vs.stA.st1.sim.base.principals.length == cfg.prinIdx) :=
    effIdx_eq_iff (Nat.le_trans hC.structInv.prinLen (Nat.le_trans (Nat.le_add_right mOn mOff) (Nat.le_of_lt hTot)))
  have hPrinEq : vs.stA.st1.sim.base.principals = stA.st1.sim.base.principals := by rw [hC.stEq]; rfl
  dsimp only [gdhHandleSpec, gdhHandleInitPrinSpec, fgKeyInd1KeyActiveStep,
    SignalPqxdh.Delta.KeyInd1KeyActiveShallow.fgInitPrin1KeyActiveGdh, GdhCfg.toParams]
  rw [← hPrinEq, ← list_isSome_find?_eq_any]
  cases hFind : vs.stA.st1.sim.base.principals.find? (fun x => x.1 == uId.val) with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, bind_assoc,
      simulateQ_gapDhImpl_unifGdhSign]
    refine evalDistEq_bind_of_support_l (evalDistEq_gapDhImplW_sampleBytes_32 P u) fun sk0 hSk0 => ?_
    rw [simQ_prim_val P u (q := .x25519Base _) rfl, pure_bind, simulateQ_pure, pure_bind,
      simQ_primGdhSignQ_val P u (q := .x25519Base _) rfl, pure_bind, simulateQ_pure, pure_bind]
    have hUpEq : (cfg.toParams U V).Up = vs.Up := hUV.2.2.symm
    dsimp only [GdhCfg.toParams] at hUpEq; rw [hIdx, hUpEq]
    refine hK _ _ _ (GdhLightCoupled.of_sameShadow_prin hC (by rw [hC.stEq]; rfl) (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hTl; exact ⟨rfl, rfl⟩; exact hC.prinKeyEq p hTl)) ?_
    dsimp only [gdhHandleSpec, gdhHandleInitPrinSpec]; rw [hFind]; simp only [simulateQ_bind]
    refine (mem_support_bind_iff _ _ _).mpr ⟨sk0, hSk0, ?_⟩
    simp only [simQ_prim_val P u (q := .x25519Base _) rfl, pure_bind, simulateQ_pure, mem_support_pure_iff, hIdx]
  | some _ =>
    simp only [Option.isSome_some, ↓reduceIte, simulateQ_pure, pure_bind]
    refine hK _ _ _ (gdhCoupled_toLight_same_on hC) ?_
    dsimp only [gdhHandleSpec, gdhHandleInitPrinSpec]; rw [hFind]; simp only [simulateQ_pure, mem_support_pure_iff]

private theorem coupled_corruptIK {cfg : GdhCfg} {P : Primitives} {u U V : Bytes}
    {S : Setup} {b : QueryBudget} {mOn mOff : Nat}
    {vs : GdhVMState S} {stA : FgKeyInd1KeyActiveSimState S}
    (hC : GdhCoupled cfg P U V S mOn mOff vs stA) (uId : Fin S.N_id) :
    CoupledStep cfg P u U V b mOn mOff (.corruptIK uId) vs stA := by
  have hPrinEq : vs.stA.st1.sim.base.principals = stA.st1.sim.base.principals := by rw [hC.stEq]; rfl
  cases hFind : vs.stA.st1.sim.base.principals.find? (fun x => x.1 == uId.val) with
  | none =>
    exact coupledStep_of_pure hC
      (by dsimp only [gdhHandleSpec, gdhHandleCorruptIKSpec]; rw [hFind]; simp only [simulateQ_pure]; rfl)
      (by dsimp only [fgKeyInd1KeyActiveStep, SignalPqxdh.Delta.KeyInd1KeyActiveShallow.liftSimStep1KeyActive,
            SignalPqxdh.Security.fgKeyIndStep]
          rw [← hPrinEq, hFind]; simp only [simulateQ_bind, simulateQ_gapDhImpl_liftGdhToSign_pure, pure_bind, simulateQ_pure])
      (gdhCoupled_toLight_same_on hC)
  | some p =>
    have hPe := hC.prinKeyEq p (List.mem_of_find?_eq_some hFind)
    have hFindR : stA.st1.sim.base.principals.find? (fun x => x.1 == uId.val) = some p := by
      rw [← hPrinEq, hFind]
    exact coupledStep_of_pure hC
      (by dsimp only [gdhHandleSpec, gdhHandleCorruptIKSpec]; rw [hFind]; simp only [simulateQ_pure]; rfl)
      (by dsimp only [fgKeyInd1KeyActiveStep, SignalPqxdh.Delta.KeyInd1KeyActiveShallow.liftSimStep1KeyActive,
            SignalPqxdh.Security.fgKeyIndStep]
          rw [hFindR]; dsimp only; rw [hPe.1]
          simp only [simulateQ_bind, simulateQ_gapDhImpl_liftGdhToSign_pure, pure_bind, simulateQ_pure]; rfl)
      (GdhLightCoupled.of_sameShadow_prin hC
        (by rw [hC.stEq]; rfl)
        (fun q hq => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq; split <;> exact hC.prinKeyEq x hx))

private theorem coupled_genSPK {cfg : GdhCfg} {P : Primitives} {u U V : Bytes}
    {S : Setup} {b : QueryBudget} {mOn mOff : Nat}
    {vs : GdhVMState S} {stA : FgKeyInd1KeyActiveSimState S}
    (hC : GdhCoupled cfg P U V S mOn mOff vs stA) (hTot : mOn + mOff < b.q_total)
    (uId : Fin S.N_id) (j : Fin S.N_recv) :
    CoupledStep cfg P u U V b mOn mOff (.genSPK uId j) vs stA := by
  have hUV := gdhSimRel_uv hC.simRel
  have hIdx : (vs.stA.st1.sim.base.spkBundles.length == effIdx cfg.spkIdx b) =
      (vs.stA.st1.sim.base.spkBundles.length == cfg.spkIdx) :=
    effIdx_eq_iff (Nat.le_trans hC.structInv.spkLen (Nat.le_trans (Nat.le_add_right mOn mOff) (Nat.le_of_lt hTot)))
  have hResEq : vs.stA.resolvedPrin? = stA.resolvedPrin? := by rw [hC.stEq]; rfl
  have hSpkEq : vs.stA.st1.sim.base.spkBundles = stA.st1.sim.base.spkBundles := by rw [hC.stEq]; rfl
  have hPrinEq : vs.stA.st1.sim.base.principals = stA.st1.sim.base.principals := by rw [hC.stEq]; rfl
  have hSigBEq : vs.stA.st1.sigBudget = stA.st1.sigBudget := by rw [hC.stEq]; rfl
  have hSpkFindEq :
      stA.st1.sim.base.spkBundles.any (fun x => x.1 == (uId.val, j.val)) =
      (vs.stA.st1.sim.base.spkBundles.find? (fun x => x.1 == (uId.val, j.val))).isSome := by
    rw [← hSpkEq, list_isSome_find?_eq_any]
  have hOptEq : SignalPqxdh.Delta.KeyInd1KeyActiveShallow.optNatMatches stA.resolvedPrin? uId.val =
      SignalPqxdh.Delta.KeyInd1KeyActiveShallow.optNatMatches vs.stA.resolvedPrin? uId.val := by
    rw [hResEq]
  cases hSpk : vs.stA.st1.sim.base.spkBundles.find? (fun x => x.1 == (uId.val, j.val)) with
  | some _ =>
    exact coupledStep_of_pure hC
      (by dsimp only [gdhHandleSpec, gdhHandleGenSPKSpec]; rw [hSpk]; simp only [simulateQ_pure]; rfl)
      (by dsimp only [fgKeyInd1KeyActiveStep, SignalPqxdh.Delta.KeyInd1KeyActiveShallow.fgGenSPK1KeyActiveGdh,
            SignalPqxdh.Delta.KeyInd1KeyActiveShallow.liftSimStep1KeyActive,
            SignalPqxdh.Delta.KeyInd1KeyActiveShallow.fgGenSpkActiveGdh]
          rw [hOptEq, hSpkFindEq, hSpk]
          cases SignalPqxdh.Delta.KeyInd1KeyActiveShallow.optNatMatches vs.stA.resolvedPrin? uId.val <;>
            simp only [Option.isSome_some, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
              simulateQ_gapDhImpl_liftGdhToSign_pure, pure_bind, simulateQ_pure])
      (gdhCoupled_toLight_same_on hC)
  | none =>
    cases hFind : vs.stA.st1.sim.base.principals.find? (fun x => x.1 == uId.val) with
    | none =>
      exact coupledStep_of_pure hC
        (by dsimp only [gdhHandleSpec, gdhHandleGenSPKSpec]; rw [hSpk, hFind]; simp only [simulateQ_pure]; rfl)
        (by dsimp only [fgKeyInd1KeyActiveStep, SignalPqxdh.Delta.KeyInd1KeyActiveShallow.fgGenSPK1KeyActiveGdh,
              SignalPqxdh.Delta.KeyInd1KeyActiveShallow.liftSimStep1KeyActive,
              SignalPqxdh.Delta.KeyInd1KeyActiveShallow.fgGenSpkActiveGdh]
            rw [hOptEq, hSpkFindEq, hSpk, ← hPrinEq, hFind]
            cases SignalPqxdh.Delta.KeyInd1KeyActiveShallow.optNatMatches vs.stA.resolvedPrin? uId.val <;>
              simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
                simulateQ_gapDhImpl_liftGdhToSign_pure, pure_bind, simulateQ_pure])
        (gdhCoupled_toLight_same_on hC)
    | some p =>
      have hFindR : stA.st1.sim.base.principals.find? (fun x => x.1 == uId.val) = some p := by rw [← hPrinEq, hFind]
      have hPe := hC.prinKeyEq p (List.mem_of_find?_eq_some hFind)
      have hVEq : (if cfg.swapUV = true then U else V) = vs.V := hUV.2.1.symm
      cases hRes : SignalPqxdh.Delta.KeyInd1KeyActiveShallow.optNatMatches vs.stA.resolvedPrin? uId.val
      · apply coupledStep_of_bind4 hC
          (evalDistEq_gapDhImplW_sampleBytes_32 P u) (evalDistEq_gapDhImplW_sampleBytes_64 P u)
          (evalDistEq_gapDhImplW_sampleBytes_64 P u) (evalDistEq_gapDhImplW_sampleBytes_64 P u)
        · dsimp only [gdhHandleSpec, gdhHandleGenSPKSpec, sampleKemKeyGenSpec]
          rw [hSpk, hFind, hRes]
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
            simQ_prim_val P u (q := .x25519Base _) rfl, simQ_prim_val P u (q := .sigSign ..) rfl,
            simQ_prim_val P u (q := .kemKeyGen _) rfl, simulateQ_pure, pure_bind, bind_assoc, hIdx]; rfl
        · dsimp only [fgKeyInd1KeyActiveStep, SignalPqxdh.Delta.KeyInd1KeyActiveShallow.fgGenSPK1KeyActiveGdh,
            SignalPqxdh.Delta.KeyInd1KeyActiveShallow.liftSimStep1KeyActive,
            SignalPqxdh.Delta.KeyInd1KeyActiveShallow.fgGenSpkActiveGdh, GdhCfg.toParams]
          rw [← hResEq, hRes, hSpkFindEq, hSpk, hFindR]
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
            simulateQ_gapDhImpl_liftGdhToSign_bind, simulateQ_gapDhImpl_liftGdhToSign_unifGdh,
            simQ_primQ_rhs_val P u (q := .x25519Base _) rfl, simQ_primQ_rhs_val P u (q := .sigSign ..) rfl,
            simQ_primQ_rhs_val P u (q := .kemKeyGen _) rfl, simulateQ_gapDhImpl_liftGdhToSign_pure,
            simulateQ_pure, pure_bind, bind_assoc, ← hSpkEq, hVEq, hPe.1]; rfl
        · intro _ _ _ _; exact GdhLightCoupled.of_sameShadow hC (by rw [hC.stEq]; rfl)
      · cases hB0 : (vs.stA.st1.sigBudget == 0)
        · have hB0R : (stA.st1.sigBudget == 0) = false := by rw [← hSigBEq, hB0]
          apply coupledStep_of_bind4 hC
            (evalDistEq_gapDhImplW_sampleBytes_32 P u) EvalDistEq.rfl
            (evalDistEq_gapDhImplW_sampleBytes_64 P u) EvalDistEq.rfl
          · dsimp only [gdhHandleSpec, gdhHandleGenSPKSpec, sampleKemKeyGenSpec]
            rw [hSpk, hFind, hRes, hB0]
            simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
              simQ_prim_val P u (q := .x25519Base _) rfl, simQ_prim_val P u (q := .kemKeyGen _) rfl,
              simulateQ_gapDhImplW_sig, gapDhSigImpl_apply, simulateQ_pure, pure_bind, bind_assoc, hIdx]; rfl
          · dsimp only [fgKeyInd1KeyActiveStep, SignalPqxdh.Delta.KeyInd1KeyActiveShallow.fgGenSPK1KeyActiveGdh,
              GdhCfg.toParams]
            rw [← hResEq, hRes, hSpkFindEq, hSpk, hFindR, hB0R]
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
              simulateQ_gapDhImpl_unifGdhSign, simQ_primGdhSignQ_val P u (q := .x25519Base _) rfl,
              simQ_primGdhSignQ_val P u (q := .kemKeyGen _) rfl, simulateQ_gapDhImpl_sigChalQ,
              gapDhSigImpl_apply, simulateQ_pure, pure_bind, bind_assoc, ← hSpkEq, hVEq]; rfl
          · intro _ _ _ _; exact GdhLightCoupled.of_sameShadow hC (by rw [hC.stEq]; rfl)
        · have hB0R : (stA.st1.sigBudget == 0) = true := by rw [← hSigBEq, hB0]
          exact coupledStep_of_pure hC
            (by dsimp only [gdhHandleSpec, gdhHandleGenSPKSpec]
                rw [hSpk, hFind, hRes, hB0]; simp only [Bool.true_and, ↓reduceIte, simulateQ_pure]; rfl)
            (by dsimp only [fgKeyInd1KeyActiveStep, SignalPqxdh.Delta.KeyInd1KeyActiveShallow.fgGenSPK1KeyActiveGdh]
                rw [← hResEq, hRes, hSpkFindEq, hSpk, hFindR, hB0R]
                simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, simulateQ_pure])
            (gdhCoupled_toLight_same_on hC)

private theorem coupled_genOPK {cfg : GdhCfg} {P : Primitives} {u U V : Bytes}
    {S : Setup} {b : QueryBudget} {mOn mOff : Nat}
    {vs : GdhVMState S} {stA : FgKeyInd1KeyActiveSimState S}
    (hC : GdhCoupled cfg P U V S mOn mOff vs stA) (hTot : mOn + mOff < b.q_total)
    (uId : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) :
    CoupledStep cfg P u U V b mOn mOff (.genOPK uId j o) vs stA := by
  refine coupledStep_of_light hC fun kL kR hK => ?_
  dsimp only [isRoQuery, Bool.false_eq_true, ↓reduceIte] at hK ⊢
  have hUV := gdhSimRel_uv hC.simRel
  have hIdx : (vs.stA.st1.sim.base.opkEntries.length == effIdx cfg.opkIdx b) =
      (vs.stA.st1.sim.base.opkEntries.length == cfg.opkIdx) :=
    effIdx_eq_iff (Nat.le_trans hC.structInv.opkLen (Nat.le_trans (Nat.le_add_right mOn mOff) (Nat.le_of_lt hTot)))
  have hOpkEq : vs.stA.st1.sim.base.opkEntries = stA.st1.sim.base.opkEntries := by rw [hC.stEq]; rfl
  dsimp only [gdhHandleSpec, gdhHandleGenOPKSpec, fgKeyInd1KeyActiveStep,
    SignalPqxdh.Delta.KeyInd1KeyActiveShallow.fgGenOPKActiveGdh, GdhCfg.toParams]
  rw [← hOpkEq, ← list_isSome_find?_eq_any]
  cases hOpk : vs.stA.st1.sim.base.opkEntries.find? (fun x => x.1 == (uId.val, j.val, o.val)) with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, bind_assoc,
      simulateQ_gapDhImpl_unifGdhSign]
    refine evalDistEq_bind_of_support_l (evalDistEq_gapDhImplW_sampleBytes_32 P u) fun sk0 hSk0 => ?_
    rw [simQ_prim_val P u (q := .x25519Base _) rfl, pure_bind, simulateQ_pure, pure_bind,
      simQ_primGdhSignQ_val P u (q := .x25519Base _) rfl, pure_bind, simulateQ_pure, pure_bind]
    have hVEq : (if cfg.swapUV = true then U else V) = vs.V := hUV.2.1.symm
    rw [hIdx, hVEq]
    refine hK _ _ _ (GdhLightCoupled.of_sameShadow hC (by rw [hC.stEq]; rfl)) ?_
    dsimp only [gdhHandleSpec, gdhHandleGenOPKSpec]; rw [hOpk]; simp only [simulateQ_bind]
    refine (mem_support_bind_iff _ _ _).mpr ⟨sk0, hSk0, ?_⟩
    simp only [simQ_prim_val P u (q := .x25519Base _) rfl, pure_bind, simulateQ_pure, mem_support_pure_iff, hIdx]
  | some _ =>
    simp only [Option.isSome_some, ↓reduceIte, simulateQ_pure, pure_bind]
    refine hK _ _ _ (gdhCoupled_toLight_same_on hC) ?_
    dsimp only [gdhHandleSpec, gdhHandleGenOPKSpec]; rw [hOpk]; simp only [simulateQ_pure, mem_support_pure_iff]

private theorem coupled_registerKey {cfg : GdhCfg} {P : Primitives} {u U V : Bytes}
    {S : Setup} {b : QueryBudget} {mOn mOff : Nat}
    {vs : GdhVMState S} {stA : FgKeyInd1KeyActiveSimState S}
    (hC : GdhCoupled cfg P U V S mOn mOff vs stA) (sk : Bytes) :
    CoupledStep cfg P u U V b mOn mOff (.registerKey sk) vs stA := by
  cases hLen : (sk.length != 32)
  · exact coupledStep_of_pure hC
      (by dsimp only [gdhHandleSpec, gdhHandleRegisterKeySpec]; rw [hLen]
          simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
            simQ_prim_val P u (q := .x25519Base _) rfl, simQ_prim_val P u (q := .pow8 _) rfl,
            simulateQ_pure, pure_bind]; rfl)
      (by dsimp only [fgKeyInd1KeyActiveStep, SignalPqxdh.Delta.KeyInd1KeyActiveShallow.liftSimStep1KeyActive,
            SignalPqxdh.Security.fgKeyIndStep]; rw [hLen]
          simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
            simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_primQ_rhs_val P u (q := .x25519Base _) rfl,
            simQ_primQ_rhs_val P u (q := .pow8 _) rfl, simulateQ_gapDhImpl_liftGdhToSign_pure,
            simulateQ_pure, pure_bind]; rfl)
      (GdhLightCoupled.of_sameShadow hC (by rw [hC.stEq]; rfl))
  · exact coupledStep_of_pure hC
      (by dsimp only [gdhHandleSpec, gdhHandleRegisterKeySpec]; rw [hLen]; simp only [↓reduceIte, simulateQ_pure]; rfl)
      (by dsimp only [fgKeyInd1KeyActiveStep, SignalPqxdh.Delta.KeyInd1KeyActiveShallow.liftSimStep1KeyActive,
            SignalPqxdh.Security.fgKeyIndStep]; rw [hLen]
          simp only [↓reduceIte, simulateQ_bind, simulateQ_gapDhImpl_liftGdhToSign_pure, simulateQ_pure, pure_bind])
      (gdhCoupled_toLight_same_on hC)

private theorem coupled_revealSpkSk {cfg : GdhCfg} {P : Primitives} {u U V : Bytes}
    {S : Setup} {b : QueryBudget} {mOn mOff : Nat}
    {vs : GdhVMState S} {stA : FgKeyInd1KeyActiveSimState S}
    (hC : GdhCoupled cfg P U V S mOn mOff vs stA) (uId : Fin S.N_id) (j : Fin S.N_recv) :
    CoupledStep cfg P u U V b mOn mOff (.revealSpkSk uId j) vs stA := by
  have hSpkEq : vs.stA.st1.sim.base.spkBundles = stA.st1.sim.base.spkBundles := by rw [hC.stEq]; rfl
  cases hFind : vs.stA.st1.sim.base.spkBundles.find? (fun x => x.1 == (uId.val, j.val)) with
  | none =>
    exact coupledStep_of_pure hC
      (by dsimp only [gdhHandleSpec, gdhHandleRevealSpkSkSpec]; rw [hFind]; simp only [simulateQ_pure]; rfl)
      (by dsimp only [fgKeyInd1KeyActiveStep, SignalPqxdh.Delta.KeyInd1KeyActiveShallow.liftSimStep1KeyActive,
            SignalPqxdh.Security.fgKeyIndStep]; rw [← hSpkEq, hFind]
          simp only [simulateQ_bind, simulateQ_gapDhImpl_liftGdhToSign_pure, simulateQ_pure, pure_bind])
      (gdhCoupled_toLight_same_on hC)
  | some p =>
    exact coupledStep_of_pure hC
      (by dsimp only [gdhHandleSpec, gdhHandleRevealSpkSkSpec]; rw [hFind]; simp only [simulateQ_pure]; rfl)
      (by dsimp only [fgKeyInd1KeyActiveStep, SignalPqxdh.Delta.KeyInd1KeyActiveShallow.liftSimStep1KeyActive,
            SignalPqxdh.Security.fgKeyIndStep]; rw [← hSpkEq, hFind]
          simp only [simulateQ_bind, simulateQ_gapDhImpl_liftGdhToSign_pure, simulateQ_pure, pure_bind]; rfl)
      (GdhLightCoupled.of_sameShadow hC (by rw [hC.stEq]; rfl))

private theorem coupled_testSession {cfg : GdhCfg} {P : Primitives} {u U V : Bytes}
    {S : Setup} {b : QueryBudget} {mOn mOff : Nat}
    {vs : GdhVMState S} {stA : FgKeyInd1KeyActiveSimState S}
    (hC : GdhCoupled cfg P U V S mOn mOff vs stA) (sid : SessionId S) :
    CoupledStep cfg P u U V b mOn mOff (.testSession sid) vs stA := by
  have hSessEq : vs.stA.st1.sim.base.sessions = stA.st1.sim.base.sessions.map stripGdhEntry := by rw [hC.stEq]; rfl
  have hRespEq : vs.stA.st1.sim.base.respSessions = stA.st1.sim.base.respSessions := by rw [hC.stEq]; rfl
  have hSecbEq : vs.stA.st1.sim.base.secb = stA.st1.sim.base.secb := by rw [hC.stEq]; rfl
  cases hFind : stA.st1.sim.base.sessions.find? (fun e => e.sid == sid) with
  | none =>
    have hFindL : vs.stA.st1.sim.base.sessions.find? (fun e => e.sid == sid) = none := by
      rw [hSessEq, list_find?_map_stripGdhEntry, hFind]; rfl
    cases hR : stA.st1.sim.base.respSessions.find? (fun r => r.sid == sid) with
    | none =>
      have hTest : SignalPqxdh.isKeyIndSessionTestable stA.st1.sim.base sid = false := by
        dsimp only [SignalPqxdh.isKeyIndSessionTestable]; rw [hFind, hR]
      exact coupledStep_of_pure hC
        (by dsimp only [gdhHandleSpec, gdhHandleTestSessSpec]; rw [hFindL, hRespEq, hR]; simp only [simulateQ_pure]; rfl)
        (by dsimp only [fgKeyInd1KeyActiveStep, SignalPqxdh.Delta.KeyInd1KeyActiveShallow.liftSimStep1KeyActive,
              SignalPqxdh.Security.fgKeyIndStep]
            rw [hTest]; simp only [Bool.not_false, ↓reduceIte, simulateQ_bind,
              simulateQ_gapDhImpl_liftGdhToSign_pure, simulateQ_pure, pure_bind])
        (gdhCoupled_toLight_same_on hC)
    | some r =>
      cases hCond : (r.senderHonest && !r.tested && !r.revealed)
      · have hTest : SignalPqxdh.isKeyIndSessionTestable stA.st1.sim.base sid = false := by
          dsimp only [SignalPqxdh.isKeyIndSessionTestable]; rw [hFind, hR]; exact hCond
        exact coupledStep_of_pure hC
          (by dsimp only [gdhHandleSpec, gdhHandleTestSessSpec]; rw [hFindL, hRespEq, hR]
              dsimp only; rw [hCond]; simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_pure]; rfl)
          (by dsimp only [fgKeyInd1KeyActiveStep, SignalPqxdh.Delta.KeyInd1KeyActiveShallow.liftSimStep1KeyActive,
                SignalPqxdh.Security.fgKeyIndStep]
              rw [hTest]; simp only [Bool.not_false, ↓reduceIte, simulateQ_bind,
                simulateQ_gapDhImpl_liftGdhToSign_pure, simulateQ_pure, pure_bind])
          (gdhCoupled_toLight_same_on hC)
      · have hTest : SignalPqxdh.isKeyIndSessionTestable stA.st1.sim.base sid = true := by
          dsimp only [SignalPqxdh.isKeyIndSessionTestable]; rw [hFind, hR]; exact hCond
        exact coupledStep_of_pure hC
          (by dsimp only [gdhHandleSpec, gdhHandleTestSessSpec]; rw [hFindL, hRespEq, hR]
              dsimp only; rw [hCond]; simp only [↓reduceIte, simulateQ_pure]; rfl)
          (by dsimp only [fgKeyInd1KeyActiveStep, SignalPqxdh.Delta.KeyInd1KeyActiveShallow.liftSimStep1KeyActive,
                SignalPqxdh.Security.fgKeyIndStep]
              rw [hTest, hFind, hR]; dsimp only; rw [hSecbEq]
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
                simulateQ_gapDhImpl_liftGdhToSign_pure, simulateQ_pure, pure_bind]; rfl)
          (GdhLightCoupled.of_sameShadow hC (by rw [hC.stEq]; rfl))
  | some s =>
    have hFindL : vs.stA.st1.sim.base.sessions.find? (fun e => e.sid == sid) = some (stripGdhEntry s) := by
      rw [hSessEq, list_find?_map_stripGdhEntry, hFind]; rfl
    cases hCond : (s.fresh && !s.tested && !s.revealed)
    · have hTest : SignalPqxdh.isKeyIndSessionTestable stA.st1.sim.base sid = false := by
        dsimp only [SignalPqxdh.isKeyIndSessionTestable]; rw [hFind]; exact hCond
      exact coupledStep_of_pure hC
        (by dsimp only [gdhHandleSpec, gdhHandleTestSessSpec]; rw [hFindL]; dsimp only [stripGdhEntry, stripProv]
            rw [hCond]; simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_pure]; rfl)
        (by dsimp only [fgKeyInd1KeyActiveStep, SignalPqxdh.Delta.KeyInd1KeyActiveShallow.liftSimStep1KeyActive,
              SignalPqxdh.Security.fgKeyIndStep]
            rw [hTest]; simp only [Bool.not_false, ↓reduceIte, simulateQ_bind,
              simulateQ_gapDhImpl_liftGdhToSign_pure, simulateQ_pure, pure_bind])
        (gdhCoupled_toLight_same_on hC)
    · have hTest : SignalPqxdh.isKeyIndSessionTestable stA.st1.sim.base sid = true := by
        dsimp only [SignalPqxdh.isKeyIndSessionTestable]; rw [hFind]; exact hCond
      exact coupledStep_of_pure hC
        (by dsimp only [gdhHandleSpec, gdhHandleTestSessSpec]; rw [hFindL]; dsimp only [stripGdhEntry, stripProv]
            rw [hCond]; simp only [↓reduceIte, simulateQ_pure]; rfl)
        (by dsimp only [fgKeyInd1KeyActiveStep, SignalPqxdh.Delta.KeyInd1KeyActiveShallow.liftSimStep1KeyActive,
              SignalPqxdh.Security.fgKeyIndStep]
            rw [hTest, hFind]; dsimp only; rw [hSecbEq]
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
              simulateQ_gapDhImpl_liftGdhToSign_pure, simulateQ_pure, pure_bind]; rfl)
        (GdhLightCoupled.of_sameShadow hC (by rw [hC.stEq]; dsimp only [stripGdhState]; rw [list_map_stripGdhEntry_tested]))

private theorem coupled_revealSessionKey {cfg : GdhCfg} {P : Primitives} {u U V : Bytes}
    {S : Setup} {b : QueryBudget} {mOn mOff : Nat}
    {vs : GdhVMState S} {stA : FgKeyInd1KeyActiveSimState S}
    (hC : GdhCoupled cfg P U V S mOn mOff vs stA) (sid : SessionId S) :
    CoupledStep cfg P u U V b mOn mOff (.revealSessionKey sid) vs stA := by
  have hSessEq : vs.stA.st1.sim.base.sessions = stA.st1.sim.base.sessions.map stripGdhEntry := by rw [hC.stEq]; rfl
  have hRespEq : vs.stA.st1.sim.base.respSessions = stA.st1.sim.base.respSessions := by rw [hC.stEq]; rfl
  cases hFind : stA.st1.sim.base.sessions.find? (fun e => e.sid == sid) with
  | none =>
    have hFindL : vs.stA.st1.sim.base.sessions.find? (fun e => e.sid == sid) = none := by
      rw [hSessEq, list_find?_map_stripGdhEntry, hFind]; rfl
    cases hR : stA.st1.sim.base.respSessions.find? (fun r => r.sid == sid) with
    | none =>
      exact coupledStep_of_pure hC
        (by dsimp only [gdhHandleSpec, gdhHandleRevealSessSpec]; rw [hFindL, hRespEq, hR]; simp only [simulateQ_pure]; rfl)
        (by dsimp only [fgKeyInd1KeyActiveStep, SignalPqxdh.Delta.KeyInd1KeyActiveShallow.liftSimStep1KeyActive,
              SignalPqxdh.Security.fgKeyIndStep]; rw [hFind, hR]
            simp only [simulateQ_bind, simulateQ_gapDhImpl_liftGdhToSign_pure, simulateQ_pure, pure_bind])
        (gdhCoupled_toLight_same_on hC)
    | some r =>
      cases hT : r.tested
      · exact coupledStep_of_pure hC
          (by dsimp only [gdhHandleSpec, gdhHandleRevealSessSpec]; rw [hFindL, hRespEq, hR]
              dsimp only; rw [hT]; simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_pure]; rfl)
          (by dsimp only [fgKeyInd1KeyActiveStep, SignalPqxdh.Delta.KeyInd1KeyActiveShallow.liftSimStep1KeyActive,
                SignalPqxdh.Security.fgKeyIndStep]; rw [hFind, hR]; dsimp only; rw [hT]
              simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
                simulateQ_gapDhImpl_liftGdhToSign_pure, simulateQ_pure, pure_bind]; rfl)
          (GdhLightCoupled.of_sameShadow hC (by rw [hC.stEq]; rfl))
      · exact coupledStep_of_pure hC
          (by dsimp only [gdhHandleSpec, gdhHandleRevealSessSpec]; rw [hFindL, hRespEq, hR]
              dsimp only; rw [hT]; simp only [↓reduceIte, simulateQ_pure]; rfl)
          (by dsimp only [fgKeyInd1KeyActiveStep, SignalPqxdh.Delta.KeyInd1KeyActiveShallow.liftSimStep1KeyActive,
                SignalPqxdh.Security.fgKeyIndStep]; rw [hFind, hR]; dsimp only; rw [hT]
              simp only [↓reduceIte, simulateQ_bind, simulateQ_gapDhImpl_liftGdhToSign_pure,
                simulateQ_pure, pure_bind])
          (gdhCoupled_toLight_same_on hC)
  | some s =>
    have hFindL : vs.stA.st1.sim.base.sessions.find? (fun e => e.sid == sid) = some (stripGdhEntry s) := by
      rw [hSessEq, list_find?_map_stripGdhEntry, hFind]; rfl
    cases hT : s.tested
    · exact coupledStep_of_pure hC
        (by dsimp only [gdhHandleSpec, gdhHandleRevealSessSpec]; rw [hFindL]; dsimp only [stripGdhEntry, stripProv]
            rw [hT]; simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_pure]; rfl)
        (by dsimp only [fgKeyInd1KeyActiveStep, SignalPqxdh.Delta.KeyInd1KeyActiveShallow.liftSimStep1KeyActive,
              SignalPqxdh.Security.fgKeyIndStep]; rw [hFind]; dsimp only; rw [hT]
            simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
              simulateQ_gapDhImpl_liftGdhToSign_pure, simulateQ_pure, pure_bind]; rfl)
        (GdhLightCoupled.of_sameShadow hC (by rw [hC.stEq]; dsimp only [stripGdhState]; rw [list_map_stripGdhEntry_revealed]))
    · exact coupledStep_of_pure hC
        (by dsimp only [gdhHandleSpec, gdhHandleRevealSessSpec]; rw [hFindL]; dsimp only [stripGdhEntry, stripProv]
            rw [hT]; simp only [↓reduceIte, simulateQ_pure]; rfl)
        (by dsimp only [fgKeyInd1KeyActiveStep, SignalPqxdh.Delta.KeyInd1KeyActiveShallow.liftSimStep1KeyActive,
              SignalPqxdh.Security.fgKeyIndStep]; rw [hFind]; dsimp only; rw [hT]
            simp only [↓reduceIte, simulateQ_bind, simulateQ_gapDhImpl_liftGdhToSign_pure,
              simulateQ_pure, pure_bind])
        (gdhCoupled_toLight_same_on hC)

private theorem simQ_findMGdh_rhs {α : Type} (P : Primitives) (u : Bytes)
    (p : α → OracleComp SignalPqxdh.Security.GdhSimSpec Bool) (f : α → Bool)
    (hp : ∀ x, simulateQ (gapDhImpl P u) (SignalPqxdh.Security.liftGdhToSign (p x)) = pure (f x)) :
    ∀ xs : List α,
      simulateQ (gapDhImpl P u) (SignalPqxdh.Security.liftGdhToSign (SignalPqxdh.Security.findMGdh p xs)) =
        pure (xs.find? f)
  | [] => by
    simp only [SignalPqxdh.Security.findMGdh, simulateQ_gapDhImpl_liftGdhToSign_pure, List.find?_nil]
  | x :: rest => by
    simp only [SignalPqxdh.Security.findMGdh, simulateQ_gapDhImpl_liftGdhToSign_bind, hp x,
      pure_bind, List.find?_cons]
    cases f x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact simQ_findMGdh_rhs P u p f hp rest
    · simp only [↓reduceIte, simulateQ_gapDhImpl_liftGdhToSign_pure]

private theorem simQ_fgPatch_rhs (P : Primitives) (u : Bytes) (maxLen : Nat)
    (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS) (ss : Bytes) (fgL : List FgPatchEntry)
    (hLen : fgL.length ≤ maxLen) :
    simulateQ (gapDhImpl P u)
      (SignalPqxdh.Security.liftGdhToSign
        (SignalPqxdh.Security.fgPatch maxLen pos1 pos2 pos3 pos4? ss fgL)) =
    match fgFindMatchPure P.isValidDhTriple pos1 pos2 pos3 pos4? ss fgL with
    | some dk => pure (dk, fgL)
    | none => sampleDRKey96 >>= fun dk =>
        pure (dk, { pos1 := pos1, pos2 := pos2, pos3 := pos3, pos4? := pos4?, ss := ss, dk := dk } :: fgL) := by
  have hDdh : ∀ a b : FgPoS,
      simulateQ (gapDhImpl P u)
        (SignalPqxdh.Security.liftGdhToSign (SignalPqxdh.Security.FgGapDh.ddhEqGdh a b)) =
        pure (ddhEqPure P.isValidDhTriple a b) := by
    intro a b
    cases a <;> cases b <;>
      dsimp only [SignalPqxdh.Security.FgGapDh.ddhEqGdh, ddhEqPure]
    · exact simulateQ_gapDhImpl_liftGdhToSign_pure P u _
    · rename_i c1 _ _ _ _; cases c1 <;>
        simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_gapDhImpl_liftGdhToSign_pure,
          simulateQ_gapDhImpl_liftGdhToSign_ddhGdhQ]
    · rename_i c2; cases c2 <;>
        simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_gapDhImpl_liftGdhToSign_pure,
          simulateQ_gapDhImpl_liftGdhToSign_ddhGdhQ]
    · exact simulateQ_gapDhImpl_liftGdhToSign_pure P u _
  have hDdhOpt : ∀ a b : Option FgPoS,
      simulateQ (gapDhImpl P u)
        (SignalPqxdh.Security.liftGdhToSign (SignalPqxdh.Security.FgGapDh.ddhEqOptGdh a b)) =
        pure (ddhEqOptPure P.isValidDhTriple a b) := by
    intro a b
    cases a <;> cases b <;>
      first | exact hDdh _ _ | simp only [SignalPqxdh.Security.FgGapDh.ddhEqOptGdh, ddhEqOptPure,
        simulateQ_gapDhImpl_liftGdhToSign_pure]
  have hEntry : ∀ e : FgPatchEntry,
      simulateQ (gapDhImpl P u)
        (SignalPqxdh.Security.liftGdhToSign
          (SignalPqxdh.Security.FgGapDh.fgEntryMatches pos1 pos2 pos3 pos4? ss e)) =
        pure (fgEntryMatchesPure P.isValidDhTriple pos1 pos2 pos3 pos4? ss e) := by
    intro e
    dsimp only [SignalPqxdh.Security.FgGapDh.fgEntryMatches, fgEntryMatchesPure]
    cases hss : (ss == e.ss) <;>
      simp only [bne, hss, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bool.false_and, Bool.true_and, simulateQ_gapDhImpl_liftGdhToSign_bind, hDdh, hDdhOpt,
        simulateQ_gapDhImpl_liftGdhToSign_pure, pure_bind]
  have hFindMap : ∀ L : List FgPatchEntry,
      (L.find? fun e => fgEntryMatchesPure P.isValidDhTriple pos1 pos2 pos3 pos4? ss e).map
          (fun e => e.dk) =
        fgFindMatchPure P.isValidDhTriple pos1 pos2 pos3 pos4? ss L := by
    intro L; induction L with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.find?_cons, fgFindMatchPure]
      cases fgEntryMatchesPure P.isValidDhTriple pos1 pos2 pos3 pos4? ss hd
      · exact ih
      · rfl
  dsimp only [SignalPqxdh.Security.fgPatch]
  rw [List.take_of_length_le hLen, simulateQ_gapDhImpl_liftGdhToSign_bind,
    simQ_findMGdh_rhs P u _ _ hEntry, pure_bind, ← hFindMap]
  cases fgL.find? (fun e => fgEntryMatchesPure P.isValidDhTriple pos1 pos2 pos3 pos4? ss e) with
  | some e => simp only [Option.map_some, simulateQ_gapDhImpl_liftGdhToSign_pure]
  | none =>
    simp only [Option.map_none, simulateQ_gapDhImpl_liftGdhToSign_bind,
      simulateQ_gapDhImpl_liftGdhToSign_unifGdh, simulateQ_gapDhImpl_liftGdhToSign_pure]

private theorem simQ_fgRoQueryGdh_some {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (u : Bytes) {S : Setup} (q_total : Nat) (secrets : Bytes)
    (st : SignalPqxdh.Security.FgKeyIndSimState S)
    {dh1 dh2 dh3 : Bytes} {dh4? : Option Bytes} {ss : Bytes}
    (hParse : parseRoSecrets secrets = some (dh1, dh2, dh3, dh4?, ss))
    (hFgLe : st.fgL.length ≤ q_total) (hFgLen : FgListLen32 st.fgL) :
    simulateQ (gapDhImpl P u)
      (SignalPqxdh.Security.liftGdhToSign (SignalPqxdh.Security.fgRoQueryGdh q_total secrets st)) =
    match fgFindMatchPure (guardedDdh P.isValidDhTriple)
        (.secret dh1 (P.isCanonical dh1)) (.secret dh2 (P.isCanonical dh2))
        (.secret dh3 (P.isCanonical dh3))
        (dh4?.map fun d4 => .secret d4 (P.isCanonical d4)) ss st.fgL with
    | some dk => pure (.drKeyResp dk, { st with advRoLog := secrets :: st.advRoLog })
    | none => sampleDRKey96 >>= fun dk =>
        pure (.drKeyResp dk, { st with
          fgL := { pos1 := .secret dh1 (P.isCanonical dh1),
                   pos2 := .secret dh2 (P.isCanonical dh2),
                   pos3 := .secret dh3 (P.isCanonical dh3),
                   pos4? := dh4?.map fun d4 => .secret d4 (P.isCanonical d4),
                   ss := ss, dk := dk } :: st.fgL,
          advRoLog := secrets :: st.advRoLog }) := by
  obtain ⟨hd1, hd2, hd3, hd4⟩ := parseRoSecrets_len32 hParse
  have hp1 : FgPosLen32 (.secret dh1 (P.isCanonical dh1)) := hd1
  have hp2 : FgPosLen32 (.secret dh2 (P.isCanonical dh2)) := hd2
  have hp3 : FgPosLen32 (.secret dh3 (P.isCanonical dh3)) := hd3
  dsimp only [SignalPqxdh.Security.fgRoQueryGdh]; rw [hParse]
  dsimp only [SignalPqxdh.Security.mkSecretPos]
  simp only [simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_primQ_rhs_val P u (q := .isCanonical _) rfl,
    simulateQ_gapDhImpl_liftGdhToSign_pure, pure_bind]
  cases dh4? with
  | none =>
    simp only [simulateQ_gapDhImpl_liftGdhToSign_bind, simulateQ_gapDhImpl_liftGdhToSign_pure, Option.map_none]
    rw [simQ_fgPatch_rhs P u q_total _ _ _ _ ss st.fgL hFgLe,
      fgFindMatchPure_guarded_eq (pos4? := none) hP ss hp1 hp2 hp3 (fun _ h => by cases h) hFgLen]
    cases fgFindMatchPure P.isValidDhTriple _ _ _ none ss st.fgL <;> simp only [pure_bind, bind_assoc]
  | some d4 =>
    have hp4 : FgPosLen32Opt (some (.secret d4 (P.isCanonical d4))) := fun _ h => by
      cases h; exact hd4 d4 rfl
    simp only [map_eq_bind_pure_comp, Function.comp, simulateQ_gapDhImpl_liftGdhToSign_bind,
      simQ_primQ_rhs_val P u (q := .isCanonical _) rfl, simulateQ_gapDhImpl_liftGdhToSign_pure, pure_bind, Option.map_some]
    rw [simQ_fgPatch_rhs P u q_total _ _ _ _ ss st.fgL hFgLe,
      fgFindMatchPure_guarded_eq hP ss hp1 hp2 hp3 hp4 hFgLen]
    cases fgFindMatchPure P.isValidDhTriple _ _ _ (some _) ss st.fgL <;> simp only [pure_bind, bind_assoc]

private theorem simQ_gdhHandleRoQuerySpec_some_none (P : Primitives) (u : Bytes)
    {S : Setup} (cfg : GdhCfg) (vs : GdhVMState S) (secrets : Bytes)
    {dh1 dh2 dh3 : Bytes} {dh4? : Option Bytes} {ss : Bytes}
    (hParse : parseRoSecrets secrets = some (dh1, dh2, dh3, dh4?, ss))
    (hFindRo : vs.roCache.find? (fun p => p.1 == secrets) = none) :
    simulateQ (gapDhImplW P u) (gdhHandleRoQuerySpec primSigDdhOp ddhOp cfg vs secrets) =
    match fgFindMatchPure (guardedDdh P.isValidDhTriple)
        (.secret dh1 (P.isCanonical dh1)) (.secret dh2 (P.isCanonical dh2))
        (.secret dh3 (P.isCanonical dh3))
        (dh4?.map fun d4 => .secret d4 (P.isCanonical d4)) ss vs.fgSessL with
    | some dk =>
      pure (.drKeyResp dk,
        { vs with
          stA := { vs.stA with st1 := { vs.stA.st1 with sim :=
            { vs.stA.st1.sim with advRoLog := secrets :: vs.stA.st1.sim.advRoLog } } },
          advCands := extractDhForMode (effMode cfg.mode) secrets :: vs.advCands })
    | none =>
      simulateQ (gapDhImplW P u) (sampleDRKey96VM (W := SigDdhW)) >>= fun dk =>
        pure (.drKeyResp dk,
          pushParsedRoState
            { vs with
              stA := { vs.stA with st1 := { vs.stA.st1 with sim :=
                { vs.stA.st1.sim with advRoLog := secrets :: vs.stA.st1.sim.advRoLog } } },
              advCands := extractDhForMode (effMode cfg.mode) secrets :: vs.advCands }
            secrets (.secret dh1 (P.isCanonical dh1)) (.secret dh2 (P.isCanonical dh2))
            (.secret dh3 (P.isCanonical dh3))
            (dh4?.map fun d4 => .secret d4 (P.isCanonical d4)) ss dk) := by
  dsimp only [gdhHandleRoQuerySpec]; rw [hFindRo, hParse]; dsimp only
  simp only [simulateQ_bind, simQ_prim_val P u (q := .isCanonical _) rfl, pure_bind]
  cases dh4? <;>
    (simp only [simulateQ_bind, simQ_prim_val P u (q := .isCanonical _) rfl, pure_bind,
      simQ_fgFindMatchSpec, Option.map_none, Option.map_some];
     cases fgFindMatchPure (guardedDdh P.isValidDhTriple) _ _ _ _ ss vs.fgSessL <;>
       simp only [simulateQ_bind, simulateQ_pure])

private theorem gdhLight_pushAdvCands {cfg : GdhCfg} {P : Primitives} {U V : Bytes}
    {S : Setup} {mOn mOff : Nat} {vs : GdhVMState S} {stA : FgKeyInd1KeyActiveSimState S}
    (hC : GdhCoupled cfg P U V S mOn mOff vs stA) (secrets : Bytes) :
    GdhLightCoupled cfg P U V mOn (mOff + 1)
      { vs with
        stA := { vs.stA with st1 := { vs.stA.st1 with
          sim := { vs.stA.st1.sim with advRoLog := secrets :: vs.stA.st1.sim.advRoLog } } },
        advCands := extractDhForMode (effMode cfg.mode) secrets :: vs.advCands }
      ⟨⟨{ stA.st1.sim with advRoLog := secrets :: stA.st1.sim.advRoLog }, stA.st1.sigBudget⟩,
        stA.resolvedPrin?, stA.sendOpkCnt⟩ :=
  ⟨by rw [hC.stEq]; rfl,
    gdhSimRel_pushAdvCands hC.simRel ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩,
    hC.fgLen, Nat.le_trans hC.fgListLe (Nat.add_le_add_left (Nat.le_succ mOff) mOn),
    hC.sendOpkLe, hC.prinKeyEq⟩

private theorem coupled_roQuery {cfg : GdhCfg} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {u U V : Bytes}
    {S : Setup} {b : QueryBudget} {mOn mOff : Nat}
    {vs : GdhVMState S} {stA : FgKeyInd1KeyActiveSimState S}
    (hC : GdhCoupled cfg P U V S mOn mOff vs stA) (hTot : mOn + mOff < b.q_total)
    (secrets : Bytes) :
    CoupledStep cfg P u U V b mOn mOff (.roQuery secrets) vs stA := by
  refine coupledStep_of_light hC fun kL kR hK => ?_
  simp only [isRoQuery, ↓reduceIte] at hK ⊢
  have hFgEq : vs.stA.st1.sim.fgL = stA.st1.sim.fgL := by rw [hC.stEq]; rfl
  have hRawEq : vs.stA.st1.sim.rawRoCache = stA.st1.sim.rawRoCache := by rw [hC.stEq]; rfl
  have hFgLe : vs.stA.st1.sim.fgL.length ≤ b.q_total :=
    Nat.le_trans hC.fgListLe (Nat.le_of_lt hTot)
  dsimp only [gdhHandleSpec,
    fgKeyInd1KeyActiveStep, SignalPqxdh.Delta.KeyInd1KeyActiveShallow.liftSimStep1KeyActive,
    SignalPqxdh.Security.fgKeyIndStep]
  cases hParse : parseRoSecrets secrets with
  | none =>
    dsimp only [gdhHandleRoQuerySpec, SignalPqxdh.Security.fgRoQueryGdh]
    rw [hParse]
    have hRawSync : vs.roCache.find? (fun p => p.1 == secrets) =
        stA.st1.sim.rawRoCache.find? (fun p => p.1 == secrets) := by
      rw [← hRawEq]; exact hC.simRel.rawRoSync secrets hParse
    rw [← hRawSync]
    cases hFind : vs.roCache.find? (fun p => p.1 == secrets) with
    | some p =>
      simp only [simulateQ_pure, simulateQ_bind, simulateQ_gapDhImpl_liftGdhToSign_pure, pure_bind]
      refine hK _ _ _ (gdhLight_pushAdvCands hC secrets) ?_
      dsimp only [gdhHandleSpec, gdhHandleRoQuerySpec]
      rw [hParse, hFind]; simp only [simulateQ_pure, mem_support_pure_iff]
    | none =>
      simp only [simulateQ_bind, bind_assoc, simulateQ_gapDhImpl_liftGdhToSign_bind,
        simulateQ_gapDhImpl_liftGdhToSign_unifGdh]
      refine evalDistEq_bind_of_support_l (evalDistEq_gapDhImplW_sampleDRKey96 P u) ?_
      intro dk hDk
      rw [simulateQ_pure, pure_bind, simulateQ_gapDhImpl_liftGdhToSign_pure, pure_bind,
        simulateQ_pure, pure_bind]
      refine hK _ _ _ ⟨by rw [hC.stEq]; rfl,
        gdhSimRel_insertUnparsed hC.simRel hParse hFind ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩,
        hC.fgLen, Nat.le_trans hC.fgListLe (Nat.add_le_add_left (Nat.le_succ mOff) mOn),
        hC.sendOpkLe, hC.prinKeyEq⟩ ?_
      dsimp only [gdhHandleSpec, gdhHandleRoQuerySpec]
      rw [hParse, hFind]; simp only [simulateQ_bind]
      exact (mem_support_bind_iff _ _ _).mpr ⟨dk, hDk, by simp only [simulateQ_pure, mem_support_pure_iff]⟩
  | some tup =>
    rcases tup with ⟨dh1, dh2, dh3, dh4?, ss⟩
    obtain ⟨hd1, hd2, hd3, hd4⟩ := parseRoSecrets_len32 hParse
    set pos1 : FgPoS := .secret dh1 (P.isCanonical dh1)
    set pos2 : FgPoS := .secret dh2 (P.isCanonical dh2)
    set pos3 : FgPoS := .secret dh3 (P.isCanonical dh3)
    set pos4? : Option FgPoS := dh4?.map fun d4 => .secret d4 (P.isCanonical d4)
    have hp4Len : ∀ p, pos4? = some p → FgPosLen32 p := by
      intro p hp
      cases dh4? with
      | none => simp only [pos4?, Option.map_none] at hp; nomatch hp
      | some d4 => simp only [pos4?, Option.map_some, Option.some.injEq] at hp; subst hp; exact hd4 d4 rfl
    have hFgLeR : stA.st1.sim.fgL.length ≤ b.q_total := by rw [← hFgEq]; exact hFgLe
    have hFgLenR : FgListLen32 stA.st1.sim.fgL := by rw [← hFgEq]; exact hC.fgLen
    rw [simulateQ_bind, simQ_fgRoQueryGdh_some hP u b.q_total secrets stA.st1.sim hParse hFgLeR hFgLenR]
    have hIsParsed : ∀ dk : DRKey, IsParsedRoEntry P.isCanonical secrets
        { pos1 := pos1, pos2 := pos2, pos3 := pos3, pos4? := pos4?, ss := ss, dk := dk } := by
      intro dk; refine ⟨dh1, dh2, dh3, dh4?, ss, hParse, rfl, rfl, rfl, ?_, rfl⟩; cases dh4? <;> rfl
    cases hFindRo : vs.roCache.find? (fun p => p.1 == secrets) with
    | some p =>
      dsimp only [gdhHandleRoQuerySpec]
      rw [hFindRo, hParse]
      have hKeyEq : p.1 = secrets := by have h := List.find?_some hFindRo; exact beq_iff_eq.mp h
      have hFindRo' : vs.roCache.find? (fun q => q.1 == secrets) = some (secrets, p.2) := by
        rw [hFindRo, ← hKeyEq]
      obtain ⟨e, heMem, heParsed, heDk⟩ := hC.simRel.roParsedComplete secrets p.2
        (by rw [hParse]; rfl) hFindRo'
      have hHit := gdhSimRel_parsedHit_findMatch (hIsParsed p.2) hC.simRel.fgDisj heMem heParsed
      rw [hFgEq] at hHit; rw [hHit, heDk]
      simp only [simulateQ_pure, pure_bind]
      refine hK _ _ _ (gdhLight_pushAdvCands hC secrets) ?_
      dsimp only [gdhHandleSpec, gdhHandleRoQuerySpec]
      rw [hFindRo, hParse]; simp only [simulateQ_pure, mem_support_pure_iff]
    | none =>
      have hMissEq := gdhSimRel_parsedMiss_findMatch (d := guardedDdh P.isValidDhTriple)
        (hIsParsed ⟨[], [], []⟩) hFindRo hC.simRel.fgPart
      dsimp only at hMissEq; rw [hFgEq] at hMissEq; rw [hMissEq]
      have hLhs := simQ_gdhHandleRoQuerySpec_some_none P u cfg vs secrets hParse hFindRo
      rw [hLhs]
      cases hSess : fgFindMatchPure (guardedDdh P.isValidDhTriple) pos1 pos2 pos3 pos4? ss
          vs.fgSessL with
      | some dk =>
        simp only [pure_bind, simulateQ_pure]
        refine hK _ _ _ (gdhLight_pushAdvCands hC secrets) ?_
        dsimp only [gdhHandleSpec]; rw [hLhs, hSess, mem_support_pure_iff]
      | none =>
        dsimp only; simp only [bind_assoc]
        refine evalDistEq_bind_of_support_l (evalDistEq_gapDhImplW_sampleDRKey96 P u) ?_
        intro dk hDk
        simp only [pure_bind, simulateQ_pure]
        refine hK _ _ _ ⟨by dsimp only [pushParsedRoState]; rw [hC.stEq]; rfl,
          gdhSimRel_insertParsed hC.simRel (hIsParsed dk) hFindRo hSess
            ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩,
          (by
            intro e he; dsimp only [pushParsedRoState] at he
            cases List.mem_cons.mp he with
            | inl hEq => subst hEq; exact ⟨hd1, hd2, hd3, hp4Len⟩
            | inr hTl => exact hC.fgLen e hTl),
          (by dsimp only [pushParsedRoState, List.length_cons]; rw [← Nat.add_assoc]; exact Nat.succ_le_succ hC.fgListLe),
          hC.sendOpkLe, hC.prinKeyEq⟩ ?_
        dsimp only [gdhHandleSpec]; rw [hLhs, hSess]
        exact (mem_support_bind_iff _ _ _).mpr ⟨dk, hDk, by simp only [mem_support_pure_iff]⟩

/-! ### 4b. Handshake Helpers & `initiateOPK` / `initiateNoOPK` Coupling -/

private theorem simulateQ_gapDhImpl_liftGdhToSign_fgEmbedPrim {α : Type}
    (P : Primitives) (u : Bytes) (mx : OracleComp PrimBaseSpec α) :
    simulateQ (gapDhImpl P u)
      (SignalPqxdh.Security.liftGdhToSign (SignalPqxdh.Security.FgGapDh.embedPrim mx)) =
      simulateQ (primBaseImpl P) mx :=
  simulateQ_gapDhImpl_liftGdhToSign_embedPrim P u mx

private theorem exists_simQ_checkBundleProvenancePrim (S : Setup) (P : Primitives) (u : Bytes)
    (ps : List (Nat × PrincipalEntry)) (spks : List ((Nat × Nat) × SpkBundleEntry))
    (opks : List ((Nat × Nat × Nat) × OpkEntry)) (bundle : PreKeyBundleInput)
    (hPs : ps.length ≤ S.N_dh) :
    ∃ r : Bool × Bool × Bool,
      simulateQ (gapDhImpl P u)
        (SignalPqxdh.Security.liftGdhToSign (SignalPqxdh.Security.embedPrim
          (SignalPqxdh.Security.checkBundleProvenancePrim S ps spks opks bundle))) = pure r := by
  rw [simulateQ_gapDhImpl_liftGdhToSign_embedPrim]
  dsimp only [SignalPqxdh.Security.checkBundleProvenancePrim]
  rw [simulateQ_bind, sim_primBase_secFindHonestPrincipal P S ps bundle.ikB hPs, pure_bind]
  cases ps.find? (fun e => P.pow8 bundle.ikB == P.pow8 e.2.ikAPk) with
  | none => exact ⟨(false, false, false), by simp only [simulateQ_pure]⟩
  | some p =>
    rw [simulateQ_bind, sim_primBase_secAnyMPrim P _ (fun x => x.1.1 == p.1 && (P.pow8 x.2.spkPk == P.pow8 bundle.spkB))
      (fun _ => by simp only [simulateQ_bind, sim_primBase_sec_val P (q := .pow8 _) rfl, pure_bind, simulateQ_pure]),
      pure_bind]
    cases bundle.opkB? with
    | none => exact ⟨_, rfl⟩
    | some o =>
      rw [simulateQ_bind, sim_primBase_secAnyMPrim P _ (fun x => x.1.1 == p.1 && (P.pow8 x.2.opkPk == P.pow8 o.2))
        (fun _ => by simp only [simulateQ_bind, sim_primBase_sec_val P (q := .pow8 _) rfl, pure_bind, simulateQ_pure]),
        pure_bind, simulateQ_pure]
      exact ⟨_, rfl⟩

private theorem simQ_computeOptPos_eq (P : Primitives) (u : Bytes)
    (sk1 pk1 : Bytes) (opt : Option (Bytes × Bytes)) :
    simulateQ (gapDhImpl P u)
      (SignalPqxdh.Security.liftGdhToSign (SignalPqxdh.Security.computeOptPos sk1 pk1 opt)) =
    pure (opt.map fun p => computePosPure P sk1 p.1 pk1 p.2) := by
  cases opt with
  | none =>
    simp only [SignalPqxdh.Security.computeOptPos, simulateQ_gapDhImpl_liftGdhToSign_pure,
      Option.map_none]
  | some p =>
    dsimp only [SignalPqxdh.Security.computeOptPos]
    simp only [map_eq_bind_pure_comp, Function.comp, simulateQ_gapDhImpl_liftGdhToSign_bind,
      simQ_computeTwoSideOrPairPos_eq, simulateQ_gapDhImpl_liftGdhToSign_pure, pure_bind,
      Option.map_some, computePosPure]

private theorem evalDistEq_chooseInitPartnerDrKeyRandGdh {S : Setup} (P : Primitives) (u : Bytes)
    (respSessions : List (KeyIndRespEntry S)) (sL sR : KeyIndInitiatorEntry S)
    (hStrip : sL = stripGdhEntry sR) (hResp : respSessions.length ≤ S.N_sess_tot) :
    EvalDistEq
      (simulateQ (gapDhImplW P u) (do
        let p? ← findPartnerSpec primSigDdhOp PartnerFields.ofResp respSessions (.ofInit sL)
        match p? with
        | some r => pure r.drKeyRand
        | none => sampleDRKey96VM (W := SigDdhW)))
      (simulateQ (gapDhImpl P u)
        (SignalPqxdh.Security.liftGdhToSign
          (SignalPqxdh.Security.chooseInitPartnerDrKeyRandGdh respSessions sR))) := by
  dsimp only [SignalPqxdh.Security.chooseInitPartnerDrKeyRandGdh]
  rw [simulateQ_bind, simQ_findPartnerSpec, hStrip,
    show PartnerFields.ofInit (stripGdhEntry sR) = PartnerFields.ofInit sR from rfl,
    ShcrPartnerRoHelpers.simulateQ_findPartnerSpec_resp P respSessions sR hResp,
    simulateQ_gapDhImpl_liftGdhToSign_bind, simulateQ_gapDhImpl_liftGdhToSign_fgEmbedPrim,
    sim_primBase_findMPrim_sec_eq_fg P _ _ (fun r => sim_primBase_partner_sec_eq_fg P sR r)]
  refine EvalDistEq.bind (EvalDistEq.refl _) fun p? => ?_
  cases p? with
  | some r => simp only [simulateQ_pure, simulateQ_gapDhImpl_liftGdhToSign_pure]; exact EvalDistEq.rfl
  | none => rw [simulateQ_gapDhImpl_liftGdhToSign_unifGdh]; exact evalDistEq_gapDhImplW_sampleDRKey96 P u

private theorem evalDistEq_choosePartnerDrKeyRandGdh {S : Setup} (P : Primitives) (u : Bytes)
    (sessionsR : List (KeyIndInitiatorEntry S))
    (r : KeyIndRespEntry S) (hLen : sessionsR.length ≤ S.N_dh) :
    EvalDistEq
      (simulateQ (gapDhImplW P u) (do
        let p? ← findPartnerSpec primSigDdhOp PartnerFields.ofInit (sessionsR.map stripGdhEntry) (.ofResp r)
        match p? with
        | some s => pure s.drKeyRand
        | none => sampleDRKey96VM (W := SigDdhW)))
      (simulateQ (gapDhImpl P u)
        (SignalPqxdh.Security.liftGdhToSign
          (SignalPqxdh.Security.choosePartnerDrKeyRandGdh sessionsR r))) := by
  have hLen' : (sessionsR.map stripGdhEntry).length ≤ S.N_dh := by rw [List.length_map]; exact hLen
  dsimp only [SignalPqxdh.Security.choosePartnerDrKeyRandGdh]
  rw [simulateQ_bind, simQ_findPartnerSpec,
    ShcrPartnerRoHelpers.simulateQ_findPartnerSpec_init P (sessionsR.map stripGdhEntry) r hLen',
    List.take_of_length_le hLen', List.take_of_length_le hLen,
    sim_primBase_findPartner_map_stripGdhEntry, bind_map_eq,
    simulateQ_gapDhImpl_liftGdhToSign_bind, simulateQ_gapDhImpl_liftGdhToSign_fgEmbedPrim]
  refine EvalDistEq.bind (EvalDistEq.refl _) fun p? => ?_
  cases p? with
  | some s => simp only [Option.map_some, simulateQ_pure, simulateQ_gapDhImpl_liftGdhToSign_pure]; exact EvalDistEq.rfl
  | none => simp only [Option.map_none, simulateQ_gapDhImpl_liftGdhToSign_unifGdh]; exact evalDistEq_gapDhImplW_sampleDRKey96 P u

private theorem applyOptFgEntry_sessions {S : Setup} (vs : GdhVMState S) (optE : Option FgPatchEntry) :
    (applyOptFgEntry vs optE).stA.st1.sim.base.sessions = vs.stA.st1.sim.base.sessions := by
  cases optE <;> rfl

private theorem evalDistEq_fgPatch_step {cfg : GdhCfg} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {u U V : Bytes} {S : Setup} {mOn mOff : Nat}
    {vs : GdhVMState S} {stA : FgKeyInd1KeyActiveSimState S}
    (hC : GdhCoupled cfg P U V S mOn mOff vs stA)
    {pos1 pos2 pos3 : FgPoS} {pos4? : Option FgPoS} {ss : Bytes}
    (hp1 : FgPosLen32 pos1) (hp2 : FgPosLen32 pos2) (hp3 : FgPosLen32 pos3) (hp4 : FgPosLen32Opt pos4?)
    {β : Type}
    (fL : DRKey × Option FgPatchEntry → ProbComp β)
    (fR : DRKey × List FgPatchEntry → ProbComp β)
    (hBody : ∀ (dk : DRKey) (optE : Option FgPatchEntry) (fgL1 : List FgPatchEntry),
      (applyOptFgEntry vs optE).stA.st1.sim.fgL = fgL1 →
      GdhSimRel cfg P.isCanonical (guardedDdh P.isValidDhTriple) U V (applyOptFgEntry vs optE) →
      FgListLen32 (applyOptFgEntry vs optE).stA.st1.sim.fgL →
      (applyOptFgEntry vs optE).stA.st1.sim.fgL.length ≤ (mOn + 1) + mOff →
      (dk, optE) ∈ support (match fgFindMatchPure (guardedDdh P.isValidDhTriple) pos1 pos2 pos3 pos4? ss vs.stA.st1.sim.fgL with
        | some dk => pure (dk, none)
        | none => simulateQ (gapDhImplW P u) (sampleDRKey96VM (W := SigDdhW)) >>= fun dk =>
            pure (dk, some ({ pos1 := pos1, pos2 := pos2, pos3 := pos3, pos4? := pos4?, ss := ss, dk := dk } : FgPatchEntry))) →
      EvalDistEq (fL (dk, optE)) (fR (dk, fgL1))) :
    EvalDistEq
      ((match fgFindMatchPure (guardedDdh P.isValidDhTriple) pos1 pos2 pos3 pos4? ss vs.stA.st1.sim.fgL with
        | some dk => pure (dk, none)
        | none => simulateQ (gapDhImplW P u) (sampleDRKey96VM (W := SigDdhW)) >>= fun dk =>
            pure (dk, some ({ pos1 := pos1, pos2 := pos2, pos3 := pos3, pos4? := pos4?, ss := ss, dk := dk } : FgPatchEntry))) >>= fL)
      ((match fgFindMatchPure P.isValidDhTriple pos1 pos2 pos3 pos4? ss stA.st1.sim.fgL with
        | some dk => pure (dk, stA.st1.sim.fgL)
        | none => sampleDRKey96 >>= fun dk =>
            pure (dk, ({ pos1 := pos1, pos2 := pos2, pos3 := pos3, pos4? := pos4?, ss := ss, dk := dk } : FgPatchEntry) :: stA.st1.sim.fgL)) >>= fR) := by
  have hFgEq : vs.stA.st1.sim.fgL = stA.st1.sim.fgL := by rw [hC.stEq]; rfl
  have hMatchEq :
      fgFindMatchPure P.isValidDhTriple pos1 pos2 pos3 pos4? ss stA.st1.sim.fgL =
      fgFindMatchPure (guardedDdh P.isValidDhTriple) pos1 pos2 pos3 pos4? ss vs.stA.st1.sim.fgL := by
    rw [← hFgEq, fgFindMatchPure_guarded_eq hP ss hp1 hp2 hp3 hp4 hC.fgLen]
  rw [hMatchEq]
  cases hFind : fgFindMatchPure (guardedDdh P.isValidDhTriple) pos1 pos2 pos3 pos4? ss vs.stA.st1.sim.fgL with
  | some dk =>
    simp only [pure_bind]
    exact hBody dk none stA.st1.sim.fgL hFgEq hC.simRel hC.fgLen
      (Nat.le_trans hC.fgListLe (Nat.add_le_add_right (Nat.le_succ mOn) mOff))
      (by rw [hFind, mem_support_pure_iff])
  | none =>
    simp only [bind_assoc, pure_bind]
    refine evalDistEq_bind_of_support_l (evalDistEq_gapDhImplW_sampleDRKey96 P u) fun dk hDk => ?_
    exact hBody dk (some { pos1 := pos1, pos2 := pos2, pos3 := pos3, pos4? := pos4?, ss := ss, dk := dk })
      ({ pos1 := pos1, pos2 := pos2, pos3 := pos3, pos4? := pos4?, ss := ss, dk := dk } :: stA.st1.sim.fgL)
      (by dsimp only [applyOptFgEntry, pushInitFgEntry]; rw [hFgEq])
      (gdhSimRel_insertSess hC.simRel hFind ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
      (by
        intro e he; dsimp only [applyOptFgEntry, pushInitFgEntry] at he
        cases List.mem_cons.mp he with
        | inl h => subst h; exact ⟨hp1, hp2, hp3, hp4⟩
        | inr h => exact hC.fgLen e h)
      (by dsimp only [applyOptFgEntry, pushInitFgEntry, List.length_cons]; rw [Nat.add_right_comm]; exact Nat.succ_le_succ hC.fgListLe)
      (by rw [hFind]; exact (mem_support_bind_iff _ _ _).mpr ⟨dk, hDk, by rw [mem_support_pure_iff]⟩)

private theorem simQ_gdhInitFinishSpec (P : Primitives) (u : Bytes) {S : Setup}
    (vs : GdhVMState S) (hasOpk : Bool) (sid : SessionId S) (pe : PrincipalEntry)
    (bundle : PreKeyBundleInput) (ekASk ekAPk ss kemCt : Bytes) (isHonest fresh : Bool) :
    simulateQ (gapDhImplW P u)
      (gdhInitFinishSpec primSigDdhOp ddhOp vs hasOpk sid pe bundle ekASk ekAPk ss kemCt isHonest fresh) =
    let spkSk := match vs.stA.st1.sim.base.spkBundles.find? fun e =>
        P.pow8 e.2.spkPk == P.pow8 bundle.spkB with
      | some (_, b) => b.spkSk
      | none => match vs.stA.st1.sim.advKeyPows.find? fun q => q.2 == P.pow8 bundle.spkB with
        | some (sk, _) => sk
        | none => []
    let pos1 := computePosPure P pe.secIKA0 spkSk pe.ikAPk bundle.spkB
    let pos2 := computePosPure P ekASk [] ekAPk bundle.ikB
    let pos3 := computePosPure P ekASk [] ekAPk bundle.spkB
    let pos4? := bundle.opkB?.map fun x => computePosPure P ekASk [] ekAPk x.2
    let hdr : HandshakeHdr :=
      { ikAPk := pe.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId,
        opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
    let mkEntry (dk drKeyRand : DRKey) : KeyIndInitiatorEntry S :=
      { sid := sid, honestPeer := none, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
        peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
        spkHonest := false, opkHonest := false, pqspkHonest := false,
        ekASk := ekASk, fresh := fresh, drKeyReal := dk, drKeyRand := drKeyRand,
        hdr := hdr, tested := false }
    let stepPair : ProbComp (DRKey × Option FgPatchEntry) :=
      match fgFindMatchPure (guardedDdh P.isValidDhTriple) pos1 pos2 pos3 pos4? ss vs.stA.st1.sim.fgL with
      | some dk => pure (dk, none)
      | none => simulateQ (gapDhImplW P u) (sampleDRKey96VM (W := SigDdhW)) >>= fun dk =>
          pure (dk, some { pos1 := pos1, pos2 := pos2, pos3 := pos3, pos4? := pos4?, ss := ss, dk := dk })
    stepPair >>= fun pair =>
      simulateQ (gapDhImplW P u) (do
        let p? ← findPartnerSpec primSigDdhOp PartnerFields.ofResp vs.stA.st1.sim.base.respSessions
          (.ofInit (mkEntry pair.1 pair.1))
        match p? with
        | some r => pure r.drKeyRand
        | none => sampleDRKey96VM (W := SigDdhW)) >>= fun drKeyRand =>
      pure (if isHonest then .hdrResp hdr else .initUnfreshResp pair.1 hdr,
        pushInitSessState (applyOptFgEntry vs pair.2) hasOpk (mkEntry pair.1 drKeyRand)) := by
  have hSimIte : ∀ {α β : Type} (c : Bool) (x y : α) (z : β),
      simulateQ (gapDhImplW P u) (if c = true then pure (x, z) else pure (y, z)) =
        pure (if c = true then x else y, z) := by
    intro α β c x y z; cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_pure]
  dsimp only [gdhInitFinishSpec]
  simp only [simulateQ_bind, simQ_lookupSpkSkSpec, simQ_computePosSpec, pure_bind]
  cases bundle.opkB? <;>
    (simp only [pure_bind, simulateQ_bind, simQ_computePosSpec, simQ_fgFindMatchSpec,
        Option.map_none, Option.map_some]
     cases fgFindMatchPure (guardedDdh P.isValidDhTriple) _ _ _ _ ss vs.stA.st1.sim.fgL with
     | some dk =>
       simp only [pure_bind, simulateQ_bind, bind_assoc, applyOptFgEntry]
       congr 1; funext p?
       cases p? <;> simp only [simulateQ_pure, simulateQ_bind, pure_bind, hSimIte]
     | none =>
       simp only [simulateQ_bind, pure_bind, bind_assoc, applyOptFgEntry]
       congr 1; funext dk
       simp only [pushInitFgEntry]
       congr 1; funext p?
       cases p? <;> simp only [simulateQ_pure, simulateQ_bind, pure_bind, hSimIte])

private def peerSigPk (b : Bytes) : Option (Nat × PrincipalEntry) → Bytes
  | some (_, p) => p.ikAPk
  | none => b

private theorem peer_sigPk_eq (b : Bytes) :
    ∀ o : Option (Nat × PrincipalEntry),
      (match o with
       | some (_, p) => (true, p.ikAPk, !p.corrupted)
       | none => (false, b, false)).2.1 =
      peerSigPk b o
  | none => rfl
  | some _ => rfl

private def peerFresh : Option (Nat × PrincipalEntry) → Bool
  | some (_, p) => !p.corrupted
  | none => false

private def peerHonestOpt (o : Option (Nat × PrincipalEntry)) : Option Nat :=
  o.bind fun (k, e) => if !e.corrupted then some k else none

private theorem peerHonestOpt_isSome : ∀ o : Option (Nat × PrincipalEntry),
    (peerHonestOpt o).isSome = peerFresh o
  | none => rfl
  | some (_, e) => by dsimp only [peerHonestOpt, peerFresh, Option.bind]; cases e.corrupted <;> rfl

private theorem peer_isHonest_eq (b : Bytes) :
    ∀ o : Option (Nat × PrincipalEntry),
      (match o with
       | some (_, p) => (true, p.ikAPk, !p.corrupted)
       | none => (false, b, false)).1 =
      o.isSome
  | none => rfl
  | some _ => rfl

private theorem peer_fresh_eq (b : Bytes) :
    ∀ o : Option (Nat × PrincipalEntry),
      (match o with
       | some (_, p) => (true, p.ikAPk, !p.corrupted)
       | none => (false, b, false)).2.2 =
      peerFresh o
  | none => rfl
  | some _ => rfl

private theorem coupled_init_none {cfg : GdhCfg} {P : Primitives} {U V : Bytes}
    {S : Setup} {mOn mOff : Nat} {vs : GdhVMState S} {stA : FgKeyInd1KeyActiveSimState S}
    (hC : GdhCoupled cfg P U V S mOn mOff vs stA)
    {β : Type} (kL : KeyIndResponse × GdhVMState S → ProbComp β)
    (kR : KeyIndResponse × FgKeyInd1KeyActiveSimState S → ProbComp β)
    (hK : ∀ resp vs' stA', GdhLightCoupled cfg P U V (mOn + 1) mOff vs' stA' →
      (resp, vs') ∈ support (pure (KeyIndResponse.noneResp, vs) : ProbComp _) →
      EvalDistEq (kL (resp, vs')) (kR (resp, stA'))) :
    EvalDistEq ((pure (KeyIndResponse.noneResp, vs) : ProbComp _) >>= kL)
      ((pure (KeyIndResponse.noneResp, stA) : ProbComp _) >>= kR) := by
  simp only [pure_bind]
  exact hK _ _ _ (gdhCoupled_toLight_same_on hC) (by rw [mem_support_pure_iff])

private theorem coupled_init_of_bind2 {cfg : GdhCfg} {P : Primitives} {U V : Bytes}
    {S : Setup} {mOn mOff : Nat}
    {mL : ProbComp (KeyIndResponse × GdhVMState S)}
    {mR : ProbComp (KeyIndResponse × FgKeyInd1KeyActiveSimState S)}
    {mx1 my1 mx2 my2 : ProbComp Bytes}
    {fL : Bytes → Bytes → ProbComp (KeyIndResponse × GdhVMState S)}
    {fR : Bytes → Bytes → ProbComp (KeyIndResponse × FgKeyInd1KeyActiveSimState S)}
    {β : Type} (kL : KeyIndResponse × GdhVMState S → ProbComp β)
    (kR : KeyIndResponse × FgKeyInd1KeyActiveSimState S → ProbComp β)
    (hK : ∀ resp vs' stA', GdhLightCoupled cfg P U V (mOn + 1) mOff vs' stA' →
      (resp, vs') ∈ support mL → EvalDistEq (kL (resp, vs')) (kR (resp, stA')))
    (h1 : EvalDistEq mx1 my1) (h2 : EvalDistEq mx2 my2)
    (hL : mL = mx1 >>= fun a1 => mx2 >>= fun a2 => fL a1 a2)
    (hR : mR = my1 >>= fun a1 => my2 >>= fun a2 => fR a1 a2)
    (hBody : ∀ a1 a2,
      (∀ resp vs' stA', GdhLightCoupled cfg P U V (mOn + 1) mOff vs' stA' →
        (resp, vs') ∈ support (fL a1 a2) → EvalDistEq (kL (resp, vs')) (kR (resp, stA'))) →
      EvalDistEq (fL a1 a2 >>= kL) (fR a1 a2 >>= kR)) :
    EvalDistEq (mL >>= kL) (mR >>= kR) := by
  rw [hL, hR]; simp only [bind_assoc]
  refine evalDistEq_bind_of_support_l h1 fun a1 ha1 =>
    evalDistEq_bind_of_support_l h2 fun a2 ha2 =>
      hBody a1 a2 fun r v s hL' hSup => hK r v s hL' (by
        rw [hL]
        exact (mem_support_bind_iff _ _ _).mpr ⟨a1, ha1,
          (mem_support_bind_iff _ _ _).mpr ⟨a2, ha2, hSup⟩⟩)

private theorem coupled_initiate_finish {cfg : GdhCfg} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {u U V : Bytes}
    {S : Setup} {b : QueryBudget} {mOn mOff : Nat}
    {vs : GdhVMState S} {stA : FgKeyInd1KeyActiveSimState S}
    (hC : GdhCoupled cfg P U V S mOn mOff vs stA) (hTot : mOn + mOff < b.q_total)
    (hasOpk : Bool) (sid : SessionId S) (pe : PrincipalEntry) (bundle : PreKeyBundleInput)
    (ekASk ekAPk ss kemCt : Bytes)
    {β : Type} (kL : KeyIndResponse × GdhVMState S → ProbComp β)
    (kR : KeyIndResponse × FgKeyInd1KeyActiveSimState S → ProbComp β)
    (hK : ∀ resp vs' stA',
      GdhLightCoupled cfg P U V (mOn + 1) mOff vs' stA' →
      (resp, vs') ∈ support (simulateQ (gapDhImplW P u)
        (gdhInitFinishSpec primSigDdhOp ddhOp vs hasOpk sid pe bundle ekASk ekAPk ss kemCt
          (vs.stA.st1.sim.base.principals.find? (fun e => P.pow8 bundle.ikB == P.pow8 e.2.ikAPk)).isSome
          (peerFresh (vs.stA.st1.sim.base.principals.find?
            (fun e => P.pow8 bundle.ikB == P.pow8 e.2.ikAPk))))) →
      EvalDistEq (kL (resp, vs')) (kR (resp, stA'))) :
    let spkSk : Bytes := match vs.stA.st1.sim.base.spkBundles.find? fun e =>
        P.pow8 e.2.spkPk == P.pow8 bundle.spkB with
      | some (_, b) => b.spkSk
      | none => match vs.stA.st1.sim.advKeyPows.find? fun q => q.2 == P.pow8 bundle.spkB with
        | some (sk, _) => sk
        | none => []
    let pos1 : FgPoS := computePosPure P pe.secIKA0 spkSk pe.ikAPk bundle.spkB
    let pos2 : FgPoS := computePosPure P ekASk [] ekAPk bundle.ikB
    let pos3 : FgPoS := computePosPure P ekASk [] ekAPk bundle.spkB
    let pos4? : Option FgPoS := bundle.opkB?.map fun x => computePosPure P ekASk [] ekAPk x.2
    let hdr : HandshakeHdr :=
      { ikAPk := pe.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId,
        opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
    let peer? := vs.stA.st1.sim.base.principals.find? fun e => P.pow8 bundle.ikB == P.pow8 e.2.ikAPk
    EvalDistEq
      (simulateQ (gapDhImplW P u)
        (gdhInitFinishSpec primSigDdhOp ddhOp vs hasOpk sid pe bundle ekASk ekAPk ss kemCt
          peer?.isSome (peerFresh peer?)) >>= kL)
      (simulateQ (gapDhImpl P u)
        (SignalPqxdh.Security.liftGdhToSign do
          let res ← SignalPqxdh.Security.fgPatch b.q_total pos1 pos2 pos3 pos4? ss stA.st1.sim.fgL
          let honestPeer ← SignalPqxdh.Security.embedPrim
            (SignalPqxdh.Security.isHonestUncorruptedPeerPrim S vs.stA.st1.sim.base.principals bundle.ikB)
          let prov ← SignalPqxdh.Security.embedPrim
            (SignalPqxdh.Security.checkBundleProvenancePrim S vs.stA.st1.sim.base.principals
              stA.st1.sim.base.spkBundles stA.st1.sim.base.opkEntries bundle)
          let mkEntry (dr : DRKey) : KeyIndInitiatorEntry S :=
            { sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
              peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
              spkHonest := prov.1, opkHonest := prov.2.1, pqspkHonest := prov.2.2,
              ekASk := ekASk, fresh := honestPeer.isSome, drKeyReal := res.1, drKeyRand := dr,
              hdr := hdr, tested := false }
          let drKeyRand ← SignalPqxdh.Security.chooseInitPartnerDrKeyRandGdh stA.st1.sim.base.respSessions
            (mkEntry res.1)
          let sim' : SignalPqxdh.Security.FgKeyIndSimState S :=
            ⟨{ stA.st1.sim.base with
                principals := vs.stA.st1.sim.base.principals,
                sessions := mkEntry drKeyRand :: stA.st1.sim.base.sessions },
             res.2, stA.st1.sim.rawRoCache, stA.st1.sim.advRoLog, stA.st1.sim.advKeyPows⟩
          let found ← SignalPqxdh.Security.embedPrim
            (SignalPqxdh.Security.findHonestPrincipalPrim S vs.stA.st1.sim.base.principals bundle.ikB)
          match found with
          | some _ => pure (KeyIndResponse.hdrResp hdr, sim',
              if hasOpk then stA.sendOpkCnt + 1 else stA.sendOpkCnt)
          | none => pure (KeyIndResponse.initUnfreshResp res.1 hdr, sim',
              if hasOpk then stA.sendOpkCnt + 1 else stA.sendOpkCnt)) >>= fun x =>
        kR (x.1, ⟨⟨x.2.1, stA.st1.sigBudget⟩, stA.resolvedPrin?, x.2.2⟩)) := by
  intro spkSk pos1 pos2 pos3 pos4? hdr peer?
  have hFgEq : vs.stA.st1.sim.fgL = stA.st1.sim.fgL := by rw [hC.stEq]; rfl
  have hRespEq : vs.stA.st1.sim.base.respSessions = stA.st1.sim.base.respSessions := by rw [hC.stEq]; rfl
  have hFgLeR : stA.st1.sim.fgL.length ≤ b.q_total := by
    rw [← hFgEq]; exact Nat.le_trans hC.fgListLe (Nat.le_of_lt hTot)
  have hRespLen : stA.st1.sim.base.respSessions.length ≤ S.N_sess_tot := by
    rw [← hRespEq]; exact Nat.le_trans (Nat.le_add_left _ _) hC.structInv.sessSum_le_N_sess_tot
  have hp4Len : FgPosLen32Opt pos4? := by
    intro q hq; dsimp only [pos4?] at hq
    cases hOp : bundle.opkB? with
    | none => rw [hOp] at hq; cases hq
    | some op => rw [hOp] at hq; simp only [Option.map_some, Option.some.injEq] at hq; subst hq; exact computePos_len32 hP ekASk [] ekAPk op.2
  have hHonestPeer :
      simulateQ (gapDhImpl P u) (SignalPqxdh.Security.liftGdhToSign (SignalPqxdh.Security.embedPrim
        (SignalPqxdh.Security.isHonestUncorruptedPeerPrim S vs.stA.st1.sim.base.principals bundle.ikB))) =
      pure (peerHonestOpt peer?) := by
    rw [simulateQ_gapDhImpl_liftGdhToSign_embedPrim]
    exact sim_primBase_secIsHonestUncorruptedPeer P S vs.stA.st1.sim.base.principals bundle.ikB hC.structInv.prin_len_le_N_dh
  obtain ⟨prov, hProv⟩ := exists_simQ_checkBundleProvenancePrim S P u
    vs.stA.st1.sim.base.principals stA.st1.sim.base.spkBundles stA.st1.sim.base.opkEntries
    bundle hC.structInv.prin_len_le_N_dh
  have hFindHon :
      simulateQ (gapDhImpl P u) (SignalPqxdh.Security.liftGdhToSign (SignalPqxdh.Security.embedPrim
        (SignalPqxdh.Security.findHonestPrincipalPrim S vs.stA.st1.sim.base.principals bundle.ikB))) =
      pure peer? := by
    rw [simulateQ_gapDhImpl_liftGdhToSign_embedPrim]
    exact sim_primBase_secFindHonestPrincipal P S vs.stA.st1.sim.base.principals bundle.ikB hC.structInv.prin_len_le_N_dh
  set honestPeer : Option Nat := peerHonestOpt peer?
  have hFreshEq : honestPeer.isSome = peerFresh peer? := peerHonestOpt_isSome peer?
  let mkEntryL (dk dr : DRKey) : KeyIndInitiatorEntry S :=
    { sid := sid, honestPeer := none, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
      peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
      spkHonest := false, opkHonest := false, pqspkHonest := false,
      ekASk := ekASk, fresh := peerFresh peer?, drKeyReal := dk, drKeyRand := dr,
      hdr := hdr, tested := false }
  let mkEntryR (dk dr : DRKey) : KeyIndInitiatorEntry S :=
    { sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
      peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
      spkHonest := prov.1, opkHonest := prov.2.1, pqspkHonest := prov.2.2,
      ekASk := ekASk, fresh := honestPeer.isSome, drKeyReal := dk, drKeyRand := dr,
      hdr := hdr, tested := false }
  have hMkStrip : ∀ dk dr, mkEntryL dk dr = stripGdhEntry (mkEntryR dk dr) := fun dk dr => by
    dsimp only [mkEntryL, mkEntryR, stripGdhEntry, stripProv]; rw [hFreshEq]
  rw [simQ_gdhInitFinishSpec P u vs hasOpk sid pe bundle ekASk ekAPk ss kemCt peer?.isSome (peerFresh peer?),
    simulateQ_gapDhImpl_liftGdhToSign_bind,
    simQ_fgPatch_rhs P u b.q_total pos1 pos2 pos3 pos4? ss stA.st1.sim.fgL hFgLeR]
  dsimp only; simp only [bind_assoc, pure_bind]
  refine evalDistEq_fgPatch_step hP hC (computePos_len32 hP pe.secIKA0 spkSk pe.ikAPk bundle.spkB)
    (computePos_len32 hP ekASk [] ekAPk bundle.ikB) (computePos_len32 hP ekASk [] ekAPk bundle.spkB) hp4Len
    _ _ ?_
  intro dk optE fgL1 hFg1 hSim1 hLen1 hList1 hPairSup
  dsimp only
  simp only [simulateQ_gapDhImpl_liftGdhToSign_bind, hHonestPeer, hProv, hFindHon, pure_bind, bind_assoc]
  rw [hRespEq]
  refine evalDistEq_bind_of_support_l
    (evalDistEq_chooseInitPartnerDrKeyRandGdh P u stA.st1.sim.base.respSessions
      (mkEntryL dk dk) (mkEntryR dk dk) (hMkStrip dk dk) hRespLen) fun drKeyRand hDr => ?_
  have hLight : GdhLightCoupled cfg P U V (mOn + 1) mOff
      (pushInitSessState (applyOptFgEntry vs optE) hasOpk (mkEntryL dk drKeyRand))
      ⟨⟨⟨{ stA.st1.sim.base with
            principals := vs.stA.st1.sim.base.principals,
            sessions := mkEntryR dk drKeyRand :: stA.st1.sim.base.sessions },
          fgL1, stA.st1.sim.rawRoCache, stA.st1.sim.advRoLog, stA.st1.sim.advKeyPows⟩,
        stA.st1.sigBudget⟩, stA.resolvedPrin?, if hasOpk then stA.sendOpkCnt + 1 else stA.sendOpkCnt⟩ := by
    refine ⟨?_, gdhSimRel_sameShadow hSim1 ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩, hLen1, hList1, ?_, ?_⟩
    · cases optE <;> dsimp only [applyOptFgEntry, pushInitFgEntry, pushInitSessState, stripGdhState] at hFg1 ⊢ <;>
      · rw [hFg1, hC.stEq]; dsimp only [stripGdhState]; rw [List.map_cons, ← hMkStrip]
    · cases optE <;> dsimp only [applyOptFgEntry, pushInitFgEntry, pushInitSessState] <;>
        (cases hasOpk <;> [exact Nat.le_trans hC.sendOpkLe (Nat.le_succ mOn); exact Nat.succ_le_succ hC.sendOpkLe])
    · cases optE <;> exact hC.prinKeyEq
  have hSup : (if peer?.isSome then KeyIndResponse.hdrResp hdr else KeyIndResponse.initUnfreshResp dk hdr,
        pushInitSessState (applyOptFgEntry vs optE) hasOpk (mkEntryL dk drKeyRand)) ∈
      support (simulateQ (gapDhImplW P u) (gdhInitFinishSpec primSigDdhOp ddhOp vs hasOpk sid pe bundle
        ekASk ekAPk ss kemCt peer?.isSome (peerFresh peer?))) := by
    rw [simQ_gdhInitFinishSpec]; dsimp only
    rw [← hRespEq] at hDr
    exact (mem_support_bind_iff _ _ _).mpr ⟨(dk, optE), hPairSup,
      (mem_support_bind_iff _ _ _).mpr ⟨drKeyRand, hDr, by rw [mem_support_pure_iff]⟩⟩
  have hMatch (sim' : SignalPqxdh.Security.FgKeyIndSimState S) :
      (match peer? with
        | some _ => (pure (KeyIndResponse.hdrResp hdr, sim', if hasOpk then stA.sendOpkCnt + 1 else stA.sendOpkCnt) :
            OracleComp SignalPqxdh.Security.GdhSimSpec _)
        | none => pure (KeyIndResponse.initUnfreshResp dk hdr, sim', if hasOpk then stA.sendOpkCnt + 1 else stA.sendOpkCnt)) =
      pure (if peer?.isSome then KeyIndResponse.hdrResp hdr else KeyIndResponse.initUnfreshResp dk hdr,
        sim', if hasOpk then stA.sendOpkCnt + 1 else stA.sendOpkCnt) := by
    cases peer? <;> rfl
  rw [hMatch, simulateQ_gapDhImpl_liftGdhToSign_pure, pure_bind]
  exact hK _ _ _ hLight hSup

private theorem coupled_initiate_core {cfg : GdhCfg} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {u U V : Bytes}
    {S : Setup} {b : QueryBudget} {mOn mOff : Nat}
    {vs : GdhVMState S} {stA : FgKeyInd1KeyActiveSimState S}
    (hC : GdhCoupled cfg P U V S mOn mOff vs stA) (hTot : mOn + mOff < b.q_total)
    (hasOpk : Bool) (sid : SessionId S) (uPrin : Fin S.N_id) (bundle : PreKeyBundleInput)
    {β : Type} (kL : KeyIndResponse × GdhVMState S → ProbComp β)
    (kR : KeyIndResponse × FgKeyInd1KeyActiveSimState S → ProbComp β)
    (hK : ∀ resp vs' stA',
      GdhLightCoupled cfg P U V (mOn + 1) mOff vs' stA' →
      (resp, vs') ∈ support (simulateQ (gapDhImplW P u)
        (gdhHandleInitiateSpec primSigDdhOp ddhOp cfg b vs hasOpk sid uPrin bundle)) →
      EvalDistEq (kL (resp, vs')) (kR (resp, stA'))) :
    EvalDistEq
      (simulateQ (gapDhImplW P u)
        (gdhHandleInitiateSpec primSigDdhOp ddhOp cfg b vs hasOpk sid uPrin bundle) >>= kL)
      (simulateQ (gapDhImpl P u)
        (SignalPqxdh.Delta.KeyInd1KeyActiveShallow.fgInitiateActiveGdh (cfg.toParams U V).dhFlag
          (cfg.toParams U V).opkMode (cfg.toParams U V).ephIdx S b.q_total (cfg.toParams U V).U
          hasOpk sid uPrin bundle stA) >>= kR) := by
  have hOpkNeg : (!if hasOpk = true then bundle.opkB?.isSome else !bundle.opkB?.isSome) =
      !(hasOpk == bundle.opkB?.isSome) := by
    cases hasOpk <;> cases bundle.opkB? <;> rfl
  have hPrinEq : vs.stA.st1.sim.base.principals = stA.st1.sim.base.principals := by rw [hC.stEq]; rfl
  have hSpkEq : vs.stA.st1.sim.base.spkBundles = stA.st1.sim.base.spkBundles := by rw [hC.stEq]; rfl
  have hOpkEq : vs.stA.st1.sim.base.opkEntries = stA.st1.sim.base.opkEntries := by rw [hC.stEq]; rfl
  have hAdvPEq : vs.stA.st1.sim.advKeyPows = stA.st1.sim.advKeyPows := by rw [hC.stEq]; rfl
  have hSessAny : stA.st1.sim.base.sessions.any (fun e => e.sid == sid) =
      (vs.stA.st1.sim.base.sessions.find? (fun s => s.sid == sid)).isSome := by
    rw [list_isSome_find?_eq_any, show vs.stA.st1.sim.base.sessions = stA.st1.sim.base.sessions.map stripGdhEntry by rw [hC.stEq]; rfl,
      list_any_map_stripGdhEntry_sid]
  dsimp only [gdhHandleInitiateSpec] at hK ⊢
  dsimp only [SignalPqxdh.Delta.KeyInd1KeyActiveShallow.fgInitiateActiveGdh,
    SignalPqxdh.Delta.KeyInd1KeyActiveShallow.fgRunInitiateActiveGdh]
  rw [simulateQ_bind, hOpkNeg]
  cases hOpk : (hasOpk == bundle.opkB?.isSome) with
  | false =>
    rw [hOpk] at hK
    simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, simulateQ_pure,
      simulateQ_gapDhImpl_liftGdhToSign_pure, pure_bind] at hK ⊢
    exact coupled_init_none hC kL kR hK
  | true =>
    rw [hOpk] at hK
    simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, hSessAny] at hK ⊢
    cases hSid : vs.stA.st1.sim.base.sessions.find? (fun s => s.sid == sid) with
    | some _ =>
      rw [hSid] at hK
      simp only [Option.isSome_some, ↓reduceIte, simulateQ_pure,
        simulateQ_gapDhImpl_liftGdhToSign_pure, pure_bind] at hK ⊢
      exact coupled_init_none hC kL kR hK
    | none =>
      rw [hSid] at hK
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hK ⊢
      rw [show stA.st1.sim.base.principals.find? (fun p => p.1 == ↑uPrin) =
          vs.stA.st1.sim.base.principals.find? (fun p => p.1 == ↑uPrin) by rw [hPrinEq]]
      cases hPrin : vs.stA.st1.sim.base.principals.find? (fun p => p.1 == ↑uPrin) with
      | none =>
        rw [hPrin] at hK
        simp only [simulateQ_pure, simulateQ_gapDhImpl_liftGdhToSign_pure, pure_bind] at hK ⊢
        exact coupled_init_none hC kL kR hK
      | some p =>
        rw [hPrin] at hK
        rcases p with ⟨uid, pe⟩
        have hKoskR :
            simulateQ (gapDhImpl P u) (SignalPqxdh.Security.liftGdhToSign
              (SignalPqxdh.Security.embedPrim (SignalPqxdh.Security.FgGapDh.koskBundleOkPrim S
                stA.st1.sim.base.principals stA.st1.sim.base.spkBundles
                stA.st1.sim.base.opkEntries stA.st1.sim.advKeyPows bundle))) =
            pure (koskBundleOkPure P vs.stA.st1.sim.base.principals vs.stA.st1.sim.base.spkBundles
              vs.stA.st1.sim.base.opkEntries vs.stA.st1.sim.advKeyPows bundle) := by
          rw [← hPrinEq, ← hSpkEq, ← hOpkEq, ← hAdvPEq, simulateQ_gapDhImpl_liftGdhToSign_embedPrim]
          exact sim_primBase_koskBundleOk P S _ _ _ _ bundle
            hC.structInv.prin_len_le_N_dh hC.structInv.spk_len_le_N_dh hC.structInv.opk_len_le_N_dh
        have hKoskEq :
            simulateQ (gapDhImplW P u) (gdhKoskBundleOkSpec primSigDdhOp
              vs.stA.st1.sim.base.principals vs.stA.st1.sim.base.spkBundles
              vs.stA.st1.sim.base.opkEntries vs.stA.st1.sim.advKeyPows bundle) =
            pure (koskBundleOkPure P vs.stA.st1.sim.base.principals vs.stA.st1.sim.base.spkBundles
              vs.stA.st1.sim.base.opkEntries vs.stA.st1.sim.advKeyPows bundle) :=
          (simQ_gdhKoskBundleOkSpec_eq S P u _ _ _ _ bundle
            hC.structInv.prin_len_le_N_dh hC.structInv.spk_len_le_N_dh hC.structInv.opk_len_le_N_dh).trans
            (sim_primBase_koskBundleOk P S _ _ _ _ bundle
              hC.structInv.prin_len_le_N_dh hC.structInv.spk_len_le_N_dh hC.structInv.opk_len_le_N_dh)
        simp only [simulateQ_bind, hKoskEq, simulateQ_gapDhImpl_liftGdhToSign_bind, hKoskR, pure_bind] at hK ⊢
        cases hKoskVal : koskBundleOkPure P vs.stA.st1.sim.base.principals vs.stA.st1.sim.base.spkBundles
            vs.stA.st1.sim.base.opkEntries vs.stA.st1.sim.advKeyPows bundle with
        | false =>
          rw [hKoskVal] at hK
          simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, simulateQ_pure,
            simulateQ_gapDhImpl_liftGdhToSign_pure, pure_bind] at hK ⊢
          exact coupled_init_none hC kL kR hK
        | true =>
          rw [hKoskVal] at hK
          simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at hK ⊢
          apply coupled_init_of_bind2 kL kR hK
            (evalDistEq_gapDhImplW_sampleBytes_32 P u) (evalDistEq_gapDhImplW_sampleBytes_32 P u)
          · simp only [simulateQ_bind]; rfl
          · simp only [simulateQ_gapDhImpl_liftGdhToSign_bind, simulateQ_gapDhImpl_liftGdhToSign_unifGdh, bind_assoc]; rfl
          · intro ekASk0 kemSeed hK2
            set peer? := vs.stA.st1.sim.base.principals.find? (fun e => P.pow8 bundle.ikB == P.pow8 e.2.ikAPk)
            set sigPkB : Bytes := peerSigPk bundle.ikB peer?
            have hResSig :
                simulateQ (gapDhImpl P u) (SignalPqxdh.Security.liftGdhToSign
                  (SignalPqxdh.Security.embedPrim (SignalPqxdh.Security.FgGapDh.resolveSigPkPrim S
                    stA.st1.sim.base.principals bundle.ikB))) = pure sigPkB := by
              rw [← hPrinEq, simulateQ_gapDhImpl_liftGdhToSign_embedPrim,
                sim_primBase_resolveSigPk P S vs.stA.st1.sim.base.principals bundle.ikB
                  hC.structInv.prin_len_le_N_dh]
              congr 1
              change (match peer? with | some (_, pe) => pe.ikSignPk | none => bundle.ikB) =
                peerSigPk bundle.ikB peer?
              cases hPeer : peer? with
              | none => rfl
              | some pr => exact (hC.prinKeyEq pr (List.mem_of_find?_eq_some hPeer)).2
            rw [simM_findHonestPrinSpec P (gapDhImplW P u) (fun _ _ => simQ_prim_val P u), pure_bind,
              simM_checkBundleSigsSpec P (gapDhImplW P u) (fun _ _ => simQ_prim_val P u), pure_bind] at hK2 ⊢
            erw [peer_sigPk_eq bundle.ikB peer?] at hK2 ⊢
            rw [hResSig, pure_bind, simQ_primQ_rhs_val P u (q := .sigVerify ..) rfl, pure_bind,
              simQ_primQ_rhs_val P u (q := .sigVerify ..) rfl, pure_bind]
            cases hSig : (P.sigVerify sigPkB (SignalPqxdh.encodeEC bundle.spkB) bundle.spkSig &&
                P.sigVerify sigPkB (SignalPqxdh.encodeKEM bundle.pqspkB) bundle.pqspkSig) with
            | false =>
              rw [hSig] at hK2
              simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, simulateQ_pure,
                simulateQ_gapDhImpl_liftGdhToSign_pure, pure_bind] at hK2 ⊢
              exact coupled_init_none hC kL kR hK2
            | true =>
              rw [hSig] at hK2
              simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, simulateQ_bind,
                simQ_prim_val P u (q := .kemEncaps ..) rfl, pure_bind,
                simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_primQ_rhs_val P u (q := .kemEncaps ..) rfl] at hK2 ⊢
              cases hEnc : P.kemEncaps bundle.pqspkB kemSeed with
              | none =>
                rw [hEnc] at hK2
                simp only [simulateQ_pure, simulateQ_gapDhImpl_liftGdhToSign_pure, pure_bind] at hK2 ⊢
                exact coupled_init_none hC kL kR hK2
              | some encPair =>
                rw [hEnc] at hK2
                rcases encPair with ⟨ss, kemCt⟩
                have hSendLe : vs.stA.sendOpkCnt ≤ b.q_total :=
                  Nat.le_trans hC.sendOpkLe (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_lt hTot))
                have hSessLe : vs.stA.st1.sim.base.sessions.length ≤ b.q_total :=
                  Nat.le_trans hC.structInv.sessLen (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_lt hTot))
                have hUseU :
                    (if (!cfg.dhFlag) = true then
                      if cfg.opkMode = true then
                        if hasOpk = true then vs.stA.sendOpkCnt == effIdx cfg.ephIdx b else false
                      else vs.stA.st1.sim.base.sessions.length == effIdx cfg.ephIdx b
                    else false) =
                    (if hasOpk = true then
                      !(cfg.toParams U V).dhFlag &&
                        (if (cfg.toParams U V).opkMode = true then stA.sendOpkCnt
                          else stA.st1.sim.base.sessions.length) == (cfg.toParams U V).ephIdx
                    else
                      !(cfg.toParams U V).dhFlag &&
                        (!(cfg.toParams U V).opkMode &&
                          stA.st1.sim.base.sessions.length == (cfg.toParams U V).ephIdx)) := by
                  dsimp only [GdhCfg.toParams]
                  rw [← show vs.stA.sendOpkCnt = stA.sendOpkCnt by rw [hC.stEq]; rfl,
                    ← show vs.stA.st1.sim.base.sessions.length = stA.st1.sim.base.sessions.length by
                      rw [hC.stEq]; dsimp only [stripGdhState]; rw [List.length_map],
                    effIdx_eq_iff hSendLe, effIdx_eq_iff hSessLe]
                  have hBool : ∀ (d o h : Bool) (a b1 e : Nat),
                      (if (!d) = true then if o = true then if h = true then a == e else false else b1 == e
                        else false) =
                      (if h = true then !d && (if o = true then a else b1) == e
                        else !d && (!o && b1 == e)) := by
                    intro d o h a b1 e; cases d <;> cases o <;> cases h <;> rfl
                  exact hBool _ _ _ _ _ _
                have hUEq : (cfg.toParams U V).U = vs.U := (gdhSimRel_uv hC.simRel).1.symm
                set useU : Bool :=
                  if (!cfg.dhFlag) = true then
                    if cfg.opkMode = true then
                      if hasOpk = true then vs.stA.sendOpkCnt == effIdx cfg.ephIdx b else false
                    else vs.stA.st1.sim.base.sessions.length == effIdx cfg.ephIdx b
                  else false
                set ekASk : Bytes := if useU = true then [] else ekASk0
                set ekAPk : Bytes := if useU = true then vs.U else P.x25519Base ekASk0
                have hEkPair1 : (if useU = true then ([], vs.U) else (ekASk0, P.x25519Base ekASk0)).1 = ekASk := by
                  dsimp only [ekASk]; cases useU <;> rfl
                have hEkPair2 : (if useU = true then ([], vs.U) else (ekASk0, P.x25519Base ekASk0)).2 = ekAPk := by
                  dsimp only [ekAPk]; cases useU <;> rfl
                have hSpkLookup :
                    simulateQ (gapDhImpl P u) (SignalPqxdh.Security.liftGdhToSign
                      (SignalPqxdh.Security.embedPrim (SignalPqxdh.Security.FgGapDh.lookupSpkSkPrim S
                        stA.st1.sim.base.spkBundles stA.st1.sim.advKeyPows bundle.spkB))) =
                    pure (match vs.stA.st1.sim.base.spkBundles.find? fun e =>
                        P.pow8 e.2.spkPk == P.pow8 bundle.spkB with
                      | some (_, b) => b.spkSk
                      | none => match vs.stA.st1.sim.advKeyPows.find? fun q => q.2 == P.pow8 bundle.spkB with
                        | some (sk, _) => sk
                        | none => []) := by
                  rw [simulateQ_gapDhImpl_liftGdhToSign_embedPrim, ← hSpkEq, ← hAdvPEq,
                    ← simQ_lookupSpkSkPrim_eq S P u vs.stA.st1.sim.base.spkBundles
                      vs.stA.st1.sim.advKeyPows bundle.spkB hC.structInv.spk_len_le_N_dh,
                    simQ_lookupSpkSkSpec]
                have hOptMap : Option.map (fun p => computePosPure P ekASk p.1 ekAPk p.2)
                    (Option.map (fun x => ([], x.2)) bundle.opkB?) =
                    (bundle.opkB?.map fun x => computePosPure P ekASk [] ekAPk x.2) := by
                  cases bundle.opkB? <;> rfl
                dsimp only at hK2 ⊢
                simp only [simulateQ_bind, simQ_prim_val P u (q := .x25519Base _) rfl, pure_bind] at hK2 ⊢
                rw [hEkPair1, hEkPair2] at hK2 ⊢
                erw [peer_isHonest_eq bundle.ikB peer?, peer_fresh_eq bundle.ikB peer?] at hK2 ⊢
                rw [simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_primQ_rhs_val P u (q := .x25519Base _) rfl, pure_bind,
                  ← hUseU, hUEq, simulateQ_gapDhImpl_liftGdhToSign_bind, hSpkLookup, pure_bind,
                  simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_computeTwoSideOrPairPos_eq, pure_bind,
                  simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_computeTwoSideOrPairPos_eq, pure_bind,
                  simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_computeTwoSideOrPairPos_eq, pure_bind,
                  simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_computeOptPos_eq, pure_bind, hOptMap,
                  ← hPrinEq, bind_assoc]
                simp_rw [simulateQ_pure, pure_bind]
                exact coupled_initiate_finish (u := u) hP hC hTot hasOpk sid pe bundle ekASk ekAPk ss kemCt kL kR hK2

private theorem coupled_initiateOPK {cfg : GdhCfg} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {u U V : Bytes}
    {S : Setup} {b : QueryBudget} {mOn mOff : Nat}
    {vs : GdhVMState S} {stA : FgKeyInd1KeyActiveSimState S}
    (hC : GdhCoupled cfg P U V S mOn mOff vs stA) (hTot : mOn + mOff < b.q_total)
    (uPrin : Fin S.N_id) (j : Fin S.N_send_opk) (bundle : PreKeyBundleInput) :
    CoupledStep cfg P u U V b mOn mOff (.initiateOPK uPrin j bundle) vs stA := by
  refine coupledStep_of_light hC fun kL kR hK => ?_
  simp only [isRoQuery, Bool.false_eq_true, ↓reduceIte] at hK ⊢
  exact coupled_initiate_core hP hC hTot true (.sendOPK uPrin j) uPrin bundle kL kR hK

private theorem coupled_initiateNoOPK {cfg : GdhCfg} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {u U V : Bytes}
    {S : Setup} {b : QueryBudget} {mOn mOff : Nat}
    {vs : GdhVMState S} {stA : FgKeyInd1KeyActiveSimState S}
    (hC : GdhCoupled cfg P U V S mOn mOff vs stA) (hTot : mOn + mOff < b.q_total)
    (uPrin : Fin S.N_id) (j : Fin S.N_send_no_opk) (bundle : PreKeyBundleInput) :
    CoupledStep cfg P u U V b mOn mOff (.initiateNoOPK uPrin j bundle) vs stA := by
  refine coupledStep_of_light hC fun kL kR hK => ?_
  simp only [isRoQuery, Bool.false_eq_true, ↓reduceIte] at hK ⊢
  exact coupled_initiate_core hP hC hTot false (.sendNoOPK uPrin j) uPrin bundle kL kR hK

/-! ### 4c. `acceptOPK` / `acceptNoOPK` & Full Handler Dispatcher Coupling -/

private theorem simQ_gdhAcceptFinishSpec (P : Primitives) (u : Bytes) {S : Setup}
    (opkMode : Bool) (vs : GdhVMState S) (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv)
    (thirdVal : Nat) (sid : SessionId S) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (oEntry? : Option OpkEntry) (hdr : HandshakeHdr) (ss dh4Check : Bytes) (senderHonest : Bool) :
    simulateQ (gapDhImplW P u)
      (gdhAcceptFinishSpec primSigDdhOp ddhOp opkMode vs isOpk k j thirdVal sid
        kEntry bEntry oEntry? hdr ss dh4Check senderHonest) =
    let pos1 := computePosPure P [] bEntry.spkSk hdr.ikAPk bEntry.spkPk
    let pos2 := computePosPure P [] kEntry.secIKA0 hdr.ekAPk kEntry.ikAPk
    let pos3 := computePosPure P [] bEntry.spkSk hdr.ekAPk bEntry.spkPk
    let pos4? : Option FgPoS :=
      if isOpk then
        if opkMode then
          let oe := oEntry?.getD { opkSk := [], opkPk := [], consumed := false }
          some (computePosPure P [] oe.opkSk hdr.ekAPk oe.opkPk)
        else
          some (.secret dh4Check (P.isCanonical dh4Check))
      else none
    let mkResp (dk dr : DRKey) : KeyIndRespEntry S :=
      { sid := sid, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk,
        opkPk? := if isOpk then oEntry?.map OpkEntry.opkPk else none,
        pqspkPk := bEntry.pqspkPk, hdr := hdr, senderHonest := senderHonest,
        drKeyReal := dk, drKeyRand := dr }
    let stepPair : ProbComp (DRKey × Option FgPatchEntry) :=
      match fgFindMatchPure (guardedDdh P.isValidDhTriple) pos1 pos2 pos3 pos4? ss vs.stA.st1.sim.fgL with
      | some dk => pure (dk, none)
      | none => simulateQ (gapDhImplW P u) (sampleDRKey96VM (W := SigDdhW)) >>= fun dk =>
          pure (dk, some { pos1 := pos1, pos2 := pos2, pos3 := pos3, pos4? := pos4?, ss := ss, dk := dk })
    stepPair >>= fun pair =>
      simulateQ (gapDhImplW P u) (do
        let p? ← findPartnerSpec primSigDdhOp PartnerFields.ofInit vs.stA.st1.sim.base.sessions
          (.ofResp (mkResp pair.1 pair.1))
        match p? with
        | some s => pure s.drKeyRand
        | none => sampleDRKey96VM (W := SigDdhW)) >>= fun dkRand =>
      pure (if senderHonest then .acceptFreshResp else .drKeyResp pair.1,
        pushAcceptRespState (applyOptFgEntry vs pair.2) isOpk k j thirdVal hdr (mkResp pair.1 dkRand)) := by
  dsimp only [gdhAcceptFinishSpec]
  rw [simulateQ_bind, simQ_computePosSpec, pure_bind,
    simulateQ_bind, simQ_computePosSpec, pure_bind,
    simulateQ_bind, simQ_computePosSpec, pure_bind]
  cases isOpk <;>
    [simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, pure_bind];
      (cases opkMode <;> simp only [↓reduceIte, Bool.false_eq_true, simulateQ_bind,
        simQ_computePosSpec, simQ_prim_val P u (q := .isCanonical _) rfl, pure_bind])]
  all_goals
    rw [simQ_fgFindMatchSpec, pure_bind]
    cases fgFindMatchPure (guardedDdh P.isValidDhTriple) _ _ _ _ ss vs.stA.st1.sim.fgL with
    | some dk =>
      simp only [pure_bind, simulateQ_bind, applyOptFgEntry_sessions, bind_assoc]
      congr 1; funext p?; cases p? <;> simp only [simulateQ_pure, simulateQ_bind, pure_bind]
    | none =>
      simp only [simulateQ_bind, pure_bind, bind_assoc]
      congr 1; funext dk; rw [applyOptFgEntry_sessions]
      congr 1; funext p?; cases p? <;> simp only [simulateQ_pure, simulateQ_bind, pure_bind]

private theorem bytes_bne_eq_not_decide (a b : Bytes) : (a != b) = !decide (a = b) := by
  by_cases h : a = b
  · simp only [h, bne_self_eq_false, decide_true, Bool.not_true]
  · simp only [bne, decide_eq_false h, Bool.not_false, beq_eq_false_iff_ne.mpr h]

private def gdhAcceptBodyEval (P : Primitives) (u : Bytes) {S : Setup}
    (opkMode : Bool) (vs : GdhVMState S) (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv)
    (thirdVal : Nat) (sid : SessionId S) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (hdr : HandshakeHdr) (senderHonest : Bool) : ProbComp (KeyIndResponse × GdhVMState S) :=
  match (if isOpk then (vs.stA.st1.sim.base.opkEntries.find? fun e => e.1 == (k.1, j.1, thirdVal)).bind
      fun p => if !p.2.consumed then some (some p.2) else none else some none) with
  | none => pure (.noneResp, vs)
  | some oEntry? =>
    let seenOk := !decide ((k.1, hdr.pqspkId, hdr.spkId, hdr.ekAPk) ∈ vs.stA.st1.sim.base.seenKyberBaseKeys)
    let canon := P.isCanonical hdr.ekAPk
    let dh1Zero := P.x25519 (List.replicate 32 0) hdr.ikAPk
    let dh2Zero := P.x25519 (List.replicate 32 0) hdr.ekAPk
    let dh4Val := if isOpk && !opkMode then
        P.x25519 (oEntry?.getD { opkSk := [], opkPk := [], consumed := false }).opkSk hdr.ekAPk
      else []
    let dh4Ok := if isOpk && !opkMode then dh4Val != List.replicate 32 0 else true
    if !(seenOk && canon && (dh1Zero != List.replicate 32 0) &&
        (dh2Zero != List.replicate 32 0) && dh4Ok) then
      pure (.noneResp, vs)
    else match P.kemDecaps bEntry.pqspkSk hdr.kemCt with
    | none => pure (.noneResp, vs)
    | some ss =>
      simulateQ (gapDhImplW P u)
        (gdhAcceptFinishSpec primSigDdhOp ddhOp opkMode vs isOpk k j thirdVal sid
          kEntry bEntry oEntry? hdr ss dh4Val senderHonest)

private theorem simQ_gdhAcceptPostSenderSpec (P : Primitives) (u : Bytes) {S : Setup}
    (opkMode : Bool) (vs : GdhVMState S) (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv)
    (thirdVal : Nat) (sid : SessionId S) (hdr : HandshakeHdr) (senderHonest senderOk : Bool) :
    simulateQ (gapDhImplW P u)
      (gdhAcceptPostSenderSpec primSigDdhOp ddhOp opkMode vs isOpk k j thirdVal sid hdr
        senderHonest senderOk) =
    if !senderOk then pure (.noneResp, vs)
    else match vs.stA.st1.sim.base.principals.find? (fun p => p.1 == k.1) with
    | none => pure (.noneResp, vs)
    | some (_, kEntry) =>
      match vs.stA.st1.sim.base.spkBundles.find? (fun e => e.1 == (k.1, j.1)) with
      | none => pure (.noneResp, vs)
      | some (_, bEntry) =>
        gdhAcceptBodyEval P u opkMode vs isOpk k j thirdVal sid kEntry bEntry hdr senderHonest := by
  dsimp only [gdhAcceptPostSenderSpec, gdhAcceptBodyEval]
  cases senderOk
  · simp only [Bool.not_false, ↓reduceIte, simulateQ_pure]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases vs.stA.st1.sim.base.principals.find? (fun p => p.1 == k.1) with
    | none => simp only [simulateQ_pure]
    | some p =>
      cases vs.stA.st1.sim.base.spkBundles.find? (fun e => e.1 == (k.1, j.1)) with
      | none => simp only [simulateQ_pure]
      | some b =>
        cases (if isOpk then (vs.stA.st1.sim.base.opkEntries.find? fun e => e.1 == (k.1, j.1, thirdVal)).bind
            fun p => if !p.2.consumed then some (some p.2) else none else some none) with
        | none => simp only [simulateQ_pure]
        | some oEntry? =>
          cases decide ((k.1, hdr.pqspkId, hdr.spkId, hdr.ekAPk) ∈ vs.stA.st1.sim.base.seenKyberBaseKeys)
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and,
              simulateQ_bind, simQ_prim_val P u (q := .isCanonical _) rfl, pure_bind]
            cases P.isCanonical hdr.ekAPk
            · simp only [Bool.not_false, ↓reduceIte, Bool.false_and, simulateQ_pure]
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
                simulateQ_bind, simQ_prim_val P u (q := .x25519 ..) rfl, pure_bind]
              rw [bytes_bne_eq_not_decide (P.x25519 (List.replicate 32 0) hdr.ikAPk),
                bytes_bne_eq_not_decide (P.x25519 (List.replicate 32 0) hdr.ekAPk)]
              cases decide (P.x25519 (List.replicate 32 0) hdr.ikAPk = List.replicate 32 0)
              · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and,
                  simulateQ_bind, simQ_prim_val P u (q := .x25519 ..) rfl, pure_bind]
                cases decide (P.x25519 (List.replicate 32 0) hdr.ekAPk = List.replicate 32 0)
                · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
                  cases isOpk with
                  | false =>
                    simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte, Bool.not_true,
                      simulateQ_bind, pure_bind, simQ_prim_val P u (q := .kemDecaps ..) rfl]
                    cases P.kemDecaps b.2.pqspkSk hdr.kemCt <;> simp only [simulateQ_pure]
                  | true =>
                    cases opkMode with
                    | true =>
                      simp only [↓reduceIte, Bool.not_true, Bool.and_false, Bool.false_eq_true,
                        simulateQ_bind, pure_bind, simQ_prim_val P u (q := .kemDecaps ..) rfl]
                      cases P.kemDecaps b.2.pqspkSk hdr.kemCt <;> simp only [simulateQ_pure]
                    | false =>
                      simp only [↓reduceIte, Bool.not_false, Bool.and_true, simulateQ_bind,
                        simQ_prim_val P u (q := .x25519 ..) rfl, pure_bind, bytes_bne_eq_not_decide]
                      cases decide (P.x25519 (oEntry?.getD { opkSk := [], opkPk := [], consumed := false }).opkSk hdr.ekAPk =
                          List.replicate 32 0)
                      · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                          simulateQ_bind, simQ_prim_val P u (q := .kemDecaps ..) rfl, pure_bind]
                        cases P.kemDecaps b.2.pqspkSk hdr.kemCt <;> simp only [simulateQ_pure]
                      · simp only [Bool.not_true, Bool.not_false, ↓reduceIte, simulateQ_pure]
                · simp only [↓reduceIte, Bool.not_true, Bool.false_and, Bool.not_false, simulateQ_pure]
              · simp only [↓reduceIte, Bool.not_true, Bool.false_and, Bool.not_false, simulateQ_pure]
          · simp only [↓reduceIte, Bool.not_true, Bool.false_and, Bool.not_false, simulateQ_pure]

private theorem simQ_gdhHandleAcceptSpec (P : Primitives) (u : Bytes) {S : Setup}
    (opkMode : Bool) (vs : GdhVMState S) (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv)
    (thirdVal : Nat) (sid : SessionId S) (hdr : HandshakeHdr) :
    simulateQ (gapDhImplW P u)
      (gdhHandleAcceptSpec primSigDdhOp ddhOp opkMode vs isOpk k j thirdVal sid hdr) =
    if !GdhEvalAcceptHandshake.gdhAcceptHdrOk isOpk j thirdVal hdr then
      pure (.noneResp, vs)
    else if decide ((k.1, j.1, thirdVal) ∈
        if isOpk then vs.stA.st1.sim.base.usedRecvOPK else vs.stA.st1.sim.base.usedRecvNoOPK) then
      pure (.noneResp, vs)
    else
      let hon? := vs.stA.st1.sim.base.principals.find? fun e => P.pow8 hdr.ikAPk == P.pow8 e.2.ikAPk
      let senderOk := hon?.isSome || vs.stA.st1.sim.advKeyPows.any (fun q => q.2 == P.pow8 hdr.ikAPk)
      if !senderOk then pure (.noneResp, vs)
      else match vs.stA.st1.sim.base.principals.find? (fun p => p.1 == k.1) with
      | none => pure (.noneResp, vs)
      | some (_, kEntry) =>
        match vs.stA.st1.sim.base.spkBundles.find? (fun e => e.1 == (k.1, j.1)) with
        | none => pure (.noneResp, vs)
        | some (_, bEntry) =>
          gdhAcceptBodyEval P u opkMode vs isOpk k j thirdVal sid kEntry bEntry hdr hon?.isSome := by
  dsimp only [gdhHandleAcceptSpec]
  cases GdhEvalAcceptHandshake.gdhAcceptHdrOk isOpk j thirdVal hdr
  · simp only [Bool.not_false, ↓reduceIte, simulateQ_pure]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases decide ((k.1, j.1, thirdVal) ∈
        if isOpk then vs.stA.st1.sim.base.usedRecvOPK else vs.stA.st1.sim.base.usedRecvNoOPK)
    · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
        simM_findHonestPrinSpec P (gapDhImplW P u) (fun _ _ => simQ_prim_val P u), pure_bind]
      set hon? := vs.stA.st1.sim.base.principals.find? fun e => P.pow8 hdr.ikAPk == P.pow8 e.2.ikAPk
      cases hHon : hon?.isSome with
      | true =>
        simp only [↓reduceIte, Bool.true_or]
        exact simQ_gdhAcceptPostSenderSpec P u opkMode vs isOpk k j thirdVal sid hdr true true
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, simulateQ_bind,
          simQ_prim_val P u (q := .pow8 _) rfl, pure_bind, Option.isSome_map]
        rw [list_isSome_find?_eq_any]
        exact simQ_gdhAcceptPostSenderSpec P u opkMode vs isOpk k j thirdVal sid hdr false _
    · simp only [↓reduceIte, simulateQ_pure]

private theorem checkAndMarkKyber_not_mem {l : List (Nat × SignalPqxdh.KeyId × SignalPqxdh.KeyId × Bytes)}
    {k : Nat} {a b : SignalPqxdh.KeyId} {e : Bytes} (h : (k, a, b, e) ∉ l) :
    SignalPqxdh.checkAndMarkKyberBaseKeySeen l k a b e = (true, (k, a, b, e) :: l) := by
  dsimp only [SignalPqxdh.checkAndMarkKyberBaseKeySeen]
  have hCont : l.contains (k, a, b, e) = false := by
    cases hc : l.contains (k, a, b, e)
    · rfl
    · exact absurd (List.contains_iff_mem.mp hc) h
  simp only [hCont, Bool.false_eq_true, ↓reduceIte]

private theorem checkAndMarkKyber_mem {l : List (Nat × SignalPqxdh.KeyId × SignalPqxdh.KeyId × Bytes)}
    {k : Nat} {a b : SignalPqxdh.KeyId} {e : Bytes} (h : (k, a, b, e) ∈ l) :
    (SignalPqxdh.checkAndMarkKyberBaseKeySeen l k a b e).1 = false := by
  dsimp only [SignalPqxdh.checkAndMarkKyberBaseKeySeen]
  have hCont : l.contains (k, a, b, e) = true := List.contains_iff_mem.mpr h
  simp only [hCont, ↓reduceIte]

private theorem coupled_accept_finish {cfg : GdhCfg} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {u U V : Bytes}
    {S : Setup} {b : QueryBudget} {mOn mOff : Nat}
    {vs : GdhVMState S} {stA : FgKeyInd1KeyActiveSimState S}
    (hC : GdhCoupled cfg P U V S mOn mOff vs stA) (hTot : mOn + mOff < b.q_total)
    (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (sid : SessionId S)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry? : Option OpkEntry)
    (hdr : HandshakeHdr) (ss dh4Check : Bytes)
    (hSeenNot : (k.1, hdr.pqspkId, hdr.spkId, hdr.ekAPk) ∉ vs.stA.st1.sim.base.seenKyberBaseKeys)
    (hDh4Len : isOpk = true → cfg.opkMode = false → dh4Check.length ≤ 32)
    (opkEntriesR : List ((Nat × Nat × Nat) × OpkEntry))
    (usedRecvOPKR usedRecvNoOPKR : List (Nat × Nat × Nat))
    (hOpkEnt : (if isOpk then vs.stA.st1.sim.base.opkEntries.map (fun e =>
        if e.1 == (k.1, j.1, thirdVal) then (e.1, { e.2 with consumed := true }) else e)
      else vs.stA.st1.sim.base.opkEntries) = opkEntriesR)
    (hUsedOpk : (if isOpk then (k.1, j.1, thirdVal) :: vs.stA.st1.sim.base.usedRecvOPK
      else vs.stA.st1.sim.base.usedRecvOPK) = usedRecvOPKR)
    (hUsedNoOpk : (if isOpk then vs.stA.st1.sim.base.usedRecvNoOPK
      else (k.1, j.1, thirdVal) :: vs.stA.st1.sim.base.usedRecvNoOPK) = usedRecvNoOPKR)
    (pos4? : Option FgPoS)
    (hPos4Eq : pos4? =
      if isOpk then
        if cfg.opkMode then
          let oe := oEntry?.getD { opkSk := [], opkPk := [], consumed := false }
          some (computePosPure P [] oe.opkSk hdr.ekAPk oe.opkPk)
        else
          some (.secret dh4Check (P.isCanonical dh4Check))
      else none)
    {β : Type} (kL : KeyIndResponse × GdhVMState S → ProbComp β)
    (kR : KeyIndResponse × FgKeyInd1KeyActiveSimState S → ProbComp β)
    (hK : ∀ resp vs' stA',
      GdhLightCoupled cfg P U V (mOn + 1) mOff vs' stA' →
      (resp, vs') ∈ support (simulateQ (gapDhImplW P u)
        (gdhAcceptFinishSpec primSigDdhOp ddhOp cfg.opkMode vs isOpk k j thirdVal sid
          kEntry bEntry oEntry? hdr ss dh4Check
          (vs.stA.st1.sim.base.principals.find? fun e => P.pow8 hdr.ikAPk == P.pow8 e.2.ikAPk).isSome)) →
      EvalDistEq (kL (resp, vs')) (kR (resp, stA'))) :
    let pos1 := computePosPure P [] bEntry.spkSk hdr.ikAPk bEntry.spkPk
    let pos2 := computePosPure P [] kEntry.secIKA0 hdr.ekAPk kEntry.ikAPk
    let pos3 := computePosPure P [] bEntry.spkSk hdr.ekAPk bEntry.spkPk
    let hon? := vs.stA.st1.sim.base.principals.find? fun e => P.pow8 hdr.ikAPk == P.pow8 e.2.ikAPk
    EvalDistEq
      (simulateQ (gapDhImplW P u)
        (gdhAcceptFinishSpec primSigDdhOp ddhOp cfg.opkMode vs isOpk k j thirdVal sid
          kEntry bEntry oEntry? hdr ss dh4Check hon?.isSome) >>= kL)
      (simulateQ (gapDhImpl P u)
        (SignalPqxdh.Security.liftGdhToSign (do
          let res ← SignalPqxdh.Security.fgPatch b.q_total pos1 pos2 pos3 pos4? ss stA.st1.sim.fgL
          let senderHonestOpt ← SignalPqxdh.Security.FgGapDh.embedPrim
            (SignalPqxdh.Security.FgGapDh.findHonestPrincipalPrim S stA.st1.sim.base.principals hdr.ikAPk)
          let drKeyRand ← SignalPqxdh.Security.choosePartnerDrKeyRandGdh stA.st1.sim.base.sessions
            { sid := sid, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk,
              opkPk? := if isOpk then oEntry?.map OpkEntry.opkPk else none,
              pqspkPk := bEntry.pqspkPk, hdr := hdr, senderHonest := senderHonestOpt.isSome,
              drKeyReal := res.1, drKeyRand := res.1 }
          let sim' : SignalPqxdh.Security.FgKeyIndSimState S :=
            { base :=
                { secb := stA.st1.sim.base.secb, principals := stA.st1.sim.base.principals,
                  spkBundles := stA.st1.sim.base.spkBundles, opkEntries := opkEntriesR,
                  sessions := stA.st1.sim.base.sessions,
                  respSessions :=
                    { sid := sid, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk,
                      opkPk? := if isOpk then oEntry?.map OpkEntry.opkPk else none,
                      pqspkPk := bEntry.pqspkPk, hdr := hdr, senderHonest := senderHonestOpt.isSome,
                      drKeyReal := res.1, drKeyRand := drKeyRand } :: stA.st1.sim.base.respSessions,
                  usedRecvOPK := usedRecvOPKR, usedRecvNoOPK := usedRecvNoOPKR,
                  seenKyberBaseKeys := (SignalPqxdh.checkAndMarkKyberBaseKeySeen
                    stA.st1.sim.base.seenKyberBaseKeys k.1 hdr.pqspkId hdr.spkId hdr.ekAPk).2,
                  roCache := stA.st1.sim.base.roCache, advKeys := stA.st1.sim.base.advKeys },
              fgL := res.2, rawRoCache := stA.st1.sim.rawRoCache,
              advRoLog := stA.st1.sim.advRoLog, advKeyPows := stA.st1.sim.advKeyPows }
          match senderHonestOpt with
          | some _ => pure (KeyIndResponse.acceptFreshResp, sim')
          | none => pure (KeyIndResponse.drKeyResp res.1, sim'))) >>= fun x =>
        simulateQ (gapDhImpl P u)
          (pure (x.1, ⟨⟨x.2, stA.st1.sigBudget⟩, stA.resolvedPrin?, stA.sendOpkCnt⟩)) >>= kR) := by
  intro pos1 pos2 pos3 hon?
  have hFgEq : vs.stA.st1.sim.fgL = stA.st1.sim.fgL := by rw [hC.stEq]; rfl
  have hSessEq : vs.stA.st1.sim.base.sessions = stA.st1.sim.base.sessions.map stripGdhEntry := by rw [hC.stEq]; rfl
  have hPrinEq : vs.stA.st1.sim.base.principals = stA.st1.sim.base.principals := by rw [hC.stEq]; rfl
  have hSeenBaseEq : vs.stA.st1.sim.base.seenKyberBaseKeys = stA.st1.sim.base.seenKyberBaseKeys := by rw [hC.stEq]; rfl
  let mkResp (dk dr : DRKey) : KeyIndRespEntry S :=
    { sid := sid, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk,
      opkPk? := if isOpk then oEntry?.map OpkEntry.opkPk else none,
      pqspkPk := bEntry.pqspkPk, hdr := hdr, senderHonest := hon?.isSome,
      drKeyReal := dk, drKeyRand := dr }
  have hFgLeR : stA.st1.sim.fgL.length ≤ b.q_total := by
    rw [← hFgEq]; exact Nat.le_trans hC.fgListLe (Nat.le_of_lt hTot)
  have hSessLenR : stA.st1.sim.base.sessions.length ≤ S.N_dh := by
    rw [← List.length_map (f := stripGdhEntry), ← hSessEq]; exact hC.structInv.sess_len_le_N_dh
  have hp4Len : FgPosLen32Opt pos4? := by
    intro q hq; rw [hPos4Eq] at hq
    cases hIsO : isOpk with
    | false => rw [hIsO] at hq; simp only [Bool.false_eq_true, ↓reduceIte] at hq; cases hq
    | true =>
      rw [hIsO] at hq
      cases hOm : cfg.opkMode with
      | true => rw [hOm] at hq; simp only [↓reduceIte, Option.some.injEq] at hq; subst hq; exact computePos_len32 hP [] _ hdr.ekAPk _
      | false => rw [hOm] at hq; simp only [↓reduceIte, Bool.false_eq_true, Option.some.injEq] at hq; subst hq; exact hDh4Len hIsO hOm
  have hHonR :
      simulateQ (gapDhImpl P u)
        (SignalPqxdh.Security.liftGdhToSign (SignalPqxdh.Security.FgGapDh.embedPrim
          (SignalPqxdh.Security.FgGapDh.findHonestPrincipalPrim S stA.st1.sim.base.principals hdr.ikAPk))) =
      pure hon? := by
    rw [simulateQ_gapDhImpl_liftGdhToSign_fgEmbedPrim, ← hPrinEq]
    exact sim_primBase_findHonestPrincipal P S vs.stA.st1.sim.base.principals hdr.ikAPk hC.structInv.prin_len_le_N_dh
  have hSeenEq :
      (SignalPqxdh.checkAndMarkKyberBaseKeySeen stA.st1.sim.base.seenKyberBaseKeys k.1
        hdr.pqspkId hdr.spkId hdr.ekAPk).2 =
      (k.1, hdr.pqspkId, hdr.spkId, hdr.ekAPk) :: vs.stA.st1.sim.base.seenKyberBaseKeys := by
    rw [← hSeenBaseEq, checkAndMarkKyber_not_mem hSeenNot]
  rw [simQ_gdhAcceptFinishSpec P u cfg.opkMode vs isOpk k j thirdVal sid kEntry bEntry oEntry? hdr ss dh4Check hon?.isSome]
  dsimp only; rw [← hPos4Eq]
  simp only [simulateQ_gapDhImpl_liftGdhToSign_bind]
  rw [simQ_fgPatch_rhs P u b.q_total pos1 pos2 pos3 pos4? ss stA.st1.sim.fgL hFgLeR]
  simp only [bind_assoc, pure_bind]
  refine evalDistEq_fgPatch_step hP hC (computePos_len32 hP [] bEntry.spkSk hdr.ikAPk bEntry.spkPk)
    (computePos_len32 hP [] kEntry.secIKA0 hdr.ekAPk kEntry.ikAPk)
    (computePos_len32 hP [] bEntry.spkSk hdr.ekAPk bEntry.spkPk) hp4Len
    _ _ ?_
  intro dk optE fgL1 hFg1 hSim1 hLen1 hList1 hPairSup
  dsimp only
  simp only [hHonR, pure_bind, simulateQ_pure]
  rw [hSessEq]
  refine evalDistEq_bind_of_support_l
    (evalDistEq_choosePartnerDrKeyRandGdh P u stA.st1.sim.base.sessions (mkResp dk dk) hSessLenR)
    fun dkRand hDr => ?_
  have hLight : GdhLightCoupled cfg P U V (mOn + 1) mOff
      (pushAcceptRespState (applyOptFgEntry vs optE) isOpk k j thirdVal hdr (mkResp dk dkRand))
      ⟨⟨{ base :=
            { stA.st1.sim.base with
              opkEntries := opkEntriesR,
              respSessions := mkResp dk dkRand :: stA.st1.sim.base.respSessions,
              usedRecvOPK := usedRecvOPKR, usedRecvNoOPK := usedRecvNoOPKR,
              seenKyberBaseKeys := (SignalPqxdh.checkAndMarkKyberBaseKeySeen
                stA.st1.sim.base.seenKyberBaseKeys k.1 hdr.pqspkId hdr.spkId hdr.ekAPk).2 },
          fgL := fgL1, rawRoCache := stA.st1.sim.rawRoCache,
          advRoLog := stA.st1.sim.advRoLog, advKeyPows := stA.st1.sim.advKeyPows },
        stA.st1.sigBudget⟩, stA.resolvedPrin?, stA.sendOpkCnt⟩ := by
    refine ⟨?_, gdhSimRel_sameShadow hSim1 ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩, hLen1, hList1, ?_, ?_⟩
    · cases optE <;> dsimp only [applyOptFgEntry, pushInitFgEntry, pushAcceptRespState,
          GdhEvalAcceptTail.consumeOpksList, stripGdhState] at hFg1 ⊢ <;>
      · rw [hOpkEnt, hUsedOpk, hUsedNoOpk, ← hSeenEq, hFg1, hC.stEq]; rfl
    · cases optE <;> exact Nat.le_trans hC.sendOpkLe (Nat.le_succ mOn)
    · cases optE <;> exact hC.prinKeyEq
  have hSup : (if hon?.isSome then KeyIndResponse.acceptFreshResp else KeyIndResponse.drKeyResp dk,
        pushAcceptRespState (applyOptFgEntry vs optE) isOpk k j thirdVal hdr (mkResp dk dkRand)) ∈
      support (simulateQ (gapDhImplW P u) (gdhAcceptFinishSpec primSigDdhOp ddhOp cfg.opkMode vs isOpk
        k j thirdVal sid kEntry bEntry oEntry? hdr ss dh4Check hon?.isSome)) := by
    rw [simQ_gdhAcceptFinishSpec]; dsimp only; rw [← hPos4Eq]; rw [← hSessEq] at hDr
    exact (mem_support_bind_iff _ _ _).mpr ⟨(dk, optE), hPairSup,
      (mem_support_bind_iff _ _ _).mpr ⟨dkRand, hDr, by rw [mem_support_pure_iff]⟩⟩
  have hMatch (sim' : SignalPqxdh.Security.FgKeyIndSimState S) :
      (match hon? with
        | some _ => (pure (KeyIndResponse.acceptFreshResp, sim') :
            OracleComp SignalPqxdh.Security.GdhSimSpec _)
        | none => pure (KeyIndResponse.drKeyResp dk, sim')) =
      pure (if hon?.isSome then KeyIndResponse.acceptFreshResp else KeyIndResponse.drKeyResp dk, sim') := by
    cases hon? <;> rfl
  rw [hMatch, simulateQ_gapDhImpl_liftGdhToSign_pure, pure_bind]
  exact hK _ _ _ hLight hSup

private theorem uint32_beq_ofNat_eq (a : UInt32) (n : Nat) :
    (a == UInt32.ofNat n) = (a.toNat == n % 2 ^ 32) := by
  refine Bool.eq_iff_iff.mpr ?_
  simp only [beq_iff_eq]
  have hMod : (UInt32.ofNat n).toNat = n % 2 ^ 32 := rfl
  exact ⟨fun h => by rw [h, hMod],
    fun h => UInt32.toNat_inj.mp (by rw [hMod]; exact h)⟩

private theorem gdhAcceptHdrOk_true {S : Setup} (j : Fin S.N_recv) (o : Nat) (hdr : HandshakeHdr) :
    GdhEvalAcceptHandshake.gdhAcceptHdrOk true j o hdr =
      (hdr.spkId == UInt32.ofNat j.1 && hdr.pqspkId == UInt32.ofNat j.1 &&
        hdr.opkId? == some (UInt32.ofNat o) && hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32) := by
  dsimp only [GdhEvalAcceptHandshake.gdhAcceptHdrOk]
  rw [uint32_beq_ofNat_eq hdr.spkId j.1, uint32_beq_ofNat_eq hdr.pqspkId j.1]
  cases hdr.opkId? with
  | none =>
    have hOpt : ((none : Option UInt32) == some (UInt32.ofNat o)) = false := rfl
    rw [hOpt]
    simp only [↓reduceIte, Bool.and_false, Bool.false_and]
  | some v =>
    have hOpt : (some v == some (UInt32.ofNat o)) = (v.toNat == o % 2 ^ 32) := by
      rw [← uint32_beq_ofNat_eq]
      exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, Option.some.injEq])
    rw [hOpt]
    simp only [↓reduceIte]
    cases (hdr.spkId.toNat == j.1 % 2 ^ 32) <;>
    cases (hdr.pqspkId.toNat == j.1 % 2 ^ 32) <;>
    cases (hdr.ikAPk.length == 32) <;>
    cases (hdr.ekAPk.length == 32) <;>
    cases (v.toNat == o % 2 ^ 32) <;> rfl

private theorem gdhAcceptHdrOk_false {S : Setup} (j : Fin S.N_recv) (l : Nat) (hdr : HandshakeHdr) :
    GdhEvalAcceptHandshake.gdhAcceptHdrOk false j l hdr =
      (hdr.spkId == UInt32.ofNat j.1 && hdr.pqspkId == UInt32.ofNat j.1 &&
        hdr.opkId? == none && hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32) := by
  dsimp only [GdhEvalAcceptHandshake.gdhAcceptHdrOk]
  rw [uint32_beq_ofNat_eq hdr.spkId j.1, uint32_beq_ofNat_eq hdr.pqspkId j.1]
  cases hdr.opkId? with
  | none =>
    have hOpt : ((none : Option UInt32) == none) = true := rfl
    rw [hOpt]
    simp only [Bool.false_eq_true, ↓reduceIte, Option.isNone_none, Bool.and_true, Bool.and_assoc]
  | some v =>
    have hOpt : (some v == (none : Option UInt32)) = false := rfl
    rw [hOpt]
    simp only [Bool.false_eq_true, ↓reduceIte, Option.isNone_some, Bool.and_false, Bool.false_and]

private theorem coupled_accept_none {cfg : GdhCfg} {P : Primitives} {u U V : Bytes}
    {S : Setup} {mOn mOff : Nat} {vs : GdhVMState S} {stA : FgKeyInd1KeyActiveSimState S}
    (hC : GdhCoupled cfg P U V S mOn mOff vs stA)
    {β : Type} (kL : KeyIndResponse × GdhVMState S → ProbComp β)
    (kR : KeyIndResponse × FgKeyInd1KeyActiveSimState S → ProbComp β)
    (hK : ∀ resp vs' stA', GdhLightCoupled cfg P U V (mOn + 1) mOff vs' stA' →
      (resp, vs') ∈ support (pure (KeyIndResponse.noneResp, vs) : ProbComp _) →
      EvalDistEq (kL (resp, vs')) (kR (resp, stA'))) :
    EvalDistEq ((pure (KeyIndResponse.noneResp, vs) : ProbComp _) >>= kL)
      ((simulateQ (gapDhImpl P u)
        (SignalPqxdh.Security.liftGdhToSign (pure (KeyIndResponse.noneResp, stA.st1.sim))) >>=
          fun x => simulateQ (gapDhImpl P u)
            (pure (x.1, ⟨⟨x.2, stA.st1.sigBudget⟩, stA.resolvedPrin?, stA.sendOpkCnt⟩))) >>= kR) := by
  simp only [simulateQ_gapDhImpl_liftGdhToSign_pure, pure_bind, simulateQ_pure]
  exact hK _ _ _ (gdhCoupled_toLight_same_on hC) (by simp only [mem_support_pure_iff])

private theorem checkAndMarkKyber_fst_eq {S : Setup} {vs : GdhVMState S}
    {stA : FgKeyInd1KeyActiveSimState S}
    (hSeen : vs.stA.st1.sim.base.seenKyberBaseKeys = stA.st1.sim.base.seenKyberBaseKeys)
    (k : Nat) (pqspkId spkId : SignalPqxdh.KeyId) (ekAPk : Bytes) :
    (SignalPqxdh.checkAndMarkKyberBaseKeySeen stA.st1.sim.base.seenKyberBaseKeys k
      pqspkId spkId ekAPk).1 =
    !decide ((k, pqspkId, spkId, ekAPk) ∈ vs.stA.st1.sim.base.seenKyberBaseKeys) := by
  rw [← hSeen]
  by_cases hm : (k, pqspkId, spkId, ekAPk) ∈ vs.stA.st1.sim.base.seenKyberBaseKeys
  · rw [checkAndMarkKyber_mem hm, decide_eq_true hm]; rfl
  · rw [checkAndMarkKyber_not_mem hm, decide_eq_false hm]; rfl

private theorem coupled_accept_if {cfg : GdhCfg} {P : Primitives} {u U V : Bytes}
    {S : Setup} {mOn mOff : Nat}
    {vs : GdhVMState S} {stA : FgKeyInd1KeyActiveSimState S}
    (hC : GdhCoupled cfg P U V S mOn mOff vs stA)
    (bCheck : Bool)
    (mL : ProbComp (KeyIndResponse × GdhVMState S))
    (mR : OracleComp SignalPqxdh.Security.GdhSimSpec
      (KeyIndResponse × SignalPqxdh.Security.FgKeyIndSimState S))
    {β : Type} (kL : KeyIndResponse × GdhVMState S → ProbComp β)
    (kR : KeyIndResponse × FgKeyInd1KeyActiveSimState S → ProbComp β)
    (hK : ∀ resp vs' stA', GdhLightCoupled cfg P U V (mOn + 1) mOff vs' stA' →
      (resp, vs') ∈ support (if !bCheck then pure (KeyIndResponse.noneResp, vs) else mL) →
      EvalDistEq (kL (resp, vs')) (kR (resp, stA')))
    (hTrue : bCheck = true →
      (∀ resp vs' stA', GdhLightCoupled cfg P U V (mOn + 1) mOff vs' stA' →
        (resp, vs') ∈ support mL → EvalDistEq (kL (resp, vs')) (kR (resp, stA'))) →
      EvalDistEq (mL >>= kL)
        ((simulateQ (gapDhImpl P u) (SignalPqxdh.Security.liftGdhToSign mR) >>=
          fun x => simulateQ (gapDhImpl P u)
            (pure (x.1, ⟨⟨x.2, stA.st1.sigBudget⟩, stA.resolvedPrin?, stA.sendOpkCnt⟩))) >>= kR)) :
    EvalDistEq
      ((if !bCheck then pure (KeyIndResponse.noneResp, vs) else mL) >>= kL)
      ((simulateQ (gapDhImpl P u) (SignalPqxdh.Security.liftGdhToSign
        (if !bCheck then pure (KeyIndResponse.noneResp, stA.st1.sim) else mR)) >>=
          fun x => simulateQ (gapDhImpl P u)
            (pure (x.1, ⟨⟨x.2, stA.st1.sigBudget⟩, stA.resolvedPrin?, stA.sendOpkCnt⟩))) >>= kR) := by
  cases bCheck with
  | false =>
    simp only [Bool.not_false, ↓reduceIte] at hK ⊢
    exact coupled_accept_none hC kL kR hK
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hK ⊢
    exact hTrue rfl hK

private theorem not_mem_of_and4_true {p : Prop} [Decidable p] {a b c : Bool}
    (h : (!decide p && a && b && c) = true) : ¬ p := by
  intro hm; rw [decide_eq_true hm] at h
  simp only [Bool.not_true, Bool.false_and] at h; exact Bool.false_ne_true h

private theorem not_mem_of_and5_true {p : Prop} [Decidable p] {a b c d : Bool}
    (h : (!decide p && a && b && c && d) = true) : ¬ p := by
  intro hm; rw [decide_eq_true hm] at h
  simp only [Bool.not_true, Bool.false_and] at h; exact Bool.false_ne_true h

private theorem coupled_accept_pre {cfg : GdhCfg} {P : Primitives} {u U V : Bytes}
    {S : Setup} {mOn mOff : Nat}
    {vs : GdhVMState S} {stA : FgKeyInd1KeyActiveSimState S}
    (hC : GdhCoupled cfg P U V S mOn mOff vs stA)
    (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (sid : SessionId S)
    (hdr : HandshakeHdr) (hdrCond : Bool)
    (hHdrOk : GdhEvalAcceptHandshake.gdhAcceptHdrOk isOpk j thirdVal hdr = hdrCond)
    (usedList : List (Nat × Nat × Nat))
    (hUsed : usedList = if isOpk then stA.st1.sim.base.usedRecvOPK else stA.st1.sim.base.usedRecvNoOPK)
    (mRBody : PrincipalEntry → SpkBundleEntry →
      OracleComp SignalPqxdh.Security.GdhSimSpec (KeyIndResponse × SignalPqxdh.Security.FgKeyIndSimState S))
    {β : Type} (kL : KeyIndResponse × GdhVMState S → ProbComp β)
    (kR : KeyIndResponse × FgKeyInd1KeyActiveSimState S → ProbComp β)
    (hK : ∀ resp vs' stA', GdhLightCoupled cfg P U V (mOn + 1) mOff vs' stA' →
      (resp, vs') ∈ support (simulateQ (gapDhImplW P u)
        (gdhHandleAcceptSpec primSigDdhOp ddhOp cfg.opkMode vs isOpk k j thirdVal sid hdr)) →
      EvalDistEq (kL (resp, vs')) (kR (resp, stA')))
    (hBody : ∀ (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry),
      let mL := gdhAcceptBodyEval P u cfg.opkMode vs isOpk k j thirdVal sid kEntry bEntry hdr
        (vs.stA.st1.sim.base.principals.find? fun e => P.pow8 hdr.ikAPk == P.pow8 e.2.ikAPk).isSome
      (∀ resp vs' stA', GdhLightCoupled cfg P U V (mOn + 1) mOff vs' stA' →
        (resp, vs') ∈ support mL → EvalDistEq (kL (resp, vs')) (kR (resp, stA'))) →
      EvalDistEq (mL >>= kL)
        ((simulateQ (gapDhImpl P u) (SignalPqxdh.Security.liftGdhToSign (mRBody kEntry bEntry)) >>=
          fun x => simulateQ (gapDhImpl P u)
            (pure (x.1, ⟨⟨x.2, stA.st1.sigBudget⟩, stA.resolvedPrin?, stA.sendOpkCnt⟩))) >>= kR)) :
    EvalDistEq
      (simulateQ (gapDhImplW P u)
        (gdhHandleAcceptSpec primSigDdhOp ddhOp cfg.opkMode vs isOpk k j thirdVal sid hdr) >>= kL)
      ((simulateQ (gapDhImpl P u) (SignalPqxdh.Security.liftGdhToSign (
        if !hdrCond then pure (KeyIndResponse.noneResp, stA.st1.sim)
        else if usedList.contains (k.1, j.1, thirdVal) then
          pure (KeyIndResponse.noneResp, stA.st1.sim)
        else do
          let senderOk ← SignalPqxdh.Security.FgGapDh.embedPrim
            (SignalPqxdh.Security.FgGapDh.koskSenderOkPrim S stA.st1.sim.base.principals
              stA.st1.sim.advKeyPows hdr.ikAPk)
          if !senderOk then pure (KeyIndResponse.noneResp, stA.st1.sim)
          else match stA.st1.sim.base.principals.find? (fun p => p.1 == k.1) with
            | some (_, kEntry) =>
              match stA.st1.sim.base.spkBundles.find? (fun e => e.1 == (k.1, j.1)) with
              | some (_, bEntry) => mRBody kEntry bEntry
              | _ => pure (KeyIndResponse.noneResp, stA.st1.sim)
            | _ => pure (KeyIndResponse.noneResp, stA.st1.sim))) >>=
          fun x => simulateQ (gapDhImpl P u)
            (pure (x.1, ⟨⟨x.2, stA.st1.sigBudget⟩, stA.resolvedPrin?, stA.sendOpkCnt⟩))) >>= kR) := by
  rw [simQ_gdhHandleAcceptSpec P u cfg.opkMode vs isOpk k j thirdVal sid hdr, hHdrOk] at hK ⊢
  rw [hUsed, show (if isOpk then stA.st1.sim.base.usedRecvOPK else stA.st1.sim.base.usedRecvNoOPK).contains
      (k.1, j.1, thirdVal) = decide ((k.1, j.1, thirdVal) ∈
        if isOpk then vs.stA.st1.sim.base.usedRecvOPK else vs.stA.st1.sim.base.usedRecvNoOPK) by
    rw [show vs.stA.st1.sim.base.usedRecvOPK = stA.st1.sim.base.usedRecvOPK by rw [hC.stEq]; rfl,
      show vs.stA.st1.sim.base.usedRecvNoOPK = stA.st1.sim.base.usedRecvNoOPK by rw [hC.stEq]; rfl]
    exact Bool.eq_iff_iff.mpr (by simp only [List.contains_iff_mem, decide_eq_true_eq])]
  cases hdrCond
  · simp only [Bool.not_false, ↓reduceIte] at hK ⊢
    exact coupled_accept_none hC kL kR hK
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hK ⊢
    generalize decide ((k.1, j.1, thirdVal) ∈
      if isOpk then vs.stA.st1.sim.base.usedRecvOPK else vs.stA.st1.sim.base.usedRecvNoOPK) = bUsed at hK ⊢
    cases bUsed
    · simp only [Bool.false_eq_true, ↓reduceIte] at hK ⊢
      have hPrinEq : vs.stA.st1.sim.base.principals = stA.st1.sim.base.principals := by rw [hC.stEq]; rfl
      rw [simulateQ_gapDhImpl_liftGdhToSign_bind,
        show simulateQ (gapDhImpl P u) (SignalPqxdh.Security.liftGdhToSign (SignalPqxdh.Security.FgGapDh.embedPrim
          (SignalPqxdh.Security.FgGapDh.koskSenderOkPrim S stA.st1.sim.base.principals
            stA.st1.sim.advKeyPows hdr.ikAPk))) =
          pure ((vs.stA.st1.sim.base.principals.find? fun e => P.pow8 hdr.ikAPk == P.pow8 e.2.ikAPk).isSome ||
            vs.stA.st1.sim.advKeyPows.any fun q => q.2 == P.pow8 hdr.ikAPk) by
          rw [← hPrinEq, ← show vs.stA.st1.sim.advKeyPows = stA.st1.sim.advKeyPows by rw [hC.stEq]; rfl,
            simulateQ_gapDhImpl_liftGdhToSign_fgEmbedPrim]
          exact sim_primBase_koskSenderOk P S vs.stA.st1.sim.base.principals
            vs.stA.st1.sim.advKeyPows hdr.ikAPk hC.structInv.prin_len_le_N_dh,
        pure_bind]
      generalize ((vs.stA.st1.sim.base.principals.find? fun e => P.pow8 hdr.ikAPk == P.pow8 e.2.ikAPk).isSome ||
          vs.stA.st1.sim.advKeyPows.any fun q => q.2 == P.pow8 hdr.ikAPk) = bSnd at hK ⊢
      cases bSnd
      · simp only [Bool.not_false, ↓reduceIte] at hK ⊢
        exact coupled_accept_none hC kL kR hK
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hK ⊢
        rw [← hPrinEq]
        generalize vs.stA.st1.sim.base.principals.find? (fun p => p.1 == k.1) = p1 at hK ⊢
        cases p1 with
        | none => exact coupled_accept_none hC kL kR hK
        | some pk =>
          rw [← show vs.stA.st1.sim.base.spkBundles = stA.st1.sim.base.spkBundles by rw [hC.stEq]; rfl]
          generalize vs.stA.st1.sim.base.spkBundles.find? (fun e => e.1 == (k.1, j.1)) = b1 at hK ⊢
          cases b1 with
          | none => exact coupled_accept_none hC kL kR hK
          | some bk => exact hBody pk.2 bk.2 hK
    · simp only [↓reduceIte] at hK ⊢
      exact coupled_accept_none hC kL kR hK

private theorem coupled_acceptOPK_pre {cfg : GdhCfg} {P : Primitives} {u U V : Bytes}
    {S : Setup} {mOn mOff : Nat} {vs : GdhVMState S} {stA : FgKeyInd1KeyActiveSimState S}
    (hC : GdhCoupled cfg P U V S mOn mOff vs stA)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (hdr : HandshakeHdr)
    (mRBody : PrincipalEntry → SpkBundleEntry → OpkEntry →
      OracleComp SignalPqxdh.Security.GdhSimSpec (KeyIndResponse × SignalPqxdh.Security.FgKeyIndSimState S))
    {β : Type} (kL : KeyIndResponse × GdhVMState S → ProbComp β)
    (kR : KeyIndResponse × FgKeyInd1KeyActiveSimState S → ProbComp β)
    (hK : ∀ resp vs' stA', GdhLightCoupled cfg P U V (mOn + 1) mOff vs' stA' →
      (resp, vs') ∈ support (simulateQ (gapDhImplW P u)
        (gdhHandleAcceptSpec primSigDdhOp ddhOp cfg.opkMode vs true k j o.1 (.recvOPK k j o) hdr)) →
      EvalDistEq (kL (resp, vs')) (kR (resp, stA')))
    (hBody : ∀ (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry : OpkEntry),
      let mL :=
        let hon? := vs.stA.st1.sim.base.principals.find? fun e => P.pow8 hdr.ikAPk == P.pow8 e.2.ikAPk
        let dh4Val := if !cfg.opkMode then P.x25519 oEntry.opkSk hdr.ekAPk else []
        let ok := !decide ((k.1, hdr.pqspkId, hdr.spkId, hdr.ekAPk) ∈ vs.stA.st1.sim.base.seenKyberBaseKeys) &&
          P.isCanonical hdr.ekAPk &&
          (P.x25519 (List.replicate 32 0) hdr.ikAPk != List.replicate 32 0) &&
          (P.x25519 (List.replicate 32 0) hdr.ekAPk != List.replicate 32 0) &&
          (if !cfg.opkMode then dh4Val != List.replicate 32 0 else true)
        if !ok then pure (KeyIndResponse.noneResp, vs)
        else match P.kemDecaps bEntry.pqspkSk hdr.kemCt with
        | none => pure (KeyIndResponse.noneResp, vs)
        | some ss =>
          simulateQ (gapDhImplW P u)
            (gdhAcceptFinishSpec primSigDdhOp ddhOp cfg.opkMode vs true k j o.1 (.recvOPK k j o)
              kEntry bEntry (some oEntry) hdr ss dh4Val hon?.isSome)
      (∀ resp vs' stA', GdhLightCoupled cfg P U V (mOn + 1) mOff vs' stA' →
        (resp, vs') ∈ support mL → EvalDistEq (kL (resp, vs')) (kR (resp, stA'))) →
      EvalDistEq (mL >>= kL)
        ((simulateQ (gapDhImpl P u) (SignalPqxdh.Security.liftGdhToSign (mRBody kEntry bEntry oEntry)) >>=
          fun x => simulateQ (gapDhImpl P u)
            (pure (x.1, ⟨⟨x.2, stA.st1.sigBudget⟩, stA.resolvedPrin?, stA.sendOpkCnt⟩))) >>= kR)) :
    EvalDistEq
      (simulateQ (gapDhImplW P u)
        (gdhHandleAcceptSpec primSigDdhOp ddhOp cfg.opkMode vs true k j o.1 (.recvOPK k j o) hdr) >>= kL)
      ((simulateQ (gapDhImpl P u) (SignalPqxdh.Security.liftGdhToSign (
        if !(hdr.spkId == UInt32.ofNat j.1 && hdr.pqspkId == UInt32.ofNat j.1 &&
            hdr.opkId? == some (UInt32.ofNat o.1) && hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32) then
          pure (.noneResp, stA.st1.sim)
        else if stA.st1.sim.base.usedRecvOPK.contains (k.1, j.1, o.1) then
          pure (.noneResp, stA.st1.sim)
        else do
          let senderOk ← SignalPqxdh.Security.FgGapDh.embedPrim
            (SignalPqxdh.Security.FgGapDh.koskSenderOkPrim S stA.st1.sim.base.principals
              stA.st1.sim.advKeyPows hdr.ikAPk)
          if !senderOk then pure (.noneResp, stA.st1.sim)
          else match stA.st1.sim.base.principals.find? (fun p => p.1 == k.1) with
          | some (_, kEntry) =>
            match stA.st1.sim.base.spkBundles.find? (fun e => e.1 == (k.1, j.1)) with
            | some (_, bEntry) =>
              match stA.st1.sim.base.opkEntries.find? (fun e => e.1 == (k.1, j.1, o.1)) with
              | some (_, oEntry) =>
                if oEntry.consumed then pure (.noneResp, stA.st1.sim)
                else mRBody kEntry bEntry oEntry
              | _ => pure (.noneResp, stA.st1.sim)
            | _ => pure (.noneResp, stA.st1.sim)
          | _ => pure (.noneResp, stA.st1.sim))) >>=
        fun x => simulateQ (gapDhImpl P u)
          (pure (x.1, ⟨⟨x.2, stA.st1.sigBudget⟩, stA.resolvedPrin?, stA.sendOpkCnt⟩))) >>= kR) := by
  refine coupled_accept_pre hC true k j o.1 (.recvOPK k j o) hdr _ (gdhAcceptHdrOk_true j o.1 hdr)
    stA.st1.sim.base.usedRecvOPK rfl _ kL kR hK fun kEntry bEntry hK1 => ?_
  dsimp only [gdhAcceptBodyEval] at hK1 ⊢
  simp only [↓reduceIte] at hK1 ⊢
  rw [show stA.st1.sim.base.opkEntries.find? (fun e => e.1 == (k.1, j.1, o.1)) =
      vs.stA.st1.sim.base.opkEntries.find? (fun e => e.1 == (k.1, j.1, o.1)) by rw [hC.stEq]; rfl]
  generalize vs.stA.st1.sim.base.opkEntries.find? (fun e => e.1 == (k.1, j.1, o.1)) = o1 at hK1 ⊢
  cases o1 with
  | none => simp only [Option.bind_none] at hK1 ⊢; exact coupled_accept_none hC kL kR hK1
  | some ok =>
    simp only [Option.bind_some] at hK1 ⊢
    generalize ok.2.consumed = bCons at hK1 ⊢
    cases bCons with
    | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hK1 ⊢; exact coupled_accept_none hC kL kR hK1
    | false =>
      simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Option.getD_some] at hK1 ⊢
      exact hBody kEntry bEntry ok.2 hK1

private theorem coupled_acceptOPK {cfg : GdhCfg} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {u U V : Bytes}
    {S : Setup} {b : QueryBudget} {mOn mOff : Nat}
    {vs : GdhVMState S} {stA : FgKeyInd1KeyActiveSimState S}
    (hC : GdhCoupled cfg P U V S mOn mOff vs stA) (hTot : mOn + mOff < b.q_total)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (hdr : HandshakeHdr) :
    CoupledStep cfg P u U V b mOn mOff (.acceptOPK k j o hdr) vs stA := by
  refine coupledStep_of_light hC fun kL kR hK => ?_
  simp only [isRoQuery, Bool.false_eq_true, ↓reduceIte] at hK ⊢
  dsimp only [gdhHandleSpec] at hK ⊢
  dsimp only [fgKeyInd1KeyActiveStep,
    SignalPqxdh.Delta.KeyInd1KeyActiveShallow.liftSimStep1KeyActive,
    SignalPqxdh.Security.fgKeyIndStep, GdhCfg.toParams]
  rw [simulateQ_bind]
  have hOpkEq : vs.stA.st1.sim.base.opkEntries = stA.st1.sim.base.opkEntries := by rw [hC.stEq]; rfl
  have hUsedOpkEq : vs.stA.st1.sim.base.usedRecvOPK = stA.st1.sim.base.usedRecvOPK := by rw [hC.stEq]; rfl
  have hUsedNoOpkEq : vs.stA.st1.sim.base.usedRecvNoOPK = stA.st1.sim.base.usedRecvNoOPK := by rw [hC.stEq]; rfl
  have hSeenEq : vs.stA.st1.sim.base.seenKyberBaseKeys = stA.st1.sim.base.seenKyberBaseKeys := by rw [hC.stEq]; rfl
  have hFinOpk := fun (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry : OpkEntry)
      (ss dh4Check : Bytes) hNotMem hDh4Len (pos4? : Option FgPoS) hPos4Eq hK2 => by
    have hF := coupled_accept_finish (u := u) hP hC hTot true k j o.1 (.recvOPK k j o)
      kEntry bEntry (some oEntry) hdr ss dh4Check hNotMem hDh4Len
      (stA.st1.sim.base.opkEntries.map fun x =>
        if x.1 == (k.1, j.1, o.1) then (x.1, { opkSk := x.2.opkSk, opkPk := x.2.opkPk, consumed := true })
        else (x.1, x.2))
      ((k.1, j.1, o.1) :: stA.st1.sim.base.usedRecvOPK) stA.st1.sim.base.usedRecvNoOPK
      (by simp only [↓reduceIte, hOpkEq]) (by simp only [↓reduceIte, hUsedOpkEq])
      (by simp only [↓reduceIte, hUsedNoOpkEq]) pos4? hPos4Eq kL kR hK2
    simp only [↓reduceIte, Option.map_some] at hF
    exact hF
  cases hOm : cfg.opkMode with
  | true =>
    simp only [↓reduceIte]
    dsimp only [SignalPqxdh.Security.fgRunAcceptOPKGdhOpk]
    rw [show gdhHandleAcceptSpec primSigDdhOp ddhOp true vs true k j o.1 (.recvOPK k j o) hdr =
        gdhHandleAcceptSpec primSigDdhOp ddhOp cfg.opkMode vs true k j o.1 (.recvOPK k j o) hdr by rw [hOm]]
    refine coupled_acceptOPK_pre hC k j o hdr _ kL kR hK fun kEntry bEntry oEntry hK1 => ?_
    simp only [hOm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_true] at hK1 ⊢
    rw [simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_primQ_rhs_val P u (q := .isCanonical _) rfl, pure_bind,
      simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_primQ_rhs_val P u (q := .x25519 ..) rfl, pure_bind,
      simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_primQ_rhs_val P u (q := .x25519 ..) rfl, pure_bind,
      simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_primQ_rhs_val P u (q := .kemDecaps ..) rfl, pure_bind,
      checkAndMarkKyber_fst_eq hSeenEq]
    refine coupled_accept_if (u := u) hC _ _ _ kL kR hK1 fun hChk hK2 => ?_
    generalize P.kemDecaps bEntry.pqspkSk hdr.kemCt = ss? at hK2 ⊢
    cases ss? with
    | none => exact coupled_accept_none hC kL kR hK2
    | some ss =>
      dsimp only at hK2 ⊢
      rw [simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_computeTwoSideOrPairPos_eq, pure_bind,
        simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_computeTwoSideOrPairPos_eq, pure_bind,
        simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_computeTwoSideOrPairPos_eq, pure_bind,
        simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_computeTwoSideOrPairPos_eq, pure_bind, bind_assoc]
      rw [show gdhAcceptFinishSpec primSigDdhOp ddhOp true vs true k j o.1 (.recvOPK k j o) kEntry bEntry (some oEntry) hdr ss [] _ =
          gdhAcceptFinishSpec primSigDdhOp ddhOp cfg.opkMode vs true k j o.1 (.recvOPK k j o) kEntry bEntry (some oEntry) hdr ss [] _ by rw [hOm]] at hK2 ⊢
      exact hFinOpk kEntry bEntry oEntry ss [] (not_mem_of_and4_true hChk)
        (fun _ hF => Bool.noConfusion (hOm.symm.trans hF))
        (some (computePosPure P [] oEntry.opkSk hdr.ekAPk oEntry.opkPk))
        (by simp only [↓reduceIte, hOm, Option.getD_some]) hK2
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [SignalPqxdh.Security.fgRunAcceptOPKGdh]
    rw [show gdhHandleAcceptSpec primSigDdhOp ddhOp false vs true k j o.1 (.recvOPK k j o) hdr =
        gdhHandleAcceptSpec primSigDdhOp ddhOp cfg.opkMode vs true k j o.1 (.recvOPK k j o) hdr by rw [hOm]]
    refine coupled_acceptOPK_pre hC k j o hdr _ kL kR hK fun kEntry bEntry oEntry hK1 => ?_
    simp only [hOm, Bool.not_false, ↓reduceIte] at hK1 ⊢
    rw [simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_primQ_rhs_val P u (q := .isCanonical _) rfl, pure_bind,
      simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_primQ_rhs_val P u (q := .x25519 ..) rfl, pure_bind,
      simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_primQ_rhs_val P u (q := .x25519 ..) rfl, pure_bind,
      simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_primQ_rhs_val P u (q := .x25519 ..) rfl, pure_bind,
      simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_primQ_rhs_val P u (q := .kemDecaps ..) rfl, pure_bind,
      checkAndMarkKyber_fst_eq hSeenEq]
    refine coupled_accept_if (u := u) hC _ _ _ kL kR hK1 fun hChk hK2 => ?_
    generalize P.kemDecaps bEntry.pqspkSk hdr.kemCt = ss? at hK2 ⊢
    cases ss? with
    | none => exact coupled_accept_none hC kL kR hK2
    | some ss =>
      dsimp only [SignalPqxdh.Security.mkSecretPos] at hK2 ⊢
      rw [simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_computeTwoSideOrPairPos_eq, pure_bind,
        simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_computeTwoSideOrPairPos_eq, pure_bind,
        simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_computeTwoSideOrPairPos_eq, pure_bind,
        simulateQ_gapDhImpl_liftGdhToSign_bind, simulateQ_gapDhImpl_liftGdhToSign_bind,
        simQ_primQ_rhs_val P u (q := .isCanonical _) rfl, pure_bind,
        simulateQ_gapDhImpl_liftGdhToSign_pure, pure_bind, bind_assoc]
      rw [show gdhAcceptFinishSpec primSigDdhOp ddhOp false vs true k j o.1 (.recvOPK k j o) kEntry bEntry (some oEntry) hdr ss (P.x25519 oEntry.opkSk hdr.ekAPk) _ =
          gdhAcceptFinishSpec primSigDdhOp ddhOp cfg.opkMode vs true k j o.1 (.recvOPK k j o) kEntry bEntry (some oEntry) hdr ss (P.x25519 oEntry.opkSk hdr.ekAPk) _ by rw [hOm]] at hK2 ⊢
      exact hFinOpk kEntry bEntry oEntry ss (P.x25519 oEntry.opkSk hdr.ekAPk) (not_mem_of_and5_true hChk)
        (fun _ _ => by rw [hP.x25519_len])
        (some (.secret (P.x25519 oEntry.opkSk hdr.ekAPk) (P.isCanonical (P.x25519 oEntry.opkSk hdr.ekAPk))))
        (by simp only [↓reduceIte, hOm, Bool.false_eq_true]) hK2

private theorem coupled_acceptNoOPK {cfg : GdhCfg} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {u U V : Bytes}
    {S : Setup} {b : QueryBudget} {mOn mOff : Nat}
    {vs : GdhVMState S} {stA : FgKeyInd1KeyActiveSimState S}
    (hC : GdhCoupled cfg P U V S mOn mOff vs stA) (hTot : mOn + mOff < b.q_total)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (hdr : HandshakeHdr) :
    CoupledStep cfg P u U V b mOn mOff (.acceptNoOPK k j l hdr) vs stA := by
  refine coupledStep_of_light hC fun kL kR hK => ?_
  simp only [isRoQuery, Bool.false_eq_true, ↓reduceIte] at hK ⊢
  dsimp only [gdhHandleSpec] at hK ⊢
  dsimp only [fgKeyInd1KeyActiveStep,
    SignalPqxdh.Delta.KeyInd1KeyActiveShallow.liftSimStep1KeyActive,
    SignalPqxdh.Security.fgKeyIndStep, SignalPqxdh.Security.fgRunAcceptNoOPKGdh]
  rw [simulateQ_bind]
  refine coupled_accept_pre hC false k j l.1 (.recvNoOPK k j l) hdr _ (gdhAcceptHdrOk_false j l.1 hdr)
    stA.st1.sim.base.usedRecvNoOPK rfl _ kL kR hK fun kEntry bEntry hK1 => ?_
  dsimp only [gdhAcceptBodyEval] at hK1 ⊢
  simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte, Bool.and_true] at hK1 ⊢
  rw [simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_primQ_rhs_val P u (q := .isCanonical _) rfl, pure_bind,
    simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_primQ_rhs_val P u (q := .x25519 ..) rfl, pure_bind,
    simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_primQ_rhs_val P u (q := .x25519 ..) rfl, pure_bind,
    simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_primQ_rhs_val P u (q := .kemDecaps ..) rfl, pure_bind,
    checkAndMarkKyber_fst_eq (by rw [hC.stEq]; rfl)]
  refine coupled_accept_if (u := u) hC _ _ _ kL kR hK1 fun hChk hK2 => ?_
  generalize P.kemDecaps bEntry.pqspkSk hdr.kemCt = ss? at hK2 ⊢
  cases ss? with
  | none => exact coupled_accept_none hC kL kR hK2
  | some ss =>
    dsimp only at hK2 ⊢
    rw [simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_computeTwoSideOrPairPos_eq, pure_bind,
      simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_computeTwoSideOrPairPos_eq, pure_bind,
      simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_computeTwoSideOrPairPos_eq, pure_bind, bind_assoc]
    exact coupled_accept_finish hP hC hTot false k j l.1 (.recvNoOPK k j l)
      kEntry bEntry none hdr ss [] (not_mem_of_and4_true hChk) (fun h _ => Bool.noConfusion h)
      stA.st1.sim.base.opkEntries stA.st1.sim.base.usedRecvOPK
      ((k.1, j.1, l.1) :: stA.st1.sim.base.usedRecvNoOPK)
      (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hC.stEq]; rfl)
      (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hC.stEq]; rfl)
      (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hC.stEq]; rfl)
      none (by simp only [Bool.false_eq_true, ↓reduceIte]) kL kR hK2

private theorem coupled_revealDhSecrets {cfg : GdhCfg} {P : Primitives} {u U V : Bytes}
    {S : Setup} {b : QueryBudget} {mOn mOff : Nat}
    {vs : GdhVMState S} {stA : FgKeyInd1KeyActiveSimState S}
    (hC : GdhCoupled cfg P U V S mOn mOff vs stA) :
    CoupledStep cfg P u U V b mOn mOff .revealDhSecrets vs stA := by
  refine coupledStep_of_light hC fun kL kR hK => ?_
  simp only [isRoQuery, Bool.false_eq_true, ↓reduceIte] at hK ⊢
  dsimp only [gdhHandleSpec, fgKeyInd1KeyActiveStep,
    SignalPqxdh.Delta.KeyInd1KeyActiveShallow.liftSimStep1KeyActive,
    SignalPqxdh.Security.fgKeyIndStep]
  simp only [simulateQ_pure, simulateQ_bind, simulateQ_gapDhImpl_liftGdhToSign_pure, pure_bind]
  refine hK _ _ _ (gdhCoupled_toLight_same_on hC) ?_
  dsimp only [gdhHandleSpec]; simp only [simulateQ_pure, mem_support_pure_iff]

private theorem coupled_handle {cfg : GdhCfg} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {u U V : Bytes}
    {S : Setup} {b : QueryBudget} {mOn mOff : Nat}
    {vs : GdhVMState S} {stA : FgKeyInd1KeyActiveSimState S}
    (hC : GdhCoupled cfg P U V S mOn mOff vs stA) (hTot : mOn + mOff < b.q_total)
    (gq : KeyIndQuery S) :
    CoupledStep cfg P u U V b mOn mOff gq vs stA := by
  cases gq with
  | initPrin uPrin => exact coupled_initPrin hC hTot uPrin
  | corruptIK uPrin => exact coupled_corruptIK hC uPrin
  | genSPK uPrin j => exact coupled_genSPK hC hTot uPrin j
  | genOPK uPrin j o => exact coupled_genOPK hC hTot uPrin j o
  | registerKey sk => exact coupled_registerKey hC sk
  | revealSpkSk uPrin j => exact coupled_revealSpkSk hC uPrin j
  | initiateOPK uPrin j bundle => exact coupled_initiateOPK hP hC hTot uPrin j bundle
  | initiateNoOPK uPrin j bundle => exact coupled_initiateNoOPK hP hC hTot uPrin j bundle
  | acceptOPK k j o hdr => exact coupled_acceptOPK hP hC hTot k j o hdr
  | acceptNoOPK k j l hdr => exact coupled_acceptNoOPK hP hC hTot k j l hdr
  | testSession sid => exact coupled_testSession hC sid
  | revealSessionKey sid => exact coupled_revealSessionKey hC sid
  | roQuery secrets => exact coupled_roQuery hP hC hTot secrets
  | revealDhSecrets => exact coupled_revealDhSecrets hC

/-! ### 4d. Finish Phase Coupling -/

private theorem simQ_findMapMGdh_rhs {α : Type} (P : Primitives) (u U' V' : Bytes)
    (f : α → OracleComp SignalPqxdh.Security.GdhSimSpec Bytes) (fPure : α → Bytes)
    (hf : ∀ x, simulateQ (gapDhImpl P u) (SignalPqxdh.Security.liftGdhToSign (f x)) = pure (fPure x)) :
    ∀ xs : List α,
      simulateQ (gapDhImpl P u)
        (SignalPqxdh.Security.liftGdhToSign (SignalPqxdh.Security.findMapMGdh f U' V' xs)) =
        pure (xs.findSome? fun x =>
          let cand := fPure x
          if P.isValidDhTriple U' V' cand then some cand else none)
  | [] => by
    simp only [SignalPqxdh.Security.findMapMGdh, simulateQ_gapDhImpl_liftGdhToSign_pure,
      List.findSome?_nil]
  | x :: rest => by
    simp only [SignalPqxdh.Security.findMapMGdh, simulateQ_gapDhImpl_liftGdhToSign_bind, hf x,
      simulateQ_gapDhImpl_liftGdhToSign_ddhGdhQ, pure_bind, List.findSome?_cons]
    cases P.isValidDhTriple U' V' (fPure x)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact simQ_findMapMGdh_rhs P u U' V' f fPure hf rest
    · simp only [↓reduceIte, simulateQ_gapDhImpl_liftGdhToSign_pure]

private theorem simQ_spkPowsGdh_rhs (P : Primitives) (u : Bytes) :
    ∀ spks : List ((Nat × Nat) × SpkBundleEntry),
      simulateQ (gapDhImpl P u)
        (SignalPqxdh.Security.liftGdhToSign (SignalPqxdh.Security.spkPowsGdh spks)) =
        pure (spks.map fun e => (e.2.spkSk, P.pow8 e.2.spkPk))
  | [] => by
    simp only [SignalPqxdh.Security.spkPowsGdh, simulateQ_gapDhImpl_liftGdhToSign_pure, List.map_nil]
  | (_, b) :: rest => by
    dsimp only [SignalPqxdh.Security.spkPowsGdh, List.map_cons]
    rw [simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_primQ_rhs_val P u (q := .pow8 _) rfl, pure_bind,
      simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_spkPowsGdh_rhs P u rest, pure_bind,
      simulateQ_gapDhImpl_liftGdhToSign_pure]
    rfl

private theorem simQ_initDh1CandWithPowsGdh_rhs {S : Setup} (P : Primitives) (u : Bytes)
    (spkPows advPows : List (Bytes × Bytes)) (s : KeyIndInitiatorEntry S) :
    simulateQ (gapDhImpl P u)
      (SignalPqxdh.Security.liftGdhToSign
        (SignalPqxdh.Security.initDh1CandWithPowsGdh spkPows advPows s)) =
      pure (P.x25519
        (SignalPqxdh.Security.lookupSpkSkFromPows spkPows advPows (P.pow8 s.peerSpkPk))
        s.hdr.ikAPk) := by
  dsimp only [SignalPqxdh.Security.initDh1CandWithPowsGdh]
  rw [simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_primQ_rhs_val P u (q := .pow8 _) rfl, pure_bind,
    simQ_primQ_rhs_val P u (q := .x25519 ..) rfl]

private theorem simQ_respDh1CandGdh_rhs {S : Setup} (P : Primitives) (u : Bytes)
    (spks : List ((Nat × Nat) × SpkBundleEntry)) (hSpks : spks.length ≤ S.N_dh)
    (r : KeyIndRespEntry S) :
    simulateQ (gapDhImpl P u)
      (SignalPqxdh.Security.liftGdhToSign
        (SignalPqxdh.Security.respDh1CandGdh S spks r)) =
      pure (P.x25519
        (match spks.find? (fun e => e.1 == SignalPqxdh.Security.respBundleKey r.sid) with
         | some (_, b) => b.spkSk
         | none => [])
        r.hdr.ikAPk) := by
  dsimp only [SignalPqxdh.Security.respDh1CandGdh]
  rw [List.take_of_length_le hSpks, simQ_primQ_rhs_val P u (q := .x25519 ..) rfl]
  rfl

private theorem list_findSome?_map_stripGdhEntry {S : Setup} {β : Type}
    (f : KeyIndInitiatorEntry S → Option β) (hf : ∀ s, f (stripGdhEntry s) = f s) :
    ∀ xs : List (KeyIndInitiatorEntry S), (xs.map stripGdhEntry).findSome? f = xs.findSome? f
  | [] => rfl
  | s :: tl => by
    simp only [List.map_cons, List.findSome?_cons, hf s]
    cases f s <;> [exact list_findSome?_map_stripGdhEntry f hf tl; rfl]

private theorem find?_guarded_eq {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (U' V' : Bytes) :
    ∀ zs : List Bytes, (∀ z ∈ zs, z.length ≤ 32) →
      (zs.find? fun z => guardedDdh P.isValidDhTriple U' V' z) =
        (zs.find? fun z => P.isValidDhTriple U' V' z)
  | [], _ => rfl
  | z :: rest, hz => by
    simp only [List.find?_cons,
      guardedDdh_eq_of_len32 hP U' V' z (hz z (List.mem_cons_self ..))]
    cases P.isValidDhTriple U' V' z
    · exact find?_guarded_eq hP U' V' rest (fun w hw => hz w (List.mem_cons_of_mem z hw))
    · rfl

private theorem findSome?_guarded_x25519 {α : Type} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (U' V' : Bytes)
    (skOf pkOf : α → Bytes) :
    ∀ xs : List α,
      (xs.findSome? fun x =>
        let cand := P.x25519 (skOf x) (pkOf x)
        if guardedDdh P.isValidDhTriple U' V' cand then some cand else none) =
      (xs.findSome? fun x =>
        let cand := P.x25519 (skOf x) (pkOf x)
        if P.isValidDhTriple U' V' cand then some cand else none)
  | [] => rfl
  | x :: rest => by
    simp only [List.findSome?_cons,
      guardedDdh_eq_of_len32 hP U' V' (P.x25519 (skOf x) (pkOf x))
        (by rw [hP.x25519_len])]
    cases P.isValidDhTriple U' V' (P.x25519 (skOf x) (pkOf x))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact findSome?_guarded_x25519 hP U' V' skOf pkOf rest
    · simp only [↓reduceIte]

private theorem finish_advOnly_eq (P : Primitives) (u U' V' : Bytes) (xs : List Bytes) :
    simulateQ (gapDhImplW P u) (match xs.find? (fun z => P.isValidDhTriple U' V' z) with
      | some z => pure z | none => pure (List.replicate 32 0)) =
    simulateQ (gapDhImpl P u) (SignalPqxdh.Security.liftGdhToSign (do
      let found ← SignalPqxdh.Security.FgGapDh.findMGdh
        (fun z => SignalPqxdh.Security.FgGapDh.ddhGdhQ U' V' z) xs
      match found with | some z => pure z | none => pure (List.replicate 32 0))) := by
  rw [simulateQ_gapDhImpl_liftGdhToSign_bind,
    simQ_findMGdh_rhs P u _ _ (fun z => simulateQ_gapDhImpl_liftGdhToSign_ddhGdhQ P u _ _ z),
    pure_bind]
  cases xs.find? (fun z => P.isValidDhTriple U' V' z) <;>
    simp only [simulateQ_pure, simulateQ_gapDhImpl_liftGdhToSign_pure]

private theorem finish_eq {cfg : GdhCfg} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {u U V : Bytes}
    {S : Setup} {b : QueryBudget} {mOn mOff : Nat}
    {vs : GdhVMState S} {stA : FgKeyInd1KeyActiveSimState S}
    (hC : GdhCoupled cfg P U V S mOn mOff vs stA)
    (hTot : mOn + mOff ≤ b.q_total) :
    simulateQ (gapDhImplW P u) (gdhFinishSpec primSigDdhOp ddhOp cfg vs) =
      simulateQ (gapDhImpl P u)
        (fgKeyInd1KeyActiveFinish (cfg.toParams U V) S b.q_total stA) := by
  obtain ⟨hUeq, hVeq, _⟩ := gdhSimRel_uv hC.simRel
  dsimp only [GdhCfg.toParams] at hUeq hVeq
  have hLogEq : vs.stA.st1.sim.advRoLog = stA.st1.sim.advRoLog := by rw [hC.stEq]; rfl
  have hLogLe : stA.st1.sim.advRoLog.length ≤ b.q_total := by
    rw [← hLogEq]
    have hEqLen : vs.stA.st1.sim.advRoLog.length = vs.advCands.length := by
      rw [hC.simRel.advCandsEq, List.length_map]
    rw [hEqLen]
    exact Nat.le_trans hC.structInv.advCandsLen (Nat.le_trans (Nat.le_add_left mOff mOn) hTot)
  have hAdvEq :
      vs.advCands.find? (fun z => guardedDdh P.isValidDhTriple vs.U vs.V z) =
      (stA.st1.sim.advRoLog.map (extractDhForMode (effMode cfg.mode))).find?
        (fun z => P.isValidDhTriple (if cfg.swapUV then V else U) (if cfg.swapUV then U else V) z) := by
    rw [find?_guarded_eq hP vs.U vs.V vs.advCands hC.structInv.advCandsBytes,
      hC.simRel.advCandsEq, hLogEq, hUeq, hVeq]
  dsimp only [gdhFinishSpec, fgKeyInd1KeyActiveFinish, GdhCfg.toParams]
  rw [simulateQ_bind, simQ_findDdhCandSpec, pure_bind, hAdvEq]
  cases hMode : cfg.mode with
  | zero =>
    have hEff0 : effMode 0 = 0 := rfl
    have hExt0 : extractDhForMode 0 = SignalPqxdh.Security.FgGapDh.extractDh1 :=
      funext GdhEvalCoreHelpers.extractDhForMode_zero
    have hSpkEq : vs.stA.st1.sim.base.spkBundles = stA.st1.sim.base.spkBundles := by rw [hC.stEq]; rfl
    have hAdvPEq : vs.stA.st1.sim.advKeyPows = stA.st1.sim.advKeyPows := by rw [hC.stEq]; rfl
    have hSessEq : vs.stA.st1.sim.base.sessions = stA.st1.sim.base.sessions.map stripGdhEntry := by rw [hC.stEq]; rfl
    have hRespEq : vs.stA.st1.sim.base.respSessions = stA.st1.sim.base.respSessions := by rw [hC.stEq]; rfl
    have hSpkLe : stA.st1.sim.base.spkBundles.length ≤ S.N_dh := by rw [← hSpkEq]; exact hC.structInv.spk_len_le_N_dh
    have hSessLe : stA.st1.sim.base.sessions.length ≤ S.N_dh := by
      rw [← List.length_map (f := stripGdhEntry), ← hSessEq]; exact hC.structInv.sess_len_le_N_dh
    have hRespLe : stA.st1.sim.base.respSessions.length ≤ S.N_sess_tot := by
      rw [← hRespEq]; exact Nat.le_trans (Nat.le_add_left _ _) hC.structInv.sessSum_le_N_sess_tot
    simp only [hEff0, hExt0, BEq.rfl, ↓reduceIte, SignalPqxdh.Security.extractCdhFromSimState,
      List.take_of_length_le hLogLe, List.take_of_length_le hSpkLe,
      List.take_of_length_le hSessLe, List.take_of_length_le hRespLe]
    rw [simulateQ_gapDhImpl_liftGdhToSign_bind,
      simQ_findMGdh_rhs P u _ _ (fun z => simulateQ_gapDhImpl_liftGdhToSign_ddhGdhQ P u _ _ z),
      pure_bind]
    cases (stA.st1.sim.advRoLog.map SignalPqxdh.Security.FgGapDh.extractDh1).find?
        (fun z => P.isValidDhTriple (if cfg.swapUV then V else U) (if cfg.swapUV then U else V) z) with
    | some z =>
      simp only [simulateQ_pure, simulateQ_gapDhImpl_liftGdhToSign_pure]
    | none =>
      simp only [simulateQ_bind, simQ_spkPowsSpec, pure_bind,
        simulateQ_gapDhImpl_liftGdhToSign_bind, simQ_spkPowsGdh_rhs,
        simQ_scanInitDh1Spec, simQ_findMapMGdh_rhs P u _ _ _ _
          (fun s => simQ_initDh1CandWithPowsGdh_rhs P u _ _ s),
        hUeq, hVeq, hSpkEq, hAdvPEq]
      rw [findSome?_guarded_x25519 hP _ _ _ _ vs.stA.st1.sim.base.sessions,
        hSessEq, list_findSome?_map_stripGdhEntry _ (fun _ => rfl)]
      cases stA.st1.sim.base.sessions.findSome? (fun s =>
          let cand := P.x25519
            (SignalPqxdh.Security.lookupSpkSkFromPows
              (stA.st1.sim.base.spkBundles.map fun e => (e.2.spkSk, P.pow8 e.2.spkPk))
              stA.st1.sim.advKeyPows (P.pow8 s.peerSpkPk))
            s.hdr.ikAPk
          if P.isValidDhTriple (if cfg.swapUV then V else U) (if cfg.swapUV then U else V) cand then
            some cand
          else none) with
      | some z =>
        simp only [simulateQ_pure, simulateQ_gapDhImpl_liftGdhToSign_pure]
      | none =>
        simp only [simulateQ_bind, simQ_scanRespDh1Spec, pure_bind,
          simulateQ_gapDhImpl_liftGdhToSign_bind,
          simQ_findMapMGdh_rhs P u _ _ _ _ (fun r => simQ_respDh1CandGdh_rhs P u _ hSpkLe r),
          hRespEq]
        rw [findSome?_guarded_x25519 hP _ _ _ _ stA.st1.sim.base.respSessions]
        cases stA.st1.sim.base.respSessions.findSome? (fun r =>
            let cand := P.x25519
              (match stA.st1.sim.base.spkBundles.find? (fun e => e.1 == SignalPqxdh.Security.respBundleKey r.sid) with
               | some (_, b) => b.spkSk
               | none => [])
              r.hdr.ikAPk
            if P.isValidDhTriple (if cfg.swapUV then V else U) (if cfg.swapUV then U else V) cand then
              some cand
            else none) <;>
          simp only [simulateQ_pure, simulateQ_gapDhImpl_liftGdhToSign_pure]
  | succ m =>
    cases m with
    | zero =>
      have hExt1 : extractDhForMode 1 = SignalPqxdh.Security.FgGapDh.extractDh3 :=
        funext GdhEvalCoreHelpers.extractDhForMode_one
      simp only [show effMode 1 = 1 from rfl, hExt1, show (1 == 0) = false from rfl,
        show (1 == 1) = true from rfl, Bool.false_eq_true, ↓reduceIte,
        SignalPqxdh.Security.extractCdhFromSimState, SignalPqxdh.Security.extractCdhFromAdvRoLog,
        List.take_of_length_le hLogLe]
      exact finish_advOnly_eq P u _ _ _
    | succ m =>
      cases m with
      | zero =>
        have hExt2 : extractDhForMode 2 = SignalPqxdh.Security.FgGapDh.extractDh2 :=
          funext GdhEvalCoreHelpers.extractDhForMode_two
        simp only [show effMode 2 = 2 from rfl, hExt2, show (2 == 0) = false from rfl,
          show (2 == 1) = false from rfl, show (2 == 2) = true from rfl, Bool.false_eq_true,
          ↓reduceIte, SignalPqxdh.Security.extractCdh2FromAdvRoLog, List.take_of_length_le hLogLe]
        exact finish_advOnly_eq P u _ _ _
      | succ m =>
        have hEff3 : effMode (m + 3) = 3 := by
          cases m with
          | zero => rfl
          | succ m' =>
            dsimp only [effMode]
            simp only [Nat.not_lt_of_ge (Nat.le_add_left 4 m'), ↓reduceIte]
        have hExt3 : extractDhForMode 3 = SignalPqxdh.Security.FgGapDh.extractDh4 :=
          funext GdhEvalCoreHelpers.extractDhForMode_three
        simp only [hEff3, hExt3, beq_false_of_ne (Nat.succ_ne_zero (m + 2)),
          beq_false_of_ne (fun h => Nat.succ_ne_zero (m + 1) (Nat.succ.inj h)),
          beq_false_of_ne (fun h => Nat.succ_ne_zero m (Nat.succ.inj (Nat.succ.inj h))),
          show (3 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          SignalPqxdh.Security.extractCdh4FromAdvRoLog, List.take_of_length_le hLogLe]
        exact finish_advOnly_eq P u _ _ _

/-! ### 4e. Loop Coupling & Init Coupling -/

private theorem loop_coupled {cfg : GdhCfg} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {u U V : Bytes}
    {S : Setup} {b : QueryBudget} :
    ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool) {mOn mOff rTot : Nat}
      {vs : GdhVMState S} {stA : FgKeyInd1KeyActiveSimState S},
      GdhCoupled cfg P U V S mOn mOff vs stA →
      oa.IsQueryBoundP (fun q => isGameQuery q = true) rTot →
      mOn + mOff + rTot ≤ b.q_total →
      EvalDistEq
        (simulateQ (gapDhImplW P u) (do
          let x ← (simulateQ (transducer1Impl
            fun vs gq => gdhHandleSpec primSigDdhOp sigSignOp ddhOp cfg b vs gq) oa).run vs
          gdhFinishSpec primSigDdhOp ddhOp cfg x.2))
        (simulateQ (gapDhImpl P u) (do
          let x ← SignalPqxdh.Security.runWithGdhSignStep
            (fgKeyInd1KeyActiveStep (cfg.toParams U V) S b.q_total) oa stA
          fgKeyInd1KeyActiveFinish (cfg.toParams U V) S b.q_total x.2))
  | .pure aOut, _, _, _, _, _, hC, _, hTot => by
    rw [show (PFunctor.FreeM.pure aOut : OracleComp (unifSpec + keyIndSpec S) Bool) = pure aOut from rfl,
      simulateQ_pure]
    change EvalDistEq (simulateQ (gapDhImplW P u) (pure (aOut, _) >>= _))
      (simulateQ (gapDhImpl P u) (pure (aOut, _) >>= _))
    simp only [pure_bind]; rw [finish_eq hP hC (Nat.le_trans (Nat.le_add_right _ _) hTot)]
  | .queryBind (.inl n) k, _, _, _, vs, stA, hC, hQB, hTot => by
    have hK := isQB_queryBind_game_inl n k hQB
    rw [simulateQ_queryBind']
    dsimp only [transducer1Impl, StateT.run_bind, StateT.lift, StateT.run]
    rw [bind_assoc, bind_assoc, simulateQ_bind, simQ_query]
    simp_rw [pure_bind]
    change EvalDistEq ((liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _) >>= _)
      (simulateQ (gapDhImpl P u) ((liftM (OracleSpec.query (spec := PrimBaseSpec + sigAndDdhSpec) (.inl (.inl n))) >>= _) >>= _))
    rw [bind_assoc, simulateQ_bind, show simulateQ (gapDhImpl P u)
        (liftM (OracleSpec.query (spec := PrimBaseSpec + sigAndDdhSpec) (.inl (.inl n)))) =
        (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _) from simQ_query (gapDhImpl P u) (.inl (.inl n))]
    exact EvalDistEq.bind_right _ (fun r => loop_coupled hP (k r) hC (hK r) hTot)
  | .queryBind (.inr gq) k, mOn, mOff, rTot, vs, stA, hC, hQB, hTot => by
    obtain ⟨hPos, hK⟩ := isQB_queryBind_game_inr gq k hQB
    rw [simulateQ_queryBind']
    dsimp only [transducer1Impl, StateT.run_bind]
    rw [bind_assoc, simulateQ_bind]
    change EvalDistEq (simulateQ (gapDhImplW P u) _ >>= _)
      (simulateQ (gapDhImpl P u) ((fgKeyInd1KeyActiveStep (cfg.toParams U V) S b.q_total gq stA >>= _) >>= _))
    rw [bind_assoc, simulateQ_bind]
    exact (coupled_handle hP hC (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hPos) hTot) gq).run _ _
      (fun resp vs' stA' hC' => loop_coupled hP (k resp) hC' (hK resp) (isRoStep_le gq hTot hPos))

private theorem run_coupled (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b)
    (u U V : Bytes) :
    EvalDistEq
      (simulateQ (gapDhImplW P u) (runGdhFunVM cfg S b A.1.run (U, V)))
      (simulateQ (gapDhImpl P u)
        (fgKeyInd1KeyActiveRunWithParams (cfg.toParams U V) S b A)) := by
  dsimp only [runGdhFunVM, runTransducer1, fgKeyInd1KeyActiveRunWithParams]
  rw [simulateQ_bind, simulateQ_bind, simulateQ_gapDhImpl_unifGdhSign]
  have hInitBind :
      simulateQ (gapDhImplW P u) (gdhInitSpec cfg S b U V) =
      simulateQ (gapDhImplW P u) (sampleBoolVM (W := SigDdhW)) >>= fun secb =>
        pure { stA := FgKeyInd1KeyActiveSimState.empty S b secb,
               roTree := Lib.Avl.AvlTree.empty, roCache := [], fgSessL := [], advCands := [],
               U := if cfg.swapUV then V else U, V := if cfg.swapUV then U else V, Up := U } := by
    dsimp only [gdhInitSpec]
    rw [simulateQ_bind]
    congr 1
  rw [hInitBind, bind_assoc]
  simp only [pure_bind]
  refine evalDistEq_bind_of_support_l (evalDistEq_gapDhImplW_sampleBool P u) fun secb hSecb => ?_
  set vs0 : GdhVMState S :=
    { stA := FgKeyInd1KeyActiveSimState.empty S b secb,
      roTree := Lib.Avl.AvlTree.empty, roCache := [], fgSessL := [], advCands := [],
      U := if cfg.swapUV then V else U, V := if cfg.swapUV then U else V, Up := U }
  have hMemInit : vs0 ∈ support (gdhInitSpec (W := SigDdhW) cfg S b U V) := by
    dsimp only [gdhInitSpec]
    rw [mem_support_bind_iff]
    exact ⟨secb, mem_support_of_simulateQ (gapDhImplW P u) (sampleBoolVM (W := SigDdhW)) hSecb,
      by simp only [mem_support_pure_iff]; rfl⟩
  obtain ⟨hSt0, hRU0, _, _⟩ := gdhInitSpec_support_inv cfg S b U V hMemInit
  have hC0 : GdhCoupled cfg P U V S 0 0 vs0 (FgKeyInd1KeyActiveSimState.empty S b secb) :=
    { stEq := rfl
      structInv := hSt0
      respUsed := hRU0
      simRel := gdhSimRel_empty cfg P.isCanonical (guardedDdh P.isValidDhTriple) S b secb U V
      fgLen := fun _ h => by cases h
      fgListLe := Nat.le_refl 0
      sendOpkLe := Nat.le_refl 0
      prinKeyEq := fun _ h => by cases h }
  have hTot0 : 0 + 0 + b.q_total ≤ b.q_total := by rw [Nat.zero_add]
  exact loop_coupled hP A.1.run hC0 A.2.2.2.2.1 hTot0

/-! ## 5. Exported Exact Equivalence & Best-Parameter Theorems -/

/-- Exact `GapDhWithSign` advantage equivalence between `gdhFunVMAdv cfg S b A` and the
shallow fixed-parameter reduction `fgKeyInd1KeyActiveRunWithParams (cfg.toParams U V) S b A`. -/
public theorem gapDhWithSign_gdhFunVMAdv_eq (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    GapDhWithSign P P.isValidDhTriple P.pow8 (gdhFunVMAdv cfg S b A) =
      GapDhWithSign P P.isValidDhTriple P.pow8
        { run := fun U V => fgKeyInd1KeyActiveRunWithParams (cfg.toParams U V) S b A,
          q_ddh := gdhQueryBudget S b,
          q_sig := 2 * min S.N_spk_tot S.N_recv,
          q_prim := gdhPrimQueryBudget S b } := by
  dsimp only [GapDhWithSign]
  congr 1
  rw [gapDhWithSignExp_eq_impl, gapDhWithSignExp_eq_impl]
  dsimp only [gdhFunVMAdv]
  refine (EvalDistEq.bind_right sampleScalar32 fun u =>
    EvalDistEq.bind_right sampleScalar32 fun v => ?_).evalDist_eq
  rw [simulateQ_gapDhImpl_routeUnifAssoc]
  exact EvalDistEq.bind_left (run_coupled P hP cfg S b A u (P.x25519Base u) (P.x25519Base v)) _

/-- Exact `GapDhWithSign` advantage equivalence at flat parameter index `idx` between
`gdhFunVMAdv (GdhCfg.ofFlat S b idx) S b A` and `fgKeyInd1KeyGapDhActiveAdvAtFlat idx S b A`. -/
public theorem gapDhWithSign_gdhFunVMAdv_ofFlat_eq (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (idx : Nat) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    GapDhWithSign P P.isValidDhTriple P.pow8 (gdhFunVMAdv (GdhCfg.ofFlat S b idx) S b A) =
      GapDhWithSign P P.isValidDhTriple P.pow8
        (fgKeyInd1KeyGapDhActiveAdvAtFlat idx S b A) := by
  rw [gapDhWithSign_gdhFunVMAdv_eq P hP (GdhCfg.ofFlat S b idx) S b A]
  dsimp only [fgKeyInd1KeyGapDhActiveAdvAtFlat, fgKeyInd1KeyGapDhActiveRunAtFlat]
  simp only [GdhCfg.ofFlat_toParams]

/-- Finite averaging + exact FunVM equivalence: there is a fixed flat index `idx` such that
`gdhFunVMAdv (GdhCfg.ofFlat S b idx) S b A` achieves at least the `GapDhWithSign` advantage
of the randomized shallow reduction `fgKeyInd1KeyGapDhActiveAdv4 S b A`. -/
public theorem exists_best_gdhFunVMAdv (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    ∃ idx : Nat, ((fgActiveTotalIndexCount S b.q_on = 0 ∧ idx = 0) ∨
        idx < fgActiveTotalIndexCount S b.q_on) ∧
      GapDhWithSign P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhActiveAdv4 S b A) ≤
        GapDhWithSign P P.isValidDhTriple P.pow8
          (gdhFunVMAdv (GdhCfg.ofFlat S b idx) S b A) := by
  obtain ⟨idx, hIdx, hLe⟩ := exists_best_gdh_params P S b A
  refine ⟨idx, hIdx, ?_⟩
  rw [gapDhWithSign_gdhFunVMAdv_ofFlat_eq P hP idx S b A]
  exact hLe

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEquiv
