/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Syntax -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Driver1 -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhProg -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalBase
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalHandle -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalFinish -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalKeyHandlers -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrWitnessProg -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhWitnessProg -- proof-setup: allow-public-import

import Computational.Proofs.WordRAMVM.FunVM.Compile
import Computational.Proofs.WordRAMVM.FunVM.CompileOps
import Computational.Proofs.WordRAMVM.FunVM.DriverBase
import Computational.Proofs.WordRAMVM.FunVM.StaticSafety
import Computational.Proofs.WordRAMVM.FunVM.StaticCost
import Computational.Proofs.WordRAMVM.FunVM.WireCodec
import Computational.Proofs.WordRAMVM.FunVM.WireCodecRT
import Computational.Proofs.WordRAMVM.FunVM.Lib.Avl
import Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.BudgetDom
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptTail
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCoreHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigProg

/-!
# GDH 1-Stage Witness FunVM Driver (`GdhWitnessDriver`)

Instantiates `FunVM.StaticSafety` and `FunVM.Driver1` on `gdhWitnessProg` using a
linear-cost `SigDdhW` oracle handler (`cS = 3, cB = 1, cH = 6`, sound at `stepMult = 27`),
combined with a verified static step-bound checker for online `gdhHandleFn` and
`gdhFinishFn` at `M = shcrMaxB n ≤ nIO / 9`, exporting `gdhDriver1Spec`.
-/

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhWitnessDriver

open MainSecurity
  (BitCodec Fits RAMWordWindow ShortAnsAt ramWireMax wordsFor
   specAnsAt restrictAnsAt supportAnsAt eqOnAnsAt)
open _root_.SignalPqxdh
  (Setup QueryBudget Bytes PrimQuery SigQuery DdhQuery
   KeyIndQuery KeyIndResponse keyIndSpec primSpec sigOracleSpec gapDhOracleSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 ramWireMin primAnsBudget)
open Computational.Proofs.WordRAMVM.FunVM.Syntax
  (FVar FVal FEnv FCost FStmt FFunc FProg OracleHandler WireSchema
   mkCalleeEnv evalPureAtom evalFStmt evalFStmtStep fOptBind fOptMap
   evalFStmt_seq evalFStmt_ifTrue_true evalFStmt_ifTrue_false
   evalFStmt_whileTrue_true evalFStmt_whileTrue_false evalFStmt_call)
open Computational.Proofs.WordRAMVM.FunVM.Compile
  (OracleHandlerSoundOnAns oracleSteps oracleBulk oracleHeap progStepMult)
open Computational.Proofs.WordRAMVM.FunVM.CompileOps (costLe)
open Computational.Proofs.WordRAMVM.FunVM.DriverBase (FunCallOk drvScratch)
open Computational.Proofs.WordRAMVM.FunVM.Driver1 (FunDriver1Spec drv1CodecRegs)
open Computational.Proofs.WordRAMVM.FunVM.WireCodec (encode decode decodeW decodeW_encode)
open Computational.Proofs.WordRAMVM.FunVM.WireCodecRT
  (encStepBase encStepPerBit decStepBase decStepPerBit decHeapBase decHeapPerBit decHeapBound)
open Computational.Proofs.WordRAMVM.FunVM.StaticSafety
  (EvalOk VKind AReg AState StaticCfg ProgStaticOk OracleTransferOk LeafFnOk
   StmtRefines FFuncRefines ValRegOk VKindOk FValNatOnly FValNatOnlyList
   FValSmall FValSmallList AvlValOk FValVmState FValPairVmSmall
   FValOracleResp2 FValOracleResp1 FValOracleRespPay
   wireSchemaEqb wireSchemaEqb_eq noNatSchema fitsW_of_encode_noNat
   addQCost addQCost_noQ mapAddQ needCallDepth checkGenericFn checkListAux
   checkListAux_sound ffuncRefines_refl leaf_avlGet_ok leaf_avlInsert_ok
   valRegOk_ofKind valRegOk_defSmall valRegOk_smallBytes
   fvalVmState_of_natOnly fvalSmall_mono fvalSmall_to_natOnly
   evalOk_ret_typed funCallOk_of_evalOk_zero
   wordsFor_mono_anti ceilDiv_mul_ge)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl
  (AvlTree HasAvlFns avlFns avlGetFn avlInsertFn)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto
  (primQuerySchema primRespSchema mkPrim1Fn mkPrim2Fn mkPrim3Fn mkOracleWrap
   primQueryTag primQueryArgs primQueryCap primAnsCap primQueryToFVal primRespToFVal
   primAnsToFVal primQueryPayToFVal fvalToPrimQuery fvalToOpt fvalToBytes fvalToMessageKeys
   messageKeysToFVal bytesPairToFVal optToFVal drKeyToFVal seqList)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib
  (SigDdhW sigDdhAnsBudget sigAndDdhQuerySchema sigAndDdhRespSchema
   primSigDdhQuerySchema primSigDdhRespSchema
   gdhInSchema gdhOutSchema primSigDdhQuerySchema_fitsW primSigDdhRespSchema_fitsW
   gdhInSchema_fitsW gdhOutSchema_fitsW
   sigQueryToFVal ddhQueryToFVal sigAndDdhQueryToFVal primSigDdhQueryToFVal
   fvalToSigQuery fvalToDdhQuery fvalToSigAndDdhQuery fvalToPrimSigDdhQuery
   fvalToPrimSigDdhQuery_toFVal
   sigRespToFVal ddhRespToFVal sigAndDdhRespToFVal primSigDdhRespToFVal
   encode_primSigDdhQuery_eq bitCodec_decode_primSigDdhQuery_encode
   decodeW_primSigDdhResp_encode encode_gdhIn_eq decodeW_gdhIn_encode encode_gdhOut_eq
   sigQueryCap sigAnsCap ddhQueryCap ddhAnsCap sigDdhQueryCap sigDdhAnsCap
   encode_sigDdhQuery_length_le encode_sigDdhSigma_length_le
   shortAns_sigDdh_prim_iff shortAns_sigDdh_sig_len
   primSigDdhSpec_shortAnsAt_nonempty primSigDdhRespToFVal_fitsW
   primSigDdhOp sigSignOp ddhOp HandlesSigDdhOracle
   SigCostBounded DdhCostBounded sigDdhOracleHandlerWith
   handlesSigDdhOracle_with handlesSigDdhOracle_restrict
   emitPrimSigDdhShort emitSigShort emitDdhShort restrictSigDdhHandler
   primSigDdhCryptoFns primSigDdhCryptoFnsCount primSigDdhCryptoFns_size
   primSigDdhInstalled_lookup primSigDdhFnOf liftPrimOracleFn liftPrimOracleStmt
   sigSignOracleFn sigSignOraclePre
   ddhOracleFn ddhOraclePre guardDdhOracleFn
   eval_primSigDdhFn eval_sigSignOracleFn eval_guardDdhOracle_ok
   primSigDdhOverhead sigSignOverhead)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.BudgetDom
  (bytes_len_div9_of_encode_le bytesPair_div9_of_encode_le keyIndQuery_tag9_bytes
   FValSmallLike fvalSmall_keyIndQuery_of_encode prim_codec_bounds wordsFor_le_div64_succ
   simulateQ_restrictAnsAt_queryBind_inr mem_support_of_restrictAnsAt mem_support_map_iff')
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg
  (avlBaseId cryptoBaseId keyIndQuerySchema keyIndRespSchema
   keyIndQuerySchema_fitsW keyIndRespSchema_fitsW
   keyIndQueryToFVal keyIndRespToFVal encode_keyIndQuery encode_keyIndResp
   sessionIdToFVal preKeyBundleToFVal handshakeHdrToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase
  (PrimCostBounded evalPureBlock evalFStmt_of_evalPureBlock)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval
  (isRoQuery queryBytesLe respBytesLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers
  (EmitShort primUnitStep primUnitBulk primUnitHeap)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrWitnessProg
  (shcrMaxB shcrQMax shcrAMax shcrRespMaxBits shcrMaxAnsWords
   guardResp guardRespFn eval_guardRespFn
   bitCodec_encode_guardResp_le guardResp_shortAnsAt)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (activeSigBudget)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigProg (activeSigBudget_le_qTotal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhProg
  (GdhCfg effIdx effIdx_le effMode gdhFProg gdhTailFns gdhTailFnsRaw
   idGdhInit idGdhHandle idGdhFinish
   gdhHandleInitPrinFn gdhHandleGenSPKFn gdhHandleGenOPKFn gdhHandleInitiateFn
   gdhAcceptFinishFn gdhHandleAcceptFn gdhHandleRoQueryFn gdhInitFn gdhHandleFn gdhFinishFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalBase
  (GdhVMState GdhVMStructInv GdhVMInv gdhVMStateToFVal EmitShortSig SigDdhCostBounded)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptTail (GdhRespUsedInv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalKeyHandlers
  (gdhInitSpec eval_gdhInitFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalHandle
  (gdhHandleSpec gdhRoMaxCost gdhOnMaxCost gdhHandleMaxCost gdhHandleFuel eval_gdhHandleFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalFinish
  (gdhFinishSpec eval_gdhFinishFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhWitnessProg
  (idGdhGuardResp idGdhWInit idGdhWHandle idGdhWFinish gdhOutMaxBits
   gdhWInitFn gdhWHandleFn gdhWFinishFn gdhWrapFns gdhWitnessProg
   gdhWitnessProg_size gdhWitnessProg_get_lt
   gdhWitnessProg_get_guardResp gdhWitnessProg_get_wInit
   gdhWitnessProg_get_wHandle gdhWitnessProg_get_wFinish
   gdhWitnessProg_hasAvlFns gdhWitnessProg_primSigDdhInstalled
   gdhWitnessProg_wf evalFStmt_gdhWitnessProg_prefix
   gdhWitnessProg_progMaxLocals gdhWitnessProg_progStepMult
   gdhWitnessProg_progMaxOwnRegs gdhWitnessProg_codeFit
   gdh_drv1CodecRegs_le gdh_drv1Entry_len_fit)
open Computational.Proofs.WordRAMVM.FunVM.StaticCost
  (SameTree OptRel evalOk_restrict addQCost_zero_id
   evalOk_of_shcr shcr_of_evalOk mem_support_of_eq
   prog_getElem_of_getElem? prog_arity_of_getElem?
   evalOk_ret_typed_of_getElem? funCallOk_of_evalOk_zero_of_getElem?
   isPureSeq evalPureStmt evalFStmt_eq_evalPureStmt
   evalFStmt_seq_pureBlock evalFStmt_oracle_eq
   evalPureBlock_eq_none_evalFStmt evalFStmt_pureBlock_oh_indep
   noOracleStmtB stmtCallsInB checkAllowedList checkAllowedList_sound
   evalFStmt_oracle_swap stmtRefines_pres_noOracle stmtRefines_seqList stmtRefines_avlSeqList
   mem_support_fOptBind_some mem_support_fOptMap_some
   FValBytesLe FValBytesLeList fvalBytesLe_mono fvalBytesLe_of_fvalSmall
   fvalBytesLeList_getD fvalBytesLeList_set fvalSmallLike_fvalSmall queryBytesLe_of_fvalBytesLe
   fvalStateFields_getD fvalStateFields_bytesLe
   VmLayout VmLayoutWf AbsKind FValVmBytesLe AbsKindOk absKindOk_le
   getKind getKind_eq_getD setKind joinKinds leKinds EnvOk CostAlg repeatCost CostRelSpec
   stepStmt stepStmt_sound argsLeAux argsLeAux_sound initKinds envOk_initKinds
   checkFnList checkFnList_sound checkFnList_append
   list_getD_set_same list_getD_set_ne list_getD_of_getElem?
   primSigDdh_codec_bounds fvalToPrimSigDdhQuery_eq
   isFixedAnsPrimSC isFixedAnsPrimSC_of_tag_le_13 fvalSmall_of_shortAns_prim
   fvalNatOnly_primQueryPay sigDdh_caps_sum_ge_11 emitShort_primSigDdhShort liftPrimOracleStmt_pure
   nat_log2_mono nat_le_pow2_sub1 nat_log2_succ_le two_mul_add_one_le_pow2
   fvalNatOnlyList_map fvalSmallList_map_mem drKeyToFVal_natOnly optToFVal_natOnly
   avlTree_allKV_and avlTree_allKV_mono avlTree_toFVal_natOnly fvalNatOnly_sessionId
   keyIndQueryToFVal_tag
   SigDdhOracleOk evalFStmt_sigSignOracle_sameTree evalFStmt_guardDdhOracle_sameTree
   evalFStmt_primCryptoFn_sameTree)

public section

-- ============================================================================
-- Section 1: Public Interface & State Invariant
-- ============================================================================

/-- State carried by the 1-stage GDH witness driver: `(vs, mOn, mOff)`. -/
abbrev GdhWSt (S : Setup) : Type := GdhVMState S × (Nat × Nat)

/-- 1-stage driver `init` semantics. -/
@[expose] def gdhWInit (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (x : Bytes × Bytes) : OracleComp (unifSpec + SigDdhW) (GdhWSt S) := do
  let vs0 ← gdhInitSpec cfg S b x.1 x.2
  pure (vs0, (0, 0))

/-- 1-stage driver `handle` semantics (capped by `min b.q_on b.q_total` and
    `min b.q_ro b.q_total`, applying `guardResp`). -/
@[expose] def gdhWHandle (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (s : GdhWSt S) (gq : KeyIndQuery S) :
    OracleComp (unifSpec + SigDdhW) (KeyIndResponse × GdhWSt S) :=
  let (vs, mOn, mOff) := s
  if isRoQuery gq then
    if mOff < min b.q_ro b.q_total then do
      let (resp, vs') ← gdhHandleSpec primSigDdhOp sigSignOp ddhOp cfg b vs gq
      pure (guardResp resp, (vs', (mOn, mOff + 1)))
    else pure (.noneResp, s)
  else
    if mOn < min b.q_on b.q_total then do
      let (resp, vs') ← gdhHandleSpec primSigDdhOp sigSignOp ddhOp cfg b vs gq
      pure (guardResp resp, (vs', (mOn + 1, mOff)))
    else pure (.noneResp, s)

/-- 1-stage driver `finish` semantics. -/
@[expose] def gdhWFinish (cfg : GdhCfg) {S : Setup}
    (s : GdhWSt S) (_aOut : Bool) : OracleComp (unifSpec + SigDdhW) Bytes :=
  gdhFinishSpec primSigDdhOp ddhOp cfg s.1

/-- Maximum AVL tree height across `≤ min b.q_ro b.q_total` RO queries. -/
abbrev gdhHMax (b : QueryBudget) : Nat :=
  2 * Nat.log2 (min b.q_ro b.q_total + 1) + 1

/-- Initial integer upper bound for `StaticSafety` on `gdhWitnessProg`. -/
abbrev gdhBInit (b : QueryBudget) (n : Nat) : Nat :=
  max (2 ^ 32) (max (b.q_total + 1) (shcrAMax n))

/-- Static call-depth bound for `gdhWitnessProg`. -/
abbrev gdhCallDepth (b : QueryBudget) : Nat :=
  gdhHMax b + 14

/-- Per-call cost budget for `gdhWInitFn`. -/
@[expose] def gdhWInitCost : FCost :=
  { steps := 100, bulk := 0, q := 0, heap := 160 }

/-- Per-query cost budget for RO queries (`isRoQuery gq = true`) in `gdhWHandleFn`. -/
@[expose] def gdhWRoCost (b : QueryBudget) (n nIO : Nat) : FCost :=
  let mOn := min b.q_on b.q_total
  let h := gdhHMax b
  let maxBInv := max (2 ^ 17) (n / 9)
  let _ := nIO
  { steps := mOn * 28140 + 200 * (h + 1) + 2107560
  , bulk  := mOn * 7280 + 4 * (h + 1) * maxBInv + 527065
  , q     := 4 * mOn + 4
  , heap  := mOn * 56004 + 140 * (h + 1) + 4214755 }

/-- Per-query cost budget for online queries (`isRoQuery gq = false`) in `gdhWHandleFn`. -/
@[expose] def gdhWOnCost (b : QueryBudget) (n nIO : Nat) : FCost :=
  let mOn := min b.q_on b.q_total
  let mOff := min b.q_ro b.q_total
  let M := shcrMaxB n
  let maxBInv := max (2 ^ 17) (n / 9)
  let _ := nIO
  { steps := 228 * (mOn * M) + 310 * M + 1670000 * mOn + 5500 * mOff + 1410300
  , bulk  := 1506 * (mOn * maxBInv) + 1222 * maxBInv + 18 * (mOff * maxBInv) +
             8432 * mOn + 6960 * mOff + 1460
  , q     := 4 * mOff + 21 * mOn + 16
  , heap  := 16192 * (mOn * maxBInv) + 13378 * maxBInv +
             57906 * mOn + 56004 * mOff + 3100 }

/-- Split per-query cost budget for `gdhWHandleFn`. -/
@[expose] def gdhWHandleCost {S : Setup} (b : QueryBudget) (n nIO : Nat)
    (gq : KeyIndQuery S) : FCost :=
  if isRoQuery gq then gdhWRoCost b n nIO else gdhWOnCost b n nIO

/-- Per-call cost budget for `gdhWFinishFn`. -/
@[expose] def gdhWFinishCost (b : QueryBudget) (n nIO : Nat) : FCost :=
  let mOn := min b.q_on b.q_total
  let mOff := min b.q_ro b.q_total
  let M := shcrMaxB n
  let maxBInv := max (2 ^ 17) (n / 9)
  let _ := nIO
  { steps := 96 * (mOn * M) + 180 * (mOn * mOn) + 533000 * mOn + 1300 * mOff + 320
  , bulk  := 32768 * (mOn * mOn) + 192 * (mOn * maxBInv) + 1932 * mOn + 1740 * mOff
  , q     := mOff + 4 * mOn
  , heap  := 22 * (mOn * mOn) + 2112 * (mOn * maxBInv) + 14244 * mOn + 13980 * mOff + 140 }

/-- State invariant connecting abstract `GdhWSt S` to its FunVM `FVal` representation. -/
def gdhStInv (S : Setup) (b : QueryBudget) (n : Nat) (s : GdhWSt S) (stVal : FVal) : Prop :=
  let (vs, mOn, mOff) := s
  mOn ≤ min b.q_on b.q_total ∧
  mOff ≤ min b.q_ro b.q_total ∧
  stVal = .tuple [gdhVMStateToFVal vs, .tuple [.nat mOn, .nat mOff]] ∧
  GdhVMStructInv S mOn mOff vs ∧
  GdhRespUsedInv vs ∧
  GdhVMInv S mOn mOff (max (2 ^ 17) (n / 9)) vs ∧
  FValVmState 16 (fun i => i == 9) (gdhBInit b n) (shcrMaxB n) (gdhHMax b) (gdhVMStateToFVal vs)

end

-- ============================================================================
-- Section 2: Linear Oracle Handler & Soundness
-- ============================================================================

private def gdhLinearCost (qCap aCap : Nat) : FCost :=
  if qCap + aCap < 11 then { steps := 0, bulk := 0, q := 1, heap := 0 }
  else
    { steps := (2 * (qCap + aCap)) / 3 + 34
    , bulk  := qCap / 64 + 1
    , q     := 1
    , heap  := qCap / 64 + aCap / 64 + aCap + 72 }

private def gdhLinearHandlerUnb : OracleHandler SigDdhW :=
  sigDdhOracleHandlerWith
    (fun _ _ qc ac => gdhLinearCost qc ac)
    (fun _ _ qc ac => gdhLinearCost qc ac)
    (fun _ _ qc ac => gdhLinearCost qc ac)

private def gdhLinearHandlerCap0 : OracleHandler SigDdhW :=
  fun qS aS qVal qCap aCap =>
    if wireSchemaEqb qS primSigDdhQuerySchema &&
       wireSchemaEqb aS primSigDdhRespSchema then
      match fvalToPrimSigDdhQuery qVal with
      | some q =>
        if sigDdhQueryCap q ≤ qCap ∧ sigDdhAnsCap q ≤ aCap then
          match q with
          | .inl pq => do
            let a ← primSigDdhOp pq
            pure (some (primSigDdhRespToFVal (.inl pq) a, gdhLinearCost qCap aCap))
          | .inr (.inl sq) => do
            let a ← sigSignOp sq
            pure (some (primSigDdhRespToFVal (.inr (.inl sq)) a, gdhLinearCost qCap aCap))
          | .inr (.inr dq) => do
            let a ← ddhOp dq
            pure (some (primSigDdhRespToFVal (.inr (.inr dq)) a, gdhLinearCost qCap aCap))
        else pure none
      | none => pure none
    else pure none

private def gdhLinearHandlerCap1 (qMax aMax : Nat) : OracleHandler SigDdhW :=
  fun qS aS qVal qCap aCap =>
    if qCap ≤ qMax ∧ aCap ≤ aMax then
      gdhLinearHandlerCap0 qS aS qVal qCap aCap
    else pure none

private theorem gdhLinearCost_bounded (qCap aCap : Nat) :
    (gdhLinearCost qCap aCap).q ≤ 1 ∧
    (gdhLinearCost qCap aCap).steps ≤ 4 * (qCap + aCap + 1) ∧
    (gdhLinearCost qCap aCap).bulk ≤ 1 * (qCap + aCap + 1) ∧
    (gdhLinearCost qCap aCap).heap ≤ 8 * (qCap + aCap + 1) := by
  unfold gdhLinearCost
  by_cases hlt : qCap + aCap < 11
  · simp only [hlt, ↓reduceIte]
    exact ⟨Nat.le_refl 1, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  · simp only [hlt, ↓reduceIte]
    have hGe : 11 ≤ qCap + aCap := Nat.le_of_not_lt hlt
    have hDiv3 : (2 * (qCap + aCap)) / 3 ≤ qCap + aCap :=
      Nat.le_trans (Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (by decide : 2 ≤ 3))) (Nat.le_refl _)
    have hDiv64q : qCap / 64 ≤ qCap := Nat.div_le_self qCap 64
    have hDiv64a : aCap / 64 ≤ aCap := Nat.div_le_self aCap 64
    refine ⟨Nat.le_refl 1, ?_, ?_, ?_⟩
    · have h3 : 30 ≤ 3 * (qCap + aCap) :=
        Nat.le_trans (by decide : 30 ≤ 3 * 11) (Nat.mul_le_mul_left 3 hGe)
      have hR : 4 * (qCap + aCap + 1) = (qCap + aCap) + (3 * (qCap + aCap) + 4) := by
        rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, show 4 * (qCap + aCap) = (qCap + aCap) + 3 * (qCap + aCap) by
          rw [show (4 : Nat) = 1 + 3 from rfl, Nat.add_mul, Nat.one_mul]]
      rw [hR]
      exact Nat.add_le_add hDiv3 (Nat.add_le_add_right h3 4)
    · rw [Nat.one_mul]
      exact Nat.add_le_add_right (Nat.le_trans hDiv64q (Nat.le_add_right qCap aCap)) 1
    · have h1 : qCap / 64 + aCap / 64 + aCap + 72 ≤ 2 * (qCap + aCap) + 72 := by
        have hA : qCap / 64 + aCap / 64 ≤ qCap + aCap := Nat.add_le_add hDiv64q hDiv64a
        have hB : aCap ≤ qCap + aCap := Nat.le_add_left aCap qCap
        have h2 : qCap / 64 + aCap / 64 + aCap ≤ (qCap + aCap) + (qCap + aCap) := Nat.add_le_add hA hB
        rw [← Nat.two_mul] at h2
        exact Nat.add_le_add_right h2 72
      have h2 : 64 ≤ 6 * (qCap + aCap) :=
        Nat.le_trans (by decide : 64 ≤ 6 * 11) (Nat.mul_le_mul_left 6 hGe)
      have h3 : 2 * (qCap + aCap) + 72 ≤ 8 * (qCap + aCap + 1) := by
        have hEq : 8 * (qCap + aCap + 1) = 2 * (qCap + aCap) + (6 * (qCap + aCap) + 8) := by
          rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, ← Nat.add_mul]
        rw [hEq]
        exact Nat.add_le_add_left (Nat.add_le_add_right h2 8) _
      exact Nat.le_trans h1 h3

private theorem gdhLinearHandlerUnb_costBounded :
    SigDdhCostBounded
      (fun _ _ qc ac => gdhLinearCost qc ac)
      (fun _ _ qc ac => gdhLinearCost qc ac)
      (fun _ _ qc ac => gdhLinearCost qc ac) 4 1 8 :=
  ⟨fun _ _ qc ac => let h := gdhLinearCost_bounded qc ac; ⟨h.2.1, h.2.2.1, h.1, h.2.2.2⟩,
   fun _ _ qc ac => gdhLinearCost_bounded qc ac,
   fun _ _ qc ac => gdhLinearCost_bounded qc ac⟩

private theorem gdhLinearCost_sound_bounds {w qCap aCap : Nat}
    (hw : 64 ≤ w) (hSum : 11 ≤ qCap + aCap) :
    oracleSteps w primSigDdhQuerySchema primSigDdhRespSchema qCap aCap ≤
      27 * (gdhLinearCost qCap aCap).steps ∧
    oracleBulk w qCap ≤ (gdhLinearCost qCap aCap).bulk ∧
    1 ≤ (gdhLinearCost qCap aCap).q ∧
    oracleHeap w primSigDdhRespSchema qCap aCap ≤ (gdhLinearCost qCap aCap).heap := by
  have hNotLt : ¬ (qCap + aCap < 11) := Nat.not_lt.mpr hSum
  have hC := primSigDdh_codec_bounds
  have hWq : wordsFor w qCap ≤ qCap / 64 + 1 :=
    Nat.le_trans (wordsFor_mono_anti (by decide : 1 ≤ 64) hw (Nat.le_refl _))
      (wordsFor_le_div64_succ (by decide : 64 ≤ 64))
  have hWa : wordsFor w aCap ≤ aCap / 64 + 1 :=
    Nat.le_trans (wordsFor_mono_anti (by decide : 1 ≤ 64) hw (Nat.le_refl _))
      (wordsFor_le_div64_succ (by decide : 64 ≤ 64))
  unfold gdhLinearCost
  simp only [hNotLt, ↓reduceIte]
  refine ⟨?_, hWq, Nat.le_refl 1, ?_⟩
  · unfold oracleSteps
    rw [hC.2.1, hC.2.2.2.1]
    have h5w : 5 * wordsFor w qCap ≤ 5 * (qCap / 64) + 5 := by
      have := Nat.mul_le_mul_left 5 hWq; rwa [Nat.mul_add, Nat.mul_one] at this
    have h5d : 5 * (qCap / 64) ≤ qCap := by
      have h1 : 5 * (qCap / 64) ≤ 64 * (qCap / 64) := Nat.mul_le_mul_right _ (by decide : 5 ≤ 64)
      exact Nat.le_trans h1 (Nat.mul_div_le qCap 64)
    have hStep0 : 5 * wordsFor w qCap + 17 + (encStepBase primSigDdhQuerySchema + 16 * qCap) + 8 +
        (decStepBase primSigDdhRespSchema + 14 * aCap) ≤
        (qCap + 5) + 17 + (240 + 16 * qCap) + 8 + (640 + 14 * aCap) :=
      Nat.add_le_add
        (Nat.add_le_add_right
          (Nat.add_le_add
            (Nat.add_le_add_right (Nat.le_trans h5w (Nat.add_le_add_right h5d 5)) 17)
            (Nat.add_le_add_right (Nat.le_trans (Nat.le_of_eq hC.1) (by decide)) _))
          8)
        (Nat.add_le_add_right (Nat.le_trans (Nat.le_of_eq hC.2.2.1) (by decide)) _)
    have hStep1 : (qCap + 5) + 17 + (240 + 16 * qCap) + 8 + (640 + 14 * aCap) =
        17 * qCap + 14 * aCap + 910 := by
      have h16 : qCap + 16 * qCap = 17 * qCap := by
        rw [show (17 : Nat) = 1 + 16 from rfl, Nat.add_mul, Nat.one_mul]
      rw [← h16, show (910 : Nat) = 5 + 17 + 240 + 8 + 640 from rfl]; ac_rfl
    have hStep2 : 17 * qCap + 14 * aCap + 910 ≤ 18 * (qCap + aCap) + 900 := by
      have h1 : 10 ≤ qCap + 4 * aCap :=
        Nat.le_trans (Nat.le_trans (by decide : 10 ≤ 11) hSum)
          (Nat.add_le_add_left (Nat.le_mul_of_pos_left aCap (by decide : 0 < 4)) qCap)
      have hEq : 18 * (qCap + aCap) + 900 = (17 * qCap + 14 * aCap + 900) + (qCap + 4 * aCap) := by
        rw [Nat.mul_add]
        have h18q : 18 * qCap = 17 * qCap + qCap := by rw [Nat.succ_mul]
        have h18a : 18 * aCap = 14 * aCap + 4 * aCap := by rw [show (18 : Nat) = 14 + 4 from rfl, Nat.add_mul]
        rw [h18q, h18a]; ac_rfl
      rw [hEq]
      exact Nat.add_le_add_left h1 (17 * qCap + 14 * aCap + 900)
    have hStep3 : 18 * (qCap + aCap) + 900 ≤ 27 * ((2 * (qCap + aCap)) / 3 + 34) := by
      have hDivMod := Nat.div_add_mod (2 * (qCap + aCap)) 3
      have hMod : (2 * (qCap + aCap)) % 3 ≤ 2 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 3))
      have hMul9 : 9 * (2 * (qCap + aCap)) ≤ 9 * (3 * ((2 * (qCap + aCap)) / 3) + 2) := by
        conv_lhs => rw [← hDivMod]
        exact Nat.mul_le_mul_left 9 (Nat.add_le_add_left hMod _)
      have h18 : 18 * (qCap + aCap) ≤ 27 * ((2 * (qCap + aCap)) / 3) + 18 := by
        rw [← Nat.mul_assoc 9 2, Nat.mul_add 9, ← Nat.mul_assoc 9 3] at hMul9
        exact hMul9
      have hR : 27 * ((2 * (qCap + aCap)) / 3 + 34) = (27 * ((2 * (qCap + aCap)) / 3) + 18) + 900 := by
        rw [Nat.mul_add, show 27 * 34 = 18 + 900 from rfl, ← Nat.add_assoc]
      rw [hR]
      exact Nat.add_le_add_right h18 900
    exact Nat.le_trans hStep0 (hStep1 ▸ Nat.le_trans hStep2 hStep3)
  · unfold oracleHeap decHeapBound
    rw [hC.2.2.2.2.2.1, Nat.one_mul]
    have hSumW : wordsFor w qCap + wordsFor w aCap + (decHeapBase primSigDdhRespSchema + aCap) ≤
        (qCap / 64 + 1) + (aCap / 64 + 1) + (70 + aCap) :=
      Nat.add_le_add (Nat.add_le_add hWq hWa)
        (Nat.add_le_add_right (Nat.le_trans (Nat.le_of_eq hC.2.2.2.2.1) (by decide)) aCap)
    have hEq : (qCap / 64 + 1) + (aCap / 64 + 1) + (70 + aCap) = qCap / 64 + aCap / 64 + aCap + 72 := by
      rw [show (72 : Nat) = 1 + 1 + 70 from rfl]; ac_rfl
    rwa [hEq] at hSumW

private theorem oracleHandlerSoundOnAns_gdhLinearCap1 {w n : Nat}
    (hWin : RAMWordWindow w) (hnHi : n ≤ ramWireMax) :
    OracleHandlerSoundOnAns sigDdhAnsBudget w (shcrMaxAnsWords n) 27
      (gdhLinearHandlerCap1 (shcrQMax n) (shcrAMax n)) := by
  intro qS aS qVal qCap aCap budget _ _ hqFit _ hACapFit hNN _
  have hCaps : qCap ≤ shcrQMax n ∧ aCap ≤ shcrAMax n := by
    by_contra hC
    exact hNN (by simp [gdhLinearHandlerCap1, hC, supportAnsAt])
  have hSch : wireSchemaEqb qS primSigDdhQuerySchema = true ∧
      wireSchemaEqb aS primSigDdhRespSchema = true := by
    by_contra hS
    have hAnd : (wireSchemaEqb qS primSigDdhQuerySchema &&
        wireSchemaEqb aS primSigDdhRespSchema) = false := by
      cases h1 : wireSchemaEqb qS primSigDdhQuerySchema <;>
      cases h2 : wireSchemaEqb aS primSigDdhRespSchema <;> simp_all
    exact hNN (by simp [gdhLinearHandlerCap1, gdhLinearHandlerCap0, hCaps, hAnd, supportAnsAt])
  have hQS : qS = primSigDdhQuerySchema := wireSchemaEqb_eq _ _ hSch.1
  have hAS : aS = primSigDdhRespSchema := wireSchemaEqb_eq _ _ hSch.2
  subst hQS; subst hAS
  cases hQ : fvalToPrimSigDdhQuery qVal with
  | none =>
    exact False.elim (hNN (by simp [gdhLinearHandlerCap1, gdhLinearHandlerCap0, hCaps, hSch, hQ, supportAnsAt]))
  | some q =>
    have hQC : sigDdhQueryCap q ≤ qCap ∧ sigDdhAnsCap q ≤ aCap := by
      by_contra hB
      exact hNN (by simp [gdhLinearHandlerCap1, gdhLinearHandlerCap0, hCaps, hSch, hQ, hB, supportAnsAt])
    have hQValEq : qVal = primSigDdhQueryToFVal q := fvalToPrimSigDdhQuery_eq hQ
    have hFit64 : ∀ k, k ≤ shcrAMax n → Fits w (k + (w - 1)) := fun k hk => by
      have hM : shcrMaxB n ≤ 2 ^ 37 := by
        unfold shcrMaxB
        exact Nat.max_le.mpr ⟨by decide, Nat.div_le_of_le_mul (Nat.le_trans hnHi (by decide))⟩
      have hA : shcrAMax n ≤ 45 * (2 ^ 37 + 1) + 320 + 2 ^ 17 :=
        Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 45 (Nat.add_le_add_right hM 1)) 320) _
      have hLt64 : k + (w - 1) < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_trans hk hA) (Nat.sub_le_sub_right hWin.2 1)) (by decide)
      exact Nat.lt_of_lt_of_le hLt64 (Nat.pow_le_pow_right (by decide) hWin.1)
    have hQLeA : shcrQMax n ≤ shcrAMax n := Nat.le_add_right _ _
    have hSum11 : 11 ≤ qCap + aCap :=
      Nat.le_trans (sigDdh_caps_sum_ge_11 q) (Nat.add_le_add hQC.1 hQC.2)
    have hCost := gdhLinearCost_sound_bounds hWin.1 hSum11
    refine ⟨BitCodec.encode q, q, [], fun a => primSigDdhRespToFVal q a,
            fun _ => gdhLinearCost qCap aCap, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hQValEq]; exact encode_primSigDdhQuery_eq q
    · exact Nat.le_trans (encode_sigDdhQuery_length_le q) hQC.1
    · exact hFit64 qCap (Nat.le_trans hCaps.1 hQLeA)
    · exact hFit64 aCap hCaps.2
    · simpa using bitCodec_decode_primSigDdhQuery_encode q []
    · exact primSigDdhSpec_shortAnsAt_nonempty q
    · intro ans hShort
      have hLenA : (BitCodec.encode (⟨q, ans⟩ : Σ q' : SigDdhW.Domain, SigDdhW.Range q')).length ≤ aCap :=
        Nat.le_trans (encode_sigDdhSigma_length_le hShort) hQC.2
      refine ⟨hLenA, ?_, [], ?_, hCost.1, hCost.2.1, hCost.2.2.1, hCost.2.2.2⟩
      · exact wordsFor_mono_anti (by decide : 1 ≤ 64) hWin.1 (Nat.le_trans hLenA hCaps.2)
      · have hRespFit : (primSigDdhRespToFVal q ans).fitsW w :=
          primSigDdhRespToFVal_fitsW hWin.1 q ans (hQValEq ▸ hqFit) hACapFit hQC.2 hShort
        simpa using decodeW_primSigDdhResp_encode q ans hRespFit []
    · unfold eqOnAnsAt
      simp only [gdhLinearHandlerCap1, gdhLinearHandlerCap0, hCaps, hSch, hQ, hQC,
                 Bool.and_self, ↓reduceIte, and_self]
      rcases q with pq | (sq | dq) <;> rfl

-- ============================================================================
-- Section 3: Oracle Swap (`gdhLinearHandlerUnb` → `gdhLinearHandlerCap0`)
-- ============================================================================

private def allowedGdhFn (fid : Nat) : Bool :=
  if Nat.blt fid 35 then
    if Nat.blt fid 19 then true
    else if Nat.blt fid 24 then false
    else !(Nat.beq fid 26 || Nat.beq fid 27 || Nat.beq fid 28 || Nat.beq fid 34)
  else Nat.blt fid 85

private theorem handler_cap0_eq_unb (q : SigDdhW.Domain) (qCap aCap : Nat)
    (hq : sigDdhQueryCap q ≤ qCap) (ha : sigDdhAnsCap q ≤ aCap) :
    restrictSigDdhHandler gdhLinearHandlerCap0 primSigDdhQuerySchema primSigDdhRespSchema
      (primSigDdhQueryToFVal q) qCap aCap =
    restrictSigDdhHandler gdhLinearHandlerUnb primSigDdhQuerySchema primSigDdhRespSchema
      (primSigDdhQueryToFVal q) qCap aCap := by
  have h1 : gdhLinearHandlerCap0 primSigDdhQuerySchema primSigDdhRespSchema
      (primSigDdhQueryToFVal q) qCap aCap =
    gdhLinearHandlerUnb primSigDdhQuerySchema primSigDdhRespSchema
      (primSigDdhQueryToFVal q) qCap aCap := by
    simp only [gdhLinearHandlerCap0, gdhLinearHandlerUnb, sigDdhOracleHandlerWith,
               fvalToPrimSigDdhQuery_toFVal, hq, ha, and_self, ↓reduceIte]
    have hE1 : wireSchemaEqb primSigDdhQuerySchema primSigDdhQuerySchema = true := (rfl)
    have hE2 : wireSchemaEqb primSigDdhRespSchema primSigDdhRespSchema = true := (rfl)
    have hE3 : Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.wireSchemaEqb
        primSigDdhQuerySchema primSigDdhQuerySchema = true := (rfl)
    have hE4 : Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.wireSchemaEqb
        primSigDdhRespSchema primSigDdhRespSchema = true := (rfl)
    simp only [hE1, hE2, hE3, hE4, Bool.and_self, ↓reduceIte]
    rcases q with pq | (sq | dq) <;> rfl
  simp only [restrictSigDdhHandler, h1]

private theorem sigDdhOracleOk_cap0 (q : SigDdhW.Domain) (qCap aCap : Nat)
    (hq : sigDdhQueryCap q ≤ qCap) (ha : sigDdhAnsCap q ≤ aCap) :
    SigDdhOracleOk (restrictSigDdhHandler gdhLinearHandlerCap0)
      (restrictSigDdhHandler gdhLinearHandlerCap0) q qCap aCap
      (fun c0 c1 => c0 = gdhLinearCost qCap aCap ∧ c1 = c0) := by
  unfold SigDdhOracleOk restrictSigDdhHandler gdhLinearHandlerCap0
  have hE1 : wireSchemaEqb primSigDdhQuerySchema primSigDdhQuerySchema = true := rfl
  have hE2 : wireSchemaEqb primSigDdhRespSchema primSigDdhRespSchema = true := rfl
  simp only [hE1, hE2, Bool.and_self, ↓reduceIte, fvalToPrimSigDdhQuery_toFVal, hq, ha, and_self]
  rcases q with pq | (sq | dq) <;>
    (simp only [primSigDdhOp, sigSignOp, ddhOp, simulateQ_bind, simulateQ_pure];
     exact .liftBind fun r => .pure ⟨rfl, ⟨r.1, r.2, rfl⟩, rfl, rfl⟩)

private theorem sigDdhOracleOk_mono
    {oh0 oh1 : OracleHandler (specAnsAt SigDdhW sigDdhAnsBudget)}
    {q : SigDdhW.Domain} {qCap aCap : Nat} {C1 C2 : FCost → FCost → Prop}
    (hImp : ∀ c0 c1, C1 c0 c1 → C2 c0 c1)
    (h : SigDdhOracleOk oh0 oh1 q qCap aCap C1) :
    SigDdhOracleOk oh0 oh1 q qCap aCap C2 := h.mono hImp

private theorem sigDdhOracleOk_cap0_unb (q : SigDdhW.Domain) (qCap aCap : Nat)
    (hq : sigDdhQueryCap q ≤ qCap) (ha : sigDdhAnsCap q ≤ aCap) :
    SigDdhOracleOk (restrictSigDdhHandler gdhLinearHandlerCap0)
      (restrictSigDdhHandler gdhLinearHandlerUnb) q qCap aCap Eq := by
  unfold SigDdhOracleOk
  rw [← handler_cap0_eq_unb q qCap aCap hq ha]
  exact sigDdhOracleOk_mono (fun _ _ h => h.2.symm) (sigDdhOracleOk_cap0 q qCap aCap hq ha)

-- ============================================================================
-- Section 4: StaticSafety Instantiation (`gdhProgStaticOk`)
-- ============================================================================

private def gdhStaticCfg : StaticCfg :=
  { stateArity := 16, isAvlField := fun i => Nat.beq i 9, hasAvl := true, avlBaseId := 0
  , bytesTag := 9, maxTag := 19, maxSmallAdd := 32, constNatMax := 4294967296
  , constBytesMax := 64, randBytesMax := 64, constLinCapMax := 131072
  , maxLinA := 45, maxLinB := 131392, oracleMaxAQ := 45, oracleMaxBQ := 320, oracleMaxAA := 45, oracleMaxBA := 131392
  , oracleRetReg := fun qs rs rq =>
      if wireSchemaEqb qs primSigDdhQuerySchema && wireSchemaEqb rs primSigDdhRespSchema then
        match rq.payTagMax with | some k => if Nat.ble k 13 then some (AReg.ofKind .oracleResp2) else none | none => none
      else none
  , isGenericFnId := fun fid =>
      if Nat.blt fid 35 then
        if Nat.blt fid 24 then Nat.ble 5 fid && Nat.blt fid 19
        else !(Nat.beq fid 26 || Nat.beq fid 27 || Nat.beq fid 28 || Nat.beq fid 34)
      else Nat.blt fid 85
  , isLeafFnId := fun fid => Nat.beq fid 3 || Nat.beq fid 4
  , fnArgReg := fun fid i =>
      if Nat.blt fid 65 then
        if Nat.blt fid 12 then
          if Nat.beq fid 10 || Nat.beq fid 11 then (if Nat.beq i 1 then AReg.plus1Bytes else AReg.defSmall)
          else if Nat.beq fid 3 || Nat.beq fid 4 then (if Nat.beq i 0 then AReg.ofKind .avl else if Nat.beq i 1 then AReg.bigBytes else AReg.defSmall)
          else AReg.defSmall
        else if Nat.beq fid 33 then (if Nat.beq i 0 then AReg.plus1Bytes else AReg.defSmall)
        else if Nat.beq fid 52 then (if Nat.beq i 0 then AReg.ofKind .avl else if Nat.beq i 1 then AReg.bigBytes else AReg.defSmall)
        else AReg.defSmall
      else if Nat.ble fid 80 then
        if Nat.beq fid 75 then (if Nat.beq i 0 then AReg.ofKind .vmState else if Nat.beq i 1 then AReg.smallBytes else AReg.defSmall)
        else if Nat.beq fid 79 then (if Nat.beq i 0 then AReg.ofKind .vmState else if Nat.beq i 1 then { AReg.defSmall with bytesTagIsBytes := true } else AReg.defSmall)
        else if Nat.beq fid 78 then AReg.defSmall
        else if Nat.beq i 0 then AReg.ofKind .vmState else AReg.defSmall
      else if Nat.beq fid 83 then (if Nat.beq i 0 then AReg.ofKind .pairVmSmall else if Nat.beq i 1 then { AReg.defSmall with bytesTagIsBytes := true } else AReg.defSmall)
      else if Nat.beq fid 84 then (if Nat.beq i 0 then AReg.ofKind .pairVmSmall else AReg.defSmall)
      else AReg.defSmall
  , fnRetReg := fun fid =>
      if Nat.blt fid 65 then
        if Nat.beq fid 4 then AReg.ofKind .avl else if Nat.beq fid 24 || Nat.beq fid 25 then AReg.plus1Bytes
        else if Nat.beq fid 52 then AReg.ofKind .roPair else AReg.defSmall
      else if Nat.ble fid 77 || Nat.beq fid 79 || Nat.beq fid 82 then AReg.ofKind .pairVmSmall
      else if Nat.beq fid 78 then AReg.ofKind .vmState else if Nat.beq fid 83 then AReg.defBig else AReg.defSmall
  , fnRoBudget := fun fid =>
      if Nat.blt fid 60 then (if Nat.beq fid 4 || Nat.beq fid 52 then 1 else 0)
      else if Nat.beq fid 75 || Nat.beq fid 79 || Nat.beq fid 83 then 1 else 0
  , fnStaticDepth := fun fid =>
      if Nat.blt fid 55 then
        if Nat.blt fid 41 then
          if Nat.beq fid 4 then 3 else if Nat.beq fid 32 then 2 else if Nat.beq fid 29 || Nat.beq fid 31 then 1 else 0
        else if Nat.beq fid 47 || Nat.beq fid 54 then 3 else if Nat.beq fid 52 then 4
        else if Nat.ble fid 43 || Nat.beq fid 46 || (Nat.ble 48 fid && Nat.ble fid 51) then 2 else 0
      else if Nat.blt fid 69 then
        if Nat.ble 65 fid then 4 else if Nat.beq fid 59 then 3
        else if Nat.beq fid 55 || Nat.beq fid 58 || Nat.ble 61 fid then 2
        else if Nat.beq fid 56 || Nat.beq fid 57 || Nat.beq fid 60 then 1 else 0
      else if Nat.beq fid 83 then 8 else if Nat.beq fid 79 then 7 else if Nat.beq fid 70 || Nat.beq fid 72 then 6
      else if Nat.beq fid 69 || Nat.beq fid 71 || Nat.beq fid 75 || Nat.beq fid 82 || Nat.beq fid 84 then 5
      else if Nat.beq fid 73 || Nat.beq fid 74 || Nat.beq fid 76 || Nat.beq fid 77 || Nat.beq fid 80 then 4 else 0 }

private def kPh : Nat := 200000

private def replaceConstNatAt (reg : FVar) (kNew : Nat) : FStmt → FStmt
  | .constNat d k => if Nat.beq d reg then .constNat d kNew else .constNat d k
  | .seq a b => .seq (replaceConstNatAt reg kNew a) (replaceConstNatAt reg kNew b)
  | .ifTrue c t e => .ifTrue c (replaceConstNatAt reg kNew t) (replaceConstNatAt reg kNew e)
  | .whileTrue c b => .whileTrue c (replaceConstNatAt reg kNew b)
  | s => s

private def gdhHandleRoQueryRef : FFunc :=
  match gdhHandleRoQueryFn 0 with
  | ⟨a, n, .seq _ rest⟩ => ⟨a, n, .seq (.constNat 2 kPh) rest⟩
  | f => f

private def gdhFinishRef : FFunc :=
  let f := gdhFinishFn 0
  ⟨f.arity, f.nLocals, replaceConstNatAt 7 kPh f.body⟩

private def gdhTailRefListCfg (swapUV prinFlag dhFlag opkMode : Bool) : List FFunc :=
  ((gdhTailFnsRaw swapUV prinFlag dhFlag opkMode kPh kPh kPh kPh 0 kPh).toList.set 39 gdhHandleRoQueryRef).set 44 gdhFinishRef

private def refProgListCfg (swapUV prinFlag dhFlag opkMode : Bool) : List FFunc :=
  (avlFns avlBaseId).toList ++ (primSigDdhCryptoFns cryptoBaseId).toList ++
  gdhTailRefListCfg swapUV prinFlag dhFlag opkMode ++
  [guardRespFn, gdhWInitFn, gdhWHandleFn kPh kPh, gdhWFinishFn]

private def refProg0List : List FFunc := refProgListCfg false false false false

private theorem refProg0_static_ok : checkListAux gdhStaticCfg 0 refProg0List = true := (rfl)

private theorem refProg0_allowed_ok : checkAllowedList allowedGdhFn 0 refProg0List = true := (rfl)

private noncomputable def checkNonLeafNoOracle : Nat → List FFunc → Bool
  | _, [] => true
  | k, g :: gs =>
    ((Nat.ble 5 k && Nat.ble k 18) || Nat.beq k 33 || Nat.beq k 35 || !allowedGdhFn k || noOracleStmtB g.body) &&
      checkNonLeafNoOracle (k + 1) gs

private theorem checkNonLeafNoOracle_sound :
    ∀ (base : Nat) (fs : List FFunc) (j : Nat) (g : FFunc),
      checkNonLeafNoOracle base fs = true → fs[j]? = some g →
      allowedGdhFn (base + j) = true →
      ¬((5 ≤ base + j ∧ base + j ≤ 18) ∨ base + j = 33 ∨ base + j = 35) →
      noOracleStmtB g.body = true
  | _, [], _, _, _, hM, _, _ => by cases hM
  | base, g0 :: _, 0, g, hOk, hM, hA, hNot => by
    cases hM; rw [Nat.add_zero] at hA hNot
    simp only [checkNonLeafNoOracle, Bool.and_eq_true] at hOk
    have h1 := hOk.1
    have hF1 : (Nat.ble 5 base && Nat.ble base 18) = false := by
      cases h5 : Nat.ble 5 base with
      | false => rfl
      | true =>
        cases h18 : Nat.ble base 18 with
        | false => rfl
        | true => exact False.elim (hNot (Or.inl ⟨Nat.ble_eq.mp h5, Nat.ble_eq.mp h18⟩))
    have hF33 : Nat.beq base 33 = false := beq_eq_false_iff_ne.mpr (fun h => hNot (Or.inr (Or.inl h)))
    have hF35 : Nat.beq base 35 = false := beq_eq_false_iff_ne.mpr (fun h => hNot (Or.inr (Or.inr h)))
    rw [hF1, hF33, hF35, hA] at h1
    simpa using h1
  | base, _ :: fs, j + 1, g, hOk, hM, hA, hNot => by
    simp only [checkNonLeafNoOracle, Bool.and_eq_true] at hOk
    have hEq : base + (j + 1) = (base + 1) + j := by rw [Nat.add_assoc, Nat.add_comm j 1]
    rw [hEq] at hA hNot
    exact checkNonLeafNoOracle_sound (base + 1) fs j g hOk.2 hM hA hNot

private theorem refProg0_nonLeaf_noOracle : checkNonLeafNoOracle 0 refProg0List = true := (rfl)

/-- Congruence modulo `.constBool` literal values (both `StaticSafety` and `StaticCost` ignore them). -/
private inductive BoolEquiv : FStmt → FStmt → Prop
  | refl (s : FStmt) : BoolEquiv s s
  | constBool (d : FVar) (b1 b2 : Bool) : BoolEquiv (.constBool d b1) (.constBool d b2)
  | seq {a1 a2 b1 b2 : FStmt} : BoolEquiv a1 a2 → BoolEquiv b1 b2 → BoolEquiv (.seq a1 b1) (.seq a2 b2)
  | ifTrue (c : FVar) {t1 t2 e1 e2 : FStmt} : BoolEquiv t1 t2 → BoolEquiv e1 e2 → BoolEquiv (.ifTrue c t1 e1) (.ifTrue c t2 e2)

private theorem boolEquiv_avlSeqList : ∀ {xs ys : List FStmt}, List.Forall₂ BoolEquiv xs ys → BoolEquiv (Lib.Avl.seqList xs) (Lib.Avl.seqList ys)
  | [], [], .nil => .refl _
  | [_], [_], .cons h .nil => h
  | _ :: _ :: _, _ :: _ :: _, .cons h htl => .seq h (boolEquiv_avlSeqList htl)

private theorem BoolEquiv.noOracle_calls (P : Nat → Bool) :
    ∀ {s1 s2}, BoolEquiv s1 s2 → noOracleStmtB s1 = noOracleStmtB s2 ∧ stmtCallsInB P s1 = stmtCallsInB P s2
  | _, _, .refl _ => ⟨rfl, rfl⟩
  | _, _, .constBool _ _ _ => ⟨rfl, rfl⟩
  | _, _, @BoolEquiv.seq a1 a2 b1 b2 h1 h2 =>
      let ⟨p1, q1⟩ := h1.noOracle_calls P; let ⟨p2, q2⟩ := h2.noOracle_calls P
      ⟨by change (noOracleStmtB a1 && noOracleStmtB b1) = (noOracleStmtB a2 && noOracleStmtB b2); rw [p1, p2],
       by change (stmtCallsInB P a1 && stmtCallsInB P b1) = (stmtCallsInB P a2 && stmtCallsInB P b2); rw [q1, q2]⟩
  | _, _, @BoolEquiv.ifTrue _ t1 t2 e1 e2 ht he =>
      let ⟨p1, q1⟩ := ht.noOracle_calls P; let ⟨p2, q2⟩ := he.noOracle_calls P
      ⟨by change (noOracleStmtB t1 && noOracleStmtB e1) = (noOracleStmtB t2 && noOracleStmtB e2); rw [p1, p2],
       by change (stmtCallsInB P t1 && stmtCallsInB P e1) = (stmtCallsInB P t2 && stmtCallsInB P e2); rw [q1, q2]⟩

private theorem BoolEquiv.staticSafety_step (cfg : StaticCfg) (d : Nat) :
    ∀ {s1 s2}, BoolEquiv s1 s2 → ∀ st ro, StaticSafety.stepStmt cfg d s1 st ro = StaticSafety.stepStmt cfg d s2 st ro
  | _, _, .refl _, _, _ => rfl
  | _, _, .constBool _ _ _, _, _ => rfl
  | _, _, @BoolEquiv.seq a1 a2 b1 b2 h1 h2, st, ro => by
      change (match StaticSafety.stepStmt cfg d a1 st ro with | none => none | some (s', r') => StaticSafety.stepStmt cfg d b1 s' r') =
             (match StaticSafety.stepStmt cfg d a2 st ro with | none => none | some (s', r') => StaticSafety.stepStmt cfg d b2 s' r')
      rw [h1.staticSafety_step cfg d st ro]
      cases StaticSafety.stepStmt cfg d a2 st ro with | none => rfl | some p => exact h2.staticSafety_step cfg d p.1 p.2
  | _, _, @BoolEquiv.ifTrue c t1 t2 e1 e2 ht he, st, ro => by
      change (match StaticSafety.stepStmt cfg d t1 (StaticSafety.refineIfTrue st c) ro, StaticSafety.stepStmt cfg d e1 st ro with | some (s1, r1), some (s2, r2) => some (StaticSafety.joinState s1 s2, StaticSafety.natMin r1 r2) | _, _ => none) =
             (match StaticSafety.stepStmt cfg d t2 (StaticSafety.refineIfTrue st c) ro, StaticSafety.stepStmt cfg d e2 st ro with | some (s1, r1), some (s2, r2) => some (StaticSafety.joinState s1 s2, StaticSafety.natMin r1 r2) | _, _ => none)
      rw [ht.staticSafety_step cfg d (StaticSafety.refineIfTrue st c) ro, he.staticSafety_step cfg d st ro]

private theorem BoolEquiv.staticCost_step {Cost : Type} (L : VmLayout) (alg : CostAlg Cost)
    (dw : Bool) (lc : Nat → List AbsKind → Option (Cost × AbsKind)) :
    ∀ {s1 s2}, BoolEquiv s1 s2 → ∀ st, stepStmt L alg dw lc s1 st = stepStmt L alg dw lc s2 st
  | _, _, .refl _, _ => rfl
  | _, _, .constBool _ _ _, _ => rfl
  | _, _, @BoolEquiv.seq a1 a2 b1 b2 h1 h2, st => by
      change (match stepStmt L alg dw lc a1 st with | none => none | some (c1, st1) => match stepStmt L alg dw lc b1 st1 with | none => none | some (c2, st2) => some (alg.add c1 c2, st2)) =
             (match stepStmt L alg dw lc a2 st with | none => none | some (c1, st1) => match stepStmt L alg dw lc b2 st1 with | none => none | some (c2, st2) => some (alg.add c1 c2, st2))
      rw [h1.staticCost_step L alg dw lc st]
      cases stepStmt L alg dw lc a2 st with
      | none => rfl
      | some p => dsimp only; rw [h2.staticCost_step L alg dw lc p.2]
  | _, _, @BoolEquiv.ifTrue _ t1 t2 e1 e2 ht he, st => by
      change (match stepStmt L alg dw lc t1 st, stepStmt L alg dw lc e1 st with | some (cT, stT), some (cE, stE) => some (alg.add (alg.ofSt 1) (alg.max cT cE), joinKinds stT stE) | _, _ => none) =
             (match stepStmt L alg dw lc t2 st, stepStmt L alg dw lc e2 st with | some (cT, stT), some (cE, stE) => some (alg.add (alg.ofSt 1) (alg.max cT cE), joinKinds stT stE) | _, _ => none)
      rw [ht.staticCost_step L alg dw lc st, he.staticCost_step L alg dw lc st]

private def FFuncBoolEquiv (f1 f2 : FFunc) : Prop :=
  f1.arity = f2.arity ∧ f1.nLocals = f2.nLocals ∧ BoolEquiv f1.body f2.body

private theorem ffuncBoolEquiv_refl (f : FFunc) : FFuncBoolEquiv f f := ⟨rfl, rfl, .refl _⟩

private theorem ffuncBoolEquiv_initPrin (b : Bool) (k : Nat) :
    FFuncBoolEquiv (gdhHandleInitPrinFn false k) (gdhHandleInitPrinFn b k) := by
  refine ⟨rfl, rfl, ?_⟩; dsimp only [gdhHandleInitPrinFn]
  repeat first | exact .refl _ | exact .constBool _ _ _ | apply boolEquiv_avlSeqList | apply List.Forall₂.cons | apply List.Forall₂.nil | apply BoolEquiv.ifTrue

private theorem ffuncBoolEquiv_genOpk (b : Bool) (k : Nat) :
    FFuncBoolEquiv (gdhHandleGenOPKFn false k) (gdhHandleGenOPKFn b k) := by
  refine ⟨rfl, rfl, ?_⟩; dsimp only [gdhHandleGenOPKFn]
  repeat first | exact .refl _ | exact .constBool _ _ _ | apply boolEquiv_avlSeqList | apply List.Forall₂.cons | apply List.Forall₂.nil | apply BoolEquiv.ifTrue

private theorem ffuncBoolEquiv_initiate (b1 b2 : Bool) (k : Nat) :
    FFuncBoolEquiv (gdhHandleInitiateFn false false k) (gdhHandleInitiateFn b1 b2 k) := by
  refine ⟨rfl, rfl, ?_⟩; dsimp only [gdhHandleInitiateFn]
  repeat first | exact .refl _ | exact .constBool _ _ _ | apply boolEquiv_avlSeqList | apply List.Forall₂.cons | apply List.Forall₂.nil | apply BoolEquiv.ifTrue

private theorem ffuncBoolEquiv_acceptFinish (b : Bool) :
    FFuncBoolEquiv (gdhAcceptFinishFn false) (gdhAcceptFinishFn b) := by
  refine ⟨rfl, rfl, ?_⟩; dsimp only [gdhAcceptFinishFn]
  repeat first | exact .refl _ | exact .constBool _ _ _ | apply boolEquiv_avlSeqList | apply List.Forall₂.cons | apply List.Forall₂.nil | apply BoolEquiv.ifTrue

private theorem ffuncBoolEquiv_handleAccept (b : Bool) :
    FFuncBoolEquiv (gdhHandleAcceptFn false) (gdhHandleAcceptFn b) := by
  refine ⟨rfl, rfl, ?_⟩; dsimp only [gdhHandleAcceptFn]
  repeat first | exact .refl _ | exact .constBool _ _ _ | apply boolEquiv_avlSeqList | apply List.Forall₂.cons | apply List.Forall₂.nil | apply BoolEquiv.ifTrue

private theorem ffuncBoolEquiv_init (b : Bool) (k : Nat) :
    FFuncBoolEquiv (gdhInitFn false k) (gdhInitFn b k) := by
  refine ⟨rfl, rfl, ?_⟩; dsimp only [gdhInitFn]
  repeat first | exact .refl _ | exact .constBool _ _ _ | apply boolEquiv_avlSeqList | apply List.Forall₂.cons | apply List.Forall₂.nil

private theorem forall₂_refl {α : Type} {R : α → α → Prop} (hr : ∀ x, R x x) : ∀ xs : List α, List.Forall₂ R xs xs
  | [] => .nil
  | _ :: xs => .cons (hr _) (forall₂_refl hr xs)

private theorem forall₂_append {α β : Type} {R : α → β → Prop} :
    ∀ {xs1 xs2 : List α} {ys1 ys2 : List β},
      List.Forall₂ R xs1 ys1 → List.Forall₂ R xs2 ys2 → List.Forall₂ R (xs1 ++ xs2) (ys1 ++ ys2)
  | [], _, [], _, .nil, h2 => h2
  | _ :: _, _, _ :: _, _, .cons h htl, h2 => .cons h (forall₂_append htl h2)

private theorem forall₂_getElem?_right {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
    ∀ {i : Nat} {y : β}, ys[i]? = some y → ∃ x, xs[i]? = some x ∧ R x y
  | [], [], .nil, _, _, h => by cases h
  | x :: _, _ :: _, .cons hr _, 0, _, h => by cases h; exact ⟨x, rfl, hr⟩
  | _ :: _, _ :: _, .cons _ htl, _ + 1, _, h => forall₂_getElem?_right htl h

private theorem stmtRefines_constNat_ph {B0 d k : Nat} (hk : k ≤ B0) :
    StmtRefines gdhStaticCfg B0 (.constNat d kPh) (.constNat d k) :=
  .constNat d kPh k hk (rfl)

private theorem ffuncRefines_initPrin {B0 : Nat} (f : Bool) {k : Nat} (hk : k ≤ B0) :
    FFuncRefines gdhStaticCfg B0 (gdhHandleInitPrinFn f kPh) (gdhHandleInitPrinFn f k) := by
  refine ⟨rfl, rfl, ?_⟩; dsimp only [gdhHandleInitPrinFn]
  repeat first | exact .refl _ | exact stmtRefines_constNat_ph hk | apply stmtRefines_avlSeqList | apply List.Forall₂.cons | apply List.Forall₂.nil | apply StmtRefines.ifTrue

private theorem ffuncRefines_genSpk {B0 : Nat} {k : Nat} (hk : k ≤ B0) :
    FFuncRefines gdhStaticCfg B0 (gdhHandleGenSPKFn kPh) (gdhHandleGenSPKFn k) := by
  refine ⟨rfl, rfl, ?_⟩; dsimp only [gdhHandleGenSPKFn]
  repeat first | exact .refl _ | exact stmtRefines_constNat_ph hk | apply stmtRefines_avlSeqList | apply List.Forall₂.cons | apply List.Forall₂.nil | apply StmtRefines.ifTrue

private theorem ffuncRefines_genOpk {B0 : Nat} (f : Bool) {k : Nat} (hk : k ≤ B0) :
    FFuncRefines gdhStaticCfg B0 (gdhHandleGenOPKFn f kPh) (gdhHandleGenOPKFn f k) := by
  refine ⟨rfl, rfl, ?_⟩; dsimp only [gdhHandleGenOPKFn]
  repeat first | exact .refl _ | exact stmtRefines_constNat_ph hk | apply stmtRefines_avlSeqList | apply List.Forall₂.cons | apply List.Forall₂.nil | apply StmtRefines.ifTrue

private theorem ffuncRefines_initiate {B0 : Nat} (f1 f2 : Bool) {k : Nat} (hk : k ≤ B0) :
    FFuncRefines gdhStaticCfg B0 (gdhHandleInitiateFn f1 f2 kPh) (gdhHandleInitiateFn f1 f2 k) := by
  refine ⟨rfl, rfl, ?_⟩; dsimp only [gdhHandleInitiateFn]
  repeat first | exact .refl _ | exact stmtRefines_constNat_ph hk | apply stmtRefines_avlSeqList | apply List.Forall₂.cons | apply List.Forall₂.nil | apply StmtRefines.ifTrue

private theorem ffuncRefines_init {B0 : Nat} (f : Bool) {k : Nat} (hk : k ≤ B0) :
    FFuncRefines gdhStaticCfg B0 (gdhInitFn f kPh) (gdhInitFn f k) := by
  refine ⟨rfl, rfl, ?_⟩; dsimp only [gdhInitFn]
  repeat first | exact .refl _ | exact stmtRefines_constNat_ph hk | apply stmtRefines_avlSeqList | apply List.Forall₂.cons | apply List.Forall₂.nil

private theorem ffuncRefines_roQuery {B0 m : Nat} (hm : GdhProg.modeOffset m ≤ B0) :
    FFuncRefines gdhStaticCfg B0 gdhHandleRoQueryRef (gdhHandleRoQueryFn m) :=
  ⟨rfl, rfl, .seq (stmtRefines_constNat_ph hm) (.refl _)⟩

private theorem ffuncRefines_finish {B0 m : Nat} (hm : m ≤ B0) :
    FFuncRefines gdhStaticCfg B0 gdhFinishRef (gdhFinishFn m) := by
  refine ⟨rfl, rfl, ?_⟩; dsimp only [gdhFinishRef, gdhFinishFn, replaceConstNatAt, seqList]
  repeat first | exact .refl _ | exact stmtRefines_constNat_ph hm | apply StmtRefines.seq | apply StmtRefines.ifTrue

private theorem ffuncRefines_wHandle {B0 : Nat} {k1 k2 : Nat} (h1 : k1 ≤ B0) (h2 : k2 ≤ B0) :
    FFuncRefines gdhStaticCfg B0 (gdhWHandleFn kPh kPh) (gdhWHandleFn k1 k2) := by
  refine ⟨rfl, rfl, ?_⟩; dsimp only [gdhWHandleFn]
  repeat first | exact .refl _ | exact stmtRefines_constNat_ph h1 | exact stmtRefines_constNat_ph h2 | apply stmtRefines_seqList | apply List.Forall₂.cons | apply List.Forall₂.nil | apply StmtRefines.ifTrue

private def refFnFor (cfg : GdhCfg) (fnId : Nat) : Option FFunc :=
  (refProgListCfg cfg.swapUV cfg.prinFlag cfg.dhFlag cfg.opkMode)[fnId]?

private theorem effMode_cases : ∀ m : Nat,
    effMode m = 0 ∨ effMode m = 1 ∨ effMode m = 2 ∨ effMode m = 3
  | 0 => Or.inl rfl
  | 1 => Or.inr (Or.inl rfl)
  | 2 => Or.inr (Or.inr (Or.inl rfl))
  | 3 => Or.inr (Or.inr (Or.inr rfl))
  | m + 4 => Or.inr (Or.inr (Or.inr (by simp [effMode, Nat.not_lt.mpr (Nat.le_add_left 4 m)])))

private theorem refProgListCfg_boolEquiv (cfg : GdhCfg) :
    List.Forall₂ FFuncBoolEquiv refProg0List (refProgListCfg cfg.swapUV cfg.prinFlag cfg.dhFlag cfg.opkMode) := by
  refine forall₂_append (forall₂_append (forall₂_append
    (forall₂_refl ffuncBoolEquiv_refl _) (forall₂_refl ffuncBoolEquiv_refl _)) ?_)
    (forall₂_refl ffuncBoolEquiv_refl _)
  dsimp only [gdhTailRefListCfg, gdhTailFnsRaw, List.set]
  repeat first
    | exact List.Forall₂.nil
    | (apply List.Forall₂.cons; first
        | exact ffuncBoolEquiv_refl _
        | exact ffuncBoolEquiv_initPrin _ _
        | exact ffuncBoolEquiv_genOpk _ _
        | exact ffuncBoolEquiv_initiate _ _ _
        | exact ffuncBoolEquiv_acceptFinish _
        | exact ffuncBoolEquiv_handleAccept _
        | exact ffuncBoolEquiv_init _ _)

private theorem refFnFor_boolEquiv_refProg0 (cfg : GdhCfg) {fnId : Nat} {fn0 : FFunc}
    (hRef : refFnFor cfg fnId = some fn0) :
    ∃ fnBase, refProg0List[fnId]? = some fnBase ∧ FFuncBoolEquiv fnBase fn0 :=
  forall₂_getElem?_right (refProgListCfg_boolEquiv cfg) hRef

private theorem refProgListCfg_tail (swapUV prinFlag dhFlag opkMode : Bool) {k : Nat} (hk : k < 45) :
    (refProgListCfg swapUV prinFlag dhFlag opkMode)[36 + k]? =
      (gdhTailRefListCfg swapUV prinFlag dhFlag opkMode)[k]? := by
  unfold refProgListCfg
  have hPre : ((avlFns avlBaseId).toList ++ (primSigDdhCryptoFns cryptoBaseId).toList).length = 36 := (rfl)
  have hTail : (gdhTailRefListCfg swapUV prinFlag dhFlag opkMode).length = 45 := rfl
  have h81 : (((avlFns avlBaseId).toList ++ (primSigDdhCryptoFns cryptoBaseId).toList) ++
      gdhTailRefListCfg swapUV prinFlag dhFlag opkMode).length = 81 := by
    rw [List.length_append, hPre, hTail]
  rw [List.getElem?_append_left (by rw [h81]; exact Nat.add_lt_add_left hk 36),
      List.getElem?_append_right (by rw [hPre]; exact Nat.le_add_right 36 k),
      hPre, Nat.add_sub_cancel_left]

private theorem gdhWitnessProg_refines_refFnFor (cfg : GdhCfg) (S : Setup) (b : QueryBudget) (n : Nat)
    {fnId : Nat} {fn : FFunc} (hGet : (gdhWitnessProg cfg S b)[fnId]? = some fn) :
    ∃ fn0, refFnFor cfg fnId = some fn0 ∧ FFuncRefines gdhStaticCfg (gdhBInit b n) fn0 fn := by
  have hQLe : b.q_total + 1 ≤ gdhBInit b n :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hEff : ∀ idx, effIdx idx b ≤ gdhBInit b n := fun idx => Nat.le_trans (effIdx_le idx b) hQLe
  have hSigB : activeSigBudget S b ≤ gdhBInit b n :=
    Nat.le_trans (activeSigBudget_le_qTotal S b) (Nat.le_trans (Nat.le_succ _) hQLe)
  have hOnCap : min b.q_on b.q_total ≤ gdhBInit b n :=
    Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.le_succ _) hQLe)
  have hOffCap : min b.q_ro b.q_total ≤ gdhBInit b n :=
    Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.le_succ _) hQLe)
  have h128 : 128 ≤ gdhBInit b n := Nat.le_trans (by decide : 128 ≤ 2 ^ 32) (Nat.le_max_left _ _)
  have hLt85 : fnId < 85 := by
    by_contra hGe
    have hNone : (gdhWitnessProg cfg S b)[fnId]? = none :=
      Array.getElem?_eq_none (by rw [gdhWitnessProg_size]; exact Nat.le_of_not_lt hGe)
    rw [hNone] at hGet; cases hGet
  have hSzPre : Array.size (avlFns avlBaseId ++ primSigDdhCryptoFns cryptoBaseId) = 36 := (rfl)
  have hPreLen : ((avlFns avlBaseId).toList ++ (primSigDdhCryptoFns cryptoBaseId).toList).length = 36 := (rfl)
  have h81Len : (((avlFns avlBaseId).toList ++ (primSigDdhCryptoFns cryptoBaseId).toList) ++
      gdhTailRefListCfg cfg.swapUV cfg.prinFlag cfg.dhFlag cfg.opkMode).length = 81 := by
    rw [List.length_append, hPreLen]; rfl
  by_cases h36 : fnId < 36
  · have hEq : (gdhWitnessProg cfg S b)[fnId]? = refFnFor cfg fnId := by
      rw [gdhWitnessProg_get_lt _ _ _ (Nat.lt_trans h36 (by decide))]
      have h1 : (gdhFProg cfg S b)[fnId]? = (avlFns avlBaseId ++ primSigDdhCryptoFns cryptoBaseId)[fnId]? := by
        unfold gdhFProg; exact Array.getElem?_append_left (by rw [hSzPre]; exact h36)
      have h2 : refFnFor cfg fnId = ((avlFns avlBaseId).toList ++ (primSigDdhCryptoFns cryptoBaseId).toList)[fnId]? := by
        unfold refFnFor refProgListCfg
        rw [List.getElem?_append_left (by rw [h81Len]; exact Nat.lt_trans h36 (by decide)),
            List.getElem?_append_left (by rw [hPreLen]; exact h36)]
      rw [h1, h2, ← Array.toList_append]; exact Array.getElem?_toList.symm
    rw [← hEq]; exact ⟨fn, hGet, ffuncRefines_refl fn⟩
  · by_cases h81 : fnId < 81
    · have hGe36 : 36 ≤ fnId := Nat.le_of_not_lt h36
      have hK : fnId - 36 < 45 := Nat.sub_lt_left_of_lt_add hGe36 h81
      have hSub : fnId = 36 + (fnId - 36) := (Nat.add_sub_of_le hGe36).symm
      have hGetTail : (gdhWitnessProg cfg S b)[fnId]? = (gdhTailFns cfg S b).toList[fnId - 36]? := by
        rw [gdhWitnessProg_get_lt _ _ _ h81]
        have := GdhProg.gdhFProg_getElem_tail cfg S b hK
        rw [← hSub] at this
        rw [this, Array.getElem?_toList, Array.getElem?_eq_getElem (by change fnId - 36 < 45; exact hK)]
      rw [hGetTail] at hGet
      have hTailF2 : List.Forall₂ (FFuncRefines gdhStaticCfg (gdhBInit b n))
          (gdhTailRefListCfg cfg.swapUV cfg.prinFlag cfg.dhFlag cfg.opkMode)
          (gdhTailFns cfg S b).toList := by
        dsimp only [gdhTailRefListCfg, gdhTailFns, gdhTailFnsRaw, List.set]
        repeat first
          | exact List.Forall₂.nil
          | (apply List.Forall₂.cons; first
              | exact ffuncRefines_refl _
              | exact ffuncRefines_initPrin _ (hEff _)
              | exact ffuncRefines_genSpk (hEff _)
              | exact ffuncRefines_genOpk _ (hEff _)
              | exact ffuncRefines_initiate _ _ (hEff _)
              | exact ffuncRefines_roQuery (Nat.le_trans (GdhProg.modeOffset_le _) h128)
              | exact ffuncRefines_init _ hSigB
              | exact ffuncRefines_finish (Nat.le_trans (GdhProg.effMode_le _) (Nat.le_trans (by decide : 3 ≤ 128) h128)))
      rcases forall₂_getElem?_right hTailF2 hGet with ⟨fn0, h0, hR⟩
      refine ⟨fn0, ?_, hR⟩
      unfold refFnFor; rw [hSub, refProgListCfg_tail _ _ _ _ hK]; exact h0
    · have hGe81 : 81 ≤ fnId := Nat.le_of_not_lt h81
      have hSub : fnId = 81 + (fnId - 81) := (Nat.add_sub_of_le hGe81).symm
      have hK : fnId - 81 < 4 := Nat.sub_lt_left_of_lt_add hGe81 hLt85
      have hRefWrap : ∀ k, refFnFor cfg (81 + k) = [guardRespFn, gdhWInitFn, gdhWHandleFn kPh kPh, gdhWFinishFn][k]? := fun k => by
        unfold refFnFor refProgListCfg
        rw [List.getElem?_append_right (by rw [h81Len]; exact Nat.le_add_right 81 k), h81Len, Nat.add_sub_cancel_left]
      match hJ : fnId - 81 with
      | 0 => have hI : fnId = idGdhGuardResp := (by rw [hSub, hJ]; rfl); subst hI; rw [gdhWitnessProg_get_guardResp cfg S b] at hGet; cases hGet; exact ⟨guardRespFn, hRefWrap 0, ffuncRefines_refl _⟩
      | 1 => have hI : fnId = idGdhWInit := (by rw [hSub, hJ]; rfl); subst hI; rw [gdhWitnessProg_get_wInit cfg S b] at hGet; cases hGet; exact ⟨gdhWInitFn, hRefWrap 1, ffuncRefines_refl _⟩
      | 2 => have hI : fnId = idGdhWHandle := (by rw [hSub, hJ]; rfl); subst hI; rw [gdhWitnessProg_get_wHandle cfg S b] at hGet; cases hGet; exact ⟨gdhWHandleFn kPh kPh, hRefWrap 2, ffuncRefines_wHandle hOnCap hOffCap⟩
      | 3 => have hI : fnId = idGdhWFinish := (by rw [hSub, hJ]; rfl); subst hI; rw [gdhWitnessProg_get_wFinish cfg S b] at hGet; cases hGet; exact ⟨gdhWFinishFn, hRefWrap 3, ffuncRefines_refl _⟩
      | _ + 4 => rw [hJ] at hK; exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 4 _) hK)

private theorem refFnFor_ok (cfg : GdhCfg) {fnId : Nat} {fn0 : FFunc}
    (hRef : refFnFor cfg fnId = some fn0) :
    (gdhStaticCfg.isGenericFnId fnId = true → checkGenericFn gdhStaticCfg fnId fn0 = true) ∧
    (allowedGdhFn fnId = true → noOracleStmtB fn0.body = true → stmtCallsInB allowedGdhFn fn0.body = true) := by
  rcases refFnFor_boolEquiv_refProg0 cfg hRef with ⟨fnBase, hBase, hAr, hLoc, hBE⟩
  have hNC := hBE.noOracle_calls allowedGdhFn
  refine ⟨fun hG => ?_, fun hA hN => ?_⟩
  · have hChk := checkListAux_sound gdhStaticCfg 0 refProg0List fnId fnBase refProg0_static_ok hBase (by simpa using hG)
    rw [Nat.zero_add] at hChk
    dsimp only [checkGenericFn, StaticSafety.initAState] at hChk ⊢
    rw [← hAr, ← hLoc, ← hBE.staticSafety_step gdhStaticCfg (gdhStaticCfg.effFnStaticDepth fnId)]
    exact hChk
  · rw [← hNC.2]
    exact checkAllowedList_sound allowedGdhFn 0 refProg0List fnId fnBase refProg0_allowed_ok hBase (by simpa using hA) (hNC.1.trans hN)

private theorem evalFStmt_gdh_cap0_eq_unb (cfg : GdhCfg) (S : Setup) (b : QueryBudget) (n : Nat)
    (fuel : Nat) (s : FStmt) (env : FEnv)
    (hNo : noOracleStmtB s = true) (hAl : stmtCallsInB allowedGdhFn s = true) :
    evalFStmt (restrictSigDdhHandler gdhLinearHandlerCap0) (gdhWitnessProg cfg S b) fuel s env =
    evalFStmt (restrictSigDdhHandler gdhLinearHandlerUnb) (gdhWitnessProg cfg S b) fuel s env := by
  refine evalFStmt_oracle_swap allowedGdhFn ?_ ?_ fuel s env hNo hAl
  · intro fnId fn hAllow hGet hN
    rcases gdhWitnessProg_refines_refFnFor cfg S b n hGet with ⟨fn0, hRef, hR⟩
    have hP := stmtRefines_pres_noOracle allowedGdhFn hR.2.2
    rw [hP.1] at hN
    rw [hP.2]
    exact (refFnFor_ok cfg hRef).2 hAllow hN
  · intro fnId fn fuel' argVals hAllow hGet hN hAr
    rcases gdhWitnessProg_refines_refFnFor cfg S b n hGet with ⟨fn0, hRef, hR⟩
    have hP := stmtRefines_pres_noOracle allowedGdhFn hR.2.2
    rw [hP.1] at hN
    have hIdx : (5 ≤ fnId ∧ fnId ≤ 18) ∨ fnId = 33 ∨ fnId = 35 := by
      by_cases hSp : (5 ≤ fnId ∧ fnId ≤ 18) ∨ fnId = 33 ∨ fnId = 35
      · exact hSp
      · exfalso
        rcases refFnFor_boolEquiv_refProg0 cfg hRef with ⟨fnBase, hBase, _, _, hBE⟩
        have hNoBase := checkNonLeafNoOracle_sound 0 refProg0List fnId fnBase refProg0_nonLeaf_noOracle hBase (by simpa using hAllow) (by simpa using hSp)
        exact Bool.noConfusion (((hBE.noOracle_calls allowedGdhFn).1.symm.trans hNoBase).symm.trans hN)
    have hInst := gdhWitnessProg_primSigDdhInstalled cfg S b
    rcases hIdx with ⟨h5, h18⟩ | rfl | rfl
    · exact SameTree.eq_of_optRel_eq (evalFStmt_primCryptoFn_sameTree (R := fun _ c0 c1 => c0 = c1) hInst h5 h18 hGet hAr
        fun q _ _ cPre _ => sigDdhOracleOk_mono
          (fun _ _ hEq _ _ => congrArg (fun u => cPre + (u + { steps := 3 })) hEq)
          (sigDdhOracleOk_cap0_unb (.inl q) _ _ (Nat.le_refl _) (Nat.le_refl _)))
    · have hFn : fn = sigSignOracleFn := by
        have hG1 := primSigDdhInstalled_lookup hInst (i := 28) (by decide)
        dsimp only [cryptoBaseId] at hG1; rw [hGet] at hG1; exact Option.some.inj hG1
      subst hFn
      rcases argVals with _ | ⟨v0, _ | _⟩ <;> cases hAr
      exact SameTree.eq_of_optRel_eq (evalFStmt_sigSignOracle_sameTree (R := fun _ c0 c1 => c0 = c1) v0 fun msg cPre _ _ =>
        sigDdhOracleOk_mono (fun _ _ hEq _ _ => congrArg (fun u => cPre + (u + { steps := 3 })) hEq)
          (sigDdhOracleOk_cap0_unb (.inr (.inl (.sign msg))) _ _ (Nat.le_refl _) (Nat.le_refl _)))
    · have hFn : fn = guardDdhOracleFn := by
        have hG1 := primSigDdhInstalled_lookup hInst (i := 30) (by decide)
        dsimp only [cryptoBaseId] at hG1; rw [hGet] at hG1; exact Option.some.inj hG1
      subst hFn
      rcases argVals with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩ <;> cases hAr
      exact SameTree.eq_of_optRel_eq (evalFStmt_guardDdhOracle_sameTree (R := fun _ c0 c1 => c0 = c1) v0 v1 v2 (fun _ _ => rfl)
        fun x y z cPre _ _ _ _ _ _ _ =>
          sigDdhOracleOk_mono (fun _ _ hEq _ => congrArg (fun u => cPre + (u + { steps := 3 })) hEq)
            (sigDdhOracleOk_cap0_unb (.inr (.inr (x, y, z))) _ _ (Nat.le_refl _) (Nat.le_refl _)))

private theorem oracleTransferOk_gdh (n : Nat) :
    OracleTransferOk gdhStaticCfg (shcrMaxB n) 0 0 0
      (restrictSigDdhHandler gdhLinearHandlerCap0)
      (restrictSigDdhHandler (gdhLinearHandlerCap1 (shcrQMax n) (shcrAMax n))) := by
  intro qs rs rq retReg qV qCap aCap B H hRet hB hqV hqC haC
  have hQMax : gdhStaticCfg.oracleQMax (shcrMaxB n) = shcrQMax n := rfl
  have hAMax : gdhStaticCfg.oracleAMax (shcrMaxB n) = shcrAMax n := by
    change 45 * (shcrMaxB n + 1) + 131392 = 45 * (shcrMaxB n + 1) + 320 + 2 ^ 17
    rw [show (131392 : Nat) = 320 + 2 ^ 17 from Nat.eq_of_beq_eq_true rfl, ← Nat.add_assoc]
  rw [hQMax] at hqC; rw [hAMax] at haC
  refine ⟨?_, ?_⟩
  · have hEq : gdhLinearHandlerCap1 (shcrQMax n) (shcrAMax n) qs rs qV qCap aCap =
        gdhLinearHandlerCap0 qs rs qV qCap aCap := by
      simp [gdhLinearHandlerCap1, hqC, haC]
    have hId : Option.map (fun vc : FVal × FCost => (vc.1, addQCost 0 0 0 vc.2)) = id := by
      funext x; rcases x with _ | ⟨v, c0⟩
      · rfl
      · simp only [Option.map_some, id_eq]; cases c0; simp [addQCost]
    simp only [restrictSigDdhHandler, hEq, hId, id_map]
  · intro ansVal c hMem
    have hB19 : 19 ≤ B :=
      Nat.le_trans (by decide : 19 ≤ 2 ^ 32)
        (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_left _ _)) hB)
    have hM16 : 16384 ≤ shcrMaxB n := Nat.le_max_left _ _
    dsimp only [gdhStaticCfg] at hRet
    split at hRet
    · rename_i hSch
      cases hPay : rq.payTagMax with
      | none => rw [hPay] at hRet; cases hRet
      | some k =>
        rw [hPay] at hRet
        by_cases hk13 : Nat.ble k 13 = true
        · simp only [hk13, ↓reduceIte, Option.some.injEq] at hRet; subst hRet
          have hkLe : k ≤ 13 := Nat.ble_eq.mp hk13
          rcases hqV.payTagMaxOk k hPay with ⟨t1, t2, p2, hqEq, ht2Le⟩
          have hSch' := Bool.and_eq_true _ _ |>.mp hSch
          have hQS : qs = primSigDdhQuerySchema := wireSchemaEqb_eq _ _ hSch'.1
          have hAS : rs = primSigDdhRespSchema := wireSchemaEqb_eq _ _ hSch'.2
          subst hQS; subst hAS
          simp only [restrictSigDdhHandler, gdhLinearHandlerCap0, hSch, ↓reduceIte] at hMem
          cases hFQ : fvalToPrimSigDdhQuery qV with
          | none => rw [hFQ] at hMem; simp at hMem
          | some q =>
            rw [hFQ] at hMem
            by_cases hCap : sigDdhQueryCap q ≤ qCap ∧ sigDdhAnsCap q ≤ aCap
            · simp only [hCap, and_self, ↓reduceIte] at hMem
              have hStep : ∀ (q0 : SigDdhW.Domain),
                  some (ansVal, c) ∈ support (simulateQ (restrictAnsAt sigDdhAnsBudget)
                    (OracleComp.queryBind (.inr q0) fun a =>
                      pure (some (primSigDdhRespToFVal q0 a, gdhLinearCost qCap aCap)))) →
                  ∃ a : SigDdhW.Range q0, ShortAnsAt SigDdhW sigDdhAnsBudget q0 a ∧
                    ansVal = primSigDdhRespToFVal q0 a := by
                intro q0 hm
                rw [simulateQ_restrictAnsAt_queryBind_inr] at hm
                simp only [simulateQ_pure, support] at hm
                cases hm with
                | liftBind a hE =>
                  cases hE
                  exact ⟨a.1, a.2, rfl⟩
              apply valRegOk_ofKind
              rcases q with pq | (sq | dq)
              · rcases hStep (.inl pq) hMem with ⟨a, ha, hAeq⟩
                have hShort : ShortAnsAt primSpec primAnsBudget pq a := (shortAns_sigDdh_prim_iff pq a).mp ha
                have hTagLe : primQueryTag pq ≤ 13 := by
                  have hQE := fvalToPrimSigDdhQuery_eq hFQ
                  rw [hqEq] at hQE
                  simp only [primSigDdhQueryToFVal, primQueryToFVal, FVal.tagged.injEq] at hQE
                  rcases hQE with ⟨_, h2, _⟩
                  rw [← h2]; exact Nat.le_trans ht2Le hkLe
                rw [hAeq]
                refine ⟨0, _, Nat.zero_le _, rfl, primQueryTag pq, _, Nat.le_trans hTagLe (Nat.le_trans (by decide) hB19), rfl,
                        primQueryPayToFVal pq, primAnsToFVal pq a, rfl,
                        fvalNatOnly_primQueryPay (Nat.le_trans (by decide : 1 ≤ 19) hB19) pq,
                        fvalSmall_of_shortAns_prim (Nat.le_trans (by decide : 1 ≤ 19) hB19) hM16 pq
                          (isFixedAnsPrimSC_of_tag_le_13 pq hTagLe) a hShort⟩
              · rcases hStep (.inr (.inl sq)) hMem with ⟨a, ha, hAeq⟩
                have hLen : a.length ≤ 2 ^ 14 := shortAns_sigDdh_sig_len ha
                rw [hAeq]
                refine ⟨1, _, Nat.le_trans (by decide) hB19, rfl, 0, _, Nat.zero_le _, rfl,
                        sigQueryToFVal sq, .bytes a, rfl, ?_, Nat.le_trans hLen hM16⟩
                cases sq; trivial
              · rcases hStep (.inr (.inr dq)) hMem with ⟨a, _, hAeq⟩
                rw [hAeq]
                exact ⟨1, _, Nat.le_trans (by decide) hB19, rfl, 1, _, Nat.le_trans (by decide) hB19, rfl,
                       ddhQueryToFVal dq, .bool a, rfl, ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩, trivial⟩
            · simp only [hCap, ↓reduceIte] at hMem; simp at hMem
        · simp only [hk13, Bool.false_eq_true, ↓reduceIte] at hRet; cases hRet
    · cases hRet

private theorem leafFnOk_gdh {w : Nat} (cfg : GdhCfg) (S : Setup) (b : QueryBudget) (n : Nat) :
    LeafFnOk gdhStaticCfg w (shcrMaxB n) 0 0 0
      (restrictSigDdhHandler gdhLinearHandlerCap0)
      (restrictSigDdhHandler (gdhLinearHandlerCap1 (shcrQMax n) (shcrAMax n)))
      (gdhWitnessProg cfg S b) := by
  intro fnId fuel cd B H S_lim fn argVals hLeaf hGet hAr hB hArgs hCD hFit hNN _
  have hB1 : 1 ≤ B :=
    Nat.le_trans (by decide : 1 ≤ 2 ^ 32)
      (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_left _ _)) hB)
  have hAvl := gdhWitnessProg_hasAvlFns cfg S b
  dsimp only [gdhStaticCfg] at hLeaf
  simp only [Bool.or_eq_true, Nat.beq_eq] at hLeaf
  rcases hLeaf with rfl | rfl
  · have h3 : (gdhWitnessProg cfg S b)[3]? = some avlGetFn := hAvl.get_get
    rw [h3] at hGet; cases hGet
    rcases argVals with _ | ⟨vT, _ | ⟨vK, _ | _⟩⟩ <;> simp [avlGetFn] at hAr
    have hT : AvlValOk B (shcrMaxB n) H vT := (hArgs 0 (Nat.zero_lt_succ _)).kindOk
    have hK : ∃ k, vK = .bytes k := (hArgs 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))).isBytesOk rfl
    have hFit0 : B < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_right B _) (Nat.lt_of_le_of_lt (Nat.le_add_right _ 6) hFit)
    have hL := leaf_avlGet_ok (s := 0) (b := 0) (h := 0)
      (oh1 := restrictSigDdhHandler (gdhLinearHandlerCap1 (shcrQMax n) (shcrAMax n)))
      (cd := cd) hAvl hB1 hFit0 hT hK hNN
    refine ⟨hL.1, hL.2.1, fun e' c0 hm => ?_⟩
    exact valRegOk_defSmall (fvalSmall_mono (Nat.le_add_right B _) (Nat.le_refl _) _ (hL.2.2 e' c0 hm))
  · have h4 : (gdhWitnessProg cfg S b)[4]? = some (avlInsertFn avlBaseId) := hAvl.get_insert
    rw [h4] at hGet; cases hGet
    rcases argVals with _ | ⟨vT, _ | ⟨vK, _ | ⟨vV, _ | _⟩⟩⟩ <;> simp [avlInsertFn] at hAr
    have hT : AvlValOk B (shcrMaxB n) H vT := (hArgs 0 (Nat.zero_lt_succ _)).kindOk
    have hK : ∃ k, vK = .bytes k := (hArgs 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))).isBytesOk rfl
    have hV : FValSmall B (shcrMaxB n) vV := (hArgs 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _)))).kindOk
    have hFit6 : B + 6 < 2 ^ w := Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_add_right B _) 6) hFit
    have hCD' : H + 3 ≤ cd := by simpa [needCallDepth, gdhStaticCfg] using hCD
    have hL := leaf_avlInsert_ok (s := 0) (b := 0) (h := 0)
      (oh1 := restrictSigDdhHandler (gdhLinearHandlerCap1 (shcrQMax n) (shcrAMax n)))
      hAvl hB1 hFit6 hCD' hT hK hV hNN
    refine ⟨hL.1, hL.2.1, fun e' c0 hm => ?_⟩
    have hPost := hL.2.2 e' c0 hm
    apply valRegOk_ofKind
    have hBStep : B + 1 ≤ B + gdhStaticCfg.stepInc * c0.steps :=
      Nat.add_le_add_left (Nat.le_trans (by decide : 1 ≤ 32) (Nat.le_mul_of_pos_right 32 hPost.2)) B
    exact Computational.Proofs.WordRAMVM.FunVM.StaticSafety.avlValOk_mono hBStep (Nat.le_refl _) hPost.1

private theorem gdhProgStaticOk {w : Nat} (hw : 64 ≤ w) (cfg : GdhCfg) (S : Setup)
    (b : QueryBudget) (n : Nat) (hQ : Fits w (b.q_total + 1)) :
    ProgStaticOk gdhStaticCfg w (gdhBInit b n) (shcrMaxB n) 0 0 0
      (restrictSigDdhHandler gdhLinearHandlerCap0)
      (restrictSigDdhHandler (gdhLinearHandlerCap1 (shcrQMax n) (shcrAMax n)))
      (gdhWitnessProg cfg S b) := by
  refine
    { wf := gdhWitnessProg_wf hw cfg S b hQ
    , rangeNE := fun q => ⟨(primSigDdhSpec_shortAnsAt_nonempty q).choose, (primSigDdhSpec_shortAnsAt_nonempty q).choose_spec⟩
    , minM := Nat.le_trans (by decide : 64 ≤ 16384) (Nat.le_max_left _ _)
    , minB0 := ?_
    , avlInstalled := fun _ => gdhWitnessProg_hasAvlFns cfg S b
    , oracleOk := oracleTransferOk_gdh n
    , genericOk := fun fnId fn hGet hGen => by
        rcases gdhWitnessProg_refines_refFnFor cfg S b n hGet with ⟨fn0, hRef, hR⟩
        exact ⟨fn0, hR, (refFnFor_ok cfg hRef).1 hGen⟩
    , leafOk := leafFnOk_gdh cfg S b n }
  dsimp only [StaticCfg.minB0, gdhStaticCfg]
  refine Nat.max_le.mpr
    ⟨Nat.max_le.mpr
      ⟨Nat.le_trans (by decide : 255 ≤ 2 ^ 32) (Nat.le_max_left _ _),
       Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (by decide : 19 ≤ 2 ^ 32) (Nat.le_max_left _ _)⟩⟩,
     Nat.max_le.mpr ⟨?_, ?_⟩⟩
  · have h1 : shcrMaxB n + 1 ≤ shcrAMax n := by
      unfold shcrAMax shcrQMax
      exact Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 45))
        (Nat.le_trans (Nat.le_add_right _ 320) (Nat.le_add_right _ _))
    exact Nat.le_trans h1 (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  · rw [show (131392 : Nat) = 320 + 2 ^ 17 from Nat.eq_of_beq_eq_true rfl, ← Nat.add_assoc]
    exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)

-- ============================================================================
-- Section 5: Verified Static Step-Bound Checker (Online `gdhHandle` & `gdhFinish`)
-- ============================================================================

private structure StepPoly where
  aM   : Nat := 0
  aB   : Nat := 0
  aOn2 : Nat := 0
  aOn  : Nat := 0
  aOff : Nat := 0
  aC   : Nat := 0

private def StepPoly.eval (p : StepPoly) (mOn mOff M : Nat) : Nat :=
  p.aM * (mOn * M) + p.aB * M + p.aOn2 * (mOn * mOn) + p.aOn * mOn + p.aOff * mOff + p.aC

private def StepPoly.const (c : Nat) : StepPoly := { aC := c }

private def StepPoly.add (p q : StepPoly) : StepPoly :=
  { aM := p.aM + q.aM, aB := p.aB + q.aB, aOn2 := p.aOn2 + q.aOn2
  , aOn := p.aOn + q.aOn, aOff := p.aOff + q.aOff, aC := p.aC + q.aC }

private def StepPoly.max (p q : StepPoly) : StepPoly :=
  { aM := if Nat.ble p.aM q.aM then q.aM else p.aM
  , aB := if Nat.ble p.aB q.aB then q.aB else p.aB
  , aOn2 := if Nat.ble p.aOn2 q.aOn2 then q.aOn2 else p.aOn2
  , aOn := if Nat.ble p.aOn q.aOn then q.aOn else p.aOn
  , aOff := if Nat.ble p.aOff q.aOff then q.aOff else p.aOff
  , aC := if Nat.ble p.aC q.aC then q.aC else p.aC }

private def StepPoly.le (p q : StepPoly) : Bool :=
  Nat.ble p.aM q.aM && Nat.ble p.aB q.aB && Nat.ble p.aOn2 q.aOn2 &&
  Nat.ble p.aOn q.aOn && Nat.ble p.aOff q.aOff && Nat.ble p.aC q.aC

private def StepPoly.mulOn? (p : StepPoly) : Option StepPoly :=
  if Nat.beq p.aM 0 && Nat.beq p.aOn2 0 && Nat.beq p.aOff 0 then
    some { aM := p.aB, aOn2 := p.aOn, aOn := p.aC }
  else none

private def StepPoly.mulOff? (p : StepPoly) : Option StepPoly :=
  if Nat.beq p.aM 0 && Nat.beq p.aB 0 && Nat.beq p.aOn2 0 && Nat.beq p.aOn 0 && Nat.beq p.aOff 0 then
    some { aOff := p.aC }
  else none

private def StepPoly.mulFg? (p : StepPoly) : Option StepPoly :=
  if Nat.beq p.aM 0 && Nat.beq p.aB 0 && Nat.beq p.aOn2 0 && Nat.beq p.aOn 0 && Nat.beq p.aOff 0 then
    some { aOn := p.aC, aOff := p.aC }
  else none

private def isVmOnListField (i : Nat) : Bool :=
  (Nat.ble 1 i && Nat.ble i 8) || Nat.beq i 10 || Nat.beq i 12

private def isVmScalarField (i : Nat) : Bool :=
  Nat.beq i 0 || Nat.beq i 14 || Nat.beq i 15

private def gdhVmLayout : VmLayout :=
  { nFields := 16
    avlIdx := 9
    isOnField := isVmOnListField
    isFgField := fun i => Nat.beq i 11
    isOffField := fun i => Nat.beq i 13
    isScalarField := isVmScalarField
    usePre := false
    mutPreMin := 16
    isKeepPre := fun _ => false }

private theorem gdhVmLayout_wf : VmLayoutWf gdhVmLayout :=
  { on_lt := fun i hi => by
      simp only [gdhVmLayout, isVmOnListField, Bool.or_eq_true, Bool.and_eq_true,
        Nat.ble_eq, Nat.beq_eq] at hi
      rcases hi with (⟨_, h8⟩ | rfl) | rfl
      · exact ⟨Nat.lt_of_le_of_lt h8 (by decide), Nat.ne_of_lt (Nat.lt_of_le_of_lt h8 (by decide))⟩
      · exact ⟨by decide, by decide⟩
      · exact ⟨by decide, by decide⟩
    fg_lt := fun i hi => by
      have h11 : i = 11 := Nat.beq_eq.mp hi; subst h11; exact ⟨by decide, by decide⟩
    off_lt := fun i hi => by
      have h13 : i = 13 := Nat.beq_eq.mp hi; subst h13; exact ⟨by decide, by decide⟩
    scalar_disj := fun i hi => by
      simp only [gdhVmLayout, isVmScalarField, Bool.or_eq_true, Nat.beq_eq] at hi
      rcases hi with (rfl | rfl) | rfl <;> exact ⟨by decide, by decide, rfl, rfl, rfl⟩
    on_345 := ⟨rfl, rfl, rfl⟩
    on_fg_disj := fun i hi => by
      simp only [gdhVmLayout, isVmOnListField, Bool.or_eq_true, Bool.and_eq_true,
        Nat.ble_eq, Nat.beq_eq] at hi
      rcases hi with (⟨_, h8⟩ | rfl) | rfl
      · exact ⟨beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (Nat.lt_of_le_of_lt h8 (by decide))),
          beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (Nat.lt_of_le_of_lt h8 (by decide)))⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    fg_off_disj := fun i hi => by
      have h11 : i = 11 := Nat.beq_eq.mp hi; subst h11; rfl
    keepPre_sub := fun _ h => by cases h
    keepPre_345 := fun h => by cases h }

private def stepPolyMulLoop (k : AbsKind) (bodyP : StepPoly) : Option StepPoly :=
  match k with
  | .nilList => some (StepPoly.const 1)
  | .onList =>
    match bodyP.mulOn? with
    | some p => some (p.add (StepPoly.const 1))
    | none => none
  | .offList =>
    match bodyP.mulOff? with
    | some p => some (p.add (StepPoly.const 1))
    | none => none
  | .fgList =>
    match bodyP.mulFg? with
    | some p => some (p.add (StepPoly.const 1))
    | none => none
  | _ => none

private def stepPolyCostAlg : CostAlg StepPoly :=
  { zero := {}, ofSt := StepPoly.const, add := StepPoly.add, max := StepPoly.max
  , xorMCost? := some { aB := 1, aC := 1 }, mulLoop := stepPolyMulLoop }

private def fnArgS (fid i : Nat) : AbsKind :=
  if Nat.blt fid 53 then
    if Nat.blt fid 36 then
      if Nat.beq fid 10 || Nat.beq fid 11 then (if Nat.beq i 1 then .plus1 else .small)
      else if Nat.beq fid 33 then (if Nat.beq i 0 then .plus1 else .small) else .small
    else if Nat.ble fid 44 || (Nat.ble 47 fid && Nat.ble fid 51) then (if Nat.beq i 0 then .onList else .small) else .small
  else if Nat.blt fid 65 then
    if Nat.beq fid 53 || Nat.beq fid 61 then (if Nat.beq i 0 then .onList else .small)
    else if Nat.beq fid 54 then (if Nat.ble i 3 then .onList else .small)
    else if Nat.beq fid 55 then (if Nat.ble i 1 then .onList else .small)
    else if Nat.beq fid 59 then (if Nat.beq i 5 then .fgList else .small)
    else if Nat.beq fid 62 then (if Nat.beq i 2 then .offList else .small)
    else if Nat.beq fid 63 then (if Nat.ble 2 i && Nat.ble i 4 then .onList else .small)
    else if Nat.beq fid 64 then (if Nat.beq i 2 || Nat.beq i 3 then .onList else .small) else .small
  else if Nat.ble fid 77 || Nat.beq fid 80 then (if Nat.beq i 0 then .vmFull else .small) else .small

private def fnRetS (fid : Nat) : AbsKind :=
  if Nat.blt fid 49 then (if Nat.beq fid 24 || Nat.beq fid 25 then .plus1 else if Nat.beq fid 44 then .onList else .small)
  else if Nat.blt fid 65 then (if Nat.ble fid 51 || Nat.beq fid 61 then .onList else .small)
  else if Nat.ble fid 77 then .pairVm else .small

private def isOnlineCheckedFn (fid : Nat) : Bool :=
  if Nat.blt fid 53 then
    if Nat.blt fid 36 then Nat.beq fid 24 || Nat.beq fid 25 || (Nat.ble 29 fid && Nat.ble fid 32) else Nat.ble fid 51
  else if Nat.ble fid 74 then true else Nat.beq fid 76 || Nat.beq fid 77 || Nat.beq fid 80

private def isOracleLeafFn (fid : Nat) : Bool :=
  (Nat.ble 5 fid && Nat.ble fid 18) || Nat.beq fid 33 || Nat.beq fid 35

private def gdhHandleOnlineBody : FStmt :=
  match gdhHandleFn.body with | .seq _ (.seq _ (.seq _ (.seq _ (.ifTrue _ _ sE)))) => sE | _ => .skip

/-- Balanced binary-search step-polynomial table (at most 6 `Nat.blt` comparisons per lookup). -/
private def fnCostS (fid : Nat) : StepPoly :=
  if Nat.blt fid 48 then
    if Nat.blt fid 29 then
      if Nat.blt fid 15 then
        if Nat.blt fid 10 then
          if Nat.blt fid 5 then {} else if Nat.beq fid 5 then { aB := 24, aC := 87500 } else { aB := 12, aC := 87500 }
        else if Nat.blt fid 12 then { aB := 36, aC := 87550 }
        else if Nat.beq fid 12 then { aB := 12, aC := 87500 } else { aB := 24, aC := 87500 }
      else if Nat.blt fid 19 then if Nat.beq fid 16 then { aB := 24, aC := 87500 } else { aB := 12, aC := 87500 }
      else if Nat.beq fid 24 || Nat.beq fid 25 then { aC := 3 } else {}
    else if Nat.blt fid 40 then
      if Nat.blt fid 34 then
        if Nat.beq fid 29 then { aB := 24, aC := 175007 } else if Nat.beq fid 30 then { aC := 105 }
        else if Nat.beq fid 31 then { aB := 12, aC := 87568 } else if Nat.beq fid 32 then { aB := 72, aC := 175124 }
        else { aB := 12, aC := 87500 }
      else if Nat.blt fid 37 then if Nat.beq fid 35 then { aC := 1250 } else if Nat.beq fid 36 then { aOn := 11, aC := 6 } else {}
      else if Nat.beq fid 37 then { aOn := 14, aC := 6 } else if Nat.beq fid 38 then { aOn := 14, aC := 5 } else { aOn := 17, aC := 5 }
    else if Nat.blt fid 44 then
      if Nat.beq fid 40 then { aOn := 8, aC := 6 } else if Nat.beq fid 41 then { aM := 24, aOn := 175018, aC := 6 }
      else { aM := 24, aOn := 175018, aC := 5 }
    else if Nat.beq fid 44 then { aOn := 6, aC := 6 } else if Nat.beq fid 45 then { aC := 22 }
    else if Nat.beq fid 46 then { aB := 96, aC := 700076 } else { aM := 96, aOn := 700086, aC := 6 }
  else if Nat.blt fid 65 then
    if Nat.blt fid 56 then
      if Nat.blt fid 52 then
        if Nat.beq fid 48 then { aOn := 33, aC := 6 } else if Nat.beq fid 49 then { aOn := 17, aC := 14 }
        else if Nat.beq fid 50 then { aOn := 23, aC := 14 } else { aOn := 43, aC := 14 }
      else if Nat.beq fid 52 then {} else if Nat.beq fid 53 then { aOn := 9, aC := 7 }
      else if Nat.beq fid 54 then { aM := 72, aB := 36, aOn := 525081, aC := 262597 }
      else { aM := 12, aB := 12, aOn := 87521, aC := 87528 }
    else if Nat.blt fid 61 then
      if Nat.beq fid 56 then { aB := 36, aC := 175021 } else if Nat.beq fid 57 then { aC := 1269 }
      else if Nat.beq fid 58 then { aC := 5113 } else if Nat.beq fid 59 then { aOn := 5128, aOff := 5128, aC := 7 } else { aC := 9 }
    else if Nat.beq fid 61 then { aM := 12, aOn := 87520, aC := 14 } else if Nat.beq fid 62 then { aOff := 1261, aC := 7 }
    else if Nat.beq fid 63 then { aM := 36, aOn2 := 18, aOn := 176300, aC := 7 }
    else { aM := 24, aOn2 := 11, aOn := 88792, aC := 7 }
  else if Nat.blt fid 73 then
    if Nat.blt fid 69 then
      if Nat.beq fid 65 then { aB := 12, aOn := 8, aC := 87582 } else if Nat.beq fid 66 then { aOn := 25, aC := 43 }
      else if Nat.beq fid 67 then { aB := 96, aOn := 19, aC := 350458 } else { aB := 12, aOn := 14, aC := 87580 }
    else if Nat.beq fid 69 then { aM := 108, aB := 156, aOn := 792735, aOff := 5128, aC := 787992 }
    else if Nat.beq fid 70 then { aM := 204, aB := 300, aOn := 1492875, aOff := 5128, aC := 1400904 }
    else if Nat.beq fid 71 then { aM := 96, aB := 144, aOn := 705237, aOff := 5128, aC := 700470 }
    else { aM := 120, aB := 264, aOn := 880328, aOff := 5128, aC := 1225740 }
  else if Nat.beq fid 73 then { aOn := 109, aC := 67 } else if Nat.beq fid 74 then { aOn := 109, aC := 58 }
  else if Nat.beq fid 76 then { aB := 24, aC := 175020 } else if Nat.beq fid 77 then { aOn := 11, aC := 22 }
  else if Nat.beq fid 80 then { aM := 72, aOn2 := 29, aOn := 352612, aOff := 1261, aC := 144 } else {}

private def gdhCallLookup (fid : Nat) (argKs : List AbsKind) : Option (StepPoly × AbsKind) :=
  if (isOracleLeafFn fid || isOnlineCheckedFn fid) && argsLeAux fnArgS fid 0 argKs then
    some (fnCostS fid, fnRetS fid)
  else none

private noncomputable def checkFnS (fid : Nat) (fn : FFunc) : Bool :=
  match stepStmt gdhVmLayout stepPolyCostAlg false gdhCallLookup fn.body
      (initKinds fnArgS .small fid fn.arity fn.nLocals) with
  | some (p, eOut) => (getKind eOut 0).le (fnRetS fid) && p.le (fnCostS fid)
  | none => false

private theorem refProg0_step_ok : checkFnList isOnlineCheckedFn checkFnS 0 refProg0List = true := by
  unfold refProg0List refProgListCfg
  have h1 : checkFnList isOnlineCheckedFn checkFnS 0 (avlFns avlBaseId).toList = true := (rfl)
  have h2 : checkFnList isOnlineCheckedFn checkFnS 5 (primSigDdhCryptoFns cryptoBaseId).toList = true := (rfl)
  let tailL := gdhTailRefListCfg false false false false
  have hDrop : ∀ (k m : Nat) (xs : List FFunc),
      checkFnList isOnlineCheckedFn checkFnS k (xs.take m) = true →
      checkFnList isOnlineCheckedFn checkFnS (k + m) (xs.drop m) = true →
      m ≤ xs.length → checkFnList isOnlineCheckedFn checkFnS k xs = true := fun k m xs hT hD hLen => by
    rw [← List.take_append_drop m xs]
    refine checkFnList_append isOnlineCheckedFn checkFnS k _ _ hT ?_
    rwa [List.length_take, Nat.min_eq_left hLen]
  have h3a : checkFnList isOnlineCheckedFn checkFnS 36 (tailL.take 25) = true := (rfl)
  have h61 : checkFnList isOnlineCheckedFn checkFnS 61 ((tailL.drop 25).take 8) = true := (rfl)
  have h69 : checkFnList isOnlineCheckedFn checkFnS 69 ((tailL.drop 33).take 1) = true := (rfl)
  have h70 : checkFnList isOnlineCheckedFn checkFnS 70 ((tailL.drop 34).take 1) = true := (rfl)
  have h71 : checkFnList isOnlineCheckedFn checkFnS 71 ((tailL.drop 35).take 1) = true := (rfl)
  have h72 : checkFnList isOnlineCheckedFn checkFnS 72 ((tailL.drop 36).take 1) = true := (rfl)
  have h73 : checkFnList isOnlineCheckedFn checkFnS 73 (tailL.drop 37) = true := (rfl)
  have hD36 := hDrop 72 1 (tailL.drop 36) h72 (by simpa [List.drop_drop] using h73) (by decide)
  have hD35 := hDrop 71 1 (tailL.drop 35) h71 (by simpa [List.drop_drop] using hD36) (by decide)
  have hD34 := hDrop 70 1 (tailL.drop 34) h70 (by simpa [List.drop_drop] using hD35) (by decide)
  have hD33 := hDrop 69 1 (tailL.drop 33) h69 (by simpa [List.drop_drop] using hD34) (by decide)
  have hD25 := hDrop 61 8 (tailL.drop 25) h61 (by simpa [List.drop_drop] using hD33) (by decide)
  have h3 := hDrop 36 25 tailL h3a hD25 (by decide)
  have h4 : checkFnList isOnlineCheckedFn checkFnS 81 [guardRespFn, gdhWInitFn, gdhWHandleFn kPh kPh, gdhWFinishFn] = true := (rfl)
  exact checkFnList_append isOnlineCheckedFn checkFnS 0 _ _
    (checkFnList_append isOnlineCheckedFn checkFnS 0 _ _
      (checkFnList_append isOnlineCheckedFn checkFnS 0 _ _ h1 h2) h3) h4

private def gdhOnlinePoly : StepPoly :=
  { aM := 228, aB := 310, aOn := 1670000, aOff := 5500, aC := 1410000 }

private def gdhFinishPoly : StepPoly :=
  { aM := 96, aOn2 := 180, aOn := 533000, aOff := 1300, aC := 300 }

private def onlineInitSKinds : List AbsKind :=
  .vmFull :: List.replicate 28 .small

private theorem gdhHandleOnlineBody_step_ok :
    (match stepStmt gdhVmLayout stepPolyCostAlg false gdhCallLookup gdhHandleOnlineBody onlineInitSKinds with
     | some (p, _) => p.le gdhOnlinePoly
     | none => false) = true ∧
    (fnCostS 80).le gdhFinishPoly = true :=
  ⟨(rfl), (rfl)⟩

private theorem refFnFor_step_ok (cfg : GdhCfg) {fnId : Nat} {fn0 : FFunc}
    (hRef : refFnFor cfg fnId = some fn0) (hOn : isOnlineCheckedFn fnId = true) :
    checkFnS fnId fn0 = true := by
  rcases refFnFor_boolEquiv_refProg0 cfg hRef with ⟨fnBase, hBase, hAr, hLoc, hBE⟩
  have hChk := checkFnList_sound isOnlineCheckedFn checkFnS 0 refProg0List fnId fnBase refProg0_step_ok hBase (by simpa using hOn)
  rw [Nat.zero_add] at hChk
  dsimp only [checkFnS] at hChk ⊢
  rw [← hAr, ← hLoc, ← hBE.staticCost_step gdhVmLayout stepPolyCostAlg false gdhCallLookup]
  exact hChk

private theorem stepPoly_eval_zero (mOn mOff M : Nat) :
    ({} : StepPoly).eval mOn mOff M = 0 := by
  simp [StepPoly.eval]

private theorem stepPoly_eval_const (c mOn mOff M : Nat) :
    (StepPoly.const c).eval mOn mOff M = c := by
  simp [StepPoly.eval, StepPoly.const]

private theorem stepPoly_eval_add (p q : StepPoly) (mOn mOff M : Nat) :
    (p.add q).eval mOn mOff M = p.eval mOn mOff M + q.eval mOn mOff M := by
  simp only [StepPoly.eval, StepPoly.add, Nat.add_mul]; ac_rfl

private theorem stepPoly_eval_le_of_le {p q : StepPoly} (h : p.le q = true) (mOn mOff M : Nat) :
    p.eval mOn mOff M ≤ q.eval mOn mOff M := by
  simp only [StepPoly.le, Bool.and_eq_true, Nat.ble_eq] at h
  rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul_right _ h2))
    (Nat.mul_le_mul_right _ h3)) (Nat.mul_le_mul_right _ h4)) (Nat.mul_le_mul_right _ h5)) h6

private theorem nat_le_ite_ble_left (a b : Nat) : a ≤ (if Nat.ble a b then b else a) := by
  cases h : Nat.ble a b
  · exact Nat.le_refl a
  · exact Nat.ble_eq.mp h

private theorem nat_le_ite_ble_right (a b : Nat) : b ≤ (if Nat.ble a b then b else a) := by
  cases h : Nat.ble a b
  · exact Nat.le_of_lt (Nat.not_le.mp (fun hle => Bool.noConfusion ((Nat.ble_eq.mpr hle).symm.trans h)))
  · exact Nat.le_refl b

private theorem stepPoly_eval_le_max_left (p q : StepPoly) (mOn mOff M : Nat) :
    p.eval mOn mOff M ≤ (p.max q).eval mOn mOff M :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_right _ (nat_le_ite_ble_left _ _)) (Nat.mul_le_mul_right _ (nat_le_ite_ble_left _ _)))
    (Nat.mul_le_mul_right _ (nat_le_ite_ble_left _ _))) (Nat.mul_le_mul_right _ (nat_le_ite_ble_left _ _)))
    (Nat.mul_le_mul_right _ (nat_le_ite_ble_left _ _))) (nat_le_ite_ble_left _ _)

private theorem stepPoly_eval_le_max_right (p q : StepPoly) (mOn mOff M : Nat) :
    q.eval mOn mOff M ≤ (p.max q).eval mOn mOff M :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_right _ (nat_le_ite_ble_right _ _)) (Nat.mul_le_mul_right _ (nat_le_ite_ble_right _ _)))
    (Nat.mul_le_mul_right _ (nat_le_ite_ble_right _ _))) (Nat.mul_le_mul_right _ (nat_le_ite_ble_right _ _)))
    (Nat.mul_le_mul_right _ (nat_le_ite_ble_right _ _))) (nat_le_ite_ble_right _ _)

private theorem stepPoly_eval_mulOn {p q : StepPoly} (h : p.mulOn? = some q) (mOn mOff M : Nat) :
    mOn * p.eval mOn mOff M = q.eval mOn mOff M := by
  dsimp only [StepPoly.mulOn?] at h
  split at h
  · rename_i hc; cases h
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    rcases hc with ⟨⟨h1, h2⟩, h3⟩
    simp only [StepPoly.eval, h1, h2, h3, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.mul_add]
    have e1 : mOn * (p.aB * M) = p.aB * (mOn * M) := by ac_rfl
    have e2 : mOn * (p.aOn * mOn) = p.aOn * (mOn * mOn) := by ac_rfl
    have e3 : mOn * p.aC = p.aC * mOn := Nat.mul_comm _ _
    rw [e1, e2, e3]
  · cases h

private theorem stepPoly_eval_mulOff {p q : StepPoly} (h : p.mulOff? = some q) (mOn mOff M : Nat) :
    mOff * p.eval mOn mOff M = q.eval mOn mOff M := by
  dsimp only [StepPoly.mulOff?] at h
  split at h
  · rename_i hc; cases h
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    rcases hc with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    simp only [StepPoly.eval, h1, h2, h3, h4, h5, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    exact Nat.mul_comm _ _
  · cases h

private theorem stepPoly_eval_mulFg {p q : StepPoly} (h : p.mulFg? = some q) (mOn mOff M : Nat) :
    (mOff + mOn) * p.eval mOn mOff M = q.eval mOn mOff M := by
  dsimp only [StepPoly.mulFg?] at h
  split at h
  · rename_i hc; cases h
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    rcases hc with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    simp only [StepPoly.eval, h1, h2, h3, h4, h5, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.add_mul]
    rw [Nat.mul_comm mOff p.aC, Nat.mul_comm mOn p.aC, Nat.add_comm]
  · cases h

private theorem gdhLinearCost_steps_le (qCap aCap : Nat) :
    (gdhLinearCost qCap aCap).steps ≤ (2 * (qCap + aCap)) / 3 + 34 := by
  unfold gdhLinearCost
  split
  · exact Nat.zero_le _
  · exact Nat.le_refl _

private theorem div3_step_1arg {a M : Nat} (ha : a ≤ M) :
    (gdhLinearCost (9 * a + 16) (9 * a + 16 + 131072)).steps + 64 ≤ 12 * M + 87500 := by
  have h1 : (9 * a + 16) + (9 * a + 16 + 131072) ≤ 18 * M + 131104 := by
    have hE : (9 * a + 16) + (9 * a + 16 + 131072) = 18 * a + 131104 := by
      have : 9 * a + 9 * a = 18 * a := by rw [← Nat.add_mul]
      rw [← this, Nat.eq_of_beq_eq_true (rfl : Nat.beq 131104 (16 + 16 + 131072) = true)]; ac_rfl
    rw [hE]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 18 ha) _
  have h2 : 2 * ((9 * a + 16) + (9 * a + 16 + 131072)) ≤ 3 * (12 * M) + 262208 :=
    Nat.le_trans (Nat.mul_le_mul_left 2 h1) (Nat.le_of_eq (by
      rw [Nat.mul_add, ← Nat.mul_assoc, show (2 * 18 : Nat) = 3 * 12 from rfl, Nat.mul_assoc,
          Nat.eq_of_beq_eq_true (rfl : Nat.beq (2 * 131104) 262208 = true)]))
  have h3 : (2 * ((9 * a + 16) + (9 * a + 16 + 131072))) / 3 ≤ 12 * M + 87402 :=
    Nat.le_trans (Nat.div_le_div_right (c := 3) h2) (Nat.le_of_eq (by
      rw [Nat.mul_add_div (by decide : 0 < 3), Nat.eq_of_beq_eq_true (rfl : Nat.beq (262208 / 3) 87402 = true)]))
  exact Nat.le_trans (Nat.add_le_add_right (gdhLinearCost_steps_le _ _) 64)
    (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right h3 34) 64)
      (Nat.le_trans (Nat.le_of_eq (by ac_rfl : (12 * M + 87402) + 34 + 64 = 12 * M + (87402 + 34 + 64)))
        (Nat.add_le_add_left (Nat.le_of_ble_eq_true (rfl : Nat.ble (87402 + 34 + 64) 87500 = true)) _)))

private theorem div3_step_2arg {a b M : Nat} (ha : a ≤ M) (hb : b ≤ M) :
    (gdhLinearCost (9 * (a + b) + 16) (9 * (a + b) + 16 + 131072)).steps + 64 ≤ 24 * M + 87500 := by
  have hab : a + b ≤ 2 * M := by rw [Nat.two_mul]; exact Nat.add_le_add ha hb
  have h1 : (9 * (a + b) + 16) + (9 * (a + b) + 16 + 131072) ≤ 36 * M + 131104 := by
    have hE : (9 * (a + b) + 16) + (9 * (a + b) + 16 + 131072) = 18 * (a + b) + 131104 := by
      have : 9 * (a + b) + 9 * (a + b) = 18 * (a + b) := by rw [← Nat.add_mul]
      rw [← this, Nat.eq_of_beq_eq_true (rfl : Nat.beq 131104 (16 + 16 + 131072) = true)]; ac_rfl
    rw [hE]
    have hM := Nat.mul_le_mul_left 18 hab
    rw [← Nat.mul_assoc] at hM
    exact Nat.add_le_add_right hM _
  have h2 : 2 * ((9 * (a + b) + 16) + (9 * (a + b) + 16 + 131072)) ≤ 3 * (24 * M) + 262208 :=
    Nat.le_trans (Nat.mul_le_mul_left 2 h1) (Nat.le_of_eq (by
      rw [Nat.mul_add, ← Nat.mul_assoc, show (2 * 36 : Nat) = 3 * 24 from rfl, Nat.mul_assoc,
          Nat.eq_of_beq_eq_true (rfl : Nat.beq (2 * 131104) 262208 = true)]))
  have h3 : (2 * ((9 * (a + b) + 16) + (9 * (a + b) + 16 + 131072))) / 3 ≤ 24 * M + 87402 :=
    Nat.le_trans (Nat.div_le_div_right (c := 3) h2) (Nat.le_of_eq (by
      rw [Nat.mul_add_div (by decide : 0 < 3), Nat.eq_of_beq_eq_true (rfl : Nat.beq (262208 / 3) 87402 = true)]))
  exact Nat.le_trans (Nat.add_le_add_right (gdhLinearCost_steps_le _ _) 64)
    (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right h3 34) 64)
      (Nat.le_trans (Nat.le_of_eq (by ac_rfl : (24 * M + 87402) + 34 + 64 = 24 * M + (87402 + 34 + 64)))
        (Nat.add_le_add_left (Nat.le_of_ble_eq_true (rfl : Nat.ble (87402 + 34 + 64) 87500 = true)) _)))

private theorem div3_step_3arg {a b c M : Nat} (ha : a ≤ M) (hb : b ≤ M + 1) (hc : c ≤ M) :
    (gdhLinearCost (9 * (a + b + c) + 16) (9 * (a + b + c) + 16 + 131072)).steps + 100 ≤ 36 * M + 87550 := by
  have habc : a + b + c ≤ 3 * M + 1 := by
    have h3 : 3 * M + 1 = M + (M + 1) + M := by
      rw [show (3 : Nat) = 1 + 1 + 1 from rfl, Nat.add_mul, Nat.add_mul, Nat.one_mul]; ac_rfl
    rw [h3]; exact Nat.add_le_add (Nat.add_le_add ha hb) hc
  have h1 : (9 * (a + b + c) + 16) + (9 * (a + b + c) + 16 + 131072) ≤ 54 * M + 131122 := by
    have hE : (9 * (a + b + c) + 16) + (9 * (a + b + c) + 16 + 131072) = 18 * (a + b + c) + 131104 := by
      have : 9 * (a + b + c) + 9 * (a + b + c) = 18 * (a + b + c) := by rw [← Nat.add_mul]
      rw [← this, Nat.eq_of_beq_eq_true (rfl : Nat.beq 131104 (16 + 16 + 131072) = true)]; ac_rfl
    rw [hE]
    have hM := Nat.le_trans (Nat.mul_le_mul_left 18 habc) (Nat.le_of_eq (by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_one]))
    have hSum : 18 + 131104 = 131122 := Nat.eq_of_beq_eq_true (rfl : Nat.beq (18 + 131104) 131122 = true)
    exact Nat.le_trans (Nat.add_le_add_right hM 131104)
      (Nat.le_of_eq ((Nat.add_assoc (54 * M) 18 131104).trans (congrArg (54 * M + ·) hSum)))
  have h2 : 2 * ((9 * (a + b + c) + 16) + (9 * (a + b + c) + 16 + 131072)) ≤ 3 * (36 * M) + 262244 :=
    Nat.le_trans (Nat.mul_le_mul_left 2 h1) (Nat.le_of_eq (by
      rw [Nat.mul_add, ← Nat.mul_assoc, show (2 * 54 : Nat) = 3 * 36 from rfl, Nat.mul_assoc,
          Nat.eq_of_beq_eq_true (rfl : Nat.beq (2 * 131122) 262244 = true)]))
  have h3 : (2 * ((9 * (a + b + c) + 16) + (9 * (a + b + c) + 16 + 131072))) / 3 ≤ 36 * M + 87414 :=
    Nat.le_trans (Nat.div_le_div_right (c := 3) h2) (Nat.le_of_eq (by
      rw [Nat.mul_add_div (by decide : 0 < 3), Nat.eq_of_beq_eq_true (rfl : Nat.beq (262244 / 3) 87414 = true)]))
  exact Nat.le_trans (Nat.add_le_add_right (gdhLinearCost_steps_le _ _) 100)
    (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right h3 34) 100)
      (Nat.le_trans (Nat.le_of_eq (by ac_rfl : (36 * M + 87414) + 34 + 100 = 36 * M + (87414 + 34 + 100)))
        (Nat.add_le_add_left (Nat.le_of_ble_eq_true (rfl : Nat.ble (87414 + 34 + 100) 87550 = true)) _)))

private theorem div3_step_sig {a M : Nat} (ha : a ≤ M + 1) :
    (gdhLinearCost (9 * a + 3) (9 * a + 3 + 131072)).steps + 20 ≤ 12 * M + 87500 := by
  have h1 : (9 * a + 3) + (9 * a + 3 + 131072) ≤ 18 * M + 131096 := by
    have hE : (9 * a + 3) + (9 * a + 3 + 131072) = 18 * a + 131078 := by
      have : 9 * a + 9 * a = 18 * a := by rw [← Nat.add_mul]
      rw [← this, Nat.eq_of_beq_eq_true (rfl : Nat.beq 131078 (3 + 3 + 131072) = true)]; ac_rfl
    rw [hE]
    have hM := Nat.le_trans (Nat.mul_le_mul_left 18 ha) (Nat.le_of_eq (by
      rw [Nat.mul_add, Nat.mul_one]))
    have hSum : 18 + 131078 = 131096 := Nat.eq_of_beq_eq_true (rfl : Nat.beq (18 + 131078) 131096 = true)
    exact Nat.le_trans (Nat.add_le_add_right hM 131078)
      (Nat.le_of_eq ((Nat.add_assoc (18 * M) 18 131078).trans (congrArg (18 * M + ·) hSum)))
  have h2 : 2 * ((9 * a + 3) + (9 * a + 3 + 131072)) ≤ 3 * (12 * M) + 262192 :=
    Nat.le_trans (Nat.mul_le_mul_left 2 h1) (Nat.le_of_eq (by
      rw [Nat.mul_add, ← Nat.mul_assoc, show (2 * 18 : Nat) = 3 * 12 from rfl, Nat.mul_assoc,
          Nat.eq_of_beq_eq_true (rfl : Nat.beq (2 * 131096) 262192 = true)]))
  have h3 : (2 * ((9 * a + 3) + (9 * a + 3 + 131072))) / 3 ≤ 12 * M + 87397 :=
    Nat.le_trans (Nat.div_le_div_right (c := 3) h2) (Nat.le_of_eq (by
      rw [Nat.mul_add_div (by decide : 0 < 3), Nat.eq_of_beq_eq_true (rfl : Nat.beq (262192 / 3) 87397 = true)]))
  exact Nat.le_trans (Nat.add_le_add_right (gdhLinearCost_steps_le _ _) 20)
    (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right h3 34) 20)
      (Nat.le_trans (Nat.le_of_eq (by ac_rfl : (12 * M + 87397) + 34 + 20 = 12 * M + (87397 + 34 + 20)))
        (Nat.add_le_add_left (Nat.le_of_ble_eq_true (rfl : Nat.ble (87397 + 34 + 20) 87500 = true)) _)))

private theorem oracleLeaf_step_sound {mOn mOff M : Nat} (hM : 16384 ≤ M)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget) (fuel : Nat)
    {fid : Nat} {fn : FFunc} {argVals : List FVal} {e' : FEnv} {c : FCost}
    (hLeaf : isOracleLeafFn fid = true)
    (hGet : (gdhWitnessProg cfg S b)[fid]? = some fn)
    (hAr : argVals.length = fn.arity)
    (hArgs : ∀ i (hi : i < argVals.length), AbsKindOk gdhVmLayout mOn mOff M (fnArgS fid i) argVals[i])
    (hSup : some (e', c) ∈ support (evalFStmt (restrictSigDdhHandler gdhLinearHandlerCap0)
      (gdhWitnessProg cfg S b) fuel fn.body (mkCalleeEnv argVals))) :
    AbsKindOk gdhVmLayout mOn mOff M (fnRetS fid) (e' 0) ∧ c.steps ≤ (fnCostS fid).eval mOn mOff M := by
  have hInst := gdhWitnessProg_primSigDdhInstalled cfg S b
  simp only [isOracleLeafFn, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hLeaf
  have hRetSmall : fnRetS fid = .small := by
    unfold fnRetS; rcases hLeaf with (⟨_, h18⟩ | rfl) | rfl
    · have hLt49 : Nat.blt fid 49 = true := Nat.blt_eq.mpr (Nat.lt_of_le_of_lt h18 (by decide))
      have hNe : ∀ k, 18 < k → Nat.beq fid k = false := fun k hk => by
        cases h : Nat.beq fid k
        · rfl
        · exact absurd (Nat.beq_eq.mp h ▸ h18) (Nat.not_le.mpr hk)
      simp [hLt49, hNe 24 (by decide), hNe 25 (by decide), hNe 44 (by decide)]
    · rfl
    · rfl
  rw [hRetSmall]
  have hEvalLe : ∀ {k cB cC : Nat} {p : StepPoly}, k ≤ cB * M + cC → p.aB = cB → p.aC = cC → k ≤ p.eval mOn mOff M :=
    fun hk haB haC => Nat.le_trans hk (by
      dsimp only [StepPoly.eval]; rw [haB, haC]
      exact Nat.add_le_add
        (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
        (Nat.le_refl _))
  rcases hLeaf with (⟨h5, h18⟩ | rfl) | rfl
  · refine SameTree.support_of_diag
      (evalFStmt_primCryptoFn_sameTree (R := fun v c0 _ =>
          AbsKindOk gdhVmLayout mOn mOff M .small v ∧ c0.steps ≤ (fnCostS fid).eval mOn mOff M)
        hInst h5 h18 hGet hAr fun q hQT hQA cPre hStPre =>
        sigDdhOracleOk_mono (fun _ _ hEq a hSh => by
            have hTagLe : primQueryTag q ≤ 13 := by rw [hQT]; exact Nat.sub_le_of_le_add h18
            have hFidEq : fid = 5 + primQueryTag q := by rw [hQT]; exact (Nat.add_sub_of_le h5).symm
            refine ⟨fvalBytesLe_of_fvalSmall _ (fvalSmall_of_shortAns_prim (B := 19) (by decide) hM q
              (isFixedAnsPrimSC_of_tag_le_13 q hTagLe) a ((shortAns_sigDdh_prim_iff q a).mp hSh)), ?_⟩
            rcases hEq with ⟨rfl, _⟩
            have hPreSum : (cPre + (gdhLinearCost (primQueryCap q) (primAnsCap q) + { steps := 3 })).steps ≤
                (gdhLinearCost (primQueryCap q) (primAnsCap q)).steps + 64 := by
              show cPre.steps + ((gdhLinearCost (primQueryCap q) (primAnsCap q)).steps + 3) ≤ _
              rw [show cPre.steps + ((gdhLinearCost (primQueryCap q) (primAnsCap q)).steps + 3) =
                (gdhLinearCost (primQueryCap q) (primAnsCap q)).steps + (cPre.steps + 3) by ac_rfl]
              exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_right hStPre 3) (by decide)) _
            have hArgB : ∀ (i : Nat) (bs : Bytes) (k : AbsKind) (hi : i < argVals.length),
                argVals[i] = .bytes bs → fnArgS fid i = k → AbsKindOk gdhVmLayout mOn mOff M k (.bytes bs) :=
              fun i bs k hi hEqB hF => by have h := hArgs i hi; rwa [hF, hEqB] at h
            cases q with
            | x25519 a0 b0 | kemEncaps a0 b0 | kemDecaps a0 b0 | rootCreateChain a0 b0 =>
              subst hQA; subst hFidEq
              have ha : a0.length ≤ M := hArgB 0 a0 .small (Nat.zero_lt_succ _) rfl rfl
              have hb0 : b0.length ≤ M := hArgB 1 b0 .small (Nat.succ_lt_succ (Nat.zero_lt_succ _)) rfl rfl
              exact hEvalLe (Nat.le_trans hPreSum (div3_step_2arg ha hb0)) rfl rfl
            | x25519Base a0 | isCanonical a0 | pow8 a0 | sigPkGen a0 | kemKeyGen a0
            | hkdfDerive96 a0 | chainKdfSeed a0 | chainKdfNext a0 =>
              subst hQA; subst hFidEq
              have ha : a0.length ≤ M := hArgB 0 a0 .small (Nat.zero_lt_succ _) rfl rfl
              exact hEvalLe (Nat.le_trans hPreSum (div3_step_1arg ha)) rfl rfl
            | sigSign a0 b0 c0 | sigVerify a0 b0 c0 =>
              subst hQA; subst hFidEq
              have ha : a0.length ≤ M := hArgB 0 a0 .small (Nat.zero_lt_succ _) rfl rfl
              have hb0 : b0.length ≤ M + 1 := hArgB 1 b0 .plus1 (Nat.succ_lt_succ (Nat.zero_lt_succ _)) rfl rfl
              have hc0 : c0.length ≤ M := hArgB 2 c0 .small (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))) rfl rfl
              exact hEvalLe (Nat.le_trans hPreSum (Nat.le_trans (Nat.add_le_add_left (by decide : 64 ≤ 100) _) (div3_step_3arg ha hb0 hc0))) rfl rfl
            | spqrInitSend _ _ | spqrInitRecv _ _ | deriveMsgKeys _ _ | aeadEnc _ _ _ | aeadDec _ _ _ =>
              dsimp only [primQueryTag] at hTagLe; exact absurd hTagLe (by decide))
          (sigDdhOracleOk_cap0 (.inl q) _ _ (Nat.le_refl _) (Nat.le_refl _))) hSup
  · have hFn : fn = sigSignOracleFn := by
      have hG1 := primSigDdhInstalled_lookup hInst (i := 28) (by decide)
      dsimp only [cryptoBaseId] at hG1; rw [hGet] at hG1; exact Option.some.inj hG1
    subst hFn
    rcases argVals with _ | ⟨v0, _ | _⟩ <;> cases hAr
    refine SameTree.support_of_diag
      (evalFStmt_sigSignOracle_sameTree (R := fun v c0 _ =>
          AbsKindOk gdhVmLayout mOn mOff M .small v ∧ c0.steps ≤ (fnCostS 33).eval mOn mOff M)
        v0 fun msg cPre hV hStP =>
        sigDdhOracleOk_mono (fun _ _ hEq sig hSh => by
            rcases hEq with ⟨rfl, _⟩
            have hMsg : msg.length ≤ M + 1 := by
              have h := hArgs 0 (Nat.zero_lt_succ _); rw [hV] at h; simpa [fnArgS, AbsKindOk, FValBytesLe] using h
            have h33 : fnCostS 33 = { aB := 12, aC := 87500 } := rfl
            refine ⟨Nat.le_trans (shortAns_sigDdh_sig_len hSh) hM, ?_⟩
            have hStLe : (cPre + (gdhLinearCost (9 * msg.length + 3) (9 * msg.length + 3 + 131072) + { steps := 3 })).steps ≤
                (gdhLinearCost (9 * msg.length + 3) (9 * msg.length + 3 + 131072)).steps + 20 := by
              show cPre.steps + ((gdhLinearCost _ _).steps + 3) ≤ _
              rw [hStP]; calc 9 + ((gdhLinearCost _ _).steps + 3) = (gdhLinearCost _ _).steps + 12 := by ac_rfl
                _ ≤ _ := Nat.add_le_add_left (by decide) _
            exact hEvalLe (Nat.le_trans hStLe (div3_step_sig hMsg)) (by rw [h33]) (by rw [h33]))
          (sigDdhOracleOk_cap0 (.inr (.inl (.sign msg))) _ _ (Nat.le_refl _) (Nat.le_refl _))) hSup
  · have hFn : fn = guardDdhOracleFn := by
      have hG1 := primSigDdhInstalled_lookup hInst (i := 30) (by decide)
      dsimp only [cryptoBaseId] at hG1; rw [hGet] at hG1; exact Option.some.inj hG1
    subst hFn
    rcases argVals with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩ <;> cases hAr
    have h35 : fnCostS 35 = { aC := 1250 } := rfl
    refine SameTree.support_of_diag
      (evalFStmt_guardDdhOracle_sameTree (R := fun v c0 _ =>
          AbsKindOk gdhVmLayout mOn mOff M .small v ∧ c0.steps ≤ (fnCostS 35).eval mOn mOff M)
        v0 v1 v2
        (fun c hSt => ⟨trivial, by rw [h35]; simp only [StepPoly.eval, Nat.zero_mul, Nat.add_zero, Nat.zero_add]; exact Nat.le_trans hSt (by decide)⟩)
        fun x y z cPre _ _ _ hx hy hz hStP =>
          sigDdhOracleOk_mono (fun _ _ hEq _ => by
              refine ⟨trivial, ?_⟩
              rcases hEq with ⟨rfl, _⟩
              have hXYZ : x.length + y.length + z.length ≤ 96 :=
                Nat.add_le_add (Nat.add_le_add (Nat.le_of_lt_succ hx) (Nat.le_of_lt_succ hy)) (Nat.le_of_lt_succ hz)
              have hSum : (9 * (x.length + y.length + z.length) + 5) + (9 * (x.length + y.length + z.length) + 5 + 1) ≤ 1739 := by
                have h1 : 9 * (x.length + y.length + z.length) ≤ 864 := Nat.le_trans (Nat.mul_le_mul_left 9 hXYZ) (by decide)
                exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right h1 5) (Nat.add_le_add_right (Nat.add_le_add_right h1 5) 1)) (by decide)
              have hGC : (gdhLinearCost (9 * (x.length + y.length + z.length) + 5)
                  (9 * (x.length + y.length + z.length) + 5 + 1)).steps ≤ 1193 :=
                Nat.le_trans (gdhLinearCost_steps_le _ _)
                  (Nat.le_trans (Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul_left 2 hSum)) 34) (by decide))
              rw [h35]; simp only [StepPoly.eval, Nat.zero_mul, Nat.add_zero, Nat.zero_add]
              show cPre.steps + ((gdhLinearCost _ _).steps + 3) ≤ 1250
              rw [hStP]
              exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hGC 3) 29) (by decide))
            (sigDdhOracleOk_cap0 (.inr (.inr (x, y, z))) _ _ (Nat.le_refl _) (Nat.le_refl _))) hSup

private theorem gdhStaticCfg_isPlaceholder_gt32 :
    ∀ k0, gdhStaticCfg.isPlaceholderConst k0 = true → Nat.ble k0 32 = false := by
  intro k0 hk0
  simp only [StaticSafety.StaticCfg.isPlaceholderConst, gdhStaticCfg,
    Bool.and_eq_true, Bool.not_eq_true'] at hk0
  exact hk0.1.1.1.1.2

private theorem stepPoly_ofSt1_le_repeatCost (cB : StepPoly) (mOn mOff M : Nat) :
    ∀ (k : Nat), 1 ≤ (repeatCost stepPolyCostAlg cB k).eval mOn mOff M
  | 0 => by simp only [repeatCost, stepPolyCostAlg, stepPoly_eval_const]; exact Nat.le_refl 1
  | k + 1 => by
    change 1 ≤ (((StepPoly.const 1).add cB).add (repeatCost stepPolyCostAlg cB k)).eval mOn mOff M
    rw [stepPoly_eval_add, stepPoly_eval_add, stepPoly_eval_const]
    exact Nat.le_trans (Nat.le_add_right 1 _) (Nat.le_add_right _ _)

private theorem stepPoly_repeatCost_eval (cB : StepPoly) (mOn mOff M : Nat) :
    ∀ (k : Nat), (repeatCost stepPolyCostAlg cB k).eval mOn mOff M =
      k * (cB.add (StepPoly.const 1)).eval mOn mOff M + 1
  | 0 => by
    simp only [repeatCost, stepPolyCostAlg, stepPoly_eval_const, Nat.zero_mul, Nat.zero_add]
  | k + 1 => by
    have ih := stepPoly_repeatCost_eval cB mOn mOff M k
    change (((StepPoly.const 1).add cB).add (repeatCost stepPolyCostAlg cB k)).eval mOn mOff M = _
    rw [stepPoly_eval_add, stepPoly_eval_add, stepPoly_eval_const, ih,
        stepPoly_eval_add, stepPoly_eval_const, Nat.add_mul, Nat.one_mul]
    ac_rfl

private theorem stepPolyCostRelSpec (mOn mOff M : Nat) :
    CostRelSpec stepPolyCostAlg mOn mOff M (fun p c0 _ => c0.steps ≤ p.eval mOn mOff M) :=
  { pure_le := fun hSt => by
      dsimp only [stepPolyCostAlg]; rw [stepPoly_eval_const]; exact hSt
    zero_le := Nat.zero_le _
    add_compat := fun ha hb => by
      dsimp only [stepPolyCostAlg]; rw [stepPoly_eval_add]; exact Nat.add_le_add ha hb
    max_left := fun h => Nat.le_trans h (stepPoly_eval_le_max_left _ _ _ _ _)
    max_right := fun h => Nat.le_trans h (stepPoly_eval_le_max_right _ _ _ _ _)
    xorM_le := fun hX hSt => by
      dsimp only [stepPolyCostAlg] at hX; cases hX
      simp only [StepPoly.eval, Nat.zero_mul, Nat.zero_add, Nat.one_mul]
      exact hSt
    ofSt1_le_repeat := fun cB k _ _ h => by
      dsimp only [stepPolyCostAlg] at h; rw [stepPoly_eval_const] at h
      exact Nat.le_trans h (stepPoly_ofSt1_le_repeatCost cB mOn mOff M k)
    mulLoop_ok := fun {kCur cB lp k c0 _} hLK hK hMul hRep => by
      dsimp only [stepPolyCostAlg] at hMul
      rw [stepPoly_repeatCost_eval cB mOn mOff M k] at hRep
      cases kCur with
      | nilList =>
        dsimp only [stepPolyMulLoop] at hMul; cases hMul
        have hK0 : k = 0 := Nat.eq_zero_of_le_zero hK
        subst hK0; simpa [StepPoly.eval, StepPoly.const] using hRep
      | onList =>
        dsimp only [stepPolyMulLoop] at hMul
        cases hm : (cB.add (StepPoly.const 1)).mulOn? with
        | none => rw [hm] at hMul; cases hMul
        | some q =>
          rw [hm] at hMul; cases hMul
          rw [stepPoly_eval_add, stepPoly_eval_const, ← stepPoly_eval_mulOn hm]
          exact Nat.le_trans hRep (Nat.add_le_add_right (Nat.mul_le_mul_right _ hK) 1)
      | offList =>
        dsimp only [stepPolyMulLoop] at hMul
        cases hm : (cB.add (StepPoly.const 1)).mulOff? with
        | none => rw [hm] at hMul; cases hMul
        | some q =>
          rw [hm] at hMul; cases hMul
          rw [stepPoly_eval_add, stepPoly_eval_const, ← stepPoly_eval_mulOff hm]
          exact Nat.le_trans hRep (Nat.add_le_add_right (Nat.mul_le_mul_right _ hK) 1)
      | fgList =>
        dsimp only [stepPolyMulLoop] at hMul
        cases hm : (cB.add (StepPoly.const 1)).mulFg? with
        | none => rw [hm] at hMul; cases hMul
        | some q =>
          rw [hm] at hMul; cases hMul
          rw [stepPoly_eval_add, stepPoly_eval_const, ← stepPoly_eval_mulFg hm]
          exact Nat.le_trans hRep (Nat.add_le_add_right (Nat.mul_le_mul_right _ hK) 1)
      | _ => cases hLK }

private theorem evalFStmt_stepCheck_sound {mOn mOff M : Nat} (hM : 16384 ≤ M)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget) (n : Nat)
    (fuel : Nat) (s0 s : FStmt) (st st' : List AbsKind) (p : StepPoly)
    (env e' : FEnv) (c : FCost)
    (hRef : StmtRefines gdhStaticCfg (gdhBInit b n) s0 s)
    (hStep : stepStmt gdhVmLayout stepPolyCostAlg false gdhCallLookup s0 st = some (p, st'))
    (hEnv : EnvOk gdhVmLayout mOn mOff M st env)
    (hSup : some (e', c) ∈ support (evalFStmt (restrictSigDdhHandler gdhLinearHandlerCap0)
      (gdhWitnessProg cfg S b) fuel s env)) :
    EnvOk gdhVmLayout mOn mOff M st' e' ∧ c.steps ≤ p.eval mOn mOff M := by
  have hST := stepStmt_sound (scfg := gdhStaticCfg) (B0 := gdhBInit b n)
    (oh0 := restrictSigDdhHandler gdhLinearHandlerCap0)
    (oh1 := restrictSigDdhHandler gdhLinearHandlerCap0)
    (p := gdhWitnessProg cfg S b)
    gdhVmLayout_wf hM (stepPolyCostRelSpec mOn mOff M) gdhStaticCfg_isPlaceholder_gt32
    (fun f' hFuelRec cid cfn argKs ccf cretK cArgs hcAt hcLC hcAr hcLen hcArgs => by
      dsimp only [gdhCallLookup] at hcLC
      split at hcLC
      · rename_i hCond; cases hcLC
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hCond
        have hArgsOk : ∀ i (hi : i < cArgs.length),
            AbsKindOk gdhVmLayout mOn mOff M (fnArgS cid i) cArgs[i] := fun i hi => by
          have hLe := argsLeAux_sound fnArgS cid 0 argKs hCond.2 i (hcLen ▸ hi)
          rw [Nat.zero_add] at hLe
          have hG : argKs.getD i .any = argKs[i]'(hcLen ▸ hi) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hcLen ▸ hi)]; rfl
          exact absKindOk_le gdhVmLayout_wf hM hLe (hG ▸ hcArgs i hi)
        rcases hCond.1 with hLeaf | hOn
        · exact SameTree.diag_of_support fun eOut cOut hS =>
            oracleLeaf_step_sound hM cfg S b f' hLeaf hcAt hcAr hArgsOk hS
        · rcases gdhWitnessProg_refines_refFnFor cfg S b n hcAt with ⟨fn0, hRefFn, hFR⟩
          have hChk := refFnFor_step_ok cfg hRefFn hOn
          dsimp only [checkFnS] at hChk
          cases hCS : stepStmt gdhVmLayout stepPolyCostAlg false gdhCallLookup fn0.body
              (initKinds fnArgS .small cid fn0.arity fn0.nLocals) with
          | none => rw [hCS] at hChk; cases hChk
          | some pe =>
            rcases pe with ⟨pFn, eOut⟩
            rw [hCS] at hChk; simp only [Bool.and_eq_true] at hChk
            have hInit : EnvOk gdhVmLayout mOn mOff M
                (initKinds fnArgS .small cid fn0.arity fn0.nLocals) (mkCalleeEnv cArgs) :=
              envOk_initKinds fnArgS (nonArgKind := .small) trivial cid fn0.arity fn0.nLocals cArgs (hcAr.trans hFR.1.symm) hArgsOk
            have hSub := hFuelRec fn0.body cfn.body _ eOut pFn (mkCalleeEnv cArgs)
              hFR.2.2 hCS hInit
            exact SameTree.mono (fun a b hAB => match a, b, hAB with
              | none, none, _ => trivial
              | some (e1, c1), some (e2, c2), ⟨hEqE, hEOut, hSt⟩ =>
                ⟨hEqE, absKindOk_le gdhVmLayout_wf hM hChk.1 (hEOut 0),
                  Nat.le_trans hSt (stepPoly_eval_le_of_le hChk.2 mOn mOff M)⟩) hSub
      · cases hcLC)
    fuel s0 s st st' p env hRef hStep hEnv
  exact SameTree.support_of_diag hST hSup

private theorem gdhVMState_skind_vmState {S : Setup} {mOn mOff B M H : Nat} {vs : GdhVMState S}
    (hSt : GdhVMStructInv S mOn mOff vs)
    (hVm : FValVmState 16 (fun i => i == 9) B M H (gdhVMStateToFVal vs)) :
    AbsKindOk gdhVmLayout mOn mOff M .vmFull (gdhVMStateToFVal vs) := by
  rcases hVm with ⟨vs', hEq, hLen, hF⟩
  dsimp only [gdhVMStateToFVal] at hEq; cases hEq
  refine ⟨_, rfl, ⟨hLen, fun i hi h9 =>
    fvalStateFields_bytesLe hF (hLen.symm ▸ hi) (by rw [Nat.zero_add]; exact beq_false_of_ne h9)⟩,
    ?_, ?_, ?_⟩
  · intro i hi
    simp only [gdhVmLayout, isVmOnListField, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hi
    rcases hi with (⟨h1, h8⟩ | rfl) | rfl
    · match i, h1, h8 with
      | 1, _, _ => exact ⟨_, rfl, by rw [List.length_map]; exact hSt.prinLen⟩
      | 2, _, _ => exact ⟨_, rfl, by rw [List.length_map]; exact hSt.spkLen⟩
      | 3, _, _ => exact ⟨_, rfl, by rw [List.length_map]; exact hSt.opkLen⟩
      | 4, _, _ => exact ⟨_, rfl, by rw [List.length_map]; exact hSt.sessLen⟩
      | 5, _, _ => exact ⟨_, rfl, by rw [List.length_map]; exact hSt.respLen⟩
      | 6, _, _ => exact ⟨_, rfl, by rw [List.length_map]; exact hSt.usedOpkLen⟩
      | 7, _, _ => exact ⟨_, rfl, by rw [List.length_map]; exact hSt.usedNoLen⟩
      | 8, _, _ => exact ⟨_, rfl, by rw [List.length_map]; exact hSt.seenLen⟩
      | 0, h1, _ => exact False.elim (Nat.not_le.mpr (by decide : 0 < 1) h1)
      | _ + 9, _, h8 => exact False.elim (Nat.not_le.mpr (Nat.lt_add_left _ (by decide : 8 < 9)) h8)
    · exact ⟨_, rfl, by rw [List.length_map]; exact hSt.advPowsLen⟩
    · exact ⟨_, rfl, by rw [List.length_map]; exact hSt.fgSess_len_le_mOn⟩
  · intro i hi
    have h11 : i = 11 := Nat.beq_eq.mp hi; subst h11
    exact ⟨_, rfl, by
      rw [List.length_map]
      exact Nat.le_trans hSt.fgLLen (Nat.add_le_add_left hSt.fgSess_len_le_mOn mOff)⟩
  · intro i hi
    have h13 : i = 13 := Nat.beq_eq.mp hi; subst h13
    exact ⟨_, rfl, by rw [List.length_map]; exact hSt.advCandsLen⟩

private theorem eval_gdhHandleFn_online_steps (cfg : GdhCfg) (S : Setup) (b : QueryBudget) (n : Nat)
    {mOn mOff fuel B H : Nat} {vs : GdhVMState S} {gq : KeyIndQuery S} {e' : FEnv} {c : FCost}
    (hNotRo : isRoQuery gq = false)
    (hSt : GdhVMStructInv S mOn mOff vs)
    (hVm : FValVmState 16 (fun i => i == 9) B (shcrMaxB n) H (gdhVMStateToFVal vs))
    (hQBytes : FValBytesLe (shcrMaxB n) (keyIndQueryToFVal gq))
    (hSup : some (e', c) ∈ support (evalFStmt (restrictSigDdhHandler gdhLinearHandlerCap0)
      (gdhWitnessProg cfg S b) fuel gdhHandleFn.body
      (mkCalleeEnv [gdhVMStateToFVal vs, keyIndQueryToFVal gq]))) :
    c.steps ≤ 5 + gdhOnlinePoly.eval mOn mOff (shcrMaxB n) := by
  have hM : 16384 ≤ shcrMaxB n := Nat.le_max_left 16384 _
  have hQTag : ∃ t pay, keyIndQueryToFVal gq = .tagged t pay ∧ t ≠ 9 := by
    cases gq <;> simp only [isRoQuery, keyIndQueryToFVal] at hNotRo ⊢ <;> cases hNotRo
    all_goals exact ⟨_, _, rfl, by decide⟩
  rcases hQTag with ⟨t, pay, hQEq, hTNe9⟩
  have hPayB : FValBytesLe (shcrMaxB n) pay := by rw [hQEq] at hQBytes; exact hQBytes
  let sPre : FStmt := .seq (.getTag 2 1) (.seq (.getPay 3 1) (.seq (.constNat 4 9) (.natOp 5 .eq 2 4)))
  have hReassoc : evalFStmt (restrictSigDdhHandler gdhLinearHandlerCap0) (gdhWitnessProg cfg S b) fuel gdhHandleFn.body
      (mkCalleeEnv [gdhVMStateToFVal vs, keyIndQueryToFVal gq]) =
      evalFStmt (restrictSigDdhHandler gdhLinearHandlerCap0) (gdhWitnessProg cfg S b) fuel
        (.seq sPre (.ifTrue 5 (.call 0 GdhProg.idGdhHandleRoQuery [0, 3]) gdhHandleOnlineBody))
        (mkCalleeEnv [gdhVMStateToFVal vs, keyIndQueryToFVal gq]) := by
    change evalFStmt _ _ _ (.seq (.getTag 2 1) (.seq (.getPay 3 1) (.seq (.constNat 4 9) (.seq (.natOp 5 .eq 2 4) _)))) _ = _
    symm; rw [StaticCost.evalFStmt_seq_assoc]
    refine StaticCost.evalFStmt_seq_congr_right _ _ _ _ _ _ _ fun _ => ?_; rw [StaticCost.evalFStmt_seq_assoc]
    refine StaticCost.evalFStmt_seq_congr_right _ _ _ _ _ _ _ fun _ => ?_; rw [StaticCost.evalFStmt_seq_assoc]; rfl
  rw [hReassoc, evalFStmt_seq, evalFStmt_eq_evalPureStmt _ _ _ _ _ rfl, hQEq] at hSup
  let env5 : FEnv := Function.update (Function.update (Function.update (Function.update
    (mkCalleeEnv [gdhVMStateToFVal vs, .tagged t pay]) 2 (.nat t)) 3 pay) 4 (.nat 9))
    5 (Syntax.FBinOp.eq.eval t 9)
  have hPre : evalPureStmt sPre (mkCalleeEnv [gdhVMStateToFVal vs, .tagged t pay]) = some (env5, { steps := 4, heap := 6 }) := rfl
  rw [hPre] at hSup; simp only [Syntax.fOptBind, pure_bind] at hSup
  have hCondF : env5 5 = .bool false := by
    dsimp only [env5]; rw [Function.update_self]; dsimp only [Syntax.FBinOp.eval]; rw [decide_eq_false hTNe9]
  rw [evalFStmt_ifTrue_false (hc := hCondF)] at hSup
  rcases mem_support_fOptMap_some hSup with ⟨⟨e8, c8⟩, hS8, hEq8⟩
  rcases mem_support_fOptMap_some hS8 with ⟨⟨e9, c9⟩, hS9, hEq9⟩
  rcases Prod.mk.inj hEq8 with ⟨rfl, rfl⟩; rcases Prod.mk.inj hEq9 with ⟨rfl, rfl⟩
  have hChkOn := gdhHandleOnlineBody_step_ok.1
  cases hC : stepStmt gdhVmLayout stepPolyCostAlg false gdhCallLookup gdhHandleOnlineBody onlineInitSKinds with
  | none => rw [hC] at hChkOn; cases hChkOn
  | some pe =>
    rcases pe with ⟨pOut, ksOut⟩; rw [hC] at hChkOn
    have hEnv5 : EnvOk gdhVmLayout mOn mOff (shcrMaxB n) onlineInitSKinds env5 := by
      intro i; match i with
      | 0 => exact gdhVMState_skind_vmState hSt hVm
      | 1 | 3 => exact hPayB
      | 2 | 4 | 5 => exact trivial
      | j + 6 =>
        have hEqU : env5 (j + 6) = .unit := by
          simp only [env5, Function.update_of_ne (Nat.ne_of_gt (Nat.lt_add_left j (by decide : 5 < 6))),
                     Function.update_of_ne (Nat.ne_of_gt (Nat.lt_add_left j (by decide : 4 < 6))),
                     Function.update_of_ne (Nat.ne_of_gt (Nat.lt_add_left j (by decide : 3 < 6))),
                     Function.update_of_ne (Nat.ne_of_gt (Nat.lt_add_left j (by decide : 2 < 6))), mkCalleeEnv]; rfl
        rw [hEqU]; dsimp only [onlineInitSKinds]
        rw [getKind_eq_getD, List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> exact trivial
    rcases evalFStmt_stepCheck_sound hM cfg S b n fuel gdhHandleOnlineBody gdhHandleOnlineBody
      onlineInitSKinds ksOut pOut _ e9 c9 (StmtRefines.refl _) hC hEnv5 hS9 with ⟨_, hStep9⟩
    have hLePoly := Nat.le_trans hStep9 (stepPoly_eval_le_of_le hChkOn mOn mOff (shcrMaxB n))
    show 4 + (1 + c9.steps) ≤ 5 + gdhOnlinePoly.eval mOn mOff (shcrMaxB n)
    rw [← Nat.add_assoc]; exact Nat.add_le_add_left hLePoly 5

private theorem eval_gdhFinishFn_steps (cfg : GdhCfg) (S : Setup) (b : QueryBudget) (n : Nat)
    {mOn mOff fuel B H : Nat} {vs : GdhVMState S} {bit : Bool} {e' : FEnv} {c : FCost}
    (hSt : GdhVMStructInv S mOn mOff vs)
    (hVm : FValVmState 16 (fun i => i == 9) B (shcrMaxB n) H (gdhVMStateToFVal vs))
    (hSup : some (e', c) ∈ support (evalFStmt (restrictSigDdhHandler gdhLinearHandlerCap0)
      (gdhWitnessProg cfg S b) fuel (gdhFinishFn (effMode cfg.mode)).body
      (mkCalleeEnv [gdhVMStateToFVal vs, .bool bit]))) :
    c.steps ≤ gdhFinishPoly.eval mOn mOff (shcrMaxB n) := by
  have hM : 16384 ≤ shcrMaxB n := Nat.le_max_left 16384 _
  have hRF80 : refFnFor cfg 80 = some gdhFinishRef := by
    change (refProgListCfg cfg.swapUV cfg.prinFlag cfg.dhFlag cfg.opkMode)[36 + 44]? = _
    rw [refProgListCfg_tail _ _ _ _ (by decide)]; rfl
  have hCS := refFnFor_step_ok cfg hRF80 (by decide : isOnlineCheckedFn 80 = true)
  dsimp only [checkFnS] at hCS
  cases hcFn : stepStmt gdhVmLayout stepPolyCostAlg false gdhCallLookup gdhFinishRef.body
      (initKinds fnArgS .small 80 gdhFinishRef.arity gdhFinishRef.nLocals) with
  | none => rw [hcFn] at hCS; cases hCS
  | some pe =>
    rcases pe with ⟨pFn, eOut⟩; rw [hcFn] at hCS; simp only [Bool.and_eq_true] at hCS
    have hInitEnv : EnvOk gdhVmLayout mOn mOff (shcrMaxB n)
        (initKinds fnArgS .small 80 gdhFinishRef.arity gdhFinishRef.nLocals)
        (mkCalleeEnv [gdhVMStateToFVal vs, .bool bit]) := by
      refine envOk_initKinds fnArgS (nonArgKind := .small) trivial 80 gdhFinishRef.arity
        gdhFinishRef.nLocals [gdhVMStateToFVal vs, .bool bit] rfl ?_
      intro i hi
      match i, hi with
      | 0, _ => exact gdhVMState_skind_vmState hSt hVm
      | 1, _ => exact trivial
    have hModeLe : effMode cfg.mode ≤ gdhBInit b n :=
      Nat.le_trans (GdhProg.effMode_le _) (Nat.le_trans (by decide : 3 ≤ 2 ^ 32) (Nat.le_max_left _ _))
    rcases evalFStmt_stepCheck_sound hM cfg S b n fuel
      gdhFinishRef.body (gdhFinishFn (effMode cfg.mode)).body
      _ eOut pFn _ e' c (ffuncRefines_finish hModeLe).2.2 hcFn hInitEnv hSup with ⟨_, hStep⟩
    exact Nat.le_trans hStep (Nat.le_trans (stepPoly_eval_le_of_le hCS.2 mOn mOff (shcrMaxB n))
      (stepPoly_eval_le_of_le gdhHandleOnlineBody_step_ok.2 mOn mOff (shcrMaxB n)))

-- ============================================================================
-- Section 6: Driver1 Wrapper Evaluation & `gdhDriver1Spec`
-- ============================================================================

private theorem emitShortSig_sigShort : EmitShortSig emitSigShort := by
  intro q a ha
  unfold emitSigShort at ha
  rw [mem_support_map_iff'] at ha
  rcases ha with ⟨⟨a', hS⟩, _, rfl⟩
  exact shortAns_sigDdh_sig_len hS

private theorem gdhHMax_le_bInit (b : QueryBudget) (n : Nat) :
    gdhHMax b ≤ gdhBInit b n := by
  unfold gdhHMax gdhBInit
  set d := Nat.log2 (min b.q_ro b.q_total + 1)
  by_cases hd : d < 3
  · have h5 : 2 * d + 1 ≤ 2 ^ 32 :=
      Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_of_lt hd)) 1) (by decide)
    exact Nat.le_trans h5 (Nat.le_max_left _ _)
  · have hPow : 2 * d + 1 ≤ 2 ^ d := two_mul_add_one_le_pow2 d (Nat.le_of_not_lt hd)
    have hLog : 2 ^ d ≤ min b.q_ro b.q_total + 1 := Nat.log2_self_le (Nat.succ_ne_zero _)
    have hQt : min b.q_ro b.q_total + 1 ≤ b.q_total + 1 := Nat.add_le_add_right (Nat.min_le_right _ _) 1
    exact Nat.le_trans (Nat.le_trans hPow (Nat.le_trans hLog hQt))
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))

private theorem fgPoSToFVal_natOnly {B : Nat} (hB1 : 1 ≤ B) (p : SignalPqxdh.Security.FgGapDh.FgPoS) :
    FValNatOnly B (GdhEvalBase.fgPoSToFVal p) := by
  cases p with
  | secret _ _ => exact ⟨Nat.zero_le B, trivial, trivial, trivial⟩
  | pair _ _ _ _ => exact ⟨hB1, trivial, trivial, trivial, trivial, trivial⟩

private theorem fgPatchEntryToFVal_natOnly {B : Nat} (hB1 : 1 ≤ B)
    (e : SignalPqxdh.Security.FgGapDh.FgPatchEntry) :
    FValNatOnly B (GdhEvalBase.fgPatchEntryToFVal e) :=
  ⟨fgPoSToFVal_natOnly hB1 e.pos1, fgPoSToFVal_natOnly hB1 e.pos2,
   fgPoSToFVal_natOnly hB1 e.pos3,
   optToFVal_natOnly hB1 (fun p _ => fgPoSToFVal_natOnly hB1 p),
   trivial, drKeyToFVal_natOnly e.dk, trivial⟩

private theorem gdhVMState_roAllNatOnly {S : Setup} {mOn mOff B : Nat} {vs : GdhVMState S}
    (hSt : GdhVMStructInv S mOn mOff vs) :
    vs.roTree.AllKV (fun _ v => FValNatOnly B v) :=
  avlTree_allKV_mono (fun _ _ ⟨dk, hEq, _⟩ => hEq ▸ drKeyToFVal_natOnly dk) hSt.roAllDRKey

private theorem gdhVMState_natOnly {S : Setup} {b : QueryBudget} {n mOn mOff : Nat}
    {vs : GdhVMState S}
    (hS : SetupFits32 S)
    (hOn : mOn ≤ min b.q_on b.q_total) (hOff : mOff ≤ min b.q_ro b.q_total)
    (hSt : GdhVMStructInv S mOn mOff vs) :
    FValNatOnly (gdhBInit b n) (gdhVMStateToFVal vs) := by
  have hB32 : 2 ^ 32 ≤ gdhBInit b n := Nat.le_max_left _ _
  have hB1 : 1 ≤ gdhBInit b n := Nat.le_trans (by decide : 1 ≤ 2 ^ 32) hB32
  have hBQt : b.q_total + 1 ≤ gdhBInit b n :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hOnB : mOn ≤ gdhBInit b n :=
    Nat.le_trans hOn (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.le_succ _) hBQt))
  have hRoH : vs.roTree.height ≤ gdhBInit b n := by
    have hH : vs.roTree.height ≤ gdhHMax b :=
      Nat.le_trans hSt.roHeight_le
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (nat_log2_mono (Nat.add_le_add_right hOff 1))) 1)
    exact Nat.le_trans hH (gdhHMax_le_bInit b n)
  refine ⟨trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact fvalNatOnlyList_map fun p hp =>
      ⟨Nat.le_trans (Nat.le_of_lt (hSt.prinKeys.2 p hp)) (Nat.le_trans hS.1 hB32),
       trivial, trivial, trivial, trivial⟩
  · exact fvalNatOnlyList_map fun p hp =>
      ⟨Nat.le_trans (Nat.le_of_lt (hSt.spkKeys.2 p hp).1) (Nat.le_trans hS.1 hB32),
       Nat.le_trans (Nat.le_of_lt (hSt.spkKeys.2 p hp).2) (Nat.le_trans hS.2.1 hB32),
       trivial, trivial, trivial, trivial, trivial⟩
  · exact fvalNatOnlyList_map fun p hp =>
      ⟨Nat.le_trans (Nat.le_of_lt (hSt.opkKeys.2 p hp).1) (Nat.le_trans hS.1 hB32),
       Nat.le_trans (Nat.le_of_lt (hSt.opkKeys.2 p hp).2.1) (Nat.le_trans hS.2.1 hB32),
       Nat.le_trans (Nat.le_of_lt (hSt.opkKeys.2 p hp).2.2) (Nat.le_trans hS.2.2.1 hB32),
       trivial, trivial, trivial, trivial⟩
  · exact fvalNatOnlyList_map fun s _ =>
      ⟨fvalNatOnly_sessionId hS hB32 s.sid, trivial, trivial,
       optToFVal_natOnly hB1 (fun _ _ => trivial), trivial, trivial, trivial, trivial, trivial,
       drKeyToFVal_natOnly s.drKeyReal, drKeyToFVal_natOnly s.drKeyRand, trivial, trivial, trivial⟩
  · exact fvalNatOnlyList_map fun r _ =>
      ⟨fvalNatOnly_sessionId hS hB32 r.sid, trivial, trivial,
       optToFVal_natOnly hB1 (fun _ _ => trivial), trivial, trivial, trivial, trivial, trivial,
       drKeyToFVal_natOnly r.drKeyReal, drKeyToFVal_natOnly r.drKeyRand, trivial, trivial, trivial⟩
  · exact fvalNatOnlyList_map fun t ht =>
      ⟨Nat.le_trans (Nat.le_of_lt (hSt.usedOpkKeys t ht).1) (Nat.le_trans hS.1 hB32),
       Nat.le_trans (Nat.le_of_lt (hSt.usedOpkKeys t ht).2.1) (Nat.le_trans hS.2.1 hB32),
       Nat.le_trans (Nat.le_of_lt (hSt.usedOpkKeys t ht).2.2) (Nat.le_trans hS.2.2.1 hB32), trivial⟩
  · exact fvalNatOnlyList_map fun t ht =>
      ⟨Nat.le_trans (Nat.le_of_lt (hSt.usedNoKeys t ht).1) (Nat.le_trans hS.1 hB32),
       Nat.le_trans (Nat.le_of_lt (hSt.usedNoKeys t ht).2.1) (Nat.le_trans hS.2.1 hB32),
       Nat.le_trans (Nat.le_of_lt (hSt.usedNoKeys t ht).2.2) (Nat.le_trans hS.2.2.2.1 hB32), trivial⟩
  · exact fvalNatOnlyList_map fun t ht =>
      ⟨Nat.le_trans (Nat.le_of_lt (hSt.seenKeys t ht)) (Nat.le_trans hS.1 hB32),
       Nat.le_trans (Nat.le_of_lt t.2.1.toNat_lt) hB32,
       Nat.le_trans (Nat.le_of_lt t.2.2.1.toNat_lt) hB32, trivial, trivial⟩
  · exact avlTree_toFVal_natOnly hB1 hSt.roWf hRoH (gdhVMState_roAllNatOnly hSt)
  · exact fvalNatOnlyList_map fun _ _ => ⟨trivial, trivial, trivial⟩
  · exact fvalNatOnlyList_map fun e _ => fgPatchEntryToFVal_natOnly hB1 e
  · exact fvalNatOnlyList_map fun e _ => fgPatchEntryToFVal_natOnly hB1 e
  · exact fvalNatOnlyList_map fun _ _ => trivial
  · exact ⟨Nat.le_trans hSt.prinLen hOnB,
      Nat.le_trans hSt.spkLen hOnB,
      Nat.le_trans hSt.opkLen hOnB,
      Nat.le_trans hSt.sessLen hOnB,
      Nat.le_trans hSt.sendOpkLe (Nat.le_trans hSt.sessLen hOnB),
      Nat.le_trans hSt.sigBudgetLe (Nat.le_trans hS.2.1 hB32),
      optToFVal_natOnly hB1 (fun u hu => Nat.le_trans (Nat.le_of_lt (hSt.resolvedOk u hu)) (Nat.le_trans hS.1 hB32)),
      trivial⟩
  · exact ⟨trivial, trivial, trivial, trivial⟩

private theorem fgPoSBytesLe_of_fvalSmall {B M : Nat} {p : SignalPqxdh.Security.FgGapDh.FgPoS}
    (h : FValSmall B M (GdhEvalBase.fgPoSToFVal p)) : GdhEvalBase.fgPoSBytesLe M p := by
  cases p with
  | secret _ _ => exact h.2.1
  | pair _ _ _ _ => exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

private theorem fgEntryBytesLe_of_fvalSmall {B M : Nat} {e : SignalPqxdh.Security.FgGapDh.FgPatchEntry}
    (h : FValSmall B M (GdhEvalBase.fgPatchEntryToFVal e))
    (hDk : e.dk.rootKey.length = 32 ∧ e.dk.chainKey.length = 32 ∧ e.dk.pqrKey.length = 32) :
    GdhEvalBase.fgEntryBytesLe M e := by
  refine ⟨fgPoSBytesLe_of_fvalSmall h.1, fgPoSBytesLe_of_fvalSmall h.2.1,
    fgPoSBytesLe_of_fvalSmall h.2.2.1, ?_, h.2.2.2.2.1, hDk.1, hDk.2.1, hDk.2.2⟩
  intro p hp
  have h4 := h.2.2.2.1
  rw [hp] at h4
  exact fgPoSBytesLe_of_fvalSmall h4.2

private theorem gdhVMInv_of_struct_and_vmState {S : Setup} {mOn mOff B n H : Nat}
    {vs : GdhVMState S}
    (hSt : GdhVMStructInv S mOn mOff vs)
    (hVm : FValVmState 16 (fun i => i == 9) B (shcrMaxB n) H (gdhVMStateToFVal vs))
    (hRoKeys : vs.roTree.AllKV (fun k _ => k.length ≤ max (2 ^ 17) (n / 9))) :
    GdhVMInv S mOn mOff (max (2 ^ 17) (n / 9)) vs := by
  have hML : shcrMaxB n ≤ max (2 ^ 17) (n / 9) :=
    Nat.max_le.mpr ⟨Nat.le_trans (by decide : 16384 ≤ 2 ^ 17) (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
  rcases hVm with ⟨vs', hEq, _, hF⟩
  dsimp only [gdhVMStateToFVal] at hEq; cases hEq
  have hField : ∀ (i : Nat), i < 16 → (i == 9) = false →
      FValSmall B (max (2 ^ 17) (n / 9))
        (([FVal.bool vs.stA.st1.sim.base.secb,
           FVal.list (vs.stA.st1.sim.base.principals.map fun p => ShcrEvalBase.prinEntryToFVal p.1 p.2),
           FVal.list (vs.stA.st1.sim.base.spkBundles.map fun p => ShcrEvalBase.spkEntryToFVal p.1 p.2),
           FVal.list (vs.stA.st1.sim.base.opkEntries.map fun p => ShcrEvalBase.opkEntryToFVal p.1 p.2),
           FVal.list (vs.stA.st1.sim.base.sessions.map ShcrEvalBase.initSessToFVal),
           FVal.list (vs.stA.st1.sim.base.respSessions.map ShcrEvalBase.respSessToFVal),
           FVal.list (vs.stA.st1.sim.base.usedRecvOPK.map ShcrEvalBase.tripleToFVal),
           FVal.list (vs.stA.st1.sim.base.usedRecvNoOPK.map ShcrEvalBase.tripleToFVal),
           FVal.list (vs.stA.st1.sim.base.seenKyberBaseKeys.map ShcrEvalBase.seenKyberToFVal),
           vs.roTree.toFVal,
           FVal.list (vs.stA.st1.sim.advKeyPows.map bytesPairToFVal),
           FVal.list (vs.stA.st1.sim.fgL.map GdhEvalBase.fgPatchEntryToFVal),
           FVal.list (vs.fgSessL.map GdhEvalBase.fgPatchEntryToFVal),
           FVal.list (vs.advCands.map FVal.bytes),
           FVal.tuple [.nat vs.stA.st1.sim.base.principals.length,
             .nat vs.stA.st1.sim.base.spkBundles.length,
             .nat vs.stA.st1.sim.base.opkEntries.length,
             .nat vs.stA.st1.sim.base.sessions.length,
             .nat vs.stA.sendOpkCnt, .nat vs.stA.st1.sigBudget,
             optToFVal FVal.nat vs.stA.resolvedPrin?],
           FVal.tuple [.bytes vs.U, .bytes vs.V, .bytes vs.Up]]).getD i (.nat 0)) := fun i hi h9 =>
    fvalSmall_mono (Nat.le_refl B) hML _ (fvalStateFields_getD 0 _ i hF hi (by rw [Nat.zero_add]; exact h9))
  refine
    { maxBGe := Nat.le_max_left _ _
    , roWf := hSt.roWf
    , roSync := hSt.roSync
    , roSize := hSt.roSize
    , roAllKV := avlTree_allKV_and hRoKeys hSt.roAllDRKey
    , oneKey := hSt.oneKey
    , prinKeys := hSt.prinKeys
    , spkKeys := hSt.spkKeys
    , opkKeys := hSt.opkKeys
    , sessKeys := hSt.sessKeys
    , respKeys := hSt.respKeys
    , prinLen := hSt.prinLen
    , spkLen := hSt.spkLen
    , opkLen := hSt.opkLen
    , sessSumLen := hSt.sessSumLen
    , usedOpkLen := hSt.usedOpkLen
    , usedNoLen := hSt.usedNoLen
    , seenLen := hSt.seenLen
    , advPowsLen := hSt.advPowsLen
    , fgSessLen := hSt.fgSessLen
    , fgLLen := hSt.fgLLen
    , advCandsLen := hSt.advCandsLen
    , sendOpkLe := hSt.sendOpkLe
    , sigBudgetLe := hSt.sigBudgetLe
    , resolvedOk := hSt.resolvedOk
    , usedOpkKeys := hSt.usedOpkKeys
    , usedNoKeys := hSt.usedNoKeys
    , seenKeys := hSt.seenKeys
    , prinBytes := fun p hp => by
        have h1 := fvalSmallList_map_mem (hField 1 (by decide) rfl) p hp
        exact ⟨h1.2.1, h1.2.2.1⟩
    , spkBytes := fun p hp => by
        have h2 := fvalSmallList_map_mem (hField 2 (by decide) rfl) p hp
        exact ⟨h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1⟩
    , opkBytes := fun p hp => by
        have h3 := fvalSmallList_map_mem (hField 3 (by decide) rfl) p hp
        exact ⟨h3.2.2.2.1, h3.2.2.2.2.1⟩
    , sessBytes := fun s hs => by
        have h4 := fvalSmallList_map_mem (hField 4 (by decide) rfl) s hs
        refine ⟨h4.2.1, h4.2.2.1, ?_, h4.2.2.2.2.1, h4.2.2.2.2.2.1, h4.2.2.2.2.2.2.1,
          h4.2.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.2.1.1, h4.2.2.2.2.2.2.2.2.2.1.2.1.1,
          h4.2.2.2.2.2.2.2.2.2.1.2.1.2.1, h4.2.2.2.2.2.2.2.2.2.2.1.1,
          h4.2.2.2.2.2.2.2.2.2.2.1.2.1.1, h4.2.2.2.2.2.2.2.2.2.2.1.2.1.2.1⟩
        intro pk hpk; have hO := h4.2.2.2.1; rw [hpk] at hO; exact hO.2
    , respBytes := fun r hr => by
        have h5 := fvalSmallList_map_mem (hField 5 (by decide) rfl) r hr
        refine ⟨h5.2.1, h5.2.2.1, ?_, h5.2.2.2.2.1, h5.2.2.2.2.2.1, h5.2.2.2.2.2.2.1,
          h5.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.2.1.1, h5.2.2.2.2.2.2.2.2.2.1.2.1.1,
          h5.2.2.2.2.2.2.2.2.2.1.2.1.2.1, h5.2.2.2.2.2.2.2.2.2.2.1.1,
          h5.2.2.2.2.2.2.2.2.2.2.1.2.1.1, h5.2.2.2.2.2.2.2.2.2.2.1.2.1.2.1⟩
        intro pk hpk; have hO := h5.2.2.2.1; rw [hpk] at hO; exact hO.2
    , seenBytes := fun t ht => (fvalSmallList_map_mem (hField 8 (by decide) rfl) t ht).2.2.2.1
    , advPowsBytes := fun p hp => by
        have h10 := fvalSmallList_map_mem (hField 10 (by decide) rfl) p hp
        exact ⟨h10.1, h10.2.1⟩
    , fgLBytes := fun e he =>
        fgEntryBytesLe_of_fvalSmall (fvalSmallList_map_mem (hField 11 (by decide) rfl) e he) (hSt.fgLDkLen e he)
    , fgSessBytes := fun e he =>
        fgEntryBytesLe_of_fvalSmall (fvalSmallList_map_mem (hField 12 (by decide) rfl) e he) (hSt.fgSessDkLen e he)
    , advCandsBytes := hSt.advCandsBytes
    , uvBytes := by
        have h15 := hField 15 (by decide) rfl
        exact ⟨h15.1, h15.2.1, h15.2.2.1⟩ }

private theorem gdhWRoCost_steps_le_gdhWOnCost_steps (b : QueryBudget) (n nIO : Nat) :
    (gdhWRoCost b n nIO).steps ≤ (gdhWOnCost b n nIO).steps := by
  unfold gdhWRoCost gdhWOnCost
  set mOn := min b.q_on b.q_total
  set mOff := min b.q_ro b.q_total
  have hM : 16384 ≤ shcrMaxB n := Nat.le_max_left 16384 _
  have h1 : mOn * 28140 ≤ 1670000 * mOn := by
    rw [Nat.mul_comm mOn 28140]; exact Nat.mul_le_mul_right mOn (by decide)
  have hH : gdhHMax b + 1 ≤ 2 * mOff + 2 := by
    unfold gdhHMax
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (nat_log2_succ_le mOff)) 1) 1
  have h2 : 200 * (gdhHMax b + 1) ≤ 5500 * mOff + 400 := by
    have h2a := Nat.mul_le_mul_left 200 hH
    rw [Nat.mul_add 200 (2 * mOff) 2, ← Nat.mul_assoc 200 2 mOff] at h2a
    exact Nat.le_trans h2a (Nat.add_le_add_right (Nat.mul_le_mul_right mOff (by decide)) 400)
  have h3 : 2107560 + 400 ≤ 310 * shcrMaxB n + 1410300 := by
    have h3a : 310 * 16384 ≤ 310 * shcrMaxB n := Nat.mul_le_mul_left 310 hM
    exact Nat.le_trans (Nat.le_of_ble_eq_true (rfl : Nat.ble (2107560 + 400) (310 * 16384 + 1410300) = true))
      (Nat.add_le_add_right h3a 1410300)
  have hL : mOn * 28140 + 200 * (gdhHMax b + 1) + 2107560 ≤
      1670000 * mOn + 5500 * mOff + (310 * shcrMaxB n + 1410300) := by
    have hA := Nat.add_le_add (Nat.add_le_add h1 h2) (Nat.le_refl 2107560)
    have hEq : 1670000 * mOn + (5500 * mOff + 400) + 2107560 =
        1670000 * mOn + 5500 * mOff + (2107560 + 400) := by ac_rfl
    rw [hEq] at hA
    exact Nat.le_trans hA (Nat.add_le_add_left h3 _)
  have hR : 1670000 * mOn + 5500 * mOff + (310 * shcrMaxB n + 1410300) ≤
      228 * (mOn * shcrMaxB n) + 310 * shcrMaxB n + 1670000 * mOn + 5500 * mOff + 1410300 := by
    have hEq : 228 * (mOn * shcrMaxB n) + 310 * shcrMaxB n + 1670000 * mOn + 5500 * mOff + 1410300 =
        228 * (mOn * shcrMaxB n) + (1670000 * mOn + 5500 * mOff + (310 * shcrMaxB n + 1410300)) := by ac_rfl
    rw [hEq]; exact Nat.le_add_left _ _
  exact Nat.le_trans hL hR

private theorem gdhRoMaxCost_add_le {b : QueryBudget} {n nIO mOn mOff : Nat}
    (hOn : mOn ≤ min b.q_on b.q_total) (hOff : mOff ≤ min b.q_ro b.q_total)
    {c : FCost} (hc : GdhEvalCoreHelpers.CostLe c
      (gdhRoMaxCost 4 1 8 mOn (2 * Nat.log2 (mOff + 1) + 1) (max (2 ^ 17) (n / 9))).q
      (gdhRoMaxCost 4 1 8 mOn (2 * Nat.log2 (mOff + 1) + 1) (max (2 ^ 17) (n / 9))).steps
      (gdhRoMaxCost 4 1 8 mOn (2 * Nat.log2 (mOff + 1) + 1) (max (2 ^ 17) (n / 9))).bulk
      (gdhRoMaxCost 4 1 8 mOn (2 * Nat.log2 (mOff + 1) + 1) (max (2 ^ 17) (n / 9))).heap)
    {wS wH : Nat} (hwS : wS ≤ 171) (hwH : wH ≤ 126) :
    costLe { steps := wS + c.steps, bulk := c.bulk, q := c.q, heap := wH + c.heap }
      (gdhWRoCost b n nIO) := by
  have hH : 2 * Nat.log2 (mOff + 1) + 1 ≤ gdhHMax b :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 2 (nat_log2_mono (Nat.add_le_add_right hOff 1))) 1
  unfold gdhRoMaxCost at hc
  unfold gdhWRoCost
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hEqS : 6960 * 4 + 300 = 28140 := Nat.eq_of_beq_eq_true (rfl)
    have hEqC : 171 + (526724 * 4 + 460) ≤ 2107560 := Nat.le_of_ble_eq_true (rfl)
    rw [hEqS] at hc
    have h1 := Nat.add_le_add hwS hc.2.1
    have hR : 171 + (mOn * 28140 + 200 * (2 * Nat.log2 (mOff + 1) + 1 + 1) + 526724 * 4 + 460) =
        mOn * 28140 + 200 * (2 * Nat.log2 (mOff + 1) + 1 + 1) + (171 + (526724 * 4 + 460)) := by ac_rfl
    rw [hR] at h1
    exact Nat.le_trans h1
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right 28140 hOn)
        (Nat.mul_le_mul_left 200 (Nat.add_le_add_right hH 1))) hEqC)
  · have hEqB : 6960 * 1 + 320 = 7280 := Nat.eq_of_beq_eq_true (rfl)
    have hEqC : 526724 * 1 + 340 ≤ 527065 := Nat.le_of_ble_eq_true (rfl)
    rw [hEqB] at hc
    have hR : mOn * 7280 + 4 * (2 * Nat.log2 (mOff + 1) + 1 + 1) * max (2 ^ 17) (n / 9) + 526724 * 1 + 340 =
        mOn * 7280 + 4 * (2 * Nat.log2 (mOff + 1) + 1 + 1) * max (2 ^ 17) (n / 9) + (526724 * 1 + 340) := by ac_rfl
    rw [hR] at hc
    exact Nat.le_trans hc.2.2.1
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right 7280 hOn)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.add_le_add_right hH 1)))) hEqC)
  · exact Nat.le_trans hc.1 (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hOn) 4)
  · have hEqH : 6960 * 8 + 324 = 56004 := Nat.eq_of_beq_eq_true (rfl)
    have hEqC : 126 + (526724 * 8 + 800) ≤ 4214755 := Nat.le_of_ble_eq_true (rfl)
    rw [hEqH] at hc
    have h1 := Nat.add_le_add hwH hc.2.2.2
    have hR : 126 + (mOn * 56004 + 140 * (2 * Nat.log2 (mOff + 1) + 1 + 1) + 526724 * 8 + 800) =
        mOn * 56004 + 140 * (2 * Nat.log2 (mOff + 1) + 1 + 1) + (126 + (526724 * 8 + 800)) := by ac_rfl
    rw [hR] at h1
    exact Nat.le_trans h1
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right 56004 hOn)
        (Nat.mul_le_mul_left 140 (Nat.add_le_add_right hH 1))) hEqC)

private theorem gdhOnMaxCost_add_le {b : QueryBudget} {n nIO mOn mOff : Nat}
    (hOn : mOn ≤ min b.q_on b.q_total) (hOff : mOff ≤ min b.q_ro b.q_total)
    {c : FCost}
    (hSteps : c.steps ≤ 5 + gdhOnlinePoly.eval mOn mOff (shcrMaxB n))
    (hc : GdhEvalCoreHelpers.CostLe c
      (gdhOnMaxCost 4 1 8 mOn mOff (max (2 ^ 17) (n / 9))).q
      (gdhOnMaxCost 4 1 8 mOn mOff (max (2 ^ 17) (n / 9))).steps
      (gdhOnMaxCost 4 1 8 mOn mOff (max (2 ^ 17) (n / 9))).bulk
      (gdhOnMaxCost 4 1 8 mOn mOff (max (2 ^ 17) (n / 9))).heap)
    {wS wH : Nat} (hwS : wS ≤ 171) (hwH : wH ≤ 126) :
    costLe { steps := wS + c.steps, bulk := c.bulk, q := c.q, heap := wH + c.heap }
      (gdhWOnCost b n nIO) := by
  set maxB := max (2 ^ 17) (n / 9)
  set M := shcrMaxB n
  unfold gdhOnMaxCost at hc
  unfold gdhWOnCost
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold gdhOnlinePoly StepPoly.eval at hSteps
    have h1 := Nat.add_le_add hwS hSteps
    have hC : 171 + (5 + 1410000) ≤ 1410300 := Nat.le_of_ble_eq_true (rfl)
    have hEq : 171 + (5 + (228 * (mOn * M) + 310 * M + 0 * (mOn * mOn) + 1670000 * mOn + 5500 * mOff + 1410000)) =
        228 * (mOn * M) + 310 * M + 1670000 * mOn + 5500 * mOff + (171 + (5 + 1410000)) := by
      rw [Nat.zero_mul, Nat.add_zero]; ac_rfl
    rw [hEq] at h1
    exact Nat.le_trans h1
      (Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add_right (Nat.mul_le_mul_left 228 (Nat.mul_le_mul_right M hOn)) _)
            (Nat.mul_le_mul_left 1670000 hOn))
          (Nat.mul_le_mul_left 5500 hOff))
        hC)
  · unfold primUnitBulk at hc
    have hExp : (23 * mOn + 19) * (64 * 1 * maxB + 64) + (mOff + mOn) * (6960 * 1 + 18 * maxB) +
        16 * mOn * maxB + 6 * maxB + 240 =
        1506 * (mOn * maxB) + 1222 * maxB + 18 * (mOff * maxB) + 8432 * mOn + 6960 * mOff + 1456 := by
      rw [Nat.mul_one, Nat.mul_one, Nat.add_mul (23 * mOn) 19, Nat.mul_add (23 * mOn),
          Nat.mul_add 19, Nat.add_mul mOff mOn, Nat.mul_add mOff, Nat.mul_add mOn,
          show 23 * mOn * (64 * maxB) = 1472 * (mOn * maxB) by rw [← Nat.mul_assoc, Nat.mul_right_comm 23 mOn 64, show 23 * 64 = 1472 from rfl, Nat.mul_assoc],
          show 23 * mOn * 64 = 1472 * mOn by rw [Nat.mul_right_comm 23 mOn 64],
          show 19 * (64 * maxB) = 1216 * maxB by rw [← Nat.mul_assoc],
          show 19 * 64 = 1216 from rfl, Nat.mul_left_comm mOff 18 maxB, Nat.mul_left_comm mOn 18 maxB,
          Nat.mul_assoc 16 mOn maxB, Nat.mul_comm mOff 6960, Nat.mul_comm mOn 6960,
          show 1506 * (mOn * maxB) = 1472 * (mOn * maxB) + 18 * (mOn * maxB) + 16 * (mOn * maxB) by simp only [← Nat.add_mul],
          show 1222 * maxB = 1216 * maxB + 6 * maxB by rw [← Nat.add_mul],
          show 8432 * mOn = 1472 * mOn + 6960 * mOn by rw [← Nat.add_mul],
          show (1456 : Nat) = 1216 + 240 from rfl]; ac_rfl
    rw [hExp] at hc
    exact Nat.le_trans hc.2.2.1 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add_right (Nat.mul_le_mul_left 1506 (Nat.mul_le_mul_right maxB hOn)) _)
      (Nat.mul_le_mul_left 18 (Nat.mul_le_mul_right maxB hOff))) (Nat.mul_le_mul_left 8432 hOn))
      (Nat.mul_le_mul_left 6960 hOff)) (by decide))
  · exact Nat.le_trans hc.1 (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 4 hOff) (Nat.mul_le_mul_left 21 hOn)) 16)
  · unfold primUnitHeap at hc
    have hExp : 126 + ((23 * mOn + 19) * (64 * (8 + 3) * maxB + 64) +
        (mOff + mOn) * (6960 * 8 + 324) + 430 * mOn + 2 * maxB + 1540) =
        16192 * (mOn * maxB) + 13378 * maxB + 57906 * mOn + 56004 * mOff + 2882 := by
      rw [show 64 * (8 + 3) = 704 from rfl, show 6960 * 8 + 324 = 56004 from rfl,
          Nat.add_mul (23 * mOn) 19, Nat.mul_add (23 * mOn), Nat.mul_add 19, Nat.add_mul mOff mOn,
          show 23 * mOn * (704 * maxB) = 16192 * (mOn * maxB) by rw [← Nat.mul_assoc, Nat.mul_right_comm 23 mOn 704, show 23 * 704 = 16192 from rfl, Nat.mul_assoc],
          show 23 * mOn * 64 = 1472 * mOn by rw [Nat.mul_right_comm 23 mOn 64],
          show 19 * (704 * maxB) = 13376 * maxB by rw [← Nat.mul_assoc],
          show 19 * 64 = 1216 from rfl, Nat.mul_comm mOff 56004, Nat.mul_comm mOn 56004,
          show 13378 * maxB = 13376 * maxB + 2 * maxB by rw [← Nat.add_mul],
          show 57906 * mOn = 1472 * mOn + 56004 * mOn + 430 * mOn by simp only [← Nat.add_mul],
          show (2882 : Nat) = 126 + 1216 + 1540 from rfl]; ac_rfl
    have h1 := Nat.add_le_add hwH hc.2.2.2; rw [hExp] at h1
    exact Nat.le_trans h1 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add_right (Nat.mul_le_mul_left 16192 (Nat.mul_le_mul_right maxB hOn)) _)
      (Nat.mul_le_mul_left 57906 hOn)) (Nat.mul_le_mul_left 56004 hOff)) (by decide))

private theorem gdhFinishCost_add_le {b : QueryBudget} {n nIO mOn mOff : Nat}
    (hOn : mOn ≤ min b.q_on b.q_total) (hOff : mOff ≤ min b.q_ro b.q_total)
    {c : FCost}
    (hSteps : c.steps ≤ gdhFinishPoly.eval mOn mOff (shcrMaxB n))
    (hc : GdhEvalCoreHelpers.CostLe c (mOff + 4 * mOn)
      (mOff * (44 + 1740 * 4) + mOn * (3 * primUnitStep (4 + 2) (max (2 ^ 17) (n / 9)) + 1740 * 4 + 22 * mOn + 122) + 128)
      (mOff * (1740 * 1) + mOn * (3 * primUnitBulk 1 (max (2 ^ 17) (n / 9)) + 1740 * 1 + 2 ^ 15 * mOn))
      (mOff * (60 + 1740 * 8) + mOn * (3 * primUnitHeap (8 + 3) (max (2 ^ 17) (n / 9)) + 1740 * 8 + 22 * mOn + 132) + 112)) :
    costLe { steps := 5 + c.steps, bulk := c.bulk, q := c.q, heap := c.heap }
      (gdhWFinishCost b n nIO) := by
  set maxB := max (2 ^ 17) (n / 9)
  set M := shcrMaxB n
  unfold gdhWFinishCost
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold gdhFinishPoly StepPoly.eval at hSteps
    have h1 := Nat.add_le_add_left hSteps 5
    have hEq : 5 + (96 * (mOn * M) + 0 * M + 180 * (mOn * mOn) + 533000 * mOn + 1300 * mOff + 300) =
        96 * (mOn * M) + 180 * (mOn * mOn) + 533000 * mOn + 1300 * mOff + 305 := by
      rw [Nat.zero_mul, Nat.add_zero, show (305 : Nat) = 5 + 300 from rfl]; ac_rfl
    rw [hEq] at h1
    exact Nat.le_trans h1
      (Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add
              (Nat.mul_le_mul_left 96 (Nat.mul_le_mul_right M hOn))
              (Nat.mul_le_mul_left 180 (Nat.mul_le_mul hOn hOn)))
            (Nat.mul_le_mul_left 533000 hOn))
          (Nat.mul_le_mul_left 1300 hOff))
        (by decide : 305 ≤ 320))
  · unfold primUnitBulk at hc
    have hExp : mOff * (1740 * 1) + mOn * (3 * (64 * 1 * maxB + 64) + 1740 * 1 + 2 ^ 15 * mOn) =
        32768 * (mOn * mOn) + 192 * (mOn * maxB) + 1932 * mOn + 1740 * mOff := by
      rw [Nat.mul_one, Nat.mul_one, Nat.mul_add 3, Nat.mul_add mOn, Nat.mul_add mOn, Nat.mul_add mOn,
          show 2 ^ 15 = 32768 from rfl, Nat.mul_comm mOff 1740, Nat.mul_left_comm mOn 32768 mOn,
          show mOn * (3 * (64 * maxB)) = 192 * (mOn * maxB) by rw [← Nat.mul_assoc 3 64, show 3 * 64 = 192 from rfl, Nat.mul_left_comm],
          show 1932 * mOn = mOn * (3 * 64) + mOn * 1740 by rw [Nat.mul_comm mOn (3 * 64), Nat.mul_comm mOn 1740, ← Nat.add_mul]]; ac_rfl
    rw [hExp] at hc
    exact Nat.le_trans hc.2.2.1 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left 32768 (Nat.mul_le_mul hOn hOn)) (Nat.mul_le_mul_left 192 (Nat.mul_le_mul_right maxB hOn)))
      (Nat.mul_le_mul_left 1932 hOn)) (Nat.mul_le_mul_left 1740 hOff))
  · exact Nat.le_trans hc.1 (Nat.add_le_add hOff (Nat.mul_le_mul_left 4 hOn))
  · unfold primUnitHeap at hc
    have hExp : mOff * (60 + 1740 * 8) + mOn * (3 * (64 * (8 + 3) * maxB + 64) + 1740 * 8 + 22 * mOn + 132) + 112 =
        22 * (mOn * mOn) + 2112 * (mOn * maxB) + 14244 * mOn + 13980 * mOff + 112 := by
      rw [show 60 + 1740 * 8 = 13980 from rfl, show 64 * (8 + 3) = 704 from rfl, show 1740 * 8 = 13920 from rfl,
          Nat.mul_add 3, Nat.mul_add mOn, Nat.mul_add mOn, Nat.mul_add mOn, Nat.mul_add mOn,
          Nat.mul_comm mOff 13980, Nat.mul_left_comm mOn 22 mOn,
          show mOn * (3 * (704 * maxB)) = 2112 * (mOn * maxB) by rw [← Nat.mul_assoc 3 704, show 3 * 704 = 2112 from rfl, Nat.mul_left_comm],
          show 14244 * mOn = mOn * (3 * 64) + mOn * 13920 + mOn * 132 by
            rw [Nat.mul_comm mOn (3 * 64), Nat.mul_comm mOn 13920, Nat.mul_comm mOn 132, ← Nat.add_mul, ← Nat.add_mul]]; ac_rfl
    rw [hExp] at hc
    exact Nat.le_trans hc.2.2.2 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left 22 (Nat.mul_le_mul hOn hOn)) (Nat.mul_le_mul_left 2112 (Nat.mul_le_mul_right maxB hOn)))
      (Nat.mul_le_mul_left 14244 hOn)) (Nat.mul_le_mul_left 13980 hOff)) (by decide))

private theorem gdhVMStateToFVal_roTree_eq {S : Setup} {vs1 vs2 : GdhVMState S}
    (h : gdhVMStateToFVal vs1 = gdhVMStateToFVal vs2) : vs1.roTree = vs2.roTree := by
  unfold gdhVMStateToFVal at h
  simp only [FVal.tuple.injEq, List.cons.injEq] at h
  exact StaticSafety.avlTree_toFVal_inj h.2.2.2.2.2.2.2.2.2.1

private theorem gdhVMState_refresh {S : Setup} {b : QueryBudget} {n mOn mOff B' H' : Nat}
    {vs : GdhVMState S} (hS : SetupFits32 S)
    (hmOn : mOn ≤ min b.q_on b.q_total) (hmOff : mOff ≤ min b.q_ro b.q_total)
    (hSt : GdhVMStructInv S mOn mOff vs)
    (hVm : FValVmState 16 (fun i => i == 9) B' (shcrMaxB n) H' (gdhVMStateToFVal vs)) :
    FValVmState 16 (fun i => i == 9) (gdhBInit b n) (shcrMaxB n) (gdhHMax b) (gdhVMStateToFVal vs) :=
  fvalVmState_of_natOnly hVm (gdhVMState_natOnly hS hmOn hmOff hSt) fun _ hTup j t hj hAt => by
    have hj9 : j = 9 := beq_iff_eq.mp hj; subst hj9
    unfold gdhVMStateToFVal at hTup; cases hTup
    dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hAt
    have hEqT : t = vs.roTree := (StaticSafety.avlTree_toFVal_inj (Option.some.inj hAt)).symm; subst hEqT
    have hH : vs.roTree.height ≤ gdhHMax b :=
      Nat.le_trans hSt.roHeight_le (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (nat_log2_mono (Nat.add_le_add_right hmOff 1))) 1)
    exact ⟨hH, Nat.le_trans hH (gdhHMax_le_bInit b n), gdhVMState_roAllNatOnly hSt⟩

private theorem evalPureBlock_gdhWInitTail (e1 : FEnv) (vsVal : FVal) (h1 : e1 1 = vsVal) :
    ∃ e2 c2,
      evalPureBlock (seqList [.constNat 2 0, .constNat 3 0, .mkTuple 4 [2, 3], .mkTuple 0 [1, 4]]) e1 =
        some (e2, c2) ∧
      e2 0 = .tuple [vsVal, .tuple [.nat 0, .nat 0]] ∧
      c2.steps = 8 ∧ c2.bulk = 0 ∧ c2.q = 0 ∧ c2.heap = 12 := by
  refine ⟨_, _, rfl, ?_, rfl, rfl, rfl, rfl⟩
  simp only [List.map, Function.update_self, Function.update_of_ne (by decide : (1 : Nat) ≠ 4),
    Function.update_of_ne (by decide : (1 : Nat) ≠ 3),
    Function.update_of_ne (by decide : (1 : Nat) ≠ 2),
    Function.update_of_ne (by decide : (2 : Nat) ≠ 3), h1]

private theorem eval_gdhWInitFn {w n : Nat} (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (hw : 64 ≤ w) (hS : SetupFits32 S)
    (hStepFit : gdhBInit b n +
      32 * max (gdhWOnCost b n (n + 2 ^ 18)).steps (gdhWFinishCost b n (n + 2 ^ 18)).steps + 6 < 2 ^ w)
    (x : Bytes × Bytes) (hEnc : (BitCodec.encode x).length ≤ ramWireMin) :
    ShcrEvalBase.EvalOk (restrictSigDdhHandler gdhLinearHandlerCap0) (gdhWitnessProg cfg S b) 2
      gdhWInitFn.body (mkCalleeEnv [bytesPairToFVal x])
      (simulateQ (restrictAnsAt (spec := SigDdhW) sigDdhAnsBudget) (gdhWInit cfg S b x))
      (fun s e' c => costLe c gdhWInitCost ∧ gdhStInv S b n s (e' 0)) := by
  have hQ : Fits w (b.q_total + 1) :=
    Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ 6)))
      hStepFit
  have hProg := gdhProgStaticOk hw cfg S b n hQ
  have hxLen := bytesPair_div9_of_encode_le hEnc
  have hx16 : x.1.length ≤ 16384 ∧ x.2.length ≤ 16384 :=
    ⟨Nat.le_trans hxLen.1 (Nat.le_of_ble_eq_true (rfl)), Nat.le_trans hxLen.2 (Nat.le_of_ble_eq_true (rfl))⟩
  have hxM : x.1.length ≤ shcrMaxB n ∧ x.2.length ≤ shcrMaxB n :=
    ⟨Nat.le_trans hx16.1 (Nat.le_max_left _ _), Nat.le_trans hx16.2 (Nat.le_max_left _ _)⟩
  have hxMaxB : x.1.length ≤ max (2 ^ 17) (n / 9) ∧ x.2.length ≤ max (2 ^ 17) (n / 9) :=
    ⟨Nat.le_trans hx16.1 (Nat.le_trans (Nat.le_of_ble_eq_true (rfl)) (Nat.le_max_left _ _)),
     Nat.le_trans hx16.2 (Nat.le_trans (Nat.le_of_ble_eq_true (rfl)) (Nat.le_max_left _ _))⟩
  have hInitBody := eval_gdhInitFn (oracleSem := gdhLinearHandlerCap0) cfg S b x.1 x.2 1
  have hPref : evalFStmt gdhLinearHandlerCap0 (gdhWitnessProg cfg S b) 1
      (gdhInitFn cfg.swapUV (activeSigBudget S b)).body (mkCalleeEnv [.tuple [.bytes x.1, .bytes x.2]]) =
      evalFStmt gdhLinearHandlerCap0 (gdhFProg cfg S b) 1
      (gdhInitFn cfg.swapUV (activeSigBudget S b)).body (mkCalleeEnv [.tuple [.bytes x.1, .bytes x.2]]) :=
    evalFStmt_gdhWitnessProg_prefix gdhLinearHandlerCap0 cfg S b 1 _ _ (by cases cfg.swapUV <;> exact (rfl))
  have hInitW : ShcrEvalBase.EvalOk (restrictSigDdhHandler gdhLinearHandlerCap0) (gdhWitnessProg cfg S b) 1
      (gdhInitFn cfg.swapUV (activeSigBudget S b)).body (mkCalleeEnv [bytesPairToFVal x])
      (simulateQ (restrictAnsAt (spec := SigDdhW) sigDdhAnsBudget) (gdhInitSpec cfg S b x.1 x.2))
      (fun vs0 e' c => e' 0 = gdhVMStateToFVal vs0 ∧ GdhVMStructInv S 0 0 vs0 ∧
        GdhVMInv S 0 0 (max (2 ^ 17) (n / 9)) vs0 ∧ GdhEvalCoreHelpers.CostLe c 0 64 0 128) := by
    have hInitC : ShcrEvalBase.EvalOk gdhLinearHandlerCap0 (gdhFProg cfg S b) 1
        (gdhInitFn cfg.swapUV (activeSigBudget S b)).body (mkCalleeEnv [.tuple [.bytes x.1, .bytes x.2]])
        (gdhInitSpec cfg S b x.1 x.2)
        (fun vs0 e' c => e' 0 = gdhVMStateToFVal vs0 ∧ GdhVMStructInv S 0 0 vs0 ∧
          GdhVMInv S 0 0 (max (2 ^ 17) (n / 9)) vs0 ∧ GdhEvalCoreHelpers.CostLe c 0 64 0 128) :=
      ShcrEvalBase.EvalOk.conseq hInitBody rfl fun vs0 e' c hc =>
        ⟨hc.1, hc.2.1, hc.2.2.1 (Nat.le_max_left _ _) hxMaxB.1 hxMaxB.2, hc.2.2.2⟩
    rcases evalOk_restrict sigDdhAnsBudget hInitC with ⟨m, hm1, hm2, hm3⟩
    exact ⟨m, hm1, hm2, by
      show evalFStmt (Compile.restrictOracleHandler sigDdhAnsBudget gdhLinearHandlerCap0)
        (gdhWitnessProg cfg S b) 1 (gdhInitFn cfg.swapUV (activeSigBudget S b)).body
        (mkCalleeEnv [.tuple [.bytes x.1, .bytes x.2]]) = _
      rw [← Compile.simulateQ_restrictAnsAt_evalFStmt, hPref, Compile.simulateQ_restrictAnsAt_evalFStmt]
      exact hm3⟩
  have hGet78 : (gdhWitnessProg cfg S b)[idGdhInit]? = some (gdhInitFn cfg.swapUV (activeSigBudget S b)) := by
    rw [gdhWitnessProg_get_lt cfg S b (by decide : idGdhInit < 81)]; exact GdhEvalBase.gdhFProg_get_init cfg S b
  have hFn78 : idGdhInit < Array.size (gdhWitnessProg cfg S b) := by rw [gdhWitnessProg_size]; decide
  have hFit64 : gdhBInit b n + gdhStaticCfg.stepInc * 64 + 6 < 2 ^ w := by
    have h64Le : 64 ≤ max (gdhWOnCost b n (n + 2 ^ 18)).steps (gdhWFinishCost b n (n + 2 ^ 18)).steps :=
      Nat.le_trans (Nat.le_trans (Nat.le_of_ble_eq_true (rfl : Nat.ble 64 1410300 = true)) (Nat.le_add_left _ _))
        (Nat.le_max_left _ _)
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 32 h64Le) _) 6) hStepFit
  have hInitTyped := shcr_of_evalOk (evalOk_ret_typed_of_getElem? (callDepth := gdhCallDepth b) (H := gdhHMax b)
    (S_lim := 64) hProg hFn78 hGet78 (by decide)
    (argVals := [bytesPairToFVal x]) rfl
    (fun i hi => by
      match i, hi with
      | 0, _ => exact valRegOk_defSmall ⟨hxM.1, hxM.2, trivial⟩)
    (by dsimp only [needCallDepth, gdhStaticCfg, StaticCfg.effFnRoBudget, StaticCfg.effFnStaticDepth,
          StaticCfg.isAvlGet, StaticCfg.isAvlInsert]; exact Nat.zero_le _)
    hFit64 (evalOk_of_shcr hInitW) (fun _ _ _ hp => hp.2.2.2.2.1))
  have hCall : ShcrEvalBase.EvalOk (restrictSigDdhHandler gdhLinearHandlerCap0) (gdhWitnessProg cfg S b) 2
      (.call 1 idGdhInit [0]) (mkCalleeEnv [bytesPairToFVal x])
      (simulateQ (restrictAnsAt (spec := SigDdhW) sigDdhAnsBudget) (gdhInitSpec cfg S b x.1 x.2))
      (fun vs0 e1 c1 => e1 1 = gdhVMStateToFVal vs0 ∧ GdhVMStructInv S 0 0 vs0 ∧
        GdhVMInv S 0 0 (max (2 ^ 17) (n / 9)) vs0 ∧
        FValVmState 16 (fun i => i == 9) (gdhBInit b n) (shcrMaxB n) (gdhHMax b) (gdhVMStateToFVal vs0) ∧
        c1.steps ≤ 67 ∧ c1.bulk = 0 ∧ c1.q = 0 ∧ c1.heap ≤ 128) := by
    refine ShcrEvalBase.EvalOk.call (fuel := 1) hGet78 rfl ?_
    refine ShcrEvalBase.EvalOk.conseq hInitTyped rfl ?_
    intro vs0 e0 c0 ⟨⟨hE0, hSt, hInv, hC0⟩, hVR⟩
    have hVm0 : FValVmState 16 (fun i => i == 9) (gdhBInit b n + 32 * c0.steps) (shcrMaxB n)
        (gdhHMax b) (gdhVMStateToFVal vs0) := by rw [← hE0]; exact hVR.kindOk
    exact ⟨by rw [Function.update_self, hE0], hSt, hInv,
      gdhVMState_refresh hS (Nat.zero_le _) (Nat.zero_le _) hSt hVm0,
      Nat.add_le_add_left hC0.2.1 3, (Nat.zero_add _).trans (Nat.eq_zero_of_le_zero hC0.2.2.1),
      (Nat.zero_add _).trans (Nat.eq_zero_of_le_zero hC0.1), Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) hC0.2.2.2⟩
  have hCompEq : simulateQ (restrictAnsAt (spec := SigDdhW) sigDdhAnsBudget) (gdhWInit cfg S b x) =
      (simulateQ (restrictAnsAt (spec := SigDdhW) sigDdhAnsBudget) (gdhInitSpec cfg S b x.1 x.2) >>=
        fun vs0 => pure (vs0, (0, 0))) := by
    unfold gdhWInit
    simp only [simulateQ_bind, simulateQ_pure]
  have hBodyEq : gdhWInitFn.body = .seq (.call 1 idGdhInit [0])
      (seqList [.constNat 2 0, .constNat 3 0, .mkTuple 4 [2, 3], .mkTuple 0 [1, 4]]) := rfl
  rw [hBodyEq, hCompEq]
  refine ShcrEvalBase.EvalOk.conseq
    (ShcrEvalBase.EvalOk.seq hCall fun vs0 e1 c1 h1 => by
      rcases evalPureBlock_gdhWInitTail e1 (gdhVMStateToFVal vs0) h1.1 with ⟨e2, c2, hPB, hE2, hS2, hB2, hQ2, hH2⟩
      exact ShcrEvalBase.EvalOk.of_evalPureBlock
        (post := fun sOut eOut cOut => sOut = (vs0, (0, 0)) ∧ eOut 0 = .tuple [gdhVMStateToFVal vs0, .tuple [.nat 0, .nat 0]] ∧
          cOut.steps = 8 ∧ cOut.bulk = 0 ∧ cOut.q = 0 ∧ cOut.heap = 12)
        hPB ⟨rfl, hE2, hS2, hB2, hQ2, hH2⟩)
    rfl ?_
  rintro sOut e2 c ⟨vs0, e1, c1, c2, ⟨_, hSt, hInv, hVm, hS1, hB1, hQ1, hH1⟩,
    ⟨rfl, hE2, hS2, hB2, hQ2, hH2⟩, rfl⟩
  have hRU0 : GdhRespUsedInv vs0 := fun r hr => by
    have hNil : vs0.stA.st1.sim.base.respSessions = [] :=
      List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hSt.respLen)
    rw [hNil] at hr; cases hr
  refine ⟨⟨?_, ?_, ?_, ?_⟩, Nat.zero_le _, Nat.zero_le _, hE2, hSt, hRU0, hInv, hVm⟩
  · show c1.steps + c2.steps ≤ 100
    rw [hS2]; exact Nat.le_trans (Nat.add_le_add_right hS1 8) (by decide)
  · show c1.bulk + c2.bulk ≤ 0; rw [hB1, hB2]
  · show c1.q + c2.q ≤ 0; rw [hQ1, hQ2]
  · show c1.heap + c2.heap ≤ 160
    rw [hH2]; exact Nat.le_trans (Nat.add_le_add_right hH1 12) (by decide)

private theorem eval_gdhHandle_combined {w n : Nat} (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (hw : 64 ≤ w) (hS : SetupFits32 S)
    (hStepFit : gdhBInit b n +
      32 * max (gdhWOnCost b n (n + 2 ^ 18)).steps (gdhWFinishCost b n (n + 2 ^ 18)).steps + 6 < 2 ^ w)
    {mOn mOff : Nat} (vs : GdhVMState S) (gq : KeyIndQuery S)
    (hmOn : mOn ≤ min b.q_on b.q_total) (hmOff : mOff ≤ min b.q_ro b.q_total)
    (hCap : (isRoQuery gq = true → mOff < min b.q_ro b.q_total) ∧
            (isRoQuery gq = false → mOn < min b.q_on b.q_total))
    (hSt : GdhVMStructInv S mOn mOff vs) (hRU : GdhRespUsedInv vs)
    (hInv : GdhVMInv S mOn mOff (max (2 ^ 17) (n / 9)) vs)
    (hVm : FValVmState 16 (fun i => i == 9) (gdhBInit b n) (shcrMaxB n) (gdhHMax b) (gdhVMStateToFVal vs))
    (hEnc : (BitCodec.encode gq).length ≤ n) :
    let mOn' := if isRoQuery gq then mOn else mOn + 1
    let mOff' := if isRoQuery gq then mOff + 1 else mOff
    ShcrEvalBase.EvalOk (restrictSigDdhHandler gdhLinearHandlerCap0) (gdhWitnessProg cfg S b)
      (2 * min b.q_ro b.q_total + min b.q_on b.q_total + 11)
      gdhHandleFn.body (mkCalleeEnv [gdhVMStateToFVal vs, keyIndQueryToFVal gq])
      (simulateQ (restrictAnsAt (spec := SigDdhW) sigDdhAnsBudget)
        (gdhHandleSpec primSigDdhOp sigSignOp ddhOp cfg b vs gq))
      (fun res e' c =>
        e' 0 = .tuple [gdhVMStateToFVal res.2, keyIndRespToFVal res.1] ∧
        gdhStInv S b n (res.2, (mOn', mOff'))
          (.tuple [gdhVMStateToFVal res.2, .tuple [.nat mOn', .nat mOff']]) ∧
        (isRoQuery gq = true →
          GdhEvalCoreHelpers.CostLe c
            (gdhRoMaxCost 4 1 8 mOn (2 * Nat.log2 (mOff + 1) + 1) (max (2 ^ 17) (n / 9))).q
            (gdhRoMaxCost 4 1 8 mOn (2 * Nat.log2 (mOff + 1) + 1) (max (2 ^ 17) (n / 9))).steps
            (gdhRoMaxCost 4 1 8 mOn (2 * Nat.log2 (mOff + 1) + 1) (max (2 ^ 17) (n / 9))).bulk
            (gdhRoMaxCost 4 1 8 mOn (2 * Nat.log2 (mOff + 1) + 1) (max (2 ^ 17) (n / 9))).heap) ∧
        (isRoQuery gq = false →
          c.steps ≤ 5 + gdhOnlinePoly.eval mOn mOff (shcrMaxB n) ∧
          GdhEvalCoreHelpers.CostLe c
            (gdhOnMaxCost 4 1 8 mOn mOff (max (2 ^ 17) (n / 9))).q
            (gdhOnMaxCost 4 1 8 mOn mOff (max (2 ^ 17) (n / 9))).steps
            (gdhOnMaxCost 4 1 8 mOn mOff (max (2 ^ 17) (n / 9))).bulk
            (gdhOnMaxCost 4 1 8 mOn mOff (max (2 ^ 17) (n / 9))).heap)) := by
  dsimp only
  set mOn' := if isRoQuery gq then mOn else mOn + 1
  set mOff' := if isRoQuery gq then mOff + 1 else mOff
  set fuelIn := 2 * min b.q_ro b.q_total + min b.q_on b.q_total + 11
  have hmOn' : mOn' ≤ min b.q_on b.q_total := by
    cases hR : isRoQuery gq
    · simp only [mOn', hR, Bool.false_eq_true, ↓reduceIte]; exact hCap.2 hR
    · simp only [mOn', hR, ↓reduceIte]; exact hmOn
  have hmOff' : mOff' ≤ min b.q_ro b.q_total := by
    cases hR : isRoQuery gq
    · simp only [mOff', hR, Bool.false_eq_true, ↓reduceIte]; exact hmOff
    · simp only [mOff', hR, ↓reduceIte]; exact hCap.1 hR
  have hQ : Fits w (b.q_total + 1) :=
    Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ 6)))
      hStepFit
  have hProg := gdhProgStaticOk hw cfg S b n hQ
  have hQSmall : FValSmall (gdhBInit b n) (shcrMaxB n) (keyIndQueryToFVal gq) :=
    fvalSmall_keyIndQuery_of_encode (fvalSmallLike_fvalSmall _ _) hS (Nat.le_max_left _ _) (Nat.le_max_right _ _) hEnc
  have hML : shcrMaxB n ≤ max (2 ^ 17) (n / 9) :=
    Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_of_ble_eq_true (rfl)) (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
  have hQBytesLe : queryBytesLe (max (2 ^ 17) (n / 9)) gq :=
    queryBytesLe_of_fvalBytesLe (fvalBytesLe_of_fvalSmall _ (fvalSmall_mono (Nat.le_refl _) hML _ hQSmall))
  have hQBytes : FValBytesLe (shcrMaxB n) (keyIndQueryToFVal gq) := fvalBytesLe_of_fvalSmall _ hQSmall
  have hFuel : gdhHandleFuel mOn mOff gq ≤ fuelIn := by
    unfold gdhHandleFuel
    cases isRoQuery gq
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : mOff + mOn ≤ 2 * min b.q_ro b.q_total + min b.q_on b.q_total :=
        Nat.add_le_add (Nat.le_trans hmOff (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))) hmOn
      exact Nat.add_le_add h1 (by decide : 6 ≤ 11)
    · simp only [↓reduceIte]
      refine Nat.max_le.mpr ⟨?_, ?_⟩
      · exact Nat.add_le_add (Nat.le_trans hmOn (Nat.le_add_left _ _)) (by decide : 5 ≤ 11)
      · exact Nat.add_le_add
          (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_trans (nat_log2_succ_le mOff) hmOff)) (Nat.le_add_right _ _))
          (by decide : 6 ≤ 11)
  have hOUnb := handlesSigDdhOracle_with
    (fun _ _ qc ac => gdhLinearCost qc ac)
    (fun _ _ qc ac => gdhLinearCost qc ac)
    (fun _ _ qc ac => gdhLinearCost qc ac)
  have hEv1Raw := eval_gdhHandleFn hOUnb gdhLinearHandlerUnb_costBounded cfg S b vs hSt hRU gq hFuel
  have hEv2Raw := eval_gdhHandleFn (handlesSigDdhOracle_restrict hOUnb) gdhLinearHandlerUnb_costBounded cfg S b vs hSt hRU gq hFuel
  have hSwap : evalFStmt (restrictSigDdhHandler gdhLinearHandlerCap0) (gdhWitnessProg cfg S b) fuelIn
      gdhHandleFn.body (mkCalleeEnv [gdhVMStateToFVal vs, keyIndQueryToFVal gq]) =
      evalFStmt (restrictSigDdhHandler gdhLinearHandlerUnb) (gdhFProg cfg S b) fuelIn
      gdhHandleFn.body (mkCalleeEnv [gdhVMStateToFVal vs, keyIndQueryToFVal gq]) := by
    rw [evalFStmt_gdh_cap0_eq_unb cfg S b n fuelIn gdhHandleFn.body _ (rfl) (rfl)]
    exact evalFStmt_gdhWitnessProg_prefix _ cfg S b fuelIn gdhHandleFn.body _ (rfl)
  have hEv1 : ShcrEvalBase.EvalOk (restrictSigDdhHandler gdhLinearHandlerCap0) (gdhWitnessProg cfg S b) fuelIn
      gdhHandleFn.body (mkCalleeEnv [gdhVMStateToFVal vs, keyIndQueryToFVal gq])
      (simulateQ (restrictAnsAt (spec := SigDdhW) sigDdhAnsBudget)
        (gdhHandleSpec primSigDdhOp sigSignOp ddhOp cfg b vs gq))
      (fun res e' c =>
        e' 0 = .tuple [gdhVMStateToFVal res.2, keyIndRespToFVal res.1] ∧
        GdhVMStructInv S mOn' mOff' res.2 ∧
        GdhRespUsedInv res.2 ∧
        res.2.roTree.AllKV (fun k _ => k.length ≤ max (2 ^ 17) (n / 9)) ∧
        (isRoQuery gq = true →
          GdhEvalCoreHelpers.CostLe c
            (gdhRoMaxCost 4 1 8 mOn (2 * Nat.log2 (mOff + 1) + 1) (max (2 ^ 17) (n / 9))).q
            (gdhRoMaxCost 4 1 8 mOn (2 * Nat.log2 (mOff + 1) + 1) (max (2 ^ 17) (n / 9))).steps
            (gdhRoMaxCost 4 1 8 mOn (2 * Nat.log2 (mOff + 1) + 1) (max (2 ^ 17) (n / 9))).bulk
            (gdhRoMaxCost 4 1 8 mOn (2 * Nat.log2 (mOff + 1) + 1) (max (2 ^ 17) (n / 9))).heap) ∧
        (isRoQuery gq = false →
          c.steps ≤ 5 + gdhOnlinePoly.eval mOn mOff (shcrMaxB n) ∧
          GdhEvalCoreHelpers.CostLe c
            (gdhOnMaxCost 4 1 8 mOn mOff (max (2 ^ 17) (n / 9))).q
            (gdhOnMaxCost 4 1 8 mOn mOff (max (2 ^ 17) (n / 9))).steps
            (gdhOnMaxCost 4 1 8 mOn mOff (max (2 ^ 17) (n / 9))).bulk
            (gdhOnMaxCost 4 1 8 mOn mOff (max (2 ^ 17) (n / 9))).heap)) := by
    change ShcrEvalBase.EvalOk (restrictSigDdhHandler gdhLinearHandlerUnb) _ _ _ _ _ _ at hEv2Raw
    rcases evalOk_restrict sigDdhAnsBudget hEv1Raw with ⟨m, hm1, hm2, hm3⟩
    change evalFStmt (restrictSigDdhHandler gdhLinearHandlerUnb) _ _ _ _ = _ at hm3
    refine ⟨m, hm1, ?_, hSwap.trans hm3⟩
    intro t ht
    have hP1 := hm2 t ht
    have hSupUnb : some (t.2.1, t.2.2) ∈ support (evalFStmt (restrictSigDdhHandler gdhLinearHandlerUnb)
        (gdhFProg cfg S b) fuelIn gdhHandleFn.body (mkCalleeEnv [gdhVMStateToFVal vs, keyIndQueryToFVal gq])) := by
      rw [hm3, mem_support_map_iff']; exact ⟨t, ht, rfl⟩
    rcases ShcrEvalBase.EvalOk.support_post hEv2Raw _ hSupUnb with ⟨res2, e2, c2, hEqPair, _, hP2⟩
    rcases Prod.mk.inj (Option.some.inj hEqPair) with ⟨rfl, rfl⟩
    have hShort2 := hP2.2.2.2.2 emitShort_primSigDdhShort emitShortSig_sigShort hInv hQBytesLe
    have hRoKeys : t.1.2.roTree.AllKV (fun k _ => k.length ≤ max (2 ^ 17) (n / 9)) := by
      have hBoth := hP1.1.symm.trans hP2.1; simp only [FVal.tuple.injEq, List.cons.injEq] at hBoth
      rw [gdhVMStateToFVal_roTree_eq hBoth.1]; exact avlTree_allKV_mono (fun _ _ h => h.1) hShort2.1.roAllKV
    refine ⟨hP1.1, hP1.2.1, hP1.2.2.1, hRoKeys,
      fun hRo => by have hMC := hShort2.2.2.1; unfold gdhHandleMaxCost at hMC; simpa only [hRo, ↓reduceIte] using hMC,
      fun hNotRo => ⟨eval_gdhHandleFn_online_steps cfg S b n hNotRo hSt hVm hQBytes (by rw [hSwap]; exact hSupUnb),
        by have hMC := hShort2.2.2.1; unfold gdhHandleMaxCost at hMC; simpa only [hNotRo, Bool.false_eq_true, ↓reduceIte] using hMC⟩⟩
  have hGet79 : (gdhWitnessProg cfg S b)[idGdhHandle]? = some gdhHandleFn := by
    rw [gdhWitnessProg_get_lt cfg S b (by decide : idGdhHandle < 81)]; exact GdhEvalBase.gdhFProg_get_handle cfg S b
  have hFn79 : idGdhHandle < Array.size (gdhWitnessProg cfg S b) := by rw [gdhWitnessProg_size]; decide
  have hTyped' := shcr_of_evalOk (evalOk_ret_typed_of_getElem? (callDepth := gdhCallDepth b) (H := gdhHMax b)
    (S_lim := (gdhWOnCost b n (n + 2 ^ 18)).steps) hProg hFn79 hGet79 (by decide)
    (argVals := [gdhVMStateToFVal vs, keyIndQueryToFVal gq]) rfl
    (fun i hi => match i, hi with
      | 0, _ => valRegOk_ofKind hVm
      | 1, _ => { valRegOk_defSmall hQSmall with bytesTagIsBytesOk := fun _ p hp => keyIndQuery_tag9_bytes gq p hp })
    (by dsimp only [needCallDepth, gdhStaticCfg, StaticCfg.effFnRoBudget, StaticCfg.effFnStaticDepth,
          StaticCfg.isAvlGet, StaticCfg.isAvlInsert, gdhCallDepth]
        exact Nat.add_le_add_left (by decide : 7 ≤ 14) (gdhHMax b))
    (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 32 (Nat.le_max_left _ _)) _) 6) hStepFit)
    (evalOk_of_shcr hEv1)
    (fun _ _ c hp => by
      cases hR : isRoQuery gq
      · have hOnC := hp.2.2.2.2.2 hR
        simpa only [Nat.zero_add] using (gdhOnMaxCost_add_le (nIO := n + 2 ^ 18) hmOn hmOff hOnC.1 hOnC.2 (Nat.zero_le 171) (Nat.zero_le 126)).1
      · exact Nat.le_trans (by simpa only [Nat.zero_add] using (gdhRoMaxCost_add_le (nIO := n + 2 ^ 18) hmOn hmOff (hp.2.2.2.2.1 hR) (Nat.zero_le 171) (Nat.zero_le 126)).1)
          (gdhWRoCost_steps_le_gdhWOnCost_steps b n (n + 2 ^ 18))))
  refine ShcrEvalBase.EvalOk.conseq hTyped' rfl ?_
  intro res e' c ⟨⟨hE0, hSt', hRU', hRoKeys', hRoC, hOnC⟩, hVR⟩
  rcases (hVR.kindOk : FValPairVmSmall 16 (fun i => i == 9) (gdhBInit b n + 32 * c.steps) (shcrMaxB n) (gdhHMax b + 1) (e' 0)) with
    ⟨vsV, respV, hPairEq, hVmRaw, _⟩
  rw [hE0] at hPairEq; simp only [FVal.tuple.injEq, List.cons.injEq] at hPairEq; rw [← hPairEq.1] at hVmRaw
  have hVm' := gdhVMState_refresh hS hmOn' hmOff' hSt' hVmRaw
  have hInv' := gdhVMInv_of_struct_and_vmState hSt' hVm' hRoKeys'
  exact ⟨hE0, ⟨hmOn', hmOff', rfl, hSt', hRU', hInv', hVm'⟩, hRoC, hOnC⟩

private theorem evalPureBlock_gdhWShort (env : FEnv) (stVal : FVal) (h0 : env 0 = stVal) :
    ∃ e' c',
      evalPureBlock (seqList [.constUnit 8, .mkTag 8 0 8, .mkTuple 0 [0, 8]]) env = some (e', c') ∧
      e' 0 = .tuple [stVal, keyIndRespToFVal .noneResp] ∧
      c'.steps = 5 ∧ c'.bulk = 0 ∧ c'.q = 0 ∧ c'.heap = 8 := by
  refine ⟨_, _, rfl, ?_, rfl, rfl, rfl, rfl⟩
  simp only [keyIndRespToFVal, List.map, Function.update_self, Function.update_of_ne (by decide : (0 : Nat) ≠ 8), h0]

private theorem evalPureBlock_gdhWTailOn (env : FEnv) (vsV respV : FVal) (mOn mOff : Nat)
    (h2 : env 2 = vsV) (h4 : env 4 = .nat mOn) (h5 : env 5 = .nat mOff) (h10 : env 10 = respV) :
    ∃ e' c', evalPureBlock (seqList [.constNat 7 1, .natOp 4 .add 4 7, .mkTuple 3 [4, 5], .mkTuple 2 [2, 3], .mkTuple 0 [2, 10]]) env = some (e', c') ∧
      e' 0 = .tuple [.tuple [vsV, .tuple [.nat (mOn + 1), .nat mOff]], respV] ∧
      c'.steps = 11 ∧ c'.bulk = 0 ∧ c'.q = 0 ∧ c'.heap = 16 := by
  let eEnd := Function.update (Function.update (Function.update (Function.update (Function.update env 7 (.nat 1))
    4 (.nat (mOn + 1))) 3 (.tuple [.nat (mOn + 1), .nat mOff]))
    2 (.tuple [vsV, .tuple [.nat (mOn + 1), .nat mOff]]))
    0 (.tuple [.tuple [vsV, .tuple [.nat (mOn + 1), .nat mOff]], respV])
  refine ⟨eEnd, { steps := 11, bulk := 0, q := 0, heap := 16 }, ?_, Function.update_self .., rfl, rfl, rfl, rfl⟩
  simp only [seqList, evalPureBlock, evalPureAtom, Syntax.FBinOp.eval, List.map, eEnd, Function.update_self,
    Function.update_of_ne (by decide : (4 : Nat) ≠ 7), Function.update_of_ne (by decide : (5 : Nat) ≠ 4),
    Function.update_of_ne (by decide : (5 : Nat) ≠ 7), Function.update_of_ne (by decide : (2 : Nat) ≠ 3),
    Function.update_of_ne (by decide : (2 : Nat) ≠ 4), Function.update_of_ne (by decide : (2 : Nat) ≠ 7),
    Function.update_of_ne (by decide : (10 : Nat) ≠ 2), Function.update_of_ne (by decide : (10 : Nat) ≠ 3),
    Function.update_of_ne (by decide : (10 : Nat) ≠ 4), Function.update_of_ne (by decide : (10 : Nat) ≠ 7), h2, h4, h5, h10]; rfl

private theorem evalPureBlock_gdhWTailRo (env : FEnv) (vsV respV : FVal) (mOn mOff : Nat)
    (h2 : env 2 = vsV) (h4 : env 4 = .nat mOn) (h5 : env 5 = .nat mOff) (h10 : env 10 = respV) :
    ∃ e' c', evalPureBlock (seqList [.constNat 7 1, .natOp 5 .add 5 7, .mkTuple 3 [4, 5], .mkTuple 2 [2, 3], .mkTuple 0 [2, 10]]) env = some (e', c') ∧
      e' 0 = .tuple [.tuple [vsV, .tuple [.nat mOn, .nat (mOff + 1)]], respV] ∧
      c'.steps = 11 ∧ c'.bulk = 0 ∧ c'.q = 0 ∧ c'.heap = 16 := by
  let eEnd := Function.update (Function.update (Function.update (Function.update (Function.update env 7 (.nat 1))
    5 (.nat (mOff + 1))) 3 (.tuple [.nat mOn, .nat (mOff + 1)]))
    2 (.tuple [vsV, .tuple [.nat mOn, .nat (mOff + 1)]]))
    0 (.tuple [.tuple [vsV, .tuple [.nat mOn, .nat (mOff + 1)]], respV])
  refine ⟨eEnd, { steps := 11, bulk := 0, q := 0, heap := 16 }, ?_, Function.update_self .., rfl, rfl, rfl, rfl⟩
  simp only [seqList, evalPureBlock, evalPureAtom, Syntax.FBinOp.eval, List.map, eEnd, Function.update_self,
    Function.update_of_ne (by decide : (5 : Nat) ≠ 7), Function.update_of_ne (by decide : (4 : Nat) ≠ 5),
    Function.update_of_ne (by decide : (4 : Nat) ≠ 7), Function.update_of_ne (by decide : (2 : Nat) ≠ 3),
    Function.update_of_ne (by decide : (2 : Nat) ≠ 5), Function.update_of_ne (by decide : (2 : Nat) ≠ 7),
    Function.update_of_ne (by decide : (10 : Nat) ≠ 2), Function.update_of_ne (by decide : (10 : Nat) ≠ 3),
    Function.update_of_ne (by decide : (10 : Nat) ≠ 5), Function.update_of_ne (by decide : (10 : Nat) ≠ 7), h2, h4, h5, h10]; rfl

private theorem eval_gdhWHandleFn {w n : Nat} (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (hw : 64 ≤ w) (hS : SetupFits32 S)
    (hStepFit : gdhBInit b n +
      32 * max (gdhWOnCost b n (n + 2 ^ 18)).steps (gdhWFinishCost b n (n + 2 ^ 18)).steps + 6 < 2 ^ w)
    (s : GdhWSt S) (stVal : FVal) (gq : KeyIndQuery S)
    (hStInv : gdhStInv S b n s stVal) (hEnc : (BitCodec.encode gq).length ≤ n) :
    ShcrEvalBase.EvalOk (restrictSigDdhHandler gdhLinearHandlerCap0) (gdhWitnessProg cfg S b)
      (2 * min b.q_ro b.q_total + min b.q_on b.q_total + 12)
      (gdhWHandleFn (min b.q_on b.q_total) (min b.q_ro b.q_total)).body
      (mkCalleeEnv [stVal, keyIndQueryToFVal gq])
      (simulateQ (restrictAnsAt (spec := SigDdhW) sigDdhAnsBudget) (gdhWHandle cfg S b s gq))
      (fun res e' c =>
        costLe c (gdhWHandleCost b n (n + 2 ^ 18) gq) ∧
        ∃ stVal', e' 0 = .tuple [stVal', keyIndRespToFVal res.1] ∧
          gdhStInv S b n res.2 stVal' ∧
          ∃ resp0, res.1 = guardResp resp0) := by
  rcases s with ⟨vs, mOn, mOff⟩
  have hStInvKeep := hStInv
  rcases hStInv with ⟨hmOn, hmOff, hStEq, hSt, hRU, hInv, hVm⟩
  subst hStEq
  rcases keyIndQueryToFVal_tag gq with ⟨t, pay, hQEq, hTEq⟩
  set fuelIn := 2 * min b.q_ro b.q_total + min b.q_on b.q_total + 11
  set mOnCap := min b.q_on b.q_total
  set mOffCap := min b.q_ro b.q_total
  set stVal0 : FVal := .tuple [gdhVMStateToFVal vs, .tuple [.nat mOn, .nat mOff]]
  set env0 := mkCalleeEnv [stVal0, keyIndQueryToFVal gq]
  have hPre : ShcrEvalBase.evalPurePrefix 7 (gdhWHandleFn mOnCap mOffCap).body env0 {} =
      some (
        .ifTrue 8
          (seqList [.constNat 7 mOffCap, .natOp 8 .lt 5 7,
            .ifTrue 8
              (seqList [.call 9 idGdhHandle [2, 1], .getField 2 9 0, .getField 10 9 1,
                .call 10 idGdhGuardResp [10], .constNat 7 1, .natOp 5 .add 5 7,
                .mkTuple 3 [4, 5], .mkTuple 2 [2, 3], .mkTuple 0 [2, 10]])
              (seqList [.constUnit 8, .mkTag 8 0 8, .mkTuple 0 [0, 8]])])
          (seqList [.constNat 7 mOnCap, .natOp 8 .lt 4 7,
            .ifTrue 8
              (seqList [.call 9 idGdhHandle [2, 1], .getField 2 9 0, .getField 10 9 1,
                .call 10 idGdhGuardResp [10], .constNat 7 1, .natOp 4 .add 4 7,
                .mkTuple 3 [4, 5], .mkTuple 2 [2, 3], .mkTuple 0 [2, 10]])
              (seqList [.constUnit 8, .mkTag 8 0 8, .mkTuple 0 [0, 8]])]),
        Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update env0 2 (gdhVMStateToFVal vs)) 3 (.tuple [.nat mOn, .nat mOff]))
          4 (.nat mOn)) 5 (.nat mOff)) 6 (.nat t)) 7 (.nat 9)) 8 (.bool (decide (t = 9))),
        { steps := 7, heap := 6 }) := by
    simp only [gdhWHandleFn, seqList, ShcrEvalBase.evalPurePrefix, evalPureBlock, evalPureAtom,
      env0, stVal0, mkCalleeEnv, hQEq, List.getD, Option.getD, Option.map,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      Function.update_self, Function.update_of_ne (by decide : (0 : Nat) ≠ 2),
      Function.update_of_ne (by decide : (1 : Nat) ≠ 2), Function.update_of_ne (by decide : (1 : Nat) ≠ 3),
      Function.update_of_ne (by decide : (1 : Nat) ≠ 4), Function.update_of_ne (by decide : (1 : Nat) ≠ 5),
      Function.update_of_ne (by decide : (3 : Nat) ≠ 4), Function.update_of_ne (by decide : (6 : Nat) ≠ 7),
      Syntax.FBinOp.eval]
    rfl
  refine ShcrEvalBase.EvalOk.peel_prefix hPre ?_
  set env1 := Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update env0 2 (gdhVMStateToFVal vs)) 3 (.tuple [.nat mOn, .nat mOff]))
    4 (.nat mOn)) 5 (.nat mOff)) 6 (.nat t)) 7 (.nat 9)) 8 (.bool (decide (t = 9)))
  have hDecEq : decide (t = 9) = isRoQuery gq := by
    rw [← hTEq]; cases Nat.decEq t 9 with | isTrue h => simp [h] | isFalse h => simp [h]
  have hGet79 : (gdhWitnessProg cfg S b)[idGdhHandle]? = some gdhHandleFn := by
    rw [gdhWitnessProg_get_lt cfg S b (by decide : idGdhHandle < 81)]; exact GdhEvalBase.gdhFProg_get_handle cfg S b
  have hGet81 : (gdhWitnessProg cfg S b)[idGdhGuardResp]? = some guardRespFn :=
    gdhWitnessProg_get_guardResp cfg S b
  have hBranch : ∀ (capVar : FVar) (cap cur mOn' mOff' : Nat)
      (hCapVar : env1 capVar = .nat cur) (hCapNe7 : capVar ≠ 7)
      (hCompOk : cur < cap → simulateQ (restrictAnsAt (spec := SigDdhW) sigDdhAnsBudget)
          (gdhWHandle cfg S b (vs, mOn, mOff) gq) =
          (simulateQ (restrictAnsAt (spec := SigDdhW) sigDdhAnsBudget)
            (gdhHandleSpec primSigDdhOp sigSignOp ddhOp cfg b vs gq) >>=
            fun res => pure (guardResp res.1, (res.2, (mOn', mOff')))))
      (hCompNo : ¬ cur < cap → simulateQ (restrictAnsAt (spec := SigDdhW) sigDdhAnsBudget)
          (gdhWHandle cfg S b (vs, mOn, mOff) gq) = pure (.noneResp, (vs, (mOn, mOff))))
      (hCombOk : cur < cap →
        ShcrEvalBase.EvalOk (restrictSigDdhHandler gdhLinearHandlerCap0) (gdhWitnessProg cfg S b) fuelIn
          gdhHandleFn.body (mkCalleeEnv [gdhVMStateToFVal vs, keyIndQueryToFVal gq])
          (simulateQ (restrictAnsAt (spec := SigDdhW) sigDdhAnsBudget)
            (gdhHandleSpec primSigDdhOp sigSignOp ddhOp cfg b vs gq))
          (fun res e0 c0 =>
            e0 0 = .tuple [gdhVMStateToFVal res.2, keyIndRespToFVal res.1] ∧
            gdhStInv S b n (res.2, (mOn', mOff')) (.tuple [gdhVMStateToFVal res.2, .tuple [.nat mOn', .nat mOff']]) ∧
            ∀ {wS wH : Nat}, wS ≤ 171 → wH ≤ 126 →
              costLe { steps := wS + c0.steps, bulk := c0.bulk, q := c0.q, heap := wH + c0.heap }
                (gdhWHandleCost b n (n + 2 ^ 18) gq)))
      (hTailOk : ∀ (e5 : FEnv) (vs' : GdhVMState S) (resp' : KeyIndResponse),
        e5 2 = gdhVMStateToFVal vs' → e5 4 = .nat mOn → e5 5 = .nat mOff → e5 10 = keyIndRespToFVal resp' →
        ∃ e6 c6, evalPureBlock (seqList [.constNat 7 1, .natOp capVar .add capVar 7,
            .mkTuple 3 [4, 5], .mkTuple 2 [2, 3], .mkTuple 0 [2, 10]]) e5 = some (e6, c6) ∧
          e6 0 = .tuple [.tuple [gdhVMStateToFVal vs', .tuple [.nat mOn', .nat mOff']], keyIndRespToFVal resp'] ∧
          c6.steps = 11 ∧ c6.bulk = 0 ∧ c6.q = 0 ∧ c6.heap = 16)
      (hShortCost : costLe { steps := 16, bulk := 0, q := 0, heap := 18 } (gdhWHandleCost b n (n + 2 ^ 18) gq)),
      ShcrEvalBase.EvalOk (restrictSigDdhHandler gdhLinearHandlerCap0) (gdhWitnessProg cfg S b) (fuelIn + 1)
        (seqList [.constNat 7 cap, .natOp 8 .lt capVar 7,
          .ifTrue 8
            (seqList [.call 9 idGdhHandle [2, 1], .getField 2 9 0, .getField 10 9 1,
              .call 10 idGdhGuardResp [10], .constNat 7 1, .natOp capVar .add capVar 7,
              .mkTuple 3 [4, 5], .mkTuple 2 [2, 3], .mkTuple 0 [2, 10]])
            (seqList [.constUnit 8, .mkTag 8 0 8, .mkTuple 0 [0, 8]])])
        env1 (simulateQ (restrictAnsAt (spec := SigDdhW) sigDdhAnsBudget) (gdhWHandle cfg S b (vs, mOn, mOff) gq))
        (fun res e' c =>
          costLe ({ steps := 7, heap := 6 } + ({ steps := 1 } + c)) (gdhWHandleCost b n (n + 2 ^ 18) gq) ∧
          ∃ stVal', e' 0 = .tuple [stVal', keyIndRespToFVal res.1] ∧
            gdhStInv S b n res.2 stVal' ∧ ∃ resp0, res.1 = guardResp resp0) := by
    intro capVar cap cur mOn' mOff' hCapVar hCapNe7 hCompOk hCompNo hCombOk hTailOk hShortCost
    have hPreB : ShcrEvalBase.evalPurePrefix 2
        (seqList [.constNat 7 cap, .natOp 8 .lt capVar 7,
          .ifTrue 8
            (seqList [.call 9 idGdhHandle [2, 1], .getField 2 9 0, .getField 10 9 1,
              .call 10 idGdhGuardResp [10], .constNat 7 1, .natOp capVar .add capVar 7,
              .mkTuple 3 [4, 5], .mkTuple 2 [2, 3], .mkTuple 0 [2, 10]])
            (seqList [.constUnit 8, .mkTag 8 0 8, .mkTuple 0 [0, 8]])]) env1 {} =
        some (
          .ifTrue 8
            (seqList [.call 9 idGdhHandle [2, 1], .getField 2 9 0, .getField 10 9 1,
              .call 10 idGdhGuardResp [10], .constNat 7 1, .natOp capVar .add capVar 7,
              .mkTuple 3 [4, 5], .mkTuple 2 [2, 3], .mkTuple 0 [2, 10]])
            (seqList [.constUnit 8, .mkTag 8 0 8, .mkTuple 0 [0, 8]]),
          Function.update (Function.update env1 7 (.nat cap)) 8 (.bool (decide (cur < cap))),
          { steps := 2, heap := 4 }) := by
      simp only [seqList, ShcrEvalBase.evalPurePrefix, evalPureBlock, evalPureAtom,
        Function.update_self, Function.update_of_ne hCapNe7, hCapVar, Syntax.FBinOp.eval]; rfl
    refine ShcrEvalBase.EvalOk.peel_prefix hPreB ?_
    set env2 := Function.update (Function.update env1 7 (.nat cap)) 8 (.bool (decide (cur < cap)))
    by_cases hLt : cur < cap
    · refine ShcrEvalBase.EvalOk.ifTrue_true (by dsimp only [env2]; rw [Function.update_self, decide_eq_true hLt]) ?_
      rw [hCompOk hLt]
      have hArgsEq : List.map env2 [2, 1] = [gdhVMStateToFVal vs, keyIndQueryToFVal gq] := by
        simp only [List.map, env2, env1, env0, mkCalleeEnv, List.getD, Option.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Function.update_self,
          Function.update_of_ne (by decide : (2 : Nat) ≠ 3), Function.update_of_ne (by decide : (2 : Nat) ≠ 4),
          Function.update_of_ne (by decide : (2 : Nat) ≠ 5), Function.update_of_ne (by decide : (2 : Nat) ≠ 6),
          Function.update_of_ne (by decide : (2 : Nat) ≠ 7), Function.update_of_ne (by decide : (2 : Nat) ≠ 8),
          Function.update_of_ne (by decide : (1 : Nat) ≠ 2), Function.update_of_ne (by decide : (1 : Nat) ≠ 3),
          Function.update_of_ne (by decide : (1 : Nat) ≠ 4), Function.update_of_ne (by decide : (1 : Nat) ≠ 5),
          Function.update_of_ne (by decide : (1 : Nat) ≠ 6), Function.update_of_ne (by decide : (1 : Nat) ≠ 7),
          Function.update_of_ne (by decide : (1 : Nat) ≠ 8)]
      have hCall1 : ShcrEvalBase.EvalOk (restrictSigDdhHandler gdhLinearHandlerCap0) (gdhWitnessProg cfg S b) (fuelIn + 1)
          (.call 9 idGdhHandle [2, 1]) env2
          (simulateQ (restrictAnsAt (spec := SigDdhW) sigDdhAnsBudget)
            (gdhHandleSpec primSigDdhOp sigSignOp ddhOp cfg b vs gq))
          (fun res e3 c3 =>
            e3 = Function.update env2 9 (.tuple [gdhVMStateToFVal res.2, keyIndRespToFVal res.1]) ∧
            gdhStInv S b n (res.2, (mOn', mOff')) (.tuple [gdhVMStateToFVal res.2, .tuple [.nat mOn', .nat mOff']]) ∧
            ∃ cIn, c3 = { steps := 4 } + cIn ∧
              ∀ {wS wH : Nat}, wS ≤ 171 → wH ≤ 126 →
                costLe { steps := wS + cIn.steps, bulk := cIn.bulk, q := cIn.q, heap := wH + cIn.heap }
                  (gdhWHandleCost b n (n + 2 ^ 18) gq)) := by
        refine ShcrEvalBase.EvalOk.call (fuel := fuelIn) hGet79 rfl ?_
        rw [hArgsEq]
        exact ShcrEvalBase.EvalOk.conseq (hCombOk hLt) rfl fun res e0 c0 ⟨hE0, hSI', hCB⟩ => ⟨by rw [hE0], hSI', c0, rfl, hCB⟩
      have hSeq1 := ShcrEvalBase.EvalOk.seq hCall1
        (comp2 := fun res => pure (guardResp res.1, (res.2, (mOn', mOff'))))
        (post2 := fun res _ c3 resOut eOut cRest =>
          resOut = (guardResp res.1, (res.2, (mOn', mOff'))) ∧
          eOut 0 = .tuple [.tuple [gdhVMStateToFVal res.2, .tuple [.nat mOn', .nat mOff']],
            keyIndRespToFVal (guardResp res.1)] ∧
          gdhStInv S b n (res.2, (mOn', mOff')) (.tuple [gdhVMStateToFVal res.2, .tuple [.nat mOn', .nat mOff']]) ∧
          ∃ cIn c5 c6, c3 = { steps := 4 } + cIn ∧
            (∀ {wS wH : Nat}, wS ≤ 171 → wH ≤ 126 →
              costLe { steps := wS + cIn.steps, bulk := cIn.bulk, q := cIn.q, heap := wH + cIn.heap }
                (gdhWHandleCost b n (n + 2 ^ 18) gq)) ∧
            cRest = { steps := 2 } + (c5 + c6) ∧
            c5.steps ≤ 143 ∧ c5.bulk = 0 ∧ c5.q = 0 ∧ c5.heap ≤ 100 ∧
            c6.steps = 11 ∧ c6.bulk = 0 ∧ c6.q = 0 ∧ c6.heap = 16)
        (fun res e3 c3 ⟨hE3, hSI', cIn, hC3Eq, hCB⟩ => by
          subst hE3
          have hPeel2 : ShcrEvalBase.evalPurePrefix 2
              (seqList [.getField 2 9 0, .getField 10 9 1,
                .call 10 idGdhGuardResp [10], .constNat 7 1, .natOp capVar .add capVar 7,
                .mkTuple 3 [4, 5], .mkTuple 2 [2, 3], .mkTuple 0 [2, 10]])
              (Function.update env2 9 (.tuple [gdhVMStateToFVal res.2, keyIndRespToFVal res.1])) {} =
              some (
                .seq (.call 10 idGdhGuardResp [10])
                  (seqList [.constNat 7 1, .natOp capVar .add capVar 7,
                    .mkTuple 3 [4, 5], .mkTuple 2 [2, 3], .mkTuple 0 [2, 10]]),
                Function.update (Function.update (Function.update env2 9
                  (.tuple [gdhVMStateToFVal res.2, keyIndRespToFVal res.1]))
                  2 (gdhVMStateToFVal res.2)) 10 (keyIndRespToFVal res.1),
                { steps := 2 }) := by
            simp only [seqList, ShcrEvalBase.evalPurePrefix, evalPureBlock, evalPureAtom, Option.map,
              Function.update_self, Function.update_of_ne (by decide : (9 : Nat) ≠ 2),
              List.getElem?_cons_zero, List.getElem?_cons_succ]; rfl
          refine ShcrEvalBase.EvalOk.peel_prefix hPeel2 ?_
          set env4 := Function.update (Function.update (Function.update env2 9
            (.tuple [gdhVMStateToFVal res.2, keyIndRespToFVal res.1]))
            2 (gdhVMStateToFVal res.2)) 10 (keyIndRespToFVal res.1)
          rcases eval_guardRespFn (restrictSigDdhHandler gdhLinearHandlerCap0) (gdhWitnessProg cfg S b) fuelIn res.1 with
            ⟨eG, cG, hEG0, hGSt, hGBk, hGQ, hGHp, hGEv⟩
          have hCallG : ShcrEvalBase.EvalOk (restrictSigDdhHandler gdhLinearHandlerCap0) (gdhWitnessProg cfg S b) (fuelIn + 1)
              (.call 10 idGdhGuardResp [10]) env4 (pure ())
              (fun _ e5 c5 => e5 = Function.update env4 10 (keyIndRespToFVal (guardResp res.1)) ∧
                c5.steps ≤ 143 ∧ c5.bulk = 0 ∧ c5.q = 0 ∧ c5.heap ≤ 100) := by
            refine ShcrEvalBase.EvalOk.call (fuel := fuelIn) hGet81 rfl ?_
            rw [show List.map env4 [10] = [keyIndRespToFVal res.1] by simp only [List.map, env4, Function.update_self]]
            exact ShcrEvalBase.EvalOk.of_evalFStmt_pure hGEv
              ⟨by rw [hEG0], Nat.add_le_add_left hGSt 3, (Nat.zero_add _).trans hGBk,
               (Nat.zero_add _).trans hGQ, Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) hGHp⟩
          have hSeq2 := ShcrEvalBase.EvalOk.seq hCallG
            (comp2 := fun _ => pure (guardResp res.1, (res.2, (mOn', mOff'))))
            (post2 := fun _ _ _ rOut eOut cOut =>
              rOut = (guardResp res.1, (res.2, (mOn', mOff'))) ∧
              eOut 0 = .tuple [.tuple [gdhVMStateToFVal res.2, .tuple [.nat mOn', .nat mOff']],
                keyIndRespToFVal (guardResp res.1)] ∧
              cOut.steps = 11 ∧ cOut.bulk = 0 ∧ cOut.q = 0 ∧ cOut.heap = 16)
            (fun _ e5 _ ⟨hE5, _, _, _, _⟩ => by
              subst hE5
              rcases hTailOk (Function.update env4 10 (keyIndRespToFVal (guardResp res.1))) res.2 (guardResp res.1)
                (by simp only [env4, Function.update_self, Function.update_of_ne (by decide : (2 : Nat) ≠ 10)])
                (by simp only [env4, env2, env1, Function.update_self,
                  Function.update_of_ne (by decide : (4 : Nat) ≠ 5), Function.update_of_ne (by decide : (4 : Nat) ≠ 6),
                  Function.update_of_ne (by decide : (4 : Nat) ≠ 7), Function.update_of_ne (by decide : (4 : Nat) ≠ 8),
                  Function.update_of_ne (by decide : (4 : Nat) ≠ 9), Function.update_of_ne (by decide : (4 : Nat) ≠ 10),
                  Function.update_of_ne (by decide : (4 : Nat) ≠ 2)])
                (by simp only [env4, env2, env1, Function.update_self,
                  Function.update_of_ne (by decide : (5 : Nat) ≠ 6), Function.update_of_ne (by decide : (5 : Nat) ≠ 7),
                  Function.update_of_ne (by decide : (5 : Nat) ≠ 8), Function.update_of_ne (by decide : (5 : Nat) ≠ 9),
                  Function.update_of_ne (by decide : (5 : Nat) ≠ 10), Function.update_of_ne (by decide : (5 : Nat) ≠ 2)])
                (Function.update_self ..) with ⟨e6, c6, hTail, hE6, hS6, hB6, hQ6, hH6⟩
              exact ShcrEvalBase.EvalOk.of_evalPureBlock hTail ⟨rfl, hE6, hS6, hB6, hQ6, hH6⟩)
          exact ShcrEvalBase.EvalOk.conseq hSeq2 (by simp) fun _ _ _ ⟨_, _, c5, c6, ⟨_, hS5, hB5, hQ5, hH5⟩,
            ⟨hResEq, hEOut, hS6, hB6, hQ6, hH6⟩, hCOut⟩ =>
              ⟨hResEq, hEOut, hSI', cIn, c5, c6, hC3Eq, hCB, by rw [hCOut], hS5, hB5, hQ5, hH5, hS6, hB6, hQ6, hH6⟩)
      refine ShcrEvalBase.EvalOk.conseq hSeq1 rfl ?_
      intro _ _ _ ⟨res, _, _, cRest, _, ⟨hResEq, hEOut, hSI', cIn, c5, c6, hC3Eq, hCB,
        hCRest, hS5, hB5, hQ5, hH5, hS6, hB6, hQ6, hH6⟩, hCTot⟩
      subst hCTot; subst hResEq; subst hC3Eq; rcases hCRest with rfl
      have hSAll : ({ steps := 7, heap := 6 } + ({ steps := 1 } + ({ steps := 2, heap := 4 } +
          ({ steps := 1 } + (({ steps := 4 } + cIn) + ({ steps := 2 } + (c5 + c6)))))) : FCost).steps =
          (7 + 1 + 2 + 1 + 4 + 2 + (c5.steps + c6.steps)) + cIn.steps := by
        change 7 + (1 + (2 + (1 + ((4 + cIn.steps) + (2 + (c5.steps + c6.steps)))))) = _; ac_rfl
      have hBAll : ({ steps := 7, heap := 6 } + ({ steps := 1 } + ({ steps := 2, heap := 4 } +
          ({ steps := 1 } + (({ steps := 4 } + cIn) + ({ steps := 2 } + (c5 + c6)))))) : FCost).bulk = cIn.bulk := by
        change 0 + (0 + (0 + (0 + ((0 + cIn.bulk) + (0 + (c5.bulk + c6.bulk)))))) = cIn.bulk
        rw [hB5, hB6]; simp only [Nat.zero_add, Nat.add_zero]
      have hQAll : ({ steps := 7, heap := 6 } + ({ steps := 1 } + ({ steps := 2, heap := 4 } +
          ({ steps := 1 } + (({ steps := 4 } + cIn) + ({ steps := 2 } + (c5 + c6)))))) : FCost).q = cIn.q := by
        change 0 + (0 + (0 + (0 + ((0 + cIn.q) + (0 + (c5.q + c6.q)))))) = cIn.q
        rw [hQ5, hQ6]; simp only [Nat.zero_add, Nat.add_zero]
      have hHAll : ({ steps := 7, heap := 6 } + ({ steps := 1 } + ({ steps := 2, heap := 4 } +
          ({ steps := 1 } + (({ steps := 4 } + cIn) + ({ steps := 2 } + (c5 + c6)))))) : FCost).heap =
          (6 + 4 + (c5.heap + c6.heap)) + cIn.heap := by
        change 6 + (0 + (4 + (0 + ((0 + cIn.heap) + (0 + (c5.heap + c6.heap)))))) = _
        simp only [Nat.zero_add]; ac_rfl
      have hBound := hCB (wS := 7 + 1 + 2 + 1 + 4 + 2 + (c5.steps + c6.steps)) (wH := 6 + 4 + (c5.heap + c6.heap))
        (by rw [hS6]; exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hS5 11) _) (by decide))
        (by rw [hH6]; exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hH5 16) _) (by decide))
      exact ⟨⟨hSAll ▸ hBound.1, hBAll ▸ hBound.2.1, hQAll ▸ hBound.2.2.1, hHAll ▸ hBound.2.2.2⟩,
        _, hEOut, hSI', res.1, rfl⟩
    · refine ShcrEvalBase.EvalOk.ifTrue_false (by dsimp only [env2]; rw [Function.update_self, decide_eq_false hLt]) ?_
      rw [hCompNo hLt]
      have hE20 : env2 0 = stVal0 := by
        simp only [env2, env1, env0, mkCalleeEnv, List.getD, Option.getD, List.getElem?_cons_zero,
          Function.update_of_ne (by decide : (0 : Nat) ≠ 2), Function.update_of_ne (by decide : (0 : Nat) ≠ 3),
          Function.update_of_ne (by decide : (0 : Nat) ≠ 4), Function.update_of_ne (by decide : (0 : Nat) ≠ 5),
          Function.update_of_ne (by decide : (0 : Nat) ≠ 6), Function.update_of_ne (by decide : (0 : Nat) ≠ 7),
          Function.update_of_ne (by decide : (0 : Nat) ≠ 8)]
      rcases evalPureBlock_gdhWShort env2 stVal0 hE20 with ⟨eS, cS, hPB, hES, hSS, hBS, hQS, hHS⟩
      refine ShcrEvalBase.EvalOk.of_evalPureBlock hPB ⟨?_, stVal0, hES, hStInvKeep, .noneResp, rfl⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · show 7 + (1 + (2 + (1 + cS.steps))) ≤ _; rw [hSS]; exact hShortCost.1
      · show 0 + (0 + (0 + (0 + cS.bulk))) ≤ _; rw [hBS]; exact hShortCost.2.1
      · show 0 + (0 + (0 + (0 + cS.q))) ≤ _; rw [hQS]; exact hShortCost.2.2.1
      · show 6 + (0 + (4 + (0 + cS.heap))) ≤ _; rw [hHS]; exact hShortCost.2.2.2
  cases hRo : isRoQuery gq
  · refine ShcrEvalBase.EvalOk.ifTrue_false (by dsimp only [env1]; rw [Function.update_self, hDecEq, hRo]) ?_
    refine hBranch 4 mOnCap mOn (mOn + 1) mOff
      (by simp only [env1, Function.update_self, Function.update_of_ne (by decide : (4 : Nat) ≠ 5),
        Function.update_of_ne (by decide : (4 : Nat) ≠ 6), Function.update_of_ne (by decide : (4 : Nat) ≠ 7),
        Function.update_of_ne (by decide : (4 : Nat) ≠ 8)]) (by decide)
      (fun hLt => by dsimp only [mOnCap] at hLt; unfold gdhWHandle; simp only [hRo, Bool.false_eq_true, ↓reduceIte, hLt, simulateQ_bind, simulateQ_pure])
      (fun hLt => by dsimp only [mOnCap] at hLt; unfold gdhWHandle; simp only [hRo, Bool.false_eq_true, ↓reduceIte, hLt, simulateQ_pure])
      (fun hLt => by
        have hComb := eval_gdhHandle_combined cfg S b hw hS hStepFit vs gq hmOn hmOff
          ⟨fun h => (by rw [hRo] at h; cases h), fun _ => hLt⟩ hSt hRU hInv hVm hEnc
        simp only [hRo, Bool.false_eq_true, ↓reduceIte] at hComb
        exact ShcrEvalBase.EvalOk.conseq hComb rfl fun res e0 c0 ⟨hE0, hSI', _, hOnC⟩ =>
          ⟨hE0, hSI', fun hwS hwH => by
            unfold gdhWHandleCost; simp only [hRo, Bool.false_eq_true, ↓reduceIte]
            exact gdhOnMaxCost_add_le (nIO := n + 2 ^ 18) hmOn hmOff (hOnC trivial).1 (hOnC trivial).2 hwS hwH⟩)
      (fun e5 vs' resp' h2 h4 h5 h10 =>
        evalPureBlock_gdhWTailOn e5 (gdhVMStateToFVal vs') (keyIndRespToFVal resp') mOn mOff h2 h4 h5 h10)
      (by unfold gdhWHandleCost gdhWOnCost; simp only [hRo, Bool.false_eq_true, ↓reduceIte]
          exact ⟨Nat.le_trans (Nat.le_of_ble_eq_true (rfl : Nat.ble 16 1410300 = true)) (Nat.le_add_left _ _),
            Nat.zero_le _, Nat.zero_le _,
            Nat.le_trans (Nat.le_of_ble_eq_true (rfl : Nat.ble 18 3100 = true)) (Nat.le_add_left _ _)⟩)
  · refine ShcrEvalBase.EvalOk.ifTrue_true (by dsimp only [env1]; rw [Function.update_self, hDecEq, hRo]) ?_
    refine hBranch 5 mOffCap mOff mOn (mOff + 1)
      (by simp only [env1, Function.update_self, Function.update_of_ne (by decide : (5 : Nat) ≠ 6),
        Function.update_of_ne (by decide : (5 : Nat) ≠ 7), Function.update_of_ne (by decide : (5 : Nat) ≠ 8)]) (by decide)
      (fun hLt => by dsimp only [mOffCap] at hLt; unfold gdhWHandle; simp only [hRo, ↓reduceIte, hLt, simulateQ_bind, simulateQ_pure])
      (fun hLt => by dsimp only [mOffCap] at hLt; unfold gdhWHandle; simp only [hRo, ↓reduceIte, hLt, simulateQ_pure])
      (fun hLt => by
        have hComb := eval_gdhHandle_combined cfg S b hw hS hStepFit vs gq hmOn hmOff
          ⟨fun _ => hLt, fun h => (by rw [hRo] at h; cases h)⟩ hSt hRU hInv hVm hEnc
        simp only [hRo, ↓reduceIte] at hComb
        exact ShcrEvalBase.EvalOk.conseq hComb rfl fun res e0 c0 ⟨hE0, hSI', hRoC, _⟩ =>
          ⟨hE0, hSI', fun hwS hwH => by
            unfold gdhWHandleCost; simp only [hRo, ↓reduceIte]
            exact gdhRoMaxCost_add_le (nIO := n + 2 ^ 18) hmOn hmOff (hRoC trivial) hwS hwH⟩)
      (fun e5 vs' resp' h2 h4 h5 h10 =>
        evalPureBlock_gdhWTailRo e5 (gdhVMStateToFVal vs') (keyIndRespToFVal resp') mOn mOff h2 h4 h5 h10)
      (by unfold gdhWHandleCost gdhWRoCost; simp only [hRo, ↓reduceIte]
          exact ⟨Nat.le_trans (Nat.le_of_ble_eq_true (rfl : Nat.ble 16 2107560 = true)) (Nat.le_add_left _ _),
            Nat.zero_le _, Nat.zero_le _,
            Nat.le_trans (Nat.le_of_ble_eq_true (rfl : Nat.ble 18 4214755 = true)) (Nat.le_add_left _ _)⟩)

private theorem gdhFinishFn_noOracle (m : Nat) : noOracleStmtB (gdhFinishFn (effMode m)).body = true := by
  rcases effMode_cases m with hm | hm | hm | hm <;> rw [hm] <;> exact (rfl)

private theorem gdhFinishFn_allowed (m : Nat) : stmtCallsInB allowedGdhFn (gdhFinishFn (effMode m)).body = true := by
  rcases effMode_cases m with hm | hm | hm | hm <;> rw [hm] <;> exact (rfl)

private theorem gdhFinishFn_callsLt81 (m : Nat) : StaticSafety.stmtCallsLt 81 (gdhFinishFn (effMode m)).body = true := by
  rcases effMode_cases m with hm | hm | hm | hm <;> rw [hm] <;> exact (rfl)

private theorem eval_gdhFinish_combined {n mOn mOff fuelIn : Nat} (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (vs : GdhVMState S) (aOut : Bool)
    (hmOn : mOn ≤ min b.q_on b.q_total) (hmOff : mOff ≤ min b.q_ro b.q_total)
    (hFuel : mOff + 2 * mOn + 4 ≤ fuelIn)
    (hSt : GdhVMStructInv S mOn mOff vs)
    (hInv : GdhVMInv S mOn mOff (max (2 ^ 17) (n / 9)) vs)
    (hVm : FValVmState 16 (fun i => i == 9) (gdhBInit b n) (shcrMaxB n) (gdhHMax b) (gdhVMStateToFVal vs)) :
    ShcrEvalBase.EvalOk (restrictSigDdhHandler gdhLinearHandlerCap0) (gdhWitnessProg cfg S b) fuelIn
      (gdhFinishFn (effMode cfg.mode)).body (mkCalleeEnv [gdhVMStateToFVal vs, .bool aOut])
      (simulateQ (restrictAnsAt (spec := SigDdhW) sigDdhAnsBudget) (gdhFinishSpec primSigDdhOp ddhOp cfg vs))
      (fun res e' c =>
        e' 0 = .bytes res ∧
        (BitCodec.encode res).length ≤ gdhOutMaxBits ∧
        costLe { steps := 5 + c.steps, bulk := c.bulk, q := c.q, heap := c.heap }
          (gdhWFinishCost b n (n + 2 ^ 18))) := by
  have hOUnb := handlesSigDdhOracle_with
    (fun _ _ qc ac => gdhLinearCost qc ac)
    (fun _ _ qc ac => gdhLinearCost qc ac)
    (fun _ _ qc ac => gdhLinearCost qc ac)
  have hEv1Raw := eval_gdhFinishFn hOUnb gdhLinearHandlerUnb_costBounded cfg S b hFuel vs hSt aOut
  have hEv2Raw := eval_gdhFinishFn (handlesSigDdhOracle_restrict hOUnb) gdhLinearHandlerUnb_costBounded cfg S b hFuel vs hSt aOut
  have hSwap : evalFStmt (restrictSigDdhHandler gdhLinearHandlerCap0) (gdhWitnessProg cfg S b) fuelIn
      (gdhFinishFn (effMode cfg.mode)).body (mkCalleeEnv [gdhVMStateToFVal vs, .bool aOut]) =
      evalFStmt (restrictSigDdhHandler gdhLinearHandlerUnb) (gdhFProg cfg S b) fuelIn
      (gdhFinishFn (effMode cfg.mode)).body (mkCalleeEnv [gdhVMStateToFVal vs, .bool aOut]) := by
    rw [evalFStmt_gdh_cap0_eq_unb cfg S b n fuelIn _ _ (gdhFinishFn_noOracle cfg.mode) (gdhFinishFn_allowed cfg.mode)]
    exact evalFStmt_gdhWitnessProg_prefix _ cfg S b fuelIn _ _ (gdhFinishFn_callsLt81 cfg.mode)
  have hHandlerEq1 : Compile.restrictOracleHandler sigDdhAnsBudget
      (sigDdhOracleHandlerWith (fun _ _ qc ac => gdhLinearCost qc ac)
        (fun _ _ qc ac => gdhLinearCost qc ac) (fun _ _ qc ac => gdhLinearCost qc ac)) =
      restrictSigDdhHandler gdhLinearHandlerUnb := rfl
  have hHandlerEq2 : restrictSigDdhHandler
      (sigDdhOracleHandlerWith (fun _ _ qc ac => gdhLinearCost qc ac)
        (fun _ _ qc ac => gdhLinearCost qc ac) (fun _ _ qc ac => gdhLinearCost qc ac)) =
      restrictSigDdhHandler gdhLinearHandlerUnb := rfl
  rw [hHandlerEq2] at hEv2Raw
  have hR := evalOk_restrict sigDdhAnsBudget hEv1Raw
  rcases hR with ⟨m, hm1, hm2, hm3⟩
  rw [hHandlerEq1] at hm3
  refine ⟨m, hm1, ?_, hSwap.trans hm3⟩
  intro t ht
  have hP1 := hm2 t ht
  have hSupUnb : some (t.2.1, t.2.2) ∈ support (evalFStmt (restrictSigDdhHandler gdhLinearHandlerUnb)
      (gdhFProg cfg S b) fuelIn (gdhFinishFn (effMode cfg.mode)).body
      (mkCalleeEnv [gdhVMStateToFVal vs, .bool aOut])) := by
    rw [hm3, mem_support_map_iff']; exact ⟨t, ht, rfl⟩
  have hSupCap0 := mem_support_of_eq hSwap hSupUnb
  rcases ShcrEvalBase.EvalOk.support_post hEv2Raw _ hSupUnb with ⟨res2, e2, c2, hEqPair, _, hP2⟩
  rcases Option.some.inj hEqPair with hEqEC
  rcases Prod.mk.inj hEqEC with ⟨rfl, rfl⟩
  have hResEq : t.1 = res2 := by
    have hBoth := hP1.1.symm.trans hP2.1
    exact FVal.bytes.inj hBoth
  have hLen : t.1.length ≤ 2 ^ 14 := hResEq ▸ hP2.2.2.1 emitShort_primSigDdhShort
  have hEncLen : (BitCodec.encode t.1).length ≤ gdhOutMaxBits := by
    rw [WireCodec.bitCodec_encode_bytes_length]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 9 hLen) 1)
      (Nat.le_of_ble_eq_true (rfl : Nat.ble (9 * 2 ^ 14 + 1) 150000 = true))
  have hSteps := eval_gdhFinishFn_steps cfg S b n hSt hVm hSupCap0
  have hCost := hP2.2.2.2 emitShort_primSigDdhShort hInv
  exact ⟨hP1.1, hEncLen, gdhFinishCost_add_le (nIO := n + 2 ^ 18) hmOn hmOff hSteps hCost⟩

private theorem eval_gdhWFinishFn {n : Nat} (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (s : GdhWSt S) (stVal : FVal) (aOut : Bool) (hStInv : gdhStInv S b n s stVal) :
    ShcrEvalBase.EvalOk (restrictSigDdhHandler gdhLinearHandlerCap0) (gdhWitnessProg cfg S b)
      (min b.q_ro b.q_total + 2 * min b.q_on b.q_total + 6)
      gdhWFinishFn.body (mkCalleeEnv [stVal, .bool aOut])
      (simulateQ (restrictAnsAt (spec := SigDdhW) sigDdhAnsBudget) (gdhWFinish cfg s aOut))
      (fun res e' c =>
        costLe c (gdhWFinishCost b n (n + 2 ^ 18)) ∧
        e' 0 = .bytes res ∧
        (BitCodec.encode res).length ≤ gdhOutMaxBits) := by
  rcases s with ⟨vs, mOn, mOff⟩
  rcases hStInv with ⟨hmOn, hmOff, hStEq, hSt, _, hInv, hVm⟩
  subst hStEq
  have hFuel : mOff + 2 * mOn + 4 ≤ min b.q_ro b.q_total + 2 * min b.q_on b.q_total + 5 :=
    Nat.add_le_add (Nat.add_le_add hmOff (Nat.mul_le_mul_left 2 hmOn)) (by decide : 4 ≤ 5)
  have hEv1 := eval_gdhFinish_combined cfg S b vs aOut hmOn hmOff hFuel hSt hInv hVm
  have hGet80 : (gdhWitnessProg cfg S b)[idGdhFinish]? = some (gdhFinishFn (effMode cfg.mode)) := by
    rw [gdhWitnessProg_get_lt cfg S b (by decide : idGdhFinish < 81)]; exact GdhEvalBase.gdhFProg_get_finish cfg S b
  set env0 := mkCalleeEnv [.tuple [gdhVMStateToFVal vs, .tuple [.nat mOn, .nat mOff]], .bool aOut]
  have hPeel1 : ShcrEvalBase.evalPurePrefix 1 gdhWFinishFn.body env0 {} =
      some (.call 0 idGdhFinish [2, 1], Function.update env0 2 (gdhVMStateToFVal vs), { steps := 1 }) := by
    simp only [gdhWFinishFn, seqList, ShcrEvalBase.evalPurePrefix, evalPureBlock, evalPureAtom,
      env0, mkCalleeEnv, List.getD, Option.getD, Option.map, List.getElem?_cons_zero]
    rfl
  refine ShcrEvalBase.EvalOk.peel_prefix hPeel1 ?_
  refine ShcrEvalBase.EvalOk.call (fuel := min b.q_ro b.q_total + 2 * min b.q_on b.q_total + 5) hGet80
    (by rcases effMode_cases cfg.mode with hm | hm | hm | hm <;> rw [hm] <;> rfl) ?_
  have hArgsEq : List.map (Function.update env0 2 (gdhVMStateToFVal vs)) [2, 1] =
      [gdhVMStateToFVal vs, .bool aOut] := by
    simp only [List.map, env0, mkCalleeEnv, List.getD, Option.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Function.update_self, Function.update_of_ne (by decide : (1 : Nat) ≠ 2)]
  rw [hArgsEq]
  refine ShcrEvalBase.EvalOk.conseq hEv1 rfl ?_
  intro res e0 c0 ⟨hE0, hEncLen, hCL⟩
  have hCEq : ({ steps := 1 } + ({ steps := 4 } + c0) : FCost) =
      { steps := 5 + c0.steps, bulk := c0.bulk, q := c0.q, heap := c0.heap } := by
    cases c0 with
    | mk st bk q hp =>
      change ({ steps := 1 + (4 + st), bulk := 0 + (0 + bk), q := 0 + (0 + q), heap := 0 + (0 + hp) } : FCost) =
        { steps := 5 + st, bulk := bk, q := q, heap := hp }
      simp only [Nat.zero_add, ← Nat.add_assoc]
  exact ⟨hCEq ▸ hCL, by rw [Function.update_self, hE0], hEncLen⟩

/-- Complete split-aware 1-stage `FunDriver1Spec` for the GDH FunVM witness program
    `gdhWitnessProg cfg S b`. -/
public def gdhDriver1Spec (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (w n Q_A stepB bulkB qB heapB : Nat)
    (hWin : RAMWordWindow w) (hnMin : ramWireMin ≤ n) (hnHi : n ≤ ramWireMax)
    (hS : SetupFits32 S)
    (hStepFit : gdhBInit b n +
      32 * max (gdhWOnCost b n (n + 2 ^ 18)).steps (gdhWFinishCost b n (n + 2 ^ 18)).steps + 6 <
      2 ^ w) :
    FunDriver1Spec (keyIndSpec S) SigDdhW w n ramWireMin Q_A stepB bulkB qB heapB
      (fun _ => n) sigDdhAnsBudget
      (gdhWInit cfg S b) (gdhWHandle cfg S b) (gdhWFinish cfg) :=
  have hw : 64 ≤ w := hWin.1
  have hFit64 : ∀ {x : Nat}, x < 2 ^ 64 → Fits w x := fun h => Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hw)
  have hQ : Fits w (b.q_total + 1) :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ 6))) hStepFit
  have hProg := gdhProgStaticOk hw cfg S b n hQ
  have hSize : Array.size (gdhWitnessProg cfg S b) = 85 := gdhWitnessProg_size cfg S b
  have hInitId : idGdhWInit < Array.size (gdhWitnessProg cfg S b) := by rw [hSize]; decide
  have hHandleId : idGdhWHandle < Array.size (gdhWitnessProg cfg S b) := by rw [hSize]; decide
  have hFinishId : idGdhWFinish < Array.size (gdhWitnessProg cfg S b) := by rw [hSize]; decide
  have hPairOk : ∀ (s : GdhWSt S) (stVal : FVal), gdhStInv S b n s stVal →
      ValRegOk gdhStaticCfg (gdhBInit b n) (shcrMaxB n) (gdhHMax b) (AReg.ofKind .pairVmSmall) stVal := by
    rintro ⟨vs, mOn, mOff⟩ stVal ⟨hmOn, hmOff, rfl, _, _, _, hVm⟩
    have hBQt : b.q_total + 1 ≤ gdhBInit b n := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    exact valRegOk_ofKind ⟨gdhVMStateToFVal vs, .tuple [.nat mOn, .nat mOff], rfl, hVm,
      ⟨Nat.le_trans hmOn (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.le_succ _) hBQt)),
       Nat.le_trans hmOff (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.le_succ _) hBQt)), trivial⟩⟩
  { p := gdhWitnessProg cfg S b
  , oracleSem := gdhLinearHandlerCap1 (shcrQMax n) (shcrAMax n)
  , inS := gdhInSchema
  , advQS := keyIndQuerySchema S
  , advAS := keyIndRespSchema
  , outS := gdhOutSchema
  , advAMaxBits := n + shcrRespMaxBits
  , outMaxBits := gdhOutMaxBits
  , maxAnsWords := shcrMaxAnsWords n
  , initId := idGdhWInit
  , handleId := idGdhWHandle
  , finishId := idGdhWFinish
  , initFuel := 2
  , handleFuel := 2 * min b.q_ro b.q_total + min b.q_on b.q_total + 12
  , finishFuel := min b.q_ro b.q_total + 2 * min b.q_on b.q_total + 6
  , callDepth := gdhCallDepth b
  , initCost := gdhWInitCost
  , handleCost := gdhWHandleCost b n (n + 2 ^ 18)
  , finishCost := gdhWFinishCost b n (n + 2 ^ 18)
  , stInv := gdhStInv S b n
  , inVal := bytesPairToFVal
  , qVal := keyIndQueryToFVal
  , hProgWF := gdhWitnessProg_wf hw cfg S b hQ
  , hSize := by rw [hSize]; exact hFit64 (by decide)
  , hRegs := Nat.lt_of_le_of_lt (Nat.add_le_add (gdhWitnessProg_progMaxOwnRegs cfg S b) (Nat.le_of_eq (gdhWitnessProg_progMaxLocals cfg S b))) (by decide)
  , hCodeFit := gdhWitnessProg_codeFit hw cfg S b
  , hOracle := by rw [gdhWitnessProg_progStepMult]; exact oracleHandlerSoundOnAns_gdhLinearCap1 hWin hnHi
  , hInitId := hInitId
  , hInitArity := prog_arity_of_getElem? hInitId (gdhWitnessProg_get_wInit cfg S b)
  , hHandleId := hHandleId
  , hHandleArity := prog_arity_of_getElem? hHandleId (gdhWitnessProg_get_wHandle cfg S b)
  , hFinishId := hFinishId
  , hFinishArity := prog_arity_of_getElem? hFinishId (gdhWitnessProg_get_wFinish cfg S b)
  , hInS := gdhInSchema_fitsW w
  , hAdvQS := keyIndQuerySchema_fitsW hw hS
  , hAdvAS := keyIndRespSchema_fitsW hw
  , hOutS := gdhOutSchema_fitsW w
  , hScFit := Nat.lt_of_le_of_lt (Nat.add_le_add_left (gdh_drv1CodecRegs_le S) _) (by decide)
  , hDrvLen := gdh_drv1Entry_len_fit hw S
  , hFitAdvA := Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add_right hnHi 40000) (Nat.sub_le_sub_right hWin.2 1)) (hFit64 (by decide))
  , hFitAdvAW := Nat.lt_of_le_of_lt (Nat.le_trans (wordsFor_mono_anti (by decide : 1 ≤ 64) hw (Nat.add_le_add_right hnHi 40000))
      (wordsFor_le_div64_succ (by decide : 64 ≤ 64))) (hFit64 (by decide))
  , hFitOut := Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.sub_le_sub_right hWin.2 1) 150000) (hFit64 (by decide))
  , hFitOutW := Nat.lt_of_le_of_lt (Nat.le_trans (wordsFor_mono_anti (by decide : 1 ≤ 64) hw (Nat.le_refl _))
      (wordsFor_le_div64_succ (by decide : 64 ≤ 64))) (hFit64 (by decide))
  , hInCodec := fun x hEnc => by
      have hx := bytesPair_div9_of_encode_le hEnc
      simpa using decodeW_gdhIn_encode (Nat.le_trans (by decide : 20 ≤ 64) hw) x
        (Nat.lt_of_le_of_lt hx.1 (hFit64 (by decide))) (Nat.lt_of_le_of_lt hx.2 (hFit64 (by decide))) []
  , hQCodec := fun q hEnc => by
      have hQSmall := fvalSmall_keyIndQuery_of_encode (fvalSmallLike_fvalSmall (gdhBInit b n) (shcrMaxB n)) hS (Nat.le_max_left _ _) (Nat.le_max_right _ _) hEnc
      have hQBL := queryBytesLe_of_fvalBytesLe (fvalBytesLe_of_fvalSmall _ (fvalSmall_mono (Nat.le_refl _)
        (Nat.max_le.mpr ⟨Nat.le_trans (by decide : 16384 ≤ 2 ^ 17) (Nat.le_max_left _ _), Nat.le_max_right _ _⟩) _ hQSmall))
      have hMaxBFit : Fits w (max (2 ^ 17) (n / 9)) :=
        Nat.lt_of_le_of_lt (Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.div_le_div_right hnHi) (Nat.le_max_right _ _)⟩) (hFit64 (by decide))
      exact ⟨by simpa using decodeW_encode (ShcrEntryEval.keyIndQueryToFVal_fitsW hw hS hMaxBFit hQBL) (encode_keyIndQuery q) [], encode_keyIndQuery q⟩
  , hInitOk := fun x hEnc => by
      have hx := bytesPair_div9_of_encode_le hEnc
      refine funCallOk_of_evalOk_zero_of_getElem? (H := gdhHMax b) hProg primSigDdhSpec_shortAnsAt_nonempty
        hInitId (gdhWitnessProg_get_wInit cfg S b) (by decide) rfl
        (fun i hi => match i with
          | 0 => valRegOk_defSmall
            ⟨Nat.le_trans (Nat.le_trans hx.1 (by decide : ramWireMin / 9 ≤ 16384)) (Nat.le_max_left _ _),
             Nat.le_trans (Nat.le_trans hx.2 (by decide : ramWireMin / 9 ≤ 16384)) (Nat.le_max_left _ _), trivial⟩
          | _ + 1 => absurd hi (by simp))
        (by dsimp only [needCallDepth, gdhStaticCfg, StaticCfg.effFnRoBudget, StaticCfg.effFnStaticDepth, StaticCfg.isAvlGet, StaticCfg.isAvlInsert, gdhCallDepth]
            exact Nat.le_trans (by decide : 5 ≤ 14) (Nat.le_add_left 14 (gdhHMax b)))
        (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 32
          (Nat.le_trans (Nat.le_trans (Nat.le_of_ble_eq_true (rfl : Nat.ble 100 1410300 = true)) (Nat.le_add_left _ _)) (Nat.le_max_left _ _))) _) 6) hStepFit)
        (evalOk_of_shcr (eval_gdhWInitFn cfg S b hw hS hStepFit x hEnc))
        (fun _ _ _ hp => by rw [addQCost_zero_id]; exact hp)
  , hHandleOk := fun s stVal gq hStInv hEnc => by
      have hQSmall := fvalSmall_keyIndQuery_of_encode (fvalSmallLike_fvalSmall (gdhBInit b n) (shcrMaxB n)) hS (Nat.le_max_left _ _) (Nat.le_max_right _ _) hEnc
      have hLe : (gdhWHandleCost b n (n + 2 ^ 18) gq).steps ≤ (gdhWOnCost b n (n + 2 ^ 18)).steps := by
        unfold gdhWHandleCost; cases isRoQuery gq
        · exact Nat.le_refl _
        · exact gdhWRoCost_steps_le_gdhWOnCost_steps b n (n + 2 ^ 18)
      refine funCallOk_of_evalOk_zero_of_getElem? (H := gdhHMax b) hProg primSigDdhSpec_shortAnsAt_nonempty
        hHandleId (gdhWitnessProg_get_wHandle cfg S b) (by decide) rfl
        (fun i hi => match i with
          | 0 => hPairOk s stVal hStInv
          | 1 => { valRegOk_defSmall hQSmall with bytesTagIsBytesOk := fun _ p hp => keyIndQuery_tag9_bytes gq p hp }
          | _ + 2 => absurd hi (by simp))
        (by dsimp only [needCallDepth, gdhStaticCfg, StaticCfg.effFnRoBudget, StaticCfg.effFnStaticDepth, StaticCfg.isAvlGet, StaticCfg.isAvlInsert, gdhCallDepth]
            exact Nat.add_le_add_left (by decide : 8 ≤ 14) (gdhHMax b))
        (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 32 (Nat.le_trans hLe (Nat.le_max_left _ _))) _) 6) hStepFit)
        (evalOk_of_shcr (eval_gdhWHandleFn cfg S b hw hS hStepFit s stVal gq hStInv hEnc))
        (fun res _ _ hp => by
          rcases hp with ⟨hCost, stVal', hE0, hStInv', resp0, hRespEq⟩
          rw [addQCost_zero_id]
          exact ⟨hCost, stVal', keyIndRespToFVal res.1, BitCodec.encode res.1, hE0, hStInv',
            by rw [hRespEq]; exact guardResp_shortAnsAt hnMin gq resp0, encode_keyIndResp res.1, rfl,
            by rw [hRespEq]; exact Nat.add_le_add hEnc (bitCodec_encode_guardResp_le resp0)⟩)
  , hFinishOk := fun s stVal aOut hStInv => by
      refine funCallOk_of_evalOk_zero_of_getElem? (H := gdhHMax b) hProg primSigDdhSpec_shortAnsAt_nonempty
        hFinishId (gdhWitnessProg_get_wFinish cfg S b) (by decide) rfl
        (fun i hi => match i with
          | 0 => hPairOk s stVal hStInv
          | 1 => valRegOk_defSmall trivial
          | _ + 2 => absurd hi (by simp))
        (by dsimp only [needCallDepth, gdhStaticCfg, StaticCfg.effFnRoBudget, StaticCfg.effFnStaticDepth, StaticCfg.isAvlGet, StaticCfg.isAvlInsert, gdhCallDepth]
            exact Nat.le_trans (by decide : 5 ≤ 14) (Nat.le_add_left 14 (gdhHMax b)))
        (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 32 (Nat.le_max_right _ _)) _) 6) hStepFit)
        (evalOk_of_shcr (eval_gdhWFinishFn cfg S b s stVal aOut hStInv))
        (fun y _ _ hp => by rcases hp with ⟨hCost, hE0, hLen⟩; rw [addQCost_zero_id]; exact ⟨hCost, by rw [hE0]; exact encode_gdhOut_eq y, hLen⟩) }

public theorem gdhDriver1Spec_p (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (w n Q_A stepB bulkB qB heapB : Nat) (hWin hnMin hnHi hS hStepFit) :
    (gdhDriver1Spec cfg S b w n Q_A stepB bulkB qB heapB hWin hnMin hnHi hS hStepFit).p =
      gdhWitnessProg cfg S b := by unfold gdhDriver1Spec; rfl

public theorem gdhDriver1Spec_inS (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (w n Q_A stepB bulkB qB heapB : Nat) (hWin hnMin hnHi hS hStepFit) :
    (gdhDriver1Spec cfg S b w n Q_A stepB bulkB qB heapB hWin hnMin hnHi hS hStepFit).inS =
      gdhInSchema := by unfold gdhDriver1Spec; rfl

public theorem gdhDriver1Spec_advQS (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (w n Q_A stepB bulkB qB heapB : Nat) (hWin hnMin hnHi hS hStepFit) :
    (gdhDriver1Spec cfg S b w n Q_A stepB bulkB qB heapB hWin hnMin hnHi hS hStepFit).advQS =
      keyIndQuerySchema S := by unfold gdhDriver1Spec; rfl

public theorem gdhDriver1Spec_advAS (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (w n Q_A stepB bulkB qB heapB : Nat) (hWin hnMin hnHi hS hStepFit) :
    (gdhDriver1Spec cfg S b w n Q_A stepB bulkB qB heapB hWin hnMin hnHi hS hStepFit).advAS =
      keyIndRespSchema := by unfold gdhDriver1Spec; rfl

public theorem gdhDriver1Spec_outS (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (w n Q_A stepB bulkB qB heapB : Nat) (hWin hnMin hnHi hS hStepFit) :
    (gdhDriver1Spec cfg S b w n Q_A stepB bulkB qB heapB hWin hnMin hnHi hS hStepFit).outS =
      gdhOutSchema := by unfold gdhDriver1Spec; rfl

public theorem gdhDriver1Spec_advAMaxBits (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (w n Q_A stepB bulkB qB heapB : Nat) (hWin hnMin hnHi hS hStepFit) :
    (gdhDriver1Spec cfg S b w n Q_A stepB bulkB qB heapB hWin hnMin hnHi hS hStepFit).advAMaxBits =
      n + shcrRespMaxBits := by unfold gdhDriver1Spec; rfl

public theorem gdhDriver1Spec_outMaxBits (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (w n Q_A stepB bulkB qB heapB : Nat) (hWin hnMin hnHi hS hStepFit) :
    (gdhDriver1Spec cfg S b w n Q_A stepB bulkB qB heapB hWin hnMin hnHi hS hStepFit).outMaxBits =
      gdhOutMaxBits := by unfold gdhDriver1Spec; rfl

public theorem gdhDriver1Spec_maxAnsWords (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (w n Q_A stepB bulkB qB heapB : Nat) (hWin hnMin hnHi hS hStepFit) :
    (gdhDriver1Spec cfg S b w n Q_A stepB bulkB qB heapB hWin hnMin hnHi hS hStepFit).maxAnsWords =
      shcrMaxAnsWords n := by unfold gdhDriver1Spec; rfl

public theorem gdhDriver1Spec_initId (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (w n Q_A stepB bulkB qB heapB : Nat) (hWin hnMin hnHi hS hStepFit) :
    (gdhDriver1Spec cfg S b w n Q_A stepB bulkB qB heapB hWin hnMin hnHi hS hStepFit).initId =
      idGdhWInit := by unfold gdhDriver1Spec; rfl

public theorem gdhDriver1Spec_handleId (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (w n Q_A stepB bulkB qB heapB : Nat) (hWin hnMin hnHi hS hStepFit) :
    (gdhDriver1Spec cfg S b w n Q_A stepB bulkB qB heapB hWin hnMin hnHi hS hStepFit).handleId =
      idGdhWHandle := by unfold gdhDriver1Spec; rfl

public theorem gdhDriver1Spec_finishId (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (w n Q_A stepB bulkB qB heapB : Nat) (hWin hnMin hnHi hS hStepFit) :
    (gdhDriver1Spec cfg S b w n Q_A stepB bulkB qB heapB hWin hnMin hnHi hS hStepFit).finishId =
      idGdhWFinish := by unfold gdhDriver1Spec; rfl

public theorem gdhDriver1Spec_callDepth (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (w n Q_A stepB bulkB qB heapB : Nat) (hWin hnMin hnHi hS hStepFit) :
    (gdhDriver1Spec cfg S b w n Q_A stepB bulkB qB heapB hWin hnMin hnHi hS hStepFit).callDepth =
      gdhCallDepth b := by unfold gdhDriver1Spec; rfl

public theorem gdhDriver1Spec_initCost (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (w n Q_A stepB bulkB qB heapB : Nat) (hWin hnMin hnHi hS hStepFit) :
    (gdhDriver1Spec cfg S b w n Q_A stepB bulkB qB heapB hWin hnMin hnHi hS hStepFit).initCost =
      gdhWInitCost := by unfold gdhDriver1Spec; rfl

public theorem gdhDriver1Spec_handleCost (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (w n Q_A stepB bulkB qB heapB : Nat) (hWin hnMin hnHi hS hStepFit) :
    (gdhDriver1Spec cfg S b w n Q_A stepB bulkB qB heapB hWin hnMin hnHi hS hStepFit).handleCost =
      gdhWHandleCost b n (n + 2 ^ 18) := by unfold gdhDriver1Spec; rfl

public theorem gdhDriver1Spec_finishCost (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (w n Q_A stepB bulkB qB heapB : Nat) (hWin hnMin hnHi hS hStepFit) :
    (gdhDriver1Spec cfg S b w n Q_A stepB bulkB qB heapB hWin hnMin hnHi hS hStepFit).finishCost =
      gdhWFinishCost b n (n + 2 ^ 18) := by unfold gdhDriver1Spec; rfl

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhWitnessDriver
