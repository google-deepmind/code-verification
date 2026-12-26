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
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrWitnessProg -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigProg -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigEvalBase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigListEval -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigDispatchEval -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigWitnessProg -- proof-setup: allow-public-import

import Computational.Proofs.WordRAMVM.FunVM.Compile
import Computational.Proofs.WordRAMVM.FunVM.CompileOps
import Computational.Proofs.WordRAMVM.FunVM.DriverBase
import Computational.Proofs.WordRAMVM.FunVM.StaticCost
import Computational.Proofs.WordRAMVM.FunVM.StaticSafety
import Computational.Proofs.WordRAMVM.FunVM.WireCodec
import Computational.Proofs.WordRAMVM.FunVM.WireCodecRT
import Computational.Proofs.WordRAMVM.FunVM.Lib.Avl
import Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.BudgetDom
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigAcceptFinishEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigDdhMatchEval

/-!
# Sig Witness Driver (`FunDriver1Spec` via `StaticSafety` + Tiered `Cost5`)

Constructs the 1-stage `FunDriver1Spec` (`sigDriver1Spec`) for the `GapSigEufCma`
reduction (`sigWitnessProg`):
1. Tiered oracle handler `sigTieredOracleHandler` charging exact per-tier RAM
   codec costs (Tier 1 `guardDdh`, Tier 2a 32-byte `isCanonical`, Tier 2b `pow8` /
   1-arg `Prim`, Tier 3 general `Prim`/`Sig`), proved `OracleHandlerSoundOnAns`.
2. Domain-agnostic `FunVM.StaticSafety` instantiation (`sigStaticCfg`) verified
   by a single `(rfl)` over all 84 functions of `sigWitnessProg`.
3. `SameTree` + computable `Cost5` analyzer lifting `SigDispatchEval.eval_sigHandleFn`
   (at `sigDdhOracleHandlerZero`) to `sigTieredOracleHandlerCap` with tight step,
   bulk, query, and heap bounds fitting `pqxdhTimeH` and `pqxdhAddrBudget`.
4. `FunCallOk` proofs for `sigWInitFn`, `sigWHandleFn`, `sigWFinishFn` assembling
   `public def sigDriver1Spec`.
-/

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigWitnessDriver

open _root_.MainSecurity (BitCodec Fits ShortAnsAt LawfulBitCodec wordsFor
  eqOnAnsAt restrictAnsAt specAnsAt supportAnsAt)
open _root_.SignalPqxdh (Setup QueryBudget KeyIndQuery KeyIndResponse keyIndSpec Bytes
  PrimQuery SigQuery DdhQuery primSpec)
open _root_.SignalPqxdh.Security (parseRoSecrets)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 ramWireMin)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FVal FVar FEnv FStmt FFunc FProg FCost
  WireSchema OracleHandler evalFStmt mkCalleeEnv evalPureAtom)
open Computational.Proofs.WordRAMVM.FunVM.Compile (OracleHandlerSoundOnAns oracleSteps oracleBulk
  oracleHeap progStepMult progMaxLocals progMaxOwnRegs restrictOracleHandler)
open Computational.Proofs.WordRAMVM.FunVM.CompileOps (costLe)
open Computational.Proofs.WordRAMVM.FunVM.DriverBase (FunCallOk drvScratch)
open Computational.Proofs.WordRAMVM.FunVM.Driver1 (FunDriver1Spec)
open Computational.Proofs.WordRAMVM.FunVM.StaticSafety (StaticCfg AReg VKind VKindOk ValRegOk
  FValSmall FValNatOnly FValVmState FValPairVmSmall FValOracleResp2 AvlValOk
  ProgStaticOk OracleTransferOk LeafFnOk StmtRefines FFuncRefines
  checkListAux checkListAux_sound checkGenericFn needCallDepth addQCost mapAddQ
  wireSchemaEqb wireSchemaEqb_refl wireSchemaEqb_eq EvalOk
  funCallOk_of_evalOk_zero evalOk_ret_typed valRegOk_ofKind valRegOk_defSmall
  fvalSmall_mono fvalSmall_of_natOnly fvalVmState_of_natOnly fvalVmState_mono
  wordsFor_mono_anti decHeapBound_mono fits_add_sub_one_of_lt_pow)
open Computational.Proofs.WordRAMVM.FunVM.WireCodec (encode decode decodeW decodeW_encode)
open Computational.Proofs.WordRAMVM.FunVM.WireCodecRT (encStepBase encStepPerBit decStepBase
  decStepPerBit decHeapBound)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (AvlTree HasAvlFns)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (primQueryToFVal primAnsToFVal
  primQueryCap primAnsCap primQueryArgs primQueryTag primRespToFVal bytesPairToFVal
  optToFVal primQueryPayToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.BudgetDom (FValSmallLike
  fvalSmall_keyIndQuery_of_encode bytes_len_div9_of_encode_le bytesPair_div9_of_encode_le
  bundle_div9_of_encode_le hdr_div9_of_encode_le wordsFor_le_div64_succ)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (SigDdhW sigDdhAnsBudget
  primSigDdhQuerySchema primSigDdhRespSchema sigInSchema sigOutSchema
  sigInSchema_fitsW sigOutSchema_fitsW primSigDdhQuerySchema_fitsW primSigDdhRespSchema_fitsW
  primSigDdhQueryToFVal fvalToPrimSigDdhQuery primSigDdhRespToFVal
  encode_primSigDdhQuery_eq bitCodec_decode_primSigDdhQuery_encode decodeW_primSigDdhResp_encode
  decodeW_sigIn_encode encode_sigOut_eq
  sigQueryCap sigAnsCap ddhQueryCap ddhAnsCap sigDdhQueryCap sigDdhAnsCap
  encode_sigDdhQuery_length_le encode_sigDdhSigma_length_le
  primSigDdhSpec_shortAnsAt_nonempty primSigDdhRespToFVal_fitsW
  primSigDdhOp sigSignOp ddhOp emitPrimSigDdhShort emitSigShort emitDdhShort
  sigDdhOracleHandlerZero handlesSigDdhOracle_zero handlesSigDdhOracle_restrict
  restrictSigDdhHandler primSigDdhFnOf primSigDdhOverhead sigSignOracleFn sigSignOverhead
  guardDdhOracleFn guardDdhOverhead
  shortAns_sigDdh_prim_iff shortAns_sigDdh_sig_len)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (keyIndQuerySchema
  keyIndRespSchema keyIndQueryToFVal keyIndRespToFVal encode_keyIndQuery encode_keyIndResp
  keyIndQuerySchema_fitsW keyIndRespSchema_fitsW avlBaseId cryptoBaseId)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval (isRoQuery queryBytesLe
  respBytesLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrWitnessProg (shcrMaxB shcrQMax
  shcrAMax shcrMaxAnsWords shcrRespMaxBits guardResp bitCodec_encode_guardResp_le
  guardResp_shortAnsAt eval_guardRespFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigProg (sigFProg effTargetOrd
  idSigInit idSigHandle idSigFinish sigInitFn sigHandleFn sigFinishFn sigHandleInitPrinFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigEvalBase (SigVMState sigVMStateToFVal
  SigVMInv SigVMStructInv SigShadowInv fgPoSToFVal fgPatchEntryToFVal fgSessEntryToFVal
  advKeyPowToFVal roTreeValToFVal sigFProg_get_init sigFProg_get_handle sigFProg_get_finish)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigAcceptFinishEval (SigRespUsedInv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigListEval (sigInitSpec sigFinishSpec
  eval_sigInitFn eval_sigFinishFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigDispatchEval (sigHandleSpec
  sigHandleCostOk sigInitSpec_respUsedInv eval_sigHandleFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigWitnessProg (idSigGuardResp
  idSigWInit idSigWHandle idSigWFinish sigOutMaxBits sigWInitFn sigWHandleFn sigWFinishFn
  sigWitnessProg sigWitnessProg_size sigWitnessProg_get_lt sigWitnessProg_get_guardResp
  sigWitnessProg_get_wInit sigWitnessProg_get_wHandle sigWitnessProg_get_wFinish
  sigWitnessProg_hasAvlFns sigWitnessProg_wf sigWitnessProg_progMaxLocals
  sigWitnessProg_progStepMult sigWitnessProg_progMaxOwnRegs sigWitnessProg_codeFit
  evalFStmt_sigWitnessProg_prefix sig_drv1CodecRegs_le sig_drv1Entry_len_fit)
open Computational.Proofs.WordRAMVM.FunVM.StaticCost (SameTree OptRel freeM_map_map
  evalOk_of_prog_eq evalOk_of_oh_eq evalOk_mono evalOk_ifTrue_true evalOk_ifTrue_false
  evalOk_seq_pureAtom evalOk_restrict evalOk_of_shcr addQCost_zero_id mapAddQ_zero_eq_id
  isPureSeq evalPureStmt evalFStmt_eq_evalPureStmt evalFStmt_seq_pure evalFStmt_seq_none
  evalFStmt_seq_assoc evalFStmt_seq_congr_right evalFStmt_reassoc_oracle
  evalFStmt_eq_of_q_zero evalFStmt_avl_ok mem_support_fOptBind_some mem_support_fOptMap_some
  FValBytesLe FValBytesLeList fvalBytesLeList_iff fvalBytesLe_of_fvalSmall
  fvalSmallLike_fvalBytesLe fvalSmallLike_fvalSmall queryBytesLe_of_fvalBytesLe
  fvalStateFields_bytesLe VmLayout VmLayoutWf AbsKind FValVmBytesLe AbsKindOk absKindOk_le
  getKind EnvOk CostAlg repeatCost CostRelSpec stepStmt stepStmt_sound
  argsLeAux argsLeAux_sound IdTree buildTbl buildTbl_sound tblLookup TblSound
  primSigDdh_codec_bounds fvalToPrimSigDdhQuery_eq fvalOracleResp2_primSigDdh
  isFixedAnsPrimSC fvalSmall_of_shortAns_prim
  sigDdhRangeNE sigDdhOracleHandlerZero_q_pos emitShort_primSigDdhShort
  liftPrimOracleStmt_pure natMax natMax_le_left natMax_le_right
  nat_log2_succ_le two_mul_add_one_le_pow2 add_div_le_div_add div64_mul_le nat_div64_mul_le
  SigDdhOracleOk evalFStmt_liftPrim1_sameTree evalFStmt_liftPrim2_sameTree
  evalFStmt_liftPrim3_sameTree evalFStmt_sigSignOracle_sameTree evalFStmt_guardDdhOracle_sameTree
  wordsFor_le_add_sub_one nine_mul_shcrMaxB_le shcrQMax_le_five_nIO shcrAMax_le_five_nIO
  fvalNatOnlyList_iff avlTree_allKV_mono avlTree_toFVal_natOnly fvalNatOnly_sessionId)

/-! ### 1. Transducer functions, state representation, and cost bounds -/

public abbrev SigWSt (S : Setup) : Type :=
  SigVMState S × Nat × Nat

@[expose] public def sigWInit (targetOrd : Nat) (S : Setup) (b : QueryBudget) (pk : Bytes) :
    OracleComp (unifSpec + SigDdhW) (SigWSt S) := do
  let vs ← sigInitSpec targetOrd S b pk
  pure (vs, 0, 0)

@[expose] public def sigWHandle (targetOrd : Nat) (S : Setup) (b : QueryBudget)
    (s : SigWSt S) (gq : KeyIndQuery S) :
    OracleComp (unifSpec + SigDdhW) (KeyIndResponse × SigWSt S) :=
  let (vs, mOn, mOff) := s
  let mOnCap := min b.q_on b.q_total
  let mOffCap := min b.q_ro b.q_total
  if isRoQuery gq then
    if mOff < mOffCap then do
      let (vs', r) ← sigHandleSpec primSigDdhOp sigSignOp ddhOp (effTargetOrd targetOrd b) vs gq
      pure (guardResp r, (vs', mOn, mOff + 1))
    else
      pure (.noneResp, (vs, mOn, mOff))
  else
    if mOn < mOnCap then do
      let (vs', r) ← sigHandleSpec primSigDdhOp sigSignOp ddhOp (effTargetOrd targetOrd b) vs gq
      pure (guardResp r, (vs', mOn + 1, mOff))
    else
      pure (.noneResp, (vs, mOn, mOff))

@[expose] public def sigWFinish {S : Setup} (s : SigWSt S) (aOut : Bool) :
    OracleComp (unifSpec + SigDdhW) (Bytes × Bytes) :=
  sigFinishSpec s.1 aOut

public abbrev sigHMax (b : QueryBudget) : Nat :=
  2 * Nat.log2 (min b.q_ro b.q_total + min b.q_on b.q_total + 1) + 1

public abbrev sigBInit (b : QueryBudget) (n : Nat) : Nat :=
  max (2 ^ 33) (max (2 * b.q_total + 1) (45 * (shcrMaxB n + 1) + 131392))

public abbrev sigCallDepth (b : QueryBudget) : Nat :=
  sigHMax b + 8

@[expose] public def sigTier1Cost : FCost :=
  { steps := 845, bulk := 15, q := 1, heap := 950 }

@[expose] public def sigTier2aCost : FCost :=
  { steps := 58000, bulk := 15, q := 1, heap := 134200 }

@[expose] public def sigTier2bCost (nIO : Nat) : FCost :=
  { steps := nIO + 58000, bulk := nIO / 64 + 15, q := 1, heap := 2 * nIO + 134200 }

@[expose] public def sigTier3Cost (nIO : Nat) : FCost :=
  { steps := 5 * nIO + 50, bulk := 5 * nIO / 64 + 15, q := 1, heap := 6 * nIO + 100 }

@[expose] public def sigDdhTierCost (nIO qCap aCap : Nat) : FCost :=
  if qCap ≤ 870 ∧ aCap ≤ 870 then sigTier1Cost
  else if qCap ≤ 310 ∧ aCap ≤ 132000 then sigTier2aCost
  else if qCap ≤ nIO + 16 ∧ aCap ≤ nIO + 131100 then sigTier2bCost nIO
  else sigTier3Cost nIO

@[expose] public def sigWInitCost : FCost :=
  { steps := 60, bulk := 0, q := 0, heap := 80 }

@[expose] public def sigWRoCost (b : QueryBudget) (nIO : Nat) : FCost :=
  let mOn := min b.q_on b.q_total
  let H := sigHMax b
  { steps := 3800 * mOn + 200 * (H + 1) + 233000
    bulk := 4 * (H + 1) * (nIO / 9) + 220 * mOn + 768 * (H + 1) + 500
    q := 4 * mOn + 4
    heap := 4200 * mOn + 140 * (H + 1) + 538000 }

@[expose] public def sigWOnCost (b : QueryBudget) (nIO : Nat) : FCost :=
  let mOn := min b.q_on b.q_total
  let mOff := min b.q_ro b.q_total
  { steps := 19 * mOn * nIO + 72 * nIO + 1107000 * mOn + 3800 * mOff + 820000
    bulk := 20 * mOn * nIO + 5 * nIO + 280500 * mOn + 278600 * mOff + 5200
    q := 23 * mOn + 4 * mOff + 18
    heap := 3900 * mOn * nIO + 3600 * nIO + 2560000 * mOn + 4200 * mOff + 1900000 }

@[expose] public def sigWHandleCost {S : Setup} (b : QueryBudget) (nIO : Nat)
    (gq : KeyIndQuery S) : FCost :=
  if isRoQuery gq then sigWRoCost b nIO else sigWOnCost b nIO

@[expose] public def sigWFinishCost : FCost :=
  { steps := 30, bulk := 0, q := 0, heap := 40 }

/-! ### 2. Tiered Oracle Handler & `OracleHandlerSoundOnAns` -/

@[expose] public def isFixedAnsPrim : PrimQuery → Bool
  | .spqrInitSend _ _ | .spqrInitRecv _ _ | .aeadEnc _ _ _ | .aeadDec _ _ _ => false
  | _ => true

@[expose] public def isFixedAnsSigDdh : SigDdhW.Domain → Bool
  | .inl pq => isFixedAnsPrim pq
  | .inr _ => true

@[expose] public def sigTieredOracleHandlerCap (n : Nat) : OracleHandler SigDdhW :=
  fun qS aS qVal qCap aCap =>
    if wireSchemaEqb qS primSigDdhQuerySchema && wireSchemaEqb aS primSigDdhRespSchema then
      match fvalToPrimSigDdhQuery qVal with
      | some q =>
        if isFixedAnsSigDdh q = true ∧ sigDdhQueryCap q ≤ qCap ∧ sigDdhAnsCap q ≤ aCap then
          (OracleSpec.query (spec := unifSpec + SigDdhW) (.inr q)) >>= fun a =>
            pure (some (primSigDdhRespToFVal q a, sigDdhTierCost (n + 2 ^ 18) qCap aCap))
        else pure none
      | none => pure none
    else pure none

@[expose] public def sigTieredOracleHandler (n : Nat) : OracleHandler SigDdhW :=
  fun qS aS qVal qCap aCap =>
    if qCap ≤ shcrQMax n ∧ aCap ≤ shcrAMax n then
      sigTieredOracleHandlerCap n qS aS qVal qCap aCap
    else pure none

private theorem sigDdhTierCost_sound {w n qCap aCap : Nat} (hw : 64 ≤ w)
    (hq : qCap ≤ shcrQMax n) (ha : aCap ≤ shcrAMax n) :
    let c := sigDdhTierCost (n + 2 ^ 18) qCap aCap
    oracleSteps w primSigDdhQuerySchema primSigDdhRespSchema qCap aCap ≤ 32 * c.steps ∧
    oracleBulk w qCap ≤ c.bulk ∧
    1 ≤ c.q ∧
    oracleHeap w primSigDdhRespSchema qCap aCap ≤ c.heap := by
  rcases primSigDdh_codec_bounds with ⟨hEB, hEP, hDB, hDP, _, _, hDH⟩
  have hWq : wordsFor w qCap ≤ qCap / 64 + 1 := wordsFor_le_div64_succ hw
  have hWa : wordsFor w aCap ≤ aCap / 64 + 1 := wordsFor_le_div64_succ hw
  have hOS : oracleSteps w primSigDdhQuerySchema primSigDdhRespSchema qCap aCap ≤
      5 * (qCap / 64) + 16 * qCap + 14 * aCap + 766 := by
    unfold oracleSteps; rw [hEB, hEP, hDB, hDP]
    calc 5 * wordsFor w qCap + 17 + (201 + 16 * qCap) + 8 + (535 + 14 * aCap)
        ≤ 5 * (qCap / 64 + 1) + 17 + (201 + 16 * qCap) + 8 + (535 + 14 * aCap) :=
          Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hWq) 17) _) 8) _
      _ = 5 * (qCap / 64) + 16 * qCap + 14 * aCap + 766 := by
          rw [Nat.mul_add, Nat.mul_one, show (766 : Nat) = 5 + 17 + 201 + 8 + 535 from rfl]; ac_rfl
  have hOH : oracleHeap w primSigDdhRespSchema qCap aCap ≤ qCap / 64 + aCap / 64 + aCap + 44 := by
    unfold oracleHeap; rw [hDH]
    calc wordsFor w qCap + wordsFor w aCap + (42 + aCap)
        ≤ (qCap / 64 + 1) + (aCap / 64 + 1) + (42 + aCap) := Nat.add_le_add_right (Nat.add_le_add hWq hWa) _
      _ = qCap / 64 + aCap / 64 + aCap + 44 := by rw [show (44 : Nat) = 1 + 1 + 42 from rfl]; ac_rfl
  have hConst : ∀ {qB aB sB bB hB : Nat}, qCap ≤ qB → aCap ≤ aB →
      5 * (qB / 64) + 16 * qB + 14 * aB + 766 ≤ 32 * sB → qB / 64 + 1 ≤ bB → qB / 64 + aB / 64 + aB + 44 ≤ hB →
      oracleSteps w primSigDdhQuerySchema primSigDdhRespSchema qCap aCap ≤ 32 * sB ∧
        oracleBulk w qCap ≤ bB ∧ 1 ≤ 1 ∧ oracleHeap w primSigDdhRespSchema qCap aCap ≤ hB := fun hqB haB hs hb hh =>
    ⟨Nat.le_trans hOS (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left 5 (Nat.div_le_div_right hqB)) (Nat.mul_le_mul_left 16 hqB))
        (Nat.mul_le_mul_left 14 haB)) 766) hs),
     Nat.le_trans hWq (Nat.le_trans (Nat.add_le_add_right (Nat.div_le_div_right hqB) 1) hb), Nat.le_refl 1,
     Nat.le_trans hOH (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
        (Nat.div_le_div_right hqB) (Nat.div_le_div_right haB)) haB) 44) hh)⟩
  have hq5 : qCap ≤ 5 * (n + 2 ^ 18) := Nat.le_trans hq (shcrQMax_le_five_nIO n)
  have ha5 : aCap ≤ 5 * (n + 2 ^ 18) := Nat.le_trans ha (shcrAMax_le_five_nIO n)
  generalize (n + 2 ^ 18) = nIO at hq5 ha5 ⊢
  unfold sigDdhTierCost
  by_cases h1 : qCap ≤ 870 ∧ aCap ≤ 870
  · simp only [h1, and_self, ↓reduceIte, sigTier1Cost]
    exact hConst h1.1 h1.2 (by decide) (by decide) (by decide)
  · simp only [h1, ↓reduceIte]
    by_cases h2 : qCap ≤ 310 ∧ aCap ≤ 132000
    · simp only [h2, and_self, ↓reduceIte, sigTier2aCost]
      exact hConst h2.1 h2.2 (by decide) (by decide) (by decide)
    · simp only [h2, ↓reduceIte]
      by_cases h3 : qCap ≤ nIO + 16 ∧ aCap ≤ nIO + 131100
      · simp only [h3, and_self, ↓reduceIte, sigTier2bCost]
        have hqd : qCap / 64 ≤ nIO / 64 + 1 :=
          Nat.le_trans (Nat.div_le_div_right h3.1)
            (by have h := add_div_le_div_add nIO 16 64 (by decide); rwa [Nat.add_assoc] at h)
        have had : aCap / 64 ≤ nIO / 64 + 2049 :=
          Nat.le_trans (Nat.div_le_div_right h3.2)
            (by have h := add_div_le_div_add nIO 131100 64 (by decide); rwa [Nat.add_assoc] at h)
        refine ⟨Nat.le_trans hOS ?_, Nat.le_trans hWq ?_, Nat.le_refl 1, Nat.le_trans hOH ?_⟩
        · calc 5 * (qCap / 64) + 16 * qCap + 14 * aCap + 766
              ≤ 5 * (nIO / 64 + 1) + 16 * (nIO + 16) + 14 * (nIO + 131100) + 766 :=
                Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 hqd) (Nat.mul_le_mul_left 16 h3.1)) (Nat.mul_le_mul_left 14 h3.2)) 766
            _ = 5 * (nIO / 64) + 30 * nIO + 1836427 := by
                simp only [Nat.mul_add, Nat.mul_one, Nat.reduceMul]
                rw [show 30 * nIO = 16 * nIO + 14 * nIO by rw [← Nat.add_mul], show (1836427 : Nat) = 5 + 256 + 1835400 + 766 from rfl]; ac_rfl
            _ ≤ nIO + 30 * nIO + 1856000 := Nat.add_le_add (Nat.add_le_add_right (div64_mul_le 5 nIO (by decide)) _) (by decide)
            _ ≤ 32 * (nIO + 58000) := by
                rw [Nat.mul_add, show nIO + 30 * nIO = 31 * nIO by rw [Nat.add_comm, ← Nat.succ_mul]]
                exact Nat.add_le_add (Nat.mul_le_mul_right nIO (by decide)) (by decide)
        · exact Nat.le_trans (Nat.add_le_add_right hqd 1) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (by decide : 2 ≤ 15) _)
        · calc qCap / 64 + aCap / 64 + aCap + 44
              ≤ (nIO / 64 + 1) + (nIO / 64 + 2049) + (nIO + 131100) + 44 := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hqd had) h3.2) 44
            _ = 2 * (nIO / 64) + nIO + 133194 := by rw [Nat.two_mul, show (133194 : Nat) = 1 + 2049 + 131100 + 44 from rfl]; ac_rfl
            _ ≤ nIO + nIO + 134200 := Nat.add_le_add (Nat.add_le_add_right (div64_mul_le 2 nIO (by decide)) _) (by decide)
            _ = 2 * nIO + 134200 := by rw [Nat.two_mul]
      · simp only [h3, ↓reduceIte, sigTier3Cost]
        have hqd : qCap / 64 ≤ (5 * nIO) / 64 := Nat.div_le_div_right hq5
        have had : aCap / 64 ≤ (5 * nIO) / 64 := Nat.div_le_div_right ha5
        have h2d : 2 * ((5 * nIO) / 64) ≤ nIO :=
          Nat.le_of_mul_le_mul_left (by rw [← Nat.mul_assoc]; exact div64_mul_le 10 (5 * nIO) (by decide)) (by decide : 0 < 5)
        refine ⟨Nat.le_trans hOS ?_, Nat.le_trans hWq ?_, Nat.le_refl 1, Nat.le_trans hOH ?_⟩
        · calc 5 * (qCap / 64) + 16 * qCap + 14 * aCap + 766
              ≤ 5 * ((5 * nIO) / 64) + 16 * (5 * nIO) + 14 * (5 * nIO) + 766 :=
                Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 hqd) (Nat.mul_le_mul_left 16 hq5)) (Nat.mul_le_mul_left 14 ha5)) 766
            _ ≤ 5 * nIO + 16 * (5 * nIO) + 14 * (5 * nIO) + 1600 :=
                Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right (div64_mul_le 5 (5 * nIO) (by decide)) _) _) (by decide)
            _ ≤ 32 * (5 * nIO + 50) := by
                rw [Nat.mul_add, show 5 * nIO + 16 * (5 * nIO) + 14 * (5 * nIO) = 31 * (5 * nIO) by
                  conv_lhs => arg 1; arg 1; rw [← Nat.one_mul (5 * nIO)]
                  rw [← Nat.add_mul, ← Nat.add_mul]]
                exact Nat.add_le_add (Nat.mul_le_mul_right _ (by decide)) (by decide)
        · exact Nat.le_trans (Nat.add_le_add_right hqd 1) (Nat.add_le_add_left (by decide) _)
        · calc qCap / 64 + aCap / 64 + aCap + 44
              ≤ (5 * nIO) / 64 + (5 * nIO) / 64 + 5 * nIO + 44 := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hqd had) ha5) 44
            _ = 2 * ((5 * nIO) / 64) + 5 * nIO + 44 := by rw [Nat.two_mul]
            _ ≤ nIO + 5 * nIO + 100 := Nat.add_le_add (Nat.add_le_add_right h2d _) (by decide)
            _ = 6 * nIO + 100 := by congr 1; rw [Nat.add_comm, ← Nat.succ_mul]

private theorem sigDdhTierCost_le_t1 {nIO qCap aCap : Nat}
    (hq : qCap ≤ 870) (ha : aCap ≤ 870) :
    costLe (sigDdhTierCost nIO qCap aCap) sigTier1Cost := by
  unfold sigDdhTierCost
  simp only [hq, ha, and_self, ↓reduceIte]
  exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

private theorem sigDdhTierCost_le_t2a {nIO qCap aCap : Nat}
    (hq : qCap ≤ 310) (ha : aCap ≤ 132000) :
    costLe (sigDdhTierCost nIO qCap aCap) sigTier2aCost := by
  unfold sigDdhTierCost
  by_cases h1 : qCap ≤ 870 ∧ aCap ≤ 870
  · simp only [h1, and_self, ↓reduceIte, sigTier1Cost, sigTier2aCost, costLe]
    exact ⟨by decide, by decide, by decide, by decide⟩
  · simp only [h1, ↓reduceIte, hq, ha, and_self]
    exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

private theorem sigDdhTierCost_le_t2b {nIO qCap aCap : Nat}
    (hq : qCap ≤ nIO + 16) (ha : aCap ≤ nIO + 131100) :
    costLe (sigDdhTierCost nIO qCap aCap) (sigTier2bCost nIO) := by
  unfold sigDdhTierCost
  by_cases h1 : qCap ≤ 870 ∧ aCap ≤ 870
  · simp only [h1, and_self, ↓reduceIte, sigTier1Cost, sigTier2bCost, costLe]
    exact ⟨Nat.le_trans (by decide) (Nat.le_add_left _ _),
      Nat.le_add_left _ _, Nat.le_refl _,
      Nat.le_trans (by decide) (Nat.le_add_left _ _)⟩
  · simp only [h1, ↓reduceIte]
    by_cases h2 : qCap ≤ 310 ∧ aCap ≤ 132000
    · simp only [h2, and_self, ↓reduceIte, sigTier2aCost, sigTier2bCost, costLe]
      exact ⟨Nat.le_add_left _ _, Nat.le_add_left _ _, Nat.le_refl _, Nat.le_add_left _ _⟩
    · simp only [h2, ↓reduceIte, hq, ha, and_self]
      exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

private theorem sigDdhTierCost_le_t3 {nIO qCap aCap : Nat} (hnIO : 2 ^ 18 ≤ nIO) :
    costLe (sigDdhTierCost nIO qCap aCap) (sigTier3Cost nIO) := by
  have hS2 : nIO + 58000 ≤ 5 * nIO + 50 := by
    have h4 : 58000 ≤ 4 * nIO := Nat.le_trans (Nat.le_of_ble_eq_true rfl : 58000 ≤ 4 * 2 ^ 18)
      (Nat.mul_le_mul_left 4 hnIO)
    have h5 : nIO + 4 * nIO = 5 * nIO := by
      conv_lhs => arg 1; rw [← Nat.one_mul nIO]
      rw [← Nat.add_mul]
    exact Nat.le_trans (Nat.add_le_add_left h4 nIO)
      (by rw [h5]; exact Nat.le_add_right _ _)
  have hB2 : nIO / 64 + 15 ≤ 5 * nIO / 64 + 15 :=
    Nat.add_le_add_right (Nat.div_le_div_right (Nat.le_mul_of_pos_left nIO (by decide))) 15
  have hH2 : 2 * nIO + 134200 ≤ 6 * nIO + 100 := by
    have h4 : 134200 ≤ 4 * nIO := Nat.le_trans (Nat.le_of_ble_eq_true rfl : 134200 ≤ 4 * 2 ^ 18)
      (Nat.mul_le_mul_left 4 hnIO)
    have h6 : 2 * nIO + 4 * nIO = 6 * nIO := by rw [← Nat.add_mul]
    exact Nat.le_trans (Nat.add_le_add_left h4 (2 * nIO))
      (by rw [h6]; exact Nat.le_add_right _ _)
  unfold sigDdhTierCost
  by_cases h1 : qCap ≤ 870 ∧ aCap ≤ 870
  · simp only [h1, and_self, ↓reduceIte]
    exact ⟨Nat.le_trans (by decide : 845 ≤ 58000) (Nat.le_trans (Nat.le_add_left _ _) hS2),
      Nat.le_add_left _ _, Nat.le_refl _,
      Nat.le_trans (by decide : 950 ≤ 134200) (Nat.le_trans (Nat.le_add_left _ _) hH2)⟩
  · simp only [h1, ↓reduceIte]
    by_cases h2 : qCap ≤ 310 ∧ aCap ≤ 132000
    · simp only [h2, and_self, ↓reduceIte]
      exact ⟨Nat.le_trans (Nat.le_add_left _ _) hS2, Nat.le_add_left _ _, Nat.le_refl _,
        Nat.le_trans (Nat.le_add_left _ _) hH2⟩
    · simp only [h2, ↓reduceIte]
      by_cases h3 : qCap ≤ nIO + 16 ∧ aCap ≤ nIO + 131100
      · simp only [h3, and_self, ↓reduceIte]
        exact ⟨hS2, hB2, Nat.le_refl _, hH2⟩
      · simp only [h3, ↓reduceIte]
        exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

private theorem oracleHandlerSoundOnAns_sigTiered {w n : Nat}
    (hw : 64 ≤ w) (hAMaxFit : Fits w (shcrAMax n + (w - 1))) :
    OracleHandlerSoundOnAns sigDdhAnsBudget w (shcrMaxAnsWords n) 32
      (sigTieredOracleHandler n) := by
  intro qS aS qVal qCap aCap budget _ _ hqFit _ hAFit hNN _
  unfold sigTieredOracleHandler sigTieredOracleHandlerCap at hNN ⊢
  by_cases hCap : qCap ≤ shcrQMax n ∧ aCap ≤ shcrAMax n
  · simp only [hCap, and_self, ↓reduceIte] at hNN ⊢
    by_cases hSch : (wireSchemaEqb qS primSigDdhQuerySchema &&
        wireSchemaEqb aS primSigDdhRespSchema) = true
    · simp only [hSch, ↓reduceIte] at hNN ⊢
      have hAnd := Bool.and_eq_true_iff.mp hSch
      have hQS : qS = primSigDdhQuerySchema := wireSchemaEqb_eq _ _ hAnd.1
      have hAS : aS = primSigDdhRespSchema := wireSchemaEqb_eq _ _ hAnd.2
      subst hQS; subst hAS
      cases hQ : fvalToPrimSigDdhQuery qVal with
      | none =>
        simp only [hQ] at hNN
        exact absurd (by simp [supportAnsAt]) hNN
      | some q =>
        simp only [hQ] at hNN ⊢
        by_cases hMin : isFixedAnsSigDdh q = true ∧ sigDdhQueryCap q ≤ qCap ∧ sigDdhAnsCap q ≤ aCap
        · simp only [hMin, and_self, ↓reduceIte] at hNN ⊢
          have hValEq : qVal = primSigDdhQueryToFVal q := fvalToPrimSigDdhQuery_eq hQ
          have hQMaxLeA : shcrQMax n ≤ shcrAMax n := Nat.le_add_right _ _
          have hQCapW : Fits w (qCap + (w - 1)) :=
            Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hCap.1 hQMaxLeA) (w - 1)) hAMaxFit
          have hACapW : Fits w (aCap + (w - 1)) :=
            Nat.lt_of_le_of_lt (Nat.add_le_add_right hCap.2 (w - 1)) hAMaxFit
          refine ⟨BitCodec.encode q, q, [],
            fun a => primSigDdhRespToFVal q a,
            fun _ => sigDdhTierCost (n + 2 ^ 18) qCap aCap, ?_, ?_, hQCapW, hACapW, ?_, ?_, ?_, ?_⟩
          · rw [hValEq]; exact encode_primSigDdhQuery_eq q
          · exact Nat.le_trans (encode_sigDdhQuery_length_le q) hMin.2.1
          · simpa using bitCodec_decode_primSigDdhQuery_encode q []
          · exact primSigDdhSpec_shortAnsAt_nonempty q
          · intro ans hShort
            have hAnsLen : (BitCodec.encode (⟨q, ans⟩ : Σ q' : SigDdhW.Domain, SigDdhW.Range q')).length ≤ aCap :=
              Nat.le_trans (encode_sigDdhSigma_length_le hShort) hMin.2.2
            have hAnsW : wordsFor w (BitCodec.encode (⟨q, ans⟩ : Σ q' : SigDdhW.Domain, SigDdhW.Range q')).length ≤
                shcrMaxAnsWords n :=
              wordsFor_mono_anti (by decide) hw (Nat.le_trans hAnsLen hCap.2)
            have hRespFit : (primSigDdhRespToFVal q ans).fitsW w := by
              rw [hValEq] at hqFit
              exact primSigDdhRespToFVal_fitsW hw q ans hqFit hAFit hMin.2.2 hShort
            have hTier := sigDdhTierCost_sound hw hCap.1 hCap.2
            refine ⟨hAnsLen, hAnsW, [], ?_, hTier.1, hTier.2.1, hTier.2.2.1, hTier.2.2.2⟩
            simpa using decodeW_primSigDdhResp_encode q ans hRespFit []
          · rfl
        · simp only [hMin, ↓reduceIte] at hNN
          exact absurd (by simp [supportAnsAt]) hNN
    · simp only [hSch, Bool.false_eq_true, ↓reduceIte] at hNN
      exact absurd (by simp [supportAnsAt]) hNN
  · simp only [hCap, ↓reduceIte] at hNN
    exact absurd (by simp [supportAnsAt]) hNN

/-! ### 3. `StaticSafety` Instantiation (`sigStaticCfg` & `ProgStaticOk`) -/

private def plus1Reg : AReg := AReg.ofKind .plus1
private def queryArgReg : AReg := { AReg.defSmall with bytesTagIsBytes := true }

private def sigStaticCfg : StaticCfg :=
  { stateArity := 20, isAvlField := fun i => Nat.beq i 9, hasAvl := true, avlBaseId := 0
    bytesTag := 9, constBytesMax := 1600, isLeafFnId := fun _ => false
    oracleRetReg := fun qs rs _ =>
      if wireSchemaEqb qs primSigDdhQuerySchema && wireSchemaEqb rs primSigDdhRespSchema then some (AReg.ofKind .oracleResp2) else none
    isGenericFnId := fun i =>
      if Nat.blt i 35 then if Nat.blt i 24 then Nat.ble 5 i && Nat.ble i 14 else Nat.beq i 24 || Nat.beq i 25 || (Nat.ble 29 i && Nat.ble i 33)
      else Nat.blt i 84
    fnArgReg := fun fnId i =>
      if Nat.blt fnId 64 then
        if Nat.beq fnId 10 || Nat.beq fnId 11 then (if Nat.beq i 1 then plus1Reg else AReg.defSmall)
        else if Nat.beq fnId 33 then plus1Reg else AReg.defSmall
      else if Nat.ble fnId 75 || Nat.beq fnId 79 then (if Nat.beq i 0 then AReg.ofKind .vmState else AReg.defSmall)
      else if Nat.beq fnId 76 then (if Nat.beq i 0 then AReg.ofKind .vmState else AReg.smallBytes)
      else if Nat.beq fnId 78 then (if Nat.beq i 0 then AReg.ofKind .vmState else queryArgReg)
      else if Nat.beq fnId 82 then (if Nat.beq i 0 then AReg.ofKind .pairVmSmall else queryArgReg)
      else if Nat.beq fnId 83 then (if Nat.beq i 0 then AReg.ofKind .pairVmSmall else AReg.defSmall)
      else AReg.defSmall
    fnRetReg := fun fnId =>
      if Nat.blt fnId 64 then (if Nat.beq fnId 24 || Nat.beq fnId 25 then plus1Reg else AReg.defSmall)
      else if Nat.ble fnId 76 || Nat.beq fnId 78 || Nat.beq fnId 81 then AReg.ofKind .pairVmSmall
      else if Nat.beq fnId 77 then AReg.ofKind .vmState else if Nat.beq fnId 82 then AReg.defBig else AReg.defSmall
    fnRoBudget := fun fnId => if Nat.blt fnId 76 then 0 else if Nat.beq fnId 76 || Nat.beq fnId 78 || Nat.beq fnId 82 then 1 else 0
    fnStaticDepth := fun fnId =>
      if Nat.blt fnId 56 then
        if Nat.blt fnId 41 then (if Nat.beq fnId 29 || Nat.beq fnId 31 || Nat.beq fnId 32 then 1 else 0)
        else if Nat.beq fnId 45 || Nat.beq fnId 47 then 3 else if Nat.ble fnId 43 || Nat.beq fnId 46 then 2
        else if Nat.beq fnId 44 || Nat.ble 51 fnId then 1 else 0
      else if Nat.blt fnId 68 then
        if Nat.beq fnId 62 || Nat.beq fnId 63 then 3 else if Nat.ble 64 fnId || Nat.beq fnId 59 || Nat.beq fnId 61 then 2
        else if Nat.beq fnId 57 || Nat.beq fnId 58 || Nat.beq fnId 60 then 1 else 0
      else if Nat.beq fnId 82 then 7 else if Nat.beq fnId 78 then 6 else if Nat.beq fnId 69 || Nat.beq fnId 71 then 5
      else if Nat.beq fnId 68 || Nat.beq fnId 70 || Nat.beq fnId 76 then 4
      else if Nat.ble 72 fnId && Nat.ble fnId 75 then 2 else if Nat.beq fnId 81 || Nat.beq fnId 83 then 1 else 0 }

private def sigPlaceholderS : Setup :=
  { N_id := 2 ^ 31, N_recv := 2 ^ 31, N_opk := 1, N_no_opk := 1, N_send_opk := 1, N_send_no_opk := 1 }

private def sigPlaceholderB : QueryBudget :=
  { q_ro := 2 ^ 31, q_roRoot := 1, q_total := 2 ^ 31, q_on := 2 ^ 31 }

private def sigWitnessProg0List : List FFunc :=
  (Lib.Avl.avlFns avlBaseId).toList ++
  (Pqxdh.Common.SigDdhLib.primSigDdhCryptoFns cryptoBaseId).toList ++
  (SigProg.sigTailFns (2 ^ 31) sigPlaceholderS sigPlaceholderB).toList ++
  (SigWitnessProg.sigWrapFns sigPlaceholderB).toList

private theorem sigWitnessProg0List_eq :
    sigWitnessProg0List = (sigWitnessProg (2 ^ 31) sigPlaceholderS sigPlaceholderB).toList := by
  unfold sigWitnessProg0List sigWitnessProg sigFProg
  simp only [Array.toList_append]

private theorem checkListAux_sigWitnessProg0 :
    checkListAux sigStaticCfg 0 sigWitnessProg0List = true := (rfl)

private theorem sigStaticCfg_isPlaceholder_2p31 :
    sigStaticCfg.isPlaceholderConst (2 ^ 31) = true := (rfl)

private theorem ffuncRefines_sigHandleInitPrin {B0 k : Nat} (hk : k ≤ B0) :
    FFuncRefines sigStaticCfg B0 (sigHandleInitPrinFn (2 ^ 31)) (sigHandleInitPrinFn k) := by
  refine ⟨rfl, rfl, ?_⟩
  unfold sigHandleInitPrinFn Lib.Crypto.seqList
  repeat
    first
    | exact StmtRefines.constNat _ (2 ^ 31) k hk sigStaticCfg_isPlaceholder_2p31
    | exact StmtRefines.refl _
    | apply StmtRefines.seq
    | apply StmtRefines.ifTrue

private theorem ffuncRefines_sigInit {B0 k : Nat} (hk : k ≤ B0) :
    FFuncRefines sigStaticCfg B0 (sigInitFn (2 ^ 31)) (sigInitFn k) := by
  refine ⟨rfl, rfl, ?_⟩
  unfold sigInitFn Lib.Crypto.seqList
  repeat
    first
    | exact StmtRefines.constNat _ (2 ^ 31) k hk sigStaticCfg_isPlaceholder_2p31
    | exact StmtRefines.refl _
    | apply StmtRefines.seq

private theorem ffuncRefines_sigWHandle {B0 mOn mOff : Nat} (hOn : mOn ≤ B0) (hOff : mOff ≤ B0) :
    FFuncRefines sigStaticCfg B0 (sigWHandleFn (2 ^ 31) (2 ^ 31)) (sigWHandleFn mOn mOff) := by
  refine ⟨rfl, rfl, ?_⟩
  unfold sigWHandleFn Lib.Crypto.seqList
  repeat
    first
    | exact StmtRefines.constNat _ (2 ^ 31) mOn hOn sigStaticCfg_isPlaceholder_2p31
    | exact StmtRefines.constNat _ (2 ^ 31) mOff hOff sigStaticCfg_isPlaceholder_2p31
    | exact StmtRefines.refl _
    | apply StmtRefines.seq
    | apply StmtRefines.ifTrue

private theorem sigWitnessProg_eq_at {targetOrd : Nat} {S : Setup} {b : QueryBudget}
    {fnId : Nat} (hSz : fnId < 84)
    (h64 : fnId ≠ SigProg.idSigHandleInitPrin)
    (h77 : fnId ≠ idSigInit)
    (h82 : fnId ≠ idSigWHandle) :
    (sigWitnessProg (2 ^ 31) sigPlaceholderS sigPlaceholderB)[fnId]? =
      (sigWitnessProg targetOrd S b)[fnId]? := by
  by_cases hLt36 : fnId < 36
  · rw [sigWitnessProg_get_lt _ _ _ (Nat.lt_trans hLt36 (by decide)),
        sigWitnessProg_get_lt _ _ _ (Nat.lt_trans hLt36 (by decide))]
    by_cases hLt5 : fnId < 5
    · have hA1 := sigWitnessProg_hasAvlFns (2 ^ 31) sigPlaceholderS sigPlaceholderB fnId hLt5
      have hA2 := sigWitnessProg_hasAvlFns targetOrd S b fnId hLt5
      rw [show avlBaseId + fnId = fnId from Nat.zero_add fnId] at hA1 hA2
      rw [← sigWitnessProg_get_lt _ _ _ (Nat.lt_trans hLt5 (by decide)),
          ← sigWitnessProg_get_lt _ _ _ (Nat.lt_trans hLt5 (by decide)), hA1, hA2]
    · have hGe5 : 5 ≤ fnId := Nat.le_of_not_lt hLt5
      have hk : fnId - 5 < Pqxdh.Common.SigDdhLib.primSigDdhCryptoFnsCount :=
        Nat.sub_lt_left_of_lt_add hGe5 hLt36
      have hP1 := Pqxdh.Common.SigDdhLib.primSigDdhInstalled_lookup
        (SigProg.sigFProg_primSigDdhInstalled (2 ^ 31) sigPlaceholderS sigPlaceholderB) hk
      have hP2 := Pqxdh.Common.SigDdhLib.primSigDdhInstalled_lookup
        (SigProg.sigFProg_primSigDdhInstalled targetOrd S b) hk
      have hEq : 5 + (fnId - 5) = fnId := Nat.add_sub_of_le hGe5
      rw [show cryptoBaseId = 5 from rfl, hEq] at hP1 hP2
      rw [hP1, hP2]
  · by_cases hLt80 : fnId < 80
    · have hGe36 : 36 ≤ fnId := Nat.le_of_not_lt hLt36
      have hk : fnId - 36 < 44 := Nat.sub_lt_left_of_lt_add hGe36 hLt80
      have hT1 := SigProg.sigFProg_getElem_tail (2 ^ 31) sigPlaceholderS sigPlaceholderB hk
      have hT2 := SigProg.sigFProg_getElem_tail targetOrd S b hk
      have hEq : 36 + (fnId - 36) = fnId := Nat.add_sub_of_le hGe36
      rw [hEq] at hT1 hT2
      rw [sigWitnessProg_get_lt _ _ _ hLt80, sigWitnessProg_get_lt _ _ _ hLt80, hT1, hT2]
      have hkNe28 : fnId - 36 ≠ 28 := fun h => h64 (by
        have := congrArg (36 + ·) h; rw [hEq] at this; exact this)
      have hkNe41 : fnId - 36 ≠ 41 := fun h => h77 (by
        have := congrArg (36 + ·) h; rw [hEq] at this; exact this)
      generalize hIdx : fnId - 36 = idx at hk hkNe28 hkNe41 ⊢
      match idx with
      | 28 => exact absurd rfl hkNe28
      | 41 => exact absurd rfl hkNe41
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
      | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27
      | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 42 | 43 => rfl
      | _ + 44 => exact absurd hk (Nat.not_lt_of_ge (Nat.le_add_left 44 _))
    · have hGe80 : 80 ≤ fnId := Nat.le_of_not_lt hLt80
      have hEq80 : 80 + (fnId - 80) = fnId := Nat.add_sub_of_le hGe80
      generalize hIdx : fnId - 80 = idx at hEq80
      match idx with
      | 0 =>
        have hEq : fnId = idSigGuardResp := by rw [← hEq80]; rfl
        rw [hEq, sigWitnessProg_get_guardResp, sigWitnessProg_get_guardResp]
      | 1 =>
        have hEq : fnId = idSigWInit := by rw [← hEq80]; rfl
        rw [hEq, sigWitnessProg_get_wInit, sigWitnessProg_get_wInit]
      | 2 => exact absurd hEq80.symm h82
      | 3 =>
        have hEq : fnId = idSigWFinish := by rw [← hEq80]; rfl
        rw [hEq, sigWitnessProg_get_wFinish, sigWitnessProg_get_wFinish]
      | k + 4 =>
        rw [← hEq80] at hSz
        have h84 : 84 ≤ 80 + (k + 4) := by
          rw [← Nat.add_assoc, Nat.add_comm 80]; exact Nat.le_add_left 84 _
        exact absurd hSz (Nat.not_lt_of_ge h84)

private theorem sigWitnessProg_refines_at {targetOrd : Nat} {S : Setup} {b : QueryBudget}
    {B0 : Nat}
    (hTO : effTargetOrd targetOrd b ≤ B0)
    (hSig : _root_.Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.activeSigBudget S b ≤ B0)
    (hOn : min b.q_on b.q_total ≤ B0) (hOff : min b.q_ro b.q_total ≤ B0)
    {fnId : Nat} {fn : FFunc}
    (hAt : (sigWitnessProg targetOrd S b)[fnId]? = some fn) :
    ∃ fn0, sigWitnessProg0List[fnId]? = some fn0 ∧ FFuncRefines sigStaticCfg B0 fn0 fn := by
  have hSz : fnId < 84 := by
    by_contra hGe
    have hNone : (sigWitnessProg targetOrd S b)[fnId]? = none :=
      Array.getElem?_eq_none (by rw [sigWitnessProg_size]; exact Nat.le_of_not_lt hGe)
    rw [hNone] at hAt; cases hAt
  by_cases h64 : fnId = SigProg.idSigHandleInitPrin
  · subst h64
    rw [sigWitnessProg_get_lt _ _ _ (by decide), SigEvalBase.sigFProg_get_handleInitPrin] at hAt
    cases hAt
    refine ⟨sigHandleInitPrinFn (2 ^ 31), ?_, ffuncRefines_sigHandleInitPrin hTO⟩
    rw [sigWitnessProg0List_eq, Array.getElem?_toList, sigWitnessProg_get_lt _ _ _ (by decide),
      SigEvalBase.sigFProg_get_handleInitPrin]
    unfold effTargetOrd sigPlaceholderB
    rw [Nat.min_eq_left (Nat.le_succ _)]
  · by_cases h77 : fnId = idSigInit
    · subst h77
      rw [sigWitnessProg_get_lt _ _ _ (by decide), sigFProg_get_init] at hAt
      cases hAt
      refine ⟨sigInitFn (2 ^ 31), ?_, ffuncRefines_sigInit hSig⟩
      rw [sigWitnessProg0List_eq, Array.getElem?_toList, sigWitnessProg_get_lt _ _ _ (by decide), sigFProg_get_init]
      unfold _root_.Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.activeSigBudget
      have hSpk : sigPlaceholderS.N_recv ≤ sigPlaceholderS.N_spk_tot := by
        unfold Setup.N_spk_tot sigPlaceholderS
        exact Nat.le_mul_of_pos_left _ (by decide)
      rw [Nat.min_eq_right hSpk]
      simp only [sigPlaceholderS, sigPlaceholderB, Nat.min_self]
    · by_cases h82 : fnId = idSigWHandle
      · subst h82
        rw [sigWitnessProg_get_wHandle] at hAt
        cases hAt
        refine ⟨sigWHandleFn (2 ^ 31) (2 ^ 31), ?_, ffuncRefines_sigWHandle hOn hOff⟩
        rw [sigWitnessProg0List_eq, Array.getElem?_toList, sigWitnessProg_get_wHandle]
        simp only [sigPlaceholderB]
        rw [Nat.min_self]
      · -- All other indices are identical across `(targetOrd, S, b)`
        have hSame := sigWitnessProg_eq_at (targetOrd := targetOrd) (S := S) (b := b) hSz h64 h77 h82
        refine ⟨fn, ?_, StaticSafety.ffuncRefines_refl fn⟩
        rw [sigWitnessProg0List_eq, Array.getElem?_toList, hSame, hAt]

private theorem sigOracleTransferOk (n : Nat) :
    OracleTransferOk sigStaticCfg (shcrMaxB n) 0 0 0
      (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
      (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandler n)) := by
  intro qs rs rq retReg qV qCap aCap B H hRet hB _ hqCap haCap
  have hRet' : (wireSchemaEqb qs primSigDdhQuerySchema &&
      wireSchemaEqb rs primSigDdhRespSchema) = true ∧ retReg = AReg.ofKind .oracleResp2 := by
    simp only [sigStaticCfg] at hRet
    split at hRet
    · rename_i hCond
      exact ⟨hCond, (Option.some.inj hRet).symm⟩
    · cases hRet
  rcases hRet' with ⟨hSch, rfl⟩
  have hQMaxEq : sigStaticCfg.oracleQMax (shcrMaxB n) = shcrQMax n := rfl
  have hAMaxEq : sigStaticCfg.oracleAMax (shcrMaxB n) = shcrAMax n := by
    show 45 * (shcrMaxB n + 1) + 131392 = 45 * (shcrMaxB n + 1) + 320 + 2 ^ 17
    rw [Nat.add_assoc]; rfl
  rw [hQMaxEq] at hqCap
  rw [hAMaxEq] at haCap
  have hEq : restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandler n) qs rs qV qCap aCap =
      restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n) qs rs qV qCap aCap := by
    simp only [restrictOracleHandler, sigTieredOracleHandler, hqCap, haCap, and_self, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · rw [hEq]
    have hId : (Option.map fun vc : FVal × FCost => (vc.1, addQCost 0 0 0 vc.2)) = id := by
      funext x
      cases x with
      | none => rfl
      | some vc => simp only [Option.map, id, addQCost_zero_id]
    rw [hId, id_map]
  · intro ansVal c hMem
    simp only [restrictOracleHandler, sigTieredOracleHandlerCap, hSch, ↓reduceIte] at hMem
    cases hQ : fvalToPrimSigDdhQuery qV with
    | none =>
      simp only [hQ, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hMem
      cases hMem
    | some q =>
      simp only [hQ] at hMem
      by_cases hMin : isFixedAnsSigDdh q = true ∧ sigDdhQueryCap q ≤ qCap ∧ sigDdhAnsCap q ≤ aCap
      · simp only [hMin, and_self, ↓reduceIte] at hMem
        rw [simulateQ_bind, mem_support_bind_iff] at hMem
        rcases hMem with ⟨a, ha, hRes⟩
        simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff,
          Option.some.injEq, Prod.mk.injEq] at hRes
        rcases hRes with ⟨rfl, _⟩
        have hB18 : 18 ≤ B := by
          have h1 : 2 ^ 32 ≤ sigStaticCfg.minB0 (shcrMaxB n) := by
            unfold StaticCfg.minB0 sigStaticCfg
            exact Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
              (Nat.le_max_left _ _)
          exact Nat.le_trans (by decide : 18 ≤ 2 ^ 32) (Nat.le_trans h1 hB)
        have hM16 : 16384 ≤ shcrMaxB n := Nat.le_max_left _ _
        have hShort : ShortAnsAt SigDdhW sigDdhAnsBudget q a := by
          rw [simulateQ_query] at ha
          have ha1 : a ∈ support (id <$> restrictAnsAt sigDdhAnsBudget (Sum.inr q)) := ha
          rw [id_map] at ha1
          unfold restrictAnsAt at ha1
          rw [Pqxdh.Common.BudgetDom.mem_support_map_iff'] at ha1
          rcases ha1 with ⟨⟨a', hSh⟩, _, rfl⟩
          exact hSh
        exact valRegOk_ofKind (fvalOracleResp2_primSigDdh hB18 hM16 q hMin.1 a hShort)
      · simp only [hMin, ↓reduceIte, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hMem
        cases hMem

private theorem sigProgStaticOk {w n targetOrd : Nat} {S : Setup} {b : QueryBudget}
    (hw : 64 ≤ w) (hQ : Fits w (b.q_total + 1)) :
    ProgStaticOk sigStaticCfg w (sigBInit b n) (shcrMaxB n) 0 0 0
      (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
      (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandler n))
      (sigWitnessProg targetOrd S b) := by
  have hMinM : sigStaticCfg.minM ≤ shcrMaxB n :=
    Nat.le_trans (by decide : sigStaticCfg.minM ≤ 16384) (Nat.le_max_left _ _)
  have hMinB0 : sigStaticCfg.minB0 (shcrMaxB n) ≤ sigBInit b n := by
    unfold StaticCfg.minB0 sigStaticCfg sigBInit
    have h1 : max 255 (max 4294967296 20) ≤ 2 ^ 33 := by decide
    have h2 : shcrMaxB n + 1 ≤ 45 * (shcrMaxB n + 1) + 131392 :=
      Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide)) (Nat.le_add_right _ _)
    exact Nat.max_le.mpr ⟨Nat.le_trans h1 (Nat.le_max_left _ _),
      Nat.max_le.mpr ⟨Nat.le_trans h2 (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)),
        Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩⟩
  have hQ1 : b.q_total + 1 ≤ sigBInit b n := by
    have h2q : b.q_total + 1 ≤ 2 * b.q_total + 1 :=
      Nat.add_le_add_right (Nat.le_mul_of_pos_left b.q_total (by decide)) 1
    exact Nat.le_trans h2q (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have hTO : effTargetOrd targetOrd b ≤ sigBInit b n :=
    Nat.le_trans (Nat.min_le_right _ _) hQ1
  have hSig : _root_.Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.activeSigBudget S b ≤
      sigBInit b n := by
    unfold _root_.Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.activeSigBudget
    exact Nat.le_trans (Nat.le_trans (Nat.min_le_left _ _) (Nat.le_succ _)) hQ1
  have hOn : min b.q_on b.q_total ≤ sigBInit b n :=
    Nat.le_trans (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_succ _)) hQ1
  have hOff : min b.q_ro b.q_total ≤ sigBInit b n :=
    Nat.le_trans (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_succ _)) hQ1
  refine
    { wf := sigWitnessProg_wf hw targetOrd S b hQ
      rangeNE := fun q =>
        let ⟨a, ha⟩ := primSigDdhSpec_shortAnsAt_nonempty q
        ⟨⟨a, ha⟩⟩
      minM := hMinM
      minB0 := hMinB0
      avlInstalled := fun _ => sigWitnessProg_hasAvlFns targetOrd S b
      oracleOk := sigOracleTransferOk n
      genericOk := fun fnId fn hAt hGen => by
        rcases sigWitnessProg_refines_at hTO hSig hOn hOff hAt with ⟨fn0, h0, hRef⟩
        have hChk := checkListAux_sound sigStaticCfg 0 sigWitnessProg0List fnId fn0
          checkListAux_sigWitnessProg0 h0 (by simpa using hGen)
        rw [Nat.zero_add] at hChk
        exact ⟨fn0, hRef, hChk⟩
      leafOk := fun _ _ _ _ _ _ _ _ hLeaf => by cases hLeaf }

/-! ### 4. Tiered `Cost5` Static Cost Analyzer (via `FunVM.StaticCost`) -/

private structure C5 where mk :: (st t1 t2a t2b t3 : Nat)

private def C5.zero : C5 := ⟨0, 0, 0, 0, 0⟩
private def C5.isZero (c : C5) : Bool := Nat.beq c.st 0 && Nat.beq c.t1 0 && Nat.beq c.t2a 0 && Nat.beq c.t2b 0 && Nat.beq c.t3 0
private def C5.ofSt (s : Nat) : C5 := ⟨s, 0, 0, 0, 0⟩
private def C5.add (a b : C5) : C5 := ⟨a.st + b.st, a.t1 + b.t1, a.t2a + b.t2a, a.t2b + b.t2b, a.t3 + b.t3⟩
private def C5.max (a b : C5) : C5 := ⟨natMax a.st b.st, natMax a.t1 b.t1, natMax a.t2a b.t2a, natMax a.t2b b.t2b, natMax a.t3 b.t3⟩
private def C5.scale (k : Nat) (a : C5) : C5 := ⟨k * a.st, k * a.t1, k * a.t2a, k * a.t2b, k * a.t3⟩
private def C5.le (a b : C5) : Bool := Nat.ble a.st b.st && Nat.ble a.t1 b.t1 && Nat.ble a.t2a b.t2a && Nat.ble a.t2b b.t2b && Nat.ble a.t3 b.t3

private structure C5Lin where mk :: (base perOn perOff : C5)

private def C5Lin.zero : C5Lin := ⟨C5.zero, C5.zero, C5.zero⟩
private def C5Lin.ofBase (b : C5) : C5Lin := ⟨b, C5.zero, C5.zero⟩
private def C5Lin.ofSt (s : Nat) : C5Lin := C5Lin.ofBase (C5.ofSt s)
private def C5Lin.add (a b : C5Lin) : C5Lin := ⟨a.base.add b.base, a.perOn.add b.perOn, a.perOff.add b.perOff⟩
private def C5Lin.max (a b : C5Lin) : C5Lin := ⟨a.base.max b.base, a.perOn.max b.perOn, a.perOff.max b.perOff⟩
private def C5Lin.le (a b : C5Lin) : Bool := a.base.le b.base && a.perOn.le b.perOn && a.perOff.le b.perOff
private def C5Lin.eval (mOn mOff : Nat) (l : C5Lin) : C5 := (l.base.add (l.perOn.scale mOn)).add (l.perOff.scale mOff)

private def isVmListOnPre12 (idx : Nat) : Bool := Nat.ble 1 idx && Nat.ble idx 11 && !Nat.beq idx 9
private def isVmListOnField (idx : Nat) : Bool := isVmListOnPre12 idx || Nat.beq idx 13

private def sigVmLayout : VmLayout :=
  { nFields := 20, avlIdx := 9, isOnField := isVmListOnField, isFgField := fun i => Nat.beq i 12
    isOffField := fun _ => false, isScalarField := fun _ => false, usePre := true, mutPreMin := 12, isKeepPre := isVmListOnPre12 }

private theorem sigVmLayout_wf : VmLayoutWf sigVmLayout :=
  { on_lt := fun i hi => by
      simp only [sigVmLayout, isVmListOnField, isVmListOnPre12, Bool.or_eq_true, Bool.and_eq_true,
        Bool.not_eq_true', Nat.ble_eq, Nat.beq_eq] at hi
      rcases hi with ⟨⟨_, h11⟩, h9⟩ | rfl
      · exact ⟨Nat.lt_of_le_of_lt h11 (by decide), fun hEq => by subst hEq; cases h9⟩
      · exact ⟨by decide, by decide⟩
    fg_lt := fun i hi => by
      have hEq : i = 12 := Nat.beq_eq.mp hi; subst hEq; exact ⟨by decide, by decide⟩
    off_lt := fun _ hi => by cases hi
    scalar_disj := fun _ hi => by cases hi
    on_345 := ⟨rfl, rfl, rfl⟩
    on_fg_disj := fun i hi => by
      simp only [sigVmLayout, isVmListOnField, isVmListOnPre12, Bool.or_eq_true, Bool.and_eq_true,
        Bool.not_eq_true', Nat.ble_eq, Nat.beq_eq] at hi
      rcases hi with ⟨⟨_, h11⟩, _⟩ | rfl
      · exact ⟨beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (Nat.lt_of_le_of_lt h11 (by decide))), rfl⟩
      · exact ⟨rfl, rfl⟩
    fg_off_disj := fun _ _ => rfl
    keepPre_sub := fun i hi => by
      simp only [sigVmLayout, isVmListOnField, isVmListOnPre12, Bool.or_eq_true, Bool.and_eq_true,
        Bool.not_eq_true', Nat.ble_eq] at hi ⊢
      exact ⟨Or.inl hi, Nat.lt_of_le_of_lt hi.1.2 (by decide)⟩
    keepPre_345 := fun _ => ⟨rfl, rfl, rfl⟩ }

private def c5MulLoop (k : AbsKind) (bodyC : C5Lin) : Option C5Lin :=
  match k with
  | .nilList => some (C5Lin.ofSt 1)
  | .onList => if bodyC.perOn.isZero && bodyC.perOff.isZero then some ⟨C5.ofSt 1, bodyC.base, C5.zero⟩ else none
  | .offList => if bodyC.perOn.isZero && bodyC.perOff.isZero then some ⟨C5.ofSt 1, C5.zero, bodyC.base⟩ else none
  | .fgList => if bodyC.perOn.isZero && bodyC.perOff.isZero then some ⟨C5.ofSt 1, bodyC.base, bodyC.base⟩ else none
  | _ => none

private def c5CostAlg : CostAlg C5Lin :=
  { zero := C5Lin.zero, ofSt := C5Lin.ofSt, add := C5Lin.add, max := C5Lin.max, xorMCost? := none, mulLoop := c5MulLoop }

private def fnArgCKindAt (roMode : Bool) (fnId i : Nat) : AbsKind :=
  if Nat.blt fnId 45 then
    if Nat.blt fnId 36 then
      if Nat.beq fnId 10 || Nat.beq fnId 11 then (if Nat.blt i 3 then .any else .small)
      else if Nat.beq fnId 33 then (if Nat.beq i 0 then .any else .small) else .small
    else if Nat.beq i 0 then .onList else .small
  else if Nat.blt fnId 64 then
    if Nat.blt fnId 55 then
      if Nat.beq fnId 45 then (if Nat.blt i 4 then .onList else .small)
      else if Nat.beq fnId 47 || Nat.beq fnId 48 || Nat.ble 50 fnId then (if Nat.beq i 0 then .onList else .small) else .small
    else if Nat.beq fnId 55 then (if Nat.blt i 2 then .onList else .small)
    else if Nat.beq fnId 56 then (if Nat.beq i 0 then .onList else .small)
    else if Nat.beq fnId 57 then (if Nat.beq i 0 then (if roMode then .bytes32 else .small) else .small)
    else if Nat.beq fnId 62 then (if Nat.beq i 5 then .fgList else if Nat.beq i 6 then .onList else .small)
    else if Nat.beq fnId 63 then (if Nat.beq i 2 || Nat.beq i 3 then .onList else .small) else .small
  else if Nat.ble fnId 76 then (if Nat.beq i 0 then .vmFull else .small) else .small

private def callWrapperC5 (roMode : Bool) (fnId : Nat) (argKs : List AbsKind) : Option (C5Lin × AbsKind) :=
  if Nat.blt fnId 15 then
    if Nat.blt fnId 5 then if roMode then some (C5Lin.zero, .any) else none
    else if Nat.blt fnId 9 then
      if Nat.beq fnId 5 then some (C5Lin.ofBase ⟨24, 0, 0, 0, 1⟩, .small)
      else
        let k0 := match argKs with | k :: _ => k | [] => .any
        if Nat.beq fnId 7 then
          if k0.le .bytes32 then some (C5Lin.ofBase ⟨20, 0, 1, 0, 0⟩, .small)
          else if k0.le .small then some (C5Lin.ofBase ⟨20, 0, 0, 1, 0⟩, .small)
          else some (C5Lin.ofBase ⟨20, 0, 0, 0, 1⟩, .small)
        else if k0.le .small then some (C5Lin.ofBase ⟨20, 0, 0, 1, 0⟩, .small) else some (C5Lin.ofBase ⟨20, 0, 0, 0, 1⟩, .small)
    else if Nat.beq fnId 9 || Nat.beq fnId 12 then some (C5Lin.ofBase ⟨20, 0, 0, 0, 1⟩, .small)
    else if Nat.beq fnId 10 || Nat.beq fnId 11 then some (C5Lin.ofBase ⟨28, 0, 0, 0, 1⟩, .small)
    else some (C5Lin.ofBase ⟨24, 0, 0, 0, 1⟩, .small)
  else if Nat.beq fnId 33 then some (C5Lin.ofBase ⟨24, 0, 0, 0, 1⟩, .small)
  else if Nat.beq fnId 35 then some (C5Lin.ofBase ⟨34, 1, 0, 0, 0⟩, .small) else none

private def sigStepLookup (roMode : Bool) (tbl : IdTree (C5Lin × AbsKind))
    (fid : Nat) (argKs : List AbsKind) : Option (C5Lin × AbsKind) :=
  match callWrapperC5 roMode fid argKs with
  | some r => some r
  | none =>
    match tblLookup fid tbl with
    | none => none
    | some (cf, retK) =>
      if argsLeAux (fnArgCKindAt roMode) fid 0 argKs then some (cf, retK) else none

private def fnOrderOn : List Nat :=
  [24, 25, 29, 30, 31, 32,
   36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47,
   48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63,
   64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75]

private def fnOrderRo : List Nat :=
  [30, 57, 60, 61, 76]

private noncomputable def buildC5Tbl (roMode : Bool) (prog : List FFunc) (order : List Nat) :
    Option (IdTree (C5Lin × AbsKind)) :=
  buildTbl sigVmLayout c5CostAlg true (fnArgCKindAt roMode) .any
    (callWrapperC5 roMode) prog order

private def sigHandleOnlineBody : FStmt :=
  match SigProg.sigHandleFn.body with
  | .seq _ (.seq _ (.seq _ (.seq _ (.ifTrue _ _ (.seq _ (.seq _ (.seq _ (.seq _ (.ifTrue _ _ sOn))))))))) => sOn
  | _ => .skip

private def sigOnlineCap : C5Lin :=
  ⟨⟨1550, 0, 0, 14, 11⟩, ⟨1530, 4, 0, 19, 0⟩, ⟨360, 4, 0, 0, 0⟩⟩

private def sigRoCap : C5Lin :=
  ⟨⟨0, 0, 4, 0, 0⟩, ⟨0, 4, 0, 0, 0⟩, C5.zero⟩

private def c5LinStripSt (l : C5Lin) : C5Lin :=
  ⟨⟨0, l.base.t1, l.base.t2a, l.base.t2b, l.base.t3⟩,
   ⟨0, l.perOn.t1, l.perOn.t2a, l.perOn.t2b, l.perOn.t3⟩,
   ⟨0, l.perOff.t1, l.perOff.t2a, l.perOff.t2b, l.perOff.t3⟩⟩

private def sigHandleOnInitSt : List AbsKind :=
  [.vmFull, .any, .any, .small, .any, .any, .small, .any, .any, .any, .any, .any, .any, .any]

private noncomputable def checkAllC5 (prog : List FFunc) : Bool :=
  match buildC5Tbl false prog fnOrderOn, buildC5Tbl true prog fnOrderRo with
  | some tblOn, some tblRo =>
      let bodyOnOk :=
        match stepStmt sigVmLayout c5CostAlg true (sigStepLookup false tblOn)
            sigHandleOnlineBody sigHandleOnInitSt with
        | some (c, _) => c.le sigOnlineCap
        | none => false
      let bodyRoOk :=
        match tblLookup 76 tblRo with
        | some (c, _) => (c5LinStripSt c).le sigRoCap
        | none => false
      bodyOnOk && bodyRoOk
  | _, _ => false

set_option maxRecDepth 2048 in
private theorem checkAllC5_sigWitnessProg0 :
    checkAllC5 sigWitnessProg0List = true := (rfl)

private theorem checkAllC5_extract {prog : List FFunc} (h : checkAllC5 prog = true) :
    ∃ tblOn tblRo,
      buildC5Tbl false prog fnOrderOn = some tblOn ∧
      buildC5Tbl true prog fnOrderRo = some tblRo ∧
      (match stepStmt sigVmLayout c5CostAlg true (sigStepLookup false tblOn)
          sigHandleOnlineBody sigHandleOnInitSt with
       | some (c, _) => c.le sigOnlineCap
       | none => false) = true ∧
      (match tblLookup 76 tblRo with
       | some (c, _) => (c5LinStripSt c).le sigRoCap
       | none => false) = true := by
  unfold checkAllC5 at h
  cases hOn : buildC5Tbl false prog fnOrderOn with
  | none => rw [hOn] at h; cases h
  | some tblOn =>
    cases hRo : buildC5Tbl true prog fnOrderRo with
    | none => rw [hOn, hRo] at h; cases h
    | some tblRo =>
      rw [hOn, hRo] at h
      simp only [Bool.and_eq_true] at h
      exact ⟨tblOn, tblRo, rfl, rfl, h.1, h.2⟩

/-! #### 4c. Soundness of `c5CostAlg` + `StaticCost.stepStmt` → `eval_sigHandleFn_tiered` -/

private theorem c5_le_iff (a b : C5) :
    a.le b = true ↔
      a.st ≤ b.st ∧ a.t1 ≤ b.t1 ∧ a.t2a ≤ b.t2a ∧ a.t2b ≤ b.t2b ∧ a.t3 ≤ b.t3 := by
  simp only [C5.le, Bool.and_eq_true, Nat.ble_eq, and_assoc]

private theorem c5_le_of_max_left (a b : C5) : a.le (a.max b) = true := by
  rw [c5_le_iff]
  exact ⟨natMax_le_left _ _, natMax_le_left _ _, natMax_le_left _ _,
    natMax_le_left _ _, natMax_le_left _ _⟩

private theorem c5_le_of_max_right (a b : C5) : b.le (a.max b) = true := by
  rw [c5_le_iff]
  exact ⟨natMax_le_right _ _, natMax_le_right _ _, natMax_le_right _ _,
    natMax_le_right _ _, natMax_le_right _ _⟩

private theorem c5_add_mono {a1 a2 b1 b2 : C5}
    (ha : a1.le a2 = true) (hb : b1.le b2 = true) : (a1.add b1).le (a2.add b2) = true := by
  rw [c5_le_iff] at ha hb ⊢
  exact ⟨Nat.add_le_add ha.1 hb.1, Nat.add_le_add ha.2.1 hb.2.1,
    Nat.add_le_add ha.2.2.1 hb.2.2.1, Nat.add_le_add ha.2.2.2.1 hb.2.2.2.1,
    Nat.add_le_add ha.2.2.2.2 hb.2.2.2.2⟩

private theorem c5_scale_mono {k1 k2 : Nat} (hk : k1 ≤ k2) {a1 a2 : C5} (ha : a1.le a2 = true) :
    (a1.scale k1).le (a2.scale k2) = true := by
  rw [c5_le_iff] at ha ⊢
  exact ⟨Nat.mul_le_mul hk ha.1, Nat.mul_le_mul hk ha.2.1, Nat.mul_le_mul hk ha.2.2.1,
    Nat.mul_le_mul hk ha.2.2.2.1, Nat.mul_le_mul hk ha.2.2.2.2⟩

private theorem c5Lin_eval_add (mOn mOff : Nat) (a b : C5Lin) :
    (a.add b).eval mOn mOff = (a.eval mOn mOff).add (b.eval mOn mOff) := by
  simp only [C5Lin.eval, C5Lin.add, C5.add, C5.scale, C5.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [Nat.mul_add, Nat.mul_add]
     simp only [Nat.add_assoc, Nat.add_left_comm])

private theorem c5Lin_eval_ofBase (mOn mOff : Nat) (b : C5) :
    (C5Lin.ofBase b).eval mOn mOff = b := by
  cases b
  simp [C5Lin.ofBase, C5Lin.eval, C5.zero, C5.add, C5.scale]

private theorem c5Lin_eval_zero (mOn mOff : Nat) :
    C5Lin.zero.eval mOn mOff = C5.zero :=
  c5Lin_eval_ofBase mOn mOff C5.zero

private theorem c5Lin_eval_mono (mOn mOff : Nat) {a b : C5Lin} (h : a.le b = true) :
    (a.eval mOn mOff).le (b.eval mOn mOff) = true := by
  simp only [C5Lin.le, Bool.and_eq_true] at h
  exact c5_add_mono (c5_add_mono h.1.1 (c5_scale_mono (Nat.le_refl _) h.1.2))
    (c5_scale_mono (Nat.le_refl _) h.2)

private theorem c5Lin_le_max_left (a b : C5Lin) : a.le (a.max b) = true := by
  simp only [C5Lin.le, C5Lin.max, Bool.and_eq_true]
  exact ⟨⟨c5_le_of_max_left _ _, c5_le_of_max_left _ _⟩, c5_le_of_max_left _ _⟩

private theorem c5Lin_le_max_right (a b : C5Lin) : b.le (a.max b) = true := by
  simp only [C5Lin.le, C5Lin.max, Bool.and_eq_true]
  exact ⟨⟨c5_le_of_max_right _ _, c5_le_of_max_right _ _⟩, c5_le_of_max_right _ _⟩

private def c5OracleCostAux (nIO t1 t2a t2b t3 : Nat) : FCost :=
  { steps := t1 * sigTier1Cost.steps + t2a * sigTier2aCost.steps +
             t2b * (sigTier2bCost nIO).steps + t3 * (sigTier3Cost nIO).steps
    bulk  := t1 * sigTier1Cost.bulk + t2a * sigTier2aCost.bulk +
             t2b * (sigTier2bCost nIO).bulk + t3 * (sigTier3Cost nIO).bulk
    q     := t1 + t2a + t2b + t3
    heap  := t1 * sigTier1Cost.heap + t2a * sigTier2aCost.heap +
             t2b * (sigTier2bCost nIO).heap + t3 * (sigTier3Cost nIO).heap }

private def c5OracleCost (nIO : Nat) (B : C5) : FCost :=
  c5OracleCostAux nIO B.t1 B.t2a B.t2b B.t3

private theorem c5OracleCost_stripSt (nIO : Nat) (B : C5) :
    c5OracleCost nIO ⟨0, B.t1, B.t2a, B.t2b, B.t3⟩ = c5OracleCost nIO B := rfl

private theorem c5OracleCost_ofSt (nIO s : Nat) :
    c5OracleCost nIO (C5.ofSt s) = {} := by
  simp [c5OracleCost, c5OracleCostAux, C5.ofSt]

private theorem c5OracleCost_add (nIO : Nat) (a b : C5) :
    c5OracleCost nIO (a.add b) = c5OracleCost nIO a + c5OracleCost nIO b := by
  show FCost.mk _ _ _ _ = FCost.mk _ _ _ _
  simp only [FCost.mk.injEq, C5.add, c5OracleCost, c5OracleCostAux]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [Nat.add_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm])

private theorem c5OracleCost_mono (nIO : Nat) {a b : C5} (h : a.le b = true) :
    costLe (c5OracleCost nIO a) (c5OracleCost nIO b) := by
  rw [c5_le_iff] at h
  rcases h with ⟨_, h1, h2a, h2b, h3⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul_right _ h2a))
        (Nat.mul_le_mul_right _ h2b))
      (Nat.mul_le_mul_right _ h3)
  · exact Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul_right _ h2a))
        (Nat.mul_le_mul_right _ h2b))
      (Nat.mul_le_mul_right _ h3)
  · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2a) h2b) h3
  · exact Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul_right _ h2a))
        (Nat.mul_le_mul_right _ h2b))
      (Nat.mul_le_mul_right _ h3)

private theorem c5OracleCost_t1 (nIO st : Nat) :
    c5OracleCost nIO ⟨st, 1, 0, 0, 0⟩ = sigTier1Cost := by
  simp [c5OracleCost, c5OracleCostAux, sigTier1Cost]

private theorem c5OracleCost_t2a (nIO st : Nat) :
    c5OracleCost nIO ⟨st, 0, 1, 0, 0⟩ = sigTier2aCost := by
  simp [c5OracleCost, c5OracleCostAux, sigTier2aCost]

private theorem c5OracleCost_t2b (nIO st : Nat) :
    c5OracleCost nIO ⟨st, 0, 0, 1, 0⟩ = sigTier2bCost nIO := by
  simp [c5OracleCost, c5OracleCostAux, sigTier2bCost]

private theorem c5OracleCost_t3 (nIO st : Nat) :
    c5OracleCost nIO ⟨st, 0, 0, 0, 1⟩ = sigTier3Cost nIO := by
  simp [c5OracleCost, c5OracleCostAux, sigTier3Cost]

private def Cost5Rel (roMode : Bool) (nIO : Nat) (B : C5) (c0 c1 : FCost) : Prop :=
  (if roMode then c1.steps ≤ c0.steps + (c5OracleCost nIO B).steps
   else c1.steps ≤ B.st + (c5OracleCost nIO B).steps) ∧
  c1.bulk ≤ c0.bulk + (c5OracleCost nIO B).bulk ∧
  c1.q = c0.q ∧
  c1.heap ≤ c0.heap + (c5OracleCost nIO B).heap

private theorem cost5Rel_pure {roMode : Bool} {nIO s : Nat} {d : FCost} (hSt : d.steps ≤ s) :
    Cost5Rel roMode nIO (C5.ofSt s) d d := by
  have hO : c5OracleCost nIO (C5.ofSt s) = {} := c5OracleCost_ofSt nIO s
  refine ⟨?_, ?_, rfl, ?_⟩
  · rw [hO]
    cases roMode with
    | true => exact Nat.le_refl _
    | false => exact hSt
  · rw [hO]; exact Nat.le_refl _
  · rw [hO]; exact Nat.le_refl _

private theorem cost5Rel_avl {nIO : Nat} {c : FCost} :
    Cost5Rel true nIO C5.zero c c := by
  refine ⟨?_, ?_, rfl, ?_⟩ <;> simp [c5OracleCost, c5OracleCostAux, C5.zero]

private theorem cost5Rel_add {roMode : Bool} {nIO : Nat} {B1 B2 : C5} {c0a c1a c0b c1b : FCost}
    (ha : Cost5Rel roMode nIO B1 c0a c1a) (hb : Cost5Rel roMode nIO B2 c0b c1b) :
    Cost5Rel roMode nIO (B1.add B2) (c0a + c0b) (c1a + c1b) := by
  rcases ha with ⟨hSa, hBa, hQa, hHa⟩
  rcases hb with ⟨hSb, hBb, hQb, hHb⟩
  have hO := c5OracleCost_add nIO B1 B2
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases roMode with
    | true =>
      simp only [↓reduceIte] at hSa hSb ⊢
      rw [SigListEval.fcost_add_steps_eq, SigListEval.fcost_add_steps_eq, hO,
        SigListEval.fcost_add_steps_eq]
      have := Nat.add_le_add hSa hSb
      simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using this
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hSa hSb ⊢
      rw [SigListEval.fcost_add_steps_eq, hO, SigListEval.fcost_add_steps_eq]
      show c1a.steps + c1b.steps ≤ (B1.st + B2.st) + ((c5OracleCost nIO B1).steps + (c5OracleCost nIO B2).steps)
      have := Nat.add_le_add hSa hSb
      simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using this
  · rw [SigListEval.fcost_add_bulk_eq, SigListEval.fcost_add_bulk_eq, hO,
      SigListEval.fcost_add_bulk_eq]
    have := Nat.add_le_add hBa hBb
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using this
  · rw [SigListEval.fcost_add_q_eq, SigListEval.fcost_add_q_eq, hQa, hQb]
  · rw [SigListEval.fcost_add_heap_eq, SigListEval.fcost_add_heap_eq, hO,
      SigListEval.fcost_add_heap_eq]
    have := Nat.add_le_add hHa hHb
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using this

private theorem cost5Rel_mono {roMode : Bool} {nIO : Nat} {a b : C5}
    (hle : a.le b = true) {c0 c1 : FCost} (h : Cost5Rel roMode nIO a c0 c1) :
    Cost5Rel roMode nIO b c0 c1 := by
  have hO := c5OracleCost_mono nIO hle
  have hSt : a.st ≤ b.st := (c5_le_iff a b).mp hle |>.1
  rcases h with ⟨hS, hB, hQ, hH⟩
  refine ⟨?_, Nat.le_trans hB (Nat.add_le_add_left hO.2.1 _), hQ,
    Nat.le_trans hH (Nat.add_le_add_left hO.2.2.2 _)⟩
  cases roMode with
  | true =>
    simp only [↓reduceIte] at hS ⊢
    exact Nat.le_trans hS (Nat.add_le_add_left hO.1 _)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hS ⊢
    exact Nat.le_trans hS (Nat.add_le_add hSt hO.1)

private theorem cost5Rel_stripSt_ro {nIO : Nat} {B : C5} {c0 c1 : FCost}
    (h : Cost5Rel true nIO B c0 c1) :
    Cost5Rel true nIO ⟨0, B.t1, B.t2a, B.t2b, B.t3⟩ c0 c1 := by
  unfold Cost5Rel at h ⊢
  simp only [↓reduceIte] at h ⊢
  rw [c5OracleCost_stripSt]
  exact h

private theorem c5_add_comm (a b : C5) : a.add b = b.add a := by
  cases a; cases b; simp only [C5.add, Nat.add_comm]

private theorem c5_add_assoc (a b c : C5) : (a.add b).add c = a.add (b.add c) := by
  cases a; cases b; cases c; simp only [C5.add, Nat.add_assoc]

private theorem c5_scale_zero (a : C5) : a.scale 0 = C5.zero := by
  cases a; simp [C5.scale, C5.zero]

private theorem c5_scale_add_one (k : Nat) (a : C5) :
    a.scale (k + 1) = a.add (a.scale k) := by
  cases a; simp only [C5.scale, C5.add, Nat.succ_mul, Nat.add_comm]

private theorem c5_scale_add (k1 k2 : Nat) (a : C5) :
    a.scale (k1 + k2) = (a.scale k1).add (a.scale k2) := by
  cases a; simp only [C5.scale, C5.add, Nat.add_mul]

private theorem c5_le_refl (a : C5) : a.le a = true :=
  (c5_le_iff a a).mpr ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

private theorem c5_add_zero_right (a : C5) : a.add C5.zero = a := by
  cases a; simp [C5.add, C5.zero]

private theorem c5_zero_le (a : C5) : C5.zero.le a = true :=
  (c5_le_iff C5.zero a).mpr ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

private theorem c5_ofSt1_le_repeatCost (cB : C5Lin) :
    ∀ (k : Nat), (C5Lin.ofSt 1).le (repeatCost c5CostAlg cB k) = true
  | 0 => by
    simp only [repeatCost, c5CostAlg, C5Lin.le, Bool.and_eq_true]
    exact ⟨⟨c5_le_refl _, c5_le_refl _⟩, c5_le_refl _⟩
  | k + 1 => by
    simp only [repeatCost, c5CostAlg, C5Lin.le, C5Lin.add, C5Lin.ofSt, C5Lin.ofBase, Bool.and_eq_true]
    refine ⟨⟨?_, c5_zero_le _⟩, c5_zero_le _⟩
    have h1 := c5_add_mono (c5_add_mono (c5_le_refl (C5.ofSt 1)) (c5_zero_le cB.base))
      (c5_zero_le (repeatCost c5CostAlg cB k).base)
    rw [c5_add_zero_right, c5_add_zero_right] at h1
    exact h1

private theorem repeatCost_eval_eq (cB : C5Lin) (mOn mOff : Nat)
    (hOn : cB.perOn = C5.zero) (hOff : cB.perOff = C5.zero) :
    ∀ (k : Nat), (repeatCost c5CostAlg cB k).eval mOn mOff =
      (C5.ofSt 1).add ((cB.base.add (C5.ofSt 1)).scale k)
  | 0 => by
    simp only [repeatCost, c5CostAlg, C5Lin.ofSt, c5Lin_eval_ofBase, c5_scale_zero, c5_add_zero_right]
  | k + 1 => by
    have ih := repeatCost_eval_eq cB mOn mOff hOn hOff k
    change (C5Lin.add (C5Lin.add (C5Lin.ofSt 1) cB) (repeatCost c5CostAlg cB k)).eval mOn mOff = _
    rw [c5Lin_eval_add, c5Lin_eval_add, ih]
    have hZ0 : ∀ x, C5.zero.scale x = C5.zero := fun x => by simp [C5.scale, C5.zero]
    have hB : cB.eval mOn mOff = cB.base := by
      simp only [C5Lin.eval, hOn, hOff, hZ0, c5_add_zero_right]
    rw [C5Lin.ofSt, c5Lin_eval_ofBase, hB, c5_scale_add_one]
    rw [c5_add_comm (C5.ofSt 1) cB.base]
    rw [← c5_add_assoc, c5_add_comm (cB.base.add (C5.ofSt 1)) (C5.ofSt 1), c5_add_assoc]

private theorem c5CostRelSpec (roMode : Bool) (n mOn mOff : Nat) :
    CostRelSpec c5CostAlg mOn mOff (shcrMaxB n)
      (fun l c0 c1 => Cost5Rel roMode (n + 2 ^ 18) (l.eval mOn mOff) c0 c1) :=
  { pure_le := fun hSt => by
      dsimp only [c5CostAlg]; rw [C5Lin.ofSt, c5Lin_eval_ofBase]; exact cost5Rel_pure hSt
    zero_le := by
      dsimp only [c5CostAlg]; rw [c5Lin_eval_zero]; exact cost5Rel_pure (Nat.le_refl 0)
    add_compat := fun ha hb => by
      dsimp only [c5CostAlg]; rw [c5Lin_eval_add]; exact cost5Rel_add ha hb
    max_left := fun h =>
      cost5Rel_mono (c5Lin_eval_mono mOn mOff (c5Lin_le_max_left _ _)) h
    max_right := fun h =>
      cost5Rel_mono (c5Lin_eval_mono mOn mOff (c5Lin_le_max_right _ _)) h
    xorM_le := fun hX _ => by cases hX
    ofSt1_le_repeat := fun cB k c0 c1 h => by
      dsimp only [c5CostAlg] at h
      exact cost5Rel_mono (c5Lin_eval_mono mOn mOff (c5_ofSt1_le_repeatCost cB k)) h
    mulLoop_ok := fun {kCur cB lp k c0 c1} hLK hK hMul hRep => by
      dsimp only [c5CostAlg] at hMul
      have hZeroSplit : ∀ (hZ : ((cB.add (C5Lin.ofSt 1)).perOn.isZero &&
          (cB.add (C5Lin.ofSt 1)).perOff.isZero) = true),
          cB.perOn = C5.zero ∧ cB.perOff = C5.zero := by
        intro hZ
        have hC5Z : ∀ c : C5, c.isZero = true → c = C5.zero := fun ⟨s, a, b, d, e⟩ h => by
          simp only [C5.isZero, Bool.and_eq_true, Nat.beq_eq] at h
          rcases h with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rfl
        simp only [Bool.and_eq_true, C5Lin.add, C5Lin.ofSt, C5Lin.ofBase, c5_add_zero_right] at hZ
        exact ⟨hC5Z _ hZ.1, hC5Z _ hZ.2⟩
      have hZ0 : ∀ x, C5.zero.scale x = C5.zero := fun x => by simp [C5.scale, C5.zero]
      cases kCur with
      | nilList =>
        dsimp only [c5MulLoop] at hMul; cases hMul
        have hK0 : k = 0 := Nat.eq_zero_of_le_zero hK
        subst hK0; exact hRep
      | onList =>
        dsimp only [c5MulLoop] at hMul
        split at hMul
        · rename_i hZ; cases hMul
          rcases hZeroSplit hZ with ⟨hOn, hOff⟩
          rw [repeatCost_eval_eq cB mOn mOff hOn hOff k] at hRep
          refine cost5Rel_mono ?_ hRep
          dsimp only [C5Lin.eval, C5Lin.add, C5Lin.ofSt, C5Lin.ofBase]
          rw [hZ0, c5_add_zero_right]
          exact c5_add_mono (c5_le_refl _) (c5_scale_mono hK (c5_le_refl _))
        · cases hMul
      | offList =>
        dsimp only [c5MulLoop] at hMul
        split at hMul
        · rename_i hZ; cases hMul
          rcases hZeroSplit hZ with ⟨hOn, hOff⟩
          rw [repeatCost_eval_eq cB mOn mOff hOn hOff k] at hRep
          refine cost5Rel_mono ?_ hRep
          dsimp only [C5Lin.eval, C5Lin.add, C5Lin.ofSt, C5Lin.ofBase]
          rw [hZ0, c5_add_zero_right]
          exact c5_add_mono (c5_le_refl _) (c5_scale_mono hK (c5_le_refl _))
        · cases hMul
      | fgList =>
        dsimp only [c5MulLoop] at hMul
        split at hMul
        · rename_i hZ; cases hMul
          rcases hZeroSplit hZ with ⟨hOn, hOff⟩
          rw [repeatCost_eval_eq cB mOn mOff hOn hOff k] at hRep
          refine cost5Rel_mono ?_ hRep
          dsimp only [C5Lin.eval, C5Lin.add, C5Lin.ofSt, C5Lin.ofBase]
          rw [c5_add_assoc, ← c5_scale_add, Nat.add_comm mOn mOff]
          exact c5_add_mono (c5_le_refl _) (c5_scale_mono hK (c5_le_refl _))
        · cases hMul
      | _ => cases hLK }

private theorem sigDdhOracleOk_sig {roMode : Bool} {n : Nat}
    {q : SigDdhW.Domain} {qCap aCap : Nat} {B : C5}
    (hFix : isFixedAnsSigDdh q = true)
    (hQCap : sigDdhQueryCap q ≤ qCap) (hACap : sigDdhAnsCap q ≤ aCap)
    (hTier : costLe (sigDdhTierCost (n + 2 ^ 18) qCap aCap) (c5OracleCost (n + 2 ^ 18) B)) :
    SigDdhOracleOk
      (restrictOracleHandler sigDdhAnsBudget sigDdhOracleHandlerZero)
      (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
      q qCap aCap (Cost5Rel roMode (n + 2 ^ 18) B) := by
  have hSch0 : (Lib.Crypto.wireSchemaEqb primSigDdhQuerySchema primSigDdhQuerySchema &&
      Lib.Crypto.wireSchemaEqb primSigDdhRespSchema primSigDdhRespSchema) = true := by
    rw [Lib.Crypto.wireSchemaEqb_refl, Lib.Crypto.wireSchemaEqb_refl]; rfl
  have hSch1 : (wireSchemaEqb primSigDdhQuerySchema primSigDdhQuerySchema &&
      wireSchemaEqb primSigDdhRespSchema primSigDdhRespSchema) = true := by
    rw [wireSchemaEqb_refl, wireSchemaEqb_refl]; rfl
  have hCapCond : isFixedAnsSigDdh q = true ∧ sigDdhQueryCap q ≤ qCap ∧ sigDdhAnsCap q ≤ aCap :=
    ⟨hFix, hQCap, hACap⟩
  unfold SigDdhOracleOk restrictOracleHandler sigDdhOracleHandlerZero
    Pqxdh.Common.SigDdhLib.sigDdhOracleHandlerWith sigTieredOracleHandlerCap
  simp only [hSch0, hSch1, Pqxdh.Common.SigDdhLib.fvalToPrimSigDdhQuery_toFVal, hCapCond, and_self, ↓reduceIte]
  have hRel : Cost5Rel roMode (n + 2 ^ 18) B { q := 1 } (sigDdhTierCost (n + 2 ^ 18) qCap aCap) := by
    have hQ1 : (sigDdhTierCost (n + 2 ^ 18) qCap aCap).q = 1 := by
      unfold sigDdhTierCost; split; · rfl
      · split; · rfl
        · split <;> rfl
    refine ⟨?_, by simpa only [Nat.zero_add] using hTier.2.1, hQ1,
      by simpa only [Nat.zero_add] using hTier.2.2.2⟩
    cases roMode with
    | true => simp only [↓reduceIte, Nat.zero_add]; exact hTier.1
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.le_trans hTier.1 (Nat.le_add_left _ _)
  rcases q with pq | (sq | dq) <;>
    (simp only [simulateQ_bind, simulateQ_query, simulateQ_pure, restrictAnsAt, bind_map_left];
     exact .liftBind fun r => .pure ⟨rfl, ⟨r.1, r.2, rfl⟩, hRel⟩)

private theorem isFixedAnsPrim_eq_sc (q : PrimQuery) :
    isFixedAnsPrim q = isFixedAnsPrimSC q := by
  cases q <;> rfl

private theorem cost5Rel_wrap_add {roMode : Bool} {nIO : Nat} {B : C5} {cPre c0 c1 : FCost}
    (hSt : cPre.steps + 3 ≤ B.st)
    (hOr : Cost5Rel roMode nIO ⟨0, B.t1, B.t2a, B.t2b, B.t3⟩ c0 c1) :
    Cost5Rel roMode nIO B (cPre + (c0 + { steps := 3 })) (cPre + (c1 + { steps := 3 })) := by
  have hComb := cost5Rel_add (cost5Rel_pure (Nat.le_refl cPre.steps))
    (cost5Rel_add hOr (cost5Rel_pure (d := { steps := 3 }) (Nat.le_refl 3)))
  refine cost5Rel_mono ?_ hComb
  rw [c5_le_iff]
  exact ⟨by simpa [C5.add, C5.ofSt] using hSt, by simp [C5.add, C5.ofSt],
    by simp [C5.add, C5.ofSt], by simp [C5.add, C5.ofSt], by simp [C5.add, C5.ofSt]⟩

private theorem prim1_t2a_bound {n : Nat} {bs : Bytes} (h32 : bs.length ≤ 32) :
    costLe (sigDdhTierCost (n + 2 ^ 18) (9 * bs.length + 16) (9 * bs.length + 16 + 131072))
      (c5OracleCost (n + 2 ^ 18) ⟨0, 0, 1, 0, 0⟩) := by
  have hq : 9 * bs.length + 16 ≤ 310 :=
    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 9 h32) 16) (by decide)
  have ha : 9 * bs.length + 16 + 131072 ≤ 132000 :=
    Nat.le_trans (Nat.add_le_add_right hq 131072) (by decide)
  rw [c5OracleCost_t2a]
  exact sigDdhTierCost_le_t2a (nIO := n + 2 ^ 18) hq ha

private theorem prim1_t2b_bound {n : Nat} {bs : Bytes} (hB : bs.length ≤ shcrMaxB n) :
    costLe (sigDdhTierCost (n + 2 ^ 18) (9 * bs.length + 16) (9 * bs.length + 16 + 131072))
      (c5OracleCost (n + 2 ^ 18) ⟨0, 0, 0, 1, 0⟩) := by
  have h9 : 9 * bs.length ≤ n + 2 ^ 18 :=
    Nat.le_trans (Nat.mul_le_mul_left 9 hB) (nine_mul_shcrMaxB_le n)
  have hq : 9 * bs.length + 16 ≤ (n + 2 ^ 18) + 16 := Nat.add_le_add_right h9 16
  have ha : 9 * bs.length + 16 + 131072 ≤ (n + 2 ^ 18) + 131100 := by
    rw [Nat.add_assoc]; exact Nat.add_le_add h9 (by decide)
  rw [c5OracleCost_t2b]
  exact sigDdhTierCost_le_t2b (nIO := n + 2 ^ 18) hq ha

private theorem prim_t3_bound {n qCap aCap : Nat} :
    costLe (sigDdhTierCost (n + 2 ^ 18) qCap aCap)
      (c5OracleCost (n + 2 ^ 18) ⟨0, 0, 0, 0, 1⟩) := by
  rw [c5OracleCost_t3]
  exact sigDdhTierCost_le_t3 (nIO := n + 2 ^ 18) (Nat.le_add_left _ _)

private theorem callWrapperC5_sound {roMode : Bool} {n mOn mOff : Nat} {p : FProg}
    (hAvl : HasAvlFns p avlBaseId) (hPrim : Pqxdh.Common.SigDdhLib.PrimSigDdhInstalled cryptoBaseId p)
    {fnId : Nat} {argKs : List AbsKind} {cw : C5Lin} {retK : AbsKind}
    (hWrap : callWrapperC5 roMode fnId argKs = some (cw, retK))
    {fn : FFunc} (hAt : p[fnId]? = some fn)
    {fuel : Nat} {argVals : List FVal} (hAr : argVals.length = fn.arity)
    (hArgsLen : argVals.length = argKs.length)
    (hArgsOk : ∀ i (hi : i < argVals.length),
      AbsKindOk sigVmLayout mOn mOff (shcrMaxB n) (argKs.getD i .any) argVals[i]) :
    SameTree (OptRel (fun e c0 c1 =>
        AbsKindOk sigVmLayout mOn mOff (shcrMaxB n) retK (e 0) ∧
        Cost5Rel roMode (n + 2 ^ 18) (cw.eval mOn mOff) c0 c1))
      (evalFStmt (restrictOracleHandler sigDdhAnsBudget sigDdhOracleHandlerZero)
        p fuel fn.body (mkCalleeEnv argVals))
      (evalFStmt (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
        p fuel fn.body (mkCalleeEnv argVals)) := by
  have hM16 : 16384 ≤ shcrMaxB n := Nat.le_max_left _ _
  have hLookupPrim : ∀ (k : Nat) (hk : k < Pqxdh.Common.SigDdhLib.primSigDdhCryptoFnsCount),
      p[5 + k]? = some ((Pqxdh.Common.SigDdhLib.primSigDdhCryptoFns 5)[k]'(by
        simpa [Pqxdh.Common.SigDdhLib.primSigDdhCryptoFns_size] using hk)) :=
    fun k hk => Pqxdh.Common.SigDdhLib.primSigDdhInstalled_lookup hPrim hk
  have hRetSmall : ∀ (q : PrimQuery) (a : primSpec.Range q),
      isFixedAnsPrim q = true → ShortAnsAt SigDdhW sigDdhAnsBudget (.inl q) a →
      AbsKindOk sigVmLayout mOn mOff (shcrMaxB n) .small (primAnsToFVal q a) :=
    fun q a hFix hSh => fvalBytesLe_of_fvalSmall _
      (fvalSmall_of_shortAns_prim (B := 1) (Nat.le_refl 1) hM16 q
        (isFixedAnsPrim_eq_sc q ▸ hFix) a ((shortAns_sigDdh_prim_iff q a).mp hSh))
  have hP1 : ∀ (tag : Nat) (ctor : Bytes → PrimQuery) (B : C5) (v0 : FVal),
      (∀ bs, primQueryToFVal (ctor bs) = .tagged tag (.bytes bs)) → (∀ bs, isFixedAnsPrim (ctor bs) = true) →
      (∀ bs, primQueryCap (ctor bs) = 9 * bs.length + 16) → (∀ bs, primAnsCap (ctor bs) = 9 * bs.length + 16 + 131072) →
      12 ≤ B.st → (∀ bs, v0 = .bytes bs → costLe (sigDdhTierCost (n + 2 ^ 18) (9 * bs.length + 16) (9 * bs.length + 16 + 131072))
        (c5OracleCost (n + 2 ^ 18) ⟨0, B.t1, B.t2a, B.t2b, B.t3⟩)) →
      SameTree (OptRel (fun e c0 c1 => AbsKindOk sigVmLayout mOn mOff (shcrMaxB n) .small (e 0) ∧ Cost5Rel roMode (n + 2 ^ 18) B c0 c1))
        (evalFStmt (restrictOracleHandler sigDdhAnsBudget sigDdhOracleHandlerZero) p fuel (Pqxdh.Common.SigDdhLib.liftPrimOracleFn (Lib.Crypto.mkPrim1Fn tag)).body (mkCalleeEnv [v0]))
        (evalFStmt (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n)) p fuel (Pqxdh.Common.SigDdhLib.liftPrimOracleFn (Lib.Crypto.mkPrim1Fn tag)).body (mkCalleeEnv [v0])) :=
    fun tag ctor B v0 hTag hFix hQC hAC hSt hTier =>
      evalFStmt_liftPrim1_sameTree (R := fun v c0 c1 => AbsKindOk sigVmLayout mOn mOff (shcrMaxB n) .small v ∧ Cost5Rel roMode (n + 2 ^ 18) B c0 c1)
        tag ctor hTag v0 fun b0 _ hV hStP =>
        (sigDdhOracleOk_sig (roMode := roMode) (q := .inl (ctor b0)) (hFix b0) (by rw [sigDdhQueryCap, hQC b0]) (by rw [sigDdhAnsCap, hAC b0]) (hTier b0 hV)).mono
          fun _ _ hC a hSh => ⟨hRetSmall _ a (hFix b0) hSh, cost5Rel_wrap_add (by rw [hStP]; exact hSt) hC⟩
  have hP2 : ∀ (tag : Nat) (ctor : Bytes → Bytes → PrimQuery) (v0 v1 : FVal),
      (∀ b0 b1, primQueryToFVal (ctor b0 b1) = .tagged tag (.tuple [.bytes b0, .bytes b1])) → (∀ b0 b1, isFixedAnsPrim (ctor b0 b1) = true) →
      (∀ b0 b1, primQueryCap (ctor b0 b1) = 9 * (b0.length + b1.length) + 16) → (∀ b0 b1, primAnsCap (ctor b0 b1) = 9 * (b0.length + b1.length) + 16 + 131072) →
      SameTree (OptRel (fun e c0 c1 => AbsKindOk sigVmLayout mOn mOff (shcrMaxB n) .small (e 0) ∧ Cost5Rel roMode (n + 2 ^ 18) ⟨24, 0, 0, 0, 1⟩ c0 c1))
        (evalFStmt (restrictOracleHandler sigDdhAnsBudget sigDdhOracleHandlerZero) p fuel (Pqxdh.Common.SigDdhLib.liftPrimOracleFn (Lib.Crypto.mkPrim2Fn tag false)).body (mkCalleeEnv [v0, v1]))
        (evalFStmt (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n)) p fuel (Pqxdh.Common.SigDdhLib.liftPrimOracleFn (Lib.Crypto.mkPrim2Fn tag false)).body (mkCalleeEnv [v0, v1])) :=
    fun tag ctor v0 v1 hTag hFix hQC hAC =>
      evalFStmt_liftPrim2_sameTree (R := fun v c0 c1 => AbsKindOk sigVmLayout mOn mOff (shcrMaxB n) .small v ∧ Cost5Rel roMode (n + 2 ^ 18) ⟨24, 0, 0, 0, 1⟩ c0 c1)
        tag ctor hTag v0 v1 fun b0 b1 _ _ _ hStP =>
        (sigDdhOracleOk_sig (roMode := roMode) (q := .inl (ctor b0 b1)) (hFix b0 b1) (by rw [sigDdhQueryCap, hQC b0 b1]) (by rw [sigDdhAnsCap, hAC b0 b1]) prim_t3_bound).mono
          fun _ _ hC a hSh => ⟨hRetSmall _ a (hFix b0 b1) hSh, cost5Rel_wrap_add (by rw [hStP]; decide) hC⟩
  have hP3 : ∀ (tag : Nat) (ctor : Bytes → Bytes → Bytes → PrimQuery) (v0 v1 v2 : FVal),
      (∀ b0 b1 b2, primQueryToFVal (ctor b0 b1 b2) = .tagged tag (.tuple [.bytes b0, .tuple [.bytes b1, .bytes b2]])) → (∀ b0 b1 b2, isFixedAnsPrim (ctor b0 b1 b2) = true) →
      (∀ b0 b1 b2, primQueryCap (ctor b0 b1 b2) = 9 * (b0.length + b1.length + b2.length) + 16) → (∀ b0 b1 b2, primAnsCap (ctor b0 b1 b2) = 9 * (b0.length + b1.length + b2.length) + 16 + 131072) →
      SameTree (OptRel (fun e c0 c1 => AbsKindOk sigVmLayout mOn mOff (shcrMaxB n) .small (e 0) ∧ Cost5Rel roMode (n + 2 ^ 18) ⟨28, 0, 0, 0, 1⟩ c0 c1))
        (evalFStmt (restrictOracleHandler sigDdhAnsBudget sigDdhOracleHandlerZero) p fuel (Pqxdh.Common.SigDdhLib.liftPrimOracleFn (Lib.Crypto.mkPrim3Fn tag)).body (mkCalleeEnv [v0, v1, v2]))
        (evalFStmt (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n)) p fuel (Pqxdh.Common.SigDdhLib.liftPrimOracleFn (Lib.Crypto.mkPrim3Fn tag)).body (mkCalleeEnv [v0, v1, v2])) :=
    fun tag ctor v0 v1 v2 hTag hFix hQC hAC =>
      evalFStmt_liftPrim3_sameTree (R := fun v c0 c1 => AbsKindOk sigVmLayout mOn mOff (shcrMaxB n) .small v ∧ Cost5Rel roMode (n + 2 ^ 18) ⟨28, 0, 0, 0, 1⟩ c0 c1)
        tag ctor hTag v0 v1 v2 fun b0 b1 b2 _ _ _ _ hStP =>
        (sigDdhOracleOk_sig (roMode := roMode) (q := .inl (ctor b0 b1 b2)) (hFix b0 b1 b2) (by rw [sigDdhQueryCap, hQC b0 b1 b2]) (by rw [sigDdhAnsCap, hAC b0 b1 b2]) prim_t3_bound).mono
          fun _ _ hC a hSh => ⟨hRetSmall _ a (hFix b0 b1 b2) hSh, cost5Rel_wrap_add (by rw [hStP]; decide) hC⟩
  by_cases hLt5 : fnId < 5
  · have hRoCw : roMode = true ∧ cw = C5Lin.zero ∧ retK = .any := by
      match fnId with
      | 0 | 1 | 2 | 3 | 4 => cases roMode with | true => cases hWrap; exact ⟨rfl, rfl, rfl⟩ | false => cases hWrap
      | _ + 5 => exact absurd hLt5 (Nat.not_lt_of_ge (Nat.le_add_left 5 _))
    rcases hRoCw with ⟨rfl, rfl, rfl⟩
    rw [(evalFStmt_avl_ok (oh0 := restrictOracleHandler sigDdhAnsBudget sigDdhOracleHandlerZero)
      (oh1 := restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n)) (fuel := fuel) hAvl hLt5 (mkCalleeEnv argVals) hAt).1, c5Lin_eval_zero]
    exact SameTree.refl (fun o => by cases o with | none => trivial | some ec => exact ⟨rfl, trivial, cost5Rel_avl⟩) _
  · match fnId with
  | 0 | 1 | 2 | 3 | 4 => exact absurd (by decide) hLt5
  | 5 => cases hWrap; rw [hLookupPrim 0 (by decide)] at hAt; cases hAt; rcases argVals with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩ <;> cases hAr; rw [c5Lin_eval_ofBase]; exact hP2 0 .x25519 v0 v1 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  | 6 =>
    rw [hLookupPrim 1 (by decide)] at hAt; cases hAt; rcases argVals with _ | ⟨v0, _ | _⟩ <;> cases hAr
    rcases argKs with _ | ⟨k0, _ | _⟩ <;> cases hArgsLen
    change (if k0.le .small then some (C5Lin.ofBase ⟨20, 0, 0, 1, 0⟩, .small)
      else some (C5Lin.ofBase ⟨20, 0, 0, 0, 1⟩, .small)) = some (cw, retK) at hWrap
    split at hWrap
    · rename_i hB; cases hWrap; rw [c5Lin_eval_ofBase]
      exact hP1 1 .x25519Base ⟨20, 0, 0, 1, 0⟩ v0 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (by decide) fun bs hEq => by
        have h := hArgsOk 0 (Nat.zero_lt_succ _); rw [hEq] at h
        exact prim1_t2b_bound (absKindOk_le sigVmLayout_wf hM16 hB h)
    · cases hWrap; rw [c5Lin_eval_ofBase]
      exact hP1 1 .x25519Base ⟨20, 0, 0, 0, 1⟩ v0 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (by decide) (fun _ _ => prim_t3_bound)
  | 7 =>
    rw [hLookupPrim 2 (by decide)] at hAt; cases hAt; rcases argVals with _ | ⟨v0, _ | _⟩ <;> cases hAr
    rcases argKs with _ | ⟨k0, _ | _⟩ <;> cases hArgsLen
    change (if k0.le .bytes32 then some (C5Lin.ofBase ⟨20, 0, 1, 0, 0⟩, .small)
      else if k0.le .small then some (C5Lin.ofBase ⟨20, 0, 0, 1, 0⟩, .small)
      else some (C5Lin.ofBase ⟨20, 0, 0, 0, 1⟩, .small)) = some (cw, retK) at hWrap
    split at hWrap
    · rename_i h32; cases hWrap; rw [c5Lin_eval_ofBase]
      exact hP1 2 .isCanonical ⟨20, 0, 1, 0, 0⟩ v0 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (by decide) fun bs hEq => by
        have h := hArgsOk 0 (Nat.zero_lt_succ _); rw [hEq] at h
        rcases absKindOk_le sigVmLayout_wf hM16 h32 h with ⟨_, hInj, hLen⟩; cases hInj; exact prim1_t2a_bound hLen
    · split at hWrap
      · rename_i hB; cases hWrap; rw [c5Lin_eval_ofBase]
        exact hP1 2 .isCanonical ⟨20, 0, 0, 1, 0⟩ v0 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (by decide) fun bs hEq => by
          have h := hArgsOk 0 (Nat.zero_lt_succ _); rw [hEq] at h
          exact prim1_t2b_bound (absKindOk_le sigVmLayout_wf hM16 hB h)
      · cases hWrap; rw [c5Lin_eval_ofBase]
        exact hP1 2 .isCanonical ⟨20, 0, 0, 0, 1⟩ v0 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (by decide) (fun _ _ => prim_t3_bound)
  | 8 =>
    rw [hLookupPrim 3 (by decide)] at hAt; cases hAt; rcases argVals with _ | ⟨v0, _ | _⟩ <;> cases hAr
    rcases argKs with _ | ⟨k0, _ | _⟩ <;> cases hArgsLen
    change (if k0.le .small then some (C5Lin.ofBase ⟨20, 0, 0, 1, 0⟩, .small)
      else some (C5Lin.ofBase ⟨20, 0, 0, 0, 1⟩, .small)) = some (cw, retK) at hWrap
    split at hWrap
    · rename_i hB; cases hWrap; rw [c5Lin_eval_ofBase]
      exact hP1 3 .pow8 ⟨20, 0, 0, 1, 0⟩ v0 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (by decide) fun bs hEq => by
        have h := hArgsOk 0 (Nat.zero_lt_succ _); rw [hEq] at h
        exact prim1_t2b_bound (absKindOk_le sigVmLayout_wf hM16 hB h)
    · cases hWrap; rw [c5Lin_eval_ofBase]
      exact hP1 3 .pow8 ⟨20, 0, 0, 0, 1⟩ v0 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (by decide) (fun _ _ => prim_t3_bound)
  | 9 => cases hWrap; rw [hLookupPrim 4 (by decide)] at hAt; cases hAt; rcases argVals with _ | ⟨v0, _ | _⟩ <;> cases hAr; rw [c5Lin_eval_ofBase]; exact hP1 4 .sigPkGen ⟨20, 0, 0, 0, 1⟩ v0 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (by decide) (fun _ _ => prim_t3_bound)
  | 10 => cases hWrap; rw [hLookupPrim 5 (by decide)] at hAt; cases hAt; rcases argVals with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩ <;> cases hAr; rw [c5Lin_eval_ofBase]; exact hP3 5 .sigSign v0 v1 v2 (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  | 11 => cases hWrap; rw [hLookupPrim 6 (by decide)] at hAt; cases hAt; rcases argVals with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩ <;> cases hAr; rw [c5Lin_eval_ofBase]; exact hP3 6 .sigVerify v0 v1 v2 (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  | 12 => cases hWrap; rw [hLookupPrim 7 (by decide)] at hAt; cases hAt; rcases argVals with _ | ⟨v0, _ | _⟩ <;> cases hAr; rw [c5Lin_eval_ofBase]; exact hP1 7 .kemKeyGen ⟨20, 0, 0, 0, 1⟩ v0 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (by decide) (fun _ _ => prim_t3_bound)
  | 13 => cases hWrap; rw [hLookupPrim 8 (by decide)] at hAt; cases hAt; rcases argVals with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩ <;> cases hAr; rw [c5Lin_eval_ofBase]; exact hP2 8 .kemEncaps v0 v1 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  | 14 => cases hWrap; rw [hLookupPrim 9 (by decide)] at hAt; cases hAt; rcases argVals with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩ <;> cases hAr; rw [c5Lin_eval_ofBase]; exact hP2 9 .kemDecaps v0 v1 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  | 33 =>
    cases hWrap; rw [hLookupPrim 28 (by decide)] at hAt; cases hAt; rcases argVals with _ | ⟨v0, _ | _⟩ <;> cases hAr; rw [c5Lin_eval_ofBase]
    exact evalFStmt_sigSignOracle_sameTree (R := fun v c0 c1 => AbsKindOk sigVmLayout mOn mOff (shcrMaxB n) .small v ∧ Cost5Rel roMode (n + 2 ^ 18) ⟨24, 0, 0, 0, 1⟩ c0 c1)
      v0 fun msg _ _ hStP =>
      (sigDdhOracleOk_sig (roMode := roMode) (q := .inr (.inl (.sign msg))) rfl (Nat.le_refl _) (Nat.le_refl _) prim_t3_bound).mono
        fun _ _ hC sig hSh => ⟨Nat.le_trans (shortAns_sigDdh_sig_len hSh) hM16, cost5Rel_wrap_add (by rw [hStP]; decide) hC⟩
  | 35 =>
    cases hWrap; rw [hLookupPrim 30 (by decide)] at hAt; cases hAt; rcases argVals with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩ <;> cases hAr; rw [c5Lin_eval_ofBase]
    exact evalFStmt_guardDdhOracle_sameTree (R := fun v c0 c1 => AbsKindOk sigVmLayout mOn mOff (shcrMaxB n) .small v ∧ Cost5Rel roMode (n + 2 ^ 18) ⟨34, 1, 0, 0, 0⟩ c0 c1)
      v0 v1 v2 (fun c hSt => ⟨trivial, cost5Rel_mono (a := C5.ofSt 34) (by decide) (cost5Rel_pure (Nat.le_trans hSt (by decide)))⟩)
      fun x y z _ _ _ _ hx hy hz hStP => by
        have hSum : x.length + y.length + z.length ≤ 96 :=
          Nat.add_le_add (Nat.add_le_add (Nat.le_of_lt_succ hx) (Nat.le_of_lt_succ hy)) (Nat.le_of_lt_succ hz)
        have h9 : 9 * (x.length + y.length + z.length) ≤ 864 := Nat.le_trans (Nat.mul_le_mul_left 9 hSum) (by decide)
        exact (sigDdhOracleOk_sig (roMode := roMode) (q := .inr (.inr (x, y, z))) rfl (Nat.le_refl _) (Nat.le_refl _)
          (by rw [c5OracleCost_t1]; exact sigDdhTierCost_le_t1 (Nat.le_trans (Nat.add_le_add_right h9 5) (by decide))
                (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right h9 5) 1) (by decide)))).mono
          fun _ _ hC _ => ⟨trivial, cost5Rel_wrap_add (by rw [hStP]; decide) hC⟩
  | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 34 | _ + 36 => cases hWrap

private theorem sigStaticCfg_isPlaceholder_gt32 :
    ∀ k0, sigStaticCfg.isPlaceholderConst k0 = true → Nat.ble k0 32 = false := by
  intro k0 hk0
  simp only [StaticSafety.StaticCfg.isPlaceholderConst, sigStaticCfg, Bool.and_eq_true, Bool.not_eq_true'] at hk0
  have hGt : ¬ k0 ≤ 1600 := fun h => by rw [Nat.ble_eq.mpr h] at hk0; cases hk0.1.1.1.2
  exact Bool.eq_false_iff.mpr fun h32 => hGt (Nat.le_trans (Nat.ble_eq.mp h32) (by decide))

private theorem sigWitnessProg_refProg (targetOrd : Nat) (S : Setup) (b : QueryBudget) :
    let B0 := max (effTargetOrd targetOrd b)
      (max (_root_.Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.activeSigBudget S b)
        (max (min b.q_on b.q_total) (min b.q_ro b.q_total)))
    ∀ (fnId : Nat) (fn0 : FFunc), sigWitnessProg0List[fnId]? = some fn0 →
      ∃ fn : FFunc, (sigWitnessProg targetOrd S b)[fnId]? = some fn ∧
        fn.arity = fn0.arity ∧ StmtRefines sigStaticCfg B0 fn0.body fn.body := by
  intro B0 fnId fn0 hAt0
  cases hAt : (sigWitnessProg targetOrd S b)[fnId]? with
  | none =>
    have hGe : 84 ≤ fnId := by
      by_contra hLt
      have hSz : fnId < Array.size (sigWitnessProg targetOrd S b) := by
        rw [sigWitnessProg_size]; exact Nat.lt_of_not_ge hLt
      rw [Array.getElem?_eq_getElem hSz] at hAt; cases hAt
    have hNone0 : sigWitnessProg0List[fnId]? = none := by
      rw [sigWitnessProg0List_eq, Array.getElem?_toList]
      exact Array.getElem?_eq_none (by rw [sigWitnessProg_size]; exact hGe)
    rw [hNone0] at hAt0; cases hAt0
  | some fn =>
    rcases sigWitnessProg_refines_at (B0 := B0)
        (Nat.le_max_left _ _)
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
        hAt with ⟨fn0', hAt0', hRef⟩
    rw [hAt0] at hAt0'; cases hAt0'
    exact ⟨fn, rfl, hRef.1.symm, hRef.2.2⟩

private theorem sigTbl_sound {roMode : Bool} {targetOrd n mOn mOff : Nat}
    {S : Setup} {b : QueryBudget} {order : List Nat}
    {tbl : IdTree (C5Lin × AbsKind)}
    (hBuild : buildC5Tbl roMode sigWitnessProg0List order = some tbl) :
    TblSound sigVmLayout mOn mOff (shcrMaxB n)
      (fun l c0 c1 => Cost5Rel roMode (n + 2 ^ 18) (l.eval mOn mOff) c0 c1)
      (fnArgCKindAt roMode)
      (restrictOracleHandler sigDdhAnsBudget sigDdhOracleHandlerZero)
      (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
      (sigWitnessProg targetOrd S b) tbl :=
  buildTbl_sound (nonArgKind := .any) sigVmLayout_wf (Nat.le_max_left _ _) trivial
    (c5CostRelSpec roMode n mOn mOff) sigStaticCfg_isPlaceholder_gt32
    (sigWitnessProg_refProg targetOrd S b)
    (fun _ _ _ _ _ _ _ hAt hW hAr hLen hArgs =>
      callWrapperC5_sound (sigWitnessProg_hasAvlFns targetOrd S b)
        (SigWitnessProg.sigWitnessProg_primSigDdhInstalled targetOrd S b)
        hW hAt hAr hLen hArgs)
    hBuild

private theorem sigOnline_step_sound {targetOrd n mOn mOff fuel : Nat}
    {S : Setup} {b : QueryBudget}
    {tblOn : IdTree (C5Lin × AbsKind)}
    (hTbl : TblSound sigVmLayout mOn mOff (shcrMaxB n)
      (fun l c0 c1 => Cost5Rel false (n + 2 ^ 18) (l.eval mOn mOff) c0 c1)
      (fnArgCKindAt false)
      (restrictOracleHandler sigDdhAnsBudget sigDdhOracleHandlerZero)
      (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
      (sigWitnessProg targetOrd S b) tblOn)
    {s : FStmt} {st st' : List AbsKind} {c : C5Lin} {env : FEnv}
    (hStep : stepStmt sigVmLayout c5CostAlg true (sigStepLookup false tblOn) s st = some (c, st'))
    (hEnv : EnvOk sigVmLayout mOn mOff (shcrMaxB n) st env) :
    SameTree (OptRel (fun e c0 c1 =>
      EnvOk sigVmLayout mOn mOff (shcrMaxB n) st' e ∧
      Cost5Rel false (n + 2 ^ 18) (c.eval mOn mOff) c0 c1))
      (evalFStmt (restrictOracleHandler sigDdhAnsBudget sigDdhOracleHandlerZero)
        (sigWitnessProg targetOrd S b) fuel s env)
      (evalFStmt (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
        (sigWitnessProg targetOrd S b) fuel s env) :=
  stepStmt_sound (scfg := sigStaticCfg) (B0 := 0) sigVmLayout_wf (Nat.le_max_left _ _)
    (c5CostRelSpec false n mOn mOff) sigStaticCfg_isPlaceholder_gt32
    (fun f' _ cid cfn argKs ccf cretK cArgs hcAt hcLC hcAr hcLen hcArgs => by
      dsimp only [sigStepLookup] at hcLC
      cases hW : callWrapperC5 false cid argKs with
      | some wr =>
        rw [hW] at hcLC; cases hcLC
        exact callWrapperC5_sound (sigWitnessProg_hasAvlFns targetOrd S b)
          (SigWitnessProg.sigWitnessProg_primSigDdhInstalled targetOrd S b)
          hW hcAt hcAr hcLen hcArgs
      | none =>
        rw [hW] at hcLC
        cases hT : tblLookup cid tblOn with
        | none => rw [hT] at hcLC; cases hcLC
        | some tf =>
          rw [hT] at hcLC
          cases hAL : argsLeAux (fnArgCKindAt false) cid 0 argKs with
          | false => rw [hAL] at hcLC; cases hcLC
          | true =>
            rw [hAL] at hcLC; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hcLC
            rcases hcLC with ⟨rfl, rfl⟩
            rcases hTbl cid tf.1 tf.2 hT with ⟨cfn', hcAt', hFnST⟩
            rw [hcAt] at hcAt'; cases hcAt'
            refine hFnST f' cArgs hcAr fun i hi => ?_
            have hLe := argsLeAux_sound (fnArgCKindAt false) cid 0 argKs hAL i (hcLen ▸ hi)
            rw [Nat.zero_add] at hLe
            have hG : argKs.getD i .any = argKs[i]'(hcLen ▸ hi) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hcLen ▸ hi)]; rfl
            exact absKindOk_le sigVmLayout_wf (Nat.le_max_left _ _) hLe (hG ▸ hcArgs i hi))
    fuel s s st st' c env (.refl s) hStep hEnv

private theorem ckindOk_vmSt_of_sigVMInv {S : Setup} {B H n mOn mOff : Nat} {vs : SigVMState S}
    (hVm : FValVmState 20 (fun i => i == 9) B (shcrMaxB n) H (sigVMStateToFVal vs))
    (hSt : SigVMStructInv S mOn mOff vs) :
    AbsKindOk sigVmLayout mOn mOff (shcrMaxB n) .vmFull (sigVMStateToFVal vs) := by
  rcases hVm with ⟨fs, hEq, hLen20, hFields⟩
  have hVmB : FValVmBytesLe sigVmLayout (shcrMaxB n) fs :=
    ⟨hLen20, fun i hi hNe9 =>
      fvalStateFields_bytesLe hFields (hLen20.symm ▸ hi) (by rw [Nat.zero_add]; exact beq_false_of_ne hNe9)⟩
  have hFsEq : fs =
      [ .bool vs.st.inner.fg.base.secb,
        .list (vs.st.inner.fg.base.principals.map fun e => ShcrEvalBase.prinEntryToFVal e.1 e.2),
        .list (vs.st.inner.fg.base.spkBundles.map fun e => ShcrEvalBase.spkEntryToFVal e.1 e.2),
        .list (vs.st.inner.fg.base.opkEntries.map fun e => ShcrEvalBase.opkEntryToFVal e.1 e.2),
        .list (vs.st.inner.fg.base.sessions.map ShcrEvalBase.initSessToFVal),
        .list (vs.st.inner.fg.base.respSessions.map ShcrEvalBase.respSessToFVal),
        .list (vs.st.inner.fg.base.usedRecvOPK.map ShcrEvalBase.tripleToFVal),
        .list (vs.st.inner.fg.base.usedRecvNoOPK.map ShcrEvalBase.tripleToFVal),
        .list (vs.st.inner.fg.base.seenKyberBaseKeys.map ShcrEvalBase.seenKyberToFVal),
        vs.roTree.toFVal,
        .list (vs.st.inner.fg.advKeyPows.map fun p => .bytes p.2),
        .list (vs.st.inner.fg.advKeyPows.map advKeyPowToFVal),
        .list (vs.st.inner.fg.fgL.map fgPatchEntryToFVal),
        .list (vs.fgSess.map fgSessEntryToFVal),
        .nat vs.fgCtr,
        .nat vs.st.inner.fg.base.principals.length,
        optToFVal FVal.nat vs.st.resolvedPrin?,
        .bytes vs.st.inner.targetPk,
        .nat vs.st.inner.signBudget,
        optToFVal bytesPairToFVal vs.st.inner.forgery ] := by
    unfold sigVMStateToFVal at hEq
    exact (FVal.tuple.inj hEq).symm
  refine ⟨fs, hEq, hVmB, ?_, ?_, fun _ hi => by cases hi⟩
  · intro idx hi
    rw [hFsEq]
    match idx with
    | 1 => exact ⟨_, rfl, by simpa using hSt.prin_len_on⟩
    | 2 => exact ⟨_, rfl, by simpa using hSt.spk_len_on⟩
    | 3 => exact ⟨_, rfl, by simpa using hSt.opk_len_on⟩
    | 4 => exact ⟨_, rfl, by simpa using hSt.sess_len_on⟩
    | 5 => exact ⟨_, rfl, by simpa using hSt.resp_len_on⟩
    | 6 => exact ⟨_, rfl, by simpa using hSt.usedOpk_len⟩
    | 7 => exact ⟨_, rfl, by simpa using hSt.usedNoOpk_len⟩
    | 8 => exact ⟨_, rfl, by simpa using hSt.seenKyber_len⟩
    | 10 => exact ⟨_, rfl, by simpa using hSt.advKeyPows_len⟩
    | 11 => exact ⟨_, rfl, by simpa using hSt.advKeyPows_len⟩
    | 13 => exact ⟨_, rfl, by simpa using hSt.fgSess_len⟩
    | 0 | 9 | 12 => cases hi
    | k + 14 =>
      simp only [sigVmLayout, isVmListOnField, isVmListOnPre12, Bool.or_eq_true, Bool.and_eq_true,
        Nat.ble_eq, Nat.beq_eq] at hi
      rcases hi with ⟨⟨_, h11⟩, _⟩ | h13
      · exact absurd h11 (Nat.not_le.mpr (Nat.lt_of_lt_of_le (by decide : 11 < 14) (Nat.le_add_left 14 k)))
      · exact absurd h13 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 13 < 14) (Nat.le_add_left 14 k)))
  · intro idx hi
    have h12 : idx = 12 := beq_iff_eq.mp hi; subst h12
    rw [hFsEq]
    refine ⟨_, rfl, ?_⟩
    rw [List.length_map, hSt.shadow.listRel.fgL_length]
    exact hSt.fgCtr_le

private theorem fcost_add_eq (a b : FCost) : a + b = FCost.add a b := rfl

private theorem c5Lin_le_sound {a b : C5Lin} (h : a.le b = true) (mOn mOff : Nat) :
    (a.eval mOn mOff).le (b.eval mOn mOff) = true := by
  simp only [C5Lin.le, Bool.and_eq_true] at h
  exact c5_add_mono (c5_add_mono h.1.1 (c5_scale_mono (Nat.le_refl mOn) h.1.2))
    (c5_scale_mono (Nat.le_refl mOff) h.2)

private theorem c5LinStripSt_eval (l : C5Lin) (mOn mOff : Nat) :
    (c5LinStripSt l).eval mOn mOff = { l.eval mOn mOff with st := 0 } := by
  simp [c5LinStripSt, C5Lin.eval, C5.add, C5.scale]

private theorem nat_bilin5_le {x y z X Z a1 b1 c1 d1 e1 a2 b2 c2 d2 e2 : Nat}
    (hx : x ≤ X) (hz : z ≤ Z)
    (ha : a1 ≤ a2) (hb : b1 ≤ b2) (hc : c1 ≤ c2) (hd : d1 ≤ d2) (he : e1 ≤ e2) :
    a1 * x * y + b1 * y + c1 * x + d1 * z + e1 ≤
      a2 * X * y + b2 * y + c2 * X + d2 * Z + e2 :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_right y (Nat.mul_le_mul ha hx))
    (Nat.mul_le_mul_right y hb))
    (Nat.mul_le_mul hc hx))
    (Nat.mul_le_mul hd hz)) he

private theorem sigWOn_steps_arith (X Z Y : Nat) :
    10 + (1550 + X * 1530 + Z * 360) +
      ((X * 4 + Z * 4) * 845 + (14 + X * 19) * (Y + 58000) + 11 * (5 * Y + 50)) + 200 =
    19 * X * Y + 69 * Y + 1106910 * X + 3740 * Z + 814310 := by
  simp only [Nat.add_mul, Nat.mul_add]
  have h1 : X * 19 * Y = 19 * X * Y := by rw [Nat.mul_comm X 19]
  have h2 : X * 19 * 58000 = 1102000 * X := by rw [Nat.mul_assoc, Nat.mul_comm X]
  have h3 : X * 4 * 845 = 3380 * X := by rw [Nat.mul_assoc, Nat.mul_comm X]
  have h4 : Z * 4 * 845 = 3380 * Z := by rw [Nat.mul_assoc, Nat.mul_comm Z]
  have h5 : X * 1530 = 1530 * X := Nat.mul_comm _ _
  have h6 : Z * 360 = 360 * Z := Nat.mul_comm _ _
  have h7 : 11 * (5 * Y) = 55 * Y := by rw [← Nat.mul_assoc]
  rw [h1, h2, h3, h4, h5, h6, h7]
  simp only [Nat.reduceMul]
  calc 10 + (1550 + 1530 * X + 360 * Z) +
        (3380 * X + 3380 * Z + (14 * Y + 19 * X * Y + (812000 + 1102000 * X)) + (55 * Y + 550)) + 200
      = 19 * X * Y + (14 * Y + 55 * Y) + (1530 * X + 3380 * X + 1102000 * X) +
        (360 * Z + 3380 * Z) + (10 + 1550 + 812000 + 550 + 200) := by
          simp only [Nat.add_assoc]; ac_rfl
    _ = 19 * X * Y + 69 * Y + 1106910 * X + 3740 * Z + 814310 := by
          simp only [← Nat.add_mul, Nat.reduceAdd]

private theorem sigWOn_bulk_c0_arith (X Z Y : Nat) :
    (20 * X + 18) * 64 + (19 * X + 3) * Y + (Z + X) * 278528 + 3500 =
    19 * X * Y + 3 * Y + 279808 * X + 278528 * Z + 4652 := by
  simp only [Nat.add_mul]
  have h1 : 20 * X * 64 = 1280 * X := by rw [Nat.mul_comm (20 * X), ← Nat.mul_assoc]
  have h2 : X * 278528 = 278528 * X := Nat.mul_comm _ _
  have h3 : Z * 278528 = 278528 * Z := Nat.mul_comm _ _
  rw [h1, h2, h3]
  simp only [Nat.reduceMul]
  calc 1280 * X + 1152 + (19 * X * Y + 3 * Y) + (278528 * Z + 278528 * X) + 3500
      = 19 * X * Y + 3 * Y + (1280 * X + 278528 * X) + 278528 * Z + (1152 + 3500) := by
          simp only [Nat.add_assoc]; ac_rfl
    _ = 19 * X * Y + 3 * Y + 279808 * X + 278528 * Z + 4652 := by
          simp only [← Nat.add_mul, Nat.reduceAdd]

private theorem sigWOn_bulk_or_arith (X Z Y : Nat) :
    (X * 4 + Z * 4) * 15 + (14 + X * 19) * (Y / 64 + 15) + 11 * (5 * Y / 64 + 15) ≤
    1 * X * Y + 2 * Y + 345 * X + 60 * Z + 375 := by
  have hd19 : 19 * (Y / 64) ≤ Y := by simpa using nat_div64_mul_le (k := 19) (c := 1) (x := Y) (by decide)
  have hd14 : 14 * (Y / 64) ≤ Y := by simpa using nat_div64_mul_le (k := 14) (c := 1) (x := Y) (by decide)
  have hd11 : 11 * (5 * Y / 64) ≤ Y := nat_div64_mul_le (k := 11) (c := 5) (x := Y) (by decide)
  have hEq : (X * 4 + Z * 4) * 15 + (14 + X * 19) * (Y / 64 + 15) + 11 * (5 * Y / 64 + 15) =
      X * (19 * (Y / 64)) + (14 * (Y / 64) + 11 * (5 * Y / 64)) + 345 * X + 60 * Z + 375 := by
    generalize Y / 64 = Q1; generalize 5 * Y / 64 = Q5
    simp only [Nat.add_mul, Nat.mul_add]
    have hm1 : X * 19 * Q1 = X * (19 * Q1) := Nat.mul_assoc _ _ _
    have hm2 : X * 4 * 15 = 60 * X := by rw [Nat.mul_assoc, Nat.mul_comm X]
    have hm3 : Z * 4 * 15 = 60 * Z := by rw [Nat.mul_assoc, Nat.mul_comm Z]
    have hm4 : X * 19 * 15 = 285 * X := by rw [Nat.mul_assoc, Nat.mul_comm X]
    rw [hm1, hm2, hm3, hm4]
    simp only [Nat.reduceMul]
    calc 60 * X + 60 * Z + (14 * Q1 + X * (19 * Q1) + (210 + 285 * X)) + (11 * Q5 + 165)
        = X * (19 * Q1) + (14 * Q1 + 11 * Q5) + (60 * X + 285 * X) + 60 * Z + (210 + 165) := by
            simp only [Nat.add_assoc]; ac_rfl
      _ = X * (19 * Q1) + (14 * Q1 + 11 * Q5) + 345 * X + 60 * Z + 375 := by
            simp only [← Nat.add_mul, Nat.reduceAdd]
  rw [hEq]
  calc X * (19 * (Y / 64)) + (14 * (Y / 64) + 11 * (5 * Y / 64)) + 345 * X + 60 * Z + 375
      ≤ X * Y + (Y + Y) + 345 * X + 60 * Z + 375 :=
        Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
          (Nat.add_le_add (Nat.mul_le_mul_left X hd19) (Nat.add_le_add hd14 hd11)) _) _) _
    _ = 1 * X * Y + 2 * Y + 345 * X + 60 * Z + 375 := by rw [Nat.one_mul, Nat.two_mul]

private theorem sigWOn_bulk_sum_arith (X Z Y : Nat) :
    19 * X * Y + 3 * Y + 279808 * X + 278528 * Z + 4652 +
      (1 * X * Y + 2 * Y + 345 * X + 60 * Z + 375) =
    20 * X * Y + 5 * Y + 280153 * X + 278588 * Z + 5027 := by
  calc 19 * X * Y + 3 * Y + 279808 * X + 278528 * Z + 4652 +
        (1 * X * Y + 2 * Y + 345 * X + 60 * Z + 375)
      = (19 * X * Y + 1 * X * Y) + (3 * Y + 2 * Y) + (279808 * X + 345 * X) +
        (278528 * Z + 60 * Z) + (4652 + 375) := by simp only [Nat.add_assoc]; ac_rfl
    _ = 20 * X * Y + 5 * Y + 280153 * X + 278588 * Z + 5027 := by
        simp only [← Nat.add_mul, Nat.reduceAdd]

private theorem sigWOn_heap_c0_arith (X Z Y : Nat) :
    (20 * X + 18) * (192 * Y + 64) + 360 * X + 2 * Y + (Z + X) * 354 + 4700 =
    3840 * X * Y + 3458 * Y + 1994 * X + 354 * Z + 5852 := by
  simp only [Nat.add_mul, Nat.mul_add]
  have h1 : 20 * X * (192 * Y) = 3840 * X * Y := by
    rw [← Nat.mul_assoc, Nat.mul_right_comm 20 X 192]
  have h2 : 20 * X * 64 = 1280 * X := by rw [Nat.mul_comm (20 * X), ← Nat.mul_assoc]
  have h3 : 18 * (192 * Y) = 3456 * Y := by rw [← Nat.mul_assoc]
  have h4 : Z * 354 = 354 * Z := Nat.mul_comm _ _
  have h5 : X * 354 = 354 * X := Nat.mul_comm _ _
  rw [h1, h2, h3, h4, h5]
  simp only [Nat.reduceMul]
  calc 3840 * X * Y + 3456 * Y + (1280 * X + 1152) + 360 * X + 2 * Y + (354 * Z + 354 * X) + 4700
      = 3840 * X * Y + (3456 * Y + 2 * Y) + (1280 * X + 360 * X + 354 * X) +
        354 * Z + (1152 + 4700) := by simp only [Nat.add_assoc]; ac_rfl
    _ = 3840 * X * Y + 3458 * Y + 1994 * X + 354 * Z + 5852 := by
        simp only [← Nat.add_mul, Nat.reduceAdd]

private theorem sigWOn_heap_or_arith (X Z Y : Nat) :
    (X * 4 + Z * 4) * 950 + (14 + X * 19) * (2 * Y + 134200) + 11 * (6 * Y + 100) =
    38 * X * Y + 94 * Y + 2553600 * X + 3800 * Z + 1879900 := by
  simp only [Nat.add_mul, Nat.mul_add]
  have h1 : X * 4 * 950 = 3800 * X := by rw [Nat.mul_assoc, Nat.mul_comm X]
  have h2 : Z * 4 * 950 = 3800 * Z := by rw [Nat.mul_assoc, Nat.mul_comm Z]
  have h3 : 14 * (2 * Y) = 28 * Y := by rw [← Nat.mul_assoc]
  have h4 : X * 19 * (2 * Y) = 38 * X * Y := by
    rw [Nat.mul_comm X 19, ← Nat.mul_assoc, Nat.mul_right_comm 19 X 2]
  have h5 : X * 19 * 134200 = 2549800 * X := by rw [Nat.mul_assoc, Nat.mul_comm X]
  have h6 : 11 * (6 * Y) = 66 * Y := by rw [← Nat.mul_assoc]
  rw [h1, h2, h3, h4, h5, h6]
  simp only [Nat.reduceMul]
  calc 3800 * X + 3800 * Z + (28 * Y + 38 * X * Y + (1878800 + 2549800 * X)) + (66 * Y + 1100)
      = 38 * X * Y + (28 * Y + 66 * Y) + (3800 * X + 2549800 * X) + 3800 * Z +
        (1878800 + 1100) := by simp only [Nat.add_assoc]; ac_rfl
    _ = 38 * X * Y + 94 * Y + 2553600 * X + 3800 * Z + 1879900 := by
        simp only [← Nat.add_mul, Nat.reduceAdd]

private theorem sigWOn_heap_sum_arith (X Z Y : Nat) :
    3840 * X * Y + 3458 * Y + 1994 * X + 354 * Z + 5852 +
      (38 * X * Y + 94 * Y + 2553600 * X + 3800 * Z + 1879900) + 200 =
    3878 * X * Y + 3552 * Y + 2555594 * X + 4154 * Z + 1885952 := by
  calc 3840 * X * Y + 3458 * Y + 1994 * X + 354 * Z + 5852 +
        (38 * X * Y + 94 * Y + 2553600 * X + 3800 * Z + 1879900) + 200
      = (3840 * X * Y + 38 * X * Y) + (3458 * Y + 94 * Y) + (1994 * X + 2553600 * X) +
        (354 * Z + 3800 * Z) + (5852 + 1879900 + 200) := by simp only [Nat.add_assoc]; ac_rfl
    _ = 3878 * X * Y + 3552 * Y + 2555594 * X + 4154 * Z + 1885952 := by
        simp only [← Nat.add_mul, Nat.reduceAdd]

private theorem forall_of_map_eq {α : Type} {f : α → FVal} {P : α → Prop}
    (hPres : ∀ a b, f a = f b → P b → P a) :
    ∀ {xs ys : List α}, xs.map f = ys.map f → (∀ y ∈ ys, P y) → ∀ x ∈ xs, P x
  | [], [], _, _, _, hx => nomatch hx
  | [], _ :: _, h, _, _, _ => nomatch h
  | _ :: _, [], h, _, _, _ => nomatch h
  | x :: xs, y :: ys, h, hY, z, hz => by
    rcases List.cons.inj h with ⟨hxy, hxs⟩
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact hPres z y hxy (hY y (List.mem_cons_self ..))
    · exact forall_of_map_eq hPres hxs (fun w hw => hY w (List.mem_cons_of_mem _ hw)) z hz'

private theorem optToFVal_bytes_inj {o1 o2 : Option Bytes}
    (h : optToFVal FVal.bytes o1 = optToFVal FVal.bytes o2) : o1 = o2 := by
  cases o1 <;> cases o2 <;> simp [optToFVal] at h ⊢; exact h

private theorem optToFVal_bytesPair_inj {o1 o2 : Option (Bytes × Bytes)}
    (h : optToFVal bytesPairToFVal o1 = optToFVal bytesPairToFVal o2) : o1 = o2 := by
  cases o1 <;> cases o2 <;> simp [optToFVal, bytesPairToFVal] at h ⊢
  exact Prod.ext h.1 h.2

private theorem fgPoSToFVal_inj {p1 p2 : SignalPqxdh.Security.FgGapDh.FgPoS}
    (h : fgPoSToFVal p1 = fgPoSToFVal p2) : p1 = p2 := by
  cases p1 <;> cases p2 <;> simp [fgPoSToFVal] at h
  · rcases h with ⟨rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

private theorem sigVMInv_of_fval_eq {S : Setup} {mOn mOff maxB : Nat} {vs1 vs2 : SigVMState S}
    (hEq : sigVMStateToFVal vs1 = sigVMStateToFVal vs2)
    (hSt1 : SigVMStructInv S mOn mOff vs1)
    (hInv2 : SigVMInv S mOn mOff maxB vs2) :
    SigVMInv S mOn mOff maxB vs1 := by
  unfold sigVMStateToFVal at hEq
  simp only [FVal.tuple.injEq, List.cons.injEq, FVal.bool.injEq, FVal.list.injEq,
    FVal.nat.injEq, FVal.bytes.injEq, and_true] at hEq
  rcases hEq with ⟨_, hPrin, hSpk, hOpk, hSess, hResp, _, _, hSeen, hRo, _, hAdv, hFgL, _, hCtr, _, _, hTpk, _, hFg⟩
  have hRoEq : vs1.roTree = vs2.roTree := StaticSafety.avlTree_toFVal_inj hRo
  have hFgEq : vs1.st.inner.forgery = vs2.st.inner.forgery := optToFVal_bytesPair_inj hFg
  exact {
    shadow := hSt1.shadow
    roSize := hSt1.roSize
    roKey_le := by rw [hRoEq]; exact hInv2.roKey_le
    roVal_le := by rw [hRoEq, hCtr]; exact hInv2.roVal_le
    fgCtr_le := hSt1.fgCtr_le
    fgSess_len := hSt1.fgSess_len
    fgL_bytes := forall_of_map_eq (fun a b h hb => by
      simp only [fgPatchEntryToFVal, Lib.Crypto.drKeyToFVal, FVal.tuple.injEq, List.cons.injEq,
        FVal.bytes.injEq, and_true] at h
      rcases h with ⟨h1, h2, h3, h4, hss, hrk, hck, hpq⟩
      have hp1 := fgPoSToFVal_inj h1
      have hp2 := fgPoSToFVal_inj h2
      have hp3 := fgPoSToFVal_inj h3
      have hp4 : a.pos4? = b.pos4? := by
        cases hA : a.pos4? <;> cases hB : b.pos4? <;> rw [hA, hB] at h4 <;> simp [optToFVal] at h4
        exact congrArg some (fgPoSToFVal_inj h4)
      unfold SigEvalBase.fgPatchEntryBytesLe at hb ⊢
      rw [hp1, hp2, hp3, hp4, hss, hrk, hck, hpq]; exact hb) hFgL hInv2.fgL_bytes
    prin_nodup := hSt1.prin_nodup
    prin_lt := hSt1.prin_lt
    prin_len_on := hSt1.prin_len_on
    prin_sig_eq := hSt1.prin_sig_eq
    prin_bytes := forall_of_map_eq (fun a b h hb => by
      simp only [ShcrEvalBase.prinEntryToFVal, FVal.tuple.injEq, List.cons.injEq,
        FVal.bytes.injEq, FVal.nat.injEq, FVal.bool.injEq, and_true] at h
      rcases h with ⟨_, h1, h2, _⟩; rw [h1, h2]; exact hb) hPrin hInv2.prin_bytes
    resolved_lt := hSt1.resolved_lt
    spk_nodup := hSt1.spk_nodup
    spk_lt := hSt1.spk_lt
    spk_len_on := hSt1.spk_len_on
    spk_bytes := forall_of_map_eq (fun a b h hb => by
      simp only [ShcrEvalBase.spkEntryToFVal, FVal.tuple.injEq, List.cons.injEq,
        FVal.bytes.injEq, FVal.nat.injEq, and_true] at h
      rcases h with ⟨_, _, h1, h2, h3, h4⟩; rw [h1, h2, h3, h4]; exact hb) hSpk hInv2.spk_bytes
    opk_nodup := hSt1.opk_nodup
    opk_lt := hSt1.opk_lt
    opk_len_on := hSt1.opk_len_on
    opk_bytes := forall_of_map_eq (fun a b h hb => by
      simp only [ShcrEvalBase.opkEntryToFVal, FVal.tuple.injEq, List.cons.injEq,
        FVal.bytes.injEq, FVal.nat.injEq, FVal.bool.injEq, and_true] at h
      rcases h with ⟨_, _, _, h1, h2, _⟩; rw [h1, h2]; exact hb) hOpk hInv2.opk_bytes
    sess_nodup := hSt1.sess_nodup
    sess_len_on := hSt1.sess_len_on
    sess_bytes := forall_of_map_eq (fun a b h hb => by
      simp only [ShcrEvalBase.initSessToFVal, Lib.Crypto.drKeyToFVal,
        FVal.tuple.injEq, List.cons.injEq, FVal.bytes.injEq, FVal.bool.injEq, and_true] at h
      rcases h with ⟨_, h1, h2, h3, h4, h5, h6, h7, _, ⟨h8, h9, h10⟩, ⟨h11, h12, h13⟩, _⟩
      have h3' := optToFVal_bytes_inj h3
      rw [h1, h2, h3', h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]; exact hb) hSess hInv2.sess_bytes
    resp_nodup := hSt1.resp_nodup
    resp_len_on := hSt1.resp_len_on
    resp_bytes := forall_of_map_eq (fun a b h hb => by
      simp only [ShcrEvalBase.respSessToFVal, Lib.Crypto.drKeyToFVal,
        FVal.tuple.injEq, List.cons.injEq, FVal.bytes.injEq, FVal.bool.injEq, and_true] at h
      rcases h with ⟨_, h1, h2, h3, h4, h5, h6, h7, _, ⟨h8, h9, h10⟩, ⟨h11, h12, h13⟩, _⟩
      have h3' := optToFVal_bytes_inj h3
      rw [h1, h2, h3', h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]; exact hb) hResp hInv2.resp_bytes
    usedOpk_len := hSt1.usedOpk_len
    usedOpk_lt := hSt1.usedOpk_lt
    usedNoOpk_len := hSt1.usedNoOpk_len
    usedNoOpk_lt := hSt1.usedNoOpk_lt
    seenKyber_len := hSt1.seenKyber_len
    seenKyber_lt := forall_of_map_eq (fun a b h hb => by
      simp only [ShcrEvalBase.seenKyberToFVal, FVal.tuple.injEq, List.cons.injEq,
        FVal.bytes.injEq, FVal.nat.injEq, and_true] at h
      rcases h with ⟨h1, _, _, h2⟩; rw [h1, h2]; exact hb) hSeen hInv2.seenKyber_lt
    advKeyPows_len := hSt1.advKeyPows_len
    advKeyPows_bytes := forall_of_map_eq (fun a b h hb => by
      simp only [advKeyPowToFVal, FVal.tuple.injEq, List.cons.injEq, FVal.bytes.injEq, and_true] at h
      rcases h with ⟨h1, h2⟩; rw [h1, h2]; exact hb) hAdv hInv2.advKeyPows_bytes
    targetPk_le := by rw [hTpk]; exact hInv2.targetPk_le
    forgery_bytes := by rw [hFgEq]; exact hInv2.forgery_bytes }

private theorem eval_sigHandleFn_tiered {targetOrd n mOn mOff fuel B H : Nat}
    {S : Setup} {b : QueryBudget}
    (hS : SetupFits32 S)
    (hOnCap : mOn ≤ min b.q_on b.q_total)
    (hOffCap : mOff ≤ min b.q_ro b.q_total)
    (hFuel : max (mOff + mOn + 6) (2 * Nat.log2 (mOff + mOn + 1) + 5) ≤ fuel)
    (vs : SigVMState S)
    (hInv : SigVMInv S mOn mOff (max (2 ^ 17) (n / 9)) vs)
    (hRU : SigRespUsedInv vs)
    (hVm : FValVmState 20 (fun i => i == 9) B (shcrMaxB n) H (sigVMStateToFVal vs))
    (gq : KeyIndQuery S)
    (hEnc : (BitCodec.encode gq).length ≤ n) :
    let mOn' := if isRoQuery gq then mOn else mOn + 1
    let mOff' := if isRoQuery gq then mOff + 1 else mOff
    let nIO := n + 2 ^ 18
    EvalOk (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
      (sigWitnessProg targetOrd S b) fuel sigHandleFn.body
      (mkCalleeEnv [sigVMStateToFVal vs, keyIndQueryToFVal gq])
      (simulateQ (restrictAnsAt (spec := SigDdhW) sigDdhAnsBudget)
        (sigHandleSpec primSigDdhOp sigSignOp ddhOp (effTargetOrd targetOrd b) vs gq))
      (fun r e' c1 =>
        e' 0 = .tuple [sigVMStateToFVal r.1, keyIndRespToFVal r.2] ∧
        r.1.st.inner.targetParty = vs.st.inner.targetParty ∧
        r.1.st.inner.signBudget ≤ vs.st.inner.signBudget ∧
        SigVMInv S mOn' mOff' (max (2 ^ 17) (n / 9)) r.1 ∧
        SigRespUsedInv r.1 ∧
        (if isRoQuery gq then
          c1.steps + 200 ≤ (sigWRoCost b nIO).steps ∧
          c1.bulk ≤ (sigWRoCost b nIO).bulk ∧
          c1.q ≤ (sigWRoCost b nIO).q ∧
          c1.heap + 200 ≤ (sigWRoCost b nIO).heap
        else
          c1.steps + 200 ≤ (sigWOnCost b nIO).steps ∧
          c1.bulk ≤ (sigWOnCost b nIO).bulk ∧
          c1.q ≤ (sigWOnCost b nIO).q ∧
          c1.heap + 200 ≤ (sigWOnCost b nIO).heap)) := by
  intro mOn' mOff' nIO
  have hO0 := handlesSigDdhOracle_restrict handlesSigDdhOracle_zero
  have hC0 : ShcrEvalBase.PrimCostBounded (fun _ _ _ _ => ({ q := 1 } : FCost)) 0 0 0 :=
    fun _ _ _ _ => ⟨Nat.zero_le _, Nat.zero_le _, Nat.le_refl _, Nat.zero_le _⟩
  have hSig0 : Pqxdh.Common.SigDdhLib.SigCostBounded (fun _ _ _ _ => ({ q := 1 } : FCost)) 0 0 0 :=
    fun _ _ _ _ => ⟨Nat.le_refl _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  have hDdh0 : Pqxdh.Common.SigDdhLib.DdhCostBounded (fun _ _ _ _ => ({ q := 1 } : FCost)) 0 0 0 :=
    fun _ _ _ _ => ⟨Nat.le_refl _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  have hEvF0 := eval_sigHandleFn hS hO0 hC0 hSig0 hDdh0 targetOrd b hFuel vs hInv.toStruct hRU gq
  have hResEq : restrictSigDdhHandler sigDdhOracleHandlerZero =
      restrictOracleHandler sigDdhAnsBudget sigDdhOracleHandlerZero := rfl
  rw [hResEq] at hEvF0
  dsimp only at hEvF0
  have hPrefix0 : evalFStmt (restrictOracleHandler sigDdhAnsBudget sigDdhOracleHandlerZero)
      (sigWitnessProg targetOrd S b) fuel sigHandleFn.body
      (mkCalleeEnv [sigVMStateToFVal vs, keyIndQueryToFVal gq]) =
      evalFStmt (restrictOracleHandler sigDdhAnsBudget sigDdhOracleHandlerZero)
        (sigFProg targetOrd S b) fuel sigHandleFn.body
        (mkCalleeEnv [sigVMStateToFVal vs, keyIndQueryToFVal gq]) :=
    evalFStmt_sigWitnessProg_prefix _ targetOrd S b fuel sigHandleFn.body _ (rfl)
  have hEv0Raw := evalOk_of_prog_eq hPrefix0 hEvF0
  have hEmitSig : SigDdhMatchEval.EmitShortSig emitSigShort := by
    intro sq a ha
    unfold emitSigShort at ha
    rw [Pqxdh.Common.BudgetDom.mem_support_map_iff'] at ha
    rcases ha with ⟨⟨a', hSh⟩, _, rfl⟩
    exact hSh
  have hMaxB17 : 2 ^ 17 ≤ max (2 ^ 17) (n / 9) := Nat.le_max_left _ _
  have hQBytes : queryBytesLe (max (2 ^ 17) (n / 9)) gq :=
    queryBytesLe_of_fvalBytesLe
      (fvalSmall_keyIndQuery_of_encode (fvalSmallLike_fvalBytesLe (2 ^ 32) _) hS (Nat.le_refl _) (Nat.le_max_right _ _) hEnc)
  have hEv0 : EvalOk (restrictOracleHandler sigDdhAnsBudget sigDdhOracleHandlerZero)
      (sigWitnessProg targetOrd S b) fuel sigHandleFn.body
      (mkCalleeEnv [sigVMStateToFVal vs, keyIndQueryToFVal gq])
      (simulateQ (restrictAnsAt (spec := SigDdhW) sigDdhAnsBudget)
        (sigHandleSpec primSigDdhOp sigSignOp ddhOp (effTargetOrd targetOrd b) vs gq))
      (fun r e' c0 =>
        e' 0 = .tuple [sigVMStateToFVal r.1, keyIndRespToFVal r.2] ∧
        r.1.st.inner.targetParty = vs.st.inner.targetParty ∧
        r.1.st.inner.signBudget ≤ vs.st.inner.signBudget ∧
        SigVMInv S mOn' mOff' (max (2 ^ 17) (n / 9)) r.1 ∧
        SigRespUsedInv r.1 ∧
        SigDispatchEval.sigHandleCostOk 0 0 0 mOn mOff (max (2 ^ 17) (n / 9)) vs gq c0) := by
    have hEvUnr := eval_sigHandleFn hS handlesSigDdhOracle_zero hC0 hSig0 hDdh0 targetOrd b hFuel vs hInv.toStruct hRU gq
    rcases evalOk_restrict sigDdhAnsBudget (evalOk_of_shcr hEvUnr) with ⟨m1, hm1, hm2, hm3⟩
    refine ⟨m1, hm1, ?_, hPrefix0.trans hm3⟩
    intro t ht
    have hP1 := hm2 t ht
    have hSup : some (t.2.1, t.2.2) ∈ support (evalFStmt (restrictOracleHandler sigDdhAnsBudget sigDdhOracleHandlerZero)
        (sigWitnessProg targetOrd S b) fuel sigHandleFn.body
        (mkCalleeEnv [sigVMStateToFVal vs, keyIndQueryToFVal gq])) := by
      rw [hPrefix0, hm3, Pqxdh.Common.BudgetDom.mem_support_map_iff']; exact ⟨t, ht, rfl⟩
    rcases hEv0Raw with ⟨m2, _, hm2Post, hm2Eval⟩
    rw [hm2Eval, Pqxdh.Common.BudgetDom.mem_support_map_iff'] at hSup
    rcases hSup with ⟨⟨r2, e2, c2⟩, hMem2, hEqPair⟩
    rcases Prod.mk.inj (Option.some.inj hEqPair) with ⟨rfl, rfl⟩
    have hP2 := hm2Post _ hMem2
    rcases hP2.2.2.2.2.2 emitShort_primSigDdhShort hEmitSig hMaxB17 hInv hQBytes with ⟨hInv2, _, hCost0⟩
    have hStEq : sigVMStateToFVal t.1.1 = sigVMStateToFVal r2.1 := by
      have hBoth := hP1.1.symm.trans hP2.1
      simp only [FVal.tuple.injEq, List.cons.injEq] at hBoth
      exact hBoth.1
    exact ⟨hP1.1, hP1.2.1, hP1.2.2.1, sigVMInv_of_fval_eq hStEq hP1.2.2.2.1 hInv2, hP1.2.2.2.2.1, hCost0⟩
  have hMaxB_le_nIO : max (2 ^ 17) (n / 9) ≤ nIO :=
    Nat.max_le.mpr ⟨Nat.le_trans (by decide : 2 ^ 17 ≤ 2 ^ 18) (Nat.le_add_left _ _),
      Nat.le_trans (Nat.div_le_self n 9) (Nat.le_add_right _ _)⟩
  have hRoH : vs.roTree.height ≤ sigHMax b :=
    Nat.le_trans hInv.roHeight_le
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2
        (by rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
            exact Nat.log_mono_right (Nat.add_le_add_right (Nat.add_le_add hOffCap hOnCap) 1))) 1)
  have hQSmall : FValBytesLe (shcrMaxB n) (keyIndQueryToFVal gq) :=
    fvalSmall_keyIndQuery_of_encode (fvalSmallLike_fvalBytesLe (2 ^ 32) _) hS (Nat.le_refl _) (Nat.le_max_right _ _) hEnc
  -- Extract tables from `checkAllC5_sigWitnessProg0` via abstract `checkAllC5_extract`
  -- (avoids re-evaluating `buildC5Tbl` on concrete `sigWitnessProg0List` inside the kernel).
  rcases checkAllC5_extract checkAllC5_sigWitnessProg0 with ⟨tblOn, tblRo, hTblOn, hTblRo, hChkOn, hChkRo⟩
  have hChk : _ ∧ _ := ⟨hChkOn, hChkRo⟩
  have hTblOnSound := sigTbl_sound (targetOrd := targetOrd) (n := n) (mOn := mOn) (mOff := mOff)
    (S := S) (b := b) hTblOn
  have hTblRoSound := sigTbl_sound (targetOrd := targetOrd) (n := n) (mOn := mOn) (mOff := mOff)
    (S := S) (b := b) hTblRo
  have hVmCK : AbsKindOk sigVmLayout mOn mOff (shcrMaxB n) .vmFull (sigVMStateToFVal vs) :=
    ckindOk_vmSt_of_sigVMInv hVm hInv.toStruct
  ·
      -- Helper: strip pure 4-atom prefixes of `sigHandleFn`
      have hReassoc4 : ∀ (oh : OracleHandler (specAnsAt SigDdhW sigDdhAnsBudget)) (a1 a2 a3 a4 s : FStmt) (e : FEnv),
          evalFStmt oh (sigWitnessProg targetOrd S b) fuel (.seq a1 (.seq a2 (.seq a3 (.seq a4 s)))) e =
          evalFStmt oh (sigWitnessProg targetOrd S b) fuel (.seq (.seq a1 (.seq a2 (.seq a3 a4))) s) e := fun oh a1 a2 a3 a4 s e => by
        symm; rw [evalFStmt_seq_assoc]
        refine evalFStmt_seq_congr_right _ _ _ _ _ _ _ fun _ => ?_; rw [evalFStmt_seq_assoc]
        refine evalFStmt_seq_congr_right _ _ _ _ _ _ _ fun _ => ?_; rw [evalFStmt_seq_assoc]
      let env1 : FEnv :=
        Function.update (Function.update (Function.update (Function.update
          (mkCalleeEnv [sigVMStateToFVal vs, keyIndQueryToFVal gq])
          2 (optToFVal bytesPairToFVal vs.st.inner.forgery))
          3 (.nat (if vs.st.inner.forgery.isSome then 1 else 0)))
          4 (.nat 1))
          5 (.bool vs.st.inner.forgery.isSome)
      have hPre1 : ∀ oh : OracleHandler (specAnsAt SigDdhW sigDdhAnsBudget),
          evalFStmt oh (sigWitnessProg targetOrd S b) fuel sigHandleFn.body
            (mkCalleeEnv [sigVMStateToFVal vs, keyIndQueryToFVal gq]) =
          Syntax.fOptMap (fun p2 => (p2.1, { steps := 4, heap := 6 } + p2.2))
            (evalFStmt oh (sigWitnessProg targetOrd S b) fuel
              (.ifTrue 5 (ShcrProg.mkRespNone 0 0 12 13)
                (Lib.Crypto.seqList [.getTag 3 1, .getPay 6 1, .constNat 4 9, .natOp 5 .eq 3 4,
                  .ifTrue 5 (.call 0 SigProg.idSigHandleRoQuery [0, 6]) sigHandleOnlineBody])) env1) := by
        intro oh
        have hPure1 : evalPureStmt
            (.seq (.getField 2 0 19) (.seq (.getTag 3 2) (.seq (.constNat 4 1) (.natOp 5 .eq 3 4))))
            (mkCalleeEnv [sigVMStateToFVal vs, keyIndQueryToFVal gq]) =
            some (env1, { steps := 4, heap := 6 }) := by
          simp only [env1, evalPureStmt, evalPureAtom, mkCalleeEnv, sigVMStateToFVal,
            List.getD, Option.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Function.update_self, Function.update_of_ne (by decide : (3 : FVar) ≠ 4)]
          cases vs.st.inner.forgery <;> rfl
        change evalFStmt oh _ fuel (.seq (.getField 2 0 19) (.seq (.getTag 3 2) (.seq (.constNat 4 1) (.seq (.natOp 5 .eq 3 4) _)))) _ = _
        rw [hReassoc4, Syntax.evalFStmt_seq, evalFStmt_eq_evalPureStmt _ _ _ _ _ rfl, hPure1]; rfl
      -- Split on forgery frozen vs active
      by_cases hFg : vs.st.inner.forgery.isSome = true
      · -- Frozen: pure execution, 0 oracle queries, steps ≤ 10, bulk = 0, heap ≤ 16
        have hEq01 : evalFStmt (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
            (sigWitnessProg targetOrd S b) fuel sigHandleFn.body
            (mkCalleeEnv [sigVMStateToFVal vs, keyIndQueryToFVal gq]) =
            evalFStmt (restrictOracleHandler sigDdhAnsBudget sigDdhOracleHandlerZero)
              (sigWitnessProg targetOrd S b) fuel sigHandleFn.body
              (mkCalleeEnv [sigVMStateToFVal vs, keyIndQueryToFVal gq]) := by
          rw [hPre1, hPre1,
            Syntax.evalFStmt_ifTrue_true _ _ _ _ _ _ _ (by simp [env1, hFg]),
            Syntax.evalFStmt_ifTrue_true _ _ _ _ _ _ _ (by simp [env1, hFg]),
            evalFStmt_eq_evalPureStmt _ _ _ _ _ rfl, evalFStmt_eq_evalPureStmt _ _ _ _ _ rfl]
        have hCostFg : ∀ e c0,
            some (e, c0) ∈ support (evalFStmt (restrictOracleHandler sigDdhAnsBudget sigDdhOracleHandlerZero)
              (sigWitnessProg targetOrd S b) fuel sigHandleFn.body
              (mkCalleeEnv [sigVMStateToFVal vs, keyIndQueryToFVal gq])) →
            c0.steps ≤ 12 ∧ c0.bulk = 0 ∧ c0.q = 0 ∧ c0.heap ≤ 20 := by
          intro e c0 hMem
          rw [hPre1, Syntax.evalFStmt_ifTrue_true _ _ _ _ _ _ _ (by simp [env1, hFg]),
            evalFStmt_eq_evalPureStmt _ _ _ _ _ rfl] at hMem
          rcases mem_support_fOptMap_some hMem with ⟨⟨e1, c1⟩, h1, hEq1⟩
          rcases mem_support_fOptMap_some h1 with ⟨⟨e2, c2⟩, h2, hEq2⟩
          simp only [Prod.mk.injEq] at hEq1 hEq2
          simp only [ShcrProg.mkRespNone, Lib.Crypto.seqList, evalPureStmt, evalPureAtom,
            support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at h2
          rw [← hEq1.2, ← hEq2.2, h2.2]
          exact ⟨by decide, rfl, rfl, by decide⟩
        have hST : SameTree (OptRel (fun _ c0 c1 =>
            c1 = c0 ∧ c0.steps ≤ 12 ∧ c0.bulk = 0 ∧ c0.q = 0 ∧ c0.heap ≤ 20))
            (evalFStmt (restrictOracleHandler sigDdhAnsBudget sigDdhOracleHandlerZero)
              (sigWitnessProg targetOrd S b) fuel sigHandleFn.body
              (mkCalleeEnv [sigVMStateToFVal vs, keyIndQueryToFVal gq]))
            (evalFStmt (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
              (sigWitnessProg targetOrd S b) fuel sigHandleFn.body
              (mkCalleeEnv [sigVMStateToFVal vs, keyIndQueryToFVal gq])) := by
          rw [hEq01]
          refine (SameTree.add_support_left (SameTree.refl (fun _ => rfl) _)).mono fun o0 o1 ⟨hMem, hEq⟩ => ?_
          subst hEq
          cases o0 with
          | none => trivial
          | some p0 => exact ⟨rfl, rfl, hCostFg p0.1 p0.2 hMem⟩
        refine evalOk_mono (SameTree.lift_evalOk hEv0 hST) fun r e' c1 ⟨c0, hP0, hEqC, hSt, hBk, hQ, hHp⟩ => ?_
        refine ⟨hP0.1, hP0.2.1, hP0.2.2.1, hP0.2.2.2.1, hP0.2.2.2.2.1, ?_⟩
        subst hEqC
        by_cases hRo : isRoQuery gq = true
        · simp only [hRo, ↓reduceIte, sigWRoCost]
          refine ⟨Nat.le_trans (Nat.add_le_add_right hSt 200) (Nat.le_trans (by decide : 212 ≤ 233000) (Nat.le_add_left _ _)),
            by rw [hBk]; exact Nat.zero_le _,
            by rw [hQ]; exact Nat.zero_le _,
            Nat.le_trans (Nat.add_le_add_right hHp 200) (Nat.le_trans (by decide : 220 ≤ 538000) (Nat.le_add_left _ _))⟩
        · simp only [hRo, Bool.false_eq_true, ↓reduceIte, sigWOnCost]
          refine ⟨Nat.le_trans (Nat.add_le_add_right hSt 200) (Nat.le_trans (by decide : 212 ≤ 820000) (Nat.le_add_left _ _)),
            by rw [hBk]; exact Nat.zero_le _,
            by rw [hQ]; exact Nat.zero_le _,
            Nat.le_trans (Nat.add_le_add_right hHp 200) (Nat.le_trans (by decide : 220 ≤ 1900000) (Nat.le_add_left _ _))⟩
      · have hFgFalse : vs.st.inner.forgery.isSome = false := Bool.eq_false_iff.mpr hFg
        -- Helper: keyIndQueryToFVal is always `.tagged tag pay` with `tag = 9 ↔ isRoQuery gq`
        have hTagPay : ∃ tag pay, keyIndQueryToFVal gq = .tagged tag pay ∧
            (tag = 9 ↔ isRoQuery gq = true) := by
          cases gq <;> first
            | exact ⟨_, _, rfl, by simp [isRoQuery]⟩
        rcases hTagPay with ⟨qTag, qPay, hGqVal, hTag9Iff⟩
        have hPaySmall : FValBytesLe (shcrMaxB n) qPay := by
          rw [hGqVal] at hQSmall; exact hQSmall
        let env2 : FEnv :=
          Function.update (Function.update (Function.update (Function.update env1
            3 (.nat qTag)) 6 qPay) 4 (.nat 9)) 5 (.bool (decide (qTag = 9)))
        have hPre2 : ∀ oh : OracleHandler (specAnsAt SigDdhW sigDdhAnsBudget),
            evalFStmt oh (sigWitnessProg targetOrd S b) fuel sigHandleFn.body
              (mkCalleeEnv [sigVMStateToFVal vs, keyIndQueryToFVal gq]) =
            Syntax.fOptMap (fun p2 => (p2.1, { steps := 9, heap := 12 } + p2.2))
              (evalFStmt oh (sigWitnessProg targetOrd S b) fuel
                (.ifTrue 5 (.call 0 SigProg.idSigHandleRoQuery [0, 6]) sigHandleOnlineBody)
                env2) := by
          intro oh
          rw [hPre1 oh, Syntax.evalFStmt_ifTrue_false _ _ _ _ _ _ _ (by simp [env1, hFgFalse])]
          have hPure2 : evalPureStmt
              (.seq (.getTag 3 1) (.seq (.getPay 6 1) (.seq (.constNat 4 9) (.natOp 5 .eq 3 4)))) env1 =
              some (env2, { steps := 4, heap := 6 }) := by
            have hE1_1 : env1 1 = .tagged qTag qPay := by
              dsimp only [env1]
              simp only [Function.update_of_ne (by decide : (1 : FVar) ≠ 5),
                Function.update_of_ne (by decide : (1 : FVar) ≠ 4),
                Function.update_of_ne (by decide : (1 : FVar) ≠ 3),
                Function.update_of_ne (by decide : (1 : FVar) ≠ 2)]; exact hGqVal
            simp only [evalPureStmt, evalPureAtom, env2, hE1_1, Function.update_self,
              Function.update_of_ne (by decide : (1 : FVar) ≠ 3),
              Function.update_of_ne (by decide : (3 : FVar) ≠ 4),
              Function.update_of_ne (by decide : (3 : FVar) ≠ 6)]; rfl
          rw [show Lib.Crypto.seqList [.getTag 3 1, .getPay 6 1, .constNat 4 9, .natOp 5 .eq 3 4,
              .ifTrue 5 (.call 0 SigProg.idSigHandleRoQuery [0, 6]) sigHandleOnlineBody] =
              .seq (.getTag 3 1) (.seq (.getPay 6 1) (.seq (.constNat 4 9) (.seq (.natOp 5 .eq 3 4)
                (.ifTrue 5 (.call 0 SigProg.idSigHandleRoQuery [0, 6]) sigHandleOnlineBody)))) from rfl,
            hReassoc4, Syntax.evalFStmt_seq, evalFStmt_eq_evalPureStmt _ _ _ _ _ rfl, hPure2]
          simp only [Syntax.fOptBind, pure_bind]
          have hFuse : ∀ {d1 d2 : FCost} (m : OracleComp (unifSpec + specAnsAt SigDdhW sigDdhAnsBudget) (Option (FEnv × FCost))),
              Syntax.fOptMap (fun p => (p.1, d1 + p.2)) (Syntax.fOptMap (fun p => (p.1, d2 + p.2)) m) =
              Syntax.fOptMap (fun p => (p.1, (d1 + d2) + p.2)) m := fun {d1 d2} m => by
            simp only [Syntax.fOptMap, bind_assoc]
            exact congrArg (Bind.bind m) (funext fun o => by
              cases o with
              | none => simp
              | some ec =>
                simp only [pure_bind]; cases d1; cases d2; cases ec.2; simp [fcost_add_eq, FCost.add, Nat.add_assoc])
          rw [hFuse, hFuse]; rfl
        -- Split on RO query vs online query
        by_cases hRo : isRoQuery gq = true
        · cases gq with
          | roQuery secrets =>
            cases hParse : parseRoSecrets secrets with
            | none =>
              -- Unparsed RO query: 0 oracle queries -> oh1 = oh0 directly!
              have hQ0 : ∀ r ∈ support (evalFStmt (restrictOracleHandler sigDdhAnsBudget sigDdhOracleHandlerZero)
                  (sigWitnessProg targetOrd S b) fuel sigHandleFn.body
                  (mkCalleeEnv [sigVMStateToFVal vs, keyIndQueryToFVal (KeyIndQuery.roQuery (S := S) secrets)])),
                  ∃ e c, r = some (e, c) ∧ c.q = 0 := by
                rcases hEv0 with ⟨m0, _, hPost0, hEval0⟩
                rw [hEval0]
                intro r hr
                rw [Pqxdh.Common.BudgetDom.mem_support_map_iff'] at hr
                rcases hr with ⟨⟨res, e, c0⟩, hMem0, rfl⟩
                have hP0 := hPost0 _ hMem0
                exact ⟨e, c0, rfl, (hP0.2.2.2.2.2.1 hParse).1⟩
              have hEq01 := evalFStmt_eq_of_q_zero sigDdhRangeNE sigDdhOracleHandlerZero_q_pos
                (oh1 := restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
                fuel sigHandleFn.body _ hQ0
              refine evalOk_mono (evalOk_of_oh_eq hEq01 hEv0) fun r e' c0 hP0 => ?_
              rcases hP0.2.2.2.2.2.1 hParse with ⟨hq0, hSt0, hBk0, hHp0⟩
              have hSecLe : secrets.length ≤ nIO / 9 := by
                have hS' : (BitCodec.encode secrets).length ≤ n := by
                  rw [show BitCodec.encode (KeyIndQuery.roQuery (S := S) secrets) =
                      BitCodec.encode (9 : Nat) ++ BitCodec.encode secrets from rfl,
                    List.length_append] at hEnc
                  exact Nat.le_trans (Nat.le_add_left _ _) hEnc
                exact Nat.le_trans (bytes_len_div9_of_encode_le hS')
                  (Nat.div_le_div_right (Nat.le_add_right n (2 ^ 18)))
              refine ⟨hP0.1, hP0.2.1, hP0.2.2.1, hP0.2.2.2.1, hP0.2.2.2.2.1, ?_⟩
              simp only [isRoQuery, ↓reduceIte, sigWRoCost]
              refine ⟨?_, ?_, ?_, ?_⟩
              · calc c0.steps + 200
                    ≤ (200 * (vs.roTree.height + 1) + 230) + 200 := Nat.add_le_add_right hSt0 200
                  _ = 200 * (vs.roTree.height + 1) + 430 := Nat.add_assoc _ _ _
                  _ ≤ 200 * (sigHMax b + 1) + 233000 :=
                      Nat.add_le_add (Nat.mul_le_mul_left 200 (Nat.add_le_add_right hRoH 1)) (by decide)
                  _ ≤ 3800 * min b.q_on b.q_total + 200 * (sigHMax b + 1) + 233000 :=
                      Nat.add_le_add_right (Nat.le_add_left _ _) 233000
              · calc c0.bulk
                    ≤ 4 * (vs.roTree.height + 1) * secrets.length + 96 := hBk0
                  _ ≤ 4 * (sigHMax b + 1) * (nIO / 9) + 500 :=
                      Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.add_le_add_right hRoH 1)) hSecLe)
                        (by decide)
                  _ ≤ 4 * (sigHMax b + 1) * (nIO / 9) + 220 * min b.q_on b.q_total +
                      768 * (sigHMax b + 1) + 500 := by
                      have h1 : 4 * (sigHMax b + 1) * (nIO / 9) ≤
                          4 * (sigHMax b + 1) * (nIO / 9) + 220 * min b.q_on b.q_total +
                          768 * (sigHMax b + 1) :=
                        Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
                      exact Nat.add_le_add_right h1 500
              · rw [hq0]; exact Nat.zero_le _
              · calc c0.heap + 200
                    ≤ (140 * (vs.roTree.height + 1) + 290) + 200 := Nat.add_le_add_right hHp0 200
                  _ = 140 * (vs.roTree.height + 1) + 490 := Nat.add_assoc _ _ _
                  _ ≤ 140 * (sigHMax b + 1) + 538000 :=
                      Nat.add_le_add (Nat.mul_le_mul_left 140 (Nat.add_le_add_right hRoH 1)) (by decide)
                  _ ≤ 4200 * min b.q_on b.q_total + 140 * (sigHMax b + 1) + 538000 :=
                      Nat.add_le_add_right (Nat.le_add_left _ _) 538000
            | some parsed =>
              -- Parsed RO query: dispatch to fn 76 via tblRo
              have hRoChk := hChk.2
              cases hLkRo : tblLookup 76 tblRo with
              | none => simp [hLkRo] at hRoChk
              | some pairRo =>
                rcases pairRo with ⟨cRo, retKRo⟩
                simp only [hLkRo] at hRoChk
                rcases hTblRoSound 76 cRo retKRo hLkRo with ⟨fnRo, hAtRo, hFnRoST⟩
                have hFuelPos : 1 ≤ fuel := Nat.le_trans (by decide : 1 ≤ 6)
                  (Nat.le_trans (Nat.le_add_left 6 (mOff + mOn)) (Nat.le_trans (Nat.le_max_left _ _) hFuel))
                have hFuelSucc : fuel = (fuel - 1) + 1 := (Nat.sub_add_cancel hFuelPos).symm
                have hArRo : fnRo.arity = 2 := by
                  have hEq := sigWitnessProg_eq_at (targetOrd := targetOrd) (S := S) (b := b) (fnId := 76)
                    (by decide) (by decide) (by decide) (by decide)
                  rw [hAtRo] at hEq
                  have h0 : sigWitnessProg0List[76]? = some fnRo := by
                    rw [sigWitnessProg0List_eq, Array.getElem?_toList]; exact hEq
                  have hAr0 : (sigWitnessProg0List[76]?.map FFunc.arity) = some 2 := (rfl)
                  rw [h0] at hAr0
                  simp only [Option.map_some, Option.some.injEq] at hAr0
                  exact hAr0
                have hTag9 : qTag = 9 := hTag9Iff.mpr rfl
                have hCondT : env2 5 = FVal.bool true := by
                  dsimp only [env2]; rw [Function.update_self, hTag9]; rfl
                have hEnv2_0 : env2 0 = sigVMStateToFVal vs := by
                  dsimp only [env2, env1]
                  rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
                    Function.update_of_ne (by decide), Function.update_of_ne (by decide),
                    Function.update_of_ne (by decide), Function.update_of_ne (by decide),
                    Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
                  rfl
                have hEnv2_6 : env2 6 = qPay := by
                  dsimp only [env2]
                  rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
                    Function.update_self]
                have hArgOkRo : ∀ i (hi : i < ([env2 0, env2 6] : List FVal).length),
                    AbsKindOk sigVmLayout mOn mOff (shcrMaxB n) (fnArgCKindAt true 76 i)
                      ([env2 0, env2 6] : List FVal)[i] := by
                  intro i hi
                  match i with
                  | 0 => rw [hEnv2_0]; exact hVmCK
                  | 1 => rw [hEnv2_6]; exact hPaySmall
                  | k + 2 => exact absurd hi (by simp)
                have hSTSub := hFnRoST (fuel - 1) [env2 0, env2 6] (by simp [hArRo]) hArgOkRo
                have hST : SameTree (OptRel (fun _ c0 c1 =>
                    Cost5Rel true nIO (sigRoCap.eval mOn mOff) c0 c1))
                    (evalFStmt (restrictOracleHandler sigDdhAnsBudget sigDdhOracleHandlerZero)
                      (sigWitnessProg targetOrd S b) fuel sigHandleFn.body
                      (mkCalleeEnv [sigVMStateToFVal vs, keyIndQueryToFVal (KeyIndQuery.roQuery (S := S) secrets)]))
                    (evalFStmt (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
                      (sigWitnessProg targetOrd S b) fuel sigHandleFn.body
                      (mkCalleeEnv [sigVMStateToFVal vs, keyIndQueryToFVal (KeyIndQuery.roQuery (S := S) secrets)])) := by
                  rw [hPre2, hPre2,
                    Syntax.evalFStmt_ifTrue_true _ _ _ _ _ _ _ hCondT,
                    Syntax.evalFStmt_ifTrue_true _ _ _ _ _ _ _ hCondT]
                  refine SameTree.fOptMap (SameTree.fOptMap ?_ fun e c0 c1 h => ⟨rfl, h⟩) fun e c0 c1 h => ⟨rfl, h⟩
                  have hAtRo' : (sigWitnessProg targetOrd S b)[SigProg.idSigHandleRoQuery]? = some fnRo := hAtRo
                  rw [hFuelSucc,
                    Syntax.evalFStmt_call _ _ _ _ _ _ _ hAtRo' (by simp [hArRo]),
                    Syntax.evalFStmt_call _ _ _ _ _ _ _ hAtRo' (by simp [hArRo])]
                  simp only [List.map]
                  refine SameTree.fOptMap hSTSub fun e c0 c1 ⟨_, hC⟩ => ?_
                  refine ⟨rfl, ?_⟩
                  have hStr : Cost5Rel true (n + 2 ^ 18) (sigRoCap.eval mOn mOff) c0 c1 :=
                    cost5Rel_mono (by rw [← c5LinStripSt_eval]; exact c5Lin_le_sound hRoChk mOn mOff)
                      (cost5Rel_stripSt_ro hC)
                  -- Adding the same wrapper cost w on both sides preserves Cost5Rel true
                  have hAddSame : ∀ (w : FCost) {a0 a1 : FCost} {B : C5},
                      Cost5Rel true nIO B a0 a1 → Cost5Rel true nIO B (w + a0) (w + a1) := by
                    intro w a0 a1 B ⟨hS, hB, hQ, hH⟩
                    refine ⟨?_, ?_, ?_, ?_⟩
                    · show w.steps + a1.steps ≤ (w.steps + a0.steps) + (c5OracleCost nIO B).steps
                      rw [Nat.add_assoc]; exact Nat.add_le_add_left hS w.steps
                    · show w.bulk + a1.bulk ≤ (w.bulk + a0.bulk) + (c5OracleCost nIO B).bulk
                      rw [Nat.add_assoc]; exact Nat.add_le_add_left hB w.bulk
                    · show w.q + a1.q = w.q + a0.q
                      rw [hQ]
                    · show w.heap + a1.heap ≤ (w.heap + a0.heap) + (c5OracleCost nIO B).heap
                      rw [Nat.add_assoc]; exact Nat.add_le_add_left hH w.heap
                  exact hAddSame _ (hAddSame _ (hAddSame _ hStr))
                refine evalOk_mono (SameTree.lift_evalOk hEv0 hST) fun r e' c1 ⟨c0, hP0, hRel⟩ => ?_
                have hParseTrue : (parseRoSecrets secrets).isSome = true := by rw [hParse]; rfl
                rcases hP0.2.2.2.2.2.2 hParseTrue with ⟨hq0, hSt0, hBk0, hHp0⟩
                have hFgLe : vs.fgSess.length ≤ min b.q_on b.q_total :=
                  Nat.le_trans hInv.toStruct.fgSess_len hOnCap
                rcases hRel with ⟨hS1, hB1, hQ1, hH1⟩
                have hOrS : (c5OracleCost nIO (sigRoCap.eval mOn mOff)).steps = 3380 * mOn + 232000 := by
                  simp only [c5OracleCost, c5OracleCostAux, sigRoCap, C5Lin.eval, C5.add, C5.scale, C5.zero,
                    sigTier1Cost, sigTier2aCost, sigTier2bCost, sigTier3Cost,
                    Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul]
                  rw [Nat.mul_comm (mOn * 4) 845, Nat.mul_comm mOn 4, ← Nat.mul_assoc]
                have hOrB : (c5OracleCost nIO (sigRoCap.eval mOn mOff)).bulk = 60 * mOn + 60 := by
                  simp only [c5OracleCost, c5OracleCostAux, sigRoCap, C5Lin.eval, C5.add, C5.scale, C5.zero,
                    sigTier1Cost, sigTier2aCost, sigTier2bCost, sigTier3Cost,
                    Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul]
                  rw [Nat.mul_comm (mOn * 4) 15, Nat.mul_comm mOn 4, ← Nat.mul_assoc]
                have hOrH : (c5OracleCost nIO (sigRoCap.eval mOn mOff)).heap = 3800 * mOn + 536800 := by
                  simp only [c5OracleCost, c5OracleCostAux, sigRoCap, C5Lin.eval, C5.add, C5.scale, C5.zero,
                    sigTier1Cost, sigTier2aCost, sigTier2bCost, sigTier3Cost,
                    Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul]
                  rw [Nat.mul_comm (mOn * 4) 950, Nat.mul_comm mOn 4, ← Nat.mul_assoc]
                rw [hOrS] at hS1; rw [hOrB] at hB1; rw [hOrH] at hH1
                refine ⟨hP0.1, hP0.2.1, hP0.2.2.1, hP0.2.2.2.1, hP0.2.2.2.2.1, ?_⟩
                simp only [isRoQuery, ↓reduceIte, sigWRoCost]
                have hDdh0S : 4 * SigDdhMatchEval.ddhUnitStep 0 + 78 = 334 := rfl
                have hDdh0B : 4 * SigDdhMatchEval.ddhUnitBulk 0 + 160 = 160 := rfl
                have hDdh0H : 4 * SigDdhMatchEval.ddhUnitHeap 0 + 44 = 364 := rfl
                simp only [Nat.mul_zero, Nat.zero_add, hDdh0S, hDdh0B, hDdh0H] at hSt0 hBk0 hHp0
                refine ⟨?_, ?_, ?_, ?_⟩
                · have hC0S : c0.steps ≤ 334 * min b.q_on b.q_total + 200 * (sigHMax b + 1) + 430 :=
                    Nat.le_trans hSt0 (Nat.add_le_add_right (Nat.add_le_add
                      (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left 334 hFgLe)
                      (Nat.mul_le_mul_left 200 (Nat.add_le_add_right hRoH 1))) 430)
                  have hOS : 3380 * mOn + 232000 ≤ 3380 * min b.q_on b.q_total + 232000 :=
                    Nat.add_le_add_right (Nat.mul_le_mul_left 3380 hOnCap) _
                  have hTot := Nat.add_le_add_right (Nat.le_trans hS1 (Nat.add_le_add hC0S hOS)) 200
                  have hRearr : 334 * min b.q_on b.q_total + 200 * (sigHMax b + 1) + 430 +
                      (3380 * min b.q_on b.q_total + 232000) + 200 =
                      3714 * min b.q_on b.q_total + 200 * (sigHMax b + 1) + 232630 := by
                    generalize min b.q_on b.q_total = X; generalize sigHMax b + 1 = Y
                    calc 334 * X + 200 * Y + 430 + (3380 * X + 232000) + 200
                        = (334 * X + 3380 * X) + 200 * Y + (430 + 232000 + 200) := by
                            simp only [Nat.add_assoc]; ac_rfl
                      _ = 3714 * X + 200 * Y + 232630 := by rw [← Nat.add_mul]
                  rw [hRearr] at hTot
                  exact Nat.le_trans hTot (Nat.add_le_add (Nat.add_le_add_right
                    (Nat.mul_le_mul_right _ (by decide)) _) (by decide))
                · have hC0B : c0.bulk ≤ 160 * min b.q_on b.q_total + 768 * (sigHMax b + 1) + 320 :=
                    Nat.le_trans hBk0 (Nat.add_le_add_right (Nat.add_le_add
                      (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left 160 hFgLe)
                      (Nat.mul_le_mul_left 768 (Nat.add_le_add_right hRoH 1))) 320)
                  have hOB : 60 * mOn + 60 ≤ 60 * min b.q_on b.q_total + 60 :=
                    Nat.add_le_add_right (Nat.mul_le_mul_left 60 hOnCap) _
                  have hTot := Nat.le_trans hB1 (Nat.add_le_add hC0B hOB)
                  have hRearr : 160 * min b.q_on b.q_total + 768 * (sigHMax b + 1) + 320 +
                      (60 * min b.q_on b.q_total + 60) =
                      220 * min b.q_on b.q_total + 768 * (sigHMax b + 1) + 380 := by
                    generalize min b.q_on b.q_total = X; generalize sigHMax b + 1 = Y
                    calc 160 * X + 768 * Y + 320 + (60 * X + 60)
                        = (160 * X + 60 * X) + 768 * Y + (320 + 60) := by
                            simp only [Nat.add_assoc]; ac_rfl
                      _ = 220 * X + 768 * Y + 380 := by rw [← Nat.add_mul]
                  rw [hRearr] at hTot
                  have hStep2 : 220 * min b.q_on b.q_total + 768 * (sigHMax b + 1) + 380 ≤
                      220 * min b.q_on b.q_total + 768 * (sigHMax b + 1) + 500 :=
                    Nat.add_le_add_left (by decide) _
                  have hStep3 : 220 * min b.q_on b.q_total + 768 * (sigHMax b + 1) + 500 ≤
                      4 * (sigHMax b + 1) * (nIO / 9) + 220 * min b.q_on b.q_total +
                      768 * (sigHMax b + 1) + 500 := by
                    simp only [Nat.add_assoc]; exact Nat.le_add_left _ _
                  exact Nat.le_trans hTot (Nat.le_trans hStep2 hStep3)
                · exact Nat.le_trans (Nat.le_of_eq hQ1) (Nat.le_trans hq0 (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hFgLe) 4))
                · have hC0H : c0.heap ≤ 364 * min b.q_on b.q_total + 140 * (sigHMax b + 1) + 690 :=
                    Nat.le_trans hHp0 (Nat.add_le_add_right (Nat.add_le_add
                      (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left 364 hFgLe)
                      (Nat.mul_le_mul_left 140 (Nat.add_le_add_right hRoH 1))) 690)
                  have hOH : 3800 * mOn + 536800 ≤ 3800 * min b.q_on b.q_total + 536800 :=
                    Nat.add_le_add_right (Nat.mul_le_mul_left 3800 hOnCap) _
                  have hTot := Nat.add_le_add_right (Nat.le_trans hH1 (Nat.add_le_add hC0H hOH)) 200
                  have hRearr : 364 * min b.q_on b.q_total + 140 * (sigHMax b + 1) + 690 +
                      (3800 * min b.q_on b.q_total + 536800) + 200 =
                      4164 * min b.q_on b.q_total + 140 * (sigHMax b + 1) + 537690 := by
                    generalize min b.q_on b.q_total = X; generalize sigHMax b + 1 = Y
                    calc 364 * X + 140 * Y + 690 + (3800 * X + 536800) + 200
                        = (364 * X + 3800 * X) + 140 * Y + (690 + 536800 + 200) := by
                            simp only [Nat.add_assoc]; ac_rfl
                      _ = 4164 * X + 140 * Y + 537690 := by rw [← Nat.add_mul]
                  rw [hRearr] at hTot
                  exact Nat.le_trans hTot (Nat.add_le_add (Nat.add_le_add_right
                    (Nat.mul_le_mul_right _ (by decide)) _) (by decide))
          | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | initiateOPK _ _ _
          | initiateNoOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ | testSession _
          | revealDhSecrets | revealSessionKey _ | revealSpkSk _ _ | registerKey _ =>
            cases hRo
        · -- Online query (tag ≠ 9): dispatch to sigHandleOnlineBody via tblOn
          have hOnChk := hChk.1
          cases hOnStep : stepStmt sigVmLayout c5CostAlg true (sigStepLookup false tblOn) sigHandleOnlineBody sigHandleOnInitSt with
          | none => simp [hOnStep] at hOnChk
          | some pairOn =>
            rcases pairOn with ⟨cOn, stOn'⟩
            simp only [hOnStep] at hOnChk
            have hTagNe9 : qTag ≠ 9 := fun hEq => hRo (hTag9Iff.mp hEq)
            have hCondF : env2 5 = FVal.bool false := by
              dsimp only [env2]; rw [Function.update_self, decide_eq_false hTagNe9]
            have hEnv2Ok : EnvOk sigVmLayout mOn mOff (shcrMaxB n) sigHandleOnInitSt env2 := by
              intro v
              match v with
              | 0 =>
                show AbsKindOk sigVmLayout mOn mOff (shcrMaxB n) .vmFull (env2 0)
                have h0 : env2 0 = sigVMStateToFVal vs := by
                  dsimp only [env2, env1]
                  rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
                    Function.update_of_ne (by decide), Function.update_of_ne (by decide),
                    Function.update_of_ne (by decide), Function.update_of_ne (by decide),
                    Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
                  rfl
                rw [h0]; exact hVmCK
              | 3 => show AbsKindOk sigVmLayout mOn mOff (shcrMaxB n) .small (env2 3); simp only [env2, Function.update_of_ne (by decide : (3 : FVar) ≠ 5), Function.update_of_ne (by decide : (3 : FVar) ≠ 4), Function.update_of_ne (by decide : (3 : FVar) ≠ 6), Function.update_self]; trivial
              | 6 => show AbsKindOk sigVmLayout mOn mOff (shcrMaxB n) .small (env2 6); simp only [env2, Function.update_of_ne (by decide : (6 : FVar) ≠ 5), Function.update_of_ne (by decide : (6 : FVar) ≠ 4), Function.update_self]; exact hPaySmall
              | 1 | 2 | 4 | 5 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => simp [sigHandleOnInitSt, getKind]; trivial
              | k + 14 => rw [show getKind sigHandleOnInitSt (k + 14) = .any by simp [getKind, sigHandleOnInitSt]]; trivial
            have hSTBody := sigOnline_step_sound (fuel := fuel) hTblOnSound hOnStep hEnv2Ok
            have hST : SameTree (OptRel (fun _ c0 c1 =>
                c1.steps ≤ 10 + (sigOnlineCap.eval mOn mOff).st +
                  (c5OracleCost nIO (sigOnlineCap.eval mOn mOff)).steps ∧
                c1.bulk ≤ c0.bulk + (c5OracleCost nIO (sigOnlineCap.eval mOn mOff)).bulk ∧
                c1.q ≤ c0.q ∧
                c1.heap ≤ c0.heap + (c5OracleCost nIO (sigOnlineCap.eval mOn mOff)).heap))
                (evalFStmt (restrictOracleHandler sigDdhAnsBudget sigDdhOracleHandlerZero)
                  (sigWitnessProg targetOrd S b) fuel sigHandleFn.body
                  (mkCalleeEnv [sigVMStateToFVal vs, keyIndQueryToFVal gq]))
                (evalFStmt (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
                  (sigWitnessProg targetOrd S b) fuel sigHandleFn.body
                  (mkCalleeEnv [sigVMStateToFVal vs, keyIndQueryToFVal gq])) := by
              rw [hPre2, hPre2,
                Syntax.evalFStmt_ifTrue_false _ _ _ _ _ _ _ hCondF,
                Syntax.evalFStmt_ifTrue_false _ _ _ _ _ _ _ hCondF]
              refine SameTree.fOptMap
                (SameTree.fOptMap (Q := fun _ c0 c1 =>
                  c1.steps ≤ 1 + (sigOnlineCap.eval mOn mOff).st + (c5OracleCost nIO (sigOnlineCap.eval mOn mOff)).steps ∧
                  c1.bulk ≤ c0.bulk + (c5OracleCost nIO (sigOnlineCap.eval mOn mOff)).bulk ∧
                  c1.q = c0.q ∧
                  c1.heap ≤ c0.heap + (c5OracleCost nIO (sigOnlineCap.eval mOn mOff)).heap)
                  hSTBody fun e c0 c1 ⟨_, hC⟩ => ?_) fun e c0 c1 ⟨hS, hB, hQ, hH⟩ => ?_
              · rcases cost5Rel_mono (c5Lin_le_sound hOnChk mOn mOff) hC with ⟨hS, hB, hQ, hH⟩
                exact ⟨rfl, by show 1 + c1.steps ≤ 1 + (sigOnlineCap.eval mOn mOff).st + _; rw [Nat.add_assoc]; exact Nat.add_le_add_left hS 1,
                  by show 0 + c1.bulk ≤ 0 + c0.bulk + _; simp only [Nat.zero_add]; exact hB,
                  by show 0 + c1.q = 0 + c0.q; simp only [Nat.zero_add]; exact hQ,
                  by show 0 + c1.heap ≤ 0 + c0.heap + _; simp only [Nat.zero_add]; exact hH⟩
              · exact ⟨rfl,
                  by show 9 + c1.steps ≤ 10 + (sigOnlineCap.eval mOn mOff).st + _
                     calc 9 + c1.steps ≤ 9 + (1 + (sigOnlineCap.eval mOn mOff).st + (c5OracleCost nIO (sigOnlineCap.eval mOn mOff)).steps) := Nat.add_le_add_left hS 9
                       _ = 10 + (sigOnlineCap.eval mOn mOff).st + (c5OracleCost nIO (sigOnlineCap.eval mOn mOff)).steps := by rw [← Nat.add_assoc, ← Nat.add_assoc],
                  by show 0 + c1.bulk ≤ 0 + c0.bulk + _; simp only [Nat.zero_add]; exact hB,
                  by show 0 + c1.q ≤ 0 + c0.q; simp only [Nat.zero_add]; exact Nat.le_of_eq hQ,
                  by show 12 + c1.heap ≤ 12 + c0.heap + _; rw [Nat.add_assoc]; exact Nat.add_le_add_left hH 12⟩
            refine evalOk_mono (SameTree.lift_evalOk hEv0 hST) fun r e' c1 ⟨c0, hP0, hS1, hB1, hQ1, hH1⟩ => ?_
            have hCost0 := hP0.2.2.2.2.2
            have hCost0On : c0.q ≤ 19 * mOn + 4 * (mOff + mOn) + 18 ∧
                c0.bulk ≤ (20 * mOn + 18) * ShcrKoskHelpers.primUnitBulk 0 (max (2 ^ 17) (n / 9)) +
                  (19 * mOn + 3) * max (2 ^ 17) (n / 9) +
                  (mOff + mOn) * (4 * SigDdhMatchEval.ddhUnitBulk 0 + 278528) + 3500 ∧
                c0.heap ≤ (20 * mOn + 18) * ShcrKoskHelpers.primUnitHeap 3 (max (2 ^ 17) (n / 9)) +
                  360 * mOn + 2 * max (2 ^ 17) (n / 9) +
                  (mOff + mOn) * (4 * SigDdhMatchEval.ddhUnitHeap 0 + 34) + 4700 := by
              cases gq with
              | roQuery _ => exact absurd rfl hRo
              | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | initiateOPK _ _ _
              | initiateNoOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ | testSession _
              | revealDhSecrets | revealSessionKey _ | revealSpkSk _ _ | registerKey _ =>
                exact ⟨hCost0.1, hCost0.2.2.1, hCost0.2.2.2⟩
            rcases hCost0On with ⟨hQ0, hB0, hH0⟩
            refine ⟨hP0.1, hP0.2.1, hP0.2.2.1, hP0.2.2.2.1, hP0.2.2.2.2.1, ?_⟩
            simp only [hRo, Bool.false_eq_true, ↓reduceIte, sigWOnCost]
            -- Expand sigOnlineCap.eval mOn mOff
            have hEvCap : sigOnlineCap.eval mOn mOff =
                ⟨1550 + mOn * 1530 + mOff * 360, mOn * 4 + mOff * 4, 0, 14 + mOn * 19, 11⟩ := by
              simp only [sigOnlineCap, C5Lin.eval, C5.add, C5.scale, Nat.zero_add, Nat.add_zero, Nat.mul_zero]
            rw [hEvCap] at hS1 hB1 hH1
            refine ⟨?_, ?_, ?_, ?_⟩
            · exact Nat.le_trans (Nat.add_le_add_right hS1 200) (by
                rw [show 10 + (1550 + mOn * 1530 + mOff * 360) + (c5OracleCost nIO ⟨1550 + mOn * 1530 + mOff * 360, mOn * 4 + mOff * 4, 0, 14 + mOn * 19, 11⟩).steps + 200 =
                    19 * mOn * nIO + 69 * nIO + 1106910 * mOn + 3740 * mOff + 814310 by
                  simp only [c5OracleCost, c5OracleCostAux, sigTier1Cost, sigTier2aCost, sigTier2bCost, sigTier3Cost, Nat.zero_mul, Nat.add_zero]; exact sigWOn_steps_arith mOn mOff nIO]
                exact nat_bilin5_le hOnCap hOffCap (by decide) (by decide) (by decide) (by decide) (by decide))
            · have hC0B : c0.bulk ≤ 19 * mOn * nIO + 3 * nIO + 279808 * mOn + 278528 * mOff + 4652 := by
                rw [show ShcrKoskHelpers.primUnitBulk 0 (max (2 ^ 17) (n / 9)) = 64 by simp [ShcrKoskHelpers.primUnitBulk],
                    show 4 * SigDdhMatchEval.ddhUnitBulk 0 + 278528 = 278528 from rfl] at hB0
                have hB0' := Nat.le_trans hB0 (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ hMaxB_le_nIO) _) _) _)
                rwa [sigWOn_bulk_c0_arith] at hB0'
              have hOrB : (c5OracleCost nIO ⟨1550 + mOn * 1530 + mOff * 360, mOn * 4 + mOff * 4, 0, 14 + mOn * 19, 11⟩).bulk ≤
                  1 * mOn * nIO + 2 * nIO + 345 * mOn + 60 * mOff + 375 := by
                simp only [c5OracleCost, c5OracleCostAux, sigTier1Cost, sigTier2aCost, sigTier2bCost, sigTier3Cost, Nat.zero_mul, Nat.add_zero]; exact sigWOn_bulk_or_arith mOn mOff nIO
              have hTot := Nat.le_trans hB1 (Nat.add_le_add hC0B hOrB); rw [sigWOn_bulk_sum_arith] at hTot
              exact Nat.le_trans hTot (nat_bilin5_le hOnCap hOffCap (by decide) (by decide) (by decide) (by decide) (by decide))
            · exact Nat.le_trans hQ1 (Nat.le_trans hQ0 (by
                rw [show 19 * mOn + 4 * (mOff + mOn) + 18 = 23 * mOn + 4 * mOff + 18 by
                  rw [Nat.mul_add, show 23 * mOn = 19 * mOn + 4 * mOn by rw [← Nat.add_mul]]; ac_rfl]
                exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 23 hOnCap) (Nat.mul_le_mul_left 4 hOffCap)) 18))
            · have hC0H : c0.heap ≤ 3840 * mOn * nIO + 3458 * nIO + 1994 * mOn + 354 * mOff + 5852 := by
                rw [show ShcrKoskHelpers.primUnitHeap 3 (max (2 ^ 17) (n / 9)) = 192 * max (2 ^ 17) (n / 9) + 64 by simp [ShcrKoskHelpers.primUnitHeap],
                    show 4 * SigDdhMatchEval.ddhUnitHeap 0 + 34 = 354 from rfl] at hH0
                have hH0' := Nat.le_trans hH0 (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add
                  (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 192 hMaxB_le_nIO) 64)) _)
                  (Nat.mul_le_mul_left 2 hMaxB_le_nIO)) _) _)
                rwa [sigWOn_heap_c0_arith] at hH0'
              rw [show (c5OracleCost nIO ⟨1550 + mOn * 1530 + mOff * 360, mOn * 4 + mOff * 4, 0, 14 + mOn * 19, 11⟩).heap =
                  38 * mOn * nIO + 94 * nIO + 2553600 * mOn + 3800 * mOff + 1879900 by
                simp only [c5OracleCost, c5OracleCostAux, sigTier1Cost, sigTier2aCost, sigTier2bCost, sigTier3Cost, Nat.zero_mul, Nat.add_zero]; exact sigWOn_heap_or_arith mOn mOff nIO] at hH1
              have hTot := Nat.add_le_add_right (Nat.le_trans hH1 (Nat.add_le_add_right hC0H _)) 200
              rw [sigWOn_heap_sum_arith] at hTot
              exact Nat.le_trans hTot (nat_bilin5_le hOnCap hOffCap (by decide) (by decide) (by decide) (by decide) (by decide))

/-! ### 5. State Invariant, `EvalOk` for Wrapper Entries, and `public def sigDriver1Spec` -/

private theorem sigHMax_le_sigBInit (b : QueryBudget) (n : Nat) :
    sigHMax b ≤ sigBInit b n := by
  unfold sigHMax sigBInit
  generalize hk : Nat.log2 (min b.q_ro b.q_total + min b.q_on b.q_total + 1) = k
  by_cases h3 : k < 3
  · have h5 : 2 * k + 1 ≤ 2 ^ 33 :=
      Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ h3)) 1) (by decide)
    exact Nat.le_trans h5 (Nat.le_max_left _ _)
  · have hSum : min b.q_ro b.q_total + min b.q_on b.q_total ≤ 2 * b.q_total := by
      have h1 := Nat.add_le_add (Nat.min_le_right b.q_ro b.q_total) (Nat.min_le_right b.q_on b.q_total)
      rwa [← Nat.two_mul] at h1
    have hLePow : 2 ^ k ≤ min b.q_ro b.q_total + min b.q_on b.q_total + 1 := by
      rw [← hk]; exact Nat.log2_self_le (Nat.succ_ne_zero _)
    have hLe2q : 2 * k + 1 ≤ 2 * b.q_total + 1 :=
      Nat.le_trans (two_mul_add_one_le_pow2 k (Nat.le_of_not_lt h3))
        (Nat.le_trans hLePow (Nat.add_le_add_right hSum 1))
    exact Nat.le_trans hLe2q (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))

private theorem sigWRoCost_steps_le_sigWOnCost (b : QueryBudget) (nIO : Nat) :
    (sigWRoCost b nIO).steps ≤ (sigWOnCost b nIO).steps := by
  dsimp only [sigWRoCost, sigWOnCost, sigHMax]
  have hLog : Nat.log2 (min b.q_ro b.q_total + min b.q_on b.q_total + 1) ≤
      min b.q_ro b.q_total + min b.q_on b.q_total := nat_log2_succ_le _
  have h1 : 200 * (2 * Nat.log2 (min b.q_ro b.q_total + min b.q_on b.q_total + 1) + 1 + 1) ≤
      400 * min b.q_ro b.q_total + 400 * min b.q_on b.q_total + 400 := by
    calc 200 * (2 * Nat.log2 (min b.q_ro b.q_total + min b.q_on b.q_total + 1) + 1 + 1)
        ≤ 200 * (2 * (min b.q_ro b.q_total + min b.q_on b.q_total) + 2) :=
          Nat.mul_le_mul_left 200 (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hLog) 2)
      _ = 400 * min b.q_ro b.q_total + 400 * min b.q_on b.q_total + 400 := by
          generalize min b.q_ro b.q_total = X; generalize min b.q_on b.q_total = Y
          simp only [Nat.mul_add, ← Nat.mul_assoc, Nat.reduceMul]
  have h2 : 3800 * min b.q_on b.q_total +
      (400 * min b.q_ro b.q_total + 400 * min b.q_on b.q_total + 400) + 233000 =
      4200 * min b.q_on b.q_total + 400 * min b.q_ro b.q_total + 233400 := by
    generalize min b.q_on b.q_total = X; generalize min b.q_ro b.q_total = Z
    calc 3800 * X + (400 * Z + 400 * X + 400) + 233000
        = (3800 * X + 400 * X) + 400 * Z + (400 + 233000) := by simp only [Nat.add_assoc]; ac_rfl
      _ = 4200 * X + 400 * Z + 233400 := by simp only [← Nat.add_mul, Nat.reduceAdd]
  have h3 : 4200 * min b.q_on b.q_total + 400 * min b.q_ro b.q_total + 233400 ≤
      1107000 * min b.q_on b.q_total + 3800 * min b.q_ro b.q_total + 820000 :=
    Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (by decide))
      (Nat.mul_le_mul_right _ (by decide))) (by decide)
  have h4 : 1107000 * min b.q_on b.q_total + 3800 * min b.q_ro b.q_total + 820000 ≤
      19 * min b.q_on b.q_total * nIO + 72 * nIO + 1107000 * min b.q_on b.q_total +
      3800 * min b.q_ro b.q_total + 820000 :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_left _ _) _) _
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left h1 _) 233000)
    (by rw [h2]; exact Nat.le_trans h3 h4)

private theorem encode_bytes_len_le : ∀ (bs : Bytes), (BitCodec.encode bs).length ≤ 9 * bs.length + 1
  | [] => by decide
  | b :: bs => by
    have ih := encode_bytes_len_le bs
    have hEq : (BitCodec.encode (b :: bs)).length = 9 + (BitCodec.encode bs).length := by
      simp only [BitCodec.encode, 
        MainSecurity.instBitCodecList.encodeList, 
        List.length_cons, List.length_append, List.length_ofFn]
      generalize (MainSecurity.instBitCodecList.encodeList bs).length = L
      rw [Nat.add_comm 8 L, Nat.add_assoc, Nat.add_comm L 9]
    rw [hEq, List.length_cons, Nat.mul_succ, Nat.add_comm (9 * bs.length) 9, Nat.add_assoc]
    exact Nat.add_le_add_left ih 9

private theorem simulateQ_restrictAnsAt_sampleBytes : ∀ (k : Nat),
    simulateQ (restrictAnsAt (spec := SigDdhW) sigDdhAnsBudget)
      (Syntax.sampleBytes (W := SigDdhW) k) =
    Syntax.sampleBytes (W := specAnsAt SigDdhW sigDdhAnsBudget) k
  | 0 => by simp [Syntax.sampleBytes]
  | k + 1 => by
    simp only [Syntax.sampleBytes, simulateQ_bind, simulateQ_pure]
    have hByte : simulateQ (restrictAnsAt (spec := SigDdhW) sigDdhAnsBudget)
        (query (spec := unifSpec + SigDdhW) (.inl 255)) =
        query (spec := unifSpec + specAnsAt SigDdhW sigDdhAnsBudget) (.inl 255) := by
      simp [restrictAnsAt]
    rw [hByte]
    congr 1; funext b
    rw [simulateQ_restrictAnsAt_sampleBytes k]

private theorem fvalNatOnly_fgPoS {B : Nat} (hB1 : 1 ≤ B) :
    ∀ p, FValNatOnly B (fgPoSToFVal p)
  | .secret _ _ => ⟨Nat.zero_le B, trivial, trivial, trivial⟩
  | .pair _ _ _ _ => ⟨hB1, trivial, trivial, trivial, trivial, trivial⟩

private theorem fvalNatOnly_fgPatchEntry {B : Nat} (hB1 : 1 ≤ B) :
    ∀ e, FValNatOnly B (fgPatchEntryToFVal e) := by
  intro e
  refine ⟨fvalNatOnly_fgPoS hB1 e.pos1, fvalNatOnly_fgPoS hB1 e.pos2, fvalNatOnly_fgPoS hB1 e.pos3,
    ?_, trivial, ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩, trivial⟩
  cases e.pos4? with
  | none => exact ⟨Nat.zero_le B, trivial⟩
  | some p4 => exact ⟨hB1, fvalNatOnly_fgPoS hB1 p4⟩

private theorem fvalNatOnly_sigVMStateToFVal {S : Setup} {b : QueryBudget} {n mOn mOff maxB : Nat}
    {vs : SigVMState S} (hS : SetupFits32 S)
    (hOn : mOn ≤ min b.q_on b.q_total) (hOff : mOff ≤ min b.q_ro b.q_total)
    (hSB : vs.st.inner.signBudget ≤ _root_.Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.activeSigBudget S b)
    (hInv : SigVMInv S mOn mOff maxB vs) :
    FValNatOnly (sigBInit b n) (sigVMStateToFVal vs) ∧
    vs.roTree.height ≤ sigHMax b ∧
    vs.roTree.height ≤ sigBInit b n ∧
    vs.roTree.AllKV (fun _ val => FValNatOnly (sigBInit b n) val) := by
  let B0 := sigBInit b n
  have hB32 : 2 ^ 32 ≤ B0 :=
    Nat.le_trans (by decide : 2 ^ 32 ≤ 2 ^ 33) (Nat.le_max_left _ _)
  have hB1 : 1 ≤ B0 := Nat.le_trans (by decide : 1 ≤ 2 ^ 32) hB32
  have h2Q : 2 * b.q_total + 1 ≤ B0 :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hQLe : b.q_total ≤ B0 :=
    Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left b.q_total (by decide)) (Nat.le_succ _)) h2Q
  have hSumLe : mOff + mOn ≤ 2 * b.q_total := by
    have h1 := Nat.add_le_add (Nat.le_trans hOff (Nat.min_le_right _ _))
      (Nat.le_trans hOn (Nat.min_le_right _ _))
    rwa [← Nat.two_mul] at h1
  have hFgCtrLe : vs.fgCtr ≤ B0 :=
    Nat.le_trans hInv.fgCtr_le (Nat.le_trans hSumLe (Nat.le_trans (Nat.le_succ _) h2Q))
  have hRoH : vs.roTree.height ≤ sigHMax b :=
    Nat.le_trans hInv.roHeight_le
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2
        (by rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
            exact Nat.log_mono_right (Nat.add_le_add_right (Nat.add_le_add hOff hOn) 1))) 1)
  have hRoHB : vs.roTree.height ≤ B0 := Nat.le_trans hRoH (sigHMax_le_sigBInit b n)
  have hRoKV : vs.roTree.AllKV (fun _ val => FValNatOnly B0 val) :=
    avlTree_allKV_mono (fun _ val h => by
      rcases h with ⟨ctr, dk, rfl, hCtr, _, _, _⟩
      exact ⟨Nat.le_trans hCtr hFgCtrLe, ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩, trivial⟩) hInv.roVal_le
  refine ⟨?_, hRoH, hRoHB, hRoKV⟩
  have hMap : ∀ {α : Type} {f : α → FVal} {xs : List α},
      (∀ x ∈ xs, FValNatOnly B0 (f x)) → StaticSafety.FValNatOnlyList B0 (xs.map f) := fun h => by
    rw [fvalNatOnlyList_iff]; intro v hv; rw [List.mem_map] at hv; rcases hv with ⟨x, hx, rfl⟩; exact h x hx
  have hLt32 : ∀ {x k : Nat}, x < k → k ≤ 2 ^ 32 → x ≤ B0 := fun h1 h2 => Nat.le_trans (Nat.le_trans (Nat.le_of_lt h1) h2) hB32
  dsimp only [sigVMStateToFVal, FValNatOnly, StaticSafety.FValNatOnlyList]
  refine ⟨trivial,
    hMap fun e he => ⟨hLt32 (hInv.prin_lt e he) hS.1, trivial, trivial, trivial, trivial⟩,
    hMap fun e he => let hlt := hInv.spk_lt e he; ⟨hLt32 hlt.1 hS.1, hLt32 hlt.2 hS.2.1, trivial, trivial, trivial, trivial, trivial⟩,
    hMap fun e he => let hlt := hInv.opk_lt e he; ⟨hLt32 hlt.1 hS.1, hLt32 hlt.2.1 hS.2.1, hLt32 hlt.2.2 hS.2.2.1, trivial, trivial, trivial, trivial⟩,
    hMap fun s _ => ⟨fvalNatOnly_sessionId hS hB32 s.sid, trivial, trivial,
      by cases s.peerOpkPk? <;> first | exact ⟨Nat.zero_le B0, trivial⟩ | exact ⟨hB1, trivial⟩,
      trivial, trivial, trivial, trivial, trivial, ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩,
      ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩, trivial, trivial, trivial⟩,
    hMap fun r _ => ⟨fvalNatOnly_sessionId hS hB32 r.sid, trivial, trivial,
      by cases r.opkPk? <;> first | exact ⟨Nat.zero_le B0, trivial⟩ | exact ⟨hB1, trivial⟩,
      trivial, trivial, trivial, trivial, trivial, ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩,
      ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩, trivial, trivial, trivial⟩,
    hMap fun t ht => let hlt := hInv.usedOpk_lt t ht; ⟨hLt32 hlt.1 hS.1, hLt32 hlt.2.1 hS.2.1, hLt32 hlt.2.2 hS.2.2.1, trivial⟩,
    hMap fun t ht => let hlt := hInv.usedNoOpk_lt t ht; ⟨hLt32 hlt.1 hS.1, hLt32 hlt.2.1 hS.2.1, hLt32 hlt.2.2 hS.2.2.2.1, trivial⟩,
    hMap fun t ht => ⟨hLt32 (hInv.seenKyber_lt t ht).1 hS.1, Nat.le_trans (Nat.le_of_lt t.2.1.toBitVec.isLt) hB32,
      Nat.le_trans (Nat.le_of_lt t.2.2.1.toBitVec.isLt) hB32, trivial, trivial⟩,
    avlTree_toFVal_natOnly hB1 hInv.shadow.roTree_wf hRoHB hRoKV,
    hMap fun _ _ => trivial,
    hMap fun _ _ => ⟨trivial, trivial, trivial⟩,
    hMap fun e _ => fvalNatOnly_fgPatchEntry hB1 e,
    hMap fun p hp => ⟨Nat.le_trans (Nat.le_of_lt (hInv.shadow.listRel.fgSess_ts_lt p hp)) hFgCtrLe, fvalNatOnly_fgPatchEntry hB1 p.2, trivial⟩,
    hFgCtrLe,
    Nat.le_trans hInv.prin_len_on (Nat.le_trans hOn (Nat.le_trans (Nat.min_le_right _ _) hQLe)),
    by cases hRP : vs.st.resolvedPrin? with | none => exact ⟨Nat.zero_le B0, trivial⟩ | some u => exact ⟨hB1, hLt32 (hInv.resolved_lt u hRP) hS.1⟩,
    trivial,
    Nat.le_trans hSB (Nat.le_trans (SigProg.activeSigBudget_le_qTotal S b) hQLe),
    by cases vs.st.inner.forgery with | none => exact ⟨Nat.zero_le B0, trivial⟩ | some _ => exact ⟨hB1, trivial, trivial, trivial⟩,
    trivial⟩

private theorem fvalVmState_refresh {S : Setup} {b : QueryBudget} {n mOn mOff maxB B' H' : Nat}
    {vs : SigVMState S} (hS : SetupFits32 S)
    (hOn : mOn ≤ min b.q_on b.q_total) (hOff : mOff ≤ min b.q_ro b.q_total)
    (hSB : vs.st.inner.signBudget ≤ _root_.Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.activeSigBudget S b)
    (hInv : SigVMInv S mOn mOff maxB vs)
    (hVm : FValVmState 20 (fun i => i == 9) B' (shcrMaxB n) H' (sigVMStateToFVal vs)) :
    FValVmState 20 (fun i => i == 9) (sigBInit b n) (shcrMaxB n) (sigHMax b) (sigVMStateToFVal vs) := by
  rcases fvalNatOnly_sigVMStateToFVal (n := n) hS hOn hOff hSB hInv with ⟨hNat, hRoH, hRoHB, hRoKV⟩
  refine fvalVmState_of_natOnly hVm hNat fun fs hEq j t hj hAt => ?_
  have hj9 : j = 9 := beq_iff_eq.mp hj
  subst hj9
  have hFs : fs =
      [ .bool vs.st.inner.fg.base.secb,
        .list (vs.st.inner.fg.base.principals.map fun e => ShcrEvalBase.prinEntryToFVal e.1 e.2),
        .list (vs.st.inner.fg.base.spkBundles.map fun e => ShcrEvalBase.spkEntryToFVal e.1 e.2),
        .list (vs.st.inner.fg.base.opkEntries.map fun e => ShcrEvalBase.opkEntryToFVal e.1 e.2),
        .list (vs.st.inner.fg.base.sessions.map ShcrEvalBase.initSessToFVal),
        .list (vs.st.inner.fg.base.respSessions.map ShcrEvalBase.respSessToFVal),
        .list (vs.st.inner.fg.base.usedRecvOPK.map ShcrEvalBase.tripleToFVal),
        .list (vs.st.inner.fg.base.usedRecvNoOPK.map ShcrEvalBase.tripleToFVal),
        .list (vs.st.inner.fg.base.seenKyberBaseKeys.map ShcrEvalBase.seenKyberToFVal),
        vs.roTree.toFVal,
        .list (vs.st.inner.fg.advKeyPows.map fun p => .bytes p.2),
        .list (vs.st.inner.fg.advKeyPows.map advKeyPowToFVal),
        .list (vs.st.inner.fg.fgL.map fgPatchEntryToFVal),
        .list (vs.fgSess.map fgSessEntryToFVal),
        .nat vs.fgCtr,
        .nat vs.st.inner.fg.base.principals.length,
        optToFVal FVal.nat vs.st.resolvedPrin?,
        .bytes vs.st.inner.targetPk,
        .nat vs.st.inner.signBudget,
        optToFVal bytesPairToFVal vs.st.inner.forgery ] :=
    (FVal.tuple.inj hEq).symm
  rw [hFs] at hAt
  have hTEq : vs.roTree.toFVal = t.toFVal := Option.some.inj hAt
  have htEq : vs.roTree = t := StaticSafety.avlTree_toFVal_inj hTEq
  subst htEq
  exact ⟨hRoH, hRoHB, hRoKV⟩

private def sigStInv (targetOrd : Nat) (S : Setup) (b : QueryBudget) (n : Nat)
    (s : SigWSt S) (stVal : FVal) : Prop :=
  let (vs, mOn, mOff) := s
  stVal = .tuple [sigVMStateToFVal vs, .tuple [.nat mOn, .nat mOff]] ∧
  mOn ≤ min b.q_on b.q_total ∧
  mOff ≤ min b.q_ro b.q_total ∧
  vs.st.inner.targetParty = effTargetOrd targetOrd b ∧
  vs.st.inner.signBudget ≤ _root_.Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.activeSigBudget S b ∧
  SigVMInv S mOn mOff (max (2 ^ 17) (n / 9)) vs ∧
  SigRespUsedInv vs ∧
  FValVmState 20 (fun i => i == 9) (sigBInit b n) (shcrMaxB n) (sigHMax b) (sigVMStateToFVal vs)

private theorem sigStInv_valRegOk {targetOrd n : Nat} {S : Setup} {b : QueryBudget}
    {s : SigWSt S} {stVal : FVal} (hSt : sigStInv targetOrd S b n s stVal) :
    ValRegOk sigStaticCfg (sigBInit b n) (shcrMaxB n) (sigHMax b) (AReg.ofKind .pairVmSmall) stVal := by
  rcases s with ⟨vs, mOn, mOff⟩
  rcases hSt with ⟨hEq, hOn, hOff, _, _, _, _, hVm⟩
  have hQLe : b.q_total ≤ sigBInit b n :=
    Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left b.q_total (by decide)) (Nat.le_succ _))
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  exact valRegOk_ofKind ⟨sigVMStateToFVal vs, .tuple [.nat mOn, .nat mOff], hEq, hVm,
    Nat.le_trans hOn (Nat.le_trans (Nat.min_le_right _ _) hQLe),
    Nat.le_trans hOff (Nat.le_trans (Nat.min_le_right _ _) hQLe), trivial⟩

private theorem simulateQ_restrictAnsAt_sigInitSpec (targetOrd : Nat) (S : Setup) (b : QueryBudget) (pk : Bytes) :
    simulateQ (restrictAnsAt (spec := SigDdhW) sigDdhAnsBudget)
      (sigInitSpec (W := SigDdhW) targetOrd S b pk) =
    sigInitSpec (W := specAnsAt SigDdhW sigDdhAnsBudget) targetOrd S b pk := by
  unfold sigInitSpec ShcrEvalBase.sampleBoolVM
  rw [simulateQ_bind, simulateQ_map, simulateQ_restrictAnsAt_sampleBytes 1]
  simp only [simulateQ_pure]

private theorem eval_sigWInitFn {w n targetOrd fuel : Nat} {S : Setup} {b : QueryBudget}
    (hw : 64 ≤ w) (hS : SetupFits32 S) (hQ : Fits w (b.q_total + 1))
    (hStepFit : sigBInit b n + 2 * (sigWOnCost b (n + 2 ^ 18)).steps + 6 < 2 ^ w)
    (hFuel : 1 ≤ fuel)
    (pk : Bytes) (hPk : (BitCodec.encode pk).length ≤ ramWireMin) :
    EvalOk (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
      (sigWitnessProg targetOrd S b) fuel sigWInitFn.body (mkCalleeEnv [.bytes pk])
      (simulateQ (restrictAnsAt (spec := SigDdhW) sigDdhAnsBudget) (sigWInit targetOrd S b pk))
      (fun s e' c => costLe c sigWInitCost ∧ sigStInv targetOrd S b n s (e' 0)) := by
  have hPkLen : pk.length ≤ shcrMaxB n :=
    Nat.le_trans (bytes_len_div9_of_encode_le hPk)
      (Nat.le_trans (by decide : ramWireMin / 9 ≤ 16384) (Nat.le_max_left _ _))
  have hPkMaxB : pk.length ≤ max (2 ^ 17) (n / 9) :=
    Nat.le_trans (bytes_len_div9_of_encode_le hPk)
      (Nat.le_trans (by decide : ramWireMin / 9 ≤ 2 ^ 17) (Nat.le_max_left _ _))
  have hAtInit : (sigWitnessProg targetOrd S b)[idSigInit]? = some (sigInitFn (_root_.Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.activeSigBudget S b)) := by
    rw [sigWitnessProg_get_lt _ _ _ (by decide), sigFProg_get_init]
  have hEvInit0 := eval_sigInitFn (oracleSem := restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
    targetOrd S b pk (fuel - 1)
  have hPreInit : evalFStmt (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
      (sigWitnessProg targetOrd S b) (fuel - 1)
      (sigInitFn (_root_.Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.activeSigBudget S b)).body
      (mkCalleeEnv [.bytes pk]) =
      evalFStmt (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
        (sigFProg targetOrd S b) (fuel - 1)
        (sigInitFn (_root_.Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.activeSigBudget S b)).body
        (mkCalleeEnv [.bytes pk]) :=
    evalFStmt_sigWitnessProg_prefix _ targetOrd S b (fuel - 1) _ _ (rfl)
  have hEvInit := evalOk_of_prog_eq hPreInit hEvInit0
  -- Strengthen with StaticSafety.evalOk_ret_typed on fn 77 (`idSigInit`)
  have hProg := sigProgStaticOk (w := w) (n := n) (targetOrd := targetOrd) (S := S) (b := b) hw hQ
  have hFn77 : idSigInit < Array.size (sigWitnessProg targetOrd S b) := by
    rw [sigWitnessProg_size]; decide
  have hBody77 : (sigWitnessProg targetOrd S b)[idSigInit].body =
      (sigInitFn (_root_.Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.activeSigBudget S b)).body := by
    have h1 : (sigWitnessProg targetOrd S b)[idSigInit]? = some (sigWitnessProg targetOrd S b)[idSigInit] :=
      Array.getElem?_eq_getElem hFn77
    rw [hAtInit] at h1; exact congrArg FFunc.body (Option.some.inj h1).symm
  have hAr77 : ([FVal.bytes pk]).length = (sigWitnessProg targetOrd S b)[idSigInit].arity := by
    have h1 : (sigWitnessProg targetOrd S b)[idSigInit]? = some (sigWitnessProg targetOrd S b)[idSigInit] :=
      Array.getElem?_eq_getElem hFn77
    rw [hAtInit] at h1; rw [← (Option.some.inj h1)]; rfl
  have hFitInit : sigBInit b n + sigStaticCfg.stepInc * 36 + 6 < 2 ^ w := by
    have h36 : 36 ≤ (sigWOnCost b (n + 2 ^ 18)).steps :=
      Nat.le_trans (by decide : 36 ≤ 820000) (Nat.le_add_left _ _)
    exact Nat.lt_of_le_of_lt
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 2 h36) _) 6) hStepFit
  have hEvInitTyped := evalOk_ret_typed hProg hFn77 (by decide) hAr77
    (fun i hi => by
      match i with
      | 0 => exact valRegOk_defSmall hPkLen
      | k + 1 => exact absurd hi (by simp))
    (callDepth := sigCallDepth b) (H := sigHMax b)
    (by
      have hRo77 : sigStaticCfg.effFnRoBudget idSigInit = 0 := rfl
      have hDep77 : sigStaticCfg.effFnStaticDepth idSigInit = 0 := rfl
      dsimp only [needCallDepth, sigCallDepth]
      rw [hRo77, hDep77]
      exact Nat.zero_le _)
    hFitInit (by rw [hBody77]; exact hEvInit) (by intro _ _ _ hP; exact hP.2.2.2.2.2.2.2.1)
  rw [hBody77] at hEvInitTyped
  -- Now evaluate `sigWInitFn.body`
  have hFuelEq : fuel = (fuel - 1) + 1 := (Nat.sub_add_cancel hFuel).symm
  have hSimInit : simulateQ (restrictAnsAt (spec := SigDdhW) sigDdhAnsBudget) (sigWInit targetOrd S b pk) =
      (fun vs => (vs, 0, 0)) <$> sigInitSpec (W := specAnsAt SigDdhW sigDdhAnsBudget) targetOrd S b pk := by
    unfold sigWInit
    rw [simulateQ_bind, simulateQ_restrictAnsAt_sigInitSpec]
    simp only [simulateQ_pure, map_eq_bind_pure_comp, Function.comp_def]
  rw [hSimInit]
  rcases hEvInitTyped with ⟨m0, hComp0, hPost0, hEval0⟩
  let sufStmt : FStmt := Lib.Crypto.seqList [.constNat 2 0, .constNat 3 0, .mkTuple 4 [2, 3], .mkTuple 0 [1, 4]]
  have hSuf : ∀ (e : FEnv) (v1 : FVal), e 1 = v1 →
      evalPureStmt sufStmt e =
      some (Function.update (Function.update (Function.update (Function.update e 2 (.nat 0)) 3 (.nat 0))
        4 (.tuple [.nat 0, .nat 0])) 0 (.tuple [v1, .tuple [.nat 0, .nat 0]]),
        { steps := 8, heap := 12 }) := fun e v1 he1 => by
    simp only [sufStmt, Lib.Crypto.seqList, evalPureStmt, evalPureAtom, List.map,
      Function.update_self, Function.update_of_ne (by decide : (2 : FVar) ≠ 3),
      Function.update_of_ne (by decide : (1 : FVar) ≠ 4), Function.update_of_ne (by decide : (1 : FVar) ≠ 3),
      Function.update_of_ne (by decide : (1 : FVar) ≠ 2), he1]; rfl
  let g : SigVMState S × FEnv × FCost → SigWSt S × FEnv × FCost := fun t =>
    ((t.1, 0, 0),
     Function.update (Function.update (Function.update (Function.update
       (Function.update (mkCalleeEnv [.bytes pk]) 1 (t.2.1 0)) 2 (.nat 0)) 3 (.nat 0))
       4 (.tuple [.nat 0, .nat 0])) 0 (.tuple [t.2.1 0, .tuple [.nat 0, .nat 0]]),
     ({ steps := 3 } + t.2.2) + { steps := 8, heap := 12 })
  refine ⟨g <$> m0, ?_, ?_, ?_⟩
  · rw [← hComp0, freeM_map_map, freeM_map_map]
  · intro u hu
    rw [Pqxdh.Common.BudgetDom.mem_support_map_iff'] at hu
    rcases hu with ⟨⟨vs, e1, c1⟩, hMem, rfl⟩
    rcases hPost0 _ hMem with ⟨⟨hRet, hTP, hSB, hInvF, _, hq0, hbk0, hst, hhp⟩, hVR⟩
    dsimp only at hRet hTP hSB hInvF hq0 hbk0 hst hhp
    have hInv0 : SigVMInv S 0 0 (max (2 ^ 17) (n / 9)) vs := hInvF hPkMaxB
    have hRU0 : SigRespUsedInv vs :=
      sigInitSpec_respUsedInv (S := S) targetOrd b pk vs (by
        rw [← hComp0, Pqxdh.Common.BudgetDom.mem_support_map_iff']
        exact ⟨(vs, e1, c1), hMem, rfl⟩)
    have hVm' : FValVmState 20 (fun i => i == 9) (sigBInit b n + sigStaticCfg.stepInc * c1.steps)
        (shcrMaxB n) (sigHMax b) (sigVMStateToFVal vs) := by
      rw [← hRet]; exact hVR.1
    have hVm0 : FValVmState 20 (fun i => i == 9) (sigBInit b n) (shcrMaxB n) (sigHMax b)
        (sigVMStateToFVal vs) :=
      fvalVmState_refresh hS (Nat.zero_le _) (Nat.zero_le _) (Nat.le_of_eq hSB) hInv0 hVm'
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · show 3 + c1.steps + 8 ≤ 60
        calc 3 + c1.steps + 8 ≤ 3 + 36 + 8 := Nat.add_le_add_right (Nat.add_le_add_left hst 3) 8
          _ ≤ 60 := by decide
      · show 0 + c1.bulk + 0 ≤ 0
        rw [Nat.zero_add, Nat.add_zero]; exact Nat.le_of_eq hbk0
      · show 0 + c1.q + 0 ≤ 0
        rw [Nat.zero_add, Nat.add_zero]; exact Nat.le_of_eq hq0
      · show 0 + c1.heap + 12 ≤ 80
        calc 0 + c1.heap + 12 ≤ 0 + 46 + 12 := Nat.add_le_add_right (Nat.add_le_add_left hhp 0) 12
          _ ≤ 80 := by decide
    · refine ⟨by dsimp only [g]; rw [Function.update_self, hRet], Nat.zero_le _, Nat.zero_le _,
        hTP, Nat.le_of_eq hSB, hInv0, hRU0, hVm0⟩
  · have hBodyW : sigWInitFn.body = .seq (.call 1 idSigInit [0]) sufStmt := rfl
    rw [hBodyW, Syntax.evalFStmt_seq, hFuelEq,
      Syntax.evalFStmt_call _ _ _ _ _ _ _ hAtInit rfl]
    have hArgs0 : [0].map (mkCalleeEnv [.bytes pk]) = [.bytes pk] := rfl
    rw [hArgs0, hEval0]
    simp only [Syntax.fOptMap, Syntax.fOptBind, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_def]
    refine ShcrEvalBase.bind_congr_support fun t _ => ?_
    rw [evalFStmt_eq_evalPureStmt _ _ _ _ _ rfl,
      hSuf (Function.update (mkCalleeEnv [.bytes pk]) 1 (t.2.1 0)) (t.2.1 0) (Function.update_self _ _ _)]
    simp only [pure_bind]
    rfl

private theorem eval_sigWFinishFn {n targetOrd fuel : Nat} {S : Setup} {b : QueryBudget}
    (hFuel : 1 ≤ fuel) (s : SigWSt S) (stVal : FVal) (aOut : Bool)
    (hSt : sigStInv targetOrd S b n s stVal) :
    EvalOk (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
      (sigWitnessProg targetOrd S b) fuel sigWFinishFn.body (mkCalleeEnv [stVal, .bool aOut])
      (simulateQ (restrictAnsAt (spec := SigDdhW) sigDdhAnsBudget) (sigWFinish s aOut))
      (fun out e' c =>
        costLe c sigWFinishCost ∧
        WireCodec.encode sigOutSchema (e' 0) = some (BitCodec.encode out) ∧
        (BitCodec.encode out).length ≤ sigOutMaxBits n) := by
  rcases s with ⟨vs, mOn, mOff⟩
  rcases hSt with ⟨hStEq, _, _, _, _, _, _, hVm⟩
  have hAtFin : (sigWitnessProg targetOrd S b)[idSigFinish]? = some sigFinishFn := by
    rw [sigWitnessProg_get_lt _ _ _ (by decide), sigFProg_get_finish]
  have hEvFin0 := eval_sigFinishFn (oracleSem := restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
    targetOrd b vs aOut (fuel - 1)
  have hPreFin : evalFStmt (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
      (sigWitnessProg targetOrd S b) (fuel - 1) sigFinishFn.body
      (mkCalleeEnv [sigVMStateToFVal vs, .bool aOut]) =
      evalFStmt (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
        (sigFProg targetOrd S b) (fuel - 1) sigFinishFn.body
        (mkCalleeEnv [sigVMStateToFVal vs, .bool aOut]) :=
    evalFStmt_sigWitnessProg_prefix _ targetOrd S b (fuel - 1) _ _ (rfl)
  have hEvFin := evalOk_of_prog_eq hPreFin hEvFin0
  have hOutLen : (BitCodec.encode (vs.st.inner.forgery.getD ([], []))).length ≤ sigOutMaxBits n := by
    rcases hVm with ⟨fs, hEq, hLen20, hFields⟩
    have hF19 : FValBytesLe (shcrMaxB n) (optToFVal bytesPairToFVal vs.st.inner.forgery) := by
      unfold sigVMStateToFVal at hEq; cases hEq
      exact fvalStateFields_bytesLe (i := 19) hFields (by rw [hLen20]; decide) (by decide)
    have hPair : (vs.st.inner.forgery.getD ([], [])).1.length ≤ shcrMaxB n ∧
        (vs.st.inner.forgery.getD ([], [])).2.length ≤ shcrMaxB n := by
      cases hFg : vs.st.inner.forgery with
      | none => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      | some p => rw [hFg] at hF19; exact ⟨hF19.1, hF19.2.1⟩
    rw [show (BitCodec.encode (vs.st.inner.forgery.getD ([], []))).length =
        (BitCodec.encode (vs.st.inner.forgery.getD ([], [])).1).length +
        (BitCodec.encode (vs.st.inner.forgery.getD ([], [])).2).length by simp [BitCodec.encode, List.length_append]]
    calc _ ≤ (9 * (vs.st.inner.forgery.getD ([], [])).1.length + 1) + (9 * (vs.st.inner.forgery.getD ([], [])).2.length + 1) :=
          Nat.add_le_add (encode_bytes_len_le _) (encode_bytes_len_le _)
      _ ≤ (9 * shcrMaxB n + 1) + (9 * shcrMaxB n + 1) :=
          Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 9 hPair.1) 1) (Nat.add_le_add_right (Nat.mul_le_mul_left 9 hPair.2) 1)
      _ ≤ 18 * shcrMaxB n + 64 := by
          generalize shcrMaxB n = M
          rw [show (9 * M + 1) + (9 * M + 1) = 18 * M + 2 by rw [show 18 * M = 9 * M + 9 * M by rw [← Nat.add_mul], show (2 : Nat) = 1 + 1 from rfl]; ac_rfl]
          exact Nat.add_le_add_left (by decide) _
  have hSimFin : simulateQ (restrictAnsAt (spec := SigDdhW) sigDdhAnsBudget) (sigWFinish (vs, mOn, mOff) aOut) =
      sigFinishSpec (W := specAnsAt SigDdhW sigDdhAnsBudget) vs aOut := by
    unfold sigWFinish sigFinishSpec; simp only [simulateQ_pure]
  rw [hSimFin]
  rcases hEvFin with ⟨m0, hComp0, hPost0, hEval0⟩
  have hFuelEq : fuel = (fuel - 1) + 1 := (Nat.sub_add_cancel hFuel).symm
  let g : (Bytes × Bytes) × FEnv × FCost → (Bytes × Bytes) × FEnv × FCost := fun t =>
    (t.1, Function.update (Function.update (mkCalleeEnv [stVal, .bool aOut]) 2 (sigVMStateToFVal vs)) 0 (t.2.1 0),
     { steps := 1 } + ({ steps := 4 } + t.2.2))
  refine ⟨g <$> m0, ?_, ?_, ?_⟩
  · rw [freeM_map_map]; exact hComp0
  · intro u hu
    rw [Pqxdh.Common.BudgetDom.mem_support_map_iff'] at hu
    rcases hu with ⟨⟨out, e1, c1⟩, hMem, rfl⟩
    rcases hPost0 _ hMem with ⟨hRet, hq0, hbk0, hst, hhp⟩
    dsimp only at hRet hq0 hbk0 hst hhp
    have hOutEq : out = vs.st.inner.forgery.getD ([], []) := by
      have hm : out ∈ support (sigFinishSpec (W := specAnsAt SigDdhW sigDdhAnsBudget) vs aOut) := by
        rw [← hComp0, Pqxdh.Common.BudgetDom.mem_support_map_iff']
        exact ⟨(out, e1, c1), hMem, rfl⟩
      unfold sigFinishSpec at hm; simpa using hm
    refine ⟨?_, ?_, hOutEq ▸ hOutLen⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · show 1 + (4 + c1.steps) ≤ 30
        calc 1 + (4 + c1.steps) ≤ 1 + (4 + 12) := Nat.add_le_add_left (Nat.add_le_add_left hst 4) 1
          _ ≤ 30 := by decide
      · show 0 + (0 + c1.bulk) ≤ 0
        rw [Nat.zero_add, Nat.zero_add]; exact Nat.le_of_eq hbk0
      · show 0 + (0 + c1.q) ≤ 0
        rw [Nat.zero_add, Nat.zero_add]; exact Nat.le_of_eq hq0
      · show 0 + (0 + c1.heap) ≤ 40
        calc 0 + (0 + c1.heap) ≤ 0 + (0 + 16) := Nat.add_le_add_left (Nat.add_le_add_left hhp 0) 0
          _ ≤ 40 := by decide
    · dsimp only [g]; rw [Function.update_self, hRet]; exact encode_sigOut_eq out
  · have hBodyW : sigWFinishFn.body = .seq (.getField 2 0 0) (.call 0 idSigFinish [2, 1]) := rfl
    rw [hBodyW, Syntax.evalFStmt_seq, evalFStmt_eq_evalPureStmt _ _ _ _ _ rfl]
    have hGet : evalPureStmt (.getField 2 0 0) (mkCalleeEnv [stVal, .bool aOut]) =
        some (Function.update (mkCalleeEnv [stVal, .bool aOut]) 2 (sigVMStateToFVal vs), { steps := 1 }) := by
      dsimp only [evalPureStmt, evalPureAtom, mkCalleeEnv]
      rw [hStEq]; rfl
    rw [hGet]; simp only [Syntax.fOptBind, pure_bind]
    rw [hFuelEq, Syntax.evalFStmt_call _ _ _ _ _ _ _ hAtFin rfl]
    have hArgsEq : [2, 1].map (Function.update (mkCalleeEnv [stVal, .bool aOut]) 2 (sigVMStateToFVal vs)) =
        [sigVMStateToFVal vs, .bool aOut] := by
      simp [Function.update_self, mkCalleeEnv]
    rw [hArgsEq, hEval0]
    simp only [Syntax.fOptMap, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    rfl

/-! ### 5b. `simulateQ (restrictAnsAt sigDdhAnsBudget)` on `sigHandleSpec`, `eval_sigWHandleFn`, and `sigDriver1Spec` -/

private abbrev rAnsSig := restrictAnsAt (spec := SigDdhW) sigDdhAnsBudget

private theorem valRegOk_queryArgReg {S : Setup} {b : QueryBudget} {n : Nat}
    (hS : SetupFits32 S) {gq : KeyIndQuery S} (hEnc : (BitCodec.encode gq).length ≤ n) :
    ValRegOk sigStaticCfg (sigBInit b n) (shcrMaxB n) (sigHMax b) queryArgReg (keyIndQueryToFVal gq) := by
  have hB32 : 2 ^ 32 ≤ sigBInit b n :=
    Nat.le_trans (by decide : 2 ^ 32 ≤ 2 ^ 33) (Nat.le_max_left _ _)
  have hSmDiv : FValSmall (sigBInit b n) (n / 9) (keyIndQueryToFVal gq) :=
    fvalSmall_keyIndQuery_of_encode (fvalSmallLike_fvalSmall _ _) hS hB32 (Nat.le_refl _) hEnc
  have hSmMax : FValSmall (sigBInit b n) (shcrMaxB n) (keyIndQueryToFVal gq) :=
    fvalSmall_mono (Nat.le_refl _) (Nat.le_max_right _ _) _ hSmDiv
  exact { (valRegOk_ofKind (cfg := sigStaticCfg) (B := sigBInit b n) (M := shcrMaxB n)
      (H := sigHMax b) (k := .small) hSmMax) with
    bytesTagIsBytesOk := fun _ p hp => Pqxdh.Common.BudgetDom.keyIndQuery_tag9_bytes gq p hp }

private theorem getTag_keyIndQueryToFVal {S : Setup} (gq : KeyIndQuery S) :
    ∃ t : Nat, (∃ p, keyIndQueryToFVal gq = .tagged t p) ∧ (decide (t = 9) = isRoQuery gq) := by
  cases gq <;> exact ⟨_, ⟨_, rfl⟩, rfl⟩

private theorem eval_sigWHandle_active {w n targetOrd fuel : Nat} {S : Setup} {b : QueryBudget}
    (hw : 64 ≤ w) (hnMin : ramWireMin ≤ n) (hS : SetupFits32 S) (hQ : Fits w (b.q_total + 1))
    (hStepFit : sigBInit b n + 2 * (sigWOnCost b (n + 2 ^ 18)).steps + 6 < 2 ^ w)
    {vs : SigVMState S} {mOn mOff : Nat} {stVal : FVal} {gq : KeyIndQuery S}
    (hSt : sigStInv targetOrd S b n (vs, mOn, mOff) stVal)
    (hEnc : (BitCodec.encode gq).length ≤ n)
    (hActive : if isRoQuery gq then mOff < min b.q_ro b.q_total else mOn < min b.q_on b.q_total)
    (hFuel : max (min b.q_ro b.q_total + min b.q_on b.q_total + 7)
      (2 * Nat.log2 (min b.q_ro b.q_total + min b.q_on b.q_total + 1) + 6) ≤ fuel)
    (env : FEnv)
    (he1 : env 1 = keyIndQueryToFVal gq) (he2 : env 2 = sigVMStateToFVal vs)
    (he4 : env 4 = .nat mOn) (he5 : env 5 = .nat mOff)
    (incVar : FVar) (hInc : incVar = if isRoQuery gq then 5 else 4) :
    let mOn' := if isRoQuery gq then mOn else mOn + 1
    let mOff' := if isRoQuery gq then mOff + 1 else mOff
    let body := Lib.Crypto.seqList
      [ .call 9 idSigHandle [2, 1],
        .getField 2 9 0,
        .getField 10 9 1,
        .call 10 idSigGuardResp [10],
        .constNat 7 1,
        .natOp incVar .add incVar 7,
        .mkTuple 3 [4, 5],
        .mkTuple 2 [2, 3],
        .mkTuple 0 [2, 10] ]
    EvalOk (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
      (sigWitnessProg targetOrd S b) fuel body env
      (simulateQ rAnsSig (sigHandleSpec primSigDdhOp sigSignOp ddhOp (effTargetOrd targetOrd b) vs gq) >>=
        fun p => pure (guardResp p.2, (p.1, mOn', mOff')))
      (fun res e' c =>
        c.steps + 11 ≤ (sigWHandleCost b (n + 2 ^ 18) gq).steps ∧
        c.bulk ≤ (sigWHandleCost b (n + 2 ^ 18) gq).bulk ∧
        c.q ≤ (sigWHandleCost b (n + 2 ^ 18) gq).q ∧
        c.heap + 10 ≤ (sigWHandleCost b (n + 2 ^ 18) gq).heap ∧
        ∃ stVal' aVal aBits,
          e' 0 = .tuple [stVal', aVal] ∧
          sigStInv targetOrd S b n res.2 stVal' ∧
          ShortAnsAt (keyIndSpec S) (fun _ => n) gq res.1 ∧
          WireCodec.encode keyIndRespSchema aVal = some aBits ∧
          BitCodec.encode gq ++ aBits = BitCodec.encode (⟨gq, res.1⟩ : Σ q' : (keyIndSpec S).Domain, (keyIndSpec S).Range q') ∧
          (BitCodec.encode gq).length + aBits.length ≤ n + shcrRespMaxBits) := by
  intro mOn' mOff' body
  rcases hSt with ⟨_, hOnLe, hOffLe, hTP, hSB, hInv, hRU, hVm⟩
  have hVRQ := valRegOk_queryArgReg (b := b) hS hEnc
  have hMOn' : mOn' ≤ min b.q_on b.q_total := by
    dsimp only [mOn']
    cases hRo : isRoQuery gq
    · rw [hRo] at hActive; exact hActive
    · exact hOnLe
  have hMOff' : mOff' ≤ min b.q_ro b.q_total := by
    dsimp only [mOff']
    cases hRo : isRoQuery gq
    · exact hOffLe
    · rw [hRo] at hActive; exact hActive
  have hFuelPos : 1 ≤ fuel :=
    Nat.le_trans (by decide : 1 ≤ 7) (Nat.le_trans (Nat.le_add_left 7 _) (Nat.le_trans (Nat.le_max_left _ _) hFuel))
  have hFuelEq : fuel = (fuel - 1) + 1 := (Nat.sub_add_cancel hFuelPos).symm
  have hFuelSub : max (mOff + mOn + 6) (2 * Nat.log2 (mOff + mOn + 1) + 5) ≤ fuel - 1 := by
    have hSum : mOff + mOn ≤ min b.q_ro b.q_total + min b.q_on b.q_total :=
      Nat.add_le_add hOffLe hOnLe
    have hA : mOff + mOn + 6 + 1 ≤ fuel :=
      Nat.le_trans (Nat.add_le_add_right hSum 7) (Nat.le_trans (Nat.le_max_left _ _) hFuel)
    have hLog : Nat.log2 (mOff + mOn + 1) ≤ Nat.log2 (min b.q_ro b.q_total + min b.q_on b.q_total + 1) := by
      rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
      exact Nat.log_mono_right (Nat.add_le_add_right hSum 1)
    have hB : 2 * Nat.log2 (mOff + mOn + 1) + 5 + 1 ≤ fuel :=
      Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hLog) 6)
        (Nat.le_trans (Nat.le_max_right _ _) hFuel)
    exact Nat.max_le.mpr ⟨Nat.le_sub_of_add_le hA, Nat.le_sub_of_add_le hB⟩
  have hAt78 : (sigWitnessProg targetOrd S b)[idSigHandle]? = some sigHandleFn := by
    rw [sigWitnessProg_get_lt _ _ _ (by decide), sigFProg_get_handle]
  have hAt80 : (sigWitnessProg targetOrd S b)[idSigGuardResp]? = some ShcrWitnessProg.guardRespFn :=
    sigWitnessProg_get_guardResp targetOrd S b
  have hEv78 := eval_sigHandleFn_tiered (targetOrd := targetOrd) (b := b) hS hOnLe hOffLe hFuelSub vs hInv hRU hVm gq hEnc
  have hProg := sigProgStaticOk (w := w) (n := n) (targetOrd := targetOrd) (S := S) (b := b) hw hQ
  have hFn78 : idSigHandle < Array.size (sigWitnessProg targetOrd S b) := by
    rw [sigWitnessProg_size]; decide
  have hBody78 : (sigWitnessProg targetOrd S b)[idSigHandle].body = sigHandleFn.body := by
    have h1 : (sigWitnessProg targetOrd S b)[idSigHandle]? = some (sigWitnessProg targetOrd S b)[idSigHandle] :=
      Array.getElem?_eq_getElem hFn78
    rw [hAt78] at h1; exact congrArg FFunc.body (Option.some.inj h1).symm
  have hAr78 : ([sigVMStateToFVal vs, keyIndQueryToFVal gq]).length =
      (sigWitnessProg targetOrd S b)[idSigHandle].arity := by
    have h1 : (sigWitnessProg targetOrd S b)[idSigHandle]? = some (sigWitnessProg targetOrd S b)[idSigHandle] :=
      Array.getElem?_eq_getElem hFn78
    rw [hAt78] at h1; rw [← Option.some.inj h1]; rfl
  let stepCap78 := (sigWHandleCost b (n + 2 ^ 18) gq).steps - 200
  have hFit78 : sigBInit b n + sigStaticCfg.stepInc * stepCap78 + 6 < 2 ^ w := by
    have hLe : stepCap78 ≤ (sigWOnCost b (n + 2 ^ 18)).steps := by
      dsimp only [stepCap78, sigWHandleCost]
      split
      · exact Nat.le_trans (Nat.sub_le _ _) (sigWRoCost_steps_le_sigWOnCost b _)
      · exact Nat.sub_le _ _
    exact Nat.lt_of_le_of_lt
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hLe) _) 6) hStepFit
  rw [← hBody78] at hEv78
  have hEv78Typed := evalOk_ret_typed hProg hFn78 (by decide) hAr78
    (fun i hi => by
      match i with
      | 0 =>
        have hReg0 : sigStaticCfg.effFnArgReg idSigHandle 0 = AReg.ofKind .vmState := rfl
        rw [hReg0]
        exact valRegOk_ofKind hVm
      | 1 =>
        have hReg1 : sigStaticCfg.effFnArgReg idSigHandle 1 = queryArgReg := rfl
        rw [hReg1]; exact hVRQ
      | k + 2 => exact absurd hi (by simp))
    (callDepth := sigCallDepth b) (H := sigHMax b)
    (by
      have hRo78 : sigStaticCfg.effFnRoBudget idSigHandle = 1 := rfl
      have hDep78 : sigStaticCfg.effFnStaticDepth idSigHandle = 6 := rfl
      dsimp only [needCallDepth, sigCallDepth]
      rw [hRo78, hDep78]
      simp only [Nat.sub_self, Nat.add_zero, one_ne_zero, ↓reduceIte]
      exact Nat.add_le_add_left (by decide : 6 ≤ 8) (sigHMax b))
    hFit78 hEv78
    (by
      intro r e' c hP
      have hC := hP.2.2.2.2.2
      dsimp only [stepCap78, sigWHandleCost]
      cases hRo : isRoQuery gq
      · rw [hRo] at hC; exact Nat.le_sub_of_add_le hC.1
      · rw [hRo] at hC; exact Nat.le_sub_of_add_le hC.1)
  rw [hBody78] at hEv78Typed
  rcases hEv78Typed with ⟨m0, hComp0, hPost0, hEval0⟩
  -- Deterministic post-call steps (getField, getField, call guardResp, inc, mkTuples)
  have hCall21 : [2, 1].map env = [sigVMStateToFVal vs, keyIndQueryToFVal gq] := by
    simp [he1, he2]
  have hBodyEq : body = .seq (.call 9 idSigHandle [2, 1])
      (Lib.Crypto.seqList
        [ .getField 2 9 0, .getField 10 9 1, .call 10 idSigGuardResp [10],
          .constNat 7 1, .natOp incVar .add incVar 7, .mkTuple 3 [4, 5],
          .mkTuple 2 [2, 3], .mkTuple 0 [2, 10] ]) := rfl
  let tailStmt := Lib.Crypto.seqList
    [ .getField 2 9 0, .getField 10 9 1, .call 10 idSigGuardResp [10],
      .constNat 7 1, .natOp incVar .add incVar 7, .mkTuple 3 [4, 5],
      .mkTuple 2 [2, 3], .mkTuple 0 [2, 10] ]
  have hTail : ∀ (vs' : SigVMState S) (resp : KeyIndResponse) (eBase : FEnv),
      eBase 9 = .tuple [sigVMStateToFVal vs', keyIndRespToFVal resp] →
      eBase 4 = .nat mOn → eBase 5 = .nat mOff →
      ∃ eEnd cEnd,
        evalFStmt (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
          (sigWitnessProg targetOrd S b) fuel tailStmt eBase = pure (some (eEnd, cEnd)) ∧
        eEnd 0 = .tuple [.tuple [sigVMStateToFVal vs', .tuple [.nat mOn', .nat mOff']],
          keyIndRespToFVal (guardResp resp)] ∧
        cEnd.steps ≤ 156 ∧ cEnd.bulk = 0 ∧ cEnd.q = 0 ∧ cEnd.heap ≤ 116 := by
    intro vs' resp eBase he9 h4 h5
    have hGF1 : evalPureAtom (.getField 2 9 0) eBase =
        some (Function.update eBase 2 (sigVMStateToFVal vs'), { steps := 1 }) := by
      dsimp only [evalPureAtom]; rw [he9]; rfl
    let eA := Function.update eBase 2 (sigVMStateToFVal vs')
    have hGF2 : evalPureAtom (.getField 10 9 1) eA =
        some (Function.update eA 10 (keyIndRespToFVal resp), { steps := 1 }) := by
      dsimp only [evalPureAtom, eA]
      rw [Function.update_of_ne (by decide : (9 : FVar) ≠ 2), he9]; rfl
    let eB := Function.update eA 10 (keyIndRespToFVal resp)
    rcases eval_guardRespFn (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
      (sigWitnessProg targetOrd S b) (fuel - 1) resp with ⟨eG, cG, hG0, hGSt, hGBk, hGQ, hGHp, hGEv⟩
    let eC := Function.update eB 10 (eG 0)
    have hC4 : eC 4 = .nat mOn := by
      dsimp only [eC, eB, eA]
      rw [Function.update_of_ne (by decide : (4 : FVar) ≠ 10),
          Function.update_of_ne (by decide : (4 : FVar) ≠ 10),
          Function.update_of_ne (by decide : (4 : FVar) ≠ 2), h4]
    have hC5 : eC 5 = .nat mOff := by
      dsimp only [eC, eB, eA]
      rw [Function.update_of_ne (by decide : (5 : FVar) ≠ 10),
          Function.update_of_ne (by decide : (5 : FVar) ≠ 10),
          Function.update_of_ne (by decide : (5 : FVar) ≠ 2), h5]
    have hC2 : eC 2 = sigVMStateToFVal vs' := by
      dsimp only [eC, eB, eA]
      rw [Function.update_of_ne (by decide : (2 : FVar) ≠ 10),
          Function.update_of_ne (by decide : (2 : FVar) ≠ 10), Function.update_self]
    have hC10 : eC 10 = keyIndRespToFVal (guardResp resp) := by
      dsimp only [eC]; rw [Function.update_self, hG0]
    let packStmt := Lib.Crypto.seqList
      [ .constNat 7 1, .natOp incVar .add incVar 7, .mkTuple 3 [4, 5],
        .mkTuple 2 [2, 3], .mkTuple 0 [2, 10] ]
    have hPack : ∃ eEnd, evalPureStmt packStmt eC = some (eEnd, { steps := 11, heap := 16 }) ∧
        eEnd 0 = .tuple [.tuple [sigVMStateToFVal vs', .tuple [.nat mOn', .nat mOff']],
          keyIndRespToFVal (guardResp resp)] := by
      cases hRo : isRoQuery gq
      · rw [hRo] at hInc; subst hInc
        let eEnd := Function.update (Function.update (Function.update (Function.update (Function.update eC 7 (.nat 1))
          4 (.nat (mOn + 1))) 3 (.tuple [.nat (mOn + 1), .nat mOff]))
          2 (.tuple [sigVMStateToFVal vs', .tuple [.nat (mOn + 1), .nat mOff]]))
          0 (.tuple [.tuple [sigVMStateToFVal vs', .tuple [.nat (mOn + 1), .nat mOff]], keyIndRespToFVal (guardResp resp)])
        refine ⟨eEnd, ?_, by simp only [eEnd, mOn', mOff', hRo, Bool.false_eq_true, ↓reduceIte, Function.update_self]⟩
        simp only [packStmt, Lib.Crypto.seqList, evalPureStmt, evalPureAtom, Syntax.FBinOp.eval, List.map, eEnd,
          Bool.false_eq_true, ↓reduceIte, Function.update_self, hC2, hC4, hC5, hC10,
          Function.update_of_ne (by decide : (4 : FVar) ≠ 7), Function.update_of_ne (by decide : (5 : FVar) ≠ 4),
          Function.update_of_ne (by decide : (5 : FVar) ≠ 7), Function.update_of_ne (by decide : (2 : FVar) ≠ 3),
          Function.update_of_ne (by decide : (2 : FVar) ≠ 4), Function.update_of_ne (by decide : (2 : FVar) ≠ 7),
          Function.update_of_ne (by decide : (10 : FVar) ≠ 2), Function.update_of_ne (by decide : (10 : FVar) ≠ 3),
          Function.update_of_ne (by decide : (10 : FVar) ≠ 4), Function.update_of_ne (by decide : (10 : FVar) ≠ 7)]; rfl
      · rw [hRo] at hInc; subst hInc
        let eEnd := Function.update (Function.update (Function.update (Function.update (Function.update eC 7 (.nat 1))
          5 (.nat (mOff + 1))) 3 (.tuple [.nat mOn, .nat (mOff + 1)]))
          2 (.tuple [sigVMStateToFVal vs', .tuple [.nat mOn, .nat (mOff + 1)]]))
          0 (.tuple [.tuple [sigVMStateToFVal vs', .tuple [.nat mOn, .nat (mOff + 1)]], keyIndRespToFVal (guardResp resp)])
        refine ⟨eEnd, ?_, by simp only [eEnd, mOn', mOff', hRo, ↓reduceIte, Function.update_self]⟩
        simp only [packStmt, Lib.Crypto.seqList, evalPureStmt, evalPureAtom, Syntax.FBinOp.eval, List.map, eEnd,
          ↓reduceIte, Function.update_self, hC2, hC4, hC5, hC10,
          Function.update_of_ne (by decide : (5 : FVar) ≠ 7), Function.update_of_ne (by decide : (4 : FVar) ≠ 5),
          Function.update_of_ne (by decide : (4 : FVar) ≠ 7), Function.update_of_ne (by decide : (2 : FVar) ≠ 3),
          Function.update_of_ne (by decide : (2 : FVar) ≠ 5), Function.update_of_ne (by decide : (2 : FVar) ≠ 7),
          Function.update_of_ne (by decide : (10 : FVar) ≠ 2), Function.update_of_ne (by decide : (10 : FVar) ≠ 3),
          Function.update_of_ne (by decide : (10 : FVar) ≠ 5), Function.update_of_ne (by decide : (10 : FVar) ≠ 7)]; rfl
    rcases hPack with ⟨eEnd, hPackEv, hPack0⟩
    have hPurePack : isPureSeq packStmt = true := rfl
    have hCallG : evalFStmt (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
        (sigWitnessProg targetOrd S b) fuel (.call 10 idSigGuardResp [10]) eB =
        pure (some (eC, { steps := 3 } + cG)) := by
      rw [hFuelEq, Syntax.evalFStmt_call _ _ _ _ _ _ _ hAt80 rfl]
      have hArg10 : [10].map eB = [keyIndRespToFVal resp] := by
        simp [eB, Function.update_self]
      rw [hArg10, hGEv]
      simp only [Syntax.fOptMap, List.length_singleton]; rfl
    have hTailEv : evalFStmt (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
        (sigWitnessProg targetOrd S b) fuel tailStmt eBase =
        pure (some (eEnd, { steps := 1 } + ({ steps := 1 } + (({ steps := 3 } + cG) + { steps := 11, heap := 16 })))) := by
      have hTailEq : tailStmt = .seq (.getField 2 9 0) (.seq (.getField 10 9 1) (.seq (.call 10 idSigGuardResp [10]) packStmt)) := rfl
      rw [hTailEq]
      rw [Syntax.evalFStmt_seq, evalFStmt_eq_evalPureStmt _ _ _ _ _ rfl]
      have hGF1' : evalPureStmt (.getField 2 9 0) eBase = some (eA, { steps := 1 }) := hGF1
      rw [hGF1']; simp only [Syntax.fOptBind, pure_bind]
      rw [Syntax.evalFStmt_seq, evalFStmt_eq_evalPureStmt _ _ _ _ _ rfl]
      have hGF2' : evalPureStmt (.getField 10 9 1) eA = some (eB, { steps := 1 }) := hGF2
      rw [hGF2']; simp only [Syntax.fOptBind, pure_bind]
      rw [Syntax.evalFStmt_seq, hCallG]; simp only [Syntax.fOptBind, pure_bind]
      rw [evalFStmt_eq_evalPureStmt _ _ _ _ _ hPurePack, hPackEv]
      rfl
    refine ⟨eEnd, { steps := 1 } + ({ steps := 1 } + (({ steps := 3 } + cG) + { steps := 11, heap := 16 })),
      hTailEv, hPack0, ?_, ?_, ?_, ?_⟩
    · show 1 + (1 + (3 + cG.steps + 11)) ≤ 156
      calc 1 + (1 + (3 + cG.steps + 11)) ≤ 1 + (1 + (3 + 140 + 11)) :=
            Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left hGSt 3) 11) 1) 1
        _ ≤ 156 := by decide
    · show 0 + (0 + (0 + cG.bulk + 0)) = 0; simp [hGBk]
    · show 0 + (0 + (0 + cG.q + 0)) = 0; simp [hGQ]
    · show 0 + (0 + (0 + cG.heap + 16)) ≤ 116
      calc 0 + (0 + (0 + cG.heap + 16)) ≤ 0 + (0 + (0 + 100 + 16)) :=
            Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left hGHp 0) 16) 0) 0
        _ ≤ 116 := by decide
  -- Combine m0 with deterministic tail via `EvalOk.conseq` / `evalOk_seq_k`
  have hCall78 : EvalOk (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
      (sigWitnessProg targetOrd S b) fuel (.call 9 idSigHandle [2, 1]) env
      (simulateQ rAnsSig (sigHandleSpec primSigDdhOp sigSignOp ddhOp (effTargetOrd targetOrd b) vs gq))
      (fun r e1 c1 =>
        e1 = Function.update env 9 (FVal.tuple [sigVMStateToFVal r.1, keyIndRespToFVal r.2]) ∧
        sigStInv targetOrd S b n (r.1, mOn', mOff')
          (.tuple [sigVMStateToFVal r.1, .tuple [.nat mOn', .nat mOff']]) ∧
        c1.steps + 167 ≤ (sigWHandleCost b (n + 2 ^ 18) gq).steps ∧
        c1.bulk ≤ (sigWHandleCost b (n + 2 ^ 18) gq).bulk ∧
        c1.q ≤ (sigWHandleCost b (n + 2 ^ 18) gq).q ∧
        c1.heap + 126 ≤ (sigWHandleCost b (n + 2 ^ 18) gq).heap) := by
    let g78 : (SigVMState S × KeyIndResponse) × FEnv × FCost →
        (SigVMState S × KeyIndResponse) × FEnv × FCost := fun t =>
      (t.1, Function.update env 9 (t.2.1 0), { steps := 4 } + t.2.2)
    refine ⟨g78 <$> m0, by rw [freeM_map_map]; exact hComp0, ?_, ?_⟩
    · intro u hu
      rw [Pqxdh.Common.BudgetDom.mem_support_map_iff'] at hu
      rcases hu with ⟨⟨r, e1, c1⟩, hMem, rfl⟩
      rcases hPost0 _ hMem with ⟨⟨hRet, hTP', hSB', hInv', hRU', hCost⟩, hVR⟩
      dsimp only at hRet hTP' hSB' hInv' hRU' hCost hVR
      have hTP'' : r.1.st.inner.targetParty = effTargetOrd targetOrd b := hTP'.trans hTP
      have hSB'' : r.1.st.inner.signBudget ≤
          _root_.Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.activeSigBudget S b :=
        Nat.le_trans hSB' hSB
      have hVm1 : FValVmState 20 (fun i => i == 9) (sigBInit b n + sigStaticCfg.stepInc * c1.steps)
          (shcrMaxB n) (sigHMax b + 1) (sigVMStateToFVal r.1) := by
        have hRetReg : sigStaticCfg.effFnRetReg idSigHandle = AReg.ofKind .pairVmSmall := rfl
        have hRo78 : sigStaticCfg.effFnRoBudget idSigHandle = 1 := rfl
        rw [hRetReg, hRo78] at hVR
        rcases hVR.1 with ⟨v1, v2, hEqPair, hVmV1, _⟩
        rw [hRet] at hEqPair
        have hV1 : v1 = sigVMStateToFVal r.1 := by
          have hL := FVal.tuple.inj hEqPair
          exact (List.cons.inj hL).1.symm
        exact hV1 ▸ hVmV1
      have hInv'' : SigVMInv S mOn' mOff' (max (2 ^ 17) (n / 9)) r.1 := by
        dsimp only [mOn', mOff']
        cases hRo : isRoQuery gq
        · rw [hRo] at hInv'; exact hInv'
        · rw [hRo] at hInv'; exact hInv'
      have hVm' : FValVmState 20 (fun i => i == 9) (sigBInit b n) (shcrMaxB n) (sigHMax b)
          (sigVMStateToFVal r.1) :=
        fvalVmState_refresh hS hMOn' hMOff' hSB'' hInv'' hVm1
      have hCostBounds :
          4 + c1.steps + 167 ≤ (sigWHandleCost b (n + 2 ^ 18) gq).steps ∧
          0 + c1.bulk ≤ (sigWHandleCost b (n + 2 ^ 18) gq).bulk ∧
          0 + c1.q ≤ (sigWHandleCost b (n + 2 ^ 18) gq).q ∧
          0 + c1.heap + 126 ≤ (sigWHandleCost b (n + 2 ^ 18) gq).heap := by
        dsimp only [sigWHandleCost]
        cases hRo : isRoQuery gq <;> (
          rw [hRo] at hCost
          exact ⟨Nat.le_trans (by show 4 + c1.steps + 167 ≤ c1.steps + 200; rw [show 4 + c1.steps + 167 = c1.steps + 171 by ac_rfl]; exact Nat.add_le_add_left (by decide) _) hCost.1,
            by rw [Nat.zero_add]; exact hCost.2.1,
            by rw [Nat.zero_add]; exact hCost.2.2.1,
            Nat.le_trans (by rw [Nat.zero_add]; exact Nat.add_le_add_left (by decide) _) hCost.2.2.2⟩)
      refine ⟨by dsimp only [g78]; rw [hRet],
        ⟨rfl, hMOn', hMOff', hTP'', hSB'', hInv'', hRU', hVm'⟩, hCostBounds⟩
    · rw [hFuelEq, Syntax.evalFStmt_call _ _ _ _ _ _ _ hAt78 rfl, hCall21, hEval0]
      simp only [Syntax.fOptMap, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def,
        List.length_cons, List.length_nil]
      rfl
  rw [hBodyEq]
  rcases hCall78 with ⟨m78, hC78, hP78, hE78⟩
  have hTailOf : ∀ t ∈ support m78, ∃ eEnd cEnd,
      evalFStmt (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
        (sigWitnessProg targetOrd S b) fuel tailStmt t.2.1 = pure (some (eEnd, cEnd)) ∧
      eEnd 0 = .tuple [.tuple [sigVMStateToFVal t.1.1, .tuple [.nat mOn', .nat mOff']],
        keyIndRespToFVal (guardResp t.1.2)] ∧
      cEnd.steps ≤ 156 ∧ cEnd.bulk = 0 ∧ cEnd.q = 0 ∧ cEnd.heap ≤ 116 := by
    intro t ht
    rcases hP78 t ht with ⟨he1Eq, _, _, _, _, _⟩
    exact hTail t.1.1 t.1.2 t.2.1 (by rw [he1Eq, Function.update_self])
      (by rw [he1Eq, Function.update_of_ne (by decide : (4 : FVar) ≠ 9), he4])
      (by rw [he1Eq, Function.update_of_ne (by decide : (5 : FVar) ≠ 9), he5])
  let step2 : (SigVMState S × KeyIndResponse) × FEnv × FCost →
      OracleComp (unifSpec + specAnsAt SigDdhW sigDdhAnsBudget)
        ((KeyIndResponse × SigWSt S) × FEnv × FCost) := fun t =>
    evalFStmt (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
      (sigWitnessProg targetOrd S b) fuel tailStmt t.2.1 >>= fun o =>
      match o with
      | some (e2, c2) => pure ((guardResp t.1.2, (t.1.1, mOn', mOff')), e2, t.2.2 + c2)
      | none => pure ((guardResp t.1.2, (t.1.1, mOn', mOff')), t.2.1, t.2.2)
  refine ⟨m78 >>= step2, ?_, ?_, ?_⟩
  · rw [← hC78, map_eq_bind_pure_comp, map_eq_bind_pure_comp, bind_assoc, bind_assoc]
    refine ShcrEvalBase.bind_congr_support fun t ht => ?_
    rcases hTailOf t ht with ⟨eEnd, cEnd, hTEv, _⟩
    simp only [step2, hTEv, pure_bind, Function.comp_def]
  · intro u hu
    rw [mem_support_bind_iff] at hu
    rcases hu with ⟨t, ht, hu2⟩
    rcases hP78 t ht with ⟨_, hSt', hStC, hBkC, hQC, hHpC⟩
    rcases hTailOf t ht with ⟨eEnd, cEnd, hTEv, hT0, hTSt, hTBk, hTQ, hTHp⟩
    simp only [step2, hTEv, pure_bind, support_pure, Set.mem_singleton_iff] at hu2
    subst hu2
    refine ⟨?_, ?_, ?_, ?_,
      .tuple [sigVMStateToFVal t.1.1, .tuple [.nat mOn', .nat mOff']],
      keyIndRespToFVal (guardResp t.1.2), BitCodec.encode (guardResp t.1.2),
      hT0, hSt', guardResp_shortAnsAt hnMin gq t.1.2, encode_keyIndResp (guardResp t.1.2),
      rfl, Nat.add_le_add hEnc (bitCodec_encode_guardResp_le t.1.2)⟩
    · show t.2.2.steps + cEnd.steps + 11 ≤ (sigWHandleCost b (n + 2 ^ 18) gq).steps
      calc t.2.2.steps + cEnd.steps + 11
          ≤ t.2.2.steps + 156 + 11 := Nat.add_le_add_right (Nat.add_le_add_left hTSt _) 11
        _ = t.2.2.steps + 167 := Nat.add_assoc t.2.2.steps 156 11
        _ ≤ (sigWHandleCost b (n + 2 ^ 18) gq).steps := hStC
    · show t.2.2.bulk + cEnd.bulk ≤ (sigWHandleCost b (n + 2 ^ 18) gq).bulk
      rw [hTBk, Nat.add_zero]; exact hBkC
    · show t.2.2.q + cEnd.q ≤ (sigWHandleCost b (n + 2 ^ 18) gq).q
      rw [hTQ, Nat.add_zero]; exact hQC
    · show t.2.2.heap + cEnd.heap + 10 ≤ (sigWHandleCost b (n + 2 ^ 18) gq).heap
      calc t.2.2.heap + cEnd.heap + 10
          ≤ t.2.2.heap + 116 + 10 := Nat.add_le_add_right (Nat.add_le_add_left hTHp _) 10
        _ = t.2.2.heap + 126 := Nat.add_assoc t.2.2.heap 116 10
        _ ≤ (sigWHandleCost b (n + 2 ^ 18) gq).heap := hHpC
  · rw [Syntax.evalFStmt_seq, hE78]
    simp only [Syntax.fOptBind, Syntax.fOptMap, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_def]
    refine ShcrEvalBase.bind_congr_support fun t ht => ?_
    rcases hTailOf t ht with ⟨eEnd, cEnd, hTEv, _⟩
    simp only [step2, hTEv, pure_bind]
    dsimp only [tailStmt] at hTEv
    rw [hTEv]
    simp only [pure_bind]

private theorem evalOk_conseq {ι : Type} {W : OracleSpec ι} {oh : OracleHandler W}
    {p : FProg} {fuel : Nat} {s : FStmt} {env : FEnv} {α : Type}
    {comp : OracleComp (unifSpec + W) α} {post1 post2 : α → FEnv → FCost → Prop}
    (h : EvalOk oh p fuel s env comp post1)
    (hImp : ∀ a e c, post1 a e c → post2 a e c) :
    EvalOk oh p fuel s env comp post2 := by
  rcases h with ⟨m, hC, hP, hE⟩
  exact ⟨m, hC, fun t ht => hImp _ _ _ (hP t ht), hE⟩

private theorem eval_sigWHandleFn {w n targetOrd fuel : Nat} {S : Setup} {b : QueryBudget}
    (hw : 64 ≤ w) (hnMin : ramWireMin ≤ n) (hS : SetupFits32 S) (hQ : Fits w (b.q_total + 1))
    (hStepFit : sigBInit b n + 2 * (sigWOnCost b (n + 2 ^ 18)).steps + 6 < 2 ^ w)
    (hFuel : max (min b.q_ro b.q_total + min b.q_on b.q_total + 7)
      (2 * Nat.log2 (min b.q_ro b.q_total + min b.q_on b.q_total + 1) + 6) ≤ fuel)
    (s : SigWSt S) (stVal : FVal) (gq : KeyIndQuery S)
    (hSt : sigStInv targetOrd S b n s stVal)
    (hEnc : (BitCodec.encode gq).length ≤ n) :
    EvalOk (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
      (sigWitnessProg targetOrd S b) fuel
      (sigWHandleFn (min b.q_on b.q_total) (min b.q_ro b.q_total)).body
      (mkCalleeEnv [stVal, keyIndQueryToFVal gq])
      (simulateQ rAnsSig (sigWHandle targetOrd S b s gq))
      (fun res e' c =>
        costLe c (sigWHandleCost b (n + 2 ^ 18) gq) ∧
        ∃ stVal' aVal aBits,
          e' 0 = .tuple [stVal', aVal] ∧
          sigStInv targetOrd S b n res.2 stVal' ∧
          ShortAnsAt (keyIndSpec S) (fun _ => n) gq res.1 ∧
          WireCodec.encode keyIndRespSchema aVal = some aBits ∧
          BitCodec.encode gq ++ aBits = BitCodec.encode (⟨gq, res.1⟩ : Σ q' : (keyIndSpec S).Domain, (keyIndSpec S).Range q') ∧
          (BitCodec.encode gq).length + aBits.length ≤ n + shcrRespMaxBits) := by
  rcases s with ⟨vs, mOn, mOff⟩
  have hStEq : stVal = .tuple [sigVMStateToFVal vs, .tuple [.nat mOn, .nat mOff]] := hSt.1
  rcases getTag_keyIndQueryToFVal gq with ⟨qTag, ⟨qPay, hQTag⟩, hRoTag⟩
  let e0 := mkCalleeEnv [stVal, keyIndQueryToFVal gq]
  let e7 := Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update e0 2 (sigVMStateToFVal vs)) 3 (.tuple [.nat mOn, .nat mOff]))
    4 (.nat mOn)) 5 (.nat mOff)) 6 (.nat qTag)) 7 (.nat 9)) 8 (.bool (isRoQuery gq))
  have hOfStmtEq : ∀ {α : Type} {s1 s2 : FStmt} {env : FEnv}
      {comp : OracleComp (unifSpec + specAnsAt SigDdhW sigDdhAnsBudget) α} {post : α → FEnv → FCost → Prop},
      evalFStmt (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
        (sigWitnessProg targetOrd S b) fuel s1 env =
      evalFStmt (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
        (sigWitnessProg targetOrd S b) fuel s2 env →
      EvalOk (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
        (sigWitnessProg targetOrd S b) fuel s2 env comp post →
      EvalOk (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
        (sigWitnessProg targetOrd S b) fuel s1 env comp post := by
    intro α s1 s2 env comp post hEq ⟨m, hC, hP, hE⟩
    exact ⟨m, hC, hP, hEq.trans hE⟩
  have hPureSeq : ∀ {α : Type} {s1 s2 : FStmt} {env e1 : FEnv} {c1 : FCost}
      {comp : OracleComp (unifSpec + specAnsAt SigDdhW sigDdhAnsBudget) α} {post : α → FEnv → FCost → Prop},
      isPureSeq s1 = true → evalPureStmt s1 env = some (e1, c1) →
      EvalOk (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
        (sigWitnessProg targetOrd S b) fuel s2 e1 comp (fun a e2 c2 => post a e2 (c1 + c2)) →
      EvalOk (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
        (sigWitnessProg targetOrd S b) fuel (.seq s1 s2) env comp post := by
    intro α s1 s2 env e1 c1 comp post hP hEv ⟨m, hC, hPost, hE⟩
    refine ⟨(fun t => (t.1, t.2.1, c1 + t.2.2)) <$> m, by rw [freeM_map_map]; exact hC,
      fun u hu => by rw [Pqxdh.Common.BudgetDom.mem_support_map_iff'] at hu; rcases hu with ⟨t, ht, rfl⟩; exact hPost t ht,
      by rw [Syntax.evalFStmt_seq, evalFStmt_eq_evalPureStmt _ _ _ _ _ hP, hEv]
         simp only [Syntax.fOptBind, pure_bind]
         rw [hE]
         simp only [Syntax.fOptMap, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]⟩
  have hReassoc : ∀ (sTail : FStmt),
      evalFStmt (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
        (sigWitnessProg targetOrd S b) fuel
        (Lib.Crypto.seqList [.getField 2 0 0, .getField 3 0 1, .getField 4 3 0, .getField 5 3 1,
          .getTag 6 1, .constNat 7 9, .natOp 8 .eq 6 7, sTail]) e0 =
      evalFStmt (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
        (sigWitnessProg targetOrd S b) fuel
        (.seq (Lib.Crypto.seqList [.getField 2 0 0, .getField 3 0 1, .getField 4 3 0, .getField 5 3 1,
          .getTag 6 1, .constNat 7 9, .natOp 8 .eq 6 7]) sTail) e0 := fun sTail => by
    dsimp only [Lib.Crypto.seqList]
    symm
    repeat (rw [evalFStmt_seq_assoc]; refine evalFStmt_seq_congr_right _ _ _ _ _ _ _ fun _ => ?_)
    exact evalFStmt_seq_assoc ..
  have hPre7 : evalPureStmt (Lib.Crypto.seqList [.getField 2 0 0, .getField 3 0 1, .getField 4 3 0,
      .getField 5 3 1, .getTag 6 1, .constNat 7 9, .natOp 8 .eq 6 7]) e0 = some (e7, { steps := 7, heap := 6 }) := by
    dsimp only [e7, e0]; rw [hStEq, hQTag, ← hRoTag]; rfl
  refine hOfStmtEq (hReassoc _) (hPureSeq rfl hPre7 ?_)
  have hE70 : e7 0 = stVal := by
    simp only [e7, e0, mkCalleeEnv, Function.update_of_ne (by decide : (0 : FVar) ≠ 8),
      Function.update_of_ne (by decide : (0 : FVar) ≠ 7), Function.update_of_ne (by decide : (0 : FVar) ≠ 6),
      Function.update_of_ne (by decide : (0 : FVar) ≠ 5), Function.update_of_ne (by decide : (0 : FVar) ≠ 4),
      Function.update_of_ne (by decide : (0 : FVar) ≠ 3), Function.update_of_ne (by decide : (0 : FVar) ≠ 2)]; rfl
  have hE71 : e7 1 = keyIndQueryToFVal gq := by
    simp only [e7, e0, mkCalleeEnv, Function.update_of_ne (by decide : (1 : FVar) ≠ 8),
      Function.update_of_ne (by decide : (1 : FVar) ≠ 7), Function.update_of_ne (by decide : (1 : FVar) ≠ 6),
      Function.update_of_ne (by decide : (1 : FVar) ≠ 5), Function.update_of_ne (by decide : (1 : FVar) ≠ 4),
      Function.update_of_ne (by decide : (1 : FVar) ≠ 3), Function.update_of_ne (by decide : (1 : FVar) ≠ 2)]; rfl
  have hE72 : e7 2 = sigVMStateToFVal vs := by
    simp only [e7, Function.update_of_ne (by decide : (2 : FVar) ≠ 8),
      Function.update_of_ne (by decide : (2 : FVar) ≠ 7), Function.update_of_ne (by decide : (2 : FVar) ≠ 6),
      Function.update_of_ne (by decide : (2 : FVar) ≠ 5), Function.update_of_ne (by decide : (2 : FVar) ≠ 4),
      Function.update_of_ne (by decide : (2 : FVar) ≠ 3), Function.update_self]
  have hE74 : e7 4 = .nat mOn := by
    simp only [e7, Function.update_of_ne (by decide : (4 : FVar) ≠ 8),
      Function.update_of_ne (by decide : (4 : FVar) ≠ 7), Function.update_of_ne (by decide : (4 : FVar) ≠ 6),
      Function.update_of_ne (by decide : (4 : FVar) ≠ 5), Function.update_self]
  have hE75 : e7 5 = .nat mOff := by
    simp only [e7, Function.update_of_ne (by decide : (5 : FVar) ≠ 8),
      Function.update_of_ne (by decide : (5 : FVar) ≠ 7), Function.update_of_ne (by decide : (5 : FVar) ≠ 6),
      Function.update_self]
  let mkShort : FStmt := Lib.Crypto.seqList [.constUnit 8, .mkTag 8 0 8, .mkTuple 0 [0, 8]]
  have hBranch : ∀ (capVar : FVar) (cap cur : Nat),
      e7 capVar = .nat cur → capVar ≠ 7 → capVar = (if isRoQuery gq then 5 else 4) →
      (cur < cap ↔ if isRoQuery gq then mOff < min b.q_ro b.q_total else mOn < min b.q_on b.q_total) →
      (cur < cap → simulateQ rAnsSig (sigWHandle targetOrd S b (vs, mOn, mOff) gq) =
        simulateQ rAnsSig (sigHandleSpec primSigDdhOp sigSignOp ddhOp (effTargetOrd targetOrd b) vs gq) >>=
          fun p => pure (guardResp p.2, (p.1, if isRoQuery gq then mOn else mOn + 1, if isRoQuery gq then mOff + 1 else mOff))) →
      (¬ cur < cap → simulateQ rAnsSig (sigWHandle targetOrd S b (vs, mOn, mOff) gq) =
        pure (.noneResp, (vs, mOn, mOff))) →
      EvalOk (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
        (sigWitnessProg targetOrd S b) fuel
        (Lib.Crypto.seqList [.constNat 7 cap, .natOp 8 .lt capVar 7,
          .ifTrue 8 (Lib.Crypto.seqList [.call 9 idSigHandle [2, 1], .getField 2 9 0, .getField 10 9 1,
            .call 10 idSigGuardResp [10], .constNat 7 1, .natOp capVar .add capVar 7,
            .mkTuple 3 [4, 5], .mkTuple 2 [2, 3], .mkTuple 0 [2, 10]]) mkShort])
        e7 (simulateQ rAnsSig (sigWHandle targetOrd S b (vs, mOn, mOff) gq))
        (fun res e' c =>
          costLe ({ steps := 7, heap := 6 } + ({ steps := 1 } + c)) (sigWHandleCost b (n + 2 ^ 18) gq) ∧
          ∃ stVal' aVal aBits,
            e' 0 = .tuple [stVal', aVal] ∧ sigStInv targetOrd S b n res.2 stVal' ∧
            ShortAnsAt (keyIndSpec S) (fun _ => n) gq res.1 ∧
            WireCodec.encode keyIndRespSchema aVal = some aBits ∧
            BitCodec.encode gq ++ aBits = BitCodec.encode (⟨gq, res.1⟩ : Σ q' : (keyIndSpec S).Domain, (keyIndSpec S).Range q') ∧
            (BitCodec.encode gq).length + aBits.length ≤ n + shcrRespMaxBits) := by
    intro capVar cap cur hCV hNe7 hInc hIff hSimT hSimF
    let e9 := Function.update (Function.update e7 7 (.nat cap)) 8 (.bool (decide (cur < cap)))
    have hPre2 : evalPureStmt (.seq (.constNat 7 cap) (.natOp 8 .lt capVar 7)) e7 = some (e9, { steps := 2, heap := 4 }) := by
      simp only [evalPureStmt, evalPureAtom, e9, Function.update_self, Function.update_of_ne hNe7, hCV]; rfl
    refine hOfStmtEq (by symm; exact evalFStmt_seq_assoc ..) (hPureSeq rfl hPre2 ?_)
    by_cases hLt : cur < cap
    · refine evalOk_ifTrue_true (by dsimp only [e9]; rw [Function.update_self, decide_eq_true hLt]) ?_
      rw [hSimT hLt]
      have hAct := eval_sigWHandle_active hw hnMin hS hQ hStepFit hSt hEnc (hIff.mp hLt) hFuel e9
        (by dsimp only [e9]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hE71])
        (by dsimp only [e9]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hE72])
        (by dsimp only [e9]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hE74])
        (by dsimp only [e9]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hE75])
        capVar hInc
      refine evalOk_conseq hAct fun res e' c ⟨hS', hB', hQ', hH', hEx⟩ => ⟨⟨?_, ?_, ?_, ?_⟩, hEx⟩
      · show 7 + (1 + (2 + (1 + c.steps))) ≤ _; rw [show 7 + (1 + (2 + (1 + c.steps))) = c.steps + 11 by ac_rfl]; exact hS'
      · show 0 + (0 + (0 + (0 + c.bulk))) ≤ _; simpa using hB'
      · show 0 + (0 + (0 + (0 + c.q))) ≤ _; simpa using hQ'
      · show 6 + (0 + (4 + (0 + c.heap))) ≤ _; rw [show 6 + (0 + (4 + (0 + c.heap))) = c.heap + 10 by ac_rfl]; exact hH'
    · refine evalOk_ifTrue_false (by dsimp only [e9]; rw [Function.update_self, decide_eq_false hLt]) ?_
      rw [hSimF hLt]
      have hE90 : e9 0 = stVal := by
        dsimp only [e9]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hE70]
      have hShortEv : evalFStmt (restrictOracleHandler sigDdhAnsBudget (sigTieredOracleHandlerCap n))
          (sigWitnessProg targetOrd S b) fuel mkShort e9 =
          pure (some (Function.update (Function.update (Function.update e9 8 .unit) 8 (.tagged 0 .unit))
            0 (.tuple [stVal, keyIndRespToFVal .noneResp]), { steps := 5, heap := 8 })) := by
        rw [evalFStmt_eq_evalPureStmt _ _ _ _ _ rfl]
        simp only [mkShort, Lib.Crypto.seqList, evalPureStmt, evalPureAtom, List.map,
          Function.update_self, Function.update_of_ne (by decide : (0 : FVar) ≠ 8), hE90]; rfl
      refine ⟨pure ((.noneResp, (vs, mOn, mOff)),
          Function.update (Function.update (Function.update e9 8 .unit) 8 (.tagged 0 .unit))
            0 (.tuple [stVal, keyIndRespToFVal .noneResp]), { steps := 5, heap := 8 }),
        by simp, fun u hu => ?_, by simpa using hShortEv⟩
      simp only [support_pure, Set.mem_singleton_iff] at hu; subst hu
      have hCostS : costLe { steps := 16, bulk := 0, q := 0, heap := 18 } (sigWHandleCost b (n + 2 ^ 18) gq) := by
        dsimp only [sigWHandleCost]; split
        · exact ⟨Nat.le_trans (by decide : 16 ≤ 233000) (Nat.le_add_left _ _), Nat.zero_le _, Nat.zero_le _,
            Nat.le_trans (by decide : 18 ≤ 538000) (Nat.le_add_left _ _)⟩
        · exact ⟨Nat.le_trans (by decide : 16 ≤ 820000) (Nat.le_add_left _ _), Nat.zero_le _, Nat.zero_le _,
            Nat.le_trans (by decide : 18 ≤ 1900000) (Nat.le_add_left _ _)⟩
      exact ⟨hCostS, stVal, keyIndRespToFVal .noneResp, BitCodec.encode KeyIndResponse.noneResp,
        by dsimp only; exact Function.update_self _ _ _, hSt, guardResp_shortAnsAt hnMin gq .noneResp,
        encode_keyIndResp .noneResp, rfl, Nat.add_le_add hEnc (bitCodec_encode_guardResp_le .noneResp)⟩
  cases hRo : isRoQuery gq
  · refine evalOk_ifTrue_false (by dsimp only [e7]; rw [Function.update_self, hRo]) ?_
    exact hBranch 4 (min b.q_on b.q_total) mOn hE74 (by decide) (by rw [hRo]; rfl) (by simp [hRo])
      (fun hLt => by unfold sigWHandle; simp only [hRo, Bool.false_eq_true, ↓reduceIte, hLt, simulateQ_bind, simulateQ_pure])
      (fun hLt => by unfold sigWHandle; simp only [hRo, Bool.false_eq_true, ↓reduceIte, hLt, simulateQ_pure])
  · refine evalOk_ifTrue_true (by dsimp only [e7]; rw [Function.update_self, hRo]) ?_
    exact hBranch 5 (min b.q_ro b.q_total) mOff hE75 (by decide) (by rw [hRo]; rfl) (by simp [hRo])
      (fun hLt => by unfold sigWHandle; simp only [hRo, ↓reduceIte, hLt, simulateQ_bind, simulateQ_pure])
      (fun hLt => by unfold sigWHandle; simp only [hRo, ↓reduceIte, hLt, simulateQ_pure])

/-- Complete 1-stage `FunDriver1Spec` for the `GapSigEufCma` reduction (`sigWitnessProg`). -/
public def sigDriver1Spec (targetOrd : Nat) (S : Setup) (b : QueryBudget)
    (w n Q_A stepB bulkB qB heapB : Nat)
    (hw : 64 ≤ w) (hw192 : w ≤ 192) (hnMin : ramWireMin ≤ n) (hS : SetupFits32 S)
    (hStepFit : sigBInit b n + 2 * (sigWOnCost b (n + 2 ^ 18)).steps + 6 < 2 ^ w) :
    FunDriver1Spec (keyIndSpec S) SigDdhW w n ramWireMin Q_A stepB bulkB qB heapB
      (fun _ => n) sigDdhAnsBudget
      (sigWInit targetOrd S b) (sigWHandle targetOrd S b) sigWFinish :=
  have hw1 : 1 ≤ w := Nat.le_trans (by decide : 1 ≤ 64) hw
  have hWSub : w - 1 ≤ 192 := Nat.le_trans (Nat.sub_le w 1) hw192
  have hOnGe : 72 * (n + 2 ^ 18) + 820000 ≤ (sigWOnCost b (n + 2 ^ 18)).steps := by
    dsimp only [sigWOnCost]
    exact Nat.add_le_add_right (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) 820000
  have hWLe : w - 1 ≤ 2 * (sigWOnCost b (n + 2 ^ 18)).steps :=
    Nat.le_trans hWSub (Nat.le_trans (by decide : 192 ≤ 2 * 820000) (Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.le_add_left _ _) hOnGe)))
  have hQFit : Fits w (b.q_total + 1) :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_trans (Nat.add_le_add_right (Nat.le_mul_of_pos_left b.q_total (by decide)) 1)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) hStepFit
  have hAMaxFit : Fits w (shcrAMax n + (w - 1)) :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add (by
      rw [show shcrAMax n = 45 * (shcrMaxB n + 1) + 131392 by dsimp only [shcrAMax, shcrQMax]; rw [Nat.add_assoc]; rfl]
      exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hWLe) (Nat.le_add_right _ _)) hStepFit
  have hFitAdvA : Fits w (n + shcrRespMaxBits + (w - 1)) :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_trans (by
      rw [Nat.add_assoc]
      exact Nat.le_trans (Nat.add_le_add (Nat.le_trans (Nat.le_add_right n (2 ^ 18)) (Nat.le_mul_of_pos_left _ (by decide)))
        (Nat.le_trans (Nat.add_le_add_left hWSub _) (by decide))) (Nat.le_trans hOnGe (Nat.le_mul_of_pos_left _ (by decide))))
      (Nat.le_add_left _ _)) (Nat.le_add_right _ _)) hStepFit
  have hFitOut : Fits w (sigOutMaxBits n + (w - 1)) :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add
      (Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul (by decide) (Nat.le_succ _)) (by decide) : sigOutMaxBits n ≤ 45 * (shcrMaxB n + 1) + 131392)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) hWLe) (Nat.le_add_right _ _)) hStepFit
  have hFitN : Fits w n := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right n _) (Nat.le_add_right _ _)) hFitAdvA
  have hProg := sigProgStaticOk (w := w) (n := n) (targetOrd := targetOrd) (S := S) (b := b) hw hQFit
  have hInitId : idSigWInit < Array.size (sigWitnessProg targetOrd S b) := by rw [sigWitnessProg_size]; decide
  have hHandleId : idSigWHandle < Array.size (sigWitnessProg targetOrd S b) := by rw [sigWitnessProg_size]; decide
  have hFinishId : idSigWFinish < Array.size (sigWitnessProg targetOrd S b) := by rw [sigWitnessProg_size]; decide
  have hAtEq : ∀ {arr : Array FFunc} {id : Nat} {fn : FFunc} (hId : id < arr.size),
      arr[id]? = some fn → arr[id] = fn :=
    fun hId h => Option.some.inj ((Array.getElem?_eq_getElem hId).symm.trans h)
  { p := sigWitnessProg targetOrd S b
    oracleSem := sigTieredOracleHandler n
    inS := sigInSchema
    advQS := keyIndQuerySchema S
    advAS := keyIndRespSchema
    outS := sigOutSchema
    advAMaxBits := n + shcrRespMaxBits
    outMaxBits := sigOutMaxBits n
    maxAnsWords := shcrMaxAnsWords n
    initId := idSigWInit
    handleId := idSigWHandle
    finishId := idSigWFinish
    initFuel := 2
    handleFuel := max (min b.q_ro b.q_total + min b.q_on b.q_total + 7)
      (2 * Nat.log2 (min b.q_ro b.q_total + min b.q_on b.q_total + 1) + 6)
    finishFuel := 2
    callDepth := sigCallDepth b
    initCost := sigWInitCost
    handleCost := sigWHandleCost b (n + 2 ^ 18)
    finishCost := sigWFinishCost
    stInv := sigStInv targetOrd S b n
    inVal := FVal.bytes
    qVal := keyIndQueryToFVal
    hProgWF := sigWitnessProg_wf hw targetOrd S b hQFit
    hSize := by rw [sigWitnessProg_size]; exact Nat.lt_of_lt_of_le (by decide : 84 + 9 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw)
    hRegs := by rw [sigWitnessProg_progMaxOwnRegs, sigWitnessProg_progMaxLocals]; decide
    hCodeFit := sigWitnessProg_codeFit hw targetOrd S b
    hOracle := by rw [sigWitnessProg_progStepMult]; exact oracleHandlerSoundOnAns_sigTiered hw hAMaxFit
    hInitId := hInitId
    hInitArity := by rw [hAtEq hInitId (sigWitnessProg_get_wInit targetOrd S b)]; rfl
    hHandleId := hHandleId
    hHandleArity := by rw [hAtEq hHandleId (sigWitnessProg_get_wHandle targetOrd S b)]; rfl
    hFinishId := hFinishId
    hFinishArity := by rw [hAtEq hFinishId (sigWitnessProg_get_wFinish targetOrd S b)]; rfl
    hInS := sigInSchema_fitsW w
    hAdvQS := keyIndQuerySchema_fitsW hw hS
    hAdvAS := keyIndRespSchema_fitsW hw
    hOutS := sigOutSchema_fitsW w
    hScFit := Nat.lt_of_le_of_lt (Nat.add_le_add_left (sig_drv1CodecRegs_le S) drvScratch) (by decide)
    hDrvLen := sig_drv1Entry_len_fit hw S
    hFitAdvA := hFitAdvA
    hFitAdvAW := Nat.lt_of_le_of_lt (wordsFor_le_add_sub_one hw1) hFitAdvA
    hFitOut := hFitOut
    hFitOutW := Nat.lt_of_le_of_lt (wordsFor_le_add_sub_one hw1) hFitOut
    hInCodec := fun pk hPk => by
      have hPkFit : Fits w pk.length :=
        Nat.lt_of_le_of_lt (Nat.le_trans (bytes_len_div9_of_encode_le hPk) (Nat.div_le_self _ _))
          (Nat.lt_of_lt_of_le (by decide : ramWireMin < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw))
      simpa using decodeW_sigIn_encode pk hPkFit []
    hQCodec := fun q hq =>
      ⟨by simpa using decodeW_encode (ShcrEntryEval.keyIndQueryToFVal_fitsW hw hS hFitN (ShcrEntryEval.queryBytesLe_of_encode_le hq)) (encode_keyIndQuery q) [],
        encode_keyIndQuery q⟩
    hInitOk := fun pk hPk => by
      have hFn := hAtEq hInitId (sigWitnessProg_get_wInit targetOrd S b)
      refine funCallOk_of_evalOk_zero (H := sigHMax b) hProg primSigDdhSpec_shortAnsAt_nonempty hInitId (by decide)
        (by rw [hFn]; rfl)
        (fun i hi => match i with
          | 0 => valRegOk_defSmall (Nat.le_trans (bytes_len_div9_of_encode_le hPk) (Nat.le_trans (by decide : ramWireMin / 9 ≤ 16384) (Nat.le_max_left _ _)))
          | _ + 1 => absurd hi (by simp))
        (by dsimp only [needCallDepth, sigCallDepth]; rw [show sigStaticCfg.effFnRoBudget idSigWInit = 0 from rfl, show sigStaticCfg.effFnStaticDepth idSigWInit = 1 from rfl]; exact Nat.le_trans (by decide : 1 ≤ 8) (Nat.le_add_left 8 _))
        (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.le_trans (by decide : 60 ≤ 820000) (Nat.le_add_left _ _))) _) 6) hStepFit)
        (by rw [hFn]; exact eval_sigWInitFn hw hS hQFit hStepFit (by decide) pk hPk)
        (fun _ _ _ hp => by rcases hp with ⟨hC, hInv⟩; exact ⟨by simpa [addQCost_zero_id] using hC, hInv⟩)
    hHandleOk := fun s stVal q hSt hEnc => by
      have hFn := hAtEq hHandleId (sigWitnessProg_get_wHandle targetOrd S b)
      refine funCallOk_of_evalOk_zero hProg primSigDdhSpec_shortAnsAt_nonempty hHandleId (by decide)
        (by rw [hFn]; rfl)
        (fun i hi => match i with
          | 0 => by rw [show sigStaticCfg.effFnArgReg idSigWHandle 0 = AReg.ofKind .pairVmSmall from rfl]; exact sigStInv_valRegOk hSt
          | 1 => by rw [show sigStaticCfg.effFnArgReg idSigWHandle 1 = queryArgReg from rfl]; exact valRegOk_queryArgReg (b := b) hS hEnc
          | _ + 2 => absurd hi (by simp))
        (by dsimp only [needCallDepth, sigCallDepth]; rw [show sigStaticCfg.effFnRoBudget idSigWHandle = 1 from rfl, show sigStaticCfg.effFnStaticDepth idSigWHandle = 7 from rfl]; simp only [Nat.sub_self, Nat.add_zero, one_ne_zero, ↓reduceIte]; exact Nat.add_le_add_left (by decide : 7 ≤ 8) (sigHMax b))
        (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (by
          dsimp only [sigWHandleCost]; split
          · exact sigWRoCost_steps_le_sigWOnCost b _
          · exact Nat.le_refl _)) _) 6) hStepFit)
        (by rw [hFn]; exact eval_sigWHandleFn hw hnMin hS hQFit hStepFit (Nat.le_refl _) s stVal q hSt hEnc)
        (fun _ _ _ hp => by rcases hp with ⟨hC, hEx⟩; exact ⟨by simpa [addQCost_zero_id] using hC, hEx⟩)
    hFinishOk := fun s stVal aOut hSt => by
      have hFn := hAtEq hFinishId (sigWitnessProg_get_wFinish targetOrd S b)
      refine funCallOk_of_evalOk_zero hProg primSigDdhSpec_shortAnsAt_nonempty hFinishId (by decide)
        (by rw [hFn]; rfl)
        (fun i hi => match i with
          | 0 => by rw [show sigStaticCfg.effFnArgReg idSigWFinish 0 = AReg.ofKind .pairVmSmall from rfl]; exact sigStInv_valRegOk hSt
          | 1 => by rw [show sigStaticCfg.effFnArgReg idSigWFinish 1 = AReg.defSmall from rfl]; exact valRegOk_ofKind (by trivial)
          | _ + 2 => absurd hi (by simp))
        (by dsimp only [needCallDepth, sigCallDepth]; rw [show sigStaticCfg.effFnRoBudget idSigWFinish = 0 from rfl, show sigStaticCfg.effFnStaticDepth idSigWFinish = 1 from rfl]; exact Nat.le_trans (by decide : 1 ≤ 8) (Nat.le_add_left 8 _))
        (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.le_trans (by decide : 30 ≤ 820000) (Nat.le_add_left _ _))) _) 6) hStepFit)
        (by rw [hFn]; exact eval_sigWFinishFn (by decide) s stVal aOut hSt)
        (fun _ _ _ hp => by rcases hp with ⟨hC, hEncY, hLenY⟩; exact ⟨by simpa [addQCost_zero_id] using hC, hEncY, hLenY⟩) }

public theorem sigDriver1Spec_p (targetOrd : Nat) (S : Setup) (b : QueryBudget)
    (w n Q_A stepB bulkB qB heapB : Nat) (hw hw192 hnMin hS hStepFit) :
    (sigDriver1Spec targetOrd S b w n Q_A stepB bulkB qB heapB hw hw192 hnMin hS hStepFit).p =
      sigWitnessProg targetOrd S b := by unfold sigDriver1Spec; rfl

public theorem sigDriver1Spec_inS (targetOrd : Nat) (S : Setup) (b : QueryBudget)
    (w n Q_A stepB bulkB qB heapB : Nat) (hw hw192 hnMin hS hStepFit) :
    (sigDriver1Spec targetOrd S b w n Q_A stepB bulkB qB heapB hw hw192 hnMin hS hStepFit).inS =
      sigInSchema := by unfold sigDriver1Spec; rfl

public theorem sigDriver1Spec_advQS (targetOrd : Nat) (S : Setup) (b : QueryBudget)
    (w n Q_A stepB bulkB qB heapB : Nat) (hw hw192 hnMin hS hStepFit) :
    (sigDriver1Spec targetOrd S b w n Q_A stepB bulkB qB heapB hw hw192 hnMin hS hStepFit).advQS =
      keyIndQuerySchema S := by unfold sigDriver1Spec; rfl

public theorem sigDriver1Spec_advAS (targetOrd : Nat) (S : Setup) (b : QueryBudget)
    (w n Q_A stepB bulkB qB heapB : Nat) (hw hw192 hnMin hS hStepFit) :
    (sigDriver1Spec targetOrd S b w n Q_A stepB bulkB qB heapB hw hw192 hnMin hS hStepFit).advAS =
      keyIndRespSchema := by unfold sigDriver1Spec; rfl

public theorem sigDriver1Spec_outS (targetOrd : Nat) (S : Setup) (b : QueryBudget)
    (w n Q_A stepB bulkB qB heapB : Nat) (hw hw192 hnMin hS hStepFit) :
    (sigDriver1Spec targetOrd S b w n Q_A stepB bulkB qB heapB hw hw192 hnMin hS hStepFit).outS =
      sigOutSchema := by unfold sigDriver1Spec; rfl

public theorem sigDriver1Spec_advAMaxBits (targetOrd : Nat) (S : Setup) (b : QueryBudget)
    (w n Q_A stepB bulkB qB heapB : Nat) (hw hw192 hnMin hS hStepFit) :
    (sigDriver1Spec targetOrd S b w n Q_A stepB bulkB qB heapB hw hw192 hnMin hS hStepFit).advAMaxBits =
      n + shcrRespMaxBits := by unfold sigDriver1Spec; rfl

public theorem sigDriver1Spec_outMaxBits (targetOrd : Nat) (S : Setup) (b : QueryBudget)
    (w n Q_A stepB bulkB qB heapB : Nat) (hw hw192 hnMin hS hStepFit) :
    (sigDriver1Spec targetOrd S b w n Q_A stepB bulkB qB heapB hw hw192 hnMin hS hStepFit).outMaxBits =
      sigOutMaxBits n := by unfold sigDriver1Spec; rfl

public theorem sigDriver1Spec_maxAnsWords (targetOrd : Nat) (S : Setup) (b : QueryBudget)
    (w n Q_A stepB bulkB qB heapB : Nat) (hw hw192 hnMin hS hStepFit) :
    (sigDriver1Spec targetOrd S b w n Q_A stepB bulkB qB heapB hw hw192 hnMin hS hStepFit).maxAnsWords =
      shcrMaxAnsWords n := by unfold sigDriver1Spec; rfl

public theorem sigDriver1Spec_initId (targetOrd : Nat) (S : Setup) (b : QueryBudget)
    (w n Q_A stepB bulkB qB heapB : Nat) (hw hw192 hnMin hS hStepFit) :
    (sigDriver1Spec targetOrd S b w n Q_A stepB bulkB qB heapB hw hw192 hnMin hS hStepFit).initId =
      idSigWInit := by unfold sigDriver1Spec; rfl

public theorem sigDriver1Spec_handleId (targetOrd : Nat) (S : Setup) (b : QueryBudget)
    (w n Q_A stepB bulkB qB heapB : Nat) (hw hw192 hnMin hS hStepFit) :
    (sigDriver1Spec targetOrd S b w n Q_A stepB bulkB qB heapB hw hw192 hnMin hS hStepFit).handleId =
      idSigWHandle := by unfold sigDriver1Spec; rfl

public theorem sigDriver1Spec_finishId (targetOrd : Nat) (S : Setup) (b : QueryBudget)
    (w n Q_A stepB bulkB qB heapB : Nat) (hw hw192 hnMin hS hStepFit) :
    (sigDriver1Spec targetOrd S b w n Q_A stepB bulkB qB heapB hw hw192 hnMin hS hStepFit).finishId =
      idSigWFinish := by unfold sigDriver1Spec; rfl

public theorem sigDriver1Spec_callDepth (targetOrd : Nat) (S : Setup) (b : QueryBudget)
    (w n Q_A stepB bulkB qB heapB : Nat) (hw hw192 hnMin hS hStepFit) :
    (sigDriver1Spec targetOrd S b w n Q_A stepB bulkB qB heapB hw hw192 hnMin hS hStepFit).callDepth =
      sigCallDepth b := by unfold sigDriver1Spec; rfl

public theorem sigDriver1Spec_initCost (targetOrd : Nat) (S : Setup) (b : QueryBudget)
    (w n Q_A stepB bulkB qB heapB : Nat) (hw hw192 hnMin hS hStepFit) :
    (sigDriver1Spec targetOrd S b w n Q_A stepB bulkB qB heapB hw hw192 hnMin hS hStepFit).initCost =
      sigWInitCost := by unfold sigDriver1Spec; rfl

public theorem sigDriver1Spec_handleCost (targetOrd : Nat) (S : Setup) (b : QueryBudget)
    (w n Q_A stepB bulkB qB heapB : Nat) (hw hw192 hnMin hS hStepFit) :
    (sigDriver1Spec targetOrd S b w n Q_A stepB bulkB qB heapB hw hw192 hnMin hS hStepFit).handleCost =
      sigWHandleCost b (n + 2 ^ 18) := by unfold sigDriver1Spec; rfl

public theorem sigDriver1Spec_finishCost (targetOrd : Nat) (S : Setup) (b : QueryBudget)
    (w n Q_A stepB bulkB qB heapB : Nat) (hw hw192 hnMin hS hStepFit) :
    (sigDriver1Spec targetOrd S b w n Q_A stepB bulkB qB heapB hw hw192 hnMin hS hStepFit).finishCost =
      sigWFinishCost := by unfold sigDriver1Spec; rfl

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigWitnessDriver

