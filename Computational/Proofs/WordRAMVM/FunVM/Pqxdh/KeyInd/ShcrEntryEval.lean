/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrHandleAcceptEval -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKeyHandlersEval -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrSessHandlersEval -- proof-setup: allow-public-import
import VCVio.OracleComp.SimSemantics.SimulateQ

/-!
# SH-CR `FunVM` Dispatch (`66`) and Coroutine Entry Functions (`67..72`) Evaluation & Coupling

Evaluates `dispatchFn` (fn 66) with **split RO vs online `FCost` bounds** (`.roQuery` increments
`mOff` only with `c.q = 0` and `O(log(mOff + mOn + 1))` steps; online queries increment `mOn` only
with `c.q ≤ 18 * mOn + 11`), evaluates all 6 coroutine entry functions (`initFn`, `handle1Fn`,
`onHalt1Fn`, `resumeFn`, `handle2Fn`, `finishFn`, fns `67..72`), proves `FVal.fitsW` preservation
for inputs, states, and outputs, and couples every entry spec to `KeyInd1KeyActiveShallow` via
`EvalDistEq`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval

open OracleComp OracleSpec
open MainSecurity (BitCodec Fits)
open _root_.SignalPqxdh (Setup Bytes DRKey PrincipalEntry SpkBundleEntry OpkEntry PreKeyBundleInput
  HandshakeHdr SessionId KeyIndState KeyIndQuery KeyIndResponse keyIndSpec QueryBudget
  PrimQuery primSpec Primitives PrimBaseSpec primBaseImpl sampleScalar32 sampleBytes32)
open _root_.SignalPqxdh.Security (embedUnif evalHkdfOrRoPrim pqxdhKeyIndImplPrim)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open _root_.SignalPqxdh.Security.RoKem (ShCrState KeyIndShCrState PausedShCrData RecvKemRecord
  liftShCrBasePrim pqxdhKeyIndShCrPrimImpl tryPauseKeyIndQueryPrim postKemKeyIndPrim
  extractCollidingKemCtPrim finishKeyIndBasePrim applyShCrFinish)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow
  (pqxdhKeyIndShCrActivePrimImpl1Key)
open Computational.Proofs.WordRAMVM.FunVM.Syntax
  (FVal FVar FStmt FFunc FProg FEnv FCost OracleHandler evalFStmt mkCalleeEnv sampleBytes)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (AvlTree)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto
  (HandlesPrimOracle CryptoInstalled primQueryOp optToFVal bytesPairToFVal drKeyToFVal seqList)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg
  (idEvalRo idExtractColliding idFinishInitiate idHandleInitPrin idHandleCorruptIK idHandleGenSPK
   idHandleGenOPK idHandleInitiate idHandleAccept idHandleTestSess idHandleRevealSess
   idHandleRegisterKey idHandleRevealSpkSk idDispatch idShcrInit idShcrHandle1 idShcrOnHalt1
   idShcrResume idShcrHandle2 idShcrFinish
   effHasTb effTbVal effSIdx dispatchFn initFn handle1Fn onHalt1Fn resumeFn handle2Fn finishFn
   shcrFProg shcrFProg_hasAvlFns shcrFProg_cryptoInstalled shcrFProg_getElem_tail
   preKeyBundleToFVal handshakeHdrToFVal sessionIdToFVal keyIndQueryToFVal keyIndRespToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase
  (EvalOk PrimCostBounded bytesLen_le_encode_length
   shortAns_x25519Base_len shortAns_sigSign_len shortAns_kemKeyGen_len sampleBoolVM
   evalDistEq_simulateQ_sampleBytes_32 evalDistEq_simulateQ_sampleBoolVM
   prinEntryToFVal pausedToFVal ShcrVMState shcrVMStateToFVal bundleBytesLe hdrBytesLe ShcrVMInv
   drKeyToFVal_fitsW sessionIdToFVal_fitsW preKeyBundleToFVal_fitsW shcrVMStateToFVal_fitsW
   EnvAgrees RegMap rmGet rmSet rmGetList envAgrees_mkCalleeEnv
   evalOk_peel_regs evalOk_block_regs evalOk_call_regs evalOk_seq_randBytes_regs
   evalOk_ifTrue_true_regs evalOk_ifTrue_false_regs fuel_succ_of_add_le nv nle_trans)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers
  (EmitShort primUnitStep primUnitBulk primUnitHeap
   fcost_add_steps fcost_add_bulk fcost_add_q fcost_add_heap
   shcrFProg_get_evalRo shcrFProg_get_extractColliding simulateQ_primBaseImpl_embedUnif)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers
  (ShcrVMStructInv evalRoSpec evalDistEq_evalRoSpec
   extractCollidingSpec eval_extractCollidingFn simulateQ_extractCollidingSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrInitEval
  (stripProvHst eval_call_evalRo finishInitiateSpec eval_finishInitiateFn
   evalDistEq_finishInitiateSpec
   shcrFProg_get_finishInitiate shcrFProg_get_handleInitPrin shcrFProg_get_handleCorruptIK
   shcrFProg_get_handleGenSPK shcrFProg_get_handleGenOPK shcrFProg_get_handleInitiate
   shcrFProg_get_acceptFinish shcrFProg_get_handleAccept shcrFProg_get_handleTestSess
   shcrFProg_get_handleRevealSess shcrFProg_get_handleRegisterKey shcrFProg_get_handleRevealSpkSk)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrHandleInitEval
  (shcrContToFVal ShcrContOut shcrContApply PausedFresh
   handleInitiateSpec eval_handleInitiateFn
   evalDistEq_handleInitiateSpec_stage1 evalDistEq_handleInitiateSpec_stage2)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrAcceptPostRoEval (RespUsedInv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrHandleAcceptEval
  (handleAcceptSpec eval_handleAcceptFn evalDistEq_handleAcceptSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKeyHandlersEval
  (handleInitPrinSpec eval_handleInitPrinFn evalDistEq_handleInitPrinSpec
   handleCorruptIKSpec eval_handleCorruptIKFn evalDistEq_handleCorruptIKSpec
   handleGenSPKSpec eval_handleGenSPKFn evalDistEq_handleGenSPKSpec
   handleGenOPKSpec eval_handleGenOPKFn evalDistEq_handleGenOPKSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrSessHandlersEval
  (handleTestSessSpec eval_handleTestSessFn evalDistEq_handleTestSessSpec
   handleRevealSessSpec eval_handleRevealSessFn evalDistEq_handleRevealSessSpec
   handleRegisterKeySpec eval_handleRegisterKeyFn evalDistEq_handleRegisterKeySpec
   handleRevealSpkSkSpec eval_handleRevealSpkSkFn evalDistEq_handleRevealSpkSkSpec)

/-! ## 1. Program Lookups, Pure State, and Byte-Length Predicates -/

theorem shcrFProg_get_dispatch (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idDispatch]? = some dispatchFn := shcrFProg_getElem_tail tb? sIdx S b (k := 33) (by decide)
theorem shcrFProg_get_init (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idShcrInit]? = some initFn := shcrFProg_getElem_tail tb? sIdx S b (k := 34) (by decide)
theorem shcrFProg_get_handle1 (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idShcrHandle1]? = some handle1Fn := shcrFProg_getElem_tail tb? sIdx S b (k := 35) (by decide)
theorem shcrFProg_get_onHalt1 (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idShcrOnHalt1]? = some onHalt1Fn := shcrFProg_getElem_tail tb? sIdx S b (k := 36) (by decide)
theorem shcrFProg_get_resume (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idShcrResume]? = some resumeFn := shcrFProg_getElem_tail tb? sIdx S b (k := 37) (by decide)
theorem shcrFProg_get_handle2 (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idShcrHandle2]? = some handle2Fn := shcrFProg_getElem_tail tb? sIdx S b (k := 38) (by decide)
theorem shcrFProg_get_finish (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idShcrFinish]? = some finishFn := shcrFProg_getElem_tail tb? sIdx S b (k := 39) (by decide)

/-- Classifier separating offline `.roQuery` (`true`) from online `KeyIndQuery` (`false`). -/
@[expose] def isRoQuery {S : Setup} : KeyIndQuery S → Bool
  | .roQuery _ => true
  | _ => false

/-- Byte-length bound on every `Bytes` payload carried by a `KeyIndQuery`. -/
@[expose] def queryBytesLe {S : Setup} (B : Nat) : KeyIndQuery S → Prop
  | .initiateOPK _ _ b | .initiateNoOPK _ _ b => bundleBytesLe B b
  | .acceptOPK _ _ _ h | .acceptNoOPK _ _ _ h => hdrBytesLe B h
  | .roQuery s | .registerKey s => s.length ≤ B
  | _ => True

/-- Byte-length bound on every `Bytes` payload carried by a `KeyIndResponse`. -/
@[expose] def respBytesLe (B : Nat) : KeyIndResponse → Prop
  | .noneResp | .acceptFreshResp => True
  | .initPrinResp a b | .corrResp a b => a.length ≤ B ∧ b.length ≤ B
  | .pkResp pk | .spkSkResp pk => pk.length ≤ B
  | .bundleResp b => bundleBytesLe B b
  | .hdrResp h => hdrBytesLe B h
  | .initUnfreshResp k h =>
      k.rootKey.length ≤ B ∧ k.chainKey.length ≤ B ∧ k.pqrKey.length ≤ B ∧ hdrBytesLe B h
  | .drKeyResp k => k.rootKey.length ≤ B ∧ k.chainKey.length ≤ B ∧ k.pqrKey.length ≤ B
  | .dhSecretsResp a b c d =>
      (∀ x ∈ a, x.length ≤ B) ∧ (∀ x ∈ b, x.length ≤ B) ∧
      (∀ x ∈ c, x.length ≤ B) ∧ (∀ x ∈ d, x.length ≤ B)

/-- Tree-free abstract state for the 2-stage SH-CR coroutine driver (`ShcrVMState` minus `roTree`). -/
structure ShcrPureState (S : Setup) where
  hst      : KeyIndShCrState S
  chosenPk : Bytes
  paused?  : Option (SessionId S × PreKeyBundleInput × Nat × PrincipalEntry)
  chalSs   : Bytes
  chalCt   : Bytes

@[expose] def toPure {S : Setup} (vs : ShcrVMState S) : ShcrPureState S :=
  { hst := vs.hst, chosenPk := vs.chosenPk, paused? := vs.paused?, chalSs := vs.chalSs, chalCt := vs.chalCt }

@[expose] def ShcrPureState.toVM {S : Setup} (st : ShcrPureState S) (t : AvlTree) : ShcrVMState S :=
  { hst := st.hst, roTree := t, chosenPk := st.chosenPk, paused? := st.paused?, chalSs := st.chalSs, chalCt := st.chalCt }

@[expose] def shcrContApplyPure {S : Setup} (st : ShcrPureState S) :
    ShcrContOut S → (KeyIndResponse × ShcrPureState S) ⊕ (Bytes × ShcrPureState S)
  | .inl (resp, hst') => .inl (resp, { st with hst := hst' })
  | .inr p => .inr (p.2.1.pqspkB, { st with chosenPk := p.2.1.pqspkB, paused? := some p })

@[expose] def pauseUserIdx {S : Setup} : KeyIndQuery S → Nat
  | .initiateOPK u _ _ | .initiateNoOPK u _ _ => u.val
  | _ => 0

/-! ## 2. Wire-Length Extraction and `FVal.fitsW` Preservation -/

private theorem le_of_ble {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

private theorem fuel_succ {k fuel : Nat} (h : k + 1 ≤ fuel) : ∃ f', fuel = f' + 1 ∧ k ≤ f' :=
  ⟨fuel - 1, (Nat.sub_add_cancel (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le k)) h)).symm,
    Nat.le_sub_of_add_le h⟩

private theorem le_add_left_of_le {a b c : Nat} (h : a ≤ c) : a ≤ b + c :=
  Nat.le_trans h (Nat.le_add_left c b)

private theorem le_add_right_of_le {a b c : Nat} (h : a ≤ b) : a ≤ b + c :=
  Nat.le_trans h (Nat.le_add_right b c)

private theorem le_left_of_add {a b B : Nat} (h : a + b ≤ B) : a ≤ B :=
  Nat.le_trans (Nat.le_add_right a b) h

private theorem le_right_of_add {a b B : Nat} (h : a + b ≤ B) : b ≤ B :=
  Nat.le_trans (Nat.le_add_left b a) h

private theorem le_add_const_right {x y z c1 c2 d : Nat}
    (hx : x ≤ d) (hy : y ≤ z + c1) (hc : c1 + d ≤ c2) : x + y ≤ z + c2 := by
  rw [Nat.add_comm x y]
  exact Nat.le_trans (Nat.add_le_add hy hx) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hc z)

private theorem le_short14_maxB {n maxB : Nat} (h1 : n ≤ 2 ^ 14) (hB : 2 ^ 17 ≤ maxB) : n ≤ maxB :=
  Nat.le_trans h1 (Nat.le_trans (le_of_ble rfl) hB)

private theorem le_short16_maxB {n maxB : Nat} (h1 : n ≤ 2 ^ 16) (hB : 2 ^ 17 ≤ maxB) : n ≤ maxB :=
  Nat.le_trans h1 (Nat.le_trans (le_of_ble rfl) hB)

private theorem fits_of_le_pow32 {w n : Nat} (hw : 64 ≤ w) (hn : n ≤ 2 ^ 32) : Fits w n :=
  Nat.lt_of_le_of_lt hn (Nat.lt_of_lt_of_le (by decide : 2 ^ 32 < 2 ^ 64) (Nat.pow_le_pow_right Nat.zero_lt_two hw))

private theorem bytesLen_le_of_encode_le {bs : Bytes} {B : Nat}
    (h : (BitCodec.encode bs).length ≤ B) : bs.length ≤ B :=
  Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left bs.length (Nat.zero_lt_succ 8)) (Nat.le_succ _))
    (Nat.le_trans (bytesLen_le_encode_length bs) h)

theorem bundleBytesLe_of_encode_le {b : PreKeyBundleInput} {B : Nat}
    (h : (BitCodec.encode b).length ≤ B) : bundleBytesLe B b := by
  change (BitCodec.encode b.ikB ++ BitCodec.encode b.spkId ++ BitCodec.encode b.spkB ++
    BitCodec.encode b.spkSig ++ BitCodec.encode b.opkB? ++ BitCodec.encode b.pqspkId ++
    BitCodec.encode b.pqspkB ++ BitCodec.encode b.pqspkSig).length ≤ B at h
  simp only [List.length_append] at h
  have h7 := le_left_of_add h
  have h6 := le_left_of_add h7
  have h5 := le_left_of_add h6
  have h4 := le_left_of_add h5
  have h3 := le_left_of_add h4
  have h2 := le_left_of_add h3
  have h1 := le_left_of_add h2
  refine ⟨bytesLen_le_of_encode_le h1, bytesLen_le_of_encode_le (le_right_of_add h3),
    bytesLen_le_of_encode_le (le_right_of_add h4), fun p hp => ?_,
    bytesLen_le_of_encode_le (le_right_of_add h7), bytesLen_le_of_encode_le (le_right_of_add h)⟩
  have hO : (BitCodec.encode b.opkB?).length ≤ B := le_right_of_add h5
  rw [hp] at hO
  change (true :: (BitCodec.encode p.1 ++ BitCodec.encode p.2)).length ≤ B at hO
  simp only [List.length_cons, List.length_append] at hO
  exact bytesLen_le_of_encode_le (le_right_of_add (Nat.le_trans (Nat.le_succ _) hO))

theorem hdrBytesLe_of_encode_le {hdr : HandshakeHdr} {B : Nat}
    (h : (BitCodec.encode hdr).length ≤ B) : hdrBytesLe B hdr := by
  change (BitCodec.encode hdr.ikAPk ++ BitCodec.encode hdr.ekAPk ++ BitCodec.encode hdr.spkId ++
    BitCodec.encode hdr.opkId? ++ BitCodec.encode hdr.pqspkId ++ BitCodec.encode hdr.kemCt).length ≤ B at h
  simp only [List.length_append] at h
  have h2 := le_left_of_add (le_left_of_add (le_left_of_add (le_left_of_add h)))
  exact ⟨bytesLen_le_of_encode_le (le_left_of_add h2), bytesLen_le_of_encode_le (le_right_of_add h2),
    bytesLen_le_of_encode_le (le_right_of_add h)⟩

theorem queryBytesLe_of_encode_le {S : Setup} {B : Nat} {gq : KeyIndQuery S}
    (h : (BitCodec.encode gq).length ≤ B) : queryBytesLe B gq := by
  cases gq with
  | initiateOPK u i b =>
      change (BitCodec.encode (4 : Nat) ++ BitCodec.encode u ++ BitCodec.encode i ++ BitCodec.encode b).length ≤ B at h
      simp only [List.length_append] at h; exact bundleBytesLe_of_encode_le (le_right_of_add h)
  | initiateNoOPK u i b =>
      change (BitCodec.encode (5 : Nat) ++ BitCodec.encode u ++ BitCodec.encode i ++ BitCodec.encode b).length ≤ B at h
      simp only [List.length_append] at h; exact bundleBytesLe_of_encode_le (le_right_of_add h)
  | acceptOPK k j o hdr =>
      change (BitCodec.encode (6 : Nat) ++ BitCodec.encode k ++ BitCodec.encode j ++ BitCodec.encode o ++ BitCodec.encode hdr).length ≤ B at h
      simp only [List.length_append] at h; exact hdrBytesLe_of_encode_le (le_right_of_add h)
  | acceptNoOPK k j l hdr =>
      change (BitCodec.encode (7 : Nat) ++ BitCodec.encode k ++ BitCodec.encode j ++ BitCodec.encode l ++ BitCodec.encode hdr).length ≤ B at h
      simp only [List.length_append] at h; exact hdrBytesLe_of_encode_le (le_right_of_add h)
  | roQuery s =>
      change (BitCodec.encode (9 : Nat) ++ BitCodec.encode s).length ≤ B at h
      simp only [List.length_append] at h; exact bytesLen_le_of_encode_le (le_right_of_add h)
  | registerKey sk =>
      change (BitCodec.encode (12 : Nat) ++ BitCodec.encode sk).length ≤ B at h
      simp only [List.length_append] at h; exact bytesLen_le_of_encode_le (le_right_of_add h)
  | _ => trivial

theorem bytesPair_len_of_encode_le {B : Nat} {p : Bytes × Bytes}
    (h : (BitCodec.encode p).length ≤ B) : p.1.length ≤ B ∧ p.2.length ≤ B := by
  change (BitCodec.encode p.1 ++ BitCodec.encode p.2).length ≤ B at h
  simp only [List.length_append] at h
  exact ⟨bytesLen_le_of_encode_le (le_left_of_add h), bytesLen_le_of_encode_le (le_right_of_add h)⟩

theorem handshakeHdrToFVal_fitsW {w maxB : Nat} (hw : 64 ≤ w) (hB : Fits w maxB)
    {hdr : HandshakeHdr} (hh : hdrBytesLe maxB hdr) : (handshakeHdrToFVal hdr).fitsW w := by
  have f2 := fits_of_le_pow32 hw (by decide : 2 ≤ 2 ^ 32)
  have fU : ∀ u : UInt32, Fits w u.toNat := fun u => fits_of_le_pow32 hw (Nat.le_of_lt u.toBitVec.isLt)
  have hOpt : (optToFVal (fun u : UInt32 => FVal.nat u.toNat) hdr.opkId?).fitsW w := by
    cases hdr.opkId? with
    | none => exact ⟨fits_of_le_pow32 hw (by decide : 0 ≤ 2 ^ 32), trivial⟩
    | some u => exact ⟨fits_of_le_pow32 hw (by decide : 1 ≤ 2 ^ 32), fU u⟩
  exact ⟨f2, Nat.lt_of_le_of_lt hh.1 hB, ⟨f2, Nat.lt_of_le_of_lt hh.2.1 hB,
    ⟨f2, fU hdr.spkId, ⟨f2, hOpt, ⟨f2, fU hdr.pqspkId, Nat.lt_of_le_of_lt hh.2.2 hB, trivial⟩,
      trivial⟩, trivial⟩, trivial⟩, trivial⟩

theorem bytesPairToFVal_fitsW {w maxB : Nat} (hw : 64 ≤ w) (hB : Fits w maxB)
    {p : Bytes × Bytes} (h1 : p.1.length ≤ maxB) (h2 : p.2.length ≤ maxB) :
    (bytesPairToFVal p).fitsW w :=
  ⟨fits_of_le_pow32 hw (by decide : 2 ≤ 2 ^ 32), Nat.lt_of_le_of_lt h1 hB, Nat.lt_of_le_of_lt h2 hB, trivial⟩

theorem keyIndQueryToFVal_fitsW {S : Setup} {w maxB : Nat} (hw : 64 ≤ w) (hS : SetupFits32 S)
    (hB : Fits w maxB) {gq : KeyIndQuery S} (hQ : queryBytesLe maxB gq) :
    (keyIndQueryToFVal gq).fitsW w := by
  have f2 := fits_of_le_pow32 hw (le_of_ble rfl : 2 ≤ 2 ^ 32)
  have fT : ∀ t ≤ 13, Fits w t := fun t ht => fits_of_le_pow32 hw (Nat.le_trans ht (le_of_ble rfl : 13 ≤ 2 ^ 32))
  have fF : ∀ {N : Nat} (hN : N ≤ 2 ^ 32) (x : Fin N), Fits w x.val :=
    fun hN x => fits_of_le_pow32 hw (Nat.le_trans (Nat.le_of_lt x.isLt) hN)
  cases gq with
  | initPrin u => exact ⟨fT 0 (le_of_ble rfl), fF hS.1 u⟩
  | corruptIK u => exact ⟨fT 1 (le_of_ble rfl), fF hS.1 u⟩
  | genSPK u j => exact ⟨fT 2 (le_of_ble rfl), f2, fF hS.1 u, fF hS.2.1 j, trivial⟩
  | genOPK u j o => exact ⟨fT 3 (le_of_ble rfl), f2, fF hS.1 u, ⟨f2, fF hS.2.1 j, fF hS.2.2.1 o, trivial⟩, trivial⟩
  | initiateOPK u i b => exact ⟨fT 4 (le_of_ble rfl), f2, fF hS.1 u, ⟨f2, fF hS.2.2.2.2.1 i, preKeyBundleToFVal_fitsW hw hB hQ, trivial⟩, trivial⟩
  | initiateNoOPK u i b => exact ⟨fT 5 (le_of_ble rfl), f2, fF hS.1 u, ⟨f2, fF hS.2.2.2.2.2 i, preKeyBundleToFVal_fitsW hw hB hQ, trivial⟩, trivial⟩
  | acceptOPK k j o hdr => exact ⟨fT 6 (le_of_ble rfl), f2, fF hS.1 k, ⟨f2, fF hS.2.1 j, ⟨f2, fF hS.2.2.1 o, handshakeHdrToFVal_fitsW hw hB hQ, trivial⟩, trivial⟩, trivial⟩
  | acceptNoOPK k j l hdr => exact ⟨fT 7 (le_of_ble rfl), f2, fF hS.1 k, ⟨f2, fF hS.2.1 j, ⟨f2, fF hS.2.2.2.1 l, handshakeHdrToFVal_fitsW hw hB hQ, trivial⟩, trivial⟩, trivial⟩
  | testSession sid => exact ⟨fT 8 (le_of_ble rfl), sessionIdToFVal_fitsW hw hS sid⟩
  | roQuery s => exact ⟨fT 9 (le_of_ble rfl), Nat.lt_of_le_of_lt hQ hB⟩
  | revealDhSecrets => exact ⟨fT 10 (le_of_ble rfl), trivial⟩
  | revealSessionKey sid => exact ⟨fT 11 (le_of_ble rfl), sessionIdToFVal_fitsW hw hS sid⟩
  | registerKey sk => exact ⟨fT 12 (le_of_ble rfl), Nat.lt_of_le_of_lt hQ hB⟩
  | revealSpkSk u j => exact ⟨fT 13 (le_of_ble rfl), f2, fF hS.1 u, fF hS.2.1 j, trivial⟩

theorem keyIndRespToFVal_fitsW {w maxB : Nat} (hw : 64 ≤ w) (hB : Fits w maxB)
    {resp : KeyIndResponse} (hR : respBytesLe maxB resp) : (keyIndRespToFVal resp).fitsW w := by
  have f2 := fits_of_le_pow32 hw (le_of_ble rfl : 2 ≤ 2 ^ 32)
  have fT : ∀ t ≤ 10, Fits w t := fun t ht => fits_of_le_pow32 hw (Nat.le_trans ht (le_of_ble rfl : 10 ≤ 2 ^ 32))
  have fL : ∀ (xs : List Bytes), (∀ x ∈ xs, x.length ≤ maxB) → FVal.fitsWList w (xs.map FVal.bytes) := by
    intro xs hxs; rw [FVal.fitsWList_iff]; intro v hv
    rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩; exact Nat.lt_of_le_of_lt (hxs x hx) hB
  cases resp with
  | noneResp => exact ⟨fT 0 (le_of_ble rfl), trivial⟩
  | initPrinResp a b => exact ⟨fT 1 (le_of_ble rfl), f2, Nat.lt_of_le_of_lt hR.1 hB, Nat.lt_of_le_of_lt hR.2 hB, trivial⟩
  | pkResp pk => exact ⟨fT 2 (le_of_ble rfl), Nat.lt_of_le_of_lt hR hB⟩
  | corrResp a b => exact ⟨fT 3 (le_of_ble rfl), f2, Nat.lt_of_le_of_lt hR.1 hB, Nat.lt_of_le_of_lt hR.2 hB, trivial⟩
  | bundleResp b => exact ⟨fT 4 (le_of_ble rfl), preKeyBundleToFVal_fitsW hw hB hR⟩
  | hdrResp h => exact ⟨fT 5 (le_of_ble rfl), handshakeHdrToFVal_fitsW hw hB hR⟩
  | initUnfreshResp k h => exact ⟨fT 6 (le_of_ble rfl), f2, drKeyToFVal_fitsW hw hB hR.1 hR.2.1 hR.2.2.1, handshakeHdrToFVal_fitsW hw hB hR.2.2.2, trivial⟩
  | acceptFreshResp => exact ⟨fT 7 (le_of_ble rfl), trivial⟩
  | drKeyResp k => exact ⟨fT 8 (le_of_ble rfl), drKeyToFVal_fitsW hw hB hR.1 hR.2.1 hR.2.2⟩
  | dhSecretsResp a b c d => exact ⟨fT 9 (le_of_ble rfl), f2, fL a hR.1, ⟨f2, fL b hR.2.1, ⟨f2, fL c hR.2.2.1, fL d hR.2.2.2, trivial⟩, trivial⟩, trivial⟩
  | spkSkResp sk => exact ⟨fT 10 (le_of_ble rfl), Nat.lt_of_le_of_lt hR hB⟩

theorem shcrContToFVal_fitsW {S : Setup} {w mOn mOff maxB : Nat} (hw : 64 ≤ w)
    (hS : SetupFits32 S) (hB : Fits w maxB) (hM : Fits w (mOn + mOff + 1))
    {out : (ShcrVMState S × KeyIndResponse) ⊕ (ShcrVMState S × Bytes)}
    (hOut : match out with
      | .inl (vs, resp) => ShcrVMInv S mOn mOff maxB vs ∧ respBytesLe maxB resp
      | .inr (vs, pk) => ShcrVMInv S mOn mOff maxB vs ∧ pk.length ≤ maxB) :
    (shcrContToFVal out).fitsW w := by
  have f2 := fits_of_le_pow32 hw (by decide : 2 ≤ 2 ^ 32)
  cases out with
  | inl _ => exact ⟨fits_of_le_pow32 hw (by decide : 0 ≤ 2 ^ 32), f2, shcrVMStateToFVal_fitsW hw hS hB hM hOut.1, keyIndRespToFVal_fitsW hw hB hOut.2, trivial⟩
  | inr _ => exact ⟨fits_of_le_pow32 hw (by decide : 1 ≤ 2 ^ 32), f2, shcrVMStateToFVal_fitsW hw hS hB hM hOut.1, Nat.lt_of_le_of_lt hOut.2 hB, trivial⟩

/-! ## 3. Support-Based Preservation of `RespUsedInv`, Metadata, and `respBytesLe` -/

private theorem evalOk_strengthen_support {ι : Type} {W : OracleSpec ι}
    {oracleSem : OracleHandler W} {p : FProg} {fuel : Nat} {s : FStmt} {env : FEnv}
    {α : Type} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop} {P : α → Prop}
    (h : EvalOk oracleSem p fuel s env comp post) (hP : ∀ a ∈ support comp, P a) :
    EvalOk oracleSem p fuel s env comp (fun a e c => post a e c ∧ P a) := by
  rcases h with ⟨m, hm1, hm2, hm3⟩
  refine ⟨m, hm1, fun t ht => ⟨hm2 t ht, hP t.1 ?_⟩, hm3⟩
  rw [← hm1, support_map]; exact ⟨t, ht, rfl⟩

private theorem evalDistEq_of_eq {α : Type} {a b : ProbComp α} (h : a = b) : EvalDistEq a b :=
  h ▸ EvalDistEq.refl a

private theorem respUsedInv_of_eq {S : Setup} {vs vs' : ShcrVMState S}
    (h1 : vs'.hst.base.respSessions = vs.hst.base.respSessions)
    (h2 : vs'.hst.base.usedRecvOPK = vs.hst.base.usedRecvOPK)
    (h3 : vs'.hst.base.usedRecvNoOPK = vs.hst.base.usedRecvNoOPK) (hRU : RespUsedInv vs) :
    RespUsedInv vs' := fun r hr => by rw [h1] at hr; rw [h2, h3]; exact hRU r hr

private theorem respUsedInv_of_sid_sub {S : Setup} {vs vs' : ShcrVMState S}
    (h1 : ∀ r ∈ vs'.hst.base.respSessions, ∃ r0 ∈ vs.hst.base.respSessions, r.sid = r0.sid)
    (h2 : vs'.hst.base.usedRecvOPK = vs.hst.base.usedRecvOPK)
    (h3 : vs'.hst.base.usedRecvNoOPK = vs.hst.base.usedRecvNoOPK) (hRU : RespUsedInv vs) :
    RespUsedInv vs' := fun r hr => by rcases h1 r hr with ⟨r0, hr0, hs⟩; rw [hs, h2, h3]; exact hRU r0 hr0

private theorem mem_support_bind {ι : Type} {W : OracleSpec ι} {α β : Type}
    {m : OracleComp W α} {f : α → OracleComp W β} {b : β}
    (h : b ∈ support (m >>= f)) : ∃ a ∈ support m, b ∈ support (f a) := by
  rw [support_bind] at h
  rcases Set.mem_iUnion.mp h with ⟨a, ha⟩
  rcases Set.mem_iUnion.mp ha with ⟨h1, h2⟩
  exact ⟨a, h1, h2⟩

private theorem mem_support_map {ι : Type} {W : OracleSpec ι} {α β : Type}
    {f : α → β} {m : OracleComp W α} {b : β}
    (h : b ∈ support (f <$> m)) : ∃ a ∈ support m, f a = b := by
  rw [support_map] at h; exact h

private theorem mem_support_pure {ι : Type} {W : OracleSpec ι} {α : Type} {a b : α}
    (h : b ∈ support (pure (f := OracleComp W) a)) : b = a := by
  rw [support_pure] at h; exact h

private theorem ite_true_eq {α : Type} {a b : α} : (if true = true then a else b) = a := rfl
private theorem ite_false_eq {α : Type} {a b : α} : (if false = true then a else b) = b := rfl

private theorem support_finishInitiateSpec_aux {ι : Type} {W : OracleSpec ι} {S : Setup}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {vs : ShcrVMState S} {sid : SessionId S} {bundle : PreKeyBundleInput} {uEntry : PrincipalEntry}
    {ekASk ss kemCt : Bytes} {res : KeyIndResponse × KeyIndShCrState S}
    (hMem : res ∈ support (finishInitiateSpec emitPrim vs sid bundle uEntry ekASk ss kemCt)) :
    res.2.base.respSessions = vs.hst.base.respSessions ∧
    res.2.base.usedRecvOPK = vs.hst.base.usedRecvOPK ∧
    res.2.base.usedRecvNoOPK = vs.hst.base.usedRecvNoOPK ∧
    res.2.targetPk = vs.hst.targetPk ∧ res.2.targetSk = vs.hst.targetSk ∧
    res.2.targetBIdx? = vs.hst.targetBIdx? ∧
    (∃ s ∈ res.2.base.sessions, res.1 = .hdrResp s.hdr ∨ res.1 = .initUnfreshResp s.drKeyReal s.hdr) := by
  unfold finishInitiateSpec at hMem
  rcases mem_support_bind hMem with ⟨_, _, hMem⟩
  rcases mem_support_bind hMem with ⟨_, _, hMem⟩
  rcases mem_support_bind hMem with ⟨_, _, hMem⟩
  rcases mem_support_bind hMem with ⟨_, _, hMem⟩
  cases hOpk : bundle.opkB? <;> (
    rw [hOpk] at hMem; dsimp only at hMem
    rcases mem_support_bind hMem with ⟨_, _, hMem⟩
    rcases mem_support_bind hMem with ⟨⟨_, _⟩, _, hMem⟩
    rcases mem_support_bind hMem with ⟨peer?, _, hMem⟩
    rcases mem_support_bind hMem with ⟨found?, _, hMem⟩
    cases found? <;> (
      dsimp only at hMem
      rcases mem_support_bind hMem with ⟨_, _, hMem⟩
      rcases mem_support_pure hMem with rfl
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, _, List.mem_cons_self, by cases peer? <;> simp [applyShCrFinish]⟩))

private theorem support_handleInitiateSpec_aux {ι : Type} {W : OracleSpec ι} {S : Setup}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {sIdxEff : Nat} {vs : ShcrVMState S} {isOpk canPause : Bool} {sid : SessionId S}
    {u : Fin S.N_id} {bundle : PreKeyBundleInput} {res : ShcrContOut S}
    (hMem : res ∈ support (handleInitiateSpec emitPrim sIdxEff vs isOpk canPause sid u bundle)) :
    (canPause = false → ∃ p, res = .inl p) ∧
    (∀ r h, res = .inl (r, h) →
      h.base.respSessions = vs.hst.base.respSessions ∧ h.base.usedRecvOPK = vs.hst.base.usedRecvOPK ∧
      h.base.usedRecvNoOPK = vs.hst.base.usedRecvNoOPK ∧ h.targetPk = vs.hst.targetPk ∧
      h.targetSk = vs.hst.targetSk ∧ h.targetBIdx? = vs.hst.targetBIdx? ∧
      (r = .noneResp ∨ ∃ s ∈ h.base.sessions, r = .hdrResp s.hdr ∨ r = .initUnfreshResp s.drKeyReal s.hdr)) := by
  have hNone : ∀ {x : ShcrContOut S}, x ∈ support (pure (f := OracleComp (unifSpec + W)) (Sum.inl (KeyIndResponse.noneResp, vs.hst))) →
      (canPause = false → ∃ p, x = .inl p) ∧ (∀ r h, x = .inl (r, h) →
        h.base.respSessions = vs.hst.base.respSessions ∧ h.base.usedRecvOPK = vs.hst.base.usedRecvOPK ∧
        h.base.usedRecvNoOPK = vs.hst.base.usedRecvNoOPK ∧ h.targetPk = vs.hst.targetPk ∧
        h.targetSk = vs.hst.targetSk ∧ h.targetBIdx? = vs.hst.targetBIdx? ∧
        (r = .noneResp ∨ ∃ s ∈ h.base.sessions, r = .hdrResp s.hdr ∨ r = .initUnfreshResp s.drKeyReal s.hdr)) := by
    intro x hx; rcases mem_support_pure hx with rfl
    exact ⟨fun _ => ⟨_, rfl⟩, fun _ _ hr => by cases hr; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl⟩⟩
  unfold handleInitiateSpec at hMem
  cases h1 : (if isOpk = true then bundle.opkB?.isSome else !bundle.opkB?.isSome) with
  | false => rw [h1, ite_false_eq] at hMem; exact hNone hMem
  | true =>
    rw [h1, ite_true_eq] at hMem
    split at hMem
    · exact hNone hMem
    · cases hU : vs.hst.base.principals.find? (fun e => e.1 == u.val) with
      | none => rw [hU] at hMem; exact hNone hMem
      | some pe =>
          rw [hU] at hMem; rcases mem_support_bind hMem with ⟨koskOk, _, hMem⟩
          split at hMem
          · exact hNone hMem
          · rcases mem_support_bind hMem with ⟨_, _, hMem⟩
            rcases mem_support_bind hMem with ⟨sigOk, _, hMem⟩
            split at hMem
            · exact hNone hMem
            · split at hMem
              · next hP =>
                rcases mem_support_pure hMem with rfl
                exact ⟨fun hcp => by simp [hcp] at hP, fun _ _ hr => by cases hr⟩
              · rcases mem_support_bind hMem with ⟨_, _, hMem⟩
                rcases mem_support_bind hMem with ⟨_, _, hMem⟩
                rcases mem_support_bind hMem with ⟨encRes, _, hMem⟩
                cases encRes with
                | none =>
                    rcases mem_support_pure hMem with rfl
                    exact ⟨fun _ => ⟨_, rfl⟩, fun _ _ hr => by cases hr; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl⟩⟩
                | some _ =>
                    rcases mem_support_map hMem with ⟨x, hx, rfl⟩
                    have hF := support_finishInitiateSpec_aux hx
                    exact ⟨fun _ => ⟨_, rfl⟩, fun _ _ hr => by cases hr; exact ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1, Or.inr hF.2.2.2.2.2.2⟩⟩

private theorem support_handleAcceptSpec_aux {ι : Type} {W : OracleSpec ι} {S : Setup}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {vs : ShcrVMState S} {isOpk : Bool} {k : Fin S.N_id} {j : Fin S.N_recv} {thirdVal : Nat}
    {sid : SessionId S} {hdr : HandshakeHdr} {res : KeyIndResponse × KeyIndShCrState S}
    (hMem : res ∈ support (handleAcceptSpec emitPrim vs isOpk k j thirdVal sid hdr)) :
    res.2.targetPk = vs.hst.targetPk ∧ res.2.targetSk = vs.hst.targetSk ∧
    res.2.targetBIdx? = vs.hst.targetBIdx? ∧
    (res.1 = .noneResp ∨ res.1 = .acceptFreshResp ∨ ∃ r ∈ res.2.base.respSessions, res.1 = .drKeyResp r.drKeyReal) := by
  have hNone : ∀ {x : KeyIndResponse × KeyIndShCrState S},
      x ∈ support (pure (f := OracleComp (unifSpec + W)) (KeyIndResponse.noneResp, vs.hst)) →
      x.2.targetPk = vs.hst.targetPk ∧ x.2.targetSk = vs.hst.targetSk ∧
      x.2.targetBIdx? = vs.hst.targetBIdx? ∧
      (x.1 = .noneResp ∨ x.1 = .acceptFreshResp ∨ ∃ r ∈ x.2.base.respSessions, x.1 = .drKeyResp r.drKeyReal) := by
    intro x hx; rcases mem_support_pure hx with rfl; exact ⟨rfl, rfl, rfl, Or.inl rfl⟩
  unfold handleAcceptSpec at hMem
  split at hMem; · exact hNone hMem
  cases h2 : (if isOpk = true then vs.hst.base.usedRecvOPK else vs.hst.base.usedRecvNoOPK).contains (k.val, j.val, thirdVal) with
  | true => rw [h2, ite_true_eq] at hMem; exact hNone hMem
  | false =>
  rw [h2, ite_false_eq] at hMem
  rcases mem_support_bind hMem with ⟨koskOk, _, hMem⟩
  split at hMem; · exact hNone hMem
  cases h4 : vs.hst.base.principals.find? (fun p => p.1 == k.val) with
  | none => rw [h4] at hMem; exact hNone hMem
  | some pe =>
      rw [h4] at hMem; dsimp only at hMem
      cases h5 : vs.hst.base.spkBundles.find? (fun p => p.1 == (k.val, j.val)) with
      | none => rw [h5] at hMem; exact hNone hMem
      | some se =>
          rw [h5] at hMem; dsimp only at hMem
          cases h6 : ShcrHandleAcceptEval.acceptOpkLookup vs isOpk k.val j.val thirdVal with
          | none => rw [h6] at hMem; exact hNone hMem
          | some oEntry? =>
              rw [h6] at hMem; dsimp only at hMem
              split at hMem; · exact hNone hMem
              unfold ShcrAcceptPostRoEval.acceptFinishSpec at hMem
              rcases mem_support_bind hMem with ⟨canon, _, hMem⟩
              split at hMem; · exact hNone hMem
              rcases mem_support_bind hMem with ⟨dh1, _, hMem⟩
              split at hMem; · exact hNone hMem
              rcases mem_support_bind hMem with ⟨dh2, _, hMem⟩
              split at hMem; · exact hNone hMem
              rcases mem_support_bind hMem with ⟨dh3, _, hMem⟩
              cases hd3 : (dh3 == List.replicate 32 0) with
              | true => rw [hd3, ite_true_eq] at hMem; exact hNone hMem
              | false =>
              rw [hd3, ite_false_eq] at hMem
              rcases mem_support_bind hMem with ⟨p4, _, hMem⟩
              cases hp4 : (!p4.1) with
              | true => rw [hp4, ite_true_eq] at hMem; exact hNone hMem
              | false =>
              rw [hp4, ite_false_eq] at hMem
              rcases mem_support_bind hMem with ⟨decRes, _, hMem⟩
              cases decRes with
              | none => exact hNone hMem
              | some ss =>
                  rcases mem_support_bind hMem with ⟨⟨dk, roCache'⟩, _, hMem⟩
                  rcases mem_support_bind hMem with ⟨sender?, _, hMem⟩
                  rcases mem_support_bind hMem with ⟨found?, _, hMem⟩
                  rcases mem_support_bind hMem with ⟨drKeyRand, _, hMem⟩
                  rcases mem_support_pure hMem with rfl
                  dsimp only [ShcrAcceptPostRoEval.mkAcceptBase, ShcrAcceptPostRoEval.mkAcceptRespEntry]
                  cases sender?.isSome with
                  | true => exact ⟨rfl, rfl, rfl, Or.inr (Or.inl rfl)⟩
                  | false => exact ⟨rfl, rfl, rfl, Or.inr (Or.inr ⟨_, List.mem_cons_self, rfl⟩)⟩

private theorem support_handleInitPrinSpec_aux {ι : Type} {W : OracleSpec ι} {S : Setup}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {vs : ShcrVMState S} {u : Fin S.N_id} {res : KeyIndResponse × KeyIndShCrState S}
    (hMem : res ∈ support (handleInitPrinSpec emitPrim vs u)) :
    res.2.base.respSessions = vs.hst.base.respSessions ∧ res.2.targetPk = vs.hst.targetPk ∧
    res.2.targetSk = vs.hst.targetSk ∧ res.2.targetBIdx? = vs.hst.targetBIdx? ∧
    (∀ {maxB}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → respBytesLe maxB res.1) := by
  unfold handleInitPrinSpec at hMem; split at hMem
  · simp only [support_pure, Set.mem_singleton_iff] at hMem; rcases hMem with rfl; exact ⟨rfl, rfl, rfl, rfl, fun _ _ => trivial⟩
  · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hMem
    rcases hMem with ⟨_, _, pk, hPk, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, fun hES hB => let hL := shortAns_x25519Base_len (hES _ pk hPk); ⟨le_short14_maxB hL hB, le_short14_maxB hL hB⟩⟩

private theorem support_handleCorruptIKSpec_aux {ι : Type} {W : OracleSpec ι} {S : Setup}
    {vs : ShcrVMState S} {u : Fin S.N_id} {res : KeyIndResponse × KeyIndShCrState S}
    (hMem : res ∈ support (handleCorruptIKSpec (W := W) vs u)) :
    res.2.base.respSessions = vs.hst.base.respSessions ∧ res.2.targetPk = vs.hst.targetPk ∧
    res.2.targetSk = vs.hst.targetSk ∧ res.2.targetBIdx? = vs.hst.targetBIdx? ∧
    (∀ {mOn mOff maxB}, ShcrVMInv S mOn mOff maxB vs → respBytesLe maxB res.1) := by
  unfold handleCorruptIKSpec at hMem
  cases hF : vs.hst.base.principals.find? (fun e => e.1 == u.val) <;> rw [hF] at hMem <;>
    simp only [support_pure, Set.mem_singleton_iff] at hMem <;> rcases hMem with rfl
  · exact ⟨rfl, rfl, rfl, rfl, fun _ => trivial⟩
  · exact ⟨rfl, rfl, rfl, rfl, fun hInv => let hL := (hInv.prinBytes _ (List.mem_of_find?_eq_some hF)).1; ⟨hL, hL⟩⟩

private theorem support_handleGenSPKSpec_aux {ι : Type} {W : OracleSpec ι} {S : Setup}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {hasTb : Bool} {tbVal : Nat} {vs : ShcrVMState S} {u : Fin S.N_id} {j : Fin S.N_recv}
    {res : KeyIndResponse × KeyIndShCrState S}
    (hMem : res ∈ support (handleGenSPKSpec emitPrim hasTb tbVal vs u j)) :
    res.2.base.respSessions = vs.hst.base.respSessions ∧ res.2.targetPk = vs.hst.targetPk ∧
    res.2.targetSk = vs.hst.targetSk ∧ res.2.targetBIdx? = vs.hst.targetBIdx? ∧
    (∀ {mOn mOff maxB}, EmitShort emitPrim → ShcrVMInv S mOn mOff maxB vs → respBytesLe maxB res.1) := by
  unfold handleGenSPKSpec at hMem; split at hMem
  · rcases mem_support_pure hMem with rfl; exact ⟨rfl, rfl, rfl, rfl, fun _ _ => trivial⟩
  cases h2 : vs.hst.base.principals.find? (fun e => e.1 == u.val) with
  | none => rw [h2] at hMem; rcases mem_support_pure hMem with rfl; exact ⟨rfl, rfl, rfl, rfl, fun _ _ => trivial⟩
  | some pe =>
      rw [h2] at hMem
      rcases mem_support_bind hMem with ⟨_, _, hMem⟩
      rcases mem_support_bind hMem with ⟨spkPk, hSpkPk, hMem⟩
      rcases mem_support_bind hMem with ⟨_, _, hMem⟩
      rcases mem_support_bind hMem with ⟨spkSig, hSpkSig, hMem⟩
      rcases mem_support_bind hMem with ⟨kp, hKp, hMem⟩
      rcases mem_support_bind hMem with ⟨_, _, hMem⟩
      rcases mem_support_bind hMem with ⟨pqSig, hPqSig, hMem⟩
      rcases mem_support_pure hMem with rfl
      refine ⟨rfl, rfl, rfl, rfl, fun {mOn mOff maxB} hES hInv => ?_⟩
      have hB := hInv.maxBGe; have hIk := (hInv.prinBytes pe (List.mem_of_find?_eq_some h2)).2
      have hSpkL := shortAns_x25519Base_len (hES _ spkPk hSpkPk)
      have hSig1 := shortAns_sigSign_len (hES _ spkSig hSpkSig)
      have hSig2 := shortAns_sigSign_len (hES _ pqSig hPqSig)
      have hPqPk : kp.1.length ≤ maxB := by
        split at hKp
        · rcases mem_support_pure hKp with rfl; exact hInv.metaBytes.1
        · unfold ShcrKoskHelpers.sampleKemKeyGenSpec at hKp
          rcases mem_support_bind hKp with ⟨_, _, hKp⟩
          exact le_short14_maxB (shortAns_kemKeyGen_len (hES _ kp hKp)).1 hB
      dsimp only [respBytesLe, bundleBytesLe]
      exact ⟨hIk, le_short14_maxB hSpkL hB, le_short14_maxB hSig1 hB, fun _ h => (by cases h), hPqPk, le_short14_maxB hSig2 hB⟩

private theorem support_handleGenOPKSpec_aux {ι : Type} {W : OracleSpec ι} {S : Setup}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {vs : ShcrVMState S} {u : Fin S.N_id} {j : Fin S.N_recv} {o : Fin S.N_opk}
    {res : KeyIndResponse × KeyIndShCrState S}
    (hMem : res ∈ support (handleGenOPKSpec emitPrim vs u j o)) :
    res.2.base.respSessions = vs.hst.base.respSessions ∧ res.2.targetPk = vs.hst.targetPk ∧
    res.2.targetSk = vs.hst.targetSk ∧ res.2.targetBIdx? = vs.hst.targetBIdx? ∧
    (∀ {maxB}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → respBytesLe maxB res.1) := by
  unfold handleGenOPKSpec at hMem; split at hMem
  · simp only [support_pure, Set.mem_singleton_iff] at hMem; rcases hMem with rfl; exact ⟨rfl, rfl, rfl, rfl, fun _ _ => trivial⟩
  · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hMem
    rcases hMem with ⟨_, _, pk, hPk, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, fun hES hB => le_short14_maxB (shortAns_x25519Base_len (hES _ pk hPk)) hB⟩

private theorem support_handleTestSessSpec_aux {ι : Type} {W : OracleSpec ι} {S : Setup}
    {vs : ShcrVMState S} {sid : SessionId S} {res : KeyIndResponse × KeyIndShCrState S}
    (hMem : res ∈ support (handleTestSessSpec (W := W) vs sid)) :
    (∀ r ∈ res.2.base.respSessions, ∃ r0 ∈ vs.hst.base.respSessions, r.sid = r0.sid) ∧
    res.2.targetPk = vs.hst.targetPk ∧ res.2.targetSk = vs.hst.targetSk ∧
    res.2.targetBIdx? = vs.hst.targetBIdx? ∧
    (∀ {mOn mOff maxB}, ShcrVMInv S mOn mOff maxB vs → respBytesLe maxB res.1) := by
  unfold handleTestSessSpec at hMem
  cases h1 : vs.hst.base.sessions.find? (fun e => e.sid == sid) with
  | some e =>
      rw [h1] at hMem; dsimp only at hMem
      split at hMem <;> simp only [support_pure, Set.mem_singleton_iff] at hMem <;> rcases hMem with rfl
      · refine ⟨fun r hr => ⟨r, hr, rfl⟩, rfl, rfl, rfl, fun hInv => ?_⟩
        have hs := hInv.sessBytes e (List.mem_of_find?_eq_some h1)
        cases vs.hst.base.secb <;> dsimp only [respBytesLe, Bool.false_eq_true, ↓reduceIte]
        · exact ⟨hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2⟩
        · exact ⟨hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1⟩
      · exact ⟨fun r hr => ⟨r, hr, rfl⟩, rfl, rfl, rfl, fun _ => trivial⟩
  | none =>
      rw [h1] at hMem; dsimp only at hMem
      cases h2 : vs.hst.base.respSessions.find? (fun r => r.sid == sid) with
      | none => rw [h2] at hMem; simp only [support_pure, Set.mem_singleton_iff] at hMem; rcases hMem with rfl; exact ⟨fun r hr => ⟨r, hr, rfl⟩, rfl, rfl, rfl, fun _ => trivial⟩
      | some r =>
          rw [h2] at hMem; dsimp only at hMem
          split at hMem <;> simp only [support_pure, Set.mem_singleton_iff] at hMem <;> rcases hMem with rfl
          · refine ⟨fun x hx => by rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩; exact ⟨x0, hx0, by split_ifs <;> rfl⟩, rfl, rfl, rfl, fun hInv => ?_⟩
            have hr := hInv.respBytes r (List.mem_of_find?_eq_some h2)
            cases vs.hst.base.secb <;> dsimp only [respBytesLe, Bool.false_eq_true, ↓reduceIte]
            · exact ⟨hr.2.2.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.2.2.2⟩
            · exact ⟨hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.1⟩
          · exact ⟨fun r hr => ⟨r, hr, rfl⟩, rfl, rfl, rfl, fun _ => trivial⟩

private theorem support_handleRevealSessSpec_aux {ι : Type} {W : OracleSpec ι} {S : Setup}
    {vs : ShcrVMState S} {sid : SessionId S} {res : KeyIndResponse × KeyIndShCrState S}
    (hMem : res ∈ support (handleRevealSessSpec (W := W) vs sid)) :
    (∀ r ∈ res.2.base.respSessions, ∃ r0 ∈ vs.hst.base.respSessions, r.sid = r0.sid) ∧
    res.2.targetPk = vs.hst.targetPk ∧ res.2.targetSk = vs.hst.targetSk ∧
    res.2.targetBIdx? = vs.hst.targetBIdx? ∧
    (∀ {mOn mOff maxB}, ShcrVMInv S mOn mOff maxB vs → respBytesLe maxB res.1) := by
  unfold handleRevealSessSpec at hMem
  cases h1 : vs.hst.base.sessions.find? (fun e => e.sid == sid) with
  | some e =>
      rw [h1] at hMem; dsimp only at hMem
      split at hMem <;> simp only [support_pure, Set.mem_singleton_iff] at hMem <;> rcases hMem with rfl
      · exact ⟨fun r hr => ⟨r, hr, rfl⟩, rfl, rfl, rfl, fun _ => trivial⟩
      · exact ⟨fun r hr => ⟨r, hr, rfl⟩, rfl, rfl, rfl, fun hInv => let hs := hInv.sessBytes e (List.mem_of_find?_eq_some h1); ⟨hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1⟩⟩
  | none =>
      rw [h1] at hMem; dsimp only at hMem
      cases h2 : vs.hst.base.respSessions.find? (fun r => r.sid == sid) with
      | none => rw [h2] at hMem; simp only [support_pure, Set.mem_singleton_iff] at hMem; rcases hMem with rfl; exact ⟨fun r hr => ⟨r, hr, rfl⟩, rfl, rfl, rfl, fun _ => trivial⟩
      | some r =>
          rw [h2] at hMem; dsimp only at hMem
          split at hMem <;> simp only [support_pure, Set.mem_singleton_iff] at hMem <;> rcases hMem with rfl
          · exact ⟨fun r hr => ⟨r, hr, rfl⟩, rfl, rfl, rfl, fun _ => trivial⟩
          · exact ⟨fun x hx => by rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩; exact ⟨x0, hx0, by split_ifs <;> rfl⟩,
              rfl, rfl, rfl, fun hInv => let hr := hInv.respBytes r (List.mem_of_find?_eq_some h2); ⟨hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.1⟩⟩

private theorem support_handleRegisterKeySpec_aux {ι : Type} {W : OracleSpec ι} {S : Setup}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {vs : ShcrVMState S} {sk : Bytes} {res : KeyIndResponse × KeyIndShCrState S}
    (hMem : res ∈ support (handleRegisterKeySpec emitPrim vs sk)) :
    res.2.base.respSessions = vs.hst.base.respSessions ∧ res.2.targetPk = vs.hst.targetPk ∧
    res.2.targetSk = vs.hst.targetSk ∧ res.2.targetBIdx? = vs.hst.targetBIdx? ∧
    (∀ {maxB}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → respBytesLe maxB res.1) := by
  unfold handleRegisterKeySpec at hMem; split at hMem
  · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hMem
    rcases hMem with ⟨pk, hPk, _, _, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, fun hES hB => le_short14_maxB (shortAns_x25519Base_len (hES _ pk hPk)) hB⟩
  · simp only [support_pure, Set.mem_singleton_iff] at hMem; rcases hMem with rfl; exact ⟨rfl, rfl, rfl, rfl, fun _ _ => trivial⟩

private theorem support_handleRevealSpkSkSpec_aux {ι : Type} {W : OracleSpec ι} {S : Setup}
    {vs : ShcrVMState S} {u : Fin S.N_id} {j : Fin S.N_recv} {res : KeyIndResponse × KeyIndShCrState S}
    (hMem : res ∈ support (handleRevealSpkSkSpec (W := W) vs u j)) :
    res.2.base.respSessions = vs.hst.base.respSessions ∧ res.2.targetPk = vs.hst.targetPk ∧
    res.2.targetSk = vs.hst.targetSk ∧ res.2.targetBIdx? = vs.hst.targetBIdx? ∧
    (∀ {mOn mOff maxB}, ShcrVMInv S mOn mOff maxB vs → respBytesLe maxB res.1) := by
  unfold handleRevealSpkSkSpec at hMem
  cases hF : vs.hst.base.spkBundles.find? (fun e => e.1 == (u.val, j.val)) <;> rw [hF] at hMem <;>
    simp only [support_pure, Set.mem_singleton_iff] at hMem <;> rcases hMem with rfl
  · exact ⟨rfl, rfl, rfl, rfl, fun _ => trivial⟩
  · exact ⟨rfl, rfl, rfl, rfl, fun hInv => (hInv.spkBytes _ (List.mem_of_find?_eq_some hF)).1⟩

/-! ## 4. `dispatchFn` (fn 66): Split RO/Online Spec, Evaluation, and Coupling -/

/-- Pure `OracleComp` specification for `dispatchFn` (fn 66). -/
@[expose] def dispatchSpec {ι : Type} {W : OracleSpec ι} {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (tb? : Option Nat) (sIdx : Nat) (b : QueryBudget)
    (vs : ShcrVMState S) (gq : KeyIndQuery S) (canPause : Bool) :
    OracleComp (unifSpec + W) (ShcrContOut S) :=
  match gq with
  | .roQuery s =>
      (fun (dk, roCache') =>
        .inl (.drKeyResp dk, { vs.hst with base := { vs.hst.base with roCache := roCache' } })) <$>
      evalRoSpec (W := W) vs.hst.base.roCache s
  | .initPrin u => Sum.inl <$> handleInitPrinSpec emitPrim vs u
  | .corruptIK u => Sum.inl <$> handleCorruptIKSpec (W := W) vs u
  | .genSPK u j => Sum.inl <$> handleGenSPKSpec emitPrim (effHasTb tb? b) (effTbVal tb? b) vs u j
  | .genOPK u j o => Sum.inl <$> handleGenOPKSpec emitPrim vs u j o
  | .initiateOPK u i bundle => handleInitiateSpec emitPrim (effSIdx sIdx b) vs true canPause (.sendOPK u i) u bundle
  | .initiateNoOPK u i bundle => handleInitiateSpec emitPrim (effSIdx sIdx b) vs false canPause (.sendNoOPK u i) u bundle
  | .acceptOPK k j o hdr => Sum.inl <$> handleAcceptSpec emitPrim vs true k j o.val (.recvOPK k j o) hdr
  | .acceptNoOPK k j l hdr => Sum.inl <$> handleAcceptSpec emitPrim vs false k j l.val (.recvNoOPK k j l) hdr
  | .testSession sid => Sum.inl <$> handleTestSessSpec (W := W) vs sid
  | .revealDhSecrets => pure (.inl (.noneResp, vs.hst))
  | .revealSessionKey sid => Sum.inl <$> handleRevealSessSpec (W := W) vs sid
  | .registerKey sk => Sum.inl <$> handleRegisterKeySpec emitPrim vs sk
  | .revealSpkSk u j => Sum.inl <$> handleRevealSpkSkSpec (W := W) vs u j

theorem dispatchSpec_toPure_congr {ι : Type} {W : OracleSpec ι} {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (tb? : Option Nat) (sIdx : Nat) (b : QueryBudget)
    {vs1 vs2 : ShcrVMState S} (hHst : vs1.hst = vs2.hst) (gq : KeyIndQuery S) (canPause : Bool) :
    dispatchSpec emitPrim tb? sIdx b vs1 gq canPause = dispatchSpec emitPrim tb? sIdx b vs2 gq canPause := by
  cases vs1; cases vs2; dsimp only at hHst; subst hHst
  cases gq <;> rfl

/-- Reusable split RO/online postcondition for `dispatchFn` (fn 66). -/
@[expose] def DispatchPost {ι : Type} {W : OracleSpec ι} {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (cS cB cH mOn mOff : Nat) (vs : ShcrVMState S) (gq : KeyIndQuery S) (canPause : Bool)
    (res : ShcrContOut S) (e' : FEnv) (c : FCost) : Prop :=
  ∃ t',
    let out := shcrContApply vs t' res
    let vs' := match out with | .inl (v, _) => v | .inr (v, _) => v
    let mOn' := if isRoQuery gq then mOn else mOn + 1
    let mOff' := if isRoQuery gq then mOff + 1 else mOff
    e' 0 = shcrContToFVal out ∧ ShcrVMStructInv S mOn' mOff' vs' ∧ RespUsedInv vs' ∧
    (vs.paused? = none → PausedFresh vs') ∧ (canPause = false → ∃ p, res = .inl p) ∧
    (∀ r h, res = .inl (r, h) → vs'.paused? = vs.paused? ∧ vs'.chosenPk = vs.chosenPk) ∧
    vs'.hst.targetPk = vs.hst.targetPk ∧ vs'.hst.targetSk = vs.hst.targetSk ∧
    vs'.hst.targetBIdx? = vs.hst.targetBIdx? ∧ vs'.chalSs = vs.chalSs ∧ vs'.chalCt = vs.chalCt ∧
    (isRoQuery gq = true → c.q = 0) ∧ (isRoQuery gq = false → c.q ≤ 18 * mOn + 11) ∧
    (∀ {maxB : Nat}, EmitShort emitPrim → ShcrVMInv S mOn mOff maxB vs → queryBytesLe maxB gq →
      ShcrVMInv S mOn' mOff' maxB vs' ∧ (∀ r h, res = .inl (r, h) → respBytesLe maxB r) ∧
      (isRoQuery gq = true →
        c.steps ≤ 200 * (vs.roTree.height + 1) + 170 ∧
        c.bulk ≤ 4 * (vs.roTree.height + 1) * maxB + 20 ∧
        c.heap ≤ 140 * (vs.roTree.height + 1) + 180) ∧
      (isRoQuery gq = false →
        c.steps ≤ (18 * mOn + 11) * primUnitStep cS maxB + 200 * (vs.roTree.height + 1) + 310 * mOn + 1250 ∧
        c.bulk ≤ (18 * mOn + 11) * primUnitBulk cB maxB + (4 * (vs.roTree.height + 1) + 15 * mOn + 30) * maxB + 550 ∧
        c.heap ≤ (18 * mOn + 11) * primUnitHeap cH maxB + 140 * (vs.roTree.height + 1) + 330 * mOn + 30 * maxB + 1500))

section DispatchHelpers

private theorem mkReg {env : FEnv} {m m' : RegMap} (hA : EnvAgrees env m) (r : FVar) {v : FVal}
    (hr : rmGet m r = some v) (hA' : EnvAgrees env m') : EnvAgrees env ((r, v) :: m') :=
  EnvAgrees.cons (hA.get r hr) hA'

private theorem fcost_mk_add (a b : FCost) :
    a + b = ⟨a.steps + b.steps, a.bulk + b.bulk, a.q + b.q, a.heap + b.heap⟩ := rfl

private theorem fcost_zero_add (c : FCost) : { steps := 0, heap := 0 } + c = c := by
  cases c; simp only [fcost_mk_add, Nat.zero_add]

private theorem fcost_add_sh {s1 h1 s2 h2 : Nat} {c : FCost} :
    { steps := s1, heap := h1 } + ({ steps := s2, heap := h2 } + c) =
      { steps := s1 + s2, heap := h1 + h2 } + c := by
  cases c; simp only [fcost_mk_add, Nat.add_assoc, Nat.zero_add]

private theorem fcost_add_comm_right {s1 h1 s2 h2 : Nat} {c : FCost} :
    ({ steps := s1, heap := h1 } + c) + { steps := s2, heap := h2 } =
      { steps := s1 + s2, heap := h1 + h2 } + c := by
  cases c
  simp only [fcost_mk_add, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_comm _ s2, Nat.add_comm _ h2]

private def tagChain : List (Nat × FStmt) → FStmt → FStmt
  | [], fallback => fallback
  | (k, br) :: rest, fallback =>
      .seq (.constNat 5 k) (.seq (.natOp 6 .eq 3 5) (.ifTrue 6 br (tagChain rest fallback)))

private def tagChainTarget (t : Nat) : List (Nat × FStmt) → FStmt → FStmt × Nat
  | [], fallback => (fallback, 0)
  | (k, br) :: rest, fallback =>
      if t == k then (br, 1)
      else let p := tagChainTarget t rest fallback; (p.1, p.2 + 1)

private theorem eval_tagChain {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel t : Nat} (cases_ : List (Nat × FStmt)) (fallback : FStmt)
    {env : FEnv} {vSt vPause vPay : FVal} {α : Type}
    {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (hA : EnvAgrees env [(0, vSt), (2, vPause), (3, .nat t), (4, vPay)])
    (hBr : ∀ env', EnvAgrees env' [(0, vSt), (2, vPause), (3, .nat t), (4, vPay)] →
      EvalOk oracleSem p fuel (tagChainTarget t cases_ fallback).1 env' comp
        (fun a e c => post a e ({ steps := 3 * (tagChainTarget t cases_ fallback).2,
                                  heap := 4 * (tagChainTarget t cases_ fallback).2 } + c))) :
    EvalOk oracleSem p fuel (tagChain cases_ fallback) env comp post := by
  induction cases_ generalizing env post with
  | nil =>
    exact (hBr env hA).conseq rfl fun _ _ _ h => by
      simpa only [tagChainTarget, Nat.mul_zero, fcost_zero_add] using h
  | cons hd rest ih =>
    rcases hd with ⟨k, br⟩
    dsimp only [tagChain]
    refine evalOk_peel_regs (n := 2) (cPre := { steps := 2, heap := 4 }) hA rfl ?_; intro env1 hA1
    have hA1' : EnvAgrees env1 [(0, vSt), (2, vPause), (3, .nat t), (4, vPay)] :=
      mkReg hA1 0 rfl <| mkReg hA1 2 rfl <| mkReg hA1 3 rfl <| mkReg hA1 4 rfl .nil
    by_cases hEq : t = k
    · have hA1t := hA1.rebind 6 (.bool true)
        (by rw [hA1.get 6 rfl]; simp only [ShcrEvalBase.runBinOp, hEq, Nat.beq_refl])
      refine evalOk_ifTrue_true_regs hA1t rfl rfl ?_
      simp only [tagChainTarget, beq_iff_eq.mpr hEq, ↓reduceIte] at hBr
      refine (hBr env1 hA1').conseq rfl fun _ _ _ h => ?_
      rwa [fcost_add_sh (s1 := 2) (h1 := 4) (s2 := 1) (h2 := 0)]
    · have hA1f := hA1.rebind 6 (.bool false)
        (by rw [hA1.get 6 rfl]; exact congrArg FVal.bool (beq_eq_false_iff_ne.mpr hEq))
      refine evalOk_ifTrue_false_regs hA1f rfl rfl ?_
      simp only [tagChainTarget, beq_eq_false_iff_ne.mpr hEq, Bool.false_eq_true, ↓reduceIte] at hBr
      refine ih hA1' fun env2 hA2 => (hBr env2 hA2).conseq rfl fun _ _ _ h => ?_
      rw [fcost_add_sh (s1 := 2) (h1 := 4) (s2 := 1) (h2 := 0),
          fcost_add_sh (s1 := 3) (h1 := 4), Nat.add_comm 3, Nat.add_comm 4]
      exact h

private def dispatchBranches : List (Nat × FStmt) := [
  (9, seqList [.getField 7 0 9, .call 8 idEvalRo [7, 4], .getField 9 8 0, .getField 10 8 1,
    .setField 0 0 9 10, .mkTag 9 8 9, .mkTuple 11 [0, 9], .mkTag 0 0 11]),
  (0, seqList [.call 7 idHandleInitPrin [0, 4], .mkTag 0 0 7]),
  (1, seqList [.call 7 idHandleCorruptIK [0, 4], .mkTag 0 0 7]),
  (2, seqList [.getField 7 4 0, .getField 8 4 1, .call 9 idHandleGenSPK [0, 7, 8], .mkTag 0 0 9]),
  (3, seqList [.getField 7 4 0, .getField 8 4 1, .getField 9 8 0, .getField 10 8 1,
    .call 11 idHandleGenOPK [0, 7, 9, 10], .mkTag 0 0 11]),
  (4, seqList [.getField 7 4 0, .getField 8 4 1, .getField 9 8 0, .getField 10 8 1,
    .constBool 11 true, .call 0 idHandleInitiate [0, 11, 2, 7, 9, 10]]),
  (5, seqList [.getField 7 4 0, .getField 8 4 1, .getField 9 8 0, .getField 10 8 1,
    .constBool 11 false, .call 0 idHandleInitiate [0, 11, 2, 7, 9, 10]]),
  (6, seqList [.getField 7 4 0, .getField 8 4 1, .getField 9 8 0, .getField 8 8 1,
    .getField 10 8 0, .getField 11 8 1, .constBool 12 true,
    .call 13 idHandleAccept [0, 12, 7, 9, 10, 11], .mkTag 0 0 13]),
  (7, seqList [.getField 7 4 0, .getField 8 4 1, .getField 9 8 0, .getField 8 8 1,
    .getField 10 8 0, .getField 11 8 1, .constBool 12 false,
    .call 13 idHandleAccept [0, 12, 7, 9, 10, 11], .mkTag 0 0 13]),
  (8, seqList [.call 7 idHandleTestSess [0, 4], .mkTag 0 0 7]),
  (10, ShcrProg.mkContNone 0 0 7 8),
  (11, seqList [.call 7 idHandleRevealSess [0, 4], .mkTag 0 0 7]),
  (12, seqList [.call 7 idHandleRegisterKey [0, 4], .mkTag 0 0 7]) ]

private def dispatchFallback : FStmt :=
  seqList [.getField 7 4 0, .getField 8 4 1, .call 9 idHandleRevealSpkSk [0, 7, 8], .mkTag 0 0 9]

private theorem dispatchFn_body_eq :
    dispatchFn.body = .seq (.getTag 3 1) (.seq (.getPay 4 1) (tagChain dispatchBranches dispatchFallback)) := rfl

private theorem eval_dispatch_entry {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel t : Nat} {vSt vPay vPause : FVal} {sBr : FStmt} {nChecks : Nat}
    {α : Type} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (hTarget : tagChainTarget t dispatchBranches dispatchFallback = (sBr, nChecks))
    (hBr : ∀ env', EnvAgrees env' [(0, vSt), (2, vPause), (3, .nat t), (4, vPay)] →
      EvalOk oracleSem p fuel sBr env' comp
        (fun a e c => post a e ({ steps := 2 + 3 * nChecks, heap := 2 + 4 * nChecks } + c))) :
    EvalOk oracleSem p fuel dispatchFn.body (mkCalleeEnv [vSt, .tagged t vPay, vPause]) comp post := by
  rw [dispatchFn_body_eq]
  refine evalOk_peel_regs (n := 2) (cPre := { steps := 2, heap := 2 }) (envAgrees_mkCalleeEnv _) rfl ?_; intro env1 hA1
  have hA1' : EnvAgrees env1 [(0, vSt), (2, vPause), (3, .nat t), (4, vPay)] :=
    mkReg hA1 0 rfl <| mkReg hA1 2 rfl <| mkReg hA1 3 rfl <| mkReg hA1 4 rfl .nil
  refine eval_tagChain dispatchBranches dispatchFallback hA1' fun env2 hA2 => ?_
  rw [hTarget]
  exact (hBr env2 hA2).conseq rfl fun _ _ _ h => by rwa [fcost_add_sh]

private theorem eval_call_mkTag_regs {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel dst tag fnId : Nat} {args : List FVar} {env : FEnv} {m : RegMap}
    {fn : FFunc} {vals : List FVal} {α : Type}
    {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (hfn : p[fnId]? = some fn) (harity : args.length = fn.arity)
    (hA : EnvAgrees env m) (hArgs : rmGetList m args = some vals)
    (hBody : EvalOk oracleSem p fuel fn.body (mkCalleeEnv vals) comp
      (fun a e0 c0 => post a (Function.update (Function.update env dst (e0 0)) 0 (.tagged tag (e0 0)))
        ({ steps := args.length + 3, heap := 3 } + c0))) :
    EvalOk oracleSem p (fuel + 1) (.seq (.call dst fnId args) (.mkTag 0 tag dst)) env comp post := by
  have h1 : EvalOk oracleSem p (fuel + 1) (.call dst fnId args) env comp
      (fun a e1 c1 => post a (Function.update e1 0 (.tagged tag (e1 dst))) (c1 + { steps := 1, heap := 3 })) :=
    evalOk_call_regs hfn harity hA hArgs (hBody.conseq rfl fun a e0 c0 hp => by
      rw [Function.update_self, fcost_add_comm_right (s1 := args.length + 2) (h1 := 0) (s2 := 1) (h2 := 3)]; exact hp)
  exact (ShcrEvalBase.EvalOk.seq_step h1 fun a e1 c1 hp =>
    EvalOk.of_evalPureBlock (s := .mkTag 0 tag dst) (env := e1)
      (env' := Function.update e1 0 (.tagged tag (e1 dst))) (c := { steps := 1, heap := 3 }) rfl hp).conseq
    (by simp only [bind_pure]) (fun _ _ _ h => h)

private theorem dispatchPost_of_online {ι : Type} {W : OracleSpec ι} {S : Setup}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {cS cB cH mOn mOff : Nat} {vs : ShcrVMState S} {gq : KeyIndQuery S} {canPause : Bool}
    (hNotRo : isRoQuery gq = false)
    {res : KeyIndResponse × KeyIndShCrState S} {e0 e' : FEnv} {c : FCost} {t' : AvlTree}
    (he'0 : e' 0 = .tagged 0 (e0 0))
    (he0 : e0 0 = .tuple [shcrVMStateToFVal { vs with hst := res.2, roTree := t' }, keyIndRespToFVal res.1])
    (hSt' : ShcrVMStructInv S (mOn + 1) mOff { vs with hst := res.2, roTree := t' })
    (hRU' : RespUsedInv { vs with hst := res.2, roTree := t' })
    (hPF' : PausedFresh vs → PausedFresh { vs with hst := res.2, roTree := t' })
    (hT1 : res.2.targetPk = vs.hst.targetPk) (hT2 : res.2.targetSk = vs.hst.targetSk)
    (hT3 : res.2.targetBIdx? = vs.hst.targetBIdx?) (hq : c.q ≤ 18 * mOn + 11)
    (hInvFn : ∀ {maxB : Nat}, EmitShort emitPrim → ShcrVMInv S mOn mOff maxB vs → queryBytesLe maxB gq →
      ShcrVMInv S (mOn + 1) mOff maxB { vs with hst := res.2, roTree := t' } ∧ respBytesLe maxB res.1 ∧
      c.steps ≤ (18 * mOn + 11) * primUnitStep cS maxB + 200 * (vs.roTree.height + 1) + 310 * mOn + 1250 ∧
      c.bulk ≤ (18 * mOn + 11) * primUnitBulk cB maxB + (4 * (vs.roTree.height + 1) + 15 * mOn + 30) * maxB + 550 ∧
      c.heap ≤ (18 * mOn + 11) * primUnitHeap cH maxB + 140 * (vs.roTree.height + 1) + 330 * mOn + 30 * maxB + 1500) :
    DispatchPost emitPrim cS cB cH mOn mOff vs gq canPause (.inl res) e' c := by
  rcases res with ⟨r, h⟩
  refine ⟨t', (by simp only [he'0, he0, shcrContApply, shcrContToFVal]),
    (by simpa only [hNotRo, Bool.false_eq_true, ↓reduceIte, shcrContApply] using hSt'), hRU',
    fun hp => hPF' (fun _ hp' => by rw [hp] at hp'; cases hp'), fun _ => ⟨(r, h), rfl⟩,
    fun _ _ heq => (by cases heq; exact ⟨rfl, rfl⟩), hT1, hT2, hT3, rfl, rfl,
    fun h => (by rw [hNotRo] at h; cases h), fun _ => hq, fun hES hInv hQ => ?_⟩
  rcases hInvFn hES hInv hQ with ⟨hInv', hRB, hs, hb, hh⟩
  exact ⟨(by simpa only [hNotRo, Bool.false_eq_true, ↓reduceIte, shcrContApply] using hInv'),
    fun _ _ heq => (by cases heq; exact hRB), fun h => (by rw [hNotRo] at h; cases h), fun _ => ⟨hs, hb, hh⟩⟩

private theorem fuel_m_add {mOn mOff f k : Nat}
    (hF : mOn + 2 * Nat.log2 (mOff + mOn + 1) + 9 ≤ f) (hk : k ≤ 9) : mOn + k ≤ f :=
  Nat.le_trans (Nat.add_le_add (Nat.le_add_right mOn _) hk) hF

private theorem dispatch_initiate_branch {ι : Type} {W : OracleSpec ι} {S : Setup}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {oracleSem : OracleHandler W} {qCost : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost} {cS cB cH : Nat}
    (hO : HandlesPrimOracle emitPrim oracleSem qCost) (hC : PrimCostBounded qCost cS cB cH)
    (tb? : Option Nat) (sIdx : Nat) (b : QueryBudget)
    {mOn mOff f t sPre hPre : Nat} (hFuel : mOn + 2 * Nat.log2 (mOff + mOn + 1) + 9 ≤ f)
    {vs : ShcrVMState S} (hSt : ShcrVMStructInv S mOn mOff vs) (hRU : RespUsedInv vs)
    {isOpk canPause : Bool} {sid : SessionId S} {u : Fin S.N_id} {iVal : Nat}
    {bundle : PreKeyBundleInput} {gq : KeyIndQuery S} (hNotRo : isRoQuery gq = false)
    (hQB : ∀ B, queryBytesLe B gq → bundleBytesLe B bundle)
    (hSidK : match sid with | .sendOPK _ _ | .sendNoOPK _ _ => True | _ => False)
    (hSidV : sessionIdToFVal sid = .tagged (if isOpk then 0 else 1) (.tuple [.nat u.val, .nat iVal]))
    {env : FEnv} (hPreS : sPre ≤ 45) (hPreH : hPre ≤ 55)
    (hA : EnvAgrees env [(0, shcrVMStateToFVal vs), (2, .bool canPause), (3, .nat t),
      (4, .tuple [.nat u.val, .tuple [.nat iVal, preKeyBundleToFVal bundle]])]) :
    EvalOk oracleSem (shcrFProg tb? sIdx S b) (f + 1)
      (seqList [.getField 7 4 0, .getField 8 4 1, .getField 9 8 0, .getField 10 8 1,
        .constBool 11 isOpk, .call 0 idHandleInitiate [0, 11, 2, 7, 9, 10]])
      env (handleInitiateSpec emitPrim (effSIdx sIdx b) vs isOpk canPause sid u bundle)
      (fun res e c => DispatchPost emitPrim cS cB cH mOn mOff vs gq canPause res e
        ({ steps := sPre, heap := hPre } + c)) := by
  dsimp only [seqList]
  refine evalOk_peel_regs (n := 5) (cPre := { steps := 5, heap := 2 }) hA rfl ?_; intro _ hA1
  have hSub := evalOk_strengthen_support (eval_handleInitiateFn hO hC (shcrFProg_hasAvlFns tb? sIdx S b) (shcrFProg_cryptoInstalled tb? sIdx S b)
    (shcrFProg_getElem_tail tb? sIdx S b (k := 1) (by decide)) (shcrFProg_getElem_tail tb? sIdx S b (k := 2) (by decide))
    (shcrFProg_getElem_tail tb? sIdx S b (k := 7) (by decide)) (shcrFProg_getElem_tail tb? sIdx S b (k := 8) (by decide))
    (shcrFProg_getElem_tail tb? sIdx S b (k := 9) (by decide)) (shcrFProg_getElem_tail tb? sIdx S b (k := 10) (by decide))
    (shcrFProg_getElem_tail tb? sIdx S b (k := 11) (by decide)) (shcrFProg_getElem_tail tb? sIdx S b (k := 12) (by decide))
    (shcrFProg_getElem_tail tb? sIdx S b (k := 13) (by decide)) (shcrFProg_getElem_tail tb? sIdx S b (k := 14) (by decide))
    (shcrFProg_getElem_tail tb? sIdx S b (k := 15) (by decide))
    (shcrFProg_get_evalRo tb? sIdx S b) (shcrFProg_get_finishInitiate tb? sIdx S b)
    (fuel := f) hFuel (effSIdx sIdx b) vs hSt isOpk canPause sid u iVal hSidK hSidV bundle)
    (fun a ha => support_handleInitiateSpec_aux ha)
  refine evalOk_call_regs (args := [0, 11, 2, 7, 9, 10]) (shcrFProg_get_handleInitiate tb? sIdx S b) rfl hA1 rfl ?_
  refine hSub.conseq rfl fun res e0 c0 h => ?_
  rcases h with ⟨⟨t', he0, hSt', hPF', hq', hInvFn⟩, hCP', hInlAux⟩
  have hCost : ∀ {maxB : Nat},
      c0.steps ≤ (18 * mOn + 11) * primUnitStep cS maxB + 200 * (vs.roTree.height + 1) + 300 * mOn + 1100 →
      c0.bulk ≤ (18 * mOn + 11) * primUnitBulk cB maxB + (4 * (vs.roTree.height + 1) + 15 * mOn + 30) * maxB + 120 →
      c0.heap ≤ (18 * mOn + 11) * primUnitHeap cH maxB + 140 * (vs.roTree.height + 1) + 300 * mOn + 30 * maxB + 1100 →
      ({ steps := sPre, heap := hPre } + ({ steps := 5, heap := 2 } + ({ steps := [0, 11, 2, 7, 9, 10].length + 2 } + c0))).steps ≤
        (18 * mOn + 11) * primUnitStep cS maxB + 200 * (vs.roTree.height + 1) + 310 * mOn + 1250 ∧
      ({ steps := sPre, heap := hPre } + ({ steps := 5, heap := 2 } + ({ steps := [0, 11, 2, 7, 9, 10].length + 2 } + c0))).bulk ≤
        (18 * mOn + 11) * primUnitBulk cB maxB + (4 * (vs.roTree.height + 1) + 15 * mOn + 30) * maxB + 550 ∧
      ({ steps := sPre, heap := hPre } + ({ steps := 5, heap := 2 } + ({ steps := [0, 11, 2, 7, 9, 10].length + 2 } + c0))).heap ≤
        (18 * mOn + 11) * primUnitHeap cH maxB + 140 * (vs.roTree.height + 1) + 330 * mOn + 30 * maxB + 1500 := by
    intro maxB hs hb hh
    simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, Nat.zero_add]
    exact ⟨nle_trans [mOn, primUnitStep cS maxB, vs.roTree.height + 1]
        (Nat.add_le_add hPreS (Nat.add_le_add_left (Nat.add_le_add (show _ ≤ 8 from Nat.le_of_ble_eq_true rfl) hs) 5))
        (e1 := 45 + (5 + (8 + ((18 * nv 0 + 11) * nv 1 + 200 * nv 2 + 300 * nv 0 + 1100))))
        (e2 := (18 * nv 0 + 11) * nv 1 + 200 * nv 2 + 310 * nv 0 + 1250),
      nle_trans [mOn, primUnitBulk cB maxB, vs.roTree.height + 1, maxB] hb
        (e1 := (18 * nv 0 + 11) * nv 1 + (4 * nv 2 + 15 * nv 0 + 30) * nv 3 + 120)
        (e2 := (18 * nv 0 + 11) * nv 1 + (4 * nv 2 + 15 * nv 0 + 30) * nv 3 + 550),
      nle_trans [mOn, primUnitHeap cH maxB, vs.roTree.height + 1, maxB]
        (Nat.add_le_add hPreH (Nat.add_le_add_left hh 2))
        (e1 := 55 + (2 + ((18 * nv 0 + 11) * nv 1 + 140 * nv 2 + 300 * nv 0 + 30 * nv 3 + 1100)))
        (e2 := (18 * nv 0 + 11) * nv 1 + 140 * nv 2 + 330 * nv 0 + 30 * nv 3 + 1500)⟩
  cases res with
  | inl q =>
      rcases hInlAux q.1 q.2 rfl with ⟨hR1, hR2, hR3, hT1, hT2, hT3, hRespCase⟩
      refine ⟨t', (by rw [Function.update_self]; exact he0),
        (by simpa only [hNotRo, Bool.false_eq_true, ↓reduceIte, shcrContApply] using hSt'),
        respUsedInv_of_eq hR1 hR2 hR3 hRU, hPF', hCP', fun _ _ hr => (by cases hr; exact ⟨rfl, rfl⟩),
        hT1, hT2, hT3, rfl, rfl, fun h => (by rw [hNotRo] at h; cases h),
        fun _ => by simp only [fcost_add_q, Nat.zero_add]; exact hq',
        fun {maxB} hES hInv hQ => ?_⟩
      rcases hInvFn hES hInv (hQB maxB hQ) with ⟨hInv', hs, hb, hh⟩
      refine ⟨(by simpa only [hNotRo, Bool.false_eq_true, ↓reduceIte, shcrContApply] using hInv'), fun r h hr => ?_,
        fun h => (by rw [hNotRo] at h; cases h), fun _ => hCost hs hb hh⟩
      cases hr; rcases hRespCase with rfl | ⟨s, hsMem, rfl | rfl⟩
      · trivial
      · have hsb := hInv'.sessBytes s hsMem; exact ⟨hsb.2.2.2.2.1, hsb.2.2.2.2.2.1, hsb.2.2.2.2.2.2.1⟩
      · have hsb := hInv'.sessBytes s hsMem
        exact ⟨hsb.2.2.2.2.2.2.2.1, hsb.2.2.2.2.2.2.2.2.1, hsb.2.2.2.2.2.2.2.2.2.1, hsb.2.2.2.2.1, hsb.2.2.2.2.2.1, hsb.2.2.2.2.2.2.1⟩
  | inr p =>
      refine ⟨t', (by rw [Function.update_self]; exact he0),
        (by simpa only [hNotRo, Bool.false_eq_true, ↓reduceIte, shcrContApply] using hSt'),
        hRU, hPF', hCP', fun _ _ hr => (by cases hr), rfl, rfl, rfl, rfl, rfl,
        fun h => (by rw [hNotRo] at h; cases h),
        fun _ => by simp only [fcost_add_q, Nat.zero_add]; exact hq',
        fun {maxB} hES hInv hQ => ?_⟩
      rcases hInvFn hES hInv (hQB maxB hQ) with ⟨hInv', hs, hb, hh⟩
      exact ⟨(by simpa only [hNotRo, Bool.false_eq_true, ↓reduceIte, shcrContApply] using hInv'),
        fun _ _ hr => (by cases hr), fun h => (by rw [hNotRo] at h; cases h), fun _ => hCost hs hb hh⟩

private theorem dispatch_accept_branch {ι : Type} {W : OracleSpec ι} {S : Setup}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {oracleSem : OracleHandler W} {qCost : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost} {cS cB cH : Nat}
    (hO : HandlesPrimOracle emitPrim oracleSem qCost) (hC : PrimCostBounded qCost cS cB cH)
    (tb? : Option Nat) (sIdx : Nat) (b : QueryBudget)
    {mOn mOff f t sPre hPre : Nat} (hFuel : mOn + 2 * Nat.log2 (mOff + mOn + 1) + 9 ≤ f)
    {vs : ShcrVMState S} (hSt : ShcrVMStructInv S mOn mOff vs) (hRU : RespUsedInv vs)
    {isOpk canPause : Bool} {k : Fin S.N_id} {j : Fin S.N_recv} {thirdVal : Nat}
    {sid : SessionId S} {hdr : HandshakeHdr} {gq : KeyIndQuery S} (hNotRo : isRoQuery gq = false)
    (hQH : ∀ B, queryBytesLe B gq → hdrBytesLe B hdr)
    (hSid : (isOpk = true → ∃ o, thirdVal = o.val ∧ sid = .recvOPK k j o) ∧
            (isOpk = false → ∃ l, thirdVal = l.val ∧ sid = .recvNoOPK k j l))
    {env : FEnv} (hPreS : sPre ≤ 40) (hPreH : hPre ≤ 65)
    (hA : EnvAgrees env [(0, shcrVMStateToFVal vs), (2, .bool canPause), (3, .nat t),
      (4, .tuple [.nat k.val, .tuple [.nat j.val, .tuple [.nat thirdVal, handshakeHdrToFVal hdr]]])]) :
    EvalOk oracleSem (shcrFProg tb? sIdx S b) (f + 1)
      (seqList [.getField 7 4 0, .getField 8 4 1, .getField 9 8 0, .getField 8 8 1,
        .getField 10 8 0, .getField 11 8 1, .constBool 12 isOpk,
        .call 13 idHandleAccept [0, 12, 7, 9, 10, 11], .mkTag 0 0 13])
      env (Sum.inl <$> handleAcceptSpec emitPrim vs isOpk k j thirdVal sid hdr)
      (fun res e c => DispatchPost emitPrim cS cB cH mOn mOff vs gq canPause res e
        ({ steps := sPre, heap := hPre } + c)) := by
  dsimp only [seqList]
  refine evalOk_peel_regs (n := 7) (cPre := { steps := 7, heap := 2 }) hA rfl ?_; intro _ hA1
  have hSub := evalOk_strengthen_support (eval_handleAcceptFn hO hC (shcrFProg_hasAvlFns tb? sIdx S b) (shcrFProg_cryptoInstalled tb? sIdx S b)
    (shcrFProg_getElem_tail tb? sIdx S b (k := 0) (by decide)) (shcrFProg_getElem_tail tb? sIdx S b (k := 2) (by decide))
    (shcrFProg_getElem_tail tb? sIdx S b (k := 3) (by decide)) (shcrFProg_getElem_tail tb? sIdx S b (k := 4) (by decide))
    (shcrFProg_getElem_tail tb? sIdx S b (k := 5) (by decide)) (shcrFProg_getElem_tail tb? sIdx S b (k := 6) (by decide))
    (shcrFProg_getElem_tail tb? sIdx S b (k := 7) (by decide)) (shcrFProg_getElem_tail tb? sIdx S b (k := 8) (by decide))
    (shcrFProg_getElem_tail tb? sIdx S b (k := 11) (by decide)) (shcrFProg_getElem_tail tb? sIdx S b (k := 13) (by decide))
    (shcrFProg_getElem_tail tb? sIdx S b (k := 14) (by decide)) (shcrFProg_getElem_tail tb? sIdx S b (k := 17) (by decide))
    (shcrFProg_get_evalRo tb? sIdx S b) (shcrFProg_get_acceptFinish tb? sIdx S b)
    (fuel := f) hFuel vs hSt hRU isOpk k j thirdVal sid hSid hdr)
    (fun a ha => support_handleAcceptSpec_aux ha)
  refine EvalOk.map_comp Sum.inl (eval_call_mkTag_regs (dst := 13) (tag := 0) (args := [0, 12, 7, 9, 10, 11])
    (shcrFProg_get_handleAccept tb? sIdx S b) rfl hA1 rfl ?_) (fun _ _ _ h => h)
  refine hSub.conseq rfl fun res e0 c0 h => ?_
  rcases h with ⟨⟨t', he0, hSt', hRU', hPF', hq', hInvFn⟩, hT1, hT2, hT3, hRCase⟩
  refine dispatchPost_of_online hNotRo (Function.update_self 0 _ _) he0 hSt' hRU' hPF' hT1 hT2 hT3
    (by simp only [fcost_add_q, Nat.zero_add]; exact nle_trans [mOn] hq' (e1 := 12 * nv 0 + 7) (e2 := 18 * nv 0 + 11))
    fun {maxB} hES hInv hQ => ?_
  rcases hInvFn hES hInv (hQH maxB hQ) with ⟨hInv', hs, hb, hh⟩
  simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, Nat.zero_add]
  refine ⟨hInv', ?_,
    nle_trans [mOn, primUnitStep cS maxB, vs.roTree.height + 1]
      (Nat.add_le_add hPreS (Nat.add_le_add_left (Nat.add_le_add (show _ ≤ 9 from Nat.le_of_ble_eq_true rfl) hs) 7))
      (e1 := 40 + (7 + (9 + ((12 * nv 0 + 7) * nv 1 + 200 * nv 2 + 310 * nv 0 + 1100))))
      (e2 := (18 * nv 0 + 11) * nv 1 + 200 * nv 2 + 310 * nv 0 + 1250),
    nle_trans [mOn, primUnitBulk cB maxB, vs.roTree.height + 1, maxB] hb
      (e1 := (12 * nv 0 + 7) * nv 1 + (4 * nv 2 + 12 * nv 0 + 20) * nv 3 + 520)
      (e2 := (18 * nv 0 + 11) * nv 1 + (4 * nv 2 + 15 * nv 0 + 30) * nv 3 + 550),
    nle_trans [mOn, primUnitHeap cH maxB, vs.roTree.height + 1, maxB]
      (Nat.add_le_add hPreH (Nat.add_le_add_left (Nat.add_le_add_left hh 3) 2))
      (e1 := 65 + (2 + (3 + ((12 * nv 0 + 7) * nv 1 + 140 * nv 2 + 330 * nv 0 + 25 * nv 3 + 1350))))
      (e2 := (18 * nv 0 + 11) * nv 1 + 140 * nv 2 + 330 * nv 0 + 30 * nv 3 + 1500)⟩
  rcases hRCase with h | h | ⟨r, hrMem, h⟩
  · rw [h]; trivial
  · rw [h]; trivial
  · rw [h]; have hrb := hInv'.respBytes r hrMem; exact ⟨hrb.2.2.2.2.2.2.2.1, hrb.2.2.2.2.2.2.2.2.1, hrb.2.2.2.2.2.2.2.2.2.1⟩

end DispatchHelpers

/-- **Main split-cost evaluation theorem for `dispatchFn` (fn 66).** -/
theorem eval_dispatchFn {ι : Type} {W : OracleSpec ι}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {oracleSem : OracleHandler W}
    {qCost : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost} {cS cB cH : Nat}
    (hO : HandlesPrimOracle emitPrim oracleSem qCost) (hC : PrimCostBounded qCost cS cB cH)
    (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget)
    {mOn mOff fuel : Nat} (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs)
    (hRU : RespUsedInv vs) (gq : KeyIndQuery S) (canPause : Bool)
    (hFuel : (if isRoQuery gq then 2 * Nat.log2 (mOff + mOn + 1) + 6
              else mOn + 2 * Nat.log2 (mOff + mOn + 1) + 10) ≤ fuel) :
    EvalOk oracleSem (shcrFProg tb? sIdx S b) fuel dispatchFn.body
      (mkCalleeEnv [shcrVMStateToFVal vs, keyIndQueryToFVal gq, .bool canPause])
      (dispatchSpec emitPrim tb? sIdx b vs gq canPause)
      (DispatchPost emitPrim cS cB cH mOn mOff vs gq canPause) := by
  have hAvl := shcrFProg_hasAvlFns tb? sIdx S b
  have hInst := shcrFProg_cryptoInstalled tb? sIdx S b
  have hRev := shcrFProg_getElem_tail tb? sIdx S b (k := 0) (by decide)
  have hSid := shcrFProg_getElem_tail tb? sIdx S b (k := 1) (by decide)
  have hFPB := shcrFProg_getElem_tail tb? sIdx S b (k := 2) (by decide)
  have hFSK := shcrFProg_getElem_tail tb? sIdx S b (k := 3) (by decide)
  have hFOK := shcrFProg_getElem_tail tb? sIdx S b (k := 4) (by decide)
  have hFS := shcrFProg_getElem_tail tb? sIdx S b (k := 15) (by decide)
  have hMCP := shcrFProg_getElem_tail tb? sIdx S b (k := 16) (by decide)
  have hMMS := shcrFProg_getElem_tail tb? sIdx S b (k := 18) (by decide)
  have hER := shcrFProg_get_evalRo tb? sIdx S b
  cases gq with
  | roQuery s =>
      simp only [isRoQuery, ↓reduceIte, keyIndQueryToFVal, dispatchSpec] at hFuel ⊢
      have hHt := hSt.roHeight_le
      refine eval_dispatch_entry (t := 9) (nChecks := 1) rfl fun env hA => ?_
      dsimp only [seqList]
      refine evalOk_peel_regs (n := 1) (cPre := { steps := 1 }) hA rfl ?_; intro env1 hA1
      have hRoFuel : vs.roTree.height + 4 ≤ fuel :=
        Nat.le_trans (Nat.add_le_add_right hHt 4)
          (by rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (le_of_ble rfl : 1 + 4 ≤ 6) _) hFuel)
      have hRo8 := eval_call_evalRo (oracleSem := oracleSem) hAvl hInst hER (fuel := fuel)
        8 7 4 env1 vs.roTree vs.hst.base.roCache s (hA1.get 7 rfl) (hA1.get 4 rfl)
        hSt.roWf hSt.roSync hSt.roAllDRKey hRoFuel
      refine (ShcrEvalBase.EvalOk.seq_step hRo8 fun res e1 c1 h => ?_).conseq
        (by rw [map_eq_bind_pure_comp]) (fun _ _ _ h => h)
      rcases h with ⟨t', he1, htwf, htsize, htsync, htDR, htAll, hdk1, hdk2, hdk3, hcq, hcs, hcb, hch⟩
      subst he1
      have hA2 : EnvAgrees (Function.update env1 8 (.tuple [drKeyToFVal res.1, t'.toFVal]))
          [(0, shcrVMStateToFVal vs), (8, .tuple [drKeyToFVal res.1, t'.toFVal])] :=
        mkReg (hA1.update 8 (.tuple [drKeyToFVal res.1, t'.toFVal])) 0 rfl <|
        mkReg (hA1.update 8 (.tuple [drKeyToFVal res.1, t'.toFVal])) 8 rfl .nil
      refine evalOk_block_regs (c := { steps := 8, bulk := 15, heap := 27 }) hA2 rfl rfl ?_; intro eEnd hAEnd
      refine ⟨t', (by rw [hAEnd.get 0 rfl]; rfl), ?_, hRU,
        fun hp _ h => (by dsimp only [shcrContApply] at h; rw [hp] at h; cases h), fun _ => ⟨_, rfl⟩,
        fun _ _ heq => (by cases heq; exact ⟨rfl, rfl⟩), rfl, rfl, rfl, rfl, rfl,
        fun _ => by simp only [fcost_add_q, hcq], fun h => (by cases h),
        fun {maxB} _ hInv hsLen => ?_⟩
      · simp only [shcrContApply, isRoQuery]
        have hRoSz : t'.size ≤ mOff + 1 + mOn := by
          rw [Nat.add_right_comm mOff 1 mOn]; exact Nat.le_trans htsize (Nat.add_le_add_right hSt.roSize 1)
        exact ⟨htwf, htsync, hRoSz, htDR, hSt.oneKey, hSt.prinKeys, hSt.spkKeys, hSt.opkKeys, hSt.sessKeys,
          hSt.respKeys, hSt.prinLen, hSt.spkLen, hSt.opkLen, hSt.sessLen, hSt.respLen, hSt.usedOpkLen,
          hSt.usedNoLen, hSt.seenLen, hSt.advLen, hSt.recvLen, hSt.sendLe, hSt.usedOpkKeys, hSt.usedNoKeys,
          hSt.seenKeys, hSt.pausedStruct⟩
      · simp only [shcrContApply, isRoQuery]
        have hRoSz : t'.size ≤ mOff + 1 + mOn := by
          rw [Nat.add_right_comm mOff 1 mOn]; exact Nat.le_trans htsize (Nat.add_le_add_right hInv.roSize 1)
        refine ⟨⟨hInv.maxBGe, htwf, htsync, hRoSz, htAll hsLen hInv.roAllKV, hInv.oneKey, hInv.prinKeys,
            hInv.spkKeys, hInv.opkKeys, hInv.sessKeys, hInv.respKeys, hInv.prinLen, hInv.spkLen, hInv.opkLen,
            hInv.sessLen, hInv.respLen, hInv.usedOpkLen, hInv.usedNoLen, hInv.seenLen, hInv.advLen, hInv.recvLen,
            hInv.sendLe, hInv.prinBytes, hInv.spkBytes, hInv.opkBytes, hInv.sessBytes, hInv.respBytes,
            hInv.usedOpkKeys, hInv.usedNoKeys, hInv.seenKeys, hInv.seenBytes, hInv.advBytes, hInv.recvBytes,
            hInv.metaBytes, hInv.pausedOk⟩,
          fun _ _ heq => (by cases heq; have h32 : 32 ≤ maxB := Nat.le_trans (le_of_ble rfl) hInv.maxBGe
                             exact ⟨by rw [hdk1]; exact h32, by rw [hdk2]; exact h32, by rw [hdk3]; exact h32⟩),
          fun _ => ?_, fun h => (by cases h)⟩
        have hBulkMul := Nat.mul_le_mul_left (4 * (vs.roTree.height + 1)) hsLen
        simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, Nat.zero_add]
        exact ⟨nle_trans [vs.roTree.height + 1] (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hcs 8) 1) 5)
            (e1 := 5 + (1 + ((200 * nv 0 + 140) + 8))) (e2 := 200 * nv 0 + 170),
          nle_trans [vs.roTree.height + 1, maxB] (Nat.add_le_add_right (Nat.le_trans hcb hBulkMul) 15)
            (e1 := 4 * nv 0 * nv 1 + 15) (e2 := 4 * nv 0 * nv 1 + 20),
          nle_trans [vs.roTree.height + 1] (Nat.add_le_add_left (Nat.add_le_add_right hch 27) 6)
            (e1 := 6 + ((140 * nv 0 + 140) + 27)) (e2 := 140 * nv 0 + 180)⟩
  | initPrin u =>
      simp only [isRoQuery, Bool.false_eq_true, ↓reduceIte, keyIndQueryToFVal, dispatchSpec] at hFuel ⊢
      rcases fuel_succ_of_add_le hFuel with ⟨f, rfl, hF⟩
      refine eval_dispatch_entry (t := 0) (nChecks := 2) rfl fun env hA => ?_
      have hSub := evalOk_strengthen_support (eval_handleInitPrinFn hO hC hInst hFPB (fuel := f) (fuel_m_add hF (le_of_ble rfl)) vs hSt u)
        (fun a ha => support_handleInitPrinSpec_aux ha)
      refine EvalOk.map_comp Sum.inl (eval_call_mkTag_regs (dst := 7) (tag := 0) (args := [0, 4])
        (shcrFProg_get_handleInitPrin tb? sIdx S b) rfl hA rfl ?_) (fun _ _ _ h => h)
      refine hSub.conseq rfl fun res e0 c0 h => ?_
      rcases h with ⟨⟨he0, hSt', hPF', hOpk', hNo', hq', hInvFn⟩, hResp', hT1, hT2, hT3, hRB⟩
      refine dispatchPost_of_online rfl (Function.update_self 0 _ _) he0 hSt' (respUsedInv_of_eq hResp' hOpk' hNo' hRU)
        hPF' hT1 hT2 hT3 (by simp only [fcost_add_q, Nat.zero_add]; exact nle_trans [mOn] hq' (e1 := 1) (e2 := 18 * nv 0 + 11))
        fun {maxB} hES hInv _ => ?_
      rcases hInvFn hES hInv with ⟨hInv', hs, hb, hh⟩
      simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, Nat.zero_add]
      exact ⟨hInv', hRB hES hInv.maxBGe,
        nle_trans [mOn, primUnitStep cS maxB, vs.roTree.height + 1]
          (Nat.add_le_add_left (Nat.add_le_add (show _ ≤ 5 from le_of_ble rfl) hs) 8)
          (e1 := 8 + (5 + (nv 1 + 10 * nv 0 + 100))) (e2 := (18 * nv 0 + 11) * nv 1 + 200 * nv 2 + 310 * nv 0 + 1250),
        nle_trans [mOn, primUnitBulk cB maxB, vs.roTree.height + 1, maxB] hb
          (e1 := nv 1 + 64) (e2 := (18 * nv 0 + 11) * nv 1 + (4 * nv 2 + 15 * nv 0 + 30) * nv 3 + 550),
        nle_trans [mOn, primUnitHeap cH maxB, vs.roTree.height + 1, maxB]
          (Nat.add_le_add_left (Nat.add_le_add_left hh 3) 10)
          (e1 := 10 + (3 + (nv 1 + 12 * nv 0 + 120))) (e2 := (18 * nv 0 + 11) * nv 1 + 140 * nv 2 + 330 * nv 0 + 30 * nv 3 + 1500)⟩
  | corruptIK u =>
      simp only [isRoQuery, Bool.false_eq_true, ↓reduceIte, keyIndQueryToFVal, dispatchSpec] at hFuel ⊢
      rcases fuel_succ_of_add_le hFuel with ⟨f, rfl, hF⟩
      refine eval_dispatch_entry (t := 1) (nChecks := 3) rfl fun env hA => ?_
      have hSub := evalOk_strengthen_support (eval_handleCorruptIKFn (oracleSem := oracleSem) hRev hFPB hMCP (fuel := f) (fuel_m_add hF (le_of_ble rfl)) vs hSt u)
        (fun a ha => support_handleCorruptIKSpec_aux ha)
      refine EvalOk.map_comp Sum.inl (eval_call_mkTag_regs (dst := 7) (tag := 0) (args := [0, 4])
        (shcrFProg_get_handleCorruptIK tb? sIdx S b) rfl hA rfl ?_) (fun _ _ _ h => h)
      refine hSub.conseq rfl fun res e0 c0 h => ?_
      rcases h with ⟨⟨he0, hSt', hPF', hOpk', hNo', hq', hInvFn⟩, hResp', hT1, hT2, hT3, hRB⟩
      refine dispatchPost_of_online rfl (Function.update_self 0 _ _) he0 hSt' (respUsedInv_of_eq hResp' hOpk' hNo' hRU)
        hPF' hT1 hT2 hT3 (by simp only [fcost_add_q, hq']; exact Nat.zero_le _) fun {maxB} _ hInv _ => ?_
      rcases hInvFn hInv with ⟨hInv', hs, hb, hh⟩
      have hb' : c0.bulk ≤ 4 * mOn * maxB + 32 :=
        Nat.le_trans hb (Nat.add_le_add_right (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (4 * mOn) (Nat.le_trans (le_of_ble rfl : 1 ≤ 2 ^ 17) hInv.maxBGe)) 32)
      simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, Nat.zero_add]
      exact ⟨hInv', hRB hInv,
        nle_trans [mOn, primUnitStep cS maxB, vs.roTree.height + 1]
          (Nat.add_le_add_left (Nat.add_le_add (show _ ≤ 5 from le_of_ble rfl) hs) 11)
          (e1 := 11 + (5 + (34 * nv 0 + 80))) (e2 := (18 * nv 0 + 11) * nv 1 + 200 * nv 2 + 310 * nv 0 + 1250),
        nle_trans [mOn, primUnitBulk cB maxB, vs.roTree.height + 1, maxB] hb'
          (e1 := 4 * nv 0 * nv 3 + 32) (e2 := (18 * nv 0 + 11) * nv 1 + (4 * nv 2 + 15 * nv 0 + 30) * nv 3 + 550),
        nle_trans [mOn, primUnitHeap cH maxB, vs.roTree.height + 1, maxB]
          (Nat.add_le_add_left (Nat.add_le_add_left hh 3) 14)
          (e1 := 14 + (3 + (40 * nv 0 + 80))) (e2 := (18 * nv 0 + 11) * nv 1 + 140 * nv 2 + 330 * nv 0 + 30 * nv 3 + 1500)⟩
  | genSPK u j =>
      simp only [isRoQuery, Bool.false_eq_true, ↓reduceIte, keyIndQueryToFVal, dispatchSpec] at hFuel ⊢
      rcases fuel_succ_of_add_le hFuel with ⟨f, rfl, hF⟩
      refine eval_dispatch_entry (t := 2) (nChecks := 4) rfl fun env hA => ?_
      dsimp only [seqList]
      refine evalOk_peel_regs (n := 2) (cPre := { steps := 2 }) hA rfl ?_; intro _ hA1
      have hSub := evalOk_strengthen_support (eval_handleGenSPKFn hO hC hInst hFSK hFPB (fuel := f) (fuel_m_add hF (le_of_ble rfl))
        (effHasTb tb? b) (effTbVal tb? b) vs hSt u j) (fun a ha => support_handleGenSPKSpec_aux ha)
      refine EvalOk.map_comp Sum.inl (eval_call_mkTag_regs (dst := 9) (tag := 0) (args := [0, 7, 8])
        (shcrFProg_get_handleGenSPK tb? sIdx S b) rfl hA1 rfl ?_) (fun _ _ _ h => h)
      refine hSub.conseq rfl fun res e0 c0 h => ?_
      rcases h with ⟨⟨he0, hSt', hPF', hOpk', hNo', hq', hInvFn⟩, hResp', hT1, hT2, hT3, hRB⟩
      refine dispatchPost_of_online rfl (Function.update_self 0 _ _) he0 hSt' (respUsedInv_of_eq hResp' hOpk' hNo' hRU)
        hPF' hT1 hT2 hT3 (by simp only [fcost_add_q, Nat.zero_add]; exact nle_trans [mOn] hq' (e1 := 4) (e2 := 18 * nv 0 + 11))
        fun {maxB} hES hInv _ => ?_
      rcases hInvFn hES hInv with ⟨hInv', hs, hb, hh⟩
      simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, Nat.zero_add]
      exact ⟨hInv', hRB hES hInv,
        nle_trans [mOn, primUnitStep cS maxB, vs.roTree.height + 1]
          (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add (show _ ≤ 6 from le_of_ble rfl) hs) 2) 14)
          (e1 := 14 + (2 + (6 + (4 * nv 1 + 24 * nv 0 + 560)))) (e2 := (18 * nv 0 + 11) * nv 1 + 200 * nv 2 + 310 * nv 0 + 1250),
        nle_trans [mOn, primUnitBulk cB maxB, vs.roTree.height + 1, maxB] hb
          (e1 := 4 * nv 1 + 2 * nv 3 + 240) (e2 := (18 * nv 0 + 11) * nv 1 + (4 * nv 2 + 15 * nv 0 + 30) * nv 3 + 550),
        nle_trans [mOn, primUnitHeap cH maxB, vs.roTree.height + 1, maxB]
          (Nat.add_le_add_left (Nat.add_le_add_left hh 3) 18)
          (e1 := 18 + (3 + (4 * nv 1 + 28 * nv 0 + 2 * nv 3 + 640))) (e2 := (18 * nv 0 + 11) * nv 1 + 140 * nv 2 + 330 * nv 0 + 30 * nv 3 + 1500)⟩
  | genOPK u j o =>
      simp only [isRoQuery, Bool.false_eq_true, ↓reduceIte, keyIndQueryToFVal, dispatchSpec] at hFuel ⊢
      rcases fuel_succ_of_add_le hFuel with ⟨f, rfl, hF⟩
      refine eval_dispatch_entry (t := 3) (nChecks := 5) rfl fun env hA => ?_
      dsimp only [seqList]
      refine evalOk_peel_regs (n := 4) (cPre := { steps := 4 }) hA rfl ?_; intro _ hA1
      have hSub := evalOk_strengthen_support (eval_handleGenOPKFn hO hC hInst hFOK (fuel := f) (fuel_m_add hF (le_of_ble rfl)) vs hSt u j o)
        (fun a ha => support_handleGenOPKSpec_aux ha)
      refine EvalOk.map_comp Sum.inl (eval_call_mkTag_regs (dst := 11) (tag := 0) (args := [0, 7, 9, 10])
        (shcrFProg_get_handleGenOPK tb? sIdx S b) rfl hA1 rfl ?_) (fun _ _ _ h => h)
      refine hSub.conseq rfl fun res e0 c0 h => ?_
      rcases h with ⟨⟨he0, hSt', hPF', hOpk', hNo', hq', hInvFn⟩, hResp', hT1, hT2, hT3, hRB⟩
      refine dispatchPost_of_online rfl (Function.update_self 0 _ _) he0 hSt' (respUsedInv_of_eq hResp' hOpk' hNo' hRU)
        hPF' hT1 hT2 hT3 (by simp only [fcost_add_q, Nat.zero_add]; exact nle_trans [mOn] hq' (e1 := 1) (e2 := 18 * nv 0 + 11))
        fun {maxB} hES hInv _ => ?_
      rcases hInvFn hES hInv with ⟨hInv', hs, hb, hh⟩
      simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, Nat.zero_add]
      exact ⟨hInv', hRB hES hInv.maxBGe,
        nle_trans [mOn, primUnitStep cS maxB, vs.roTree.height + 1]
          (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add (show _ ≤ 7 from le_of_ble rfl) hs) 4) 17)
          (e1 := 17 + (4 + (7 + (nv 1 + 18 * nv 0 + 100)))) (e2 := (18 * nv 0 + 11) * nv 1 + 200 * nv 2 + 310 * nv 0 + 1250),
        nle_trans [mOn, primUnitBulk cB maxB, vs.roTree.height + 1, maxB] hb
          (e1 := nv 1 + 64) (e2 := (18 * nv 0 + 11) * nv 1 + (4 * nv 2 + 15 * nv 0 + 30) * nv 3 + 550),
        nle_trans [mOn, primUnitHeap cH maxB, vs.roTree.height + 1, maxB]
          (Nat.add_le_add_left (Nat.add_le_add_left hh 3) 22)
          (e1 := 22 + (3 + (nv 1 + 20 * nv 0 + 120))) (e2 := (18 * nv 0 + 11) * nv 1 + 140 * nv 2 + 330 * nv 0 + 30 * nv 3 + 1500)⟩
  | initiateOPK u i bundle =>
      simp only [isRoQuery, Bool.false_eq_true, ↓reduceIte, keyIndQueryToFVal, dispatchSpec] at hFuel ⊢
      rcases fuel_succ_of_add_le hFuel with ⟨f, rfl, hF⟩
      refine eval_dispatch_entry (t := 4) (nChecks := 6) rfl fun env hA => ?_
      exact dispatch_initiate_branch hO hC tb? sIdx b hF hSt hRU
        (gq := .initiateOPK u i bundle) rfl (fun _ h => h) trivial rfl (le_of_ble rfl) (le_of_ble rfl) hA
  | initiateNoOPK u i bundle =>
      simp only [isRoQuery, Bool.false_eq_true, ↓reduceIte, keyIndQueryToFVal, dispatchSpec] at hFuel ⊢
      rcases fuel_succ_of_add_le hFuel with ⟨f, rfl, hF⟩
      refine eval_dispatch_entry (t := 5) (nChecks := 7) rfl fun env hA => ?_
      exact dispatch_initiate_branch hO hC tb? sIdx b hF hSt hRU
        (gq := .initiateNoOPK u i bundle) rfl (fun _ h => h) trivial rfl (le_of_ble rfl) (le_of_ble rfl) hA
  | acceptOPK k j o hdr =>
      simp only [isRoQuery, Bool.false_eq_true, ↓reduceIte, keyIndQueryToFVal, dispatchSpec] at hFuel ⊢
      rcases fuel_succ_of_add_le hFuel with ⟨f, rfl, hF⟩
      refine eval_dispatch_entry (t := 6) (nChecks := 8) rfl fun env hA => ?_
      exact dispatch_accept_branch hO hC tb? sIdx b hF hSt hRU
        (gq := .acceptOPK k j o hdr) rfl (fun _ h => h) ⟨fun _ => ⟨o, rfl, rfl⟩, fun h => by cases h⟩
        (le_of_ble rfl) (le_of_ble rfl) hA
  | acceptNoOPK k j l hdr =>
      simp only [isRoQuery, Bool.false_eq_true, ↓reduceIte, keyIndQueryToFVal, dispatchSpec] at hFuel ⊢
      rcases fuel_succ_of_add_le hFuel with ⟨f, rfl, hF⟩
      refine eval_dispatch_entry (t := 7) (nChecks := 9) rfl fun env hA => ?_
      exact dispatch_accept_branch hO hC tb? sIdx b hF hSt hRU
        (gq := .acceptNoOPK k j l hdr) rfl (fun _ h => h) ⟨fun h => (by cases h), fun _ => ⟨l, rfl, rfl⟩⟩
        (le_of_ble rfl) (le_of_ble rfl) hA
  | testSession sid =>
      simp only [isRoQuery, Bool.false_eq_true, ↓reduceIte, keyIndQueryToFVal, dispatchSpec] at hFuel ⊢
      rcases fuel_succ_of_add_le hFuel with ⟨f, rfl, hF⟩
      refine eval_dispatch_entry (t := 8) (nChecks := 10) rfl fun env hA => ?_
      have hSub := evalOk_strengthen_support (eval_handleTestSessFn (oracleSem := oracleSem) hSid hRev hFS hMMS (fuel := f) (fuel_m_add hF (le_of_ble rfl)) vs hSt sid)
        (fun a ha => support_handleTestSessSpec_aux ha)
      refine EvalOk.map_comp Sum.inl (eval_call_mkTag_regs (dst := 7) (tag := 0) (args := [0, 4])
        (shcrFProg_get_handleTestSess tb? sIdx S b) rfl hA rfl ?_) (fun _ _ _ h => h)
      refine hSub.conseq rfl fun res e0 c0 h => ?_
      rcases h with ⟨⟨he0, hSt', hPF', hOpk', hNo', hq', hInvFn⟩, hResp', hT1, hT2, hT3, hRB⟩
      refine dispatchPost_of_online rfl (Function.update_self 0 _ _) he0 hSt' (respUsedInv_of_sid_sub hResp' hOpk' hNo' hRU)
        hPF' hT1 hT2 hT3 (by simp only [fcost_add_q, hq']; exact Nat.zero_le _) fun {maxB} _ hInv _ => ?_
      rcases hInvFn hInv with ⟨hInv', hs, hb, hh⟩
      have hb' : c0.bulk ≤ 13 * mOn * maxB + 64 :=
        Nat.le_trans hb (Nat.add_le_add_right (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (13 * mOn) (Nat.le_trans (le_of_ble rfl : 1 ≤ 2 ^ 17) hInv.maxBGe)) 64)
      simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, Nat.zero_add]
      exact ⟨hInv', hRB hInv,
        nle_trans [mOn, primUnitStep cS maxB, vs.roTree.height + 1]
          (Nat.add_le_add_left (Nat.add_le_add (show _ ≤ 5 from le_of_ble rfl) hs) 32)
          (e1 := 32 + (5 + (140 * nv 0 + 120))) (e2 := (18 * nv 0 + 11) * nv 1 + 200 * nv 2 + 310 * nv 0 + 1250),
        nle_trans [mOn, primUnitBulk cB maxB, vs.roTree.height + 1, maxB] hb'
          (e1 := 13 * nv 0 * nv 3 + 64) (e2 := (18 * nv 0 + 11) * nv 1 + (4 * nv 2 + 15 * nv 0 + 30) * nv 3 + 550),
        nle_trans [mOn, primUnitHeap cH maxB, vs.roTree.height + 1, maxB]
          (Nat.add_le_add_left (Nat.add_le_add_left hh 3) 42)
          (e1 := 42 + (3 + (130 * nv 0 + 120))) (e2 := (18 * nv 0 + 11) * nv 1 + 140 * nv 2 + 330 * nv 0 + 30 * nv 3 + 1500)⟩
  | revealDhSecrets =>
      simp only [isRoQuery, Bool.false_eq_true, ↓reduceIte, keyIndQueryToFVal, dispatchSpec] at hFuel ⊢
      refine eval_dispatch_entry (t := 10) (nChecks := 11) rfl fun env hA => ?_
      refine evalOk_block_regs (c := { steps := 6, heap := 11 }) hA rfl rfl ?_; intro _ hAEnd
      refine ⟨vs.roTree, (by rw [hAEnd.get 0 rfl]; rfl),
        (by simp only [shcrContApply, isRoQuery, Bool.false_eq_true, ↓reduceIte]; exact hSt.mono (Nat.le_succ _) (Nat.le_refl _)),
        hRU, fun hp _ h => (by dsimp only [shcrContApply] at h; rw [hp] at h; cases h),
        fun _ => ⟨_, rfl⟩, fun _ _ heq => (by cases heq; exact ⟨rfl, rfl⟩), rfl, rfl, rfl, rfl, rfl,
        fun h => (by cases h), fun _ => Nat.zero_le _,
        fun _ hInv _ => ⟨(by simp only [shcrContApply, isRoQuery, Bool.false_eq_true, ↓reduceIte]; exact hInv.mono (Nat.le_succ _) (Nat.le_refl _)),
          fun _ _ heq => (by cases heq; trivial),
          fun h => (by cases h), fun _ => ⟨le_add_left_of_le (le_of_ble rfl), Nat.zero_le _, le_add_left_of_le (le_of_ble rfl)⟩⟩⟩
  | revealSessionKey sid =>
      simp only [isRoQuery, Bool.false_eq_true, ↓reduceIte, keyIndQueryToFVal, dispatchSpec] at hFuel ⊢
      rcases fuel_succ_of_add_le hFuel with ⟨f, rfl, hF⟩
      refine eval_dispatch_entry (t := 11) (nChecks := 12) rfl fun env hA => ?_
      have hSub := evalOk_strengthen_support (eval_handleRevealSessFn (oracleSem := oracleSem) hSid hRev hFS hMMS (fuel := f) (fuel_m_add hF (le_of_ble rfl)) vs hSt sid)
        (fun a ha => support_handleRevealSessSpec_aux ha)
      refine EvalOk.map_comp Sum.inl (eval_call_mkTag_regs (dst := 7) (tag := 0) (args := [0, 4])
        (shcrFProg_get_handleRevealSess tb? sIdx S b) rfl hA rfl ?_) (fun _ _ _ h => h)
      refine hSub.conseq rfl fun res e0 c0 h => ?_
      rcases h with ⟨⟨he0, hSt', hPF', hOpk', hNo', hq', hInvFn⟩, hResp', hT1, hT2, hT3, hRB⟩
      refine dispatchPost_of_online rfl (Function.update_self 0 _ _) he0 hSt' (respUsedInv_of_sid_sub hResp' hOpk' hNo' hRU)
        hPF' hT1 hT2 hT3 (by simp only [fcost_add_q, hq']; exact Nat.zero_le _) fun {maxB} _ hInv _ => ?_
      rcases hInvFn hInv with ⟨hInv', hs, hb, hh⟩
      have hb' : c0.bulk ≤ 13 * mOn * maxB + 64 :=
        Nat.le_trans hb (Nat.add_le_add_right (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (13 * mOn) (Nat.le_trans (le_of_ble rfl : 1 ≤ 2 ^ 17) hInv.maxBGe)) 64)
      simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, Nat.zero_add]
      exact ⟨hInv', hRB hInv,
        nle_trans [mOn, primUnitStep cS maxB, vs.roTree.height + 1]
          (Nat.add_le_add_left (Nat.add_le_add (show _ ≤ 5 from le_of_ble rfl) hs) 38)
          (e1 := 38 + (5 + (140 * nv 0 + 120))) (e2 := (18 * nv 0 + 11) * nv 1 + 200 * nv 2 + 310 * nv 0 + 1250),
        nle_trans [mOn, primUnitBulk cB maxB, vs.roTree.height + 1, maxB] hb'
          (e1 := 13 * nv 0 * nv 3 + 64) (e2 := (18 * nv 0 + 11) * nv 1 + (4 * nv 2 + 15 * nv 0 + 30) * nv 3 + 550),
        nle_trans [mOn, primUnitHeap cH maxB, vs.roTree.height + 1, maxB]
          (Nat.add_le_add_left (Nat.add_le_add_left hh 3) 50)
          (e1 := 50 + (3 + (130 * nv 0 + 120))) (e2 := (18 * nv 0 + 11) * nv 1 + 140 * nv 2 + 330 * nv 0 + 30 * nv 3 + 1500)⟩
  | registerKey sk =>
      simp only [isRoQuery, Bool.false_eq_true, ↓reduceIte, keyIndQueryToFVal, dispatchSpec] at hFuel ⊢
      rcases fuel_succ_of_add_le hFuel with ⟨f, rfl, hF⟩
      refine eval_dispatch_entry (t := 12) (nChecks := 13) rfl fun env hA => ?_
      have hSub := evalOk_strengthen_support (eval_handleRegisterKeyFn hO hC hInst (fuel := f) (le_add_left_of_le (le_of_ble rfl) |>.trans hF) vs hSt sk)
        (fun a ha => support_handleRegisterKeySpec_aux ha)
      refine EvalOk.map_comp Sum.inl (eval_call_mkTag_regs (dst := 7) (tag := 0) (args := [0, 4])
        (shcrFProg_get_handleRegisterKey tb? sIdx S b) rfl hA rfl ?_) (fun _ _ _ h => h)
      refine hSub.conseq rfl fun res e0 c0 h => ?_
      rcases h with ⟨⟨he0, hSt', hPF', hOpk', hNo', hq', hInvFn⟩, hResp', hT1, hT2, hT3, hRB⟩
      refine dispatchPost_of_online rfl (Function.update_self 0 _ _) he0 hSt' (respUsedInv_of_eq hResp' hOpk' hNo' hRU)
        hPF' hT1 hT2 hT3 (by simp only [fcost_add_q, Nat.zero_add]; exact nle_trans [mOn] hq' (e1 := 2) (e2 := 18 * nv 0 + 11))
        fun {maxB} hES hInv _ => ?_
      rcases hInvFn hES hInv with ⟨hInv', hs, hb, hh⟩
      simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, Nat.zero_add]
      exact ⟨hInv', hRB hES hInv.maxBGe,
        nle_trans [mOn, primUnitStep cS maxB, vs.roTree.height + 1]
          (Nat.add_le_add_left (Nat.add_le_add (show _ ≤ 5 from le_of_ble rfl) hs) 41)
          (e1 := 41 + (5 + (2 * nv 1 + 60))) (e2 := (18 * nv 0 + 11) * nv 1 + 200 * nv 2 + 310 * nv 0 + 1250),
        nle_trans [mOn, primUnitBulk cB maxB, vs.roTree.height + 1, maxB] hb
          (e1 := 2 * nv 1 + 32) (e2 := (18 * nv 0 + 11) * nv 1 + (4 * nv 2 + 15 * nv 0 + 30) * nv 3 + 550),
        nle_trans [mOn, primUnitHeap cH maxB, vs.roTree.height + 1, maxB]
          (Nat.add_le_add_left (Nat.add_le_add_left hh 3) 54)
          (e1 := 54 + (3 + (2 * nv 1 + 60))) (e2 := (18 * nv 0 + 11) * nv 1 + 140 * nv 2 + 330 * nv 0 + 30 * nv 3 + 1500)⟩
  | revealSpkSk u j =>
      simp only [isRoQuery, Bool.false_eq_true, ↓reduceIte, keyIndQueryToFVal, dispatchSpec] at hFuel ⊢
      rcases fuel_succ_of_add_le hFuel with ⟨f, rfl, hF⟩
      refine eval_dispatch_entry (t := 13) (nChecks := 13) rfl fun env hA => ?_
      dsimp only [dispatchFallback, seqList]
      refine evalOk_peel_regs (n := 2) (cPre := { steps := 2 }) hA rfl ?_; intro _ hA1
      have hSub := evalOk_strengthen_support (eval_handleRevealSpkSkFn (oracleSem := oracleSem) hFSK (fuel := f) (fuel_m_add hF (le_of_ble rfl)) vs hSt u j)
        (fun a ha => support_handleRevealSpkSkSpec_aux ha)
      refine EvalOk.map_comp Sum.inl (eval_call_mkTag_regs (dst := 9) (tag := 0) (args := [0, 7, 8])
        (shcrFProg_get_handleRevealSpkSk tb? sIdx S b) rfl hA1 rfl ?_) (fun _ _ _ h => h)
      refine hSub.conseq rfl fun res e0 c0 h => ?_
      rcases h with ⟨⟨he0, hSt', hPF', hOpk', hNo', hq', hInvFn⟩, hResp', hT1, hT2, hT3, hRB⟩
      refine dispatchPost_of_online rfl (Function.update_self 0 _ _) he0 hSt' (respUsedInv_of_eq hResp' hOpk' hNo' hRU)
        hPF' hT1 hT2 hT3 (by simp only [fcost_add_q, hq']; exact Nat.zero_le _) fun {maxB} _ hInv _ => ?_
      rcases hInvFn hInv with ⟨hInv', hs, hb, hh⟩
      simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, hb, Nat.zero_add]
      exact ⟨hInv', hRB hInv,
        nle_trans [mOn, primUnitStep cS maxB, vs.roTree.height + 1]
          (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add (show _ ≤ 6 from le_of_ble rfl) hs) 2) 41)
          (e1 := 41 + (2 + (6 + (14 * nv 0 + 40)))) (e2 := (18 * nv 0 + 11) * nv 1 + 200 * nv 2 + 310 * nv 0 + 1250),
        Nat.zero_le _,
        nle_trans [mOn, primUnitHeap cH maxB, vs.roTree.height + 1, maxB]
          (Nat.add_le_add_left (Nat.add_le_add_left hh 3) 54)
          (e1 := 54 + (3 + (16 * nv 0 + 40))) (e2 := (18 * nv 0 + 11) * nv 1 + 140 * nv 2 + 330 * nv 0 + 30 * nv 3 + 1500)⟩

private theorem evalDistEq_sumInl_of_pair {S : Setup} {P : Primitives} {β : Type}
    {m1 m2 : OracleComp PrimBaseSpec (KeyIndResponse × KeyIndShCrState S)}
    (h : EvalDistEq (simulateQ (primBaseImpl P) m1) (Prod.map id stripProvHst <$> simulateQ (primBaseImpl P) m2)) :
    EvalDistEq (simulateQ (primBaseImpl P) ((Sum.inl : _ → _ ⊕ β) <$> m1))
      (Sum.map (Prod.map id stripProvHst) id <$> simulateQ (primBaseImpl P) ((Sum.inl : _ → _ ⊕ β) <$> m2)) := by
  simp only [simulateQ_map]
  refine (EvalDistEq.map_congr (f := (Sum.inl : _ → _ ⊕ β)) h).trans (evalDistEq_of_eq ?_)
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Sum.map_inl]

theorem evalDistEq_dispatchSpec_stage1 {S : Setup} (P : Primitives) {mOn mOff : Nat}
    (tb? : Option Nat) (sIdx : Nat) (b : QueryBudget) (hM : mOn ≤ b.q_total)
    (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs)
    (hst : KeyIndShCrState S) (hEq : vs.hst = stripProvHst hst) (hTb : hst.targetBIdx? = tb?)
    (gq : KeyIndQuery S) (cont : (keyIndSpec S).Range gq → OracleComp (unifSpec + keyIndSpec S) Bool) :
    EvalDistEq
      (simulateQ (primBaseImpl P) (dispatchSpec primQueryOp tb? sIdx b vs gq true))
      (Sum.map (Prod.map id stripProvHst) id <$>
        simulateQ (primBaseImpl P) (do
          match ← tryPauseKeyIndQueryPrim S sIdx gq cont hst with
          | some pd => pure (.inr (pd.sid, pd.bundle, pauseUserIdx gq, pd.uEntry))
          | none => Sum.inl <$> (pqxdhKeyIndShCrActivePrimImpl1Key true S gq).run hst)) := by
  cases gq with
  | initiateOPK u i bundle =>
      exact (evalDistEq_handleInitiateSpec_stage1 P true sIdx b hM vs hSt hst hEq true
        (.sendOPK u i) u bundle (.initiateOPK u i bundle) ⟨fun _ => ⟨i, rfl, rfl⟩, fun h => by cases h⟩ cont).trans
        (evalDistEq_of_eq rfl)
  | initiateNoOPK u i bundle =>
      exact (evalDistEq_handleInitiateSpec_stage1 P true sIdx b hM vs hSt hst hEq false
        (.sendNoOPK u i) u bundle (.initiateNoOPK u i bundle) ⟨fun h => (by cases h), fun _ => ⟨i, rfl, rfl⟩⟩ cont).trans
        (evalDistEq_of_eq rfl)
  | roQuery s =>
      have hBase : (pqxdhKeyIndImplPrim true S (.roQuery s)).run hst.base =
          (fun p : DRKey × List (Bytes × DRKey) =>
            (KeyIndResponse.drKeyResp p.1, { hst.base with roCache := p.2 })) <$>
          evalHkdfOrRoPrim true hst.base.roCache s := by
        simp only [pqxdhKeyIndImplPrim, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, StateT.run_monadLift,
          map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]; rfl
      have hRo : (pqxdhKeyIndShCrActivePrimImpl1Key true S (.roQuery s)).run hst =
          (fun p : DRKey × List (Bytes × DRKey) =>
            (KeyIndResponse.drKeyResp p.1, { hst with base := { hst.base with roCache := p.2 } })) <$>
          evalHkdfOrRoPrim true hst.base.roCache s := by
        unfold pqxdhKeyIndShCrActivePrimImpl1Key pqxdhKeyIndShCrPrimImpl liftShCrBasePrim
        change (do let p ← (pqxdhKeyIndImplPrim true S (.roQuery s)).run hst.base; pure (p.1, { hst with base := p.2 })) = _
        rw [hBase]; simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
      simp only [dispatchSpec, tryPauseKeyIndQueryPrim, pure_bind, hRo, simulateQ_map]
      rw [show vs.hst.base.roCache = hst.base.roCache by rw [hEq]; rfl]
      refine (EvalDistEq.map_congr
        (f := fun p : DRKey × List (Bytes × DRKey) =>
          Sum.inl (KeyIndResponse.drKeyResp p.1, { vs.hst with base := { vs.hst.base with roCache := p.2 } }))
        (evalDistEq_evalRoSpec P hst.base.roCache s)).trans (evalDistEq_of_eq ?_)
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Sum.map_inl,
        Prod.map_apply, id_eq]
      congr 1; funext p; rcases p with ⟨dk, rc'⟩; simp only [hEq, stripProvHst]
  | initPrin u => simp only [dispatchSpec, tryPauseKeyIndQueryPrim, pure_bind]; exact evalDistEq_sumInl_of_pair (evalDistEq_handleInitPrinSpec P vs hst hEq u)
  | corruptIK u => simp only [dispatchSpec, tryPauseKeyIndQueryPrim, pure_bind]; exact evalDistEq_sumInl_of_pair (evalDistEq_handleCorruptIKSpec P vs hSt hst hEq u)
  | genSPK u j => simp only [dispatchSpec, tryPauseKeyIndQueryPrim, pure_bind]; exact evalDistEq_sumInl_of_pair (evalDistEq_handleGenSPKSpec P tb? b hM vs hSt hst hEq hTb u j)
  | genOPK u j o => simp only [dispatchSpec, tryPauseKeyIndQueryPrim, pure_bind]; exact evalDistEq_sumInl_of_pair (evalDistEq_handleGenOPKSpec P vs hst hEq u j o)
  | acceptOPK k j o hdr =>
      simp only [dispatchSpec, tryPauseKeyIndQueryPrim, pure_bind]
      exact evalDistEq_sumInl_of_pair (evalDistEq_handleAcceptSpec P vs hSt hst hEq true k j o.val
        (.recvOPK k j o) hdr (.acceptOPK k j o hdr) ⟨fun _ => ⟨o, rfl, rfl, rfl⟩, fun h => by cases h⟩)
  | acceptNoOPK k j l hdr =>
      simp only [dispatchSpec, tryPauseKeyIndQueryPrim, pure_bind]
      exact evalDistEq_sumInl_of_pair (evalDistEq_handleAcceptSpec P vs hSt hst hEq false k j l.val
        (.recvNoOPK k j l) hdr (.acceptNoOPK k j l hdr) ⟨fun h => (by cases h), fun _ => ⟨l, rfl, rfl, rfl⟩⟩)
  | testSession sid => simp only [dispatchSpec, tryPauseKeyIndQueryPrim, pure_bind]; exact evalDistEq_sumInl_of_pair (evalDistEq_handleTestSessSpec P vs hst hEq sid)
  | revealDhSecrets =>
      simp only [dispatchSpec, tryPauseKeyIndQueryPrim, pure_bind, pqxdhKeyIndShCrActivePrimImpl1Key,
        pqxdhKeyIndShCrPrimImpl, liftShCrBasePrim, pqxdhKeyIndImplPrim, StateT.run,
        ↓reduceIte, simulateQ_pure, simulateQ_map, hEq]; exact EvalDistEq.refl _
  | revealSessionKey sid => simp only [dispatchSpec, tryPauseKeyIndQueryPrim, pure_bind]; exact evalDistEq_sumInl_of_pair (evalDistEq_handleRevealSessSpec P vs hst hEq sid)
  | registerKey sk => simp only [dispatchSpec, tryPauseKeyIndQueryPrim, pure_bind]; exact evalDistEq_sumInl_of_pair (evalDistEq_handleRegisterKeySpec P vs hst hEq sk)
  | revealSpkSk u j => simp only [dispatchSpec, tryPauseKeyIndQueryPrim, pure_bind]; exact evalDistEq_sumInl_of_pair (evalDistEq_handleRevealSpkSkSpec P vs hst hEq u j)

theorem evalDistEq_dispatchSpec_stage2 {S : Setup} (P : Primitives) {mOn mOff : Nat}
    (tb? : Option Nat) (sIdx : Nat) (b : QueryBudget) (hM : mOn ≤ b.q_total)
    (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs)
    (hst : KeyIndShCrState S) (hEq : vs.hst = stripProvHst hst) (hTb : hst.targetBIdx? = tb?)
    (gq : KeyIndQuery S) :
    EvalDistEq
      (simulateQ (primBaseImpl P) (dispatchSpec primQueryOp tb? sIdx b vs gq false))
      (Sum.map (Prod.map id stripProvHst) id <$>
        simulateQ (primBaseImpl P) (Sum.inl <$> (pqxdhKeyIndShCrActivePrimImpl1Key true S gq).run hst)) := by
  cases gq with
  | initiateOPK u i bundle =>
      exact (evalDistEq_handleInitiateSpec_stage2 P true (effSIdx sIdx b) vs hSt hst hEq true
        (.sendOPK u i) u bundle (.initiateOPK u i bundle) ⟨fun _ => ⟨i, rfl, rfl⟩, fun h => by cases h⟩).trans
        (evalDistEq_of_eq rfl)
  | initiateNoOPK u i bundle =>
      exact (evalDistEq_handleInitiateSpec_stage2 P true (effSIdx sIdx b) vs hSt hst hEq false
        (.sendNoOPK u i) u bundle (.initiateNoOPK u i bundle) ⟨fun h => (by cases h), fun _ => ⟨i, rfl, rfl⟩⟩).trans
        (evalDistEq_of_eq rfl)
  | roQuery s => simpa only [dispatchSpec, tryPauseKeyIndQueryPrim, pure_bind] using evalDistEq_dispatchSpec_stage1 P tb? sIdx b hM vs hSt hst hEq hTb (.roQuery s) (fun _ => pure false)
  | initPrin u => simpa only [dispatchSpec, tryPauseKeyIndQueryPrim, pure_bind] using evalDistEq_dispatchSpec_stage1 P tb? sIdx b hM vs hSt hst hEq hTb (.initPrin u) (fun _ => pure false)
  | corruptIK u => simpa only [dispatchSpec, tryPauseKeyIndQueryPrim, pure_bind] using evalDistEq_dispatchSpec_stage1 P tb? sIdx b hM vs hSt hst hEq hTb (.corruptIK u) (fun _ => pure false)
  | genSPK u j => simpa only [dispatchSpec, tryPauseKeyIndQueryPrim, pure_bind] using evalDistEq_dispatchSpec_stage1 P tb? sIdx b hM vs hSt hst hEq hTb (.genSPK u j) (fun _ => pure false)
  | genOPK u j o => simpa only [dispatchSpec, tryPauseKeyIndQueryPrim, pure_bind] using evalDistEq_dispatchSpec_stage1 P tb? sIdx b hM vs hSt hst hEq hTb (.genOPK u j o) (fun _ => pure false)
  | acceptOPK k j o hdr => simpa only [dispatchSpec, tryPauseKeyIndQueryPrim, pure_bind] using evalDistEq_dispatchSpec_stage1 P tb? sIdx b hM vs hSt hst hEq hTb (.acceptOPK k j o hdr) (fun _ => pure false)
  | acceptNoOPK k j l hdr => simpa only [dispatchSpec, tryPauseKeyIndQueryPrim, pure_bind] using evalDistEq_dispatchSpec_stage1 P tb? sIdx b hM vs hSt hst hEq hTb (.acceptNoOPK k j l hdr) (fun _ => pure false)
  | testSession sid => simpa only [dispatchSpec, tryPauseKeyIndQueryPrim, pure_bind] using evalDistEq_dispatchSpec_stage1 P tb? sIdx b hM vs hSt hst hEq hTb (.testSession sid) (fun _ => pure false)
  | revealDhSecrets => simpa only [dispatchSpec, tryPauseKeyIndQueryPrim, pure_bind] using evalDistEq_dispatchSpec_stage1 P tb? sIdx b hM vs hSt hst hEq hTb .revealDhSecrets (fun _ => pure false)
  | revealSessionKey sid => simpa only [dispatchSpec, tryPauseKeyIndQueryPrim, pure_bind] using evalDistEq_dispatchSpec_stage1 P tb? sIdx b hM vs hSt hst hEq hTb (.revealSessionKey sid) (fun _ => pure false)
  | registerKey sk => simpa only [dispatchSpec, tryPauseKeyIndQueryPrim, pure_bind] using evalDistEq_dispatchSpec_stage1 P tb? sIdx b hM vs hSt hst hEq hTb (.registerKey sk) (fun _ => pure false)
  | revealSpkSk u j => simpa only [dispatchSpec, tryPauseKeyIndQueryPrim, pure_bind] using evalDistEq_dispatchSpec_stage1 P tb? sIdx b hM vs hSt hst hEq hTb (.revealSpkSk u j) (fun _ => pure false)

/-! ## 5. The 6 Coroutine Entry Functions (`67..72`) -/

@[expose] def shcrInitVMState {S : Setup} (tb? : Option Nat) (pk sk : Bytes) (secb : Bool) : ShcrVMState S :=
  { hst := { base := KeyIndState.empty S secb, targetBIdx? := tb?, targetPk := pk, targetSk := sk },
    roTree := .empty, chosenPk := pk, paused? := none, chalSs := [], chalCt := [] }

@[expose] def shcrInitPureState {S : Setup} (tb? : Option Nat) (pk sk : Bytes) (secb : Bool) : ShcrPureState S :=
  toPure (shcrInitVMState tb? pk sk secb)

@[expose] def shcrInitSpec {ι : Type} {W : OracleSpec ι} (S : Setup) (tb? : Option Nat)
    (x1 : Bytes × Bytes) : OracleComp (unifSpec + W) (ShcrPureState S) :=
  shcrInitPureState tb? x1.1 x1.2 <$> sampleBoolVM (W := W)

@[expose] def shcrHandle1Spec {ι : Type} {W : OracleSpec ι} {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (tb? : Option Nat) (sIdx : Nat) (b : QueryBudget) (st : ShcrPureState S) (gq : KeyIndQuery S) :
    OracleComp (unifSpec + W) ((KeyIndResponse × ShcrPureState S) ⊕ (Bytes × ShcrPureState S)) :=
  shcrContApplyPure st <$> dispatchSpec emitPrim tb? sIdx b (st.toVM .empty) gq true

@[expose] def shcrOnHalt1Spec {ι : Type} {W : OracleSpec ι} {S : Setup}
    (st : ShcrPureState S) (_aOut : Bool) : OracleComp (unifSpec + W) (Bytes × ShcrPureState S) :=
  pure (st.hst.targetPk, st)

@[expose] def shcrResumePausedSpec {ι : Type} {W : OracleSpec ι} {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (st : ShcrPureState S) (x2 : Bytes × Bytes) : OracleComp (unifSpec + W) (KeyIndResponse × ShcrPureState S) :=
  match st.paused? with
  | none => pure (.noneResp, st)
  | some (sid, bundle, (_, uEntry)) => do
      let ekASk ← sampleBytes (W := W) 32
      let stMid : ShcrPureState S := { st with paused? := none, chalSs := x2.1, chalCt := x2.2 }
      let (resp, hst') ← finishInitiateSpec emitPrim (stMid.toVM .empty) sid bundle uEntry ekASk x2.1 x2.2
      pure (resp, { stMid with hst := hst' })

@[expose] def shcrEarlyFinishSpec {ι : Type} {W : OracleSpec ι} {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (b : QueryBudget) (st : ShcrPureState S) (x2 : Bytes × Bytes) : OracleComp (unifSpec + W) Bytes :=
  extractCollidingSpec emitPrim b.q_total st.hst.targetPk st.hst.targetSk st.chosenPk x2.1 x2.2
    (st.hst.recvKemRecs.map fun r => r.kemCt)

@[expose] def shcrResumeSpec {ι : Type} {W : OracleSpec ι} {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (b : QueryBudget) (st : ShcrPureState S) (x2 : Bytes × Bytes) :
    OracleComp (unifSpec + W) ((KeyIndResponse × ShcrPureState S) ⊕ Bytes) :=
  match st.paused? with
  | none => Sum.inr <$> shcrEarlyFinishSpec emitPrim b st x2
  | some _ => Sum.inl <$> shcrResumePausedSpec emitPrim st x2

@[expose] def shcrHandle2Spec {ι : Type} {W : OracleSpec ι} {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (tb? : Option Nat) (sIdx : Nat) (b : QueryBudget) (st : ShcrPureState S) (gq : KeyIndQuery S) :
    OracleComp (unifSpec + W) (KeyIndResponse × ShcrPureState S) :=
  (fun out => match out with | .inl (resp, hst') => (resp, { st with hst := hst' }) | .inr _ => (.noneResp, st)) <$>
  dispatchSpec emitPrim tb? sIdx b (st.toVM .empty) gq false

@[expose] def shcrFinishSpec {ι : Type} {W : OracleSpec ι} {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (b : QueryBudget) (st : ShcrPureState S) (_aOut : Bool) : OracleComp (unifSpec + W) Bytes :=
  extractCollidingSpec emitPrim b.q_total st.hst.targetPk st.hst.targetSk st.chosenPk
    st.chalSs st.chalCt (st.hst.recvKemRecs.map fun r => r.kemCt)

theorem shcrInitVMState_inv {S : Setup} {maxB : Nat} (tb? : Option Nat) (pk sk : Bytes) (secb : Bool)
    (hB : 2 ^ 17 ≤ maxB) (h1 : pk.length ≤ maxB) (h2 : sk.length ≤ maxB) :
    ShcrVMInv S 0 0 maxB (shcrInitVMState tb? pk sk secb) :=
  ⟨hB, trivial, fun _ => rfl, Nat.zero_le _, trivial,
   fun _ h => (by cases h), ⟨List.nodup_nil, fun _ h => (by cases h)⟩,
   ⟨List.nodup_nil, fun _ h => (by cases h)⟩, ⟨List.nodup_nil, fun _ h => (by cases h)⟩,
   ⟨List.nodup_nil, fun _ h => (by cases h)⟩, ⟨List.nodup_nil, fun _ h => (by cases h)⟩,
   Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
   Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
   fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h),
   fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h),
   fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h),
   ⟨h1, h2, h1, Nat.zero_le _, Nat.zero_le _⟩, fun _ h => (by cases h)⟩

private theorem fuel_succ_ro {S : Setup} {mOn mOff fuel : Nat} {gq : KeyIndQuery S}
    (hFuel : (if isRoQuery gq then 2 * Nat.log2 (mOff + mOn + 1) + 7
              else mOn + 2 * Nat.log2 (mOff + mOn + 1) + 11) ≤ fuel) :
    ∃ f, fuel = f + 1 ∧
      (if isRoQuery gq then 2 * Nat.log2 (mOff + mOn + 1) + 6
       else mOn + 2 * Nat.log2 (mOff + mOn + 1) + 10) ≤ f := by
  cases hRo : isRoQuery gq with
  | true =>
      rw [hRo] at hFuel
      rcases fuel_succ_of_add_le (n := 2 * Nat.log2 (mOff + mOn + 1) + 6) hFuel with ⟨f, hf, hF⟩
      exact ⟨f, hf, hF⟩
  | false =>
      rw [hRo] at hFuel
      rcases fuel_succ_of_add_le (n := mOn + 2 * Nat.log2 (mOff + mOn + 1) + 10) hFuel with ⟨f, hf, hF⟩
      exact ⟨f, hf, hF⟩

private theorem min_le_min_left {a b c : Nat} (h : b ≤ c) : min a b ≤ min a c :=
  Nat.le_min.mpr ⟨Nat.min_le_left a b, Nat.le_trans (Nat.min_le_right a b) h⟩

theorem eval_initFn {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) (fuel : Nat) (x1 : Bytes × Bytes) :
    EvalOk oracleSem (shcrFProg tb? sIdx S b) fuel initFn.body
      (mkCalleeEnv [bytesPairToFVal x1]) (shcrInitSpec (W := W) S tb? x1)
      (fun st e' c =>
        let vs := st.toVM .empty
        e' 0 = shcrVMStateToFVal vs ∧ ShcrVMStructInv S 0 0 vs ∧ RespUsedInv vs ∧ PausedFresh vs ∧
        vs.paused? = none ∧ vs.chosenPk = x1.1 ∧ vs.hst.targetPk = x1.1 ∧ vs.hst.targetSk = x1.2 ∧
        vs.hst.targetBIdx? = tb? ∧ vs.chalSs = [] ∧ vs.chalCt = [] ∧
        c.q = 0 ∧ c.steps ≤ 50 ∧ c.bulk = 0 ∧ c.heap ≤ 65 ∧
        (∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → x1.1.length ≤ maxB → x1.2.length ≤ maxB → ShcrVMInv S 0 0 maxB vs)) := by
  unfold initFn shcrInitSpec sampleBoolVM
  simp only [seqList, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  refine evalOk_peel_regs (n := 2) (cPre := { steps := 2 }) (envAgrees_mkCalleeEnv _) rfl ?_; intro _ hA1
  refine evalOk_seq_randBytes_regs (nBytes := 1) hA1 fun bs hlen _ hA2 => ?_
  cases bs with | nil => cases hlen | cons b0 tl =>
    cases tl with | cons _ _ => cases hlen | nil =>
      refine evalOk_block_regs (c := { steps := 33, heap := 43 }) hA2 rfl rfl ?_; intro _ hA3
      have hInv0 := shcrInitVMState_inv (S := S) (maxB := max (2 ^ 17) (max x1.1.length x1.2.length))
        tb? x1.1 x1.2 (decide (b0.toNat % 2 = 1)) (Nat.le_max_left _ _)
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      exact ⟨hA3.get 0 rfl, ShcrPartnerRoHelpers.ShcrVMInv.toStruct hInv0, fun _ h => (by cases h), fun _ h => (by cases h),
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_of_ble rfl, rfl, le_of_ble rfl,
        fun hB hx1 hx2 => shcrInitVMState_inv tb? x1.1 x1.2 _ hB hx1 hx2⟩

theorem evalDistEq_shcrInitSpec (S : Setup) (P : Primitives) (tb? : Option Nat) (pk sk : Bytes) :
    EvalDistEq (simulateQ (primBaseImpl P) (shcrInitSpec (W := primSpec) S tb? (pk, sk)))
      (simulateQ (primBaseImpl P) (shcrInitPureState tb? pk sk <$> embedUnif ($ᵗ Bool))) := by
  simp only [shcrInitSpec, simulateQ_map, simulateQ_primBaseImpl_embedUnif]
  exact EvalDistEq.map_congr (f := shcrInitPureState tb? pk sk) (evalDistEq_simulateQ_sampleBoolVM P)

private def Handle1Post {ι : Type} {W : OracleSpec ι} {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (cS cB cH mOn mOff : Nat) (vs : ShcrVMState S) (gq : KeyIndQuery S)
    (res : (KeyIndResponse × ShcrPureState S) ⊕ (Bytes × ShcrPureState S)) (e' : FEnv) (c : FCost) : Prop :=
  ∃ t',
    let mOn' := if isRoQuery gq then mOn else mOn + 1
    let mOff' := if isRoQuery gq then mOff + 1 else mOff
    let vs' := match res with | .inl (_, st') => st'.toVM t' | .inr (_, st') => st'.toVM t'
    e' 0 = (match res with
      | .inl (resp, st') => .tagged 0 (.tuple [shcrVMStateToFVal (st'.toVM t'), keyIndRespToFVal resp])
      | .inr (pk, st') => .tagged 1 (.tuple [shcrVMStateToFVal (st'.toVM t'), .bytes pk])) ∧
    ShcrVMStructInv S mOn' mOff' vs' ∧ RespUsedInv vs' ∧ (vs.paused? = none → PausedFresh vs') ∧
    (∀ resp st', res = .inl (resp, st') → vs'.paused? = vs.paused? ∧ vs'.chosenPk = vs.chosenPk) ∧
    (∀ pk st', res = .inr (pk, st') → ∃ p, st'.paused? = some p ∧ pk = p.2.1.pqspkB ∧ st'.chosenPk = pk) ∧
    vs'.hst.targetPk = vs.hst.targetPk ∧ vs'.hst.targetSk = vs.hst.targetSk ∧
    vs'.hst.targetBIdx? = vs.hst.targetBIdx? ∧ vs'.chalSs = vs.chalSs ∧ vs'.chalCt = vs.chalCt ∧
    (isRoQuery gq = true → c.q = 0) ∧ (isRoQuery gq = false → c.q ≤ 18 * mOn + 11) ∧
    (∀ {maxB : Nat}, EmitShort emitPrim → ShcrVMInv S mOn mOff maxB vs → queryBytesLe maxB gq →
      ShcrVMInv S mOn' mOff' maxB vs' ∧
      (∀ resp st', res = .inl (resp, st') → respBytesLe maxB resp) ∧
      (∀ pk st', res = .inr (pk, st') → pk.length ≤ maxB) ∧
      (isRoQuery gq = true → c.steps ≤ 200 * (vs.roTree.height + 1) + 180 ∧ c.bulk ≤ 4 * (vs.roTree.height + 1) * maxB + 20 ∧ c.heap ≤ 140 * (vs.roTree.height + 1) + 185) ∧
      (isRoQuery gq = false → c.steps ≤ (18 * mOn + 11) * primUnitStep cS maxB + 200 * (vs.roTree.height + 1) + 310 * mOn + 1260 ∧
        c.bulk ≤ (18 * mOn + 11) * primUnitBulk cB maxB + (4 * (vs.roTree.height + 1) + 15 * mOn + 30) * maxB + 550 ∧
        c.heap ≤ (18 * mOn + 11) * primUnitHeap cH maxB + 140 * (vs.roTree.height + 1) + 330 * mOn + 30 * maxB + 1510))

theorem eval_handle1Fn {ι : Type} {W : OracleSpec ι}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {oracleSem : OracleHandler W} {qCost : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost} {cS cB cH : Nat}
    (hO : HandlesPrimOracle emitPrim oracleSem qCost) (hC : PrimCostBounded qCost cS cB cH)
    (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget)
    {mOn mOff fuel : Nat} (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs)
    (hRU : RespUsedInv vs) (gq : KeyIndQuery S)
    (hFuel : (if isRoQuery gq then 2 * Nat.log2 (mOff + mOn + 1) + 7
              else mOn + 2 * Nat.log2 (mOff + mOn + 1) + 11) ≤ fuel) :
    EvalOk oracleSem (shcrFProg tb? sIdx S b) fuel handle1Fn.body
      (mkCalleeEnv [shcrVMStateToFVal vs, keyIndQueryToFVal gq])
      (shcrHandle1Spec emitPrim tb? sIdx b (toPure vs) gq)
      (fun res e' c =>
        ∃ t',
          let mOn' := if isRoQuery gq then mOn else mOn + 1
          let mOff' := if isRoQuery gq then mOff + 1 else mOff
          let vs' := match res with | .inl (_, st') => st'.toVM t' | .inr (_, st') => st'.toVM t'
          e' 0 = (match res with
            | .inl (resp, st') => .tagged 0 (.tuple [shcrVMStateToFVal (st'.toVM t'), keyIndRespToFVal resp])
            | .inr (pk, st') => .tagged 1 (.tuple [shcrVMStateToFVal (st'.toVM t'), .bytes pk])) ∧
          ShcrVMStructInv S mOn' mOff' vs' ∧ RespUsedInv vs' ∧ (vs.paused? = none → PausedFresh vs') ∧
          (∀ resp st', res = .inl (resp, st') → vs'.paused? = vs.paused? ∧ vs'.chosenPk = vs.chosenPk) ∧
          (∀ pk st', res = .inr (pk, st') → ∃ p, st'.paused? = some p ∧ pk = p.2.1.pqspkB ∧ st'.chosenPk = pk) ∧
          vs'.hst.targetPk = vs.hst.targetPk ∧ vs'.hst.targetSk = vs.hst.targetSk ∧
          vs'.hst.targetBIdx? = vs.hst.targetBIdx? ∧ vs'.chalSs = vs.chalSs ∧ vs'.chalCt = vs.chalCt ∧
          (isRoQuery gq = true → c.q = 0) ∧ (isRoQuery gq = false → c.q ≤ 18 * mOn + 11) ∧
          (∀ {maxB : Nat}, EmitShort emitPrim → ShcrVMInv S mOn mOff maxB vs → queryBytesLe maxB gq →
            ShcrVMInv S mOn' mOff' maxB vs' ∧
            (∀ resp st', res = .inl (resp, st') → respBytesLe maxB resp) ∧
            (∀ pk st', res = .inr (pk, st') → pk.length ≤ maxB) ∧
            (isRoQuery gq = true → c.steps ≤ 200 * (vs.roTree.height + 1) + 180 ∧ c.bulk ≤ 4 * (vs.roTree.height + 1) * maxB + 20 ∧ c.heap ≤ 140 * (vs.roTree.height + 1) + 185) ∧
            (isRoQuery gq = false → c.steps ≤ (18 * mOn + 11) * primUnitStep cS maxB + 200 * (vs.roTree.height + 1) + 310 * mOn + 1260 ∧
              c.bulk ≤ (18 * mOn + 11) * primUnitBulk cB maxB + (4 * (vs.roTree.height + 1) + 15 * mOn + 30) * maxB + 550 ∧
              c.heap ≤ (18 * mOn + 11) * primUnitHeap cH maxB + 140 * (vs.roTree.height + 1) + 330 * mOn + 30 * maxB + 1510))) := by
  change EvalOk _ _ _ _ _ _ (Handle1Post emitPrim cS cB cH mOn mOff vs gq)
  rcases fuel_succ_ro hFuel with ⟨f, rfl, hF⟩
  unfold handle1Fn shcrHandle1Spec
  rw [dispatchSpec_toPure_congr emitPrim tb? sIdx b (vs1 := (toPure vs).toVM .empty) (vs2 := vs) rfl]
  simp only [seqList]
  refine evalOk_peel_regs (n := 1) (cPre := { steps := 1, heap := 2 }) (envAgrees_mkCalleeEnv _) rfl ?_; intro _ hA1
  have hD := eval_dispatchFn hO hC tb? sIdx S b (fuel := f) vs hSt hRU gq true hF
  refine EvalOk.map_comp (shcrContApplyPure (toPure vs))
    (evalOk_call_regs (args := [0, 1, 2]) (shcrFProg_get_dispatch tb? sIdx S b) rfl hA1 rfl ?_) (fun _ _ _ h => h)
  refine hD.conseq rfl fun res e0 c0 h => ?_
  rcases h with ⟨t', he0, hSt', hRU', hPF', _, hInl', hT1, hT2, hT3, hS1, hS2, hqT, hqF, hInvFn⟩
  have hRoC : ∀ {maxB : Nat},
      c0.steps ≤ 200 * (vs.roTree.height + 1) + 170 ∧ c0.bulk ≤ 4 * (vs.roTree.height + 1) * maxB + 20 ∧
      c0.heap ≤ 140 * (vs.roTree.height + 1) + 180 →
      ({ steps := 1, heap := 2 } + ({ steps := [0, 1, 2].length + 2 } + c0)).steps ≤ 200 * (vs.roTree.height + 1) + 180 ∧
      ({ steps := 1, heap := 2 } + ({ steps := [0, 1, 2].length + 2 } + c0)).bulk ≤ 4 * (vs.roTree.height + 1) * maxB + 20 ∧
      ({ steps := 1, heap := 2 } + ({ steps := [0, 1, 2].length + 2 } + c0)).heap ≤ 140 * (vs.roTree.height + 1) + 185 := by
    intro maxB h; rcases h with ⟨hs, hb, hh⟩
    simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, Nat.zero_add]
    exact ⟨nle_trans [vs.roTree.height + 1] (Nat.add_le_add_left (Nat.add_le_add (show _ ≤ 5 from le_of_ble rfl) hs) 1)
        (e1 := 1 + (5 + (200 * nv 0 + 170))) (e2 := 200 * nv 0 + 180), hb,
      nle_trans [vs.roTree.height + 1] (Nat.add_le_add_left hh 2) (e1 := 2 + (140 * nv 0 + 180)) (e2 := 140 * nv 0 + 185)⟩
  have hOnC : ∀ {maxB : Nat},
      c0.steps ≤ (18 * mOn + 11) * primUnitStep cS maxB + 200 * (vs.roTree.height + 1) + 310 * mOn + 1250 ∧
      c0.bulk ≤ (18 * mOn + 11) * primUnitBulk cB maxB + (4 * (vs.roTree.height + 1) + 15 * mOn + 30) * maxB + 550 ∧
      c0.heap ≤ (18 * mOn + 11) * primUnitHeap cH maxB + 140 * (vs.roTree.height + 1) + 330 * mOn + 30 * maxB + 1500 →
      ({ steps := 1, heap := 2 } + ({ steps := [0, 1, 2].length + 2 } + c0)).steps ≤
        (18 * mOn + 11) * primUnitStep cS maxB + 200 * (vs.roTree.height + 1) + 310 * mOn + 1260 ∧
      ({ steps := 1, heap := 2 } + ({ steps := [0, 1, 2].length + 2 } + c0)).bulk ≤
        (18 * mOn + 11) * primUnitBulk cB maxB + (4 * (vs.roTree.height + 1) + 15 * mOn + 30) * maxB + 550 ∧
      ({ steps := 1, heap := 2 } + ({ steps := [0, 1, 2].length + 2 } + c0)).heap ≤
        (18 * mOn + 11) * primUnitHeap cH maxB + 140 * (vs.roTree.height + 1) + 330 * mOn + 30 * maxB + 1510 := by
    intro maxB h; rcases h with ⟨hs, hb, hh⟩
    simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, Nat.zero_add]
    exact ⟨nle_trans [mOn, primUnitStep cS maxB, vs.roTree.height + 1]
        (Nat.add_le_add_left (Nat.add_le_add (show _ ≤ 5 from le_of_ble rfl) hs) 1)
        (e1 := 1 + (5 + ((18 * nv 0 + 11) * nv 1 + 200 * nv 2 + 310 * nv 0 + 1250)))
        (e2 := (18 * nv 0 + 11) * nv 1 + 200 * nv 2 + 310 * nv 0 + 1260), hb,
      nle_trans [mOn, primUnitHeap cH maxB, vs.roTree.height + 1, maxB] (Nat.add_le_add_left hh 2)
        (e1 := 2 + ((18 * nv 0 + 11) * nv 1 + 140 * nv 2 + 330 * nv 0 + 30 * nv 3 + 1500))
        (e2 := (18 * nv 0 + 11) * nv 1 + 140 * nv 2 + 330 * nv 0 + 30 * nv 3 + 1510)⟩
  cases res with
  | inl p =>
      refine ⟨t', (by simp only [Function.update_self, shcrContApplyPure, shcrContApply, shcrContToFVal, toPure, ShcrPureState.toVM] at he0 ⊢; exact he0),
        hSt', hRU', hPF', fun _ _ heq => (by cases heq; exact hInl' p.1 p.2 rfl), fun _ _ heq => (by cases heq),
        hT1, hT2, hT3, hS1, hS2,
        fun h => by simp only [fcost_add_q, Nat.zero_add]; exact hqT h,
        fun h => by simp only [fcost_add_q, Nat.zero_add]; exact hqF h, fun hES hInv hQ => ?_⟩
      rcases hInvFn hES hInv hQ with ⟨hInv', hRB, hT, hF⟩
      exact ⟨hInv', fun _ _ heq => (by cases heq; exact hRB p.1 p.2 rfl), fun _ _ heq => (by cases heq),
        fun h => hRoC (hT h), fun h => hOnC (hF h)⟩
  | inr p =>
      refine ⟨vs.roTree, (by simp only [Function.update_self, shcrContApplyPure, shcrContApply, shcrContToFVal, toPure, ShcrPureState.toVM] at he0 ⊢; exact he0),
        hSt', hRU', hPF', fun _ _ heq => (by cases heq), fun _ _ heq => (by cases heq; exact ⟨p, rfl, rfl, rfl⟩),
        hT1, hT2, hT3, hS1, hS2,
        fun h => by simp only [fcost_add_q, Nat.zero_add]; exact hqT h,
        fun h => by simp only [fcost_add_q, Nat.zero_add]; exact hqF h, fun hES hInv hQ => ?_⟩
      rcases hInvFn hES hInv hQ with ⟨hInv', _, hT, hF⟩
      exact ⟨hInv', fun _ _ heq => (by cases heq), fun _ _ heq => (by cases heq; exact hInv'.metaBytes.2.2.1),
        fun h => hRoC (hT h), fun h => hOnC (hF h)⟩

theorem evalDistEq_shcrHandle1Spec {S : Setup} (P : Primitives) {mOn mOff : Nat}
    (tb? : Option Nat) (sIdx : Nat) (b : QueryBudget) (hM : mOn ≤ b.q_total)
    (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs)
    (hst : KeyIndShCrState S) (hEq : vs.hst = stripProvHst hst) (hTb : hst.targetBIdx? = tb?)
    (gq : KeyIndQuery S) (cont : (keyIndSpec S).Range gq → OracleComp (unifSpec + keyIndSpec S) Bool) :
    EvalDistEq (simulateQ (primBaseImpl P) (shcrHandle1Spec primQueryOp tb? sIdx b (toPure vs) gq))
      ((fun out => match out with
          | .inl (resp, hst') => .inl (resp, { toPure vs with hst := stripProvHst hst' })
          | .inr p => .inr (p.2.1.pqspkB, { toPure vs with chosenPk := p.2.1.pqspkB, paused? := some p })) <$>
        simulateQ (primBaseImpl P) (do
          match ← tryPauseKeyIndQueryPrim S sIdx gq cont hst with
          | some pd => pure (.inr (pd.sid, pd.bundle, pauseUserIdx gq, pd.uEntry))
          | none => Sum.inl <$> (pqxdhKeyIndShCrActivePrimImpl1Key true S gq).run hst)) := by
  unfold shcrHandle1Spec
  rw [dispatchSpec_toPure_congr primQueryOp tb? sIdx b (vs1 := (toPure vs).toVM .empty) (vs2 := vs) rfl]
  simp only [simulateQ_map]
  refine (EvalDistEq.map_congr (f := shcrContApplyPure (toPure vs))
    (evalDistEq_dispatchSpec_stage1 P tb? sIdx b hM vs hSt hst hEq hTb gq cont)).trans (evalDistEq_of_eq ?_)
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]; congr 1; funext x; cases x <;> rfl

theorem eval_onHalt1Fn {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) (fuel : Nat)
    (vs : ShcrVMState S) (aOut : Bool) :
    EvalOk oracleSem (shcrFProg tb? sIdx S b) fuel onHalt1Fn.body
      (mkCalleeEnv [shcrVMStateToFVal vs]) (shcrOnHalt1Spec (W := W) (toPure vs) aOut)
      (fun res e' c => res = (vs.hst.targetPk, toPure vs) ∧
        e' 0 = .tuple [shcrVMStateToFVal vs, .bytes vs.hst.targetPk] ∧
        c.q = 0 ∧ c.steps ≤ 10 ∧ c.bulk = 0 ∧ c.heap ≤ 10) := by
  unfold onHalt1Fn shcrOnHalt1Spec
  refine evalOk_block_regs (c := { steps := 5, heap := 4 }) (envAgrees_mkCalleeEnv _) rfl rfl ?_; intro _ hA
  exact ⟨rfl, hA.get 0 rfl, rfl, le_of_ble rfl, rfl, le_of_ble rfl⟩

theorem eval_resumeFn_halted {ι : Type} {W : OracleSpec ι}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {oracleSem : OracleHandler W} {qCost : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost} {cS cB cH : Nat}
    (hO : HandlesPrimOracle emitPrim oracleSem qCost) (hC : PrimCostBounded qCost cS cB cH)
    (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget)
    {mOn mOff fuel : Nat} (hFuel : min b.q_total mOn + 3 ≤ fuel)
    (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs) (hNone : vs.paused? = none) (x2 : Bytes × Bytes) :
    EvalOk oracleSem (shcrFProg tb? sIdx S b) fuel resumeFn.body
      (mkCalleeEnv [shcrVMStateToFVal vs, bytesPairToFVal x2]) (shcrEarlyFinishSpec emitPrim b (toPure vs) x2)
      (fun out e' c =>
        e' 0 = .tagged 1 (.bytes out) ∧ (out = x2.2 ∨ out ∈ vs.hst.recvKemRecs.map fun r => r.kemCt) ∧
        c.q ≤ min b.q_total mOn ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → ShcrVMInv S mOn mOff maxB vs → x2.1.length ≤ maxB → x2.2.length ≤ maxB →
          out.length ≤ maxB ∧ c.steps ≤ min b.q_total mOn * (primUnitStep cS maxB + 25) + 60 ∧
          c.bulk ≤ min b.q_total mOn * (primUnitBulk cB maxB + 2 * maxB) + maxB ∧
          c.heap ≤ min b.q_total mOn * (primUnitHeap cH maxB + 25) + 60)) := by
  rcases fuel_succ_of_add_le (n := min b.q_total mOn + 2) hFuel with ⟨f, rfl, hF⟩
  unfold resumeFn shcrEarlyFinishSpec; dsimp only [seqList]
  refine evalOk_peel_regs (n := 4) (cPre := { steps := 4 }) (envAgrees_mkCalleeEnv _) rfl ?_; intro _ hA0
  have hA0' := hA0.rebind 5 (.tagged 0 .unit) (by rw [hA0.get 5 rfl, hNone]; rfl)
  refine evalOk_peel_regs (n := 3) (cPre := { steps := 3, heap := 6 }) hA0' rfl ?_; intro _ hA1
  refine evalOk_ifTrue_true_regs hA1 rfl rfl ?_
  refine evalOk_peel_regs (n := 4) (cPre := { steps := 4 }) hA1 rfl ?_; intro _ hA2
  have hA2' := hA2.rebind 12 (.list ((vs.hst.recvKemRecs.map fun r => r.kemCt).map FVal.bytes))
    (by rw [hA2.get 12 rfl, List.map_map]; rfl)
  have hMin : min b.q_total (vs.hst.recvKemRecs.map fun r => r.kemCt).length ≤ min b.q_total mOn :=
    min_le_min_left (by rw [List.length_map]; exact hSt.recvLen)
  have hExt := eval_extractCollidingFn hO hC (shcrFProg_cryptoInstalled tb? sIdx S b) b.q_total
    vs.hst.targetPk vs.hst.targetSk vs.chosenPk x2.1 x2.2 (vs.hst.recvKemRecs.map fun r => r.kemCt)
    (fuel := f) (Nat.le_trans (Nat.add_le_add_right hMin 2) hF)
  refine eval_call_mkTag_regs (dst := 13) (tag := 1) (args := [9, 10, 11, 2, 3, 12])
    (shcrFProg_get_extractColliding tb? sIdx S b) rfl hA2' rfl ?_
  refine hExt.conseq rfl fun out e0 c0 h => ?_
  rcases h with ⟨h1, hMemOut, hq, hInvFn⟩
  refine ⟨by rw [Function.update_self, h1], hMemOut,
    by simp only [fcost_add_q, Nat.zero_add]; exact Nat.le_trans hq hMin,
    fun {maxB} hES hInv hx1 hx2 => ?_⟩
  have hCands : ∀ x ∈ vs.hst.recvKemRecs.map fun r => r.kemCt, x.length ≤ maxB := fun x hx => by
    rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩; exact hInv.recvBytes r hr
  rcases hInvFn hES hInv.maxBGe hInv.metaBytes.1 hInv.metaBytes.2.1 hInv.metaBytes.2.2.1 hx1 hx2 hCands with ⟨hs, hb, hh⟩
  have hOutLen : out.length ≤ maxB := by rcases hMemOut with rfl | hIn; exact hx2; exact hCands out hIn
  have hs' := Nat.le_trans hs (Nat.add_le_add_right (Nat.mul_le_mul_right _ hMin) 20)
  have hh' := Nat.le_trans hh (Nat.add_le_add_right (Nat.mul_le_mul_right _ hMin) 20)
  simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, Nat.zero_add]
  exact ⟨hOutLen,
    nle_trans [min b.q_total mOn, primUnitStep cS maxB]
      (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
        (Nat.add_le_add (show _ ≤ 9 from le_of_ble rfl) hs') 4) 1) 3) 4)
      (e1 := 4 + (3 + (1 + (4 + (9 + (nv 0 * (nv 1 + 25) + 20)))))) (e2 := nv 0 * (nv 1 + 25) + 60),
    Nat.le_trans hb (Nat.add_le_add_right (Nat.mul_le_mul_right _ hMin) maxB),
    nle_trans [min b.q_total mOn, primUnitHeap cH maxB]
      (Nat.add_le_add_left (Nat.add_le_add_left hh' 3) 6)
      (e1 := 6 + (3 + (nv 0 * (nv 1 + 25) + 20))) (e2 := nv 0 * (nv 1 + 25) + 60)⟩

private def ResumePausedPost {ι : Type} {W : OracleSpec ι} {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (cS cB cH mOn mOff : Nat) (vs : ShcrVMState S) (x2 : Bytes × Bytes)
    (res : KeyIndResponse × ShcrPureState S) (e' : FEnv) (c : FCost) : Prop :=
  ∃ t',
    let vs' := res.2.toVM t'
    e' 0 = .tagged 0 (.tuple [shcrVMStateToFVal vs', keyIndRespToFVal res.1]) ∧
    ShcrVMStructInv S (mOn + 1) mOff vs' ∧ RespUsedInv vs' ∧ PausedFresh vs' ∧
    vs'.paused? = none ∧ vs'.chosenPk = vs.chosenPk ∧ vs'.hst.targetPk = vs.hst.targetPk ∧
    vs'.hst.targetSk = vs.hst.targetSk ∧ vs'.hst.targetBIdx? = vs.hst.targetBIdx? ∧
    vs'.chalSs = x2.1 ∧ vs'.chalCt = x2.2 ∧ c.q ≤ 10 * mOn + 5 ∧
    (∀ {maxB : Nat}, EmitShort emitPrim → ShcrVMInv S mOn mOff maxB vs →
      x2.1.length + 2 ^ 16 + 32 ≤ maxB → x2.2.length ≤ maxB →
      ShcrVMInv S (mOn + 1) mOff maxB vs' ∧ respBytesLe maxB res.1 ∧
      c.steps ≤ (10 * mOn + 5) * primUnitStep cS maxB + 200 * (vs.roTree.height + 1) + 120 * mOn + 670 ∧
      c.bulk ≤ (10 * mOn + 5) * primUnitBulk cB maxB + (4 * (vs.roTree.height + 1) + 8 * mOn + 25) * maxB + 160 ∧
      c.heap ≤ (10 * mOn + 5) * primUnitHeap cH maxB + 140 * (vs.roTree.height + 1) + 120 * mOn + 25 * maxB + 720)

theorem eval_resumeFn_paused {ι : Type} {W : OracleSpec ι}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {oracleSem : OracleHandler W} {qCost : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost} {cS cB cH : Nat}
    (hO : HandlesPrimOracle emitPrim oracleSem qCost) (hC : PrimCostBounded qCost cS cB cH)
    (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget)
    {mOn mOff fuel : Nat} (hFuel : mOn + 2 * Nat.log2 (mOff + mOn + 1) + 9 ≤ fuel)
    (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs) (hRU : RespUsedInv vs) (hPF : PausedFresh vs)
    {pData : SessionId S × PreKeyBundleInput × Nat × PrincipalEntry}
    (hPaused : vs.paused? = some pData) (x2 : Bytes × Bytes) :
    EvalOk oracleSem (shcrFProg tb? sIdx S b) fuel resumeFn.body
      (mkCalleeEnv [shcrVMStateToFVal vs, bytesPairToFVal x2]) (shcrResumePausedSpec emitPrim (toPure vs) x2)
      (fun res e' c =>
        ∃ t',
          let vs' := res.2.toVM t'
          e' 0 = .tagged 0 (.tuple [shcrVMStateToFVal vs', keyIndRespToFVal res.1]) ∧
          ShcrVMStructInv S (mOn + 1) mOff vs' ∧ RespUsedInv vs' ∧ PausedFresh vs' ∧
          vs'.paused? = none ∧ vs'.chosenPk = vs.chosenPk ∧ vs'.hst.targetPk = vs.hst.targetPk ∧
          vs'.hst.targetSk = vs.hst.targetSk ∧ vs'.hst.targetBIdx? = vs.hst.targetBIdx? ∧
          vs'.chalSs = x2.1 ∧ vs'.chalCt = x2.2 ∧ c.q ≤ 10 * mOn + 5 ∧
          (∀ {maxB : Nat}, EmitShort emitPrim → ShcrVMInv S mOn mOff maxB vs →
            x2.1.length + 2 ^ 16 + 32 ≤ maxB → x2.2.length ≤ maxB →
            ShcrVMInv S (mOn + 1) mOff maxB vs' ∧ respBytesLe maxB res.1 ∧
            c.steps ≤ (10 * mOn + 5) * primUnitStep cS maxB + 200 * (vs.roTree.height + 1) + 120 * mOn + 670 ∧
            c.bulk ≤ (10 * mOn + 5) * primUnitBulk cB maxB + (4 * (vs.roTree.height + 1) + 8 * mOn + 25) * maxB + 160 ∧
            c.heap ≤ (10 * mOn + 5) * primUnitHeap cH maxB + 140 * (vs.roTree.height + 1) + 120 * mOn + 25 * maxB + 720)) := by
  change EvalOk _ _ _ _ _ _ (ResumePausedPost emitPrim cS cB cH mOn mOff vs x2)
  rcases fuel_succ_of_add_le (n := mOn + 2 * Nat.log2 (mOff + mOn + 1) + 8) hFuel with ⟨f, rfl, hF⟩
  rcases pData with ⟨sid, bundle, uIdx, uEntry⟩
  have ⟨hSidKind, hSidFresh⟩ := hPF _ hPaused
  let vsMid : ShcrVMState S := { vs with paused? := none, chalSs := x2.1, chalCt := x2.2 }
  have hStMid : ShcrVMStructInv S mOn mOff vsMid :=
    ⟨hSt.roWf, hSt.roSync, hSt.roSize, hSt.roAllDRKey, hSt.oneKey, hSt.prinKeys, hSt.spkKeys,
     hSt.opkKeys, hSt.sessKeys, hSt.respKeys, hSt.prinLen, hSt.spkLen, hSt.opkLen, hSt.sessLen,
     hSt.respLen, hSt.usedOpkLen, hSt.usedNoLen, hSt.seenLen, hSt.advLen, hSt.recvLen, hSt.sendLe,
     hSt.usedOpkKeys, hSt.usedNoKeys, hSt.seenKeys, fun _ h => by cases h⟩
  unfold resumeFn shcrResumePausedSpec
  rw [show (toPure vs).paused? = some (sid, bundle, uIdx, uEntry) from hPaused]; dsimp only [seqList]
  refine evalOk_peel_regs (n := 4) (cPre := { steps := 4 }) (envAgrees_mkCalleeEnv _) rfl ?_; intro _ hA0
  have hA0' := hA0.rebind 5 (.tagged 1 (pausedToFVal (sid, bundle, uIdx, uEntry))) (by rw [hA0.get 5 rfl, hPaused]; rfl)
  refine evalOk_peel_regs (n := 3) (cPre := { steps := 3, heap := 6 }) hA0' rfl ?_; intro _ hA1
  refine evalOk_ifTrue_false_regs hA1 rfl rfl ?_
  refine evalOk_peel_regs (n := 10) (cPre := { steps := 10, bulk := 33, heap := 45 }) hA1 rfl ?_; intro _ hA2
  have hA2p : EnvAgrees _ [(0, shcrVMStateToFVal vsMid), (2, .bytes x2.1), (3, .bytes x2.2),
      (9, sessionIdToFVal sid), (10, preKeyBundleToFVal bundle), (11, prinEntryToFVal uIdx uEntry)] :=
    EnvAgrees.cons (by rw [hA2.get 0 rfl]; rfl) <| mkReg hA2 2 rfl <| mkReg hA2 3 rfl <|
    mkReg hA2 9 rfl <| mkReg hA2 10 rfl <| mkReg hA2 11 rfl .nil
  clear hA0 hA0' hA1 hA2
  refine evalOk_seq_randBytes_regs (nBytes := 32) hA2p fun ekASk hEkLen _ hA3 => ?_
  have hFI := evalOk_strengthen_support (eval_finishInitiateFn hO hC (shcrFProg_hasAvlFns tb? sIdx S b) (shcrFProg_cryptoInstalled tb? sIdx S b)
    (shcrFProg_get_evalRo tb? sIdx S b) (shcrFProg_getElem_tail tb? sIdx S b (k := 8) (by decide))
    (shcrFProg_getElem_tail tb? sIdx S b (k := 13) (by decide)) (shcrFProg_getElem_tail tb? sIdx S b (k := 14) (by decide))
    (fuel := f) (Nat.le_trans (Nat.add_le_add_left (le_of_ble rfl) _) hF) vsMid hStMid sid hSidKind hSidFresh bundle uIdx uEntry ekASk x2.1 x2.2)
    (fun a ha => support_finishInitiateSpec_aux ha)
  refine (EvalOk.map_comp (fun p : KeyIndResponse × KeyIndShCrState S =>
      (p.1, { toPure vs with hst := p.2, paused? := none, chalSs := x2.1, chalCt := x2.2 }))
    (eval_call_mkTag_regs (dst := 14) (tag := 0) (args := [0, 9, 10, 11, 13, 2, 3])
      (shcrFProg_get_finishInitiate tb? sIdx S b) rfl hA3 rfl ?_) (fun _ _ _ h => h)).conseq
    (by simp only [map_eq_bind_pure_comp, Function.comp_def]; rfl) (fun _ _ _ h => h)
  refine hFI.conseq rfl fun res e0 c0 h => ?_
  rcases h with ⟨⟨t', he0', hSt', hq', hInvFn⟩, hResp', hOpk', hNo', hT1, hT2, hT3, hSessOut⟩
  refine ⟨t', (by simp only [Function.update_self, toPure, ShcrPureState.toVM, vsMid] at he0' ⊢; exact congrArg (FVal.tagged 0) he0'),
    hSt', respUsedInv_of_eq hResp' hOpk' hNo' hRU, fun _ h => (by cases h), rfl, rfl, hT1, hT2, hT3, rfl, rfl,
    by simp only [fcost_add_q, Nat.zero_add]; exact hq', fun {maxB} hES hInv hSs hCt => ?_⟩
  have hPOk := hInv.pausedOk _ hPaused
  have hInvMid : ShcrVMInv S mOn mOff maxB vsMid :=
    ⟨hInv.maxBGe, hInv.roWf, hInv.roSync, hInv.roSize, hInv.roAllKV, hInv.oneKey, hInv.prinKeys,
     hInv.spkKeys, hInv.opkKeys, hInv.sessKeys, hInv.respKeys, hInv.prinLen, hInv.spkLen,
     hInv.opkLen, hInv.sessLen, hInv.respLen, hInv.usedOpkLen, hInv.usedNoLen, hInv.seenLen,
     hInv.advLen, hInv.recvLen, hInv.sendLe, hInv.prinBytes, hInv.spkBytes, hInv.opkBytes,
     hInv.sessBytes, hInv.respBytes, hInv.usedOpkKeys, hInv.usedNoKeys, hInv.seenKeys,
     hInv.seenBytes, hInv.advBytes, hInv.recvBytes,
     ⟨hInv.metaBytes.1, hInv.metaBytes.2.1, hInv.metaBytes.2.2.1, le_left_of_add (le_left_of_add hSs), hCt⟩, fun _ h => by cases h⟩
  have hEkB : ekASk.length ≤ maxB := by rw [hEkLen]; exact Nat.le_trans (le_of_ble rfl) hInv.maxBGe
  rcases hInvFn hES hInvMid hPOk.1 hPOk.2.2.1 hPOk.2.2.2.1 hEkB hSs hCt with ⟨hInv', hs, hb, hh⟩
  simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, Nat.zero_add]
  refine ⟨hInv', ?_,
    nle_trans [mOn, primUnitStep cS maxB, vs.roTree.height + 1]
      (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
        (Nat.add_le_add (show _ ≤ 10 from le_of_ble rfl) hs) 33) 10) 1) 3) 4)
      (e1 := 4 + (3 + (1 + (10 + (33 + (10 + ((10 * nv 0 + 5) * nv 1 + 200 * nv 2 + 120 * nv 0 + 600)))))))
      (e2 := (10 * nv 0 + 5) * nv 1 + 200 * nv 2 + 120 * nv 0 + 670),
    nle_trans [mOn, primUnitBulk cB maxB, vs.roTree.height + 1, maxB] (Nat.add_le_add_left hb 33)
      (e1 := 33 + ((10 * nv 0 + 5) * nv 1 + (4 * nv 2 + 8 * nv 0 + 25) * nv 3 + 120))
      (e2 := (10 * nv 0 + 5) * nv 1 + (4 * nv 2 + 8 * nv 0 + 25) * nv 3 + 160),
    nle_trans [mOn, primUnitHeap cH maxB, vs.roTree.height + 1, maxB]
      (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left hh 3) 34) 45) 6)
      (e1 := 6 + (45 + (34 + (3 + ((10 * nv 0 + 5) * nv 1 + 140 * nv 2 + 120 * nv 0 + 25 * nv 3 + 600)))))
      (e2 := (10 * nv 0 + 5) * nv 1 + 140 * nv 2 + 120 * nv 0 + 25 * nv 3 + 720)⟩
  rcases hSessOut with ⟨s, hsMem, hr | hr⟩
  · rw [hr]; have hsb := hInv'.sessBytes s hsMem; exact ⟨hsb.2.2.2.2.1, hsb.2.2.2.2.2.1, hsb.2.2.2.2.2.2.1⟩
  · rw [hr]; have hsb := hInv'.sessBytes s hsMem
    exact ⟨hsb.2.2.2.2.2.2.2.1, hsb.2.2.2.2.2.2.2.2.1, hsb.2.2.2.2.2.2.2.2.2.1, hsb.2.2.2.2.1, hsb.2.2.2.2.2.1, hsb.2.2.2.2.2.2.1⟩

theorem evalDistEq_shcrResumePausedSpec {S : Setup} (P : Primitives) {mOn mOff : Nat}
    (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs)
    (hst : KeyIndShCrState S) (hEq : vs.hst = stripProvHst hst)
    {sid : SessionId S} {bundle : PreKeyBundleInput} {uIdx : Nat} {uEntry : PrincipalEntry}
    (hPaused : vs.paused? = some (sid, bundle, uIdx, uEntry)) (ss ct : Bytes) :
    EvalDistEq (simulateQ (primBaseImpl P) (shcrResumePausedSpec primQueryOp (toPure vs) (ss, ct)))
      ((fun p : KeyIndResponse × KeyIndShCrState S =>
          (p.1, { toPure vs with hst := stripProvHst p.2, paused? := none, chalSs := ss, chalCt := ct })) <$>
        simulateQ (primBaseImpl P) (postKemKeyIndPrim S sid bundle uEntry hst ss ct)) := by
  unfold shcrResumePausedSpec postKemKeyIndPrim
  rw [show (toPure vs).paused? = some (sid, bundle, uIdx, uEntry) from hPaused]
  simp only [simulateQ_bind, simulateQ_pure]
  have hEk : EvalDistEq (simulateQ (primBaseImpl P) (sampleBytes (W := primSpec) 32))
      (simulateQ (primBaseImpl P) (embedUnif sampleScalar32)) := by
    rw [simulateQ_primBaseImpl_embedUnif]; exact evalDistEq_simulateQ_sampleBytes_32 P
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  exact EvalDistEq.bind_congr hEk fun ekASk => by
    have hF := evalDistEq_finishInitiateSpec P vs hSt hst hEq sid bundle uEntry ekASk ss ct
    have hM := EvalDistEq.map_congr (f := fun p : KeyIndResponse × KeyIndShCrState S =>
      (p.1, { toPure vs with hst := p.2, paused? := none, chalSs := ss, chalCt := ct })) hF
    have hCongr : finishInitiateSpec primQueryOp ({ toPure vs with paused? := none, chalSs := ss, chalCt := ct }.toVM .empty)
        sid bundle uEntry ekASk ss ct = finishInitiateSpec primQueryOp vs sid bundle uEntry ekASk ss ct := by
      simp only [finishInitiateSpec, toPure, ShcrPureState.toVM]
    rw [hCongr]
    exact (evalDistEq_of_eq (by simp only [map_eq_bind_pure_comp, Function.comp_def])).trans (hM.trans (evalDistEq_of_eq (by
      simp only [simulateQ_bind, simulateQ_pure, map_eq_bind_pure_comp, bind_assoc, pure_bind,
        Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq])))

theorem simulateQ_shcrEarlyFinishSpec {S : Setup} (P : Primitives) (b : QueryBudget)
    (st : ShcrPureState S) (ss ct : Bytes) :
    simulateQ (primBaseImpl P) (shcrEarlyFinishSpec primQueryOp b st (ss, ct)) =
      simulateQ (primBaseImpl P)
        (extractCollidingKemCtPrim b.q_total st.hst.targetPk st.hst.targetSk st.chosenPk ct ss st.hst.recvKemRecs) :=
  simulateQ_extractCollidingSpec P b.q_total st.hst.targetPk st.hst.targetSk st.chosenPk ss ct st.hst.recvKemRecs

private def Handle2Post {ι : Type} {W : OracleSpec ι} {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (cS cB cH mOn mOff : Nat) (vs : ShcrVMState S) (gq : KeyIndQuery S)
    (res : KeyIndResponse × ShcrPureState S) (e' : FEnv) (c : FCost) : Prop :=
  ∃ t',
    let mOn' := if isRoQuery gq then mOn else mOn + 1
    let mOff' := if isRoQuery gq then mOff + 1 else mOff
    let vs' := res.2.toVM t'
    e' 0 = .tuple [shcrVMStateToFVal vs', keyIndRespToFVal res.1] ∧
    ShcrVMStructInv S mOn' mOff' vs' ∧ RespUsedInv vs' ∧ (vs.paused? = none → PausedFresh vs') ∧
    vs'.paused? = vs.paused? ∧ vs'.chosenPk = vs.chosenPk ∧ vs'.hst.targetPk = vs.hst.targetPk ∧
    vs'.hst.targetSk = vs.hst.targetSk ∧ vs'.hst.targetBIdx? = vs.hst.targetBIdx? ∧
    vs'.chalSs = vs.chalSs ∧ vs'.chalCt = vs.chalCt ∧
    (isRoQuery gq = true → c.q = 0) ∧ (isRoQuery gq = false → c.q ≤ 18 * mOn + 11) ∧
    (∀ {maxB : Nat}, EmitShort emitPrim → ShcrVMInv S mOn mOff maxB vs → queryBytesLe maxB gq →
      ShcrVMInv S mOn' mOff' maxB vs' ∧ respBytesLe maxB res.1 ∧
      (isRoQuery gq = true → c.steps ≤ 200 * (vs.roTree.height + 1) + 185 ∧ c.bulk ≤ 4 * (vs.roTree.height + 1) * maxB + 20 ∧ c.heap ≤ 140 * (vs.roTree.height + 1) + 185) ∧
      (isRoQuery gq = false → c.steps ≤ (18 * mOn + 11) * primUnitStep cS maxB + 200 * (vs.roTree.height + 1) + 310 * mOn + 1265 ∧
        c.bulk ≤ (18 * mOn + 11) * primUnitBulk cB maxB + (4 * (vs.roTree.height + 1) + 15 * mOn + 30) * maxB + 550 ∧
        c.heap ≤ (18 * mOn + 11) * primUnitHeap cH maxB + 140 * (vs.roTree.height + 1) + 330 * mOn + 30 * maxB + 1510))

theorem eval_handle2Fn {ι : Type} {W : OracleSpec ι}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {oracleSem : OracleHandler W} {qCost : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost} {cS cB cH : Nat}
    (hO : HandlesPrimOracle emitPrim oracleSem qCost) (hC : PrimCostBounded qCost cS cB cH)
    (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget)
    {mOn mOff fuel : Nat} (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs)
    (hRU : RespUsedInv vs) (gq : KeyIndQuery S)
    (hFuel : (if isRoQuery gq then 2 * Nat.log2 (mOff + mOn + 1) + 7
              else mOn + 2 * Nat.log2 (mOff + mOn + 1) + 11) ≤ fuel) :
    EvalOk oracleSem (shcrFProg tb? sIdx S b) fuel handle2Fn.body
      (mkCalleeEnv [shcrVMStateToFVal vs, keyIndQueryToFVal gq])
      (shcrHandle2Spec emitPrim tb? sIdx b (toPure vs) gq)
      (fun res e' c =>
        ∃ t',
          let mOn' := if isRoQuery gq then mOn else mOn + 1
          let mOff' := if isRoQuery gq then mOff + 1 else mOff
          let vs' := res.2.toVM t'
          e' 0 = .tuple [shcrVMStateToFVal vs', keyIndRespToFVal res.1] ∧
          ShcrVMStructInv S mOn' mOff' vs' ∧ RespUsedInv vs' ∧ (vs.paused? = none → PausedFresh vs') ∧
          vs'.paused? = vs.paused? ∧ vs'.chosenPk = vs.chosenPk ∧ vs'.hst.targetPk = vs.hst.targetPk ∧
          vs'.hst.targetSk = vs.hst.targetSk ∧ vs'.hst.targetBIdx? = vs.hst.targetBIdx? ∧
          vs'.chalSs = vs.chalSs ∧ vs'.chalCt = vs.chalCt ∧
          (isRoQuery gq = true → c.q = 0) ∧ (isRoQuery gq = false → c.q ≤ 18 * mOn + 11) ∧
          (∀ {maxB : Nat}, EmitShort emitPrim → ShcrVMInv S mOn mOff maxB vs → queryBytesLe maxB gq →
            ShcrVMInv S mOn' mOff' maxB vs' ∧ respBytesLe maxB res.1 ∧
            (isRoQuery gq = true → c.steps ≤ 200 * (vs.roTree.height + 1) + 185 ∧ c.bulk ≤ 4 * (vs.roTree.height + 1) * maxB + 20 ∧ c.heap ≤ 140 * (vs.roTree.height + 1) + 185) ∧
            (isRoQuery gq = false → c.steps ≤ (18 * mOn + 11) * primUnitStep cS maxB + 200 * (vs.roTree.height + 1) + 310 * mOn + 1265 ∧
              c.bulk ≤ (18 * mOn + 11) * primUnitBulk cB maxB + (4 * (vs.roTree.height + 1) + 15 * mOn + 30) * maxB + 550 ∧
              c.heap ≤ (18 * mOn + 11) * primUnitHeap cH maxB + 140 * (vs.roTree.height + 1) + 330 * mOn + 30 * maxB + 1510))) := by
  change EvalOk _ _ _ _ _ _ (Handle2Post emitPrim cS cB cH mOn mOff vs gq)
  rcases fuel_succ_ro hFuel with ⟨f, rfl, hF⟩
  unfold handle2Fn shcrHandle2Spec
  rw [dispatchSpec_toPure_congr emitPrim tb? sIdx b (vs1 := (toPure vs).toVM .empty) (vs2 := vs) rfl]
  simp only [seqList]
  refine evalOk_peel_regs (n := 1) (cPre := { steps := 1, heap := 2 }) (envAgrees_mkCalleeEnv _) rfl ?_; intro _ hA1
  have hD := eval_dispatchFn hO hC tb? sIdx S b (fuel := f) vs hSt hRU gq false hF
  have hCall : EvalOk oracleSem (shcrFProg tb? sIdx S b) (f + 1) (.call 3 idDispatch [0, 1, 2]) _
      (dispatchSpec emitPrim tb? sIdx b vs gq false)
      (fun res e1 c1 => ∃ e0 c0, e1 3 = e0 0 ∧ c1 = { steps := 5 } + c0 ∧
        DispatchPost emitPrim cS cB cH mOn mOff vs gq false res e0 c0) :=
    evalOk_call_regs (dst := 3) (args := [0, 1, 2]) (shcrFProg_get_dispatch tb? sIdx S b) rfl hA1 rfl
      (hD.conseq rfl fun res e0 c0 hp => ⟨e0, c0, Function.update_self 3 _ _, rfl, hp⟩)
  rw [map_eq_bind_pure_comp]; dsimp only [Function.comp_def]
  refine ShcrEvalBase.EvalOk.seq_step hCall fun res e1 c1 h => ?_
  rcases h with ⟨e0, c0, he13, hc1, t', he0, hSt', hRU', hPF', hCP', hInl', hT1, hT2, hT3, hS1, hS2, hqT, hqF, hInvFn⟩
  subst hc1
  rcases hCP' rfl with ⟨⟨resp, hst'⟩, rfl⟩
  have hA2 : EnvAgrees e1 [(3, .tagged 0 (.tuple [shcrVMStateToFVal ({ toPure vs with hst := hst' }.toVM t'), keyIndRespToFVal resp]))] :=
    EnvAgrees.cons (by rw [he13]; simpa only [shcrContApply, shcrContToFVal, toPure, ShcrPureState.toVM] using he0) .nil
  refine evalOk_block_regs (c := { steps := 1 }) hA2 rfl rfl ?_; intro _ hA3
  refine ⟨t', hA3.get 0 rfl, hSt', hRU', hPF', (hInl' resp hst' rfl).1, (hInl' resp hst' rfl).2,
    hT1, hT2, hT3, hS1, hS2,
    fun h => by simp only [fcost_add_q, Nat.zero_add, Nat.add_zero]; exact hqT h,
    fun h => by simp only [fcost_add_q, Nat.zero_add, Nat.add_zero]; exact hqF h,
    fun {maxB} hES hInv hQ => ?_⟩
  rcases hInvFn hES hInv hQ with ⟨hInv', hRB, hT, hF⟩
  exact ⟨hInv', hRB resp hst' rfl,
    fun h => by
      rcases hT h with ⟨hs, hb, hh⟩
      simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, Nat.zero_add, Nat.add_zero]
      exact ⟨nle_trans [vs.roTree.height + 1] (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left hs 5) 1) 1)
          (e1 := 1 + ((5 + (200 * nv 0 + 170)) + 1)) (e2 := 200 * nv 0 + 185), hb,
        nle_trans [vs.roTree.height + 1] (Nat.add_le_add_left hh 2) (e1 := 2 + (140 * nv 0 + 180)) (e2 := 140 * nv 0 + 185)⟩,
    fun h => by
      rcases hF h with ⟨hs, hb, hh⟩
      simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, Nat.zero_add, Nat.add_zero]
      exact ⟨nle_trans [mOn, primUnitStep cS maxB, vs.roTree.height + 1]
          (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left hs 5) 1) 1)
          (e1 := 1 + ((5 + ((18 * nv 0 + 11) * nv 1 + 200 * nv 2 + 310 * nv 0 + 1250)) + 1))
          (e2 := (18 * nv 0 + 11) * nv 1 + 200 * nv 2 + 310 * nv 0 + 1265), hb,
        nle_trans [mOn, primUnitHeap cH maxB, vs.roTree.height + 1, maxB] (Nat.add_le_add_left hh 2)
          (e1 := 2 + ((18 * nv 0 + 11) * nv 1 + 140 * nv 2 + 330 * nv 0 + 30 * nv 3 + 1500))
          (e2 := (18 * nv 0 + 11) * nv 1 + 140 * nv 2 + 330 * nv 0 + 30 * nv 3 + 1510)⟩⟩

theorem evalDistEq_shcrHandle2Spec {S : Setup} (P : Primitives) {mOn mOff : Nat}
    (tb? : Option Nat) (sIdx : Nat) (b : QueryBudget) (hM : mOn ≤ b.q_total)
    (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs)
    (hst : KeyIndShCrState S) (hEq : vs.hst = stripProvHst hst) (hTb : hst.targetBIdx? = tb?) (gq : KeyIndQuery S) :
    EvalDistEq (simulateQ (primBaseImpl P) (shcrHandle2Spec primQueryOp tb? sIdx b (toPure vs) gq))
      ((fun p : KeyIndResponse × KeyIndShCrState S => (p.1, { toPure vs with hst := stripProvHst p.2 })) <$>
        simulateQ (primBaseImpl P) ((pqxdhKeyIndShCrActivePrimImpl1Key true S gq).run hst)) := by
  unfold shcrHandle2Spec
  rw [dispatchSpec_toPure_congr primQueryOp tb? sIdx b (vs1 := (toPure vs).toVM .empty) (vs2 := vs) rfl]
  simp only [simulateQ_map]
  refine (EvalDistEq.map_congr
    (f := fun out : ShcrContOut S => match out with | .inl (resp, hst') => (resp, { toPure vs with hst := hst' }) | .inr _ => (.noneResp, toPure vs))
    (evalDistEq_dispatchSpec_stage2 P tb? sIdx b hM vs hSt hst hEq hTb gq)).trans (evalDistEq_of_eq ?_)
  simp only [simulateQ_map]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Sum.map_inl,
    Prod.map_fst, Prod.map_snd, id_eq]

theorem eval_finishFn {ι : Type} {W : OracleSpec ι}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {oracleSem : OracleHandler W} {qCost : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost} {cS cB cH : Nat}
    (hO : HandlesPrimOracle emitPrim oracleSem qCost) (hC : PrimCostBounded qCost cS cB cH)
    (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget)
    {mOn mOff fuel : Nat} (hFuel : min b.q_total mOn + 3 ≤ fuel)
    (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs) (aOut : Bool) :
    EvalOk oracleSem (shcrFProg tb? sIdx S b) fuel finishFn.body
      (mkCalleeEnv [shcrVMStateToFVal vs, .bool aOut]) (shcrFinishSpec emitPrim b (toPure vs) aOut)
      (fun out e' c =>
        e' 0 = .bytes out ∧ (out = vs.chalCt ∨ out ∈ vs.hst.recvKemRecs.map fun r => r.kemCt) ∧
        c.q ≤ min b.q_total mOn ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → ShcrVMInv S mOn mOff maxB vs →
          out.length ≤ maxB ∧ c.steps ≤ min b.q_total mOn * (primUnitStep cS maxB + 25) + 50 ∧
          c.bulk ≤ min b.q_total mOn * (primUnitBulk cB maxB + 2 * maxB) + maxB ∧
          c.heap ≤ min b.q_total mOn * (primUnitHeap cH maxB + 25) + 50)) := by
  rcases fuel_succ_of_add_le (n := min b.q_total mOn + 2) hFuel with ⟨f, rfl, hF⟩
  unfold finishFn shcrFinishSpec; dsimp only [seqList]
  refine evalOk_peel_regs (n := 7) (cPre := { steps := 7 }) (envAgrees_mkCalleeEnv _) rfl ?_; intro _ hA1
  have hA1' := hA1.rebind 8 (.list ((vs.hst.recvKemRecs.map fun r => r.kemCt).map FVal.bytes))
    (by rw [hA1.get 8 rfl, List.map_map]; rfl)
  have hMin : min b.q_total (vs.hst.recvKemRecs.map fun r => r.kemCt).length ≤ min b.q_total mOn :=
    min_le_min_left (by rw [List.length_map]; exact hSt.recvLen)
  have hExt := eval_extractCollidingFn hO hC (shcrFProg_cryptoInstalled tb? sIdx S b) b.q_total
    vs.hst.targetPk vs.hst.targetSk vs.chosenPk vs.chalSs vs.chalCt (vs.hst.recvKemRecs.map fun r => r.kemCt)
    (fuel := f) (Nat.le_trans (Nat.add_le_add_right hMin 2) hF)
  refine evalOk_call_regs (args := [3, 4, 5, 6, 7, 8]) (shcrFProg_get_extractColliding tb? sIdx S b) rfl hA1' rfl ?_
  refine hExt.conseq rfl fun out e0 c0 h => ?_
  rcases h with ⟨h0, hMemOut, hq, hInvFn⟩
  refine ⟨by rw [Function.update_self, h0], hMemOut,
    by simp only [fcost_add_q, Nat.zero_add]; exact Nat.le_trans hq hMin,
    fun {maxB} hES hInv => ?_⟩
  have hCands : ∀ x ∈ vs.hst.recvKemRecs.map fun r => r.kemCt, x.length ≤ maxB := fun x hx => by
    rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩; exact hInv.recvBytes r hr
  rcases hInvFn hES hInv.maxBGe hInv.metaBytes.1 hInv.metaBytes.2.1 hInv.metaBytes.2.2.1
      hInv.metaBytes.2.2.2.1 hInv.metaBytes.2.2.2.2 hCands with ⟨hs, hb, hh⟩
  have hOutLen : out.length ≤ maxB := by rcases hMemOut with rfl | hIn; exact hInv.metaBytes.2.2.2.2; exact hCands out hIn
  have hs' := Nat.le_trans hs (Nat.add_le_add_right (Nat.mul_le_mul_right _ hMin) 20)
  have hh' := Nat.le_trans hh (Nat.add_le_add_right (Nat.mul_le_mul_right _ hMin) 20)
  simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, Nat.zero_add]
  exact ⟨hOutLen,
    nle_trans [min b.q_total mOn, primUnitStep cS maxB]
      (Nat.add_le_add_left (Nat.add_le_add (show _ ≤ 8 from le_of_ble rfl) hs') 7)
      (e1 := 7 + (8 + (nv 0 * (nv 1 + 25) + 20))) (e2 := nv 0 * (nv 1 + 25) + 50),
    Nat.le_trans hb (Nat.add_le_add_right (Nat.mul_le_mul_right _ hMin) maxB),
    nle_trans [min b.q_total mOn, primUnitHeap cH maxB] hh'
      (e1 := nv 0 * (nv 1 + 25) + 20) (e2 := nv 0 * (nv 1 + 25) + 50)⟩

theorem simulateQ_shcrFinishSpec {S : Setup} (P : Primitives) (b : QueryBudget)
    (st : ShcrPureState S) (aOut : Bool) :
    simulateQ (primBaseImpl P) (shcrFinishSpec primQueryOp b st aOut) =
      simulateQ (primBaseImpl P)
        (extractCollidingKemCtPrim b.q_total st.hst.targetPk st.hst.targetSk st.chosenPk
          st.chalCt st.chalSs st.hst.recvKemRecs) :=
  simulateQ_extractCollidingSpec P b.q_total st.hst.targetPk st.hst.targetSk st.chosenPk st.chalSs st.chalCt st.hst.recvKemRecs

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval
