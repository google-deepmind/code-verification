/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers -- proof-setup: allow-public-import
import VCVio.OracleComp.SimSemantics.SimulateQ

/-!
# SH-CR `FunVM` Shared Call Adapters & `finishInitiateFn` Evaluation

Provides:
1. `stripProv` / `stripProvHst` (canonical projection erasing the unread `spkHonest`/`opkHonest`/`pqspkHonest`
   flags on `KeyIndInitiatorEntry`) and its preservation lemmas.
2. `shcrFProg_get_*` lookup lemmas for fns `54..65` and `crypto_get_*` (`encodeEC`, `encodeKEM`, `buildSecrets`).
3. Uniform `EvalOk` call adapters (`eval_call_prim`, `eval_call_x25519Base`, `eval_call_x25519`,
   `eval_call_isCanonical`, `eval_call_pow8`, `eval_call_sigSign`, `eval_call_kemEncaps`,
   `eval_call_kemDecaps`, `eval_call_buildSecrets`, `eval_call_encodeEC`, `eval_call_encodeKEM`,
   `eval_call_sampleDRKey96`, `eval_call_evalRo`).
4. Exact evaluation, `ShcrVMStructInv`/`ShcrVMInv` preservation, `FCost` bounds, and
   `simulateQ (primBaseImpl P)` `EvalDistEq` coupling for `finishInitiateFn` (fn 54).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrInitEval

open OracleComp OracleSpec
open _root_.SignalPqxdh (Setup Bytes DRKey PrincipalEntry SpkBundleEntry OpkEntry PreKeyBundleInput
  HandshakeHdr SessionId KeyIndInitiatorEntry KeyIndRespEntry KeyIndState KeyIndResponse
  QueryBudget PrimQuery primSpec Primitives PrimBaseSpec primBaseImpl buildSecrets encodeEC encodeKEM
  sampleDRKey96 isKeyIndSessionTestable F_X25519)
open _root_.SignalPqxdh.Security (findMPrim keyIndPartnerPrim evalHkdfOrRoPrim embedUnif primQ
  isHonestUncorruptedPeerPrim checkBundleProvenancePrim findHonestPrincipalPrim)
open _root_.SignalPqxdh.Security.RoKem (KeyIndShCrState applyShCrFinish finishKeyIndBasePrim)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FVal FVar FStmt FFunc FProg FEnv FCost
  OracleHandler evalFStmt mkCalleeEnv)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (AvlTree HasAvlFns)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (HandlesPrimOracle CryptoInstalled
  cryptoInstalled_lookup cryptoInstalled_primFn primQueryArgs primOverhead primAnsToFVal primQueryOp
  optToFVal drKeyToFVal encodeECFn encodeKEMFn buildSecretsFn encodeTagKeyCost buildSecretsCost
  eval_encodeECFn eval_encodeKEMFn eval_buildSecretsFn sampleDRKey96VM sampleDRKey96Cost
  idEncodeEC idEncodeKEM idBuildSecrets idSampleDRKey96
  idPrimX25519Base idPrimX25519 idPrimIsCanonical idPrimPow8 idPrimSigSign idPrimKemEncaps
  idPrimKemDecaps seqList)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (
  avlBaseId cryptoBaseId shcrFProg shcrFProg_getElem_tail effHasTb effTbVal effSIdx
  idFindHonestPrin idSessionPartner idFindPartner idEvalRo idFinishInitiate idHandleInitPrin
  idHandleCorruptIK idHandleGenSPK idHandleGenOPK idHandleInitiate idAcceptFinish idHandleAccept
  idHandleTestSess idHandleRevealSess idHandleRegisterKey idHandleRevealSpkSk
  findHonestPrinFn sessionPartnerFn findPartnerFn evalRoFn finishInitiateFn handleInitPrinFn
  handleCorruptIKFn handleGenSPKFn handleGenOPKFn handleInitiateFn acceptFinishFn handleAcceptFn
  handleTestSessFn handleRevealSessFn handleRegisterKeyFn handleRevealSpkSkFn
  preKeyBundleToFVal handshakeHdrToFVal sessionIdToFVal keyIndRespToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (
  EvalOk evalPureBlock evalPurePrefix PrimCostBounded ShcrVMState ShcrVMInv
  prinEntryToFVal initSessToFVal respSessToFVal shcrVMStateToFVal bundleBytesLe
  shortAns_x25519Base_len shortAns_x25519_len evalDistEq_simulateQ_sampleDRKey96VM
  fuel_succ_of_add_le NExpr nv nle_trans nadd_le RegMap rmGet rmSet rmGetList
  EnvAgrees envAgrees_mkCalleeEnv evalOk_peel_regs evalOk_block_regs evalOk_call_regs
  evalOk_seq_call_regs evalOk_ifTrue_true_regs evalOk_ifTrue_false_regs)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (
  fcost_add_steps fcost_add_bulk fcost_add_q fcost_add_heap EmitShort
  primUnitStep primUnitBulk primUnitHeap primCap_x25519Base_le primCap_x25519_le
  primCap_isCanonical_le primCap_pow8_le primCap_sigSign_le primCap_kemEncaps_le
  primCap_kemDecaps_le crypto_get_sampleDRKey96 eval_primFn_ok eval_sampleDRKey96_ok
  findHonestPrinSpec eval_findHonestPrinFn
  simulateQ_primQueryOp_x25519Base simulateQ_primQueryOp_x25519
  simulateQ_primQ_x25519Base simulateQ_primQ_x25519 simulateQ_primQ_pow8
  simulateQ_primBaseImpl_embedUnif simulateQ_findHonestPrinSpec simulateQ_findHonestPrincipalPrim)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers (
  ShcrVMStructInv PartnerFields HasPartnerFields hasPartnerFields_init hasPartnerFields_resp
  findPartnerSpec eval_findPartnerFn evalRoSpec eval_evalRoFn
  simulateQ_findPartnerSpec_resp evalDistEq_evalRoSpec)

/-! ## 1. `stripProv` / `stripProvHst` Projection & `shcrFProg_get_*` -/

/-- Erase the three unread provenance booleans on `KeyIndInitiatorEntry`. -/
@[expose] def stripProv {S : Setup} (s : KeyIndInitiatorEntry S) : KeyIndInitiatorEntry S :=
  { s with spkHonest := false, opkHonest := false, pqspkHonest := false }

/-- Apply `stripProv` to all initiator sessions in `KeyIndShCrState`. -/
@[expose] def stripProvHst {S : Setup} (h : KeyIndShCrState S) : KeyIndShCrState S :=
  { h with base := { h.base with sessions := h.base.sessions.map stripProv } }

theorem stripProv_idem {S : Setup} (s : KeyIndInitiatorEntry S) :
    stripProv (stripProv s) = stripProv s := rfl

theorem stripProvHst_idem {S : Setup} (h : KeyIndShCrState S) :
    stripProvHst (stripProvHst h) = stripProvHst h := by
  cases h with | mk base a b c d e f =>
    cases base; simp only [stripProvHst, List.map_map]; congr 2

theorem initSessToFVal_stripProv {S : Setup} (s : KeyIndInitiatorEntry S) :
    initSessToFVal (stripProv s) = initSessToFVal s := rfl

theorem PartnerFields_ofInit_stripProv {S : Setup} (s : KeyIndInitiatorEntry S) :
    PartnerFields.ofInit (stripProv s) = PartnerFields.ofInit s := rfl

theorem keyIndPartnerPrim_stripProv {S : Setup} (s : KeyIndInitiatorEntry S)
    (r : KeyIndRespEntry S) :
    keyIndPartnerPrim (stripProv s) r = keyIndPartnerPrim s r := rfl

theorem isKeyIndSessionTestable_stripProv {S : Setup} (st : KeyIndState S) (sid : SessionId S) :
    isKeyIndSessionTestable { st with sessions := st.sessions.map stripProv } sid =
      isKeyIndSessionTestable st sid := by
  simp only [isKeyIndSessionTestable, List.find?_map]
  have hP : ((fun e : KeyIndInitiatorEntry S => e.sid == sid) ∘ stripProv) =
      (fun e => e.sid == sid) := by funext e; rfl
  rw [hP]
  cases st.sessions.find? (fun e => e.sid == sid) <;> rfl

private theorem buildSecrets_none_cost {l1 l2 l3 lss maxB : Nat} (hB : 2 ^ 17 ≤ maxB)
    (h1 : l1 ≤ maxB) (h2 : l2 ≤ maxB) (h3 : l3 ≤ maxB) (hss : lss ≤ maxB) :
    (32 + l1) + (32 + l1 + l2) + (32 + l1 + l2 + l3) + (32 + l1 + l2 + l3 + lss) ≤ 20 * maxB ∧
    34 + (2 + (32 + l1)) + (2 + (32 + l1 + l2)) + (2 + (32 + l1 + l2 + l3)) + 6 +
      (2 + (32 + l1 + l2 + l3) + lss) ≤ 25 * maxB := by
  have h176 : 176 ≤ maxB := Nat.le_trans (Nat.le_of_ble_eq_true rfl) hB
  have hS : 4 * l1 + 3 * l2 + 2 * l3 + lss ≤ 10 * maxB :=
    nle_trans [maxB] (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h1) (Nat.mul_le_mul_left 3 h2)) (Nat.mul_le_mul_left 2 h3)) hss)
      (e1 := 4 * nv 0 + 3 * nv 0 + 2 * nv 0 + nv 0) (e2 := 10 * nv 0)
  exact ⟨Nat.le_trans (NExpr.le_of_check [l1, l2, l3, lss]
        ((32 + nv 0) + (32 + nv 0 + nv 1) + (32 + nv 0 + nv 1 + nv 2) + (32 + nv 0 + nv 1 + nv 2 + nv 3))
        (4 * nv 0 + 3 * nv 1 + 2 * nv 2 + nv 3 + 176) rfl)
      (nadd_le [maxB] hS h176 (ea := 10 * nv 0) (eb := nv 0) (rhs := 20 * nv 0)),
    Nat.le_trans (NExpr.le_of_check [l1, l2, l3, lss]
        (34 + (2 + (32 + nv 0)) + (2 + (32 + nv 0 + nv 1)) + (2 + (32 + nv 0 + nv 1 + nv 2)) + 6 + (2 + (32 + nv 0 + nv 1 + nv 2) + nv 3))
        (4 * nv 0 + 3 * nv 1 + 2 * nv 2 + nv 3 + 176) rfl)
      (nadd_le [maxB] hS h176 (ea := 10 * nv 0) (eb := nv 0) (rhs := 25 * nv 0))⟩

private theorem buildSecrets_some_cost {l1 l2 l3 l4 lss maxB : Nat} (hB : 2 ^ 17 ≤ maxB)
    (h1 : l1 ≤ maxB) (h2 : l2 ≤ maxB) (h3 : l3 ≤ maxB) (h4 : l4 ≤ maxB) (hss : lss ≤ maxB) :
    (32 + l1) + (32 + l1 + l2) + (32 + l1 + l2 + l3) + (32 + l1 + l2 + l3 + l4) +
      (32 + l1 + l2 + l3 + l4 + lss) ≤ 20 * maxB ∧
    34 + (2 + (32 + l1)) + (2 + (32 + l1 + l2)) + (2 + (32 + l1 + l2 + l3)) + 6 +
      (2 + (32 + l1 + l2 + l3 + l4)) + (2 + (32 + l1 + l2 + l3 + l4) + lss) ≤ 25 * maxB := by
  have h210 : 210 ≤ maxB := Nat.le_trans (Nat.le_of_ble_eq_true rfl) hB
  have hS : 5 * l1 + 4 * l2 + 3 * l3 + 2 * l4 + lss ≤ 15 * maxB :=
    nle_trans [maxB] (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h1) (Nat.mul_le_mul_left 4 h2)) (Nat.mul_le_mul_left 3 h3)) (Nat.mul_le_mul_left 2 h4)) hss)
      (e1 := 5 * nv 0 + 4 * nv 0 + 3 * nv 0 + 2 * nv 0 + nv 0) (e2 := 15 * nv 0)
  exact ⟨Nat.le_trans (NExpr.le_of_check [l1, l2, l3, l4, lss]
        ((32 + nv 0) + (32 + nv 0 + nv 1) + (32 + nv 0 + nv 1 + nv 2) + (32 + nv 0 + nv 1 + nv 2 + nv 3) + (32 + nv 0 + nv 1 + nv 2 + nv 3 + nv 4))
        (5 * nv 0 + 4 * nv 1 + 3 * nv 2 + 2 * nv 3 + nv 4 + 210) rfl)
      (nadd_le [maxB] hS h210 (ea := 15 * nv 0) (eb := nv 0) (rhs := 20 * nv 0)),
    Nat.le_trans (NExpr.le_of_check [l1, l2, l3, l4, lss]
        (34 + (2 + (32 + nv 0)) + (2 + (32 + nv 0 + nv 1)) + (2 + (32 + nv 0 + nv 1 + nv 2)) + 6 + (2 + (32 + nv 0 + nv 1 + nv 2 + nv 3)) + (2 + (32 + nv 0 + nv 1 + nv 2 + nv 3) + nv 4))
        (5 * nv 0 + 4 * nv 1 + 3 * nv 2 + 2 * nv 3 + nv 4 + 210) rfl)
      (nadd_le [maxB] hS h210 (ea := 15 * nv 0) (eb := nv 0) (rhs := 25 * nv 0))⟩

theorem buildSecrets_length_le (dh1 dh2 dh3 : Bytes) (dh4? : Option Bytes) (ss : Bytes) :
    (buildSecrets dh1 dh2 dh3 dh4? ss).length ≤
      32 + dh1.length + dh2.length + dh3.length +
      (match dh4? with | none => 0 | some d4 => d4.length) + ss.length := by
  have hF : F_X25519.length = 32 := rfl
  cases dh4? <;> simp only [buildSecrets, List.length_append, hF, Nat.add_zero]
  · exact Nat.le_refl _
  · exact Nat.le_refl _

theorem shcrFProg_get_finishInitiate (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idFinishInitiate]? = some finishInitiateFn :=
  shcrFProg_getElem_tail tb? sIdx S b (k := 21) (by decide)
theorem shcrFProg_get_handleInitPrin (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idHandleInitPrin]? = some handleInitPrinFn :=
  shcrFProg_getElem_tail tb? sIdx S b (k := 22) (by decide)
theorem shcrFProg_get_handleCorruptIK (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idHandleCorruptIK]? = some handleCorruptIKFn :=
  shcrFProg_getElem_tail tb? sIdx S b (k := 23) (by decide)
theorem shcrFProg_get_handleGenSPK (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idHandleGenSPK]? = some (handleGenSPKFn (effHasTb tb? b) (effTbVal tb? b)) := shcrFProg_getElem_tail tb? sIdx S b (k := 24) (by decide)
theorem shcrFProg_get_handleGenOPK (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idHandleGenOPK]? = some handleGenOPKFn := shcrFProg_getElem_tail tb? sIdx S b (k := 25) (by decide)
theorem shcrFProg_get_handleInitiate (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idHandleInitiate]? = some (handleInitiateFn (effSIdx sIdx b)) := shcrFProg_getElem_tail tb? sIdx S b (k := 26) (by decide)
theorem shcrFProg_get_acceptFinish (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idAcceptFinish]? = some acceptFinishFn := shcrFProg_getElem_tail tb? sIdx S b (k := 27) (by decide)
theorem shcrFProg_get_handleAccept (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idHandleAccept]? = some handleAcceptFn := shcrFProg_getElem_tail tb? sIdx S b (k := 28) (by decide)
theorem shcrFProg_get_handleTestSess (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idHandleTestSess]? = some handleTestSessFn := shcrFProg_getElem_tail tb? sIdx S b (k := 29) (by decide)
theorem shcrFProg_get_handleRevealSess (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idHandleRevealSess]? = some handleRevealSessFn := shcrFProg_getElem_tail tb? sIdx S b (k := 30) (by decide)
theorem shcrFProg_get_handleRegisterKey (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idHandleRegisterKey]? = some handleRegisterKeyFn := shcrFProg_getElem_tail tb? sIdx S b (k := 31) (by decide)
theorem shcrFProg_get_handleRevealSpkSk (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idHandleRevealSpkSk]? = some handleRevealSpkSkFn := shcrFProg_getElem_tail tb? sIdx S b (k := 32) (by decide)
theorem crypto_get_encodeEC {baseFnId : Nat} {p : FProg} (hInst : CryptoInstalled baseFnId p) :
    p[baseFnId + idEncodeEC]? = some encodeECFn := cryptoInstalled_lookup hInst (i := idEncodeEC) (by decide)
theorem crypto_get_encodeKEM {baseFnId : Nat} {p : FProg} (hInst : CryptoInstalled baseFnId p) :
    p[baseFnId + idEncodeKEM]? = some encodeKEMFn := cryptoInstalled_lookup hInst (i := idEncodeKEM) (by decide)
theorem crypto_get_buildSecrets {baseFnId : Nat} {p : FProg} (hInst : CryptoInstalled baseFnId p) :
    p[baseFnId + idBuildSecrets]? = some buildSecretsFn := cryptoInstalled_lookup hInst (i := idBuildSecrets) (by decide)

/-! ## 2. Uniform `EvalOk` Call Adapters -/

section EvalOps
variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {oracleSem : OracleHandler W}
  {qCost : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
  {cS cB cH : Nat}

theorem eval_call_prim (hO : HandlesPrimOracle emitPrim oracleSem qCost)
    (hC : PrimCostBounded qCost cS cB cH) {p : FProg} (hInst : CryptoInstalled cryptoBaseId p)
    {fuel : Nat} (hFuel : 1 ≤ fuel) (dst : FVar) (args : List FVar) (env : FEnv)
    (q : PrimQuery) (hFnId : Nat)
    (hId : hFnId = cryptoBaseId + FunVM.Lib.Crypto.primQueryTag q)
    (hArity : args.length = (FunVM.Lib.Crypto.primFnOf q).arity)
    (hArgs : args.map env = primQueryArgs q) (hArgsLen : args.length ≤ 3)
    (hOver : (primOverhead q).steps ≤ 20 ∧ (primOverhead q).bulk = 0 ∧
      (primOverhead q).q = 0 ∧ (primOverhead q).heap ≤ 33) :
    EvalOk oracleSem p fuel (.call dst hFnId args) env (emitPrim q)
      (fun a e' c => e' = Function.update env dst (primAnsToFVal q a) ∧
        a ∈ support (emitPrim q) ∧ c.q ≤ 1 ∧
        (∀ {maxB : Nat}, 2 ^ 17 ≤ maxB →
          FunVM.Lib.Crypto.primQueryCap q + FunVM.Lib.Crypto.primAnsCap q + 1 ≤
            ShcrEvalBase.primCapBound maxB →
          c.steps ≤ primUnitStep cS maxB ∧ c.bulk ≤ primUnitBulk cB maxB ∧
          c.heap ≤ primUnitHeap cH maxB)) := by
  obtain ⟨f', rfl, _⟩ := fuel_succ_of_add_le hFuel
  subst hId
  refine EvalOk.call (cryptoInstalled_primFn hInst q) hArity ?_
  rw [hArgs]
  refine (eval_primFn_ok hO hC p f' q hOver).conseq rfl fun a e0 c0 h => by
    rcases h with ⟨h0, hSup, hq0, hc0⟩
    refine ⟨by rw [h0], hSup, by rw [fcost_add_q, Nat.zero_add]; exact hq0, fun {maxB} hB hCap => ?_⟩
    obtain ⟨hs, hb, hh⟩ := hc0 hB hCap
    dsimp only [primUnitStep, primUnitBulk, primUnitHeap]
    rw [fcost_add_steps, fcost_add_bulk, fcost_add_heap]
    exact ⟨nadd_le [cS, maxB] (Nat.add_le_add_right hArgsLen 2) hs (ea := 5) (eb := 64 * nv 0 * nv 1 + 20) (rhs := 64 * nv 0 * nv 1 + 64),
      by rw [Nat.zero_add]; exact Nat.le_trans hb (Nat.le_add_right _ 64),
      by rw [Nat.zero_add]; exact Nat.le_trans hh (Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) _)⟩

theorem eval_call_x25519Base (hO : HandlesPrimOracle emitPrim oracleSem qCost) (hC : PrimCostBounded qCost cS cB cH)
    {p : FProg} (hInst : CryptoInstalled cryptoBaseId p) {fuel : Nat} (hFuel : 1 ≤ fuel) (dst v1 : FVar) (env : FEnv)
    (sk : Bytes) (hv1 : env v1 = .bytes sk) :
    EvalOk oracleSem p fuel (.call dst (cryptoBaseId + idPrimX25519Base) [v1]) env (emitPrim (.x25519Base sk))
      (fun pk e' c => e' = Function.update env dst (.bytes pk) ∧ pk ∈ support (emitPrim (.x25519Base sk)) ∧ c.q ≤ 1 ∧
        ∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → sk.length ≤ maxB →
          c.steps ≤ primUnitStep cS maxB ∧ c.bulk ≤ primUnitBulk cB maxB ∧ c.heap ≤ primUnitHeap cH maxB) :=
  (eval_call_prim hO hC hInst hFuel dst [v1] env (.x25519Base sk) _ rfl rfl (by simp [primQueryArgs, hv1]) (by simp)
    (by simp [primOverhead, FunVM.Lib.Crypto.prim1Overhead])).conseq rfl fun _ _ _ h =>
      ⟨h.1, h.2.1, h.2.2.1, fun hB hsk => h.2.2.2 hB (primCap_x25519Base_le hsk)⟩

theorem eval_call_isCanonical (hO : HandlesPrimOracle emitPrim oracleSem qCost) (hC : PrimCostBounded qCost cS cB cH)
    {p : FProg} (hInst : CryptoInstalled cryptoBaseId p) {fuel : Nat} (hFuel : 1 ≤ fuel) (dst v1 : FVar) (env : FEnv)
    (pk : Bytes) (hv1 : env v1 = .bytes pk) :
    EvalOk oracleSem p fuel (.call dst (cryptoBaseId + idPrimIsCanonical) [v1]) env (emitPrim (.isCanonical pk))
      (fun ok e' c => e' = Function.update env dst (.bool ok) ∧ ok ∈ support (emitPrim (.isCanonical pk)) ∧ c.q ≤ 1 ∧
        ∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → pk.length ≤ maxB →
          c.steps ≤ primUnitStep cS maxB ∧ c.bulk ≤ primUnitBulk cB maxB ∧ c.heap ≤ primUnitHeap cH maxB) :=
  (eval_call_prim hO hC hInst hFuel dst [v1] env (.isCanonical pk) _ rfl rfl (by simp [primQueryArgs, hv1]) (by simp)
    (by simp [primOverhead, FunVM.Lib.Crypto.prim1Overhead])).conseq rfl fun _ _ _ h =>
      ⟨h.1, h.2.1, h.2.2.1, fun hB hpk => h.2.2.2 hB (primCap_isCanonical_le hpk)⟩

theorem eval_call_pow8 (hO : HandlesPrimOracle emitPrim oracleSem qCost) (hC : PrimCostBounded qCost cS cB cH)
    {p : FProg} (hInst : CryptoInstalled cryptoBaseId p) {fuel : Nat} (hFuel : 1 ≤ fuel) (dst v1 : FVar) (env : FEnv)
    (pk : Bytes) (hv1 : env v1 = .bytes pk) :
    EvalOk oracleSem p fuel (.call dst (cryptoBaseId + idPrimPow8) [v1]) env (emitPrim (.pow8 pk))
      (fun p8 e' c => e' = Function.update env dst (.bytes p8) ∧ p8 ∈ support (emitPrim (.pow8 pk)) ∧ c.q ≤ 1 ∧
        ∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → pk.length ≤ maxB →
          c.steps ≤ primUnitStep cS maxB ∧ c.bulk ≤ primUnitBulk cB maxB ∧ c.heap ≤ primUnitHeap cH maxB) :=
  (eval_call_prim hO hC hInst hFuel dst [v1] env (.pow8 pk) _ rfl rfl (by simp [primQueryArgs, hv1]) (by simp)
    (by simp [primOverhead, FunVM.Lib.Crypto.prim1Overhead])).conseq rfl fun _ _ _ h =>
      ⟨h.1, h.2.1, h.2.2.1, fun hB hpk => h.2.2.2 hB (primCap_pow8_le hpk)⟩

theorem eval_call_x25519 (hO : HandlesPrimOracle emitPrim oracleSem qCost) (hC : PrimCostBounded qCost cS cB cH)
    {p : FProg} (hInst : CryptoInstalled cryptoBaseId p) {fuel : Nat} (hFuel : 1 ≤ fuel) (dst v1 v2 : FVar) (env : FEnv)
    (sk pk : Bytes) (hv1 : env v1 = .bytes sk) (hv2 : env v2 = .bytes pk) :
    EvalOk oracleSem p fuel (.call dst (cryptoBaseId + idPrimX25519) [v1, v2]) env (emitPrim (.x25519 sk pk))
      (fun dh e' c => e' = Function.update env dst (.bytes dh) ∧ dh ∈ support (emitPrim (.x25519 sk pk)) ∧ c.q ≤ 1 ∧
        ∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → sk.length ≤ maxB → pk.length ≤ maxB →
          c.steps ≤ primUnitStep cS maxB ∧ c.bulk ≤ primUnitBulk cB maxB ∧ c.heap ≤ primUnitHeap cH maxB) :=
  (eval_call_prim hO hC hInst hFuel dst [v1, v2] env (.x25519 sk pk) _ rfl rfl (by simp [primQueryArgs, hv1, hv2]) (by simp)
    (by simp [primOverhead, FunVM.Lib.Crypto.prim2Overhead])).conseq rfl fun _ _ _ h =>
      ⟨h.1, h.2.1, h.2.2.1, fun hB hsk hpk => h.2.2.2 hB (primCap_x25519_le hsk hpk)⟩

theorem eval_call_kemEncaps (hO : HandlesPrimOracle emitPrim oracleSem qCost) (hC : PrimCostBounded qCost cS cB cH)
    {p : FProg} (hInst : CryptoInstalled cryptoBaseId p) {fuel : Nat} (hFuel : 1 ≤ fuel) (dst v1 v2 : FVar) (env : FEnv)
    (pk coins : Bytes) (hv1 : env v1 = .bytes pk) (hv2 : env v2 = .bytes coins) :
    EvalOk oracleSem p fuel (.call dst (cryptoBaseId + idPrimKemEncaps) [v1, v2]) env (emitPrim (.kemEncaps pk coins))
      (fun res e' c => e' = Function.update env dst (primAnsToFVal (.kemEncaps pk coins) res) ∧
        res ∈ support (emitPrim (.kemEncaps pk coins)) ∧ c.q ≤ 1 ∧
        ∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → pk.length ≤ maxB → coins.length ≤ maxB →
          c.steps ≤ primUnitStep cS maxB ∧ c.bulk ≤ primUnitBulk cB maxB ∧ c.heap ≤ primUnitHeap cH maxB) :=
  (eval_call_prim hO hC hInst hFuel dst [v1, v2] env (.kemEncaps pk coins) _ rfl rfl (by simp [primQueryArgs, hv1, hv2]) (by simp)
    (by simp [primOverhead, FunVM.Lib.Crypto.prim2Overhead])).conseq rfl fun _ _ _ h =>
      ⟨h.1, h.2.1, h.2.2.1, fun hB hpk hco => h.2.2.2 hB (primCap_kemEncaps_le hpk hco)⟩

theorem eval_call_kemDecaps (hO : HandlesPrimOracle emitPrim oracleSem qCost) (hC : PrimCostBounded qCost cS cB cH)
    {p : FProg} (hInst : CryptoInstalled cryptoBaseId p) {fuel : Nat} (hFuel : 1 ≤ fuel) (dst v1 v2 : FVar) (env : FEnv)
    (sk ct : Bytes) (hv1 : env v1 = .bytes sk) (hv2 : env v2 = .bytes ct) :
    EvalOk oracleSem p fuel (.call dst (cryptoBaseId + idPrimKemDecaps) [v1, v2]) env (emitPrim (.kemDecaps sk ct))
      (fun res e' c => e' = Function.update env dst (primAnsToFVal (.kemDecaps sk ct) res) ∧
        res ∈ support (emitPrim (.kemDecaps sk ct)) ∧ c.q ≤ 1 ∧
        ∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → sk.length ≤ maxB → ct.length ≤ maxB →
          c.steps ≤ primUnitStep cS maxB ∧ c.bulk ≤ primUnitBulk cB maxB ∧ c.heap ≤ primUnitHeap cH maxB) :=
  (eval_call_prim hO hC hInst hFuel dst [v1, v2] env (.kemDecaps sk ct) _ rfl rfl (by simp [primQueryArgs, hv1, hv2]) (by simp)
    (by simp [primOverhead, FunVM.Lib.Crypto.prim2Overhead])).conseq rfl fun _ _ _ h =>
      ⟨h.1, h.2.1, h.2.2.1, fun hB hsk hct => h.2.2.2 hB (primCap_kemDecaps_le hsk hct)⟩

theorem eval_call_sigSign (hO : HandlesPrimOracle emitPrim oracleSem qCost) (hC : PrimCostBounded qCost cS cB cH)
    {p : FProg} (hInst : CryptoInstalled cryptoBaseId p) {fuel : Nat} (hFuel : 1 ≤ fuel) (dst v1 v2 v3 : FVar) (env : FEnv)
    (sk msg rnd : Bytes) (hv1 : env v1 = .bytes sk) (hv2 : env v2 = .bytes msg) (hv3 : env v3 = .bytes rnd) :
    EvalOk oracleSem p fuel (.call dst (cryptoBaseId + idPrimSigSign) [v1, v2, v3]) env (emitPrim (.sigSign sk msg rnd))
      (fun sg e' c => e' = Function.update env dst (.bytes sg) ∧ sg ∈ support (emitPrim (.sigSign sk msg rnd)) ∧ c.q ≤ 1 ∧
        ∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → sk.length ≤ maxB → msg.length ≤ maxB + 1 → rnd.length ≤ maxB →
          c.steps ≤ primUnitStep cS maxB ∧ c.bulk ≤ primUnitBulk cB maxB ∧ c.heap ≤ primUnitHeap cH maxB) :=
  (eval_call_prim hO hC hInst hFuel dst [v1, v2, v3] env (.sigSign sk msg rnd) _ rfl rfl (by simp [primQueryArgs, hv1, hv2, hv3]) (by simp)
    (by simp [primOverhead, FunVM.Lib.Crypto.prim3Overhead])).conseq rfl fun _ _ _ h =>
      ⟨h.1, h.2.1, h.2.2.1, fun hB hsk hmsg hrnd => h.2.2.2 hB (primCap_sigSign_le hB hsk hmsg hrnd)⟩

theorem eval_call_buildSecrets {p : FProg} (hInst : CryptoInstalled cryptoBaseId p)
    {fuel : Nat} (hFuel : 1 ≤ fuel) (dst v1 v2 v3 v4 v5 : FVar) (env : FEnv)
    (dh1 dh2 dh3 : Bytes) (dh4? : Option Bytes) (ss : Bytes)
    (hv1 : env v1 = .bytes dh1) (hv2 : env v2 = .bytes dh2) (hv3 : env v3 = .bytes dh3)
    (hv4 : env v4 = optToFVal FVal.bytes dh4?) (hv5 : env v5 = .bytes ss) :
    EvalOk oracleSem p fuel (.call dst (cryptoBaseId + idBuildSecrets) [v1, v2, v3, v4, v5]) env
      (pure (buildSecrets dh1 dh2 dh3 dh4? ss))
      (fun sec e' c => sec = buildSecrets dh1 dh2 dh3 dh4? ss ∧
        e' = Function.update env dst (.bytes sec) ∧ c.q = 0 ∧
        (∀ {maxB : Nat}, 2 ^ 17 ≤ maxB →
          dh1.length ≤ maxB → dh2.length ≤ maxB → dh3.length ≤ maxB →
          (∀ d4, dh4? = some d4 → d4.length ≤ maxB) → ss.length ≤ maxB →
          c.steps ≤ 55 ∧ c.bulk ≤ 20 * maxB ∧ c.heap ≤ 25 * maxB)) := by
  obtain ⟨f', rfl, _⟩ := fuel_succ_of_add_le hFuel
  obtain ⟨e0, h0, hEv⟩ := eval_buildSecretsFn oracleSem p f' dh1 dh2 dh3 dh4? ss
  refine ShcrPureHelpers.EvalOk.call_pure (e0 := e0)
    (c0 := buildSecretsCost dh1.length dh2.length dh3.length dh4? ss.length)
    (crypto_get_buildSecrets hInst) rfl
    (by rw [show List.map env [v1, v2, v3, v4, v5] =
          [.bytes dh1, .bytes dh2, .bytes dh3, optToFVal FVal.bytes dh4?, .bytes ss] by
          simp [hv1, hv2, hv3, hv4, hv5]]; exact hEv) ?_
  refine ⟨rfl, by rw [h0], ?_, fun hB h1 h2 h3 h4 hss => ?_⟩
  · cases dh4? <;> simp [buildSecretsCost, fcost_add_q]
  · cases dh4? with
    | none =>
      obtain ⟨hb, hh⟩ := buildSecrets_none_cost hB h1 h2 h3 hss
      simp only [buildSecretsCost, fcost_add_steps, fcost_add_bulk, fcost_add_heap,
        List.length_cons, List.length_nil, Nat.zero_add]
      exact ⟨Nat.le_of_ble_eq_true rfl, hb, hh⟩
    | some d4 =>
      obtain ⟨hb, hh⟩ := buildSecrets_some_cost hB h1 h2 h3 (h4 d4 rfl) hss
      simp only [buildSecretsCost, fcost_add_steps, fcost_add_bulk, fcost_add_heap,
        List.length_cons, List.length_nil, Nat.zero_add]
      exact ⟨Nat.le_of_ble_eq_true rfl, hb, hh⟩

theorem eval_call_encodeEC {p : FProg} (hInst : CryptoInstalled cryptoBaseId p)
    {fuel : Nat} (hFuel : 1 ≤ fuel) (dst v1 : FVar) (env : FEnv) (pk : Bytes)
    (hv1 : env v1 = .bytes pk) :
    EvalOk oracleSem p fuel (.call dst (cryptoBaseId + idEncodeEC) [v1]) env (pure (encodeEC pk))
      (fun bs e' c => bs = encodeEC pk ∧ e' = Function.update env dst (.bytes bs) ∧
        c.q = 0 ∧ c.steps ≤ 8 ∧ c.bulk ≤ pk.length + 1 ∧ c.heap ≤ pk.length + 8) := by
  obtain ⟨f', rfl, _⟩ := fuel_succ_of_add_le hFuel
  obtain ⟨e0, h0, hEv⟩ := eval_encodeECFn oracleSem p f' pk
  refine ShcrPureHelpers.EvalOk.call_pure (e0 := e0) (c0 := encodeTagKeyCost pk.length)
    (crypto_get_encodeEC hInst) rfl (by simp [hv1]; exact hEv)
    ⟨rfl, by rw [h0], by simp [encodeTagKeyCost, fcost_add_q],
     by simp [encodeTagKeyCost, fcost_add_steps], by simp [encodeTagKeyCost, fcost_add_bulk],
     by simp [encodeTagKeyCost, fcost_add_heap]⟩

theorem eval_call_encodeKEM {p : FProg} (hInst : CryptoInstalled cryptoBaseId p)
    {fuel : Nat} (hFuel : 1 ≤ fuel) (dst v1 : FVar) (env : FEnv) (pk : Bytes)
    (hv1 : env v1 = .bytes pk) :
    EvalOk oracleSem p fuel (.call dst (cryptoBaseId + idEncodeKEM) [v1]) env (pure (encodeKEM pk))
      (fun bs e' c => bs = encodeKEM pk ∧ e' = Function.update env dst (.bytes bs) ∧
        c.q = 0 ∧ c.steps ≤ 8 ∧ c.bulk ≤ pk.length + 1 ∧ c.heap ≤ pk.length + 8) := by
  obtain ⟨f', rfl, _⟩ := fuel_succ_of_add_le hFuel
  obtain ⟨e0, h0, hEv⟩ := eval_encodeKEMFn oracleSem p f' pk
  refine ShcrPureHelpers.EvalOk.call_pure (e0 := e0) (c0 := encodeTagKeyCost pk.length)
    (crypto_get_encodeKEM hInst) rfl (by simp [hv1]; exact hEv)
    ⟨rfl, by rw [h0], by simp [encodeTagKeyCost, fcost_add_q],
     by simp [encodeTagKeyCost, fcost_add_steps], by simp [encodeTagKeyCost, fcost_add_bulk],
     by simp [encodeTagKeyCost, fcost_add_heap]⟩

theorem eval_call_sampleDRKey96 {p : FProg} (hInst : CryptoInstalled cryptoBaseId p)
    {fuel : Nat} (hFuel : 1 ≤ fuel) (dst : FVar) (env : FEnv) :
    EvalOk oracleSem p fuel (.call dst (cryptoBaseId + idSampleDRKey96) []) env
      (sampleDRKey96VM (W := W))
      (fun dk e' c => e' = Function.update env dst (drKeyToFVal dk) ∧
        dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32 ∧
        c.q = 0 ∧ c.steps ≤ 110 ∧ c.bulk = 0 ∧ c.heap ≤ 115) := by
  obtain ⟨f', rfl, _⟩ := fuel_succ_of_add_le hFuel
  refine EvalOk.call (crypto_get_sampleDRKey96 hInst) rfl ?_
  refine (eval_sampleDRKey96_ok p f').conseq rfl fun dk e0 c0 h => by
    rcases h with ⟨h0, h1, h2, h3, hc0⟩
    subst hc0
    exact ⟨by rw [h0], h1, h2, h3, by simp [sampleDRKey96Cost, fcost_add_q],
      by simp [sampleDRKey96Cost, fcost_add_steps],
      by simp [sampleDRKey96Cost, fcost_add_bulk],
      by simp [sampleDRKey96Cost, fcost_add_heap]⟩

theorem eval_call_evalRo {p : FProg} (hAvl : HasAvlFns p avlBaseId)
    (hInst : CryptoInstalled cryptoBaseId p) (hER : p[idEvalRo]? = some evalRoFn)
    {fuel : Nat} (dst vT vK : FVar) (env : FEnv) (t : AvlTree) (roCache : List (Bytes × DRKey))
    (k : Bytes) (hT : env vT = t.toFVal) (hK : env vK = .bytes k)
    (hwf : t.wf)
    (hSync : ∀ q, t.lookup q = (roCache.find? (fun p => p.1 == q)).map (fun p => drKeyToFVal p.2))
    (hDRKey : t.AllKV (fun _ v => ∃ dk, v = drKeyToFVal dk ∧
      dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32))
    (hFuel : t.height + 4 ≤ fuel) :
    EvalOk oracleSem p fuel (.call dst idEvalRo [vT, vK]) env (evalRoSpec (W := W) roCache k)
      (fun res e' c => ∃ t' : AvlTree,
        e' = Function.update env dst (.tuple [drKeyToFVal res.1, t'.toFVal]) ∧
        t'.wf ∧ t'.size ≤ t.size + 1 ∧
        (∀ q, t'.lookup q = (res.2.find? (fun p => p.1 == q)).map (fun p => drKeyToFVal p.2)) ∧
        t'.AllKV (fun _ v => ∃ dk, v = drKeyToFVal dk ∧
          dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32) ∧
        (∀ {maxB : Nat}, k.length ≤ maxB →
          t.AllKV (fun q v => q.length ≤ maxB ∧ ∃ dk, v = drKeyToFVal dk ∧
            dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32) →
          t'.AllKV (fun q v => q.length ≤ maxB ∧ ∃ dk, v = drKeyToFVal dk ∧
            dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32)) ∧
        res.1.rootKey.length = 32 ∧ res.1.chainKey.length = 32 ∧ res.1.pqrKey.length = 32 ∧
        c.q = 0 ∧ c.steps ≤ 200 * (t.height + 1) + 140 ∧
        c.bulk ≤ 4 * (t.height + 1) * k.length ∧ c.heap ≤ 140 * (t.height + 1) + 140) := by
  obtain ⟨f', rfl, hf'⟩ := fuel_succ_of_add_le hFuel
  refine EvalOk.call hER rfl ?_
  rw [show List.map env [vT, vK] = [t.toFVal, .bytes k] by simp [hT, hK]]
  refine (eval_evalRoFn hAvl hInst t roCache k hwf hSync hDRKey hf').conseq rfl fun res e0 c0 h => by
    rcases h with ⟨t', h0, hwf', hsz', hsy', hdr', hall', h1, h2, h3, hq, hs, hb, hh⟩
    exact ⟨t', by rw [h0], hwf', hsz', hsy', hdr', hall', h1, h2, h3,
      by rw [fcost_add_q, Nat.zero_add]; exact hq,
      by rw [fcost_add_steps, List.length_cons, List.length_cons, List.length_nil]
         exact nle_trans [t.height] (Nat.add_le_add_left hs 4) (e1 := 4 + (200 * (nv 0 + 1) + 130)) (e2 := 200 * (nv 0 + 1) + 140),
      by rw [fcost_add_bulk, Nat.zero_add]; exact hb,
      by rw [fcost_add_heap, Nat.zero_add]; exact Nat.le_trans hh (Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) _)⟩

/-! ## 3. `finishInitiateFn` (fn 54) -/

@[expose] def finishInitiateSpec {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (vs : ShcrVMState S) (sid : SessionId S) (bundle : PreKeyBundleInput)
    (uEntry : PrincipalEntry) (ekASk ss kemCt : Bytes) :
    OracleComp (unifSpec + W) (KeyIndResponse × KeyIndShCrState S) := do
  let ekAPk ← emitPrim (.x25519Base ekASk)
  let dh1 ← emitPrim (.x25519 uEntry.secIKA0 bundle.spkB)
  let dh2 ← emitPrim (.x25519 ekASk bundle.ikB)
  let dh3 ← emitPrim (.x25519 ekASk bundle.spkB)
  let dh4? ← match bundle.opkB? with
    | none => pure none
    | some (_, opkPk) => some <$> emitPrim (.x25519 ekASk opkPk)
  let secrets := buildSecrets dh1 dh2 dh3 dh4? ss
  let (drKeyReal, roCache') ← evalRoSpec (W := W) vs.hst.base.roCache secrets
  let hdr : HandshakeHdr := {
    ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId,
    opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
  let peerPrin? ← findHonestPrinSpec emitPrim vs.hst.base.principals bundle.ikB
  let honestPeer := peerPrin?.bind fun (k, e) => if !e.corrupted then some k else none
  let sess0 : KeyIndInitiatorEntry S := {
    sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
    peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
    spkHonest := false, opkHonest := false, pqspkHonest := false, ekASk := ekASk,
    fresh := honestPeer.isSome, drKeyReal := drKeyReal, drKeyRand := drKeyReal,
    hdr := hdr, tested := false }
  let found ← findPartnerSpec emitPrim PartnerFields.ofResp vs.hst.base.respSessions (.ofInit sess0)
  let drKeyRand ← match found with | some r => pure r.drKeyRand | none => sampleDRKey96VM (W := W)
  let base' : KeyIndState S := { vs.hst.base with
    sessions := { sess0 with drKeyRand := drKeyRand } :: vs.hst.base.sessions
    roCache := roCache' }
  let resp : KeyIndResponse := match peerPrin? with
    | some _ => .hdrResp hdr | none => .initUnfreshResp drKeyReal hdr
  pure (applyShCrFinish sid bundle.pqspkB ss kemCt vs.hst (resp, some base'))

private def finInitPostPartnerStmt : FStmt :=
  seqList [
    .getTag 26 28, .constNat 27 1, .natOp 26 .eq 26 27,
    .ifTrue 26 (seqList [.getPay 28 28, .getField 28 28 10]) (.call 28 (cryptoBaseId + idSampleDRKey96) []),
    .setField 25 25 10 28,
    .getField 26 0 4, .mkCons 26 25 26, .setField 0 0 4 26, .setField 0 0 9 24,
    .getField 26 0 12, .constNat 27 1, .natOp 26 .add 26 27, .setField 0 0 12 26,
    .mkTuple 26 [11, 6], .mkTuple 26 [20, 26], .mkTuple 26 [8, 26], .mkTuple 26 [15, 26], .mkTuple 26 [14, 26],
    .ifTrue 21 (.mkTag 27 5 26) (seqList [.mkTuple 27 [23, 26], .mkTag 27 6 27]),
    .mkTuple 0 [0, 27]]

private def finInitPostRoStmt : FStmt :=
  seqList [
    .getField 23 24 0, .getField 24 24 1,
    .getField 25 0 1, .call 25 idFindHonestPrin [25, 7],
    .getTag 26 25, .constNat 27 1, .natOp 21 .eq 26 27,
    .ifTrue 21 (seqList [.getPay 25 25, .getField 26 25 3, .boolNot 26 26]) (.constBool 26 false),
    .constBool 27 false,
    .mkTuple 25 [1, 7, 9, 19, 12, 14, 15, 6, 26, 23, 23, 27, 27],
    .getField 28 0 5, .call 28 idFindPartner [28, 25], finInitPostPartnerStmt]

private def finInitTailStmt : FStmt :=
  seqList [.call 23 (cryptoBaseId + idBuildSecrets) [16, 17, 18, 22, 5],
    .getField 24 0 9, .call 24 idEvalRo [24, 23], finInitPostRoStmt]

private def finInitDh4Stmt : FStmt :=
  seqList [.getTag 21 10, .constNat 22 0, .natOp 23 .eq 21 22,
    .ifTrue 23 (seqList [.constUnit 21, .mkTag 19 0 21, .mkTag 20 0 21, .mkTag 22 0 21])
      (seqList [.getPay 21 10, .getField 24 21 0, .getField 25 21 1,
        .mkTag 20 1 24, .mkTag 19 1 25,
        .call 26 (cryptoBaseId + idPrimX25519) [4, 25], .mkTag 22 1 26]),
    finInitTailStmt]

private def mkInitHdr (uEntry : PrincipalEntry) (bundle : PreKeyBundleInput) (ekAPk kemCt : Bytes) : HandshakeHdr :=
  HandshakeHdr.mk uEntry.ikAPk ekAPk bundle.spkId (bundle.opkB?.map Prod.fst) bundle.pqspkId kemCt

private def mkInitSess0 {S : Setup} (sid : SessionId S) (bundle : PreKeyBundleInput)
    (uEntry : PrincipalEntry) (ekASk ekAPk kemCt : Bytes) (drKeyReal : DRKey)
    (peerPrin? : Option (Nat × PrincipalEntry)) : KeyIndInitiatorEntry S :=
  let honestPeer := peerPrin?.bind fun (k, e) => if !e.corrupted then some k else none
  { sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
    peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
    spkHonest := false, opkHonest := false, pqspkHonest := false, ekASk := ekASk,
    fresh := honestPeer.isSome, drKeyReal := drKeyReal, drKeyRand := drKeyReal,
    hdr := mkInitHdr uEntry bundle ekAPk kemCt, tested := false }

private def finInitFinishPure {S : Setup} (vs : ShcrVMState S) (sid : SessionId S)
    (bundle : PreKeyBundleInput) (uEntry : PrincipalEntry) (ekASk ss kemCt ekAPk : Bytes)
    (drKeyReal drKeyRand : DRKey) (roCache' : List (Bytes × DRKey))
    (peerPrin? : Option (Nat × PrincipalEntry)) : KeyIndResponse × KeyIndShCrState S :=
  let sess0 := mkInitSess0 sid bundle uEntry ekASk ekAPk kemCt drKeyReal peerPrin?
  let hdr := mkInitHdr uEntry bundle ekAPk kemCt
  let base' : KeyIndState S := { vs.hst.base with
    sessions := { sess0 with drKeyRand := drKeyRand } :: vs.hst.base.sessions, roCache := roCache' }
  let resp : KeyIndResponse := match peerPrin? with
    | some _ => .hdrResp hdr | none => .initUnfreshResp drKeyReal hdr
  applyShCrFinish sid bundle.pqspkB ss kemCt vs.hst (resp, some base')

private def finInitPostPartnerComp {S : Setup} (vs : ShcrVMState S) (sid : SessionId S)
    (bundle : PreKeyBundleInput) (uEntry : PrincipalEntry) (ekASk ss kemCt ekAPk : Bytes)
    (drKeyReal : DRKey) (roCache' : List (Bytes × DRKey))
    (peerPrin? : Option (Nat × PrincipalEntry)) (found : Option (KeyIndRespEntry S)) :
    OracleComp (unifSpec + W) (KeyIndResponse × KeyIndShCrState S) := do
  let drKeyRand ← match found with | some r => pure r.drKeyRand | none => sampleDRKey96VM (W := W)
  pure (finInitFinishPure vs sid bundle uEntry ekASk ss kemCt ekAPk drKeyReal drKeyRand roCache' peerPrin?)

private def finInitPostRoComp {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (vs : ShcrVMState S) (sid : SessionId S) (bundle : PreKeyBundleInput) (uEntry : PrincipalEntry)
    (ekASk ss kemCt ekAPk : Bytes) (drKeyReal : DRKey) (roCache' : List (Bytes × DRKey)) :
    OracleComp (unifSpec + W) (KeyIndResponse × KeyIndShCrState S) := do
  let peerPrin? ← findHonestPrinSpec emitPrim vs.hst.base.principals bundle.ikB
  let sess0 := mkInitSess0 sid bundle uEntry ekASk ekAPk kemCt drKeyReal peerPrin?
  let found ← findPartnerSpec emitPrim PartnerFields.ofResp vs.hst.base.respSessions (.ofInit sess0)
  finInitPostPartnerComp vs sid bundle uEntry ekASk ss kemCt ekAPk drKeyReal roCache' peerPrin? found

private def finInitTailComp {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (vs : ShcrVMState S) (sid : SessionId S) (bundle : PreKeyBundleInput) (uEntry : PrincipalEntry)
    (ekASk ss kemCt ekAPk dh1 dh2 dh3 : Bytes) (dh4? : Option Bytes) :
    OracleComp (unifSpec + W) (KeyIndResponse × KeyIndShCrState S) := do
  let (drKeyReal, roCache') ← evalRoSpec (W := W) vs.hst.base.roCache (buildSecrets dh1 dh2 dh3 dh4? ss)
  finInitPostRoComp emitPrim vs sid bundle uEntry ekASk ss kemCt ekAPk drKeyReal roCache'

private theorem mkReg {env : FEnv} {m : RegMap} (hA : EnvAgrees env m) (r : FVar) {v : FVal}
    (hr : rmGet m r = some v) {m' : RegMap} (hA' : EnvAgrees env m') :
    EnvAgrees env ((r, v) :: m') := EnvAgrees.cons (hA.get r hr) hA'

private theorem secrets_len_le {dh1 dh2 dh3 ss : Bytes} {dh4? : Option Bytes} {maxB : Nat}
    (hd1 : dh1.length ≤ 2 ^ 14) (hd2 : dh2.length ≤ 2 ^ 14) (hd3 : dh3.length ≤ 2 ^ 14)
    (hd4 : ∀ d4, dh4? = some d4 → d4.length ≤ 2 ^ 14) (hss : ss.length + 2 ^ 16 + 32 ≤ maxB) :
    (buildSecrets dh1 dh2 dh3 dh4? ss).length ≤ maxB := by
  have hL := buildSecrets_length_le dh1 dh2 dh3 dh4? ss
  have hd4' : (match dh4? with | none => 0 | some d4 => d4.length) ≤ 2 ^ 14 := by
    cases dh4? with | none => exact Nat.zero_le _ | some d4 => exact hd4 d4 rfl
  exact Nat.le_trans hL (Nat.le_trans
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hd1 32) hd2) hd3) hd4') ss.length)
    (Nat.le_trans (NExpr.le_of_check [ss.length] (32 + 16384 + 16384 + 16384 + 16384 + nv 0) (nv 0 + 65536 + 32) rfl) hss))

private structure FinInitCtx (S : Setup) where
  mOn : Nat
  mOff : Nat
  vs : ShcrVMState S
  bundle : PreKeyBundleInput
  uEntry : PrincipalEntry
  ekASk : Bytes
  ss : Bytes
  kemCt : Bytes

private inductive FinInitPost {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (cS cB cH : Nat) (ctx : FinInitCtx S) (k off : Nat) (extra : Nat → Prop)
    (res : KeyIndResponse × KeyIndShCrState S) (e' : FEnv) (c : FCost) : Prop where
  | mk (t' : AvlTree)
      (h0 : e' 0 = .tuple [shcrVMStateToFVal { ctx.vs with hst := res.2, roTree := t' }, keyIndRespToFVal res.1])
      (hSt : ShcrVMStructInv S (ctx.mOn + 1) ctx.mOff { ctx.vs with hst := res.2, roTree := t' })
      (hq : c.q ≤ 10 * ctx.mOn + k)
      (hInv : ∀ {maxB : Nat}, EmitShort emitPrim → ShcrVMInv S ctx.mOn ctx.mOff maxB ctx.vs →
        bundleBytesLe maxB ctx.bundle → ctx.uEntry.ikAPk.length ≤ maxB → ctx.ekASk.length ≤ maxB →
        ctx.ss.length + 2 ^ 16 + 32 ≤ maxB → ctx.kemCt.length ≤ maxB → extra maxB →
        ShcrVMInv S (ctx.mOn + 1) ctx.mOff maxB { ctx.vs with hst := res.2, roTree := t' } ∧
        c.steps ≤ (10 * ctx.mOn + k) * primUnitStep cS maxB + 200 * (ctx.vs.roTree.height + 1) + 120 * ctx.mOn + off ∧
        c.bulk ≤ (10 * ctx.mOn + k) * primUnitBulk cB maxB + (4 * (ctx.vs.roTree.height + 1) + 8 * ctx.mOn + 25) * maxB + 120 ∧
        c.heap ≤ (10 * ctx.mOn + k) * primUnitHeap cH maxB + 140 * (ctx.vs.roTree.height + 1) + 120 * ctx.mOn + 25 * maxB + off)

private theorem eval_finInitPostPartner {S : Setup} {p : FProg}
    (hInst : CryptoInstalled cryptoBaseId p) {mOn mOff fuel : Nat} (hFuel : 2 ≤ fuel)
    (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs)
    (sid : SessionId S) (hSidKind : match sid with | .sendOPK _ _ | .sendNoOPK _ _ => True | _ => False)
    (hSidFresh : ∀ s ∈ vs.hst.base.sessions, s.sid ≠ sid)
    (bundle : PreKeyBundleInput) (uEntry : PrincipalEntry) (ekASk ss kemCt ekAPk : Bytes)
    (drKeyReal : DRKey) (roCache' : List (Bytes × DRKey)) (t' : AvlTree)
    (hwf' : t'.wf) (hsz' : t'.size ≤ vs.roTree.size + 1)
    (hsy' : ∀ q, t'.lookup q = (roCache'.find? (fun p => p.1 == q)).map (fun p => drKeyToFVal p.2))
    (hdr' : t'.AllKV (fun _ v => ∃ dk, v = drKeyToFVal dk ∧
      dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32))
    (hDk1 : drKeyReal.rootKey.length = 32) (hDk2 : drKeyReal.chainKey.length = 32)
    (hDk3 : drKeyReal.pqrKey.length = 32)
    (peerPrin? : Option (Nat × PrincipalEntry))
    (found : Option (KeyIndRespEntry S)) (hFoundMem : ∀ r, found = some r → r ∈ vs.hst.base.respSessions)
    (env : FEnv)
    (hA : EnvAgrees env [(0, shcrVMStateToFVal vs), (6, .bytes kemCt), (8, .nat bundle.spkId.toNat),
      (11, .nat bundle.pqspkId.toNat), (14, .bytes uEntry.ikAPk), (15, .bytes ekAPk),
      (20, optToFVal (fun x : UInt32 => .nat x.toNat) (bundle.opkB?.map Prod.fst)),
      (21, .bool peerPrin?.isSome), (23, drKeyToFVal drKeyReal), (24, t'.toFVal),
      (25, initSessToFVal (mkInitSess0 sid bundle uEntry ekASk ekAPk kemCt drKeyReal peerPrin?)),
      (28, optToFVal respSessToFVal found)]) :
    EvalOk oracleSem p fuel finInitPostPartnerStmt env
      (finInitPostPartnerComp (W := W) vs sid bundle uEntry ekASk ss kemCt ekAPk drKeyReal roCache' peerPrin? found)
      (fun res e' c =>
        let vs' : ShcrVMState S := { vs with hst := res.2, roTree := t' }
        e' 0 = .tuple [shcrVMStateToFVal vs', keyIndRespToFVal res.1] ∧
        ShcrVMStructInv S (mOn + 1) mOff vs' ∧
        (∀ {maxB : Nat}, ShcrVMInv S mOn mOff maxB vs →
          t'.AllKV (fun q v => q.length ≤ maxB ∧ ∃ dk, v = drKeyToFVal dk ∧
            dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32) →
          bundleBytesLe maxB bundle → uEntry.ikAPk.length ≤ maxB →
          ekAPk.length ≤ maxB → kemCt.length ≤ maxB →
          ShcrVMInv S (mOn + 1) mOff maxB vs') ∧
        c.q = 0 ∧ c.steps ≤ 160 ∧ c.bulk ≤ 120 ∧ c.heap ≤ 250) := by
  have hMkInv : ∀ (drKeyRand : DRKey),
      (∀ {maxB : Nat}, ShcrVMInv S mOn mOff maxB vs →
        drKeyRand.rootKey.length ≤ maxB ∧ drKeyRand.chainKey.length ≤ maxB ∧ drKeyRand.pqrKey.length ≤ maxB) →
      let res := finInitFinishPure vs sid bundle uEntry ekASk ss kemCt ekAPk drKeyReal drKeyRand roCache' peerPrin?
      let vs' : ShcrVMState S := { vs with hst := res.2, roTree := t' }
      ShcrVMStructInv S (mOn + 1) mOff vs' ∧
      (∀ {maxB : Nat}, ShcrVMInv S mOn mOff maxB vs →
        t'.AllKV (fun q v => q.length ≤ maxB ∧ ∃ dk, v = drKeyToFVal dk ∧
          dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32) →
        bundleBytesLe maxB bundle → uEntry.ikAPk.length ≤ maxB →
        ekAPk.length ≤ maxB → kemCt.length ≤ maxB →
        ShcrVMInv S (mOn + 1) mOff maxB vs') := by
    intro drKeyRand hDkB
    let res := finInitFinishPure vs sid bundle uEntry ekASk ss kemCt ekAPk drKeyReal drKeyRand roCache' peerPrin?
    let vs' : ShcrVMState S := { vs with hst := res.2, roTree := t' }
    have hSessKeys : (vs'.hst.base.sessions.map fun x => x.sid).Nodup ∧
        ∀ s ∈ vs'.hst.base.sessions, match s.sid with | .sendOPK _ _ | .sendNoOPK _ _ => True | _ => False := by
      refine ⟨List.nodup_cons.mpr ⟨?_, hSt.sessKeys.1⟩, fun s hs => ?_⟩
      · intro hMem; rcases List.mem_map.mp hMem with ⟨s, hs, hEq⟩
        exact hSidFresh s hs (by simpa [vs', res, finInitFinishPure, applyShCrFinish, mkInitSess0] using hEq)
      · rcases List.mem_cons.mp hs with rfl | hs'
        · simpa [vs', res, finInitFinishPure, applyShCrFinish, mkInitSess0] using hSidKind
        · exact hSt.sessKeys.2 s hs'
    have hStruct' : ShcrVMStructInv S (mOn + 1) mOff vs' :=
      ⟨hwf', hsy', Nat.le_trans hsz' (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right hSt.roSize 1),
       hdr', hSt.oneKey, hSt.prinKeys, hSt.spkKeys, hSt.opkKeys, hSessKeys, hSt.respKeys,
       Nat.le_succ_of_le hSt.prinLen, Nat.le_succ_of_le hSt.spkLen, Nat.le_succ_of_le hSt.opkLen,
       by simp only [vs', res, finInitFinishPure, applyShCrFinish, List.length_cons]; exact Nat.succ_le_succ hSt.sessLen,
       Nat.le_succ_of_le hSt.respLen, Nat.le_succ_of_le hSt.usedOpkLen, Nat.le_succ_of_le hSt.usedNoLen,
       Nat.le_succ_of_le hSt.seenLen, Nat.le_succ_of_le hSt.advLen, Nat.le_succ_of_le hSt.recvLen,
       by simp only [vs', res, finInitFinishPure, applyShCrFinish]; exact Nat.succ_le_succ hSt.sendLe,
       hSt.usedOpkKeys, hSt.usedNoKeys, hSt.seenKeys, hSt.pausedStruct⟩
    refine ⟨hStruct', fun {maxB} hInv hAll' hBun hIkA hEkA hCt => ?_⟩
    obtain ⟨hr1, hr2, hr3⟩ := hDkB hInv
    refine ⟨hInv.maxBGe, hStruct'.roWf, hStruct'.roSync, hStruct'.roSize, hAll',
      hStruct'.oneKey, hStruct'.prinKeys, hStruct'.spkKeys, hStruct'.opkKeys, hStruct'.sessKeys,
      hStruct'.respKeys, hStruct'.prinLen, hStruct'.spkLen, hStruct'.opkLen, hStruct'.sessLen,
      hStruct'.respLen, hStruct'.usedOpkLen, hStruct'.usedNoLen, hStruct'.seenLen, hStruct'.advLen,
      hStruct'.recvLen, hStruct'.sendLe, hInv.prinBytes, hInv.spkBytes, hInv.opkBytes, ?_,
      hInv.respBytes, hStruct'.usedOpkKeys, hStruct'.usedNoKeys, hStruct'.seenKeys,
      hInv.seenBytes, hInv.advBytes, hInv.recvBytes, hInv.metaBytes, hInv.pausedOk⟩
    intro s hs; rcases List.mem_cons.mp hs with rfl | hs'
    · have h32 : 32 ≤ maxB := Nat.le_trans (Nat.le_of_ble_eq_true rfl) hInv.maxBGe
      refine ⟨hBun.1, hBun.2.1, fun pk hpk => ?_, hBun.2.2.2.2.1, hIkA, hEkA, hCt,
        hDk1 ▸ h32, hDk2 ▸ h32, hDk3 ▸ h32, hr1, hr2, hr3⟩
      simp only [mkInitSess0, Option.map_eq_some_iff] at hpk
      rcases hpk with ⟨⟨id, p⟩, hp, rfl⟩; exact hBun.2.2.2.1 (id, p) hp
    · exact hInv.sessBytes s hs'
  have hTail : ∀ (drKeyRand : DRKey) (e2 : FEnv) (m2 : RegMap),
      EnvAgrees e2 m2 →
      rmGet m2 0 = some (shcrVMStateToFVal vs) → rmGet m2 6 = some (.bytes kemCt) →
      rmGet m2 8 = some (.nat bundle.spkId.toNat) → rmGet m2 11 = some (.nat bundle.pqspkId.toNat) →
      rmGet m2 14 = some (.bytes uEntry.ikAPk) → rmGet m2 15 = some (.bytes ekAPk) →
      rmGet m2 20 = some (optToFVal (fun x : UInt32 => .nat x.toNat) (bundle.opkB?.map Prod.fst)) →
      rmGet m2 21 = some (.bool peerPrin?.isSome) → rmGet m2 23 = some (drKeyToFVal drKeyReal) →
      rmGet m2 24 = some t'.toFVal →
      rmGet m2 25 = some (initSessToFVal (mkInitSess0 sid bundle uEntry ekASk ekAPk kemCt drKeyReal peerPrin?)) →
      rmGet m2 28 = some (drKeyToFVal drKeyRand) →
      EvalOk oracleSem p fuel (seqList [
          .setField 25 25 10 28, .getField 26 0 4, .mkCons 26 25 26,
          .setField 0 0 4 26, .setField 0 0 9 24, .getField 26 0 12, .constNat 27 1,
          .natOp 26 .add 26 27, .setField 0 0 12 26, .mkTuple 26 [11, 6], .mkTuple 26 [20, 26],
          .mkTuple 26 [8, 26], .mkTuple 26 [15, 26], .mkTuple 26 [14, 26],
          .ifTrue 21 (.mkTag 27 5 26) (seqList [.mkTuple 27 [23, 26], .mkTag 27 6 27]),
          .mkTuple 0 [0, 27]]) e2
        (pure (finInitFinishPure vs sid bundle uEntry ekASk ss kemCt ekAPk drKeyReal drKeyRand roCache' peerPrin?))
        (fun res e' c =>
          let vs' : ShcrVMState S := { vs with hst := res.2, roTree := t' }
          res = finInitFinishPure vs sid bundle uEntry ekASk ss kemCt ekAPk drKeyReal drKeyRand roCache' peerPrin? ∧
          e' 0 = .tuple [shcrVMStateToFVal vs', keyIndRespToFVal res.1] ∧
          c.q = 0 ∧ c.steps ≤ 35 ∧ c.bulk ≤ 100 ∧ c.heap ≤ 120) := by
    intro drKeyRand e2 m2 hA2 h0 h6 h8 h11 h14 h15 h20 h21 h23 h24 h25 h28
    have hA2' : EnvAgrees e2 [(0, shcrVMStateToFVal vs), (6, .bytes kemCt), (8, .nat bundle.spkId.toNat),
        (11, .nat bundle.pqspkId.toNat), (14, .bytes uEntry.ikAPk), (15, .bytes ekAPk),
        (20, optToFVal (fun x : UInt32 => .nat x.toNat) (bundle.opkB?.map Prod.fst)),
        (21, .bool peerPrin?.isSome), (23, drKeyToFVal drKeyReal), (24, t'.toFVal),
        (25, initSessToFVal (mkInitSess0 sid bundle uEntry ekASk ekAPk kemCt drKeyReal peerPrin?)),
        (28, drKeyToFVal drKeyRand)] :=
      mkReg hA2 0 h0 <| mkReg hA2 6 h6 <| mkReg hA2 8 h8 <| mkReg hA2 11 h11 <| mkReg hA2 14 h14 <|
      mkReg hA2 15 h15 <| mkReg hA2 20 h20 <| mkReg hA2 21 h21 <| mkReg hA2 23 h23 <| mkReg hA2 24 h24 <|
      mkReg hA2 25 h25 <| mkReg hA2 28 h28 <| .nil
    refine evalOk_peel_regs (n := 9) hA2' rfl ?_; intro _ hA3
    let res := finInitFinishPure vs sid bundle uEntry ekASk ss kemCt ekAPk drKeyReal drKeyRand roCache' peerPrin?
    let vs' : ShcrVMState S := { vs with hst := res.2, roTree := t' }
    have hA3' : EnvAgrees _ [(0, shcrVMStateToFVal vs'), (6, .bytes kemCt), (8, .nat bundle.spkId.toNat),
        (11, .nat bundle.pqspkId.toNat), (14, .bytes uEntry.ikAPk), (15, .bytes ekAPk),
        (20, optToFVal (fun x : UInt32 => .nat x.toNat) (bundle.opkB?.map Prod.fst)),
        (21, .bool peerPrin?.isSome), (23, drKeyToFVal drKeyReal)] :=
      EnvAgrees.cons (hA3.get 0 rfl) <|
        mkReg hA3 6 rfl <| mkReg hA3 8 rfl <| mkReg hA3 11 rfl <| mkReg hA3 14 rfl <|
        mkReg hA3 15 rfl <| mkReg hA3 20 rfl <| mkReg hA3 21 rfl <| mkReg hA3 23 rfl <| .nil
    cases peerPrin? with
    | none =>
      refine evalOk_block_regs hA3' rfl rfl ?_; intro _ hA4
      exact ⟨rfl, hA4.get 0 rfl, rfl, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
    | some pEntry =>
      refine evalOk_block_regs hA3' rfl rfl ?_; intro _ hA4
      exact ⟨rfl, hA4.get 0 rfl, rfl, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
  cases found with
  | some r =>
    have hDkB : ∀ {maxB : Nat}, ShcrVMInv S mOn mOff maxB vs →
        r.drKeyRand.rootKey.length ≤ maxB ∧ r.drKeyRand.chainKey.length ≤ maxB ∧ r.drKeyRand.pqrKey.length ≤ maxB := fun hInv =>
      let hb := hInv.respBytes r (hFoundMem r rfl)
      ⟨hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2⟩
    obtain ⟨hSt', hInv'⟩ := hMkInv r.drKeyRand hDkB
    refine evalOk_peel_regs (n := 4) (s := finInitPostPartnerStmt) hA rfl ?_; intro e2 hA2
    refine (hTail r.drKeyRand e2 _ hA2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).conseq
      (by simp [finInitPostPartnerComp]) fun res e' c ⟨hRes, h0', hqT, hsT, hbT, hhT⟩ => ?_
    subst hRes
    refine ⟨h0', hSt', hInv', by simpa only [fcost_add_q, Nat.zero_add] using hqT,
      by simp only [fcost_add_steps, Nat.zero_add]; exact nle_trans [] (Nat.add_le_add_left hsT 6) (e1 := 6 + 35) (e2 := 160),
      by simp only [fcost_add_bulk, Nat.zero_add]; exact Nat.le_trans hbT (Nat.le_of_ble_eq_true rfl),
      by simp only [fcost_add_heap, Nat.zero_add]; exact nle_trans [] (Nat.add_le_add_left hhT 6) (e1 := 6 + 120) (e2 := 250)⟩
  | none =>
    refine evalOk_peel_regs (n := 3) (s := finInitPostPartnerStmt) hA rfl ?_; intro e1 hA1
    refine (ShcrEvalBase.EvalOk.seq_step
      (comp2 := fun drKeyRand => pure (finInitFinishPure vs sid bundle uEntry ekASk ss kemCt ekAPk drKeyReal drKeyRand roCache' peerPrin?))
      (evalOk_ifTrue_false_regs (post := fun dk e' c =>
          e' = Function.update e1 28 (drKeyToFVal dk) ∧
          dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32 ∧
          c.q = 0 ∧ c.steps ≤ 112 ∧ c.bulk = 0 ∧ c.heap ≤ 115)
        hA1 rfl rfl ((eval_call_sampleDRKey96 hInst (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hFuel) 28 e1).conseq rfl
          fun dk e2 c2 ⟨he, h1, h2, h3, hq, hs, hb, hh⟩ =>
            ⟨he, h1, h2, h3, by simpa only [fcost_add_q, Nat.zero_add] using hq,
             by simp only [fcost_add_steps]; exact nle_trans [] (Nat.add_le_add_left hs 1) (e1 := 1 + 110) (e2 := 112),
             by simpa only [fcost_add_bulk, Nat.zero_add] using hb,
             by simpa only [fcost_add_heap, Nat.zero_add] using hh⟩))
      ?_).conseq rfl (fun _ _ _ h => h)
    intro drKeyRand eSmp cSmp ⟨heSmp, h1, h2, h3, hqS, hsS, hbS, hhS⟩
    subst heSmp
    have hA2 := hA1.update 28 (drKeyToFVal drKeyRand)
    have hDkB : ∀ {maxB : Nat}, ShcrVMInv S mOn mOff maxB vs →
        drKeyRand.rootKey.length ≤ maxB ∧ drKeyRand.chainKey.length ≤ maxB ∧ drKeyRand.pqrKey.length ≤ maxB := fun hInv =>
      let h32 := Nat.le_trans (Nat.le_of_ble_eq_true rfl) hInv.maxBGe
      ⟨h1.symm ▸ h32, h2.symm ▸ h32, h3.symm ▸ h32⟩
    obtain ⟨hSt', hInv'⟩ := hMkInv drKeyRand hDkB
    refine (hTail drKeyRand _ _ hA2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).conseq rfl
      fun res e' cT ⟨hRes, h0', hqT, hsT, hbT, hhT⟩ => ?_
    subst hRes
    refine ⟨h0', hSt', hInv', by simp only [fcost_add_q, hqS, hqT, Nat.zero_add],
      by simp only [fcost_add_steps, Nat.zero_add]
         exact nle_trans [] (Nat.add_le_add_left (Nat.add_le_add hsS hsT) 3) (e1 := 3 + (112 + 35)) (e2 := 160),
      by simp only [fcost_add_bulk, hbS, Nat.zero_add]; exact Nat.le_trans hbT (Nat.le_of_ble_eq_true rfl),
      by simp only [fcost_add_heap, Nat.zero_add]
         exact nle_trans [] (Nat.add_le_add_left (Nat.add_le_add hhS hhT) 6) (e1 := 6 + (115 + 120)) (e2 := 250)⟩

private theorem eval_finInitTail (hO : HandlesPrimOracle emitPrim oracleSem qCost)
    (hC : PrimCostBounded qCost cS cB cH) {p : FProg}
    (hAvl : HasAvlFns p avlBaseId) (hInst : CryptoInstalled cryptoBaseId p)
    (hER : p[idEvalRo]? = some evalRoFn) (hFP : p[idFindHonestPrin]? = some findHonestPrinFn)
    (hSP : p[idSessionPartner]? = some sessionPartnerFn)
    (hFPa : p[idFindPartner]? = some findPartnerFn)
    {S : Setup} {mOn mOff fuel : Nat}
    (hFuel : mOn + 2 * Nat.log2 (mOff + mOn + 1) + 6 ≤ fuel)
    (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs)
    (sid : SessionId S) (hSidKind : match sid with | .sendOPK _ _ | .sendNoOPK _ _ => True | _ => False)
    (hSidFresh : ∀ s ∈ vs.hst.base.sessions, s.sid ≠ sid)
    (bundle : PreKeyBundleInput) (uEntry : PrincipalEntry)
    (ekASk ss kemCt ekAPk dh1 dh2 dh3 : Bytes) (dh4? : Option Bytes) (env : FEnv)
    (hA : EnvAgrees env [(0, shcrVMStateToFVal vs), (1, sessionIdToFVal sid), (5, .bytes ss),
      (6, .bytes kemCt), (7, .bytes bundle.ikB), (8, .nat bundle.spkId.toNat),
      (9, .bytes bundle.spkB), (11, .nat bundle.pqspkId.toNat), (12, .bytes bundle.pqspkB),
      (14, .bytes uEntry.ikAPk), (15, .bytes ekAPk), (16, .bytes dh1), (17, .bytes dh2),
      (18, .bytes dh3), (19, optToFVal FVal.bytes (bundle.opkB?.map Prod.snd)),
      (20, optToFVal (fun x : UInt32 => .nat x.toNat) (bundle.opkB?.map Prod.fst)),
      (22, optToFVal FVal.bytes dh4?)]) :
    EvalOk oracleSem p fuel finInitTailStmt env
      (finInitTailComp emitPrim vs sid bundle uEntry ekASk ss kemCt ekAPk dh1 dh2 dh3 dh4?)
      (FinInitPost emitPrim cS cB cH ⟨mOn, mOff, vs, bundle, uEntry, ekASk, ss, kemCt⟩ 0 540
        (fun maxB => ekAPk.length ≤ maxB ∧ dh1.length ≤ 2 ^ 14 ∧ dh2.length ≤ 2 ^ 14 ∧
          dh3.length ≤ 2 ^ 14 ∧ (∀ d4, dh4? = some d4 → d4.length ≤ 2 ^ 14))) := by
  let secrets := buildSecrets dh1 dh2 dh3 dh4? ss
  have hFuel1 : 1 ≤ fuel := Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_trans (Nat.le_add_left 6 _) hFuel)
  have hFuelRo : vs.roTree.height + 4 ≤ fuel :=
    Nat.le_trans (nle_trans [mOn, Nat.log2 (mOff + mOn + 1)] (Nat.add_le_add_right hSt.roHeight_le 4)
      (e1 := (2 * nv 1 + 1) + 4) (e2 := nv 0 + 2 * nv 1 + 6)) hFuel
  have hFuelPR : mOn + 5 ≤ fuel :=
    Nat.le_trans (Nat.add_le_add (Nat.le_add_right mOn _) (Nat.le_of_ble_eq_true rfl)) hFuel
  rcases fuel_succ_of_add_le hFuelPR with ⟨f', rfl, hf'⟩
  dsimp only [finInitTailStmt, seqList]
  refine ShcrEvalBase.EvalOk.seq_step_pure
    (eval_call_buildSecrets (oracleSem := oracleSem) hInst (fuel := f' + 1) hFuel1
      23 16 17 18 22 5 env dh1 dh2 dh3 dh4? ss
      (hA.get 16 rfl) (hA.get 17 rfl) (hA.get 18 rfl) (hA.get 22 rfl) (hA.get 5 rfl)) ?_
  intro sec e1 cBS ⟨hSec, he1, hqBS, hcBS⟩
  subst hSec; subst he1
  have hA1 := hA.update 23 (.bytes secrets)
  refine evalOk_peel_regs (n := 1) hA1 rfl ?_; intro e2 hA2
  refine ShcrEvalBase.EvalOk.seq_step
    (eval_call_evalRo (oracleSem := oracleSem) hAvl hInst hER (fuel := f' + 1) 24 24 23 e2
      vs.roTree vs.hst.base.roCache secrets (hA2.get 24 rfl) (hA2.get 23 rfl)
      hSt.roWf hSt.roSync hSt.roAllDRKey hFuelRo) ?_
  intro ro eRo cRo ⟨t', heRo, hwf', hsz', hsy', hdr', hall', h1', h2', h3', hqRo, hsRo, hbRo, hhRo⟩
  subst heRo
  have hA3 := hA2.update 24 (.tuple [drKeyToFVal ro.1, t'.toFVal])
  refine evalOk_peel_regs (n := 3) (s := finInitPostRoStmt) hA3 rfl ?_; intro _ hA4
  refine evalOk_seq_call_regs (args := [25, 7])
    (comp2 := fun peerPrin? => do
      let sess0 := mkInitSess0 sid bundle uEntry ekASk ekAPk kemCt ro.1 peerPrin?
      let found ← findPartnerSpec emitPrim PartnerFields.ofResp vs.hst.base.respSessions (.ofInit sess0)
      finInitPostPartnerComp vs sid bundle uEntry ekASk ss kemCt ekAPk ro.1 ro.2 peerPrin? found)
    (retOf := fun p? => optToFVal (fun x => prinEntryToFVal x.1 x.2) p?)
    hFP rfl hA4 rfl
    (eval_findHonestPrinFn hO hC hInst vs.hst.base.principals bundle.ikB
      (Nat.le_trans (Nat.add_le_add hSt.prinLen (Nat.le_of_ble_eq_true rfl)) hf'))
    (fun _ _ _ h => h.1) ?_
  intro peerPrin? _ cFP ⟨_, _, hqFP, hcFP⟩ _ hA5
  let sess0 := mkInitSess0 sid bundle uEntry ekASk ekAPk kemCt ro.1 peerPrin?
  have hAfter : ∀ (e6 : FEnv) (cP6 : FCost),
      cP6.q = 0 → cP6.steps ≤ 25 → cP6.bulk = 0 → cP6.heap ≤ 30 →
      EnvAgrees e6 [(0, shcrVMStateToFVal vs), (6, .bytes kemCt), (8, .nat bundle.spkId.toNat),
        (11, .nat bundle.pqspkId.toNat), (14, .bytes uEntry.ikAPk), (15, .bytes ekAPk),
        (20, optToFVal (fun x : UInt32 => .nat x.toNat) (bundle.opkB?.map Prod.fst)),
        (21, .bool peerPrin?.isSome), (23, drKeyToFVal ro.1), (24, t'.toFVal),
        (25, initSessToFVal sess0), (28, .list (vs.hst.base.respSessions.map respSessToFVal))] →
      EvalOk oracleSem p (f' + 1)
        (.seq (.call 28 idFindPartner [28, 25]) finInitPostPartnerStmt) e6
        (do let found ← findPartnerSpec emitPrim PartnerFields.ofResp vs.hst.base.respSessions (.ofInit sess0)
            finInitPostPartnerComp vs sid bundle uEntry ekASk ss kemCt ekAPk ro.1 ro.2 peerPrin? found)
        (fun res e' c => FinInitPost emitPrim cS cB cH ⟨mOn, mOff, vs, bundle, uEntry, ekASk, ss, kemCt⟩ 0 540
          (fun maxB => ekAPk.length ≤ maxB ∧ dh1.length ≤ 2 ^ 14 ∧ dh2.length ≤ 2 ^ 14 ∧
            dh3.length ≤ 2 ^ 14 ∧ (∀ d4, dh4? = some d4 → d4.length ≤ 2 ^ 14))
          res e' (cBS + ({} + { steps := 1 } + (cRo + ({} + { steps := 1 } + { steps := 1 } + { steps := 1 } +
            ({ steps := [25, 7].length + 2 } + cFP + (cP6 + c))))))) := by
    intro e6 cP6 hqP6 hsP6 hbP6 hhP6 hA6
    refine evalOk_seq_call_regs (args := [28, 25])
      (comp2 := fun found => finInitPostPartnerComp vs sid bundle uEntry ekASk ss kemCt ekAPk ro.1 ro.2 peerPrin? found)
      (retOf := fun found => optToFVal respSessToFVal found)
      hFPa rfl hA6 rfl
      (eval_findPartnerFn hO hC hInst hSP respSessToFVal PartnerFields.ofResp
        hasPartnerFields_resp vs.hst.base.respSessions (hasPartnerFields_init sess0)
        (Nat.le_trans (Nat.add_le_add hSt.respLen (Nat.le_of_ble_eq_true rfl)) hf'))
      (fun _ _ _ h => h.1) ?_
    intro found _ cFPa ⟨_, hMem, hqFPa, hcFPa⟩ e7 hA7
    refine (eval_finInitPostPartner hInst (fuel := f' + 1)
      (Nat.succ_le_succ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_trans (Nat.le_add_left 4 mOn) hf')))
      vs hSt sid hSidKind hSidFresh bundle uEntry ekASk ss kemCt ekAPk ro.1 ro.2 t' hwf' hsz' hsy' hdr'
      h1' h2' h3' peerPrin? found hMem e7
      (mkReg hA7 0 rfl <| mkReg hA7 6 rfl <| mkReg hA7 8 rfl <| mkReg hA7 11 rfl <| mkReg hA7 14 rfl <|
        mkReg hA7 15 rfl <| mkReg hA7 20 rfl <| mkReg hA7 21 rfl <| mkReg hA7 23 rfl <| mkReg hA7 24 rfl <|
        mkReg hA7 25 rfl <| mkReg hA7 28 rfl <| .nil)).conseq rfl ?_
    intro res e' cPP ⟨h0', hSt', hInvPP, hqPP, hsPP, hbPP, hhPP⟩
    refine ⟨t', h0', hSt', ?_, fun {maxB} hSh hInv hBun hIkA _ hss hCt ⟨hEkA, hd1, hd2, hd3, hd4⟩ => ?_⟩
    · simp only [fcost_add_q, hqBS, hqRo, hqP6, hqPP, Nat.zero_add, Nat.add_zero]
      exact nadd_le [mOn] (Nat.le_trans hqFP (Nat.mul_le_mul_left 2 hSt.prinLen))
        (Nat.le_trans hqFPa (Nat.mul_le_mul_left 8 hSt.respLen)) (ea := 2 * nv 0) (eb := 8 * nv 0) (rhs := 10 * nv 0 + 0)
    · have hMaxB := hInv.maxBGe
      have h14M : 2 ^ 14 ≤ maxB := Nat.le_trans (Nat.le_of_ble_eq_true rfl) hMaxB
      have hSec : secrets.length ≤ maxB := secrets_len_le hd1 hd2 hd3 hd4 hss
      have hssB : ss.length ≤ maxB := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hss)
      obtain ⟨hsBS, hbBS, hhBS⟩ := hcBS hMaxB (Nat.le_trans hd1 h14M) (Nat.le_trans hd2 h14M)
        (Nat.le_trans hd3 h14M) (fun d4 hd => Nat.le_trans (hd4 d4 hd) h14M) hssB
      obtain ⟨hsFP, hbFP, hhFP⟩ := hcFP hSh hMaxB hBun.1 (fun x hx => (hInv.prinBytes x hx).2)
      have hTgt : (PartnerFields.ofInit sess0).bytesLe maxB := by
        refine ⟨hBun.1, hBun.2.1, fun pk hpk => ?_, hBun.2.2.2.2.1, hIkA, hEkA, hCt⟩
        simp only [PartnerFields.ofInit, sess0, mkInitSess0, Option.map_eq_some_iff] at hpk
        rcases hpk with ⟨⟨id, p⟩, hp, rfl⟩; exact hBun.2.2.2.1 (id, p) hp
      obtain ⟨hsFPa, hbFPa, hhFPa⟩ := hcFPa hSh hMaxB hTgt (fun r hr => PartnerFields.ofResp_bytesLe hInv hr)
      have hsFP' : cFP.steps ≤ mOn * (2 * primUnitStep cS maxB + 20) + 12 :=
        Nat.le_trans hsFP (Nat.add_le_add_right (Nat.mul_le_mul_right _ hSt.prinLen) 12)
      have hbFP' : cFP.bulk ≤ mOn * (2 * primUnitBulk cB maxB + maxB) :=
        Nat.le_trans hbFP (Nat.mul_le_mul_right _ hSt.prinLen)
      have hhFP' : cFP.heap ≤ mOn * (2 * primUnitHeap cH maxB + 20) + 12 :=
        Nat.le_trans hhFP (Nat.add_le_add_right (Nat.mul_le_mul_right _ hSt.prinLen) 12)
      have hsFPa' : cFPa.steps ≤ mOn * (8 * primUnitStep cS maxB + 95) + 12 :=
        Nat.le_trans hsFPa (Nat.add_le_add_right (Nat.mul_le_mul_right _ hSt.respLen) 12)
      have hbFPa' : cFPa.bulk ≤ mOn * (8 * primUnitBulk cB maxB + 7 * maxB) :=
        Nat.le_trans hbFPa (Nat.mul_le_mul_right _ hSt.respLen)
      have hhFPa' : cFPa.heap ≤ mOn * (8 * primUnitHeap cH maxB + 95) + 12 :=
        Nat.le_trans hhFPa (Nat.add_le_add_right (Nat.mul_le_mul_right _ hSt.respLen) 12)
      have hbRo' : cRo.bulk ≤ 4 * (vs.roTree.height + 1) * maxB :=
        Nat.le_trans hbRo (Nat.mul_le_mul_left _ hSec)
      refine ⟨hInvPP hInv (hall' hSec hInv.roAllKV) hBun hIkA hEkA hCt, ?_, ?_, ?_⟩
      · simp only [fcost_add_steps, List.length_cons, List.length_nil, Nat.zero_add]
        exact nle_trans [mOn, primUnitStep cS maxB, vs.roTree.height]
          (Nat.add_le_add hsBS (Nat.add_le_add_left (Nat.add_le_add hsRo (Nat.add_le_add_left
            (Nat.add_le_add (Nat.add_le_add_left hsFP' 4) (Nat.add_le_add hsP6 (Nat.add_le_add (Nat.add_le_add_left hsFPa' 4) hsPP))) 3)) 1))
          (e1 := 55 + (1 + ((200 * (nv 2 + 1) + 140) + (3 + ((4 + (nv 0 * (2 * nv 1 + 20) + 12)) + (25 + ((4 + (nv 0 * (8 * nv 1 + 95) + 12)) + 160)))))))
          (e2 := (10 * nv 0 + 0) * nv 1 + 200 * (nv 2 + 1) + 120 * nv 0 + 540)
      · simp only [fcost_add_bulk, hbP6, Nat.zero_add]
        exact nle_trans [mOn, primUnitBulk cB maxB, vs.roTree.height, maxB]
          (Nat.add_le_add hbBS (Nat.add_le_add hbRo' (Nat.add_le_add hbFP' (Nat.add_le_add hbFPa' hbPP))))
          (e1 := 20 * nv 3 + (4 * (nv 2 + 1) * nv 3 + (nv 0 * (2 * nv 1 + nv 3) + (nv 0 * (8 * nv 1 + 7 * nv 3) + 120))))
          (e2 := (10 * nv 0 + 0) * nv 1 + (4 * (nv 2 + 1) + 8 * nv 0 + 25) * nv 3 + 120)
      · simp only [fcost_add_heap, Nat.zero_add]
        exact nle_trans [mOn, primUnitHeap cH maxB, vs.roTree.height, maxB]
          (Nat.add_le_add hhBS (Nat.add_le_add hhRo (Nat.add_le_add hhFP' (Nat.add_le_add hhP6 (Nat.add_le_add hhFPa' hhPP)))))
          (e1 := 25 * nv 3 + ((140 * (nv 2 + 1) + 140) + ((nv 0 * (2 * nv 1 + 20) + 12) + (30 + ((nv 0 * (8 * nv 1 + 95) + 12) + 250)))))
          (e2 := (10 * nv 0 + 0) * nv 1 + 140 * (nv 2 + 1) + 120 * nv 0 + 25 * nv 3 + 540)
  rcases peerPrin? with _ | ⟨k, ⟨_, _, _, _, cor⟩⟩
  · refine evalOk_peel_regs (n := 7) hA5 rfl fun e6 hA6 =>
      hAfter e6 _ rfl (Nat.le_of_ble_eq_true rfl) rfl (Nat.le_of_ble_eq_true rfl)
        (mkReg hA6 0 rfl <| mkReg hA6 6 rfl <| mkReg hA6 8 rfl <| mkReg hA6 11 rfl <| mkReg hA6 14 rfl <|
          mkReg hA6 15 rfl <| mkReg hA6 20 rfl <| mkReg hA6 21 rfl <| mkReg hA6 23 rfl <| mkReg hA6 24 rfl <|
          mkReg hA6 25 rfl <| mkReg hA6 28 rfl <| .nil)
  · cases cor with
    | false =>
      refine evalOk_peel_regs (n := 7) hA5 rfl fun e6 hA6 =>
        hAfter e6 _ rfl (Nat.le_of_ble_eq_true rfl) rfl (Nat.le_of_ble_eq_true rfl)
          (mkReg hA6 0 rfl <| mkReg hA6 6 rfl <| mkReg hA6 8 rfl <| mkReg hA6 11 rfl <| mkReg hA6 14 rfl <|
            mkReg hA6 15 rfl <| mkReg hA6 20 rfl <| mkReg hA6 21 rfl <| mkReg hA6 23 rfl <| mkReg hA6 24 rfl <|
            mkReg hA6 25 rfl <| mkReg hA6 28 rfl <| .nil)
    | true =>
      refine evalOk_peel_regs (n := 7) hA5 rfl fun e6 hA6 =>
        hAfter e6 _ rfl (Nat.le_of_ble_eq_true rfl) rfl (Nat.le_of_ble_eq_true rfl)
          (mkReg hA6 0 rfl <| mkReg hA6 6 rfl <| mkReg hA6 8 rfl <| mkReg hA6 11 rfl <| mkReg hA6 14 rfl <|
            mkReg hA6 15 rfl <| mkReg hA6 20 rfl <| mkReg hA6 21 rfl <| mkReg hA6 23 rfl <| mkReg hA6 24 rfl <|
            mkReg hA6 25 rfl <| mkReg hA6 28 rfl <| .nil)

private theorem finInit_step_x25519 (hO : HandlesPrimOracle emitPrim oracleSem qCost)
    (hC : PrimCostBounded qCost cS cB cH) {p : FProg} (hInst : CryptoInstalled cryptoBaseId p)
    {S : Setup} {fuel k off : Nat} (hFuel : 1 ≤ fuel)
    (ctx : FinInitCtx S) {extra1 : Nat → Prop} {extra2 : Bytes → Nat → Prop}
    {dst v1 v2 : FVar} {sRest : FStmt} {env : FEnv} {m : RegMap} {sk pk : Bytes}
    (hA : EnvAgrees env m)
    (hv1 : rmGet m v1 = some (.bytes sk) := by rfl) (hv2 : rmGet m v2 = some (.bytes pk) := by rfl)
    (hIn : ∀ {maxB : Nat}, ShcrVMInv S ctx.mOn ctx.mOff maxB ctx.vs → bundleBytesLe maxB ctx.bundle →
      ctx.uEntry.ikAPk.length ≤ maxB → ctx.ekASk.length ≤ maxB →
      ctx.ss.length + 2 ^ 16 + 32 ≤ maxB → ctx.kemCt.length ≤ maxB → extra1 maxB →
      sk.length ≤ maxB ∧ pk.length ≤ maxB)
    (hEx : ∀ {dh : Bytes} {maxB : Nat}, dh.length ≤ 2 ^ 14 → extra1 maxB → extra2 dh maxB)
    {comp2 : Bytes → OracleComp (unifSpec + W) (KeyIndResponse × KeyIndShCrState S)}
    (hRest : ∀ dh : Bytes, ∀ e1, EnvAgrees e1 (rmSet m dst (.bytes dh)) →
      EvalOk oracleSem p fuel sRest e1 (comp2 dh) (FinInitPost emitPrim cS cB cH ctx k off (extra2 dh))) :
    EvalOk oracleSem p fuel (.seq (.call dst (cryptoBaseId + idPrimX25519) [v1, v2]) sRest) env
      (emitPrim (.x25519 sk pk) >>= comp2)
      (FinInitPost emitPrim cS cB cH ctx (k + 1) off extra1) := by
  refine ShcrEvalBase.EvalOk.seq_step (eval_call_x25519 hO hC hInst hFuel dst v1 v2 env sk pk (hA.get v1 hv1) (hA.get v2 hv2)) ?_
  intro dh e1 ca ⟨he1, hSup, hqa, hca⟩
  subst he1
  refine (hRest dh _ (hA.update dst (.bytes dh))).conseq rfl ?_
  intro res e' cb ⟨t', h0', hSt', hqb, hInvb⟩
  refine FinInitPost.mk t' h0' hSt' ?_ (fun {maxB} hSh hInv hBun hIkA hEkS hss hCt hEx1 => ?_)
  · simp only [fcost_add_q]; exact nadd_le [ctx.mOn, k] hqa hqb (ea := 1) (eb := 10 * nv 0 + nv 1) (rhs := 10 * nv 0 + (nv 1 + 1))
  · obtain ⟨hSk, hPk⟩ := hIn hInv hBun hIkA hEkS hss hCt hEx1
    obtain ⟨hsa, hba, hha⟩ := hca hInv.maxBGe hSk hPk
    obtain ⟨hInv', hsb, hbb, hhb⟩ := hInvb hSh hInv hBun hIkA hEkS hss hCt (hEx (shortAns_x25519_len (hSh (.x25519 sk pk) dh hSup)) hEx1)
    simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap]
    exact ⟨hInv',
      nadd_le [ctx.mOn, k, primUnitStep cS maxB, ctx.vs.roTree.height, off] hsa hsb
        (ea := nv 2) (eb := (10 * nv 0 + nv 1) * nv 2 + 200 * (nv 3 + 1) + 120 * nv 0 + nv 4)
        (rhs := (10 * nv 0 + (nv 1 + 1)) * nv 2 + 200 * (nv 3 + 1) + 120 * nv 0 + nv 4),
      nadd_le [ctx.mOn, k, primUnitBulk cB maxB, ctx.vs.roTree.height, maxB] hba hbb
        (ea := nv 2) (eb := (10 * nv 0 + nv 1) * nv 2 + (4 * (nv 3 + 1) + 8 * nv 0 + 25) * nv 4 + 120)
        (rhs := (10 * nv 0 + (nv 1 + 1)) * nv 2 + (4 * (nv 3 + 1) + 8 * nv 0 + 25) * nv 4 + 120),
      nadd_le [ctx.mOn, k, primUnitHeap cH maxB, ctx.vs.roTree.height, maxB, off] hha hhb
        (ea := nv 2) (eb := (10 * nv 0 + nv 1) * nv 2 + 140 * (nv 3 + 1) + 120 * nv 0 + 25 * nv 4 + nv 5)
        (rhs := (10 * nv 0 + (nv 1 + 1)) * nv 2 + 140 * (nv 3 + 1) + 120 * nv 0 + 25 * nv 4 + nv 5)⟩

theorem eval_finishInitiateFn (hO : HandlesPrimOracle emitPrim oracleSem qCost)
    (hC : PrimCostBounded qCost cS cB cH) {p : FProg}
    (hAvl : HasAvlFns p avlBaseId) (hInst : CryptoInstalled cryptoBaseId p)
    (hER : p[idEvalRo]? = some evalRoFn) (hFP : p[idFindHonestPrin]? = some findHonestPrinFn)
    (hSP : p[idSessionPartner]? = some sessionPartnerFn)
    (hFPa : p[idFindPartner]? = some findPartnerFn)
    {S : Setup} {mOn mOff fuel : Nat}
    (hFuel : mOn + 2 * Nat.log2 (mOff + mOn + 1) + 8 ≤ fuel)
    (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs)
    (sid : SessionId S) (hSidKind : match sid with | .sendOPK _ _ | .sendNoOPK _ _ => True | _ => False)
    (hSidFresh : ∀ s ∈ vs.hst.base.sessions, s.sid ≠ sid)
    (bundle : PreKeyBundleInput) (uIdx : Nat) (uEntry : PrincipalEntry)
    (ekASk ss kemCt : Bytes) :
    EvalOk oracleSem p fuel finishInitiateFn.body
      (mkCalleeEnv [shcrVMStateToFVal vs, sessionIdToFVal sid, preKeyBundleToFVal bundle,
        prinEntryToFVal uIdx uEntry, .bytes ekASk, .bytes ss, .bytes kemCt])
      (finishInitiateSpec emitPrim vs sid bundle uEntry ekASk ss kemCt)
      (fun res e' c =>
        ∃ t' : AvlTree,
          let vs' : ShcrVMState S := { vs with hst := res.2, roTree := t' }
          e' 0 = .tuple [shcrVMStateToFVal vs', keyIndRespToFVal res.1] ∧
          ShcrVMStructInv S (mOn + 1) mOff vs' ∧ c.q ≤ 10 * mOn + 5 ∧
          (∀ {maxB : Nat}, EmitShort emitPrim → ShcrVMInv S mOn mOff maxB vs →
            bundleBytesLe maxB bundle → uEntry.secIKA0.length ≤ maxB → uEntry.ikAPk.length ≤ maxB →
            ekASk.length ≤ maxB → ss.length + 2 ^ 16 + 32 ≤ maxB → kemCt.length ≤ maxB →
            ShcrVMInv S (mOn + 1) mOff maxB vs' ∧
            c.steps ≤ (10 * mOn + 5) * primUnitStep cS maxB + 200 * (vs.roTree.height + 1) + 120 * mOn + 600 ∧
            c.bulk ≤ (10 * mOn + 5) * primUnitBulk cB maxB + (4 * (vs.roTree.height + 1) + 8 * mOn + 25) * maxB + 120 ∧
            c.heap ≤ (10 * mOn + 5) * primUnitHeap cH maxB + 140 * (vs.roTree.height + 1) + 120 * mOn + 25 * maxB + 600)) := by
  let ctx : FinInitCtx S := ⟨mOn, mOff, vs, bundle, uEntry, ekASk, ss, kemCt⟩
  refine EvalOk.conseq (post := FinInitPost emitPrim cS cB cH ctx 5 600 (fun maxB => uEntry.secIKA0.length ≤ maxB)) ?_ rfl
    (fun _ _ _ ⟨t', h0', hSt', hq', hc'⟩ =>
      ⟨t', h0', hSt', hq', fun hSh hInv hBun hSec hIkA hEkS hss hCt => hc' hSh hInv hBun hIkA hEkS hss hCt hSec⟩)
  refine evalOk_peel_regs (n := 14) (s := finishInitiateFn.body) (envAgrees_mkCalleeEnv _) rfl ?_; intro e1 hA1
  dsimp only [finishInitiateSpec]
  have hFuel1 : 1 ≤ fuel := Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_trans (Nat.le_add_left 8 _) hFuel)
  have hFuelTail : mOn + 2 * Nat.log2 (mOff + mOn + 1) + 6 ≤ fuel :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) _) hFuel
  refine ShcrEvalBase.EvalOk.seq_step (eval_call_x25519Base hO hC hInst (fuel := fuel) hFuel1 15 4 e1 ekASk (hA1.get 4 rfl)) ?_
  intro ekAPk eEk cEk ⟨heEk, hSupEk, hqEk, hcEk⟩
  subst heEk
  have hA2 := hA1.update 15 (.bytes ekAPk)
  refine EvalOk.conseq (post := FinInitPost emitPrim cS cB cH ctx 4 560
      (fun maxB => uEntry.secIKA0.length ≤ maxB ∧ ekAPk.length ≤ maxB)) ?_ rfl
    (fun res e' cb ⟨t', h0', hSt', hqb, hInvb⟩ =>
      FinInitPost.mk t' h0' hSt'
        (by simp only [fcost_add_q, Nat.zero_add]; exact nadd_le [mOn] hqEk hqb (ea := 1) (eb := 10 * nv 0 + 4) (rhs := 10 * nv 0 + 5))
        (fun {maxB} hSh hInv hBun hIkA hEkS hss hCt hSec => ?_))
  · dsimp only [seqList]
    refine finInit_step_x25519 (k := 3) (off := 560) (v1 := 13) (v2 := 9)
      (extra1 := fun maxB => uEntry.secIKA0.length ≤ maxB ∧ ekAPk.length ≤ maxB)
      (extra2 := fun dh1 maxB => ekAPk.length ≤ maxB ∧ dh1.length ≤ 2 ^ 14)
      hO hC hInst hFuel1 ctx hA2 rfl rfl (fun _ hBun _ _ _ _ hEx => ⟨hEx.1, hBun.2.1⟩) (fun hDh hEx => ⟨hEx.2, hDh⟩) ?_
    intro dh1 _ hA3
    refine finInit_step_x25519 (k := 2) (off := 560) (v1 := 4) (v2 := 7)
      (extra1 := fun maxB => ekAPk.length ≤ maxB ∧ dh1.length ≤ 2 ^ 14)
      (extra2 := fun dh2 maxB => ekAPk.length ≤ maxB ∧ dh1.length ≤ 2 ^ 14 ∧ dh2.length ≤ 2 ^ 14)
      hO hC hInst hFuel1 ctx hA3 rfl rfl (fun _ hBun _ hEkS _ _ _ => ⟨hEkS, hBun.1⟩) (fun hDh hEx => ⟨hEx.1, hEx.2, hDh⟩) ?_
    intro dh2 _ hA4
    refine finInit_step_x25519 (k := 1) (off := 560) (v1 := 4) (v2 := 9)
      (extra1 := fun maxB => ekAPk.length ≤ maxB ∧ dh1.length ≤ 2 ^ 14 ∧ dh2.length ≤ 2 ^ 14)
      (extra2 := fun dh3 maxB => ekAPk.length ≤ maxB ∧ dh1.length ≤ 2 ^ 14 ∧ dh2.length ≤ 2 ^ 14 ∧ dh3.length ≤ 2 ^ 14)
      hO hC hInst hFuel1 ctx hA4 rfl rfl (fun _ hBun _ hEkS _ _ _ => ⟨hEkS, hBun.2.1⟩) (fun hDh hEx => ⟨hEx.1, hEx.2.1, hEx.2.2, hDh⟩) ?_
    intro dh3 _ hA5
    cases hOpk : bundle.opkB? with
    | none =>
      have hA5' := hA5.rebind 10 (optToFVal (fun p : UInt32 × Bytes => .tuple [.nat p.1.toNat, .bytes p.2]) none) (by rw [hA5.get 10 rfl, hOpk])
      refine evalOk_peel_regs (n := 4) (s := finInitDh4Stmt) hA5' rfl ?_; intro e6 hA6
      have hA6' := hA6.rebind 19 (optToFVal FVal.bytes (bundle.opkB?.map Prod.snd)) (by rw [hA6.get 19 rfl, hOpk]; rfl)
      have hA6'' := hA6'.rebind 20 (optToFVal (fun x : UInt32 => .nat x.toNat) (bundle.opkB?.map Prod.fst)) (by rw [hA6'.get 20 rfl, hOpk]; rfl)
      refine (eval_finInitTail hO hC hAvl hInst hER hFP hSP hFPa hFuelTail vs hSt sid hSidKind hSidFresh
        bundle uEntry ekASk ss kemCt ekAPk dh1 dh2 dh3 none e6
        (mkReg hA6'' 0 rfl <| mkReg hA6'' 1 rfl <| mkReg hA6'' 5 rfl <| mkReg hA6'' 6 rfl <| mkReg hA6'' 7 rfl <|
          mkReg hA6'' 8 rfl <| mkReg hA6'' 9 rfl <| mkReg hA6'' 11 rfl <| mkReg hA6'' 12 rfl <| mkReg hA6'' 14 rfl <|
          mkReg hA6'' 15 rfl <| mkReg hA6'' 16 rfl <| mkReg hA6'' 17 rfl <| mkReg hA6'' 18 rfl <| mkReg hA6'' 19 rfl <|
          mkReg hA6'' 20 rfl <| mkReg hA6'' 22 rfl <| .nil)).conseq
        (by simp [finInitTailComp, finInitPostRoComp, finInitPostPartnerComp, finInitFinishPure, pure_bind, mkInitHdr, mkInitSess0, hOpk])
        fun res e' c ⟨t', h0', hSt', hq', hc'⟩ =>
          ⟨t', h0', hSt', by simp only [fcost_add_q, Nat.zero_add]; exact Nat.le_trans hq' (Nat.le_succ _),
           fun {maxB} hSh hInv hBun hIkA hEkS hss hCt hEx => ?_⟩
      obtain ⟨hInv', hs', hb', hh'⟩ := hc' hSh hInv hBun hIkA hEkS hss hCt ⟨hEx.1, hEx.2.1, hEx.2.2.1, hEx.2.2.2, fun _ h => by cases h⟩
      simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, Nat.zero_add]
      exact ⟨hInv',
        nle_trans [mOn, primUnitStep cS maxB, vs.roTree.height] (Nat.add_le_add_left hs' 8)
          (e1 := 8 + ((10 * nv 0 + 0) * nv 1 + 200 * (nv 2 + 1) + 120 * nv 0 + 540))
          (e2 := (10 * nv 0 + 1) * nv 1 + 200 * (nv 2 + 1) + 120 * nv 0 + 560),
        nle_trans [mOn, primUnitBulk cB maxB, vs.roTree.height, maxB] hb'
          (e1 := (10 * nv 0 + 0) * nv 1 + (4 * (nv 2 + 1) + 8 * nv 0 + 25) * nv 3 + 120)
          (e2 := (10 * nv 0 + 1) * nv 1 + (4 * (nv 2 + 1) + 8 * nv 0 + 25) * nv 3 + 120),
        nle_trans [mOn, primUnitHeap cH maxB, vs.roTree.height, maxB] (Nat.add_le_add_left hh' 16)
          (e1 := 16 + ((10 * nv 0 + 0) * nv 1 + 140 * (nv 2 + 1) + 120 * nv 0 + 25 * nv 3 + 540))
          (e2 := (10 * nv 0 + 1) * nv 1 + 140 * (nv 2 + 1) + 120 * nv 0 + 25 * nv 3 + 560)⟩
    | some pair =>
      rcases pair with ⟨opkId, opkPk⟩
      have hA5' := hA5.rebind 10 (optToFVal (fun p : UInt32 × Bytes => .tuple [.nat p.1.toNat, .bytes p.2]) (some (opkId, opkPk))) (by rw [hA5.get 10 rfl, hOpk])
      refine evalOk_peel_regs (n := 3) (s := finInitDh4Stmt) hA5' rfl ?_; intro e6 hA6
      refine (ShcrEvalBase.EvalOk.seq_step (comp1 := some <$> emitPrim (.x25519 ekASk opkPk))
        (comp2 := fun dh4? => finInitTailComp emitPrim vs sid bundle uEntry ekASk ss kemCt ekAPk dh1 dh2 dh3 dh4?)
        (post1 := fun dh4? e8 c8 => ∃ dh4, dh4? = some dh4 ∧ dh4 ∈ support (emitPrim (.x25519 ekASk opkPk)) ∧
          EnvAgrees e8 [(0, shcrVMStateToFVal vs), (1, sessionIdToFVal sid), (5, .bytes ss),
            (6, .bytes kemCt), (7, .bytes bundle.ikB), (8, .nat bundle.spkId.toNat),
            (9, .bytes bundle.spkB), (11, .nat bundle.pqspkId.toNat), (12, .bytes bundle.pqspkB),
            (14, .bytes uEntry.ikAPk), (15, .bytes ekAPk), (16, .bytes dh1), (17, .bytes dh2),
            (18, .bytes dh3), (19, optToFVal FVal.bytes (bundle.opkB?.map Prod.snd)),
            (20, optToFVal (fun x : UInt32 => .nat x.toNat) (bundle.opkB?.map Prod.fst)),
            (22, optToFVal FVal.bytes (some dh4))] ∧
          c8.q ≤ 1 ∧ (∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → ekASk.length ≤ maxB → opkPk.length ≤ maxB →
            c8.steps ≤ primUnitStep cS maxB + 12 ∧ c8.bulk ≤ primUnitBulk cB maxB ∧ c8.heap ≤ primUnitHeap cH maxB + 12))
        ?_ ?_).conseq
        (by congr 1; funext dh4?; simp only [finInitTailComp, finInitPostRoComp, finInitPostPartnerComp, finInitFinishPure, mkInitHdr, mkInitSess0, hOpk])
        (fun _ _ _ h => h)
      · refine evalOk_ifTrue_false_regs hA6 rfl rfl ?_
        refine evalOk_peel_regs (n := 5) hA6 rfl ?_; intro e7 hA7
        refine (ShcrEvalBase.EvalOk.seq_step (comp2 := fun dh4 => pure (some dh4))
          (eval_call_x25519 hO hC hInst (fuel := fuel) hFuel1 26 4 25 e7 ekASk opkPk (hA7.get 4 rfl) (hA7.get 25 rfl))
          ?_).conseq (by exact (map_eq_pure_bind _ _).symm) (fun _ _ _ h => h)
        intro dh4 eD4 cD4 ⟨heD4, hSup4, hqD4, hcD4⟩
        subst heD4
        have hA8 := hA7.update 26 (.bytes dh4)
        refine evalOk_block_regs hA8 rfl rfl ?_; intro _ hA9
        have hA9' := (hA9.rebind 19 (optToFVal FVal.bytes (bundle.opkB?.map Prod.snd)) (by rw [hA9.get 19 rfl, hOpk]; rfl)).rebind
          20 (optToFVal (fun x : UInt32 => .nat x.toNat) (bundle.opkB?.map Prod.fst)) (by rw [hA9.get 20 rfl, hOpk]; rfl)
        refine ⟨dh4, rfl, hSup4,
          (mkReg hA9' 0 rfl <| mkReg hA9' 1 rfl <| mkReg hA9' 5 rfl <| mkReg hA9' 6 rfl <| mkReg hA9' 7 rfl <|
            mkReg hA9' 8 rfl <| mkReg hA9' 9 rfl <| mkReg hA9' 11 rfl <| mkReg hA9' 12 rfl <| mkReg hA9' 14 rfl <|
            mkReg hA9' 15 rfl <| mkReg hA9' 16 rfl <| mkReg hA9' 17 rfl <| mkReg hA9' 18 rfl <| mkReg hA9' 19 rfl <|
            mkReg hA9' 20 rfl <| mkReg hA9' 22 rfl <| .nil),
          by simpa only [fcost_add_q, Nat.zero_add, Nat.add_zero] using hqD4, fun hB hEkS hOpkB => ?_⟩
        obtain ⟨hs4, hb4, hh4⟩ := hcD4 hB hEkS hOpkB
        simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, Nat.zero_add, Nat.add_zero]
        exact ⟨nle_trans [primUnitStep cS _] (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hs4 1) 5) 1) (e1 := 1 + (5 + (nv 0 + 1))) (e2 := nv 0 + 12),
          hb4, nle_trans [primUnitHeap cH _] (Nat.add_le_add_left (Nat.add_le_add_right hh4 3) 6) (e1 := 6 + (nv 0 + 3)) (e2 := nv 0 + 12)⟩
      · intro dh4? e8 c8 ⟨dh4, hdh4, hSup4, hA8, hq8, hc8⟩
        subst hdh4
        refine (eval_finInitTail hO hC hAvl hInst hER hFP hSP hFPa hFuelTail vs hSt sid hSidKind hSidFresh
          bundle uEntry ekASk ss kemCt ekAPk dh1 dh2 dh3 (some dh4) e8 hA8).conseq rfl
          fun res e' cT ⟨t', h0', hSt', hqT, hcT⟩ =>
            ⟨t', h0', hSt', by simp only [fcost_add_q, Nat.zero_add]; exact nadd_le [mOn] hq8 hqT (ea := 1) (eb := 10 * nv 0 + 0) (rhs := 10 * nv 0 + 1),
             fun {maxB} hSh hInv hBun hIkA hEkS hss hCt hEx => ?_⟩
        obtain ⟨hs8, hb8, hh8⟩ := hc8 hInv.maxBGe hEkS (hBun.2.2.2.1 (opkId, opkPk) hOpk)
        obtain ⟨hInv', hsT, hbT, hhT⟩ := hcT hSh hInv hBun hIkA hEkS hss hCt
          ⟨hEx.1, hEx.2.1, hEx.2.2.1, hEx.2.2.2, fun d4 hd => by rcases Option.some.inj hd with rfl; exact shortAns_x25519_len (hSh (.x25519 ekASk opkPk) dh4 hSup4)⟩
        simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, Nat.zero_add]
        exact ⟨hInv',
          nle_trans [mOn, primUnitStep cS maxB, vs.roTree.height] (Nat.add_le_add_left (Nat.add_le_add hs8 hsT) 3)
            (e1 := 3 + ((nv 1 + 12) + ((10 * nv 0 + 0) * nv 1 + 200 * (nv 2 + 1) + 120 * nv 0 + 540)))
            (e2 := (10 * nv 0 + 1) * nv 1 + 200 * (nv 2 + 1) + 120 * nv 0 + 560),
          nadd_le [mOn, primUnitBulk cB maxB, vs.roTree.height, maxB] hb8 hbT
            (ea := nv 1) (eb := (10 * nv 0 + 0) * nv 1 + (4 * (nv 2 + 1) + 8 * nv 0 + 25) * nv 3 + 120)
            (rhs := (10 * nv 0 + 1) * nv 1 + (4 * (nv 2 + 1) + 8 * nv 0 + 25) * nv 3 + 120),
          nle_trans [mOn, primUnitHeap cH maxB, vs.roTree.height, maxB] (Nat.add_le_add_left (Nat.add_le_add hh8 hhT) 6)
            (e1 := 6 + ((nv 1 + 12) + ((10 * nv 0 + 0) * nv 1 + 140 * (nv 2 + 1) + 120 * nv 0 + 25 * nv 3 + 540)))
            (e2 := (10 * nv 0 + 1) * nv 1 + 140 * (nv 2 + 1) + 120 * nv 0 + 25 * nv 3 + 560)⟩
  · obtain ⟨hsEk, hbEk, hhEk⟩ := hcEk hInv.maxBGe hEkS
    have hEkLen : ekAPk.length ≤ maxB :=
      Nat.le_trans (shortAns_x25519Base_len (hSh (.x25519Base ekASk) ekAPk hSupEk)) (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hInv.maxBGe)
    obtain ⟨hInv', hsb, hbb, hhb⟩ := hInvb hSh hInv hBun hIkA hEkS hss hCt ⟨hSec, hEkLen⟩
    simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, Nat.zero_add]
    exact ⟨hInv',
      nle_trans [mOn, primUnitStep cS maxB, vs.roTree.height] (Nat.add_le_add_left (Nat.add_le_add hsEk hsb) 14)
        (e1 := 14 + (nv 1 + ((10 * nv 0 + 4) * nv 1 + 200 * (nv 2 + 1) + 120 * nv 0 + 560)))
        (e2 := (10 * nv 0 + 5) * nv 1 + 200 * (nv 2 + 1) + 120 * nv 0 + 600),
      nadd_le [mOn, primUnitBulk cB maxB, vs.roTree.height, maxB] hbEk hbb
        (ea := nv 1) (eb := (10 * nv 0 + 4) * nv 1 + (4 * (nv 2 + 1) + 8 * nv 0 + 25) * nv 3 + 120)
        (rhs := (10 * nv 0 + 5) * nv 1 + (4 * (nv 2 + 1) + 8 * nv 0 + 25) * nv 3 + 120),
      nadd_le [mOn, primUnitHeap cH maxB, vs.roTree.height, maxB] hhEk hhb
        (ea := nv 1) (eb := (10 * nv 0 + 4) * nv 1 + 140 * (nv 2 + 1) + 120 * nv 0 + 25 * nv 3 + 560)
        (rhs := (10 * nv 0 + 5) * nv 1 + 140 * (nv 2 + 1) + 120 * nv 0 + 25 * nv 3 + 600)⟩

end EvalOps

/-! ## 4. `simulateQ (primBaseImpl P)` Coupling for `finishInitiateSpec` -/

private theorem simulateQ_checkBundleProvenancePrim_det {S : Setup} (P : Primitives)
    (ps : List (Nat × PrincipalEntry)) (spks : List ((Nat × Nat) × SpkBundleEntry))
    (opks : List ((Nat × Nat × Nat) × OpkEntry)) (bundle : PreKeyBundleInput) :
    ∃ p : Bool × Bool × Bool,
      simulateQ (primBaseImpl P) (checkBundleProvenancePrim S ps spks opks bundle) = pure p := by
  have hFind : simulateQ (primBaseImpl P) (findHonestPrincipalPrim S ps bundle.ikB) =
      pure ((ps.take S.N_dh).find? fun e => P.pow8 bundle.ikB == P.pow8 e.2.ikAPk) :=
    ShcrKoskHelpers.simulateQ_findMPrim P _ _ (fun _ => by simp [simulateQ_primQ_pow8]) _
  dsimp only [checkBundleProvenancePrim]
  rw [simulateQ_bind, hFind, pure_bind]
  cases ((ps.take S.N_dh).find? fun e => P.pow8 bundle.ikB == P.pow8 e.2.ikAPk) with
  | none => exact ⟨(false, false, false), by simp⟩
  | some pair =>
    rcases pair with ⟨k, _⟩
    dsimp only
    have hSpk : simulateQ (primBaseImpl P) (SignalPqxdh.Security.anyMPrim
        (fun x : (Nat × Nat) × SpkBundleEntry => do
          let p1 ← primQ (.pow8 x.2.spkPk); let p2 ← primQ (.pow8 bundle.spkB); pure (x.1.1 == k && p1 == p2))
        (spks.take S.N_dh)) =
        pure ((spks.take S.N_dh).any fun x => x.1.1 == k && P.pow8 x.2.spkPk == P.pow8 bundle.spkB) :=
      ShcrKoskHelpers.simulateQ_anyMPrim P _ _ (fun _ => by simp [simulateQ_primQ_pow8]) _
    cases hOpk : bundle.opkB? with
    | none =>
      dsimp only
      simp only [simulateQ_bind, hSpk, pure_bind, simulateQ_pure]
      exact ⟨_, rfl⟩
    | some pair =>
      dsimp only
      have hO : simulateQ (primBaseImpl P) (SignalPqxdh.Security.anyMPrim
          (fun x : (Nat × Nat × Nat) × OpkEntry => do
            let p1 ← primQ (.pow8 x.2.opkPk); let p2 ← primQ (.pow8 pair.2); pure (x.1.1 == k && p1 == p2))
          (opks.take S.N_dh)) =
          pure ((opks.take S.N_dh).any fun x => x.1.1 == k && P.pow8 x.2.opkPk == P.pow8 pair.2) :=
        ShcrKoskHelpers.simulateQ_anyMPrim P _ _ (fun _ => by simp [simulateQ_primQ_pow8]) _
      simp only [simulateQ_bind, hSpk, hO, pure_bind, simulateQ_pure]
      exact ⟨_, rfl⟩

theorem evalDistEq_finishInitiateSpec {S : Setup} (P : Primitives) {mOn mOff : Nat}
    (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs)
    (hst : KeyIndShCrState S) (hEq : vs.hst = stripProvHst hst)
    (sid : SessionId S) (bundle : PreKeyBundleInput) (uEntry : PrincipalEntry)
    (ekASk ss kemCt : Bytes) :
    EvalDistEq
      (simulateQ (primBaseImpl P) (finishInitiateSpec primQueryOp vs sid bundle uEntry ekASk ss kemCt))
      (Prod.map id stripProvHst <$> simulateQ (primBaseImpl P)
        (finishKeyIndBasePrim S sid bundle uEntry ekASk ss kemCt hst.base >>= fun out =>
          pure (applyShCrFinish sid bundle.pqspkB ss kemCt hst out))) := by
  rcases vs with ⟨hstV, roT, cPk, p?, cSs, cCt⟩
  dsimp only at hEq; subst hEq
  have hPrinLen : hst.base.principals.length ≤ S.N_dh := hSt.prin_len_le_N_dh
  have hRespLen : hst.base.respSessions.length ≤ S.N_sess_tot := hSt.resp_len_le_N_sess_tot
  rcases simulateQ_checkBundleProvenancePrim_det (S := S) P hst.base.principals hst.base.spkBundles
    hst.base.opkEntries bundle with ⟨⟨spkH, opkH, pqspkH⟩, hProv⟩
  have hPeer : simulateQ (primBaseImpl P) (findHonestPrincipalPrim S hst.base.principals bundle.ikB) =
      pure (hst.base.principals.find? fun e => P.pow8 bundle.ikB == P.pow8 e.2.ikAPk) := by
    rw [← simulateQ_findHonestPrincipalPrim P S hst.base.principals bundle.ikB hPrinLen,
      simulateQ_findHonestPrinSpec]
  have hHon : simulateQ (primBaseImpl P) (isHonestUncorruptedPeerPrim S hst.base.principals bundle.ikB) =
      pure ((hst.base.principals.find? fun e => P.pow8 bundle.ikB == P.pow8 e.2.ikAPk).bind
        fun (k, e) => if !e.corrupted then some k else none) := by
    simp only [isHonestUncorruptedPeerPrim, simulateQ_bind, hPeer, pure_bind]
    cases hst.base.principals.find? (fun e => P.pow8 bundle.ikB == P.pow8 e.2.ikAPk) <;> simp
  dsimp only [finishInitiateSpec, finishKeyIndBasePrim, stripProvHst]
  cases hOpk : bundle.opkB? <;> (
    simp only [simulateQ_bind, simulateQ_pure, simulateQ_map,
      simulateQ_primQueryOp_x25519Base, simulateQ_primQueryOp_x25519,
      simulateQ_primQ_x25519Base, simulateQ_primQ_x25519,
      pure_bind, bind_assoc, map_bind, map_pure, Option.map_none, Option.map_some, Option.getD_some]
    refine EvalDistEq.bind (evalDistEq_evalRoSpec P hst.base.roCache _) (fun ro => ?_)
    simp only [simulateQ_findHonestPrinSpec, hHon, hProv, pure_bind]
    let peerPrin? := hst.base.principals.find? fun e => P.pow8 bundle.ikB == P.pow8 e.2.ikAPk
    let s1 := mkInitSess0 sid bundle uEntry ekASk (P.x25519Base ekASk) kemCt ro.1 peerPrin?
    let s2 : KeyIndInitiatorEntry S := { s1 with spkHonest := spkH, opkHonest := opkH, pqspkHonest := pqspkH }
    have hPtnr : simulateQ (primBaseImpl P) (findPartnerSpec primQueryOp PartnerFields.ofResp hst.base.respSessions (.ofInit s1)) =
        simulateQ (primBaseImpl P) (findMPrim (fun r => keyIndPartnerPrim s2 r) (hst.base.respSessions.take S.N_sess_tot)) := by
      have hPf : PartnerFields.ofInit s1 = PartnerFields.ofInit s2 := rfl
      rw [hPf, simulateQ_findPartnerSpec_resp P hst.base.respSessions s2 hRespLen]
    dsimp only [s1, s2, peerPrin?, mkInitSess0, mkInitHdr] at hPtnr
    simp only [hOpk, Option.map_none, Option.map_some] at hPtnr
    refine EvalDistEq.bind (by rw [hPtnr]) (fun found => ?_)
    cases found with
    | some r =>
      simp only [simulateQ_bind, simulateQ_pure, hPeer, pure_bind, Prod.map, id,
        applyShCrFinish, stripProvHst, stripProv, List.map_cons]
      rfl
    | none =>
      simp only [simulateQ_bind, simulateQ_pure, simulateQ_primBaseImpl_embedUnif, hPeer,
        pure_bind, bind_assoc]
      refine EvalDistEq.bind (evalDistEq_simulateQ_sampleDRKey96VM P) (fun dk => ?_)
      simp only [Prod.map, id, applyShCrFinish, stripProvHst, stripProv, List.map_cons]
      rfl)

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrInitEval
