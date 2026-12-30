/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigPatchEval -- proof-setup: allow-public-import
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers

/-!
# Thin Call Wrappers Over `sigFProg`

Provides thin `.call` evaluation wrappers over `sigFProg` for all primitive, signing-oracle,
encoding, KOSK, partner-search, DDH-position, and online-patch callees used by the `Sig` handlers.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigCallWrapEval

public section

open _root_.SignalPqxdh (Bytes DRKey OpkEntry PreKeyBundleInput PrimQuery PrincipalEntry
  QueryBudget Setup SigQuery DdhQuery SpkBundleEntry encodeEC encodeKEM primSpec)
open _root_.SignalPqxdh.Security.FgGapDh (FgPatchEntry FgPoS)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FCost FEnv FProg FStmt FVar FVal
  OracleHandler evalFStmt)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (AvlTree)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (bytesPairToFVal drKeyToFVal encodeTagKeyCost
  eval_encodeECFn eval_encodeKEMFn idCheckBundleSigs idEncodeEC idEncodeKEM idPrimKemDecaps
  idPrimKemEncaps idPrimSigSign idPrimSigVerify idPrimX25519Base idSampleKemKeyGen optToFVal
  primAnsCap primAnsToFVal primQueryArgs primQueryCap primQueryTag)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (DdhCostBounded
  HandlesSigDdhOracle SigCostBounded eval_primSigDdhFn_ok eval_sigSignOracle_ok primSigDdhFnOf
  primSigDdhInstalled_primFn primSigDdhOverhead sigAnsCap sigQueryCap)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (cryptoBaseId idFindHonestPrin
  idFindPartner idIsAdvReg idKoskBundleOk preKeyBundleToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk PrimCostBounded
  bundleBytesLe opkEntryToFVal primCapBound prinEntryToFVal spkEntryToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers (evalFStmt_call_pure)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (EmitShort
  checkBundleSigsSpec findHonestPrinSpec isAdvRegSpec koskBundleOkSpec primCapBound_le_64
  primCap_kemDecaps_le primCap_kemEncaps_le primCap_sigSign_le primCap_sigVerify_le
  primCap_x25519Base_le primUnitBulk primUnitHeap primUnitStep sampleKemKeyGenSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers (HasPartnerFields
  PartnerFields findPartnerSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigProg (idSigComputePos
  idSigFgPatchOnline idSigMkSecretPos idSigSign sigFProg sigFProg_primSigDdhInstalled)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigEvalBase (SigShadowInv
  eval_checkBundleSigs_sigDdh eval_findHonestPrin_sigDdh eval_findPartner_sigDdh
  eval_isAdvReg_sigDdh eval_koskBundleOk_sigDdh eval_sampleKemKeyGen_sigDdh fgPatchEntryBytesLe
  fgPatchEntryToFVal fgPoSBytesLe fgPoSToFVal fgSessEntryToFVal linLe_sound ls lv
  nat_le_ble sigFProg_get_computePos sigFProg_get_fgPatchOnline sigFProg_get_findHonestPrin
  sigFProg_get_findPartner sigFProg_get_isAdvReg sigFProg_get_koskBundleOk sigFProg_get_mkSecretPos)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigListEval (fcost_add_bulk_eq
  fcost_add_heap_eq fcost_add_q_eq fcost_add_steps_eq)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigDdhMatchEval (ddhUnitBulk ddhUnitHeap
  ddhUnitStep eval_sigComputePosFn eval_sigMkSecretPosFn fgMatchBulkCap sigComputePosSpec
  sigFProg_get_checkBundleSigs sigFProg_get_encodeEC sigFProg_get_encodeKEM
  sigFProg_get_sampleKemKeyGen sigFProg_get_sigSign sigMkSecretPosSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigPatchEval (eval_sigFgPatchOnlineFn
  sigFgPatchOnlineSpec)

/-! ## 1. Arithmetic & Cost Helpers (Zero `omega`) -/

theorem primUnitStep_mono {c1 c2 maxB : Nat} (h : c1 ≤ c2) :
    primUnitStep c1 maxB ≤ primUnitStep c2 maxB :=
  Nat.add_le_add_right (Nat.mul_le_mul_right maxB (Nat.mul_le_mul_left 64 h)) 64

theorem primUnitHeap_mono {c1 c2 maxB : Nat} (h : c1 ≤ c2) :
    primUnitHeap c1 maxB ≤ primUnitHeap c2 maxB :=
  Nat.add_le_add_right (Nat.mul_le_mul_right maxB (Nat.mul_le_mul_left 64 h)) 64

private theorem mul_cap_le {c cap maxB : Nat} (h : cap ≤ 64 * maxB) : c * cap ≤ 64 * c * maxB :=
  Nat.le_trans (Nat.mul_le_mul_left c h) (by rw [Nat.mul_left_comm, Nat.mul_assoc])

private theorem call_step_le {n c k1 k2 X : Nat} (h : c ≤ X + k1) (hk : Nat.ble (n + k1) k2 = true) :
    n + c ≤ X + k2 :=
  Nat.le_trans (Nat.add_le_add_left h n) (by rw [Nat.add_left_comm]; exact Nat.add_le_add_left (nat_le_ble hk) X)

private theorem prim_step_le_unit {cS maxB k1 k2 cap : Nat} (hB : 2 ^ 17 ≤ maxB)
    (hCap : cap ≤ primCapBound maxB) (hK : k1 + k2 ≤ 64) :
    k1 + (k2 + cS * cap) ≤ primUnitStep cS maxB := by
  have h1 := mul_cap_le (c := cS) (Nat.le_trans hCap (primCapBound_le_64 hB))
  rw [show k1 + (k2 + cS * cap) = cS * cap + (k1 + k2) by simp only [Nat.add_assoc, Nat.add_comm]]
  exact Nat.add_le_add h1 hK

private theorem sigSignCap_le_64 {msg : Bytes} {maxB : Nat} (hB : 2 ^ 17 ≤ maxB)
    (hMsg : msg.length ≤ maxB + 1) :
    sigQueryCap (.sign msg) + sigAnsCap (.sign msg) + 1 ≤ 64 * maxB := by
  dsimp only [sigQueryCap, sigAnsCap]
  have h1 := linLe_sound [msg.length] (ls 9 0 + 3 + (ls 9 0 + 3 + 131072) + 1) (ls 18 0 + 131079) rfl
  have h2 : 18 * msg.length + 131079 ≤ 18 * maxB + (18 + 131079) := by
    rw [← Nat.add_assoc, ← Nat.mul_succ]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 18 hMsg) _
  have h3 : 18 + 131079 ≤ 2 * maxB := Nat.le_trans (nat_le_ble rfl) (Nat.mul_le_mul_left 2 hB)
  exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans (Nat.add_le_add_left h3 _)
    (linLe_sound [maxB] (ls 18 0 + ls 2 0) (ls 64 0) rfl)))

/-! ## 2. Thin Call Wrappers Over `sigFProg` -/

section CallWrappers

variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
  {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
  {oracleSem : OracleHandler W}
  {qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
  {qCostSig : (q : SigQuery) → Bytes → Nat → Nat → FCost}
  {qCostDdh : (q : DdhQuery) → Bool → Nat → Nat → FCost}
  {cS cB cH : Nat}

private theorem eval_call_prim_sig
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH)
    (tO : Nat) (S : Setup) (b : QueryBudget) {fuel : Nat}
    (dst : FVar) (args : List FVar) (env : FEnv) (q : PrimQuery) (fnId : Nat)
    (hId : fnId = cryptoBaseId + primQueryTag q)
    (hArity : args.length = (primSigDdhFnOf q).arity)
    (hArgs : args.map env = primQueryArgs q)
    (hArgsLen : args.length ≤ 3)
    (hOver : (primSigDdhOverhead q).steps ≤ 22 ∧ (primSigDdhOverhead q).heap ≤ 36) :
    EvalOk oracleSem (sigFProg tO S b) (fuel + 1) (.call dst fnId args) env (emitPrim q)
      (fun a e' c => e' = Function.update env dst (primAnsToFVal q a) ∧
        a ∈ support (emitPrim q) ∧ c.q ≤ 1 ∧
        ∀ {maxB : Nat}, 2 ^ 17 ≤ maxB →
          primQueryCap q + primAnsCap q + 1 ≤ primCapBound maxB →
          c.steps ≤ primUnitStep cS maxB ∧ c.bulk ≤ primUnitBulk cB maxB ∧
          c.heap ≤ primUnitHeap cH maxB) := by
  have hfn : (sigFProg tO S b)[fnId]? = some (primSigDdhFnOf q) := by
    rw [hId]; exact primSigDdhInstalled_primFn (sigFProg_primSigDdhInstalled tO S b) q
  refine EvalOk.call hfn hArity ?_
  rw [hArgs]
  refine (eval_primSigDdhFn_ok hO hC (sigFProg tO S b) fuel q).conseq rfl
    fun a e0 c ⟨he0, ha, hq, hS, hB0, hH⟩ =>
      ⟨by rw [he0], ha, by simpa only [fcost_add_q_eq, Nat.zero_add] using hq, fun {maxB} hMax hCap => by
        simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq, Nat.zero_add]
        have hCap64 := Nat.le_trans hCap (primCapBound_le_64 hMax)
        exact ⟨Nat.le_trans (Nat.add_le_add_left hS _) (prim_step_le_unit hMax hCap
            (Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right hArgsLen 2) hOver.1) (nat_le_ble rfl))),
          Nat.le_trans hB0 (Nat.le_trans (mul_cap_le hCap64) (Nat.le_add_right _ 64)),
          Nat.le_trans hH (by rw [Nat.add_comm]; exact Nat.add_le_add (mul_cap_le hCap64) (Nat.le_trans hOver.2 (nat_le_ble rfl)))⟩⟩

theorem eval_call_x25519Base_sig
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH)
    (tO : Nat) (S : Setup) (b : QueryBudget) {fuel : Nat}
    (dst arg : FVar) (env : FEnv) (sk : Bytes) (hArg : env arg = .bytes sk) :
    EvalOk oracleSem (sigFProg tO S b) (fuel + 1)
      (.call dst (cryptoBaseId + idPrimX25519Base) [arg]) env (emitPrim (.x25519Base sk))
      (fun pk e' c => e' = Function.update env dst (.bytes pk) ∧
        pk ∈ support (emitPrim (.x25519Base sk)) ∧ c.q ≤ 1 ∧
        ∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → sk.length ≤ maxB →
          c.steps ≤ primUnitStep cS maxB ∧ c.bulk ≤ primUnitBulk cB maxB ∧
          c.heap ≤ primUnitHeap cH maxB) := by
  have h := eval_call_prim_sig hO hC tO S b (fuel := fuel) dst [arg] env (.x25519Base sk)
    (cryptoBaseId + idPrimX25519Base) rfl rfl (by simp [primQueryArgs, hArg])
    (nat_le_ble rfl) ⟨nat_le_ble rfl, nat_le_ble rfl⟩
  exact h.conseq rfl fun pk e' c ⟨he', hMem, hq, hCost⟩ =>
    ⟨he', hMem, hq, fun hMax hSk => hCost hMax (primCap_x25519Base_le hSk)⟩

theorem eval_call_sigVerify_sig
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH)
    (tO : Nat) (S : Setup) (b : QueryBudget) {fuel : Nat}
    (dst v1 v2 v3 : FVar) (env : FEnv) (pk msg sig : Bytes)
    (h1 : env v1 = .bytes pk) (h2 : env v2 = .bytes msg) (h3 : env v3 = .bytes sig) :
    EvalOk oracleSem (sigFProg tO S b) (fuel + 1)
      (.call dst (cryptoBaseId + idPrimSigVerify) [v1, v2, v3]) env
      (emitPrim (.sigVerify pk msg sig))
      (fun ok e' c => e' = Function.update env dst (.bool ok) ∧
        ok ∈ support (emitPrim (.sigVerify pk msg sig)) ∧ c.q ≤ 1 ∧
        ∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → pk.length ≤ maxB → msg.length ≤ maxB + 1 →
          sig.length ≤ maxB →
          c.steps ≤ primUnitStep cS maxB ∧ c.bulk ≤ primUnitBulk cB maxB ∧
          c.heap ≤ primUnitHeap cH maxB) := by
  have h := eval_call_prim_sig hO hC tO S b (fuel := fuel) dst [v1, v2, v3] env
    (.sigVerify pk msg sig) (cryptoBaseId + idPrimSigVerify) rfl rfl
    (by simp [primQueryArgs, h1, h2, h3]) (nat_le_ble rfl) ⟨nat_le_ble rfl, nat_le_ble rfl⟩
  exact h.conseq rfl fun ok e' c ⟨he', hMem, hq, hCost⟩ =>
    ⟨he', hMem, hq, fun hMax hPk hMsg hSig =>
      hCost hMax (primCap_sigVerify_le hMax hPk hMsg hSig)⟩

theorem eval_call_primSigSign_sig
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH)
    (tO : Nat) (S : Setup) (b : QueryBudget) {fuel : Nat}
    (dst v1 v2 v3 : FVar) (env : FEnv) (sk msg rnd : Bytes)
    (h1 : env v1 = .bytes sk) (h2 : env v2 = .bytes msg) (h3 : env v3 = .bytes rnd) :
    EvalOk oracleSem (sigFProg tO S b) (fuel + 1)
      (.call dst (cryptoBaseId + idPrimSigSign) [v1, v2, v3]) env
      (emitPrim (.sigSign sk msg rnd))
      (fun sig e' c => e' = Function.update env dst (.bytes sig) ∧
        sig ∈ support (emitPrim (.sigSign sk msg rnd)) ∧ c.q ≤ 1 ∧
        ∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → sk.length ≤ maxB → msg.length ≤ maxB + 1 →
          rnd.length ≤ maxB →
          c.steps ≤ primUnitStep cS maxB ∧ c.bulk ≤ primUnitBulk cB maxB ∧
          c.heap ≤ primUnitHeap cH maxB) := by
  have h := eval_call_prim_sig hO hC tO S b (fuel := fuel) dst [v1, v2, v3] env
    (.sigSign sk msg rnd) (cryptoBaseId + idPrimSigSign) rfl rfl
    (by simp [primQueryArgs, h1, h2, h3]) (nat_le_ble rfl) ⟨nat_le_ble rfl, nat_le_ble rfl⟩
  exact h.conseq rfl fun sig e' c ⟨he', hMem, hq, hCost⟩ =>
    ⟨he', hMem, hq, fun hMax hSk hMsg hRnd =>
      hCost hMax (primCap_sigSign_le hMax hSk hMsg hRnd)⟩

theorem eval_call_sigSign_sig
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hSig : SigCostBounded qCostSig cS cB cH)
    (tO : Nat) (S : Setup) (b : QueryBudget) {fuel : Nat}
    (dst arg : FVar) (env : FEnv) (msg : Bytes) (hArg : env arg = .bytes msg) :
    EvalOk oracleSem (sigFProg tO S b) (fuel + 1)
      (.call dst idSigSign [arg]) env (emitSig (.sign msg))
      (fun sig e' c => e' = Function.update env dst (.bytes sig) ∧
        sig ∈ support (emitSig (.sign msg)) ∧ c.q ≤ 1 ∧
        ∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → msg.length ≤ maxB + 1 →
          c.steps ≤ primUnitStep cS maxB ∧ c.bulk ≤ primUnitBulk cB maxB ∧
          c.heap ≤ primUnitHeap cH maxB) := by
  refine EvalOk.call (sigFProg_get_sigSign tO S b) rfl ?_
  simp only [List.map, hArg]
  refine (eval_sigSignOracle_ok hO hSig (sigFProg tO S b) fuel msg).conseq rfl
    fun sig e0 c ⟨he0, hMem, hq, hS, hB0, hH⟩ =>
      ⟨by rw [he0], hMem, by simpa only [fcost_add_q_eq, Nat.zero_add] using hq, fun {maxB} hMax hMsg => by
        simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq, Nat.zero_add, List.length_cons, List.length_nil]
        have hCap := sigSignCap_le_64 hMax hMsg
        exact ⟨Nat.le_trans (Nat.add_le_add_left hS 3) (Nat.le_trans (linLe_sound [cS * _] (3 + (12 + lv 0)) (lv 0 + 15) rfl) (Nat.add_le_add (mul_cap_le hCap) (nat_le_ble rfl))),
          Nat.le_trans hB0 (Nat.le_trans (mul_cap_le hCap) (Nat.le_add_right _ 64)),
          Nat.le_trans hH (by rw [Nat.add_comm]; exact Nat.add_le_add (mul_cap_le hCap) (nat_le_ble rfl))⟩⟩

theorem eval_call_kemEncaps_sig
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH)
    (tO : Nat) (S : Setup) (b : QueryBudget) {fuel : Nat}
    (dst v1 v2 : FVar) (env : FEnv) (pk coins : Bytes)
    (h1 : env v1 = .bytes pk) (h2 : env v2 = .bytes coins) :
    EvalOk oracleSem (sigFProg tO S b) (fuel + 1)
      (.call dst (cryptoBaseId + idPrimKemEncaps) [v1, v2]) env (emitPrim (.kemEncaps pk coins))
      (fun res e' c => e' = Function.update env dst (optToFVal bytesPairToFVal res) ∧
        res ∈ support (emitPrim (.kemEncaps pk coins)) ∧ c.q ≤ 1 ∧
        ∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → pk.length ≤ maxB → coins.length ≤ maxB →
          c.steps ≤ primUnitStep cS maxB ∧ c.bulk ≤ primUnitBulk cB maxB ∧
          c.heap ≤ primUnitHeap cH maxB) := by
  have h := eval_call_prim_sig hO hC tO S b (fuel := fuel) dst [v1, v2] env
    (.kemEncaps pk coins) (cryptoBaseId + idPrimKemEncaps) rfl rfl
    (by simp [primQueryArgs, h1, h2]) (nat_le_ble rfl) ⟨nat_le_ble rfl, nat_le_ble rfl⟩
  exact h.conseq rfl fun res e' c ⟨he', hMem, hq, hCost⟩ =>
    ⟨by simpa [primAnsToFVal] using he', hMem, hq, fun hMax hPk hCoins =>
      hCost hMax (primCap_kemEncaps_le hPk hCoins)⟩

theorem eval_call_kemDecaps_sig
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH)
    (tO : Nat) (S : Setup) (b : QueryBudget) {fuel : Nat}
    (dst v1 v2 : FVar) (env : FEnv) (sk ct : Bytes)
    (h1 : env v1 = .bytes sk) (h2 : env v2 = .bytes ct) :
    EvalOk oracleSem (sigFProg tO S b) (fuel + 1)
      (.call dst (cryptoBaseId + idPrimKemDecaps) [v1, v2]) env (emitPrim (.kemDecaps sk ct))
      (fun res e' c => e' = Function.update env dst (optToFVal FVal.bytes res) ∧
        res ∈ support (emitPrim (.kemDecaps sk ct)) ∧ c.q ≤ 1 ∧
        ∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → sk.length ≤ maxB → ct.length ≤ maxB →
          c.steps ≤ primUnitStep cS maxB ∧ c.bulk ≤ primUnitBulk cB maxB ∧
          c.heap ≤ primUnitHeap cH maxB) := by
  have h := eval_call_prim_sig hO hC tO S b (fuel := fuel) dst [v1, v2] env
    (.kemDecaps sk ct) (cryptoBaseId + idPrimKemDecaps) rfl rfl
    (by simp [primQueryArgs, h1, h2]) (nat_le_ble rfl) ⟨nat_le_ble rfl, nat_le_ble rfl⟩
  exact h.conseq rfl fun res e' c ⟨he', hMem, hq, hCost⟩ =>
    ⟨by simpa [primAnsToFVal] using he', hMem, hq, fun hMax hSk hCt =>
      hCost hMax (primCap_kemDecaps_le hSk hCt)⟩

theorem eval_call_encodeEC_sig (tO : Nat) (S : Setup) (b : QueryBudget) {fuel : Nat}
    (dst arg : FVar) (env : FEnv) (pk : Bytes) (hArg : env arg = .bytes pk) :
    evalFStmt oracleSem (sigFProg tO S b) (fuel + 1)
      (.call dst (cryptoBaseId + idEncodeEC) [arg]) env =
    pure (some (Function.update env dst (.bytes (encodeEC pk)),
      { steps := 6, bulk := pk.length + 1, q := 0, heap := pk.length + 6 })) := by
  obtain ⟨e0, he0, hB⟩ := eval_encodeECFn oracleSem (sigFProg tO S b) fuel pk
  have hCall := evalFStmt_call_pure (sigFProg_get_encodeEC tO S b) (args := [arg]) (env := env)
    (dst := dst) rfl (by simp only [List.map, hArg]; exact hB)
  have hCost : ({ steps := [arg].length + 2 } : FCost) + encodeTagKeyCost pk.length =
      { steps := 6, bulk := pk.length + 1, q := 0, heap := pk.length + 6 } := by
    show FCost.mk (([arg].length + 2) + 3) (0 + (pk.length + 1)) (0 + 0) (0 + (pk.length + 6)) = _
    simp only [Nat.zero_add]; rfl
  simpa only [he0, hCost] using hCall

theorem eval_call_encodeKEM_sig (tO : Nat) (S : Setup) (b : QueryBudget) {fuel : Nat}
    (dst arg : FVar) (env : FEnv) (pk : Bytes) (hArg : env arg = .bytes pk) :
    evalFStmt oracleSem (sigFProg tO S b) (fuel + 1)
      (.call dst (cryptoBaseId + idEncodeKEM) [arg]) env =
    pure (some (Function.update env dst (.bytes (encodeKEM pk)),
      { steps := 6, bulk := pk.length + 1, q := 0, heap := pk.length + 6 })) := by
  obtain ⟨e0, he0, hB⟩ := eval_encodeKEMFn oracleSem (sigFProg tO S b) fuel pk
  have hCall := evalFStmt_call_pure (sigFProg_get_encodeKEM tO S b) (args := [arg]) (env := env)
    (dst := dst) rfl (by simp only [List.map, hArg]; exact hB)
  have hCost : ({ steps := [arg].length + 2 } : FCost) + encodeTagKeyCost pk.length =
      { steps := 6, bulk := pk.length + 1, q := 0, heap := pk.length + 6 } := by
    show FCost.mk (([arg].length + 2) + 3) (0 + (pk.length + 1)) (0 + 0) (0 + (pk.length + 6)) = _
    simp only [Nat.zero_add]; rfl
  simpa only [he0, hCost] using hCall

theorem eval_call_sampleKemKeyGen_sig
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH)
    (tO : Nat) (S : Setup) (b : QueryBudget) {fuel : Nat} (hFuel : 1 ≤ fuel)
    (dst : FVar) (env : FEnv) :
    EvalOk oracleSem (sigFProg tO S b) (fuel + 1)
      (.call dst (cryptoBaseId + idSampleKemKeyGen) []) env (sampleKemKeyGenSpec emitPrim)
      (fun kp e' c => e' = Function.update env dst (bytesPairToFVal kp) ∧ c.q ≤ 1 ∧
        ∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          kp.1.length ≤ 2 ^ 14 ∧ kp.2.length ≤ 2 ^ 14 ∧
          c.steps ≤ primUnitStep (cS + 2) maxB + 66 ∧
          c.bulk ≤ primUnitBulk cB maxB ∧
          c.heap ≤ primUnitHeap (cH + 3) maxB + 64) := by
  refine EvalOk.call (sigFProg_get_sampleKemKeyGen tO S b) rfl ?_
  refine (eval_sampleKemKeyGen_sigDdh hO hC tO S b hFuel).conseq rfl
    fun kp e0 c ⟨he0, hq, hCost⟩ => ⟨by rw [he0], by simpa only [fcost_add_q_eq, Nat.zero_add] using hq,
      fun hShort hMax => let ⟨h1, h2, hS, hB0, hH⟩ := hCost hShort hMax
        ⟨h1, h2, call_step_le hS rfl, by simpa only [fcost_add_bulk_eq, Nat.zero_add] using hB0,
          by simpa only [fcost_add_heap_eq, Nat.zero_add] using hH⟩⟩

theorem eval_call_checkBundleSigs_sig
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH)
    (tO : Nat) (S : Setup) (b : QueryBudget) {fuel : Nat} (hFuel : 1 ≤ fuel)
    (dst v1 v2 v3 v4 v5 : FVar) (env : FEnv)
    (sigPkB spkB spkSig pqspkB pqspkSig : Bytes)
    (h1 : env v1 = .bytes sigPkB) (h2 : env v2 = .bytes spkB) (h3 : env v3 = .bytes spkSig)
    (h4 : env v4 = .bytes pqspkB) (h5 : env v5 = .bytes pqspkSig) :
    EvalOk oracleSem (sigFProg tO S b) (fuel + 1)
      (.call dst (cryptoBaseId + idCheckBundleSigs) [v1, v2, v3, v4, v5]) env
      (checkBundleSigsSpec emitPrim sigPkB spkB spkSig pqspkB pqspkSig)
      (fun ok e' c => e' = Function.update env dst (.bool ok) ∧ c.q ≤ 2 ∧
        ∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → sigPkB.length ≤ maxB → spkB.length ≤ maxB →
          spkSig.length ≤ maxB → pqspkB.length ≤ maxB → pqspkSig.length ≤ maxB →
          c.steps ≤ 2 * primUnitStep (cS + 2) maxB + 7 ∧
          c.bulk ≤ 2 * primUnitBulk cB maxB + 2 * maxB ∧
          c.heap ≤ 2 * primUnitHeap (cH + 3) maxB + 2 * maxB) := by
  refine EvalOk.call (sigFProg_get_checkBundleSigs tO S b) rfl ?_
  simp only [List.map, h1, h2, h3, h4, h5]
  refine (eval_checkBundleSigs_sigDdh hO hC tO S b hFuel sigPkB spkB spkSig pqspkB pqspkSig).conseq
    rfl fun ok e0 c ⟨he0, hq, hCost⟩ => ⟨by rw [he0], by simpa only [fcost_add_q_eq, Nat.zero_add] using hq,
      fun hMax hP hS0 hSS hPQ hPQS => let ⟨hS, hB0, hH⟩ := hCost hMax hP hS0 hSS hPQ hPQS
        ⟨by rw [fcost_add_steps_eq, Nat.add_comm]; exact Nat.add_le_add_right hS 7,
         by simpa only [fcost_add_bulk_eq, Nat.zero_add] using hB0,
         by simpa only [fcost_add_heap_eq, Nat.zero_add] using hH⟩⟩

theorem eval_call_findHonestPrin_sig
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH)
    (tO : Nat) (S : Setup) (b : QueryBudget) {fuel : Nat}
    (dst vPs vIk : FVar) (env : FEnv) (ps : List (Nat × PrincipalEntry)) (ikB : Bytes)
    (hPs : env vPs = .list (ps.map fun e => prinEntryToFVal e.1 e.2))
    (hIk : env vIk = .bytes ikB) (hFuel : ps.length + 2 ≤ fuel) :
    EvalOk oracleSem (sigFProg tO S b) (fuel + 1)
      (.call dst idFindHonestPrin [vPs, vIk]) env (findHonestPrinSpec emitPrim ps ikB)
      (fun res e' c => e' = Function.update env dst
          (optToFVal (fun e => prinEntryToFVal e.1 e.2) res) ∧
        (∀ e, res = some e → e ∈ ps) ∧ c.q ≤ 2 * ps.length ∧
        ∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → ikB.length ≤ maxB →
          (∀ e ∈ ps, e.2.ikAPk.length ≤ maxB) →
          c.steps ≤ ps.length * (2 * primUnitStep (cS + 2) maxB + 20) + 16 ∧
          c.bulk ≤ ps.length * (2 * primUnitBulk cB maxB + maxB) ∧
          c.heap ≤ ps.length * (2 * primUnitHeap (cH + 3) maxB + 20) + 12) := by
  refine EvalOk.call (sigFProg_get_findHonestPrin tO S b) rfl ?_
  simp only [List.map, hPs, hIk]
  refine (eval_findHonestPrin_sigDdh hO hC tO S b ps ikB hFuel).conseq rfl
    fun res e0 c ⟨he0, hMem, hq, hCost⟩ => ⟨by rw [he0], hMem, by simpa only [fcost_add_q_eq, Nat.zero_add] using hq,
      fun hShort hMax hIkB hPsB => let ⟨hS, hB0, hH⟩ := hCost hShort hMax hIkB hPsB
        ⟨call_step_le hS rfl, by simpa only [fcost_add_bulk_eq, Nat.zero_add] using hB0,
         by simpa only [fcost_add_heap_eq, Nat.zero_add] using hH⟩⟩

theorem eval_call_isAdvReg_sig
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH)
    (tO : Nat) (S : Setup) (b : QueryBudget) {fuel : Nat}
    (dst vAdv vPk : FVar) (env : FEnv) (advKeys : List (Bytes × Bytes)) (pk : Bytes)
    (hAdv : env vAdv = .list (advKeys.map fun x => .bytes x.1))
    (hPk : env vPk = .bytes pk) (hFuel : advKeys.length + 1 ≤ fuel) :
    EvalOk oracleSem (sigFProg tO S b) (fuel + 1)
      (.call dst idIsAdvReg [vAdv, vPk]) env (isAdvRegSpec emitPrim advKeys pk)
      (fun ok e' c => e' = Function.update env dst (.bool ok) ∧ c.q ≤ 1 ∧
        ∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → pk.length ≤ maxB →
          c.steps ≤ primUnitStep (cS + 2) maxB + 10 * advKeys.length + 24 ∧
          c.bulk ≤ primUnitBulk cB maxB + advKeys.length * maxB ∧
          c.heap ≤ primUnitHeap (cH + 3) maxB + 12 * advKeys.length + 20) := by
  refine EvalOk.call (sigFProg_get_isAdvReg tO S b) rfl ?_
  simp only [List.map, hAdv, hPk]
  refine (eval_isAdvReg_sigDdh hO hC tO S b advKeys pk hFuel).conseq rfl
    fun ok e0 c ⟨he0, hq, hCost⟩ => ⟨by rw [he0], by simpa only [fcost_add_q_eq, Nat.zero_add] using hq,
      fun hShort hMax hPkB => let ⟨hS, hB0, hH⟩ := hCost hShort hMax hPkB
        ⟨call_step_le hS rfl, by simpa only [fcost_add_bulk_eq, Nat.zero_add] using hB0,
         by simpa only [fcost_add_heap_eq, Nat.zero_add] using hH⟩⟩

theorem eval_call_koskBundleOk_sig
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH)
    (tO : Nat) (S : Setup) (b : QueryBudget) {fuel : Nat}
    (dst vPs vSpks vOpks vAdv vBun : FVar) (env : FEnv)
    (ps : List (Nat × PrincipalEntry)) (spks : List ((Nat × Nat) × SpkBundleEntry))
    (opks : List ((Nat × Nat × Nat) × OpkEntry)) (advKeys : List (Bytes × Bytes))
    (bundle : PreKeyBundleInput)
    (hPs : env vPs = .list (ps.map fun e => prinEntryToFVal e.1 e.2))
    (hSpks : env vSpks = .list (spks.map fun e => spkEntryToFVal e.1 e.2))
    (hOpks : env vOpks = .list (opks.map fun e => opkEntryToFVal e.1 e.2))
    (hAdv : env vAdv = .list (advKeys.map fun x => .bytes x.1))
    (hBun : env vBun = preKeyBundleToFVal bundle)
    (hFuel : max (max ps.length (max spks.length opks.length)) advKeys.length + 3 ≤ fuel) :
    EvalOk oracleSem (sigFProg tO S b) (fuel + 1)
      (.call dst idKoskBundleOk [vPs, vSpks, vOpks, vAdv, vBun]) env
      (koskBundleOkSpec emitPrim ps spks opks advKeys bundle)
      (fun ok e' c => e' = Function.update env dst (.bool ok) ∧
        c.q ≤ 2 * (ps.length + spks.length + opks.length) + 3 ∧
        ∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → bundleBytesLe maxB bundle →
          (∀ e ∈ ps, e.2.ikAPk.length ≤ maxB) →
          (∀ e ∈ spks, e.2.spkPk.length ≤ maxB) →
          (∀ e ∈ opks, e.2.opkPk.length ≤ maxB) →
          c.steps ≤ (ps.length + spks.length + opks.length) *
              (2 * primUnitStep (cS + 2) maxB + 20) +
              3 * primUnitStep (cS + 2) maxB + 30 * advKeys.length + 167 ∧
          c.bulk ≤ (ps.length + spks.length + opks.length) *
              (2 * primUnitBulk cB maxB + maxB) +
              3 * primUnitBulk cB maxB + 3 * advKeys.length * maxB ∧
          c.heap ≤ (ps.length + spks.length + opks.length) *
              (2 * primUnitHeap (cH + 3) maxB + 20) +
              3 * primUnitHeap (cH + 3) maxB + 36 * advKeys.length + 160) := by
  refine EvalOk.call (sigFProg_get_koskBundleOk tO S b) rfl ?_
  simp only [List.map, hPs, hSpks, hOpks, hAdv, hBun]
  refine (eval_koskBundleOk_sigDdh hO hC tO S b ps spks opks advKeys bundle hFuel).conseq rfl
    fun ok e0 c ⟨he0, hq, hCost⟩ => ⟨by rw [he0], by simpa only [fcost_add_q_eq, Nat.zero_add] using hq,
      fun hShort hMax hBunB hPsB hSpksB hOpksB => let ⟨hS, hB0, hH⟩ := hCost hShort hMax hBunB hPsB hSpksB hOpksB
        ⟨call_step_le hS rfl, by simpa only [fcost_add_bulk_eq, Nat.zero_add] using hB0,
         by simpa only [fcost_add_heap_eq, Nat.zero_add] using hH⟩⟩

theorem eval_call_findPartner_sig
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH)
    (tO : Nat) (S : Setup) (b : QueryBudget) {α : Type}
    (enc : α → FVal) (pfOf : α → PartnerFields)
    (hEnc : ∀ x, HasPartnerFields (enc x) (pfOf x))
    (xs : List α) {vT : FVal} {target : PartnerFields} (hT : HasPartnerFields vT target)
    {fuel : Nat} (dst vXs vTar : FVar) (env : FEnv)
    (hXs : env vXs = .list (xs.map enc)) (hTar : env vTar = vT) (hFuel : xs.length + 3 ≤ fuel) :
    EvalOk oracleSem (sigFProg tO S b) (fuel + 1)
      (.call dst idFindPartner [vXs, vTar]) env (findPartnerSpec emitPrim pfOf xs target)
      (fun res e' c => e' = Function.update env dst (optToFVal enc res) ∧
        (∀ x, res = some x → x ∈ xs) ∧ c.q ≤ 8 * xs.length ∧
        ∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → target.bytesLe maxB →
          (∀ x ∈ xs, (pfOf x).bytesLe maxB) →
          c.steps ≤ xs.length * (8 * primUnitStep (cS + 2) maxB + 95) + 16 ∧
          c.bulk ≤ xs.length * (8 * primUnitBulk cB maxB + 7 * maxB) ∧
          c.heap ≤ xs.length * (8 * primUnitHeap (cH + 3) maxB + 95) + 12) := by
  refine EvalOk.call (sigFProg_get_findPartner tO S b) rfl ?_
  simp only [List.map, hXs, hTar]
  refine (eval_findPartner_sigDdh hO hC tO S b enc pfOf hEnc xs hT hFuel).conseq rfl
    fun res e0 c ⟨he0, hMem, hq, hCost⟩ => ⟨by rw [he0], hMem, by simpa only [fcost_add_q_eq, Nat.zero_add] using hq,
      fun hShort hMax hTarB hXsB => let ⟨hS, hB0, hH⟩ := hCost hShort hMax hTarB hXsB
        ⟨call_step_le hS rfl, by simpa only [fcost_add_bulk_eq, Nat.zero_add] using hB0,
         by simpa only [fcost_add_heap_eq, Nat.zero_add] using hH⟩⟩

theorem eval_call_mkSecretPos_sig
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH)
    (tO : Nat) (S : Setup) (b : QueryBudget) {fuel : Nat} (hFuel : 1 ≤ fuel)
    (dst arg : FVar) (env : FEnv) (z : Bytes) (hArg : env arg = .bytes z) :
    EvalOk oracleSem (sigFProg tO S b) (fuel + 1)
      (.call dst idSigMkSecretPos [arg]) env (sigMkSecretPosSpec emitPrim z)
      (fun pos e' c => e' = Function.update env dst (fgPoSToFVal pos) ∧
        (∃ ok, pos = .secret z ok) ∧ c.q ≤ 1 ∧
        ∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → z.length ≤ maxB →
          c.steps ≤ primUnitStep (cS + 2) maxB + 3 ∧
          c.bulk ≤ primUnitBulk cB maxB ∧
          c.heap ≤ primUnitHeap (cH + 3) maxB) := by
  refine EvalOk.call (sigFProg_get_mkSecretPos tO S b) rfl ?_
  simp only [List.map, hArg]
  refine (eval_sigMkSecretPosFn hO hC tO S b z hFuel).conseq rfl
    fun pos e0 c ⟨he0, hEx, hq, _, _, _, _, hCost⟩ => ⟨by rw [he0], hEx, by simpa only [fcost_add_q_eq, Nat.zero_add] using hq,
      fun hMax hZ => let ⟨hS, hB0, hH⟩ := hCost hMax hZ
        ⟨by rw [fcost_add_steps_eq, Nat.add_comm]; exact Nat.add_le_add_right hS 3,
         by simpa only [fcost_add_bulk_eq, Nat.zero_add] using hB0,
         by simpa only [fcost_add_heap_eq, Nat.zero_add] using hH⟩⟩

theorem eval_call_computePos_sig
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH)
    (tO : Nat) (S : Setup) (b : QueryBudget) {fuel : Nat} (hFuel : 2 ≤ fuel)
    (dst v1 v2 v3 v4 : FVar) (env : FEnv) (sk1 sk2 pk1 pk2 : Bytes)
    (h1 : env v1 = .bytes sk1) (h2 : env v2 = .bytes sk2)
    (h3 : env v3 = .bytes pk1) (h4 : env v4 = .bytes pk2) :
    EvalOk oracleSem (sigFProg tO S b) (fuel + 1)
      (.call dst idSigComputePos [v1, v2, v3, v4]) env
      (sigComputePosSpec emitPrim sk1 sk2 pk1 pk2)
      (fun pos e' c => e' = Function.update env dst (fgPoSToFVal pos) ∧ c.q ≤ 2 ∧
        ∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          sk1.length ≤ maxB → sk2.length ≤ maxB → pk1.length ≤ maxB → pk2.length ≤ maxB →
          fgPoSBytesLe maxB pos ∧
          c.steps ≤ 2 * primUnitStep (cS + 2) maxB + 38 ∧
          c.bulk ≤ 2 * primUnitBulk cB maxB ∧
          c.heap ≤ 2 * primUnitHeap (cH + 3) maxB + 32) := by
  refine EvalOk.call (sigFProg_get_computePos tO S b) rfl ?_
  simp only [List.map, h1, h2, h3, h4]
  refine (eval_sigComputePosFn hO hC tO S b sk1 sk2 pk1 pk2 hFuel).conseq rfl
    fun pos e0 c ⟨he0, hq, hCost⟩ => ⟨by rw [he0], by simpa only [fcost_add_q_eq, Nat.zero_add] using hq,
      fun hShort hMax hS1 hS2 hP1 hP2 => let ⟨hBnd, hS, hB0, hH⟩ := hCost hShort hMax hS1 hS2 hP1 hP2
        ⟨hBnd, call_step_le hS rfl, by simpa only [fcost_add_bulk_eq, Nat.zero_add] using hB0,
         by simpa only [fcost_add_heap_eq, Nat.zero_add] using hH⟩⟩

theorem eval_call_fgPatchOnline_sig
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hDdh : DdhCostBounded qCostDdh cS cB cH)
    (tO : Nat) (S : Setup) (b : QueryBudget) {fuel : Nat}
    (dst v1 v2 v3 v4 vSs vFgL vFgSess vCtr : FVar) (env : FEnv)
    (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS) (ss : Bytes)
    (fgL : List FgPatchEntry) (fgSess : List (Nat × FgPatchEntry)) (fgCtr : Nat)
    (h1 : env v1 = fgPoSToFVal pos1) (h2 : env v2 = fgPoSToFVal pos2)
    (h3 : env v3 = fgPoSToFVal pos3) (h4 : env v4 = optToFVal fgPoSToFVal pos4?)
    (hSs : env vSs = .bytes ss) (hFgL : env vFgL = .list (fgL.map fgPatchEntryToFVal))
    (hFgS : env vFgSess = .list (fgSess.map fgSessEntryToFVal)) (hCtr : env vCtr = .nat fgCtr)
    (hFuel : fgL.length + 3 ≤ fuel) :
    EvalOk oracleSem (sigFProg tO S b) (fuel + 1)
      (.call dst idSigFgPatchOnline [v1, v2, v3, v4, vSs, vFgL, vFgSess, vCtr]) env
      (sigFgPatchOnlineSpec emitDdh pos1 pos2 pos3 pos4? ss fgL fgSess fgCtr)
      (fun r e' c => e' = Function.update env dst
          (.tuple [drKeyToFVal r.1, .list (r.2.1.map fgPatchEntryToFVal),
            .list (r.2.2.1.map fgSessEntryToFVal), .nat r.2.2.2]) ∧
        r.2.1.length ≤ fgL.length + 1 ∧ r.2.2.1.length ≤ fgSess.length + 1 ∧
        r.2.2.2 ≤ fgCtr + 1 ∧
        (∀ rawRoCache roTree, SigShadowInv fgL rawRoCache roTree fgSess fgCtr →
          SigShadowInv r.2.1 rawRoCache roTree r.2.2.1 r.2.2.2) ∧
        (∀ {maxB : Nat}, 32 ≤ maxB → fgPoSBytesLe maxB pos1 → fgPoSBytesLe maxB pos2 →
          fgPoSBytesLe maxB pos3 → (∀ p4, pos4? = some p4 → fgPoSBytesLe maxB p4) →
          ss.length ≤ 2 ^ 14 → ss.length ≤ maxB → (∀ e ∈ fgL, fgPatchEntryBytesLe maxB e) →
          (∀ e ∈ r.2.1, fgPatchEntryBytesLe maxB e) ∧
          r.1.rootKey.length ≤ maxB ∧ r.1.chainKey.length ≤ maxB ∧ r.1.pqrKey.length ≤ maxB) ∧
        c.q ≤ 4 * fgL.length ∧
        c.steps ≤ fgL.length * (4 * ddhUnitStep cS + 68) + 170 ∧
        c.bulk ≤ fgL.length * (4 * ddhUnitBulk cB + fgMatchBulkCap pos1 pos2 pos3 pos4? ss) ∧
        c.heap ≤ fgL.length * (4 * ddhUnitHeap cH + 34) + 160) := by
  refine EvalOk.call (sigFProg_get_fgPatchOnline tO S b) rfl ?_
  simp only [List.map, h1, h2, h3, h4, hSs, hFgL, hFgS, hCtr]
  refine (eval_sigFgPatchOnlineFn hO hDdh tO S b pos1 pos2 pos3 pos4? ss fgL fgSess fgCtr hFuel).conseq
    rfl fun r e0 c ⟨he0, hL1, hL2, hL3, hSh, hBytes, hq, hS, hB0, hH⟩ =>
      ⟨by rw [he0], hL1, hL2, hL3, hSh, hBytes, by simpa only [fcost_add_q_eq, Nat.zero_add] using hq,
       call_step_le hS rfl, by simpa only [fcost_add_bulk_eq, Nat.zero_add] using hB0,
       by simpa only [fcost_add_heap_eq, Nat.zero_add] using hH⟩

end CallWrappers

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigCallWrapEval
