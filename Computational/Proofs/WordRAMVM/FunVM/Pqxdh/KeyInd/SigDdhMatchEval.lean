/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigListEval -- proof-setup: allow-public-import

/-!
# DDH Position & Entry-Matching Evaluation Proofs for `SigProg`

Evaluates `sigMkSecretPosFn`, `sigMkPairPosFn`, `sigComputePosFn`, `sigDdhEqFn`, and
`sigFgEntryMatchesFn` over `sigFProg`, and exports reusable `evalOk_seq_k`, `sigFProg` crypto
lookups, and call-stepping combinators for downstream `Sig` handler proofs.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigDdhMatchEval

public section

open _root_.SignalPqxdh (Bytes DRKey PrimQuery QueryBudget Setup SigQuery DdhQuery primSpec)
open _root_.SignalPqxdh.Security.FgGapDh (FgPatchEntry FgPoS)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FCost FEnv FProg FStmt FVal OracleHandler
  evalFStmt mkCalleeEnv)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (checkBundleSigsFn drKeyToFVal
  encodeECFn encodeKEMFn idCheckBundleSigs idEncodeEC idEncodeKEM idPrimIsCanonical
  idPrimKemDecaps idPrimKemEncaps idPrimPow8 idPrimSigSign idPrimSigVerify idPrimX25519
  idPrimX25519Base idSampleDRKey96 idSampleKemKeyGen optToFVal primAnsCap primAnsToFVal
  primQueryCap sampleDRKey96Cost sampleDRKey96Fn sampleDRKey96VM sampleKemKeyGenFn seqList
  eval_sampleDRKey96Fn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (DdhCostBounded
  HandlesSigDdhOracle SigCostBounded SigDdhW eval_guardDdhOracle_ok eval_primSigDdhFn_ok
  guardDdhOracleFn guardDdhSpec idGuardDdhOracle idSigSignOracle primSigDdhFnOf
  primSigDdhInstalled_lookup primSigDdhInstalled_primFn primSigDdhOverhead sigDdhAnsBudget
  sigSignOracleFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (cryptoBaseId)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk PrimCostBounded
  evalPureBlock evalPurePrefix shortAns_pow8_len shortAns_x25519_len)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (EmitShort
  mul_primCapBound_le primCap_isCanonical_le primCap_x25519_le primUnitBulk primUnitHeap
  primUnitStep)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigProg (idSigComputePos idSigDdhEq
  idSigFgEntryMatches idSigGuardDdh idSigMkPairPos idSigMkSecretPos idSigSign sigComputePosFn
  sigDdhEqFn sigFProg sigFProg_primSigDdhInstalled sigFgEntryMatchesFn sigMkPairPosFn
  sigMkSecretPosFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigEvalBase (EnvAgrees
  envAgrees_mkCalleeEnv evalOk_block evalOk_call_regs evalOk_peel fgPatchEntryToFVal fgPoSBytesLe
  fgPoSToFVal le_maxB_of_le_2pow14 linLe_sound ls lv nat_add_const_le nat_const_add_le nat_le_ble
  nat_le_const_add sigFProg_get_ddhEq sigFProg_get_mkPairPos sigFProg_get_mkSecretPos)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigListEval (eval_call_pow8_sig
  fcost_add_bulk_eq fcost_add_heap_eq fcost_add_q_eq fcost_add_steps_eq)

private theorem mul_le_primUnitStep {cS maxB : Nat} : 64 * cS * maxB + 64 ≤ primUnitStep (cS + 2) maxB :=
  Nat.add_le_add_right (Nat.mul_le_mul_right maxB (Nat.mul_le_mul_left 64 (Nat.le_add_right cS 2))) 64

private theorem mul_le_primUnitBulk {cB maxB : Nat} : 64 * cB * maxB ≤ primUnitBulk cB maxB :=
  Nat.le_add_right _ _

private theorem mul_le_primUnitHeap {cH maxB : Nat} : 64 * cH * maxB + 64 ≤ primUnitHeap (cH + 3) maxB :=
  Nat.add_le_add_right (Nat.mul_le_mul_right maxB (Nat.mul_le_mul_left 64 (Nat.le_add_right cH 3))) 64

/-- Continuation-style `EvalOk.seq` eliminating intermediate existential unpacking. -/
theorem evalOk_seq_k {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {s1 s2 : FStmt} {env : FEnv}
    {α β : Type} {comp1 : OracleComp (unifSpec + W) α} {post1 : α → FEnv → FCost → Prop}
    {comp2 : α → OracleComp (unifSpec + W) β} {post : β → FEnv → FCost → Prop}
    (h1 : EvalOk oracleSem p fuel s1 env comp1 post1)
    (h2 : ∀ a e1 c1, post1 a e1 c1 →
      EvalOk oracleSem p fuel s2 e1 (comp2 a) (fun b e2 c2 => post b e2 (c1 + c2))) :
    EvalOk oracleSem p fuel (.seq s1 s2) env (comp1 >>= comp2) post :=
  (h1.seq h2).conseq rfl (fun _ _ _ ⟨_, _, _, _, _, hPost, hc⟩ => hc ▸ hPost)

/-! ## 1. Shared Program Lookups, Cost Units & Short-Answer Predicates -/

theorem sigFProg_get_sigSign (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idSigSign]? = some sigSignOracleFn :=
  primSigDdhInstalled_lookup (sigFProg_primSigDdhInstalled tO S b) (i := idSigSignOracle) (by decide)
theorem sigFProg_get_guardDdh (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idSigGuardDdh]? = some guardDdhOracleFn :=
  primSigDdhInstalled_lookup (sigFProg_primSigDdhInstalled tO S b) (i := idGuardDdhOracle) (by decide)
theorem sigFProg_get_encodeEC (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[cryptoBaseId + idEncodeEC]? = some encodeECFn :=
  primSigDdhInstalled_lookup (sigFProg_primSigDdhInstalled tO S b) (i := idEncodeEC) (by decide)
theorem sigFProg_get_encodeKEM (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[cryptoBaseId + idEncodeKEM]? = some encodeKEMFn :=
  primSigDdhInstalled_lookup (sigFProg_primSigDdhInstalled tO S b) (i := idEncodeKEM) (by decide)
theorem sigFProg_get_sampleDRKey96 (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[cryptoBaseId + idSampleDRKey96]? = some sampleDRKey96Fn :=
  primSigDdhInstalled_lookup (sigFProg_primSigDdhInstalled tO S b) (i := idSampleDRKey96) (by decide)
theorem sigFProg_get_sampleKemKeyGen (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[cryptoBaseId + idSampleKemKeyGen]? = some (sampleKemKeyGenFn cryptoBaseId) :=
  primSigDdhInstalled_lookup (sigFProg_primSigDdhInstalled tO S b) (i := idSampleKemKeyGen) (by decide)
theorem sigFProg_get_checkBundleSigs (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[cryptoBaseId + idCheckBundleSigs]? = some (checkBundleSigsFn cryptoBaseId) :=
  primSigDdhInstalled_lookup (sigFProg_primSigDdhInstalled tO S b) (i := idCheckBundleSigs) (by decide)

/-- Every signing oracle answer in the support of `emitSig q` satisfies `ShortAnsAt sigDdhAnsBudget`. -/
@[expose] def EmitShortSig {ι : Type} {W : OracleSpec ι}
    (emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes) : Prop :=
  ∀ (q : SigQuery) (sig : Bytes), sig ∈ support (emitSig q) →
    MainSecurity.ShortAnsAt SigDdhW sigDdhAnsBudget (.inr (.inl q)) sig

@[expose] def ddhUnitStep (cS : Nat) : Nat := 1740 * cS + 64
@[expose] def ddhUnitBulk (cB : Nat) : Nat := 1740 * cB
@[expose] def ddhUnitHeap (cH : Nat) : Nat := 1740 * cH + 80

/-- Byte-comparison bulk cap for one `sigDdhEqFn` call with first operand `p`. -/
@[expose] def posBulkCap : FgPoS → Nat
  | .secret z _ => z.length
  | .pair _ _ w1 w2 => 2 * (w1.length + w2.length)

theorem posBulkCap_secret (z : Bytes) (c : Bool) : posBulkCap (.secret z c) = z.length := rfl

theorem posBulkCap_le_of_bytesLe {maxB : Nat} : ∀ {p : FgPoS}, fgPoSBytesLe maxB p →
    posBulkCap p ≤ 2 ^ 16
  | .secret _ _, ⟨hz, _⟩ => Nat.le_trans hz (nat_le_ble rfl)
  | .pair _ _ w1 w2, ⟨_, _, hw1, _, hw2, _⟩ => by
      dsimp only [posBulkCap]
      exact Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add hw1 hw2)) (nat_le_ble rfl)

@[expose] def optPosBulkCap : Option FgPoS → Nat
  | none => 0
  | some p4 => posBulkCap p4

/-- Byte-comparison bulk cap for one `sigFgEntryMatchesFn` call. -/
@[expose] def fgMatchBulkCap (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS) (ss : Bytes) : Nat :=
  ss.length + posBulkCap pos1 + posBulkCap pos2 + posBulkCap pos3 + optPosBulkCap pos4?

theorem fgMatchBulkCap_le_ro32 {z1 z2 z3 ss : Bytes} {c1 c2 c3 : Bool} {pos4? : Option FgPoS}
    (h1 : z1.length ≤ 32) (h2 : z2.length ≤ 32) (h3 : z3.length ≤ 32) (hss : ss.length ≤ 32)
    (h4 : ∀ p4, pos4? = some p4 → posBulkCap p4 ≤ 32) :
    fgMatchBulkCap (.secret z1 c1) (.secret z2 c2) (.secret z3 c3) pos4? ss ≤ 160 := by
  dsimp only [fgMatchBulkCap, posBulkCap, optPosBulkCap]
  have h4' : optPosBulkCap pos4? ≤ 32 := by
    cases pos4? with | none => exact Nat.zero_le 32 | some p4 => exact h4 p4 rfl
  exact Nat.le_trans
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hss h1) h2) h3) h4')
    (nat_le_ble rfl)

theorem fgMatchBulkCap_le_of_bytesLe {maxB : Nat} {pos1 pos2 pos3 : FgPoS} {pos4? : Option FgPoS}
    {ss : Bytes} (h1 : fgPoSBytesLe maxB pos1) (h2 : fgPoSBytesLe maxB pos2)
    (h3 : fgPoSBytesLe maxB pos3) (h4 : ∀ p4, pos4? = some p4 → fgPoSBytesLe maxB p4)
    (hss : ss.length ≤ 2 ^ 14) :
    fgMatchBulkCap pos1 pos2 pos3 pos4? ss ≤ 278528 := by
  dsimp only [fgMatchBulkCap]
  have h4' : optPosBulkCap pos4? ≤ 2 ^ 16 := by
    cases pos4? with | none => exact Nat.zero_le _ | some p4 => exact posBulkCap_le_of_bytesLe (h4 p4 rfl)
  exact Nat.le_trans
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hss (posBulkCap_le_of_bytesLe h1))
      (posBulkCap_le_of_bytesLe h2)) (posBulkCap_le_of_bytesLe h3)) h4')
    (nat_le_ble rfl)

theorem isCanonical_cap_le_of_len32 {z : Bytes} (hz : z.length ≤ 32) :
    primQueryCap (.isCanonical z) + primAnsCap (.isCanonical z) + 1 ≤ 132000 := by
  dsimp only [primQueryCap, primAnsCap]
  have h9 : 9 * z.length ≤ 9 * 32 := Nat.mul_le_mul_left 9 hz
  have h1 : 9 * z.length + 16 ≤ 9 * 32 + 16 := Nat.add_le_add_right h9 16
  have h2 : 9 * z.length + 16 + 131072 ≤ 9 * 32 + 16 + 131072 := Nat.add_le_add_right h1 131072
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add h1 h2) 1) (nat_le_ble rfl)

/-! ## 2. Reusable Crypto Call Wrappers & DDH Position Evaluations -/

section WithSigDdh

variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
  {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
  {oracleSem : OracleHandler W}
  {qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
  {qCostSig : (q : SigQuery) → Bytes → Nat → Nat → FCost}
  {qCostDdh : (q : DdhQuery) → Bool → Nat → Nat → FCost}
  {cS cB cH : Nat}

theorem eval_call_isCanonical_sig
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH)
    (tO : Nat) (S : Setup) (b : QueryBudget) {fuel : Nat}
    (dst arg : Nat) (env : FEnv) (z : Bytes) (hArg : env arg = .bytes z) :
    EvalOk oracleSem (sigFProg tO S b) (fuel + 1)
      (.call dst (cryptoBaseId + idPrimIsCanonical) [arg]) env (emitPrim (.isCanonical z))
      (fun ok e' c =>
        e' = Function.update env dst (.bool ok) ∧
        c.q ≤ 1 ∧
        c.steps ≤ 15 + cS * (primQueryCap (.isCanonical z) + primAnsCap (.isCanonical z) + 1) ∧
        c.bulk ≤ cB * (primQueryCap (.isCanonical z) + primAnsCap (.isCanonical z) + 1) ∧
        c.heap ≤ 20 + cH * (primQueryCap (.isCanonical z) + primAnsCap (.isCanonical z) + 1)) := by
  have hFn : (sigFProg tO S b)[cryptoBaseId + idPrimIsCanonical]? = some (primSigDdhFnOf (.isCanonical z)) :=
    primSigDdhInstalled_primFn (sigFProg_primSigDdhInstalled tO S b) (.isCanonical z)
  refine EvalOk.call hFn rfl ?_
  rw [show [arg].map env = [.bytes z] by simp [hArg]]
  refine (eval_primSigDdhFn_ok hO hC (sigFProg tO S b) fuel (.isCanonical z)).conseq rfl ?_
  intro ok e0 c0 ⟨hRet, _, hq, hs, hb, hh⟩
  simp only [primSigDdhOverhead, FunVM.Lib.Crypto.primOverhead, FunVM.Lib.Crypto.prim1Overhead,
    fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq, Nat.zero_add] at hs hb hh ⊢
  have hS := Nat.add_le_add_left hs 3; rw [← Nat.add_assoc] at hS
  exact ⟨by rw [hRet]; rfl, hq, hS, hb, hh⟩

theorem eval_call_x25519_sig
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH)
    (tO : Nat) (S : Setup) (b : QueryBudget) {fuel : Nat}
    (dst aVar bVar : Nat) (env : FEnv) (a bs : Bytes)
    (ha : env aVar = .bytes a) (hb : env bVar = .bytes bs) :
    EvalOk oracleSem (sigFProg tO S b) (fuel + 1)
      (.call dst (cryptoBaseId + idPrimX25519) [aVar, bVar]) env (emitPrim (.x25519 a bs))
      (fun out e' c => e' = Function.update env dst (.bytes out) ∧ out ∈ support (emitPrim (.x25519 a bs)) ∧
        c.q ≤ 1 ∧ (∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → a.length ≤ maxB → bs.length ≤ maxB →
          c.steps ≤ 21 + 64 * cS * maxB ∧ c.bulk ≤ 64 * cB * maxB ∧ c.heap ≤ 28 + 64 * cH * maxB)) := by
  have hFn : (sigFProg tO S b)[cryptoBaseId + idPrimX25519]? = some (primSigDdhFnOf (.x25519 a bs)) :=
    primSigDdhInstalled_primFn (sigFProg_primSigDdhInstalled tO S b) (.x25519 a bs)
  refine EvalOk.call hFn rfl ?_
  rw [show [aVar, bVar].map env = [.bytes a, .bytes bs] by simp [ha, hb]]
  refine (eval_primSigDdhFn_ok hO hC (sigFProg tO S b) fuel (.x25519 a bs)).conseq rfl ?_
  intro out e0 c0 ⟨hRet, hMem, hq, hs, hbk, hh⟩
  simp only [primSigDdhOverhead, FunVM.Lib.Crypto.primOverhead, FunVM.Lib.Crypto.prim2Overhead,
    fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq, Nat.zero_add,
    Bool.false_eq_true, ↓reduceIte] at hs hbk hh ⊢
  refine ⟨by rw [hRet]; rfl, hMem, hq, fun hB haL hbL => ?_⟩
  have hCap := primCap_x25519_le haL hbL
  have hS1 := Nat.le_trans (Nat.mul_le_mul_left cS hCap) (mul_primCapBound_le hB)
  have hB1 := Nat.le_trans (Nat.mul_le_mul_left cB hCap) (mul_primCapBound_le hB)
  have hH1 := Nat.le_trans (Nat.mul_le_mul_left cH hCap) (mul_primCapBound_le hB)
  have hS' := Nat.add_le_add_left (Nat.le_trans hs (Nat.add_le_add_left hS1 17)) 4
  rw [← Nat.add_assoc] at hS'
  exact ⟨hS', Nat.le_trans hbk hB1, Nat.le_trans hh (Nat.add_le_add_left hH1 28)⟩

theorem eval_call_sampleDRKey96_sig (tO : Nat) (S : Setup) (b : QueryBudget) {fuel : Nat}
    (dst : Nat) (env : FEnv) :
    EvalOk oracleSem (sigFProg tO S b) (fuel + 1)
      (.call dst (cryptoBaseId + idSampleDRKey96) []) env (sampleDRKey96VM (W := W))
      (fun dk e' c => e' = Function.update env dst (drKeyToFVal dk) ∧
        dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32 ∧
        c.q = 0 ∧ c.bulk = 0 ∧ c.steps ≤ 112 ∧ c.heap ≤ 116) := by
  refine EvalOk.call (sigFProg_get_sampleDRKey96 tO S b) rfl ?_
  rw [show ([] : List Nat).map env = [] from rfl]
  rcases eval_sampleDRKey96Fn (oracleSem := oracleSem) (p := sigFProg tO S b) fuel with ⟨envK, hK0, hEval⟩
  refine ⟨(fun dk => (dk, envK dk, sampleDRKey96Cost)) <$> sampleDRKey96VM (W := W),
    by simp [Functor.map_map], ?_, by rw [hEval, Functor.map_map]; simp [bind_pure_comp]⟩
  intro t ht
  rcases OracleComp.mem_support_map_peel _ _ ht with ⟨dk, hdk, rfl⟩
  dsimp only [sampleDRKey96VM] at hdk
  rcases OracleComp.mem_support_bind_peel _ _ hdk with ⟨r1, hr1, hdk2⟩
  rcases OracleComp.mem_support_bind_peel _ _ hdk2 with ⟨r2, hr2, hdk3⟩
  rcases OracleComp.mem_support_bind_peel _ _ hdk3 with ⟨r3, hr3, hdk4⟩
  simp only [mem_support_pure_iff] at hdk4; subst hdk4; dsimp only
  exact ⟨by rw [hK0], FunVM.Syntax.sampleBytes_length 32 hr1, FunVM.Syntax.sampleBytes_length 32 hr2,
    FunVM.Syntax.sampleBytes_length 32 hr3, rfl, rfl, nat_le_ble rfl, nat_le_ble rfl⟩

@[expose] def sigMkSecretPosSpec
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (z : Bytes) : OracleComp (unifSpec + W) FgPoS := do
  let c ← emitPrim (.isCanonical z)
  pure (.secret z c)

theorem eval_sigMkSecretPosFn
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH)
    (tO : Nat) (S : Setup) (b : QueryBudget) (z : Bytes) {fuel : Nat} (hFuel : 1 ≤ fuel) :
    EvalOk oracleSem (sigFProg tO S b) fuel sigMkSecretPosFn.body (mkCalleeEnv [.bytes z])
      (sigMkSecretPosSpec emitPrim z)
      (fun pos e' c =>
        e' 0 = fgPoSToFVal pos ∧
        (∃ ok, pos = .secret z ok) ∧
        c.q ≤ 1 ∧
        c.steps ≤ 19 + cS * (primQueryCap (.isCanonical z) + primAnsCap (.isCanonical z) + 1) ∧
        c.bulk ≤ cB * (primQueryCap (.isCanonical z) + primAnsCap (.isCanonical z) + 1) ∧
        c.heap ≤ 27 + cH * (primQueryCap (.isCanonical z) + primAnsCap (.isCanonical z) + 1) ∧
        (z.length ≤ 32 →
          c.steps ≤ 19 + 132000 * cS ∧
          c.bulk ≤ 132000 * cB ∧
          c.heap ≤ 27 + 132000 * cH) ∧
        (∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → z.length ≤ maxB →
          c.steps ≤ primUnitStep (cS + 2) maxB ∧
          c.bulk ≤ primUnitBulk cB maxB ∧
          c.heap ≤ primUnitHeap (cH + 3) maxB)) := by
  obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' hFuel
  dsimp only [sigMkSecretPosFn, seqList, sigMkSecretPosSpec]
  refine evalOk_seq_k (eval_call_isCanonical_sig hO hC tO S b (fuel := f) 1 0 (mkCalleeEnv [.bytes z]) z rfl) ?_
  intro ok e1 c1 ⟨he1, hq1, hs1, hb1, hh1⟩; subst he1
  refine evalOk_block ((envAgrees_mkCalleeEnv [.bytes z]).update 1 (.bool ok)) rfl rfl fun e2 hA2 => ?_
  have hS : c1.steps + 4 ≤ 19 + cS * (primQueryCap (.isCanonical z) + primAnsCap (.isCanonical z) + 1) :=
    Nat.le_trans (Nat.add_le_add_right hs1 4) (linLe_sound [cS * (primQueryCap (.isCanonical z) + primAnsCap (.isCanonical z) + 1)] (15 + lv 0 + 4) (19 + lv 0) rfl)
  have hH : c1.heap + 7 ≤ 27 + cH * (primQueryCap (.isCanonical z) + primAnsCap (.isCanonical z) + 1) :=
    Nat.le_trans (Nat.add_le_add_right hh1 7) (linLe_sound [cH * (primQueryCap (.isCanonical z) + primAnsCap (.isCanonical z) + 1)] (20 + lv 0 + 7) (27 + lv 0) rfl)
  refine ⟨hA2.get 0 rfl, ⟨ok, rfl⟩, by simpa [fcost_add_q_eq] using hq1, hS, by simpa [fcost_add_bulk_eq] using hb1, hH, ?_, ?_⟩
  · intro hz32; have hCap := isCanonical_cap_le_of_len32 hz32
    exact ⟨Nat.le_trans hS (Nat.add_le_add_left (by rw [Nat.mul_comm 132000]; exact Nat.mul_le_mul_left cS hCap) 19),
      Nat.le_trans (by simpa [fcost_add_bulk_eq] using hb1) (by rw [Nat.mul_comm 132000]; exact Nat.mul_le_mul_left cB hCap),
      Nat.le_trans hH (Nat.add_le_add_left (by rw [Nat.mul_comm 132000]; exact Nat.mul_le_mul_left cH hCap) 27)⟩
  · intro maxB hB hzB; have hCap := primCap_isCanonical_le hzB
    have hS1 := Nat.le_trans (Nat.mul_le_mul_left cS hCap) (mul_primCapBound_le hB)
    have hB1 := Nat.le_trans (Nat.mul_le_mul_left cB hCap) (mul_primCapBound_le hB)
    have hH1 := Nat.le_trans (Nat.mul_le_mul_left cH hCap) (mul_primCapBound_le hB)
    exact ⟨Nat.le_trans hS (Nat.le_trans (Nat.add_le_add (nat_le_ble rfl) hS1) (by rw [Nat.add_comm]; exact mul_le_primUnitStep)),
      Nat.le_trans (by simpa [fcost_add_bulk_eq] using hb1) (Nat.le_trans hB1 mul_le_primUnitBulk),
      Nat.le_trans hH (Nat.le_trans (Nat.add_le_add (nat_le_ble rfl) hH1) (by rw [Nat.add_comm]; exact mul_le_primUnitHeap))⟩

@[expose] def sigMkPairPosSpec
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (pk1 pk2 : Bytes) : OracleComp (unifSpec + W) FgPoS := do
  let w1 ← emitPrim (.pow8 pk1)
  let w2 ← emitPrim (.pow8 pk2)
  pure (.pair pk1 pk2 w1 w2)

theorem eval_sigMkPairPosFn
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH)
    (tO : Nat) (S : Setup) (b : QueryBudget) (pk1 pk2 : Bytes) {fuel : Nat} (hFuel : 1 ≤ fuel) :
    EvalOk oracleSem (sigFProg tO S b) fuel sigMkPairPosFn.body
      (mkCalleeEnv [.bytes pk1, .bytes pk2]) (sigMkPairPosSpec emitPrim pk1 pk2)
      (fun pos e' c =>
        e' 0 = fgPoSToFVal pos ∧
        c.q ≤ 2 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          pk1.length ≤ maxB → pk2.length ≤ maxB →
          fgPoSBytesLe maxB pos ∧
          c.steps ≤ 2 * primUnitStep (cS + 2) maxB + 16 ∧
          c.bulk ≤ 2 * primUnitBulk cB maxB ∧
          c.heap ≤ 2 * primUnitHeap (cH + 3) maxB + 16)) := by
  obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' hFuel
  dsimp only [sigMkPairPosFn, seqList, sigMkPairPosSpec]
  refine evalOk_seq_k (eval_call_pow8_sig hO hC tO S b (fuel := f) 2 0 (mkCalleeEnv [.bytes pk1, .bytes pk2]) pk1 rfl) ?_
  intro w1 e1 c1 ⟨he1, hMem1, hq1, hb1⟩; subst he1
  refine evalOk_seq_k (eval_call_pow8_sig hO hC tO S b (fuel := f) 3 1
    (Function.update (mkCalleeEnv [.bytes pk1, .bytes pk2]) 2 (.bytes w1)) pk2 rfl) ?_
  intro w2 e2 c2 ⟨he2, hMem2, hq2, hb2⟩; subst he2
  refine evalOk_block (((envAgrees_mkCalleeEnv [.bytes pk1, .bytes pk2]).update 2 (.bytes w1)).update 3 (.bytes w2)) rfl rfl fun e3 hA3 => ?_
  refine ⟨hA3.get 0 rfl, by simpa [fcost_add_q_eq] using Nat.add_le_add hq1 hq2, fun {maxB} hShort hB hp1 hp2 => ?_⟩
  have hw1 : w1.length ≤ 2 ^ 14 := shortAns_pow8_len (hShort (.pow8 pk1) w1 hMem1)
  have hw2 : w2.length ≤ 2 ^ 14 := shortAns_pow8_len (hShort (.pow8 pk2) w2 hMem2)
  rcases hb1 hB hp1 with ⟨hs1, hbk1, hh1⟩; rcases hb2 hB hp2 with ⟨hs2, hbk2, hh2⟩
  exact ⟨⟨hp1, hp2, hw1, le_maxB_of_le_2pow14 hw1 hB, hw2, le_maxB_of_le_2pow14 hw2 hB⟩,
    by simp only [fcost_add_steps_eq]
       exact Nat.le_trans (Nat.add_le_add hs1 (Nat.add_le_add_right hs2 6))
         (linLe_sound [primUnitStep (cS + 2) maxB] (lv 0 + 2 + (lv 0 + 2 + 6)) (ls 2 0 + 16) rfl),
    by simp only [fcost_add_bulk_eq, Nat.add_zero]
       exact Nat.le_trans (Nat.add_le_add hbk1 hbk2) (linLe_sound [primUnitBulk cB maxB] (lv 0 + lv 0) (ls 2 0) rfl),
    by simp only [fcost_add_heap_eq]
       exact Nat.le_trans (Nat.add_le_add hh1 (Nat.add_le_add_right hh2 9))
         (linLe_sound [primUnitHeap (cH + 3) maxB] (lv 0 + 2 + (lv 0 + 2 + 9)) (ls 2 0 + 16) rfl)⟩

@[expose] def sigComputePosSpec
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (sk1 sk2 pk1 pk2 : Bytes) : OracleComp (unifSpec + W) FgPoS :=
  if !sk1.isEmpty then do
    let z ← emitPrim (.x25519 sk1 pk2)
    sigMkSecretPosSpec emitPrim z
  else if !sk2.isEmpty then do
    let z ← emitPrim (.x25519 sk2 pk1)
    sigMkSecretPosSpec emitPrim z
  else
    sigMkPairPosSpec emitPrim pk1 pk2

private theorem eval_sigComputePos_x25519_branch
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH)
    (tO : Nat) (S : Setup) (b : QueryBudget) {f : Nat} (env : FEnv)
    (skVar pkVar : Nat) (sk pk : Bytes)
    (hsk : env skVar = .bytes sk) (hpk : env pkVar = .bytes pk) :
    EvalOk oracleSem (sigFProg tO S b) (f + 2)
      (.seq (.call 4 (cryptoBaseId + idPrimX25519) [skVar, pkVar]) (.call 0 idSigMkSecretPos [4]))
      env (emitPrim (.x25519 sk pk) >>= fun z => sigMkSecretPosSpec emitPrim z)
      (fun pos e' c =>
        e' 0 = fgPoSToFVal pos ∧
        c.q ≤ 2 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          sk.length ≤ maxB → pk.length ≤ maxB →
          fgPoSBytesLe maxB pos ∧
          c.steps ≤ 2 * primUnitStep (cS + 2) maxB + 8 ∧
          c.bulk ≤ 2 * primUnitBulk cB maxB ∧
          c.heap ≤ 2 * primUnitHeap (cH + 3) maxB + 8)) := by
  refine evalOk_seq_k (eval_call_x25519_sig hO hC tO S b (fuel := f + 1) 4 skVar pkVar env sk pk hsk hpk) ?_
  intro z e1 c1 ⟨he1, hMem, hq1, hb1⟩; subst he1
  refine EvalOk.call (sigFProg_get_mkSecretPos tO S b) rfl ?_
  rw [show [4].map (Function.update env 4 (.bytes z)) = [.bytes z] from rfl]
  refine (eval_sigMkSecretPosFn hO hC tO S b z (fuel := f + 1) (Nat.succ_le_succ (Nat.zero_le f))).conseq rfl ?_
  intro pos e0 c0 ⟨hRet, ⟨ok, hPos⟩, hq2, _, _, _, _, hb2⟩; subst hPos
  simp only [Function.update_self, fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq,
    fcost_add_heap_eq, Nat.zero_add, List.length_cons, List.length_nil]
  refine ⟨hRet, Nat.add_le_add hq1 hq2, fun {maxB} hShort hB hskL hpkL => ?_⟩
  have hz14 : z.length ≤ 2 ^ 14 := shortAns_x25519_len (hShort (.x25519 sk pk) z hMem)
  rcases hb1 hB hskL hpkL with ⟨hs1, hbk1, hh1⟩
  rcases hb2 hB (le_maxB_of_le_2pow14 hz14 hB) with ⟨hs2, hbk2, hh2⟩
  have hs1' : c1.steps ≤ primUnitStep (cS + 2) maxB :=
    Nat.le_trans hs1 (Nat.le_trans (Nat.add_le_add_right (nat_le_ble rfl) _) (by rw [Nat.add_comm]; exact mul_le_primUnitStep))
  have hh1' : c1.heap ≤ primUnitHeap (cH + 3) maxB :=
    Nat.le_trans hh1 (Nat.le_trans (Nat.add_le_add_right (nat_le_ble rfl) _) (by rw [Nat.add_comm]; exact mul_le_primUnitHeap))
  exact ⟨⟨hz14, le_maxB_of_le_2pow14 hz14 hB⟩,
    Nat.le_trans (Nat.add_le_add hs1' (Nat.add_le_add_left hs2 3))
      (linLe_sound [primUnitStep (cS + 2) maxB] (lv 0 + (3 + lv 0)) (ls 2 0 + 8) rfl),
    Nat.le_trans (Nat.add_le_add (Nat.le_trans hbk1 mul_le_primUnitBulk) hbk2)
      (linLe_sound [primUnitBulk cB maxB] (lv 0 + lv 0) (ls 2 0) rfl),
    Nat.le_trans (Nat.add_le_add hh1' hh2)
      (linLe_sound [primUnitHeap (cH + 3) maxB] (lv 0 + lv 0) (ls 2 0 + 8) rfl)⟩

theorem eval_sigComputePosFn
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH)
    (tO : Nat) (S : Setup) (b : QueryBudget) (sk1 sk2 pk1 pk2 : Bytes)
    {fuel : Nat} (hFuel : 2 ≤ fuel) :
    EvalOk oracleSem (sigFProg tO S b) fuel sigComputePosFn.body
      (mkCalleeEnv [.bytes sk1, .bytes sk2, .bytes pk1, .bytes pk2])
      (sigComputePosSpec emitPrim sk1 sk2 pk1 pk2)
      (fun pos e' c =>
        e' 0 = fgPoSToFVal pos ∧
        c.q ≤ 2 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          sk1.length ≤ maxB → sk2.length ≤ maxB → pk1.length ≤ maxB → pk2.length ≤ maxB →
          fgPoSBytesLe maxB pos ∧
          c.steps ≤ 2 * primUnitStep (cS + 2) maxB + 32 ∧
          c.bulk ≤ 2 * primUnitBulk cB maxB ∧
          c.heap ≤ 2 * primUnitHeap (cH + 3) maxB + 32)) := by
  obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' hFuel
  unfold sigComputePosFn sigComputePosSpec; dsimp only [seqList]
  refine evalOk_peel (n := 3) (envAgrees_mkCalleeEnv _) rfl fun e1 hA1 => ?_
  cases sk1 with
  | cons x xs =>
      rw [ite_eq_left (by simp)]
      refine EvalOk.ifTrue_false (hA1.get 6 rfl) ?_
      refine (eval_sigComputePos_x25519_branch hO hC tO S b (f := f) e1 0 3 (x :: xs) pk2
        (hA1.get 0 rfl) (hA1.get 3 rfl)).conseq rfl fun pos e' c' ⟨hRet, hq, hb⟩ => ?_
      simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq, Nat.zero_add, ← Nat.add_assoc]
      exact ⟨hRet, hq, fun hShort hB hs1 _ _ hp2 =>
        let ⟨hPos, hs, hbk, hh⟩ := hb hShort hB hs1 hp2
        ⟨hPos, nat_add_const_le (Nat.le_refl 4) hs rfl, hbk, nat_add_const_le (Nat.le_refl 6) hh rfl⟩⟩
  | nil =>
      rw [ite_eq_right (by simp)]
      refine EvalOk.ifTrue_true (hA1.get 6 rfl) ?_
      refine evalOk_peel (n := 2) hA1 rfl fun e2 hA2 => ?_
      cases sk2 with
      | cons y ys =>
          rw [ite_eq_left (by simp)]
          refine EvalOk.ifTrue_false (hA2.get 6 rfl) ?_
          refine (eval_sigComputePos_x25519_branch hO hC tO S b (f := f) e2 1 2 (y :: ys) pk1
            (hA2.get 1 rfl) (hA2.get 2 rfl)).conseq rfl fun pos e' c' ⟨hRet, hq, hb⟩ => ?_
          simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq, Nat.zero_add, ← Nat.add_assoc]
          exact ⟨hRet, hq, fun hShort hB _ hs2 hp1 _ =>
            let ⟨hPos, hs, hbk, hh⟩ := hb hShort hB hs2 hp1
            ⟨hPos, nat_add_const_le (Nat.le_refl 7) hs rfl, hbk, nat_add_const_le (Nat.le_refl 10) hh rfl⟩⟩
      | nil =>
          rw [ite_eq_right (by simp)]
          refine EvalOk.ifTrue_true (hA2.get 6 rfl) (evalOk_call_regs (sigFProg_get_mkPairPos tO S b) rfl hA2 rfl ?_)
          refine (eval_sigMkPairPosFn hO hC tO S b pk1 pk2 (fuel := f + 1) (Nat.succ_le_succ (Nat.zero_le f))).conseq rfl
            fun pos e0 c0 ⟨hRet, hq, hb⟩ => ?_
          simp only [Function.update_self, fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq,
            fcost_add_heap_eq, Nat.zero_add, List.length_cons, List.length_nil, ← Nat.add_assoc]
          exact ⟨hRet, hq, fun hShort hB _ _ hp1 hp2 =>
            let ⟨hPos, hs, hbk, hh⟩ := hb hShort hB hp1 hp2
            ⟨hPos, nat_add_const_le (Nat.le_refl 11) hs rfl, hbk, nat_add_const_le (Nat.le_refl 10) hh rfl⟩⟩

/-! ## 3. `sigDdhEqFn` (Factored `pair/pair` & `mixed` Helpers) -/

@[expose] def sigDdhEqSpec
    (emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool) :
    FgPoS → FgPoS → OracleComp (unifSpec + W) Bool
  | .secret z1 _, .secret z2 _ => pure (z1 == z2)
  | .secret z c, .pair pk1 pk2 _ _ => if c then guardDdhSpec emitDdh pk1 pk2 z else pure false
  | .pair pk1 pk2 _ _, .secret z c => if c then guardDdhSpec emitDdh pk1 pk2 z else pure false
  | .pair _ _ w1 w2, .pair _ _ w3 w4 =>
      pure ((w1 == w3 && w2 == w4) || (w1 == w4 && w2 == w3))

private theorem eval_sigDdhEq_mixed
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hDdh : DdhCostBounded qCostDdh cS cB cH)
    (tO : Nat) (S : Setup) (b : QueryBudget) {f : Nat}
    (env : FEnv) (sVar pVar : Nat) (hS9 : sVar ≠ 9) (hS10 : sVar ≠ 10) (hP9 : pVar ≠ 9)
    (z pk1 pk2 w1 w2 : Bytes) (ok : Bool)
    (hSec : env sVar = .tuple [.bytes z, .bool ok])
    (hPair : env pVar = .tuple [.bytes pk1, .bytes pk2, .bytes w1, .bytes w2]) :
    EvalOk oracleSem (sigFProg tO S b) (f + 1)
      (seqList [.getField 9 sVar 1,
        .ifTrue 9 (seqList [.getField 9 pVar 0, .getField 10 pVar 1, .getField sVar sVar 0,
          .call 0 idSigGuardDdh [9, 10, sVar]]) (.constBool 0 false)])
      env (if ok then guardDdhSpec emitDdh pk1 pk2 z else pure false)
      (fun eq e' c =>
        e' 0 = .bool eq ∧ c.q ≤ 1 ∧
        c.steps ≤ 1740 * cS + 44 ∧ c.bulk ≤ 1740 * cB ∧ c.heap ≤ 1740 * cH + 52) := by
  dsimp only [seqList]
  have hPre1 : evalPureBlock (.getField 9 sVar 1) env = some (Function.update env 9 (.bool ok), { steps := 1 }) := by
    simp [evalPureBlock, FunVM.Syntax.evalPureAtom, hSec]
  refine EvalOk.seq_pureBlock hPre1 ?_
  cases ok with
  | false =>
      rw [ite_eq_right (by simp)]
      refine EvalOk.ifTrue_false (by simp) (evalOk_block EnvAgrees.nil rfl rfl fun e' hA' =>
        ⟨hA'.get 0 rfl, Nat.zero_le 1, nat_le_const_add (Nat.le_refl _) rfl, Nat.zero_le _, nat_le_const_add (Nat.le_refl _) rfl⟩)
  | true =>
      rw [ite_eq_left (by simp)]
      refine EvalOk.ifTrue_true (by simp) ?_
      have hG1 : evalPureBlock (.getField 9 pVar 0) (Function.update env 9 (.bool true)) =
          some (Function.update (Function.update env 9 (.bool true)) 9 (.bytes pk1), { steps := 1 }) := by
        simp [evalPureBlock, FunVM.Syntax.evalPureAtom, hP9, hPair]
      refine EvalOk.seq_pureBlock hG1 ?_
      have hG2 : evalPureBlock (.getField 10 pVar 1) (Function.update (Function.update env 9 (.bool true)) 9 (.bytes pk1)) =
          some (Function.update (Function.update (Function.update env 9 (.bool true)) 9 (.bytes pk1)) 10 (.bytes pk2), { steps := 1 }) := by
        simp [evalPureBlock, FunVM.Syntax.evalPureAtom, hP9, hPair]
      refine EvalOk.seq_pureBlock hG2 ?_
      have hG3 : evalPureBlock (.getField sVar sVar 0) (Function.update (Function.update (Function.update env 9 (.bool true)) 9 (.bytes pk1)) 10 (.bytes pk2)) =
          some (Function.update (Function.update (Function.update (Function.update env 9 (.bool true)) 9 (.bytes pk1)) 10 (.bytes pk2)) sVar (.bytes z), { steps := 1 }) := by
        simp [evalPureBlock, FunVM.Syntax.evalPureAtom, hS9, hS10, hSec]
      refine EvalOk.seq_pureBlock hG3 (EvalOk.call (sigFProg_get_guardDdh tO S b) rfl ?_)
      rw [show [9, 10, sVar].map _ = [.bytes pk1, .bytes pk2, .bytes z] by simp [Ne.symm hS9, Ne.symm hS10]]
      refine (eval_guardDdhOracle_ok hO hDdh (sigFProg tO S b) f pk1 pk2 z).conseq rfl fun eq e0 c0 ⟨hRet, hq, hs, hbk, hh⟩ => ?_
      simp only [Function.update_self, fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq,
        fcost_add_heap_eq, Nat.zero_add, List.length_cons, List.length_nil, ← Nat.add_assoc]
      exact ⟨hRet, hq, by rw [Nat.add_comm 32] at hs; exact nat_add_const_le (Nat.le_refl 10) hs rfl, hbk,
        by rw [Nat.add_comm 50] at hh; exact Nat.le_trans hh (Nat.add_le_add_left (nat_le_ble rfl) _)⟩

private theorem eval_sigDdhEq_pairPair {p : FProg} (fuel : Nat) (env : FEnv)
    (p1 p2 w1 w2 p3 p4 w3 w4 : Bytes)
    (h7 : env 7 = .tuple [.bytes p1, .bytes p2, .bytes w1, .bytes w2])
    (h8 : env 8 = .tuple [.bytes p3, .bytes p4, .bytes w3, .bytes w4]) :
    EvalOk oracleSem p fuel
      (seqList [
        .getField 2 7 2, .getField 3 7 3, .getField 4 8 2, .getField 5 8 3,
        .bytesEq 6 2 4, .ifTrue 6 (.bytesEq 6 3 5) .skip,
        .ifTrue 6 (.constBool 0 true)
          (seqList [.bytesEq 9 2 5, .ifTrue 9 (.bytesEq 9 3 4) .skip, .mov 0 9])])
      env (pure ((w1 == w3 && w2 == w4) || (w1 == w4 && w2 == w3)))
      (fun eq e' c =>
        e' 0 = .bool eq ∧ c.q = 0 ∧ c.steps ≤ 20 ∧
        c.bulk ≤ 2 * (w1.length + w2.length) ∧ c.heap ≤ 16) := by
  dsimp only [seqList]
  have hA0 : EnvAgrees env [(7, .tuple [.bytes p1, .bytes p2, .bytes w1, .bytes w2]),
      (8, .tuple [.bytes p3, .bytes p4, .bytes w3, .bytes w4])] := .cons h7 (.cons h8 .nil)
  have hM13 : min w1.length w3.length ≤ w1.length := Nat.min_le_left _ _
  have hM24 : min w2.length w4.length ≤ w2.length := Nat.min_le_left _ _
  have hM14 : min w1.length w4.length ≤ w1.length := Nat.min_le_left _ _
  have hM23 : min w2.length w3.length ≤ w2.length := Nat.min_le_left _ _
  refine evalOk_peel (n := 5) hA0 rfl fun e1 hA1 => ?_
  cases h13 : (w1 == w3) with
  | false =>
      have hA1' := hA1.rebind_bool 6 rfl h13
      refine evalOk_peel (n := 1) hA1' rfl fun e2 hA2 => ?_
      refine EvalOk.ifTrue_false (hA2.get 6 rfl) (evalOk_peel (n := 1) hA2 rfl fun e3 hA3 => ?_)
      cases h14 : (w1 == w4) with
      | false =>
          have hA3' := hA3.rebind_bool 9 rfl h14
          refine evalOk_block hA3' rfl rfl fun e4 hA4 =>
            ⟨hA4.get 0 rfl, rfl, nat_le_ble rfl,
             by simp only [fcost_add_bulk_eq, Nat.zero_add, Nat.add_zero, Nat.mul_add]
                exact Nat.le_trans (Nat.add_le_add hM13 hM14) (linLe_sound [w1.length, w2.length] (lv 0 + lv 0) (ls 2 0 + ls 2 1) rfl),
             nat_le_ble rfl⟩
      | true =>
          have hA3' := hA3.rebind_bool 9 rfl h14
          refine evalOk_block hA3' rfl rfl fun e4 hA4 =>
            ⟨hA4.get 0 rfl, rfl, nat_le_ble rfl,
             by simp only [fcost_add_bulk_eq, Nat.zero_add, Nat.add_zero, Nat.mul_add]
                exact Nat.le_trans (Nat.add_le_add hM13 (Nat.add_le_add hM14 hM23))
                  (linLe_sound [w1.length, w2.length] (lv 0 + (lv 0 + lv 1)) (ls 2 0 + ls 2 1) rfl),
             nat_le_ble rfl⟩
  | true =>
      have hA1' := hA1.rebind_bool 6 rfl h13
      refine evalOk_peel (n := 1) hA1' rfl fun e2 hA2 => ?_
      cases h24 : (w2 == w4) with
      | true =>
          have hA2' := hA2.rebind_bool 6 rfl h24
          refine evalOk_block hA2' rfl rfl fun e3 hA3 =>
            ⟨hA3.get 0 rfl, rfl, nat_le_ble rfl,
             by simp only [fcost_add_bulk_eq, Nat.zero_add, Nat.add_zero, Nat.mul_add]
                exact Nat.le_trans (Nat.add_le_add hM13 hM24)
                  (linLe_sound [w1.length, w2.length] (lv 0 + lv 1) (ls 2 0 + ls 2 1) rfl),
             nat_le_ble rfl⟩
      | false =>
          have hA2' := hA2.rebind_bool 6 rfl h24
          refine EvalOk.ifTrue_false (hA2'.get 6 rfl) (evalOk_peel (n := 1) hA2' rfl fun e3 hA3 => ?_)
          cases h14 : (w1 == w4) with
          | false =>
              have hA3' := hA3.rebind_bool 9 rfl h14
              refine evalOk_block hA3' rfl rfl fun e4 hA4 =>
                ⟨hA4.get 0 rfl, rfl, nat_le_ble rfl,
                 by simp only [fcost_add_bulk_eq, Nat.zero_add, Nat.add_zero, Nat.mul_add]
                    exact Nat.le_trans (Nat.add_le_add hM13 (Nat.add_le_add hM24 hM14))
                      (linLe_sound [w1.length, w2.length] (lv 0 + (lv 1 + lv 0)) (ls 2 0 + ls 2 1) rfl),
                 nat_le_ble rfl⟩
          | true =>
              have hA3' := hA3.rebind_bool 9 rfl h14
              refine evalOk_block hA3' rfl rfl fun e4 hA4 =>
                ⟨hA4.get 0 rfl, rfl, nat_le_ble rfl,
                 by simp only [fcost_add_bulk_eq, Nat.zero_add, Nat.add_zero, Nat.mul_add]
                    exact Nat.le_trans (Nat.add_le_add hM13 (Nat.add_le_add hM24 (Nat.add_le_add hM14 hM23)))
                      (linLe_sound [w1.length, w2.length] (lv 0 + (lv 1 + (lv 0 + lv 1))) (ls 2 0 + ls 2 1) rfl),
                 nat_le_ble rfl⟩

theorem eval_sigDdhEqFn
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hDdh : DdhCostBounded qCostDdh cS cB cH)
    (tO : Nat) (S : Setup) (b : QueryBudget) (p1 p2 : FgPoS)
    {fuel : Nat} (hFuel : 1 ≤ fuel) :
    EvalOk oracleSem (sigFProg tO S b) fuel sigDdhEqFn.body
      (mkCalleeEnv [fgPoSToFVal p1, fgPoSToFVal p2]) (sigDdhEqSpec emitDdh p1 p2)
      (fun eq e' c =>
        e' 0 = .bool eq ∧ c.q ≤ 1 ∧
        c.steps ≤ ddhUnitStep cS ∧ c.bulk ≤ ddhUnitBulk cB + posBulkCap p1 ∧
        c.heap ≤ ddhUnitHeap cH) := by
  obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' hFuel
  have hMixFinish : ∀ {X : Nat} {eq : Bool} {e' : FEnv} {c' : FCost},
      (e' 0 = .bool eq ∧ c'.q ≤ 1 ∧ c'.steps ≤ 1740 * cS + 44 ∧ c'.bulk ≤ 1740 * cB ∧
        c'.heap ≤ 1740 * cH + 52) →
      e' 0 = .bool eq ∧
      ({ } + { steps := 1, heap := 2 } + { steps := 1, heap := 2 } + { steps := 1, heap := 2 } +
        { steps := 1, heap := 2 } + { steps := 1, heap := 2 } + { steps := 1 } + { steps := 1 } +
        ({ steps := 1 } + ({ steps := 1 } + c'))).q ≤ 1 ∧
      ({ } + { steps := 1, heap := 2 } + { steps := 1, heap := 2 } + { steps := 1, heap := 2 } +
        { steps := 1, heap := 2 } + { steps := 1, heap := 2 } + { steps := 1 } + { steps := 1 } +
        ({ steps := 1 } + ({ steps := 1 } + c'))).steps ≤ ddhUnitStep cS ∧
      ({ } + { steps := 1, heap := 2 } + { steps := 1, heap := 2 } + { steps := 1, heap := 2 } +
        { steps := 1, heap := 2 } + { steps := 1, heap := 2 } + { steps := 1 } + { steps := 1 } +
        ({ steps := 1 } + ({ steps := 1 } + c'))).bulk ≤ ddhUnitBulk cB + X ∧
      ({ } + { steps := 1, heap := 2 } + { steps := 1, heap := 2 } + { steps := 1, heap := 2 } +
        { steps := 1, heap := 2 } + { steps := 1, heap := 2 } + { steps := 1 } + { steps := 1 } +
        ({ steps := 1 } + ({ steps := 1 } + c'))).heap ≤ ddhUnitHeap cH := fun ⟨hRet, hq, hs, hbk, hh⟩ => by
    dsimp only [ddhUnitStep, ddhUnitBulk, ddhUnitHeap]
    simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq, Nat.zero_add, ← Nat.add_assoc]
    exact ⟨hRet, hq, nat_add_const_le (Nat.le_refl 9) hs rfl, Nat.le_trans hbk (Nat.le_add_right _ _),
      nat_add_const_le (Nat.le_refl 10) hh rfl⟩
  unfold sigDdhEqFn; dsimp only [seqList]
  cases p1 with
  | secret z1 c1 =>
    cases p2 with
    | secret z2 c2 =>
        dsimp only [sigDdhEqSpec, fgPoSToFVal, posBulkCap]
        refine evalOk_peel (n := 7) (envAgrees_mkCalleeEnv _) rfl fun e1 hA1 =>
          EvalOk.ifTrue_true (hA1.get 5 rfl) (EvalOk.ifTrue_true (hA1.get 6 rfl)
            (evalOk_block hA1 rfl rfl fun e' hA' => by
              dsimp only [ddhUnitStep, ddhUnitBulk, ddhUnitHeap]
              simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq, Nat.zero_add, Nat.add_zero]
              exact ⟨hA'.get 0 rfl, Nat.zero_le 1, nat_le_const_add (Nat.le_refl _) rfl,
                Nat.le_trans (Nat.min_le_left _ _) (Nat.le_add_left _ _), nat_le_const_add (Nat.le_refl _) rfl⟩))
    | pair pk1 pk2 w1 w2 =>
        dsimp only [sigDdhEqSpec, fgPoSToFVal]
        refine evalOk_peel (n := 7) (envAgrees_mkCalleeEnv _) rfl fun e1 hA1 =>
          EvalOk.ifTrue_true (hA1.get 5 rfl) (EvalOk.ifTrue_false (hA1.get 6 rfl)
            ((eval_sigDdhEq_mixed hO hDdh tO S b (f := f) e1 7 8 (by decide) (by decide) (by decide)
              z1 pk1 pk2 w1 w2 c1 (hA1.get 7 rfl) (hA1.get 8 rfl)).conseq rfl (fun _ _ _ h => hMixFinish h)))
  | pair pk1 pk2 w1 w2 =>
    cases p2 with
    | secret z2 c2 =>
        dsimp only [sigDdhEqSpec, fgPoSToFVal]
        refine evalOk_peel (n := 7) (envAgrees_mkCalleeEnv _) rfl fun e1 hA1 =>
          EvalOk.ifTrue_false (hA1.get 5 rfl) (EvalOk.ifTrue_true (hA1.get 6 rfl)
            ((eval_sigDdhEq_mixed hO hDdh tO S b (f := f) e1 8 7 (by decide) (by decide) (by decide)
              z2 pk1 pk2 w1 w2 c2 (hA1.get 8 rfl) (hA1.get 7 rfl)).conseq rfl (fun _ _ _ h => hMixFinish h)))
    | pair pk3 pk4 w3 w4 =>
        dsimp only [sigDdhEqSpec, fgPoSToFVal, posBulkCap]
        refine evalOk_peel (n := 7) (envAgrees_mkCalleeEnv _) rfl fun e1 hA1 =>
          EvalOk.ifTrue_false (hA1.get 5 rfl) (EvalOk.ifTrue_false (hA1.get 6 rfl)
            ((eval_sigDdhEq_pairPair (f + 1) e1 pk1 pk2 w1 w2 pk3 pk4 w3 w4 (hA1.get 7 rfl) (hA1.get 8 rfl)).conseq rfl
              fun eq e' c' ⟨hRet, hq, hs, hbk, hh⟩ => by
                dsimp only [ddhUnitStep, ddhUnitBulk, ddhUnitHeap]
                simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq, Nat.zero_add, ← Nat.add_assoc, hq]
                exact ⟨hRet, Nat.zero_le 1, nat_le_const_add (Nat.add_le_add_left hs 9) rfl,
                  Nat.le_trans hbk (Nat.le_add_left _ _), nat_le_const_add (Nat.add_le_add_left hh 10) rfl⟩))

/-! ## 4. `sigFgEntryMatchesFn` (Factored `opt4` Helper) -/

@[expose] def sigDdhEqOptSpec
    (emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool) :
    Option FgPoS → Option FgPoS → OracleComp (unifSpec + W) Bool
  | none, none => pure true
  | some p1, some p2 => sigDdhEqSpec emitDdh p1 p2
  | _, _ => pure false

@[expose] def sigFgEntryMatchesSpec
    (emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool)
    (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS) (ss : Bytes)
    (e : FgPatchEntry) : OracleComp (unifSpec + W) Bool := do
  if ss != e.ss then
    pure false
  else
    let b1 ← sigDdhEqSpec emitDdh pos1 e.pos1
    let b2 ← sigDdhEqSpec emitDdh pos2 e.pos2
    let b3 ← sigDdhEqSpec emitDdh pos3 e.pos3
    let b4 ← sigDdhEqOptSpec emitDdh pos4? e.pos4?
    pure (b1 && b2 && b3 && b4)

private def fgMatchCombineStmt : FStmt :=
  seqList [.ifTrue 9 (.mov 9 10) .skip, .ifTrue 9 (.mov 9 11) .skip,
    .ifTrue 9 (.mov 9 12) .skip, .mov 0 9]

private def fgMatchOpt4IfStmt : FStmt :=
  .ifTrue 12 (seqList [
    .constNat 7 0, .natOp 12 .eq 6 7,
    .ifTrue 12 (.constBool 12 true)
      (seqList [.getPay 6 3, .getPay 7 8, .call 12 idSigDdhEq [6, 7]]) ])
    (.constBool 12 false)

private def fgMatchOpt4Stmt : FStmt :=
  .seq (.getTag 6 3) (.seq (.getTag 7 8) (.seq (.natOp 12 .eq 6 7)
    (.seq fgMatchOpt4IfStmt fgMatchCombineStmt)))

private theorem eval_fgMatchCombine {p : FProg} (fuel : Nat) (eT : FEnv)
    (b1 b2 b3 b4 : Bool)
    (ht9 : eT 9 = .bool b1) (ht10 : eT 10 = .bool b2)
    (ht11 : eT 11 = .bool b3) (ht12 : eT 12 = .bool b4) :
    EvalOk oracleSem p fuel fgMatchCombineStmt eT (pure (b1 && b2 && b3 && b4))
      (fun eq e' c => e' 0 = .bool eq ∧ c.q = 0 ∧ c.steps ≤ 8 ∧ c.bulk = 0 ∧ c.heap = 0) := by
  have hA : EnvAgrees eT [(9, .bool b1), (10, .bool b2), (11, .bool b3), (12, .bool b4)] :=
    .cons ht9 (.cons ht10 (.cons ht11 (.cons ht12 .nil)))
  dsimp only [fgMatchCombineStmt, seqList]
  cases b1 with
  | false => exact evalOk_block hA rfl rfl fun _ hA' => ⟨hA'.get 0 rfl, rfl, nat_le_ble rfl, rfl, rfl⟩
  | true => cases b2 with
    | false => exact evalOk_block hA rfl rfl fun _ hA' => ⟨hA'.get 0 rfl, rfl, nat_le_ble rfl, rfl, rfl⟩
    | true => cases b3 with
      | false => exact evalOk_block hA rfl rfl fun _ hA' => ⟨hA'.get 0 rfl, rfl, nat_le_ble rfl, rfl, rfl⟩
      | true => cases b4 <;> exact evalOk_block hA rfl rfl fun _ hA' => ⟨hA'.get 0 rfl, rfl, nat_le_ble rfl, rfl, rfl⟩

private theorem eval_sigFgEntryMatches_opt4
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hDdh : DdhCostBounded qCostDdh cS cB cH)
    (tO : Nat) (S : Setup) (b : QueryBudget) {f : Nat}
    (env : FEnv) (pos4? e4? : Option FgPoS) (b1 b2 b3 : Bool)
    (h3 : env 3 = optToFVal fgPoSToFVal pos4?)
    (h8 : env 8 = optToFVal fgPoSToFVal e4?)
    (h9 : env 9 = .bool b1) (h10 : env 10 = .bool b2) (h11 : env 11 = .bool b3) :
    EvalOk oracleSem (sigFProg tO S b) (f + 2) fgMatchOpt4Stmt env
      (sigDdhEqOptSpec emitDdh pos4? e4? >>= fun b4 => pure (b1 && b2 && b3 && b4))
      (fun eq e' c =>
        e' 0 = .bool eq ∧ c.q ≤ 1 ∧ c.steps ≤ ddhUnitStep cS + 24 ∧
        c.bulk ≤ ddhUnitBulk cB + optPosBulkCap pos4? ∧
        c.heap ≤ ddhUnitHeap cH + 14) := by
  have hA0 : EnvAgrees env [(3, optToFVal fgPoSToFVal pos4?), (8, optToFVal fgPoSToFVal e4?),
      (9, .bool b1), (10, .bool b2), (11, .bool b3)] :=
    .cons h3 (.cons h8 (.cons h9 (.cons h10 (.cons h11 .nil))))
  have finishCombine : ∀ (b4 : Bool) (e1 : FEnv) (c1 : FCost),
      e1 9 = .bool b1 → e1 10 = .bool b2 → e1 11 = .bool b3 → e1 12 = .bool b4 →
      c1.q = 0 → c1.bulk = 0 → c1.steps ≤ 16 → c1.heap ≤ 14 →
      EvalOk oracleSem (sigFProg tO S b) (f + 2) fgMatchCombineStmt e1
        (pure b4 >>= fun b4' => pure (b1 && b2 && b3 && b4'))
        (fun eq e' c => e' 0 = .bool eq ∧ (c1 + c).q ≤ 1 ∧ (c1 + c).steps ≤ ddhUnitStep cS + 24 ∧
          (c1 + c).bulk ≤ ddhUnitBulk cB + optPosBulkCap pos4? ∧ (c1 + c).heap ≤ ddhUnitHeap cH + 14) :=
    fun b4 e1 c1 he9 he10 he11 he12 hq1 hbk1 hs1 hh1 => by
      rw [pure_bind]
      refine (eval_fgMatchCombine (f + 2) e1 b1 b2 b3 b4 he9 he10 he11 he12).conseq rfl fun eq e' c' ⟨hRet, hq, hs, hbk, hh⟩ => by
        simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq, hq1, hq, hbk1, hbk, hh, Nat.add_zero]
        exact ⟨hRet, Nat.zero_le 1, Nat.le_trans (Nat.add_le_add hs1 hs) (Nat.le_add_left 24 _), Nat.zero_le _, Nat.le_trans hh1 (Nat.le_add_left 14 _)⟩
  unfold fgMatchOpt4Stmt fgMatchOpt4IfStmt; dsimp only [seqList]
  cases pos4? with
  | none => cases e4? with
    | none =>
      refine evalOk_peel (n := 4) hA0 rfl fun e1 hA1 =>
        finishCombine true e1 _ (hA1.get 9 rfl) (hA1.get 10 rfl) (hA1.get 11 rfl) (hA1.get 12 rfl) rfl rfl (nat_le_ble rfl) (nat_le_ble rfl)
    | some _ =>
      refine evalOk_peel (n := 4) hA0 rfl fun e1 hA1 =>
        finishCombine false e1 _ (hA1.get 9 rfl) (hA1.get 10 rfl) (hA1.get 11 rfl) (hA1.get 12 rfl) rfl rfl (nat_le_ble rfl) (nat_le_ble rfl)
  | some p4 => cases e4? with
    | none =>
      refine evalOk_peel (n := 4) hA0 rfl fun e1 hA1 =>
        finishCombine false e1 _ (hA1.get 9 rfl) (hA1.get 10 rfl) (hA1.get 11 rfl) (hA1.get 12 rfl) rfl rfl (nat_le_ble rfl) (nat_le_ble rfl)
    | some e4 =>
      dsimp only [sigDdhEqOptSpec, optPosBulkCap]
      refine evalOk_peel (n := 3) hA0 rfl fun e1 hA1 => ?_
      have hIf : EvalOk oracleSem (sigFProg tO S b) (f + 2) fgMatchOpt4IfStmt e1 (sigDdhEqSpec emitDdh p4 e4)
          (fun b4 e2 c2 => e2 9 = .bool b1 ∧ e2 10 = .bool b2 ∧ e2 11 = .bool b3 ∧ e2 12 = .bool b4 ∧
            c2.q ≤ 1 ∧ c2.steps ≤ ddhUnitStep cS + 10 ∧ c2.bulk ≤ ddhUnitBulk cB + posBulkCap p4 ∧
            c2.heap ≤ ddhUnitHeap cH + 4) := by
        unfold fgMatchOpt4IfStmt; dsimp only [seqList]
        refine EvalOk.ifTrue_true (hA1.get 12 rfl) (evalOk_peel (n := 2) hA1 rfl fun e2 hA2 =>
          EvalOk.ifTrue_false (hA2.get 12 rfl) (evalOk_peel (n := 2) hA2 rfl fun e3 hA3 =>
            evalOk_call_regs (sigFProg_get_ddhEq tO S b) rfl hA3 rfl ?_))
        refine (eval_sigDdhEqFn hO hDdh tO S b p4 e4 (fuel := f + 1) (Nat.succ_le_succ (Nat.zero_le f))).conseq rfl
          fun b4 e0 c0 ⟨hRet, hq, hs, hbk, hh⟩ => by
            simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
              Nat.zero_add, List.length_cons, List.length_nil, ← Nat.add_assoc]
            exact ⟨by rw [Function.update_of_ne (by decide)]; exact hA3.get 9 rfl,
              by rw [Function.update_of_ne (by decide)]; exact hA3.get 10 rfl,
              by rw [Function.update_of_ne (by decide)]; exact hA3.get 11 rfl,
              by rw [Function.update_self, hRet], hq,
              by rw [Nat.add_comm 10]; exact Nat.add_le_add_right hs 10, hbk,
              by rw [Nat.add_comm 4]; exact Nat.add_le_add_right hh 4⟩
      refine evalOk_seq_k hIf fun b4 e2 c2 ⟨he29, he210, he211, he212, hq2, hs2, hbk2, hh2⟩ =>
        (eval_fgMatchCombine (f + 2) e2 b1 b2 b3 b4 he29 he210 he211 he212).conseq rfl fun eq e3 c3 ⟨hRet, hq3, hs3, hbk3, hh3⟩ => by
          simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq, Nat.zero_add, Nat.add_zero, hq3, hbk3, hh3]
          exact ⟨hRet, hq2,
            Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hs2 hs3) 3)
              (linLe_sound [ddhUnitStep cS] (3 + (lv 0 + 10 + 8)) (lv 0 + 24) rfl),
            hbk2, nat_add_const_le (Nat.le_refl 6) hh2 rfl⟩

private theorem eval_call_ddhEq_slot
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hDdh : DdhCostBounded qCostDdh cS cB cH)
    (tO : Nat) (S : Setup) (b : QueryBudget) {f : Nat}
    (env : FEnv) (dst arg : Nat) (pos ePos : FgPoS)
    (hArg : env arg = fgPoSToFVal pos) (h8 : env 8 = fgPoSToFVal ePos) :
    EvalOk oracleSem (sigFProg tO S b) (f + 2)
      (.call dst idSigDdhEq [arg, 8]) env (sigDdhEqSpec emitDdh pos ePos)
      (fun eq e' c =>
        e' = Function.update env dst (.bool eq) ∧ c.q ≤ 1 ∧
        c.steps ≤ ddhUnitStep cS + 4 ∧ c.bulk ≤ ddhUnitBulk cB + posBulkCap pos ∧
        c.heap ≤ ddhUnitHeap cH) := by
  refine EvalOk.call (sigFProg_get_ddhEq tO S b) rfl ?_
  rw [show [arg, 8].map env = [fgPoSToFVal pos, fgPoSToFVal ePos] by simp [hArg, h8]]
  refine (eval_sigDdhEqFn hO hDdh tO S b pos ePos (fuel := f + 1) (Nat.succ_le_succ (Nat.zero_le f))).conseq rfl
    fun eq e0 c0 ⟨hRet, hq, hs, hbk, hh⟩ => by
      simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq, Nat.zero_add, List.length_cons, List.length_nil]
      exact ⟨by rw [hRet], hq, by rw [Nat.add_comm 4]; exact Nat.add_le_add_right hs 4, hbk, hh⟩

theorem eval_sigFgEntryMatchesFn
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hDdh : DdhCostBounded qCostDdh cS cB cH)
    (tO : Nat) (S : Setup) (b : QueryBudget)
    (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS) (ss : Bytes) (e : FgPatchEntry)
    {fuel : Nat} (hFuel : 2 ≤ fuel) :
    EvalOk oracleSem (sigFProg tO S b) fuel sigFgEntryMatchesFn.body
      (mkCalleeEnv [fgPoSToFVal pos1, fgPoSToFVal pos2, fgPoSToFVal pos3,
        optToFVal fgPoSToFVal pos4?, .bytes ss, fgPatchEntryToFVal e])
      (sigFgEntryMatchesSpec emitDdh pos1 pos2 pos3 pos4? ss e)
      (fun eq e' c =>
        e' 0 = .bool eq ∧ c.q ≤ 4 ∧
        c.steps ≤ 4 * ddhUnitStep cS + 48 ∧
        c.bulk ≤ 4 * ddhUnitBulk cB + fgMatchBulkCap pos1 pos2 pos3 pos4? ss ∧
        c.heap ≤ 4 * ddhUnitHeap cH + 24) := by
  obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' hFuel
  unfold sigFgEntryMatchesFn sigFgEntryMatchesSpec; dsimp only [seqList]
  have hMinSs : min ss.length e.ss.length ≤ ss.length := Nat.min_le_left _ _
  refine evalOk_peel (n := 2) (envAgrees_mkCalleeEnv _) rfl fun e1 hA1 => ?_
  cases hSs : (ss == e.ss) with
  | false =>
      have hNe : (ss != e.ss) = true := by simp [bne, hSs]
      rw [ite_eq_left (by simp [hNe])]
      refine EvalOk.ifTrue_false (hA1.get_bool 7 rfl hSs) (evalOk_block hA1 rfl rfl fun e' hA' => by
        dsimp only [fgMatchBulkCap]
        simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq, Nat.zero_add, Nat.add_zero]
        exact ⟨hA'.get 0 rfl, Nat.zero_le 4, nat_le_const_add (Nat.le_refl _) rfl,
          Nat.le_trans hMinSs (linLe_sound [ss.length, posBulkCap pos1, posBulkCap pos2, posBulkCap pos3, optPosBulkCap pos4?, ddhUnitBulk cB]
            (lv 0) (ls 4 5 + (lv 0 + lv 1 + lv 2 + lv 3 + lv 4)) rfl),
          nat_le_const_add (Nat.le_refl _) rfl⟩)
  | true =>
      have hEq : (ss != e.ss) = false := by simp [bne, hSs]
      rw [ite_eq_right (by simp [hEq])]
      refine EvalOk.ifTrue_true (hA1.get_bool 7 rfl hSs) (evalOk_peel (n := 1) hA1 rfl fun e1a hA1a => ?_)
      refine evalOk_seq_k (eval_call_ddhEq_slot hO hDdh tO S b (f := f) e1a 9 0 pos1 e.pos1 (hA1a.get 0 rfl) (hA1a.get 8 rfl))
        fun b1 e2 c2 ⟨he2, hq2, hs2, hbk2, hh2⟩ => ?_
      refine evalOk_peel (n := 1) (he2 ▸ hA1a.update 9 (.bool b1)) rfl fun e2a hA2a => ?_
      refine evalOk_seq_k (eval_call_ddhEq_slot hO hDdh tO S b (f := f) e2a 10 1 pos2 e.pos2 (hA2a.get 1 rfl) (hA2a.get 8 rfl))
        fun b2 e3 c3 ⟨he3, hq3, hs3, hbk3, hh3⟩ => ?_
      refine evalOk_peel (n := 1) (he3 ▸ hA2a.update 10 (.bool b2)) rfl fun e3a hA3a => ?_
      refine evalOk_seq_k (eval_call_ddhEq_slot hO hDdh tO S b (f := f) e3a 11 2 pos3 e.pos3 (hA3a.get 2 rfl) (hA3a.get 8 rfl))
        fun b3 e4 c4 ⟨he4, hq4, hs4, hbk4, hh4⟩ => ?_
      refine evalOk_peel (n := 1) (he4 ▸ hA3a.update 11 (.bool b3)) rfl fun e4a hA4a => ?_
      refine (eval_sigFgEntryMatches_opt4 hO hDdh tO S b (f := f) e4a pos4? e.pos4? b1 b2 b3
        (hA4a.get 3 rfl) (hA4a.get 8 rfl) (hA4a.get 9 rfl) (hA4a.get 10 rfl) (hA4a.get 11 rfl)).conseq rfl
        fun eq e5 c5 ⟨hRet, hq5, hs5, hbk5, hh5⟩ => by
          simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq, Nat.zero_add, Nat.add_zero]
          dsimp only [fgMatchBulkCap]
          exact ⟨hRet, Nat.add_le_add hq2 (Nat.add_le_add hq3 (Nat.add_le_add hq4 hq5)),
            Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add hs2
              (Nat.add_le_add_left (Nat.add_le_add hs3 (Nat.add_le_add_left (Nat.add_le_add hs4 (Nat.add_le_add_left hs5 1)) 1)) 1)) 1) 1) 2)
              (linLe_sound [ddhUnitStep cS] (2 + (1 + (1 + (lv 0 + 4 + (1 + (lv 0 + 4 + (1 + (lv 0 + 4 + (1 + (lv 0 + 24)))))))))) (ls 4 0 + 48) rfl),
            Nat.le_trans (Nat.add_le_add hMinSs (Nat.add_le_add hbk2 (Nat.add_le_add hbk3 (Nat.add_le_add hbk4 hbk5))))
              (linLe_sound [ddhUnitBulk cB, ss.length, posBulkCap pos1, posBulkCap pos2, posBulkCap pos3, optPosBulkCap pos4?]
                (lv 1 + (lv 0 + lv 2 + (lv 0 + lv 3 + (lv 0 + lv 4 + (lv 0 + lv 5))))) (ls 4 0 + (lv 1 + lv 2 + lv 3 + lv 4 + lv 5)) rfl),
            Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hh2 (Nat.add_le_add hh3 (Nat.add_le_add hh4 hh5))) 2)
              (linLe_sound [ddhUnitHeap cH] (2 + (lv 0 + (lv 0 + (lv 0 + (lv 0 + 14))))) (ls 4 0 + 24) rfl)⟩

end WithSigDdh

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigDdhMatchEval
