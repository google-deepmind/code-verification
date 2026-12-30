/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers -- proof-setup: allow-public-import
import VCVio.OracleComp.SimSemantics.SimulateQ

/-!
# SH-CR `FunVM` KOSK Helpers, Crypto `EvalOk` Adapters, and `primBaseImpl` Coupling

Provides:
1. Function-table lookups (`shcrFProg_get_*` for fns `41..47, 52..53`, `crypto_get_*`).
2. Uniform per-primitive cost bounds (`primUnitStep`, `primUnitBulk`, `primUnitHeap`) and
   `EvalOk` adapters for `FunVM.Lib.Crypto` (`eval_primFn_ok`, `eval_pow8Eq_ok`,
   `eval_sampleDRKey96_ok`, `eval_sampleKemKeyGen_ok`, `eval_checkBundleSigs_ok`).
3. Exact `EvalOk` + `FCost` theorems for KOSK helpers `findHonestPrinFn` (41), `isGameSpkFn` (42),
   `isGameOpkFn` (43), `isAdvRegFn` (44), and `koskBundleOkFn` (45).
4. `simulateQ (primBaseImpl P)` coupling lemmas showing that the short-circuiting VM loops match
   `ReductionsKeyIndSigKem`'s specs whenever list lengths satisfy `ShcrVMInv`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers

open OracleComp OracleSpec
open _root_.SignalPqxdh (Setup Bytes DRKey PrincipalEntry SpkBundleEntry OpkEntry PreKeyBundleInput
  PrimQuery primSpec Primitives PrimBaseSpec primBaseImpl primImpl encodeEC encodeKEM
  QueryBudget sampleRandom64)
open _root_.SignalPqxdh.Security (findMPrim anyMPrim findHonestPrincipalPrim isGameSpkPrim
  isGameOpkPrim isAdvRegisteredPrim isGameIdKeyPrim koskBundleOkPrim koskSenderOkPrim
  sampleKemKeyGenPrim primQ embedUnif)
open _root_.SignalPqxdh.Security.Abstract (primAnsBudget)
open MainSecurity (ShortAnsAt)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FVal FVar FStmt FFunc FProg FEnv FCost
  OracleHandler evalFStmt mkCalleeEnv sampleBytes sampleBytes_length)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (HandlesPrimOracle CryptoInstalled
  cryptoInstalled_lookup cryptoInstalled_primFn primQueryArgs primFnOf primOverhead
  primQueryCap primAnsCap primAnsToFVal qCostAt primQueryOp optToFVal bytesPairToFVal drKeyToFVal
  pow8EqSpec pow8EqFn sampleDRKey96Fn sampleDRKey96VM sampleDRKey96Cost sampleKemKeyGenFn
  checkBundleSigsFn encodeECFn encodeKEMFn buildSecretsFn
  idEncodeEC idEncodeKEM idBuildSecrets idPow8Eq idSampleDRKey96 idSampleKemKeyGen
  idCheckBundleSigs eval_primFn eval_pow8EqFn eval_sampleDRKey96Fn eval_sampleKemKeyGenFn
  eval_checkBundleSigsFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (
  cryptoBaseId idHasBytes idFindHonestPrin idIsGameSpk idIsGameOpk idIsAdvReg idKoskBundleOk
  idSessionPartner idFindPartner idEvalRo idExtractColliding
  findHonestPrinFn isGameSpkFn isGameOpkFn isAdvRegFn koskBundleOkFn sessionPartnerFn
  findPartnerFn evalRoFn extractCollidingFn shcrFProg shcrFProg_getElem_tail
  preKeyBundleToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (
  EvalOk evalPureBlock evalPurePrefix PrimCostBounded primCapBound
  primCap_le_of_inputs1 primCap_le_of_inputs2
  shortAns_pow8_len shortAns_kemKeyGen_len evalDistEq_simulateQ_sampleBytes_64
  prinEntryToFVal spkEntryToFVal opkEntryToFVal bundleBytesLe
  fuel_succ_of_add_le fuel_succ_of_pos nat_add_le_ble nat_lin_add_const nat_const_add_lin
  NExpr nv nle_trans nadd_le RegMap rmGet rmSet rmGetList EnvAgrees envAgrees_mkCalleeEnv
  evalOk_peel_regs evalOk_block_regs evalOk_call_regs evalOk_seq_call_regs
  evalOk_ifTrue_true_regs evalOk_ifTrue_false_regs)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers (eval_hasBytesFn)

/-! ## 1. `FCost` arithmetic, `EmitShort`, and uniform per-primitive bounds -/

theorem fcost_add_steps (a b : FCost) : (a + b).steps = a.steps + b.steps := rfl
theorem fcost_add_bulk (a b : FCost) : (a + b).bulk = a.bulk + b.bulk := rfl
theorem fcost_add_q (a b : FCost) : (a + b).q = a.q + b.q := rfl
theorem fcost_add_heap (a b : FCost) : (a + b).heap = a.heap + b.heap := rfl

/-- Every primitive answer in the support of `emitPrim q` satisfies `ShortAnsAt primAnsBudget`. -/
@[expose] def EmitShort {ι : Type} {W : OracleSpec ι}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)) : Prop :=
  ∀ (q : PrimQuery) (a : primSpec.Range q), a ∈ support (emitPrim q) →
    ShortAnsAt primSpec primAnsBudget q a

@[expose] def primUnitStep (cS maxB : Nat) : Nat := 64 * cS * maxB + 64
@[expose] def primUnitBulk (cB maxB : Nat) : Nat := 64 * cB * maxB + 64
@[expose] def primUnitHeap (cH maxB : Nat) : Nat := 64 * cH * maxB + 64

theorem primCapBound_le_64 {maxB : Nat} (hB : 2 ^ 17 ≤ maxB) :
    primCapBound maxB ≤ 64 * maxB := by
  dsimp only [primCapBound]
  have h9 : 131105 ≤ 9 * maxB :=
    Nat.le_trans (Nat.le_of_ble_eq_true (rfl)) (Nat.mul_le_mul_left 9 hB)
  exact Nat.le_trans (Nat.add_le_add_left h9 _) (Nat.le_of_eq (Nat.add_mul 55 9 maxB).symm)

theorem mul_primCapBound_le {c maxB : Nat} (hB : 2 ^ 17 ≤ maxB) :
    c * primCapBound maxB ≤ 64 * c * maxB := by
  calc c * primCapBound maxB ≤ c * (64 * maxB) := Nat.mul_le_mul_left c (primCapBound_le_64 hB)
    _ = 64 * c * maxB := by rw [Nat.mul_left_comm, Nat.mul_assoc]

theorem qCostAt_le_of_cap {qCost : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
    {cS cB cH maxB : Nat} (hC : PrimCostBounded qCost cS cB cH) (hB : 2 ^ 17 ≤ maxB)
    {q : PrimQuery} (a : primSpec.Range q)
    (hCap : primQueryCap q + primAnsCap q + 1 ≤ primCapBound maxB) :
    (qCostAt qCost q a).steps ≤ 64 * cS * maxB ∧
    (qCostAt qCost q a).bulk ≤ 64 * cB * maxB ∧
    (qCostAt qCost q a).q ≤ 1 ∧
    (qCostAt qCost q a).heap ≤ 64 * cH * maxB := by
  obtain ⟨hs, hb, hq, hh⟩ := hC q a (primQueryCap q) (primAnsCap q)
  exact ⟨Nat.le_trans hs (Nat.le_trans (Nat.mul_le_mul_left cS hCap) (mul_primCapBound_le hB)),
    Nat.le_trans hb (Nat.le_trans (Nat.mul_le_mul_left cB hCap) (mul_primCapBound_le hB)),
    hq,
    Nat.le_trans hh (Nat.le_trans (Nat.mul_le_mul_left cH hCap) (mul_primCapBound_le hB))⟩

theorem qCostAt_q_le_one {qCost : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
    {cS cB cH : Nat} (hC : PrimCostBounded qCost cS cB cH)
    (q : PrimQuery) (a : primSpec.Range q) :
    (qCostAt qCost q a).q ≤ 1 :=
  (hC q a (primQueryCap q) (primAnsCap q)).2.2.1

theorem primCap_pow8_le {a : Bytes} {maxB : Nat} (ha : a.length ≤ maxB) :
    primQueryCap (.pow8 a) + primAnsCap (.pow8 a) + 1 ≤ primCapBound maxB := primCap_le_of_inputs1 rfl rfl ha
theorem primCap_x25519Base_le {a : Bytes} {maxB : Nat} (ha : a.length ≤ maxB) :
    primQueryCap (.x25519Base a) + primAnsCap (.x25519Base a) + 1 ≤ primCapBound maxB := primCap_le_of_inputs1 rfl rfl ha
theorem primCap_isCanonical_le {a : Bytes} {maxB : Nat} (ha : a.length ≤ maxB) :
    primQueryCap (.isCanonical a) + primAnsCap (.isCanonical a) + 1 ≤ primCapBound maxB := primCap_le_of_inputs1 rfl rfl ha
theorem primCap_kemKeyGen_le {a : Bytes} {maxB : Nat} (ha : a.length ≤ maxB) :
    primQueryCap (.kemKeyGen a) + primAnsCap (.kemKeyGen a) + 1 ≤ primCapBound maxB := primCap_le_of_inputs1 rfl rfl ha
theorem primCap_x25519_le {a b : Bytes} {maxB : Nat} (ha : a.length ≤ maxB) (hb : b.length ≤ maxB) :
    primQueryCap (.x25519 a b) + primAnsCap (.x25519 a b) + 1 ≤ primCapBound maxB := primCap_le_of_inputs2 rfl rfl ha hb
theorem primCap_kemEncaps_le {a b : Bytes} {maxB : Nat} (ha : a.length ≤ maxB) (hb : b.length ≤ maxB) :
    primQueryCap (.kemEncaps a b) + primAnsCap (.kemEncaps a b) + 1 ≤ primCapBound maxB := primCap_le_of_inputs2 rfl rfl ha hb
theorem primCap_kemDecaps_le {a b : Bytes} {maxB : Nat} (ha : a.length ≤ maxB) (hb : b.length ≤ maxB) :
    primQueryCap (.kemDecaps a b) + primAnsCap (.kemDecaps a b) + 1 ≤ primCapBound maxB := primCap_le_of_inputs2 rfl rfl ha hb

private theorem cap3_plus1_le {la lb lc maxB : Nat} (hB : 2 ^ 17 ≤ maxB)
    (ha : la ≤ maxB) (hb : lb ≤ maxB + 1) (hc : lc ≤ maxB) :
    (9 * (la + lb + lc) + 16) + (9 * (la + lb + lc) + 16 + 131072) + 1 ≤ 55 * maxB + 131105 := by
  have h18 : 18 ≤ maxB := Nat.le_trans (Nat.le_of_ble_eq_true rfl) hB
  have hSum := Nat.add_le_add (Nat.add_le_add ha hb) hc
  have h1 := Nat.mul_le_mul_left 18 hSum
  exact Nat.le_trans (NExpr.le_of_check [la, lb, lc]
      ((9 * (nv 0 + nv 1 + nv 2) + 16) + (9 * (nv 0 + nv 1 + nv 2) + 16 + 131072) + 1)
      (18 * (nv 0 + nv 1 + nv 2) + 131105) rfl)
    (Nat.le_trans (Nat.add_le_add_right h1 131105)
      (Nat.le_trans (NExpr.le_of_check [maxB]
          (18 * (nv 0 + (nv 0 + 1) + nv 0) + 131105) (54 * nv 0 + 18 + 131105) rfl)
        (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left h18 _) 131105)
          (NExpr.le_of_check [maxB] (54 * nv 0 + nv 0 + 131105) (55 * nv 0 + 131105) rfl))))

theorem primCap_sigSign_le {a b c : Bytes} {maxB : Nat} (hB : 2 ^ 17 ≤ maxB)
    (ha : a.length ≤ maxB) (hb : b.length ≤ maxB + 1) (hc : c.length ≤ maxB) :
    primQueryCap (.sigSign a b c) + primAnsCap (.sigSign a b c) + 1 ≤ primCapBound maxB := cap3_plus1_le hB ha hb hc
theorem primCap_sigVerify_le {a b c : Bytes} {maxB : Nat} (hB : 2 ^ 17 ≤ maxB)
    (ha : a.length ≤ maxB) (hb : b.length ≤ maxB + 1) (hc : c.length ≤ maxB) :
    primQueryCap (.sigVerify a b c) + primAnsCap (.sigVerify a b c) + 1 ≤ primCapBound maxB := cap3_plus1_le hB ha hb hc
theorem encodeEC_length (pk : Bytes) : (encodeEC pk).length = pk.length + 1 := by simp [encodeEC]
theorem encodeKEM_length (pk : Bytes) : (encodeKEM pk).length = pk.length + 1 := by simp [encodeKEM]

/-! ## 2. Function-table lookups for `shcrFProg` (`41..47, 52..53`) and `CryptoInstalled` -/

theorem shcrFProg_get_findHonestPrin (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idFindHonestPrin]? = some findHonestPrinFn := shcrFProg_getElem_tail tb? sIdx S b (k := 8) (by decide)
theorem shcrFProg_get_isGameSpk (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idIsGameSpk]? = some isGameSpkFn := shcrFProg_getElem_tail tb? sIdx S b (k := 9) (by decide)
theorem shcrFProg_get_isGameOpk (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idIsGameOpk]? = some isGameOpkFn := shcrFProg_getElem_tail tb? sIdx S b (k := 10) (by decide)
theorem shcrFProg_get_isAdvReg (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idIsAdvReg]? = some isAdvRegFn := shcrFProg_getElem_tail tb? sIdx S b (k := 11) (by decide)
theorem shcrFProg_get_koskBundleOk (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idKoskBundleOk]? = some koskBundleOkFn := shcrFProg_getElem_tail tb? sIdx S b (k := 12) (by decide)
theorem shcrFProg_get_sessionPartner (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idSessionPartner]? = some sessionPartnerFn := shcrFProg_getElem_tail tb? sIdx S b (k := 13) (by decide)
theorem shcrFProg_get_findPartner (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idFindPartner]? = some findPartnerFn := shcrFProg_getElem_tail tb? sIdx S b (k := 14) (by decide)
theorem shcrFProg_get_evalRo (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idEvalRo]? = some evalRoFn := shcrFProg_getElem_tail tb? sIdx S b (k := 19) (by decide)
theorem shcrFProg_get_extractColliding (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b)[idExtractColliding]? = some (extractCollidingFn b.q_total) := shcrFProg_getElem_tail tb? sIdx S b (k := 20) (by decide)
theorem crypto_get_encodeEC {baseFnId : Nat} {p : FProg} (hInst : CryptoInstalled baseFnId p) :
    p[baseFnId + idEncodeEC]? = some encodeECFn := cryptoInstalled_lookup hInst (i := idEncodeEC) (by decide)
theorem crypto_get_encodeKEM {baseFnId : Nat} {p : FProg} (hInst : CryptoInstalled baseFnId p) :
    p[baseFnId + idEncodeKEM]? = some encodeKEMFn := cryptoInstalled_lookup hInst (i := idEncodeKEM) (by decide)
theorem crypto_get_buildSecrets {baseFnId : Nat} {p : FProg} (hInst : CryptoInstalled baseFnId p) :
    p[baseFnId + idBuildSecrets]? = some buildSecretsFn := cryptoInstalled_lookup hInst (i := idBuildSecrets) (by decide)
theorem crypto_get_pow8Eq {baseFnId : Nat} {p : FProg} (hInst : CryptoInstalled baseFnId p) :
    p[baseFnId + idPow8Eq]? = some (pow8EqFn baseFnId) := cryptoInstalled_lookup hInst (i := idPow8Eq) (by decide)
theorem crypto_get_sampleDRKey96 {baseFnId : Nat} {p : FProg} (hInst : CryptoInstalled baseFnId p) :
    p[baseFnId + idSampleDRKey96]? = some sampleDRKey96Fn := cryptoInstalled_lookup hInst (i := idSampleDRKey96) (by decide)
theorem crypto_get_sampleKemKeyGen {baseFnId : Nat} {p : FProg} (hInst : CryptoInstalled baseFnId p) :
    p[baseFnId + idSampleKemKeyGen]? = some (sampleKemKeyGenFn baseFnId) := cryptoInstalled_lookup hInst (i := idSampleKemKeyGen) (by decide)
theorem crypto_get_checkBundleSigs {baseFnId : Nat} {p : FProg} (hInst : CryptoInstalled baseFnId p) :
    p[baseFnId + idCheckBundleSigs]? = some (checkBundleSigsFn baseFnId) := cryptoInstalled_lookup hInst (i := idCheckBundleSigs) (by decide)

/-! ## 3. `EvalOk` adapters for `FunVM.Lib.Crypto` -/

section EvalOps
variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {oracleSem : OracleHandler W}
  {qCost : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
  {cS cB cH : Nat}

private theorem mkA4 {env : FEnv} {r0 r1 r2 r3 : FVar} {v0 v1 v2 v3 : FVal}
    (h0 : env r0 = v0) (h1 : env r1 = v1) (h2 : env r2 = v2) (h3 : env r3 = v3) :
    EnvAgrees env [(r0, v0), (r1, v1), (r2, v2), (r3, v3)] :=
  EnvAgrees.cons h0 (EnvAgrees.cons h1 (EnvAgrees.cons h2 (EnvAgrees.cons h3 EnvAgrees.nil)))

private theorem get_not_isEmpty_map {env : FEnv} {m : RegMap} {α : Type} {f : α → FVal} {xs : List α}
    (hA : EnvAgrees env m) (r : FVar) (hr : rmGet m r = some (.bool !(xs.map f).isEmpty) := by rfl) :
    env r = .bool (!xs.isEmpty) :=
  hA.get_bool r hr (by rw [List.isEmpty_map])

private theorem add_le_unit_plus {k a u c : Nat} (ha : a ≤ u) (hk : Nat.ble k (64 + c) = true) :
    k + a ≤ (u + 64) + c :=
  nle_trans [u, c] (Nat.add_le_add (Nat.le_of_ble_eq_true hk) ha)
    (e1 := (64 + nv 1) + nv 0) (e2 := (nv 0 + 64) + nv 1)

private theorem add3_le_two_unit {k a b u : Nat} (ha : a ≤ u) (hb : b ≤ u)
    (hk : Nat.ble k 128 = true) : k + a + b ≤ 2 * (u + 64) :=
  nle_trans [u] (Nat.add_le_add (Nat.add_le_add (Nat.le_of_ble_eq_true hk) ha) hb)
    (e1 := 128 + nv 0 + nv 0) (e2 := 2 * (nv 0 + 64))

private theorem add3_plus_le_two_unit {x k a b u m : Nat} (hx : x ≤ m) (ha : a ≤ u) (hb : b ≤ u)
    (hk : Nat.ble k 128 = true) : (x + k) + a + b ≤ 2 * (u + 64) + m :=
  nle_trans [u, m] (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hx (Nat.le_of_ble_eq_true hk)) ha) hb)
    (e1 := (nv 1 + 128) + nv 0 + nv 0) (e2 := 2 * (nv 0 + 64) + nv 1)

private theorem nat_const_add_le {k1 a b k2 k' : Nat} (ha : a ≤ b + k2) (hk : Nat.ble (k1 + k2) k' = true) :
    k1 + a ≤ b + k' :=
  Nat.le_trans (Nat.add_le_add_left ha k1)
    (by rw [Nat.add_left_comm]; exact Nat.add_le_add_left (Nat.le_of_ble_eq_true hk) b)

private theorem kosk_body_cost {cPre cCall c0 c2 : FCost} {Us Ub Uh : Nat}
    (hs0 : c0.steps ≤ Us) (hb0 : c0.bulk ≤ Ub) (hh0 : c0.heap ≤ Uh)
    (hs : Nat.ble (cPre.steps + cCall.steps + c2.steps) 15 = true := by rfl)
    (hb : cPre.bulk + cCall.bulk + c2.bulk = 0 := by rfl)
    (hh : Nat.ble (cPre.heap + cCall.heap + c2.heap) 15 = true := by rfl) :
    (cPre + (cCall + c0 + c2)).steps ≤ Us + 15 ∧
    (cPre + (cCall + c0 + c2)).bulk ≤ Ub ∧
    (cPre + (cCall + c0 + c2)).heap ≤ Uh + 15 := by
  simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap]
  refine ⟨Nat.le_trans (NExpr.le_of_check [cPre.steps, cCall.steps, c0.steps, c2.steps]
        (nv 0 + (nv 1 + nv 2 + nv 3)) (nv 2 + (nv 0 + nv 1 + nv 3)) rfl)
      (Nat.add_le_add hs0 (Nat.le_of_ble_eq_true hs)),
    Nat.le_trans (NExpr.le_of_check [cPre.bulk, cCall.bulk, c0.bulk, c2.bulk]
        (nv 0 + (nv 1 + nv 2 + nv 3)) (nv 2 + (nv 0 + nv 1 + nv 3)) rfl)
      (by change c0.bulk + (cPre.bulk + cCall.bulk + c2.bulk) ≤ Ub; rw [hb, Nat.add_zero]; exact hb0),
    Nat.le_trans (NExpr.le_of_check [cPre.heap, cCall.heap, c0.heap, c2.heap]
        (nv 0 + (nv 1 + nv 2 + nv 3)) (nv 2 + (nv 0 + nv 1 + nv 3)) rfl)
      (Nat.add_le_add hh0 (Nat.le_of_ble_eq_true hh))⟩

private theorem kosk_body_cost2 {cPre1 cPre2 cCall c0 c2 : FCost} {Us Ub Uh : Nat}
    (hs0 : c0.steps ≤ Us) (hb0 : c0.bulk ≤ Ub) (hh0 : c0.heap ≤ Uh)
    (hs : Nat.ble (cPre1.steps + cPre2.steps + cCall.steps + c2.steps) 15 = true := by rfl)
    (hb : cPre1.bulk + cPre2.bulk + cCall.bulk + c2.bulk = 0 := by rfl)
    (hh : Nat.ble (cPre1.heap + cPre2.heap + cCall.heap + c2.heap) 15 = true := by rfl) :
    (cPre1 + (cPre2 + (cCall + c0 + c2))).steps ≤ Us + 15 ∧
    (cPre1 + (cPre2 + (cCall + c0 + c2))).bulk ≤ Ub ∧
    (cPre1 + (cPre2 + (cCall + c0 + c2))).heap ≤ Uh + 15 := by
  simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap]
  refine ⟨Nat.le_trans (NExpr.le_of_check [cPre1.steps, cPre2.steps, cCall.steps, c0.steps, c2.steps]
        (nv 0 + (nv 1 + (nv 2 + nv 3 + nv 4))) (nv 3 + (nv 0 + nv 1 + nv 2 + nv 4)) rfl)
      (Nat.add_le_add hs0 (Nat.le_of_ble_eq_true hs)),
    Nat.le_trans (NExpr.le_of_check [cPre1.bulk, cPre2.bulk, cCall.bulk, c0.bulk, c2.bulk]
        (nv 0 + (nv 1 + (nv 2 + nv 3 + nv 4))) (nv 3 + (nv 0 + nv 1 + nv 2 + nv 4)) rfl)
      (by change c0.bulk + (cPre1.bulk + cPre2.bulk + cCall.bulk + c2.bulk) ≤ Ub; rw [hb, Nat.add_zero]; exact hb0),
    Nat.le_trans (NExpr.le_of_check [cPre1.heap, cPre2.heap, cCall.heap, c0.heap, c2.heap]
        (nv 0 + (nv 1 + (nv 2 + nv 3 + nv 4))) (nv 3 + (nv 0 + nv 1 + nv 2 + nv 4)) rfl)
      (Nat.add_le_add hh0 (Nat.le_of_ble_eq_true hh))⟩

private theorem kosk_loop_bounds {c1 c2 : FCost} {Us Ub Uh n : Nat}
    (hs1 : c1.steps ≤ Us + 15) (hb1 : c1.bulk ≤ Ub) (hh1 : c1.heap ≤ Uh + 15)
    (hs2 : c2.steps ≤ n * (Us + 20) + 1) (hb2 : c2.bulk ≤ n * Ub) (hh2 : c2.heap ≤ n * (Uh + 20)) :
    ({ steps := 1 } + c1 + c2).steps ≤ (n + 1) * (Us + 20) + 1 ∧
    ({ steps := 1 } + c1 + c2).bulk ≤ (n + 1) * Ub ∧
    ({ steps := 1 } + c1 + c2).heap ≤ (n + 1) * (Uh + 20) := by
  simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, Nat.zero_add]
  exact ⟨nle_trans [n, Us] (Nat.add_le_add (Nat.add_le_add_left hs1 1) hs2)
      (e1 := 1 + (nv 1 + 15) + (nv 0 * (nv 1 + 20) + 1)) (e2 := (nv 0 + 1) * (nv 1 + 20) + 1),
    nadd_le [n, Ub] hb1 hb2 (ea := nv 1) (eb := nv 0 * nv 1) (rhs := (nv 0 + 1) * nv 1),
    nadd_le [n, Uh] hh1 hh2 (ea := nv 1 + 15) (eb := nv 0 * (nv 1 + 20)) (rhs := (nv 0 + 1) * (nv 1 + 20))⟩

private theorem kosk_pre_bounds {cPre c : FCost} {Us Ub Uh n : Nat}
    (hs : c.steps ≤ n * (Us + 20) + 1) (hb : c.bulk ≤ n * Ub) (hh : c.heap ≤ n * (Uh + 20))
    (hsP : Nat.ble cPre.steps 6 = true := by rfl) (hbP : cPre.bulk = 0 := by rfl)
    (hhP : Nat.ble cPre.heap 10 = true := by rfl) :
    (cPre + c).steps ≤ n * (Us + 20) + 12 ∧
    (cPre + c).bulk ≤ n * Ub ∧
    (cPre + c).heap ≤ n * (Uh + 20) + 12 := by
  simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, hbP, Nat.zero_add]
  exact ⟨nadd_le [n, Us] (Nat.le_of_ble_eq_true hsP) hs
      (ea := 6) (eb := nv 0 * (nv 1 + 20) + 1) (rhs := nv 0 * (nv 1 + 20) + 12), hb,
    nadd_le [n, Uh] (Nat.le_of_ble_eq_true hhP) hh
      (ea := 10) (eb := nv 0 * (nv 1 + 20)) (rhs := nv 0 * (nv 1 + 20) + 12)⟩

theorem eval_primFn_ok (hO : HandlesPrimOracle emitPrim oracleSem qCost)
    (hC : PrimCostBounded qCost cS cB cH) (p : FProg) (fuel : Nat) (q : PrimQuery)
    (hOver : (primOverhead q).steps ≤ 20 ∧ (primOverhead q).bulk = 0 ∧
      (primOverhead q).q = 0 ∧ (primOverhead q).heap ≤ 33) :
    EvalOk oracleSem p fuel (primFnOf q).body (mkCalleeEnv (primQueryArgs q)) (emitPrim q)
      (fun a e' c =>
        e' 0 = primAnsToFVal q a ∧ a ∈ support (emitPrim q) ∧ c.q ≤ 1 ∧
        (∀ {maxB : Nat}, 2 ^ 17 ≤ maxB →
          primQueryCap q + primAnsCap q + 1 ≤ primCapBound maxB →
          c.steps ≤ 64 * cS * maxB + 20 ∧ c.bulk ≤ 64 * cB * maxB ∧
          c.heap ≤ 64 * cH * maxB + 33)) := by
  refine EvalOk.of_primWrapSpec (eval_primFn hO p fuel q) fun a e ha he0 => ⟨he0, ha, ?_, ?_⟩
  · simp only [fcost_add_q, hOver.2.2.1, Nat.zero_add]; exact qCostAt_q_le_one hC q a
  · intro maxB hB hCap; obtain ⟨hs, hb, _, hh⟩ := qCostAt_le_of_cap hC hB a hCap
    simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, hOver.2.1, Nat.zero_add]
    exact ⟨Nat.add_comm 20 _ ▸ Nat.add_le_add hOver.1 hs, hb,
      Nat.add_comm 33 _ ▸ Nat.add_le_add hOver.2.2.2 hh⟩

theorem eval_pow8Eq_ok (hO : HandlesPrimOracle emitPrim oracleSem qCost)
    (hC : PrimCostBounded qCost cS cB cH) {baseFnId : Nat} {p : FProg}
    (hInst : CryptoInstalled baseFnId p) {fuel : Nat} (hFuel : 1 ≤ fuel) (a b : Bytes) :
    EvalOk oracleSem p fuel (pow8EqFn baseFnId).body (mkCalleeEnv [.bytes a, .bytes b])
      (pow8EqSpec emitPrim a b)
      (fun eq e' c =>
        e' 0 = .bool eq ∧ c.q ≤ 2 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          a.length ≤ maxB → b.length ≤ maxB →
          c.steps ≤ 2 * primUnitStep cS maxB ∧ c.bulk ≤ 2 * primUnitBulk cB maxB + maxB ∧
          c.heap ≤ 2 * primUnitHeap cH maxB)) := by
  obtain ⟨envK, hRet, hEval⟩ := eval_pow8EqFn hO hInst fuel hFuel a b
  let m : OracleComp (unifSpec + W) (Bool × FEnv × FCost) :=
    emitPrim (.pow8 a) >>= fun pa => emitPrim (.pow8 b) >>= fun pb =>
    pure (decide (pa = pb), envK pa pb,
      { steps := 27, bulk := min pa.length pb.length, heap := 36 } +
        qCostAt qCost (.pow8 a) pa + qCostAt qCost (.pow8 b) pb)
  refine ⟨m, by simp [m, pow8EqSpec, map_bind], ?_, by rw [hEval]; simp [m, map_bind]⟩
  intro t ht; simp only [m, mem_support_bind_iff, mem_support_pure_iff] at ht
  rcases ht with ⟨pa, hpa, pb, hpb, rfl⟩
  refine ⟨hRet pa pb, ?_, ?_⟩
  · simp only [fcost_add_q, Nat.zero_add]
    exact Nat.add_le_add (qCostAt_q_le_one hC (.pow8 a) pa) (qCostAt_q_le_one hC (.pow8 b) pb)
  · intro maxB hShort hB ha hb
    obtain ⟨hsa, hba, _, hha⟩ := qCostAt_le_of_cap hC hB pa (primCap_pow8_le ha)
    obtain ⟨hsb, hbb, _, hhb⟩ := qCostAt_le_of_cap hC hB pb (primCap_pow8_le hb)
    have hpaLen : pa.length ≤ maxB :=
      Nat.le_trans (shortAns_pow8_len (hShort (.pow8 a) pa hpa))
        (Nat.le_trans (Nat.le_of_ble_eq_true (rfl)) hB)
    have hMin : min pa.length pb.length ≤ maxB := Nat.le_trans (Nat.min_le_left _ _) hpaLen
    dsimp only [primUnitStep, primUnitBulk, primUnitHeap]
    simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap]
    exact ⟨add3_le_two_unit hsa hsb (rfl),
      by simpa only [Nat.add_zero] using add3_plus_le_two_unit (k := 0) hMin hba hbb (rfl),
      add3_le_two_unit hha hhb (rfl)⟩

theorem eval_sampleDRKey96_ok (p : FProg) (fuel : Nat) :
    EvalOk oracleSem p fuel sampleDRKey96Fn.body (mkCalleeEnv [])
      (sampleDRKey96VM (W := W))
      (fun dk e' c =>
        e' 0 = drKeyToFVal dk ∧
        dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32 ∧
        c = sampleDRKey96Cost) := by
  obtain ⟨envK, hRet, hEval⟩ := eval_sampleDRKey96Fn (oracleSem := oracleSem) (p := p) fuel
  let m : OracleComp (unifSpec + W) (DRKey × FEnv × FCost) :=
    sampleDRKey96VM >>= fun dk => pure (dk, envK dk, sampleDRKey96Cost)
  refine ⟨m, by simp [m], ?_, by rw [hEval]; simp [m]⟩
  intro t ht; simp only [m, mem_support_bind_iff, mem_support_pure_iff] at ht
  rcases ht with ⟨dk, hdk, rfl⟩
  simp only [sampleDRKey96VM, mem_support_bind_iff, mem_support_pure_iff] at hdk
  rcases hdk with ⟨rk, hrk, ck, hck, pk, hpk, rfl⟩
  exact ⟨hRet _, sampleBytes_length 32 hrk, sampleBytes_length 32 hck,
    sampleBytes_length 32 hpk, rfl⟩

@[expose] def sampleKemKeyGenSpec
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)) :
    OracleComp (unifSpec + W) (Bytes × Bytes) := do
  let seed ← sampleBytes 64; emitPrim (.kemKeyGen seed)

theorem eval_sampleKemKeyGen_ok (hO : HandlesPrimOracle emitPrim oracleSem qCost)
    (hC : PrimCostBounded qCost cS cB cH) {baseFnId : Nat} {p : FProg}
    (hInst : CryptoInstalled baseFnId p) {fuel : Nat} (hFuel : 1 ≤ fuel) :
    EvalOk oracleSem p fuel (sampleKemKeyGenFn baseFnId).body (mkCalleeEnv [])
      (sampleKemKeyGenSpec emitPrim)
      (fun kp e' c =>
        e' 0 = bytesPairToFVal kp ∧ c.q ≤ 1 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          kp.1.length ≤ 2 ^ 14 ∧ kp.2.length ≤ 2 ^ 14 ∧
          c.steps ≤ primUnitStep cS maxB + 64 ∧ c.bulk ≤ primUnitBulk cB maxB ∧
          c.heap ≤ primUnitHeap cH maxB + 64)) := by
  obtain ⟨envK, hRet, hEval⟩ := eval_sampleKemKeyGenFn hO hInst fuel hFuel
  let m : OracleComp (unifSpec + W) ((Bytes × Bytes) × FEnv × FCost) :=
    sampleBytes 64 >>= fun seed => emitPrim (.kemKeyGen seed) >>= fun kp =>
    pure (kp, envK seed kp, { steps := 78, heap := 83 } + qCostAt qCost (.kemKeyGen seed) kp)
  refine ⟨m, by simp [m, sampleKemKeyGenSpec, map_bind], ?_, by rw [hEval]; simp [m, map_bind]⟩
  intro t ht; simp only [m, mem_support_bind_iff, mem_support_pure_iff] at ht
  rcases ht with ⟨seed, hseed, kp, hkp, rfl⟩
  refine ⟨hRet seed kp, ?_, ?_⟩
  · simp only [fcost_add_q, Nat.zero_add]; exact qCostAt_q_le_one hC (.kemKeyGen seed) kp
  · intro maxB hShort hB
    have hSeedLen : seed.length = 64 := sampleBytes_length 64 hseed
    obtain ⟨hs, hb, _, hh⟩ := qCostAt_le_of_cap hC hB kp
      (primCap_kemKeyGen_le (hSeedLen ▸ Nat.le_trans (Nat.le_of_ble_eq_true (rfl)) hB))
    obtain ⟨h1, h2⟩ := shortAns_kemKeyGen_len (hShort (.kemKeyGen seed) kp hkp)
    dsimp only [primUnitStep, primUnitBulk, primUnitHeap]
    simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, Nat.zero_add]
    exact ⟨h1, h2, add_le_unit_plus hs (rfl), Nat.le_trans hb (Nat.le_add_right _ _),
      add_le_unit_plus hh (rfl)⟩

@[expose] def checkBundleSigsSpec
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (sigPkB spkB spkSig pqspkB pqspkSig : Bytes) : OracleComp (unifSpec + W) Bool := do
  let v1 ← emitPrim (.sigVerify sigPkB (encodeEC spkB) spkSig)
  let v2 ← emitPrim (.sigVerify sigPkB (encodeKEM pqspkB) pqspkSig)
  pure (v1 && v2)

theorem eval_checkBundleSigs_ok (hO : HandlesPrimOracle emitPrim oracleSem qCost)
    (hC : PrimCostBounded qCost cS cB cH) {baseFnId : Nat} {p : FProg}
    (hInst : CryptoInstalled baseFnId p) {fuel : Nat} (hFuel : 1 ≤ fuel)
    (sigPkB spkB spkSig pqspkB pqspkSig : Bytes) :
    EvalOk oracleSem p fuel (checkBundleSigsFn baseFnId).body
      (mkCalleeEnv [.bytes sigPkB, .bytes spkB, .bytes spkSig, .bytes pqspkB, .bytes pqspkSig])
      (checkBundleSigsSpec emitPrim sigPkB spkB spkSig pqspkB pqspkSig)
      (fun ok e' c =>
        e' 0 = .bool ok ∧ c.q ≤ 2 ∧
        (∀ {maxB : Nat}, 2 ^ 17 ≤ maxB →
          sigPkB.length ≤ maxB → spkB.length ≤ maxB → spkSig.length ≤ maxB →
          pqspkB.length ≤ maxB → pqspkSig.length ≤ maxB →
          c.steps ≤ 2 * primUnitStep cS maxB ∧ c.bulk ≤ 2 * primUnitBulk cB maxB + 2 * maxB ∧
          c.heap ≤ 2 * primUnitHeap cH maxB + 2 * maxB)) := by
  obtain ⟨envK, hRet, hEval⟩ :=
    eval_checkBundleSigsFn hO hInst fuel hFuel sigPkB spkB spkSig pqspkB pqspkSig
  let q1 := PrimQuery.sigVerify sigPkB (encodeEC spkB) spkSig
  let q2 := PrimQuery.sigVerify sigPkB (encodeKEM pqspkB) pqspkSig
  let m : OracleComp (unifSpec + W) (Bool × FEnv × FCost) :=
    emitPrim q1 >>= fun v1 => emitPrim q2 >>= fun v2 =>
    pure (v1 && v2, envK v1 v2,
      { steps := 64, bulk := spkB.length + pqspkB.length + 2,
        heap := spkB.length + pqspkB.length + 78 + if v1 = true then 0 else 2 } +
        qCostAt qCost q1 v1 + qCostAt qCost q2 v2)
  refine ⟨m, by simp [m, q1, q2, checkBundleSigsSpec, map_bind], ?_,
    by rw [hEval]; simp [m, q1, q2, map_bind]⟩
  intro t ht; simp only [m, mem_support_bind_iff, mem_support_pure_iff] at ht
  rcases ht with ⟨v1, _, v2, _, rfl⟩
  refine ⟨hRet v1 v2, ?_, ?_⟩
  · simp only [fcost_add_q, Nat.zero_add]
    exact Nat.add_le_add (qCostAt_q_le_one hC q1 v1) (qCostAt_q_le_one hC q2 v2)
  · intro maxB hB hSig hSpk hSpkS hPq hPqS
    have hSpkE : (encodeEC spkB).length ≤ maxB + 1 :=
      encodeEC_length spkB ▸ Nat.add_le_add_right hSpk 1
    have hPqE : (encodeKEM pqspkB).length ≤ maxB + 1 :=
      encodeKEM_length pqspkB ▸ Nat.add_le_add_right hPq 1
    obtain ⟨hs1, hb1, _, hh1⟩ := qCostAt_le_of_cap hC hB v1 (primCap_sigVerify_le hB hSig hSpkE hSpkS)
    obtain ⟨hs2, hb2, _, hh2⟩ := qCostAt_le_of_cap hC hB v2 (primCap_sigVerify_le hB hSig hPqE hPqS)
    have hSum : spkB.length + pqspkB.length ≤ 2 * maxB := by
      rw [Nat.two_mul]; exact Nat.add_le_add hSpk hPq
    dsimp only [primUnitStep, primUnitBulk, primUnitHeap]
    simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap]
    refine ⟨add3_le_two_unit hs1 hs2 (rfl), add3_plus_le_two_unit hSum hb1 hb2 (rfl), ?_⟩
    split_ifs
    · rw [Nat.add_zero]; exact add3_plus_le_two_unit hSum hh1 hh2 (rfl)
    · rw [Nat.add_assoc (spkB.length + pqspkB.length)]; exact add3_plus_le_two_unit hSum hh1 hh2 (rfl)

/-! ## 4. KOSK Helper Specs & `EvalOk` Proofs (fns `41..45`) -/

theorem eval_call_pow8Eq (hO : HandlesPrimOracle emitPrim oracleSem qCost)
    (hC : PrimCostBounded qCost cS cB cH) {p : FProg} (hInst : CryptoInstalled cryptoBaseId p)
    {fuel : Nat} (hFuel : 2 ≤ fuel) (dst v1 v2 : FVar) (env : FEnv) (a b : Bytes)
    (hv1 : env v1 = .bytes a) (hv2 : env v2 = .bytes b) :
    EvalOk oracleSem p fuel (.call dst (cryptoBaseId + idPow8Eq) [v1, v2]) env
      (pow8EqSpec emitPrim a b)
      (fun eq e' c =>
        e' = Function.update env dst (.bool eq) ∧ c.q ≤ 2 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          a.length ≤ maxB → b.length ≤ maxB →
          c.steps ≤ 2 * primUnitStep cS maxB + 4 ∧ c.bulk ≤ 2 * primUnitBulk cB maxB + maxB ∧
          c.heap ≤ 2 * primUnitHeap cH maxB)) := by
  rcases fuel_succ_of_add_le hFuel with ⟨f', rfl, hf'⟩
  refine EvalOk.call (crypto_get_pow8Eq hInst) rfl ?_
  have hArgs : List.map env [v1, v2] = [.bytes a, .bytes b] := by simp [hv1, hv2]
  rw [hArgs]
  refine (eval_pow8Eq_ok hO hC hInst hf' a b).conseq rfl fun eq e0 c0 ⟨h0', hq0, hc0⟩ =>
    ⟨by rw [h0'], by simp only [fcost_add_q, Nat.zero_add]; exact hq0, fun hSh hB ha hb => ?_⟩
  obtain ⟨hs, hb', hh⟩ := hc0 hSh hB ha hb
  simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, Nat.zero_add]
  exact ⟨Nat.le_trans (Nat.add_le_add_left hs 4) (Nat.le_of_eq (Nat.add_comm 4 _)), hb', hh⟩

@[expose] def findHonestPrinSpec
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (ps : List (Nat × PrincipalEntry)) (ikB : Bytes) :
    OracleComp (unifSpec + W) (Option (Nat × PrincipalEntry)) :=
  match ps with
  | [] => pure none
  | e :: rest => do
    let eq ← pow8EqSpec emitPrim ikB e.2.ikAPk
    if eq then pure (some e) else findHonestPrinSpec emitPrim rest ikB

private def findHonestPrinBody : FStmt :=
  FunVM.Lib.Crypto.seqList [
    .head 4 2, .tail 2 2, .getField 5 4 2, .call 6 (cryptoBaseId + idPow8Eq) [1, 5],
    .ifTrue 6 (FunVM.Lib.Crypto.seqList [.mkTag 0 1 4, .constBool 3 false])
      (FunVM.Lib.Crypto.seqList [.isNil 3 2, .boolNot 3 3])]

private theorem eval_findHonestPrin_loop (hO : HandlesPrimOracle emitPrim oracleSem qCost)
    (hC : PrimCostBounded qCost cS cB cH) {p : FProg} (hInst : CryptoInstalled cryptoBaseId p)
    (ikB : Bytes) :
    ∀ (ps : List (Nat × PrincipalEntry)) (fuel : Nat) (env : FEnv),
      ps.length + 2 ≤ fuel →
      EnvAgrees env [(0, .tagged 0 .unit), (1, .bytes ikB),
        (2, .list (ps.map fun e => prinEntryToFVal e.1 e.2)), (3, .bool (!ps.isEmpty))] →
      EvalOk oracleSem p fuel (.whileTrue 3 findHonestPrinBody) env
        (findHonestPrinSpec emitPrim ps ikB)
        (fun res e' c =>
          e' 0 = optToFVal (fun e => prinEntryToFVal e.1 e.2) res ∧
          (∀ e, res = some e → e ∈ ps) ∧ c.q ≤ 2 * ps.length ∧
          (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
            ikB.length ≤ maxB → (∀ e ∈ ps, e.2.ikAPk.length ≤ maxB) →
            c.steps ≤ ps.length * (2 * primUnitStep cS maxB + 20) + 1 ∧
            c.bulk ≤ ps.length * (2 * primUnitBulk cB maxB + maxB) ∧
            c.heap ≤ ps.length * (2 * primUnitHeap cH maxB + 20)))
  | [], _, _, _, hA =>
    EvalOk.whileTrue_false (hA.get 3 rfl)
      ⟨by simpa [optToFVal] using hA.get 0 rfl, (fun _ h => by cases h), Nat.zero_le _,
       fun _ _ _ _ => by simp⟩
  | e :: rest, fuel, env, hFuel, hA => by
    rcases fuel_succ_of_add_le hFuel with ⟨f', rfl, hf'⟩
    have hFR : rest.length + 2 ≤ f' := by simpa only [List.length_cons, Nat.add_right_comm] using hf'
    have hBody : EvalOk oracleSem p f' findHonestPrinBody env (pow8EqSpec emitPrim ikB e.2.ikAPk)
        (fun eq e1 c1 =>
          (if eq then e1 0 = .tagged 1 (prinEntryToFVal e.1 e.2) ∧ e1 3 = .bool false
           else EnvAgrees e1 [(0, .tagged 0 .unit), (1, .bytes ikB),
             (2, .list (rest.map fun x => prinEntryToFVal x.1 x.2)), (3, .bool (!rest.isEmpty))]) ∧
          c1.q ≤ 2 ∧ (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
            ikB.length ≤ maxB → e.2.ikAPk.length ≤ maxB →
            c1.steps ≤ 2 * primUnitStep cS maxB + 15 ∧ c1.bulk ≤ 2 * primUnitBulk cB maxB + maxB ∧
            c1.heap ≤ 2 * primUnitHeap cH maxB + 15)) := by
      refine evalOk_peel_regs (n := 3) (s := findHonestPrinBody) hA rfl ?_; intro _ hA1
      rcases fuel_succ_of_add_le (Nat.le_trans (Nat.le_add_left 2 rest.length) hFR) with ⟨f'', hff, hf''⟩
      rw [hff]
      refine (evalOk_seq_call_regs (comp2 := fun eq => pure eq) (retOf := fun eq => .bool eq)
        (crypto_get_pow8Eq hInst) rfl hA1 rfl (eval_pow8Eq_ok hO hC hInst hf'' ikB e.2.ikAPk)
        (fun _ _ _ h => h.1) ?_).conseq (by simp [bind_pure]) (fun _ _ _ h => h)
      intro eq _ c0 ⟨_, hq0, hc0⟩ _ hA2
      cases eq with
      | true =>
        refine evalOk_block_regs hA2 rfl rfl ?_; intro _ hA3
        refine ⟨⟨hA3.get 0 rfl, hA3.get 3 rfl⟩,
          by simpa only [fcost_add_q, Nat.zero_add, Nat.add_zero] using hq0, fun hSh hB hik he => ?_⟩
        obtain ⟨hs, hb, hh⟩ := hc0 hSh hB hik he; exact kosk_body_cost hs hb hh
      | false =>
        refine evalOk_block_regs hA2 rfl rfl ?_; intro _ hA3
        refine ⟨mkA4 (hA3.get 0 rfl) (hA3.get 1 rfl) (hA3.get 2 rfl) (get_not_isEmpty_map hA3 3 rfl),
          by simpa only [fcost_add_q, Nat.zero_add, Nat.add_zero] using hq0, fun hSh hB hik he => ?_⟩
        obtain ⟨hs, hb, hh⟩ := hc0 hSh hB hik he; exact kosk_body_cost hs hb hh
    refine (EvalOk.whileTrue_step
      (comp2 := fun eq => if eq then pure (some e) else findHonestPrinSpec emitPrim rest ikB)
      (post2 := fun _ _ _ res e2 c2 =>
        e2 0 = optToFVal (fun x => prinEntryToFVal x.1 x.2) res ∧
        (∀ x, res = some x → x ∈ e :: rest) ∧ c2.q ≤ 2 * rest.length ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          ikB.length ≤ maxB → (∀ x ∈ rest, x.2.ikAPk.length ≤ maxB) →
          c2.steps ≤ rest.length * (2 * primUnitStep cS maxB + 20) + 1 ∧
          c2.bulk ≤ rest.length * (2 * primUnitBulk cB maxB + maxB) ∧
          c2.heap ≤ rest.length * (2 * primUnitHeap cH maxB + 20)))
      (hA.get 3 rfl) hBody (fun eq e1 _ ⟨hSt, _, _⟩ => ?_)).conseq rfl ?_
    · cases eq with
      | true =>
        simp only [ite_true] at hSt ⊢
        exact EvalOk.whileTrue_false hSt.2 ⟨by simpa [optToFVal] using hSt.1,
          (fun _ h => by cases h; exact List.mem_cons_self), Nat.zero_le _, fun _ _ _ _ => by simp⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hSt ⊢
        exact (eval_findHonestPrin_loop hO hC hInst ikB rest f' e1 hFR hSt).conseq rfl
          fun res e2 c2 ⟨hRet, hMem, hq2, hc2⟩ =>
            ⟨hRet, fun x hx => List.mem_cons_of_mem _ (hMem x hx), hq2, hc2⟩
    · intro res e2 c ⟨_, _, c1, c2, ⟨_, hq1, hc1⟩, ⟨hRet, hMem, hq2, hc2⟩, hceq⟩
      subst hceq
      refine ⟨hRet, hMem, ?_, fun hSh hB hik hall => ?_⟩
      · simp only [fcost_add_q, List.length_cons, Nat.zero_add, Nat.mul_succ, Nat.add_comm _ 2]
        exact Nat.add_le_add hq1 hq2
      · obtain ⟨hs1, hb1, hh1⟩ := hc1 hSh hB hik (hall e List.mem_cons_self)
        obtain ⟨hs2, hb2, hh2⟩ := hc2 hSh hB hik (fun x hx => hall x (List.mem_cons_of_mem _ hx))
        simpa only [List.length_cons] using kosk_loop_bounds hs1 hb1 hh1 hs2 hb2 hh2

theorem eval_findHonestPrinFn (hO : HandlesPrimOracle emitPrim oracleSem qCost)
    (hC : PrimCostBounded qCost cS cB cH) {p : FProg} (hInst : CryptoInstalled cryptoBaseId p)
    (ps : List (Nat × PrincipalEntry)) (ikB : Bytes) {fuel : Nat} (hFuel : ps.length + 2 ≤ fuel) :
    EvalOk oracleSem p fuel findHonestPrinFn.body
      (mkCalleeEnv [.list (ps.map fun e => prinEntryToFVal e.1 e.2), .bytes ikB])
      (findHonestPrinSpec emitPrim ps ikB)
      (fun res e' c =>
        e' 0 = optToFVal (fun e => prinEntryToFVal e.1 e.2) res ∧
        (∀ e, res = some e → e ∈ ps) ∧ c.q ≤ 2 * ps.length ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          ikB.length ≤ maxB → (∀ e ∈ ps, e.2.ikAPk.length ≤ maxB) →
          c.steps ≤ ps.length * (2 * primUnitStep cS maxB + 20) + 12 ∧
          c.bulk ≤ ps.length * (2 * primUnitBulk cB maxB + maxB) ∧
          c.heap ≤ ps.length * (2 * primUnitHeap cH maxB + 20) + 12)) := by
  refine evalOk_peel_regs (n := 5) (s := findHonestPrinFn.body) (envAgrees_mkCalleeEnv _) rfl ?_
  intro e1 hA1
  refine (eval_findHonestPrin_loop hO hC hInst ikB ps fuel e1 hFuel
    (mkA4 (hA1.get 0 rfl) (hA1.get 1 rfl) (hA1.get 2 rfl) (get_not_isEmpty_map hA1 3 rfl))).conseq rfl
    fun res e' c ⟨hRet, hMem, hq, hc⟩ =>
      ⟨hRet, hMem, by simpa only [fcost_add_q, Nat.zero_add] using hq, fun hSh hB hik hall => ?_⟩
  obtain ⟨hs, hb, hh⟩ := hc hSh hB hik hall; exact kosk_pre_bounds hs hb hh

/-- Generic short-circuiting `pow8Eq` membership loop covering `isGameSpkFn` and `isGameOpkFn`. -/
@[expose] def anyPow8Spec
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    {α : Type} (keyOf : α → Bytes) (xs : List α) (pk : Bytes) : OracleComp (unifSpec + W) Bool :=
  match xs with
  | [] => pure false
  | x :: rest => do
    let eq ← pow8EqSpec emitPrim (keyOf x) pk
    if eq then pure true else anyPow8Spec emitPrim keyOf rest pk

@[expose] def isGameSpkSpec
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (spks : List ((Nat × Nat) × SpkBundleEntry)) (pk : Bytes) : OracleComp (unifSpec + W) Bool :=
  anyPow8Spec emitPrim (fun e => e.2.spkPk) spks pk

@[expose] def isGameOpkSpec
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (opks : List ((Nat × Nat × Nat) × OpkEntry)) (pk : Bytes) : OracleComp (unifSpec + W) Bool :=
  anyPow8Spec emitPrim (fun e => e.2.opkPk) opks pk

private def anyPow8Body (fieldIdx : Nat) : FStmt :=
  FunVM.Lib.Crypto.seqList [
    .head 4 2, .tail 2 2, .getField 5 4 fieldIdx, .call 6 (cryptoBaseId + idPow8Eq) [5, 1],
    .ifTrue 6 (FunVM.Lib.Crypto.seqList [.constBool 0 true, .constBool 3 false])
      (FunVM.Lib.Crypto.seqList [.isNil 3 2, .boolNot 3 3])]

private theorem eval_anyPow8_loop (hO : HandlesPrimOracle emitPrim oracleSem qCost)
    (hC : PrimCostBounded qCost cS cB cH) {p : FProg} (hInst : CryptoInstalled cryptoBaseId p)
    {α : Type} (fieldIdx : Nat) (enc : α → FVal) (keyOf : α → Bytes)
    (hField : ∀ x, ∃ vs, enc x = .tuple vs ∧ vs[fieldIdx]? = some (.bytes (keyOf x)))
    (pk : Bytes) :
    ∀ (xs : List α) (fuel : Nat) (env : FEnv),
      xs.length + 2 ≤ fuel →
      EnvAgrees env [(0, .bool false), (1, .bytes pk), (2, .list (xs.map enc)), (3, .bool (!xs.isEmpty))] →
      EvalOk oracleSem p fuel (.whileTrue 3 (anyPow8Body fieldIdx)) env
        (anyPow8Spec emitPrim keyOf xs pk)
        (fun b e' c =>
          e' 0 = .bool b ∧ c.q ≤ 2 * xs.length ∧
          (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
            pk.length ≤ maxB → (∀ x ∈ xs, (keyOf x).length ≤ maxB) →
            c.steps ≤ xs.length * (2 * primUnitStep cS maxB + 20) + 1 ∧
            c.bulk ≤ xs.length * (2 * primUnitBulk cB maxB + maxB) ∧
            c.heap ≤ xs.length * (2 * primUnitHeap cH maxB + 20)))
  | [], _, _, _, hA =>
    EvalOk.whileTrue_false (hA.get 3 rfl) ⟨hA.get 0 rfl, Nat.zero_le _, fun _ _ _ _ => by simp⟩
  | x :: rest, fuel, env, hFuel, hA => by
    rcases fuel_succ_of_add_le hFuel with ⟨f', rfl, hf'⟩
    have hFR : rest.length + 2 ≤ f' := by simpa only [List.length_cons, Nat.add_right_comm] using hf'
    obtain ⟨vs, hEncX, hVs⟩ := hField x
    have hBody : EvalOk oracleSem p f' (anyPow8Body fieldIdx) env (pow8EqSpec emitPrim (keyOf x) pk)
        (fun eq e1 c1 =>
          (if eq then e1 0 = .bool true ∧ e1 3 = .bool false
           else EnvAgrees e1 [(0, .bool false), (1, .bytes pk), (2, .list (rest.map enc)), (3, .bool (!rest.isEmpty))]) ∧
          c1.q ≤ 2 ∧ (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
            pk.length ≤ maxB → (keyOf x).length ≤ maxB →
            c1.steps ≤ 2 * primUnitStep cS maxB + 15 ∧ c1.bulk ≤ 2 * primUnitBulk cB maxB + maxB ∧
            c1.heap ≤ 2 * primUnitHeap cH maxB + 15)) := by
      refine evalOk_peel_regs (n := 2) (s := anyPow8Body fieldIdx) hA rfl ?_; intro e1 hA1
      have hGet : evalPurePrefix 1 (.seq (.getField 5 4 fieldIdx)
          (.seq (.call 6 (cryptoBaseId + idPow8Eq) [5, 1])
            (.ifTrue 6 (FunVM.Lib.Crypto.seqList [.constBool 0 true, .constBool 3 false])
              (FunVM.Lib.Crypto.seqList [.isNil 3 2, .boolNot 3 3])))) e1 {} =
          some (.seq (.call 6 (cryptoBaseId + idPow8Eq) [5, 1])
            (.ifTrue 6 (FunVM.Lib.Crypto.seqList [.constBool 0 true, .constBool 3 false])
              (FunVM.Lib.Crypto.seqList [.isNil 3 2, .boolNot 3 3])),
            Function.update e1 5 (.bytes (keyOf x)), ({} : FCost) + { steps := 1 }) := by
        simp [evalPurePrefix, evalPureBlock, FunVM.Syntax.evalPureAtom, hA1.get 4 rfl, hEncX, hVs]
      refine EvalOk.peel_prefix hGet ?_
      have hA1' := hA1.update 5 (.bytes (keyOf x))
      rcases fuel_succ_of_add_le (Nat.le_trans (Nat.le_add_left 2 rest.length) hFR) with ⟨f'', hff, hf''⟩
      rw [hff]
      refine (evalOk_seq_call_regs (comp2 := fun eq => pure eq) (retOf := fun eq => .bool eq)
        (crypto_get_pow8Eq hInst) rfl hA1' rfl (eval_pow8Eq_ok hO hC hInst hf'' (keyOf x) pk)
        (fun _ _ _ h => h.1) ?_).conseq (by simp [bind_pure]) (fun _ _ _ h => h)
      intro eq _ c0 ⟨_, hq0, hc0⟩ _ hA2
      cases eq with
      | true =>
        refine evalOk_block_regs hA2 rfl rfl ?_; intro _ hA3
        refine ⟨⟨hA3.get 0 rfl, hA3.get 3 rfl⟩,
          by simpa only [fcost_add_q, Nat.zero_add, Nat.add_zero] using hq0, fun hSh hB hpk hx => ?_⟩
        obtain ⟨hs, hb, hh⟩ := hc0 hSh hB hx hpk
        exact kosk_body_cost2 hs hb hh
      | false =>
        refine evalOk_block_regs hA2 rfl rfl ?_; intro _ hA3
        refine ⟨mkA4 (hA3.get 0 rfl) (hA3.get 1 rfl) (hA3.get 2 rfl) (get_not_isEmpty_map hA3 3 rfl),
          by simpa only [fcost_add_q, Nat.zero_add, Nat.add_zero] using hq0, fun hSh hB hpk hx => ?_⟩
        obtain ⟨hs, hb, hh⟩ := hc0 hSh hB hx hpk
        exact kosk_body_cost2 hs hb hh
    refine (EvalOk.whileTrue_step
      (comp2 := fun eq => if eq then pure true else anyPow8Spec emitPrim keyOf rest pk)
      (post2 := fun _ _ _ res e2 c2 =>
        e2 0 = .bool res ∧ c2.q ≤ 2 * rest.length ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          pk.length ≤ maxB → (∀ y ∈ rest, (keyOf y).length ≤ maxB) →
          c2.steps ≤ rest.length * (2 * primUnitStep cS maxB + 20) + 1 ∧
          c2.bulk ≤ rest.length * (2 * primUnitBulk cB maxB + maxB) ∧
          c2.heap ≤ rest.length * (2 * primUnitHeap cH maxB + 20)))
      (hA.get 3 rfl) hBody (fun eq e1 _ ⟨hSt, _, _⟩ => ?_)).conseq rfl ?_
    · cases eq with
      | true => simp only [ite_true] at hSt ⊢; exact EvalOk.whileTrue_false hSt.2 ⟨hSt.1, Nat.zero_le _, fun _ _ _ _ => by simp⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hSt ⊢
        exact eval_anyPow8_loop hO hC hInst fieldIdx enc keyOf hField pk rest f' e1 hFR hSt
    · intro res e2 c ⟨_, _, c1, c2, ⟨_, hq1, hc1⟩, ⟨hRet, hq2, hc2⟩, hceq⟩
      subst hceq
      refine ⟨hRet, ?_, fun hSh hB hpk hall => ?_⟩
      · simp only [fcost_add_q, List.length_cons, Nat.zero_add, Nat.mul_succ, Nat.add_comm _ 2]
        exact Nat.add_le_add hq1 hq2
      · obtain ⟨hs1, hb1, hh1⟩ := hc1 hSh hB hpk (hall x List.mem_cons_self)
        obtain ⟨hs2, hb2, hh2⟩ := hc2 hSh hB hpk (fun y hy => hall y (List.mem_cons_of_mem _ hy))
        simpa only [List.length_cons] using kosk_loop_bounds hs1 hb1 hh1 hs2 hb2 hh2

theorem eval_isGameSpkFn (hO : HandlesPrimOracle emitPrim oracleSem qCost)
    (hC : PrimCostBounded qCost cS cB cH) {p : FProg} (hInst : CryptoInstalled cryptoBaseId p)
    (spks : List ((Nat × Nat) × SpkBundleEntry)) (pk : Bytes) {fuel : Nat} (hFuel : spks.length + 2 ≤ fuel) :
    EvalOk oracleSem p fuel isGameSpkFn.body
      (mkCalleeEnv [.list (spks.map fun e => spkEntryToFVal e.1 e.2), .bytes pk])
      (isGameSpkSpec emitPrim spks pk)
      (fun b e' c =>
        e' 0 = .bool b ∧ c.q ≤ 2 * spks.length ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          pk.length ≤ maxB → (∀ e ∈ spks, e.2.spkPk.length ≤ maxB) →
          c.steps ≤ spks.length * (2 * primUnitStep cS maxB + 20) + 12 ∧
          c.bulk ≤ spks.length * (2 * primUnitBulk cB maxB + maxB) ∧
          c.heap ≤ spks.length * (2 * primUnitHeap cH maxB + 20) + 12)) := by
  refine evalOk_peel_regs (n := 4) (s := isGameSpkFn.body) (envAgrees_mkCalleeEnv _) rfl ?_; intro e1 hA1
  refine (eval_anyPow8_loop hO hC hInst 3 (fun e => spkEntryToFVal e.1 e.2)
    (fun e => e.2.spkPk) (fun e => ⟨_, rfl, rfl⟩) pk spks fuel e1 hFuel
    (mkA4 (hA1.get 0 rfl) (hA1.get 1 rfl) (hA1.get 2 rfl) (get_not_isEmpty_map hA1 3 rfl))).conseq rfl
    fun b e' c ⟨hRet, hq, hc⟩ =>
      ⟨hRet, by simpa only [fcost_add_q, Nat.zero_add] using hq, fun hSh hB hpk hall => ?_⟩
  obtain ⟨hs, hb, hh⟩ := hc hSh hB hpk hall; exact kosk_pre_bounds hs hb hh

theorem eval_isGameOpkFn (hO : HandlesPrimOracle emitPrim oracleSem qCost)
    (hC : PrimCostBounded qCost cS cB cH) {p : FProg} (hInst : CryptoInstalled cryptoBaseId p)
    (opks : List ((Nat × Nat × Nat) × OpkEntry)) (pk : Bytes) {fuel : Nat} (hFuel : opks.length + 2 ≤ fuel) :
    EvalOk oracleSem p fuel isGameOpkFn.body
      (mkCalleeEnv [.list (opks.map fun e => opkEntryToFVal e.1 e.2), .bytes pk])
      (isGameOpkSpec emitPrim opks pk)
      (fun b e' c =>
        e' 0 = .bool b ∧ c.q ≤ 2 * opks.length ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          pk.length ≤ maxB → (∀ e ∈ opks, e.2.opkPk.length ≤ maxB) →
          c.steps ≤ opks.length * (2 * primUnitStep cS maxB + 20) + 12 ∧
          c.bulk ≤ opks.length * (2 * primUnitBulk cB maxB + maxB) ∧
          c.heap ≤ opks.length * (2 * primUnitHeap cH maxB + 20) + 12)) := by
  refine evalOk_peel_regs (n := 4) (s := isGameOpkFn.body) (envAgrees_mkCalleeEnv _) rfl ?_; intro e1 hA1
  refine (eval_anyPow8_loop hO hC hInst 4 (fun e => opkEntryToFVal e.1 e.2)
    (fun e => e.2.opkPk) (fun e => ⟨_, rfl, rfl⟩) pk opks fuel e1 hFuel
    (mkA4 (hA1.get 0 rfl) (hA1.get 1 rfl) (hA1.get 2 rfl) (get_not_isEmpty_map hA1 3 rfl))).conseq rfl
    fun b e' c ⟨hRet, hq, hc⟩ =>
      ⟨hRet, by simpa only [fcost_add_q, Nat.zero_add] using hq, fun hSh hB hpk hall => ?_⟩
  obtain ⟨hs, hb, hh⟩ := hc hSh hB hpk hall; exact kosk_pre_bounds hs hb hh

@[expose] def isAdvRegSpec
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (advKeys : List (Bytes × Bytes)) (pk : Bytes) : OracleComp (unifSpec + W) Bool := do
  let p ← emitPrim (.pow8 pk); pure (decide (p ∈ advKeys.map Prod.fst))

theorem eval_isAdvRegFn (hO : HandlesPrimOracle emitPrim oracleSem qCost)
    (hC : PrimCostBounded qCost cS cB cH) {p : FProg} (hInst : CryptoInstalled cryptoBaseId p)
    (hHas : p[idHasBytes]? = some ShcrProg.hasBytesFn)
    (advKeys : List (Bytes × Bytes)) (pk : Bytes) {fuel : Nat} (hFuel : advKeys.length + 1 ≤ fuel) :
    EvalOk oracleSem p fuel isAdvRegFn.body
      (mkCalleeEnv [.list (advKeys.map fun x => .bytes x.1), .bytes pk])
      (isAdvRegSpec emitPrim advKeys pk)
      (fun b e' c =>
        e' 0 = .bool b ∧ c.q ≤ 1 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → pk.length ≤ maxB →
          c.steps ≤ primUnitStep cS maxB + 10 * advKeys.length + 20 ∧
          c.bulk ≤ primUnitBulk cB maxB + advKeys.length * maxB ∧
          c.heap ≤ primUnitHeap cH maxB + 12 * advKeys.length + 20)) := by
  rcases fuel_succ_of_add_le hFuel with ⟨f', rfl, hf'⟩
  have hA0 := envAgrees_mkCalleeEnv [.list (advKeys.map fun x => .bytes x.1), .bytes pk]
  refine evalOk_seq_call_regs (comp2 := fun p8 => pure (decide (p8 ∈ advKeys.map Prod.fst)))
    (retOf := fun p8 => .bytes p8) (cryptoInstalled_primFn hInst (.pow8 pk)) rfl hA0 rfl
    (eval_primFn_ok hO hC p f' (.pow8 pk) (by simp [primOverhead, FunVM.Lib.Crypto.prim1Overhead]))
    (fun _ _ _ h => h.1) ?_
  intro p8 _ c1 ⟨_, hp8, hq1, hc1⟩ e1 hA1
  have hMap : (advKeys.map fun x => FVal.bytes x.1) = (advKeys.map Prod.fst).map FVal.bytes := by
    simp [List.map_map, Function.comp_def]
  obtain ⟨e2, c2, hEval2, hRet2, hs2, hb2, hq2, hh2⟩ :=
    eval_hasBytesFn (oracleSem := oracleSem) (p := p) (advKeys.map Prod.fst) p8 (fuel := f')
      (by rw [List.length_map]; exact hf')
  rw [List.length_map] at hs2 hb2 hh2
  refine ShcrPureHelpers.EvalOk.call_pure (e0 := e2) (c0 := c2) hHas rfl
    (by simp only [List.map_cons, List.map_nil, hA1.get 0 rfl, hA1.get 2 rfl, hMap]; exact hEval2) ?_
  refine ⟨by simpa using hRet2, by simpa only [fcost_add_q, hq2, Nat.zero_add, Nat.add_zero] using hq1,
    fun {maxB} hSh hB hpk => ?_⟩
  obtain ⟨hs1, hb1, hh1⟩ := hc1 hB (primCap_pow8_le hpk)
  have hp8Len : p8.length ≤ maxB :=
    Nat.le_trans (shortAns_pow8_len (hSh (.pow8 pk) p8 hp8))
      (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hB)
  have hMul : advKeys.length * p8.length ≤ advKeys.length * maxB := Nat.mul_le_mul_left _ hp8Len
  dsimp only [primUnitStep, primUnitBulk, primUnitHeap]
  simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, Nat.zero_add]
  exact ⟨nadd_le [cS, maxB, advKeys.length] (Nat.add_le_add_left hs1 3) (Nat.add_le_add_left hs2 4)
      (ea := 3 + (64 * nv 0 * nv 1 + 20)) (eb := 4 + (10 * nv 2 + 10)) (rhs := (64 * nv 0 * nv 1 + 64) + 10 * nv 2 + 20),
    nadd_le [cB, maxB, advKeys.length] hb1 (Nat.le_trans hb2 hMul)
      (ea := 64 * nv 0 * nv 1) (eb := nv 2 * nv 1) (rhs := (64 * nv 0 * nv 1 + 64) + nv 2 * nv 1),
    nadd_le [cH, maxB, advKeys.length] hh1 hh2
      (ea := 64 * nv 0 * nv 1 + 33) (eb := 12 * nv 2 + 12) (rhs := (64 * nv 0 * nv 1 + 64) + 12 * nv 2 + 20)⟩

private theorem eval_orAdvReg (hO : HandlesPrimOracle emitPrim oracleSem qCost)
    (hC : PrimCostBounded qCost cS cB cH) {p : FProg} (hInst : CryptoInstalled cryptoBaseId p)
    (hHas : p[idHasBytes]? = some ShcrProg.hasBytesFn) (hAR : p[idIsAdvReg]? = some isAdvRegFn)
    (advKeys : List (Bytes × Bytes)) (pk : Bytes) {fuel : Nat} (hFuel : advKeys.length + 2 ≤ fuel)
    (cond dst advV pkV : FVar) {env : FEnv} {m : RegMap} (hA : EnvAgrees env m) (flag : Bool)
    (hCond : rmGet m cond = some (.bool flag) := by rfl)
    (hAdv : rmGet m advV = some (.list (advKeys.map fun x => .bytes x.1)) := by rfl)
    (hPk : rmGet m pkV = some (.bytes pk) := by rfl) :
    EvalOk oracleSem p fuel
      (.ifTrue cond (.constBool dst true) (.call dst idIsAdvReg [advV, pkV])) env
      (if flag then pure true else isAdvRegSpec emitPrim advKeys pk)
      (fun ok e' c =>
        EnvAgrees e' (rmSet m dst (.bool ok)) ∧ c.q ≤ 1 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → pk.length ≤ maxB →
          c.steps ≤ primUnitStep cS maxB + 10 * advKeys.length + 26 ∧
          c.bulk ≤ primUnitBulk cB maxB + advKeys.length * maxB ∧
          c.heap ≤ primUnitHeap cH maxB + 12 * advKeys.length + 22)) := by
  cases flag with
  | true =>
    refine evalOk_ifTrue_true_regs hA hCond rfl (evalOk_block_regs hA rfl rfl fun _ hA' =>
      ⟨hA', Nat.zero_le 1, fun _ _ _ => ⟨Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_left _ _),
        Nat.zero_le _, Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_left _ _)⟩⟩)
  | false =>
    rcases fuel_succ_of_add_le hFuel with ⟨f', rfl, hf'⟩
    refine evalOk_ifTrue_false_regs hA hCond rfl
      (evalOk_call_regs hAR rfl hA (by simp only [rmGetList, hAdv, hPk])
        ((eval_isAdvRegFn hO hC hInst hHas advKeys pk hf').conseq rfl fun ok e0 c0 ⟨hRet, hq0, hc0⟩ =>
          ⟨hRet ▸ hA.update dst _, by simpa only [fcost_add_q, Nat.zero_add] using hq0, fun hSh hB hpk => ?_⟩))
    obtain ⟨hs, hb, hh⟩ := hc0 hSh hB hpk
    simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, Nat.zero_add]
    exact ⟨nle_trans [primUnitStep cS _, advKeys.length] (Nat.add_le_add_left (Nat.add_le_add_left hs 4) 1)
        (e1 := 1 + (4 + (nv 0 + 10 * nv 1 + 20))) (e2 := nv 0 + 10 * nv 1 + 26), hb,
      nle_trans [primUnitHeap cH _, advKeys.length] hh
        (e1 := nv 0 + 12 * nv 1 + 20) (e2 := nv 0 + 12 * nv 1 + 22)⟩

private def koskOpkSpec
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (opks : List ((Nat × Nat × Nat) × OpkEntry)) (advKeys : List (Bytes × Bytes))
    (opkB? : Option (UInt32 × Bytes)) : OracleComp (unifSpec + W) Bool :=
  match opkB? with
  | none => pure true
  | some (_, opkPk) => do
    let opkG ← isGameOpkSpec emitPrim opks opkPk
    if opkG then pure true else isAdvRegSpec emitPrim advKeys opkPk

private def koskSpkSpec
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (spks : List ((Nat × Nat) × SpkBundleEntry)) (opks : List ((Nat × Nat × Nat) × OpkEntry))
    (advKeys : List (Bytes × Bytes)) (bundle : PreKeyBundleInput) : OracleComp (unifSpec + W) Bool := do
  let spkG ← isGameSpkSpec emitPrim spks bundle.spkB
  let spkOk ← if spkG then pure true else isAdvRegSpec emitPrim advKeys bundle.spkB
  if !spkOk then pure false else koskOpkSpec emitPrim opks advKeys bundle.opkB?

@[expose] def koskBundleOkSpec
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (ps : List (Nat × PrincipalEntry)) (spks : List ((Nat × Nat) × SpkBundleEntry))
    (opks : List ((Nat × Nat × Nat) × OpkEntry)) (advKeys : List (Bytes × Bytes))
    (bundle : PreKeyBundleInput) : OracleComp (unifSpec + W) Bool := do
  let p? ← findHonestPrinSpec emitPrim ps bundle.ikB
  let idOk ← if p?.isSome then pure true else isAdvRegSpec emitPrim advKeys bundle.ikB
  if !idOk then pure false
  else
    let spkG ← isGameSpkSpec emitPrim spks bundle.spkB
    let spkOk ← if spkG then pure true else isAdvRegSpec emitPrim advKeys bundle.spkB
    if !spkOk then pure false
    else match bundle.opkB? with
      | none => pure true
      | some (_, opkPk) =>
        let opkG ← isGameOpkSpec emitPrim opks opkPk
        if opkG then pure true else isAdvRegSpec emitPrim advKeys opkPk

private def koskOpkStmt : FStmt :=
  FunVM.Lib.Crypto.seqList [
    .getTag 10 8, .constNat 11 0, .natOp 12 .eq 10 11,
    .ifTrue 12 (.constBool 0 true) (FunVM.Lib.Crypto.seqList [
      .getPay 10 8, .getField 10 10 1, .call 9 idIsGameOpk [2, 10],
      .ifTrue 9 (.constBool 0 true) (.call 0 idIsAdvReg [3, 10])])]

private theorem eval_koskOpkStmt (hO : HandlesPrimOracle emitPrim oracleSem qCost)
    (hC : PrimCostBounded qCost cS cB cH) {p : FProg} (hInst : CryptoInstalled cryptoBaseId p)
    (hHas : p[idHasBytes]? = some ShcrProg.hasBytesFn) (hGO : p[idIsGameOpk]? = some isGameOpkFn)
    (hAR : p[idIsAdvReg]? = some isAdvRegFn) (opks : List ((Nat × Nat × Nat) × OpkEntry))
    (advKeys : List (Bytes × Bytes)) (opkB? : Option (UInt32 × Bytes))
    {fuel : Nat} (hFuel : max opks.length advKeys.length + 3 ≤ fuel) (env : FEnv)
    (hA : EnvAgrees env [(2, .list (opks.map fun e => opkEntryToFVal e.1 e.2)),
      (3, .list (advKeys.map fun x => .bytes x.1)),
      (8, optToFVal (fun q => .tuple [.nat q.1.toNat, .bytes q.2]) opkB?)]) :
    EvalOk oracleSem p fuel koskOpkStmt env (koskOpkSpec emitPrim opks advKeys opkB?)
      (fun ok e' c =>
        e' 0 = .bool ok ∧ c.q ≤ 2 * opks.length + 1 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          (∀ q, opkB? = some q → q.2.length ≤ maxB) →
          (∀ e ∈ opks, e.2.opkPk.length ≤ maxB) →
          c.steps ≤ opks.length * (2 * primUnitStep cS maxB + 20) +
            primUnitStep cS maxB + 10 * advKeys.length + 50 ∧
          c.bulk ≤ opks.length * (2 * primUnitBulk cB maxB + maxB) +
            primUnitBulk cB maxB + advKeys.length * maxB ∧
          c.heap ≤ opks.length * (2 * primUnitHeap cH maxB + 20) +
            primUnitHeap cH maxB + 12 * advKeys.length + 50)) := by
  cases opkB? with
  | none =>
    refine evalOk_block_regs hA rfl rfl fun _ hA' => ⟨hA'.get 0 rfl, Nat.zero_le _, fun _ _ _ _ =>
      ⟨Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_left _ _), Nat.zero_le _,
       Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_left _ _)⟩⟩
  | some pair =>
    rcases pair with ⟨opkId, opkPk⟩
    rcases fuel_succ_of_add_le hFuel with ⟨f', rfl, hf'⟩
    refine evalOk_peel_regs (n := 3) (s := koskOpkStmt) hA rfl ?_; intro _ hA1
    refine evalOk_ifTrue_false_regs hA1 rfl rfl ?_
    refine evalOk_peel_regs (n := 2) hA1 rfl ?_; intro _ hA2
    refine evalOk_seq_call_regs (args := [2, 10])
      (comp2 := fun opkG => if opkG then pure true else isAdvRegSpec emitPrim advKeys opkPk)
      (retOf := fun opkG => .bool opkG) hGO rfl hA2 rfl
      (eval_isGameOpkFn hO hC hInst opks opkPk (Nat.le_trans (Nat.add_le_add_right (Nat.le_max_left _ _) 2) hf'))
      (fun _ _ _ h => h.1) ?_
    intro opkG _ c3 ⟨_, hq3, hc3⟩ _ hA3
    refine (eval_orAdvReg hO hC hInst hHas hAR advKeys opkPk (fuel := f' + 1)
      (Nat.le_trans (Nat.add_le_add_right (Nat.le_max_right _ _) 2) (Nat.le_trans hf' (Nat.le_succ _)))
      9 0 3 10 hA3 opkG).conseq rfl fun ok _ c4 ⟨hA4, hq4, hc4⟩ => ?_
    refine ⟨hA4.get 0 rfl, by simpa only [fcost_add_q, Nat.zero_add] using Nat.add_le_add hq3 hq4,
      fun {maxB} hSh hB hOp hallO => ?_⟩
    have hop := hOp (opkId, opkPk) rfl
    obtain ⟨hs3, hb3, hh3⟩ := hc3 hSh hB hop hallO; obtain ⟨hs4, hb4, hh4⟩ := hc4 hSh hB hop
    simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, Nat.zero_add]
    exact ⟨nle_trans [opks.length, primUnitStep cS maxB, advKeys.length]
        (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hs3 4) hs4) 2) 1) 3)
        (e1 := 3 + (1 + (2 + (4 + (nv 0 * (2 * nv 1 + 20) + 12) + (nv 1 + 10 * nv 2 + 26)))))
        (e2 := nv 0 * (2 * nv 1 + 20) + nv 1 + 10 * nv 2 + 50),
      nadd_le [opks.length, primUnitBulk cB maxB, maxB, advKeys.length] hb3 hb4
        (ea := nv 0 * (2 * nv 1 + nv 2)) (eb := nv 1 + nv 3 * nv 2)
        (rhs := nv 0 * (2 * nv 1 + nv 2) + nv 1 + nv 3 * nv 2),
      nle_trans [opks.length, primUnitHeap cH maxB, advKeys.length]
        (Nat.add_le_add_left (Nat.add_le_add hh3 hh4) 6)
        (e1 := 6 + ((nv 0 * (2 * nv 1 + 20) + 12) + (nv 1 + 12 * nv 2 + 22)))
        (e2 := nv 0 * (2 * nv 1 + 20) + nv 1 + 12 * nv 2 + 50)⟩

private def koskSpkStmt : FStmt :=
  FunVM.Lib.Crypto.seqList [
    .call 9 idIsGameSpk [1, 7],
    .ifTrue 9 (.constBool 9 true) (.call 9 idIsAdvReg [3, 7]),
    .ifTrue 9 koskOpkStmt (.constBool 0 false)]

private theorem eval_koskSpkStmt (hO : HandlesPrimOracle emitPrim oracleSem qCost)
    (hC : PrimCostBounded qCost cS cB cH) {p : FProg} (hInst : CryptoInstalled cryptoBaseId p)
    (hHas : p[idHasBytes]? = some ShcrProg.hasBytesFn) (hGS : p[idIsGameSpk]? = some isGameSpkFn)
    (hGO : p[idIsGameOpk]? = some isGameOpkFn) (hAR : p[idIsAdvReg]? = some isAdvRegFn)
    (spks : List ((Nat × Nat) × SpkBundleEntry)) (opks : List ((Nat × Nat × Nat) × OpkEntry))
    (advKeys : List (Bytes × Bytes)) (bundle : PreKeyBundleInput)
    {fuel : Nat} (hFuel : max (max spks.length opks.length) advKeys.length + 3 ≤ fuel)
    (env : FEnv)
    (hA : EnvAgrees env [(1, .list (spks.map fun e => spkEntryToFVal e.1 e.2)),
      (2, .list (opks.map fun e => opkEntryToFVal e.1 e.2)),
      (3, .list (advKeys.map fun x => .bytes x.1)),
      (7, .bytes bundle.spkB),
      (8, optToFVal (fun q => .tuple [.nat q.1.toNat, .bytes q.2]) bundle.opkB?)]) :
    EvalOk oracleSem p fuel koskSpkStmt env (koskSpkSpec emitPrim spks opks advKeys bundle)
      (fun ok e' c =>
        e' 0 = .bool ok ∧ c.q ≤ 2 * (spks.length + opks.length) + 2 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          bundleBytesLe maxB bundle →
          (∀ e ∈ spks, e.2.spkPk.length ≤ maxB) → (∀ e ∈ opks, e.2.opkPk.length ≤ maxB) →
          c.steps ≤ (spks.length + opks.length) * (2 * primUnitStep cS maxB + 20) +
            2 * primUnitStep cS maxB + 20 * advKeys.length + 95 ∧
          c.bulk ≤ (spks.length + opks.length) * (2 * primUnitBulk cB maxB + maxB) +
            2 * primUnitBulk cB maxB + 2 * advKeys.length * maxB ∧
          c.heap ≤ (spks.length + opks.length) * (2 * primUnitHeap cH maxB + 20) +
            2 * primUnitHeap cH maxB + 24 * advKeys.length + 95)) := by
  rcases fuel_succ_of_add_le hFuel with ⟨f', rfl, hf'⟩
  dsimp only [koskSpkStmt, FunVM.Lib.Crypto.seqList]
  refine evalOk_seq_call_regs (args := [1, 7])
    (comp2 := fun spkG => do
      let spkOk ← if spkG then pure true else isAdvRegSpec emitPrim advKeys bundle.spkB
      if !spkOk then pure false else koskOpkSpec emitPrim opks advKeys bundle.opkB?)
    (retOf := fun spkG => .bool spkG) hGS rfl hA rfl
    (eval_isGameSpkFn hO hC hInst spks bundle.spkB
      (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) 2) hf'))
    (fun _ _ _ h => h.1) ?_
  intro spkG _ c1 ⟨_, hq1, hc1⟩ _ hA1
  refine (ShcrEvalBase.EvalOk.seq_step
    (eval_orAdvReg hO hC hInst hHas hAR advKeys bundle.spkB (fuel := f' + 1)
      (Nat.le_trans (Nat.add_le_add_right (Nat.le_max_right _ _) 2) (Nat.le_trans hf' (Nat.le_succ _)))
      9 9 3 7 hA1 spkG) ?_).conseq (by cases spkG <;> rfl) (fun _ _ _ h => h)
  intro spkOk e2 c2 ⟨hA2, hq2, hc2⟩
  cases spkOk with
  | false =>
    refine evalOk_ifTrue_false_regs hA2 rfl rfl (evalOk_block_regs hA2 rfl rfl fun _ hA3 =>
      ⟨hA3.get 0 rfl, by simp only [fcost_add_q, Nat.zero_add, Nat.add_zero]; exact nadd_le [spks.length, opks.length] hq1 hq2 (ea := 2 * nv 0) (eb := 1) (rhs := 2 * (nv 0 + nv 1) + 2),
       fun {maxB} hSh hB hBun hallS _ => ?_⟩)
    obtain ⟨hs1, hb1, hh1⟩ := hc1 hSh hB hBun.2.1 hallS; obtain ⟨hs2, hb2, hh2⟩ := hc2 hSh hB hBun.2.1
    simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero]
    exact ⟨nle_trans [spks.length, opks.length, primUnitStep cS maxB, advKeys.length]
        (Nat.add_le_add (Nat.add_le_add_left hs1 4) (Nat.add_le_add_right hs2 2))
        (e1 := 4 + (nv 0 * (2 * nv 2 + 20) + 12) + (nv 2 + 10 * nv 3 + 26 + 2))
        (e2 := (nv 0 + nv 1) * (2 * nv 2 + 20) + 2 * nv 2 + 20 * nv 3 + 95),
      nadd_le [spks.length, opks.length, primUnitBulk cB maxB, maxB, advKeys.length] hb1 hb2
        (ea := nv 0 * (2 * nv 2 + nv 3)) (eb := nv 2 + nv 4 * nv 3)
        (rhs := (nv 0 + nv 1) * (2 * nv 2 + nv 3) + 2 * nv 2 + 2 * nv 4 * nv 3),
      nle_trans [spks.length, opks.length, primUnitHeap cH maxB, advKeys.length]
        (Nat.add_le_add hh1 (Nat.add_le_add_right hh2 2))
        (e1 := (nv 0 * (2 * nv 2 + 20) + 12) + (nv 2 + 12 * nv 3 + 22 + 2))
        (e2 := (nv 0 + nv 1) * (2 * nv 2 + 20) + 2 * nv 2 + 24 * nv 3 + 95)⟩
  | true =>
    refine evalOk_ifTrue_true_regs hA2 rfl rfl ((eval_koskOpkStmt hO hC hInst hHas hGO hAR
      opks advKeys bundle.opkB?
      (Nat.le_trans (Nat.add_le_add_right (Nat.max_le.mpr
        ⟨Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _), Nat.le_max_right _ _⟩) 3) hFuel)
      e2 (EnvAgrees.cons (hA2.get 2 rfl) (EnvAgrees.cons (hA2.get 3 rfl) (EnvAgrees.cons (hA2.get 8 rfl) EnvAgrees.nil)))).conseq rfl
      fun ok _ c3 ⟨h0, hq3, hc3⟩ => ⟨h0,
        by simp only [fcost_add_q, Nat.zero_add]; exact nle_trans [spks.length, opks.length] (Nat.add_le_add hq1 (Nat.add_le_add hq2 hq3)) (e1 := 2 * nv 0 + (1 + (2 * nv 1 + 1))) (e2 := 2 * (nv 0 + nv 1) + 2),
        fun {maxB} hSh hB hBun hallS hallO => ?_⟩)
    obtain ⟨hs1, hb1, hh1⟩ := hc1 hSh hB hBun.2.1 hallS; obtain ⟨hs2, hb2, hh2⟩ := hc2 hSh hB hBun.2.1
    obtain ⟨hs3, hb3, hh3⟩ := hc3 hSh hB hBun.2.2.2.1 hallO
    simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, Nat.zero_add]
    exact ⟨nle_trans [spks.length, opks.length, primUnitStep cS maxB, advKeys.length]
        (Nat.add_le_add (Nat.add_le_add_left hs1 4) (Nat.add_le_add hs2 (Nat.add_le_add_left hs3 1)))
        (e1 := 4 + (nv 0 * (2 * nv 2 + 20) + 12) + ((nv 2 + 10 * nv 3 + 26) + (1 + (nv 1 * (2 * nv 2 + 20) + nv 2 + 10 * nv 3 + 50))))
        (e2 := (nv 0 + nv 1) * (2 * nv 2 + 20) + 2 * nv 2 + 20 * nv 3 + 95),
      nle_trans [spks.length, opks.length, primUnitBulk cB maxB, maxB, advKeys.length]
        (Nat.add_le_add hb1 (Nat.add_le_add hb2 hb3))
        (e1 := nv 0 * (2 * nv 2 + nv 3) + ((nv 2 + nv 4 * nv 3) + (nv 1 * (2 * nv 2 + nv 3) + nv 2 + nv 4 * nv 3)))
        (e2 := (nv 0 + nv 1) * (2 * nv 2 + nv 3) + 2 * nv 2 + 2 * nv 4 * nv 3),
      nle_trans [spks.length, opks.length, primUnitHeap cH maxB, advKeys.length]
        (Nat.add_le_add hh1 (Nat.add_le_add hh2 hh3))
        (e1 := (nv 0 * (2 * nv 2 + 20) + 12) + ((nv 2 + 12 * nv 3 + 22) + (nv 1 * (2 * nv 2 + 20) + nv 2 + 12 * nv 3 + 50)))
        (e2 := (nv 0 + nv 1) * (2 * nv 2 + 20) + 2 * nv 2 + 24 * nv 3 + 95)⟩

theorem eval_koskBundleOkFn (hO : HandlesPrimOracle emitPrim oracleSem qCost)
    (hC : PrimCostBounded qCost cS cB cH) {p : FProg} (hInst : CryptoInstalled cryptoBaseId p)
    (hHas : p[idHasBytes]? = some ShcrProg.hasBytesFn) (hFP : p[idFindHonestPrin]? = some findHonestPrinFn)
    (hGS : p[idIsGameSpk]? = some isGameSpkFn) (hGO : p[idIsGameOpk]? = some isGameOpkFn)
    (hAR : p[idIsAdvReg]? = some isAdvRegFn)
    (ps : List (Nat × PrincipalEntry)) (spks : List ((Nat × Nat) × SpkBundleEntry))
    (opks : List ((Nat × Nat × Nat) × OpkEntry)) (advKeys : List (Bytes × Bytes))
    (bundle : PreKeyBundleInput) {fuel : Nat}
    (hFuel : max (max ps.length (max spks.length opks.length)) advKeys.length + 3 ≤ fuel) :
    EvalOk oracleSem p fuel koskBundleOkFn.body
      (mkCalleeEnv [
        .list (ps.map fun e => prinEntryToFVal e.1 e.2),
        .list (spks.map fun e => spkEntryToFVal e.1 e.2),
        .list (opks.map fun e => opkEntryToFVal e.1 e.2),
        .list (advKeys.map fun x => .bytes x.1),
        preKeyBundleToFVal bundle])
      (koskBundleOkSpec emitPrim ps spks opks advKeys bundle)
      (fun ok e' c =>
        e' 0 = .bool ok ∧
        c.q ≤ 2 * (ps.length + spks.length + opks.length) + 3 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          bundleBytesLe maxB bundle →
          (∀ e ∈ ps, e.2.ikAPk.length ≤ maxB) →
          (∀ e ∈ spks, e.2.spkPk.length ≤ maxB) →
          (∀ e ∈ opks, e.2.opkPk.length ≤ maxB) →
          c.steps ≤ (ps.length + spks.length + opks.length) * (2 * primUnitStep cS maxB + 20) +
            3 * primUnitStep cS maxB + 30 * advKeys.length + 160 ∧
          c.bulk ≤ (ps.length + spks.length + opks.length) * (2 * primUnitBulk cB maxB + maxB) +
            3 * primUnitBulk cB maxB + 3 * advKeys.length * maxB ∧
          c.heap ≤ (ps.length + spks.length + opks.length) * (2 * primUnitHeap cH maxB + 20) +
            3 * primUnitHeap cH maxB + 36 * advKeys.length + 160)) := by
  rcases fuel_succ_of_add_le hFuel with ⟨f', rfl, hf'⟩
  refine evalOk_peel_regs (n := 7) (s := koskBundleOkFn.body) (envAgrees_mkCalleeEnv _) rfl ?_
  intro _ hA0
  refine evalOk_seq_call_regs (args := [0, 5])
    (comp2 := fun p? => do
      let idOk ← if p?.isSome then pure true else isAdvRegSpec emitPrim advKeys bundle.ikB
      if !idOk then pure false else koskSpkSpec emitPrim spks opks advKeys bundle)
    (retOf := fun p? => optToFVal (fun e => prinEntryToFVal e.1 e.2) p?)
    hFP rfl hA0 rfl
    (eval_findHonestPrinFn hO hC hInst ps bundle.ikB
      (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) 2) hf'))
    (fun _ _ _ h => h.1) ?_
  intro p? _ c1 ⟨_, _, hq1, hc1⟩ _ hA1
  have hTail : ∀ (b : Bool) (mT : RegMap) (eT : FEnv) (cT : FCost),
      cT.q = 0 → cT.steps ≤ 4 → cT.bulk = 0 → cT.heap ≤ 8 →
      EnvAgrees eT mT →
      rmGet mT 1 = some (.list (spks.map fun e => spkEntryToFVal e.1 e.2)) →
      rmGet mT 2 = some (.list (opks.map fun e => opkEntryToFVal e.1 e.2)) →
      rmGet mT 3 = some (.list (advKeys.map fun x => .bytes x.1)) →
      rmGet mT 5 = some (.bytes bundle.ikB) →
      rmGet mT 7 = some (.bytes bundle.spkB) →
      rmGet mT 8 = some (optToFVal (fun q => .tuple [.nat q.1.toNat, .bytes q.2]) bundle.opkB?) →
      rmGet mT 12 = some (.bool b) →
      EvalOk oracleSem p (f' + 1)
        (.seq (.ifTrue 12 (.constBool 9 true) (.call 9 idIsAdvReg [3, 5]))
          (.ifTrue 9 koskSpkStmt (.constBool 0 false))) eT
        (do let idOk ← if b then pure true else isAdvRegSpec emitPrim advKeys bundle.ikB
            if !idOk then pure false else koskSpkSpec emitPrim spks opks advKeys bundle)
        (fun ok e' c => e' 0 = .bool ok ∧
          (cT + c).q ≤ 2 * (spks.length + opks.length) + 3 ∧
          (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → bundleBytesLe maxB bundle →
            (∀ e ∈ spks, e.2.spkPk.length ≤ maxB) → (∀ e ∈ opks, e.2.opkPk.length ≤ maxB) →
            (cT + c).steps ≤ (spks.length + opks.length) * (2 * primUnitStep cS maxB + 20) + 3 * primUnitStep cS maxB + 30 * advKeys.length + 130 ∧
            (cT + c).bulk ≤ (spks.length + opks.length) * (2 * primUnitBulk cB maxB + maxB) + 3 * primUnitBulk cB maxB + 3 * advKeys.length * maxB ∧
            (cT + c).heap ≤ (spks.length + opks.length) * (2 * primUnitHeap cH maxB + 20) + 3 * primUnitHeap cH maxB + 36 * advKeys.length + 130)) := by
    intro b mT eT cT hqT hsT hbT hhT hAT h1 h2 h3 h5 h7 h8 h12
    refine (ShcrEvalBase.EvalOk.seq_step
      (eval_orAdvReg hO hC hInst hHas hAR advKeys bundle.ikB (fuel := f' + 1)
        (Nat.le_trans (Nat.add_le_add_right (Nat.le_max_right _ _) 2) (Nat.le_trans hf' (Nat.le_succ _)))
        12 9 3 5 hAT b h12 h3 h5) ?_).conseq (by cases b <;> rfl) (fun _ _ _ h => h)
    intro idOk e2 c2 ⟨hA2, hq2, hc2⟩
    cases idOk with
    | false =>
      refine evalOk_ifTrue_false_regs hA2 rfl rfl (evalOk_block_regs hA2 rfl rfl fun _ hA3 =>
        ⟨hA3.get 0 rfl, by simp only [fcost_add_q, hqT, Nat.zero_add, Nat.add_zero]; exact Nat.le_trans hq2 (Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_left _ _)),
         fun {maxB} hSh hB hBun _ _ => ?_⟩)
      obtain ⟨hs2, hb2, hh2⟩ := hc2 hSh hB hBun.1
      simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, hbT, Nat.zero_add, Nat.add_zero]
      exact ⟨nle_trans [spks.length, opks.length, primUnitStep cS maxB, advKeys.length]
          (Nat.add_le_add hsT (Nat.add_le_add_right hs2 2))
          (e1 := 4 + (nv 2 + 10 * nv 3 + 26 + 2))
          (e2 := (nv 0 + nv 1) * (2 * nv 2 + 20) + 3 * nv 2 + 30 * nv 3 + 130),
        nle_trans [spks.length, opks.length, primUnitBulk cB maxB, maxB, advKeys.length] hb2
          (e1 := nv 2 + nv 4 * nv 3)
          (e2 := (nv 0 + nv 1) * (2 * nv 2 + nv 3) + 3 * nv 2 + 3 * nv 4 * nv 3),
        nle_trans [spks.length, opks.length, primUnitHeap cH maxB, advKeys.length]
          (Nat.add_le_add hhT (Nat.add_le_add_right hh2 2))
          (e1 := 8 + (nv 2 + 12 * nv 3 + 22 + 2))
          (e2 := (nv 0 + nv 1) * (2 * nv 2 + 20) + 3 * nv 2 + 36 * nv 3 + 130)⟩
    | true =>
      refine evalOk_ifTrue_true_regs hA2 rfl rfl ((eval_koskSpkStmt hO hC hInst hHas hGS hGO hAR
        spks opks advKeys bundle
        (Nat.le_trans (Nat.add_le_add_right (Nat.max_le.mpr
          ⟨Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _), Nat.le_max_right _ _⟩) 3) hFuel)
        e2 (EnvAgrees.cons (hA2.get 1 (by simp [rmSet, rmGet, h1])) (EnvAgrees.cons (hA2.get 2 (by simp [rmSet, rmGet, h2]))
          (EnvAgrees.cons (hA2.get 3 (by simp [rmSet, rmGet, h3])) (EnvAgrees.cons (hA2.get 7 (by simp [rmSet, rmGet, h7]))
            (EnvAgrees.cons (hA2.get 8 (by simp [rmSet, rmGet, h8])) EnvAgrees.nil)))))).conseq rfl
        fun ok _ c3 ⟨h0, hq3, hc3⟩ => ⟨h0,
          (by simp only [fcost_add_q, hqT, Nat.zero_add]
              exact nadd_le [spks.length, opks.length] hq2 hq3 (ea := 1) (eb := 2 * (nv 0 + nv 1) + 2) (rhs := 2 * (nv 0 + nv 1) + 3)),
          fun {maxB} hSh hB hBun hallS hallO => ?_⟩)
      obtain ⟨hs2, hb2, hh2⟩ := hc2 hSh hB hBun.1; obtain ⟨hs3, hb3, hh3⟩ := hc3 hSh hB hBun hallS hallO
      simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, hbT, Nat.zero_add]
      exact ⟨nle_trans [spks.length, opks.length, primUnitStep cS maxB, advKeys.length]
          (Nat.add_le_add hsT (Nat.add_le_add hs2 (Nat.add_le_add_left hs3 1)))
          (e1 := 4 + ((nv 2 + 10 * nv 3 + 26) + (1 + ((nv 0 + nv 1) * (2 * nv 2 + 20) + 2 * nv 2 + 20 * nv 3 + 95))))
          (e2 := (nv 0 + nv 1) * (2 * nv 2 + 20) + 3 * nv 2 + 30 * nv 3 + 130),
        nle_trans [spks.length, opks.length, primUnitBulk cB maxB, maxB, advKeys.length]
          (Nat.add_le_add hb2 hb3)
          (e1 := (nv 2 + nv 4 * nv 3) + ((nv 0 + nv 1) * (2 * nv 2 + nv 3) + 2 * nv 2 + 2 * nv 4 * nv 3))
          (e2 := (nv 0 + nv 1) * (2 * nv 2 + nv 3) + 3 * nv 2 + 3 * nv 4 * nv 3),
        nle_trans [spks.length, opks.length, primUnitHeap cH maxB, advKeys.length]
          (Nat.add_le_add hhT (Nat.add_le_add hh2 hh3))
          (e1 := 8 + ((nv 2 + 12 * nv 3 + 22) + ((nv 0 + nv 1) * (2 * nv 2 + 20) + 2 * nv 2 + 24 * nv 3 + 95)))
          (e2 := (nv 0 + nv 1) * (2 * nv 2 + 20) + 3 * nv 2 + 36 * nv 3 + 130)⟩
  have hWrap : ∀ {ok : Bool} {e' : FEnv} {c : FCost}, (e' 0 = .bool ok ∧ c.q ≤ 2 * (spks.length + opks.length) + 3 ∧
      (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → bundleBytesLe maxB bundle →
        (∀ e ∈ spks, e.2.spkPk.length ≤ maxB) → (∀ e ∈ opks, e.2.opkPk.length ≤ maxB) →
        c.steps ≤ (spks.length + opks.length) * (2 * primUnitStep cS maxB + 20) + 3 * primUnitStep cS maxB + 30 * advKeys.length + 130 ∧
        c.bulk ≤ (spks.length + opks.length) * (2 * primUnitBulk cB maxB + maxB) + 3 * primUnitBulk cB maxB + 3 * advKeys.length * maxB ∧
        c.heap ≤ (spks.length + opks.length) * (2 * primUnitHeap cH maxB + 20) + 3 * primUnitHeap cH maxB + 36 * advKeys.length + 130)) →
      e' 0 = .bool ok ∧
      ({} + { steps := 1 } + { steps := 1 } + { steps := 1 } + { steps := 1 } + { steps := 1 } + { steps := 1 } + { steps := 1 } +
        ({ steps := [0, 5].length + 2 } + c1 + c)).q ≤ 2 * (ps.length + spks.length + opks.length) + 3 ∧
      (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → bundleBytesLe maxB bundle →
        (∀ e ∈ ps, e.2.ikAPk.length ≤ maxB) → (∀ e ∈ spks, e.2.spkPk.length ≤ maxB) → (∀ e ∈ opks, e.2.opkPk.length ≤ maxB) →
        ({} + { steps := 1 } + { steps := 1 } + { steps := 1 } + { steps := 1 } + { steps := 1 } + { steps := 1 } + { steps := 1 } +
          ({ steps := [0, 5].length + 2 } + c1 + c)).steps ≤ (ps.length + spks.length + opks.length) * (2 * primUnitStep cS maxB + 20) + 3 * primUnitStep cS maxB + 30 * advKeys.length + 160 ∧
        ({} + { steps := 1 } + { steps := 1 } + { steps := 1 } + { steps := 1 } + { steps := 1 } + { steps := 1 } + { steps := 1 } +
          ({ steps := [0, 5].length + 2 } + c1 + c)).bulk ≤ (ps.length + spks.length + opks.length) * (2 * primUnitBulk cB maxB + maxB) + 3 * primUnitBulk cB maxB + 3 * advKeys.length * maxB ∧
        ({} + { steps := 1 } + { steps := 1 } + { steps := 1 } + { steps := 1 } + { steps := 1 } + { steps := 1 } + { steps := 1 } +
          ({ steps := [0, 5].length + 2 } + c1 + c)).heap ≤ (ps.length + spks.length + opks.length) * (2 * primUnitHeap cH maxB + 20) + 3 * primUnitHeap cH maxB + 36 * advKeys.length + 160) := by
    intro ok e' c ⟨h0, hqR, hcR⟩
    refine ⟨h0, ?_, fun {maxB} hSh hB hBun hallP hallS hallO => ?_⟩
    · simp only [fcost_add_q, Nat.zero_add]
      exact nadd_le [ps.length, spks.length, opks.length] hq1 hqR
        (ea := 2 * nv 0) (eb := 2 * (nv 1 + nv 2) + 3) (rhs := 2 * (nv 0 + nv 1 + nv 2) + 3)
    obtain ⟨hs1, hb1, hh1⟩ := hc1 hSh hB hBun.1 hallP
    obtain ⟨hsR, hbR, hhR⟩ := hcR hSh hB hBun hallS hallO
    simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, Nat.zero_add]
    exact ⟨nle_trans [ps.length, spks.length, opks.length, primUnitStep cS maxB, advKeys.length]
        (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hs1 4) hsR) 7)
        (e1 := 7 + (4 + (nv 0 * (2 * nv 3 + 20) + 12) + ((nv 1 + nv 2) * (2 * nv 3 + 20) + 3 * nv 3 + 30 * nv 4 + 130)))
        (e2 := (nv 0 + nv 1 + nv 2) * (2 * nv 3 + 20) + 3 * nv 3 + 30 * nv 4 + 160),
      nadd_le [ps.length, spks.length, opks.length, primUnitBulk cB maxB, maxB, advKeys.length] hb1 hbR
        (ea := nv 0 * (2 * nv 3 + nv 4))
        (eb := (nv 1 + nv 2) * (2 * nv 3 + nv 4) + 3 * nv 3 + 3 * nv 5 * nv 4)
        (rhs := (nv 0 + nv 1 + nv 2) * (2 * nv 3 + nv 4) + 3 * nv 3 + 3 * nv 5 * nv 4),
      nadd_le [ps.length, spks.length, opks.length, primUnitHeap cH maxB, advKeys.length] hh1 hhR
        (ea := nv 0 * (2 * nv 3 + 20) + 12)
        (eb := (nv 1 + nv 2) * (2 * nv 3 + 20) + 3 * nv 3 + 36 * nv 4 + 130)
        (rhs := (nv 0 + nv 1 + nv 2) * (2 * nv 3 + 20) + 3 * nv 3 + 36 * nv 4 + 160)⟩
  cases p? with
  | none =>
    refine evalOk_peel_regs (n := 3) hA1 rfl ?_; intro eT hAT
    exact (hTail false _ eT _ rfl (Nat.le_of_ble_eq_true rfl) rfl (Nat.le_of_ble_eq_true rfl) hAT rfl rfl rfl rfl rfl rfl rfl).conseq rfl
      fun _ _ _ h => hWrap h
  | some pEntry =>
    refine evalOk_peel_regs (n := 3) hA1 rfl ?_; intro eT hAT
    exact (hTail true _ eT _ rfl (Nat.le_of_ble_eq_true rfl) rfl (Nat.le_of_ble_eq_true rfl) hAT rfl rfl rfl rfl rfl rfl rfl).conseq rfl
      fun _ _ _ h => hWrap h

end EvalOps

/-! ## 5. `simulateQ (primBaseImpl P)` Coupling Lemmas -/

theorem simulateQ_primQueryOp (P : Primitives) (q : PrimQuery) :
    simulateQ (primBaseImpl P) (primQueryOp q) = primImpl P q := by
  change simulateQ (primBaseImpl P) (HasQuery.query (spec := PrimBaseSpec) (Sum.inr q)) = _
  rw [simulateQ_HasQuery_query]; rfl
theorem simulateQ_primQ (P : Primitives) (q : PrimQuery) :
    simulateQ (primBaseImpl P) (primQ q) = primImpl P q := by
  change simulateQ (primBaseImpl P) (HasQuery.query (spec := PrimBaseSpec) (Sum.inr q)) = _
  rw [simulateQ_HasQuery_query]; rfl
theorem simulateQ_primQueryOp_pow8 (P : Primitives) (x : Bytes) :
    simulateQ (α := Bytes) (primBaseImpl P) (primQueryOp (.pow8 x)) = pure (P.pow8 x) := simulateQ_primQueryOp P (.pow8 x)
theorem simulateQ_primQueryOp_x25519 (P : Primitives) (sk pk : Bytes) :
    simulateQ (α := Bytes) (primBaseImpl P) (primQueryOp (.x25519 sk pk)) = pure (P.x25519 sk pk) := simulateQ_primQueryOp P (.x25519 sk pk)
theorem simulateQ_primQueryOp_x25519Base (P : Primitives) (sk : Bytes) :
    simulateQ (α := Bytes) (primBaseImpl P) (primQueryOp (.x25519Base sk)) = pure (P.x25519Base sk) := simulateQ_primQueryOp P (.x25519Base sk)
theorem simulateQ_primQueryOp_isCanonical (P : Primitives) (pk : Bytes) :
    simulateQ (α := Bool) (primBaseImpl P) (primQueryOp (.isCanonical pk)) = pure (P.isCanonical pk) := simulateQ_primQueryOp P (.isCanonical pk)
theorem simulateQ_primQueryOp_sigSign (P : Primitives) (sk m r : Bytes) :
    simulateQ (α := Bytes) (primBaseImpl P) (primQueryOp (.sigSign sk m r)) = pure (P.sigSign sk m r) := simulateQ_primQueryOp P (.sigSign sk m r)
theorem simulateQ_primQueryOp_sigVerify (P : Primitives) (pk m sg : Bytes) :
    simulateQ (α := Bool) (primBaseImpl P) (primQueryOp (.sigVerify pk m sg)) = pure (P.sigVerify pk m sg) := simulateQ_primQueryOp P (.sigVerify pk m sg)
theorem simulateQ_primQueryOp_kemKeyGen (P : Primitives) (seed : Bytes) :
    simulateQ (α := Bytes × Bytes) (primBaseImpl P) (primQueryOp (.kemKeyGen seed)) = pure (P.kemKeyGen seed) := simulateQ_primQueryOp P (.kemKeyGen seed)
theorem simulateQ_primQueryOp_kemEncaps (P : Primitives) (pk r : Bytes) :
    simulateQ (α := Option (Bytes × Bytes)) (primBaseImpl P) (primQueryOp (.kemEncaps pk r)) = pure (P.kemEncaps pk r) := simulateQ_primQueryOp P (.kemEncaps pk r)
theorem simulateQ_primQueryOp_kemDecaps (P : Primitives) (sk ct : Bytes) :
    simulateQ (α := Option Bytes) (primBaseImpl P) (primQueryOp (.kemDecaps sk ct)) = pure (P.kemDecaps sk ct) := simulateQ_primQueryOp P (.kemDecaps sk ct)
theorem simulateQ_primQ_pow8 (P : Primitives) (x : Bytes) :
    simulateQ (α := Bytes) (primBaseImpl P) (primQ (.pow8 x)) = pure (P.pow8 x) := simulateQ_primQ P (.pow8 x)
theorem simulateQ_primQ_x25519 (P : Primitives) (sk pk : Bytes) :
    simulateQ (α := Bytes) (primBaseImpl P) (primQ (.x25519 sk pk)) = pure (P.x25519 sk pk) := simulateQ_primQ P (.x25519 sk pk)
theorem simulateQ_primQ_x25519Base (P : Primitives) (sk : Bytes) :
    simulateQ (α := Bytes) (primBaseImpl P) (primQ (.x25519Base sk)) = pure (P.x25519Base sk) := simulateQ_primQ P (.x25519Base sk)
theorem simulateQ_primQ_isCanonical (P : Primitives) (pk : Bytes) :
    simulateQ (α := Bool) (primBaseImpl P) (primQ (.isCanonical pk)) = pure (P.isCanonical pk) := simulateQ_primQ P (.isCanonical pk)
theorem simulateQ_primQ_sigSign (P : Primitives) (sk m r : Bytes) :
    simulateQ (α := Bytes) (primBaseImpl P) (primQ (.sigSign sk m r)) = pure (P.sigSign sk m r) := simulateQ_primQ P (.sigSign sk m r)
theorem simulateQ_primQ_sigVerify (P : Primitives) (pk m sg : Bytes) :
    simulateQ (α := Bool) (primBaseImpl P) (primQ (.sigVerify pk m sg)) = pure (P.sigVerify pk m sg) := simulateQ_primQ P (.sigVerify pk m sg)
theorem simulateQ_primQ_kemKeyGen (P : Primitives) (seed : Bytes) :
    simulateQ (α := Bytes × Bytes) (primBaseImpl P) (primQ (.kemKeyGen seed)) = pure (P.kemKeyGen seed) := simulateQ_primQ P (.kemKeyGen seed)
theorem simulateQ_primQ_kemEncaps (P : Primitives) (pk r : Bytes) :
    simulateQ (α := Option (Bytes × Bytes)) (primBaseImpl P) (primQ (.kemEncaps pk r)) = pure (P.kemEncaps pk r) := simulateQ_primQ P (.kemEncaps pk r)
theorem simulateQ_primQ_kemDecaps (P : Primitives) (sk ct : Bytes) :
    simulateQ (α := Option Bytes) (primBaseImpl P) (primQ (.kemDecaps sk ct)) = pure (P.kemDecaps sk ct) := simulateQ_primQ P (.kemDecaps sk ct)

theorem simulateQ_primBaseImpl_embedUnif {α : Type} (P : Primitives) (mx : ProbComp α) :
    simulateQ (primBaseImpl P) (embedUnif mx) = mx := by
  induction mx using OracleComp.inductionOn with
  | pure a => simp [embedUnif]
  | query_bind t mx ih => simp only [embedUnif, OracleComp.liftComp_bind, simulateQ_bind]; congr 1; funext u; exact ih u

theorem simulateQ_pow8EqSpec (P : Primitives) (a b : Bytes) :
    simulateQ (primBaseImpl P) (pow8EqSpec primQueryOp a b) = pure (P.pow8 a == P.pow8 b) := by
  simp only [pow8EqSpec, simulateQ_bind, simulateQ_pure, simulateQ_primQueryOp_pow8, pure_bind]
  by_cases h : P.pow8 a = P.pow8 b <;> simp [h]

theorem simulateQ_checkBundleSigsSpec (P : Primitives) (sigPkB spkB spkSig pqspkB pqspkSig : Bytes) :
    simulateQ (primBaseImpl P) (checkBundleSigsSpec primQueryOp sigPkB spkB spkSig pqspkB pqspkSig) =
      pure (P.sigVerify sigPkB (encodeEC spkB) spkSig && P.sigVerify sigPkB (encodeKEM pqspkB) pqspkSig) := by
  simp only [checkBundleSigsSpec, simulateQ_bind, simulateQ_pure, simulateQ_primQueryOp_sigVerify, pure_bind]

theorem evalDistEq_simulateQ_sampleKemKeyGenSpec (P : Primitives) :
    EvalDistEq (simulateQ (primBaseImpl P) (sampleKemKeyGenSpec primQueryOp))
      (simulateQ (primBaseImpl P) sampleKemKeyGenPrim) := by
  simp only [sampleKemKeyGenSpec, sampleKemKeyGenPrim, simulateQ_bind,
    simulateQ_primQueryOp_kemKeyGen, simulateQ_primQ_kemKeyGen, simulateQ_primBaseImpl_embedUnif]
  exact EvalDistEq.bind (evalDistEq_simulateQ_sampleBytes_64 P) (fun _ => EvalDistEq.refl _)

theorem simulateQ_findMPrim {α : Type} (P : Primitives) (p : α → OracleComp PrimBaseSpec Bool)
    (f : α → Bool) (hp : ∀ x, simulateQ (primBaseImpl P) (p x) = pure (f x)) :
    ∀ xs : List α, simulateQ (primBaseImpl P) (findMPrim p xs) = pure (xs.find? f)
  | [] => by simp [findMPrim]
  | x :: rest => by simp only [findMPrim, simulateQ_bind, hp, pure_bind, List.find?_cons]; cases f x <;> simp [simulateQ_findMPrim P p f hp rest]

theorem simulateQ_anyMPrim {α : Type} (P : Primitives) (p : α → OracleComp PrimBaseSpec Bool)
    (f : α → Bool) (hp : ∀ x, simulateQ (primBaseImpl P) (p x) = pure (f x)) :
    ∀ xs : List α, simulateQ (primBaseImpl P) (anyMPrim p xs) = pure (xs.any f)
  | [] => by simp [anyMPrim]
  | x :: rest => by simp only [anyMPrim, simulateQ_bind, hp, pure_bind, List.any_cons]; cases f x <;> simp [simulateQ_anyMPrim P p f hp rest]

theorem simulateQ_findHonestPrinSpec (P : Primitives) (ps : List (Nat × PrincipalEntry)) (ikB : Bytes) :
    simulateQ (primBaseImpl P) (findHonestPrinSpec primQueryOp ps ikB) =
      pure (ps.find? fun e => P.pow8 ikB == P.pow8 e.2.ikAPk) := by
  induction ps with
  | nil => simp [findHonestPrinSpec]
  | cons e rest ih =>
    simp only [findHonestPrinSpec, simulateQ_bind, simulateQ_pow8EqSpec, pure_bind, List.find?_cons]
    cases (P.pow8 ikB == P.pow8 e.2.ikAPk) <;> simp [ih]

theorem simulateQ_findHonestPrincipalPrim (P : Primitives) (S : Setup)
    (ps : List (Nat × PrincipalEntry)) (ikB : Bytes) (hLen : ps.length ≤ S.N_dh) :
    simulateQ (primBaseImpl P) (findHonestPrinSpec primQueryOp ps ikB) =
      simulateQ (primBaseImpl P) (findHonestPrincipalPrim S ps ikB) := by
  rw [simulateQ_findHonestPrinSpec, findHonestPrincipalPrim, List.take_of_length_le hLen,
    simulateQ_findMPrim P _ (fun e => P.pow8 ikB == P.pow8 e.2.ikAPk)]
  intro ⟨_, e⟩; simp only [simulateQ_bind, simulateQ_pure, simulateQ_primQ_pow8, pure_bind]

theorem simulateQ_anyPow8Spec {α : Type} (P : Primitives) (keyOf : α → Bytes) (xs : List α) (pk : Bytes) :
    simulateQ (primBaseImpl P) (anyPow8Spec primQueryOp keyOf xs pk) =
      pure (xs.any fun x => P.pow8 (keyOf x) == P.pow8 pk) := by
  induction xs with
  | nil => simp [anyPow8Spec]
  | cons x rest ih =>
    simp only [anyPow8Spec, simulateQ_bind, simulateQ_pow8EqSpec, pure_bind, List.any_cons]
    cases (P.pow8 (keyOf x) == P.pow8 pk) <;> simp [ih]

theorem simulateQ_isGameSpkSpec (P : Primitives) (S : Setup)
    (spks : List ((Nat × Nat) × SpkBundleEntry)) (pk : Bytes) (hLen : spks.length ≤ S.N_dh) :
    simulateQ (primBaseImpl P) (isGameSpkSpec primQueryOp spks pk) =
      simulateQ (primBaseImpl P) (isGameSpkPrim S spks pk) := by
  rw [isGameSpkSpec, simulateQ_anyPow8Spec, isGameSpkPrim, List.take_of_length_le hLen,
    simulateQ_anyMPrim P _ (fun e => P.pow8 e.2.spkPk == P.pow8 pk)]
  intro ⟨_, b⟩; simp only [simulateQ_bind, simulateQ_pure, simulateQ_primQ_pow8, pure_bind]

theorem simulateQ_isGameOpkSpec (P : Primitives) (S : Setup)
    (opks : List ((Nat × Nat × Nat) × OpkEntry)) (pk : Bytes) (hLen : opks.length ≤ S.N_dh) :
    simulateQ (primBaseImpl P) (isGameOpkSpec primQueryOp opks pk) =
      simulateQ (primBaseImpl P) (isGameOpkPrim S opks pk) := by
  rw [isGameOpkSpec, simulateQ_anyPow8Spec, isGameOpkPrim, List.take_of_length_le hLen,
    simulateQ_anyMPrim P _ (fun e => P.pow8 e.2.opkPk == P.pow8 pk)]
  intro ⟨_, o⟩; simp only [simulateQ_bind, simulateQ_pure, simulateQ_primQ_pow8, pure_bind]

private theorem decide_mem_map_fst_eq_any (advKeys : List (Bytes × Bytes)) (x : Bytes) :
    decide (x ∈ advKeys.map Prod.fst) = advKeys.any (fun p => x == p.1) := by
  induction advKeys with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.mem_cons, List.any_cons]
    by_cases h : x = a.1; · subst h; simp
    · simp [h, beq_false_of_ne h, ih]

theorem simulateQ_isAdvRegSpec (P : Primitives) (advKeys : List (Bytes × Bytes)) (pk : Bytes) :
    simulateQ (primBaseImpl P) (isAdvRegSpec primQueryOp advKeys pk) =
      simulateQ (primBaseImpl P) (isAdvRegisteredPrim advKeys pk) := by
  simp only [isAdvRegSpec, isAdvRegisteredPrim, simulateQ_bind, simulateQ_pure,
    simulateQ_primQueryOp_pow8, simulateQ_primQ_pow8, pure_bind, decide_mem_map_fst_eq_any]

private theorem simulateQ_ifTrue_or {P : Primitives} {b : Bool} {m : OracleComp PrimBaseSpec Bool}
    {r : Bool} (hm : simulateQ (primBaseImpl P) m = pure r) :
    simulateQ (primBaseImpl P) (if b then pure true else m) = pure (b || r) := by cases b <;> simp [hm]

theorem simulateQ_koskBundleOkSpec (P : Primitives) (S : Setup)
    (ps : List (Nat × PrincipalEntry)) (spks : List ((Nat × Nat) × SpkBundleEntry))
    (opks : List ((Nat × Nat × Nat) × OpkEntry)) (advKeys : List (Bytes × Bytes))
    (bundle : PreKeyBundleInput) (hP : ps.length ≤ S.N_dh) (hS : spks.length ≤ S.N_dh) (hO : opks.length ≤ S.N_dh) :
    simulateQ (primBaseImpl P) (koskBundleOkSpec primQueryOp ps spks opks advKeys bundle) =
      simulateQ (primBaseImpl P) (koskBundleOkPrim S ps spks opks advKeys bundle) := by
  have hAdv : ∀ pk, simulateQ (primBaseImpl P) (isAdvRegisteredPrim advKeys pk) =
      pure (advKeys.any fun p => P.pow8 pk == p.1) := fun pk => by
    simp only [isAdvRegisteredPrim, simulateQ_bind, simulateQ_pure, simulateQ_primQ_pow8, pure_bind]
  have hAdvV : ∀ pk, simulateQ (primBaseImpl P) (isAdvRegSpec primQueryOp advKeys pk) =
      pure (advKeys.any fun p => P.pow8 pk == p.1) := fun pk => by rw [simulateQ_isAdvRegSpec, hAdv]
  have hIdP : simulateQ (primBaseImpl P) (findHonestPrincipalPrim S ps bundle.ikB) =
      pure (ps.find? fun e => P.pow8 bundle.ikB == P.pow8 e.2.ikAPk) := by
    rw [← simulateQ_findHonestPrincipalPrim P S ps bundle.ikB hP, simulateQ_findHonestPrinSpec]
  have hSpkV : simulateQ (primBaseImpl P) (isGameSpkSpec primQueryOp spks bundle.spkB) =
      pure (spks.any fun e => P.pow8 e.2.spkPk == P.pow8 bundle.spkB) := by rw [isGameSpkSpec, simulateQ_anyPow8Spec]
  have hSpkP : simulateQ (primBaseImpl P) (isGameSpkPrim S spks bundle.spkB) =
      pure (spks.any fun e => P.pow8 e.2.spkPk == P.pow8 bundle.spkB) := by rw [← simulateQ_isGameSpkSpec P S spks bundle.spkB hS, hSpkV]
  have hOpkV : ∀ pk, simulateQ (primBaseImpl P) (isGameOpkSpec primQueryOp opks pk) =
      pure (opks.any fun e => P.pow8 e.2.opkPk == P.pow8 pk) := fun pk => by rw [isGameOpkSpec, simulateQ_anyPow8Spec]
  have hOpkP : ∀ pk, simulateQ (primBaseImpl P) (isGameOpkPrim S opks pk) =
      pure (opks.any fun e => P.pow8 e.2.opkPk == P.pow8 pk) := fun pk => by rw [← simulateQ_isGameOpkSpec P S opks pk hO, hOpkV]
  simp only [koskBundleOkSpec, koskBundleOkPrim, isGameIdKeyPrim,
    simulateQ_bind, simulateQ_pure, simulateQ_findHonestPrinSpec, hIdP, hSpkP, hAdv, pure_bind]
  have hTail : ∀ (bOpk : Bool) (mOpk : OracleComp PrimBaseSpec Bool), simulateQ (primBaseImpl P) mOpk = pure bOpk →
      simulateQ (primBaseImpl P) (do
        let idOk ← if (ps.find? fun e => P.pow8 bundle.ikB == P.pow8 e.2.ikAPk).isSome
          then pure true else isAdvRegSpec primQueryOp advKeys bundle.ikB
        if !idOk then pure false
        else do
          let spkG ← isGameSpkSpec primQueryOp spks bundle.spkB
          let spkOk ← if spkG then pure true else isAdvRegSpec primQueryOp advKeys bundle.spkB
          if !spkOk then pure false else mOpk) =
      pure (((ps.find? fun e => P.pow8 bundle.ikB == P.pow8 e.2.ikAPk).isSome ||
          advKeys.any fun p => P.pow8 bundle.ikB == p.1) &&
        (spks.any (fun e => P.pow8 e.2.spkPk == P.pow8 bundle.spkB) ||
          advKeys.any fun p => P.pow8 bundle.spkB == p.1) && bOpk) := by
    intro bOpk mOpk hm
    have hSpkTail : simulateQ (primBaseImpl P) (do
        let spkG ← isGameSpkSpec primQueryOp spks bundle.spkB
        let spkOk ← if spkG then pure true else isAdvRegSpec primQueryOp advKeys bundle.spkB
        if !spkOk then pure false else mOpk) =
        pure ((spks.any (fun e => P.pow8 e.2.spkPk == P.pow8 bundle.spkB) ||
          advKeys.any fun p => P.pow8 bundle.spkB == p.1) && bOpk) := by
      simp only [simulateQ_bind, hSpkV, pure_bind]
      cases (spks.any fun e => P.pow8 e.2.spkPk == P.pow8 bundle.spkB)
      · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, hAdvV, pure_bind, Bool.false_or]
        cases (advKeys.any fun p => P.pow8 bundle.spkB == p.1) <;> simp [hm]
      · simp [hm]
    cases (ps.find? fun e => P.pow8 bundle.ikB == P.pow8 e.2.ikAPk).isSome
    · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, hAdvV, pure_bind, Bool.false_or]
      cases (advKeys.any fun p => P.pow8 bundle.ikB == p.1)
      · simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]; exact hSpkTail
    · simp only [↓reduceIte, pure_bind, Bool.not_true, Bool.false_eq_true, Bool.true_or, Bool.true_and]; exact hSpkTail
  cases bundle.opkB? with
  | none => simp only [simulateQ_pure]; exact hTail true (pure true) (by simp)
  | some pair =>
    rcases pair with ⟨_, opkPk⟩; simp only [simulateQ_bind, simulateQ_pure, hOpkP, hAdv, pure_bind]
    have hMOpk : simulateQ (primBaseImpl P) (do
        let opkG ← isGameOpkSpec primQueryOp opks opkPk
        if opkG then pure true else isAdvRegSpec primQueryOp advKeys opkPk) =
        pure ((opks.any fun e => P.pow8 e.2.opkPk == P.pow8 opkPk) || advKeys.any fun p => P.pow8 opkPk == p.1) := by
      simp only [simulateQ_bind, hOpkV, pure_bind, simulateQ_ifTrue_or (hAdvV opkPk)]
    exact hTail _ _ hMOpk

theorem simulateQ_koskSenderOk (P : Primitives) (S : Setup)
    (ps : List (Nat × PrincipalEntry)) (advKeys : List (Bytes × Bytes)) (ikAPk : Bytes) (hP : ps.length ≤ S.N_dh) :
    simulateQ (primBaseImpl P) (do
        let p? ← findHonestPrinSpec primQueryOp ps ikAPk
        if p?.isSome then pure true else isAdvRegSpec primQueryOp advKeys ikAPk) =
      simulateQ (primBaseImpl P) (koskSenderOkPrim S ps advKeys ikAPk) := by
  have hIdP : simulateQ (primBaseImpl P) (findHonestPrincipalPrim S ps ikAPk) =
      pure (ps.find? fun e => P.pow8 ikAPk == P.pow8 e.2.ikAPk) := by
    rw [← simulateQ_findHonestPrincipalPrim P S ps ikAPk hP, simulateQ_findHonestPrinSpec]
  have hAdv : simulateQ (primBaseImpl P) (isAdvRegisteredPrim advKeys ikAPk) =
      pure (advKeys.any fun p => P.pow8 ikAPk == p.1) := by
    simp only [isAdvRegisteredPrim, simulateQ_bind, simulateQ_pure, simulateQ_primQ_pow8, pure_bind]
  simp only [koskSenderOkPrim, isGameIdKeyPrim, simulateQ_bind, simulateQ_pure,
    simulateQ_findHonestPrinSpec, hIdP, hAdv, pure_bind]
  cases (ps.find? fun e => P.pow8 ikAPk == P.pow8 e.2.ikAPk) with
  | none => simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, simulateQ_isAdvRegSpec, hAdv, Bool.false_or]
  | some _ => simp

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers
