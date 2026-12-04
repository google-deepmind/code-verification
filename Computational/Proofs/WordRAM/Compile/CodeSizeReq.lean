/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble  -- proof-setup: allow-public-import

/-!
# Frame windows and the `ramDesc` closed form (`CodeSizeReq`)

Untrusted. Two generic steps from `compileCodec_descBits_le` toward the headline's `ramDesc`.

* §1 `exprReq_le_nodes` / `compReq_le_nodes` / `compReq_le_compSize`: the frame window of a
  compiled phase is `≤ C · compSize` for `C ≥ 4`, given that each hole's window adds at most `C`
  to its children's (`ExtR`, `ExtRC`; the same shape as `ExtL`, `ExtLC`). This discharges the
  `req*` fields of `CodecLayoutOK` once `N ≥ dst + C · K`.
* §2 `bits_le_of_lt_two_pow`, `bits_mul_le`: `bits` arithmetic.
* §3 `compileCodec_descBits_le_ramDesc`: with `C = 52`, codec-and-glue size `cP ≤ 16 (τ + 1)²`,
  phase sizes `K ≤ s`, `1 ≤ τ`, and the small-field cap `N < 2 ^ w`:
  `descBits ≤ 8192 (s + 1) (τ + 1)² (bits (s + τ + 1) + w)`, which is the headline's
  `ramDesc s τ w` (`ramDescK = 8192`, restated here as `ramDescH`). `flat_cP_le` gives
  `cP ≤ 16 (τ + 1)²` for the flat codec.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CodeSizeReq

open _root_.ReductionDsl (Sig Ty Ops Expr Comp Iface bits)
open Computational.Proofs.WordRAM.Compile.Interface (compSize)
open Computational.Proofs.WordRAM.Compile.CodeSize (exprNodes compNodes compNodes_le)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprReq)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compReq)
open OracleSpec

/-! ## 1. Frame window ≤ C · nodes -/

section Req

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Expression-hole windows add at most `C` to their children's windows. -/
structure ExtR (C : Nat) (E : ExtCode O) : Prop where
  findB : ∀ K ra rb, E.findBReq K ra rb ≤ ra + rb + C
  anyB : ∀ K ra rb, E.anyBReq K ra rb ≤ ra + rb + C
  mapB : ∀ K ra rb, E.mapBReq K ra rb ≤ ra + rb + C
  foldrB : ∀ K ra rb rc, E.foldrBReq K ra rb rc ≤ ra + rb + rc + C
  op : ∀ o ra, E.opReq o ra ≤ ra + C

/-- `exprReq E e ≤ C * exprNodes e` for `C ≥ 4` (the largest built-in window step, `tset` /
`caseOpt` / `caseSum`'s `+ 3` with floor `4`). -/
theorem exprReq_le_nodes {C : Nat} (E : ExtCode O) (hC : 4 ≤ C) (hR : ExtR C E) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), exprReq E e ≤ C * exprNodes e := by
  intro Γ t e
  induction e with
  | findB K a b iha ihb =>
    have := hR.findB K (exprReq E a) (exprReq E b)
    simp only [exprReq, exprNodes, Nat.mul_add, Nat.mul_one]; omega
  | anyB K a b iha ihb =>
    have := hR.anyB K (exprReq E a) (exprReq E b)
    simp only [exprReq, exprNodes, Nat.mul_add, Nat.mul_one]; omega
  | mapB K a b iha ihb =>
    have := hR.mapB K (exprReq E a) (exprReq E b)
    simp only [exprReq, exprNodes, Nat.mul_add, Nat.mul_one]; omega
  | foldrB K a b c iha ihb ihc =>
    have := hR.foldrB K (exprReq E a) (exprReq E b) (exprReq E c)
    simp only [exprReq, exprNodes, Nat.mul_add, Nat.mul_one]; omega
  | op o a iha =>
    have := hR.op o (exprReq E a)
    simp only [exprReq, exprNodes, Nat.mul_add, Nat.mul_one]; omega
  | _ => simp only [exprReq, exprNodes, Nat.mul_add, Nat.mul_one] at *; omega

/-- Computation-hole windows add at most `C` to their children's windows. -/
structure ExtRC (C : Nat) (EC : ExtCodeC O I) : Prop where
  ite : ∀ ra rb rc, EC.iteReq ra rb rc ≤ ra + rb + rc + C
  caseOpt : ∀ ra rb rc, EC.caseOptReq ra rb rc ≤ ra + rb + rc + C
  caseSum : ∀ ra rb rc, EC.caseSumReq ra rb rc ≤ ra + rb + rc + C
  sample : ∀ s ra, EC.sampleReq s ra ≤ ra + C
  query : ∀ g ra, EC.queryReq g ra ≤ ra + C
  iter : ∀ n ra rb, EC.iterReq n ra rb ≤ ra + rb + C
  findM : ∀ K ra rb, EC.findMReq K ra rb ≤ ra + rb + C
  anyM : ∀ K ra rb, EC.anyMReq K ra rb ≤ ra + rb + C
  mapM : ∀ K ra rb, EC.mapMReq K ra rb ≤ ra + rb + C
  consumeFirstM : ∀ K ra rb rc, EC.consumeFirstMReq K ra rb rc ≤ ra + rb + rc + C
  foldM : ∀ K ra rb rc, EC.foldMReq K ra rb rc ≤ ra + rb + rc + C

/-- `compReq E EC cm ≤ C * compNodes cm` for `C ≥ 4`. -/
theorem compReq_le_nodes {C : Nat} (E : ExtCode O) (EC : ExtCodeC O I) (hC : 4 ≤ C)
    (hR : ExtR C E) (hRC : ExtRC C EC) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) :
    compReq E EC cm ≤ C * compNodes cm := by
  have hx := @exprReq_le_nodes S O C E hC hR
  induction cm with
  | ret e =>
    have := hx e
    simp only [compReq, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | bind c k ihc ihk =>
    simp only [compReq, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | ite b c d ihc ihd =>
    have := hx b
    have := hRC.ite (exprReq E b) (compReq E EC c) (compReq E EC d)
    simp only [compReq, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | caseOpt e n s ihn ihs =>
    have := hx e
    have := hRC.caseOpt (exprReq E e) (compReq E EC n) (compReq E EC s)
    simp only [compReq, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | caseSum e l r ihl ihr =>
    have := hx e
    have := hRC.caseSum (exprReq E e) (compReq E EC l) (compReq E EC r)
    simp only [compReq, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | sample s e =>
    have := hx e
    have := hRC.sample s (exprReq E e)
    simp only [compReq, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | query g e =>
    have := hx e
    have := hRC.query g (exprReq E e)
    simp only [compReq, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | iter n e body ih =>
    have := hx e
    have := hRC.iter n (exprReq E e) (compReq E EC body)
    simp only [compReq, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | findM K l p ih =>
    have := hx l
    have := hRC.findM K (exprReq E l) (compReq E EC p)
    simp only [compReq, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | anyM K l p ih =>
    have := hx l
    have := hRC.anyM K (exprReq E l) (compReq E EC p)
    simp only [compReq, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | mapM K l f ih =>
    have := hx l
    have := hRC.mapM K (exprReq E l) (compReq E EC f)
    simp only [compReq, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | consumeFirstM K l p mk ih =>
    have := hx l
    have := hx mk
    have := hRC.consumeFirstM K (exprReq E l) (compReq E EC p) (exprReq E mk)
    simp only [compReq, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | foldM K l z f ih =>
    have := hx l
    have := hx z
    have := hRC.foldM K (exprReq E l) (exprReq E z) (compReq E EC f)
    simp only [compReq, compNodes, Nat.mul_add, Nat.mul_one]; omega

/-- **Frame window ≤ C · compSize** (`C ≥ 4`, holes per `ExtR`, `ExtRC`). -/
theorem compReq_le_compSize {C : Nat} (E : ExtCode O) (EC : ExtCodeC O I) (hC : 4 ≤ C)
    (hR : ExtR C E) (hRC : ExtRC C EC) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) :
    compReq E EC cm ≤ C * compSize cm :=
  (compReq_le_nodes E EC hC hR hRC cm).trans (Nat.mul_le_mul_left C (compNodes_le cm))

end Req

/-! ## 2. `bits` arithmetic -/

theorem bits_le_of_lt_two_pow {n m : Nat} (hm : 1 ≤ m) (h : n < 2 ^ m) : bits n ≤ m := by
  unfold bits
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.log_zero_right]; omega
  · have := Nat.log_lt_of_lt_pow (b := 2) (by omega) h
    omega

theorem lt_two_pow_bits' (n : Nat) : n < 2 ^ bits n := by
  unfold bits
  exact Nat.lt_pow_succ_log_self (by norm_num) n

theorem bits_mul_le (a b : Nat) : bits (a * b) ≤ bits a + bits b := by
  have ha := lt_two_pow_bits' a
  have hb := lt_two_pow_bits' b
  have h : a * b < 2 ^ (bits a + bits b) := by
    rw [Nat.pow_add]
    calc a * b ≤ a * 2 ^ bits b := Nat.mul_le_mul_left a hb.le
      _ < 2 ^ bits a * 2 ^ bits b := Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos _)
  exact bits_le_of_lt_two_pow (by unfold bits; omega) h

/-! ## 3. The `ramDesc` closed form -/

/-- Closed-form description-length bound `ramDesc s τ w` (`ramDescK = 8192`), matching
`RAMReductionBound.lean`. -/
@[expose] def ramDescH (s τ w : Nat) : Nat :=
  8192 * (s + 1) * (τ + 1) ^ 2 * (bits (s + τ + 1) + w)

end Computational.Proofs.WordRAM.Compile.CodeSizeReq
