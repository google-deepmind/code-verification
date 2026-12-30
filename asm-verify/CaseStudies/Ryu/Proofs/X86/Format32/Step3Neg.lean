/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.X86.Format32.Common

import CaseStudies.Ryu.Proofs.X86.Format32.PrettyArith
import CaseStudies.Ryu.Proofs.Shared.Format32.Step3Arith
import CaseStudies.Ryu.Proofs.Shared.Format32.Step4Lemmas

/-!
# `format32` Step 3 Negative Exponent Branch (`e2 < 0`)

Proves blocks `B9`–`B13`, `B22`–`B25`, `B40`–`B41`, and `B111`, bridging entry to `B9`
(`e2 = -me2 < 0`, `1 ≤ me2 ≤ 151`) into `Fmt32CommonCont` and `Fmt32GeneralCont`.
-/

set_option autoImplicit false

namespace CaseStudies.Ryu.X86.Format32

open _root_.X86.ObjLink (LinkPlacement)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.Program
open CaseStudies.Ryu.Generated.RyuX86Format32Certs
open CaseStudies.Ryu.Format32Pretty
open CaseStudies.Ryu.Format32Step4
open scoped X86.SepNotation

local macro "prog_finish_block" : tactic =>
  `(tactic| ((repeat (first | prog_pure_n 200 | prog_load | prog_store)); try (prog_term; prog_term)))

local macro "step1_l2" : tactic =>
  `(tactic| ((try dsimp only [fmt32WpL2, fmt32Arch]); prog_steps_block 1; prog_finish_block))

/-! ## Power-of-2 & Per-Exponent Certificate (`1 ≤ me2 ≤ 151`) -/

private theorem bv32_trunc_zext64 (v : BitVec 32) : BitVec.truncate 32 (BitVec.zeroExtend 64 v) = v := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]; have hlt := v.isLt; rw [Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 64), Nat.mod_eq_of_lt hlt]
private def pow2MaskCert (k : Nat) : Bool := decide (~~~((0xffffffff#32 : BitVec 32) <<< k) = BitVec.ofNat 32 (2 ^ k - 1))
private theorem pow2MaskCert_all : allBelow pow2MaskCert 32 = true := by decide +kernel
private theorem bv32_multipleOfPowerOf2 {mv k : Nat} (hmv : mv < 2 ^ 32) (hk : k < 32) : ((BitVec.ofNat 32 mv &&& ~~~((0xffffffff#32 : BitVec 32) <<< k)) == 0#32) = multipleOfPowerOf2 mv k := by
  have hMask : ~~~((0xffffffff#32 : BitVec 32) <<< k) = BitVec.ofNat 32 (2 ^ k - 1) := of_decide_eq_true (allBelow_spec pow2MaskCert_all hk)
  have hPowLt : 2 ^ k - 1 < 2 ^ 32 := by have : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) hk; omega
  have hToNat : (BitVec.ofNat 32 mv &&& ~~~((0xffffffff#32 : BitVec 32) <<< k)).toNat = mv % 2 ^ k := by
    rw [hMask, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmv, Nat.mod_eq_of_lt hPowLt, Nat.and_two_pow_sub_one_eq_mod]
  unfold multipleOfPowerOf2; by_cases h : mv % 2 ^ k = 0
  · simp only [h, beq_self_eq_true, beq_iff_eq]; apply BitVec.eq_of_toNat_eq; rw [hToNat, h]; rfl
  · simp only [beq_false_of_ne h, beq_eq_false_iff_ne]; intro heq; have := congrArg BitVec.toNat heq; rw [hToNat] at this; exact h this
private theorem pow2_shift_arg {q : Nat} (hq1 : 2 ≤ q) (hq2 : q < 31) :
    (BitVec.truncate 32 (bvInsertBits 0 8 (BitVec.ofNat 64 q) (BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.ofNat 64 q) - 1#8)))).toNat % 32 = q - 1 :=
  (by decide : ∀ n < 31, 2 ≤ n → (BitVec.truncate 32 (bvInsertBits 0 8 (BitVec.ofNat 64 n) (BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.ofNat 64 n) - 1#8)))).toNat % 32 = n - 1) q hq2 hq1

/-! ## x86-64 Per-Exponent Certificate for `e2 < 0` (`1 ≤ me2 ≤ 151`) -/

private abbrev X86NegSpec (me2 : Nat) : Prop :=
  let q := log10Pow5 me2; let i := me2 - q; let j := q + 61 - pow5bits i; let j1 := q + 60 - pow5bits (i + 1)
  let w := BitVec.ofNat 32 (2 ^ 32 - me2); let prod := w * 0xfff4d105#32; let q32 := prod >>> 20
  let e32 := w + q32; let i32 := 0#32 - e32; let sh0 := ((BitVec.truncate 8 (q32 - (e32 * 0x01ed6cb1#32) >>> 19) + 0x3c#8) &&& 0x3f#8) ^^^ 0x20#8
  let ip1 := 1#32 - e32; let sh1 := BitVec.truncate 8 (q32 - (ip1 * 0x0012934f#32) >>> 19) + 0x1b#8
  q ≤ 120 ∧ i < 325 ∧ 32 ≤ j ∧ j < 64 ∧ (pow5Split i).2 < 2 ^ 64 ∧ q32 = BitVec.ofNat 32 q ∧
  e32 = BitVec.ofInt 32 ((q : Int) - (me2 : Int)) ∧ i32 = BitVec.ofNat 32 i ∧ sh0.toNat % 64 = j - 32 ∧
  ip1 = BitVec.ofNat 32 (i + 1) ∧ ((0x00200000#32 : BitVec 32).ule prod) = decide (¬ q ≤ 1) ∧
  (prod.ult 0x00200000#32) = decide (q ≤ 1) ∧ ((0x01f00000#32 : BitVec 32).ule prod) = decide (¬ q < 31) ∧
  (q ≠ 0 → 32 ≤ j1 ∧ j1 < 64 ∧ (pow5Split (i + 1)).2 < 2 ^ 64 ∧ sh1.toNat % 64 = j1 - 32)

private def x86NegCert (me2 : Nat) : Bool := decide (me2 = 0 ∨ X86NegSpec me2)
private theorem x86NegCert_all : allBelow x86NegCert 152 = true := by decide +kernel
private theorem x86NegCert_spec {me2 : Nat} (h1 : 1 ≤ me2) (h2 : me2 ≤ 151) : X86NegSpec me2 :=
  (of_decide_eq_true (allBelow_spec x86NegCert_all (show me2 < 152 by omega))).resolve_left (by omega)

/-! ## Block Proofs (`B12`, `B23`, `B11`, `B22`, `B9`) -/

section Step3NegProofs

variable {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
  {tls : Option (BitVec 64)} {x : BitVec 32} {p : BitVec 64} {ab : AllocaId → BitVec 64}
  {s2 : BitVec 64} {buf : List (BitVec 8)} {sign : Bool}

private theorem fmt32_b12 {junk mmShiftRaw vrRaw vmRaw lrdRaw vpRaw : BitVec 64} {m2 mmShift vr vp vm lrd : Nat} {e10 : Int} {s : F2DStep3}
    (hmmShift : mmShift ≤ 1) (hMmShiftRaw : BitVec.truncate 8 mmShiftRaw = BitVec.ofNat 8 mmShift) (hvr0 : vr < 2 ^ 32) (hvp0 : vp < 2 ^ 32) (hvm0 : vm < 2 ^ 32) (hlrd0 : lrd < 10)
    (hS : s = if (m2 % 2 == 0) then ⟨vr, vp, vm, e10, mmShift == 1, true, lrd⟩ else ⟨vr, wsub32 vp 1, vm, e10, false, true, lrd⟩)
    (hSane : s.Sane) (hVr : BitVec.truncate 32 vrRaw = BitVec.ofNat 32 vr) (hVp : BitVec.truncate 32 vpRaw = BitVec.ofNat 32 vp) (hVm : BitVec.truncate 32 vmRaw = BitVec.ofNat 32 vm) (hLrd : BitVec.truncate 8 lrdRaw = BitVec.ofNat 8 lrd)
    (hGeneral : Fmt32GeneralCont runCfg pl ctx tls x p ab (BitVec.ofNat 64 m2) s2 sign buf s (m2 % 2 == 0)) :
    (fmt32RoTables pl ∗ fmt32Spill ab (BitVec.ofNat 64 m2) s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32WpL2 runCfg pl ctx tls x p ab 12 [.int .w64 junk, .int .w64 mmShiftRaw, .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 e10)), .int .w64 vrRaw, .int .w64 p, .int .w64 vmRaw, .int .w64 lrdRaw, .int .w64 (BitVec.ofNat 64 sign.toNat), .int .w64 vpRaw] := by
  step1_l2; refine wp_load_spill1 (by rfl) ?_; dsimp only [fmt32Arch]; prog_finish_block; rw [bv8_m2_odd m2]
  have hE10 := bv32_trunc_zext64 (BitVec.ofInt 32 e10); split
  · rename_i hOdd; have hS1 : s = ⟨vr, wsub32 vp 1, vm, e10, false, true, lrd⟩ := by rw [hS, show (m2 % 2 == 0) = false by cases h : (m2 % 2 == 0) <;> simp_all]; rfl
    step1_l2; step1_l2; rw [hVp, bv32_sub1_wsub32 hvp0]; have hWsubLt : wsub32 vp 1 < 2 ^ 32 := by unfold wsub32; exact Nat.mod_lt _ (by omega)
    exact fmt32_wp_from_l2 (hGeneral (by rw [hS1]; exact Or.inr rfl) hSane (by rw [hS1]; exact hvr0) (by rw [hS1]; exact hWsubLt) (by rw [hS1]; exact hvm0) (by rw [hS1]; exact hlrd0)
      (by rw [hS1]; exact trunc_w8_insertBits_low8 junk 1#8) (by rw [hS1]; rfl) (by rw [hS1]; exact hVr) (by rw [bv64_zext32_ofNat32 hWsubLt, bv32_trunc_ofNat64 hWsubLt, hS1]) (by rw [hS1]; exact hVm) (by rw [hS1]; exact hE10) (by rw [hS1]; exact hLrd) (bv8_m2_even m2))
  · rename_i hEven; have hS1 : s = ⟨vr, vp, vm, e10, mmShift == 1, true, lrd⟩ := by rw [hS, show (m2 % 2 == 0) = true by cases h : (m2 % 2 == 0) <;> simp_all]; rfl
    have hVmTz : BitVec.truncate 8 mmShiftRaw = if (mmShift == 1) then 1#8 else 0#8 := by rw [hMmShiftRaw]; cases mmShift with | zero => rfl | succ k => cases k with | zero => rfl | succ _ => omega
    step1_l2; step1_l2; exact fmt32_wp_from_l2 (hGeneral (by rw [hS1]; exact Or.inr rfl) hSane (by rw [hS1]; exact hvr0) (by rw [hS1]; exact hvp0) (by rw [hS1]; exact hvm0) (by rw [hS1]; exact hlrd0)
      (by rw [hS1]; exact trunc_w8_insertBits_low8 junk 1#8) (by rw [hS1]; exact hVmTz) (by rw [hS1]; exact hVr) (by rw [hS1]; exact hVp) (by rw [hS1]; exact hVm) (by rw [hS1]; exact hE10) (by rw [hS1]; exact hLrd) (bv8_m2_even m2))

private theorem fmt32_b23 {vrRaw vmRaw lrdRaw vpRaw : BitVec 64} {me2 m2 vr vp vm lrd : Nat} {s : F2DStep3}
    (h1 : 1 ≤ me2) (h2 : me2 ≤ 151) (hm2 : m2 < 2 ^ 24) (hq2 : 2 ≤ log10Pow5 me2) (hvr0 : vr < 2 ^ 32) (hvp0 : vp < 2 ^ 32) (hvm0 : vm < 2 ^ 32) (hlrd0 : lrd < 10)
    (hS : s = if log10Pow5 me2 < 31 then ⟨vr, vp, vm, (log10Pow5 me2 : Int) - (me2 : Int), false, multipleOfPowerOf2 (4 * m2) (log10Pow5 me2 - 1), lrd⟩ else ⟨vr, vp, vm, (log10Pow5 me2 : Int) - (me2 : Int), false, false, lrd⟩)
    (hSane : s.Sane) (hVr : BitVec.truncate 32 vrRaw = BitVec.ofNat 32 vr) (hVp : BitVec.truncate 32 vpRaw = BitVec.ofNat 32 vp) (hVm : BitVec.truncate 32 vmRaw = BitVec.ofNat 32 vm) (hLrd : BitVec.truncate 8 lrdRaw = BitVec.ofNat 8 lrd)
    (hCommon : Fmt32CommonCont runCfg pl ctx tls x p ab (BitVec.ofNat 64 m2) s2 sign buf s)
    (hGeneral : Fmt32GeneralCont runCfg pl ctx tls x p ab (BitVec.ofNat 64 m2) s2 sign buf s (m2 % 2 == 0)) :
    (fmt32RoTables pl ∗ fmt32Spill ab (BitVec.ofNat 64 m2) s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32WpL2 runCfg pl ctx tls x p ab 23 [.int .w64 (BitVec.ofNat 64 (log10Pow5 me2)), .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 ((log10Pow5 me2 : Int) - (me2 : Int)))), .int .w64 vrRaw, .int .w64 p, .int .w64 vmRaw,
        .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 (2 ^ 32 - me2) * 0xfff4d105#32)), .int .w64 lrdRaw, .int .w64 (BitVec.ofNat 64 sign.toNat), .int .w64 vpRaw, .int .w64 (BitVec.ofNat 64 (4 * m2))] := by
  have hQ31 := (x86NegCert_spec h1 h2).2.2.2.2.2.2.2.2.2.2.2.2.1
  let q := log10Pow5 me2; let e10 : Int := (q : Int) - (me2 : Int); have hE10 := bv32_trunc_zext64 (BitVec.ofInt 32 e10)
  have hComm : s = ⟨vr, vp, vm, e10, false, false, lrd⟩ → (fmt32RoTables pl ∗ fmt32Spill ab (BitVec.ofNat 64 m2) s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32WpL2 runCfg pl ctx tls x p ab 35 [.int .w64 vrRaw, .int .w64 p, .int .w64 vmRaw, .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 e10)), .int .w64 lrdRaw, .int .w64 (BitVec.ofNat 64 sign.toNat), .int .w64 vpRaw] :=
    fun hEq => fmt32_wp_from_l2 (hCommon (by rw [hEq]; exact ⟨rfl, rfl⟩) (by rw [hEq]; exact hvr0) (by rw [hEq]; exact hvp0) (by rw [hEq]; exact hvm0) (by rw [hEq]; exact hlrd0) (by rw [hEq]; exact hVr) (by rw [hEq]; exact hVp) (by rw [hEq]; exact hVm) (by rw [hEq]; exact hE10) (by rw [hEq]; exact hLrd))
  step1_l2; rw [hQ31]; split
  · rename_i hGe31; step1_l2; exact hComm (by rw [hS]; simp only [of_decide_eq_true hGe31, ↓reduceIte]; rfl)
  · rename_i hLt31; have hLt31' : log10Pow5 me2 < 31 := Decidable.byContradiction fun hc => hLt31 (decide_eq_true hc)
    have hS1 : s = ⟨vr, vp, vm, e10, false, multipleOfPowerOf2 (4 * m2) (q - 1), lrd⟩ := by rw [hS]; simp only [hLt31', ↓reduceIte]; rfl
    step1_l2; rw [bv32_trunc_ofNat64 (show 4 * m2 < 2 ^ 32 by omega), pow2_shift_arg hq2 hLt31', bv32_multipleOfPowerOf2 (show 4 * m2 < 2 ^ 32 by omega) (by omega)]; split
    · rename_i hPow2T; have hS2 : s = ⟨vr, vp, vm, e10, false, true, lrd⟩ := by rw [hS1, hPow2T]
      wp_erased_enter_l2; prog_finish_block; refine wp_load_spill1 (by rfl) ?_; dsimp only [fmt32Arch]; prog_finish_block
      exact fmt32_wp_from_l2 (hGeneral (by rw [hS2]; exact Or.inr rfl) hSane (by rw [hS2]; exact hvr0) (by rw [hS2]; exact hvp0) (by rw [hS2]; exact hvm0) (by rw [hS2]; exact hlrd0)
        (by rw [hS2]; exact trunc_w8_insertBits_low8 _ 1#8) (by rw [hS2]; rfl) (by rw [hS2]; exact hVr) (by rw [hS2]; exact hVp) (by rw [hS2]; exact hVm) (by rw [hS2]; exact hE10) (by rw [hS2]; exact hLrd) (bv8_m2_even m2))
    · rename_i hPow2F; step1_l2; exact hComm (by rw [hS1, show multipleOfPowerOf2 (4 * m2) (q - 1) = false by cases h : multipleOfPowerOf2 (4 * m2) (q - 1) <;> simp_all])

private theorem fmt32_b11 {junk mmShiftRaw vrRaw vmRaw vpRaw : BitVec 64} {me2 m2 mmShift : Nat}
    (h1 : 1 ≤ me2) (h2 : me2 ≤ 151) (hm2 : m2 < 2 ^ 24) (hmmShift : mmShift ≤ 1) (hMmShiftRaw : BitVec.truncate 8 mmShiftRaw = BitVec.ofNat 8 mmShift)
    (hLrd0 : ¬ (log10Pow5 me2 ≠ 0 ∧ wsub32 (mulPow5DivPow2 (4 * m2 + 2) (me2 - log10Pow5 me2) (log10Pow5 me2 + 61 - pow5bits (me2 - log10Pow5 me2))) 1 / 10 ≤ mulPow5DivPow2 (4 * m2 - 1 - mmShift) (me2 - log10Pow5 me2) (log10Pow5 me2 + 61 - pow5bits (me2 - log10Pow5 me2)) / 10))
    (hSane : (f2dStep3Neg me2 m2 mmShift (m2 % 2 == 0)).Sane)
    (hVr : BitVec.truncate 32 vrRaw = BitVec.ofNat 32 (mulPow5DivPow2 (4 * m2) (me2 - log10Pow5 me2) (log10Pow5 me2 + 61 - pow5bits (me2 - log10Pow5 me2))))
    (hVp : BitVec.truncate 32 vpRaw = BitVec.ofNat 32 (mulPow5DivPow2 (4 * m2 + 2) (me2 - log10Pow5 me2) (log10Pow5 me2 + 61 - pow5bits (me2 - log10Pow5 me2))))
    (hVm : BitVec.truncate 32 vmRaw = BitVec.ofNat 32 (mulPow5DivPow2 (4 * m2 - 1 - mmShift) (me2 - log10Pow5 me2) (log10Pow5 me2 + 61 - pow5bits (me2 - log10Pow5 me2))))
    (hCommon : Fmt32CommonCont runCfg pl ctx tls x p ab (BitVec.ofNat 64 m2) (BitVec.ofNat 64 sign.toNat) sign buf (f2dStep3Neg me2 m2 mmShift (m2 % 2 == 0)))
    (hGeneral : Fmt32GeneralCont runCfg pl ctx tls x p ab (BitVec.ofNat 64 m2) (BitVec.ofNat 64 sign.toNat) sign buf (f2dStep3Neg me2 m2 mmShift (m2 % 2 == 0)) (m2 % 2 == 0)) :
    (fmt32RoTables pl ∗ fmt32Spill ab (BitVec.ofNat 64 m2) (BitVec.ofNat 64 sign.toNat) ∗ X86.ptsTo p .full buf) ⊢
      fmt32WpL2 runCfg pl ctx tls x p ab 11 [.int .w64 junk, .int .w64 (BitVec.ofNat 64 (log10Pow5 me2)), .int .w64 mmShiftRaw, .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 ((log10Pow5 me2 : Int) - (me2 : Int)))), .int .w64 vrRaw, .int .w64 p, .int .w64 vmRaw, .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 (2 ^ 32 - me2) * 0xfff4d105#32)), .int .w64 vpRaw, .int .w64 (BitVec.ofNat 64 (4 * m2))] := by
  have hQGe2 := (x86NegCert_spec h1 h2).2.2.2.2.2.2.2.2.2.2.1; let s := f2dStep3Neg me2 m2 mmShift (m2 % 2 == 0)
  step1_l2; refine wp_load_spill2 (by rfl) ?_; dsimp only [fmt32Arch]; prog_finish_block; rw [hQGe2]; split
  · rename_i hGe2; have hNotLe1 : ¬ log10Pow5 me2 ≤ 1 := of_decide_eq_true hGe2
    exact fmt32_b23 (s := s) (lrd := 0) h1 h2 hm2 (by omega) (mulShift32_lt _ _ _) (mulShift32_lt _ _ _) (mulShift32_lt _ _ _) (by omega) (by simp only [s, f2dStep3Neg, hLrd0, hNotLe1, ↓reduceIte]; rfl) hSane hVr hVp hVm rfl hCommon hGeneral
  · rename_i hLe1; have hLe1' : log10Pow5 me2 ≤ 1 := Decidable.byContradiction fun hc => hLe1 (decide_eq_true hc)
    exact fmt32_b12 (s := s) (lrd := 0) hmmShift hMmShiftRaw (mulShift32_lt _ _ _) (mulShift32_lt _ _ _) (mulShift32_lt _ _ _) (by omega) (by simp only [s, f2dStep3Neg, hLrd0, hLe1', ↓reduceIte]; rfl) hSane hVr hVp hVm rfl hGeneral

private theorem fmt32_b22 {mmShiftRaw vrRaw vmRaw vpRaw : BitVec 64} {me2 m2 mmShift : Nat}
    (h1 : 1 ≤ me2) (h2 : me2 ≤ 151) (hm2 : m2 < 2 ^ 24) (hmmShift : mmShift ≤ 1) (hMmShiftRaw : BitVec.truncate 8 mmShiftRaw = BitVec.ofNat 8 mmShift) (hqNe : log10Pow5 me2 ≠ 0)
    (hLrdCond : wsub32 (mulPow5DivPow2 (4 * m2 + 2) (me2 - log10Pow5 me2) (log10Pow5 me2 + 61 - pow5bits (me2 - log10Pow5 me2))) 1 / 10 ≤ mulPow5DivPow2 (4 * m2 - 1 - mmShift) (me2 - log10Pow5 me2) (log10Pow5 me2 + 61 - pow5bits (me2 - log10Pow5 me2)) / 10)
    (hSane : (f2dStep3Neg me2 m2 mmShift (m2 % 2 == 0)).Sane)
    (hVr : BitVec.truncate 32 vrRaw = BitVec.ofNat 32 (mulPow5DivPow2 (4 * m2) (me2 - log10Pow5 me2) (log10Pow5 me2 + 61 - pow5bits (me2 - log10Pow5 me2))))
    (hVp : BitVec.truncate 32 vpRaw = BitVec.ofNat 32 (mulPow5DivPow2 (4 * m2 + 2) (me2 - log10Pow5 me2) (log10Pow5 me2 + 61 - pow5bits (me2 - log10Pow5 me2))))
    (hVm : BitVec.truncate 32 vmRaw = BitVec.ofNat 32 (mulPow5DivPow2 (4 * m2 - 1 - mmShift) (me2 - log10Pow5 me2) (log10Pow5 me2 + 61 - pow5bits (me2 - log10Pow5 me2))))
    (hCommon : Fmt32CommonCont runCfg pl ctx tls x p ab (BitVec.ofNat 64 m2) (BitVec.ofNat 64 sign.toNat) sign buf (f2dStep3Neg me2 m2 mmShift (m2 % 2 == 0)))
    (hGeneral : Fmt32GeneralCont runCfg pl ctx tls x p ab (BitVec.ofNat 64 m2) (BitVec.ofNat 64 sign.toNat) sign buf (f2dStep3Neg me2 m2 mmShift (m2 % 2 == 0)) (m2 % 2 == 0)) :
    (fmt32RoTables pl ∗ fmt32Spill ab (BitVec.ofNat 64 m2) (BitVec.ofNat 64 sign.toNat) ∗ X86.ptsTo p .full buf) ⊢
      fmt32WpL2 runCfg pl ctx tls x p ab 22 [.int .w64 0x00000000cccccccd#64, .int .w64 (BitVec.ofNat 64 (log10Pow5 me2)), .int .w64 mmShiftRaw, .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 ((log10Pow5 me2 : Int) - (me2 : Int)))), .int .w64 vrRaw, .int .w64 p, .int .w64 vmRaw, .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 (2 ^ 32 - me2) * 0xfff4d105#32)), .int .w64 (BitVec.ofNat 64 (4 * m2)), .int .w64 vpRaw, .int .w64 (BitVec.ofNat 64 (4 * m2))] := by
  obtain ⟨hqLe, hiLt, _, _, _, hQ32, hE32, _, _, hIp1, _, hQLt2, _, hJ1⟩ := x86NegCert_spec h1 h2; obtain ⟨hj1Lo, hj1Hi, hF1Lt, hSh1⟩ := hJ1 hqNe
  let q := log10Pow5 me2; let i := me2 - q; let j1 := q + 60 - pow5bits (i + 1); let val1 := mulPow5DivPow2 (4 * m2) (i + 1) j1; let lrd := val1 % 10; have hVal1Lt : val1 < 2 ^ 32 := mulShift32_lt _ _ _
  have hIp1' : 1#32 - BitVec.ofInt 32 ((q : Int) - (me2 : Int)) = BitVec.ofNat 32 (i + 1) := by rw [← hE32]; exact hIp1
  step1_l2; refine wp_load_pow5_hi (i := i + 1) (by omega) ?_ ?_
  · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, fmt32_symAddr_2]
    rw [hIp1', bv64_zext32_ofNat32 (by omega), bv64_shl4_ofNat (by omega), BitVec.add_comm, BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 2; omega
  dsimp only [fmt32Arch]; prog_finish_block; refine wp_load_spill2 (by rfl) ?_; dsimp only [fmt32Arch]; prog_finish_block
  have hF1 : (BitVec.ofNat 64 (pow5Split (i + 1)).2).toNat = (pow5Split (i + 1)).2 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hF1Lt]
  have hSh1' : (BitVec.truncate 8 (BitVec.ofNat 32 q - (BitVec.ofNat 32 (i + 1) * 0x0012934f#32) >>> 19) + 0x1b#8).toNat % 64 = j1 - 32 := by rw [← hQ32, ← hIp1]; exact hSh1
  have hLane1 := x86_lane_trunc32 (BitVec.ofNat 64 (pow5Split (i + 1)).2) (pow5Split (i + 1)).2 (4 * m2) (j1 - 32) hF1 (by omega)
  rw [show j1 - 32 + 32 = j1 by dsimp only [j1, i, q]; omega] at hLane1; change _ = BitVec.ofNat 32 val1 at hLane1
  rw [hIp1', bv32_trunc_ofNat64 (show q < 2 ^ 32 by omega), insertBits_low8_mod64, hSh1', hLane1, div10_magic hVal1Lt, bv32_trunc_ofNat64 (show val1 / 10 < 2 ^ 32 by omega), mul10_32 (by omega), sub_mul10_32 hVal1Lt, hQLt2]
  have hLrdTrunc : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.ofNat 32 lrd)) = BitVec.ofNat 8 lrd := by rw [bv64_zext32_ofNat32 (by omega), bv8_trunc_ofNat64 (by omega)]
  let s := f2dStep3Neg me2 m2 mmShift (m2 % 2 == 0); split
  · rename_i hLe1; have hLe1' : q ≤ 1 := of_decide_eq_true hLe1
    exact fmt32_b12 (s := s) hmmShift hMmShiftRaw (mulShift32_lt _ _ _) (mulShift32_lt _ _ _) (mulShift32_lt _ _ _) (by omega) (by simp only [s, f2dStep3Neg, hqNe, hLrdCond, hLe1', q, i, j1, val1, lrd, ne_eq, not_false_eq_true, and_self, ↓reduceIte]; rfl) hSane hVr hVp hVm hLrdTrunc hGeneral
  · rename_i hGe2; have hNotLe1 : ¬ q ≤ 1 := fun hc => hGe2 (decide_eq_true hc)
    exact fmt32_b23 (s := s) h1 h2 hm2 (by omega) (mulShift32_lt _ _ _) (mulShift32_lt _ _ _) (mulShift32_lt _ _ _) (by omega) (by simp only [s, f2dStep3Neg, hqNe, hLrdCond, hNotLe1, q, i, j1, val1, lrd, ne_eq, not_false_eq_true, and_self, ↓reduceIte]; rfl) hSane hVr hVp hVm hLrdTrunc hCommon hGeneral

/-- `B9`: Step 3 negative exponent (`e2 = -me2 < 0`) entry, bridging `B9` -> `B10`/`B11`/`B22` -> Step 4. -/
public theorem fmt32_step3_neg_b9 {mmShiftRaw : BitVec 64} {me2 m2 mmShift : Nat} (h1 : 1 ≤ me2) (h2 : me2 ≤ 151) (hm2 : m2 < 2 ^ 24) (hmmShift : mmShift ≤ 1)
    (hMmShiftRaw : BitVec.truncate 8 mmShiftRaw = BitVec.ofNat 8 mmShift) (hSane : (f2dStep3Neg me2 m2 mmShift (m2 % 2 == 0)).Sane)
    (hCommon : Fmt32CommonCont runCfg pl ctx tls x p ab (BitVec.ofNat 64 m2) (BitVec.ofNat 64 sign.toNat) sign buf (f2dStep3Neg me2 m2 mmShift (m2 % 2 == 0)))
    (hGeneral : Fmt32GeneralCont runCfg pl ctx tls x p ab (BitVec.ofNat 64 m2) (BitVec.ofNat 64 sign.toNat) sign buf (f2dStep3Neg me2 m2 mmShift (m2 % 2 == 0)) (m2 % 2 == 0)) :
    (fmt32RoTables pl ∗ fmt32Spill ab (BitVec.ofNat 64 m2) (BitVec.ofNat 64 sign.toNat) ∗ X86.ptsTo p .full buf) ⊢
      fmt32Wp runCfg pl ctx tls x p ab 9 [.int .w64 (BitVec.ofNat 64 (4 * m2 + 2)), .int .w64 mmShiftRaw, .int .w64 (BitVec.ofNat 64 (2 ^ 32 - me2)), .int .w64 p, .int .w64 (BitVec.ofNat 64 (4 * m2 - 1 - mmShift)), .int .w64 (BitVec.ofNat 64 (4 * m2)), .int .w64 (BitVec.ofNat 64 (4 * m2))] := by
  obtain ⟨hqLe, hiLt, hjLo, hjHi, hFLt, hQ32, hE32, hI32, hSh0, _, _, _, _, _⟩ := x86NegCert_spec h1 h2
  let q := log10Pow5 me2; let i := me2 - q; let j := q + 61 - pow5bits i; have hW := bv32_trunc_ofNat64 (show 2 ^ 32 - me2 < 2 ^ 32 by omega)
  apply fmt32_wp_to_l2; step1_l2; refine wp_load_pow5_hi (i := i) (by omega) ?_ ?_
  · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, fmt32_symAddr_2]
    rw [hW, hI32, bv64_zext32_ofNat32 (by omega), bv64_shl4_ofNat (by omega), BitVec.add_comm, BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 2; omega
  dsimp only [fmt32Arch]; prog_finish_block; have hF : (BitVec.ofNat 64 (pow5Split i).2).toNat = (pow5Split i).2 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hFLt]
  rw [hW, insertBits_low8_mod64, hSh0, hE32, hQ32, bv64_zext32_ofNat32 (by omega), show (0#32 : BitVec 32) = BitVec.ofNat 32 0 from rfl, bv32_eq_iff (by omega) (by omega)]
  have hVr := x86_lane_trunc32 (BitVec.ofNat 64 (pow5Split i).2) (pow5Split i).2 (4 * m2) (j - 32) hF (by omega)
  have hVp := x86_lane_trunc32_comm (BitVec.ofNat 64 (pow5Split i).2) (pow5Split i).2 (4 * m2 + 2) (j - 32) hF (by omega)
  have hVm := x86_lane_trunc32 (BitVec.ofNat 64 (pow5Split i).2) (pow5Split i).2 (4 * m2 - 1 - mmShift) (j - 32) hF (by omega)
  rw [show j - 32 + 32 = j by dsimp only [j, i, q]; omega] at hVr hVp hVm
  change _ = BitVec.ofNat 32 (mulPow5DivPow2 (4 * m2) i j) at hVr; change _ = BitVec.ofNat 32 (mulPow5DivPow2 (4 * m2 + 2) i j) at hVp; change _ = BitVec.ofNat 32 (mulPow5DivPow2 (4 * m2 - 1 - mmShift) i j) at hVm
  generalize (((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (pow5Split i).2)) * BitVec.ofNat 64 (4 * m2)) >>> 32 + ((BitVec.ofNat 64 (pow5Split i).2) >>> 32) * BitVec.ofNat 64 (4 * m2))) >>> (j - 32) = vrRaw at hVr ⊢
  generalize (((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (pow5Split i).2)) * BitVec.ofNat 64 (4 * m2 + 2)) >>> 32 + BitVec.ofNat 64 (4 * m2 + 2) * ((BitVec.ofNat 64 (pow5Split i).2) >>> 32))) >>> (j - 32) = vpRaw at hVp ⊢
  generalize (((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (pow5Split i).2)) * BitVec.ofNat 64 (4 * m2 - 1 - mmShift)) >>> 32 + ((BitVec.ofNat 64 (pow5Split i).2) >>> 32) * BitVec.ofNat 64 (4 * m2 - 1 - mmShift))) >>> (j - 32) = vmRaw at hVm ⊢
  split
  · rename_i hQ0; exact fmt32_b11 h1 h2 hm2 hmmShift hMmShiftRaw (fun h => h.1 (of_decide_eq_true hQ0)) hSane hVr hVp hVm hCommon hGeneral
  · rename_i hQNe; have hQNe' : q ≠ 0 := fun hc => hQNe (decide_eq_true hc); step1_l2
    have hVpLt : mulPow5DivPow2 (4 * m2 + 2) i j < 2 ^ 32 := mulShift32_lt _ _ _; have hVmLt : mulPow5DivPow2 (4 * m2 - 1 - mmShift) i j < 2 ^ 32 := mulShift32_lt _ _ _
    have hWsubLt : wsub32 (mulPow5DivPow2 (4 * m2 + 2) i j) 1 < 2 ^ 32 := by unfold wsub32; exact Nat.mod_lt _ (by omega)
    rw [wsub32_raw hVpLt hVp, div10_magic hWsubLt, hVm, div10_magic hVmLt, bv32_trunc_ofNat64 (by omega), bv32_trunc_ofNat64 (by omega), bv32_ule_iff (by omega) (by omega)]; split
    · rename_i hLe; exact fmt32_b22 h1 h2 hm2 hmmShift hMmShiftRaw hQNe' (of_decide_eq_true hLe) hSane hVr hVp hVm hCommon hGeneral
    · rename_i hGt; exact fmt32_b11 h1 h2 hm2 hmmShift hMmShiftRaw (fun h => hGt (decide_eq_true h.2)) hSane hVr hVp hVm hCommon hGeneral

end Step3NegProofs

end CaseStudies.Ryu.X86.Format32
