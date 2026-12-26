/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import CaseStudies.Ryu.Proofs.V2.Format32.Join
public import CaseStudies.Ryu.Proofs.V2.Format32.Step3Loops

/-!
# `ryu::pretty::format32` Step 3, `e2 < 0`: Tails (`CaseStudies.Ryu.Proofs.Format32.Step3NegTail`)

- **Role:** `Role::Proof` (untrusted).
- **Coverage:** Trailing-zero tails of the `e2 < 0` branch: `q ≤ 1` (`+0x210..+0x228`),
  `q ≥ 2` power-of-two test (`+0x324..+0x344`, `+0x628..+0x62c`), and `cmp w2, #0x200000`
  dispatches (`+0x204`, `+0x31c`) → J1.
-/

public section

set_option autoImplicit false

namespace CaseStudies.Ryu.Proofs.V2
open CaseStudies.Ryu

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-- The trailing-zero tail of `f2dStep3Neg` on its computed lanes. -/
@[expose] def f32NegTail (q vr vp vm : Nat) (e10 : Int) (lrd mv mmShift : Nat) (ab : Bool) :
    F2DStep3 :=
  if q ≤ 1 then
    if ab then ⟨vr, vp, vm, e10, mmShift == 1, true, lrd⟩
    else ⟨vr, wsub32 vp 1, vm, e10, false, true, lrd⟩
  else if q < 31 then ⟨vr, vp, vm, e10, false, multipleOfPowerOf2 mv (q - 1), lrd⟩
  else ⟨vr, vp, vm, e10, false, false, lrd⟩

/-! ## 1. Pure Helpers -/

private theorem f32neg_notshl (k : Nat) (hk : k < 32) :
    ~~~(4294967295#32 <<< k) = BitVec.ofNat 32 (2 ^ k - 1) := by
  revert k; decide +kernel

private theorem f32neg_bics (mv q : Nat) (hmv : mv < 2 ^ 32) (hq : 2 ≤ q) (hq31 : q < 31) :
    (BitVec.ofNat 32 mv &&& ~~~(4294967295#32 <<< ((BitVec.ofNat 32 q - 1#32).toNat % 32))
      == 0#32) = multipleOfPowerOf2 mv (q - 1) := by
  have hs : (BitVec.ofNat 32 q - 1#32).toNat % 32 = q - 1 := by
    rw [f32_wsub1]; simp only [BitVec.toNat_ofNat, wsub32]; omega
  rw [hs, f32neg_notshl (q - 1) (by omega), multipleOfPowerOf2]
  have hp : 2 ^ (q - 1) - 1 < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (by omega))
  have : (BitVec.ofNat 32 mv &&& BitVec.ofNat 32 (2 ^ (q - 1) - 1)).toNat = mv % 2 ^ (q - 1) := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmv,
      Nat.mod_eq_of_lt hp, Nat.and_two_pow_sub_one_eq_mod]
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, this]
  rfl

private theorem f32neg_tail_t1 {q vr vp vm lrd mv mmShift : Nat} {e10 : Int} {ab : Bool}
    (hq : q ≤ 1) : f32NegTail q vr vp vm e10 lrd mv mmShift ab =
      if ab then ⟨vr, vp, vm, e10, mmShift == 1, true, lrd⟩
      else ⟨vr, wsub32 vp 1, vm, e10, false, true, lrd⟩ := by
  simp [f32NegTail, hq]

private theorem f32neg_tail_tz {q vr vp vm lrd mv mmShift : Nat} {e10 : Int} {ab : Bool}
    (hq : 2 ≤ q) : f32NegTail q vr vp vm e10 lrd mv mmShift ab =
      ⟨vr, vp, vm, e10, false, decide (q < 31) && multipleOfPowerOf2 mv (q - 1), lrd⟩ := by
  by_cases h : q < 31 <;> simp [f32NegTail, h, show ¬ q ≤ 1 by omega]

private theorem f32neg_mov_w (x : BitVec 32) :
    BitVec.setWidth 32
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 x))) = x := by
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
  have := x.isLt
  omega

private theorem f32neg_bics_sw (a b : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 a &&& ~~~BitVec.zeroExtend 64 b) = a &&& ~~~b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

private theorem f32neg_and1_32 (m : Nat) :
    BitVec.ofNat 32 m &&& 1#32 = BitVec.ofNat 32 (m % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (1#32).toNat = 1 from rfl, Nat.and_one_is_mod, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

private theorem f32neg_elem0 (m : Nat) :
    (BitVec.ofNat 32 m)[0] = decide (m % 2 = 1) := by
  rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat]
  simp [Nat.testBit_zero]

/-! ## 2. The `q ≤ 1` Block (`+0x210` → J1 General) -/

/-- `q ≤ 1` tail (`+0x210` → `+0x450` J1 general). -/
theorem f32_neg_t1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (m2 mmShift vr vp vm lrd : Nat) (e10 : Int)
    (post : BitVec 64 → SepProp)
    (hB : F32S3Base rb0 rb buf sign) (hmm : mmShift ≤ 1)
    (h9 : rb.x9.setWidth 32 = BitVec.ofInt 32 e10)
    (h10 : rb.x10 = BitVec.ofNat 64 m2)
    (h11 : rb.x11.setWidth 32 = BitVec.ofNat 32 vm)
    (h12 : rb.x12.setWidth 32 = BitVec.ofNat 32 lrd)
    (h13 : rb.x13.setWidth 32 = BitVec.ofNat 32 vp)
    (h14 : rb.x14 = BitVec.ofNat 64 mmShift)
    (h17 : rb.x17.setWidth 32 = BitVec.ofNat 32 vr)
    (hJ : F32J1 onExit pl mm rb0 buf bs sign
      (if m2 % 2 == 0 then ⟨vr, vp, vm, e10, mmShift == 1, true, lrd⟩
        else ⟨vr, wsub32 vp 1, vm, e10, false, true, lrd⟩) (m2 % 2 == 0) post) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x210#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bs) post := by
  rcases hB with ⟨hsp, h0, h8, hhi⟩
  have hms : mmShift = 0 ∨ mmShift = 1 := by omega
  norm_regs
  sym_steps to 0x450
  rcases Nat.mod_two_eq_zero_or_one m2 with hev | hod
  · simp only [hev, BEq.rfl, ite_true] at hJ
    refine hJ.2 _ (by simp) ⟨hsp, h0, h8, h9, h11, h12, ?_, ?_, hhi⟩ ?_ ?_ ?_
    · simp only [BitVec.zeroExtend_eq_setWidth, h13, h10, f32_sw_ofNat, f32neg_and1_32, hev]
      simp
    · rw [show BitVec.truncate 32 rb.x17 = BitVec.ofNat 32 vr from h17]
      exact f32neg_mov_w (BitVec.ofNat 32 vr)
    · have hel : (BitVec.ofNat 32 m2)[0] = false := by rw [f32neg_elem0, hev]; rfl
      rcases hms with rfl | rfl <;>
        simp [h10, h14, hel]
    · simp
    · rw [h10, f32_lsb_ab, hev]; rfl
  · simp only [hod, Nat.reduceBEq, Bool.false_eq_true, ite_false] at hJ
    refine hJ.2 _ (by simp) ⟨hsp, h0, h8, h9, h11, h12, ?_, ?_, hhi⟩ ?_ ?_ ?_
    · simp only [BitVec.zeroExtend_eq_setWidth, h13, h10, f32_sw_ofNat, f32neg_and1_32, hod]
      rw [BitVec.setWidth_setWidth_of_le _ (by decide)]
      exact f32_wsub1 vp
    · rw [show BitVec.truncate 32 rb.x17 = BitVec.ofNat 32 vr from h17]
      exact f32neg_mov_w (BitVec.ofNat 32 vr)
    · have hel : (BitVec.ofNat 32 m2)[0] = true := by rw [f32neg_elem0, hod]; rfl
      rcases hms with rfl | rfl <;>
        simp [h10, h14, hel]
    · simp
    · rw [h10, f32_lsb_ab, hod]; rfl

/-! ## 3. The `q ≥ 2` Block (`+0x324` → J1) -/

/-- `q ≥ 2` trailing-zero test (`+0x324` → J1 common / `+0x628` → J1 general). -/
theorem f32_neg_tz {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (q mv vr vp vm lrd : Nat) (e10 : Int) (ab : Bool)
    (post : BitVec 64 → SepProp)
    (hB : F32S3Base rb0 rb buf sign) (hq : 2 ≤ q) (hq2 : q < 2 ^ 31) (hmv : mv < 2 ^ 32)
    (h1 : rb.x1.setWidth 32 = BitVec.ofNat 32 q)
    (h9 : rb.x9.setWidth 32 = BitVec.ofInt 32 e10)
    (h10 : rb.x10.getLsbD 0 = !ab)
    (h11 : rb.x11.setWidth 32 = BitVec.ofNat 32 vm)
    (h12 : rb.x12.setWidth 32 = BitVec.ofNat 32 lrd)
    (h13 : rb.x13.setWidth 32 = BitVec.ofNat 32 vp)
    (h15 : rb.x15.setWidth 32 = BitVec.ofNat 32 mv)
    (h17 : rb.x17.setWidth 32 = BitVec.ofNat 32 vr)
    (hJ : F32J1 onExit pl mm rb0 buf bs sign
      ⟨vr, vp, vm, e10, false, decide (q < 31) && multipleOfPowerOf2 mv (q - 1), lrd⟩ ab post) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x324#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bs) post := by
  rcases hB with ⟨hsp, h0, h8, hhi⟩
  norm_regs
  sym_steps to 0x328
  sym_branch hbr31
  · -- `31 ≤ q` → `0x340` → `0x3f0` (J1 common)
    have h31 : 31 ≤ q := by
      rw [show BitVec.truncate 32 rb.x1 = BitVec.ofNat 32 q from h1,
        show BitVec.truncate 32 31#64 = 31#32 from rfl] at hbr31
      simp only [BitVec.le_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show q < 2 ^ 32 by omega)] at hbr31
      exact of_decide_eq_true hbr31
    have htz : (false || (decide (q < 31) && multipleOfPowerOf2 mv (q - 1))) = false := by
      rw [decide_eq_false (by omega : ¬ q < 31)]; rfl
    sym_steps to 0x3f0
    refine hJ.1 _ htz ⟨hsp, h0, h8, h9, h11, h12, h13, ?_, hhi⟩
    rw [show BitVec.truncate 32 rb.x17 = BitVec.ofNat 32 vr from h17]
    exact f32neg_mov_w (BitVec.ofNat 32 vr)
  · -- `q < 31` → `0x32c..0x33c` (`bics`)
    have hlt31 : q < 31 := by
      rw [show BitVec.truncate 32 rb.x1 = BitVec.ofNat 32 q from h1,
        show BitVec.truncate 32 31#64 = 31#32 from rfl] at hbr31
      simp only [BitVec.le_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show q < 2 ^ 32 by omega)] at hbr31
      have := of_decide_eq_false hbr31; omega
    simp only [decide_eq_true hlt31, Bool.true_and] at hJ
    have hbics := f32neg_bics mv q hmv hq hlt31
    sym_steps to 0x33c
    sym_branch hbrZ
    · -- `b.eq` taken → `0x628` → `0x220` → `0x450` (J1 general)
      have hmt : multipleOfPowerOf2 mv (q - 1) = true := by
        rw [show BitVec.truncate 32 rb.x15 = BitVec.ofNat 32 mv from h15,
          show BitVec.truncate 32 rb.x1 = BitVec.ofNat 32 q from h1,
          show BitVec.truncate 32 18446744073709551615#64 = 4294967295#32 from rfl,
          show BitVec.truncate 32 1#64 = 1#32 from rfl,
          f32neg_bics_sw] at hbrZ
        rw [← hbics]; exact hbrZ
      sym_steps to 0x450
      refine hJ.2 _ (by simp [hmt]) ⟨hsp, h0, h8, h9, h11, h12, h13, ?_, hhi⟩
        (by simp) (by simp [hmt]) h10
      rw [show BitVec.truncate 32 rb.x17 = BitVec.ofNat 32 vr from h17]
      exact f32neg_mov_w (BitVec.ofNat 32 vr)
    · -- `b.eq` not taken → `0x340` → `0x3f0` (J1 common)
      have hmf : multipleOfPowerOf2 mv (q - 1) = false := by
        rw [show BitVec.truncate 32 rb.x15 = BitVec.ofNat 32 mv from h15,
          show BitVec.truncate 32 rb.x1 = BitVec.ofNat 32 q from h1,
          show BitVec.truncate 32 18446744073709551615#64 = 4294967295#32 from rfl,
          show BitVec.truncate 32 1#64 = 1#32 from rfl,
          f32neg_bics_sw] at hbrZ
        rw [← hbics]; exact hbrZ
      sym_steps to 0x3f0
      refine hJ.1 _ (by simp [hmf]) ⟨hsp, h0, h8, h9, h11, h12, h13, ?_, hhi⟩
      rw [show BitVec.truncate 32 rb.x17 = BitVec.ofNat 32 vr from h17]
      exact f32neg_mov_w (BitVec.ofNat 32 vr)

/-! ## 4. The `q ≤ 1` vs `q ≥ 2` Dispatches (`+0x31c`, `+0x204`) -/

/-- `cmp w2, #0x200000; b.lo T1` (`+0x31c`, after the `lrd` block), else `f32_neg_tz`. -/
theorem f32_neg_cmp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (m2 mmShift q w2 vr vp vm lrd : Nat) (e10 : Int)
    (post : BitVec 64 → SepProp)
    (hB : F32S3Base rb0 rb buf sign) (hmm : mmShift ≤ 1)
    (hm2 : m2 < 2 ^ 24) (hw2 : w2 < 2 ^ 32) (hq : q = w2 / 2 ^ 20)
    (h1 : rb.x1.setWidth 32 = BitVec.ofNat 32 q)
    (h2 : rb.x2.setWidth 32 = BitVec.ofNat 32 w2)
    (h9 : rb.x9.setWidth 32 = BitVec.ofInt 32 e10)
    (h10 : rb.x10 = BitVec.ofNat 64 m2)
    (h11 : rb.x11.setWidth 32 = BitVec.ofNat 32 vm)
    (h12 : rb.x12.setWidth 32 = BitVec.ofNat 32 lrd)
    (h13 : rb.x13.setWidth 32 = BitVec.ofNat 32 vp)
    (h14 : rb.x14 = BitVec.ofNat 64 mmShift)
    (h15 : rb.x15.setWidth 32 = BitVec.ofNat 32 (4 * m2))
    (h17 : rb.x17.setWidth 32 = BitVec.ofNat 32 vr)
    (hJ : F32J1 onExit pl mm rb0 buf bs sign
      (f32NegTail q vr vp vm e10 lrd (4 * m2) mmShift (m2 % 2 == 0)) (m2 % 2 == 0) post) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x31c#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bs) post := by
  norm_regs
  sym_steps to 0x320
  sym_branch hbr
  · -- `w2 < 2^21` (`q ≤ 1`) → `0x210` (`f32_neg_t1`)
    have hlt : w2 < 2 ^ 21 := by
      rw [show BitVec.truncate 32 rb.x2 = BitVec.ofNat 32 w2 from h2,
        show BitVec.truncate 32 2097152#64 = 2097152#32 from rfl] at hbr
      simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw2] at hbr
      have := of_decide_eq_true hbr; omega
    rw [f32neg_tail_t1 (by omega)] at hJ
    exact f32_neg_t1 rb0 _ buf bs sign m2 mmShift vr vp vm lrd e10 post
      hB hmm h9 h10 h11 h12 h13 h14 h17 hJ
  · -- `2^21 ≤ w2` (`2 ≤ q`) → `0x324` (`f32_neg_tz`)
    have hge : 2 ^ 21 ≤ w2 := by
      rw [show BitVec.truncate 32 rb.x2 = BitVec.ofNat 32 w2 from h2,
        show BitVec.truncate 32 2097152#64 = 2097152#32 from rfl] at hbr
      simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw2] at hbr
      have := of_decide_eq_false hbr; omega
    rw [f32neg_tail_tz (by omega)] at hJ
    exact f32_neg_tz rb0 _ buf bs sign q (4 * m2) vr vp vm lrd e10 (m2 % 2 == 0) post
      hB (by omega) (by omega) (by omega) h1 h9 (by rw [h10]; exact f32_lsb_ab m2)
      h11 h12 h13 h15 h17 hJ

/-- `mov w12, wzr; cmp w2, #0x200000; b.hs tz` (`+0x204`, `lrd = 0`), else `f32_neg_t1`. -/
theorem f32_neg_cmp0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (m2 mmShift q w2 vr vp vm : Nat) (e10 : Int)
    (post : BitVec 64 → SepProp)
    (hB : F32S3Base rb0 rb buf sign) (hmm : mmShift ≤ 1)
    (hm2 : m2 < 2 ^ 24) (hw2 : w2 < 2 ^ 32) (hq : q = w2 / 2 ^ 20)
    (h1 : rb.x1.setWidth 32 = BitVec.ofNat 32 q)
    (h2 : rb.x2.setWidth 32 = BitVec.ofNat 32 w2)
    (h9 : rb.x9.setWidth 32 = BitVec.ofInt 32 e10)
    (h10 : rb.x10 = BitVec.ofNat 64 m2)
    (h11 : rb.x11.setWidth 32 = BitVec.ofNat 32 vm)
    (h13 : rb.x13.setWidth 32 = BitVec.ofNat 32 vp)
    (h14 : rb.x14 = BitVec.ofNat 64 mmShift)
    (h15 : rb.x15.setWidth 32 = BitVec.ofNat 32 (4 * m2))
    (h17 : rb.x17.setWidth 32 = BitVec.ofNat 32 vr)
    (hJ : F32J1 onExit pl mm rb0 buf bs sign
      (f32NegTail q vr vp vm e10 0 (4 * m2) mmShift (m2 % 2 == 0)) (m2 % 2 == 0) post) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x204#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bs) post := by
  norm_regs
  sym_steps to 0x20c
  sym_branch hbr
  · -- `2^21 ≤ w2` (`2 ≤ q`) → `0x324` (`f32_neg_tz`)
    have hge : 2 ^ 21 ≤ w2 := by
      rw [show BitVec.truncate 32 rb.x2 = BitVec.ofNat 32 w2 from h2,
        show BitVec.truncate 32 2097152#64 = 2097152#32 from rfl] at hbr
      simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw2] at hbr
      have := of_decide_eq_true hbr; omega
    rw [f32neg_tail_tz (by omega)] at hJ
    exact f32_neg_tz rb0 _ buf bs sign q (4 * m2) vr vp vm 0 e10 (m2 % 2 == 0) post
      hB (by omega) (by omega) (by omega) h1 h9 (by rw [h10]; exact f32_lsb_ab m2)
      h11 (by rfl) h13 h15 h17 hJ
  · -- `w2 < 2^21` (`q ≤ 1`) → `0x210` (`f32_neg_t1`)
    have hlt : w2 < 2 ^ 21 := by
      rw [show BitVec.truncate 32 rb.x2 = BitVec.ofNat 32 w2 from h2,
        show BitVec.truncate 32 2097152#64 = 2097152#32 from rfl] at hbr
      simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw2] at hbr
      have := of_decide_eq_false hbr; omega
    rw [f32neg_tail_t1 (by omega)] at hJ
    exact f32_neg_t1 rb0 _ buf bs sign m2 mmShift vr vp vm 0 e10 post
      hB hmm h9 h10 h11 (by rfl) h13 h14 h17 hJ

end CaseStudies.Ryu.Proofs.V2
