/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import CaseStudies.Ryu.Proofs.V2.Format32.Join
import CaseStudies.Ryu.Proofs.Shared.Format32.Step3Arith

/-!
# `ryu::pretty::format32` Step 3: `pow5_factor` Loops & `q ≤ 9` Block (`CaseStudies.Ryu.Proofs.Format32.Step3Loops`)

- **Role:** `Role::Proof` (untrusted).
- **Coverage:** Shared Step 3 base invariants, J1 dispatch bundle (`F32J1`), the three `pow5_factor`
  counting loops (`+0x34c`, `+0x390`, `+0x3c0`), and the `q ≤ 9` trailing-zero block (`+0x280` → J1).
-/

public section

set_option autoImplicit false

namespace CaseStudies.Ryu.Proofs.V2
open CaseStudies.Ryu

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Base Invariants & J1 Dispatch Bundle -/

/-- Register facts preserved throughout Step 3 of `format32`. -/
@[expose] def F32S3Base (rb0 rb : MachineRegs) (buf : BitVec 64) (sign : Bool) : Prop :=
  rb.sp = rb0.sp - 48#64 ∧
  rb.x0 = buf ∧
  rb.x8 = (if sign then 1#64 else 0#64) ∧
  F32Hi rb0 rb

/-- Combined J1 continuation for Step 3: dispatches to `f32J1CommonOff` (`!vmTz && !vrTz`) or
    `f32J1GeneralOff` (`vmTz || vrTz`). -/
@[expose] def F32J1 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (rb0 : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (st : F2DStep3) (acceptBounds : Bool)
    (post : BitVec 64 → SepProp) : Prop :=
  (∀ rb : MachineRegs,
    (st.vmTz || st.vrTz) = false →
    Format32J1Regs rb0 rb buf st sign →
    Reaches onExit (pl.atomAddr format32AtomId + f32J1CommonOff)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bs) post) ∧
  (∀ rb : MachineRegs,
    (st.vmTz || st.vrTz) = true →
    Format32J1Regs rb0 rb buf st sign →
    rb.x15.setWidth 32 = (if st.vmTz then 1#32 else 0#32) →
    rb.x16.setWidth 32 = (if st.vrTz then 1#32 else 0#32) →
    rb.x10.getLsbD 0 = !acceptBounds →
    Reaches onExit (pl.atomAddr format32AtomId + f32J1GeneralOff)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bs) post)

/-- Build `F32J1` from `Format32Step4CommonOk` and `Format32Step4GeneralOk`. -/
theorem f32_j1_of_step4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    (hcom : Format32Step4CommonOk onExit pl mm)
    (hgen : Format32Step4GeneralOk onExit pl mm)
    (rb0 : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (st : F2DStep3) (acceptBounds : Bool)
    (hsp : rb0.sp.toNat % 16 = 0)
    (hside : Format32Step4Side st acceptBounds)
    (hlen : (ryuLayout32 sign (f2dStep4 st acceptBounds).1 (f2dStep4 st acceptBounds).2).length ≤
      ryuMaxF32Len)
    (hbuf : F32Buf buf bs sign) :
    F32J1 onExit pl mm rb0 buf bs sign st acceptBounds
      (f32ExitPost rb0 buf
        (ryuLayout32 sign (f2dStep4 st acceptBounds).1 (f2dStep4 st acceptBounds).2)) :=
  ⟨fun rb htz hregs => hcom rb0 rb buf bs st acceptBounds sign hsp htz hregs hside hlen hbuf,
   fun rb htz hregs h15 h16 h10 =>
     hgen rb0 rb buf bs st acceptBounds sign hsp htz hregs h15 h16 h10 hside hlen hbuf⟩

/-- The `q ≤ 9` branch of `f2dStep3Pos` on its computed lanes. -/
@[expose] def f32Q9 (q m2 mmShift vr vp vm lrd : Nat) (ab : Bool) : F2DStep3 :=
  if (4 * m2) % 5 = 0 then ⟨vr, vp, vm, q, false, multipleOfPowerOf5 (4 * m2) q, lrd⟩
  else if ab then ⟨vr, vp, vm, q, multipleOfPowerOf5 (4 * m2 - 1 - mmShift) q, false, lrd⟩
  else ⟨vr, wsub32 vp (if multipleOfPowerOf5 (4 * m2 + 2) q then 1 else 0), vm, q, false, false, lrd⟩

/-! ## 2. Pure BitVec & Divisibility Lemmas -/

theorem f32_pow5_step {v k : Nat} (hv : v % 5 = 0) (h : ∀ q, q ≤ k ↔ (v / 5) % 5 ^ q = 0) :
    ∀ q, q ≤ k + 1 ↔ v % 5 ^ q = 0 := by
  intro q
  cases q with
  | zero => simp [Nat.mod_one]
  | succ q =>
    rw [Nat.add_le_add_iff_right, h q, ← Nat.dvd_iff_mod_eq_zero, ← Nat.dvd_iff_mod_eq_zero,
      Nat.pow_succ']
    obtain ⟨w, rfl⟩ : 5 ∣ v := Nat.dvd_of_mod_eq_zero hv
    rw [Nat.mul_div_cancel_left _ (by decide), Nat.mul_dvd_mul_iff_left (by decide)]

theorem f32_pow5_zero {x : Nat} (hx : x % 5 ≠ 0) : ∀ q, q ≤ 0 ↔ x % 5 ^ q = 0 := by
  intro q
  cases q with
  | zero => simp [Nat.mod_one]
  | succ q =>
    simp only [Nat.le_zero, Nat.succ_ne_zero, false_iff]
    intro h
    apply hx
    rw [← Nat.dvd_iff_mod_eq_zero] at h ⊢
    exact Nat.dvd_trans ⟨5 ^ q, by rw [Nat.pow_succ']⟩ h

theorem f32_k_lt {v k : Nat} (hk : ∀ q, q ≤ k ↔ v % 5 ^ q = 0) (hv : 1 ≤ v) : k < v := by
  have h := Nat.le_of_dvd hv (Nat.dvd_of_mod_eq_zero ((hk k).1 (Nat.le_refl k)))
  have hp : ∀ n, n < 5 ^ n := by
    intro n; induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ]; omega
  have := hp k
  omega

theorem f32_mult5 {v k : Nat} (hk : ∀ q, q ≤ k ↔ v % 5 ^ q = 0) (q : Nat) :
    multipleOfPowerOf5 v q = decide (q ≤ k) := by
  unfold multipleOfPowerOf5
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  exact (hk q).symm

theorem f32_tr_ofNat (v : Nat) : BitVec.truncate 32 (BitVec.ofNat 64 v) = BitVec.ofNat 32 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem f32_sw_ofNat (n : Nat) : (BitVec.ofNat 64 n).setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem f32_sw_ofInt (n : Nat) : (BitVec.ofNat 64 n).setWidth 32 = BitVec.ofInt 32 (n : Int) := by
  rw [f32_sw_ofNat]; apply BitVec.eq_of_toNat_eq; simp

theorem f32_ze_q (q : Nat) (hq : q < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 q) = BitVec.ofNat 64 q := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem f32_lsb_ab (m : Nat) : (BitVec.ofNat 64 m).getLsbD 0 = !(m % 2 == 0) := by
  rw [BitVec.getLsbD_ofNat]
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [Nat.testBit_zero, h]

theorem f32_wsub1 (vp : Nat) : BitVec.ofNat 32 vp - 1#32 = BitVec.ofNat 32 (wsub32 vp 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, wsub32]
  omega

theorem f32_wsub0 (vp : Nat) (h : vp < 2 ^ 32) : wsub32 vp 0 = vp := by
  unfold wsub32; omega

theorem f32_msub10 (L : Nat) (hL : L < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 L - BitVec.truncate 32
      ((BitVec.zeroExtend 64 (BitVec.ofNat 32 L) * 3435973837#64) >>> 35) * 10#32) =
      BitVec.ofNat 64 (L % 10) := by
  have h := f32_umull_div10 L hL
  rw [f32_tr_ofNat] at h
  rw [h, f32_tr_ofNat]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_sub,
    BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

private theorem f32_ze_tr_3435973837 :
    BitVec.zeroExtend 64 (BitVec.truncate 32 3435973837#64) = 3435973837#64 := rfl

private theorem f32_c_cccc_64 :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 52429#64) &&& 18446744069414649855#64 |||
        3435921408#64)) = 3435973837#64 := by decide

private theorem f32_c_cccc_32 :
    BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 52429#64) &&& 18446744069414649855#64 |||
        3435921408#64) = BitVec.truncate 32 3435973837#64 := by decide

private theorem f32_c_3333_64 :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| 3689348814741910323#64)) =
      858993459#64 := by decide

private theorem f32_c_3333_32 :
    BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| 3689348814741910323#64) =
      BitVec.truncate 32 858993459#64 := by decide

private theorem f32_inv5_decide (v : Nat) (hv : v < 2 ^ 32) :
    decide (BitVec.truncate 32 0#64 +
      BitVec.truncate 32 (BitVec.ofNat 64 v) * BitVec.truncate 32 3435973837#64 ≤
      BitVec.truncate 32 858993459#64) = decide (v % 5 = 0) := by
  have h := f32_inv5_ule v hv
  have h0 : BitVec.truncate 32 0#64 = 0#32 := rfl
  have hc1 : BitVec.truncate 32 3435973837#64 = 3435973837#32 := rfl
  have hc2 : BitVec.truncate 32 858993459#64 = 858993459#32 := rfl
  rw [h0, hc1, hc2, f32_tr_ofNat, BitVec.zero_add]
  simpa only [BitVec.ule, BitVec.le_def] using h

private theorem f32_succ32_ze (c : Nat) (hc : c + 1 < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c) + BitVec.truncate 32 1#64) =
      BitVec.ofNat 64 (c + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

private theorem f32_cset_hs {k q : Nat} (hk : k < 2 ^ 32) (hq : q < 2 ^ 32) :
    (if decide (BitVec.ofNat 32 k < BitVec.ofNat 32 q) = true then
      BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
     else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64) =
      if q ≤ k then 1#64 else 0#64 := by
  have hlt : decide (BitVec.ofNat 32 k < BitVec.ofNat 32 q) = decide (k < q) := by
    simp [BitVec.lt_def, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hq]
  rw [hlt]
  by_cases h : q ≤ k
  · simp [h, show ¬ k < q by omega]
  · simp [h, show k < q by omega]

/-! ## 3. Shared `q ≤ 9` Register Invariant -/

/-- Registers preserved across the three `pow5_factor` loops of the `q ≤ 9` block. -/
private def F32Q9Regs (rb0 rb : MachineRegs) (buf : BitVec 64) (sign : Bool)
    (q m2 vm vp : Nat) (X12 X14 : BitVec 64) : Prop :=
  F32S3Base rb0 rb buf sign ∧
  rb.x9 = BitVec.ofNat 64 q ∧
  rb.x10 = BitVec.ofNat 64 m2 ∧
  rb.x11 = BitVec.ofNat 64 vm ∧
  rb.x12 = X12 ∧
  rb.x13 = BitVec.ofNat 64 vp ∧
  rb.x14 = X14

/-! ## 4. The Three `pow5_factor` Loops (`+0x34c`, `+0x390`, `+0x3c0`) -/

/-- Loop 1 (`+0x34c` → `+0x364`): divides `w15` by 5 while divisible, incrementing `w16`. -/
private theorem f32_loop1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    (rb0 : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (q m2 vm vp : Nat) (X12 X14 : BitVec 64) (post : BitVec 64 → SepProp) :
    ∀ (v c : Nat) (rb : MachineRegs),
      1 ≤ v → v % 5 = 0 → c + v < 2 ^ 32 →
      F32Q9Regs rb0 rb buf sign q m2 vm vp X12 X14 →
      rb.x15 = BitVec.ofNat 64 v →
      rb.x16 = BitVec.ofNat 64 c →
      rb.x18 = 3435973837#64 →
      rb.x1 = 858993459#64 →
      (∀ (rb1 : MachineRegs) (k : Nat),
        F32Q9Regs rb0 rb1 buf sign q m2 vm vp X12 X14 →
        (∀ q', q' ≤ k ↔ v % 5 ^ q' = 0) →
        rb1.x16 = BitVec.ofNat 64 (c + k) →
        Reaches onExit (pl.atomAddr format32AtomId + 0x364#64)
          (Format32Ctx onExit pl mm ∗ regsOwn rb1 ∗ f32Frame rb0 ∗ ptsTo buf .full bs) post) →
      Reaches onExit (pl.atomAddr format32AtomId + 0x34c#64)
        (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bs) post := by
  intro v
  induction v using Nat.strongRecOn with
  | _ v ih =>
  intro c rb hv1 hv5 hcv hI h15 h16 h18 h1 hk
  rcases hI with ⟨⟨hsp, h0, h8, h22, h23, h24, h25, h26, h27, h28,
    hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩, h9, h10, h11, h12, h13, h14⟩
  have hd5 := f32_umull_div5 v (by omega)
  have hsc := f32_succ32_ze c (by omega)
  have hinv5 := f32_inv5_decide (v / 5) (by omega)
  norm_regs
  sym_steps to 0x360
  sym_branch hbr
  · rw [h15, h18, f32_ze_tr_3435973837, hd5, h1, hinv5] at hbr
    have h55 : (v / 5) % 5 = 0 := of_decide_eq_true hbr
    sym_generalize_regs rbNext keeping [sp, x0, x1, x8, x9, x10, x11, x12, x13, x14, x15, x16, x18,
      x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      as [gsp, g0, g1, g8, g9, g10, g11, g12, g13, g14, g15, g16, g18,
        g22, g23, g24, g25, g26, g27, g28, gv8, gv9, gv10, gv11, gv12, gv13, gv14, gv15]
    refine ih (v / 5) (by omega) (c + 1) rbNext (by omega) h55 (by omega)
      ⟨⟨by rw [gsp, hsp], by rw [g0, h0], by rw [g8, h8],
        by rw [g22, h22], by rw [g23, h23], by rw [g24, h24], by rw [g25, h25],
        by rw [g26, h26], by rw [g27, h27], by rw [g28, h28],
        by rw [gv8, hv8], by rw [gv9, hv9], by rw [gv10, hv10], by rw [gv11, hv11],
        by rw [gv12, hv12], by rw [gv13, hv13], by rw [gv14, hv14], by rw [gv15, hv15]⟩,
       by rw [g9, h9], by rw [g10, h10], by rw [g11, h11], by rw [g12, h12],
       by rw [g13, h13], by rw [g14, h14]⟩
      (by rw [g15, h15, h18, f32_ze_tr_3435973837]; exact hd5)
      (by rw [g16, h16]; exact hsc) (by rw [g18, h18]) (by rw [g1, h1]) ?_
    intro rb1 k hI1 hk1 h16'
    exact hk rb1 (k + 1) hI1 (f32_pow5_step hv5 hk1) (by rw [h16']; congr 1; omega)
  · rw [h15, h18, f32_ze_tr_3435973837, hd5, h1, hinv5] at hbr
    have h55 : (v / 5) % 5 ≠ 0 := of_decide_eq_false hbr
    refine hk _ 1
      ⟨⟨hsp, h0, h8, h22, h23, h24, h25, h26, h27, h28,
        hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩, h9, h10, h11, h12, h13, h14⟩
      (f32_pow5_step hv5 (f32_pow5_zero h55)) (by simp only [h16]; exact hsc)

/-- Loop 2 (`+0x390` → `+0x3a8`): divides `w17` by 5 while divisible, incrementing `w18`. -/
private theorem f32_loop2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    (rb0 : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (q m2 vm vp : Nat) (X12 X14 : BitVec 64) (post : BitVec 64 → SepProp) :
    ∀ (v c : Nat) (rb : MachineRegs),
      1 ≤ v → v % 5 = 0 → c + v < 2 ^ 32 →
      F32Q9Regs rb0 rb buf sign q m2 vm vp X12 X14 →
      rb.x17 = BitVec.ofNat 64 v →
      rb.x18 = BitVec.ofNat 64 c →
      rb.x15 = 3435973837#64 →
      rb.x16 = 858993459#64 →
      (∀ (rb1 : MachineRegs) (k : Nat),
        F32Q9Regs rb0 rb1 buf sign q m2 vm vp X12 X14 →
        (∀ q', q' ≤ k ↔ v % 5 ^ q' = 0) →
        rb1.x18 = BitVec.ofNat 64 (c + k) →
        Reaches onExit (pl.atomAddr format32AtomId + 0x3a8#64)
          (Format32Ctx onExit pl mm ∗ regsOwn rb1 ∗ f32Frame rb0 ∗ ptsTo buf .full bs) post) →
      Reaches onExit (pl.atomAddr format32AtomId + 0x390#64)
        (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bs) post := by
  intro v
  induction v using Nat.strongRecOn with
  | _ v ih =>
  intro c rb hv1 hv5 hcv hI h17 h18 h15 h16 hk
  rcases hI with ⟨⟨hsp, h0, h8, h22, h23, h24, h25, h26, h27, h28,
    hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩, h9, h10, h11, h12, h13, h14⟩
  have hd5 := f32_umull_div5 v (by omega)
  have hsc := f32_succ32_ze c (by omega)
  have hinv5 := f32_inv5_decide (v / 5) (by omega)
  norm_regs
  sym_steps to 0x3a4
  sym_branch hbr
  · rw [h17, h15, f32_ze_tr_3435973837, hd5, h16, hinv5] at hbr
    have h55 : (v / 5) % 5 = 0 := of_decide_eq_true hbr
    sym_generalize_regs rbNext keeping [sp, x0, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18,
      x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      as [gsp, g0, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18,
        g22, g23, g24, g25, g26, g27, g28, gv8, gv9, gv10, gv11, gv12, gv13, gv14, gv15]
    refine ih (v / 5) (by omega) (c + 1) rbNext (by omega) h55 (by omega)
      ⟨⟨by rw [gsp, hsp], by rw [g0, h0], by rw [g8, h8],
        by rw [g22, h22], by rw [g23, h23], by rw [g24, h24], by rw [g25, h25],
        by rw [g26, h26], by rw [g27, h27], by rw [g28, h28],
        by rw [gv8, hv8], by rw [gv9, hv9], by rw [gv10, hv10], by rw [gv11, hv11],
        by rw [gv12, hv12], by rw [gv13, hv13], by rw [gv14, hv14], by rw [gv15, hv15]⟩,
       by rw [g9, h9], by rw [g10, h10], by rw [g11, h11], by rw [g12, h12],
       by rw [g13, h13], by rw [g14, h14]⟩
      (by rw [g17, h17, h15, f32_ze_tr_3435973837]; exact hd5)
      (by rw [g18, h18]; exact hsc) (by rw [g15, h15]) (by rw [g16, h16]) ?_
    intro rb1 k hI1 hk1 h18'
    exact hk rb1 (k + 1) hI1 (f32_pow5_step hv5 hk1) (by rw [h18']; congr 1; omega)
  · rw [h17, h15, f32_ze_tr_3435973837, hd5, h16, hinv5] at hbr
    have h55 : (v / 5) % 5 ≠ 0 := of_decide_eq_false hbr
    refine hk _ 1
      ⟨⟨hsp, h0, h8, h22, h23, h24, h25, h26, h27, h28,
        hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩, h9, h10, h11, h12, h13, h14⟩
      (f32_pow5_step hv5 (f32_pow5_zero h55)) (by simp only [h18]; exact hsc)

/-- Loop 3 (`+0x3c0` → `+0x3d8`): divides `w16` by 5 while divisible, incrementing `w18`. -/
private theorem f32_loop3 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    (rb0 : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (q m2 vm vp : Nat) (X12 X14 : BitVec 64) (post : BitVec 64 → SepProp) :
    ∀ (v c : Nat) (rb : MachineRegs),
      1 ≤ v → v % 5 = 0 → c + v < 2 ^ 32 →
      F32Q9Regs rb0 rb buf sign q m2 vm vp X12 X14 →
      rb.x16 = BitVec.ofNat 64 v →
      rb.x18 = BitVec.ofNat 64 c →
      rb.x15 = 3435973837#64 →
      rb.x17 = 858993459#64 →
      (∀ (rb1 : MachineRegs) (k : Nat),
        F32Q9Regs rb0 rb1 buf sign q m2 vm vp X12 X14 →
        (∀ q', q' ≤ k ↔ v % 5 ^ q' = 0) →
        rb1.x18 = BitVec.ofNat 64 (c + k) →
        Reaches onExit (pl.atomAddr format32AtomId + 0x3d8#64)
          (Format32Ctx onExit pl mm ∗ regsOwn rb1 ∗ f32Frame rb0 ∗ ptsTo buf .full bs) post) →
      Reaches onExit (pl.atomAddr format32AtomId + 0x3c0#64)
        (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bs) post := by
  intro v
  induction v using Nat.strongRecOn with
  | _ v ih =>
  intro c rb hv1 hv5 hcv hI h16 h18 h15 h17 hk
  rcases hI with ⟨⟨hsp, h0, h8, h22, h23, h24, h25, h26, h27, h28,
    hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩, h9, h10, h11, h12, h13, h14⟩
  have hd5 := f32_umull_div5 v (by omega)
  have hsc := f32_succ32_ze c (by omega)
  have hinv5 := f32_inv5_decide (v / 5) (by omega)
  norm_regs
  sym_steps to 0x3d4
  sym_branch hbr
  · rw [h16, h15, f32_ze_tr_3435973837, hd5, h17, hinv5] at hbr
    have h55 : (v / 5) % 5 = 0 := of_decide_eq_true hbr
    sym_generalize_regs rbNext keeping [sp, x0, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18,
      x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      as [gsp, g0, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18,
        g22, g23, g24, g25, g26, g27, g28, gv8, gv9, gv10, gv11, gv12, gv13, gv14, gv15]
    refine ih (v / 5) (by omega) (c + 1) rbNext (by omega) h55 (by omega)
      ⟨⟨by rw [gsp, hsp], by rw [g0, h0], by rw [g8, h8],
        by rw [g22, h22], by rw [g23, h23], by rw [g24, h24], by rw [g25, h25],
        by rw [g26, h26], by rw [g27, h27], by rw [g28, h28],
        by rw [gv8, hv8], by rw [gv9, hv9], by rw [gv10, hv10], by rw [gv11, hv11],
        by rw [gv12, hv12], by rw [gv13, hv13], by rw [gv14, hv14], by rw [gv15, hv15]⟩,
       by rw [g9, h9], by rw [g10, h10], by rw [g11, h11], by rw [g12, h12],
       by rw [g13, h13], by rw [g14, h14]⟩
      (by rw [g16, h16, h15, f32_ze_tr_3435973837]; exact hd5)
      (by rw [g18, h18]; exact hsc) (by rw [g15, h15]) (by rw [g17, h17]) ?_
    intro rb1 k hI1 hk1 h18'
    exact hk rb1 (k + 1) hI1 (f32_pow5_step hv5 hk1) (by rw [h18']; congr 1; omega)
  · rw [h16, h15, f32_ze_tr_3435973837, hd5, h17, hinv5] at hbr
    have h55 : (v / 5) % 5 ≠ 0 := of_decide_eq_false hbr
    refine hk _ 1
      ⟨⟨hsp, h0, h8, h22, h23, h24, h25, h26, h27, h28,
        hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩, h9, h10, h11, h12, h13, h14⟩
      (f32_pow5_step hv5 (f32_pow5_zero h55)) (by simp only [h18]; exact hsc)

/-! ## 5. Loop Exits & the `q ≤ 9` Block (`+0x280` → J1) -/

/-- Loop 3 exit (`+0x3d8`): `vp -= [q ≤ k]`, then J1 common (`+0x3f0`). -/
private theorem f32_q9_exit3 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (q m2 vr vp vm lrd k : Nat) (X12 X14 : BitVec 64) (ab : Bool)
    (post : BitVec 64 → SepProp)
    (hI : F32Q9Regs rb0 rb buf sign q m2 vm vp X12 X14)
    (hq : q ≤ 9) (hvp : vp < 2 ^ 32) (hk : k < 2 ^ 32)
    (hX12 : X12.setWidth 32 = BitVec.ofNat 32 lrd)
    (hX14 : X14.setWidth 32 = BitVec.ofNat 32 vr)
    (h18 : rb.x18 = BitVec.ofNat 64 k)
    (hJ : F32J1 onExit pl mm rb0 buf bs sign
      ⟨vr, wsub32 vp (if q ≤ k then 1 else 0), vm, q, false, false, lrd⟩ ab post) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x3d8#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bs) post := by
  rcases hI with ⟨⟨hsp, h0, h8, hhi⟩, h9, h10, h11, h12, h13, h14⟩
  have hcs := f32_cset_hs hk (show q < 2 ^ 32 by omega)
  norm_regs
  sym_steps to 0x3f0
  refine hJ.1 _ rfl ⟨hsp, h0, h8, ?_, ?_, ?_, ?_, ?_, hhi⟩
  · simp [h9]
  · simp [h11]
  · simp [h12, hX12]
  · change (BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x13 -
      BitVec.truncate 32 (if decide (BitVec.truncate 32 rb.x18 < BitVec.truncate 32 rb.x9) = true
        then BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
        else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64))).setWidth 32 = _
    rw [h18, h9, h13, f32_tr_ofNat, f32_tr_ofNat, f32_tr_ofNat, hcs, BitVec.zeroExtend_eq_setWidth,
      BitVec.setWidth_setWidth_of_le _ (by decide)]
    by_cases hqk : q ≤ k
    · simp only [hqk, ↓reduceIte]
      exact f32_wsub1 vp
    · simp only [hqk, ↓reduceIte, f32_wsub0 vp hvp]
      change BitVec.ofNat 32 vp - 0#32 = BitVec.ofNat 32 vp
      simp
  · simp [h14, hX14]

/-- Loop 2 exit (`+0x3a8`): `vmTz = [q ≤ k]`, dispatching to J1 general or J1 common. -/
private theorem f32_q9_exit2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (q m2 vr vp vm lrd k : Nat) (X12 X14 : BitVec 64)
    (post : BitVec 64 → SepProp)
    (hI : F32Q9Regs rb0 rb buf sign q m2 vm vp X12 X14)
    (hq : q ≤ 9) (hk : k < 2 ^ 32)
    (hX12 : X12.setWidth 32 = BitVec.ofNat 32 lrd)
    (hX14 : X14.setWidth 32 = BitVec.ofNat 32 vr)
    (h18 : rb.x18 = BitVec.ofNat 64 k)
    (hJ : F32J1 onExit pl mm rb0 buf bs sign
      ⟨vr, vp, vm, q, decide (q ≤ k), false, lrd⟩ (m2 % 2 == 0) post) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x3a8#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bs) post := by
  rcases hI with ⟨⟨hsp, h0, h8, hhi⟩, h9, h10, h11, h12, h13, h14⟩
  have hcs := f32_cset_hs hk (show q < 2 ^ 32 by omega)
  norm_regs
  sym_steps to 0x3b4
  sym_branch hbr
  · rw [h18, h9, f32_tr_ofNat, f32_tr_ofNat, hcs] at hbr
    have hnqk : ¬ q ≤ k := fun hqk => by simp only [hqk, ↓reduceIte] at hbr; revert hbr; decide
    sym_steps to 0x3f0
    refine hJ.1 _ (by simp [hnqk])
      ⟨hsp, h0, h8, by simp [h9], by simp [h11],
        by simp [h12, hX12], by simp [h13], by simp [h14, hX14], hhi⟩
  · rw [h18, h9, f32_tr_ofNat, f32_tr_ofNat, hcs] at hbr
    have hqk : q ≤ k := by
      by_cases h : q ≤ k
      · exact h
      · simp only [h, ↓reduceIte] at hbr; exfalso; revert hbr; decide
    sym_steps to 0x450
    refine hJ.2 _ (by simp [hqk])
      ⟨hsp, h0, h8, by simp [h9], by simp [h11],
        by simp [h12, hX12], by simp [h13], by simp [h14, hX14], hhi⟩
      ?_ ?_ ?_
    · change (BitVec.zeroExtend 64 (BitVec.truncate 32
        (if decide (BitVec.truncate 32 rb.x18 < BitVec.truncate 32 rb.x9) = true
          then BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
          else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64))).setWidth 32 = _
      rw [h18, h9, f32_tr_ofNat, f32_tr_ofNat, hcs]; simp [hqk]
    · simp
    · rw [h10]; exact f32_lsb_ab m2

private theorem f32_zero_wzr :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 0#64))) = BitVec.ofNat 64 0 := by decide

/-- `q ≤ 9`, `(4*m2) % 5 = 0` arm (`+0x348` → J1). -/
private theorem f32_q9_mv5 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (q m2 mmShift vr vp vm lrd : Nat) (X12 X14 : BitVec 64)
    (post : BitVec 64 → SepProp)
    (hI : F32Q9Regs rb0 rb buf sign q m2 vm vp X12 X14)
    (hq : q ≤ 9) (hm1 : 1 ≤ m2) (hm2 : m2 < 2 ^ 24) (h5 : (4 * m2) % 5 = 0)
    (h15 : rb.x15 = BitVec.ofNat 64 (4 * m2))
    (h18 : rb.x18 = 3435973837#64) (h1 : rb.x1 = 858993459#64)
    (hX12 : X12.setWidth 32 = BitVec.ofNat 32 lrd)
    (hX14 : X14.setWidth 32 = BitVec.ofNat 32 vr)
    (hJ : F32J1 onExit pl mm rb0 buf bs sign
      (f32Q9 q m2 mmShift vr vp vm lrd (m2 % 2 == 0)) (m2 % 2 == 0) post) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x348#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bs) post := by
  rcases hI with ⟨⟨hsp, h0, h8, hhi⟩, h9, h10, h11, h12, h13, h14⟩
  norm_regs
  sym_steps to 0x34c
  refine f32_loop1 rb0 buf bs sign q m2 vm vp X12 X14 post (4 * m2) 0 _
    (by omega) h5 (by omega)
    ⟨⟨hsp, h0, h8, hhi⟩, h9, h10, h11, h12, h13, h14⟩
    h15 f32_zero_wzr h18 h1 ?_
  intro rb1 k hI1 hk1 h16'
  rw [Nat.zero_add] at h16'
  have hklt := f32_k_lt hk1 (by omega)
  have hst : f32Q9 q m2 mmShift vr vp vm lrd (m2 % 2 == 0) =
      ⟨vr, vp, vm, q, false, decide (q ≤ k), lrd⟩ := by
    simp [f32Q9, h5, f32_mult5 hk1]
  rw [hst] at hJ
  rcases hI1 with ⟨⟨hsp1, h01, h81, hhi1⟩, h91, h101, h111, h121, h131, h141⟩
  have hcs := f32_cset_hs (show k < 2 ^ 32 by omega) (show q < 2 ^ 32 by omega)
  norm_regs
  sym_steps to 0x3ec
  sym_branch hbrq
  · rw [h16', h91, f32_tr_ofNat, f32_tr_ofNat, hcs] at hbrq
    have hqk : q ≤ k := by
      by_cases h : q ≤ k
      · exact h
      · simp only [h, ↓reduceIte] at hbrq; exfalso; revert hbrq; decide
    refine hJ.2 _ (by simp [hqk])
      ⟨hsp1, h01, h81, by simp [h91], by simp [h111],
        by simp [h121, hX12], by simp [h131], by simp [h141, hX14], hhi1⟩
      ?_ ?_ ?_
    · simp
    · change (BitVec.zeroExtend 64 (BitVec.truncate 32
        (if decide (BitVec.truncate 32 rb1.x16 < BitVec.truncate 32 rb1.x9) = true
          then BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
          else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64))).setWidth 32 = _
      rw [h16', h91, f32_tr_ofNat, f32_tr_ofNat, hcs]; simp [hqk]
    · rw [h101]; exact f32_lsb_ab m2
  · rw [h16', h91, f32_tr_ofNat, f32_tr_ofNat, hcs] at hbrq
    have hnqk : ¬ q ≤ k := fun hqk => by simp only [hqk, ↓reduceIte] at hbrq; revert hbrq; decide
    refine hJ.1 _ (by simp [hnqk])
      ⟨hsp1, h01, h81, by simp [h91], by simp [h111],
        by simp [h121, hX12], by simp [h131], by simp [h141, hX14], hhi1⟩

/-- `q ≤ 9`, `(4*m2) % 5 ≠ 0`, `m2` odd arm (`+0x374` → J1). -/
private theorem f32_q9_odd {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (q m2 mmShift vr vp vm lrd : Nat) (X12 X14 : BitVec 64)
    (post : BitVec 64 → SepProp)
    (hI : F32Q9Regs rb0 rb buf sign q m2 vm vp X12 X14)
    (hq : q ≤ 9) (hm1 : 1 ≤ m2) (hm2 : m2 < 2 ^ 24) (hvp : vp < 2 ^ 32)
    (h5 : (4 * m2) % 5 ≠ 0) (hab : (m2 % 2 == 0) = false)
    (h15 : rb.x15 = 3435973837#64)
    (h16 : rb.x16 = BitVec.ofNat 64 (4 * m2 + 2))
    (hX12 : X12.setWidth 32 = BitVec.ofNat 32 lrd)
    (hX14 : X14.setWidth 32 = BitVec.ofNat 32 vr)
    (hJ : F32J1 onExit pl mm rb0 buf bs sign
      (f32Q9 q m2 mmShift vr vp vm lrd (m2 % 2 == 0)) (m2 % 2 == 0) post) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x374#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bs) post := by
  rcases hI with ⟨⟨hsp, h0, h8, h22, h23, h24, h25, h26, h27, h28,
    hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩, h9, h10, h11, h12, h13, h14⟩
  have hinv_mp := f32_inv5_decide (4 * m2 + 2) (by omega)
  norm_regs
  sym_steps to 0x380
  sym_branch hbr5p
  · rw [h16, h15, f32_c_3333_32, hinv_mp] at hbr5p
    have h5p : (4 * m2 + 2) % 5 = 0 := of_decide_eq_true hbr5p
    sym_steps to 0x3c0
    sym_generalize_regs rbL3 keeping [sp, x0, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18,
      x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      as [gsp, g0, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18,
        g22, g23, g24, g25, g26, g27, g28, gv8, gv9, gv10, gv11, gv12, gv13, gv14, gv15]
    refine f32_loop3 rb0 buf bs sign q m2 vm vp X12 X14 post (4 * m2 + 2) 0 rbL3
      (by omega) h5p (by omega)
      ⟨⟨by rw [gsp, hsp], by rw [g0, h0], by rw [g8, h8],
        by rw [g22, h22], by rw [g23, h23], by rw [g24, h24], by rw [g25, h25],
        by rw [g26, h26], by rw [g27, h27], by rw [g28, h28],
        by rw [gv8, hv8], by rw [gv9, hv9], by rw [gv10, hv10], by rw [gv11, hv11],
        by rw [gv12, hv12], by rw [gv13, hv13], by rw [gv14, hv14], by rw [gv15, hv15]⟩,
       by rw [g9, h9], by rw [g10, h10], by rw [g11, h11], by rw [g12, h12],
       by rw [g13, h13], by rw [g14, h14]⟩
      (by rw [g16, h16]) (by rw [g18]; exact f32_zero_wzr)
      (by rw [g15, h15]) (by rw [g17]; exact f32_c_3333_64) ?_
    intro rb1 k hI1 hk1 h18'
    rw [Nat.zero_add] at h18'
    have hklt := f32_k_lt hk1 (by omega)
    have hst : f32Q9 q m2 mmShift vr vp vm lrd (m2 % 2 == 0) =
        ⟨vr, wsub32 vp (if q ≤ k then 1 else 0), vm, q, false, false, lrd⟩ := by
      simp [f32Q9, h5, hab, f32_mult5 hk1]
    rw [hst] at hJ
    exact f32_q9_exit3 rb0 rb1 buf bs sign q m2 vr vp vm lrd k X12 X14 (m2 % 2 == 0) post
      hI1 hq hvp (by omega) hX12 hX14 h18' hJ
  · rw [h16, h15, f32_c_3333_32, hinv_mp] at hbr5p
    have h5p : (4 * m2 + 2) % 5 ≠ 0 := of_decide_eq_false hbr5p
    sym_steps to 0x3d8
    have hst : f32Q9 q m2 mmShift vr vp vm lrd (m2 % 2 == 0) =
        ⟨vr, wsub32 vp (if q ≤ 0 then 1 else 0), vm, q, false, false, lrd⟩ := by
      simp [f32Q9, h5, hab, f32_mult5 (f32_pow5_zero h5p)]
    rw [hst] at hJ
    sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x10, x11, x12, x13, x14, x18,
      x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      as [gsp, g0, g8, g9, g10, g11, g12, g13, g14, g18,
        g22, g23, g24, g25, g26, g27, g28, gv8, gv9, gv10, gv11, gv12, gv13, gv14, gv15]
    exact f32_q9_exit3 rb0 rb1 buf bs sign q m2 vr vp vm lrd 0 X12 X14 (m2 % 2 == 0) post
      ⟨⟨by rw [gsp, hsp], by rw [g0, h0], by rw [g8, h8],
        by rw [g22, h22], by rw [g23, h23], by rw [g24, h24], by rw [g25, h25],
        by rw [g26, h26], by rw [g27, h27], by rw [g28, h28],
        by rw [gv8, hv8], by rw [gv9, hv9], by rw [gv10, hv10], by rw [gv11, hv11],
        by rw [gv12, hv12], by rw [gv13, hv13], by rw [gv14, hv14], by rw [gv15, hv15]⟩,
       by rw [g9, h9], by rw [g10, h10], by rw [g11, h11], by rw [g12, h12],
       by rw [g13, h13], by rw [g14, h14]⟩
      hq hvp (by decide) hX12 hX14 (by rw [g18]; exact f32_zero_wzr) hJ

/-- `q ≤ 9`, `(4*m2) % 5 ≠ 0`, `m2` even arm (`+0x2a4` → J1). -/
private theorem f32_q9_even {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (q m2 mmShift vr vp vm lrd : Nat) (X12 X14 : BitVec 64)
    (post : BitVec 64 → SepProp)
    (hI : F32Q9Regs rb0 rb buf sign q m2 vm vp X12 X14)
    (hq : q ≤ 9) (hm1 : 1 ≤ m2) (hm2 : m2 < 2 ^ 24) (hms : mmShift ≤ 1)
    (h5 : (4 * m2) % 5 ≠ 0) (hab : (m2 % 2 == 0) = true)
    (h15 : rb.x15 = 3435973837#64)
    (h17 : rb.x17 = BitVec.ofNat 64 (4 * m2 - 1 - mmShift))
    (hX12 : X12.setWidth 32 = BitVec.ofNat 32 lrd)
    (hX14 : X14.setWidth 32 = BitVec.ofNat 32 vr)
    (hJ : F32J1 onExit pl mm rb0 buf bs sign
      (f32Q9 q m2 mmShift vr vp vm lrd (m2 % 2 == 0)) (m2 % 2 == 0) post) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x2a4#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bs) post := by
  rcases hI with ⟨⟨hsp, h0, h8, h22, h23, h24, h25, h26, h27, h28,
    hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩, h9, h10, h11, h12, h13, h14⟩
  have hinv_mm := f32_inv5_decide (4 * m2 - 1 - mmShift) (by omega)
  norm_regs
  sym_steps to 0x2b0
  sym_branch hbr5m
  · rw [h17, h15, f32_c_3333_32, hinv_mm] at hbr5m
    have h5m : (4 * m2 - 1 - mmShift) % 5 = 0 := of_decide_eq_true hbr5m
    sym_steps to 0x390
    sym_generalize_regs rbL2 keeping [sp, x0, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18,
      x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      as [gsp, g0, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18,
        g22, g23, g24, g25, g26, g27, g28, gv8, gv9, gv10, gv11, gv12, gv13, gv14, gv15]
    refine f32_loop2 rb0 buf bs sign q m2 vm vp X12 X14 post (4 * m2 - 1 - mmShift) 0 rbL2
      (by omega) h5m (by omega)
      ⟨⟨by rw [gsp, hsp], by rw [g0, h0], by rw [g8, h8],
        by rw [g22, h22], by rw [g23, h23], by rw [g24, h24], by rw [g25, h25],
        by rw [g26, h26], by rw [g27, h27], by rw [g28, h28],
        by rw [gv8, hv8], by rw [gv9, hv9], by rw [gv10, hv10], by rw [gv11, hv11],
        by rw [gv12, hv12], by rw [gv13, hv13], by rw [gv14, hv14], by rw [gv15, hv15]⟩,
       by rw [g9, h9], by rw [g10, h10], by rw [g11, h11], by rw [g12, h12],
       by rw [g13, h13], by rw [g14, h14]⟩
      (by rw [g17, h17]) (by rw [g18]; exact f32_zero_wzr)
      (by rw [g15, h15]) (by rw [g16]; exact f32_c_3333_64) ?_
    intro rb1 k hI1 hk1 h18'
    rw [Nat.zero_add] at h18'
    have hklt := f32_k_lt hk1 (by omega)
    have hst : f32Q9 q m2 mmShift vr vp vm lrd (m2 % 2 == 0) =
        ⟨vr, vp, vm, q, decide (q ≤ k), false, lrd⟩ := by
      simp [f32Q9, h5, hab, f32_mult5 hk1]
    rw [hst] at hJ
    exact f32_q9_exit2 rb0 rb1 buf bs sign q m2 vr vp vm lrd k X12 X14 post
      hI1 hq (by omega) hX12 hX14 h18' hJ
  · rw [h17, h15, f32_c_3333_32, hinv_mm] at hbr5m
    have h5m : (4 * m2 - 1 - mmShift) % 5 ≠ 0 := of_decide_eq_false hbr5m
    have hst : f32Q9 q m2 mmShift vr vp vm lrd (m2 % 2 == 0) =
        ⟨vr, vp, vm, q, decide (q ≤ 0), false, lrd⟩ := by
      simp [f32Q9, h5, hab, f32_mult5 (f32_pow5_zero h5m)]
    rw [hst] at hJ
    have hcs := f32_cset_hs (show 0 < 2 ^ 32 by decide) (show q < 2 ^ 32 by omega)
    sym_steps to 0x2c0
    sym_branch hbr0
    · rw [h9, f32_tr_ofNat q, show BitVec.truncate 32 0#64 = BitVec.ofNat 32 0 from rfl] at hbr0
      have hcs' : (if decide (BitVec.ofNat 32 0 < BitVec.ofNat 32 q) = true then
          BitVec.zeroExtend 64 (BitVec.ofNat 32 0)
         else BitVec.zeroExtend 64 (BitVec.ofNat 32 0) + 1#64) =
          if q ≤ 0 then 1#64 else 0#64 := hcs
      rw [hcs'] at hbr0
      have hnq0 : ¬ q ≤ 0 := fun hq0 => by simp only [hq0, ↓reduceIte] at hbr0; revert hbr0; decide
      sym_steps to 0x3f0
      refine hJ.1 _ (by simp [hnq0])
        ⟨hsp, h0, h8, by simp [h9], by simp [h11],
          by simp [h12, hX12], by simp [h13], by simp [h14, hX14],
          ⟨h22, h23, h24, h25, h26, h27, h28, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩⟩
    · rw [h9, f32_tr_ofNat q, show BitVec.truncate 32 0#64 = BitVec.ofNat 32 0 from rfl] at hbr0
      have hcs' : (if decide (BitVec.ofNat 32 0 < BitVec.ofNat 32 q) = true then
          BitVec.zeroExtend 64 (BitVec.ofNat 32 0)
         else BitVec.zeroExtend 64 (BitVec.ofNat 32 0) + 1#64) =
          if q ≤ 0 then 1#64 else 0#64 := hcs
      rw [hcs'] at hbr0
      have hq0 : q ≤ 0 := by
        by_cases h : q ≤ 0
        · exact h
        · simp only [h, ↓reduceIte] at hbr0; exfalso; revert hbr0; decide
      sym_steps to 0x450
      refine hJ.2 _ (by simp [hq0])
        ⟨hsp, h0, h8, by simp [h9], by simp [h11],
          by simp [h12, hX12], by simp [h13], by simp [h14, hX14],
          ⟨h22, h23, h24, h25, h26, h27, h28, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩⟩
        ?_ ?_ ?_
      · change (BitVec.zeroExtend 64 (BitVec.truncate 32
          (if decide (BitVec.truncate 32 0#64 < BitVec.truncate 32 rb.x9) = true
            then BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
            else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64))).setWidth 32 = _
        rw [h9, f32_tr_ofNat q, show BitVec.truncate 32 0#64 = BitVec.ofNat 32 0 from rfl, hcs']
        simp [hq0]
      · simp
      · rw [h10]; exact f32_lsb_ab m2

/-- The `q ≤ 9` trailing-zero block (`+0x280` → J1). -/
theorem f32_q9_block {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (q m2 mmShift vr vp vm lrd : Nat) (X12 X14 : BitVec 64)
    (post : BitVec 64 → SepProp)
    (hB : F32S3Base rb0 rb buf sign)
    (hq : q ≤ 9) (hm1 : 1 ≤ m2) (hm2 : m2 < 2 ^ 24) (hms : mmShift ≤ 1) (hvp : vp < 2 ^ 32)
    (h9 : rb.x9 = BitVec.ofNat 64 q)
    (h10 : rb.x10 = BitVec.ofNat 64 m2)
    (h11 : rb.x11 = BitVec.ofNat 64 vm)
    (h12 : rb.x12 = X12) (hX12 : X12.setWidth 32 = BitVec.ofNat 32 lrd)
    (h13 : rb.x13 = BitVec.ofNat 64 vp)
    (h14 : rb.x14 = X14) (hX14 : X14.setWidth 32 = BitVec.ofNat 32 vr)
    (h15 : rb.x15 = BitVec.ofNat 64 (4 * m2))
    (h16 : rb.x16 = BitVec.ofNat 64 (4 * m2 + 2))
    (h17 : rb.x17 = BitVec.ofNat 64 (4 * m2 - 1 - mmShift))
    (hJ : F32J1 onExit pl mm rb0 buf bs sign
      (f32Q9 q m2 mmShift vr vp vm lrd (m2 % 2 == 0)) (m2 % 2 == 0) post) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x280#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bs) post := by
  rcases hB with ⟨hsp, h0, h8, h22, h23, h24, h25, h26, h27, h28,
    hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩
  have hinv_mv := f32_inv5_decide (4 * m2) (by omega)
  norm_regs
  sym_steps to 0x294
  sym_branch hbr5
  · rw [h15, f32_c_cccc_32, f32_c_3333_32, hinv_mv] at hbr5
    have h5 : (4 * m2) % 5 = 0 := of_decide_eq_true hbr5
    sym_generalize_regs rb1 keeping [sp, x0, x1, x8, x9, x10, x11, x12, x13, x14, x15, x18,
      x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      as [gsp, g0, g1, g8, g9, g10, g11, g12, g13, g14, g15, g18,
        g22, g23, g24, g25, g26, g27, g28, gv8, gv9, gv10, gv11, gv12, gv13, gv14, gv15]
    exact f32_q9_mv5 rb0 rb1 buf bs sign q m2 mmShift vr vp vm lrd X12 X14 post
      ⟨⟨by rw [gsp, hsp], by rw [g0, h0], by rw [g8, h8],
        by rw [g22, h22], by rw [g23, h23], by rw [g24, h24], by rw [g25, h25],
        by rw [g26, h26], by rw [g27, h27], by rw [g28, h28],
        by rw [gv8, hv8], by rw [gv9, hv9], by rw [gv10, hv10], by rw [gv11, hv11],
        by rw [gv12, hv12], by rw [gv13, hv13], by rw [gv14, hv14], by rw [gv15, hv15]⟩,
       by rw [g9, h9], by rw [g10, h10], by rw [g11, h11], by rw [g12, h12],
       by rw [g13, h13], by rw [g14, h14]⟩
      hq hm1 hm2 h5 (by rw [g15, h15]) (by rw [g18]; exact f32_c_cccc_64)
      (by rw [g1]; exact f32_c_3333_64) hX12 hX14 hJ
  · rw [h15, f32_c_cccc_32, f32_c_3333_32, hinv_mv] at hbr5
    have h5 : (4 * m2) % 5 ≠ 0 := of_decide_eq_false hbr5
    sym_steps to 0x2a0
    sym_branch hbrOdd
    · rw [h10, f32_lsb_ab] at hbrOdd
      have hab : (m2 % 2 == 0) = false := by simpa using hbrOdd
      sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x10, x11, x12, x13, x14, x15, x16,
        x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
        as [gsp, g0, g8, g9, g10, g11, g12, g13, g14, g15, g16,
          g22, g23, g24, g25, g26, g27, g28, gv8, gv9, gv10, gv11, gv12, gv13, gv14, gv15]
      exact f32_q9_odd rb0 rb1 buf bs sign q m2 mmShift vr vp vm lrd X12 X14 post
        ⟨⟨by rw [gsp, hsp], by rw [g0, h0], by rw [g8, h8],
          by rw [g22, h22], by rw [g23, h23], by rw [g24, h24], by rw [g25, h25],
          by rw [g26, h26], by rw [g27, h27], by rw [g28, h28],
          by rw [gv8, hv8], by rw [gv9, hv9], by rw [gv10, hv10], by rw [gv11, hv11],
          by rw [gv12, hv12], by rw [gv13, hv13], by rw [gv14, hv14], by rw [gv15, hv15]⟩,
         by rw [g9, h9], by rw [g10, h10], by rw [g11, h11], by rw [g12, h12],
         by rw [g13, h13], by rw [g14, h14]⟩
        hq hm1 hm2 hvp h5 hab (by rw [g15]; exact f32_c_cccc_64) (by rw [g16, h16]) hX12 hX14 hJ
    · rw [h10, f32_lsb_ab] at hbrOdd
      have hab : (m2 % 2 == 0) = true := by simpa using hbrOdd
      sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x10, x11, x12, x13, x14, x15, x17,
        x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
        as [gsp, g0, g8, g9, g10, g11, g12, g13, g14, g15, g17,
          g22, g23, g24, g25, g26, g27, g28, gv8, gv9, gv10, gv11, gv12, gv13, gv14, gv15]
      exact f32_q9_even rb0 rb1 buf bs sign q m2 mmShift vr vp vm lrd X12 X14 post
        ⟨⟨by rw [gsp, hsp], by rw [g0, h0], by rw [g8, h8],
          by rw [g22, h22], by rw [g23, h23], by rw [g24, h24], by rw [g25, h25],
          by rw [g26, h26], by rw [g27, h27], by rw [g28, h28],
          by rw [gv8, hv8], by rw [gv9, hv9], by rw [gv10, hv10], by rw [gv11, hv11],
          by rw [gv12, hv12], by rw [gv13, hv13], by rw [gv14, hv14], by rw [gv15, hv15]⟩,
         by rw [g9, h9], by rw [g10, h10], by rw [g11, h11], by rw [g12, h12],
         by rw [g13, h13], by rw [g14, h14]⟩
        hq hm1 hm2 hms h5 hab (by rw [g15]; exact f32_c_cccc_64) (by rw [g17, h17]) hX12 hX14 hJ

end CaseStudies.Ryu.Proofs.V2
