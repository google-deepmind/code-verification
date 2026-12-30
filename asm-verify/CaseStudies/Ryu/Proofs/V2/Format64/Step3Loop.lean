/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import CaseStudies.Ryu.Proofs.V2.Format64.Join
import CaseStudies.Ryu.Proofs.Shared.Format64.Step3Lane

/-!
# `ryu::pretty::format64` Step 3: `pow5_factor` Loops (`CaseStudies.Ryu.Proofs.Format64.Step3Loop`)

- **Role**: `Role::Proof` (untrusted). The compiled `multiple_of_power_of_5(v, q)` counts the
  factors of 5 of `v` with the loop `v *= 5⁻¹ (mod 2^64); c += 1; while v ≤ ⌊(2^64-1)/5⌋`.
- **Key Exports**: `mulInv5_ule`, `mulInv5_div`, `pow5_count`, `pow5_count_le`, `F64TailRegs`,
  `f64s3_loopA`, `f64s3_loopB`, `f64s3_loopC`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Ryu.Proofs.V2
open CaseStudies.Ryu

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## Pure facts -/

private theorem mulInv5_nat (v : Nat) :
    v * 14757395258967641293 % 2 ^ 64 = (v / 5 + v % 5 * 14757395258967641293) % 2 ^ 64 := by
  omega

theorem mulInv5_toNat (v : Nat) (hv : v < 2 ^ 64) :
    (BitVec.ofNat 64 v * 14757395258967641293#64).toNat =
      (v / 5 + v % 5 * 14757395258967641293) % 2 ^ 64 := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv,
    show 14757395258967641293 % 2 ^ 64 = 14757395258967641293 from rfl, mulInv5_nat]

theorem mulInv5_ule (v : Nat) (hv : v < 2 ^ 64) :
    (BitVec.ofNat 64 v * 14757395258967641293#64).ule 3689348814741910323#64 =
      decide (v % 5 = 0) := by
  rw [BitVec.ule, mulInv5_toNat v hv, BitVec.toNat_ofNat, Bool.eq_iff_iff, decide_eq_true_eq,
    decide_eq_true_eq]
  have hb : 5 * (v / 5) + v % 5 = v := Nat.div_add_mod v 5
  rcases (by omega : v % 5 = 0 ∨ v % 5 = 1 ∨ v % 5 = 2 ∨ v % 5 = 3 ∨ v % 5 = 4) with
    h | h | h | h | h <;> rw [h] <;> omega

theorem mulInv5_le (v : Nat) (hv : v < 2 ^ 64) :
    decide (BitVec.ofNat 64 v * 14757395258967641293#64 ≤ 3689348814741910323#64) =
      decide (v % 5 = 0) := by
  simpa only [BitVec.le_def, BitVec.ule] using mulInv5_ule v hv

theorem mulInv5_div (v : Nat) (hv : v < 2 ^ 64) (h : v % 5 = 0) :
    BitVec.ofNat 64 v * 14757395258967641293#64 = BitVec.ofNat 64 (v / 5) := by
  apply BitVec.eq_of_toNat_eq
  rw [mulInv5_toNat v hv, BitVec.toNat_ofNat, h, Nat.zero_mul, Nat.add_zero]

theorem pow5_count (v0 v c q : Nat) (h : v0 = v * 5 ^ c) (hv : v % 5 ≠ 0) :
    q ≤ c ↔ v0 % 5 ^ q = 0 := by
  constructor
  · intro hq
    rw [h, Nat.mul_mod, Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 5 hq), Nat.mul_zero, Nat.zero_mod]
  · intro hd
    apply Classical.byContradiction
    intro hq
    have h1 : 5 ^ (c + 1) ∣ v0 :=
      Nat.dvd_trans (Nat.pow_dvd_pow 5 (by omega)) (Nat.dvd_of_mod_eq_zero hd)
    rw [h, Nat.pow_succ, Nat.mul_comm (5 ^ c) 5] at h1
    have h2 : 5 ∣ v := Nat.dvd_of_mul_dvd_mul_right (Nat.pow_pos (by decide)) h1
    exact hv (Nat.mod_eq_zero_of_dvd h2)

theorem pow5_count_le (v0 v c : Nat) (h : v0 = v * 5 ^ c) (hv : 0 < v) (h0 : v0 < 2 ^ 64) :
    c ≤ 27 := by
  apply Classical.byContradiction
  intro hc
  have : 5 ^ 28 ≤ 5 ^ c := Nat.pow_le_pow_right (by decide) (by omega)
  have : 5 ^ c ≤ v0 := by rw [h]; exact Nat.le_mul_of_pos_left _ hv
  have : (2 : Nat) ^ 64 < 5 ^ 28 := by decide
  omega

private theorem ofNat32_succ (c : Nat) :
    BitVec.ofNat 32 c + 1#32 = BitVec.ofNat 32 (c + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem trunc32_one : BitVec.truncate 32 1#64 = 1#32 := rfl

private theorem pow5_div_step {v0 v c : Nat} (hv : v0 = v * 5 ^ c) (h5 : v % 5 = 0) :
    v0 = v / 5 * 5 ^ (c + 1) := by
  rw [hv, Nat.pow_succ, Nat.mul_comm (5 ^ c) 5, ← Nat.mul_assoc,
    Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h5)]

/-! ## Preserved register bundle across the three `pow5_factor` loops -/

/-- Lift `F64Hi rb0 rb` across register generalization preserving `x25..x28` and `v8..v15`. -/
theorem f64Hi_upd {rb0 rb rb' : MachineRegs} (h : F64Hi rb0 rb)
    (hx25 : rb'.x25 = rb.x25) (hx26 : rb'.x26 = rb.x26)
    (hx27 : rb'.x27 = rb.x27) (hx28 : rb'.x28 = rb.x28)
    (hv8 : rb'.simd.v8 = rb.simd.v8) (hv9 : rb'.simd.v9 = rb.simd.v9)
    (hv10 : rb'.simd.v10 = rb.simd.v10) (hv11 : rb'.simd.v11 = rb.simd.v11)
    (hv12 : rb'.simd.v12 = rb.simd.v12) (hv13 : rb'.simd.v13 = rb.simd.v13)
    (hv14 : rb'.simd.v14 = rb.simd.v14) (hv15 : rb'.simd.v15 = rb.simd.v15) :
    F64Hi rb0 rb' := by
  obtain ⟨r25, r26, r27, r28, rv8, rv9, rv10, rv11, rv12, rv13, rv14, rv15⟩ := h
  exact ⟨hx25.trans r25, hx26.trans r26, hx27.trans r27, hx28.trans r28,
    by rw [hv8]; exact rv8, by rw [hv9]; exact rv9, by rw [hv10]; exact rv10,
    by rw [hv11]; exact rv11, by rw [hv12]; exact rv12, by rw [hv13]; exact rv13,
    by rw [hv14]; exact rv14, by rw [hv15]; exact rv15⟩

/-- `AtomSep` stepper form of `mulShift64_lane_mod`. -/
theorem mulShift64_lane_atomSep (u : BitVec 64) (n lo hi j : Nat) (jx : BitVec 32)
    (hu : u.toNat = n) (hlo : lo < 2 ^ 64) (hhi : hi < 2 ^ 64)
    (hj1 : 64 ≤ j) (hj2 : j < 128) (hjx : jx.toNat % 128 = j) :
    (if (BitVec.zeroExtend 64
          (BitVec.truncate 32
            (BitVec.zeroExtend 64
              (BitVec.truncate 32 (BitVec.zeroExtend 64 jx &&& 545460846719#64)) ^^^
              274877907008#64)) &&& 64#64 != 0#64) = true then
        (if decide
            ((BitVec.truncate 64 ((BitVec.zeroExtend 128 (BitVec.ofNat 64 lo) *
                BitVec.zeroExtend 128 u) >>> 64)).toNat +
              (BitVec.ofNat 64 hi * u).toNat < 18446744073709551616) = true then
          BitVec.truncate 64 ((BitVec.zeroExtend 128 (BitVec.ofNat 64 hi) *
            BitVec.zeroExtend 128 u) >>> 64)
        else BitVec.truncate 64 ((BitVec.zeroExtend 128 (BitVec.ofNat 64 hi) *
            BitVec.zeroExtend 128 u) >>> 64) + 1#64) >>>
          ((BitVec.zeroExtend 64
            (BitVec.truncate 32
              (BitVec.zeroExtend 64
                (BitVec.truncate 32 (BitVec.zeroExtend 64 jx &&& 545460846719#64)) ^^^
                274877907008#64))).toNat % 64)
      else
        (if decide
            ((BitVec.truncate 64 ((BitVec.zeroExtend 128 (BitVec.ofNat 64 lo) *
                BitVec.zeroExtend 128 u) >>> 64)).toNat +
              (BitVec.ofNat 64 hi * u).toNat < 18446744073709551616) = true then
          BitVec.truncate 64 ((BitVec.zeroExtend 128 (BitVec.ofNat 64 hi) *
            BitVec.zeroExtend 128 u) >>> 64)
        else BitVec.truncate 64 ((BitVec.zeroExtend 128 (BitVec.ofNat 64 hi) *
            BitVec.zeroExtend 128 u) >>> 64) + 1#64) <<< 1 <<<
          ((BitVec.zeroExtend 64
            (BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                ~~~BitVec.zeroExtend 64 jx))).toNat % 64) |||
        (BitVec.truncate 64 ((BitVec.zeroExtend 128 (BitVec.ofNat 64 lo) *
            BitVec.zeroExtend 128 u) >>> 64) + BitVec.ofNat 64 hi * u) >>>
          ((BitVec.zeroExtend 64
            (BitVec.truncate 32
              (BitVec.zeroExtend 64
                (BitVec.truncate 32 (BitVec.zeroExtend 64 jx &&& 545460846719#64)) ^^^
                274877907008#64))).toNat % 64)) =
      BitVec.ofNat 64 (mulShift64 n (lo, hi) j) := by
  have h0 : BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 jx &&& 545460846719#64)) =
      BitVec.zeroExtend 64 jx &&& 127#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_and, BitVec.toNat_ofNat]
    have hjlt : jx.toNat < 2 ^ 32 := jx.isLt
    have h545 : jx.toNat % 2 ^ 64 &&& 545460846719 % 2 ^ 64 = jx.toNat &&& 127 := by
      rw [Nat.mod_eq_of_lt (by omega : jx.toNat < 2 ^ 64)]
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and]
      by_cases hi : i < 32
      · have hbit : ∀ k < 32, Nat.testBit (545460846719 % 2 ^ 64) k = Nat.testBit 127 k := by
          decide
        rw [hbit i hi]
      · have hpow : jx.toNat < 2 ^ i :=
          Nat.lt_of_lt_of_le hjlt (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.testBit_lt_two_pow hpow]
        simp
    rw [h545, Nat.mod_eq_of_lt (by omega : jx.toNat < 2 ^ 64),
      show 127 % 2 ^ 64 = 127 from rfl,
      show 127 = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have h2 : ∀ a b : BitVec 64, decide (a.toNat + b.toNat < 18446744073709551616) = a.ule (a + b) := by
    intro a b
    rw [BitVec.ule, BitVec.toNat_add, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    have := a.isLt; have := b.isLt; omega
  have h3 : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| ~~~BitVec.zeroExtend 64 jx =
      ~~~BitVec.zeroExtend 64 jx := by
    have : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 := rfl
    rw [this, BitVec.zero_or]
  have h4 : ∀ (x a b : BitVec 64),
      (if (x != 0#64) = true then a else b) = (if ¬(x == 0#64) = true then a else b) := by
    intro x a b; cases h : (x == 0#64) <;> simp [bne, h]
  rw [h0, h2, h3, h4]
  exact mulShift64_lane_mod u n lo hi j jx hu hlo hhi hj1 hj2 hjx

/-- Live registers preserved across all three `pow5_factor` loops in `format64` Step 3. -/
@[expose] def F64TailRegs (rb0 rb : MachineRegs) (buf : BitVec 64) (sign : Bool)
    (m2 q vr vp vm : Nat) : Prop :=
  rb.sp = rb0.sp - 64#64 ∧
  F64Hi rb0 rb ∧
  rb.x0 = buf ∧
  rb.x20 = BitVec.ofNat 64 sign.toNat ∧
  rb.x8 = BitVec.ofNat 64 m2 ∧
  rb.x9 = BitVec.zeroExtend 64 (BitVec.ofNat 32 q) ∧
  rb.x10 = BitVec.ofNat 64 vr ∧
  rb.x11 = BitVec.ofNat 64 vm ∧
  rb.x15 = BitVec.ofNat 64 vp

private theorem f64TailRegs_upd (rb0 rb : MachineRegs) (buf : BitVec 64) (sign : Bool)
    (m2 q vr vp vm : Nat) (h : F64TailRegs rb0 rb buf sign m2 q vr vp vm)
    (rb' : MachineRegs)
    (hsp : rb'.sp = rb.sp)
    (hx25 : rb'.x25 = rb.x25) (hx26 : rb'.x26 = rb.x26)
    (hx27 : rb'.x27 = rb.x27) (hx28 : rb'.x28 = rb.x28)
    (hv8 : rb'.simd.v8 = rb.simd.v8) (hv9 : rb'.simd.v9 = rb.simd.v9)
    (hv10 : rb'.simd.v10 = rb.simd.v10) (hv11 : rb'.simd.v11 = rb.simd.v11)
    (hv12 : rb'.simd.v12 = rb.simd.v12) (hv13 : rb'.simd.v13 = rb.simd.v13)
    (hv14 : rb'.simd.v14 = rb.simd.v14) (hv15 : rb'.simd.v15 = rb.simd.v15)
    (hx0 : rb'.x0 = rb.x0) (hx20 : rb'.x20 = rb.x20)
    (hx8 : rb'.x8 = rb.x8) (hx9 : rb'.x9 = rb.x9)
    (hx10 : rb'.x10 = rb.x10) (hx11 : rb'.x11 = rb.x11) (hx15 : rb'.x15 = rb.x15) :
    F64TailRegs rb0 rb' buf sign m2 q vr vp vm := by
  obtain ⟨rsp, ⟨r25, r26, r27, r28, rv8, rv9, rv10, rv11, rv12, rv13, rv14, rv15⟩,
    r0, r20, r8, r9, r10, r11, r15⟩ := h
  refine ⟨hsp.trans rsp, ⟨hx25.trans r25, hx26.trans r26, hx27.trans r27, hx28.trans r28,
    by rw [hv8]; exact rv8, by rw [hv9]; exact rv9, by rw [hv10]; exact rv10,
    by rw [hv11]; exact rv11, by rw [hv12]; exact rv12, by rw [hv13]; exact rv13,
    by rw [hv14]; exact rv14, by rw [hv15]; exact rv15⟩,
    hx0.trans r0, hx20.trans r20, hx8.trans r8, hx9.trans r9,
    hx10.trans r10, hx11.trans r11, hx15.trans r15⟩

/-! ## Loop A (`format64 + 0x1b8`, value `x12`, counter `w14`, bound `x13`) -/

private theorem f64s3_loopA_aux {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 : MachineRegs} {buf : BitVec 64} {sign : Bool} {m2 q vr vp vm v0 : Nat}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hv0' : v0 < 2 ^ 64)
    (hexit : ∀ (rb' : MachineRegs) (c : Nat),
      F64TailRegs rb0 rb' buf sign m2 q vr vp vm →
      rb'.x14 = BitVec.zeroExtend 64 (BitVec.ofNat 32 c) →
      c ≤ 27 →
      (∀ k, k ≤ c ↔ v0 % 5 ^ k = 0) →
      Reaches onExit (pl.atomAddr format64AtomId + 0x1c8#64)
        (CodeAtomLoaded format64Atom pl ∗ regsOwn rb' ∗ R) post)
    (n : Nat) :
    ∀ (rb : MachineRegs) (v c : Nat),
      F64TailRegs rb0 rb buf sign m2 q vr vp vm →
      rb.x12 = BitVec.ofNat 64 v →
      rb.x16 = 14757395258967641293#64 →
      rb.x13 = 3689348814741910323#64 →
      rb.x14.truncate 32 + 1#32 = BitVec.ofNat 32 c →
      v0 = v * 5 ^ c → 0 < v → v < 5 ^ n →
      Reaches onExit (pl.atomAddr format64AtomId + 0x1b8#64)
        (CodeAtomLoaded format64Atom pl ∗ regsOwn rb ∗ R) post := by
  induction n with
  | zero =>
    intro rb v c _ _ _ _ _ _ hpos hlt
    simp at hlt; omega
  | succ n ih =>
    intro rb v c htr hx12 hx16 hx13 hx14 hv hpos hlt
    have hvlt : v < 2 ^ 64 := by
      have : v ≤ v0 := by rw [hv]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
      omega
    norm_regs
    sym_steps to 0x1c4
    sym_branch hbr
    · -- Taken: `x12 * 5⁻¹ ≤ ⌊(2^64-1)/5⌋`, i.e., `v % 5 = 0`
      rw [hx12, hx16, hx13, mulInv5_le v hvlt] at hbr
      have h5 : v % 5 = 0 := of_decide_eq_true hbr
      set_option atomsep.symexec.lintX30 false in
      sym_generalize_regs rbNext keeping [sp, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14,
        v15, x0, x20, x8, x9, x10, x11, x15, x12, x16, x13, x14]
        as [hsp', hx25', hx26', hx27', hx28', hv8', hv9', hv10', hv11', hv12', hv13', hv14', hv15',
            hx0', hx20', hx8', hx9', hx10', hx11', hx15', hx12', hx16', hx13', hx14']
      refine Reaches.mono_pre (by sep_perm) (ih rbNext (v / 5) (c + 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · exact f64TailRegs_upd rb0 rb buf sign m2 q vr vp vm htr rbNext
          hsp' hx25' hx26' hx27' hx28' hv8' hv9' hv10' hv11' hv12' hv13' hv14' hv15'
          hx0' hx20' hx8' hx9' hx10' hx11' hx15'
      · rw [hx12', hx12, hx16, mulInv5_div v hvlt h5]
      · exact hx16'.trans hx16
      · exact hx13'.trans hx13
      · rw [hx14', trunc32_one]
        have htr32 : (BitVec.zeroExtend 64 (rb.x14.truncate 32 + 1#32)).truncate 32 =
            rb.x14.truncate 32 + 1#32 := by
          apply BitVec.eq_of_toNat_eq; simp
        rw [htr32, hx14, ofNat32_succ]
      · exact pow5_div_step hv h5
      · omega
      · have : 5 ^ (n + 1) = 5 ^ n * 5 := Nat.pow_succ 5 n
        omega
    · -- Fallthrough: `v % 5 ≠ 0`, exit at `+0x1c8`
      rw [hx12, hx16, hx13, mulInv5_le v hvlt] at hbr
      have h5 : v % 5 ≠ 0 := of_decide_eq_false hbr
      set_option atomsep.symexec.lintX30 false in
      sym_generalize_regs rbExit keeping [sp, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14,
        v15, x0, x20, x8, x9, x10, x11, x15, x14]
        as [hsp', hx25', hx26', hx27', hx28', hv8', hv9', hv10', hv11', hv12', hv13', hv14', hv15',
            hx0', hx20', hx8', hx9', hx10', hx11', hx15', hx14']
      refine Reaches.mono_pre (by sep_perm) (hexit rbExit c ?_ ?_ ?_ ?_)
      · exact f64TailRegs_upd rb0 rb buf sign m2 q vr vp vm htr rbExit
          hsp' hx25' hx26' hx27' hx28' hv8' hv9' hv10' hv11' hv12' hv13' hv14' hv15'
          hx0' hx20' hx8' hx9' hx10' hx11' hx15'
      · rw [hx14', trunc32_one, hx14]
      · exact pow5_count_le v0 v c hv hpos hv0'
      · exact fun k => pow5_count v0 v c k hv h5

/-- Loop A (`format64 + 0x1b8`, value `x12`, counter `w14`, bound `x13`) → `+0x1c8`. -/
theorem f64s3_loopA {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 rb : MachineRegs} {buf : BitVec 64} {sign : Bool} {m2 q vr vp vm v0 : Nat}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hv0 : 0 < v0) (hv0' : v0 < 2 ^ 64)
    (htr : F64TailRegs rb0 rb buf sign m2 q vr vp vm)
    (hx12 : rb.x12 = BitVec.ofNat 64 v0)
    (hx16 : rb.x16 = 14757395258967641293#64)
    (hx13 : rb.x13 = 3689348814741910323#64)
    (hx14 : rb.x14.truncate 32 + 1#32 = 0#32)
    (hexit : ∀ (rb' : MachineRegs) (c : Nat),
      F64TailRegs rb0 rb' buf sign m2 q vr vp vm →
      rb'.x14 = BitVec.zeroExtend 64 (BitVec.ofNat 32 c) →
      c ≤ 27 →
      (∀ k, k ≤ c ↔ v0 % 5 ^ k = 0) →
      Reaches onExit (pl.atomAddr format64AtomId + 0x1c8#64)
        (CodeAtomLoaded format64Atom pl ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit (pl.atomAddr format64AtomId + 0x1b8#64)
      (CodeAtomLoaded format64Atom pl ∗ regsOwn rb ∗ R) post :=
  f64s3_loopA_aux hv0' hexit 28 rb v0 0 htr hx12 hx16 hx13 hx14 (by simp) hv0 (by omega)

/-! ## Loop B (`format64 + 0x314`, value `x13`, counter `w12`, bound `x14`) -/

private theorem f64s3_loopB_aux {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 : MachineRegs} {buf : BitVec 64} {sign : Bool} {m2 q vr vp vm v0 : Nat}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hv0' : v0 < 2 ^ 64)
    (hexit : ∀ (rb' : MachineRegs) (c : Nat),
      F64TailRegs rb0 rb' buf sign m2 q vr vp vm →
      rb'.x12 = BitVec.zeroExtend 64 (BitVec.ofNat 32 c) →
      c ≤ 27 →
      (∀ k, k ≤ c ↔ v0 % 5 ^ k = 0) →
      Reaches onExit (pl.atomAddr format64AtomId + 0x324#64)
        (CodeAtomLoaded format64Atom pl ∗ regsOwn rb' ∗ R) post)
    (n : Nat) :
    ∀ (rb : MachineRegs) (v c : Nat),
      F64TailRegs rb0 rb buf sign m2 q vr vp vm →
      rb.x13 = BitVec.ofNat 64 v →
      rb.x16 = 14757395258967641293#64 →
      rb.x14 = 3689348814741910323#64 →
      rb.x12.truncate 32 + 1#32 = BitVec.ofNat 32 c →
      v0 = v * 5 ^ c → 0 < v → v < 5 ^ n →
      Reaches onExit (pl.atomAddr format64AtomId + 0x314#64)
        (CodeAtomLoaded format64Atom pl ∗ regsOwn rb ∗ R) post := by
  induction n with
  | zero =>
    intro rb v c _ _ _ _ _ _ hpos hlt
    simp at hlt; omega
  | succ n ih =>
    intro rb v c htr hx13 hx16 hx14 hx12 hv hpos hlt
    have hvlt : v < 2 ^ 64 := by
      have : v ≤ v0 := by rw [hv]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
      omega
    norm_regs
    sym_steps to 0x320
    sym_branch hbr
    · rw [hx13, hx16, hx14, mulInv5_le v hvlt] at hbr
      have h5 : v % 5 = 0 := of_decide_eq_true hbr
      set_option atomsep.symexec.lintX30 false in
      sym_generalize_regs rbNext keeping [sp, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14,
        v15, x0, x20, x8, x9, x10, x11, x15, x13, x16, x14, x12]
        as [hsp', hx25', hx26', hx27', hx28', hv8', hv9', hv10', hv11', hv12', hv13', hv14', hv15',
            hx0', hx20', hx8', hx9', hx10', hx11', hx15', hx13', hx16', hx14', hx12']
      refine Reaches.mono_pre (by sep_perm) (ih rbNext (v / 5) (c + 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · exact f64TailRegs_upd rb0 rb buf sign m2 q vr vp vm htr rbNext
          hsp' hx25' hx26' hx27' hx28' hv8' hv9' hv10' hv11' hv12' hv13' hv14' hv15'
          hx0' hx20' hx8' hx9' hx10' hx11' hx15'
      · rw [hx13', hx13, hx16, mulInv5_div v hvlt h5]
      · exact hx16'.trans hx16
      · exact hx14'.trans hx14
      · rw [hx12', trunc32_one]
        have htr32 : (BitVec.zeroExtend 64 (rb.x12.truncate 32 + 1#32)).truncate 32 =
            rb.x12.truncate 32 + 1#32 := by
          apply BitVec.eq_of_toNat_eq; simp
        rw [htr32, hx12, ofNat32_succ]
      · exact pow5_div_step hv h5
      · omega
      · have : 5 ^ (n + 1) = 5 ^ n * 5 := Nat.pow_succ 5 n
        omega
    · rw [hx13, hx16, hx14, mulInv5_le v hvlt] at hbr
      have h5 : v % 5 ≠ 0 := of_decide_eq_false hbr
      set_option atomsep.symexec.lintX30 false in
      sym_generalize_regs rbExit keeping [sp, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14,
        v15, x0, x20, x8, x9, x10, x11, x15, x12]
        as [hsp', hx25', hx26', hx27', hx28', hv8', hv9', hv10', hv11', hv12', hv13', hv14', hv15',
            hx0', hx20', hx8', hx9', hx10', hx11', hx15', hx12']
      refine Reaches.mono_pre (by sep_perm) (hexit rbExit c ?_ ?_ ?_ ?_)
      · exact f64TailRegs_upd rb0 rb buf sign m2 q vr vp vm htr rbExit
          hsp' hx25' hx26' hx27' hx28' hv8' hv9' hv10' hv11' hv12' hv13' hv14' hv15'
          hx0' hx20' hx8' hx9' hx10' hx11' hx15'
      · rw [hx12', trunc32_one, hx12]
      · exact pow5_count_le v0 v c hv hpos hv0'
      · exact fun k => pow5_count v0 v c k hv h5

/-- Loop B (`format64 + 0x314`, value `x13`, counter `w12`, bound `x14`) → `+0x324`. -/
theorem f64s3_loopB {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 rb : MachineRegs} {buf : BitVec 64} {sign : Bool} {m2 q vr vp vm v0 : Nat}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hv0 : 0 < v0) (hv0' : v0 < 2 ^ 64)
    (htr : F64TailRegs rb0 rb buf sign m2 q vr vp vm)
    (hx13 : rb.x13 = BitVec.ofNat 64 v0)
    (hx16 : rb.x16 = 14757395258967641293#64)
    (hx14 : rb.x14 = 3689348814741910323#64)
    (hx12 : rb.x12.truncate 32 + 1#32 = 0#32)
    (hexit : ∀ (rb' : MachineRegs) (c : Nat),
      F64TailRegs rb0 rb' buf sign m2 q vr vp vm →
      rb'.x12 = BitVec.zeroExtend 64 (BitVec.ofNat 32 c) →
      c ≤ 27 →
      (∀ k, k ≤ c ↔ v0 % 5 ^ k = 0) →
      Reaches onExit (pl.atomAddr format64AtomId + 0x324#64)
        (CodeAtomLoaded format64Atom pl ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit (pl.atomAddr format64AtomId + 0x314#64)
      (CodeAtomLoaded format64Atom pl ∗ regsOwn rb ∗ R) post :=
  f64s3_loopB_aux hv0' hexit 28 rb v0 0 htr hx13 hx16 hx14 hx12 (by simp) hv0 (by omega)

/-! ## Loop C (`format64 + 0x33c`, value `x14`, counter `w12`, bound `x13`) -/

private theorem f64s3_loopC_aux {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 : MachineRegs} {buf : BitVec 64} {sign : Bool} {m2 q vr vp vm v0 : Nat}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hv0' : v0 < 2 ^ 64)
    (hexit : ∀ (rb' : MachineRegs) (c : Nat),
      F64TailRegs rb0 rb' buf sign m2 q vr vp vm →
      rb'.x12 = BitVec.zeroExtend 64 (BitVec.ofNat 32 c) →
      c ≤ 27 →
      (∀ k, k ≤ c ↔ v0 % 5 ^ k = 0) →
      Reaches onExit (pl.atomAddr format64AtomId + 0x34c#64)
        (CodeAtomLoaded format64Atom pl ∗ regsOwn rb' ∗ R) post)
    (n : Nat) :
    ∀ (rb : MachineRegs) (v c : Nat),
      F64TailRegs rb0 rb buf sign m2 q vr vp vm →
      rb.x14 = BitVec.ofNat 64 v →
      rb.x16 = 14757395258967641293#64 →
      rb.x13 = 3689348814741910323#64 →
      rb.x12.truncate 32 + 1#32 = BitVec.ofNat 32 c →
      v0 = v * 5 ^ c → 0 < v → v < 5 ^ n →
      Reaches onExit (pl.atomAddr format64AtomId + 0x33c#64)
        (CodeAtomLoaded format64Atom pl ∗ regsOwn rb ∗ R) post := by
  induction n with
  | zero =>
    intro rb v c _ _ _ _ _ _ hpos hlt
    simp at hlt; omega
  | succ n ih =>
    intro rb v c htr hx14 hx16 hx13 hx12 hv hpos hlt
    have hvlt : v < 2 ^ 64 := by
      have : v ≤ v0 := by rw [hv]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
      omega
    norm_regs
    sym_steps to 0x348
    sym_branch hbr
    · rw [hx14, hx16, hx13, mulInv5_le v hvlt] at hbr
      have h5 : v % 5 = 0 := of_decide_eq_true hbr
      set_option atomsep.symexec.lintX30 false in
      sym_generalize_regs rbNext keeping [sp, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14,
        v15, x0, x20, x8, x9, x10, x11, x15, x14, x16, x13, x12]
        as [hsp', hx25', hx26', hx27', hx28', hv8', hv9', hv10', hv11', hv12', hv13', hv14', hv15',
            hx0', hx20', hx8', hx9', hx10', hx11', hx15', hx14', hx16', hx13', hx12']
      refine Reaches.mono_pre (by sep_perm) (ih rbNext (v / 5) (c + 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · exact f64TailRegs_upd rb0 rb buf sign m2 q vr vp vm htr rbNext
          hsp' hx25' hx26' hx27' hx28' hv8' hv9' hv10' hv11' hv12' hv13' hv14' hv15'
          hx0' hx20' hx8' hx9' hx10' hx11' hx15'
      · rw [hx14', hx14, hx16, mulInv5_div v hvlt h5]
      · exact hx16'.trans hx16
      · exact hx13'.trans hx13
      · rw [hx12', trunc32_one]
        have htr32 : (BitVec.zeroExtend 64 (rb.x12.truncate 32 + 1#32)).truncate 32 =
            rb.x12.truncate 32 + 1#32 := by
          apply BitVec.eq_of_toNat_eq; simp
        rw [htr32, hx12, ofNat32_succ]
      · exact pow5_div_step hv h5
      · omega
      · have : 5 ^ (n + 1) = 5 ^ n * 5 := Nat.pow_succ 5 n
        omega
    · rw [hx14, hx16, hx13, mulInv5_le v hvlt] at hbr
      have h5 : v % 5 ≠ 0 := of_decide_eq_false hbr
      set_option atomsep.symexec.lintX30 false in
      sym_generalize_regs rbExit keeping [sp, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14,
        v15, x0, x20, x8, x9, x10, x11, x15, x12]
        as [hsp', hx25', hx26', hx27', hx28', hv8', hv9', hv10', hv11', hv12', hv13', hv14', hv15',
            hx0', hx20', hx8', hx9', hx10', hx11', hx15', hx12']
      refine Reaches.mono_pre (by sep_perm) (hexit rbExit c ?_ ?_ ?_ ?_)
      · exact f64TailRegs_upd rb0 rb buf sign m2 q vr vp vm htr rbExit
          hsp' hx25' hx26' hx27' hx28' hv8' hv9' hv10' hv11' hv12' hv13' hv14' hv15'
          hx0' hx20' hx8' hx9' hx10' hx11' hx15'
      · rw [hx12', trunc32_one, hx12]
      · exact pow5_count_le v0 v c hv hpos hv0'
      · exact fun k => pow5_count v0 v c k hv h5

/-- Loop C (`format64 + 0x33c`, value `x14`, counter `w12`, bound `x13`) → `+0x34c`. -/
theorem f64s3_loopC {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 rb : MachineRegs} {buf : BitVec 64} {sign : Bool} {m2 q vr vp vm v0 : Nat}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hv0 : 0 < v0) (hv0' : v0 < 2 ^ 64)
    (htr : F64TailRegs rb0 rb buf sign m2 q vr vp vm)
    (hx14 : rb.x14 = BitVec.ofNat 64 v0)
    (hx16 : rb.x16 = 14757395258967641293#64)
    (hx13 : rb.x13 = 3689348814741910323#64)
    (hx12 : rb.x12.truncate 32 + 1#32 = 0#32)
    (hexit : ∀ (rb' : MachineRegs) (c : Nat),
      F64TailRegs rb0 rb' buf sign m2 q vr vp vm →
      rb'.x12 = BitVec.zeroExtend 64 (BitVec.ofNat 32 c) →
      c ≤ 27 →
      (∀ k, k ≤ c ↔ v0 % 5 ^ k = 0) →
      Reaches onExit (pl.atomAddr format64AtomId + 0x34c#64)
        (CodeAtomLoaded format64Atom pl ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit (pl.atomAddr format64AtomId + 0x33c#64)
      (CodeAtomLoaded format64Atom pl ∗ regsOwn rb ∗ R) post :=
  f64s3_loopC_aux hv0' hexit 28 rb v0 0 htr hx14 hx16 hx13 hx12 (by simp) hv0 (by omega)

end CaseStudies.Ryu.Proofs.V2

end
