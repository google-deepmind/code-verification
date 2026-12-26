/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import CaseStudies.Ryu.Proofs.V2.Format64.Join
import CaseStudies.Ryu.Proofs.Shared.RoTables
import CaseStudies.Ryu.Proofs.Shared.Format64.Step3Lane
import CaseStudies.Ryu.Proofs.Shared.Format64.Step3Cert
import CaseStudies.Ryu.Proofs.Shared.Format64.Step3NegCert

/-!
# `ryu::pretty::format64` Step 3, `e2 < 0` (`CaseStudies.Ryu.Proofs.Format64.Step3Neg`)

- **Role**: `Role::Proof` (untrusted). Proves the `e2 < 0` branch of `ryu::pretty::format64`
  from `+0x1d8` through `DOUBLE_POW5_SPLIT` loads, the three `mul_shift_64` lanes, the
  `q ≤ 1` / `q < 63` / `q ≥ 63` tail (`+0x2c0..+0x2fc`), and dispatch to `J1_com` (`+0x368`) /
  `J1_gen` (`+0x3c8`).
- **Key Exports**: `f64s3_neg`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Ryu.Proofs.V2
open CaseStudies.Ryu

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## `AtomSep` lane bridge -/

private theorem mulShift64_lane_atomSep (u : BitVec 64) (n lo hi j : Nat) (jx : BitVec 32)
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

/-! ## Table entry slice helper -/

private theorem pow5_pair_loaded (pl : LinkPlacement) (i : Nat) (hi : i < 326) :
    RODataAtomLoaded pow5SplitAtom pl ⊢
      ptsTo (pl.atomAddr pow5SplitAtomId + BitVec.ofNat 64 (16 * i)) .discarded
        (Arm64.leBytes64 (BitVec.ofNat 64 (pow5Split i).1)) ∗
      ptsTo (pl.atomAddr pow5SplitAtomId + BitVec.ofNat 64 (16 * i) + 8#64) .discarded
        (Arm64.leBytes64 (BitVec.ofNat 64 (pow5Split i).2)) := by
  refine Entails.trans (ro_pow5_split_loaded pl) ?_
  have hdup : ptsTo (pl.atomAddr pow5SplitAtomId) .discarded pow5SplitBytes ⊢
      ptsTo (pl.atomAddr pow5SplitAtomId) .discarded pow5SplitBytes ∗
      ptsTo (pl.atomAddr pow5SplitAtomId) .discarded pow5SplitBytes := by
    sep_perm
  refine Entails.trans hdup (sepConj_mono ?_ ?_)
  · have hlen := pow5SplitBytes_length
    ptsTo_focus (pl.atomAddr pow5SplitAtomId) (16 * i) 8
    rw [pow5Split_readSlice_lo i hi]
    sep_perm
  · have hlen := pow5SplitBytes_length
    ptsTo_focus (pl.atomAddr pow5SplitAtomId) (16 * i + 8) 8
    rw [pow5Split_readSlice_hi i hi, ← add_ofNat_add8]
    sep_perm

private theorem ctx_expose_pow5 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    {wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId)}
    (i : Nat) (hi : i < 326) :
    Format64Ctx onExit pl mm wm ⊢
      Format64Ctx onExit pl mm wm ∗
      CodeAtomLoaded format64Atom pl ∗
      ptsTo (pl.atomAddr pow5SplitAtomId + BitVec.ofNat 64 (16 * i)) .discarded
        (Arm64.leBytes64 (BitVec.ofNat 64 (pow5Split i).1)) ∗
      ptsTo (pl.atomAddr pow5SplitAtomId + BitVec.ofNat 64 (16 * i) + 8#64) .discarded
        (Arm64.leBytes64 (BitVec.ofNat 64 (pow5Split i).2)) := by
  have hdup : Format64Ctx onExit pl mm wm ⊢
      Format64Ctx onExit pl mm wm ∗ Format64Ctx onExit pl mm wm := by sep_perm
  refine Entails.trans hdup (sepConj_mono (Entails.refl _) ?_)
  unfold Format64Ctx
  have h1 : CodeAtomLoaded format64Atom pl ∗ RODataAtomLoaded digitTableAtom pl ∗
      RODataAtomLoaded pow5SplitAtom pl ∗ RODataAtomLoaded invPow5SplitAtom pl ∗ mm.Ctx ∗ wm.Ctx ⊢
      CodeAtomLoaded format64Atom pl ∗ RODataAtomLoaded pow5SplitAtom pl := by sep_perm
  exact Entails.trans h1 (sepConj_mono (Entails.refl _) (pow5_pair_loaded pl i hi))

/-! ## Tail (`+0x2c0..+0x2fc`) -/

private theorem f64s3_negTail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    {wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId)}
    (hcom : Format64Step4CommonOk onExit pl mm wm)
    (hgen : Format64Step4GeneralOk onExit pl mm wm)
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign ab : Bool) (me2 m2 mms : Nat)
    (hal : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 64#64)
    (hhi : F64Hi rb0 rb)
    (hx0 : rb.x0 = buf)
    (hx20 : rb.x20 = BitVec.ofNat 64 sign.toNat)
    (hx8 : rb.x8 = BitVec.ofNat 64 m2)
    (hx9 : rb.x9.setWidth 32 = BitVec.ofInt 32 ((f64s3NegQ me2 : Int) - (me2 : Int)))
    (hx10 : rb.x10 = BitVec.ofNat 64 (negV (4 * m2) me2))
    (hx11 : rb.x11 = BitVec.ofNat 64 (negV (4 * m2 - 1 - mms) me2))
    (hx12 : rb.x12 = BitVec.ofNat 64 (4 * m2))
    (hx13 : rb.x13 = BitVec.ofNat 64 mms)
    (hx14 : rb.x14 = BitVec.zeroExtend 64 (BitVec.ofNat 32 (f64s3NegQ me2)))
    (hx15 : rb.x15 = BitVec.ofNat 64 (negV (4 * m2 + 2) me2))
    (hbuf : F64Buf buf bs sign)
    (hqB : f64s3NegQ me2 < 2 ^ 28) (hm1 : 1 ≤ m2) (hm2 : m2 < 2 ^ 53) (hs : mms ≤ 1)
    (hab : ab = (m2 % 2 == 0))
    (hsane : (d2dStep3Neg me2 m2 mms ab).Sane)
    (hres : F64ResultOk (d2dStep3Neg me2 m2 mms ab) ab) :
    Reaches onExit (pl.atomAddr format64AtomId + 0x2c0#64)
      (Format64Ctx onExit pl mm wm ∗ CodeAtomLoaded format64Atom pl ∗ regsOwn rb ∗ f64Frame rb0 ∗
        ptsTo buf .full bs)
      (f64ExitPost rb0 buf (ryuLayout64 sign (d2dStep4 (d2dStep3Neg me2 m2 mms ab) ab).1
        (d2dStep4 (d2dStep3Neg me2 m2 mms ab) ab).2)) := by
  have htr_q : BitVec.truncate 32 rb.x14 = BitVec.ofNat 32 (f64s3NegQ me2) := by
    rw [hx14]; apply BitVec.eq_of_toNat_eq; simp
  have hvrB : negV (4 * m2) me2 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hvpB : negV (4 * m2 + 2) me2 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hvmB : negV (4 * m2 - 1 - mms) me2 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  norm_regs
  sym_steps to 0x2c4
  sym_branch hq2br
  · -- Taken (`+0x2e0`): `2 ≤ f64s3NegQ me2`
    have hq2 : 2 ≤ f64s3NegQ me2 := by
      rw [htr_q] at hq2br
      have := of_decide_eq_true hq2br
      simp only [BitVec.le_def, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat] at this
      omega
    have hq1 : ¬ f64s3NegQ me2 ≤ 1 := by omega
    rw [d2dStep3Neg_eq] at hsane hres ⊢
    simp only [hq1, ite_false] at hsane hres ⊢
    sym_steps to 0x2e4
    sym_branch hq63br
    · -- Taken (`+0x368`): `63 ≤ f64s3NegQ me2` → `hcom`
      have hq63 : ¬ f64s3NegQ me2 < 63 := by
        rw [htr_q] at hq63br
        have := of_decide_eq_true hq63br
        simp only [BitVec.le_def, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
          BitVec.toNat_ofNat] at this
        omega
      simp only [hq63, ite_false] at hsane hres ⊢
      set_option atomsep.symexec.lintX30 false in
      sym_generalize_regs rbJ keeping [sp, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15,
        x0, x20, x9, x10, x11, x15]
        as [hspJ, hx25J, hx26J, hx27J, hx28J, hv8J, hv9J, hv10J, hv11J, hv12J, hv13J, hv14J, hv15J,
            hx0J, hx20J, hx9J, hx10J, hx11J, hx15J]
      have hhiJ : F64Hi rb0 rbJ :=
        ⟨hx25J.trans hhi.1, hx26J.trans hhi.2.1, hx27J.trans hhi.2.2.1,
         hx28J.trans hhi.2.2.2.1, by rw [hv8J]; exact hhi.2.2.2.2.1,
         by rw [hv9J]; exact hhi.2.2.2.2.2.1, by rw [hv10J]; exact hhi.2.2.2.2.2.2.1,
         by rw [hv11J]; exact hhi.2.2.2.2.2.2.2.1, by rw [hv12J]; exact hhi.2.2.2.2.2.2.2.2.1,
         by rw [hv13J]; exact hhi.2.2.2.2.2.2.2.2.2.1, by rw [hv14J]; exact hhi.2.2.2.2.2.2.2.2.2.2.1,
         by rw [hv15J]; exact hhi.2.2.2.2.2.2.2.2.2.2.2⟩
      exact Reaches.mono_pre (by sep_perm)
        (hcom rb0 rbJ buf bs sign ab _ hal (hspJ.trans hsp) hhiJ
          (hx10J.trans hx10) (hx15J.trans hx15) (hx11J.trans hx11)
          (by rw [hx9J]; exact hx9) (hx20J.trans hx20) (hx0J.trans hx0) hbuf
          hvrB hvpB hvmB rfl rfl hres)
    · -- Fallthrough (`+0x2e8`): `f64s3NegQ me2 < 63`
      have hq63 : f64s3NegQ me2 < 63 := by
        rw [htr_q] at hq63br
        have := of_decide_eq_false hq63br
        simp only [BitVec.le_def, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
          BitVec.toNat_ofNat] at this
        omega
      simp only [hq63, ite_true] at hsane hres ⊢
      sym_steps to 0x2f4
      have hbics := neg_bics (c := BitVec.allOnes 64) (4 * m2) (f64s3NegQ me2) (by omega)
        (by omega) rfl
      have h8ab : BitVec.ofNat 64 m2 &&& 1#64 = 0#64 ↔ ab = true := by
        rw [ofNat_and1 m2 (by omega), hab]
        rcases Nat.mod_two_eq_zero_or_one m2 with h | h <;> simp [h]
      sym_branch hmpbr
      · -- Taken (`+0x368`): `multipleOfPowerOf2 (4 * m2) q = false` → `hcom`
        have hmp : multipleOfPowerOf2 (4 * m2) (f64s3NegQ me2) = false := by
          rw [hx12, hx14] at hmpbr
          rw [← hbics]
          simpa using hmpbr
        simp only [hmp] at hsane hres ⊢
        set_option atomsep.symexec.lintX30 false in
        sym_generalize_regs rbJ keeping [sp, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14,
          v15, x0, x20, x9, x10, x11, x15]
          as [hspJ, hx25J, hx26J, hx27J, hx28J, hv8J, hv9J, hv10J, hv11J, hv12J, hv13J, hv14J, hv15J,
              hx0J, hx20J, hx9J, hx10J, hx11J, hx15J]
        have hhiJ : F64Hi rb0 rbJ :=
          ⟨hx25J.trans hhi.1, hx26J.trans hhi.2.1, hx27J.trans hhi.2.2.1,
           hx28J.trans hhi.2.2.2.1, by rw [hv8J]; exact hhi.2.2.2.2.1,
           by rw [hv9J]; exact hhi.2.2.2.2.2.1, by rw [hv10J]; exact hhi.2.2.2.2.2.2.1,
           by rw [hv11J]; exact hhi.2.2.2.2.2.2.2.1, by rw [hv12J]; exact hhi.2.2.2.2.2.2.2.2.1,
           by rw [hv13J]; exact hhi.2.2.2.2.2.2.2.2.2.1, by rw [hv14J]; exact hhi.2.2.2.2.2.2.2.2.2.2.1,
           by rw [hv15J]; exact hhi.2.2.2.2.2.2.2.2.2.2.2⟩
        exact Reaches.mono_pre (by sep_perm)
          (hcom rb0 rbJ buf bs sign ab _ hal (hspJ.trans hsp) hhiJ
            (hx10J.trans hx10) (hx15J.trans hx15) (hx11J.trans hx11)
            (by rw [hx9J]; exact hx9) (hx20J.trans hx20) (hx0J.trans hx0) hbuf
            hvrB hvpB hvmB rfl rfl hres)
      · -- Fallthrough (`+0x2f8` → `+0x2d8` → `+0x3c8`): `multipleOfPowerOf2 = true` → `hgen`
        have hmp : multipleOfPowerOf2 (4 * m2) (f64s3NegQ me2) = true := by
          rw [hx12, hx14] at hmpbr
          rw [← hbics]
          simpa using hmpbr
        simp only [hmp] at hsane hres ⊢
        sym_steps to 0x3c8
        set_option atomsep.symexec.lintX30 false in
        sym_generalize_regs rbJ keeping [sp, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14,
          v15, x0, x20, x8, x9, x10, x11, x13, x14, x15]
          as [hspJ, hx25J, hx26J, hx27J, hx28J, hv8J, hv9J, hv10J, hv11J, hv12J, hv13J, hv14J, hv15J,
              hx0J, hx20J, hx8J, hx9J, hx10J, hx11J, hx13J, hx14J, hx15J]
        have hhiJ : F64Hi rb0 rbJ :=
          ⟨hx25J.trans hhi.1, hx26J.trans hhi.2.1, hx27J.trans hhi.2.2.1,
           hx28J.trans hhi.2.2.2.1, by rw [hv8J]; exact hhi.2.2.2.2.1,
           by rw [hv9J]; exact hhi.2.2.2.2.2.1, by rw [hv10J]; exact hhi.2.2.2.2.2.2.1,
           by rw [hv11J]; exact hhi.2.2.2.2.2.2.2.1, by rw [hv12J]; exact hhi.2.2.2.2.2.2.2.2.1,
           by rw [hv13J]; exact hhi.2.2.2.2.2.2.2.2.2.1, by rw [hv14J]; exact hhi.2.2.2.2.2.2.2.2.2.2.1,
           by rw [hv15J]; exact hhi.2.2.2.2.2.2.2.2.2.2.2⟩
        exact Reaches.mono_pre (by sep_perm)
          (hgen rb0 rbJ buf bs sign ab _ hal (hspJ.trans hsp) hhiJ
            (hx10J.trans hx10) (hx15J.trans hx15) (hx11J.trans hx11)
            (by rw [hx9J]; exact hx9) (by rw [hx13J]; rfl) (by rw [hx14J]; rfl)
            (by rw [hx8J, hx8]; exact h8ab) (hx20J.trans hx20) (hx0J.trans hx0) hbuf
            hvrB hvpB hvmB rfl hsane hres)
  · -- Fallthrough (`+0x2c8` → `+0x3c8`): `f64s3NegQ me2 ≤ 1` → `hgen`
    have hq1 : f64s3NegQ me2 ≤ 1 := by
      rw [htr_q] at hq2br
      have := of_decide_eq_false hq2br
      simp only [BitVec.le_def, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat] at this
      omega
    rw [d2dStep3Neg_eq] at hsane hres ⊢
    simp only [hq1, ite_true] at hsane hres ⊢
    sym_steps to 0x3c8
    set_option atomsep.symexec.lintX30 false in
    sym_generalize_regs rbJ keeping [sp, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15,
      x0, x20, x8, x9, x10, x11, x13, x14, x15]
      as [hspJ, hx25J, hx26J, hx27J, hx28J, hv8J, hv9J, hv10J, hv11J, hv12J, hv13J, hv14J, hv15J,
          hx0J, hx20J, hx8J, hx9J, hx10J, hx11J, hx13J, hx14J, hx15J]
    have hhiJ : F64Hi rb0 rbJ :=
      ⟨hx25J.trans hhi.1, hx26J.trans hhi.2.1, hx27J.trans hhi.2.2.1,
       hx28J.trans hhi.2.2.2.1, by rw [hv8J]; exact hhi.2.2.2.2.1,
       by rw [hv9J]; exact hhi.2.2.2.2.2.1, by rw [hv10J]; exact hhi.2.2.2.2.2.2.1,
       by rw [hv11J]; exact hhi.2.2.2.2.2.2.2.1, by rw [hv12J]; exact hhi.2.2.2.2.2.2.2.2.1,
       by rw [hv13J]; exact hhi.2.2.2.2.2.2.2.2.2.1, by rw [hv14J]; exact hhi.2.2.2.2.2.2.2.2.2.2.1,
       by rw [hv15J]; exact hhi.2.2.2.2.2.2.2.2.2.2.2⟩
    rcases Nat.mod_two_eq_zero_or_one m2 with hpar | hpar
    · have hab' : ab = true := by rw [hab, hpar]; rfl
      subst hab'
      simp only [↓reduceIte] at hsane hres ⊢
      have hlsb : (BitVec.ofNat 64 m2).getLsbD 0 = false := by
        rw [BitVec.getLsbD_ofNat, Nat.testBit_zero]; simp [hpar]
      refine Reaches.mono_pre (by sep_perm)
        (hgen rb0 rbJ buf bs sign true _ hal (hspJ.trans hsp) hhiJ
          (hx10J.trans hx10) ?_ (hx11J.trans hx11)
          (by rw [hx9J]; exact hx9) ?_ (by rw [hx14J]; rfl)
          (by rw [hx8J, hx8, ofNat_and1 m2 (by omega), hpar]; simp)
          (hx20J.trans hx20) (hx0J.trans hx0) hbuf
          hvrB hvpB hvmB (by simp) hsane hres)
      · rw [hx15J, hx15, hx8, ofNat_and1 m2 (by omega), hpar]; bv_omega
      · rw [hx13J, hx13, hx8, hlsb]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl <;> (dsimp only; decide)
    · have hab' : ab = false := by rw [hab, hpar]; rfl
      subst hab'
      simp only [Bool.false_eq_true, ↓reduceIte] at hsane hres ⊢
      have hlsb : (BitVec.ofNat 64 m2).getLsbD 0 = true := by
        rw [BitVec.getLsbD_ofNat, Nat.testBit_zero]; simp [hpar]
      refine Reaches.mono_pre (by sep_perm)
        (hgen rb0 rbJ buf bs sign false _ hal (hspJ.trans hsp) hhiJ
          (hx10J.trans hx10) ?_ (hx11J.trans hx11)
          (by rw [hx9J]; exact hx9) ?_ (by rw [hx14J]; rfl)
          (by rw [hx8J, hx8, ofNat_and1 m2 (by omega), hpar]; simp)
          (hx20J.trans hx20) (hx0J.trans hx0) hbuf
          hvrB (Nat.mod_lt _ (by decide)) hvmB (by simp) hsane hres)
      · rw [hx15J, hx15, hx8, ofNat_and1 m2 (by omega), hpar]
        exact neg_ofNat_sub_wsub _ 1 hvpB (by decide)
      · rw [hx13J, hx13, hx8, hlsb]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl <;> (dsimp only; decide)

/-! ## Head (`+0x1d8..+0x2c0`) -/

/-- `e2 < 0` branch of `ryu::pretty::format64` (`+0x1d8` → `J1_com` / `J1_gen`). -/
theorem f64s3_neg {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    {wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId)}
    (hcom : Format64Step4CommonOk onExit pl mm wm)
    (hgen : Format64Step4GeneralOk onExit pl mm wm)
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign ab : Bool) (me2 m2 mms : Nat)
    (hal : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 64#64)
    (hhi : F64Hi rb0 rb)
    (hx0 : rb.x0 = buf)
    (hx20 : rb.x20 = BitVec.ofNat 64 sign.toNat)
    (hx8 : rb.x8 = BitVec.ofNat 64 m2)
    (hx12 : rb.x12 = BitVec.ofNat 64 (4 * m2))
    (hx13 : rb.x13 = BitVec.ofNat 64 mms)
    (hw10 : rb.x10 = BitVec.zeroExtend 64 (BitVec.ofInt 32 (-(me2 : Int))))
    (hbuf : F64Buf buf bs sign)
    (hme1 : 1 ≤ me2) (hme2 : me2 ≤ 1076) (hm1 : 1 ≤ m2) (hm2 : m2 < 2 ^ 53) (hs : mms ≤ 1)
    (hab : ab = (m2 % 2 == 0))
    (hsane : (d2dStep3Neg me2 m2 mms ab).Sane)
    (hres : F64ResultOk (d2dStep3Neg me2 m2 mms ab) ab) :
    Reaches onExit (pl.atomAddr format64AtomId + 0x1d8#64)
      (Format64Ctx onExit pl mm wm ∗ regsOwn rb ∗ f64Frame rb0 ∗ ptsTo buf .full bs)
      (f64ExitPost rb0 buf (ryuLayout64 sign (d2dStep4 (d2dStep3Neg me2 m2 mms ab) ab).1
        (d2dStep4 (d2dStep3Neg me2 m2 mms ab) ab).2)) := by
  obtain ⟨hiB, hj1, hj2, hqB⟩ := neg_bounds me2 hme1 hme2
  obtain ⟨hlo, hhiT⟩ := pow5Split_lt (negI me2) hiB
  sep_apply (ctx_expose_pow5 (negI me2) hiB)
  norm_regs
  sym_steps to 0x220
  set_option atomsep.symexec.lintX30 false in
  sym_generalize_regs rbLoad keeping [sp, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15,
    x0, x20, x8, x12, x13, x15, x18, x3, x9, x10, x14]
    as [hsp1, hx25_1, hx26_1, hx27_1, hx28_1, hv8_1, hv9_1, hv10_1, hv11_1, hv12_1, hv13_1, hv14_1,
        hv15_1, hx0_1, hx20_1, hx8_1, hx12_1, hx13_1, hx15_1, hx18_1, hx3_1, hx9_1, hx10_1, hx14_1]
  have htr10 : BitVec.truncate 32 rb.x10 = BitVec.ofInt 32 (-(me2 : Int)) := by
    rw [hw10]; apply BitVec.eq_of_toNat_eq; simp
  have hq_raw :
      BitVec.truncate 32
          (BitVec.zeroExtend 64
              (BitVec.truncate 32 0#64 +
                BitVec.ofInt 32 (-(me2 : Int)) *
                  BitVec.truncate 32
                    (BitVec.zeroExtend 64 (BitVec.truncate 32 53509#64) &&&
                        18446744069414649855#64 |||
                      4294180864#64)) >>>
            20) -
        BitVec.truncate 32
          (if (BitVec.ofInt 32 (-(me2 : Int)) + BitVec.truncate 32 1#64 == 0#32) = true then
              BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
            else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64) =
        BitVec.ofNat 32 (f64s3NegQ me2) := by
    have hq := neg_q_bv me2 hme1 hme2
    by_cases hc : (BitVec.ofInt 32 (-(me2 : Int)) + 1#32 == 0#32) = true
    · simpa [hc] using hq
    · simpa [hc] using hq
  have hx14_eq : rbLoad.x14 = BitVec.zeroExtend 64 (BitVec.ofNat 32 (f64s3NegQ me2)) := by
    rw [hx14_1, htr10, hq_raw]
  have hx9_eq : rbLoad.x9 = BitVec.zeroExtend 64
      (BitVec.ofNat 32 (f64s3NegQ me2) + BitVec.ofInt 32 (-(me2 : Int))) := by
    rw [hx9_1, htr10, hq_raw]
  have hx10_eq : rbLoad.x10 = pl.atomAddr pow5SplitAtomId + BitVec.ofNat 64 (16 * negI me2) := by
    rw [hx10_1, htr10, hq_raw]
    have hneg : BitVec.truncate 32 0#64 -
        (BitVec.ofNat 32 (f64s3NegQ me2) + BitVec.ofInt 32 (-(me2 : Int))) =
        BitVec.ofNat 32 (negI me2) := neg_i_bv me2 hme1 hme2
    rw [hneg, neg_addr me2 hme1 hme2]
  have hx3_eq : rbLoad.x3 = BitVec.zeroExtend 64
      ((BitVec.ofNat 32 (f64s3NegQ me2) + BitVec.ofInt 32 (-(me2 : Int))) * 65891505#32) := by
    rw [hx3_1, htr10, hq_raw]
    have h0 : BitVec.truncate 32 0#64 = 0#32 := rfl
    have hc : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 27825#64) &&&
        18446744069414649855#64 ||| 65863680#64) = 65891505#32 := by decide
    rw [h0, hc, BitVec.zero_add]
  have hx15_eq : rbLoad.x15 = BitVec.ofNat 64 (4 * m2) ||| 2#64 := by rw [hx15_1, hx12]
  have hx18_eq : rbLoad.x18 = BitVec.ofNat 64 (4 * m2) + BitVec.signExtend 64
      (BitVec.truncate 32 (~~~BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 mms)))) := by
    rw [hx18_1, hx12, hx13]
    have h0 : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 := rfl
    rw [h0, BitVec.zero_or]
  rw [← hx10_eq] at *
  norm_regs
  sym_steps to 0x2c0
  set_option atomsep.symexec.lintX30 false in
  sym_generalize_regs rbMid keeping [sp, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15,
    x0, x20, x8, x9, x10, x11, x12, x13, x14, x15]
    as [hsp2, hx25_2, hx26_2, hx27_2, hx28_2, hv8_2, hv9_2, hv10_2, hv11_2, hv12_2, hv13_2, hv14_2,
        hv15_2, hx0_2, hx20_2, hx8_2, hx9_2, hx10_2, hx11_2, hx12_2, hx13_2, hx14_2, hx15_2]
  have hhi2 : F64Hi rb0 rbMid :=
    ⟨hx25_2.trans (hx25_1.trans hhi.1), hx26_2.trans (hx26_1.trans hhi.2.1),
     hx27_2.trans (hx27_1.trans hhi.2.2.1), hx28_2.trans (hx28_1.trans hhi.2.2.2.1),
     by rw [hv8_2, hv8_1]; exact hhi.2.2.2.2.1, by rw [hv9_2, hv9_1]; exact hhi.2.2.2.2.2.1,
     by rw [hv10_2, hv10_1]; exact hhi.2.2.2.2.2.2.1, by rw [hv11_2, hv11_1]; exact hhi.2.2.2.2.2.2.2.1,
     by rw [hv12_2, hv12_1]; exact hhi.2.2.2.2.2.2.2.2.1, by rw [hv13_2, hv13_1]; exact hhi.2.2.2.2.2.2.2.2.2.1,
     by rw [hv14_2, hv14_1]; exact hhi.2.2.2.2.2.2.2.2.2.2.1, by rw [hv15_2, hv15_1]; exact hhi.2.2.2.2.2.2.2.2.2.2.2⟩
  have hm60 : m2 < 2 ^ 60 := by omega
  have hjm := neg_j_mod me2 hme1 hme2
  have hjx_eq :
      BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 (f64s3NegQ me2))) -
        BitVec.truncate 32 (BitVec.zeroExtend 64
          ((BitVec.ofNat 32 (f64s3NegQ me2) + BitVec.ofInt 32 (-(me2 : Int))) * 65891505#32)) >>>
          19 + BitVec.truncate 32 124#64 = negJ32 me2 := by
    have htr : ∀ x : BitVec 32, BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by
      intro x; apply BitVec.eq_of_toNat_eq; simp
    have h124 : BitVec.truncate 32 124#64 = 124#32 := rfl
    rw [htr, htr, h124, negJ32, BitVec.zero_add]
  have hvp := mulShift64_lane_atomSep (BitVec.ofNat 64 (4 * m2) ||| 2#64) (4 * m2 + 2) _ _ _
    (negJ32 me2) (mp_toNat m2 hm60) hlo hhiT hj1 hj2 hjm
  have hvm := mulShift64_lane_atomSep (BitVec.ofNat 64 (4 * m2) + BitVec.signExtend 64
      (BitVec.truncate 32 (~~~BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 mms)))))
    (4 * m2 - 1 - mms) _ _ _ (negJ32 me2) (mm_toNat m2 mms hm60 hm1 hs) hlo hhiT hj1 hj2 hjm
  have hvr := mulShift64_lane_atomSep (BitVec.ofNat 64 (4 * m2)) (4 * m2) _ _ _
    (negJ32 me2) (by rw [BitVec.toNat_ofNat]; omega) hlo hhiT hj1 hj2 hjm
  refine Reaches.mono_pre (by sep_perm)
    (f64s3_negTail hcom hgen rb0 rbMid buf bs sign ab me2 m2 mms hal
      (hsp2.trans (hsp1.trans hsp)) hhi2 (hx0_2.trans (hx0_1.trans hx0))
      (hx20_2.trans (hx20_1.trans hx20)) (hx8_2.trans (hx8_1.trans hx8))
      (by rw [hx9_2, hx9_eq]; exact neg_e10_bv me2 hme1 hme2)
      ?_ ?_ (hx12_2.trans (hx12_1.trans hx12)) (hx13_2.trans (hx13_1.trans hx13))
      (hx14_2.trans hx14_eq) ?_ hbuf hqB hm1 hm2 hs hab hsane hres)
  · rw [hx10_2, hx12_1, hx12, hx14_eq, hx3_eq, hjx_eq]
    exact hvr
  · rw [hx11_2, hx18_eq, hx14_eq, hx3_eq, hjx_eq]
    exact hvm
  · rw [hx15_2, hx15_eq, hx14_eq, hx3_eq, hjx_eq]
    exact hvp

end CaseStudies.Ryu.Proofs.V2

end
