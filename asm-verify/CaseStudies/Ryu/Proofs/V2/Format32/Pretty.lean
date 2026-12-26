/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import CaseStudies.Ryu.Proofs.V2.Format32.Join
import CaseStudies.Ryu.Proofs.Shared.Format32.PrettyLemmas
import CaseStudies.Ryu.Proofs.V2.Format32.PrettyWm
import CaseStudies.Ryu.Proofs.V2.Format32.PrettyBr1
import CaseStudies.Ryu.Proofs.V2.Format32.PrettyBr2
import CaseStudies.Ryu.Proofs.V2.Format32.PrettyBr3
import CaseStudies.Ryu.Proofs.V2.Format32.PrettyBr45

/-!
# `ryu::pretty::format32` Output Stage Dispatch (`CaseStudies.Ryu.Proofs.Format32.Pretty`)

- **Role:** `Role::Proof` (untrusted).
- **Key Exports** (namespace `CaseStudies.Ryu`):
  - `format32_pretty_ok`: proves `Format32PrettyOk` from J2 (`format32 + 0x65c`) through layout
    dispatch (`+0x65c`, `+0x730`, `+0x800`, `+0x944`) and Branches 1–5 to function return.
-/

public section

set_option autoImplicit false

namespace CaseStudies.Ryu.Proofs.V2.Format32Pretty
open CaseStudies.Ryu CaseStudies.Ryu.Format32Pretty CaseStudies.Ryu.Proofs.V2

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

private theorem sxtw_ofInt32 {k : Int} (hk1 : -2 ^ 31 ≤ k) (hk2 : k < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 k) = BitVec.ofInt 64 k := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  have h1 : Int.bmod k (2 ^ 32) = k := by rw [Int.bmod_def]; omega
  have h2 : Int.bmod k (2 ^ 64) = k := by rw [Int.bmod_def]; omega
  rw [h1, h2]
  simp [Int.bmod_def]; omega

private theorem ofNat_add_ofInt64 (n : Nat) (k : Int) :
    BitVec.ofNat 64 n + BitVec.ofInt 64 k = BitVec.ofInt 64 ((n : Int) + k) := by
  rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_add]

private theorem ofInt_sub_one64' (v : Int) :
    BitVec.ofInt 64 v - 1#64 = BitVec.ofInt 64 (v - 1) := by
  rw [show v - 1 = v + (-1) by omega, BitVec.ofInt_add, BitVec.sub_eq_add_neg]; rfl

private theorem ofInt_add_nat64 (v : Int) (c : Nat) :
    BitVec.ofInt 64 v + BitVec.ofNat 64 c = BitVec.ofInt 64 (v + c) := by
  rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_add]

private theorem ofInt_nonneg64 (v : Int) (h : 0 ≤ v) :
    BitVec.ofInt 64 v = BitVec.ofNat 64 v.toNat := by
  have e := BitVec.ofInt_natCast 64 v.toNat
  rw [Int.toNat_of_nonneg h] at e
  exact e

private theorem getLsbD31_ofInt32 {k : Int} (hk1 : -2 ^ 31 ≤ k) (hk2 : k < 2 ^ 31) :
    (BitVec.ofInt 32 k).getLsbD 31 = decide (k < 0) := by
  have hmsb : (BitVec.ofInt 32 k).getLsbD 31 = (BitVec.ofInt 32 k).msb := by
    rw [BitVec.msb_eq_getLsbD_last]
  rw [hmsb, BitVec.msb_eq_toInt, BitVec.toInt_ofInt]
  have h1 : Int.bmod k (2 ^ 32) = k := by rw [Int.bmod_def]; omega
  rw [h1]

private theorem sle_14_ofInt64 {v : Int} (hv1 : -2 ^ 32 < v) (hv2 : v < 2 ^ 32) :
    (14#64 : BitVec 64).sle (BitVec.ofInt 64 v) = decide (14 ≤ v) := by
  simp only [BitVec.sle, BitVec.toInt_ofInt]
  have h1 : (14#64 : BitVec 64).toInt = 14 := rfl
  have h2 : Int.bmod v (2 ^ 64) = v := by rw [Int.bmod_def]; omega
  rw [h1, h2]

private theorem ule_ofInt64 (c : Nat) (v : Int) (hc : c < 2 ^ 32)
    (hv1 : -2 ^ 32 < v) (hv2 : v < 2 ^ 32) :
    decide (BitVec.ofNat 64 c ≤ BitVec.ofInt 64 v) = decide (v < 0 ∨ (c : Int) ≤ v) := by
  simp only [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  have hcmod : c % 2 ^ 64 = c := Nat.mod_eq_of_lt (by omega)
  rw [hcmod]
  by_cases h : 0 ≤ v
  · have hmod : (v % ((2 ^ 64 : Nat) : Int)).toNat = v.toNat := by omega
    rw [hmod]; simp only [decide_eq_decide]; omega
  · have hmod : (v % ((2 ^ 64 : Nat) : Int)).toNat = (2 ^ 64 + v).toNat := by omega
    rw [hmod]; simp only [decide_eq_decide]; omega

/-- Dispatch from `+0x730` (`x19 = n + k`, outside layout 1) to layouts 2–5. -/
private theorem disp_730 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (hven : pl.veneerAt format32AtomId 0x924 = none)
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (d : Nat) (k : Int)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 48#64)
    (hhi : F32Hi rb0 rb)
    (hbuf : F32Buf buf bs sign)
    (hd1 : 1 ≤ d) (hd2 : d < 10 ^ 9) (hk1 : -45 ≤ k) (hk2 : k ≤ 38)
    (hnot1 : ¬(0 ≤ k ∧ (decimalLength d : Int) + k ≤ 13))
    (hmax : (ryuLayout32 sign d k).length ≤ ryuMaxF32Len)
    (hx0 : rb.x0 = buf)
    (hx8 : rb.x8 = BitVec.ofNat 64 sign.toNat)
    (hx10 : rb.x10 = 99999999#64)
    (hx11 : rb.x11 = BitVec.ofNat 64 d)
    (hx12 : rb.x12 = BitVec.ofNat 64 (decimalLength d))
    (hx19 : rb.x19 = BitVec.ofInt 64 ((decimalLength d : Int) + k)) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x730#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bs)
      (f32ExitPost rb0 buf (ryuLayout32 sign d k)) := by
  have hdl := dl_pos d
  have hdl9 := dl_le9 hd2
  norm_regs
  rw [hsp, hx0, hx8, hx10, hx11, hx12, hx19]
  sym_steps! to 0x738
  sym_branch hbr2
  · -- b.hs taken: `13 ≤ kk - 1` (unsigned), i.e. `kk ≤ 0 ∨ 14 ≤ kk` -> `+0x800`
    have hout2 : (decimalLength d : Int) + k ≤ 0 ∨ 14 ≤ (decimalLength d : Int) + k := by
      rw [ofInt_sub_one64', show (13#64 : BitVec 64) = BitVec.ofNat 64 13 from rfl,
        ule_ofInt64 13 _ (by omega) (by omega) (by omega)] at hbr2
      simp at hbr2; omega
    sym_steps! to 0x808
    sym_branch hbr3
    · -- b.hs taken: `6 ≤ kk + 5` (unsigned), i.e. `kk < -5 ∨ 1 ≤ kk` -> `+0x944` (Br4/Br5)
      have hout : (decimalLength d : Int) + k < -5 ∨ 13 < (decimalLength d : Int) + k := by
        rw [show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, ofInt_add_nat64,
          show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl,
          ule_ofInt64 6 _ (by omega) (by omega) (by omega)] at hbr3
        simp at hbr3; omega
      sym_steps! to 0x948
      sym_branch hbr4
      · -- b.ne taken: `decimalLength d ≠ 1` -> `+0xa0c` (`f32_branch5`)
        have hdl_ne1 : decimalLength d ≠ 1 := by
          intro h; rw [h] at hbr4; revert hbr4; decide
        have hd10 : 10 ≤ d := by
          by_cases hlt : d < 10
          · exact False.elim (hdl_ne1 (dl_lt10 hlt))
          · omega
        sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x10, x11, x12, x19, x22, x23, x24,
          x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
        exact f32_branch5 onExit pl mm rb0 rb1 buf bs sign d k hsp0 (by assumption)
          (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption))
          hbuf hd10 hd2 hk1 hk2 hout hmax (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption)
      · -- b.ne not taken: `decimalLength d = 1` -> `+0x94c` (`f32_branch4`)
        have hdl1 : decimalLength d = 1 := by
          have hcases : decimalLength d = 1 ∨ decimalLength d = 2 ∨ decimalLength d = 3 ∨
              decimalLength d = 4 ∨ decimalLength d = 5 ∨ decimalLength d = 6 ∨
              decimalLength d = 7 ∨ decimalLength d = 8 ∨ decimalLength d = 9 := by omega
          rcases hcases with h | h | h | h | h | h | h | h | h
          · exact h
          all_goals (rw [h] at hbr4; exfalso; revert hbr4; decide)
        have hd10 : d < 10 := by
          have hb := (dl_bounds d hd1).2
          rw [hdl1] at hb; simpa using hb
        sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x11, x19, x22, x23, x24,
          x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
        exact f32_branch4 onExit pl mm rb0 rb1 buf bs sign d k hsp0 (by assumption)
          (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption))
          hbuf hd1 hd10 hk1 hk2 hout hmax (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption)
    · -- b.hs not taken: `-5 ≤ kk ≤ 0` -> `+0x80c` (`f32_branch3`)
      have hbr3_in : -5 ≤ (decimalLength d : Int) + k ∧ (decimalLength d : Int) + k ≤ 0 := by
        rw [show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, ofInt_add_nat64,
          show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl,
          ule_ofInt64 6 _ (by omega) (by omega) (by omega)] at hbr3
        simp at hbr3; omega
      sym_generalize_regs rb1 keeping [sp, x0, x8, x10, x11, x12, x19, x22, x23, x24,
        x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      exact f32_branch3 onExit pl mm rb0 rb1 buf bs sign d k hsp0 (by assumption)
        (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption))
        hbuf hd1 hd2 hbr3_in.1 hbr3_in.2 hmax (by assumption) (by assumption) (by assumption)
        (by assumption) (by assumption) (by assumption)
  · -- b.hs not taken: `0 < kk ≤ 13` (and `k < 0` since `hnot1`) -> `+0x73c` (`f32_branch2`)
    have hin2 : 0 < (decimalLength d : Int) + k ∧ (decimalLength d : Int) + k ≤ 13 := by
      rw [ofInt_sub_one64', show (13#64 : BitVec 64) = BitVec.ofNat 64 13 from rfl,
        ule_ofInt64 13 _ (by omega) (by omega) (by omega)] at hbr2
      simp at hbr2; omega
    sym_generalize_regs rb1 keeping [sp, x0, x8, x10, x11, x12, x19, x22, x23, x24,
      x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
    exact f32_branch2 onExit pl mm hven rb0 rb1 buf bs sign d k hsp0 (by assumption)
      (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
        (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
        (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
        (by assumption))
      hbuf hd1 hd2 (by omega) hin2.1 hin2.2 hmax (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption)
      (by rw [‹rb1.x19 = _›, ofInt_nonneg64 _ (by omega)])

theorem format32_pretty_core (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (hpl : Format32Placement pl := by exact {}) :
    Format32PrettyOk onExit pl mm := by
  intro rb0 rb buf bs sign d k hsp0 hj2 hd1 hd2 hk1 hk2 hmax hbuf
  obtain ⟨hsp, hx0, hx8, hx9, hx10, hx11, hx12, hhi⟩ := hj2
  have hdl := dl_pos d
  have hdl9 := dl_le9 hd2
  have hx8' : rb.x8 = BitVec.ofNat 64 sign.toNat := by
    rw [hx8]; cases sign <;> rfl
  have hx12_z : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (decimalLength d))) =
      BitVec.ofNat 64 (decimalLength d) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hx9_trunc : BitVec.truncate 32 rb.x9 = BitVec.ofInt 32 k := hx9
  have hbit31 : rb.x9.getLsbD 31 = decide (k < 0) := by
    have h1 : rb.x9.getLsbD 31 = (BitVec.truncate 32 rb.x9).getLsbD 31 := by
      simp [BitVec.truncate]
    rw [h1, hx9_trunc, getLsbD31_ofInt32 (by omega) (by omega)]
  have hx19_val : BitVec.ofNat 64 (decimalLength d) +
      BitVec.signExtend 64 (BitVec.truncate 32 rb.x9) =
      BitVec.ofInt 64 ((decimalLength d : Int) + k) := by
    rw [hx9_trunc, sxtw_ofInt32 (by omega) (by omega), ofNat_add_ofInt64]
  norm_regs
  rw [hsp, hx0, hx8', hx10, hx11, hx12]
  sym_steps! to 0x664
  sym_branch hbr_neg
  · -- tbnz w9, #31 taken: k < 0 -> `+0x730`
    have hk_neg : k < 0 := by simp at hbr_neg; omega
    sym_generalize_regs rb1 keeping [sp, x0, x8, x10, x11, x12, x19, x22, x23, x24,
      x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
    exact disp_730 onExit pl mm hpl.ven_0x924 rb0 rb1 buf bs sign d k hsp0 (by assumption)
      (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
        (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
        (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
        (by assumption))
      hbuf hd1 hd2 hk1 hk2 (by omega) hmax (by assumption) (by assumption) (by assumption)
      (by assumption)
      (by rw [‹rb1.x12 = _›, wm_orr_wzr (by omega), hx12_z])
      (by rw [‹rb1.x19 = _›, wm_orr_wzr (by omega), hx12_z]; exact hx19_val)
  · -- tbnz not taken: 0 ≤ k -> `0x668: cmp x19, #14; b.ge 0x730`
    have hk_nonneg : 0 ≤ k := by simp at hbr_neg; omega
    sym_steps! to 0x66c
    sym_branch hbr_ge14
    · -- b.ge taken: 14 ≤ kk -> `+0x730`
      have hge14 : 14 ≤ (decimalLength d : Int) + k := by
        rw [wm_orr_wzr (by omega), hx12_z, hx19_val, sle_14_ofInt64 (by omega) (by omega)] at hbr_ge14
        simp at hbr_ge14; omega
      sym_generalize_regs rb1 keeping [sp, x0, x8, x10, x11, x12, x19, x22, x23, x24,
        x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      exact disp_730 onExit pl mm hpl.ven_0x924 rb0 rb1 buf bs sign d k hsp0 (by assumption)
        (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption))
        hbuf hd1 hd2 hk1 hk2 (by omega) hmax (by assumption) (by assumption) (by assumption)
        (by assumption)
        (by rw [‹rb1.x12 = _›, wm_orr_wzr (by omega), hx12_z])
        (by rw [‹rb1.x19 = _›, wm_orr_wzr (by omega), hx12_z]; exact hx19_val)
    · -- b.ge not taken: 0 ≤ k ∧ kk ≤ 13 -> `+0x670` (`f32_branch1`)
      have hle13 : (decimalLength d : Int) + k ≤ 13 := by
        rw [wm_orr_wzr (by omega), hx12_z, hx19_val, sle_14_ofInt64 (by omega) (by omega)] at hbr_ge14
        simp at hbr_ge14; omega
      sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x10, x11, x12, x19, x22, x23, x24,
        x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      exact f32_branch1 onExit pl mm rb0 rb1 buf bs sign d k hsp0 (by assumption)
        (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption))
        hbuf hd1 hd2 hk_nonneg hle13 hmax (by assumption) (by assumption)
        (by rw [‹rb1.x9 = _›, hx9_trunc]; have e := BitVec.ofInt_natCast 32 k.toNat; rw [Int.toNat_of_nonneg hk_nonneg] at e; exact e)
        (by assumption) (by assumption)
        (by rw [‹rb1.x12 = _›, wm_orr_wzr (by omega), hx12_z])
        (by rw [‹rb1.x19 = _›, wm_orr_wzr (by omega), hx12_z, hx19_val, ofInt_nonneg64 _ (by omega)]; congr 1; omega)

end CaseStudies.Ryu.Proofs.V2.Format32Pretty

namespace CaseStudies.Ryu.Proofs.V2
open CaseStudies.Ryu

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-- J2 (`format32 + 0x65c`) → `ret`: complete pretty-printing proof covering Branches 1–5,
    all four inlined `write_mantissa` copies, `memmove` at `+0x924`, exponent formatting, and
    epilogue return. -/
theorem format32_pretty_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (hpl : Format32Placement pl := by exact {}) :
    Format32PrettyOk onExit pl mm :=
  Format32Pretty.format32_pretty_core onExit pl mm hpl

end CaseStudies.Ryu.Proofs.V2

end
