/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import CaseStudies.Ryu.Proofs.V2.Format64.Join
import CaseStudies.Ryu.Proofs.Shared.Format64.PrettyLemmas
import CaseStudies.Ryu.Proofs.V2.Format64.PrettyEpi
import CaseStudies.Ryu.Proofs.V2.Format64.PrettyFixed
import CaseStudies.Ryu.Proofs.V2.Format64.PrettySmall
import CaseStudies.Ryu.Proofs.V2.Format64.PrettySci

/-!
# `ryu::pretty::format64`: Pretty-Printing Stage (`CaseStudies.Ryu.Proofs.Format64.Pretty`)

- **Role:** `Role::Proof` (untrusted).
- **Exports:** `CaseStudies.Ryu.format64_pretty_ok` — proves `Format64PrettyOk` from J2 (`+0x598`)
  through the 16-branch decimal-length cascade (`+0x598..+0x708`), layout dispatch (`Cases 1–4`),
  exponent formatting, and epilogue `ret`.
-/

public section

set_option autoImplicit false

namespace CaseStudies.Ryu.Proofs.V2
open CaseStudies.Ryu

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink CaseStudies.Ryu.Format64Pretty CaseStudies.Ryu.Proofs.V2.Format64Pretty

private theorem f64_j3_of_cases (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId))
    (hpl : Format64Placement pl) :
    Format64PrettyJ3Ok onExit pl mm wm := by
  intro rb0 rb buf bs sign d k hsp0 hsp hhi hx8 hx9 hx21 hx20 hx0 hbuf hd hk1 hk2
  by_cases c4 : (decimalLength d : Int) + k < -4 ∨ 16 < (decimalLength d : Int) + k
  · exact f64pretty_case4 onExit pl mm wm hpl.ven_0x884 rb0 rb buf bs sign d k hsp0 hsp hhi
      hx8 hx9 hx21 hx20 hx0 hbuf hd hk1 hk2 c4
  by_cases c3 : (decimalLength d : Int) + k ≤ 0
  · exact f64pretty_case3 onExit pl mm wm hpl.ven_0x820 rb0 rb buf bs sign d k hsp0 hsp hhi
      hx8 hx9 hx21 hx20 hx0 hbuf hd hk1 hk2 (by omega) c3
  by_cases c1 : 0 ≤ k
  · exact f64pretty_case1 onExit pl mm wm hpl.ven_0x72c rb0 rb buf bs sign d k hsp0 hsp hhi
      hx8 hx9 hx21 hx20 hx0 hbuf hd hk1 hk2 c1 (by omega)
  · exact f64pretty_case2 onExit pl mm wm hpl.ven_0x790 hpl.ven_0x7a4 rb0 rb buf bs sign d k
      hsp0 hsp hhi hx8 hx9 hx21 hx20 hx0 hbuf hd hk1 hk2 (by omega) (by omega) (by omega)

private theorem bv64_lt_pow10 {d m : Nat} {c : BitVec 64} (hd : d < 2 ^ 64)
    (h : decide (BitVec.ofNat 64 d ≤ c) = true) (hc : c.toNat = 10 ^ m - 1) :
    d < 10 ^ m := by
  simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd, decide_eq_true_eq] at h
  have hpow : 1 ≤ 10 ^ m := Nat.one_le_pow m 10 (by omega)
  omega

private theorem bv64_ge_pow10 {d m : Nat} {c : BitVec 64} (hd : d < 2 ^ 64)
    (h : decide (BitVec.ofNat 64 d ≤ c) = false) (hc : c.toNat = 10 ^ m - 1) :
    10 ^ m ≤ d := by
  simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd, decide_eq_false_iff_not] at h
  have hpow : 1 ≤ 10 ^ m := Nat.one_le_pow m 10 (by omega)
  omega

private theorem bv64_lsr_le {d sh c : Nat} (hd : d < 2 ^ 64) (hc : c < 2 ^ 64)
    (h : decide (BitVec.ofNat 64 d >>> sh ≤ BitVec.ofNat 64 c) = true) :
    d < (c + 1) * 2 ^ sh := by
  simp only [BitVec.le_def, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd,
    Nat.mod_eq_of_lt hc, Nat.shiftRight_eq_div_pow, decide_eq_true_eq] at h
  have hpos : 0 < 2 ^ sh := Nat.pow_pos (by omega)
  have hdiv := Nat.div_add_mod d (2 ^ sh)
  have hmod := Nat.mod_lt d hpos
  have hmul : 2 ^ sh * (d / 2 ^ sh) ≤ 2 ^ sh * c := Nat.mul_le_mul_left _ h
  have hmul' : (c + 1) * 2 ^ sh = 2 ^ sh * c + 2 ^ sh := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
  omega

private theorem bv64_lsr_gt {d sh c : Nat} (hd : d < 2 ^ 64) (hc : c < 2 ^ 64)
    (h : decide (BitVec.ofNat 64 d >>> sh ≤ BitVec.ofNat 64 c) = false) :
    (c + 1) * 2 ^ sh ≤ d := by
  simp only [BitVec.le_def, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd,
    Nat.mod_eq_of_lt hc, Nat.shiftRight_eq_div_pow, decide_eq_false_iff_not] at h
  have hpos : 0 < 2 ^ sh := Nat.pow_pos (by omega)
  have hdiv := Nat.div_add_mod d (2 ^ sh)
  have hgt : c + 1 ≤ d / 2 ^ sh := by omega
  have hmul : 2 ^ sh * (c + 1) ≤ 2 ^ sh * (d / 2 ^ sh) := Nat.mul_le_mul_left _ hgt
  have : 2 ^ sh * (c + 1) = (c + 1) * 2 ^ sh := Nat.mul_comm _ _
  omega

/-- J2 (`format64 + 0x598`) → `ret`: decimal-length cascade composed with Cases 1–4. -/
theorem format64_pretty_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId))
    (hpl : Format64Placement pl := by exact {}) :
    Format64PrettyOk onExit pl mm wm := by
  have hj3 := f64_j3_of_cases onExit pl mm wm hpl
  intro rb0 rb buf bs sign d k hsp0 hsp hhi hx8 hx10 hx21 hx20 hx0 hbuf hd hk1 hk2
  obtain ⟨h25, h26, h27, h28, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := hhi
  have hd64 : d < 2 ^ 64 := by omega
  have finishJ3 : ∀ (rbJ : MachineRegs) (n : Nat),
      rbJ.sp = rb0.sp - 64#64 →
      rbJ.x0 = buf → rbJ.x8 = BitVec.ofNat 64 d →
      rbJ.x9 = BitVec.ofNat 64 n →
      rbJ.x20 = BitVec.ofNat 64 sign.toNat →
      rbJ.x21 = (BitVec.ofInt 32 k).setWidth 64 →
      rbJ.x25 = rb.x25 → rbJ.x26 = rb.x26 → rbJ.x27 = rb.x27 → rbJ.x28 = rb.x28 →
      rbJ.simd.v8 = rb.simd.v8 → rbJ.simd.v9 = rb.simd.v9 →
      rbJ.simd.v10 = rb.simd.v10 → rbJ.simd.v11 = rb.simd.v11 →
      rbJ.simd.v12 = rb.simd.v12 → rbJ.simd.v13 = rb.simd.v13 →
      rbJ.simd.v14 = rb.simd.v14 → rbJ.simd.v15 = rb.simd.v15 →
      decimalLength d = n →
      Reaches onExit (pl.atomAddr format64AtomId + f64J3Off)
        (CodeAtomLoaded format64Atom pl ∗ regsOwn rbJ ∗
          RODataAtomLoaded digitTableAtom pl ∗ RODataAtomLoaded pow5SplitAtom pl ∗
          RODataAtomLoaded invPow5SplitAtom pl ∗ mm.Ctx ∗ wm.Ctx ∗
          f64Frame rb0 ∗ ptsTo buf .full bs)
        (f64ExitPost rb0 buf (ryuLayout64 sign d k)) := by
    intro rbJ n hspJ hx0J hx8J hx9J hx20J hx21J h25J h26J h27J h28J
      hv8J hv9J hv10J hv11J hv12J hv13J hv14J hv15J hdn
    refine Reaches.mono_pre (by dsimp only [Format64Ctx]; sep_perm)
      (hj3 rb0 rbJ buf bs sign d k hsp0 hspJ
        ⟨by rw [h25J, h25], by rw [h26J, h26], by rw [h27J, h27], by rw [h28J, h28],
         by rw [hv8J, hv8], by rw [hv9J, hv9], by rw [hv10J, hv10], by rw [hv11J, hv11],
         by rw [hv12J, hv12], by rw [hv13J, hv13], by rw [hv14J, hv14], by rw [hv15J, hv15]⟩
        hx8J (by rw [hx9J, hdn]) hx21J hx20J hx0J hbuf hd hk1 hk2)
  dsimp only [Format64Ctx]
  norm_regs
  rw [hx8, hx10, hx21, hx20, hx0, hsp]
  -- 16: `cmp x8, 10^16-1`
  sym_steps; sym_branch hbr16; rotate_left
  · have hlo : 10 ^ 16 ≤ d := bv64_ge_pow10 (m := 16) hd64 hbr16 (by decide)
    sym_steps to 0x708
    set_option atomsep.symexec.lintX30 false in
    sym_generalize_regs rbJ keeping [sp, x0, x8, x9, x20, x21, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      as [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, b0, b1, b2, b3, b4, b5, b6, b7]
    exact finishJ3 rbJ 17 a0 a1 a2 (by rw [a3]; decide) a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 (decimalLength_eq_of hlo (by omega))
  have h16 : d < 10 ^ 16 := bv64_lt_pow10 (m := 16) hd64 hbr16 (by decide)
  -- 15: `cmp x8, 10^15-1`
  sym_steps; sym_branch hbr15; rotate_left
  · have hlo : 10 ^ 15 ≤ d := bv64_ge_pow10 (m := 15) hd64 hbr15 (by decide)
    sym_steps to 0x708
    set_option atomsep.symexec.lintX30 false in
    sym_generalize_regs rbJ keeping [sp, x0, x8, x9, x20, x21, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      as [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, b0, b1, b2, b3, b4, b5, b6, b7]
    exact finishJ3 rbJ 16 a0 a1 a2 (by rw [a3]; decide) a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 (decimalLength_eq_of hlo (by omega))
  have h15 : d < 10 ^ 15 := bv64_lt_pow10 (m := 15) hd64 hbr15 (by decide)
  -- 14: `cmp x8, 10^14-1`
  sym_steps; sym_branch hbr14; rotate_left
  · have hlo : 10 ^ 14 ≤ d := bv64_ge_pow10 (m := 14) hd64 hbr14 (by decide)
    sym_steps to 0x708
    set_option atomsep.symexec.lintX30 false in
    sym_generalize_regs rbJ keeping [sp, x0, x8, x9, x20, x21, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      as [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, b0, b1, b2, b3, b4, b5, b6, b7]
    exact finishJ3 rbJ 15 a0 a1 a2 (by rw [a3]; decide) a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 (decimalLength_eq_of hlo (by omega))
  have h14 : d < 10 ^ 14 := bv64_lt_pow10 (m := 14) hd64 hbr14 (by decide)
  -- 13: `cmp x8, 10^13-1`
  sym_steps; sym_branch hbr13; rotate_left
  · have hlo : 10 ^ 13 ≤ d := bv64_ge_pow10 (m := 13) hd64 hbr13 (by decide)
    sym_steps to 0x708
    set_option atomsep.symexec.lintX30 false in
    sym_generalize_regs rbJ keeping [sp, x0, x8, x9, x20, x21, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      as [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, b0, b1, b2, b3, b4, b5, b6, b7]
    exact finishJ3 rbJ 14 a0 a1 a2 (by rw [a3]; decide) a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 (decimalLength_eq_of hlo (by omega))
  have h13 : d < 10 ^ 13 := bv64_lt_pow10 (m := 13) hd64 hbr13 (by decide)
  -- 12: `cmp x8, 10^12-1`
  sym_steps; sym_branch hbr12; rotate_left
  · have hlo : 10 ^ 12 ≤ d := bv64_ge_pow10 (m := 12) hd64 hbr12 (by decide)
    sym_steps to 0x708
    set_option atomsep.symexec.lintX30 false in
    sym_generalize_regs rbJ keeping [sp, x0, x8, x9, x20, x21, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      as [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, b0, b1, b2, b3, b4, b5, b6, b7]
    exact finishJ3 rbJ 13 a0 a1 a2 (by rw [a3]; decide) a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 (decimalLength_eq_of hlo (by omega))
  have h12 : d < 10 ^ 12 := bv64_lt_pow10 (m := 12) hd64 hbr12 (by decide)
  -- 11: `cmp x8, 10^11-1`
  sym_steps; sym_branch hbr11; rotate_left
  · have hlo : 10 ^ 11 ≤ d := bv64_ge_pow10 (m := 11) hd64 hbr11 (by decide)
    sym_steps to 0x708
    set_option atomsep.symexec.lintX30 false in
    sym_generalize_regs rbJ keeping [sp, x0, x8, x9, x20, x21, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      as [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, b0, b1, b2, b3, b4, b5, b6, b7]
    exact finishJ3 rbJ 12 a0 a1 a2 (by rw [a3]; decide) a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 (decimalLength_eq_of hlo (by omega))
  have h11 : d < 10 ^ 11 := bv64_lt_pow10 (m := 11) hd64 hbr11 (by decide)
  -- 10: `cmp x8, 10^10-1`
  sym_steps; sym_branch hbr10; rotate_left
  · have hlo : 10 ^ 10 ≤ d := bv64_ge_pow10 (m := 10) hd64 hbr10 (by decide)
    sym_steps to 0x708
    set_option atomsep.symexec.lintX30 false in
    sym_generalize_regs rbJ keeping [sp, x0, x8, x9, x20, x21, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      as [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, b0, b1, b2, b3, b4, b5, b6, b7]
    exact finishJ3 rbJ 11 a0 a1 a2 (by rw [a3]; decide) a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 (decimalLength_eq_of hlo (by omega))
  have h10 : d < 10 ^ 10 := bv64_lt_pow10 (m := 10) hd64 hbr10 (by decide)
  -- 9: `cmp x8, 10^9-1`
  sym_steps; sym_branch hbr9; rotate_left
  · have hlo : 10 ^ 9 ≤ d := bv64_ge_pow10 (m := 9) hd64 hbr9 (by decide)
    sym_steps to 0x708
    set_option atomsep.symexec.lintX30 false in
    sym_generalize_regs rbJ keeping [sp, x0, x8, x9, x20, x21, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      as [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, b0, b1, b2, b3, b4, b5, b6, b7]
    exact finishJ3 rbJ 10 a0 a1 a2 (by rw [a3]; decide) a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 (decimalLength_eq_of hlo (by omega))
  have h9 : d < 10 ^ 9 := bv64_lt_pow10 (m := 9) hd64 hbr9 (by decide)
  -- 8: `cmp x8, 10^8-1`
  sym_steps; sym_branch hbr8; rotate_left
  · have hlo : 10 ^ 8 ≤ d := bv64_ge_pow10 (m := 8) hd64 hbr8 (by decide)
    sym_steps to 0x708
    set_option atomsep.symexec.lintX30 false in
    sym_generalize_regs rbJ keeping [sp, x0, x8, x9, x20, x21, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      as [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, b0, b1, b2, b3, b4, b5, b6, b7]
    exact finishJ3 rbJ 9 a0 a1 a2 (by rw [a3]; decide) a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 (decimalLength_eq_of hlo (by omega))
  have h8 : d < 10 ^ 8 := bv64_lt_pow10 (m := 8) hd64 hbr8 (by decide)
  -- 7: `cmp x8, 10^7-1`
  sym_steps; sym_branch hbr7; rotate_left
  · have hlo : 10 ^ 7 ≤ d := bv64_ge_pow10 (m := 7) hd64 hbr7 (by decide)
    sym_steps to 0x708
    set_option atomsep.symexec.lintX30 false in
    sym_generalize_regs rbJ keeping [sp, x0, x8, x9, x20, x21, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      as [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, b0, b1, b2, b3, b4, b5, b6, b7]
    exact finishJ3 rbJ 8 a0 a1 a2 (by rw [a3]; decide) a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 (decimalLength_eq_of hlo (by omega))
  have h7 : d < 10 ^ 7 := bv64_lt_pow10 (m := 7) hd64 hbr7 (by decide)
  -- 6: `cmp x8, 10^6-1`
  sym_steps; sym_branch hbr6; rotate_left
  · have hlo : 10 ^ 6 ≤ d := bv64_ge_pow10 (m := 6) hd64 hbr6 (by decide)
    sym_steps to 0x708
    set_option atomsep.symexec.lintX30 false in
    sym_generalize_regs rbJ keeping [sp, x0, x8, x9, x20, x21, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      as [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, b0, b1, b2, b3, b4, b5, b6, b7]
    exact finishJ3 rbJ 7 a0 a1 a2 (by rw [a3]; decide) a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 (decimalLength_eq_of hlo (by omega))
  have h6 : d < 10 ^ 6 := bv64_lt_pow10 (m := 6) hd64 hbr6 (by decide)
  -- 5: `lsr x9, x8, #5; cmp x9, #3124; b.ls #12` (`3125 * 32 = 10^5`)
  sym_steps; sym_branch hbr5; rotate_left
  · have hlo : 10 ^ 5 ≤ d := by have := bv64_lsr_gt (sh := 5) (c := 3124) hd64 (by omega) hbr5; omega
    sym_steps to 0x708
    set_option atomsep.symexec.lintX30 false in
    sym_generalize_regs rbJ keeping [sp, x0, x8, x9, x20, x21, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      as [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, b0, b1, b2, b3, b4, b5, b6, b7]
    exact finishJ3 rbJ 6 a0 a1 a2 (by rw [a3]; decide) a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 (decimalLength_eq_of hlo (by omega))
  have h5 : d < 10 ^ 5 := by have := bv64_lsr_le (sh := 5) (c := 3124) hd64 (by omega) hbr5; omega
  -- 4: `lsr x9, x8, #4; cmp x9, #624; b.ls #12` (`625 * 16 = 10^4`)
  sym_steps; sym_branch hbr4; rotate_left
  · have hlo : 10 ^ 4 ≤ d := by have := bv64_lsr_gt (sh := 4) (c := 624) hd64 (by omega) hbr4; omega
    sym_steps to 0x708
    set_option atomsep.symexec.lintX30 false in
    sym_generalize_regs rbJ keeping [sp, x0, x8, x9, x20, x21, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      as [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, b0, b1, b2, b3, b4, b5, b6, b7]
    exact finishJ3 rbJ 5 a0 a1 a2 (by rw [a3]; decide) a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 (decimalLength_eq_of hlo (by omega))
  have h4 : d < 10 ^ 4 := by have := bv64_lsr_le (sh := 4) (c := 624) hd64 (by omega) hbr4; omega
  -- 3: `cmp x8, #999`
  sym_steps; sym_branch hbr3; rotate_left
  · have hlo : 10 ^ 3 ≤ d := bv64_ge_pow10 (m := 3) hd64 hbr3 (by decide)
    sym_steps to 0x708
    set_option atomsep.symexec.lintX30 false in
    sym_generalize_regs rbJ keeping [sp, x0, x8, x9, x20, x21, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      as [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, b0, b1, b2, b3, b4, b5, b6, b7]
    exact finishJ3 rbJ 4 a0 a1 a2 (by rw [a3]; decide) a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 (decimalLength_eq_of hlo (by omega))
  have h3 : d < 10 ^ 3 := bv64_lt_pow10 (m := 3) hd64 hbr3 (by decide)
  -- 2: `cmp x8, #99`
  sym_steps; sym_branch hbr2; rotate_left
  · have hlo : 10 ^ 2 ≤ d := bv64_ge_pow10 (m := 2) hd64 hbr2 (by decide)
    sym_steps to 0x708
    set_option atomsep.symexec.lintX30 false in
    sym_generalize_regs rbJ keeping [sp, x0, x8, x9, x20, x21, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      as [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, b0, b1, b2, b3, b4, b5, b6, b7]
    exact finishJ3 rbJ 3 a0 a1 a2 (by rw [a3]; decide) a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 (decimalLength_eq_of hlo (by omega))
  have h2 : d < 10 ^ 2 := bv64_lt_pow10 (m := 2) hd64 hbr2 (by decide)
  -- 1/2: `cmp x8, #9; mov w9, #1; cinc w9, w9, hi` → `0x708`
  sym_steps to 0x708
  by_cases h1 : d < 10
  · have hle9 : decide (BitVec.ofNat 64 d ≤ 9#64) = true := by
      simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd64,
        decide_eq_true_eq]; omega
    rw [hle9]
    set_option atomsep.symexec.lintX30 false in
    sym_generalize_regs rbJ keeping [sp, x0, x8, x9, x20, x21, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      as [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, b0, b1, b2, b3, b4, b5, b6, b7]
    exact finishJ3 rbJ 1 a0 a1 a2 (by rw [a3]; decide) a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 (decimalLength_lt h1)
  · have hle9 : decide (BitVec.ofNat 64 d ≤ 9#64) = false := by
      simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd64,
        decide_eq_false_iff_not]; omega
    rw [hle9]
    set_option atomsep.symexec.lintX30 false in
    sym_generalize_regs rbJ keeping [sp, x0, x8, x9, x20, x21, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      as [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, b0, b1, b2, b3, b4, b5, b6, b7]
    exact finishJ3 rbJ 2 a0 a1 a2 (by rw [a3]; decide) a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 (decimalLength_eq_of (j := 1) (by omega) (by omega))

end CaseStudies.Ryu.Proofs.V2

end
