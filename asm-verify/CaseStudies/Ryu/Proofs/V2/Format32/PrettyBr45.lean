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
import CaseStudies.Ryu.Proofs.V2.Format32.PrettyEpi
import CaseStudies.Ryu.Proofs.V2.Format32.PrettyWm

/-!
# `ryu::pretty::format32` Output Stage: Branches 4 & 5 (`CaseStudies.Ryu.Proofs.Format32.PrettyBr45`)

- **Role:** `Role::Proof` (untrusted).
- **Key Exports** (namespace `CaseStudies.Ryu.Format32Pretty`):
  - `f32_branch4`: Layout 4a (`decimalLength d = 1`, scientific notation `d e exp`) from `+0x94c`.
  - `f32_branch5`: Layout 4b (`decimalLength d ≥ 2`, scientific notation `d0 . rest e exp`) from
    `+0xa0c` through inlined `write_mantissa` (copy D), dot/`'e'` stores (`+0xaf8..+0xb20`), and
    exponent dispatch (`f32_expNeg` / `f32_expPos`).
-/

public section

set_option autoImplicit false

namespace CaseStudies.Ryu.Proofs.V2.Format32Pretty
open CaseStudies.Ryu CaseStudies.Ryu.Format32Pretty CaseStudies.Ryu.Proofs.V2

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

/-! ## 1. Pure Helpers for Scientific Notation -/

private theorem slt_ofInt64_1 (v : Int) (hv1 : -2 ^ 32 < v) (hv2 : v < 2 ^ 32) :
    (BitVec.ofInt 64 v).slt 1#64 = decide (v < 1) := by
  simp only [BitVec.slt, BitVec.toInt_ofInt]
  have h1 : (1#64 : BitVec 64).toInt = 1 := rfl
  have h2 : Int.bmod v (2 ^ 64) = v := by rw [Int.bmod_def]; omega
  rw [h1, h2]

private theorem sle_1_ofInt64 (v : Int) (hv1 : -2 ^ 32 < v) (hv2 : v < 2 ^ 32) :
    (1#64 : BitVec 64).sle (BitVec.ofInt 64 v) = decide (1 ≤ v) := by
  simp only [BitVec.sle, BitVec.toInt_ofInt]
  have h1 : (1#64 : BitVec 64).toInt = 1 := rfl
  have h2 : Int.bmod v (2 ^ 64) = v := by rw [Int.bmod_def]; omega
  rw [h1, h2]

private theorem ofInt_sub_one64 (v : Int) :
    BitVec.ofInt 64 v - 1#64 = BitVec.ofInt 64 (v - 1) := by
  rw [show v - 1 = v + (-1) by omega, BitVec.ofInt_add, BitVec.sub_eq_add_neg]; rfl

private theorem ofInt_neg64 (z : Nat) :
    BitVec.ofInt 64 (-(z : Int)) = 0#64 - BitVec.ofNat 64 z := by
  rw [BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.zero_sub]

private theorem orr2_sign (sign : Bool) :
    BitVec.ofNat 64 sign.toNat ||| 2#64 = BitVec.ofNat 64 (sign.toNat + 2) := by
  cases sign <;> decide

private theorem add48_trunc8 {d : Nat} :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.ofNat 64 d) + BitVec.truncate 32 48#64)) =
      BitVec.ofNat 8 (48 + d) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

private theorem b5_writeSlice_getElem? (bs src : List (BitVec 8)) (o j : Nat)
    (h : o + src.length ≤ bs.length) :
    (writeSlice bs o src)[j]? =
      if o ≤ j ∧ j < o + src.length then src[j - o]? else bs[j]? := by
  have hget := getD_writeSlice bs src o j 0#8 h
  have hlen := writeSlice_length (bs := bs) (off := o) (patch := src) h
  by_cases hj : j < bs.length
  · have h1 : (writeSlice bs o src)[j]? = some ((writeSlice bs o src).getD j 0#8) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [h1, hget]
    split
    · next hcond =>
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  · rw [List.getElem?_eq_none (by omega)]
    split
    · omega
    · rw [List.getElem?_eq_none (by omega)]

/-- Branch 5 post-`write_mantissa` byte rearrangements: `buf[o+1..] = a :: rest`, then
    `buf[o+1] := '.'`, `buf[o] := a`, `buf[o + rest.length + 2] := 'e'` yields
    `a :: '.' :: rest ++ "e"` at `buf[o..]`. -/
private theorem b5_join (bs : List (BitVec 8)) (a : BitVec 8) (rest : List (BitVec 8)) (o : Nat)
    (h : o + rest.length + 3 ≤ bs.length) :
    writeSlice
      (writeSlice
        (writeSlice (writeSlice bs (o + 1) (a :: rest)) (o + 1) [46#8])
        o [a])
      (o + rest.length + 2) [101#8] =
    writeSlice bs o (a :: 46#8 :: rest ++ [101#8]) := by
  have hl1 : (writeSlice bs (o + 1) (a :: rest)).length = bs.length :=
    writeSlice_length (by simp; omega)
  have hl2 : (writeSlice (writeSlice bs (o + 1) (a :: rest)) (o + 1) [46#8]).length =
      bs.length := by rw [writeSlice_length (by simp [hl1]; omega), hl1]
  have hl3 : (writeSlice (writeSlice (writeSlice bs (o + 1) (a :: rest)) (o + 1) [46#8])
      o [a]).length = bs.length := by rw [writeSlice_length (by simp [hl2]; omega), hl2]
  apply List.ext_getElem?
  intro j
  rw [b5_writeSlice_getElem? _ [101#8] (o + rest.length + 2) j (by simp [hl3]; omega),
      b5_writeSlice_getElem? _ [a] o j (by simp [hl2]; omega),
      b5_writeSlice_getElem? _ [46#8] (o + 1) j (by simp [hl1]; omega),
      b5_writeSlice_getElem? bs (a :: rest) (o + 1) j (by simp; omega),
      b5_writeSlice_getElem? bs (a :: 46#8 :: rest ++ [101#8]) o j (by simp; omega)]
  simp only [List.length_cons, List.length_nil, List.length_append]
  by_cases hj1 : j = o + rest.length + 2
  · subst j
    simp only [Nat.le_refl, show o + rest.length + 2 < o + rest.length + 2 + 1 by omega,
      and_self, ↓reduceIte, Nat.sub_self, List.getElem?_cons_zero,
      show o ≤ o + rest.length + 2 ∧ o + rest.length + 2 < o + (rest.length + 1 + 1 + 1) by omega]
    rw [show o + rest.length + 2 - o = rest.length + 2 by omega]
    simp
  · rw [ite_eq_right_iff.mpr (by intro hc; exfalso; omega)]
    by_cases hj2 : j = o
    · subst j
      simp [show o ≤ o ∧ o < o + 1 by omega,
        show o ≤ o ∧ o < o + (rest.length + 1 + 1 + 1) by omega]
    · rw [ite_eq_right_iff.mpr (by intro hc; exfalso; omega)]
      by_cases hj3 : j = o + 1
      · subst j
        simp [show o + 1 ≤ o + 1 ∧ o + 1 < o + 1 + 1 by omega,
          show o ≤ o + 1 ∧ o + 1 < o + (rest.length + 1 + 1 + 1) by omega,
          show o + 1 - o = 1 by omega]
      · rw [ite_eq_right_iff.mpr (by intro hc; exfalso; omega)]
        by_cases hj4 : o + 2 ≤ j ∧ j < o + rest.length + 2
        · rw [ite_eq_left_iff.mpr (by intro hc; exfalso; omega),
              ite_eq_left_iff.mpr (by intro hc; exfalso; omega)]
          have hk1 : j - (o + 1) = (j - (o + 2)) + 1 := by omega
          have hk2 : j - o = (j - (o + 2)) + 2 := by omega
          rw [hk1, hk2]
          simp only [List.getElem?_cons_succ, List.cons_append, List.getElem?_append]
          rw [ite_eq_left_iff.mpr (by intro hc; exfalso; omega)]
        · rw [ite_eq_right_iff.mpr (by intro hc; exfalso; omega),
              ite_eq_right_iff.mpr (by intro hc; exfalso; omega)]

/-! ## 2. Branch 4 (`+0x94c`, single-digit scientific notation) -/

/-- Layout 4a (`decimalLength d = 1`, `kk < -5 ∨ 13 < kk`): write `d` and `'e'`, then dispatch
    to `f32_expNeg` (`+0x970`) or `f32_expPos` (`+0xb24`). -/
theorem f32_branch4 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (d : Nat) (k : Int)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 48#64)
    (hhi : F32Hi rb0 rb)
    (hbuf : F32Buf buf bs sign)
    (_hd1 : 1 ≤ d) (hd10 : d < 10)
    (hk1 : -45 ≤ k) (hk2 : k ≤ 38)
    (hout : (decimalLength d : Int) + k < -5 ∨ 13 < (decimalLength d : Int) + k)
    (hmax : (ryuLayout32 sign d k).length ≤ ryuMaxF32Len)
    (hx0 : rb.x0 = buf)
    (hx8 : rb.x8 = BitVec.ofNat 64 sign.toNat)
    (hx9 : rb.x9 = BitVec.ofInt 64 ((decimalLength d : Int) + k) - 1#64)
    (hx11 : rb.x11 = BitVec.ofNat 64 d)
    (hx19 : rb.x19 = BitVec.ofInt 64 ((decimalLength d : Int) + k)) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x94c#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bs)
      (f32ExitPost rb0 buf (ryuLayout32 sign d k)) := by
  have hlen : bs.length = 24 := hbuf.1
  have hsg : sign.toNat ≤ 1 := by cases sign <;> simp
  have hdl1 : decimalLength d = 1 := dl_lt10 hd10
  have hlay := layout_case4a sign d k hdl1 hout
  have hwl1 : (writeSlice bs sign.toNat [BitVec.ofNat 8 (48 + d)]).length = 24 := by
    rw [writeSlice_length (by simp; omega), hlen]
  set_option atomsep.stepper.symWriteSlice true in
  norm_regs
  rw [hsp, hx0, hx8, hx9, hx11, hx19]
  sym_steps! to 0x964
  rw [add48_trunc8]
  sym_steps! to 0x96c
  have hwr : writeSlice
      (writeSlice bs sign.toNat [BitVec.ofNat 8 (48 + d)])
      (sign.toNat + 1)
      [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 101#64))] =
      writeSlice bs sign.toNat (asc d ++ ascii!"e") := by
    rw [← asc_lt10 hd10,
        show [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 101#64))] =
          ascii!"e" from rfl,
        show sign.toNat + 1 = sign.toNat + (asc d).length by rw [asc_length, hdl1],
        write_append' _ _ _ _ (by rw [asc_length, hdl1]; simp; omega)]
  have hbl : (asc d ++ ascii!"e").length = 2 := by rw [List.length_append, asc_length, hdl1]; rfl
  sym_branch hbr
  · -- kk ≥ 1 -> `+0xb24` (`f32_expPos`)
    have hk_nonneg : 0 ≤ k := by
      rw [sle_1_ofInt64 _ (by omega) (by omega)] at hbr
      simp at hbr; omega
    let e : Nat := k.toNat
    have he : (e : Int) = k := Int.toNat_of_nonneg hk_nonneg
    have hlay' : signBytes sign ++ ((asc d ++ ascii!"e") ++ asc e) = ryuLayout32 sign d k := by
      rw [hlay, expBytes, ite_eq_right_iff.mpr (by intro h; exfalso; omega),
        show k.natAbs = e by omega]; simp
    sym_generalize_regs rb1 keeping [sp, x8, x9, x10, x22, x23, x24, x25, x26, x27, x28,
      v8, v9, v10, v11, v12, v13, v14, v15]
    refine Reaches.mono_pre (by rw [hwr]; sep_perm)
      (f32_expPos onExit pl mm rb0 rb1 buf bs (asc d ++ ascii!"e") sign d k e hsp0 (by assumption)
        (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption))
        hbuf (by omega) hlay' hmax
        (by rw [‹rb1.x8 = _›, hbl]; exact orr2_sign sign)
        (by rw [‹rb1.x9 = _›, ofInt_sub_one64, show (decimalLength d : Int) + k - 1 = (e : Int) by omega, BitVec.ofInt_natCast])
        (by rw [‹rb1.x10 = _›, hbl, orr2_sign sign]))
  · -- kk < 1 -> `+0x970` (`f32_expNeg`)
    have hk_neg : k < 0 := by
      rw [sle_1_ofInt64 _ (by omega) (by omega)] at hbr
      simp at hbr; omega
    let e : Nat := (-k).toNat
    have he : (e : Int) = -k := Int.toNat_of_nonneg (by omega)
    have hlay' : signBytes sign ++ ((asc d ++ ascii!"e") ++ (ascii!"-" ++ asc e)) =
        ryuLayout32 sign d k := by
      rw [hlay, expBytes, ite_eq_left_iff.mpr (by intro h; exfalso; omega),
        show k.natAbs = e by omega]
    sym_generalize_regs rb1 keeping [sp, x8, x9, x10, x19, x22, x23, x24, x25, x26, x27, x28,
      v8, v9, v10, v11, v12, v13, v14, v15]
    refine Reaches.mono_pre (by rw [hwr]; sep_perm)
      (f32_expNeg onExit pl mm rb0 rb1 buf bs (asc d ++ ascii!"e") sign d k e hsp0 (by assumption)
        (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption))
        hbuf (by omega) (by omega) hlay' hmax
        (by rw [‹rb1.x8 = _›, hbl]; exact orr2_sign sign)
        (by rw [‹rb1.x9 = _›, ofInt_sub_one64, show (decimalLength d : Int) + k - 1 = -(e : Int) by omega, ofInt_neg64])
        (by rw [‹rb1.x10 = _›, hbl, orr2_sign sign])
        (by rw [‹rb1.x19 = _›, show (decimalLength d : Int) + k = 1 + -(e : Int) by omega, BitVec.ofInt_add, ofInt_neg64, BitVec.zero_sub, BitVec.sub_eq_add_neg]; rfl))

/-! ## 3. Branch 5 Tail (`+0xaf8`) and Inlined `write_mantissa` Copy D (`+0xa0c..+0xaf4`) -/

private theorem br5_tail (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (d : Nat) (k : Int)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 48#64)
    (hhi : F32Hi rb0 rb)
    (hbuf : F32Buf buf bs sign)
    (hd10 : 10 ≤ d) (hd2 : d < 10 ^ 9)
    (hk1 : -45 ≤ k) (hk2 : k ≤ 38)
    (hout : (decimalLength d : Int) + k < -5 ∨ 13 < (decimalLength d : Int) + k)
    (hmax : (ryuLayout32 sign d k).length ≤ ryuMaxF32Len)
    (hx0 : rb.x0 = buf)
    (hx8 : rb.x8 = BitVec.ofNat 64 sign.toNat)
    (hx9 : rb.x9 = BitVec.ofInt 64 ((decimalLength d : Int) + k) - 1#64)
    (hx12 : rb.x12 = buf + BitVec.ofNat 64 (sign.toNat + decimalLength d + 1))
    (hx13 : rb.x13 = BitVec.ofNat 64 (sign.toNat + decimalLength d))
    (hx19 : rb.x19 = BitVec.ofInt 64 ((decimalLength d : Int) + k)) :
    Reaches onExit (pl.atomAddr format32AtomId + 0xaf8#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗
        ptsTo buf .full (writeSlice bs (sign.toNat + 1) (asc d)))
      (f32ExitPost rb0 buf (ryuLayout32 sign d k)) := by
  have hlen : bs.length = 24 := hbuf.1
  have hsg : sign.toNat ≤ 1 := by cases sign <;> simp
  have hdl9 := dl_le9 hd2
  have hdl2 : 2 ≤ decimalLength d := by
    have := dl_ge10 hd10; have := dl_pos (d / 10); omega
  have hal : (asc d).length = decimalLength d := asc_length d
  obtain ⟨a, rest, hasc⟩ : ∃ a rest, asc d = a :: rest := by
    match h : asc d with
    | [] => rw [h] at hal; simp at hal; omega
    | a :: rest => exact ⟨a, rest, rfl⟩
  have hrl : rest.length + 1 = decimalLength d := by rw [hasc] at hal; simpa using hal
  have hr_ne : rest ≠ [] := by intro h; rw [h] at hrl; simp at hrl; omega
  have hlay := layout_case4b sign d k a rest hasc hr_ne hout
  have hwl1 : (writeSlice bs (sign.toNat + 1) (a :: rest)).length = 24 := by
    rw [writeSlice_length (by simp; omega), hlen]
  have hwl2 : (writeSlice (writeSlice bs (sign.toNat + 1) (a :: rest)) (sign.toNat + 1) [46#8]).length = 24 := by
    rw [writeSlice_length (by simp [hwl1]; omega), hwl1]
  have hwl3 : (writeSlice
      (writeSlice (writeSlice bs (sign.toNat + 1) (a :: rest)) (sign.toNat + 1) [46#8])
      sign.toNat [a]).length = 24 := by
    rw [writeSlice_length (by simp [hwl2]; omega), hwl2]
  have hread_slice : readSlice (writeSlice bs (sign.toNat + 1) (a :: rest)) (sign.toNat + 1) 1 = [a] := by
    apply List.ext_getElem?
    intro j
    simp only [readSlice, List.getElem?_take, List.getElem?_drop]
    cases j with
    | zero =>
      simp only [Nat.zero_lt_one, ↓reduceIte, Nat.add_zero, List.getElem?_cons_zero]
      rw [b5_writeSlice_getElem? bs (a :: rest) (sign.toNat + 1) (sign.toNat + 1) (by simp; omega)]
      simp
    | succ j' => simp
  have hdot8 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 46#64)) = 46#8 := rfl
  have he8 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 101#64)) = 101#8 := rfl
  have ha8 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 a))) = a := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
    have := a.isLt; omega
  have ha8' : BitVec.truncate 8 (BitVec.zeroExtend 64 a) = a := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
    have := a.isLt; omega
  rw [hasc]
  set_option atomsep.stepper.symWriteSlice true in
  norm_regs
  rw [hsp, hx0, hx8, hx9, hx12, hx13, hx19]
  sym_steps! to 0xb04
  ptsTo_focus buf (sign.toNat + 1) 1
  rw [hread_slice]
  have hptr1 : buf + BitVec.ofNat 64 sign.toNat + 1#64 = buf + BitVec.ofNat 64 (sign.toNat + 1) := by
    cases sign <;> bv_omega
  sym_steps! to 0xb0c
  rw [hdot8]
  ptsTo_unfocus buf
  sym_steps! to 0xb18
  try rw [ha8]
  try rw [ha8']
  sym_steps! to 0xb20
  rw [he8]
  have hwr : writeSlice
      (writeSlice
        (writeSlice (writeSlice bs (sign.toNat + 1) (a :: rest)) (sign.toNat + 1) [46#8])
        sign.toNat [a])
      (sign.toNat + decimalLength d + 1) [101#8] =
      writeSlice bs sign.toNat (a :: 46#8 :: rest ++ [101#8]) := by
    rw [show sign.toNat + decimalLength d + 1 = sign.toNat + rest.length + 2 by omega]
    exact b5_join bs a rest sign.toNat (by omega)
  have hbl : (a :: 46#8 :: rest ++ [101#8]).length = decimalLength d + 2 := by simp; omega
  sym_branch hbr
  · -- kk < 1 -> `+0x970` (`f32_expNeg`)
    have hneg : (decimalLength d : Int) + k < 1 := by
      rw [slt_ofInt64_1 _ (by omega) (by omega)] at hbr; simp at hbr; omega
    let e : Nat := (1 - ((decimalLength d : Int) + k)).toNat
    have he : (e : Int) = 1 - ((decimalLength d : Int) + k) := Int.toNat_of_nonneg (by omega)
    have hlay' : signBytes sign ++ ((a :: 46#8 :: rest ++ [101#8]) ++ (ascii!"-" ++ asc e)) =
        ryuLayout32 sign d k := by
      rw [hlay, expBytes, ite_eq_left_iff.mpr (by intro h; exfalso; omega),
        show ((decimalLength d : Int) + k - 1).natAbs = e by omega]
    sym_generalize_regs rb1 keeping [sp, x8, x9, x10, x19, x22, x23, x24, x25, x26, x27, x28,
      v8, v9, v10, v11, v12, v13, v14, v15]
    refine Reaches.mono_pre (by rw [hwr]; sep_perm)
      (f32_expNeg onExit pl mm rb0 rb1 buf bs (a :: 46#8 :: rest ++ [101#8]) sign d k e hsp0
        (by assumption)
        (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption))
        hbuf (by omega) (by omega) hlay' hmax
        (by rw [‹rb1.x8 = _›, hbl]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (by rw [‹rb1.x9 = _›, ofInt_sub_one64, show (decimalLength d : Int) + k - 1 = -(e : Int) by omega, ofInt_neg64])
        (by rw [‹rb1.x10 = _›, hbl]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (by rw [‹rb1.x19 = _›, show (decimalLength d : Int) + k = 1 + -(e : Int) by omega, BitVec.ofInt_add, ofInt_neg64, BitVec.zero_sub, BitVec.sub_eq_add_neg]; rfl))
  · -- kk ≥ 1 -> `+0xb24` (`f32_expPos`)
    have hpos : 1 ≤ (decimalLength d : Int) + k := by
      rw [slt_ofInt64_1 _ (by omega) (by omega)] at hbr; simp at hbr; omega
    let e : Nat := ((decimalLength d : Int) + k - 1).toNat
    have he : (e : Int) = (decimalLength d : Int) + k - 1 := Int.toNat_of_nonneg (by omega)
    have hlay' : signBytes sign ++ ((a :: 46#8 :: rest ++ [101#8]) ++ asc e) =
        ryuLayout32 sign d k := by
      rw [hlay, expBytes, ite_eq_right_iff.mpr (by intro h; exfalso; omega),
        show ((decimalLength d : Int) + k - 1).natAbs = e by omega]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    sym_generalize_regs rb1 keeping [sp, x8, x9, x10, x22, x23, x24, x25, x26, x27, x28,
      v8, v9, v10, v11, v12, v13, v14, v15]
    refine Reaches.mono_pre (by rw [hwr]; sep_perm)
      (f32_expPos onExit pl mm rb0 rb1 buf bs (a :: 46#8 :: rest ++ [101#8]) sign d k e hsp0
        (by assumption)
        (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption))
        hbuf (by omega) hlay' hmax
        (by rw [‹rb1.x8 = _›, hbl]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (by rw [‹rb1.x9 = _›, ofInt_sub_one64, ← he, BitVec.ofInt_natCast])
        (by rw [‹rb1.x10 = _›, hbl]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

private theorem wmD_tail10 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs0 bsCur : List (BitVec 8))
    (sign : Bool) (d0 d : Nat) (k : Int) (endOff : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 48#64)
    (hhi : F32Hi rb0 rb)
    (hbuf : F32Buf buf bs0 sign)
    (hd0_10 : 10 ≤ d0) (hd0_9 : d0 < 10 ^ 9)
    (hk1 : -45 ≤ k) (hk2 : k ≤ 38)
    (hout : (decimalLength d0 : Int) + k < -5 ∨ 13 < (decimalLength d0 : Int) + k)
    (hmax : (ryuLayout32 sign d0 k).length ≤ ryuMaxF32Len)
    (hd1 : 1 ≤ d) (hd2 : d < 100)
    (hoff : decimalLength d ≤ endOff) (hbound : endOff ≤ 24)
    (hbsCur : bsCur.length = 24)
    (hmerge : writeSlice bsCur (endOff - decimalLength d) (asc d) =
              writeSlice bs0 (sign.toNat + 1) (asc d0))
    (hx0 : rb.x0 = buf)
    (hx8 : rb.x8 = BitVec.ofNat 64 sign.toNat)
    (hx9 : rb.x9 = BitVec.ofInt 64 ((decimalLength d0 : Int) + k) - 1#64)
    (hx11 : rb.x11 = BitVec.ofNat 64 d)
    (hx12 : rb.x12 = buf + BitVec.ofNat 64 (sign.toNat + decimalLength d0 + 1))
    (hx13 : rb.x13 = BitVec.ofNat 64 (sign.toNat + decimalLength d0))
    (hx14 : rb.x14 = buf + BitVec.ofNat 64 endOff)
    (hx19 : rb.x19 = BitVec.ofInt 64 ((decimalLength d0 : Int) + k)) :
    Reaches onExit (pl.atomAddr format32AtomId + 0xad4#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bsCur)
      (f32ExitPost rb0 buf (ryuLayout32 sign d0 k)) := by
  dsimp only [Format32Ctx]
  set_option atomsep.stepper.symWriteSlice true in
  norm_regs
  rw [hsp, hx0, hx8, hx9, hx11, hx12, hx13, hx14, hx19]
  sym_steps! to 0xad8
  sym_branch hbr10
  · -- 1-digit at `+0xaf0`, falls through to `+0xaf8`
    have hlt10 : d < 10 := by simp [BitVec.truncate] at hbr10; omega
    have hdl1 : decimalLength d = 1 := dl_lt10 hlt10
    ptsTo_focus buf (endOff - 1) 1
    have hrl : (readSlice bsCur (endOff - 1) 1).length = 1 := by simp [readSlice, hbsCur]; omega
    obtain ⟨p, hp⟩ : ∃ p, buf + BitVec.ofNat 64 (endOff - 1) = p := ⟨_, rfl⟩
    rw [buf_split_sub1 buf (off := endOff) (by omega), hp]
    sym_steps! to 0xaf8
    rw [← hp]
    ptsTo_unfocus buf
    have hwr : writeSlice bsCur (endOff - 1)
        [BitVec.truncate 8
          (BitVec.zeroExtend 64
            (BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 d)) |||
                206158430256#64)))] =
        writeSlice bs0 (sign.toNat + 1) (asc d0) := by
      rw [orr48_raw hlt10, ← asc_lt10 hlt10,
        show endOff - 1 = endOff - decimalLength d by omega, hmerge]
    sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x12, x13, x19, x22, x23, x24, x25, x26,
      x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
    refine Reaches.mono_pre (by dsimp only [Format32Ctx]; rw [hwr]; sep_perm)
      (br5_tail onExit pl mm rb0 rb1 buf bs0 sign d0 k hsp0 (by assumption)
        (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption))
        hbuf hd0_10 hd0_9 hk1 hk2 hout hmax (by assumption) (by assumption) (by assumption)
        (by assumption) (by assumption) (by assumption))
  · -- 2-digit at `+0xadc..+0xaec`, branches to `+0xaf8`
    have hge10 : 10 ≤ d := by simp [BitVec.truncate] at hbr10; omega
    have hdl2 : decimalLength d = 2 := dl_2 hge10 hd2
    have hdt_off : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 d)) <<< 1).toNat =
        2 * d := dt_uxtw1_toNat hd2
    have hdt_len : digitTableBytes.length = 200 := digitTableBytes_length
    ptsTo_focus buf (endOff - 2) 2
    have hrl : (readSlice bsCur (endOff - 2) 2).length = 2 := by simp [readSlice, hbsCur]; omega
    obtain ⟨p, hp⟩ : ∃ p, buf + BitVec.ofNat 64 (endOff - 2) = p := ⟨_, rfl⟩
    rw [buf_split_sub2 buf (off := endOff) (by omega), hp]
    sym_steps! to 0xaf8
    rw [← hp]
    ptsTo_unfocus buf
    have hwr : writeSlice bsCur (endOff - 2)
        (Arm64.leBytes16 (BitVec.truncate 16
          (BitVec.zeroExtend 64
            (Arm64.word16OfBytesLE
              (readSlice digitTableBytes
                (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 d)) <<< 1).toNat 2) 0)))) =
        writeSlice bs0 (sign.toNat + 1) (asc d0) := by
      rw [hdt_off, digitTable_readSlice d hd2, leBytes16_trunc_zext_word16,
        show endOff - 2 = endOff - decimalLength d by omega, ← hmerge, asc_2 hge10 hd2]
    sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x12, x13, x19, x22, x23, x24, x25, x26,
      x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
    refine Reaches.mono_pre (by dsimp only [Format32Ctx]; rw [hwr]; sep_perm)
      (br5_tail onExit pl mm rb0 rb1 buf bs0 sign d0 k hsp0 (by assumption)
        (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption))
        hbuf hd0_10 hd0_9 hk1 hk2 hout hmax (by assumption) (by assumption) (by assumption)
        (by assumption) (by assumption) (by assumption))

private theorem wmD_tail100 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs0 bsCur : List (BitVec 8))
    (sign : Bool) (d0 d : Nat) (k : Int) (endOff : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 48#64)
    (hhi : F32Hi rb0 rb)
    (hbuf : F32Buf buf bs0 sign)
    (hd0_10 : 10 ≤ d0) (hd0_9 : d0 < 10 ^ 9)
    (hk1 : -45 ≤ k) (hk2 : k ≤ 38)
    (hout : (decimalLength d0 : Int) + k < -5 ∨ 13 < (decimalLength d0 : Int) + k)
    (hmax : (ryuLayout32 sign d0 k).length ≤ ryuMaxF32Len)
    (hd1 : 1 ≤ d) (hd2 : d < 10000)
    (hoff : decimalLength d ≤ endOff) (hbound : endOff ≤ 24)
    (hbsCur : bsCur.length = 24)
    (hmerge : writeSlice bsCur (endOff - decimalLength d) (asc d) =
              writeSlice bs0 (sign.toNat + 1) (asc d0))
    (hx0 : rb.x0 = buf)
    (hx8 : rb.x8 = BitVec.ofNat 64 sign.toNat)
    (hx9 : rb.x9 = BitVec.ofInt 64 ((decimalLength d0 : Int) + k) - 1#64)
    (hx11 : rb.x11 = BitVec.ofNat 64 d)
    (hx12 : rb.x12 = buf + BitVec.ofNat 64 (sign.toNat + decimalLength d0 + 1))
    (hx13 : rb.x13 = BitVec.ofNat 64 (sign.toNat + decimalLength d0))
    (hx14 : rb.x14 = buf + BitVec.ofNat 64 endOff)
    (hx19 : rb.x19 = BitVec.ofInt 64 ((decimalLength d0 : Int) + k)) :
    Reaches onExit (pl.atomAddr format32AtomId + 0xa9c#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bsCur)
      (f32ExitPost rb0 buf (ryuLayout32 sign d0 k)) := by
  dsimp only [Format32Ctx]
  set_option atomsep.stepper.symWriteSlice true in
  norm_regs
  rw [hsp, hx0, hx8, hx9, hx11, hx12, hx13, hx14, hx19]
  sym_steps! to 0xaa0
  sym_branch hbr
  · have hlt100 : d < 100 := by simp [BitVec.truncate] at hbr; omega
    sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x11, x12, x13, x14, x19, x22, x23, x24,
      x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
    refine Reaches.mono_pre (by dsimp only [Format32Ctx]; sep_perm)
      (wmD_tail10 onExit pl mm rb0 rb1 buf bs0 bsCur sign d0 d k endOff hsp0 (by assumption)
        (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption))
        hbuf hd0_10 hd0_9 hk1 hk2 hout hmax hd1 hlt100 hoff hbound hbsCur hmerge
        (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
        (by assumption) (by assumption) (by assumption))
  · have hge100 : 100 ≤ d := by simp [BitVec.truncate] at hbr; omega
    have hdl : decimalLength d = decimalLength (d / 100) + 2 := dl_ge100 hge100
    have hdt_off : (BitVec.ofNat 64 (d % 100) <<< 1).toNat = 2 * (d % 100) :=
      dt_lsl1_toNat (by omega)
    have hdt_len : digitTableBytes.length = 200 := digitTableBytes_length
    sym_steps! to 0xac8
    rw [wm_tail100_quot_raw hd2, wm_tail100_rem_raw hd2]
    ptsTo_focus buf (endOff - 2) 2
    have hrl : (readSlice bsCur (endOff - 2) 2).length = 2 := by simp [readSlice, hbsCur]; omega
    obtain ⟨p, hp⟩ : ∃ p, buf + BitVec.ofNat 64 (endOff - 2) = p := ⟨_, rfl⟩
    rw [buf_split_sub2 buf (off := endOff) (by omega), hp]
    sym_steps! to 0xad4
    rw [← hp]
    ptsTo_unfocus buf
    have hwr : writeSlice bsCur (endOff - 2)
        (Arm64.leBytes16 (BitVec.truncate 16
          (BitVec.zeroExtend 64
            (Arm64.word16OfBytesLE
              (readSlice digitTableBytes (BitVec.ofNat 64 (d % 100) <<< 1).toNat 2) 0)))) =
        writeSlice bsCur (endOff - 2) (pr (d % 100)) := by
      rw [hdt_off, digitTable_readSlice (d % 100) (by omega), leBytes16_trunc_zext_word16]
    have hmerge' : writeSlice (writeSlice bsCur (endOff - 2) (pr (d % 100)))
        ((endOff - 2) - decimalLength (d / 100)) (asc (d / 100)) =
        writeSlice bs0 (sign.toNat + 1) (asc d0) := by
      rw [show endOff - 2 - decimalLength (d / 100) = endOff - decimalLength d by omega,
        comb100 bsCur d endOff hge100 hoff (by omega), hmerge]
    sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x11, x12, x13, x14, x19, x22, x23, x24,
      x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
    refine Reaches.mono_pre (by dsimp only [Format32Ctx]; rw [hwr]; sep_perm)
      (wmD_tail10 onExit pl mm rb0 rb1 buf bs0 (writeSlice bsCur (endOff - 2) (pr (d % 100)))
        sign d0 (d / 100) k (endOff - 2) hsp0 (by assumption)
        (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption))
        hbuf hd0_10 hd0_9 hk1 hk2 hout hmax (by omega) (by omega) (by omega) (by omega)
        (by rw [writeSlice_length (by simp; omega), hbsCur]) hmerge'
        (by assumption) (by assumption) (by assumption)
        (by rw [‹rb1.x11 = _›]; apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)
        (by assumption) (by assumption) (by assumption) (by assumption))

private theorem wmD_loop (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (rb0 : MachineRegs) (buf : BitVec 64) (bs0 : List (BitVec 8))
    (sign : Bool) (d0 : Nat) (k : Int)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hbuf : F32Buf buf bs0 sign)
    (hd0_10 : 10 ≤ d0) (hd0_9 : d0 < 10 ^ 9)
    (hk1 : -45 ≤ k) (hk2 : k ≤ 38)
    (hout : (decimalLength d0 : Int) + k < -5 ∨ 13 < (decimalLength d0 : Int) + k)
    (hmax : (ryuLayout32 sign d0 k).length ≤ ryuMaxF32Len) :
    ∀ (iters : Nat) (rb : MachineRegs) (bsCur : List (BitVec 8)) (d endOff : Nat),
      rb.sp = rb0.sp - 48#64 →
      F32Hi rb0 rb →
      10000 ≤ d → d < 10000 * 10000 ^ iters → d < 10 ^ 9 →
      decimalLength d ≤ endOff → endOff ≤ 24 →
      bsCur.length = 24 →
      writeSlice bsCur (endOff - decimalLength d) (asc d) =
        writeSlice bs0 (sign.toNat + 1) (asc d0) →
      rb.x0 = buf →
      rb.x1 = 100#64 →
      rb.x8 = BitVec.ofNat 64 sign.toNat →
      rb.x9 = BitVec.ofInt 64 ((decimalLength d0 : Int) + k) - 1#64 →
      rb.x10 = 99999999#64 →
      rb.x11 = BitVec.ofNat 64 d →
      rb.x12 = buf + BitVec.ofNat 64 (sign.toNat + decimalLength d0 + 1) →
      rb.x13 = BitVec.ofNat 64 (sign.toNat + decimalLength d0) →
      rb.x14 = buf + BitVec.ofNat 64 endOff →
      rb.x15 = 0xd1b71759#64 →
      rb.x16 = 0xffffd8f0#64 →
      rb.x17 = 0x51eb851f#64 →
      rb.x18 = pl.atomAddr digitTableAtomId →
      rb.x19 = BitVec.ofInt 64 ((decimalLength d0 : Int) + k) →
      Reaches onExit (pl.atomAddr format32AtomId + 0xa48#64)
        (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bsCur)
        (f32ExitPost rb0 buf (ryuLayout32 sign d0 k)) := by
  intro iters
  induction iters with
  | zero => intro _ _ d _ _ _ hd1 hd2; simp at hd2; omega
  | succ m ih =>
    intro rb bsCur d endOff hsp hhi hd1 hdit hd9 hoff hbound hbsCur hmerge
      hx0 hx1 hx8 hx9 hx10 hx11 hx12 hx13 hx14 hx15 hx16 hx17 hx18 hx19
    have hdl : decimalLength d = decimalLength (d / 10000) + 4 := dl_ge1e4 hd1
    have hdt_len : digitTableBytes.length = 200 := digitTableBytes_length
    have hdt_hi : (BitVec.ofNat 64 (d % 10000 / 100) <<< 1).toNat = 2 * (d % 10000 / 100) :=
      dt_lsl1_toNat (by omega)
    have hdt_lo : (BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.ofNat 64 (d % 10000 % 100))) <<< 1).toNat =
        2 * (d % 10000 % 100) := dt_uxtw1_toNat (by omega)
    dsimp only [Format32Ctx]
    set_option atomsep.stepper.symWriteSlice true in
    norm_regs
    rw [hsp, hx0, hx1, hx8, hx9, hx10, hx11, hx12, hx13, hx14, hx15, hx16, hx17, hx18, hx19]
    sym_steps! to 0xa68
    rw [wm_orr_wzr (by omega : d < 2 ^ 32), wm_div1e4_mul hd9, wm_loop_rem1e4_raw hd9,
      wm_div100_mul_ofNat (by omega : d % 10000 < 10000),
      wm_loop_rem100_madd_raw hd9]
    ptsTo_focus buf (endOff - 4) 2
    have hrl : (readSlice bsCur (endOff - 4) 2).length = 2 := by simp [readSlice, hbsCur]; omega
    obtain ⟨p, hp⟩ : ∃ p, buf + BitVec.ofNat 64 (endOff - 4) = p := ⟨_, rfl⟩
    rw [buf_split_sub4 buf (off := endOff) (by omega), hp]
    sym_steps! to 0xa74
    rw [← hp]
    ptsTo_unfocus buf
    have hhi_val : Arm64.leBytes16 (BitVec.truncate 16
        (BitVec.zeroExtend 64
          (Arm64.word16OfBytesLE
            (readSlice digitTableBytes
              (BitVec.ofNat 64 (d % 10000 / 100) <<< 1).toNat 2) 0))) =
        pr (d % 10000 / 100) := by
      rw [hdt_hi, digitTable_readSlice _ (by omega), leBytes16_trunc_zext_word16]
    rw [hhi_val]
    have hlen_mid : (writeSlice bsCur (endOff - 4) (pr (d % 10000 / 100))).length = 24 := by
      rw [writeSlice_length (by simp; omega), hbsCur]
    sym_steps! to 0xa78
    have hwr : writeSlice
        (writeSlice bsCur (endOff - 4) (pr (d % 10000 / 100)))
        (endOff - 4 + 2)
        (Arm64.leBytes16 (BitVec.truncate 16
          (BitVec.zeroExtend 64
            (Arm64.word16OfBytesLE
              (readSlice digitTableBytes
                (BitVec.zeroExtend 64
                  (BitVec.truncate 32 (BitVec.ofNat 64 (d % 10000 % 100))) <<< 1).toNat 2) 0)))) =
        writeSlice (writeSlice bsCur (endOff - 4) (pr (d % 10000 / 100)))
          (endOff - 2) (pr (d % 10000 % 100)) := by
      rw [hdt_lo, digitTable_readSlice _ (by omega), leBytes16_trunc_zext_word16,
        show endOff - 4 + 2 = endOff - 2 by omega]
    let bsNext := writeSlice (writeSlice bsCur (endOff - 4) (pr (d % 10000 / 100)))
      (endOff - 2) (pr (d % 10000 % 100))
    have hbsNext : bsNext.length = 24 := by
      rw [writeSlice_length (by rw [hlen_mid]; simp; omega), hlen_mid]
    have hmerge' : writeSlice bsNext ((endOff - 4) - decimalLength (d / 10000)) (asc (d / 10000)) =
        writeSlice bs0 (sign.toNat + 1) (asc d0) := by
      rw [show endOff - 4 - decimalLength (d / 10000) = endOff - decimalLength d by omega,
        comb1e4 bsCur d endOff hd1 hoff (by omega), hmerge]
    sym_branch hbr
    · have hge1e8 : 100000000 ≤ d := by simp [BitVec.truncate] at hbr; omega
      have hdiv_it : d / 10000 < 10000 * 10000 ^ m := by rw [Nat.pow_succ] at hdit; omega
      sym_generalize_regs rb1 keeping [sp, x0, x1, x8, x9, x10, x11, x12, x13, x14, x15, x16,
        x17, x18, x19, x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      refine Reaches.mono_pre (by dsimp only [Format32Ctx]; rw [hwr]; sep_perm)
        (ih rb1 bsNext (d / 10000) (endOff - 4) (by assumption)
          (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption))
          (by omega) hdiv_it (by omega) (by omega) (by omega) hbsNext hmerge'
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption))
    · have hlt1e8 : d < 100000000 := by simp [BitVec.truncate] at hbr; omega
      sym_steps! to 0xa9c
      sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x11, x12, x13, x14, x19, x22, x23, x24,
        x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      refine Reaches.mono_pre (by dsimp only [Format32Ctx]; rw [hwr]; sep_perm)
        (wmD_tail100 onExit pl mm rb0 rb1 buf bs0 bsNext sign d0 (d / 10000) k (endOff - 4)
          hsp0 (by assumption)
          (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption))
          hbuf hd0_10 hd0_9 hk1 hk2 hout hmax (by omega) (by omega) (by omega) (by omega)
          hbsNext hmerge' (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption))

/-- Layout 4b (`decimalLength d ≥ 2`, `kk < -5 ∨ 13 < kk`): write mantissa at `sign + 1` via
    copy D, move first digit to `sign`, store `'.'` and `'e'`, then format exponent. -/
theorem f32_branch5 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (d : Nat) (k : Int)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 48#64)
    (hhi : F32Hi rb0 rb)
    (hbuf : F32Buf buf bs sign)
    (hd10 : 10 ≤ d) (hd2 : d < 10 ^ 9)
    (hk1 : -45 ≤ k) (hk2 : k ≤ 38)
    (hout : (decimalLength d : Int) + k < -5 ∨ 13 < (decimalLength d : Int) + k)
    (hmax : (ryuLayout32 sign d k).length ≤ ryuMaxF32Len)
    (hx0 : rb.x0 = buf)
    (hx8 : rb.x8 = BitVec.ofNat 64 sign.toNat)
    (hx9 : rb.x9 = BitVec.ofInt 64 ((decimalLength d : Int) + k) - 1#64)
    (hx10 : rb.x10 = 99999999#64)
    (hx11 : rb.x11 = BitVec.ofNat 64 d)
    (hx12 : rb.x12 = BitVec.ofNat 64 (decimalLength d))
    (hx19 : rb.x19 = BitVec.ofInt 64 ((decimalLength d : Int) + k)) :
    Reaches onExit (pl.atomAddr format32AtomId + 0xa0c#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bs)
      (f32ExitPost rb0 buf (ryuLayout32 sign d k)) := by
  have hlen : bs.length = 24 := hbuf.1
  have hsg : sign.toNat ≤ 1 := by cases sign <;> simp
  have hdl := dl_pos d
  have hdl9 := dl_le9 hd2
  dsimp only [Format32Ctx]
  norm_regs
  rw [hsp, hx0, hx8, hx9, hx10, hx11, hx12, hx19]
  sym_steps! to 0xa20
  sym_branch hbr
  · -- d < 10000 -> `+0xa98`: `mov x14, x12; wmD_tail100`
    have hlt1e4 : d < 10000 := by
      rw [wm_lsr4_trunc32 hd2] at hbr
      simp [BitVec.truncate] at hbr; omega
    sym_steps! to 0xa9c
    sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x11, x12, x13, x14, x19, x22, x23, x24,
      x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
    refine Reaches.mono_pre (by dsimp only [Format32Ctx]; sep_perm)
      (wmD_tail100 onExit pl mm rb0 rb1 buf bs bs sign d d k (sign.toNat + decimalLength d + 1)
        hsp0 (by assumption)
        (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption))
        hbuf hd10 hd2 hk1 hk2 hout hmax (by omega) hlt1e4 (by omega) (by omega) hlen
        (by rw [show sign.toNat + decimalLength d + 1 - decimalLength d = sign.toNat + 1 by omega])
        (by assumption) (by assumption) (by assumption) (by assumption)
        (by rw [‹rb1.x12 = _›, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (by rw [‹rb1.x13 = _›]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat])
        (by rw [‹rb1.x14 = _›, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (by assumption))
  · -- 10000 ≤ d < 10^9 -> setup `0xa24..0xa44` then `wmD_loop`
    have hge1e4 : 10000 ≤ d := by
      rw [wm_lsr4_trunc32 hd2] at hbr
      simp [BitVec.truncate] at hbr; omega
    sym_steps! to 0xa48
    sym_generalize_regs rb1 keeping [sp, x0, x1, x8, x9, x10, x11, x12, x13, x14, x15, x16,
      x17, x18, x19, x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
    refine Reaches.mono_pre (by dsimp only [Format32Ctx]; sep_perm)
      (wmD_loop onExit pl mm rb0 buf bs sign d k hsp0 hbuf hd10 hd2 hk1 hk2 hout hmax 2 rb1 bs d
        (sign.toNat + decimalLength d + 1) (by assumption)
        (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption))
        hge1e4 (by omega) hd2 (by omega) (by omega) hlen
        (by rw [show sign.toNat + decimalLength d + 1 - decimalLength d = sign.toNat + 1 by omega])
        (by assumption) (by rw [‹rb1.x1 = _›]; decide) (by assumption) (by assumption)
        (by assumption) (by assumption)
        (by rw [‹rb1.x12 = _›, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (by rw [‹rb1.x13 = _›]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat])
        (by rw [‹rb1.x14 = _›, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (by rw [‹rb1.x15 = _›]; exact wm_const_div1e4)
        (by rw [‹rb1.x16 = _›]; decide)
        (by rw [‹rb1.x17 = _›]; exact wm_const_div100)
        (by assumption) (by assumption))

end CaseStudies.Ryu.Proofs.V2.Format32Pretty

end
