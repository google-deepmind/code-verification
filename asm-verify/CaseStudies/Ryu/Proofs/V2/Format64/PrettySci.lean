/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import CaseStudies.Ryu.Proofs.V2.Format64.Join
public import CaseStudies.Ryu.Proofs.Shared.Format64.PrettyLemmas
public import CaseStudies.Ryu.Proofs.V2.Format64.PrettyEpi

/-!
# `ryu::pretty::format64`: Scientific-Notation Layout (`CaseStudies.Ryu.Proofs.Format64.PrettySci`)

- **Role:** `Role::Proof` (untrusted).
- **Exports:** `f64pretty_case4` — Layout 4 (`decimalLength d + k < -4 ∨ 16 < decimalLength d + k`)
  from `f64J3Off` (`+0x708`) through one-digit (`+0x844`) and long-mantissa (`+0x870`) `e` notation
  and exponent dispatch (`c4_d1` / `c4_d2`).
-/

public section

set_option autoImplicit false

namespace CaseStudies.Ryu.Proofs.V2.Format64Pretty
open CaseStudies.Ryu CaseStudies.Ryu.Format64Pretty CaseStudies.Ryu.Proofs.V2

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

private theorem mov_w_ofNat (n : Nat) (hn : n < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)))) =
      BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate_eq_setWidth, BitVec.toNat_ofNat]; omega

private theorem c4_addneg (a : Nat) (k : Int) (m : Nat) (h : (a : Int) + k = -(m : Int)) :
    BitVec.ofNat 64 a + BitVec.ofInt 64 k = -BitVec.ofNat 64 m := by
  rw [show BitVec.ofNat 64 a = BitVec.ofInt 64 (a : Int) from (BitVec.ofInt_natCast _ _).symm,
    ← BitVec.ofInt_add, h, BitVec.ofInt_neg, BitVec.ofInt_natCast]

private theorem c4_addpos (a : Nat) (k : Int) (c : Nat) (h : (a : Int) + k = c) :
    BitVec.ofNat 64 a + BitVec.ofInt 64 k = BitVec.ofNat 64 c := by
  rw [show BitVec.ofNat 64 a = BitVec.ofInt 64 (a : Int) from (BitVec.ofInt_natCast _ _).symm,
    ← BitVec.ofInt_add, h, BitVec.ofInt_natCast]

private theorem writeSlice_getElem? (bs src : List (BitVec 8)) (o j : Nat)
    (h : o + src.length ≤ bs.length) :
    (writeSlice bs o src)[j]? =
      if o ≤ j ∧ j < o + src.length then src[j - o]? else bs[j]? := by
  unfold writeSlice
  simp only [List.getElem?_append, List.length_append, List.length_take, List.getElem?_take,
    List.getElem?_drop]
  rw [Nat.min_eq_left (by omega)]
  repeat' split
  all_goals first | rfl | omega | (congr 1; omega)

/-- Long-mantissa stores: `buf[o+1..] = a :: rest` becomes `a . rest e` at `buf[o..]`. -/
private theorem c4_join (bs : List (BitVec 8)) (a : BitVec 8) (rest : List (BitVec 8)) (o : Nat)
    (h : o + rest.length + 3 ≤ bs.length) :
    writeSlice (writeSlice (writeSlice (writeSlice bs (o + 1) (a :: rest))
        (o + 1) [46#8]) o [a]) (o + rest.length + 2) [101#8] =
      writeSlice bs o (a :: 46#8 :: rest ++ [101#8]) := by
  apply List.ext_getElem?
  intro j
  have l1 : (writeSlice bs (o + 1) (a :: rest)).length = bs.length :=
    writeSlice_length (by simp; omega)
  have l2 : (writeSlice (writeSlice bs (o + 1) (a :: rest)) (o + 1) [46#8]).length =
      bs.length := by rw [writeSlice_length (by simp; omega), l1]
  have l3 : (writeSlice (writeSlice (writeSlice bs (o + 1) (a :: rest)) (o + 1) [46#8])
      o [a]).length = bs.length := by rw [writeSlice_length (by simp; omega), l2]
  rw [writeSlice_getElem? _ _ _ _ (by simp; omega), writeSlice_getElem? _ _ _ _ (by simp; omega),
    writeSlice_getElem? _ _ _ _ (by simp; omega), writeSlice_getElem? _ _ _ _ (by simp; omega),
    writeSlice_getElem? _ _ _ _ (by simp; omega)]
  simp only [List.length_cons, List.length_nil, List.length_append, List.getElem?_cons,
    List.getElem?_append]
  repeat' split
  all_goals first | rfl | omega | (congr 1; omega) | simp_all | skip

private theorem c4_negfacts (m : Nat) (hm : m < 1000) :
    (-BitVec.ofNat 64 m).slt 1#64 = true ∧ 1#64 - -BitVec.ofNat 64 m = BitVec.ofNat 64 (m + 1) ∧
      (-BitVec.ofNat 64 m - 1#64) >>> 63 = BitVec.ofNat 64 1 := by
  refine ⟨?_, by bv_omega, by bv_omega⟩
  rw [show -BitVec.ofNat 64 m = BitVec.ofInt 64 (-(m : Int)) by
    rw [BitVec.ofInt_neg, BitVec.ofInt_natCast]]
  simp only [BitVec.slt, BitVec.toInt_ofInt]
  have : (1#64).toInt = 1 := by decide
  rw [this]
  simp only [Int.bmod_def, decide_eq_true_eq]
  split <;> omega

private theorem c4_posfacts (c : Nat) (h1 : 17 ≤ c) (hc : c < 1000) :
    (BitVec.ofNat 64 c).slt 1#64 = false ∧ BitVec.ofNat 64 c - 1#64 = BitVec.ofNat 64 (c - 1) ∧
      BitVec.ofNat 64 (c - 1) >>> 63 = BitVec.ofNat 64 0 := by
  refine ⟨?_, by bv_omega, by bv_omega⟩
  rw [show BitVec.ofNat 64 c = BitVec.ofInt 64 (c : Int) from (BitVec.ofInt_natCast _ _).symm]
  simp only [BitVec.slt, BitVec.toInt_ofInt]
  have : (1#64).toInt = 1 := by decide
  rw [this]
  simp only [Int.bmod_def, decide_eq_false_iff_not]
  split <;> omega

/-- `format64 + 0x83c`, one-digit mantissa: `d`, `'e'`, optional `'-'` (`q = 1`), then `c4_d1`. -/
theorem c4_m1 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId))
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (d : Nat) (k : Int) (e q : Nat) (x19v x21v : BitVec 64)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 64#64)
    (hhi : F64Hi rb0 rb)
    (hx0 : rb.x0 = buf)
    (hx8 : rb.x8 = BitVec.ofNat 64 d)
    (hx20 : rb.x20 = BitVec.ofNat 64 sign.toNat)
    (hx22 : rb.x22 = BitVec.ofNat 64 (decimalLength d))
    (hx19 : rb.x19 = x19v)
    (hx21 : rb.x21 = x21v)
    (hbuf : F64Buf buf bs sign) (hd : d < 10) (hq : q ≤ 1)
    (hx21q : x21v >>> 63 = BitVec.ofNat 64 q) (he : e < 1000)
    (hneg : q = 1 → x19v.slt 1#64 = true ∧ 1#64 - x19v = BitVec.ofNat 64 e)
    (hpos : q = 0 → x19v.slt 1#64 = false ∧ x21v = BitVec.ofNat 64 e)
    (hlay : signBytes sign ++ (([BitVec.ofNat 8 (48 + d), 101#8] ++ List.replicate q 45#8) ++
      digitsToAscii (natToDigits10 e)) = ryuLayout64 sign d k) :
    Reaches onExit (pl.atomAddr format64AtomId + 0x83c#64)
      (Format64Ctx onExit pl mm wm ∗ regsOwn rb ∗ f64Frame rb0 ∗ ptsTo buf .full bs)
      (f64ExitPost rb0 buf (ryuLayout64 sign d k)) := by
  obtain ⟨hlen, hbnd, hsg⟩ := hbuf
  obtain ⟨h25, h26, h27, h28, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := hhi
  have hrb : ryuBufferBytes = 24 := rfl
  have hsg1 : sign.toNat ≤ 1 := by cases sign <;> simp
  have hn := decimalLength_lt hd
  have h3 : (if e < 10 then 1 else if e < 100 then 2 else 3) ≤ 3 := by
    split <;> (try split) <;> omega
  have hor : BitVec.ofNat 64 sign.toNat ||| 2#64 = BitVec.ofNat 64 (sign.toNat + 2) := by
    cases sign <;> rfl
  have hdb : BitVec.truncate 8
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 d) + BitVec.truncate 32 48#64)) =
      BitVec.ofNat 8 (48 + d) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.truncate_eq_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h101 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 101#64)) = 101#8 := by
    decide
  have h45 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 45#64)) = 45#8 := by
    decide
  dsimp only [Format64Ctx]
  norm_regs
  rw [hx0, hx8, hx20, hx22, hx19, hx21, hsp, hn]
  set_option atomsep.stepper.symWriteSlice true in
  sym_steps! to 0x85c
  have hwl1 : (writeSlice bs sign.toNat [BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.ofNat 64 d) + BitVec.truncate 32 48#64))]).length = 24 := by
    rw [writeSlice_length (by simp; omega), hlen, hrb]
  set_option atomsep.stepper.symWriteSlice true in
  sym_steps! to 0x864
  rw [hdb, h101, hor,
    show sign.toNat + 1 = sign.toNat + [BitVec.ofNat 8 (48 + d)].length from rfl,
    write_append _ _ _ _ (by simp; omega),
    show [BitVec.ofNat 8 (48 + d)] ++ [101#8] = [BitVec.ofNat 8 (48 + d), 101#8] from rfl]
  have hwl2 : (writeSlice bs sign.toNat [BitVec.ofNat 8 (48 + d), 101#8]).length = 24 := by
    rw [writeSlice_length (by simp; omega), hlen, hrb]
  rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
  · obtain ⟨cs, hx10⟩ := hpos rfl
    sym_branch hlt
    sym_steps to 0x8cc
    set_option atomsep.symexec.lintX30 false in
    sym_generalize_regs rb1 keeping [sp, x8, x9, x10, x21, x25, x26, x27, x28,
        v8, v9, v10, v11, v12, v13, v14, v15]
      as [hsp1, hx8_1, hx9_1, hx10_1, hx21_1, h25_1, h26_1, h27_1, h28_1,
          hv8_1, hv9_1, hv10_1, hv11_1, hv12_1, hv13_1, hv14_1, hv15_1]
    refine Reaches.mono_pre (by dsimp only [Format64Ctx]; sep_perm)
      (c4_d1 onExit pl mm wm rb0 rb1 buf bs [BitVec.ofNat 8 (48 + d), 101#8]
        sign d k e 2 0 x21v hsp0 hsp1
        ⟨by rw [h25_1, h25], by rw [h26_1, h26], by rw [h27_1, h27], by rw [h28_1, h28],
         by rw [hv8_1, hv8], by rw [hv9_1, hv9], by rw [hv10_1, hv10], by rw [hv11_1, hv11],
         by rw [hv12_1, hv12], by rw [hv13_1, hv13], by rw [hv14_1, hv14], by rw [hv15_1, hv15]⟩
        hx8_1 hx9_1 (by rw [hx10_1]; exact hx10) hx21_1 (by omega) hx21q rfl
        ⟨hlen, hbnd, hsg⟩ he (by simp; omega) (by simpa using hlay))
  · obtain ⟨cs, hx10⟩ := hneg rfl
    sym_branch hlt
    set_option atomsep.stepper.symWriteSlice true in
    sym_steps! to 0x8cc
    set_option atomsep.symexec.lintX30 false in
    sym_generalize_regs rb1 keeping [sp, x8, x9, x10, x21, x25, x26, x27, x28,
        v8, v9, v10, v11, v12, v13, v14, v15]
      as [hsp1, hx8_1, hx9_1, hx10_1, hx21_1, h25_1, h26_1, h27_1, h28_1,
          hv8_1, hv9_1, hv10_1, hv11_1, hv12_1, hv13_1, hv14_1, hv15_1]
    refine Reaches.mono_pre ?_
      (c4_d1 onExit pl mm wm rb0 rb1 buf bs ([BitVec.ofNat 8 (48 + d), 101#8] ++ [45#8])
        sign d k e 2 1 x21v hsp0 hsp1
        ⟨by rw [h25_1, h25], by rw [h26_1, h26], by rw [h27_1, h27], by rw [h28_1, h28],
         by rw [hv8_1, hv8], by rw [hv9_1, hv9], by rw [hv10_1, hv10], by rw [hv11_1, hv11],
         by rw [hv12_1, hv12], by rw [hv13_1, hv13], by rw [hv14_1, hv14], by rw [hv15_1, hv15]⟩
        hx8_1 (by rw [hx9_1]; simp)
        (by rw [hx10_1]; exact hx10) hx21_1 (by omega) hx21q rfl
        ⟨hlen, hbnd, hsg⟩ he (by simp; omega) (by simpa using hlay))
    dsimp only [Format64Ctx]
    rw [h45, show sign.toNat + 2 = sign.toNat + [BitVec.ofNat 8 (48 + d), 101#8].length from rfl,
      write_append _ _ _ _ (by simp; omega)]
    sep_perm

/-- `format64 + 0x83c`, long mantissa (`10 ≤ d`): `write_mantissa_long` at `sign + 1`, move first
    digit to `sign`, store `'.'` and `'e'`, optional `'-'`, then `c4_d2`. -/
theorem c4_m2 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId))
    (hven : pl.veneerAt format64AtomId 0x884 = none)
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (d : Nat) (k : Int) (e q : Nat) (x19v x21v : BitVec 64)
    (a : BitVec 8) (rest : List (BitVec 8))
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 64#64)
    (hhi : F64Hi rb0 rb)
    (hx0 : rb.x0 = buf)
    (hx8 : rb.x8 = BitVec.ofNat 64 d)
    (hx20 : rb.x20 = BitVec.ofNat 64 sign.toNat)
    (hx22 : rb.x22 = BitVec.ofNat 64 (decimalLength d))
    (hx19 : rb.x19 = x19v)
    (hx21 : rb.x21 = x21v)
    (hbuf : F64Buf buf bs sign) (hd : d < 10 ^ 17) (hd10 : 10 ≤ d) (hq : q ≤ 1)
    (hdig : digitsOf d = a :: rest)
    (hx21q : x21v >>> 63 = BitVec.ofNat 64 q) (he : e < 1000)
    (hneg : q = 1 → x19v.slt 1#64 = true ∧ 1#64 - x19v = BitVec.ofNat 64 e)
    (hpos : q = 0 → x19v.slt 1#64 = false ∧ x21v = BitVec.ofNat 64 e)
    (hpl : sign.toNat + decimalLength d + 2 + q +
      (if e < 10 then 1 else if e < 100 then 2 else 3) ≤ 24)
    (hlay : signBytes sign ++ ((a :: 46#8 :: rest ++ [101#8] ++ List.replicate q 45#8) ++
      digitsToAscii (natToDigits10 e)) = ryuLayout64 sign d k) :
    Reaches onExit (pl.atomAddr format64AtomId + 0x83c#64)
      (Format64Ctx onExit pl mm wm ∗ regsOwn rb ∗ f64Frame rb0 ∗ ptsTo buf .full bs)
      (f64ExitPost rb0 buf (ryuLayout64 sign d k)) := by
  obtain ⟨hlen, hbnd, hsg⟩ := hbuf
  obtain ⟨h25, h26, h27, h28, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := hhi
  have hrb : ryuBufferBytes = 24 := rfl
  have hsg1 : sign.toNat ≤ 1 := by cases sign <;> simp
  have hn17 := decimalLength_le_17 hd
  have hn2 : 2 ≤ decimalLength d := by
    rw [decimalLength_ge hd10]; have := decimalLength_pos (d / 10); omega
  have hal2 : (a :: rest).length = decimalLength d := by
    rw [← hdig, digitsOf_length]
  have hrl : rest.length + 1 = decimalLength d := by simpa using hal2
  have h3 : (if e < 10 then 1 else if e < 100 then 2 else 3) ≤ 3 := by
    split <;> (try split) <;> omega
  have hpre6 : sign.toNat + 1 + decimalLength d ≤ ryuBufferBytes := by
    split at hpl <;> (try split at hpl) <;> omega
  have h46 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 46#64)) = 46#8 := by decide
  have h101 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 101#64)) = 101#8 := by decide
  have h45 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 45#64)) = 45#8 := by decide
  have hven' : pl.veneerAt format64Atom.id 0x884 = none := hven
  dsimp only [Format64Ctx, f64Frame]
  refine Reaches.mono_pre (by sep_perm)
    (Reaches_ptsTo_va_bound (ptr := rb0.sp - 64#64) (dq := .full)
      (bs := Arm64.leBytes64 rb0.x29)
      (by intro h; have := congrArg List.length h; simp at this) fun hva => ?_)
  have hsp64 : 64 ≤ rb0.sp.toNat := by
    by_cases hlt : 64 ≤ rb0.sp.toNat
    · exact hlt
    · exfalso
      have hsub : (rb0.sp - 64#64).toNat = 2 ^ 64 + rb0.sp.toNat - 64 := by
        rw [BitVec.toNat_sub]; have := rb0.sp.isLt; simp; omega
      have huva : USER_VA_LIMIT = 2 ^ 48 := rfl
      simp at hva; omega
  have hrbsp_mod : (rb0.sp - 64#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by show (64#64).toNat ≤ rb0.sp.toNat; simp; omega)]
    simp; omega
  norm_regs
  rw [hx0, hx8, hx20, hx22, hx19, hx21, hsp]
  sym_steps
  sym_branch hne1
  · sym_steps to 0x884
    have harg : buf + (BitVec.ofNat 64 sign.toNat + BitVec.ofNat 64 (decimalLength d)) + 1#64 =
        buf + BitVec.ofNat 64 (sign.toNat + 1 + decimalLength d) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
    rw [harg]
    sym_call (wm.wm_ok buf bs d (sign.toNat + 1))
    have hcs_wm := hcs
    have hdig' : digitsToAscii (natToDigits10 d) = a :: rest := hdig
    rw [hdig']
    have hwl1 : (writeSlice bs (sign.toNat + 1) (a :: rest)).length = 24 := by
      rw [writeSlice_length (by rw [hal2]; omega), hlen, hrb]
    set_option atomsep.stepper.symWriteSlice true in
    sym_steps! to 0x898
    have hld : readSlice (writeSlice bs (sign.toNat + 1) (a :: rest)) (sign.toNat + 1) 1 = [a] := by
      have hlen_r : (readSlice (writeSlice bs (sign.toNat + 1) (a :: rest)) (sign.toNat + 1) 1).length = 1 := by
        simp [readSlice, hwl1]; omega
      apply List.ext_getElem (by simpa using hlen_r)
      intro j hj1 _
      have hj0 : j = 0 := by omega
      subst hj0
      have hgd := getD_readSlice (writeSlice bs (sign.toNat + 1) (a :: rest)) (sign.toNat + 1) 1 0 0#8 (by omega)
      rw [getD_writeSlice _ _ _ _ _ (by rw [hal2]; omega)] at hgd
      simp only [Nat.add_zero,
        show sign.toNat + 1 ≤ sign.toNat + 1 ∧ sign.toNat + 1 < sign.toNat + 1 + (a :: rest).length
          by rw [hal2]; omega,
        and_self, ↓reduceIte, Nat.sub_self, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        Option.getD_some, List.getElem?_eq_getElem hj1] at hgd
      exact hgd
    rw [hld]
    have ha8 : BitVec.truncate 8 (BitVec.zeroExtend 64 a) = a := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]
    have hgd_a : ([a] : List (BitVec 8)).getD 0 0#8 = a := rfl
    set_option atomsep.stepper.symWriteSlice true in
    sym_steps! to 0x8a4
    have hwl2 : (writeSlice (writeSlice bs (sign.toNat + 1) (a :: rest))
        (sign.toNat + 1) [46#8]).length = 24 := by
      rw [writeSlice_length (by simp; omega), hwl1]
    rw [h46]
    set_option atomsep.stepper.symWriteSlice true in
    sym_steps! to 0x8ac
    try rw [hgd_a]
    try rw [ha8]
    have hwl3 : (writeSlice (writeSlice (writeSlice bs (sign.toNat + 1) (a :: rest))
        (sign.toNat + 1) [46#8]) sign.toNat [a]).length = 24 := by
      rw [writeSlice_length (by simp; omega), hwl2]
    set_option atomsep.stepper.symWriteSlice true in
    sym_steps! to 0x8b0
    rw [h101,
      show (BitVec.ofNat 64 sign.toNat + BitVec.ofNat 64 (decimalLength d)).toNat + 1 =
          sign.toNat + rest.length + 2 by
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
      c4_join bs a rest sign.toNat (by omega)]
    have hJl : (a :: 46#8 :: rest ++ [101#8]).length = decimalLength d + 2 := by simp; omega
    have hwl4 : (writeSlice bs sign.toNat (a :: 46#8 :: rest ++ [101#8])).length = 24 := by
      rw [writeSlice_length (by rw [hJl]; omega), hlen, hrb]
    have hx8v : BitVec.ofNat 64 sign.toNat + BitVec.ofNat 64 (decimalLength d + 2) =
        BitVec.ofNat 64 (sign.toNat + (decimalLength d + 2)) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
    rw [hx8v]
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
    · obtain ⟨cs, hx10⟩ := hpos rfl
      sym_branch hlt
      sym_steps to 0x91c
      set_option atomsep.symexec.lintX30 false in
      sym_generalize_regs rb1 keeping [sp, x8, x9, x10, x21, x25, x26, x27, x28,
          v8, v9, v10, v11, v12, v13, v14, v15]
        as [hsp1, hx8_1, hx9_1, hx10_1, hx21_1, h25_1, h26_1, h27_1, h28_1,
            hv8_1, hv9_1, hv10_1, hv11_1, hv12_1, hv13_1, hv14_1, hv15_1]
      refine Reaches.mono_pre (by dsimp only [Format64Ctx, f64Frame]; sep_perm)
        (c4_d2 onExit pl mm wm rb0 rb1 buf bs (a :: 46#8 :: rest ++ [101#8])
          sign d k e (decimalLength d + 2) 0 x21v hsp0 hsp1
          ⟨by rw [h25_1, h25], by rw [h26_1, h26], by rw [h27_1, h27], by rw [h28_1, h28],
           by rw [hv8_1]; exact hcs_wm.d8_eq.trans hv8,
           by rw [hv9_1]; exact hcs_wm.d9_eq.trans hv9,
           by rw [hv10_1]; exact hcs_wm.d10_eq.trans hv10,
           by rw [hv11_1]; exact hcs_wm.d11_eq.trans hv11,
           by rw [hv12_1]; exact hcs_wm.d12_eq.trans hv12,
           by rw [hv13_1]; exact hcs_wm.d13_eq.trans hv13,
           by rw [hv14_1]; exact hcs_wm.d14_eq.trans hv14,
           by rw [hv15_1]; exact hcs_wm.d15_eq.trans hv15⟩
          hx8_1 (by rw [hx9_1, hJl])
          (by rw [hx10_1]; exact hx10) hx21_1 (by omega) hx21q (by rw [hJl])
          ⟨hlen, hbnd, hsg⟩ he (by rw [hJl]; omega) (by simpa using hlay))
    · obtain ⟨cs, hx10⟩ := hneg rfl
      sym_branch hlt
      set_option atomsep.stepper.symWriteSlice true in
      sym_steps! to 0x91c
      set_option atomsep.symexec.lintX30 false in
      sym_generalize_regs rb1 keeping [sp, x8, x9, x10, x21, x25, x26, x27, x28,
          v8, v9, v10, v11, v12, v13, v14, v15]
        as [hsp1, hx8_1, hx9_1, hx10_1, hx21_1, h25_1, h26_1, h27_1, h28_1,
            hv8_1, hv9_1, hv10_1, hv11_1, hv12_1, hv13_1, hv14_1, hv15_1]
      refine Reaches.mono_pre ?_
        (c4_d2 onExit pl mm wm rb0 rb1 buf bs ((a :: 46#8 :: rest ++ [101#8]) ++ [45#8])
          sign d k e (decimalLength d + 2) 1 x21v hsp0 hsp1
          ⟨by rw [h25_1, h25], by rw [h26_1, h26], by rw [h27_1, h27], by rw [h28_1, h28],
           by rw [hv8_1]; exact hcs_wm.d8_eq.trans hv8,
           by rw [hv9_1]; exact hcs_wm.d9_eq.trans hv9,
           by rw [hv10_1]; exact hcs_wm.d10_eq.trans hv10,
           by rw [hv11_1]; exact hcs_wm.d11_eq.trans hv11,
           by rw [hv12_1]; exact hcs_wm.d12_eq.trans hv12,
           by rw [hv13_1]; exact hcs_wm.d13_eq.trans hv13,
           by rw [hv14_1]; exact hcs_wm.d14_eq.trans hv14,
           by rw [hv15_1]; exact hcs_wm.d15_eq.trans hv15⟩
          hx8_1 (by rw [hx9_1]; simp only [List.length_append, List.length_singleton, hJl, Nat.add_assoc])
          (by rw [hx10_1]; exact hx10) hx21_1 (by omega) hx21q
          (by simp only [List.length_append, List.length_singleton, hJl])
          ⟨hlen, hbnd, hsg⟩ he
          (by simp only [List.length_append, List.length_singleton, hJl]; omega)
          (by simpa using hlay))
      dsimp only [Format64Ctx, f64Frame]
      rw [h45, show sign.toNat + (decimalLength d + 2) =
          sign.toNat + (a :: 46#8 :: rest ++ [101#8]).length by rw [hJl],
        write_append _ _ _ _ (by rw [hJl]; simp; omega)]
      sep_perm
  · exfalso
    by_cases h1 : BitVec.truncate 32 (BitVec.ofNat 64 (decimalLength d)) = BitVec.truncate 32 1#64
    · have := congrArg BitVec.toNat h1
      simp [BitVec.truncate_eq_setWidth, BitVec.toNat_ofNat] at this; omega
    · have : (BitVec.truncate 32 (BitVec.ofNat 64 (decimalLength d)) != BitVec.truncate 32 1#64) = true :=
        bne_iff_ne.mpr h1
      rw [this] at hne1; exact Bool.noConfusion hne1

/-- Layout 4 (`decimalLength d + k < -4 ∨ 16 < decimalLength d + k`) from `f64J3Off` (`+0x708`). -/
theorem f64pretty_case4 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId))
    (hven : pl.veneerAt format64AtomId 0x884 = none)
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (d : Nat) (k : Int)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 64#64)
    (hhi : F64Hi rb0 rb)
    (hx8 : rb.x8 = BitVec.ofNat 64 d)
    (hx9 : rb.x9 = BitVec.ofNat 64 (decimalLength d))
    (hx21 : rb.x21 = (BitVec.ofInt 32 k).setWidth 64)
    (hx20 : rb.x20 = BitVec.ofNat 64 sign.toNat)
    (hx0 : rb.x0 = buf)
    (hbuf : F64Buf buf bs sign)
    (hd : d < 10 ^ 17) (hk1 : -324 ≤ k) (hk2 : k ≤ 308)
    (hkk : (decimalLength d : Int) + k < -4 ∨ 16 < (decimalLength d : Int) + k) :
    Reaches onExit (pl.atomAddr format64AtomId + f64J3Off)
      (Format64Ctx onExit pl mm wm ∗ regsOwn rb ∗ f64Frame rb0 ∗ ptsTo buf .full bs)
      (f64ExitPost rb0 buf (ryuLayout64 sign d k)) := by
  have hn17 := decimalLength_le_17 hd
  have hn1 := decimalLength_pos d
  have hm_w := mov_w_ofNat (decimalLength d) (by omega)
  have hs := t_sext k (by omega) (by omega)
  have hsg1 : sign.toNat ≤ 1 := by cases sign <;> simp
  obtain ⟨h25, h26, h27, h28, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := hhi
  dsimp only [Format64Ctx]
  norm_regs
  rw [hx8, hx9, hx21, hx20, hx0, hsp]
  rcases hkk with hA | hB
  · obtain ⟨m, hm⟩ : ∃ m : Nat, (decimalLength d : Int) + k = -(m : Int) :=
      ⟨(-((decimalLength d : Int) + k)).toNat, by omega⟩
    have hkv := c4_addneg _ _ _ hm
    have hbit31 : ((BitVec.setWidth 64 (BitVec.ofInt 32 k)).getLsbD 31) = true := by
      have := t_bit31 k (by omega) (by omega)
      simp only [show k < 0 by omega, decide_true, beq_iff_eq] at this
      exact this
    sym_steps to 0x710
    rw [hm_w, hs, hkv]
    sym_branch hbr31
    sym_steps
    sym_branch hbr16
    · sym_steps
      sym_branch hbr5
      · obtain ⟨n1, n2, n3⟩ := c4_negfacts m (by omega)
        set_option atomsep.symexec.lintX30 false in
        sym_generalize_regs rb1 keeping [sp, x0, x8, x19, x20, x21, x22, x25, x26, x27, x28,
            v8, v9, v10, v11, v12, v13, v14, v15]
          as [hsp1, hx0_1, hx8_1, hx19_1, hx20_1, hx21_1, hx22_1, h25_1, h26_1, h27_1, h28_1,
              hv8_1, hv9_1, hv10_1, hv11_1, hv12_1, hv13_1, hv14_1, hv15_1]
        have hhi1 : F64Hi rb0 rb1 :=
          ⟨by rw [h25_1, h25], by rw [h26_1, h26], by rw [h27_1, h27], by rw [h28_1, h28],
           by rw [hv8_1, hv8], by rw [hv9_1, hv9], by rw [hv10_1, hv10], by rw [hv11_1, hv11],
           by rw [hv12_1, hv12], by rw [hv13_1, hv13], by rw [hv14_1, hv14], by rw [hv15_1, hv15]⟩
        by_cases hd1 : d < 10
        · have hn := decimalLength_lt hd1
          have hlay : signBytes sign ++
              (([BitVec.ofNat 8 (48 + d), 101#8] ++ List.replicate 1 45#8) ++
                digitsToAscii (natToDigits10 (m + 1))) = ryuLayout64 sign d k := by
            rw [layout_case4a sign d k hn (Or.inl hA), expBytes,
              ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
              show k.natAbs = m + 1 by omega, digitsOf, natToDigits10_lt hd1]
            rfl
          refine Reaches.mono_pre (by dsimp only [Format64Ctx]; sep_perm)
            (c4_m1 onExit pl mm wm rb0 rb1 buf bs sign d k (m + 1) 1
              (-BitVec.ofNat 64 m) (-BitVec.ofNat 64 m - 1#64) hsp0 hsp1 hhi1
              hx0_1 hx8_1 hx20_1 hx22_1 hx19_1 hx21_1 hbuf hd1 (by omega) n3 (by omega)
              (fun _ => ⟨n1, n2⟩) (fun h => absurd h (by omega)) hlay)
        · have hd10 : 10 ≤ d := by omega
          obtain ⟨a, rest, hdig⟩ : ∃ a rest, digitsOf d = a :: rest := by
            match h : digitsOf d with
            | [] => exact absurd h (digitsOf_ne_nil d)
            | a :: rest => exact ⟨a, rest, rfl⟩
          have hl := digitsOf_length d; rw [hdig] at hl
          have hn2 : 2 ≤ decimalLength d := by
            rw [decimalLength_ge hd10]; have := decimalLength_pos (d / 10); omega
          have hr : rest ≠ [] := by rintro rfl; simp at hl; omega
          have hlay : signBytes sign ++
              ((a :: 46#8 :: rest ++ [101#8] ++ List.replicate 1 45#8) ++
                digitsToAscii (natToDigits10 (m + 1))) = ryuLayout64 sign d k := by
            rw [layout_case4b sign d k a rest hdig hr (Or.inl hA), expBytes,
              ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
              show ((decimalLength d : Int) + k - 1).natAbs = m + 1 by omega]
            simp only [List.append_assoc, List.cons_append, List.nil_append, List.replicate]
          have h3 : (if m + 1 < 10 then 1 else if m + 1 < 100 then 2 else 3) ≤ 3 := by
            split <;> (try split) <;> omega
          refine Reaches.mono_pre (by dsimp only [Format64Ctx]; sep_perm)
            (c4_m2 onExit pl mm wm hven rb0 rb1 buf bs sign d k (m + 1) 1
              (-BitVec.ofNat 64 m) (-BitVec.ofNat 64 m - 1#64) a rest hsp0 hsp1 hhi1
              hx0_1 hx8_1 hx20_1 hx22_1 hx19_1 hx21_1 hbuf hd hd10 (by omega) hdig n3 (by omega)
              (fun _ => ⟨n1, n2⟩) (fun h => absurd h (by omega)) (by omega) hlay)
      · exfalso
        simp only [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat,
          decide_eq_false_iff_not] at hbr5
        omega
    · exfalso
      simp only [BitVec.le_def, BitVec.toNat_sub, BitVec.toNat_neg, BitVec.toNat_ofNat,
        decide_eq_false_iff_not] at hbr16
      omega
  · obtain ⟨c, hc⟩ : ∃ c : Nat, (decimalLength d : Int) + k = (c : Int) :=
      ⟨((decimalLength d : Int) + k).toNat, by omega⟩
    have hkv := c4_addpos _ _ _ hc
    have hbit31 : ((BitVec.setWidth 64 (BitVec.ofInt 32 k)).getLsbD 31) = false := by
      have := t_bit31 k (by omega) (by omega)
      simp only [show ¬ k < 0 by omega, decide_false] at this
      cases h : (BitVec.setWidth 64 (BitVec.ofInt 32 k)).getLsbD 31
      · rfl
      · rw [h] at this; exact Bool.noConfusion this
    sym_steps to 0x710
    rw [hm_w, hs, hkv]
    sym_branch hbr31
    sym_steps
    sym_branch hbr17
    · sym_steps
      sym_branch hbr16
      · sym_steps
        sym_branch hbr5
        · obtain ⟨p1, p2, p3⟩ := c4_posfacts c (by omega) (by omega)
          rw [p2]
          set_option atomsep.symexec.lintX30 false in
          sym_generalize_regs rb1 keeping [sp, x0, x8, x19, x20, x21, x22, x25, x26, x27, x28,
              v8, v9, v10, v11, v12, v13, v14, v15]
            as [hsp1, hx0_1, hx8_1, hx19_1, hx20_1, hx21_1, hx22_1, h25_1, h26_1, h27_1, h28_1,
                hv8_1, hv9_1, hv10_1, hv11_1, hv12_1, hv13_1, hv14_1, hv15_1]
          have hhi1 : F64Hi rb0 rb1 :=
            ⟨by rw [h25_1, h25], by rw [h26_1, h26], by rw [h27_1, h27], by rw [h28_1, h28],
             by rw [hv8_1, hv8], by rw [hv9_1, hv9], by rw [hv10_1, hv10], by rw [hv11_1, hv11],
             by rw [hv12_1, hv12], by rw [hv13_1, hv13], by rw [hv14_1, hv14], by rw [hv15_1, hv15]⟩
          by_cases hd1 : d < 10
          · have hn := decimalLength_lt hd1
            have hlay : signBytes sign ++
                (([BitVec.ofNat 8 (48 + d), 101#8] ++ List.replicate 0 45#8) ++
                  digitsToAscii (natToDigits10 (c - 1))) = ryuLayout64 sign d k := by
              rw [layout_case4a sign d k hn (Or.inr hB), expBytes,
                ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
                show k.natAbs = c - 1 by omega, digitsOf, natToDigits10_lt hd1]
              rfl
            refine Reaches.mono_pre (by dsimp only [Format64Ctx]; sep_perm)
              (c4_m1 onExit pl mm wm rb0 rb1 buf bs sign d k (c - 1) 0
                (BitVec.ofNat 64 c) (BitVec.ofNat 64 (c - 1)) hsp0 hsp1 hhi1
                hx0_1 hx8_1 hx20_1 hx22_1 hx19_1 hx21_1 hbuf hd1 (by omega) p3 (by omega)
                (fun h => absurd h (by omega)) (fun _ => ⟨p1, rfl⟩) hlay)
          · have hd10 : 10 ≤ d := by omega
            obtain ⟨a, rest, hdig⟩ : ∃ a rest, digitsOf d = a :: rest := by
              match h : digitsOf d with
              | [] => exact absurd h (digitsOf_ne_nil d)
              | a :: rest => exact ⟨a, rest, rfl⟩
            have hl := digitsOf_length d; rw [hdig] at hl
            have hn2 : 2 ≤ decimalLength d := by
              rw [decimalLength_ge hd10]; have := decimalLength_pos (d / 10); omega
            have hr : rest ≠ [] := by rintro rfl; simp at hl; omega
            have hlay : signBytes sign ++
                ((a :: 46#8 :: rest ++ [101#8] ++ List.replicate 0 45#8) ++
                  digitsToAscii (natToDigits10 (c - 1))) = ryuLayout64 sign d k := by
              rw [layout_case4b sign d k a rest hdig hr (Or.inr hB), expBytes,
                ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
                show ((decimalLength d : Int) + k - 1).natAbs = c - 1 by omega]
              simp only [List.append_assoc, List.cons_append, List.nil_append, List.replicate]
            have h3 : (if c - 1 < 10 then 1 else if c - 1 < 100 then 2 else 3) ≤ 3 := by
              split <;> (try split) <;> omega
            refine Reaches.mono_pre (by dsimp only [Format64Ctx]; sep_perm)
              (c4_m2 onExit pl mm wm hven rb0 rb1 buf bs sign d k (c - 1) 0
                (BitVec.ofNat 64 c) (BitVec.ofNat 64 (c - 1)) a rest hsp0 hsp1 hhi1
                hx0_1 hx8_1 hx20_1 hx22_1 hx19_1 hx21_1 hbuf hd hd10 (by omega) hdig p3 (by omega)
                (fun h => absurd h (by omega)) (fun _ => ⟨p1, rfl⟩) (by omega) hlay)
        · exfalso
          simp only [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat,
            decide_eq_false_iff_not] at hbr5
          omega
      · exfalso
        simp only [BitVec.le_def, BitVec.toNat_sub, BitVec.toNat_ofNat,
          decide_eq_false_iff_not] at hbr16
        omega
    · exfalso
      have h17 : (17#64).sle (BitVec.ofNat 64 c) = true := by
        rw [show BitVec.ofNat 64 c = BitVec.ofInt 64 (c : Int) from (BitVec.ofInt_natCast _ _).symm]
        simp only [BitVec.sle, BitVec.toInt_ofInt, show (17#64).toInt = 17 by decide,
          Int.bmod_def, decide_eq_true_eq]
        split <;> omega
      rw [h17] at hbr17; simp at hbr17

end CaseStudies.Ryu.Proofs.V2.Format64Pretty

end
