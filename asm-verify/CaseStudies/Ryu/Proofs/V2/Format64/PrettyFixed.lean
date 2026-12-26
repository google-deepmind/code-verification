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
# `ryu::pretty::format64`: Fixed-Point Layouts 1 & 2 (`CaseStudies.Ryu.Proofs.Format64.PrettyFixed`)

- **Role:** `Role::Proof` (untrusted).
- **Exports:**
  - `f64pretty_case1` (`+0x708..+0x76c`): `ddd000.0` (`0 ≤ k`, `n + k ≤ 16`).
  - `f64pretty_case2` (`+0x708..+0x7c4`): `ddd.ddd` (`k < 0`, `0 < n + k ≤ 16`).
-/

public section

set_option autoImplicit false

namespace CaseStudies.Ryu.Proofs.V2.Format64Pretty
open CaseStudies.Ryu CaseStudies.Ryu.Format64Pretty CaseStudies.Ryu.Proofs.V2

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

private theorem sp_mod_from_va {sp : BitVec 64}
    (hsp0 : sp.toNat % 16 = 0)
    (hva : (sp - 64#64).toNat + (Arm64.leBytes64 (0#64)).length ≤ USER_VA_LIMIT) :
    (sp - 64#64).toNat % 16 = 0 := by
  have h64 : 64 ≤ sp.toNat := by
    by_cases hlt : 64 ≤ sp.toNat
    · exact hlt
    · exfalso
      have hsub : (sp - 64#64).toNat = 2 ^ 64 + sp.toNat - 64 := by
        rw [BitVec.toNat_sub]; have := sp.isLt; simp; omega
      have huva : USER_VA_LIMIT = 2 ^ 48 := rfl
      simp at hva; omega
  rw [BitVec.toNat_sub_of_le (by show (64#64).toNat ≤ sp.toNat; simp; omega)]
  simp; omega

private theorem mov_w_ofNat (n : Nat) (hn : n < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)))) =
      BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate_eq_setWidth, BitVec.toNat_ofNat]; omega

private theorem add_ofInt_eq_ofNat (a : Nat) (k : Int) (c : Nat) (h : (a : Int) + k = c) :
    BitVec.ofNat 64 a + BitVec.ofInt 64 k = BitVec.ofNat 64 c := by
  rw [show BitVec.ofNat 64 a = BitVec.ofInt 64 (a : Int) from (BitVec.ofInt_natCast _ _).symm,
    ← BitVec.ofInt_add, h, BitVec.ofInt_natCast]

/-! ## 1. Case 1: Plain Layout `ddd000.0` (`+0x708..+0x76c`) -/

/-- `format64 + 0x74c`: `strh ".0"` after the digits and zeros, `x0 = sign + L + 2`, epilogue. -/
private theorem c1_tail (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId))
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs body0 : List (BitVec 8))
    (sign : Bool) (d : Nat) (k : Int) (L : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 64#64)
    (hhi : F64Hi rb0 rb)
    (hx19 : rb.x19 = BitVec.ofNat 64 L)
    (hx20 : rb.x20 = BitVec.ofNat 64 sign.toNat)
    (hx23 : rb.x23 = buf)
    (hbuf : F64Buf buf bs sign) (hL : body0.length = L) (hL16 : L ≤ 16)
    (hlay : signBytes sign ++ (body0 ++ ascii!".0") = ryuLayout64 sign d k) :
    Reaches onExit (pl.atomAddr format64AtomId + 0x74c#64)
      (Format64Ctx onExit pl mm wm ∗ regsOwn rb ∗ f64Frame rb0 ∗
        ptsTo buf .full (writeSlice bs sign.toNat body0))
      (f64ExitPost rb0 buf (ryuLayout64 sign d k)) := by
  obtain ⟨hlen, hbnd, hsg⟩ := hbuf
  obtain ⟨h25, h26, h27, h28, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := hhi
  have hrb : ryuBufferBytes = 24 := rfl
  have hsg1 : sign.toNat ≤ 1 := by cases sign <;> simp
  have hwl : (writeSlice bs sign.toNat body0).length = 24 := by
    rw [writeSlice_length (by omega), hlen, hrb]
  dsimp only [Format64Ctx]
  norm_regs
  rw [hx19, hx20, hx23, hsp]
  have hadd : BitVec.ofNat 64 L + BitVec.ofNat 64 sign.toNat =
      BitVec.ofNat 64 (sign.toNat + L) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
  set_option atomsep.stepper.symWriteSlice true in
  sym_steps! to 0x754
  rw [hadd]
  set_option atomsep.stepper.symWriteSlice true in
  sym_steps! to 0x75c
  set_option atomsep.symexec.lintX30 false in
  sym_generalize_regs rbEpi keeping [sp, x0, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
    as [hspE, hx0E, h25E, h26E, h27E, h28E, hv8E, hv9E, hv10E, hv11E, hv12E, hv13E, hv14E, hv15E]
  refine Reaches.mono_pre ?_
    (f64_epi onExit pl mm wm rb0 rbEpi buf bs (body0 ++ ascii!".0")
      sign d k 0x75c#64 (by simp) hsp0 hspE
      ⟨by rw [h25E, h25], by rw [h26E, h26], by rw [h27E, h27], by rw [h28E, h28],
       by rw [hv8E, hv8], by rw [hv9E, hv9], by rw [hv10E, hv10], by rw [hv11E, hv11],
       by rw [hv12E, hv12], by rw [hv13E, hv13], by rw [hv14E, hv14], by rw [hv15E, hv15]⟩
      (by rw [hx0E]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega)
      ⟨hlen, hbnd, hsg⟩ hlay (by simp; omega))
  dsimp only [Format64Ctx]
  have h16 : Arm64.leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 12334#64))) =
      ascii!".0" := by decide
  rw [h16, show sign.toNat + L = sign.toNat + body0.length by omega,
    write_append _ _ _ _ (by simp; omega)]
  sep_perm

/-- `format64 + 0x738`: `'0'` padding loop, `x22 = pre.length + z` counting up to `x19 = L`. -/
private theorem c1_loop (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId))
    (rb0 : MachineRegs) (buf : BitVec 64) (bs pre : List (BitVec 8))
    (sign : Bool) (d : Nat) (k : Int) (L : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hbuf : F64Buf buf bs sign) (hL16 : L ≤ 16)
    (hlay : signBytes sign ++
      (pre ++ List.replicate (L - pre.length) (asciic!"0") ++ ascii!".0") = ryuLayout64 sign d k)
    (r : Nat) :
    ∀ (z : Nat) (rb : MachineRegs),
      L = pre.length + z + 1 + r →
      rb.sp = rb0.sp - 64#64 →
      F64Hi rb0 rb →
      rb.x8 = 48#64 →
      rb.x22 = BitVec.ofNat 64 (pre.length + z) →
      rb.x19 = BitVec.ofNat 64 L →
      rb.x20 = BitVec.ofNat 64 sign.toNat →
      rb.x23 = buf →
      rb.x24 = buf + BitVec.ofNat 64 sign.toNat →
      Reaches onExit (pl.atomAddr format64AtomId + 0x738#64)
        (Format64Ctx onExit pl mm wm ∗ regsOwn rb ∗ f64Frame rb0 ∗
          ptsTo buf .full (writeSlice bs sign.toNat (pre ++ List.replicate z (asciic!"0"))))
        (f64ExitPost rb0 buf (ryuLayout64 sign d k)) := by
  obtain ⟨hlen, hbnd, hsg⟩ := hbuf
  have hrb : ryuBufferBytes = 24 := rfl
  have hsg1 : sign.toNat ≤ 1 := by cases sign <;> simp
  induction r with
  | zero =>
    intro z rb hr hsp hhi hx8 hx22 hx19 hx20 hx23 hx24
    obtain ⟨h25, h26, h27, h28, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := hhi
    have hwl : (writeSlice bs sign.toNat (pre ++ List.replicate z 48#8)).length = 24 := by
      rw [writeSlice_length (by simp; omega), hlen, hrb]
    have hcond : (BitVec.ofNat 64 (pre.length + z) + 1#64).slt (BitVec.ofNat 64 L) = false := by
      rw [t_slt _ _ (by omega) (by omega)]; simp; omega
    dsimp only [Format64Ctx]
    norm_regs
    rw [hsp, hx8, hx22, hx19, hx20, hx23, hx24]
    set_option atomsep.stepper.symWriteSlice true in
    sym_steps! to 0x748
    sym_branch hlt
    set_option atomsep.symexec.lintX30 false in
    sym_generalize_regs rb1 keeping [sp, x19, x20, x23, x25, x26, x27, x28,
        v8, v9, v10, v11, v12, v13, v14, v15]
      as [hsp1, hx19_1, hx20_1, hx23_1, h25_1, h26_1, h27_1, h28_1,
          hv8_1, hv9_1, hv10_1, hv11_1, hv12_1, hv13_1, hv14_1, hv15_1]
    refine Reaches.mono_pre ?_
      (c1_tail onExit pl mm wm rb0 rb1 buf bs (pre ++ List.replicate (z + 1) 48#8)
        sign d k L hsp0 hsp1
        ⟨by rw [h25_1, h25], by rw [h26_1, h26], by rw [h27_1, h27], by rw [h28_1, h28],
         by rw [hv8_1, hv8], by rw [hv9_1, hv9], by rw [hv10_1, hv10], by rw [hv11_1, hv11],
         by rw [hv12_1, hv12], by rw [hv13_1, hv13], by rw [hv14_1, hv14], by rw [hv15_1, hv15]⟩
        hx19_1 hx20_1 hx23_1 ⟨hlen, hbnd, hsg⟩ (by simp; omega) hL16
        (by rw [show L - pre.length = z + 1 by omega] at hlay; simpa [List.append_assoc] using hlay))
    dsimp only [Format64Ctx]
    rw [show BitVec.truncate 8 48#64 = 48#8 from rfl,
      t_step bs pre sign.toNat z (by rw [hlen, hrb]; omega)]
    sep_perm
  | succ r ih =>
    intro z rb hr hsp hhi hx8 hx22 hx19 hx20 hx23 hx24
    obtain ⟨h25, h26, h27, h28, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := hhi
    have hwl : (writeSlice bs sign.toNat (pre ++ List.replicate z 48#8)).length = 24 := by
      rw [writeSlice_length (by simp; omega), hlen, hrb]
    have hcond : (BitVec.ofNat 64 (pre.length + z) + 1#64).slt (BitVec.ofNat 64 L) = true := by
      rw [t_slt _ _ (by omega) (by omega)]; simp; omega
    dsimp only [Format64Ctx]
    norm_regs
    rw [hsp, hx8, hx22, hx19, hx20, hx23, hx24]
    set_option atomsep.stepper.symWriteSlice true in
    sym_steps! to 0x748
    sym_branch hlt
    set_option atomsep.symexec.lintX30 false in
    sym_generalize_regs rb1 keeping [sp, x8, x19, x20, x22, x23, x24, x25, x26, x27, x28,
        v8, v9, v10, v11, v12, v13, v14, v15]
      as [hsp1, hx8_1, hx19_1, hx20_1, hx22_1, hx23_1, hx24_1, h25_1, h26_1, h27_1, h28_1,
          hv8_1, hv9_1, hv10_1, hv11_1, hv12_1, hv13_1, hv14_1, hv15_1]
    refine Reaches.mono_pre ?_
      (ih (z + 1) rb1 (by omega) hsp1
        ⟨by rw [h25_1, h25], by rw [h26_1, h26], by rw [h27_1, h27], by rw [h28_1, h28],
         by rw [hv8_1, hv8], by rw [hv9_1, hv9], by rw [hv10_1, hv10], by rw [hv11_1, hv11],
         by rw [hv12_1, hv12], by rw [hv13_1, hv13], by rw [hv14_1, hv14], by rw [hv15_1, hv15]⟩
        hx8_1 (by rw [hx22_1]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega)
        hx19_1 hx20_1 hx23_1 hx24_1)
    dsimp only [Format64Ctx]
    rw [show BitVec.truncate 8 48#64 = 48#8 from rfl,
      t_step bs pre sign.toNat z (by rw [hlen, hrb]; omega)]
    sep_perm

/-- Layout 1 (`0 ≤ k`, `decimalLength d + k ≤ 16`) from `f64J3Off` (`+0x708`). -/
theorem f64pretty_case1 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId))
    (hven : pl.veneerAt format64AtomId 0x72c = none)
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
    (hk0 : 0 ≤ k) (hkk : (decimalLength d : Int) + k ≤ 16) :
    Reaches onExit (pl.atomAddr format64AtomId + f64J3Off)
      (Format64Ctx onExit pl mm wm ∗ regsOwn rb ∗ f64Frame rb0 ∗ ptsTo buf .full bs)
      (f64ExitPost rb0 buf (ryuLayout64 sign d k)) := by
  obtain ⟨hlen, hbnd, hsg⟩ := hbuf
  obtain ⟨h25, h26, h27, h28, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := hhi
  have hrb : ryuBufferBytes = 24 := rfl
  have hsg1 : sign.toNat ≤ 1 := by cases sign <;> simp
  have hn17 := decimalLength_le_17 hd
  have hn1 := decimalLength_pos d
  have hm_w := mov_w_ofNat (decimalLength d) (by omega)
  have hs := t_sext k (by omega) (by omega)
  obtain ⟨kn, rfl⟩ : ∃ kn : Nat, k = kn := ⟨k.toNat, by omega⟩
  have hkv : BitVec.ofNat 64 (decimalLength d) + BitVec.ofInt 64 (kn : Int) =
      BitVec.ofNat 64 (decimalLength d + kn) := add_ofInt_eq_ofNat _ _ _ (by omega)
  have hbit31 : ((BitVec.setWidth 64 (BitVec.ofInt 32 (kn : Int))).getLsbD 31) = false := by
    have := t_bit31 (kn : Int) (by omega) (by omega)
    simp only [show ¬ (kn : Int) < 0 by omega, decide_false] at this
    cases h : (BitVec.setWidth 64 (BitVec.ofInt 32 (kn : Int))).getLsbD 31
    · rfl
    · rw [h] at this; exact Bool.noConfusion this
  have h17 : (17#64).sle (BitVec.ofNat 64 (decimalLength d + kn)) = false := by
    rw [show BitVec.ofNat 64 (decimalLength d + kn) =
        BitVec.ofNat 64 (decimalLength d) + BitVec.ofInt 64 (kn : Int) from hkv.symm,
      show (17#64 : BitVec 64) = BitVec.ofNat 64 17 from rfl,
      t_sle _ _ _ (by omega) (by omega) (by omega) (by omega)]
    simp; omega
  have hven' : pl.veneerAt format64Atom.id 0x72c = none := hven
  dsimp only [Format64Ctx, f64Frame]
  refine Reaches.mono_pre (by sep_perm)
    (Reaches_ptsTo_va_bound (ptr := rb0.sp - 64#64) (dq := .full)
      (bs := Arm64.leBytes64 rb0.x29)
      (by intro h; have := congrArg List.length h; simp at this) fun hva => ?_)
  have hrbsp_mod : (rb0.sp - 64#64).toNat % 16 = 0 :=
    sp_mod_from_va hsp0 (by simpa [Arm64.leBytes64] using hva)
  norm_regs
  rw [hx8, hx9, hx21, hx20, hx0, hsp]
  sym_steps to 0x710
  rw [hm_w, hs, hkv]
  sym_branch hbr31
  sym_steps to 0x72c
  sym_call (wm.wm_ok buf bs d sign.toNat)
  have hcs_wm := hcs
  have hdl : (digitsToAscii (natToDigits10 d)).length = decimalLength d := digitsOf_length d
  have hlay : signBytes sign ++ (digitsToAscii (natToDigits10 d) ++
      List.replicate (decimalLength d + kn - (digitsToAscii (natToDigits10 d)).length)
        (asciic!"0") ++ ascii!".0") = ryuLayout64 sign d kn := by
    rw [layout_case1 _ _ _ (by omega) (by omega), hdl,
      show decimalLength d + kn - decimalLength d = kn by omega]
    simp [digitsOf]
  sym_branch hkz
  · have hkn0 : kn = 0 := by
      simp only [BitVec.ofInt_natCast, beq_iff_eq] at hkz
      have := congrArg BitVec.toNat hkz
      simp [BitVec.toNat_ofNat] at this; omega
    subst hkn0
    set_option atomsep.symexec.lintX30 false in
    sym_generalize_regs rb1 keeping [sp, x19, x20, x23, x25, x26, x27, x28,
        v8, v9, v10, v11, v12, v13, v14, v15]
      as [hsp1, hx19_1, hx20_1, hx23_1, h25_1, h26_1, h27_1, h28_1,
          hv8_1, hv9_1, hv10_1, hv11_1, hv12_1, hv13_1, hv14_1, hv15_1]
    refine Reaches.mono_pre (by dsimp only [Format64Ctx, f64Frame]; sep_perm)
      (c1_tail onExit pl mm wm rb0 rb1 buf bs (digitsToAscii (natToDigits10 d))
        sign d 0 (decimalLength d) hsp0 hsp1
        ⟨by rw [h25_1, h25], by rw [h26_1, h26], by rw [h27_1, h27], by rw [h28_1, h28],
         by rw [hv8_1]; exact hcs_wm.d8_eq.trans hv8,
         by rw [hv9_1]; exact hcs_wm.d9_eq.trans hv9,
         by rw [hv10_1]; exact hcs_wm.d10_eq.trans hv10,
         by rw [hv11_1]; exact hcs_wm.d11_eq.trans hv11,
         by rw [hv12_1]; exact hcs_wm.d12_eq.trans hv12,
         by rw [hv13_1]; exact hcs_wm.d13_eq.trans hv13,
         by rw [hv14_1]; exact hcs_wm.d14_eq.trans hv14,
         by rw [hv15_1]; exact hcs_wm.d15_eq.trans hv15⟩
        (by simpa using hx19_1) hx20_1 hx23_1 ⟨hlen, hbnd, hsg⟩ hdl (by omega)
        (by simpa [hdl] using hlay))
  · have hknp : 1 ≤ kn := by
      simp only [BitVec.ofInt_natCast, beq_eq_false_iff_ne, ne_eq] at hkz
      by_cases h0 : kn = 0
      · subst h0; exact absurd rfl hkz
      · omega
    sym_steps to 0x738
    set_option atomsep.symexec.lintX30 false in
    sym_generalize_regs rb1 keeping [sp, x8, x19, x20, x22, x23, x24, x25, x26, x27, x28,
        v8, v9, v10, v11, v12, v13, v14, v15]
      as [hsp1, hx8_1, hx19_1, hx20_1, hx22_1, hx23_1, hx24_1, h25_1, h26_1, h27_1, h28_1,
          hv8_1, hv9_1, hv10_1, hv11_1, hv12_1, hv13_1, hv14_1, hv15_1]
    refine Reaches.mono_pre ?_
      (c1_loop onExit pl mm wm rb0 buf bs (digitsToAscii (natToDigits10 d))
        sign d kn (decimalLength d + kn) hsp0 ⟨hlen, hbnd, hsg⟩ (by omega) hlay
        (kn - 1) 0 rb1 (by rw [hdl]; omega) hsp1
        ⟨by rw [h25_1, h25], by rw [h26_1, h26], by rw [h27_1, h27], by rw [h28_1, h28],
         by rw [hv8_1]; exact hcs_wm.d8_eq.trans hv8,
         by rw [hv9_1]; exact hcs_wm.d9_eq.trans hv9,
         by rw [hv10_1]; exact hcs_wm.d10_eq.trans hv10,
         by rw [hv11_1]; exact hcs_wm.d11_eq.trans hv11,
         by rw [hv12_1]; exact hcs_wm.d12_eq.trans hv12,
         by rw [hv13_1]; exact hcs_wm.d13_eq.trans hv13,
         by rw [hv14_1]; exact hcs_wm.d14_eq.trans hv14,
         by rw [hv15_1]; exact hcs_wm.d15_eq.trans hv15⟩
        (by rw [hx8_1]; decide)
        (by rw [hx22_1, hdl]; simp) hx19_1 hx20_1 hx23_1 hx24_1)
    dsimp only [Format64Ctx, f64Frame]
    simp only [List.replicate_zero, List.append_nil]
    sep_perm

/-! ## 2. Case 2: Fractional Layout `ddd.ddd` (`+0x708..+0x7c4`) -/

private theorem list_ext_getD {xs ys : List (BitVec 8)}
    (hlen : xs.length = ys.length)
    (hget : ∀ i < xs.length, xs.getD i 0#8 = ys.getD i 0#8) : xs = ys := by
  apply List.ext_getElem hlen
  intro i hi1 hi2
  have h := hget i hi1
  simpa [List.getD_eq_getElem?_getD, hi1, hi2] using h

private theorem write_over (B D P : List (BitVec 8)) (s : Nat) (hB : s + 1 + D.length ≤ B.length)
    (hP1 : 1 ≤ P.length) (hP : P.length ≤ D.length + 1) :
    writeSlice (writeSlice B (s + 1) D) s P =
      writeSlice B s (P ++ D.drop (P.length - 1)) := by
  have hl1 : (writeSlice B (s + 1) D).length = B.length := writeSlice_length (by omega)
  have hPD : (P ++ D.drop (P.length - 1)).length = D.length + 1 := by simp; omega
  apply list_ext_getD
  · rw [writeSlice_length (by omega), writeSlice_length (by omega), writeSlice_length (by rw [hPD]; omega)]
  intro i _
  rw [getD_writeSlice _ _ _ _ _ (by omega), getD_writeSlice _ _ _ _ _ (by omega),
    getD_writeSlice _ _ _ _ _ (by omega), hPD]
  by_cases h1 : s ≤ i ∧ i < s + P.length
  · have h1' : s ≤ i ∧ i < s + (D.length + 1) := by omega
    simp only [h1, h1', and_self, ↓reduceIte]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i - s < P.length)]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : s ≤ i ∧ i < s + (D.length + 1)
    · have h2' : s + 1 ≤ i ∧ i < s + 1 + D.length := by omega
      simp only [h2, h2', and_self, ↓reduceIte]
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega : P.length ≤ i - s), List.getElem?_drop]
      rw [show P.length - 1 + (i - s - P.length) = i - (s + 1) by omega]
    · have h2' : ¬(s + 1 ≤ i ∧ i < s + 1 + D.length) := by omega
      simp only [h2, h2', ↓reduceIte]

private theorem move_dot (B D : List (BitVec 8)) (s kk : Nat) (hB : s + 1 + D.length ≤ B.length)
    (hk : kk ≤ D.length) :
    writeSlice (listMove (writeSlice B (s + 1) D) s (s + 1) kk) (s + kk) [46#8] =
      writeSlice B s (D.take kk ++ ascii!"." ++ D.drop kk) := by
  have hl1 : (writeSlice B (s + 1) D).length = B.length := writeSlice_length (by omega)
  have hsl : readSlice (writeSlice B (s + 1) D) (s + 1) kk = D.take kk := by
    apply list_ext_getD
    · simp [readSlice, hl1]; omega
    intro i hi
    have hi' : i < kk := by simp [readSlice, hl1] at hi; omega
    rw [getD_readSlice _ _ _ _ _ hi', getD_writeSlice _ _ _ _ _ (by omega)]
    simp only [show s + 1 ≤ s + 1 + i ∧ s + 1 + i < s + 1 + D.length by omega, and_self, ↓reduceIte,
      show s + 1 + i - (s + 1) = i by omega, List.getD_eq_getElem?_getD, List.getElem?_take]
    simp [hi']
  have htk : (D.take kk).length = kk := by simp; omega
  unfold listMove
  rw [hsl, show s + kk = s + (D.take kk).length by rw [htk],
    write_append _ _ _ _ (by rw [hl1]; simp; omega),
    write_over _ _ _ _ hB (by simp) (by simp; omega)]
  simp [htk]

/-- Layout 2 (`k < 0`, `0 < decimalLength d + k ≤ 16`) from `f64J3Off` (`+0x708`). -/
theorem f64pretty_case2 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId))
    (hven1 : pl.veneerAt format64AtomId 0x790 = none)
    (hven2 : pl.veneerAt format64AtomId 0x7a4 = none)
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
    (hk0 : k < 0) (hkk1 : 0 < (decimalLength d : Int) + k)
    (hkk : (decimalLength d : Int) + k ≤ 16) :
    Reaches onExit (pl.atomAddr format64AtomId + f64J3Off)
      (Format64Ctx onExit pl mm wm ∗ regsOwn rb ∗ f64Frame rb0 ∗ ptsTo buf .full bs)
      (f64ExitPost rb0 buf (ryuLayout64 sign d k)) := by
  obtain ⟨hlen, hbnd, hsg⟩ := hbuf
  obtain ⟨h25, h26, h27, h28, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := hhi
  have hrb : ryuBufferBytes = 24 := rfl
  have hsg1 : sign.toNat ≤ 1 := by cases sign <;> simp
  have hn17 := decimalLength_le_17 hd
  have hn1 := decimalLength_pos d
  obtain ⟨kk, hkkn⟩ : ∃ kk : Nat, (decimalLength d : Int) + k = kk :=
    ⟨((decimalLength d : Int) + k).toNat, by omega⟩
  have hm_w := mov_w_ofNat (decimalLength d) (by omega)
  have hs := t_sext k (by omega) (by omega)
  have hkv : BitVec.ofNat 64 (decimalLength d) + BitVec.ofInt 64 k = BitVec.ofNat 64 kk :=
    add_ofInt_eq_ofNat _ _ _ hkkn
  have hbit31 : ((BitVec.setWidth 64 (BitVec.ofInt 32 k)).getLsbD 31) = true := by
    have := t_bit31 k (by omega) (by omega)
    simp only [hk0, decide_true, beq_iff_eq] at this
    exact this
  have hven1' : pl.veneerAt format64Atom.id 0x790 = none := hven1
  have hven2' : pl.veneerAt format64Atom.id 0x7a4 = none := hven2
  dsimp only [Format64Ctx, f64Frame]
  refine Reaches.mono_pre (by sep_perm)
    (Reaches_ptsTo_va_bound (ptr := rb0.sp - 64#64) (dq := .full)
      (bs := Arm64.leBytes64 rb0.x29)
      (by intro h; have := congrArg List.length h; simp at this) fun hva => ?_)
  have hrbsp_mod : (rb0.sp - 64#64).toNat % 16 = 0 :=
    sp_mod_from_va hsp0 (by simpa [Arm64.leBytes64] using hva)
  norm_regs
  rw [hx8, hx9, hx21, hx20, hx0, hsp]
  sym_steps to 0x710
  rw [hm_w, hs, hkv]
  sym_branch hbr31
  sym_steps
  sym_branch hbr16
  · exfalso
    simp only [BitVec.le_def,
      BitVec.toNat_sub_of_le (by show (1#64).toNat ≤ (BitVec.ofNat 64 kk).toNat; simp; omega),
      BitVec.toNat_ofNat, decide_eq_true_eq] at hbr16
    omega
  · sym_steps to 0x790
    have harg1 : buf + (BitVec.ofNat 64 sign.toNat + BitVec.ofNat 64 (decimalLength d + 1)) =
        buf + BitVec.ofNat 64 (sign.toNat + 1 + decimalLength d) := by
      congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
    rw [harg1]
    sym_call (wm.wm_ok buf bs d (sign.toNat + 1))
    have hcs_wm := hcs
    clear hcs
    have hdl : (digitsToAscii (natToDigits10 d)).length = decimalLength d := digitsOf_length d
    have hl1 : (writeSlice bs (sign.toNat + 1) (digitsToAscii (natToDigits10 d))).length = 24 := by
      rw [writeSlice_length (by rw [hdl]; omega), hlen, hrb]
    sym_steps to 0x7a4
    sym_call (mm.memmove_ok buf
        (writeSlice bs (sign.toNat + 1) (digitsToAscii (natToDigits10 d)))
        sign.toNat (sign.toNat + 1))
    have hcs_mm := hcs
    rw [show (BitVec.ofNat 64 kk).toNat = kk by simp [BitVec.toNat_ofNat]; omega]
    have hl2 : (listMove (writeSlice bs (sign.toNat + 1) (digitsToAscii (natToDigits10 d)))
        sign.toNat (sign.toNat + 1) kk).length = 24 := by
      rw [listMove_length (by rw [hl1]; omega) (by rw [hl1]; omega), hl1]
    set_option atomsep.stepper.symWriteSlice true in
    sym_steps! to 0x7b4
    set_option atomsep.symexec.lintX30 false in
    sym_generalize_regs rbEpi keeping [sp, x0, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      as [hspE, hx0E, h25E, h26E, h27E, h28E, hv8E, hv9E, hv10E, hv11E, hv12E, hv13E, hv14E, hv15E]
    refine Reaches.mono_pre ?_
      (f64_epi onExit pl mm wm rb0 rbEpi buf bs
        ((digitsToAscii (natToDigits10 d)).take kk ++ ascii!"." ++
          (digitsToAscii (natToDigits10 d)).drop kk)
        sign d k 0x7b4#64 (by simp) hsp0 hspE
        ⟨by rw [h25E, h25], by rw [h26E, h26], by rw [h27E, h27], by rw [h28E, h28],
         by rw [hv8E]; exact hcs_mm.d8_eq.trans (hcs_wm.d8_eq.trans hv8),
         by rw [hv9E]; exact hcs_mm.d9_eq.trans (hcs_wm.d9_eq.trans hv9),
         by rw [hv10E]; exact hcs_mm.d10_eq.trans (hcs_wm.d10_eq.trans hv10),
         by rw [hv11E]; exact hcs_mm.d11_eq.trans (hcs_wm.d11_eq.trans hv11),
         by rw [hv12E]; exact hcs_mm.d12_eq.trans (hcs_wm.d12_eq.trans hv12),
         by rw [hv13E]; exact hcs_mm.d13_eq.trans (hcs_wm.d13_eq.trans hv13),
         by rw [hv14E]; exact hcs_mm.d14_eq.trans (hcs_wm.d14_eq.trans hv14),
         by rw [hv15E]; exact hcs_mm.d15_eq.trans (hcs_wm.d15_eq.trans hv15)⟩
        (by rw [hx0E]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, hdl]; omega)
        ⟨hlen, hbnd, hsg⟩
        (by rw [layout_case2 _ _ _ hk0 hkk1 hkk, hkkn]; simp [digitsOf])
        (by simp [hdl]; omega))
    dsimp only [Format64Ctx, f64Frame]
    rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 46#64)) = 46#8 by decide,
      move_dot bs _ sign.toNat kk (by rw [hdl, hlen, hrb]; omega) (by rw [hdl]; omega)]
    sep_perm

end CaseStudies.Ryu.Proofs.V2.Format64Pretty

end
