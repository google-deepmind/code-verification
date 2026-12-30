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
# `ryu::pretty::format64`: Small-Number Layout 3 (`CaseStudies.Ryu.Proofs.Format64.PrettySmall`)

- **Role:** `Role::Proof` (untrusted).
- **Exports:** `f64pretty_case3` (`+0x708..+0x838`): `0.000ddd` (`-4 ≤ n + k ≤ 0`).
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

private theorem add_ofInt_eq_neg (a : Nat) (k : Int) (m : Nat) (h : (a : Int) + k = -(m : Int)) :
    BitVec.ofNat 64 a + BitVec.ofInt 64 k = -BitVec.ofNat 64 m := by
  rw [show BitVec.ofNat 64 a = BitVec.ofInt 64 (a : Int) from (BitVec.ofInt_natCast _ _).symm,
    ← BitVec.ofInt_add, h, BitVec.ofInt_neg, BitVec.ofInt_natCast]

/-- `format64 + 0x810`: `write_mantissa_long` after `"0."` and `m` zeros, then epilogue. -/
private theorem c3_tail (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId))
    (hven : pl.veneerAt format64AtomId 0x820 = none)
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (d : Nat) (k : Int) (m : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 64#64)
    (hhi : F64Hi rb0 rb)
    (hx0 : rb.x0 = buf)
    (hx8 : rb.x8 = BitVec.ofNat 64 d)
    (hx9 : rb.x9 = BitVec.ofNat 64 (2 + m))
    (hx20 : rb.x20 = BitVec.ofNat 64 sign.toNat)
    (hx22 : rb.x22 = BitVec.ofNat 64 (decimalLength d))
    (hbuf : F64Buf buf bs sign) (hd : d < 10 ^ 17) (hm : m ≤ 4)
    (hlay : signBytes sign ++ (ascii!"0." ++ List.replicate m (asciic!"0") ++ digitsOf d) =
      ryuLayout64 sign d k) :
    Reaches onExit (pl.atomAddr format64AtomId + 0x810#64)
      (Format64Ctx onExit pl mm wm ∗ regsOwn rb ∗ f64Frame rb0 ∗
        ptsTo buf .full (writeSlice bs sign.toNat (ascii!"0." ++ List.replicate m (asciic!"0"))))
      (f64ExitPost rb0 buf (ryuLayout64 sign d k)) := by
  obtain ⟨hlen, hbnd, hsg⟩ := hbuf
  obtain ⟨h25, h26, h27, h28, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := hhi
  have hrb : ryuBufferBytes = 24 := rfl
  have hsg1 : sign.toNat ≤ 1 := by cases sign <;> simp
  have hn17 := decimalLength_le_17 hd
  have hdl : (digitsToAscii (natToDigits10 d)).length = decimalLength d := digitsOf_length d
  have hzl : (ascii!"0." ++ List.replicate m (asciic!"0")).length = 2 + m := by simp; omega
  have hl1 : (writeSlice bs sign.toNat (ascii!"0." ++ List.replicate m (asciic!"0"))).length = 24 := by
    rw [writeSlice_length (by rw [hzl]; omega), hlen, hrb]
  have hven' : pl.veneerAt format64Atom.id 0x820 = none := hven
  dsimp only [Format64Ctx, f64Frame]
  refine Reaches.mono_pre (by sep_perm)
    (Reaches_ptsTo_va_bound (ptr := rb0.sp - 64#64) (dq := .full)
      (bs := Arm64.leBytes64 rb0.x29)
      (by intro h; have := congrArg List.length h; simp at this) fun hva => ?_)
  have hrbsp_mod : (rb0.sp - 64#64).toNat % 16 = 0 :=
    sp_mod_from_va hsp0 (by simpa [Arm64.leBytes64] using hva)
  norm_regs
  rw [hx0, hx8, hx9, hx20, hx22, hsp]
  sym_steps to 0x820
  have harg : buf + (BitVec.ofNat 64 sign.toNat + BitVec.ofNat 64 (decimalLength d + (2 + m))) =
      buf + BitVec.ofNat 64 (sign.toNat + 2 + m + decimalLength d) := by
    congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
  rw [harg]
  sym_call (wm.wm_ok buf
      (writeSlice bs sign.toNat (ascii!"0." ++ List.replicate m (asciic!"0")))
      d (sign.toNat + 2 + m))
  have hcs_wm := hcs
  sym_steps to 0x828
  set_option atomsep.symexec.lintX30 false in
  sym_generalize_regs rbEpi keeping [sp, x0, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
    as [hspE, hx0E, h25E, h26E, h27E, h28E, hv8E, hv9E, hv10E, hv11E, hv12E, hv13E, hv14E, hv15E]
  refine Reaches.mono_pre ?_
    (f64_epi onExit pl mm wm rb0 rbEpi buf bs
      ((ascii!"0." ++ List.replicate m (asciic!"0")) ++ digitsOf d)
      sign d k 0x828#64 (by simp) hsp0 hspE
      ⟨by rw [h25E, h25], by rw [h26E, h26], by rw [h27E, h27], by rw [h28E, h28],
       by rw [hv8E]; exact hcs_wm.d8_eq.trans hv8,
       by rw [hv9E]; exact hcs_wm.d9_eq.trans hv9,
       by rw [hv10E]; exact hcs_wm.d10_eq.trans hv10,
       by rw [hv11E]; exact hcs_wm.d11_eq.trans hv11,
       by rw [hv12E]; exact hcs_wm.d12_eq.trans hv12,
       by rw [hv13E]; exact hcs_wm.d13_eq.trans hv13,
       by rw [hv14E]; exact hcs_wm.d14_eq.trans hv14,
       by rw [hv15E]; exact hcs_wm.d15_eq.trans hv15⟩
      (by rw [hx0E]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, digitsOf_length]; omega)
      ⟨hlen, hbnd, hsg⟩ hlay (by simp [digitsOf_length]; omega))
  dsimp only [Format64Ctx, f64Frame]
  rw [show sign.toNat + 2 + m = sign.toNat + (ascii!"0." ++ List.replicate m (asciic!"0")).length
      by rw [hzl]; omega,
    write_append _ _ _ _ (by rw [hzl, hdl, hlen, hrb]; omega)]
  sep_perm

/-- `format64 + 0x804`: `'0'` loop; `x10 = m - j`, `x11 = buf + sign + 2 + j`. -/
private theorem c3_loop (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId))
    (hven : pl.veneerAt format64AtomId 0x820 = none)
    (rb0 : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (d : Nat) (k : Int) (m : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hbuf : F64Buf buf bs sign) (hd : d < 10 ^ 17) (hm : m ≤ 4)
    (hlay : signBytes sign ++ (ascii!"0." ++ List.replicate m (asciic!"0") ++ digitsOf d) =
      ryuLayout64 sign d k)
    (r : Nat) :
    ∀ (j : Nat) (rb : MachineRegs),
      m = j + 1 + r →
      rb.sp = rb0.sp - 64#64 →
      F64Hi rb0 rb →
      rb.x0 = buf →
      rb.x8 = BitVec.ofNat 64 d →
      rb.x9 = BitVec.ofNat 64 (2 + m) →
      rb.x10 = BitVec.ofNat 64 (m - j) →
      rb.x11 = buf + BitVec.ofNat 64 (sign.toNat + (2 + j)) →
      rb.x12 = 48#64 →
      rb.x20 = BitVec.ofNat 64 sign.toNat →
      rb.x22 = BitVec.ofNat 64 (decimalLength d) →
      Reaches onExit (pl.atomAddr format64AtomId + 0x804#64)
        (Format64Ctx onExit pl mm wm ∗ regsOwn rb ∗ f64Frame rb0 ∗
          ptsTo buf .full (writeSlice bs sign.toNat (ascii!"0." ++ List.replicate j (asciic!"0"))))
        (f64ExitPost rb0 buf (ryuLayout64 sign d k)) := by
  obtain ⟨hlen, hbnd, hsg⟩ := hbuf
  have hrb : ryuBufferBytes = 24 := rfl
  have hsg1 : sign.toNat ≤ 1 := by cases sign <;> simp
  induction r with
  | zero =>
    intro j rb hr hsp hhi hx0 hx8 hx9 hx10 hx11 hx12 hx20 hx22
    obtain ⟨h25, h26, h27, h28, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := hhi
    have hwl : (writeSlice bs sign.toNat (ascii!"0." ++ List.replicate j 48#8)).length = 24 := by
      rw [writeSlice_length (by simp; omega), hlen, hrb]
    dsimp only [Format64Ctx]
    norm_regs
    rw [hsp, hx0, hx8, hx9, hx10, hx11, hx12, hx20, hx22, show m - j = 1 by omega]
    set_option atomsep.stepper.symWriteSlice true in
    sym_steps! to 0x80c
    sym_branch hne
    set_option atomsep.symexec.lintX30 false in
    sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x20, x22, x25, x26, x27, x28,
        v8, v9, v10, v11, v12, v13, v14, v15]
      as [hsp1, hx0_1, hx8_1, hx9_1, hx20_1, hx22_1, h25_1, h26_1, h27_1, h28_1,
          hv8_1, hv9_1, hv10_1, hv11_1, hv12_1, hv13_1, hv14_1, hv15_1]
    refine Reaches.mono_pre ?_
      (c3_tail onExit pl mm wm hven rb0 rb1 buf bs sign d k m hsp0 hsp1
        ⟨by rw [h25_1, h25], by rw [h26_1, h26], by rw [h27_1, h27], by rw [h28_1, h28],
         by rw [hv8_1, hv8], by rw [hv9_1, hv9], by rw [hv10_1, hv10], by rw [hv11_1, hv11],
         by rw [hv12_1, hv12], by rw [hv13_1, hv13], by rw [hv14_1, hv14], by rw [hv15_1, hv15]⟩
        hx0_1 hx8_1 hx9_1 hx20_1 hx22_1 ⟨hlen, hbnd, hsg⟩ hd hm hlay)
    dsimp only [Format64Ctx]
    rw [show BitVec.truncate 8 48#64 = 48#8 from rfl,
      show sign.toNat + (2 + j) = sign.toNat + ((ascii!"0.").length + j) from rfl,
      t_step bs (ascii!"0.") sign.toNat j (by rw [hlen, hrb]; simp; omega),
      show j + 1 = m by omega]
    sep_perm
  | succ r ih =>
    intro j rb hr hsp hhi hx0 hx8 hx9 hx10 hx11 hx12 hx20 hx22
    obtain ⟨h25, h26, h27, h28, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := hhi
    have hwl : (writeSlice bs sign.toNat (ascii!"0." ++ List.replicate j 48#8)).length = 24 := by
      rw [writeSlice_length (by simp; omega), hlen, hrb]
    dsimp only [Format64Ctx]
    norm_regs
    rw [hsp, hx0, hx8, hx9, hx10, hx11, hx12, hx20, hx22]
    set_option atomsep.stepper.symWriteSlice true in
    sym_steps! to 0x80c
    sym_branch hne
    · set_option atomsep.symexec.lintX30 false in
      sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x10, x11, x12, x20, x22, x25, x26, x27, x28,
          v8, v9, v10, v11, v12, v13, v14, v15]
        as [hsp1, hx0_1, hx8_1, hx9_1, hx10_1, hx11_1, hx12_1, hx20_1, hx22_1,
            h25_1, h26_1, h27_1, h28_1, hv8_1, hv9_1, hv10_1, hv11_1, hv12_1, hv13_1, hv14_1, hv15_1]
      refine Reaches.mono_pre ?_
        (ih (j + 1) rb1 (by omega) hsp1
          ⟨by rw [h25_1, h25], by rw [h26_1, h26], by rw [h27_1, h27], by rw [h28_1, h28],
           by rw [hv8_1, hv8], by rw [hv9_1, hv9], by rw [hv10_1, hv10], by rw [hv11_1, hv11],
           by rw [hv12_1, hv12], by rw [hv13_1, hv13], by rw [hv14_1, hv14], by rw [hv15_1, hv15]⟩
          hx0_1 hx8_1 hx9_1
          (by rw [hx10_1]; apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_sub_of_le (by show (1#64).toNat ≤ (BitVec.ofNat 64 (m - j)).toNat; simp; omega)]
              simp [BitVec.toNat_ofNat]; omega)
          (by rw [hx11_1]; simp [Nat.add_assoc])
          hx12_1 hx20_1 hx22_1)
      dsimp only [Format64Ctx]
      rw [show BitVec.truncate 8 48#64 = 48#8 from rfl,
        show sign.toNat + (2 + j) = sign.toNat + ((ascii!"0.").length + j) from rfl,
        t_step bs (ascii!"0.") sign.toNat j (by rw [hlen, hrb]; simp; omega)]
      sep_perm
    · exfalso
      by_cases h1 : BitVec.ofNat 64 (m - j) = 1#64
      · have := congrArg BitVec.toNat h1
        simp [BitVec.toNat_ofNat] at this; omega
      · have : (BitVec.ofNat 64 (m - j) != 1#64) = true := bne_iff_ne.mpr h1
        rw [this] at hne; exact Bool.noConfusion hne

/-- Layout 3 (`-4 ≤ decimalLength d + k ≤ 0`) from `f64J3Off` (`+0x708`). -/
theorem f64pretty_case3 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId))
    (hven : pl.veneerAt format64AtomId 0x820 = none)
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
    (hkk1 : -4 ≤ (decimalLength d : Int) + k) (hkk : (decimalLength d : Int) + k ≤ 0) :
    Reaches onExit (pl.atomAddr format64AtomId + f64J3Off)
      (Format64Ctx onExit pl mm wm ∗ regsOwn rb ∗ f64Frame rb0 ∗ ptsTo buf .full bs)
      (f64ExitPost rb0 buf (ryuLayout64 sign d k)) := by
  obtain ⟨hlen, hbnd, hsg⟩ := hbuf
  obtain ⟨h25, h26, h27, h28, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := hhi
  have hrb : ryuBufferBytes = 24 := rfl
  have hsg1 : sign.toNat ≤ 1 := by cases sign <;> simp
  have hn17 := decimalLength_le_17 hd
  have hn1 := decimalLength_pos d
  obtain ⟨m, hkkn⟩ : ∃ m : Nat, (decimalLength d : Int) + k = -(m : Int) :=
    ⟨(-((decimalLength d : Int) + k)).toNat, by omega⟩
  have hm4 : m ≤ 4 := by omega
  have hm_w := mov_w_ofNat (decimalLength d) (by omega)
  have hs := t_sext k (by omega) (by omega)
  have hkv : BitVec.ofNat 64 (decimalLength d) + BitVec.ofInt 64 k = -BitVec.ofNat 64 m :=
    add_ofInt_eq_neg _ _ _ hkkn
  have hbit31 : ((BitVec.setWidth 64 (BitVec.ofInt 32 k)).getLsbD 31) = true := by
    have := t_bit31 k (by omega) (by omega)
    simp only [show k < 0 by omega, decide_true, beq_iff_eq] at this
    exact this
  have hlay := layout_case3 sign d k hkk1 hkk
  rw [show (-((decimalLength d : Int) + k)).toNat = m by omega] at hlay
  have h0dot : Arm64.leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 11824#64))) =
      ascii!"0." := by decide
  dsimp only [Format64Ctx]
  norm_regs
  rw [hx8, hx9, hx21, hx20, hx0, hsp]
  sym_steps to 0x710
  rw [hm_w, hs, hkv]
  sym_branch hbr31
  sym_steps
  sym_branch hbr16
  · sym_steps
    sym_branch hbr5
    · exfalso
      have hadd4 : -BitVec.ofNat 64 m + 4#64 = BitVec.ofNat 64 (4 - m) := by
        rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hadd4] at hbr5
      simp only [BitVec.le_def, BitVec.toNat_ofNat, decide_eq_true_eq] at hbr5; omega
    · set_option atomsep.stepper.symWriteSlice true in
      sym_steps! to 0x7e4
      have hsub9 : BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) - -BitVec.ofNat 64 m =
          BitVec.ofNat 64 (2 + m) := by
        rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hsub9]
      sym_branch htbz
      · have hm0 : m = 0 := by
          rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with rfl | rfl | rfl | rfl | rfl
          · rfl
          all_goals simp at htbz
        subst hm0
        set_option atomsep.symexec.lintX30 false in
        sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x20, x22, x25, x26, x27, x28,
            v8, v9, v10, v11, v12, v13, v14, v15]
          as [hsp1, hx0_1, hx8_1, hx9_1, hx20_1, hx22_1, h25_1, h26_1, h27_1, h28_1,
              hv8_1, hv9_1, hv10_1, hv11_1, hv12_1, hv13_1, hv14_1, hv15_1]
        refine Reaches.mono_pre ?_
          (c3_tail onExit pl mm wm hven rb0 rb1 buf bs sign d k 0 hsp0 hsp1
            ⟨by rw [h25_1, h25], by rw [h26_1, h26], by rw [h27_1, h27], by rw [h28_1, h28],
             by rw [hv8_1, hv8], by rw [hv9_1, hv9], by rw [hv10_1, hv10], by rw [hv11_1, hv11],
             by rw [hv12_1, hv12], by rw [hv13_1, hv13], by rw [hv14_1, hv14], by rw [hv15_1, hv15]⟩
            hx0_1 hx8_1 hx9_1 hx20_1 hx22_1 ⟨hlen, hbnd, hsg⟩ hd (by omega) hlay.symm)
        dsimp only [Format64Ctx]
        rw [h0dot]; simp only [List.replicate_zero, List.append_nil]
        sep_perm
      · have hm1 : 1 ≤ m := by
          by_cases h0 : m = 0
          · subst h0; simp at htbz
          · omega
        sym_steps to 0x804
        set_option atomsep.symexec.lintX30 false in
        sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x10, x11, x12, x20, x22, x25, x26, x27, x28,
            v8, v9, v10, v11, v12, v13, v14, v15]
          as [hsp1, hx0_1, hx8_1, hx9_1, hx10_1, hx11_1, hx12_1, hx20_1, hx22_1,
              h25_1, h26_1, h27_1, h28_1, hv8_1, hv9_1, hv10_1, hv11_1, hv12_1, hv13_1, hv14_1, hv15_1]
        refine Reaches.mono_pre ?_
          (c3_loop onExit pl mm wm hven rb0 buf bs sign d k m hsp0 ⟨hlen, hbnd, hsg⟩ hd hm4
            hlay.symm (m - 1) 0 rb1 (by omega) hsp1
            ⟨by rw [h25_1, h25], by rw [h26_1, h26], by rw [h27_1, h27], by rw [h28_1, h28],
             by rw [hv8_1, hv8], by rw [hv9_1, hv9], by rw [hv10_1, hv10], by rw [hv11_1, hv11],
             by rw [hv12_1, hv12], by rw [hv13_1, hv13], by rw [hv14_1, hv14], by rw [hv15_1, hv15]⟩
            hx0_1 hx8_1 hx9_1
            (by rw [hx10_1]
                rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with rfl | rfl | rfl | rfl <;> decide)
            (by rw [hx11_1]; rw [BitVec.add_comm (BitVec.ofNat 64 sign.toNat) buf, BitVec.add_assoc,
                ← BitVec.ofNat_add])
            (by rw [hx12_1]; decide) hx20_1 hx22_1)
        dsimp only [Format64Ctx]
        rw [h0dot]; simp only [List.replicate_zero, List.append_nil]
        sep_perm
  · exfalso
    have hsub1 : -BitVec.ofNat 64 m - 1#64 = BitVec.ofNat 64 (2 ^ 64 - m - 1) := by
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hsub1] at hbr16
    simp only [BitVec.le_def, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hbr16; omega

end CaseStudies.Ryu.Proofs.V2.Format64Pretty

end
