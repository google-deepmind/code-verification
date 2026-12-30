/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.V2.Format64.Join

/-!
# `format64` Step 4, common branch (`CaseStudies.Ryu.Proofs.Format64.Step4Common`)

- **Role:** `Role::Proof` (untrusted). The common Step 4 branch of `ryu::pretty::format64`
  (`!vmTz && !vrTz`, from `format64 + 0x368` to `+0x598`): optional division by 100, the
  digit-removal loop (`+0x47c`, strong induction on `vp`), rounding decision, and hand-off to J2.
-/

public section

set_option autoImplicit false

namespace CaseStudies.Ryu.Proofs.V2
open CaseStudies.Ryu

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Spatial & Register Frame + Pure Arithmetic Helpers -/

private def f64cFrame (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId))
    (rb0 : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  RODataAtomLoaded digitTableAtom pl ∗
  RODataAtomLoaded pow5SplitAtom pl ∗
  RODataAtomLoaded invPow5SplitAtom pl ∗
  mm.Ctx ∗
  wm.Ctx ∗
  f64Frame rb0 ∗
  ptsTo buf .full bs

private theorem f64cFrame_enter (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId))
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8)) :
    Format64Ctx onExit pl mm wm ∗ regsOwn rb ∗ f64Frame rb0 ∗ ptsTo buf .full bs ⊢
      CodeAtomLoaded format64Atom pl ∗ regsOwn rb ∗
      f64cFrame onExit pl mm wm rb0 buf bs := by
  unfold Format64Ctx f64cFrame; sep_perm

private theorem f64cFrame_leave (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId))
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8)) :
    CodeAtomLoaded format64Atom pl ∗ regsOwn rb ∗
      f64cFrame onExit pl mm wm rb0 buf bs ⊢
      Format64Ctx onExit pl mm wm ∗ regsOwn rb ∗ f64Frame rb0 ∗ ptsTo buf .full bs := by
  unfold Format64Ctx f64cFrame; sep_perm

private def F64cFr (rb0 : MachineRegs) (e10 : Int) (sign : Bool)
    (buf : BitVec 64) (bs : List (BitVec 8)) (rb : MachineRegs) : Prop :=
  rb0.sp.toNat % 16 = 0 ∧ rb.sp = rb0.sp - 64#64 ∧ F64Hi rb0 rb ∧
  rb.x9.setWidth 32 = BitVec.ofInt 32 e10 ∧ rb.x20 = BitVec.ofNat 64 sign.toNat ∧
  rb.x0 = buf ∧ F64Buf buf bs sign

private theorem F64cFr.transfer {rb0 rb rb1 : MachineRegs} {e10 : Int} {sign : Bool}
    {buf : BitVec 64} {bs : List (BitVec 8)} (h : F64cFr rb0 e10 sign buf bs rb)
    (hsp : rb1.sp = rb.sp) (hx0 : rb1.x0 = rb.x0) (hx9 : rb1.x9 = rb.x9) (hx20 : rb1.x20 = rb.x20)
    (h25 : rb1.x25 = rb.x25) (h26 : rb1.x26 = rb.x26) (h27 : rb1.x27 = rb.x27) (h28 : rb1.x28 = rb.x28)
    (hv8 : rb1.simd.v8 = rb.simd.v8) (hv9 : rb1.simd.v9 = rb.simd.v9)
    (hv10 : rb1.simd.v10 = rb.simd.v10) (hv11 : rb1.simd.v11 = rb.simd.v11)
    (hv12 : rb1.simd.v12 = rb.simd.v12) (hv13 : rb1.simd.v13 = rb.simd.v13)
    (hv14 : rb1.simd.v14 = rb.simd.v14) (hv15 : rb1.simd.v15 = rb.simd.v15) :
    F64cFr rb0 e10 sign buf bs rb1 := by
  obtain ⟨hal, hsp0, ⟨a25, a26, a27, a28, a8, a9, a10, a11, a12, a13, a14, a15⟩, hx90, hx200, hx00, hbuf⟩ := h
  exact ⟨hal, hsp.trans hsp0,
    ⟨h25.trans a25, h26.trans a26, h27.trans a27, h28.trans a28,
     by rw [hv8]; exact a8, by rw [hv9]; exact a9, by rw [hv10]; exact a10, by rw [hv11]; exact a11,
     by rw [hv12]; exact a12, by rw [hv13]; exact a13, by rw [hv14]; exact a14, by rw [hv15]; exact a15⟩,
    by rw [hx9]; exact hx90, hx20.trans hx200, hx0.trans hx00, hbuf⟩

private theorem f64c_magic {x M D K R B : Nat} (hK : 0 < K) (hR : 0 < R)
    (hKM : K * M = D + R) (hBR : B * R ≤ D) (hx : x < B) : x * M / D = x / K := by
  have hq : K * (x / K) + x % K = x := Nat.div_add_mod x K
  have hr : x % K < K := Nat.mod_lt x hK
  apply Nat.div_eq_of_lt_le
  · apply Nat.le_of_mul_le_mul_left _ hK
    calc K * (x / K * D) = (K * (x / K)) * D := (Nat.mul_assoc _ _ _).symm
      _ ≤ x * D := Nat.mul_le_mul_right D (Nat.le.intro hq)
      _ ≤ x * (D + R) := Nat.mul_le_mul_left x (Nat.le_add_right D R)
      _ = K * (x * M) := by rw [← hKM, Nat.mul_left_comm]
  · apply Nat.lt_of_mul_lt_mul_left (a := K)
    have hxR : x * R < D := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx hR) hBR
    have hle : x + 1 ≤ K * (x / K + 1) := by rw [Nat.mul_succ]; omega
    calc K * (x * M) = x * D + x * R := by rw [Nat.mul_left_comm, hKM, Nat.mul_add]
      _ < x * D + D := Nat.add_lt_add_left hxR _
      _ = (x + 1) * D := (Nat.succ_mul x D).symm
      _ ≤ (K * (x / K + 1)) * D := Nat.mul_le_mul_right D hle
      _ = K * ((x / K + 1) * D) := Nat.mul_assoc _ _ _

private theorem f64c_umulh (x c k : Nat) (hx : x < 2 ^ 64) (hc : c < 2 ^ 64) :
    (BitVec.truncate 64 ((BitVec.zeroExtend 128 (BitVec.ofNat 64 x) * BitVec.ofNat 128 c) >>> 64)
      >>> k).toNat = x * c / 2 ^ 64 / 2 ^ k := by
  have hxc : x * c < 2 ^ 128 := by
    rw [show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 from Nat.pow_add 2 64 64 ▸ rfl]
    exact Nat.mul_lt_mul_of_lt_of_lt hx hc
  have hq : x * c / 2 ^ 64 < 2 ^ 64 := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)).mpr
    rw [← Nat.pow_add]; exact hxc
  rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (Nat.lt_trans hx (Nat.pow_lt_pow_right (by decide) (by decide))),
    Nat.mod_eq_of_lt (Nat.lt_trans hc (Nat.pow_lt_pow_right (by decide) (by decide))),
    Nat.mod_eq_of_lt hxc, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt hq]

private theorem f64c_div10 (x : Nat) (hx : x < 2 ^ 64) :
    BitVec.truncate 64 ((BitVec.zeroExtend 128 (BitVec.ofNat 64 x) * 14757395258967641293#128) >>> 64)
      >>> 3 = BitVec.ofNat 64 (x / 10) := by
  apply BitVec.eq_of_toNat_eq
  rw [f64c_umulh x _ 3 hx (by decide), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self x 10) hx), Nat.div_div_eq_div_mul]
  exact f64c_magic (K := 10) (R := 2) (B := 2 ^ 64) (by decide) (by decide) (by decide)
    (by decide) hx

private theorem f64c_div10_z (x : Nat) (hx : x < 2 ^ 64) :
    BitVec.truncate 64
        ((BitVec.zeroExtend 128 (BitVec.ofNat 64 x) *
          BitVec.zeroExtend 128 14757395258967641293#64) >>> 64)
      >>> 3 = BitVec.ofNat 64 (x / 10) := by
  rw [show BitVec.zeroExtend 128 14757395258967641293#64 = 14757395258967641293#128 from by decide]
  exact f64c_div10 x hx

private theorem f64c_shr2 (x : Nat) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x >>> 2 = BitVec.ofNat 64 (x / 4) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self x 4) hx), Nat.shiftRight_eq_div_pow]

private theorem f64c_div100 (x : Nat) (hx : x < 2 ^ 64) :
    BitVec.truncate 64
        ((BitVec.zeroExtend 128 (BitVec.ofNat 64 (x / 4)) * 2951479051793528259#128) >>> 64)
      >>> 2 = BitVec.ofNat 64 (x / 100) := by
  have hx4 : x / 4 < 2 ^ 62 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [f64c_umulh (x / 4) _ 2 (by omega) (by decide), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self x 100) hx), Nat.div_div_eq_div_mul,
    f64c_magic (K := 25) (R := 11) (B := 2 ^ 62) (by decide) (by decide) (by decide)
      (by decide) hx4, Nat.div_div_eq_div_mul]

private theorem f64c_div100_z (x : Nat) (hx : x < 2 ^ 64) :
    BitVec.truncate 64
        ((BitVec.zeroExtend 128 (BitVec.ofNat 64 (x / 4)) *
          BitVec.zeroExtend 128 2951479051793528259#64) >>> 64)
      >>> 2 = BitVec.ofNat 64 (x / 100) := by
  rw [show BitVec.zeroExtend 128 2951479051793528259#64 = 2951479051793528259#128 from by decide]
  exact f64c_div100 x hx

private theorem f64c_beq {a c : Nat} (ha : a < 2 ^ 64) (hc : c < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 c) = (a == c) := by
  by_cases h : a = c
  · subst h; simp
  · have : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 c := by
      intro he; apply h
      have := congrArg BitVec.toNat he
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at this
    exact (beq_false_of_ne this).trans (beq_false_of_ne h).symm

private theorem f64c_bv64_le {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    decide (BitVec.ofNat 64 a ≤ BitVec.ofNat 64 b) = decide (a ≤ b) := by
  simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem f64c_bv64_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    decide (BitVec.ofNat 64 a < BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem f64c_inc32 (rem : Nat) :
    BitVec.setWidth 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 rem + BitVec.truncate 32 1#64)) =
      BitVec.ofNat 32 (rem + 1) := by
  apply BitVec.eq_of_toNat_eq; simp

/-! ## 2. Pure Model & Remainder Helpers -/

private def f64cOut (e10 : Int) (vr vp vm rem : Nat) (ru : Bool) : Nat × Int :=
  let r := d2dCommonLoop vr vp vm rem ru
  ((r.1 + if r.1 == r.2.2.1 || r.2.2.2.2 then 1 else 0) % 2 ^ 64, e10 + r.2.2.2.1)

private theorem f64cOut_step (e10 : Int) (vr vp vm rem : Nat) (ru : Bool)
    (h : vm / 10 < vp / 10) :
    f64cOut e10 vr vp vm rem ru =
      f64cOut e10 (vr / 10) (vp / 10) (vm / 10) (rem + 1) (decide (5 ≤ vr % 10)) := by
  have hl : d2dCommonLoop vr vp vm rem ru =
      d2dCommonLoop (vr / 10) (vp / 10) (vm / 10) (rem + 1) (decide (5 ≤ vr % 10)) := by
    rw [d2dCommonLoop]; exact dite_eq_right_of_eq_false (eq_false (by omega))
  simp only [f64cOut, hl]

private theorem f64cOut_stop (e10 : Int) (vr vp vm rem : Nat) (ru : Bool)
    (h : vp / 10 ≤ vm / 10) :
    f64cOut e10 vr vp vm rem ru =
      ((vr + if vr == vm || ru then 1 else 0) % 2 ^ 64, e10 + rem) := by
  have hl : d2dCommonLoop vr vp vm rem ru = (vr, vp, vm, rem, ru) := by
    rw [d2dCommonLoop]; exact dite_eq_left_of_eq_true (eq_true h)
  simp only [f64cOut, hl]

private theorem f64c_mod10_le (v : Nat) :
    decide (BitVec.truncate 32 (BitVec.ofNat 64 v) +
        BitVec.truncate 32 (BitVec.ofNat 64 (v / 10)) * BitVec.truncate 32 18446744073709551606#64 ≤
        BitVec.truncate 32 4#64) =
      !decide (5 ≤ v % 10) := by
  have hm : v = 10 * (v / 10) + v % 10 := (Nat.div_add_mod v 10).symm
  have hr : v % 10 < 10 := Nat.mod_lt v (by decide)
  rw [BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth,
    BitVec.setWidth_ofNat_of_le (by decide), BitVec.setWidth_ofNat_of_le (by decide),
    show BitVec.truncate 32 18446744073709551606#64 = 4294967286#32 from by decide,
    show BitVec.truncate 32 4#64 = 4#32 from by decide]
  generalize v / 10 = q at hm; generalize v % 10 = r at hm hr; subst hm
  rw [BitVec.ofNat_add, BitVec.ofNat_mul,
    BitVec.add_comm (BitVec.ofNat 32 10 * BitVec.ofNat 32 q), BitVec.add_assoc,
    BitVec.mul_comm (BitVec.ofNat 32 10), ← BitVec.mul_add,
    show BitVec.ofNat 32 10 + 4294967286#32 = 0#32 from by decide, BitVec.mul_zero, BitVec.add_zero]
  simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show r < 2 ^ 32 by omega)]
  by_cases h5 : 5 ≤ r <;> simp [h5] <;> omega

private theorem f64c_mod100_le (v : Nat) :
    decide (BitVec.truncate 32 (BitVec.ofNat 64 v) +
        BitVec.truncate 32 (BitVec.ofNat 64 (v / 100)) * BitVec.truncate 32 18446744073709551516#64 ≤
        BitVec.truncate 32 49#64) =
      !decide (50 ≤ v % 100) := by
  have hm : v = 100 * (v / 100) + v % 100 := (Nat.div_add_mod v 100).symm
  have hr : v % 100 < 100 := Nat.mod_lt v (by decide)
  rw [BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth,
    BitVec.setWidth_ofNat_of_le (by decide), BitVec.setWidth_ofNat_of_le (by decide),
    show BitVec.truncate 32 18446744073709551516#64 = 4294967196#32 from by decide,
    show BitVec.truncate 32 49#64 = 49#32 from by decide]
  generalize v / 100 = q at hm; generalize v % 100 = r at hm hr; subst hm
  rw [BitVec.ofNat_add, BitVec.ofNat_mul,
    BitVec.add_comm (BitVec.ofNat 32 100 * BitVec.ofNat 32 q), BitVec.add_assoc,
    BitVec.mul_comm (BitVec.ofNat 32 100), ← BitVec.mul_add,
    show BitVec.ofNat 32 100 + 4294967196#32 = 0#32 from by decide, BitVec.mul_zero, BitVec.add_zero]
  simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show r < 2 ^ 32 by omega)]
  by_cases h5 : 50 ≤ r <;> simp [h5] <;> omega

private theorem f64c_model (st : D2DStep3) (ab : Bool) (h1 : st.vmTz = false)
    (h2 : st.vrTz = false) :
    d2dStep4 st ab = if st.vm / 100 < st.vp / 100 then
        f64cOut st.e10 (st.vr / 100) (st.vp / 100) (st.vm / 100) 2 (decide (50 ≤ st.vr % 100))
      else f64cOut st.e10 st.vr st.vp st.vm 0 false := by
  unfold d2dStep4
  simp only [h1, h2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  split <;> rfl

/-! ## 3. Machine Segments (`+0x580`, `+0x4b8`, `+0x47c`, `+0x45c`, `+0x368`) -/

section CommonSegments

set_option atomsep.symexec.lintX30 false

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
  {wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId)}
  {rb0 : MachineRegs} {e10 : Int} {sign : Bool} {buf : BitVec 64} {bs : List (BitVec 8)}

private theorem f64c_fin (hP : Format64PrettyOk onExit pl mm wm)
    (rb : MachineRegs) (up : Bool) (vr rem : Nat)
    (hfr : F64cFr rb0 e10 sign buf bs rb)
    (hx16 : rb.x16 = BitVec.ofNat 64 vr)
    (hx8 : rb.x8 = if up then 1#64 else 0#64)
    (hx12 : rb.x12.setWidth 32 = BitVec.ofNat 32 rem)
    (hd : (vr + if up then 1 else 0) % 2 ^ 64 < 10 ^ 17)
    (hk1 : -324 ≤ e10 + rem) (hk2 : e10 + rem ≤ 308) :
    Reaches onExit (pl.atomAddr format64AtomId + 0x580#64)
      (CodeAtomLoaded format64Atom pl ∗ regsOwn rb ∗ f64cFrame onExit pl mm wm rb0 buf bs)
      (f64ExitPost rb0 buf
        (ryuLayout64 sign ((vr + if up then 1 else 0) % 2 ^ 64) (e10 + rem))) := by
  obtain ⟨hal, hsp, hhi, hx9, hx20, hx0, hbuf⟩ := hfr
  norm_regs
  sym_steps to 0x598
  refine Reaches.mono_pre (f64cFrame_leave onExit pl mm wm rb0 _ buf bs)
    (hP rb0 _ buf bs sign ((vr + if up then 1 else 0) % 2 ^ 64) (e10 + rem)
      hal hsp hhi ?_ rfl ?_ hx20 hx0 hbuf hd hk1 hk2)
  · dsimp only []; rw [hx16, hx8]; cases up <;> apply BitVec.eq_of_toNat_eq <;> simp
  · dsimp only []
    have hw9 : rb.x9.truncate 32 = BitVec.ofInt 32 e10 := by
      simpa [BitVec.truncate_eq_setWidth] using hx9
    have hw12 : rb.x12.truncate 32 = BitVec.ofNat 32 rem := by
      simpa [BitVec.truncate_eq_setWidth] using hx12
    rw [BitVec.zeroExtend_eq_setWidth]; congr 1
    rw [hw9, hw12, BitVec.ofInt_add, BitVec.ofInt_natCast]

private theorem f64c_exit (hP : Format64PrettyOk onExit pl mm wm)
    (rb : MachineRegs) (ru : Bool) (vr vm rem : Nat)
    (hfr : F64cFr rb0 e10 sign buf bs rb)
    (hx10 : rb.x10 = BitVec.ofNat 64 vr) (hx11 : rb.x11 = BitVec.ofNat 64 vm)
    (hx8 : rb.x8.setWidth 32 = if ru then 1#32 else 0#32)
    (hx12 : rb.x12.setWidth 32 = BitVec.ofNat 32 rem)
    (hvr : vr < 2 ^ 64) (hvm : vm < 2 ^ 64)
    (hd : (vr + if (vr == vm || ru) then 1 else 0) % 2 ^ 64 < 10 ^ 17)
    (hk1 : -324 ≤ e10 + rem) (hk2 : e10 + rem ≤ 308) :
    Reaches onExit (pl.atomAddr format64AtomId + 0x4b8#64)
      (CodeAtomLoaded format64Atom pl ∗ regsOwn rb ∗ f64cFrame onExit pl mm wm rb0 buf bs)
      (f64ExitPost rb0 buf
        (ryuLayout64 sign ((vr + if (vr == vm || ru) then 1 else 0) % 2 ^ 64) (e10 + rem))) := by
  have hbeq := f64c_beq hvr hvm
  norm_regs
  sym_steps to 0x580
  sym_generalize_regs rb1 keeping [sp, x0, x9, x20, x25, x26, x27, x28,
    v8, v9, v10, v11, v12, v13, v14, v15, x16, x8, x12]
    as [hsp1, hx01, hx91, hx201, h25, h26, h27, h28, v8, v9, v10, v11, v12, v13, v14, v15,
        hx161, hx81, hx121]
  have hfr1 := hfr.transfer hsp1 hx01 hx91 hx201 h25 h26 h27 h28 v8 v9 v10 v11 v12 v13 v14 v15
  refine f64c_fin hP rb1 (vr == vm || ru) vr rem hfr1 (hx161.trans hx10) ?_
    (by rw [hx121]; exact hx12) hd hk1 hk2
  have hw8 : rb.x8.truncate 32 = if ru then 1#32 else 0#32 := by
    simpa [BitVec.truncate_eq_setWidth] using hx8
  rw [hx81, hx10, hx11, hw8]
  simp only [bne, hbeq]
  cases (vr == vm) <;> cases ru <;> decide

private theorem f64c_loop (hP : Format64PrettyOk onExit pl mm wm) (vp : Nat) :
    ∀ (rb : MachineRegs) (vr vm rem : Nat) (ru : Bool),
      F64cFr rb0 e10 sign buf bs rb →
      rb.x14 = BitVec.ofNat 64 (vp / 10) → rb.x15 = BitVec.ofNat 64 (vm / 10) →
      rb.x10 = BitVec.ofNat 64 vr → rb.x13 = 14757395258967641293#64 →
      rb.x12.setWidth 32 = BitVec.ofNat 32 rem →
      vr < 2 ^ 64 → vp < 2 ^ 64 → vm < 2 ^ 64 → vm / 10 < vp / 10 →
      (f64cOut e10 vr vp vm rem ru).1 < 10 ^ 17 →
      -324 ≤ (f64cOut e10 vr vp vm rem ru).2 → (f64cOut e10 vr vp vm rem ru).2 ≤ 308 →
      Reaches onExit (pl.atomAddr format64AtomId + 0x47c#64)
        (CodeAtomLoaded format64Atom pl ∗ regsOwn rb ∗ f64cFrame onExit pl mm wm rb0 buf bs)
        (f64ExitPost rb0 buf (ryuLayout64 sign
          (f64cOut e10 vr vp vm rem ru).1 (f64cOut e10 vr vp vm rem ru).2)) := by
  induction vp using Nat.strongRecOn with
  | ind vp ih =>
    intro rb vr vm rem ru hfr hx14 hx15 hx10 hx13 hx12 hvr hvp hvm hgt hd hk1 hk2
    have h1 := f64c_div10_z (vp / 10) (by omega)
    have h2 := f64c_div10_z (vm / 10) (by omega)
    have h3 := f64c_div10_z vr hvr
    have hw12 : rb.x12.truncate 32 = BitVec.ofNat 32 rem := by
      simpa [BitVec.truncate_eq_setWidth] using hx12
    norm_regs
    sym_steps to 0x4a4
    sym_branch hbr
    · -- Taken (`b.hi` to `+0x47c`): `vm / 10 / 10 < vp / 10 / 10`
      rw [hx14, hx15, hx13, h1, h2, f64c_bv64_lt (by omega) (by omega)] at hbr
      have hlt : vm / 10 / 10 < vp / 10 / 10 := of_decide_eq_true hbr
      rw [f64cOut_step e10 vr vp vm rem ru hgt] at hd hk1 hk2 ⊢
      sym_generalize_regs rb1 keeping [sp, x0, x9, x20, x25, x26, x27, x28,
        v8, v9, v10, v11, v12, v13, v14, v15, x14, x15, x10, x13, x12]
        as [hsp1, hx01, hx91, hx201, h25, h26, h27, h28, v8, v9, v10, v11, v12, v13, v14, v15,
            hx141, hx151, hx101, hx131, hx121]
      have hfr1 := hfr.transfer hsp1 hx01 hx91 hx201 h25 h26 h27 h28 v8 v9 v10 v11 v12 v13 v14 v15
      refine ih (vp / 10) (by omega) rb1 (vr / 10) (vm / 10) (rem + 1) (decide (5 ≤ vr % 10))
        hfr1 ?_ ?_ ?_ (hx131.trans hx13) ?_ (by omega) (by omega) (by omega) hlt hd hk1 hk2
      · rw [hx141, hx14, hx13, h1]
      · rw [hx151, hx15, hx13, h2]
      · rw [hx101, hx10, hx13, h3]
      · rw [hx121, hw12]; exact f64c_inc32 rem
    · -- Not taken (`+0x4a8` → `+0x4b8`): `vp / 10 / 10 ≤ vm / 10 / 10`
      rw [hx14, hx15, hx13, h1, h2, f64c_bv64_lt (by omega) (by omega)] at hbr
      have hle : vp / 10 / 10 ≤ vm / 10 / 10 := Nat.not_lt.mp (of_decide_eq_false hbr)
      sym_steps to 0x4b8
      rw [f64cOut_step e10 vr vp vm rem ru hgt, f64cOut_stop _ _ _ _ _ _ hle] at hd hk1 hk2 ⊢
      sym_generalize_regs rb1 keeping [sp, x0, x9, x20, x25, x26, x27, x28,
        v8, v9, v10, v11, v12, v13, v14, v15, x10, x11, x8, x12]
        as [hsp1, hx01, hx91, hx201, h25, h26, h27, h28, v8, v9, v10, v11, v12, v13, v14, v15,
            hx101, hx111, hx81, hx121]
      have hfr1 := hfr.transfer hsp1 hx01 hx91 hx201 h25 h26 h27 h28 v8 v9 v10 v11 v12 v13 v14 v15
      refine f64c_exit hP rb1 (decide (5 ≤ vr % 10)) (vr / 10) (vm / 10) (rem + 1) hfr1
        ?_ (hx111.trans hx15) ?_ ?_ (by omega) (by omega) hd hk1 hk2
      · rw [hx101, hx10, hx13, h3]
      · rw [hx81, hx10, hx13, h3, f64c_mod10_le vr]
        by_cases h5 : 5 ≤ vr % 10 <;> simp [h5] <;> decide
      · rw [hx121, hw12]; exact f64c_inc32 rem

private theorem f64c_mid (hP : Format64PrettyOk onExit pl mm wm)
    (rb : MachineRegs) (vr vp vm rem : Nat) (ru : Bool)
    (hfr : F64cFr rb0 e10 sign buf bs rb)
    (hx15 : rb.x15 = BitVec.ofNat 64 vp) (hx11 : rb.x11 = BitVec.ofNat 64 vm)
    (hx10 : rb.x10 = BitVec.ofNat 64 vr)
    (hx8 : rb.x8.setWidth 32 = if ru then 1#32 else 0#32)
    (hx12 : rb.x12.setWidth 32 = BitVec.ofNat 32 rem)
    (hvr : vr < 2 ^ 64) (hvp : vp < 2 ^ 64) (hvm : vm < 2 ^ 64)
    (hd : (f64cOut e10 vr vp vm rem ru).1 < 10 ^ 17)
    (hk1 : -324 ≤ (f64cOut e10 vr vp vm rem ru).2) (hk2 : (f64cOut e10 vr vp vm rem ru).2 ≤ 308) :
    Reaches onExit (pl.atomAddr format64AtomId + 0x45c#64)
      (CodeAtomLoaded format64Atom pl ∗ regsOwn rb ∗ f64cFrame onExit pl mm wm rb0 buf bs)
      (f64ExitPost rb0 buf (ryuLayout64 sign
        (f64cOut e10 vr vp vm rem ru).1 (f64cOut e10 vr vp vm rem ru).2)) := by
  have h1 := f64c_div10 vp hvp
  have h2 := f64c_div10 vm hvm
  norm_regs
  sym_steps to 0x478
  sym_branch hbr
  · -- Taken (`b.ls` to `+0x4b8`): `vp / 10 ≤ vm / 10`
    rw [hx15, hx11, h1, h2, f64c_bv64_le (by omega) (by omega)] at hbr
    have hle : vp / 10 ≤ vm / 10 := of_decide_eq_true hbr
    rw [f64cOut_stop _ _ _ _ _ _ hle] at hd hk1 hk2 ⊢
    sym_generalize_regs rb1 keeping [sp, x0, x9, x20, x25, x26, x27, x28,
      v8, v9, v10, v11, v12, v13, v14, v15, x10, x11, x8, x12]
      as [hsp1, hx01, hx91, hx201, h25, h26, h27, h28, v8, v9, v10, v11, v12, v13, v14, v15,
          hx101, hx111, hx81, hx121]
    have hfr1 := hfr.transfer hsp1 hx01 hx91 hx201 h25 h26 h27 h28 v8 v9 v10 v11 v12 v13 v14 v15
    exact f64c_exit hP rb1 ru vr vm rem hfr1 (hx101.trans hx10) (hx111.trans hx11)
      (by rw [hx81]; exact hx8) (by rw [hx121]; exact hx12) hvr hvm hd hk1 hk2
  · -- Not taken (`+0x47c`): `vm / 10 < vp / 10`
    rw [hx15, hx11, h1, h2, f64c_bv64_le (by omega) (by omega)] at hbr
    have hgt : vm / 10 < vp / 10 := Nat.lt_of_not_ge (of_decide_eq_false hbr)
    sym_generalize_regs rb1 keeping [sp, x0, x9, x20, x25, x26, x27, x28,
      v8, v9, v10, v11, v12, v13, v14, v15, x14, x15, x10, x13, x12]
      as [hsp1, hx01, hx91, hx201, h25, h26, h27, h28, v8, v9, v10, v11, v12, v13, v14, v15,
          hx141, hx151, hx101, hx131, hx121]
    have hfr1 := hfr.transfer hsp1 hx01 hx91 hx201 h25 h26 h27 h28 v8 v9 v10 v11 v12 v13 v14 v15
    refine f64c_loop hP vp rb1 vr vm rem ru hfr1 ?_ ?_ (hx101.trans hx10) hx131
      (by rw [hx121]; exact hx12) hvr hvp hvm hgt hd hk1 hk2
    · rw [hx141, hx15, h1]
    · rw [hx151, hx11, h2]

private theorem f64c_div100_taken (hP : Format64PrettyOk onExit pl mm wm)
    (rb : MachineRegs) (vr vp vm : Nat)
    (hfr : F64cFr rb0 e10 sign buf bs rb)
    (hx10 : rb.x10 = BitVec.ofNat 64 vr) (hx13 : rb.x13 = BitVec.ofNat 64 (vp / 100))
    (hx14 : rb.x14 = BitVec.ofNat 64 (vm / 100)) (hx8 : rb.x8 = 2951479051793528259#64)
    (hvr : vr < 2 ^ 64) (hvp : vp < 2 ^ 64) (hvm : vm < 2 ^ 64)
    (hd : (f64cOut e10 (vr / 100) (vp / 100) (vm / 100) 2 (decide (50 ≤ vr % 100))).1 < 10 ^ 17)
    (hk1 : -324 ≤ (f64cOut e10 (vr / 100) (vp / 100) (vm / 100) 2 (decide (50 ≤ vr % 100))).2)
    (hk2 : (f64cOut e10 (vr / 100) (vp / 100) (vm / 100) 2 (decide (50 ≤ vr % 100))).2 ≤ 308) :
    Reaches onExit (pl.atomAddr format64AtomId + 0x398#64)
      (CodeAtomLoaded format64Atom pl ∗ regsOwn rb ∗ f64cFrame onExit pl mm wm rb0 buf bs)
      (f64ExitPost rb0 buf (ryuLayout64 sign
        (f64cOut e10 (vr / 100) (vp / 100) (vm / 100) 2 (decide (50 ≤ vr % 100))).1
        (f64cOut e10 (vr / 100) (vp / 100) (vm / 100) 2 (decide (50 ≤ vr % 100))).2)) := by
  have h3 := f64c_shr2 vr hvr
  have h6 := f64c_div100_z vr hvr
  norm_regs
  sym_steps to 0x45c
  sym_generalize_regs rb1 keeping [sp, x0, x9, x20, x25, x26, x27, x28,
    v8, v9, v10, v11, v12, v13, v14, v15, x15, x11, x10, x8, x12]
    as [hsp1, hx01, hx91, hx201, h25, h26, h27, h28, v8, v9, v10, v11, v12, v13, v14, v15,
        hx151, hx111, hx101, hx81, hx121]
  have hfr1 := hfr.transfer hsp1 hx01 hx91 hx201 h25 h26 h27 h28 v8 v9 v10 v11 v12 v13 v14 v15
  refine f64c_mid hP rb1 (vr / 100) (vp / 100) (vm / 100) 2 (decide (50 ≤ vr % 100))
    hfr1 (hx151.trans hx13) (hx111.trans hx14) ?_ ?_ (by rw [hx121]; decide)
    (by omega) (by omega) (by omega) hd hk1 hk2
  · rw [hx101, hx10, hx8, h3, h6]
  · rw [hx81, hx10, hx8, h3, h6, f64c_mod100_le vr]
    by_cases h50 : 50 ≤ vr % 100 <;> simp [h50] <;> decide

/-- The common Step 4 branch, from `format64 + 0x368` to `ret`. -/
theorem format64_step4_common_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId))
    (hpretty : Format64PrettyOk onExit pl mm wm) :
    Format64Step4CommonOk onExit pl mm wm := by
  intro rb0 rb buf bs sign ab st hal hsp hhi hx10 hx15 hx11 hx9 hx20 hx0 hbuf
    hvr hvp hvm hmz hrz hres
  obtain ⟨hd, hk1, hk2⟩ := hres
  rw [f64c_model st ab hmz hrz] at hd hk1 hk2 ⊢
  have hfr : F64cFr rb0 st.e10 sign buf bs rb := ⟨hal, hsp, hhi, hx9, hx20, hx0, hbuf⟩
  clear hal hsp hhi hx9 hx20 hx0 hbuf
  have h1 := f64c_shr2 st.vp hvp
  have h2 := f64c_shr2 st.vm hvm
  have h4 := f64c_div100 st.vp hvp
  have h5 := f64c_div100 st.vm hvm
  refine Reaches.mono_pre (f64cFrame_enter onExit pl mm wm rb0 rb buf bs) ?_
  dsimp only [f64J1CommonOff]
  norm_regs
  sym_steps to 0x394
  sym_branch hbr
  · -- Taken (`b.ls` to `+0x454` → `+0x45c`): `st.vp / 100 ≤ st.vm / 100`
    rw [hx15, hx11, h1, h2, h4, h5, f64c_bv64_le (by omega) (by omega)] at hbr
    have hle : ¬ (st.vm / 100 < st.vp / 100) := Nat.not_lt.mpr (of_decide_eq_true hbr)
    simp only [hle, ↓reduceIte] at hd hk1 hk2 ⊢
    sym_steps to 0x45c
    sym_generalize_regs rb1 keeping [sp, x0, x9, x20, x25, x26, x27, x28,
      v8, v9, v10, v11, v12, v13, v14, v15, x15, x11, x10, x8, x12]
      as [hsp1, hx01, hx91, hx201, h25, h26, h27, h28, v8, v9, v10, v11, v12, v13, v14, v15,
          hx151, hx111, hx101, hx81, hx121]
    have hfr1 := hfr.transfer hsp1 hx01 hx91 hx201 h25 h26 h27 h28 v8 v9 v10 v11 v12 v13 v14 v15
    exact f64c_mid hpretty rb1 st.vr st.vp st.vm 0 false hfr1
      (hx151.trans hx15) (hx111.trans hx11) (hx101.trans hx10)
      (by rw [hx81]; decide) (by rw [hx121]; decide) hvr hvp hvm hd hk1 hk2
  · -- Not taken (`+0x398`): `st.vm / 100 < st.vp / 100`
    rw [hx15, hx11, h1, h2, h4, h5, f64c_bv64_le (by omega) (by omega)] at hbr
    have hlt : st.vm / 100 < st.vp / 100 := Nat.lt_of_not_ge (of_decide_eq_false hbr)
    simp only [hlt, ↓reduceIte] at hd hk1 hk2 ⊢
    sym_generalize_regs rb1 keeping [sp, x0, x9, x20, x25, x26, x27, x28,
      v8, v9, v10, v11, v12, v13, v14, v15, x10, x13, x14, x8]
      as [hsp1, hx01, hx91, hx201, h25, h26, h27, h28, v8, v9, v10, v11, v12, v13, v14, v15,
          hx101, hx131, hx141, hx81]
    have hfr1 := hfr.transfer hsp1 hx01 hx91 hx201 h25 h26 h27 h28 v8 v9 v10 v11 v12 v13 v14 v15
    refine f64c_div100_taken hpretty rb1 st.vr st.vp st.vm hfr1 (hx101.trans hx10) ?_ ?_ hx81
      hvr hvp hvm hd hk1 hk2
    · rw [hx131, hx15, h1, h4]
    · rw [hx141, hx11, h2, h5]

end CommonSegments

end CaseStudies.Ryu.Proofs.V2

end
