/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.V2.Format64.Join

/-!
# `format64` Step 4, general branch (`CaseStudies.Ryu.Proofs.Format64.Step4General`)

- **Role:** `Role::Proof` (untrusted). The general Step 4 branch of `ryu::pretty::format64`
  (`vmTz || vrTz`, from `format64 + 0x3c8` to `+0x598`): first digit-removal loop (`+0x3fc`),
  trailing-zero loop (`+0x4f8`), round-to-even fix-up and rounding decision (`+0x53c`), and
  hand-off to J2 (`+0x580` → `+0x598`).
-/

public section

set_option autoImplicit false

namespace CaseStudies.Ryu.Proofs.V2
open CaseStudies.Ryu

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Spatial & Register Frame + Pure Arithmetic Helpers -/

private def f64gFrame (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId))
    (rb0 : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  RODataAtomLoaded digitTableAtom pl ∗ RODataAtomLoaded pow5SplitAtom pl ∗
  RODataAtomLoaded invPow5SplitAtom pl ∗ mm.Ctx ∗ wm.Ctx ∗ f64Frame rb0 ∗ ptsTo buf .full bs

private theorem f64gFrame_enter (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId))
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8)) :
    Format64Ctx onExit pl mm wm ∗ regsOwn rb ∗ f64Frame rb0 ∗ ptsTo buf .full bs ⊢
      CodeAtomLoaded format64Atom pl ∗ regsOwn rb ∗ f64gFrame onExit pl mm wm rb0 buf bs := by
  unfold Format64Ctx f64gFrame; sep_perm

private theorem f64gFrame_leave (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId))
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8)) :
    CodeAtomLoaded format64Atom pl ∗ regsOwn rb ∗ f64gFrame onExit pl mm wm rb0 buf bs ⊢
      Format64Ctx onExit pl mm wm ∗ regsOwn rb ∗ f64Frame rb0 ∗ ptsTo buf .full bs := by
  unfold Format64Ctx f64gFrame; sep_perm

private def F64gFr (rb0 : MachineRegs) (e10 : Int) (sign : Bool)
    (buf : BitVec 64) (bs : List (BitVec 8)) (rb : MachineRegs) : Prop :=
  rb0.sp.toNat % 16 = 0 ∧ rb.sp = rb0.sp - 64#64 ∧ F64Hi rb0 rb ∧
  rb.x9.setWidth 32 = BitVec.ofInt 32 e10 ∧ rb.x20 = BitVec.ofNat 64 sign.toNat ∧
  rb.x0 = buf ∧ F64Buf buf bs sign

private theorem F64gFr.transfer {rb0 rb rb1 : MachineRegs} {e10 : Int} {sign : Bool}
    {buf : BitVec 64} {bs : List (BitVec 8)} (h : F64gFr rb0 e10 sign buf bs rb)
    (hsp : rb1.sp = rb.sp) (hx0 : rb1.x0 = rb.x0) (hx9 : rb1.x9 = rb.x9) (hx20 : rb1.x20 = rb.x20)
    (h25 : rb1.x25 = rb.x25) (h26 : rb1.x26 = rb.x26) (h27 : rb1.x27 = rb.x27) (h28 : rb1.x28 = rb.x28)
    (hv8 : rb1.simd.v8 = rb.simd.v8) (hv9 : rb1.simd.v9 = rb.simd.v9)
    (hv10 : rb1.simd.v10 = rb.simd.v10) (hv11 : rb1.simd.v11 = rb.simd.v11)
    (hv12 : rb1.simd.v12 = rb.simd.v12) (hv13 : rb1.simd.v13 = rb.simd.v13)
    (hv14 : rb1.simd.v14 = rb.simd.v14) (hv15 : rb1.simd.v15 = rb.simd.v15) :
    F64gFr rb0 e10 sign buf bs rb1 := by
  obtain ⟨hal, hsp0, ⟨a25, a26, a27, a28, a8, a9, a10, a11, a12, a13, a14, a15⟩, hx90, hx200, hx00, hbuf⟩ := h
  exact ⟨hal, hsp.trans hsp0,
    ⟨h25.trans a25, h26.trans a26, h27.trans a27, h28.trans a28,
     by rw [hv8]; exact a8, by rw [hv9]; exact a9, by rw [hv10]; exact a10, by rw [hv11]; exact a11,
     by rw [hv12]; exact a12, by rw [hv13]; exact a13, by rw [hv14]; exact a14, by rw [hv15]; exact a15⟩,
    by rw [hx9]; exact hx90, hx20.trans hx200, hx0.trans hx00, hbuf⟩

private theorem f64g_magic {x M D K R B : Nat} (hK : 0 < K) (hR : 0 < R)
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

private theorem f64g_umulh (x c k : Nat) (hx : x < 2 ^ 64) (hc : c < 2 ^ 64) :
    (BitVec.truncate 64 ((BitVec.zeroExtend 128 (BitVec.ofNat 64 x) * BitVec.ofNat 128 c) >>> 64)
      >>> k).toNat = x * c / 2 ^ 64 / 2 ^ k := by
  have hxc : x * c < 2 ^ 128 := by
    rw [show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 from Nat.pow_add 2 64 64 ▸ rfl]
    exact Nat.mul_lt_mul_of_lt_of_lt hx hc
  have hq : x * c / 2 ^ 64 < 2 ^ 64 := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)).mpr; rw [← Nat.pow_add]; exact hxc
  rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (Nat.lt_trans hx (Nat.pow_lt_pow_right (by decide) (by decide))),
    Nat.mod_eq_of_lt (Nat.lt_trans hc (Nat.pow_lt_pow_right (by decide) (by decide))),
    Nat.mod_eq_of_lt hxc, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hq]

private theorem f64g_div10 (x : Nat) (hx : x < 2 ^ 64) :
    BitVec.truncate 64 ((BitVec.zeroExtend 128 (BitVec.ofNat 64 x) * 14757395258967641293#128) >>> 64)
      >>> 3 = BitVec.ofNat 64 (x / 10) := by
  apply BitVec.eq_of_toNat_eq
  rw [f64g_umulh x _ 3 hx (by decide), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self x 10) hx), Nat.div_div_eq_div_mul]
  exact f64g_magic (K := 10) (R := 2) (B := 2 ^ 64) (by decide) (by decide) (by decide) (by decide) hx

private theorem f64g_div10_z (x : Nat) (hx : x < 2 ^ 64) :
    BitVec.truncate 64 ((BitVec.zeroExtend 128 (BitVec.ofNat 64 x) *
      BitVec.zeroExtend 128 14757395258967641293#64) >>> 64) >>> 3 = BitVec.ofNat 64 (x / 10) := by
  rw [show BitVec.zeroExtend 128 14757395258967641293#64 = 14757395258967641293#128 from by decide]
  exact f64g_div10 x hx

private theorem f64g_beq {a c : Nat} (ha : a < 2 ^ 64) (hc : c < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 c) = (a == c) := by
  by_cases h : a = c
  · subst h; simp
  · have : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 c := by
      intro he; apply h; have := congrArg BitVec.toNat he
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at this
    exact (beq_false_of_ne this).trans (beq_false_of_ne h).symm

private theorem f64g_bv64_le {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    decide (BitVec.ofNat 64 a ≤ BitVec.ofNat 64 b) = decide (a ≤ b) := by
  simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem f64g_bv64_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    decide (BitVec.ofNat 64 a < BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem f64g_inc32 (rem : Nat) :
    BitVec.setWidth 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 rem + BitVec.truncate 32 1#64)) =
      BitVec.ofNat 32 (rem + 1) := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem f64g_sw32 (n : Nat) :
    BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n :=
  BitVec.setWidth_ofNat_of_le (by decide) n

private theorem f64g_madd10 (q r : Nat) :
    BitVec.ofNat 32 (10 * q + r) + BitVec.ofNat 32 q * 4294967286#32 = BitVec.ofNat 32 r := by
  rw [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_comm (BitVec.ofNat 32 10 * BitVec.ofNat 32 q),
    BitVec.add_assoc, BitVec.mul_comm (BitVec.ofNat 32 10), ← BitVec.mul_add,
    show BitVec.ofNat 32 10 + 4294967286#32 = 0#32 from by decide, BitVec.mul_zero, BitVec.add_zero]

private theorem f64g_mod10 (v : Nat) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 v) +
        BitVec.truncate 32 (BitVec.ofNat 64 (v / 10)) * 4294967286#32) = BitVec.ofNat 64 (v % 10) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 10 ∧ v = 10 * q + r :=
    ⟨v / 10, v % 10, Nat.mod_lt v (by decide), (Nat.div_add_mod v 10).symm⟩
  rw [show (10 * q + r) / 10 = q by omega, show (10 * q + r) % 10 = r by omega,
    BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth, f64g_sw32, f64g_sw32, f64g_madd10]
  revert hr; revert r; decide

private theorem f64g_mod10_beq (v : Nat) :
    (BitVec.truncate 32 0#64 + BitVec.truncate 32 (BitVec.ofNat 64 (v / 10)) * 4294967286#32 +
        BitVec.truncate 32 (BitVec.ofNat 64 v) == 0#32) = (v % 10 == 0) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 10 ∧ v = 10 * q + r :=
    ⟨v / 10, v % 10, Nat.mod_lt v (by decide), (Nat.div_add_mod v 10).symm⟩
  rw [show BitVec.truncate 32 0#64 = 0#32 from by decide,
    show (10 * q + r) / 10 = q by omega, show (10 * q + r) % 10 = r by omega,
    BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth, f64g_sw32, f64g_sw32,
    BitVec.zero_add, BitVec.add_comm, f64g_madd10]
  revert hr; revert r; decide

private theorem f64g_mod10_beq_imm (v : Nat) :
    (BitVec.truncate 32 0#64 + BitVec.truncate 32 (BitVec.ofNat 64 (v / 10)) *
        BitVec.truncate 32 18446744073709551606#64 +
        BitVec.truncate 32 (BitVec.ofNat 64 v) == 0#32) = (v % 10 == 0) := by
  rw [show BitVec.truncate 32 18446744073709551606#64 = 4294967286#32 from by decide]
  exact f64g_mod10_beq v

private theorem f64g_lrd0 (l : Nat) (hl : l < 10) :
    (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 l) &&& 1095216660735#64) ==
      0#32) = (l == 0) := by
  revert hl; revert l; decide

/-! ## 2. Pure Model Pieces -/

private def f64gUp (ab vmTz1 : Bool) (vr2 vm2 lrd2 : Nat) (vrTz2 : Bool) : Bool :=
  let lrd3 := if vrTz2 && lrd2 == 5 && vr2 % 2 == 0 then 4 else lrd2
  (vr2 == vm2 && (!ab || !vmTz1)) || decide (5 ≤ lrd3)

private def f64gFin (ab vmTz1 : Bool) (e10 : Int) (vr2 vm2 rem2 lrd2 : Nat) (vrTz2 : Bool) : Nat × Int :=
  ((vr2 + if f64gUp ab vmTz1 vr2 vm2 lrd2 vrTz2 then 1 else 0) % 2 ^ 64, e10 + rem2)

private def f64gOut2 (ab : Bool) (e10 : Int) (vr vp vm rem lrd : Nat) (vrTz : Bool) : Nat × Int :=
  let r := d2dGeneralLoop2 vr vp vm rem lrd vrTz
  f64gFin ab true e10 r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2

private theorem f64gOut2_step (ab : Bool) (e10 : Int) (vr vp vm rem lrd : Nat) (vrTz : Bool)
    (h0 : vm % 10 = 0) (h1 : 1 ≤ vm) :
    f64gOut2 ab e10 vr vp vm rem lrd vrTz =
      f64gOut2 ab e10 (vr / 10) (vp / 10) (vm / 10) (rem + 1) (vr % 10) (vrTz && lrd == 0) := by
  have hl : d2dGeneralLoop2 vr vp vm rem lrd vrTz =
      d2dGeneralLoop2 (vr / 10) (vp / 10) (vm / 10) (rem + 1) (vr % 10) (vrTz && lrd == 0) := by
    rw [d2dGeneralLoop2]; exact dite_eq_right_of_eq_false (eq_false (by omega))
  simp only [f64gOut2, hl]

private theorem f64gOut2_stop (ab : Bool) (e10 : Int) (vr vp vm rem lrd : Nat) (vrTz : Bool)
    (h : vm % 10 ≠ 0 ∨ vm = 0) :
    f64gOut2 ab e10 vr vp vm rem lrd vrTz = f64gFin ab true e10 vr vm rem lrd vrTz := by
  have hl : d2dGeneralLoop2 vr vp vm rem lrd vrTz = (vr, vp, vm, rem, lrd, vrTz) := by
    rw [d2dGeneralLoop2]; exact dite_eq_left_of_eq_true (eq_true h)
  simp only [f64gOut2, hl]

private def f64gAfter1 (ab : Bool) (e10 : Int) (vr vp vm rem lrd : Nat) (vmTz vrTz : Bool) : Nat × Int :=
  if vmTz then f64gOut2 ab e10 vr vp vm rem lrd vrTz else f64gFin ab false e10 vr vm rem lrd vrTz

private def f64gOut1 (ab : Bool) (e10 : Int) (vr vp vm rem lrd : Nat) (vmTz vrTz : Bool) : Nat × Int :=
  let r := d2dGeneralLoop1 vr vp vm rem lrd vmTz vrTz
  f64gAfter1 ab e10 r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1 r.2.2.2.2.2.2

private theorem f64gOut1_step (ab : Bool) (e10 : Int) (vr vp vm rem lrd : Nat)
    (vmTz vrTz : Bool) (h : vm / 10 < vp / 10) :
    f64gOut1 ab e10 vr vp vm rem lrd vmTz vrTz =
      f64gOut1 ab e10 (vr / 10) (vp / 10) (vm / 10) (rem + 1) (vr % 10) (vmTz && vm % 10 == 0)
        (vrTz && lrd == 0) := by
  have hl : d2dGeneralLoop1 vr vp vm rem lrd vmTz vrTz =
      d2dGeneralLoop1 (vr / 10) (vp / 10) (vm / 10) (rem + 1) (vr % 10) (vmTz && vm % 10 == 0)
        (vrTz && lrd == 0) := by
    rw [d2dGeneralLoop1]; exact dite_eq_right_of_eq_false (eq_false (by omega))
  simp only [f64gOut1, hl]

private theorem f64gOut1_stop (ab : Bool) (e10 : Int) (vr vp vm rem lrd : Nat)
    (vmTz vrTz : Bool) (h : vp / 10 ≤ vm / 10) :
    f64gOut1 ab e10 vr vp vm rem lrd vmTz vrTz = f64gAfter1 ab e10 vr vp vm rem lrd vmTz vrTz := by
  have hl : d2dGeneralLoop1 vr vp vm rem lrd vmTz vrTz = (vr, vp, vm, rem, lrd, vmTz, vrTz) := by
    rw [d2dGeneralLoop1]; exact dite_eq_left_of_eq_true (eq_true h)
  simp only [f64gOut1, hl]

private theorem f64g_model (st : D2DStep3) (ab : Bool) (h : (st.vmTz || st.vrTz) = true) :
    d2dStep4 st ab = f64gOut1 ab st.e10 st.vr st.vp st.vm 0 0 st.vmTz st.vrTz := by
  unfold d2dStep4 f64gOut1 f64gAfter1 f64gOut2
  simp only [h, ↓reduceIte]
  generalize d2dGeneralLoop1 st.vr st.vp st.vm 0 0 st.vmTz st.vrTz = t
  obtain ⟨a, b, c, d, e, f, g⟩ := t; cases f <;> rfl

private theorem f64g_sane {z : Bool} {m : Nat} (hs : z = true → 1 ≤ m) :
    (z && m % 10 == 0) = true → 1 ≤ m / 10 := by
  intro h; rw [Bool.and_eq_true, beq_iff_eq] at h; have := hs h.1; omega

/-! ## 3. Machine Segments (`+0x580`, `+0x53c`, `+0x538`, `+0x4f8`, `+0x4d8`, `+0x44c`, `+0x3fc`, `+0x3c8`) -/

section GeneralSegments

set_option atomsep.symexec.lintX30 false

set_option hygiene false in
local macro "f64g_gen" rb1:ident "keeping" "[" rs:ident,* "]" "as" "[" hs:invBinderItem,* "]" "from" hfr:ident "=>" hfr1:ident : tactic =>
  `(tactic| (
    sym_generalize_regs $rb1 keeping [sp, x0, x9, x20, x25, x26, x27, x28,
      v8, v9, v10, v11, v12, v13, v14, v15, $rs,*]
      as [hsp_, hx0_, hx9_, hx20_, h25_, h26_, h27_, h28_,
          hv8_, hv9_, hv10_, hv11_, hv12_, hv13_, hv14_, hv15_, $hs,*]
    have $hfr1 := ($hfr).transfer hsp_ hx0_ hx9_ hx20_ h25_ h26_ h27_ h28_
      hv8_ hv9_ hv10_ hv11_ hv12_ hv13_ hv14_ hv15_))

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
  {wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId)}
  {rb0 : MachineRegs} {e10 : Int} {sign : Bool} {buf : BitVec 64} {bs : List (BitVec 8)}

private theorem f64g_fin (hP : Format64PrettyOk onExit pl mm wm)
    (rb : MachineRegs) (up : Bool) (vr rem : Nat) (hfr : F64gFr rb0 e10 sign buf bs rb)
    (hx16 : rb.x16 = BitVec.ofNat 64 vr) (hx8 : rb.x8 = if up then 1#64 else 0#64)
    (hx12 : rb.x12.setWidth 32 = BitVec.ofNat 32 rem)
    (hd : (vr + if up then 1 else 0) % 2 ^ 64 < 10 ^ 17) (hk1 : -324 ≤ e10 + rem) (hk2 : e10 + rem ≤ 308) :
    Reaches onExit (pl.atomAddr format64AtomId + 0x580#64)
      (CodeAtomLoaded format64Atom pl ∗ regsOwn rb ∗ f64gFrame onExit pl mm wm rb0 buf bs)
      (f64ExitPost rb0 buf (ryuLayout64 sign ((vr + if up then 1 else 0) % 2 ^ 64) (e10 + rem))) := by
  obtain ⟨hal, hsp, hhi, hx9, hx20, hx0, hbuf⟩ := hfr
  norm_regs; sym_steps to 0x598
  refine Reaches.mono_pre (f64gFrame_leave onExit pl mm wm rb0 _ buf bs)
    (hP rb0 _ buf bs sign ((vr + if up then 1 else 0) % 2 ^ 64) (e10 + rem)
      hal hsp hhi ?_ rfl ?_ hx20 hx0 hbuf hd hk1 hk2)
  · dsimp only []; rw [hx16, hx8]; cases up <;> apply BitVec.eq_of_toNat_eq <;> simp
  · dsimp only []
    have hw9 : rb.x9.truncate 32 = BitVec.ofInt 32 e10 := by simpa [BitVec.truncate_eq_setWidth] using hx9
    have hw12 : rb.x12.truncate 32 = BitVec.ofNat 32 rem := by simpa [BitVec.truncate_eq_setWidth] using hx12
    rw [BitVec.zeroExtend_eq_setWidth]; congr 1; rw [hw9, hw12, BitVec.ofInt_add, BitVec.ofInt_natCast]

private theorem f64g_merge (hP : Format64PrettyOk onExit pl mm wm)
    (rb : MachineRegs) (ab vmTz1 vrTz2 : Bool) (vr2 vm2 rem2 lrd2 : Nat)
    (hfr : F64gFr rb0 e10 sign buf bs rb)
    (hx16 : rb.x16 = BitVec.ofNat 64 vr2) (hx11 : rb.x11 = BitVec.ofNat 64 vm2)
    (hx15 : rb.x15.setWidth 32 = BitVec.ofNat 32 lrd2)
    (hx14 : rb.x14.setWidth 32 = if vrTz2 then 1#32 else 0#32)
    (hx13 : rb.x13.setWidth 32 = if vmTz1 then 1#32 else 0#32)
    (hx8 : rb.x8 &&& 1#64 = 0#64 ↔ ab = true) (hx12 : rb.x12.setWidth 32 = BitVec.ofNat 32 rem2)
    (hlrd : lrd2 < 10) (hvr : vr2 < 2 ^ 64) (hvm : vm2 < 2 ^ 64)
    (hd : (f64gFin ab vmTz1 e10 vr2 vm2 rem2 lrd2 vrTz2).1 < 10 ^ 17)
    (hk1 : -324 ≤ (f64gFin ab vmTz1 e10 vr2 vm2 rem2 lrd2 vrTz2).2)
    (hk2 : (f64gFin ab vmTz1 e10 vr2 vm2 rem2 lrd2 vrTz2).2 ≤ 308) :
    Reaches onExit (pl.atomAddr format64AtomId + 0x53c#64)
      (CodeAtomLoaded format64Atom pl ∗ regsOwn rb ∗ f64gFrame onExit pl mm wm rb0 buf bs)
      (f64ExitPost rb0 buf (ryuLayout64 sign (f64gFin ab vmTz1 e10 vr2 vm2 rem2 lrd2 vrTz2).1
        (f64gFin ab vmTz1 e10 vr2 vm2 rem2 lrd2 vrTz2).2)) := by
  have hab : rb.x8.getLsbD 0 = !ab := by
    have h0 : rb.x8.getLsbD 0 = false ↔ rb.x8 &&& 1#64 = 0#64 := by
      rw [← BitVec.toNat_inj, BitVec.toNat_and, BitVec.getLsbD_eq_getElem (by decide),
        BitVec.getElem_eq_testBit_toNat]
      simp [Nat.testBit_zero, Nat.and_one_is_mod]
    cases hb : rb.x8.getLsbD 0 <;> cases hab' : ab
    · exfalso; have := hx8.mp (h0.mp hb); rw [hab'] at this; cases this
    · rfl
    · rfl
    · exfalso; have := h0.mpr (hx8.mpr hab'); rw [hb] at this; cases this
  have hp : (!(BitVec.ofNat 64 vr2).getLsbD 0) = (vr2 % 2 == 0) := by
    rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvr, Nat.testBit_zero, Bool.eq_iff_iff]; simp
  have hq : (BitVec.ofNat 64 vr2 != BitVec.ofNat 64 vm2) = !(vr2 == vm2) := by
    rw [bne, f64g_beq hvr hvm]
  have hw15 : rb.x15.truncate 32 = BitVec.ofNat 32 lrd2 := by simpa [BitVec.truncate_eq_setWidth] using hx15
  have hw14 : rb.x14.truncate 32 = if vrTz2 then 1#32 else 0#32 := by simpa [BitVec.truncate_eq_setWidth] using hx14
  have hw13 : rb.x13.truncate 32 = if vmTz1 then 1#32 else 0#32 := by simpa [BitVec.truncate_eq_setWidth] using hx13
  norm_regs; sym_steps to 0x580
  f64g_gen rb1 keeping [x16, x8, x12] as [hx161, hx81, hx121] from hfr => hfr1
  refine f64g_fin hP rb1 (f64gUp ab vmTz1 vr2 vm2 lrd2 vrTz2) vr2 rem2 hfr1
    (hx161.trans hx16) ?_ (by rw [hx121]; exact hx12) hd hk1 hk2
  rw [hx81, hx16, hx11, hw15, hw14, hw13, hp, hq]
  unfold f64gUp; generalize (vr2 % 2 == 0) = p; generalize (vr2 == vm2) = q
  clear hd hk1 hk2 hx15 hw15 hp hq hab hx8 hx81
  revert hlrd; revert lrd2; cases p <;> cases q <;> cases ab <;> cases vmTz1 <;> cases vrTz2 <;> decide

private theorem f64g_538 (hP : Format64PrettyOk onExit pl mm wm)
    (rb : MachineRegs) (ab vmTz1 vrTz2 : Bool) (vr2 vm2 rem2 lrd2 : Nat)
    (hfr : F64gFr rb0 e10 sign buf bs rb)
    (hx10 : rb.x10 = BitVec.ofNat 64 vr2) (hx11 : rb.x11 = BitVec.ofNat 64 vm2)
    (hx15 : rb.x15.setWidth 32 = BitVec.ofNat 32 lrd2)
    (hx14 : rb.x14.setWidth 32 = if vrTz2 then 1#32 else 0#32)
    (hx13 : rb.x13.setWidth 32 = if vmTz1 then 1#32 else 0#32)
    (hx8 : rb.x8 &&& 1#64 = 0#64 ↔ ab = true) (hx12 : rb.x12.setWidth 32 = BitVec.ofNat 32 rem2)
    (hlrd : lrd2 < 10) (hvr : vr2 < 2 ^ 64) (hvm : vm2 < 2 ^ 64)
    (hd : (f64gFin ab vmTz1 e10 vr2 vm2 rem2 lrd2 vrTz2).1 < 10 ^ 17)
    (hk1 : -324 ≤ (f64gFin ab vmTz1 e10 vr2 vm2 rem2 lrd2 vrTz2).2)
    (hk2 : (f64gFin ab vmTz1 e10 vr2 vm2 rem2 lrd2 vrTz2).2 ≤ 308) :
    Reaches onExit (pl.atomAddr format64AtomId + 0x538#64)
      (CodeAtomLoaded format64Atom pl ∗ regsOwn rb ∗ f64gFrame onExit pl mm wm rb0 buf bs)
      (f64ExitPost rb0 buf (ryuLayout64 sign (f64gFin ab vmTz1 e10 vr2 vm2 rem2 lrd2 vrTz2).1
        (f64gFin ab vmTz1 e10 vr2 vm2 rem2 lrd2 vrTz2).2)) := by
  norm_regs; sym_steps to 0x53c
  exact f64g_merge hP _ ab vmTz1 vrTz2 vr2 vm2 rem2 lrd2 hfr hx10 hx11 hx15 hx14 hx13 hx8 hx12
    hlrd hvr hvm hd hk1 hk2

private theorem f64g_loop2 (hP : Format64PrettyOk onExit pl mm wm) (ab : Bool) (vm : Nat) :
    ∀ (rb : MachineRegs) (vrTz : Bool) (vr vp rem lrd : Nat),
      F64gFr rb0 e10 sign buf bs rb →
      rb.x10 = BitVec.ofNat 64 vr → rb.x1 = BitVec.ofNat 64 (vm / 10) →
      rb.x15.setWidth 32 = BitVec.ofNat 32 lrd → rb.x14.setWidth 32 = (if vrTz then 1#32 else 0#32) →
      rb.x13.setWidth 32 = 1#32 → (rb.x8 &&& 1#64 = 0#64 ↔ ab = true) →
      rb.x12.setWidth 32 = BitVec.ofNat 32 rem →
      rb.x17 = 14757395258967641293#64 → rb.x18.setWidth 32 = 4294967286#32 →
      lrd < 10 → vr < 2 ^ 64 → vm < 2 ^ 64 → vm % 10 = 0 → 1 ≤ vm →
      (f64gOut2 ab e10 vr vp vm rem lrd vrTz).1 < 10 ^ 17 →
      -324 ≤ (f64gOut2 ab e10 vr vp vm rem lrd vrTz).2 → (f64gOut2 ab e10 vr vp vm rem lrd vrTz).2 ≤ 308 →
      Reaches onExit (pl.atomAddr format64AtomId + 0x4f8#64)
        (CodeAtomLoaded format64Atom pl ∗ regsOwn rb ∗ f64gFrame onExit pl mm wm rb0 buf bs)
        (f64ExitPost rb0 buf (ryuLayout64 sign (f64gOut2 ab e10 vr vp vm rem lrd vrTz).1
          (f64gOut2 ab e10 vr vp vm rem lrd vrTz).2)) := by
  induction vm using Nat.strongRecOn with
  | ind vm ih =>
    intro rb vrTz vr vp rem lrd hfr hx10 hx1 hx15 hx14 hx13 hx8 hx12 hx17 hx18
      hlrd hvr hvm h0 h1 hd hk1 hk2
    rw [f64gOut2_step ab e10 vr vp vm rem lrd vrTz h0 h1] at hd hk1 hk2 ⊢
    have hdivm := f64g_div10_z (vm / 10) (by omega)
    have hdivr := f64g_div10_z vr hvr
    have hw15 : rb.x15.truncate 32 = BitVec.ofNat 32 lrd := by simpa [BitVec.truncate_eq_setWidth] using hx15
    have hw14 : rb.x14.truncate 32 = if vrTz then 1#32 else 0#32 := by simpa [BitVec.truncate_eq_setWidth] using hx14
    have hw12 : rb.x12.truncate 32 = BitVec.ofNat 32 rem := by simpa [BitVec.truncate_eq_setWidth] using hx12
    have hw18 : rb.x18.truncate 32 = 4294967286#32 := by simpa [BitVec.truncate_eq_setWidth] using hx18
    norm_regs; sym_steps to 0x530; sym_branch hbr
    · rw [hx1, hx17, hw18, hdivm, f64g_mod10_beq (vm / 10)] at hbr
      have hc : vm / 10 % 10 = 0 := beq_iff_eq.mp hbr
      f64g_gen rb1 keeping [x10, x1, x15, x14, x13, x8, x12, x17, x18]
        as [hx101, hx1_1, hx151, hx141, hx131, hx81, hx121, hx171, hx181] from hfr => hfr1
      refine ih (vm / 10) (by omega) rb1 (vrTz && lrd == 0) (vr / 10) (vp / 10) (rem + 1) (vr % 10)
        hfr1 ?_ ?_ ?_ ?_ (by rw [hx131]; exact hx13) (by rw [hx81]; exact hx8) ?_
        (hx171.trans hx17) (by rw [hx181]; exact hx18)
        (by omega) (by omega) (by omega) hc (by omega) hd hk1 hk2
      · rw [hx101, hx10, hx17, hdivr]
      · rw [hx1_1, hx1, hx17, hdivm]
      · rw [hx151, hx10, hx17, hw18, hdivr, f64g_mod10 vr]; exact f64g_sw32 (vr % 10)
      · rw [hx141, hw15, hw14, bne, f64g_lrd0 lrd hlrd]; cases vrTz <;> cases (lrd == 0) <;> decide
      · rw [hx121, hw12]; exact f64g_inc32 rem
    · rw [hx1, hx17, hw18, hdivm, f64g_mod10_beq (vm / 10)] at hbr
      have hc : vm / 10 % 10 ≠ 0 := beq_eq_false_iff_ne.mp hbr
      rw [f64gOut2_stop _ _ _ _ _ _ _ _ (Or.inl hc)] at hd hk1 hk2 ⊢
      sym_steps to 0x53c
      f64g_gen rb1 keeping [x16, x11, x15, x14, x13, x8, x12]
        as [hx161, hx111, hx151, hx141, hx131, hx81, hx121] from hfr => hfr1
      refine f64g_merge hP rb1 ab true (vrTz && lrd == 0) (vr / 10) (vm / 10) (rem + 1) (vr % 10)
        hfr1 ?_ (hx111.trans hx1) ?_ ?_ (by rw [hx131]; exact hx13) (by rw [hx81]; exact hx8) ?_
        (by omega) (by omega) (by omega) hd hk1 hk2
      · rw [hx161, hx10, hx17, hdivr]
      · rw [hx151, hx10, hx17, hw18, hdivr, f64g_mod10 vr]; exact f64g_sw32 (vr % 10)
      · rw [hx141, hw15, hw14, bne, f64g_lrd0 lrd hlrd]; cases vrTz <;> cases (lrd == 0) <;> decide
      · rw [hx121, hw12]; exact f64g_inc32 rem

private theorem f64g_4d8 (hP : Format64PrettyOk onExit pl mm wm)
    (rb : MachineRegs) (ab vrTz : Bool) (vr vp vm rem lrd : Nat)
    (hfr : F64gFr rb0 e10 sign buf bs rb)
    (hx10 : rb.x10 = BitVec.ofNat 64 vr) (hx11 : rb.x11 = BitVec.ofNat 64 vm)
    (hx15 : rb.x15.setWidth 32 = BitVec.ofNat 32 lrd)
    (hx14 : rb.x14.setWidth 32 = if vrTz then 1#32 else 0#32)
    (hx13 : rb.x13.setWidth 32 = 1#32) (hx8 : rb.x8 &&& 1#64 = 0#64 ↔ ab = true)
    (hx12 : rb.x12.setWidth 32 = BitVec.ofNat 32 rem)
    (hlrd : lrd < 10) (hvr : vr < 2 ^ 64) (hvm : vm < 2 ^ 64) (h1 : 1 ≤ vm)
    (hd : (f64gOut2 ab e10 vr vp vm rem lrd vrTz).1 < 10 ^ 17)
    (hk1 : -324 ≤ (f64gOut2 ab e10 vr vp vm rem lrd vrTz).2)
    (hk2 : (f64gOut2 ab e10 vr vp vm rem lrd vrTz).2 ≤ 308) :
    Reaches onExit (pl.atomAddr format64AtomId + 0x4d8#64)
      (CodeAtomLoaded format64Atom pl ∗ regsOwn rb ∗ f64gFrame onExit pl mm wm rb0 buf bs)
      (f64ExitPost rb0 buf (ryuLayout64 sign (f64gOut2 ab e10 vr vp vm rem lrd vrTz).1
        (f64gOut2 ab e10 vr vp vm rem lrd vrTz).2)) := by
  have hdiv := f64g_div10 vm hvm
  norm_regs; sym_steps to 0x4f4; sym_branch hbr
  · rw [hx11, hdiv, bne, f64g_mod10_beq_imm vm] at hbr
    have hc : vm % 10 ≠ 0 := by
      have : (vm % 10 == 0) = false := by revert hbr; cases (vm % 10 == 0) <;> decide
      exact beq_eq_false_iff_ne.mp this
    rw [f64gOut2_stop _ _ _ _ _ _ _ _ (Or.inl hc)] at hd hk1 hk2 ⊢
    f64g_gen rb1 keeping [x10, x11, x15, x14, x13, x8, x12]
      as [hx101, hx111, hx151, hx141, hx131, hx81, hx121] from hfr => hfr1
    exact f64g_538 hP rb1 ab true vrTz vr vm rem lrd hfr1 (hx101.trans hx10) (hx111.trans hx11)
      (by rw [hx151]; exact hx15) (by rw [hx141]; exact hx14) (by rw [hx131]; exact hx13)
      (by rw [hx81]; exact hx8) (by rw [hx121]; exact hx12) hlrd hvr hvm hd hk1 hk2
  · rw [hx11, hdiv, bne, f64g_mod10_beq_imm vm] at hbr
    have hc : vm % 10 = 0 := by
      have : (vm % 10 == 0) = true := by revert hbr; cases (vm % 10 == 0) <;> decide
      exact beq_iff_eq.mp this
    f64g_gen rb1 keeping [x10, x1, x15, x14, x13, x8, x12, x17, x18]
      as [hx101, hx1_1, hx151, hx141, hx131, hx81, hx121, hx171, hx181] from hfr => hfr1
    refine f64g_loop2 hP ab vm rb1 vrTz vr vp rem lrd hfr1 (hx101.trans hx10) ?_
      (by rw [hx151]; exact hx15) (by rw [hx141]; exact hx14) (by rw [hx131]; exact hx13)
      (by rw [hx81]; exact hx8) (by rw [hx121]; exact hx12) hx171 (by rw [hx181]; decide)
      hlrd hvr hvm hc h1 hd hk1 hk2
    rw [hx1_1, hx11, hdiv]

private theorem f64g_after (hP : Format64PrettyOk onExit pl mm wm)
    (rb : MachineRegs) (ab vmTz vrTz : Bool) (vr vp vm rem lrd : Nat)
    (hfr : F64gFr rb0 e10 sign buf bs rb)
    (hx10 : rb.x10 = BitVec.ofNat 64 vr) (hx11 : rb.x11 = BitVec.ofNat 64 vm)
    (hx15 : rb.x15.setWidth 32 = BitVec.ofNat 32 lrd)
    (hx14 : rb.x14.setWidth 32 = if vrTz then 1#32 else 0#32)
    (hx13 : rb.x13.setWidth 32 = if vmTz then 1#32 else 0#32)
    (hx8 : rb.x8 &&& 1#64 = 0#64 ↔ ab = true) (hx12 : rb.x12.setWidth 32 = BitVec.ofNat 32 rem)
    (hlrd : lrd < 10) (hvr : vr < 2 ^ 64) (hvm : vm < 2 ^ 64) (hs : vmTz = true → 1 ≤ vm)
    (hd : (f64gAfter1 ab e10 vr vp vm rem lrd vmTz vrTz).1 < 10 ^ 17)
    (hk1 : -324 ≤ (f64gAfter1 ab e10 vr vp vm rem lrd vmTz vrTz).2)
    (hk2 : (f64gAfter1 ab e10 vr vp vm rem lrd vmTz vrTz).2 ≤ 308) :
    Reaches onExit (pl.atomAddr format64AtomId + 0x44c#64)
      (CodeAtomLoaded format64Atom pl ∗ regsOwn rb ∗ f64gFrame onExit pl mm wm rb0 buf bs)
      (f64ExitPost rb0 buf (ryuLayout64 sign (f64gAfter1 ab e10 vr vp vm rem lrd vmTz vrTz).1
        (f64gAfter1 ab e10 vr vp vm rem lrd vmTz vrTz).2)) := by
  have hw13 : rb.x13.truncate 32 = if vmTz then 1#32 else 0#32 := by simpa [BitVec.truncate_eq_setWidth] using hx13
  norm_regs; sym_branch hbr
  · rw [hw13] at hbr; have htz : vmTz = true := by revert hbr; cases vmTz <;> decide
    subst htz; simp only [f64gAfter1, ↓reduceIte] at hd hk1 hk2 ⊢; simp only [↓reduceIte] at hx13
    exact f64g_4d8 hP _ ab vrTz vr vp vm rem lrd hfr hx10 hx11 hx15 hx14 hx13 hx8 hx12
      hlrd hvr hvm (hs rfl) hd hk1 hk2
  · rw [hw13] at hbr; have htz : vmTz = false := by revert hbr; cases vmTz <;> decide
    subst htz; simp only [f64gAfter1, Bool.false_eq_true, ↓reduceIte] at hd hk1 hk2 ⊢
    sym_steps to 0x538
    exact f64g_538 hP _ ab false vrTz vr vm rem lrd hfr hx10 hx11 hx15 hx14 hx13 hx8 hx12
      hlrd hvr hvm hd hk1 hk2

private theorem f64g_loop1 (hP : Format64PrettyOk onExit pl mm wm) (ab : Bool) (vp : Nat) :
    ∀ (rb : MachineRegs) (vmTz vrTz : Bool) (vr vm rem lrd : Nat),
      F64gFr rb0 e10 sign buf bs rb →
      rb.x2 = BitVec.ofNat 64 vr → rb.x3 = BitVec.ofNat 64 vm →
      rb.x1 = BitVec.ofNat 64 (vm / 10) → rb.x18 = BitVec.ofNat 64 (vp / 10) →
      rb.x16 = 14757395258967641293#64 → rb.x17.setWidth 32 = 4294967286#32 →
      rb.x15.setWidth 32 = BitVec.ofNat 32 lrd →
      rb.x14.setWidth 32 = (if vrTz then 1#32 else 0#32) →
      rb.x13.setWidth 32 = (if vmTz then 1#32 else 0#32) →
      (rb.x8 &&& 1#64 = 0#64 ↔ ab = true) → rb.x12.setWidth 32 = BitVec.ofNat 32 rem →
      lrd < 10 → vr < 2 ^ 64 → vp < 2 ^ 64 → vm < 2 ^ 64 →
      vm / 10 < vp / 10 → (vmTz = true → 1 ≤ vm) →
      (f64gOut1 ab e10 vr vp vm rem lrd vmTz vrTz).1 < 10 ^ 17 →
      -324 ≤ (f64gOut1 ab e10 vr vp vm rem lrd vmTz vrTz).2 →
      (f64gOut1 ab e10 vr vp vm rem lrd vmTz vrTz).2 ≤ 308 →
      Reaches onExit (pl.atomAddr format64AtomId + 0x3fc#64)
        (CodeAtomLoaded format64Atom pl ∗ regsOwn rb ∗ f64gFrame onExit pl mm wm rb0 buf bs)
        (f64ExitPost rb0 buf (ryuLayout64 sign (f64gOut1 ab e10 vr vp vm rem lrd vmTz vrTz).1
          (f64gOut1 ab e10 vr vp vm rem lrd vmTz vrTz).2)) := by
  induction vp using Nat.strongRecOn with
  | ind vp ih =>
    intro rb vmTz vrTz vr vm rem lrd hfr hx2 hx3 hx1 hx18 hx16 hx17 hx15 hx14 hx13 hx8 hx12
      hlrd hvr hvp hvm hgt hs hd hk1 hk2
    rw [f64gOut1_step ab e10 vr vp vm rem lrd vmTz vrTz hgt] at hd hk1 hk2 ⊢
    have hs2 := f64g_sane (z := vmTz) (m := vm) hs
    have h1 := f64g_div10_z (vp / 10) (by omega)
    have h2 := f64g_div10_z (vm / 10) (by omega)
    have h3 := f64g_div10_z vr hvr
    have hw17 : rb.x17.truncate 32 = 4294967286#32 := by simpa [BitVec.truncate_eq_setWidth] using hx17
    have hw15 : rb.x15.truncate 32 = BitVec.ofNat 32 lrd := by simpa [BitVec.truncate_eq_setWidth] using hx15
    have hw14 : rb.x14.truncate 32 = if vrTz then 1#32 else 0#32 := by simpa [BitVec.truncate_eq_setWidth] using hx14
    have hw13 : rb.x13.truncate 32 = if vmTz then 1#32 else 0#32 := by simpa [BitVec.truncate_eq_setWidth] using hx13
    have hw12 : rb.x12.truncate 32 = BitVec.ofNat 32 rem := by simpa [BitVec.truncate_eq_setWidth] using hx12
    norm_regs; sym_steps to 0x448; sym_branch hbr
    · rw [hx18, hx1, hx16, h1, h2, f64g_bv64_lt (by omega) (by omega)] at hbr
      have hlt : vm / 10 / 10 < vp / 10 / 10 := of_decide_eq_true hbr
      f64g_gen rb1 keeping [x2, x3, x1, x18, x16, x17, x15, x14, x13, x8, x12]
        as [hx21, hx31, hx1_1, hx181, hx161, hx171, hx151, hx141, hx131, hx81, hx121] from hfr => hfr1
      refine ih (vp / 10) (by omega) rb1 (vmTz && vm % 10 == 0) (vrTz && lrd == 0)
        (vr / 10) (vm / 10) (rem + 1) (vr % 10) hfr1 ?_ (hx31.trans hx1) ?_ ?_
        (hx161.trans hx16) (by rw [hx171]; exact hx17) ?_ ?_ ?_ (by rw [hx81]; exact hx8) ?_
        (by omega) (by omega) (by omega) (by omega) hlt hs2 hd hk1 hk2
      · rw [hx21, hx2, hx16, h3]
      · rw [hx1_1, hx1, hx16, h2]
      · rw [hx181, hx18, hx16, h1]
      · rw [hx151, hx2, hx16, hw17, h3, f64g_mod10 vr]; exact f64g_sw32 (vr % 10)
      · rw [hx141, hw15, hw14, bne, f64g_lrd0 lrd hlrd]; cases vrTz <;> cases (lrd == 0) <;> decide
      · rw [hx131, hx1, hx3, hw17, hw13, bne, f64g_mod10_beq vm]; cases vmTz <;> cases (vm % 10 == 0) <;> decide
      · rw [hx121, hw12]; exact f64g_inc32 rem
    · rw [hx18, hx1, hx16, h1, h2, f64g_bv64_lt (by omega) (by omega)] at hbr
      have hle : vp / 10 / 10 ≤ vm / 10 / 10 := Nat.not_lt.mp (of_decide_eq_false hbr)
      rw [f64gOut1_stop _ _ _ _ _ _ _ _ _ hle] at hd hk1 hk2 ⊢
      f64g_gen rb1 keeping [x10, x11, x15, x14, x13, x8, x12]
        as [hx101, hx111, hx151, hx141, hx131, hx81, hx121] from hfr => hfr1
      refine f64g_after hP rb1 ab (vmTz && vm % 10 == 0) (vrTz && lrd == 0)
        (vr / 10) (vp / 10) (vm / 10) (rem + 1) (vr % 10) hfr1 ?_ (hx111.trans hx1)
        ?_ ?_ ?_ (by rw [hx81]; exact hx8) ?_ (by omega) (by omega) (by omega) hs2 hd hk1 hk2
      · rw [hx101, hx2, hx16, h3]
      · rw [hx151, hx2, hx16, hw17, h3, f64g_mod10 vr]; exact f64g_sw32 (vr % 10)
      · rw [hx141, hw15, hw14, bne, f64g_lrd0 lrd hlrd]; cases vrTz <;> cases (lrd == 0) <;> decide
      · rw [hx131, hx1, hx3, hw17, hw13, bne, f64g_mod10_beq vm]; cases vmTz <;> cases (vm % 10 == 0) <;> decide
      · rw [hx121, hw12]; exact f64g_inc32 rem

private theorem f64g_4cc (hP : Format64PrettyOk onExit pl mm wm)
    (rb : MachineRegs) (ab vmTz vrTz : Bool) (vr vp vm : Nat)
    (hfr : F64gFr rb0 e10 sign buf bs rb)
    (hx10 : rb.x10 = BitVec.ofNat 64 vr) (hx11 : rb.x11 = BitVec.ofNat 64 vm)
    (hx14 : rb.x14.setWidth 32 = if vrTz then 1#32 else 0#32)
    (hx13 : rb.x13.setWidth 32 = if vmTz then 1#32 else 0#32)
    (hx8 : rb.x8 &&& 1#64 = 0#64 ↔ ab = true) (hvr : vr < 2 ^ 64) (hvm : vm < 2 ^ 64)
    (hs : vmTz = true → 1 ≤ vm)
    (hd : (f64gAfter1 ab e10 vr vp vm 0 0 vmTz vrTz).1 < 10 ^ 17)
    (hk1 : -324 ≤ (f64gAfter1 ab e10 vr vp vm 0 0 vmTz vrTz).2)
    (hk2 : (f64gAfter1 ab e10 vr vp vm 0 0 vmTz vrTz).2 ≤ 308) :
    Reaches onExit (pl.atomAddr format64AtomId + 0x4cc#64)
      (CodeAtomLoaded format64Atom pl ∗ regsOwn rb ∗ f64gFrame onExit pl mm wm rb0 buf bs)
      (f64ExitPost rb0 buf (ryuLayout64 sign (f64gAfter1 ab e10 vr vp vm 0 0 vmTz vrTz).1
        (f64gAfter1 ab e10 vr vp vm 0 0 vmTz vrTz).2)) := by
  have hw13 : rb.x13.truncate 32 = if vmTz then 1#32 else 0#32 := by simpa [BitVec.truncate_eq_setWidth] using hx13
  norm_regs; sym_steps to 0x4d4; sym_branch hbr
  · rw [hw13] at hbr; have hmz : vmTz = false := by revert hbr; cases vmTz <;> decide
    subst hmz; simp only [f64gAfter1, Bool.false_eq_true, ↓reduceIte] at hx13 hd hk1 hk2 ⊢
    f64g_gen rb1 keeping [x10, x11, x15, x14, x13, x8, x12]
      as [hx101, hx111, hx151, hx141, hx131, hx81, hx121] from hfr => hfr1
    exact f64g_538 hP rb1 ab false vrTz vr vm 0 0 hfr1 (hx101.trans hx10) (hx111.trans hx11)
      (by rw [hx151]; decide) (by rw [hx141]; exact hx14) (by rw [hx131]; exact hx13)
      (by rw [hx81]; exact hx8) (by rw [hx121]; decide) (by decide) hvr hvm hd hk1 hk2
  · rw [hw13] at hbr; have hmz : vmTz = true := by revert hbr; cases vmTz <;> decide
    subst hmz; simp only [f64gAfter1, ↓reduceIte] at hx13 hd hk1 hk2 ⊢
    f64g_gen rb1 keeping [x10, x11, x15, x14, x13, x8, x12]
      as [hx101, hx111, hx151, hx141, hx131, hx81, hx121] from hfr => hfr1
    exact f64g_4d8 hP rb1 ab vrTz vr vp vm 0 0 hfr1 (hx101.trans hx10) (hx111.trans hx11)
      (by rw [hx151]; decide) (by rw [hx141]; exact hx14) (by rw [hx131]; exact hx13)
      (by rw [hx81]; exact hx8) (by rw [hx121]; decide) (by decide) hvr hvm (hs rfl) hd hk1 hk2

/-- The general Step 4 branch, from `format64 + 0x3c8` to `ret`. -/
theorem format64_step4_general_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId))
    (hpretty : Format64PrettyOk onExit pl mm wm) :
    Format64Step4GeneralOk onExit pl mm wm := by
  intro rb0 rb buf bs sign ab st hal hsp hhi hx10 hx15 hx11 hx9 hx13 hx14 hx8
    hx20 hx0 hbuf hvr hvp hvm htz hsane hres
  obtain ⟨hd, hk1, hk2⟩ := hres
  rw [f64g_model st ab htz] at hd hk1 hk2 ⊢
  have hfr : F64gFr rb0 st.e10 sign buf bs rb := ⟨hal, hsp, hhi, hx9, hx20, hx0, hbuf⟩
  clear hal hsp hhi hx9 hx20 hx0 hbuf
  have hx13' : rb.x13.setWidth 32 = if st.vmTz then 1#32 else 0#32 := by rw [hx13]; cases st.vmTz <;> decide
  have hx14' : rb.x14.setWidth 32 = if st.vrTz then 1#32 else 0#32 := by rw [hx14]; cases st.vrTz <;> decide
  clear hx13 hx14
  have h1 := f64g_div10 st.vp hvp
  have h2 := f64g_div10 st.vm hvm
  refine Reaches.mono_pre (f64gFrame_enter onExit pl mm wm rb0 rb buf bs) ?_
  dsimp only [f64J1GeneralOff]; norm_regs; sym_steps to 0x3e4; sym_branch hbr
  · rw [hx15, hx11, h1, h2, f64g_bv64_le (by omega) (by omega)] at hbr
    have hle : st.vp / 10 ≤ st.vm / 10 := of_decide_eq_true hbr
    rw [f64gOut1_stop _ _ _ _ _ _ _ _ _ hle] at hd hk1 hk2 ⊢
    f64g_gen rb1 keeping [x10, x11, x14, x13, x8]
      as [hx101, hx111, hx141, hx131, hx81] from hfr => hfr1
    exact f64g_4cc hpretty rb1 ab st.vmTz st.vrTz st.vr st.vp st.vm hfr1
      (hx101.trans hx10) (hx111.trans hx11) (by rw [hx141]; exact hx14')
      (by rw [hx131]; exact hx13') (by rw [hx81]; exact hx8) hvr hvm hsane hd hk1 hk2
  · rw [hx15, hx11, h1, h2, f64g_bv64_le (by omega) (by omega)] at hbr
    have hgt : st.vm / 10 < st.vp / 10 := Nat.lt_of_not_ge (of_decide_eq_false hbr)
    sym_steps to 0x3fc
    f64g_gen rb1 keeping [x2, x3, x1, x18, x16, x17, x15, x14, x13, x8, x12]
      as [hx21, hx31, hx1_1, hx181, hx161, hx171, hx151, hx141, hx131, hx81, hx121] from hfr => hfr1
    refine f64g_loop1 hpretty ab st.vp rb1 st.vmTz st.vrTz st.vr st.vm 0 0 hfr1
      (hx21.trans hx10) (hx31.trans hx11) ?_ ?_ hx161 (by rw [hx171]; decide)
      (by rw [hx151]; decide) (by rw [hx141]; exact hx14') (by rw [hx131]; exact hx13')
      (by rw [hx81]; exact hx8) (by rw [hx121]; decide) (by decide)
      hvr hvp hvm hgt hsane hd hk1 hk2
    · rw [hx1_1, hx11, h2]
    · rw [hx181, hx15, h1]

end GeneralSegments

end CaseStudies.Ryu.Proofs.V2

end
