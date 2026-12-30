/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.V2.Format32.Join
import CaseStudies.Ryu.Proofs.Shared.Format32.Step4Lemmas
import CaseStudies.Ryu.Proofs.V2.Format32.Step4Cascade

/-!
# Common Branch of Step 4 of `ryu::pretty::format32` (`CaseStudies.Ryu.Proofs.Format32.Step4Common`)

- **Role:** `Role::Proof` (untrusted).
- **Coverage:** `format32Atom` offsets `+0x3f0..+0x44c` (`d2dCommonLoop`) and `+0x4d8..+0x508`
  (rounding tail), proving `format32_step4_common_ok : Format32PrettyOk → Format32Step4CommonOk`.
-/

public section

set_option autoImplicit false

namespace CaseStudies.Ryu.Proofs.V2.Format32Step4
open CaseStudies.Ryu CaseStudies.Ryu.Format32Step4 CaseStudies.Ryu.Proofs.V2

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-- Register facts that hold at every Step 4 program point of `format32`. -/
@[expose] def F32S4Base (rb0 rb : MachineRegs) (buf : BitVec 64) (sign : Bool) : Prop :=
  rb.sp = rb0.sp - 48#64 ∧
  rb.x0 = buf ∧
  rb.x8 = (if sign then 1#64 else 0#64) ∧
  F32Hi rb0 rb

/-- Transfer `F32S4Base` across register updates that leave `sp`, `x0`, `x8`, `x22..x28`, `v8..v15`
    unchanged, without asking the kernel to compare modified scratch registers. -/
theorem F32S4Base.transfer {rb0 rb rb' : MachineRegs} {buf : BitVec 64} {sign : Bool}
    (hb : F32S4Base rb0 rb buf sign)
    (hsp : rb'.sp = rb.sp := by rfl) (hx0 : rb'.x0 = rb.x0 := by rfl)
    (hx8 : rb'.x8 = rb.x8 := by rfl) (hx22 : rb'.x22 = rb.x22 := by rfl)
    (hx23 : rb'.x23 = rb.x23 := by rfl) (hx24 : rb'.x24 = rb.x24 := by rfl)
    (hx25 : rb'.x25 = rb.x25 := by rfl) (hx26 : rb'.x26 = rb.x26 := by rfl)
    (hx27 : rb'.x27 = rb.x27 := by rfl) (hx28 : rb'.x28 = rb.x28 := by rfl)
    (hv8 : rb'.simd.v8 = rb.simd.v8 := by rfl) (hv9 : rb'.simd.v9 = rb.simd.v9 := by rfl)
    (hv10 : rb'.simd.v10 = rb.simd.v10 := by rfl) (hv11 : rb'.simd.v11 = rb.simd.v11 := by rfl)
    (hv12 : rb'.simd.v12 = rb.simd.v12 := by rfl) (hv13 : rb'.simd.v13 = rb.simd.v13 := by rfl)
    (hv14 : rb'.simd.v14 = rb.simd.v14 := by rfl) (hv15 : rb'.simd.v15 = rb.simd.v15 := by rfl) :
    F32S4Base rb0 rb' buf sign := by
  obtain ⟨s1, s2, s3, h22, h23, h24, h25, h26, h27, h28,
    w8, w9, w10, w11, w12, w13, w14, w15⟩ := hb
  exact ⟨hsp.trans s1, hx0.trans s2, hx8.trans s3,
    hx22.trans h22, hx23.trans h23, hx24.trans h24, hx25.trans h25, hx26.trans h26,
    hx27.trans h27, hx28.trans h28,
    hv8 ▸ w8, hv9 ▸ w9, hv10 ▸ w10, hv11 ▸ w11, hv12 ▸ w12, hv13 ▸ w13, hv14 ▸ w14, hv15 ▸ w15⟩

theorem ubfm_ite {α : Type} (a b : α) :
    (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then a else b) = a := rfl

theorem sw32_64 (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x :=
  BitVec.setWidth_setWidth_of_le x (by decide)

theorem or_zero_u64 (x : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 0#64) ||| x) = x := by
  simp

theorem magic10_const64 :
    BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.setWidth 64 (BitVec.setWidth 32 52429#64) &&& 18446744069414649855#64 |||
        3435921408#64)) = 3435973837#64 := by decide

theorem c99999999_u32 :
    BitVec.setWidth 32
      (BitVec.setWidth 64 (BitVec.setWidth 32 57599#64) &&& 18446744069414649855#64 |||
        99942400#64) = 99999999#32 := by decide

theorem c99999999_u64 :
    BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.setWidth 64 (BitVec.setWidth 32 57599#64) &&& 18446744069414649855#64 |||
        99942400#64)) = 99999999#64 := by decide

theorem magic10_sw (v : Nat) (hv : v < 2 ^ 32) :
    BitVec.setWidth 32 ((BitVec.setWidth 64 (BitVec.ofNat 32 v) * 3435973837#64) >>> 35) =
      BitVec.ofNat 32 (v / 10) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, ← BitVec.zeroExtend_eq_setWidth, magic10_toNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hv]

theorem ofNat32_le_iff {a c : Nat} (ha : a < 2 ^ 32) (hc : c < 2 ^ 32) :
    decide (BitVec.ofNat 32 a ≤ BitVec.ofNat 32 c) = true ↔ a ≤ c := by
  rw [decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc]

theorem ofNat32_lt_iff {a c : Nat} (ha : a < 2 ^ 32) (hc : c < 2 ^ 32) :
    decide (BitVec.ofNat 32 a < BitVec.ofNat 32 c) = true ↔ a < c := by
  rw [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc]

theorem msub10 (vr : Nat) (hvr : vr < 2 ^ 32) :
    BitVec.ofNat 32 vr - BitVec.ofNat 32 (vr / 10) * 10#32 = BitVec.ofNat 32 (vr % 10) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 32 (vr / 10) * 10#32).toNat = vr / 10 * 10 := by
    have ha : vr / 10 % 2 ^ 32 = vr / 10 := Nat.mod_eq_of_lt (by omega)
    have hb : vr / 10 * 10 % 2 ^ 32 = vr / 10 * 10 := Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, ha]
    exact hb
  have h2 : BitVec.ofNat 32 (vr / 10) * 10#32 ≤ BitVec.ofNat 32 vr := by
    rw [BitVec.le_def, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvr]; omega
  rw [BitVec.toNat_sub_of_le h2, h1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvr,
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem add_ofNat32_one (rem : Nat) :
    BitVec.ofNat 32 rem + BitVec.setWidth 32 1#64 = BitVec.ofNat 32 (rem + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem add_ofInt32_ofNat32 (e10 : Int) (rem : Nat) :
    BitVec.ofInt 32 e10 + BitVec.ofNat 32 rem = BitVec.ofInt 32 (e10 + rem) := by
  rw [BitVec.ofInt_add, BitVec.ofInt_natCast]

theorem setWidth64_ofNat32 {d : Nat} (hd : d < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 d) = BitVec.ofNat 64 d := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd,
    Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]

/-- The rounded common-branch output from loop-exit `vr`, `vm`, and last removed digit. -/
private def f32CommonOut (vr vm dig : Nat) : Nat :=
  (vr + if vr == vm || decide (5 ≤ dig) then 1 else 0) % 2 ^ 32

private theorem f32CommonOut_lt (vr vm dig : Nat) : f32CommonOut vr vm dig < 2 ^ 32 :=
  Nat.mod_lt _ (by decide)

private theorem tail_sel (vr vm dig : Nat) (hvr : vr < 2 ^ 32) (hvm : vm < 2 ^ 32)
    (hdig : dig < 10) :
    BitVec.setWidth 32
      (if ConditionHolds CondCode.LS
          (if (BitVec.ofNat 32 vr != BitVec.ofNat 32 vm) = true then
            subPState
              (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 dig) &&& 1095216660735#64))
              (BitVec.setWidth 32 4#64)
          else PState.ofBits4 2#4) = true then
        BitVec.setWidth 64 (BitVec.setWidth 32 0#64)
      else BitVec.setWidth 64 (BitVec.setWidth 32 0#64) + 1#64) =
      (if (vr == vm || decide (5 ≤ dig)) = true then 1#32 else 0#32) := by
  have hne : (BitVec.ofNat 32 vr != BitVec.ofNat 32 vm) = !(vr == vm) := by
    by_cases h : vr = vm
    · subst h; simp [bne]
    · have h' : BitVec.ofNat 32 vr ≠ BitVec.ofNat 32 vm := fun he => h (by
        have := congrArg BitVec.toNat he
        simp only [BitVec.toNat_ofNat] at this
        omega)
      simp only [bne]
      rw [beq_eq_false_iff_ne.2 h', beq_eq_false_iff_ne.2 h]
  rw [hne]
  have hd_cases : dig = 0 ∨ dig = 1 ∨ dig = 2 ∨ dig = 3 ∨ dig = 4 ∨ dig = 5 ∨ dig = 6 ∨
      dig = 7 ∨ dig = 8 ∨ dig = 9 := by omega
  generalize (vr == vm) = eqv
  rcases hd_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases eqv <;> decide

private theorem tail_sum (vr vm dig : Nat) :
    BitVec.ofNat 32 vr + (if (vr == vm || decide (5 ≤ dig)) = true then 1#32 else 0#32) =
      BitVec.ofNat 32 (f32CommonOut vr vm dig) := by
  unfold f32CommonOut
  generalize (vr == vm || decide (5 ≤ dig)) = u
  cases u <;> apply BitVec.eq_of_toNat_eq <;> simp

/-- The common-branch `(output, removed)` from the loop state `(vr, vp, vm, removed)`. -/
private def f32LoopRes (vr vp vm rem : Nat) (ru : Bool) : Nat × Nat :=
  let r := d2dCommonLoop vr vp vm rem ru
  ((r.1 + if r.1 == r.2.2.1 || r.2.2.2.2 then 1 else 0) % 2 ^ 32, r.2.2.2.1)

private theorem f32LoopRes_step (vr vp vm rem : Nat) (ru : Bool) (h : vm / 10 < vp / 10) :
    f32LoopRes vr vp vm rem ru =
      f32LoopRes (vr / 10) (vp / 10) (vm / 10) (rem + 1) (decide (5 ≤ vr % 10)) := by
  unfold f32LoopRes
  rw [d2dCommonLoop]
  split
  · rename_i hc; exact absurd hc (by omega)
  · rfl

private theorem f32LoopRes_stop (vr vp vm rem dig : Nat) (ru : Bool) (hru : ru = decide (5 ≤ dig))
    (h : vp / 10 ≤ vm / 10) :
    f32LoopRes vr vp vm rem ru = (f32CommonOut vr vm dig, rem) := by
  unfold f32LoopRes f32CommonOut
  rw [d2dCommonLoop]
  split
  · subst hru; rfl
  · rename_i hc; exact absurd h hc

/-- The common-branch result after one more loop iteration from `(vr, vp, vm, removed)`. -/
private def f32Next (vr vp vm rem : Nat) : Nat × Nat :=
  f32LoopRes (vr / 10) (vp / 10) (vm / 10) (rem + 1) (decide (5 ≤ vr % 10))

private theorem f32Next_step (vr vp vm rem : Nat) (h : vm / 10 / 10 < vp / 10 / 10) :
    f32Next vr vp vm rem = f32Next (vr / 10) (vp / 10) (vm / 10) (rem + 1) :=
  f32LoopRes_step _ _ _ _ _ h

private theorem f32Next_stop (vr vp vm rem : Nat) (h : vp / 10 / 10 ≤ vm / 10 / 10) :
    f32Next vr vp vm rem = (f32CommonOut (vr / 10) (vm / 10) (vr % 10), rem + 1) :=
  f32LoopRes_stop _ _ _ _ (vr % 10) _ rfl h

private theorem f2dStep4_common (st : F2DStep3) (ab : Bool) (h : (st.vmTz || st.vrTz) = false) :
    f2dStep4 st ab = ((f32LoopRes st.vr st.vp st.vm 0 (decide (5 ≤ st.lrd))).1,
      st.e10 + (f32LoopRes st.vr st.vp st.vm 0 (decide (5 ≤ st.lrd))).2) := by
  unfold f2dStep4 f32LoopRes
  simp only [h, Bool.false_eq_true, ↓reduceIte]

/-- The rounding tail of the common branch (`+0x4dc`) → `ret`. -/
private theorem f32_common_tail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    (hpretty : Format32PrettyOk onExit pl mm)
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (vr vm dig rem : Nat) (e10 : Int)
    (hsp : rb0.sp.toNat % 16 = 0)
    (hb : F32S4Base rb0 rb buf sign)
    (hx9 : rb.x9.setWidth 32 = BitVec.ofInt 32 e10)
    (hx11 : rb.x11.setWidth 32 = BitVec.ofNat 32 vm)
    (hx12 : rb.x12.setWidth 32 = BitVec.ofNat 32 dig)
    (hx13 : rb.x13.setWidth 32 = BitVec.ofNat 32 rem)
    (hx14 : rb.x14.setWidth 32 = BitVec.ofNat 32 vr)
    (hvr : vr < 2 ^ 32) (hvm : vm < 2 ^ 32) (hdig : dig < 10)
    (hd1 : 1 ≤ f32CommonOut vr vm dig) (hd : f32CommonOut vr vm dig < 10 ^ 9)
    (hk1 : -45 ≤ e10 + rem) (hk2 : e10 + rem ≤ 38)
    (hlen : (ryuLayout32 sign (f32CommonOut vr vm dig) (e10 + rem)).length ≤ ryuMaxF32Len)
    (hbuf : F32Buf buf bs sign) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x4dc#64)
      (CodeAtomLoaded format32Atom pl ∗ regsOwn rb ∗ Format32Rest onExit pl mm rb0 buf bs)
      (f32ExitPost rb0 buf (ryuLayout32 sign (f32CommonOut vr vm dig) (e10 + rem))) := by
  have hD := f32CommonOut_lt vr vm dig
  sym_steps!
  sym_branch hc
  · have hc' : f32CommonOut vr vm dig ≤ 99999999 := by
      simp only [BitVec.truncate_eq_setWidth, hx14, hx11, hx12,
        tail_sel vr vm dig hvr hvm hdig, tail_sum, c99999999_u32] at hc
      exact (ofNat32_le_iff hD (by decide)).mp hc
    refine f32_cascade_lo hpretty rb0 _ buf bs sign (f32CommonOut vr vm dig) (e10 + rem) hsp
      ⟨hb.1, hb.2.1, hb.2.2.1, ?_, ?_, ?_, hb.2.2.2⟩ hd1 hc' hk1 hk2 hlen hbuf
    · simp only [BitVec.truncate_eq_setWidth, sw32_64, hx9, hx13, add_ofInt32_ofNat32]
    · simp only [BitVec.truncate_eq_setWidth, c99999999_u64]
    · simp only [BitVec.truncate_eq_setWidth, hx14, hx11, hx12,
        tail_sel vr vm dig hvr hvm hdig, tail_sum, setWidth64_ofNat32 hD]
  · have hc' : 99999999 < f32CommonOut vr vm dig := by
      simp only [BitVec.truncate_eq_setWidth, hx14, hx11, hx12,
        tail_sel vr vm dig hvr hvm hdig, tail_sum, c99999999_u32] at hc
      have hne : ¬ f32CommonOut vr vm dig ≤ 99999999 := fun h => by
        have := (ofNat32_le_iff hD (by decide)).mpr h
        rw [this] at hc; cases hc
      omega
    refine f32_cascade_hi hpretty rb0 _ buf bs sign (f32CommonOut vr vm dig) (e10 + rem) hsp
      ⟨hb.1, hb.2.1, hb.2.2.1, ?_, ?_, ?_, hb.2.2.2⟩ hc' hd hk1 hk2 hlen hbuf
    · simp only [BitVec.truncate_eq_setWidth, sw32_64, hx9, hx13, add_ofInt32_ofNat32]
    · simp only [BitVec.truncate_eq_setWidth, c99999999_u64]
    · simp only [BitVec.truncate_eq_setWidth, hx14, hx11, hx12,
        tail_sel vr vm dig hvr hvm hdig, tail_sum, setWidth64_ofNat32 hD]

/-- The `d2dCommonLoop` loop at its head (`+0x418`) → `ret`. -/
private theorem f32_common_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    (hpretty : Format32PrettyOk onExit pl mm)
    (rb0 : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (e10 : Int)
    (hsp : rb0.sp.toNat % 16 = 0)
    (hbuf : F32Buf buf bs sign) :
    ∀ (vp vr vm rem : Nat) (rb : MachineRegs),
    F32S4Base rb0 rb buf sign →
    rb.x10 = 3435973837#64 →
    rb.x9.setWidth 32 = BitVec.ofInt 32 e10 →
    rb.x13.setWidth 32 = BitVec.ofNat 32 rem →
    rb.x14.setWidth 32 = BitVec.ofNat 32 vr →
    rb.x15.setWidth 32 = BitVec.ofNat 32 (vp / 10) →
    rb.x16.setWidth 32 = BitVec.ofNat 32 (vm / 10) →
    vr < 2 ^ 32 → vp < 2 ^ 32 → vm < 2 ^ 32 → vm / 10 < vp / 10 →
    1 ≤ (f32Next vr vp vm rem).1 → (f32Next vr vp vm rem).1 < 10 ^ 9 →
    -45 ≤ e10 + ((f32Next vr vp vm rem).2 : Int) →
    e10 + ((f32Next vr vp vm rem).2 : Int) ≤ 38 →
    (ryuLayout32 sign (f32Next vr vp vm rem).1
      (e10 + ((f32Next vr vp vm rem).2 : Int))).length ≤ ryuMaxF32Len →
    Reaches onExit (pl.atomAddr format32AtomId + 0x418#64)
      (CodeAtomLoaded format32Atom pl ∗ regsOwn rb ∗ Format32Rest onExit pl mm rb0 buf bs)
      (f32ExitPost rb0 buf
        (ryuLayout32 sign (f32Next vr vp vm rem).1 (e10 + ((f32Next vr vp vm rem).2 : Int)))) := by
  intro vp
  induction vp using Nat.strongRecOn with
  | _ vp ih =>
  intro vr vm rem rb hb hx10 hx9 hx13 hx14 hx15 hx16 hvr hvp hvm hlt hd1 hd hk1 hk2 hlen
  have h10_32 : BitVec.setWidth 64 (BitVec.setWidth 32 rb.x10) = 3435973837#64 := by
    rw [hx10]; decide
  sym_steps
  sym_branch hc
  · have hc' : vm / 10 / 10 < vp / 10 / 10 := by
      simp only [ubfm_ite, BitVec.truncate_eq_setWidth,
        hx15, hx16, h10_32, magic10_sw (vp / 10) (by omega), magic10_sw (vm / 10) (by omega)] at hc
      exact (ofNat32_lt_iff (by omega) (by omega)).mp hc
    rw [f32Next_step _ _ _ _ hc'] at hd1 hd hk1 hk2 hlen ⊢
    refine ih (vp / 10) (by omega) (vr / 10) (vm / 10) (rem + 1) _ hb hx10 hx9 ?_ ?_ ?_ ?_
      (by omega) (by omega) (by omega) hc' hd1 hd hk1 hk2 hlen
    · simp only [BitVec.truncate_eq_setWidth, sw32_64, hx13, add_ofNat32_one]
    · simp only [ubfm_ite, BitVec.truncate_eq_setWidth, hx14, h10_32, magic10_sw vr hvr]
    · simp only [ubfm_ite, BitVec.truncate_eq_setWidth, hx15, h10_32,
        magic10_sw (vp / 10) (by omega)]
    · simp only [ubfm_ite, BitVec.truncate_eq_setWidth, hx16, h10_32,
        magic10_sw (vm / 10) (by omega)]
  · have hc' : vp / 10 / 10 ≤ vm / 10 / 10 := by
      simp only [ubfm_ite, BitVec.truncate_eq_setWidth,
        hx15, hx16, h10_32, magic10_sw (vp / 10) (by omega), magic10_sw (vm / 10) (by omega)] at hc
      have hne : ¬ vm / 10 / 10 < vp / 10 / 10 := fun h => by
        have := (ofNat32_lt_iff (by omega) (by omega)).mpr h
        rw [this] at hc; cases hc
      omega
    rw [f32Next_stop _ _ _ _ hc'] at hd1 hd hk1 hk2 hlen ⊢
    sym_steps to 0x4dc
    refine f32_common_tail hpretty rb0 _ buf bs sign (vr / 10) (vm / 10) (vr % 10) (rem + 1) e10
      hsp hb hx9 ?_ ?_ ?_ ?_ (by omega) (by omega) (Nat.mod_lt _ (by decide)) hd1 hd hk1 hk2 hlen
      hbuf
    · simp only [BitVec.truncate_eq_setWidth, sw32_64, or_zero_u64, hx16]
    · simp only [BitVec.truncate_eq_setWidth, sw32_64, or_zero_u64, hx14, h10_32,
        magic10_sw vr hvr]
      exact msub10 vr hvr
    · simp only [BitVec.truncate_eq_setWidth, sw32_64, hx13, add_ofNat32_one]
    · simp only [ubfm_ite, BitVec.truncate_eq_setWidth, hx14, h10_32, magic10_sw vr hvr]

/-- Helper in `Format32Step4` for J1 common (`+0x3f0`) → `ret`. -/
theorem f32_step4_common_core {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    (hpretty : Format32PrettyOk onExit pl mm) :
    Format32Step4CommonOk onExit pl mm := by
  intro rb0 rb buf bs st ab sign hsp htz hJ hside hlen hbuf
  obtain ⟨c1, c2, c3, hx9, hx11, hx12, hx13, hx14, hhi⟩ := hJ
  obtain ⟨_, hvr, hvp, hvm, hlrd, hd1, hd, hk1, hk2⟩ := hside
  have hb : F32S4Base rb0 rb buf sign := ⟨c1, c2, c3, hhi⟩
  rw [f2dStep4_common st ab htz] at hd1 hd hk1 hk2 hlen ⊢
  refine Reaches.mono_pre (by dsimp only [Format32Ctx, Format32Rest]; sep_perm) ?_
  sym_steps
  sym_branch hc
  · have hc' : st.vp / 10 ≤ st.vm / 10 := by
      simp only [ubfm_ite, BitVec.truncate_eq_setWidth,
        hx13, hx11, magic10_const64, magic10_sw st.vp hvp, magic10_sw st.vm hvm] at hc
      exact (ofNat32_le_iff (by omega) (by omega)).mp hc
    rw [f32LoopRes_stop _ _ _ _ st.lrd _ rfl hc'] at hd1 hd hk1 hk2 hlen ⊢
    sym_steps to 0x4dc
    refine f32_common_tail hpretty rb0 _ buf bs sign st.vr st.vm st.lrd 0 st.e10
      hsp hb hx9 hx11 hx12 ?_ hx14 hvr hvm hlrd hd1 hd hk1 hk2 hlen hbuf
    dsimp only []; decide
  · have hc' : st.vm / 10 < st.vp / 10 := by
      simp only [ubfm_ite, BitVec.truncate_eq_setWidth,
        hx13, hx11, magic10_const64, magic10_sw st.vp hvp, magic10_sw st.vm hvm] at hc
      have hne : ¬ st.vp / 10 ≤ st.vm / 10 := fun h => by
        have := (ofNat32_le_iff (by omega) (by omega)).mpr h
        rw [this] at hc; cases hc
      omega
    rw [f32LoopRes_step _ _ _ _ _ hc'] at hd1 hd hk1 hk2 hlen ⊢
    sym_steps to 0x418
    refine f32_common_loop hpretty rb0 buf bs sign st.e10 hsp hbuf st.vp st.vr st.vm 0 _
      hb ?_ hx9 ?_ hx14 ?_ ?_ hvr hvp hvm hc' hd1 hd hk1 hk2 hlen
    · simp only [BitVec.truncate_eq_setWidth, magic10_const64]
    · dsimp only []; decide
    · simp only [BitVec.truncate_eq_setWidth, sw32_64, or_zero_u64, hx13,
        magic10_const64, magic10_sw st.vp hvp]
    · simp only [ubfm_ite, BitVec.truncate_eq_setWidth, hx11, magic10_const64,
        magic10_sw st.vm hvm]

end CaseStudies.Ryu.Proofs.V2.Format32Step4

namespace CaseStudies.Ryu.Proofs.V2
open CaseStudies.Ryu

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-- J1 common (`format32 + 0x3f0`, `!vmTz && !vrTz`) → `ret`. -/
theorem format32_step4_common_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (hpretty : Format32PrettyOk onExit pl mm) :
    Format32Step4CommonOk onExit pl mm :=
  Format32Step4.f32_step4_common_core hpretty

end CaseStudies.Ryu.Proofs.V2

end
