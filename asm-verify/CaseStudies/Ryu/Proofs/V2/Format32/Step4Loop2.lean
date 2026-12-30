/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.V2.Format32.Join
public import CaseStudies.Ryu.Proofs.V2.Format32.Step4Common

/-!
# Second General-Branch Loop of `ryu::pretty::format32` (`CaseStudies.Ryu.Proofs.Format32.Step4Loop2`)

- **Role:** `Role::Proof` (untrusted).
- **Coverage:** `format32Atom` offsets `+0x538..+0x574` (`d2dGeneralLoop2` do-while loop).
-/

public section

set_option autoImplicit false

namespace CaseStudies.Ryu.Proofs.V2.Format32Step4
open CaseStudies.Ryu CaseStudies.Ryu.Proofs.V2

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

private theorem l2_div1_core (k m d t : Nat) (hd : d ≤ 4) (hk : 10 * k < 4294967296)
    (h5 : 5 * m = 10 * k + d + 5 * t) (hdt : d = 0 → t = 0) :
    m / 2 + m % 2 * 2147483648 < 429496730 := by
  have hd0 : d = 0 := by clear hk hdt; omega
  have ht := hdt hd0
  subst hd0 ht
  have hm : m = 2 * k := by clear hk; omega
  subst hm
  omega

private theorem l2_pa (x : Nat) (h : x % 10 = 0) : ∃ k, x = 10 * k := ⟨x / 10, by omega⟩

private theorem l2_pb (k m d : Nat) (h5 : 5 * m = 10 * k + d * 4294967296) :
    5 * m = 10 * k + d + 5 * (d * 858993459) := by
  have e : (4294967296 : Nat) = 1 + 5 * 858993459 := by decide
  rw [e, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm d 5, ← Nat.add_assoc] at h5
  exact h5

private theorem l2_pc (d : Nat) : d = 0 → d * 858993459 = 0 := fun e => by rw [e, Nat.zero_mul]

private theorem l2_div1 (x m d : Nat) (hx : x < 4294967296) (hd : d ≤ 4)
    (h5 : 5 * m = x + d * 4294967296) (h : x % 10 = 0) :
    m / 2 + m % 2 * 2147483648 < 429496730 := by
  obtain ⟨k, hk⟩ := l2_pa x h
  subst hk
  exact l2_div1_core k m d _ hd hx (l2_pb k m d h5) (l2_pc d)

private theorem l2_div2 (x m d : Nat) (hd : d ≤ 4)
    (h5 : 5 * m = x + d * 4294967296) (h : m / 2 + m % 2 * 2147483648 < 429496730) :
    x % 10 = 0 := by
  have hb : m % 2 = 0 := by omega
  obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
  have hk : k < 429496730 := by omega
  have hd0 : d = 0 := by omega
  subst hd0
  omega

private theorem l2_div3 (x : Nat) (hx : x < 4294967296) :
    ∃ d, 5 * (x * 3435973837 % 4294967296) = x + d * 4294967296 ∧ d ≤ 4 := by
  have hdm := Nat.div_add_mod (x * 3435973837) 4294967296
  have hml := Nat.mod_lt (x * 3435973837) (show 4294967296 > 0 by decide)
  generalize x * 3435973837 % 4294967296 = m at hdm hml ⊢
  generalize x * 3435973837 / 4294967296 = Q at hdm
  refine ⟨(4 * x) - 5 * Q, ?_, ?_⟩ <;> omega

private theorem l2_ror_toNat (m : BitVec 32) :
    (BitVec.setWidth 32 ((m ++ m) >>> 1)).toNat = m.toNat / 2 + m.toNat % 2 * 2147483648 := by
  have hm := m.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt hm]
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.reducePow] at hm ⊢
  have e : (m.toNat * 4294967296 + m.toNat) / 2 =
      (m.toNat % 2 * 2147483648 + m.toNat / 2) + m.toNat / 2 * 4294967296 := by omega
  rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem l2_mul_toNat (x : Nat) (hx : x < 2 ^ 32) :
    (0#32 + BitVec.ofNat 32 x * 3435973837#32).toNat = x * 3435973837 % 4294967296 := by
  rw [BitVec.zero_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx]

private theorem l2_ror_lt_iff (x : Nat) (hx : x < 2 ^ 32) :
    decide (BitVec.setWidth 32 ((0#32 + BitVec.ofNat 32 x * 3435973837#32 ++
      (0#32 + BitVec.ofNat 32 x * 3435973837#32)) >>> 1) < 429496730#32) = true ↔
      x % 10 = 0 := by
  rw [decide_eq_true_eq, BitVec.lt_def, l2_ror_toNat, l2_mul_toNat x hx, BitVec.toNat_ofNat]
  simp only [Nat.reducePow, Nat.reduceMod]
  obtain ⟨d, h5, hd⟩ := l2_div3 x (by simpa using hx)
  constructor
  · intro h; exact l2_div2 x _ d hd h5 h
  · intro h; exact l2_div1 x _ d (by simpa using hx) hd h5 h

private theorem l2_step (vr vp vm rem lrd : Nat) (z : Bool) (h0 : vm % 10 = 0) (h1 : 1 ≤ vm) :
    d2dGeneralLoop2 vr vp vm rem lrd z =
      d2dGeneralLoop2 (vr / 10) (vp / 10) (vm / 10) (rem + 1) (vr % 10) (z && lrd == 0) := by
  rw [d2dGeneralLoop2]
  exact dite_eq_right_of_eq_false (eq_false (by omega))

private theorem l2_stop (vr vp vm rem lrd : Nat) (z : Bool) (h : vm % 10 ≠ 0 ∨ vm = 0) :
    d2dGeneralLoop2 vr vp vm rem lrd z = (vr, vp, vm, rem, lrd, z) := by
  rw [d2dGeneralLoop2]
  exact dite_eq_left_of_eq_true (eq_true h)

private theorem l2_x16 (z : Bool) (lrd : Nat) (hl : lrd < 10) :
    BitVec.setWidth 32
      (BitVec.setWidth 64 (if z = true then 1#32 else 0#32) &&&
        BitVec.setWidth 64
          (BitVec.setWidth 32
            (if (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 lrd) &&&
                1095216660735#64) != 0#32) = true then
              BitVec.setWidth 64 (BitVec.setWidth 32 0#64)
            else BitVec.setWidth 64 (BitVec.setWidth 32 0#64) + 1#64))) =
      if (z && lrd == 0) = true then 1#32 else 0#32 := by
  have : lrd = 0 ∨ lrd = 1 ∨ lrd = 2 ∨ lrd = 3 ∨ lrd = 4 ∨ lrd = 5 ∨ lrd = 6 ∨ lrd = 7 ∨
    lrd = 8 ∨ lrd = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases z <;> decide

private theorem l2_c3435_64 : BitVec.setWidth 64 3435973837#32 = 3435973837#64 := rfl
private theorem l2_c0_32 : BitVec.setWidth 32 0#64 = 0#32 := rfl

/-- The `d2dGeneralLoop2` do-while loop from its head (`+0x538`, at least one iteration since
    `vm % 10 = 0`, `1 ≤ vm`) to its exit (`+0x574`). -/
theorem f32_loop2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) (buf : BitVec 64) (sign : Bool)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (v9 v10 v15 : BitVec 64) :
    ∀ (vm vr vp rem lrd : Nat) (z : Bool) (rb : MachineRegs),
    F32S4Base rb0 rb buf sign →
    rb.x9 = v9 → rb.x10 = v10 → rb.x15 = v15 →
    rb.x17 = 3435973837#64 →
    rb.x1.setWidth 32 = 429496730#32 →
    rb.x18.setWidth 32 = 10#32 →
    rb.x11.setWidth 32 = BitVec.ofNat 32 vm →
    rb.x12.setWidth 32 = BitVec.ofNat 32 lrd →
    rb.x13.setWidth 32 = BitVec.ofNat 32 rem →
    rb.x14.setWidth 32 = BitVec.ofNat 32 vr →
    rb.x16.setWidth 32 = (if z then 1#32 else 0#32) →
    vr < 2 ^ 32 → vm < 2 ^ 32 → lrd < 10 → vm % 10 = 0 → 1 ≤ vm →
    (∀ rb' : MachineRegs,
      F32S4Base rb0 rb' buf sign →
      rb'.x9 = v9 → rb'.x10 = v10 → rb'.x15 = v15 →
      let r := d2dGeneralLoop2 vr vp vm rem lrd z
      rb'.x11.setWidth 32 = BitVec.ofNat 32 r.2.2.1 →
      rb'.x12.setWidth 32 = BitVec.ofNat 32 r.2.2.2.2.1 →
      rb'.x13.setWidth 32 = BitVec.ofNat 32 r.2.2.2.1 →
      rb'.x14.setWidth 32 = BitVec.ofNat 32 r.1 →
      rb'.x16.setWidth 32 = (if r.2.2.2.2.2 then 1#32 else 0#32) →
      Reaches onExit (pl.atomAddr format32AtomId + 0x574#64)
        (CodeAtomLoaded format32Atom pl ∗ regsOwn rb' ∗ R) post) →
    Reaches onExit (pl.atomAddr format32AtomId + 0x538#64)
      (CodeAtomLoaded format32Atom pl ∗ regsOwn rb ∗ R) post := by
  intro vm
  induction vm using Nat.strongRecOn with
  | _ vm ih =>
  intro vr vp rem lrd z rb hb h9 h10 h15 hx17 hx1 hx18 hx11 hx12 hx13 hx14 hx16
    hvr hvm hl hm0 hm1 htail
  rw [l2_step vr vp vm rem lrd z hm0 hm1] at htail
  have h17_32 : BitVec.setWidth 32 rb.x17 = 3435973837#32 := by rw [hx17]; decide
  have h17_64 : BitVec.setWidth 64 (BitVec.setWidth 32 rb.x17) = 3435973837#64 := by
    rw [hx17]; decide
  sym_steps
  sym_branch hc
  · have hc' : vm / 10 % 10 = 0 := by
      simp only [ubfm_ite, BitVec.truncate_eq_setWidth, hx11, hx1, h17_32, l2_c3435_64, l2_c0_32,
        magic10_sw vm hvm] at hc
      exact (l2_ror_lt_iff (vm / 10) (by omega)).mp hc
    refine ih (vm / 10) (by omega) (vr / 10) (vp / 10) (rem + 1) (vr % 10) (z && lrd == 0) _
      hb h9 h10 h15 hx17 hx1 hx18 ?_ ?_ ?_ ?_ ?_ (by omega) (by omega) (Nat.mod_lt _ (by decide))
      hc' (by omega) htail
    · simp only [ubfm_ite, BitVec.truncate_eq_setWidth, hx11, h17_64, magic10_sw vm hvm]
    · simp only [ubfm_ite, BitVec.truncate_eq_setWidth, sw32_64, or_zero_u64, hx14, hx18, h17_64,
        magic10_sw vr hvr]
      exact msub10 vr hvr
    · simp only [BitVec.truncate_eq_setWidth, sw32_64, hx13, add_ofNat32_one]
    · simp only [ubfm_ite, BitVec.truncate_eq_setWidth, hx14, h17_64, magic10_sw vr hvr]
    · simp only [BitVec.truncate_eq_setWidth, sw32_64, hx16, hx12, l2_x16 z lrd hl]
  · have hc' : vm / 10 % 10 ≠ 0 := by
      simp only [ubfm_ite, BitVec.truncate_eq_setWidth, hx11, hx1, h17_32, l2_c3435_64, l2_c0_32,
        magic10_sw vm hvm] at hc
      intro h0
      have := (l2_ror_lt_iff (vm / 10) (by omega)).mpr h0
      rw [this] at hc; cases hc
    rw [l2_stop _ _ (vm / 10) _ _ _ (Or.inl hc')] at htail
    sym_steps to 0x574
    refine htail _ hb h9 h10 h15 ?_ ?_ ?_ ?_ ?_
    · simp only [ubfm_ite, BitVec.truncate_eq_setWidth, hx11, h17_64, magic10_sw vm hvm]
    · simp only [ubfm_ite, BitVec.truncate_eq_setWidth, sw32_64, or_zero_u64, hx14, hx18, h17_64,
        magic10_sw vr hvr]
      exact msub10 vr hvr
    · simp only [BitVec.truncate_eq_setWidth, sw32_64, hx13, add_ofNat32_one]
    · simp only [ubfm_ite, BitVec.truncate_eq_setWidth, hx14, h17_64, magic10_sw vr hvr]
    · simp only [BitVec.truncate_eq_setWidth, sw32_64, hx16, hx12, l2_x16 z lrd hl]

end CaseStudies.Ryu.Proofs.V2.Format32Step4

end
