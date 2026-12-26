/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.V2.Format32.Join
import CaseStudies.Ryu.Proofs.V2.Format32.Step4Cascade
import CaseStudies.Ryu.Proofs.V2.Format32.Step4Common
import CaseStudies.Ryu.Proofs.V2.Format32.Step4Loop2

/-!
# General Branch of Step 4 of `ryu::pretty::format32` (`CaseStudies.Ryu.Proofs.Format32.Step4General`)

- **Role:** `Role::Proof` (untrusted).
- **Coverage:** `format32Atom` offsets `+0x450..+0x4d4` (`d2dGeneralLoop1`) and `+0x50c..+0x5cc`
  (`d2dGeneralLoop2` dispatch and rounding tail), proving
  `format32_step4_general_ok : Format32PrettyOk → Format32Step4GeneralOk`.
-/

public section

set_option autoImplicit false

namespace CaseStudies.Ryu.Proofs.V2.Format32Step4
open CaseStudies.Ryu CaseStudies.Ryu.Proofs.V2

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

private theorem g_case10 (l : Nat) (hl : l < 10) :
    l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 := by
  omega

private theorem g_ne32 {a c : Nat} (ha : a < 2 ^ 32) (hc : c < 2 ^ 32) :
    (BitVec.ofNat 32 a != BitVec.ofNat 32 c) = !(a == c) := by
  by_cases h : a = c
  · subst h; simp
  · have : BitVec.ofNat 32 a ≠ BitVec.ofNat 32 c := by
      intro he; apply h
      have := congrArg BitVec.toNat he
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at this
    simp [bne, beq_false_of_ne this, beq_false_of_ne h]

private theorem g_vr_lsb (vr : Nat) :
    (BitVec.ofNat 32 vr).getLsbD 0 = !(vr % 2 == 0) := by
  rw [BitVec.getLsbD_ofNat]
  simp only [Nat.reduceLT, decide_true, Bool.true_and, Nat.testBit_zero]
  cases Nat.mod_two_eq_zero_or_one vr with
  | inl h => simp [h]
  | inr h => simp [h]

private theorem g_x10_lsb (y : BitVec 64) (ab : Bool) (h : y.getLsbD 0 = !ab) :
    (BitVec.setWidth 32 y).getLsbD 0 = !ab := by
  simpa [BitVec.getLsbD_setWidth] using h

private theorem g_m10 : (4294967286#32).toNat = 4294967286 := rfl

private theorem g_cmn_bv (a r : Nat) :
    BitVec.ofNat 32 a * 4294967286#32 + BitVec.ofNat 32 (10 * a + r) = BitVec.ofNat 32 r := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, g_m10, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  simp only [Nat.reducePow]
  rw [Nat.mod_mul_mod, Nat.add_mod_mod, Nat.mod_add_mod]
  have : a * 4294967286 + (10 * a + r) = r + 4294967296 * a := by omega
  rw [this, Nat.add_mul_mod_self_left]

private theorem g_cmn_eq (vm : Nat) :
    (BitVec.ofNat 32 (vm / 10) * 4294967286#32 + BitVec.ofNat 32 vm == 0#32) = (vm % 10 == 0) := by
  obtain ⟨a, r, hr, rfl⟩ : ∃ a r, r < 10 ∧ vm = 10 * a + r :=
    ⟨vm / 10, vm % 10, Nat.mod_lt _ (by decide), by omega⟩
  have ha : (10 * a + r) / 10 = a := by omega
  have hr' : (10 * a + r) % 10 = r := by omega
  rw [ha, hr', g_cmn_bv]
  rcases g_case10 r hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem g_and_cmn (t : Bool) (vm : Nat) :
    BitVec.setWidth 32
      (BitVec.setWidth 64 (if t = true then 1#32 else 0#32) &&&
        BitVec.setWidth 64
          (BitVec.setWidth 32
            (if (BitVec.setWidth 32 0#64 + BitVec.ofNat 32 (vm / 10) * 4294967286#32 +
                BitVec.ofNat 32 vm != 0#32) = true then
              BitVec.setWidth 64 (BitVec.setWidth 32 0#64)
            else BitVec.setWidth 64 (BitVec.setWidth 32 0#64) + 1#64))) =
      if (t && vm % 10 == 0) = true then 1#32 else 0#32 := by
  have h0 : BitVec.setWidth 32 0#64 = 0#32 := rfl
  rw [h0, BitVec.zero_add, bne, g_cmn_eq vm]
  generalize (vm % 10 == 0) = b
  cases t <;> cases b <;> decide

private theorem g_and_lrd (z : Bool) (lrd : Nat) (hl : lrd < 10) :
    BitVec.setWidth 32
      (BitVec.setWidth 64 (if z = true then 1#32 else 0#32) &&&
        BitVec.setWidth 64
          (BitVec.setWidth 32
            (if (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 lrd) &&&
                1095216660735#64) != 0#32) = true then
              BitVec.setWidth 64 (BitVec.setWidth 32 0#64)
            else BitVec.setWidth 64 (BitVec.setWidth 32 0#64) + 1#64))) =
      if (z && lrd == 0) = true then 1#32 else 0#32 := by
  rcases g_case10 lrd hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases z <;> decide

private theorem g_c429496730 :
    BitVec.setWidth 32
      (BitVec.setWidth 64 (BitVec.setWidth 32 39322#64) &&& 18446744069414649855#64 |||
        429457408#64) = 429496730#32 := by decide

private theorem g_c10_32 : BitVec.setWidth 32 10#64 = 10#32 := rfl

/-! ## General-branch model helpers -/

private def g4Up (vr vm lrd : Nat) (vrTz vmTz ab : Bool) : Bool :=
  let lrd3 := if vrTz && lrd == 5 && vr % 2 == 0 then 4 else lrd
  (vr == vm && (!ab || !vmTz)) || decide (5 ≤ lrd3)

private def g4Out (vr vm lrd : Nat) (vrTz vmTz ab : Bool) : Nat :=
  (vr + if g4Up vr vm lrd vrTz vmTz ab then 1 else 0) % 2 ^ 32

private theorem g4Out_lt (vr vm lrd : Nat) (vrTz vmTz ab : Bool) :
    g4Out vr vm lrd vrTz vmTz ab < 2 ^ 32 :=
  Nat.mod_lt _ (by decide)

private theorem g_sel (vr vm lrd : Nat) (z t ab : Bool) (hl : lrd < 10) :
    BitVec.setWidth 32
      (if decide
          (BitVec.setWidth 32
            (BitVec.setWidth 64
              (BitVec.setWidth 32
                (if (BitVec.setWidth 32
                      (BitVec.setWidth 64 (if z = true then 1#32 else 0#32) &&&
                        BitVec.setWidth 64
                          (BitVec.setWidth 32
                            (if (BitVec.setWidth 32
                                  (BitVec.setWidth 64 (BitVec.ofNat 32 lrd) &&&
                                    1095216660735#64) != BitVec.setWidth 32 5#64) = true then
                              BitVec.setWidth 64 (BitVec.setWidth 32 0#64)
                            else BitVec.setWidth 64 (BitVec.setWidth 32 0#64) + 1#64))) !=
                    0#32) = true then
                  BitVec.setWidth 64
                    (BitVec.setWidth 32
                      (if (!(!(vr % 2 == 0))) = true then
                        BitVec.setWidth 64 (BitVec.setWidth 32 4#64)
                      else BitVec.setWidth 64 (BitVec.setWidth 32 4#64) + 1#64))
                else BitVec.setWidth 64 (BitVec.ofNat 32 lrd))) &&& 1095216660735#64) ≤
            BitVec.setWidth 32 4#64) = true then
        BitVec.setWidth 64
          (BitVec.setWidth 32
            (BitVec.setWidth 64
              (BitVec.setWidth 32
                (if (!(vr == vm)) = true then
                  BitVec.setWidth 64 (BitVec.setWidth 32 0#64)
                else BitVec.setWidth 64 (BitVec.setWidth 32 0#64) + 1#64)) &&&
              BitVec.setWidth 64
                (BitVec.setWidth 32
                  (BitVec.setWidth 64
                    (BitVec.setWidth 32
                      (if (!ab) = true then
                        BitVec.setWidth 64 (BitVec.setWidth 32 0#64)
                      else BitVec.setWidth 64 (if t = true then 1#32 else 0#32))) ^^^
                    4294967297#64))))
      else BitVec.setWidth 64 (BitVec.setWidth 32 0#64) + 1#64) =
      (if g4Up vr vm lrd z t ab = true then 1#32 else 0#32) := by
  unfold g4Up
  generalize (vr % 2 == 0) = p
  generalize (vr == vm) = q
  rcases g_case10 lrd hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases p <;> cases q <;> cases z <;> cases t <;> cases ab <;> decide

private theorem g_sum (vr vm lrd : Nat) (z t ab : Bool) :
    BitVec.ofNat 32 vr + (if g4Up vr vm lrd z t ab = true then 1#32 else 0#32) =
      BitVec.ofNat 32 (g4Out vr vm lrd z t ab) := by
  unfold g4Out
  generalize g4Up vr vm lrd z t ab = u
  cases u <;> apply BitVec.eq_of_toNat_eq <;> simp

private def g4Res2 (ab : Bool) (vr vp vm rem lrd : Nat) (t z : Bool) : Nat × Int :=
  let r := if t then d2dGeneralLoop2 vr vp vm rem lrd z else (vr, vp, vm, rem, lrd, z)
  (g4Out r.1 r.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2 t ab, (r.2.2.2.1 : Int))

private def g4Res1 (ab : Bool) (vr vp vm rem lrd : Nat) (t z : Bool) : Nat × Int :=
  let r := d2dGeneralLoop1 vr vp vm rem lrd t z
  g4Res2 ab r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1 r.2.2.2.2.2.2

private theorem dgl1_step (vr vp vm rem lrd : Nat) (t z : Bool) (h : vm / 10 < vp / 10) :
    d2dGeneralLoop1 vr vp vm rem lrd t z =
      d2dGeneralLoop1 (vr / 10) (vp / 10) (vm / 10) (rem + 1) (vr % 10) (t && vm % 10 == 0)
        (z && lrd == 0) := by
  rw [d2dGeneralLoop1]
  split
  · rename_i hc; exact absurd hc (by omega)
  · rfl

private theorem g4Res1_step (ab : Bool) (vr vp vm rem lrd : Nat) (t z : Bool)
    (h : vm / 10 < vp / 10) :
    g4Res1 ab vr vp vm rem lrd t z =
      g4Res1 ab (vr / 10) (vp / 10) (vm / 10) (rem + 1) (vr % 10) (t && vm % 10 == 0)
        (z && lrd == 0) := by
  unfold g4Res1
  rw [dgl1_step _ _ _ _ _ _ _ h]

private theorem g4Res1_stop (ab : Bool) (vr vp vm rem lrd : Nat) (t z : Bool)
    (h : vp / 10 ≤ vm / 10) :
    g4Res1 ab vr vp vm rem lrd t z = g4Res2 ab vr vp vm rem lrd t z := by
  unfold g4Res1
  rw [d2dGeneralLoop1]
  split
  · rfl
  · rename_i hc; exact absurd h hc

private theorem g4Res2_false (ab : Bool) (vr vp vm rem lrd : Nat) (z : Bool) :
    g4Res2 ab vr vp vm rem lrd false z = (g4Out vr vm lrd z false ab, (rem : Int)) := rfl

private theorem g4Res2_stop (ab : Bool) (vr vp vm rem lrd : Nat) (z : Bool) (h : vm % 10 ≠ 0) :
    g4Res2 ab vr vp vm rem lrd true z = (g4Out vr vm lrd z true ab, (rem : Int)) := by
  unfold g4Res2
  simp only [↓reduceIte]
  rw [d2dGeneralLoop2]
  split
  · rfl
  · rename_i hc; exact absurd (Or.inl h) hc

private theorem f2dStep4_general (st : F2DStep3) (ab : Bool) (h : (st.vmTz || st.vrTz) = true) :
    f2dStep4 st ab = ((g4Res1 ab st.vr st.vp st.vm 0 st.lrd st.vmTz st.vrTz).1,
      st.e10 + (g4Res1 ab st.vr st.vp st.vm 0 st.lrd st.vmTz st.vrTz).2) := by
  unfold f2dStep4 g4Res1 g4Res2 g4Out g4Up
  simp only [h, ↓reduceIte]

private theorem g_dgl2_bounds (vm : Nat) : ∀ (vr vp rem lrd : Nat) (z : Bool),
    vr < 2 ^ 32 → vm < 2 ^ 32 → lrd < 10 →
    (d2dGeneralLoop2 vr vp vm rem lrd z).1 < 2 ^ 32 ∧
    (d2dGeneralLoop2 vr vp vm rem lrd z).2.2.1 < 2 ^ 32 ∧
    (d2dGeneralLoop2 vr vp vm rem lrd z).2.2.2.2.1 < 10 := by
  induction vm using Nat.strongRecOn with
  | _ vm ih =>
  intro vr vp rem lrd z hvr hvm hl
  rw [d2dGeneralLoop2]
  split
  · exact ⟨hvr, hvm, hl⟩
  · rename_i hc
    have h0 : vm ≠ 0 := fun h => hc (Or.inr h)
    exact ih (vm / 10) (by omega) _ _ _ _ _ (by omega) (by omega) (Nat.mod_lt _ (by decide))

/-! ## Rounding tail (`+0x574`) → `ret` -/

private theorem f32_gen_tail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    (hpretty : Format32PrettyOk onExit pl mm)
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign ab z t : Bool) (vr vm lrd rem : Nat) (e10 : Int)
    (hsp : rb0.sp.toNat % 16 = 0)
    (hb : F32S4Base rb0 rb buf sign)
    (hx9 : rb.x9.setWidth 32 = BitVec.ofInt 32 e10)
    (hx10 : rb.x10.getLsbD 0 = !ab)
    (hx11 : rb.x11.setWidth 32 = BitVec.ofNat 32 vm)
    (hx12 : rb.x12.setWidth 32 = BitVec.ofNat 32 lrd)
    (hx13 : rb.x13.setWidth 32 = BitVec.ofNat 32 rem)
    (hx14 : rb.x14.setWidth 32 = BitVec.ofNat 32 vr)
    (hx15 : rb.x15.setWidth 32 = if t then 1#32 else 0#32)
    (hx16 : rb.x16.setWidth 32 = if z then 1#32 else 0#32)
    (hvr : vr < 2 ^ 32) (hvm : vm < 2 ^ 32) (hl : lrd < 10)
    (hd1 : 1 ≤ g4Out vr vm lrd z t ab) (hd : g4Out vr vm lrd z t ab < 10 ^ 9)
    (hk1 : -45 ≤ e10 + rem) (hk2 : e10 + rem ≤ 38)
    (hlen : (ryuLayout32 sign (g4Out vr vm lrd z t ab) (e10 + rem)).length ≤ ryuMaxF32Len)
    (hbuf : F32Buf buf bs sign) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x574#64)
      (CodeAtomLoaded format32Atom pl ∗ regsOwn rb ∗ Format32Rest onExit pl mm rb0 buf bs)
      (f32ExitPost rb0 buf (ryuLayout32 sign (g4Out vr vm lrd z t ab) (e10 + rem))) := by
  have hD := g4Out_lt vr vm lrd z t ab
  have hx10' : (BitVec.setWidth 32 rb.x10).getLsbD 0 = !ab := g_x10_lsb rb.x10 ab hx10
  sym_steps
  sym_branch hc
  · have hc' : 99999999 < g4Out vr vm lrd z t ab := by
      simp only [BitVec.truncate_eq_setWidth, hx14, hx11, hx12, hx15, hx16,
        g_vr_lsb vr, g_ne32 hvr hvm, g_sel vr vm lrd z t ab hl, g_sum, c99999999_u32] at hc
      exact (ofNat32_lt_iff (by decide) hD).mp hc
    refine f32_cascade_hi hpretty rb0 _ buf bs sign (g4Out vr vm lrd z t ab) (e10 + rem) hsp
      ⟨hb.1, hb.2.1, hb.2.2.1, ?_, ?_, ?_, hb.2.2.2⟩ hc' hd hk1 hk2 hlen hbuf
    · simp only [BitVec.truncate_eq_setWidth, sw32_64, hx9, hx13, add_ofInt32_ofNat32]
    · simp only [BitVec.truncate_eq_setWidth, c99999999_u64]
    · simp only [BitVec.truncate_eq_setWidth, hx14, hx11, hx12, hx15, hx16,
        g_vr_lsb vr, g_ne32 hvr hvm, g_sel vr vm lrd z t ab hl, g_sum, setWidth64_ofNat32 hD]
  · have hc' : g4Out vr vm lrd z t ab ≤ 99999999 := by
      simp only [BitVec.truncate_eq_setWidth, hx14, hx11, hx12, hx15, hx16,
        g_vr_lsb vr, g_ne32 hvr hvm, g_sel vr vm lrd z t ab hl, g_sum, c99999999_u32] at hc
      have hne : ¬ 99999999 < g4Out vr vm lrd z t ab := fun h => by
        have := (ofNat32_lt_iff (by decide) hD).mpr h
        rw [this] at hc; cases hc
      omega
    refine f32_cascade_lo hpretty rb0 _ buf bs sign (g4Out vr vm lrd z t ab) (e10 + rem) hsp
      ⟨hb.1, hb.2.1, hb.2.2.1, ?_, ?_, ?_, hb.2.2.2⟩ hd1 hc' hk1 hk2 hlen hbuf
    · simp only [BitVec.truncate_eq_setWidth, sw32_64, hx9, hx13, add_ofInt32_ofNat32]
    · simp only [BitVec.truncate_eq_setWidth, c99999999_u64]
    · simp only [BitVec.truncate_eq_setWidth, hx14, hx11, hx12, hx15, hx16,
        g_vr_lsb vr, g_ne32 hvr hvm, g_sel vr vm lrd z t ab hl, g_sum, setWidth64_ofNat32 hD]

/-! ## Loop 2 dispatch (`+0x514`), Loop 1 exit (`+0x4d0`), Loop 1 (`+0x480`), & J1 general (`+0x450`) -/

private theorem f32_gen_b514 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    (hpretty : Format32PrettyOk onExit pl mm)
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign ab z : Bool) (vr vp vm rem lrd : Nat) (e10 : Int)
    (hsp : rb0.sp.toNat % 16 = 0)
    (hb : F32S4Base rb0 rb buf sign)
    (hx17 : rb.x17 = 3435973837#64)
    (hx9 : rb.x9.setWidth 32 = BitVec.ofInt 32 e10)
    (hx10 : rb.x10.getLsbD 0 = !ab)
    (hx11 : rb.x11.setWidth 32 = BitVec.ofNat 32 vm)
    (hx12 : rb.x12.setWidth 32 = BitVec.ofNat 32 lrd)
    (hx13 : rb.x13.setWidth 32 = BitVec.ofNat 32 rem)
    (hx14 : rb.x14.setWidth 32 = BitVec.ofNat 32 vr)
    (hx15 : rb.x15.setWidth 32 = 1#32)
    (hx16 : rb.x16.setWidth 32 = if z then 1#32 else 0#32)
    (hvr : vr < 2 ^ 32) (hvm : vm < 2 ^ 32) (hl : lrd < 10) (hvm1 : 1 ≤ vm)
    (hd1 : 1 ≤ (g4Res2 ab vr vp vm rem lrd true z).1)
    (hd : (g4Res2 ab vr vp vm rem lrd true z).1 < 10 ^ 9)
    (hk1 : -45 ≤ e10 + (g4Res2 ab vr vp vm rem lrd true z).2)
    (hk2 : e10 + (g4Res2 ab vr vp vm rem lrd true z).2 ≤ 38)
    (hlen : (ryuLayout32 sign (g4Res2 ab vr vp vm rem lrd true z).1
      (e10 + (g4Res2 ab vr vp vm rem lrd true z).2)).length ≤ ryuMaxF32Len)
    (hbuf : F32Buf buf bs sign) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x514#64)
      (CodeAtomLoaded format32Atom pl ∗ regsOwn rb ∗ Format32Rest onExit pl mm rb0 buf bs)
      (f32ExitPost rb0 buf (ryuLayout32 sign (g4Res2 ab vr vp vm rem lrd true z).1
        (e10 + (g4Res2 ab vr vp vm rem lrd true z).2))) := by
  have h17_64 : BitVec.setWidth 64 (BitVec.setWidth 32 rb.x17) = 3435973837#64 := by
    rw [hx17]; decide
  sym_steps
  sym_branch hc
  · have hc' : vm % 10 ≠ 0 := by
      simp only [ubfm_ite, BitVec.truncate_eq_setWidth, hx11, h17_64, g_c10_32, magic10_sw vm hvm,
        msub10 vm hvm] at hc
      intro h0
      rw [h0] at hc
      exact absurd hc (by decide)
    rw [g4Res2_stop _ _ _ _ _ _ _ hc'] at hd1 hd hk1 hk2 hlen ⊢
    exact f32_gen_tail hpretty rb0 _ buf bs sign ab z true vr vm lrd rem e10
      hsp hb hx9 hx10 hx11 hx12 hx13 hx14 hx15 hx16 hvr hvm hl hd1 hd hk1 hk2 hlen hbuf
  · have hm0 : vm % 10 = 0 := by
      simp only [ubfm_ite, BitVec.truncate_eq_setWidth, hx11, h17_64, g_c10_32, magic10_sw vm hvm,
        msub10 vm hvm] at hc
      have hne : BitVec.ofNat 32 (vm % 10) = 0#32 := by
        simpa [bne] using hc
      have := congrArg BitVec.toNat hne
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show vm % 10 < 2 ^ 32 by omega)] at this
      exact this
    have hres : g4Res2 ab vr vp vm rem lrd true z =
        (g4Out (d2dGeneralLoop2 vr vp vm rem lrd z).1 (d2dGeneralLoop2 vr vp vm rem lrd z).2.2.1
          (d2dGeneralLoop2 vr vp vm rem lrd z).2.2.2.2.1
          (d2dGeneralLoop2 vr vp vm rem lrd z).2.2.2.2.2 true ab,
         ((d2dGeneralLoop2 vr vp vm rem lrd z).2.2.2.1 : Int)) := rfl
    rw [hres] at hd1 hd hk1 hk2 hlen ⊢
    obtain ⟨b1, b2, b3⟩ := g_dgl2_bounds vm vr vp rem lrd z hvr hvm hl
    sym_steps to 0x538
    refine f32_loop2 rb0 buf sign (Format32Rest onExit pl mm rb0 buf bs) _ rb.x9 rb.x10 rb.x15
      vm vr vp rem lrd z _ hb rfl rfl rfl ?_ ?_ ?_ hx11 hx12 hx13 hx14 hx16
      hvr hvm hl hm0 hvm1 ?_
    · simp only [BitVec.truncate_eq_setWidth, magic10_const64]
    · simp only [BitVec.truncate_eq_setWidth, sw32_64, g_c429496730]
    · dsimp only []; decide
    · intro rb' hb' h9 h10 h15 _r h11 h12 h13 h14 h16
      exact f32_gen_tail hpretty rb0 rb' buf bs sign ab _ true _ _ _ _ e10 hsp hb'
        (by rw [h9]; exact hx9) (by rw [h10]; exact hx10) h11 h12 h13 h14
        (by rw [h15]; exact hx15) h16 b1 b2 b3 hd1 hd hk1 hk2 hlen hbuf

private theorem f32_gen_exit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    (hpretty : Format32PrettyOk onExit pl mm)
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign ab t z : Bool) (vr vp vm rem lrd : Nat) (e10 : Int)
    (hsp : rb0.sp.toNat % 16 = 0)
    (hb : F32S4Base rb0 rb buf sign)
    (hx17 : rb.x17 = 3435973837#64)
    (hx9 : rb.x9.setWidth 32 = BitVec.ofInt 32 e10)
    (hx10 : rb.x10.getLsbD 0 = !ab)
    (hx11 : rb.x11.setWidth 32 = BitVec.ofNat 32 vm)
    (hx12 : rb.x12.setWidth 32 = BitVec.ofNat 32 lrd)
    (hx13 : rb.x13.setWidth 32 = BitVec.ofNat 32 rem)
    (hx14 : rb.x14.setWidth 32 = BitVec.ofNat 32 vr)
    (hx15 : rb.x15.setWidth 32 = if t then 1#32 else 0#32)
    (hx16 : rb.x16.setWidth 32 = if z then 1#32 else 0#32)
    (hvr : vr < 2 ^ 32) (hvm : vm < 2 ^ 32) (hl : lrd < 10) (hvm1 : t = true → 1 ≤ vm)
    (hd1 : 1 ≤ (g4Res2 ab vr vp vm rem lrd t z).1)
    (hd : (g4Res2 ab vr vp vm rem lrd t z).1 < 10 ^ 9)
    (hk1 : -45 ≤ e10 + (g4Res2 ab vr vp vm rem lrd t z).2)
    (hk2 : e10 + (g4Res2 ab vr vp vm rem lrd t z).2 ≤ 38)
    (hlen : (ryuLayout32 sign (g4Res2 ab vr vp vm rem lrd t z).1
      (e10 + (g4Res2 ab vr vp vm rem lrd t z).2)).length ≤ ryuMaxF32Len)
    (hbuf : F32Buf buf bs sign) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x4d0#64)
      (CodeAtomLoaded format32Atom pl ∗ regsOwn rb ∗ Format32Rest onExit pl mm rb0 buf bs)
      (f32ExitPost rb0 buf (ryuLayout32 sign (g4Res2 ab vr vp vm rem lrd t z).1
        (e10 + (g4Res2 ab vr vp vm rem lrd t z).2))) := by
  sym_branch hc
  · cases t
    · simp only [BitVec.truncate_eq_setWidth, hx15, Bool.false_eq_true, ↓reduceIte] at hc
      exact absurd hc (by decide)
    · exact f32_gen_b514 hpretty rb0 rb buf bs sign ab z vr vp vm rem lrd e10
        hsp hb hx17 hx9 hx10 hx11 hx12 hx13 hx14 (by simp only [↓reduceIte] at hx15; exact hx15) hx16
        hvr hvm hl (hvm1 rfl) hd1 hd hk1 hk2 hlen hbuf
  · cases t
    · rw [g4Res2_false] at hd1 hd hk1 hk2 hlen ⊢
      sym_steps to 0x574
      exact f32_gen_tail hpretty rb0 _ buf bs sign ab z false vr vm lrd rem e10
        hsp hb hx9 hx10 hx11 hx12 hx13 hx14 hx15 hx16 hvr hvm hl hd1 hd hk1 hk2 hlen hbuf
    · simp only [BitVec.truncate_eq_setWidth, hx15, ↓reduceIte] at hc
      exact absurd hc (by decide)

private theorem f32_gen_loop1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    (hpretty : Format32PrettyOk onExit pl mm)
    (rb0 : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign ab : Bool) (e10 : Int)
    (hsp : rb0.sp.toNat % 16 = 0)
    (hbuf : F32Buf buf bs sign) :
    ∀ (vp vr vm rem lrd : Nat) (t z : Bool) (rb : MachineRegs),
    F32S4Base rb0 rb buf sign →
    rb.x17 = 3435973837#64 →
    rb.x1.setWidth 32 = 4294967286#32 →
    rb.x2.setWidth 32 = 10#32 →
    rb.x9.setWidth 32 = BitVec.ofInt 32 e10 →
    rb.x10.getLsbD 0 = !ab →
    rb.x3.setWidth 32 = BitVec.ofNat 32 (vm / 10) →
    rb.x11.setWidth 32 = BitVec.ofNat 32 vm →
    rb.x12.setWidth 32 = BitVec.ofNat 32 lrd →
    rb.x13.setWidth 32 = BitVec.ofNat 32 rem →
    rb.x14.setWidth 32 = BitVec.ofNat 32 vr →
    rb.x15.setWidth 32 = (if t then 1#32 else 0#32) →
    rb.x16.setWidth 32 = (if z then 1#32 else 0#32) →
    rb.x18.setWidth 32 = BitVec.ofNat 32 (vp / 10) →
    vr < 2 ^ 32 → vp < 2 ^ 32 → vm < 2 ^ 32 → lrd < 10 → vm / 10 < vp / 10 →
    (t = true → 1 ≤ vm) →
    1 ≤ (g4Res1 ab vr vp vm rem lrd t z).1 → (g4Res1 ab vr vp vm rem lrd t z).1 < 10 ^ 9 →
    -45 ≤ e10 + (g4Res1 ab vr vp vm rem lrd t z).2 →
    e10 + (g4Res1 ab vr vp vm rem lrd t z).2 ≤ 38 →
    (ryuLayout32 sign (g4Res1 ab vr vp vm rem lrd t z).1
      (e10 + (g4Res1 ab vr vp vm rem lrd t z).2)).length ≤ ryuMaxF32Len →
    Reaches onExit (pl.atomAddr format32AtomId + 0x480#64)
      (CodeAtomLoaded format32Atom pl ∗ regsOwn rb ∗ Format32Rest onExit pl mm rb0 buf bs)
      (f32ExitPost rb0 buf (ryuLayout32 sign (g4Res1 ab vr vp vm rem lrd t z).1
        (e10 + (g4Res1 ab vr vp vm rem lrd t z).2))) := by
  intro vp
  induction vp using Nat.strongRecOn with
  | _ vp ih =>
  intro vr vm rem lrd t z rb hb hx17 hx1 hx2 hx9 hx10 hx3 hx11 hx12 hx13 hx14 hx15 hx16 hx18
    hvr hvp hvm hl hlt hvm1 hd1 hd hk1 hk2 hlen
  have h17_64 : BitVec.setWidth 64 (BitVec.setWidth 32 rb.x17) = 3435973837#64 := by
    rw [hx17]; decide
  rw [g4Res1_step _ _ _ _ _ _ _ _ hlt] at hd1 hd hk1 hk2 hlen ⊢
  sym_steps
  sym_branch hc
  · have hc' : vm / 10 / 10 < vp / 10 / 10 := by
      simp only [ubfm_ite, BitVec.truncate_eq_setWidth, sw32_64, or_zero_u64, hx18, hx3, h17_64,
        magic10_sw (vp / 10) (by omega), magic10_sw (vm / 10) (by omega)] at hc
      exact (ofNat32_lt_iff (by omega) (by omega)).mp hc
    refine ih (vp / 10) (by omega) (vr / 10) (vm / 10) (rem + 1) (vr % 10) (t && vm % 10 == 0)
      (z && lrd == 0) _ hb hx17 hx1 hx2 hx9 hx10 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (by omega) (by omega) (by omega) (Nat.mod_lt _ (by decide)) hc' ?_ hd1 hd hk1 hk2 hlen
    · simp only [ubfm_ite, BitVec.truncate_eq_setWidth, sw32_64, or_zero_u64, hx3, h17_64,
        magic10_sw (vm / 10) (by omega)]
    · simp only [BitVec.truncate_eq_setWidth, sw32_64, or_zero_u64, hx3]
    · simp only [ubfm_ite, BitVec.truncate_eq_setWidth, sw32_64, or_zero_u64, hx14, hx2, h17_64,
        magic10_sw vr hvr]
      exact msub10 vr hvr
    · simp only [BitVec.truncate_eq_setWidth, sw32_64, hx13, add_ofNat32_one]
    · simp only [ubfm_ite, BitVec.truncate_eq_setWidth, hx14, h17_64, magic10_sw vr hvr]
    · simp only [BitVec.truncate_eq_setWidth, sw32_64, or_zero_u64, hx15, hx3, hx1, hx11,
        g_and_cmn t vm]
    · simp only [BitVec.truncate_eq_setWidth, sw32_64, hx16, hx12, g_and_lrd z lrd hl]
    · simp only [ubfm_ite, BitVec.truncate_eq_setWidth, hx18, h17_64,
        magic10_sw (vp / 10) (by omega)]
    · intro ht
      simp only [Bool.and_eq_true, beq_iff_eq] at ht
      have := hvm1 ht.1
      omega
  · have hc' : vp / 10 / 10 ≤ vm / 10 / 10 := by
      simp only [ubfm_ite, BitVec.truncate_eq_setWidth, sw32_64, or_zero_u64, hx18, hx3, h17_64,
        magic10_sw (vp / 10) (by omega), magic10_sw (vm / 10) (by omega)] at hc
      have hne : ¬ vm / 10 / 10 < vp / 10 / 10 := fun h => by
        have := (ofNat32_lt_iff (by omega) (by omega)).mpr h
        rw [this] at hc; cases hc
      omega
    rw [g4Res1_stop _ _ _ _ _ _ _ _ hc'] at hd1 hd hk1 hk2 hlen ⊢
    refine f32_gen_exit hpretty rb0 _ buf bs sign ab (t && vm % 10 == 0) (z && lrd == 0)
      (vr / 10) (vp / 10) (vm / 10) (rem + 1) (vr % 10) e10
      hsp hb hx17 hx9 hx10 ?_ ?_ ?_ ?_ ?_ ?_ (by omega) (by omega) (Nat.mod_lt _ (by decide)) ?_
      hd1 hd hk1 hk2 hlen hbuf
    · simp only [BitVec.truncate_eq_setWidth, sw32_64, or_zero_u64, hx3]
    · simp only [ubfm_ite, BitVec.truncate_eq_setWidth, sw32_64, or_zero_u64, hx14, hx2, h17_64,
        magic10_sw vr hvr]
      exact msub10 vr hvr
    · simp only [BitVec.truncate_eq_setWidth, sw32_64, hx13, add_ofNat32_one]
    · simp only [ubfm_ite, BitVec.truncate_eq_setWidth, hx14, h17_64, magic10_sw vr hvr]
    · simp only [BitVec.truncate_eq_setWidth, sw32_64, or_zero_u64, hx15, hx3, hx1, hx11,
        g_and_cmn t vm]
    · simp only [BitVec.truncate_eq_setWidth, sw32_64, hx16, hx12, g_and_lrd z lrd hl]
    · intro ht
      simp only [Bool.and_eq_true, beq_iff_eq] at ht
      have := hvm1 ht.1
      omega

/-- Bridge from `+0x470` (`mov w18, w13; mov w13, wzr; mov w1, #-10; mov w2, #10`) into Loop 1. -/
private theorem f32_gen_b470 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    (hpretty : Format32PrettyOk onExit pl mm)
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign ab t z : Bool) (vp vr vm lrd : Nat) (e10 : Int)
    (hsp : rb0.sp.toNat % 16 = 0)
    (hb : F32S4Base rb0 rb buf sign)
    (hx17 : rb.x17 = 3435973837#64)
    (hx9 : rb.x9.setWidth 32 = BitVec.ofInt 32 e10)
    (hx10 : rb.x10.getLsbD 0 = !ab)
    (hx3 : rb.x3.setWidth 32 = BitVec.ofNat 32 (vm / 10))
    (hx11 : rb.x11.setWidth 32 = BitVec.ofNat 32 vm)
    (hx12 : rb.x12.setWidth 32 = BitVec.ofNat 32 lrd)
    (hx13 : rb.x13.setWidth 32 = BitVec.ofNat 32 (vp / 10))
    (hx14 : rb.x14.setWidth 32 = BitVec.ofNat 32 vr)
    (hx15 : rb.x15.setWidth 32 = if t then 1#32 else 0#32)
    (hx16 : rb.x16.setWidth 32 = if z then 1#32 else 0#32)
    (hvr : vr < 2 ^ 32) (hvp : vp < 2 ^ 32) (hvm : vm < 2 ^ 32) (hl : lrd < 10)
    (hlt : vm / 10 < vp / 10) (hvm1 : t = true → 1 ≤ vm)
    (hd1 : 1 ≤ (g4Res1 ab vr vp vm 0 lrd t z).1)
    (hd : (g4Res1 ab vr vp vm 0 lrd t z).1 < 10 ^ 9)
    (hk1 : -45 ≤ e10 + (g4Res1 ab vr vp vm 0 lrd t z).2)
    (hk2 : e10 + (g4Res1 ab vr vp vm 0 lrd t z).2 ≤ 38)
    (hlen : (ryuLayout32 sign (g4Res1 ab vr vp vm 0 lrd t z).1
      (e10 + (g4Res1 ab vr vp vm 0 lrd t z).2)).length ≤ ryuMaxF32Len)
    (hbuf : F32Buf buf bs sign) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x470#64)
      (CodeAtomLoaded format32Atom pl ∗ regsOwn rb ∗ Format32Rest onExit pl mm rb0 buf bs)
      (f32ExitPost rb0 buf (ryuLayout32 sign (g4Res1 ab vr vp vm 0 lrd t z).1
        (e10 + (g4Res1 ab vr vp vm 0 lrd t z).2))) := by
  sym_steps to 0x480
  refine f32_gen_loop1 hpretty rb0 buf bs sign ab e10 hsp hbuf vp vr vm 0 lrd t z _
    (F32S4Base.transfer hb) hx17 ?_ ?_ hx9 hx10 hx3 hx11 hx12 ?_ hx14 hx15 hx16 ?_
    hvr hvp hvm hl hlt hvm1 hd1 hd hk1 hk2 hlen
  · dsimp only []; decide
  · dsimp only []; decide
  · dsimp only []; decide
  · simp only [BitVec.truncate_eq_setWidth, sw32_64, or_zero_u64, hx13]

/-- Helper in `Format32Step4` for J1 general (`+0x450`) → `ret`. -/
theorem f32_step4_general_core {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    (hpretty : Format32PrettyOk onExit pl mm) :
    Format32Step4GeneralOk onExit pl mm := by
  intro rb0 rb buf bs st ab sign hsp htz hJ hx15 hx16 hx10 hside hlen hbuf
  obtain ⟨c1, c2, c3, hx9, hx11, hx12, hx13, hx14, hhi⟩ := hJ
  obtain ⟨hsane, hvr, hvp, hvm, hl, hd1, hd, hk1, hk2⟩ := hside
  have hb : F32S4Base rb0 rb buf sign := ⟨c1, c2, c3, hhi⟩
  rw [f2dStep4_general st ab htz] at hd1 hd hk1 hk2 hlen ⊢
  rcases st with ⟨vr, vp, vm, e10, t, z, lrd⟩
  have hvm1 : t = true → 1 ≤ vm := hsane
  dsimp only [] at hx9 hx11 hx12 hx13 hx14 hx15 hx16 hvr hvp hvm hl hd1 hd hk1 hk2 hlen ⊢
  clear hsane htz
  have hpre : Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bs ⊢
      CodeAtomLoaded format32Atom pl ∗ regsOwn rb ∗ Format32Rest onExit pl mm rb0 buf bs := by
    dsimp only [Format32Ctx, Format32Rest]
    sep_perm
  refine Reaches.mono_pre hpre ?_
  sym_steps
  sym_branch hc
  · have hc' : vp / 10 ≤ vm / 10 := by
      simp only [ubfm_ite, BitVec.truncate_eq_setWidth,
        hx13, hx11, magic10_const64, magic10_sw vp hvp, magic10_sw vm hvm] at hc
      exact (ofNat32_le_iff (by omega) (by omega)).mp hc
    rw [g4Res1_stop _ _ _ _ _ _ _ _ hc'] at hd1 hd hk1 hk2 hlen ⊢
    sym_steps
    sym_branch h15
    · cases t
      · rw [g4Res2_false] at hd1 hd hk1 hk2 hlen ⊢
        refine f32_gen_tail hpretty rb0 _ buf bs sign ab z false vr vm lrd 0 e10
          hsp (F32S4Base.transfer hb) hx9 hx10 hx11 hx12 ?_ hx14 hx15 hx16 hvr hvm hl hd1 hd hk1 hk2 hlen hbuf
        dsimp only []; decide
      · simp only [BitVec.truncate_eq_setWidth, hx15, ↓reduceIte] at h15
        exact absurd h15 (by decide)
    · cases t
      · simp only [BitVec.truncate_eq_setWidth, hx15, Bool.false_eq_true, ↓reduceIte] at h15
        exact absurd h15 (by decide)
      · have hx15' : rb.x15.setWidth 32 = 1#32 := by simpa using hx15
        have hvm1' : 1 ≤ vm := hvm1 rfl
        refine f32_gen_b514 hpretty rb0 _ buf bs sign ab z vr vp vm 0 lrd e10
          hsp (F32S4Base.transfer hb) ?_ hx9 hx10 hx11 hx12 ?_ hx14 hx15' hx16
          hvr hvm hl hvm1' hd1 hd hk1 hk2 hlen hbuf
        · simp only [BitVec.truncate_eq_setWidth, magic10_const64]
        · dsimp only []; decide
  · have hc' : vm / 10 < vp / 10 := by
      simp only [ubfm_ite, BitVec.truncate_eq_setWidth,
        hx13, hx11, magic10_const64, magic10_sw vp hvp, magic10_sw vm hvm] at hc
      have hne : ¬ vp / 10 ≤ vm / 10 := fun h => by
        have := (ofNat32_le_iff (by omega) (by omega)).mpr h
        rw [this] at hc; cases hc
      omega
    refine f32_gen_b470 hpretty rb0 _ buf bs sign ab t z vp vr vm lrd e10
      hsp (F32S4Base.transfer hb) ?_ hx9 hx10 ?_ hx11 hx12 ?_ hx14 hx15 hx16 hvr hvp hvm hl hc' hvm1
      hd1 hd hk1 hk2 hlen hbuf
    · simp only [BitVec.truncate_eq_setWidth, magic10_const64]
    · simp only [ubfm_ite, BitVec.truncate_eq_setWidth, hx11, magic10_const64, magic10_sw vm hvm]
    · simp only [ubfm_ite, BitVec.truncate_eq_setWidth, hx13, magic10_const64, magic10_sw vp hvp]

end CaseStudies.Ryu.Proofs.V2.Format32Step4

namespace CaseStudies.Ryu.Proofs.V2
open CaseStudies.Ryu

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-- J1 general (`format32 + 0x450`, `vmTz || vrTz`) → `ret`. -/
theorem format32_step4_general_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (hpretty : Format32PrettyOk onExit pl mm) :
    Format32Step4GeneralOk onExit pl mm :=
  Format32Step4.f32_step4_general_core hpretty

end CaseStudies.Ryu.Proofs.V2

end
