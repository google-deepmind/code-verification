/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import CaseStudies.Ryu.Proofs.V2.Format64.Join
import CaseStudies.Ryu.Proofs.Shared.RoTables
import CaseStudies.Ryu.Proofs.V2.Format64.Step3Loop
import CaseStudies.Ryu.Proofs.Shared.Format64.Step3Cert

/-!
# `ryu::pretty::format64` Step 3, `e2 ≥ 0` (`CaseStudies.Ryu.Proofs.Format64.Step3Pos`)

- **Role**: `Role::Proof` (untrusted). Proves the `e2 ≥ 0` branch of `ryu::pretty::format64`
  from `+0x0a0` through `DOUBLE_POW5_INV_SPLIT` loads, the three `mul_shift_64` lanes, the
  `q ≤ 21` divisibility tail (`+0x18c..+0x1d4`, `+0x300..+0x364`), and dispatch to `J1_com`
  (`+0x368`) / `J1_gen` (`+0x3c8`).
- **Key Exports**: `f64s3_pos`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Ryu.Proofs.V2
open CaseStudies.Ryu

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## Pure helpers -/

private theorem addr_add8 (a : BitVec 64) (k : Nat) :
    a + BitVec.ofNat 64 k + 8#64 = a + BitVec.ofNat 64 (k + 8) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem umulh5_toNat (mv : Nat) (hmv : mv < 2 ^ 60) :
    ((BitVec.zeroExtend 128 (BitVec.ofNat 64 mv) * 3689348814741910324#128) >>>
      64).toNat = mv / 5 := by
  have hmv' : mv < 2 ^ 64 := by omega
  have hprod : mv * 3689348814741910324 < 2 ^ 128 := by omega
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.zeroExtend_eq_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmv',
    Nat.mod_eq_of_lt (by omega : mv < 2 ^ 128), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide : 3689348814741910324 < 2 ^ 128), Nat.mod_eq_of_lt hprod,
    Nat.shiftRight_eq_div_pow]
  have hb := Nat.div_add_mod mv 5
  have hr : mv % 5 < 5 := Nat.mod_lt _ (by decide)
  have key : mv * 3689348814741910324 =
      2 ^ 64 * (mv / 5) + (4 * (mv / 5) + mv % 5 * 3689348814741910324) := by
    generalize mv / 5 = a at hb
    generalize mv % 5 = r at hb
    subst hb
    omega
  have hrem : 4 * (mv / 5) + mv % 5 * 3689348814741910324 < 2 ^ 64 := by omega
  rw [key, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hrem, Nat.add_zero]

private theorem mod5_lo (mv : Nat) (H : BitVec 128) (hH : H.toNat = mv / 5) :
    BitVec.truncate 32 0#64 -
      (BitVec.truncate 32 (BitVec.truncate 64 H) + BitVec.truncate 32 (BitVec.truncate 64 H) <<< 2) +
      BitVec.truncate 32 (BitVec.ofNat 64 mv) = BitVec.ofNat 32 (mv % 5) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_shiftLeft,
    BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, hH, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64),
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.zero_mod, Nat.add_zero,
    Nat.mod_eq_of_lt (by omega : mv % 5 < 2 ^ 32)]
  have hb := Nat.div_add_mod mv 5
  have hr : mv % 5 < 5 := Nat.mod_lt _ (by decide)
  have ha := Nat.div_add_mod (mv / 5) (2 ^ 32)
  have ha' : mv / 5 % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  generalize mv / 5 % 2 ^ 32 = a' at ha ha' ⊢
  generalize mv / 5 / 2 ^ 32 = k at ha
  generalize mv / 5 = a at hb ha
  generalize mv % 5 = r at hb hr ⊢
  subst hb ha
  have hm : (5 * (2 ^ 32 * k + a') + r) % 2 ^ 64 % 2 ^ 32 = (5 * a' + r) % 2 ^ 32 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64),
      show 5 * (2 ^ 32 * k + a') + r = 5 * a' + r + 2 ^ 32 * (5 * k) by omega,
      Nat.add_mul_mod_self_left]
  rw [hm]
  omega

private theorem mod5_bne (mv : Nat) (hmv : mv < 2 ^ 60) :
    (BitVec.truncate 32 0#64 -
      (BitVec.truncate 32 (BitVec.truncate 64
          ((BitVec.zeroExtend 128 (BitVec.ofNat 64 mv) * 3689348814741910324#128) >>> 64)) +
        BitVec.truncate 32 (BitVec.truncate 64
          ((BitVec.zeroExtend 128 (BitVec.ofNat 64 mv) * 3689348814741910324#128) >>> 64)) <<< 2) +
      BitVec.truncate 32 (BitVec.ofNat 64 mv) != 0#32) = decide (mv % 5 ≠ 0) := by
  rw [mod5_lo mv _ (umulh5_toNat mv hmv)]
  have hr : mv % 5 < 5 := Nat.mod_lt _ (by decide)
  rcases (by omega : mv % 5 = 0 ∨ mv % 5 = 1 ∨ mv % 5 = 2 ∨ mv % 5 = 3 ∨ mv % 5 = 4) with
    h | h | h | h | h <;> rw [h] <;> rfl

private theorem ofNat_sub_wsub (a c : Nat) (ha : a < 2 ^ 64) (hc : c < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 c = BitVec.ofNat 64 (wsub64 a c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, wsub64, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hc]
  omega

private theorem setWidth_q (q : Nat) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 q)).setWidth 32 = BitVec.ofInt 32 (q : Int) := by
  rw [BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

private theorem and1_iff_ab (m2 : Nat) (ab : Bool) (hm : m2 < 2 ^ 64)
    (hab : ab = (m2 % 2 == 0)) : BitVec.ofNat 64 m2 &&& 1#64 = 0#64 ↔ ab = true := by
  rw [hab, beq_iff_eq, BitVec.toNat_eq, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm]
  show m2 &&& 1 = 0 ↔ _
  rw [Nat.and_one_is_mod]

private theorem mm_eq (m2 mms : Nat) (hm : m2 < 2 ^ 60) (hm1 : 1 ≤ m2) (hs : mms ≤ 1) :
    ~~~BitVec.ofNat 64 mms + BitVec.ofNat 64 (4 * m2) = BitVec.ofNat 64 (4 * m2 - 1 - mms) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : mms < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 4 * m2 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 4 * m2 - 1 - mms < 2 ^ 64)]
  omega

private theorem mp_eq (m2 : Nat) (hm : m2 < 2 ^ 60) :
    BitVec.ofNat 64 (4 * m2) ||| 2#64 = BitVec.ofNat 64 (4 * m2 + 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [mp_toNat m2 hm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem cset_hs_getLsb0 (c q : Nat) (hc : c < 2 ^ 32) (hq : q < 2 ^ 32) :
    (BitVec.truncate 32
      (if decide (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 c)) <
          BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 q))) = true then
        BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
      else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64)).getLsbD 0 = decide (q ≤ c) := by
  have htr : ∀ x : Nat, BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 x)) =
      BitVec.ofNat 32 x := fun x => by apply BitVec.eq_of_toNat_eq; simp
  rw [htr q, htr c]
  by_cases hqc : q ≤ c
  · have hlt : ¬ BitVec.ofNat 32 c < BitVec.ofNat 32 q := by
      rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    simp [hqc, hlt]
  · have hlt : BitVec.ofNat 32 c < BitVec.ofNat 32 q := by
      rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    simp [hqc, hlt]

private theorem cset_hs_val (c q : Nat) (hc : c < 2 ^ 32) (hq : q < 2 ^ 32) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (if decide (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 c)) <
            BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 q))) = true then
          BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
        else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64)) =
      BitVec.ofNat 64 (decide (q ≤ c)).toNat := by
  have htr : ∀ x : Nat, BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 x)) =
      BitVec.ofNat 32 x := fun x => by apply BitVec.eq_of_toNat_eq; simp
  rw [htr q, htr c]
  by_cases hqc : q ≤ c
  · have hlt : ¬ BitVec.ofNat 32 c < BitVec.ofNat 32 q := by
      rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    simp [hqc, hlt]
  · have hlt : BitVec.ofNat 32 c < BitVec.ofNat 32 q := by
      rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    simp [hqc, hlt]

private def posTailSt (vr vp vm q m2 mms : Nat) (ab : Bool) : D2DStep3 :=
  if 4 * m2 % 5 = 0 then ⟨vr, vp, vm, q, false, multipleOfPowerOf5 (4 * m2) q⟩
  else if ab then ⟨vr, vp, vm, q, multipleOfPowerOf5 (4 * m2 - 1 - mms) q, false⟩
  else ⟨vr, wsub64 vp (if multipleOfPowerOf5 (4 * m2 + 2) q then 1 else 0), vm, q, false, false⟩

private theorem posTailSt_eq (e2 m2 mms : Nat) (ab : Bool) (hq : f64PosQ e2 ≤ 21) :
    d2dStep3Pos e2 m2 mms ab =
      posTailSt
        (mulShift64 (4 * m2) (pow5InvSplit (f64PosQ e2)) (f64PosJ e2))
        (mulShift64 (4 * m2 + 2) (pow5InvSplit (f64PosQ e2)) (f64PosJ e2))
        (mulShift64 (4 * m2 - 1 - mms) (pow5InvSplit (f64PosQ e2)) (f64PosJ e2))
        (f64PosQ e2) m2 mms ab := by
  unfold d2dStep3Pos posTailSt; dsimp only; simp only [hq, ite_true]

private theorem pos_st_big (e2 m2 mms : Nat) (ab : Bool) (hq : 22 ≤ f64PosQ e2) :
    d2dStep3Pos e2 m2 mms ab =
      ⟨mulShift64 (4 * m2) (pow5InvSplit (f64PosQ e2)) (f64PosJ e2),
        mulShift64 (4 * m2 + 2) (pow5InvSplit (f64PosQ e2)) (f64PosJ e2),
        mulShift64 (4 * m2 - 1 - mms) (pow5InvSplit (f64PosQ e2)) (f64PosJ e2),
        (f64PosQ e2 : Int), false, false⟩ := by
  have hn : ¬ f64PosQ e2 ≤ 21 := by omega
  unfold d2dStep3Pos; dsimp only; simp only [hn, ite_false]

/-! ## Table entry slice helper -/

private theorem invPow5_pair_loaded (pl : LinkPlacement) (q : Nat) (hq : q < 342) :
    RODataAtomLoaded invPow5SplitAtom pl ⊢
      ptsTo (pl.atomAddr invPow5SplitAtomId + BitVec.ofNat 64 (16 * q)) .discarded
        (Arm64.leBytes64 (BitVec.ofNat 64 (pow5InvSplit q).1)) ∗
      ptsTo (pl.atomAddr invPow5SplitAtomId + BitVec.ofNat 64 (16 * q) + 8#64) .discarded
        (Arm64.leBytes64 (BitVec.ofNat 64 (pow5InvSplit q).2)) := by
  refine Entails.trans (ro_inv_pow5_split_loaded pl) ?_
  have hdup : ptsTo (pl.atomAddr invPow5SplitAtomId) .discarded invPow5SplitBytes ⊢
      ptsTo (pl.atomAddr invPow5SplitAtomId) .discarded invPow5SplitBytes ∗
      ptsTo (pl.atomAddr invPow5SplitAtomId) .discarded invPow5SplitBytes := by sep_perm
  refine Entails.trans hdup (sepConj_mono ?_ ?_)
  · have hlen := invPow5SplitBytes_length
    ptsTo_focus (pl.atomAddr invPow5SplitAtomId) (16 * q) 8
    rw [invPow5Split_readSlice_lo q hq]; sep_perm
  · have hlen := invPow5SplitBytes_length
    ptsTo_focus (pl.atomAddr invPow5SplitAtomId) (16 * q + 8) 8
    rw [invPow5Split_readSlice_hi q hq, ← addr_add8]; sep_perm

private theorem ctx_expose_invPow5 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    {wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId)}
    (q : Nat) (hq : q < 342) :
    Format64Ctx onExit pl mm wm ⊢
      Format64Ctx onExit pl mm wm ∗
      CodeAtomLoaded format64Atom pl ∗
      ptsTo (pl.atomAddr invPow5SplitAtomId + BitVec.ofNat 64 (16 * q)) .discarded
        (Arm64.leBytes64 (BitVec.ofNat 64 (pow5InvSplit q).1)) ∗
      ptsTo (pl.atomAddr invPow5SplitAtomId + BitVec.ofNat 64 (16 * q) + 8#64) .discarded
        (Arm64.leBytes64 (BitVec.ofNat 64 (pow5InvSplit q).2)) := by
  have hdup : Format64Ctx onExit pl mm wm ⊢
      Format64Ctx onExit pl mm wm ∗ Format64Ctx onExit pl mm wm := by sep_perm
  refine Entails.trans hdup (sepConj_mono (Entails.refl _) ?_)
  unfold Format64Ctx
  have h1 : CodeAtomLoaded format64Atom pl ∗ RODataAtomLoaded digitTableAtom pl ∗
      RODataAtomLoaded pow5SplitAtom pl ∗ RODataAtomLoaded invPow5SplitAtom pl ∗ mm.Ctx ∗ wm.Ctx ⊢
      CodeAtomLoaded format64Atom pl ∗ RODataAtomLoaded invPow5SplitAtom pl := by sep_perm
  exact Entails.trans h1 (sepConj_mono (Entails.refl _) (invPow5_pair_loaded pl q hq))

/-! ## Tail (`+0x18c..+0x1d4`, `+0x300..+0x364`) -/

private theorem f64s3_posTail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    {wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId)}
    (hcom : Format64Step4CommonOk onExit pl mm wm)
    (hgen : Format64Step4GeneralOk onExit pl mm wm)
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign ab : Bool) (vr vp vm q m2 mms : Nat)
    (hal : rb0.sp.toNat % 16 = 0)
    (htr : F64TailRegs rb0 rb buf sign m2 q vr vp vm)
    (hx12 : rb.x12 = BitVec.ofNat 64 (4 * m2))
    (hx13 : rb.x13 = BitVec.ofNat 64 mms)
    (hx14 : rb.x14 = BitVec.ofNat 64 (4 * m2) ||| 2#64)
    (hbuf : F64Buf buf bs sign)
    (hq : q ≤ 21) (hm1 : 1 ≤ m2) (hm2 : m2 < 2 ^ 53) (hs : mms ≤ 1)
    (hab : ab = (m2 % 2 == 0))
    (hvr : vr < 2 ^ 64) (hvp : vp < 2 ^ 64) (hvm : vm < 2 ^ 64)
    (hsane : (posTailSt vr vp vm q m2 mms ab).Sane)
    (hres : F64ResultOk (posTailSt vr vp vm q m2 mms ab) ab) :
    Reaches onExit (pl.atomAddr format64AtomId + 0x18c#64)
      (Format64Ctx onExit pl mm wm ∗ CodeAtomLoaded format64Atom pl ∗ regsOwn rb ∗ f64Frame rb0 ∗
        ptsTo buf .full bs)
      (f64ExitPost rb0 buf (ryuLayout64 sign (d2dStep4 (posTailSt vr vp vm q m2 mms ab) ab).1
        (d2dStep4 (posTailSt vr vp vm q m2 mms ab) ab).2)) := by
  obtain ⟨hsp, hhi, hx0, hx20, hx8, hx9, hx10, hx11, hx15⟩ := htr
  norm_regs
  sym_steps to 0x1ac
  sym_branch hbr
  · -- Taken (`+0x300`): `4 * m2 % 5 ≠ 0`
    rw [hx12, mod5_bne (4 * m2) (by omega)] at hbr
    have hmod5 : 4 * m2 % 5 ≠ 0 := of_decide_eq_true hbr
    sym_branch hpar
    · -- Taken (`+0x334`): `m2 % 2 ≠ 0` (`ab = false`)
      have hm2odd : m2 % 2 = 1 := by
        rw [hx8, BitVec.getLsbD_ofNat, Nat.testBit_zero] at hpar
        simpa using hpar
      have habf : ab = false := by simp [hab, hm2odd]
      sym_steps to 0x33c
      set_option atomsep.symexec.lintX30 false in
      sym_generalize_regs rbL keeping [sp, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15,
        x0, x20, x8, x9, x10, x11, x15, x14, x16, x13, x12]
        as [hspL, hx25L, hx26L, hx27L, hx28L, hv8L, hv9L, hv10L, hv11L, hv12L, hv13L, hv14L, hv15L,
            hx0L, hx20L, hx8L, hx9L, hx10L, hx11L, hx15L, hx14L, hx16L, hx13L, hx12L]
      refine Reaches.mono_pre (by sep_perm)
        (f64s3_loopC (rb0 := rb0) (rb := rbL) (buf := buf) (sign := sign) (m2 := m2) (q := q)
          (vr := vr) (vp := vp) (vm := vm) (v0 := 4 * m2 + 2)
          (by omega) (by omega)
          ⟨hspL.trans hsp,
           f64Hi_upd hhi hx25L hx26L hx27L hx28L hv8L hv9L hv10L hv11L hv12L hv13L hv14L hv15L,
           hx0L.trans hx0, hx20L.trans hx20, hx8L.trans hx8, hx9L.trans hx9,
           hx10L.trans hx10, hx11L.trans hx11, hx15L.trans hx15⟩
          (by rw [hx14L, hx14, mp_eq m2 (by omega)])
          hx16L hx13L (by rw [hx12L]; decide) ?_)
      intro rb' c htr' hx12' hc hiff
      obtain ⟨hsp', hhi', hx0', hx20', hx8', hx9', hx10', hx11', hx15'⟩ := htr'
      have hmul : multipleOfPowerOf5 (4 * m2 + 2) q = decide (q ≤ c) := by
        unfold multipleOfPowerOf5
        by_cases hqc : q ≤ c
        · simp [hqc, (hiff q).mp hqc]
        · simp [hqc, mt (hiff q).mpr hqc]
      norm_regs
      sym_steps to 0x368
      set_option atomsep.symexec.lintX30 false in
      sym_generalize_regs rbJ keeping [sp, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14,
        v15, x0, x20, x9, x10, x11, x15]
        as [hspJ, hx25J, hx26J, hx27J, hx28J, hv8J, hv9J, hv10J, hv11J, hv12J, hv13J, hv14J, hv15J,
            hx0J, hx20J, hx9J, hx10J, hx11J, hx15J]
      have hst : posTailSt vr vp vm q m2 mms ab =
          ⟨vr, wsub64 vp (if q ≤ c then 1 else 0), vm, q, false, false⟩ := by
        simp only [posTailSt, hmod5, ↓reduceIte, habf, Bool.false_eq_true, hmul,
          decide_eq_true_eq]
      rw [hst] at hres ⊢
      refine Reaches.mono_pre (by sep_perm)
        (hcom rb0 rbJ buf bs sign ab _ hal (hspJ.trans hsp')
          (f64Hi_upd hhi' hx25J hx26J hx27J hx28J hv8J hv9J hv10J hv11J hv12J hv13J hv14J hv15J)
          (hx10J.trans hx10') ?_ (hx11J.trans hx11')
          (by rw [hx9J, hx9', setWidth_q]) (hx20J.trans hx20') (hx0J.trans hx0') hbuf
          hvr (Nat.mod_lt _ (by decide)) hvm rfl rfl hres)
      rw [hx15J, hx15', hx12', hx9', cset_hs_val c q (by omega) (by omega)]
      by_cases hqc : q ≤ c
      · simp only [hqc, decide_true, Bool.toNat_true, ↓reduceIte]
        exact ofNat_sub_wsub vp 1 hvp (by decide)
      · simp only [hqc, decide_false, Bool.toNat_false, ↓reduceIte]
        have : wsub64 vp 0 = vp := by unfold wsub64; omega
        rw [this]; bv_omega
    · -- Fallthrough (`+0x304`): `m2 % 2 = 0` (`ab = true`)
      have hm2even : m2 % 2 = 0 := by
        rw [hx8, BitVec.getLsbD_ofNat, Nat.testBit_zero] at hpar
        have : m2 % 2 ≠ 1 := by simpa using hpar
        omega
      have habt : ab = true := by simp [hab, hm2even]
      sym_steps to 0x314
      set_option atomsep.symexec.lintX30 false in
      sym_generalize_regs rbL keeping [sp, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15,
        x0, x20, x8, x9, x10, x11, x15, x13, x16, x14, x12]
        as [hspL, hx25L, hx26L, hx27L, hx28L, hv8L, hv9L, hv10L, hv11L, hv12L, hv13L, hv14L, hv15L,
            hx0L, hx20L, hx8L, hx9L, hx10L, hx11L, hx15L, hx13L, hx16L, hx14L, hx12L]
      refine Reaches.mono_pre (by sep_perm)
        (f64s3_loopB (rb0 := rb0) (rb := rbL) (buf := buf) (sign := sign) (m2 := m2) (q := q)
          (vr := vr) (vp := vp) (vm := vm) (v0 := 4 * m2 - 1 - mms)
          (by omega) (by omega)
          ⟨hspL.trans hsp,
           f64Hi_upd hhi hx25L hx26L hx27L hx28L hv8L hv9L hv10L hv11L hv12L hv13L hv14L hv15L,
           hx0L.trans hx0, hx20L.trans hx20, hx8L.trans hx8, hx9L.trans hx9,
           hx10L.trans hx10, hx11L.trans hx11, hx15L.trans hx15⟩
          (by rw [hx13L, hx13, hx12, mm_eq m2 mms (by omega) hm1 hs])
          hx16L hx14L (by rw [hx12L]; decide) ?_)
      intro rb' c htr' hx12' hc hiff
      obtain ⟨hsp', hhi', hx0', hx20', hx8', hx9', hx10', hx11', hx15'⟩ := htr'
      have hmul : multipleOfPowerOf5 (4 * m2 - 1 - mms) q = decide (q ≤ c) := by
        unfold multipleOfPowerOf5
        by_cases hqc : q ≤ c
        · simp [hqc, (hiff q).mp hqc]
        · simp [hqc, mt (hiff q).mpr hqc]
      have hst : posTailSt vr vp vm q m2 mms ab = ⟨vr, vp, vm, q, decide (q ≤ c), false⟩ := by
        simp only [posTailSt, hmod5, ↓reduceIte, habt, hmul]
      rw [hst] at hsane hres ⊢
      norm_regs
      sym_steps to 0x360
      sym_branch htz
      · -- Taken (`+0x3c8`): `q ≤ c`, `vmTz = true` → `hgen`
        rw [hx12', hx9', cset_hs_getLsb0 c q (by omega) (by omega)] at htz
        have hqc : q ≤ c := of_decide_eq_true htz
        set_option atomsep.symexec.lintX30 false in
        sym_generalize_regs rbJ keeping [sp, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14,
          v15, x0, x20, x8, x9, x10, x11, x13, x14, x15]
          as [hspJ, hx25J, hx26J, hx27J, hx28J, hv8J, hv9J, hv10J, hv11J, hv12J, hv13J, hv14J,
              hv15J, hx0J, hx20J, hx8J, hx9J, hx10J, hx11J, hx13J, hx14J, hx15J]
        exact Reaches.mono_pre (by sep_perm)
          (hgen rb0 rbJ buf bs sign ab _ hal (hspJ.trans hsp')
            (f64Hi_upd hhi' hx25J hx26J hx27J hx28J hv8J hv9J hv10J hv11J hv12J hv13J hv14J hv15J)
            (hx10J.trans hx10') (hx15J.trans hx15') (hx11J.trans hx11')
            (by rw [hx9J, hx9', setWidth_q])
            (by rw [hx13J, hx12', hx9']; exact cset_hs_val c q (by omega) (by omega))
            (by rw [hx14J]; rfl)
            (by rw [hx8J, hx8']; exact and1_iff_ab m2 ab (by omega) hab)
            (hx20J.trans hx20') (hx0J.trans hx0') hbuf hvr hvp hvm
            (by simp [hqc]) hsane hres)
      · -- Fallthrough (`+0x364` → `+0x368`): `c < q`, `vmTz = false` → `hcom`
        rw [hx12', hx9', cset_hs_getLsb0 c q (by omega) (by omega)] at htz
        have hcq : ¬ q ≤ c := of_decide_eq_false htz
        sym_steps to 0x368
        set_option atomsep.symexec.lintX30 false in
        sym_generalize_regs rbJ keeping [sp, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14,
          v15, x0, x20, x9, x10, x11, x15]
          as [hspJ, hx25J, hx26J, hx27J, hx28J, hv8J, hv9J, hv10J, hv11J, hv12J, hv13J, hv14J,
              hv15J, hx0J, hx20J, hx9J, hx10J, hx11J, hx15J]
        exact Reaches.mono_pre (by sep_perm)
          (hcom rb0 rbJ buf bs sign ab _ hal (hspJ.trans hsp')
            (f64Hi_upd hhi' hx25J hx26J hx27J hx28J hv8J hv9J hv10J hv11J hv12J hv13J hv14J hv15J)
            (hx10J.trans hx10') (hx15J.trans hx15') (hx11J.trans hx11')
            (by rw [hx9J, hx9', setWidth_q]) (hx20J.trans hx20') (hx0J.trans hx0') hbuf
            hvr hvp hvm (by simp [hcq]) rfl hres)
  · -- Fallthrough (`+0x1b0`): `4 * m2 % 5 = 0`
    rw [hx12, mod5_bne (4 * m2) (by omega)] at hbr
    have hmod5 : 4 * m2 % 5 = 0 := Classical.byContradiction (of_decide_eq_false hbr)
    sym_steps to 0x1b8
    set_option atomsep.symexec.lintX30 false in
    sym_generalize_regs rbL keeping [sp, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15,
      x0, x20, x8, x9, x10, x11, x15, x12, x16, x13, x14]
      as [hspL, hx25L, hx26L, hx27L, hx28L, hv8L, hv9L, hv10L, hv11L, hv12L, hv13L, hv14L, hv15L,
          hx0L, hx20L, hx8L, hx9L, hx10L, hx11L, hx15L, hx12L, hx16L, hx13L, hx14L]
    refine Reaches.mono_pre (by sep_perm)
      (f64s3_loopA (rb0 := rb0) (rb := rbL) (buf := buf) (sign := sign) (m2 := m2) (q := q)
        (vr := vr) (vp := vp) (vm := vm) (v0 := 4 * m2)
        (by omega) (by omega)
        ⟨hspL.trans hsp,
         f64Hi_upd hhi hx25L hx26L hx27L hx28L hv8L hv9L hv10L hv11L hv12L hv13L hv14L hv15L,
         hx0L.trans hx0, hx20L.trans hx20, hx8L.trans hx8, hx9L.trans hx9,
         hx10L.trans hx10, hx11L.trans hx11, hx15L.trans hx15⟩
        (hx12L.trans hx12) hx16L hx13L (by rw [hx14L]; decide)
        ?_)
    intro rb' c htr' hx14' hc hiff
    obtain ⟨hsp', hhi', hx0', hx20', hx8', hx9', hx10', hx11', hx15'⟩ := htr'
    have hmul : multipleOfPowerOf5 (4 * m2) q = decide (q ≤ c) := by
      unfold multipleOfPowerOf5
      by_cases hqc : q ≤ c
      · simp [hqc, (hiff q).mp hqc]
      · simp [hqc, mt (hiff q).mpr hqc]
    have hst : posTailSt vr vp vm q m2 mms ab = ⟨vr, vp, vm, q, false, decide (q ≤ c)⟩ := by
      simp only [posTailSt, hmod5, ↓reduceIte, hmul]
    rw [hst] at hsane hres ⊢
    norm_regs
    sym_steps to 0x364
    sym_branch htz
    · -- Taken (`+0x3c8`): `q ≤ c`, `vrTz = true` → `hgen`
      rw [hx14', hx9', cset_hs_getLsb0 c q (by omega) (by omega)] at htz
      have hqc : q ≤ c := of_decide_eq_true htz
      set_option atomsep.symexec.lintX30 false in
      sym_generalize_regs rbJ keeping [sp, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14,
        v15, x0, x20, x8, x9, x10, x11, x13, x14, x15]
        as [hspJ, hx25J, hx26J, hx27J, hx28J, hv8J, hv9J, hv10J, hv11J, hv12J, hv13J, hv14J,
            hv15J, hx0J, hx20J, hx8J, hx9J, hx10J, hx11J, hx13J, hx14J, hx15J]
      exact Reaches.mono_pre (by sep_perm)
        (hgen rb0 rbJ buf bs sign ab _ hal (hspJ.trans hsp')
          (f64Hi_upd hhi' hx25J hx26J hx27J hx28J hv8J hv9J hv10J hv11J hv12J hv13J hv14J hv15J)
          (hx10J.trans hx10') (hx15J.trans hx15') (hx11J.trans hx11')
          (by rw [hx9J, hx9', setWidth_q]) (by rw [hx13J]; rfl)
          (by rw [hx14J, hx14', hx9']; exact cset_hs_val c q (by omega) (by omega))
          (by rw [hx8J, hx8']; exact and1_iff_ab m2 ab (by omega) hab)
          (hx20J.trans hx20') (hx0J.trans hx0') hbuf hvr hvp hvm
          (by simp [hqc]) hsane hres)
    · -- Fallthrough (`+0x368`): `c < q`, `vrTz = false` → `hcom`
      rw [hx14', hx9', cset_hs_getLsb0 c q (by omega) (by omega)] at htz
      have hcq : ¬ q ≤ c := of_decide_eq_false htz
      set_option atomsep.symexec.lintX30 false in
      sym_generalize_regs rbJ keeping [sp, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14,
        v15, x0, x20, x9, x10, x11, x15]
        as [hspJ, hx25J, hx26J, hx27J, hx28J, hv8J, hv9J, hv10J, hv11J, hv12J, hv13J, hv14J,
            hv15J, hx0J, hx20J, hx9J, hx10J, hx11J, hx15J]
      exact Reaches.mono_pre (by sep_perm)
        (hcom rb0 rbJ buf bs sign ab _ hal (hspJ.trans hsp')
          (f64Hi_upd hhi' hx25J hx26J hx27J hx28J hv8J hv9J hv10J hv11J hv12J hv13J hv14J hv15J)
          (hx10J.trans hx10') (hx15J.trans hx15') (hx11J.trans hx11')
          (by rw [hx9J, hx9', setWidth_q]) (hx20J.trans hx20') (hx0J.trans hx0') hbuf
          hvr hvp hvm rfl (by simp [hcq]) hres)

/-! ## Head (`+0x0a0..+0x188`) -/

/-- `e2 ≥ 0` branch of `ryu::pretty::format64` (`+0x0a0` → `J1_com` / `J1_gen`). -/
theorem f64s3_pos {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    {wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId)}
    (hcom : Format64Step4CommonOk onExit pl mm wm)
    (hgen : Format64Step4GeneralOk onExit pl mm wm)
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign ab : Bool) (e2 m2 mms : Nat)
    (hal : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 64#64)
    (hhi : F64Hi rb0 rb)
    (hx0 : rb.x0 = buf)
    (hx20 : rb.x20 = BitVec.ofNat 64 sign.toNat)
    (hx8 : rb.x8 = BitVec.ofNat 64 m2)
    (hx12 : rb.x12 = BitVec.ofNat 64 (4 * m2))
    (hx13 : rb.x13 = BitVec.ofNat 64 mms)
    (hx10 : rb.x10 = BitVec.ofNat 64 e2)
    (hbuf : F64Buf buf bs sign)
    (he2 : e2 < 970) (hm1 : 1 ≤ m2) (hm2 : m2 < 2 ^ 53) (hs : mms ≤ 1)
    (hab : ab = (m2 % 2 == 0))
    (hsane : (d2dStep3Pos e2 m2 mms ab).Sane)
    (hres : F64ResultOk (d2dStep3Pos e2 m2 mms ab) ab) :
    Reaches onExit (pl.atomAddr format64AtomId + 0x0a0#64)
      (Format64Ctx onExit pl mm wm ∗ regsOwn rb ∗ f64Frame rb0 ∗ ptsTo buf .full bs)
      (f64ExitPost rb0 buf (ryuLayout64 sign (d2dStep4 (d2dStep3Pos e2 m2 mms ab) ab).1
        (d2dStep4 (d2dStep3Pos e2 m2 mms ab) ab).2)) := by
  obtain ⟨hqB, hj1, hj2⟩ := pos_bounds e2 he2
  obtain ⟨hlo, hhiT⟩ := pow5InvSplit_lt (f64PosQ e2) (by omega)
  sep_apply (ctx_expose_invPow5 (f64PosQ e2) (by omega))
  norm_regs
  sym_steps to 0x0e4
  set_option atomsep.symexec.lintX30 false in
  sym_generalize_regs rbLoad keeping [sp, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15,
    x0, x20, x8, x12, x13, x14, x18, x4, x9, x10, x11]
    as [hsp1, hx25_1, hx26_1, hx27_1, hx28_1, hv8_1, hv9_1, hv10_1, hv11_1, hv12_1, hv13_1, hv14_1,
        hv15_1, hx0_1, hx20_1, hx8_1, hx12_1, hx13_1, hx14_1, hx18_1, hx4_1, hx9_1, hx10_1, hx11_1]
  have hhi1 : F64Hi rb0 rbLoad :=
    f64Hi_upd hhi hx25_1 hx26_1 hx27_1 hx28_1 hv8_1 hv9_1 hv10_1 hv11_1 hv12_1 hv13_1 hv14_1 hv15_1
  have hq_raw :
      BitVec.truncate 32
          (BitVec.zeroExtend 64
              (BitVec.truncate 32 0#64 +
                BitVec.truncate 32 (BitVec.ofNat 64 e2) *
                  BitVec.truncate 32
                    (BitVec.zeroExtend 64 (BitVec.truncate 32 13377#64) &&&
                        18446744069414649855#64 |||
                      65536#64)) >>>
            18) -
        BitVec.truncate 32
          (if decide (BitVec.truncate 32 (BitVec.ofNat 64 e2) ≤ BitVec.truncate 32 3#64) = true then
              BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
            else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64) =
        BitVec.ofNat 32 (f64PosQ e2) := by
    have hq := pos_q_bv e2 he2
    have hle : ∀ (a b : BitVec 32), decide (a ≤ b) = a.ule b := fun a b =>
      Bool.eq_iff_iff.mpr (by simp [BitVec.ule, BitVec.le_def])
    have h3 : BitVec.truncate 32 3#64 = 3#32 := rfl
    rw [h3, hle]
    by_cases hc : (BitVec.truncate 32 (BitVec.ofNat 64 e2)).ule 3#32 = true
    · rw [hc] at hq ⊢; simpa using hq
    · have hcf : (BitVec.truncate 32 (BitVec.ofNat 64 e2)).ule 3#32 = false :=
        Bool.eq_false_iff.mpr hc
      rw [hcf] at hq ⊢; simpa using hq
  have hx9_eq : rbLoad.x9 = BitVec.zeroExtend 64 (BitVec.ofNat 32 (f64PosQ e2)) := by
    rw [hx9_1, hx10, hq_raw]
  have hx11_eq : rbLoad.x11 =
      pl.atomAddr invPow5SplitAtomId + BitVec.ofNat 64 (16 * f64PosQ e2) := by
    rw [hx11_1, hx10, hq_raw, shl4_ofNat (f64PosQ e2) (by omega)]
  have hx4_eq : rbLoad.x4 =
      BitVec.zeroExtend 64 (BitVec.ofNat 32 (f64PosQ e2) * 1217359#32) := by
    rw [hx4_1, hx10, hq_raw]
    have h0 : BitVec.truncate 32 0#64 = 0#32 := rfl
    have hc : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 37711#64) &&&
        18446744069414649855#64 ||| 1179648#64) = 1217359#32 := by decide
    rw [h0, hc, BitVec.zero_add]
  have hx10_eq : rbLoad.x10 = BitVec.zeroExtend 64
      (BitVec.ofNat 32 (f64PosQ e2) - BitVec.truncate 32 (BitVec.ofNat 64 e2)) := by
    rw [hx10_1, hx10, hq_raw]
  have hx14_eq : rbLoad.x14 = BitVec.ofNat 64 (4 * m2) ||| 2#64 := by rw [hx14_1, hx12]
  have hx18_eq : rbLoad.x18 = BitVec.ofNat 64 (4 * m2) + BitVec.signExtend 64
      (BitVec.truncate 32 (~~~BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 mms)))) := by
    rw [hx18_1, hx12, hx13]
    have h0 : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 := rfl
    rw [h0, BitVec.zero_or]
  rw [← hx11_eq] at *
  norm_regs
  sym_steps to 0x188
  have hm60 : m2 < 2 ^ 60 := by omega
  have hj_mod : (BitVec.ofNat 32 (f64PosJ e2)).toNat % 128 = f64PosJ e2 := by
    rw [BitVec.toNat_ofNat]; omega
  have hjx_eq :
      BitVec.truncate 32 (BitVec.zeroExtend 64
          (BitVec.ofNat 32 (f64PosQ e2) - BitVec.truncate 32 (BitVec.ofNat 64 e2))) +
        BitVec.truncate 32 (BitVec.zeroExtend 64
          (BitVec.ofNat 32 (f64PosQ e2) * 1217359#32)) >>> 19 +
        BitVec.truncate 32 125#64 = BitVec.ofNat 32 (f64PosJ e2) := by
    have htr : ∀ x : BitVec 32, BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by
      intro x; apply BitVec.eq_of_toNat_eq; simp
    have h125 : BitVec.truncate 32 125#64 = 125#32 := rfl
    rw [htr, htr, h125]
    simpa [BitVec.zero_add] using pos_j_bv e2 he2
  have hvp := mulShift64_lane_atomSep (BitVec.ofNat 64 (4 * m2) ||| 2#64) (4 * m2 + 2) _ _ _
    (BitVec.ofNat 32 (f64PosJ e2)) (mp_toNat m2 hm60) hlo hhiT hj1 hj2 hj_mod
  have hvm := mulShift64_lane_atomSep (BitVec.ofNat 64 (4 * m2) + BitVec.signExtend 64
      (BitVec.truncate 32 (~~~BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 mms)))))
    (4 * m2 - 1 - mms) _ _ _ (BitVec.ofNat 32 (f64PosJ e2)) (mm_toNat m2 mms hm60 hm1 hs)
    hlo hhiT hj1 hj2 hj_mod
  have hvr := mulShift64_lane_atomSep (BitVec.ofNat 64 (4 * m2)) (4 * m2) _ _ _
    (BitVec.ofNat 32 (f64PosJ e2)) (by rw [BitVec.toNat_ofNat]; omega) hlo hhiT hj1 hj2 hj_mod
  have htr9 : BitVec.truncate 32 rbLoad.x9 = BitVec.ofNat 32 (f64PosQ e2) := by
    rw [hx9_eq]; apply BitVec.eq_of_toNat_eq; simp
  sym_branch hqbr
  · -- Taken (`+0x368`): `22 ≤ f64PosQ e2` → `hcom`
    have hq22 : 22 ≤ f64PosQ e2 := by
      rw [htr9] at hqbr
      have := of_decide_eq_true hqbr
      simp only [BitVec.le_def, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat] at this
      omega
    rw [pos_st_big e2 m2 mms ab hq22] at hres ⊢
    set_option atomsep.symexec.lintX30 false in
    sym_generalize_regs rbJ keeping [sp, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15,
      x0, x20, x9, x10, x11, x15]
      as [hspJ, hx25J, hx26J, hx27J, hx28J, hv8J, hv9J, hv10J, hv11J, hv12J, hv13J, hv14J, hv15J,
          hx0J, hx20J, hx9J, hx10J, hx11J, hx15J]
    refine Reaches.mono_pre (by sep_perm)
      (hcom rb0 rbJ buf bs sign ab _ hal (hspJ.trans (hsp1.trans hsp))
        (f64Hi_upd hhi1 hx25J hx26J hx27J hx28J hv8J hv9J hv10J hv11J hv12J hv13J hv14J hv15J)
        ?_ ?_ ?_ (by rw [hx9J, hx9_eq]; exact setWidth_q (f64PosQ e2))
        (hx20J.trans (hx20_1.trans hx20)) (hx0J.trans (hx0_1.trans hx0)) hbuf
        (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
        rfl rfl hres)
    · rw [hx10J, hx12_1, hx12, hx10_eq, hx4_eq, hjx_eq]; exact hvr
    · rw [hx15J, hx14_eq, hx10_eq, hx4_eq, hjx_eq]; exact hvp
    · rw [hx11J, hx18_eq, hx10_eq, hx4_eq, hjx_eq]; exact hvm
  · -- Fallthrough (`+0x18c`): `f64PosQ e2 ≤ 21` → `f64s3_posTail`
    have hq21 : f64PosQ e2 ≤ 21 := by
      rw [htr9] at hqbr
      have := of_decide_eq_false hqbr
      simp only [BitVec.le_def, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat] at this
      omega
    rw [posTailSt_eq e2 m2 mms ab hq21] at hsane hres ⊢
    set_option atomsep.symexec.lintX30 false in
    sym_generalize_regs rbMid keeping [sp, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15,
      x0, x20, x8, x9, x10, x11, x12, x13, x14, x15]
      as [hsp2, hx25_2, hx26_2, hx27_2, hx28_2, hv8_2, hv9_2, hv10_2, hv11_2, hv12_2, hv13_2, hv14_2,
          hv15_2, hx0_2, hx20_2, hx8_2, hx9_2, hx10_2, hx11_2, hx12_2, hx13_2, hx14_2, hx15_2]
    refine Reaches.mono_pre (by sep_perm)
      (f64s3_posTail hcom hgen rb0 rbMid buf bs sign ab _ _ _ (f64PosQ e2) m2 mms hal
        ⟨hsp2.trans (hsp1.trans hsp),
         f64Hi_upd hhi1 hx25_2 hx26_2 hx27_2 hx28_2 hv8_2 hv9_2 hv10_2 hv11_2 hv12_2 hv13_2 hv14_2
           hv15_2,
         hx0_2.trans (hx0_1.trans hx0), hx20_2.trans (hx20_1.trans hx20),
         hx8_2.trans (hx8_1.trans hx8), hx9_2.trans hx9_eq, ?_, ?_, ?_⟩
        (hx12_2.trans (hx12_1.trans hx12)) (hx13_2.trans (hx13_1.trans hx13))
        (hx14_2.trans hx14_eq) hbuf hq21 hm1 hm2 hs hab
        (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
        hsane hres)
    · rw [hx10_2, hx12_1, hx12, hx10_eq, hx4_eq, hjx_eq]; exact hvr
    · rw [hx11_2, hx18_eq, hx10_eq, hx4_eq, hjx_eq]; exact hvm
    · rw [hx15_2, hx14_eq, hx10_eq, hx4_eq, hjx_eq]; exact hvp

end CaseStudies.Ryu.Proofs.V2

end
