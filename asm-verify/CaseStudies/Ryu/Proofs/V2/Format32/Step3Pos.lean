/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import CaseStudies.Ryu.Proofs.V2.Format32.Join
public import CaseStudies.Ryu.Proofs.V2.Format32.Step3Loops
import CaseStudies.Ryu.Proofs.Shared.Format32.Step3Arith
import CaseStudies.Ryu.Proofs.Shared.RoTables

/-!
# `ryu::pretty::format32` Step 3, `e2 ≥ 0` (`CaseStudies.Ryu.Proofs.Format32.Step3Pos`)

- **Role:** `Role::Proof` (untrusted).
- **Coverage:** Positive-exponent Step 3 branch (`+0x068..+0x11c`, `+0x22c..+0x27c`):
  table lookup in `DOUBLE_POW5_INV_SPLIT`, three `mul_pow5_inv_div_pow2` lanes,
  `last_removed_digit` computation, and dispatch to `f32_q9_block` (`+0x280`) or J1 common (`+0x3f0`).
-/

public section

set_option autoImplicit false

namespace CaseStudies.Ryu.Proofs.V2
open CaseStudies.Ryu

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Arithmetic Certificates & Helper Lemmas -/

/-- The `last_removed_digit` lane shift for one exponent `e2 ≥ 0`, in machine form. -/
private def f32PosCert2 (e2 : Nat) : Bool :=
  let q := log10Pow2 e2
  decide (q ≠ 0 →
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 q - BitVec.truncate 32 (BitVec.ofNat 64 e2) +
      (0#32 + BitVec.ofNat 32 (q - 1) * 1217359#32) >>> 19 + 28#32)).toNat % 64 =
      f32PosI1 e2 - 32)

private theorem f32PosCert2_all : allBelow f32PosCert2 103 = true := by decide +kernel

private theorem f32PosCert2_spec {e2 : Nat} (he2 : e2 ≤ 102) :
    log10Pow2 e2 ≠ 0 →
      (BitVec.zeroExtend 64 (BitVec.ofNat 32 (log10Pow2 e2) -
        BitVec.truncate 32 (BitVec.ofNat 64 e2) +
        (0#32 + BitVec.ofNat 32 (log10Pow2 e2 - 1) * 1217359#32) >>> 19 + 28#32)).toNat % 64 =
      f32PosI1 e2 - 32 := by
  have h := allBelow_spec f32PosCert2_all (show e2 < 103 by omega)
  unfold f32PosCert2 at h
  exact of_decide_eq_true h

private theorem f32_pos_model (e2 m2 mmShift : Nat) (ab : Bool) :
    f2dStep3Pos e2 m2 mmShift ab =
      let q := log10Pow2 e2
      let vr := mulShift32 (4 * m2) ((pow5InvSplit q).2 + 1) (f32PosI e2)
      let vp := mulShift32 (4 * m2 + 2) ((pow5InvSplit q).2 + 1) (f32PosI e2)
      let vm := mulShift32 (4 * m2 - 1 - mmShift) ((pow5InvSplit q).2 + 1) (f32PosI e2)
      let lrd := if q ≠ 0 ∧ wsub32 vp 1 / 10 ≤ vm / 10 then
          mulShift32 (4 * m2) ((pow5InvSplit (q - 1)).2 + 1) (f32PosI1 e2) % 10 else 0
      if q ≤ 9 then f32Q9 q m2 mmShift vr vp vm lrd ab
      else ⟨vr, vp, vm, q, false, false, lrd⟩ := rfl

private theorem f32_succ_toNat (n : Nat) (h : n + 1 < 2 ^ 64) :
    (BitVec.ofNat 64 n + 1#64).toNat = n + 1 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem f32_uxtw4 (k : Nat) (hk : k < 2 ^ 28) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 k) <<< 4 = BitVec.ofNat 64 (16 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

private theorem f32_pos_c78913 :
    BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 13377#64) &&& 18446744069414649855#64 |||
        65536#64) = 78913#32 := by decide

private theorem f32_pos_c1217359_64 :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 37711#64) &&& 18446744069414649855#64 |||
        1179648#64)) = 1217359#64 := by decide

private theorem f32_pos_c1217359_32 :
    BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 37711#64) &&& 18446744069414649855#64 |||
        1179648#64) = 1217359#32 := by decide

private theorem f32_pos_c3435973837 :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 52429#64) &&& 18446744069414649855#64 |||
        3435921408#64)) = 3435973837#64 := by decide

private theorem f32_and3f_64 (x : BitVec 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 x &&& 270582939711#64)) =
      BitVec.zeroExtend 64 x &&& 63#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h32 : i < 32
  · simp only [BitVec.zeroExtend_eq_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, h32, decide_true, Bool.true_and]
    have hb : (270582939711#64).getLsbD i = (63#64).getLsbD i := by
      revert i h32; decide +kernel
    rw [hb]
  · have h63 : (63#64).getLsbD i = false := by
      revert i hi h32; decide +kernel
    simp only [BitVec.zeroExtend_eq_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, h32, h63, decide_false,
      Bool.false_and, Bool.and_false]

private theorem f32_mov_w64 (x : BitVec 64) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 x))) =
      BitVec.zeroExtend 64 (BitVec.truncate 32 x) := by
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
  omega

private theorem f32_mov_w32 (x : BitVec 64) :
    BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 x)) = BitVec.truncate 32 x := by
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
  omega

private theorem f32_ctx_invPow5 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")} :
    Format32Ctx onExit pl mm ⊢
      Format32Ctx onExit pl mm ∗
      ptsTo (pl.atomAddr invPow5SplitAtomId) .discarded invPow5SplitBytes := by
  have h1 : Format32Ctx onExit pl mm ⊢
      Format32Ctx onExit pl mm ∗ RODataAtomLoaded invPow5SplitAtom pl := by
    unfold Format32Ctx; sep_perm
  exact Entails.trans h1 (sepConj_mono (Entails.refl _) (ro_inv_pow5_split_loaded pl))

/-! ## 2. Final Dispatch Helpers (`+0x280` / `+0x3f0`) -/

private theorem f32_pos_fin_q9 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (e2 q m2 mmShift vr vp vm lrd : Nat)
    (post : BitVec 64 → SepProp)
    (hB : F32S3Base rb0 rb buf sign) (hlt : e2 < 34) (hq9 : e2 < 34 ↔ q ≤ 9)
    (hm1 : 1 ≤ m2) (hm2 : m2 < 2 ^ 24) (hms : mmShift ≤ 1) (hvp : vp < 2 ^ 32)
    (h9 : rb.x9 = BitVec.ofNat 64 q)
    (h10 : rb.x10 = BitVec.ofNat 64 m2)
    (h11 : rb.x11 = BitVec.ofNat 64 vm)
    (h12 : rb.x12.setWidth 32 = BitVec.ofNat 32 lrd)
    (h13 : rb.x13 = BitVec.ofNat 64 vp)
    (h14 : rb.x14.setWidth 32 = BitVec.ofNat 32 vr)
    (h15 : rb.x15 = BitVec.ofNat 64 (4 * m2))
    (h16 : rb.x16 = BitVec.ofNat 64 (4 * m2 + 2))
    (h17 : rb.x17 = BitVec.ofNat 64 (4 * m2 - 1 - mmShift))
    (hJ : F32J1 onExit pl mm rb0 buf bs sign
      (if q ≤ 9 then f32Q9 q m2 mmShift vr vp vm lrd (m2 % 2 == 0)
        else ⟨vr, vp, vm, q, false, false, lrd⟩) (m2 % 2 == 0) post) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x280#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bs) post := by
  simp only [show q ≤ 9 from hq9.1 hlt, ↓reduceIte] at hJ
  exact f32_q9_block rb0 rb buf bs sign q m2 mmShift vr vp vm lrd rb.x12 rb.x14 post
    hB (hq9.1 hlt) hm1 hm2 hms hvp h9 h10 h11 rfl h12 h13 rfl h14 h15 h16 h17 hJ

private theorem f32_pos_fin_com {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (e2 q m2 mmShift vr vp vm lrd : Nat)
    (post : BitVec 64 → SepProp)
    (hB : F32S3Base rb0 rb buf sign) (hge : ¬ e2 < 34) (hq9 : e2 < 34 ↔ q ≤ 9)
    (h9 : rb.x9 = BitVec.ofNat 64 q)
    (h11 : rb.x11 = BitVec.ofNat 64 vm)
    (h12 : rb.x12.setWidth 32 = BitVec.ofNat 32 lrd)
    (h13 : rb.x13 = BitVec.ofNat 64 vp)
    (h14 : rb.x14.setWidth 32 = BitVec.ofNat 32 vr)
    (hJ : F32J1 onExit pl mm rb0 buf bs sign
      (if q ≤ 9 then f32Q9 q m2 mmShift vr vp vm lrd (m2 % 2 == 0)
        else ⟨vr, vp, vm, q, false, false, lrd⟩) (m2 % 2 == 0) post) :
    Reaches onExit (pl.atomAddr format32AtomId + f32J1CommonOff)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bs) post := by
  simp only [show ¬ q ≤ 9 from fun h => hge (hq9.2 h), ↓reduceIte] at hJ
  rcases hB with ⟨hsp, h0, h8, hhi⟩
  exact hJ.1 rb rfl
    ⟨hsp, h0, h8, by simp [h9], by simp [h11], h12, by simp [h13], h14, hhi⟩

/-! ## 3. `last_removed_digit` Block (`+0x22c` → `+0x280` / `+0x3f0`) -/

private theorem f32_pos_lrd {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (e2 m2 mmShift vr vp vm : Nat) (post : BitVec 64 → SepProp)
    (hB : F32S3Base rb0 rb buf sign)
    (hm1 : 1 ≤ m2) (hm2 : m2 < 2 ^ 24) (hms : mmShift ≤ 1) (he2 : e2 ≤ 102)
    (hvpl : vp < 2 ^ 32)
    (hq0 : log10Pow2 e2 ≠ 0) (hqle : log10Pow2 e2 ≤ 31)
    (hj1 : 32 ≤ f32PosI1 e2) (hfb1 : (pow5InvSplit (log10Pow2 e2 - 1)).2 + 1 < 2 ^ 64)
    (h34 : e2 < 34 ↔ log10Pow2 e2 ≤ 9)
    (h1 : rb.x1 = 1217359#64)
    (h2 : rb.x2 = BitVec.zeroExtend 64
      (BitVec.ofNat 32 (log10Pow2 e2) - BitVec.truncate 32 (BitVec.ofNat 64 e2)))
    (h9 : rb.x9 = BitVec.ofNat 64 (log10Pow2 e2))
    (h10 : rb.x10 = BitVec.ofNat 64 m2)
    (h11 : rb.x11 = BitVec.ofNat 64 vm)
    (h12 : rb.x12 = pl.atomAddr invPow5SplitAtomId)
    (h13 : rb.x13 = BitVec.ofNat 64 vp)
    (h14 : rb.x14.setWidth 32 = BitVec.ofNat 32 vr)
    (h15 : rb.x15 = BitVec.ofNat 64 (4 * m2))
    (h16 : rb.x16 = BitVec.ofNat 64 (4 * m2 + 2))
    (h17 : rb.x17 = BitVec.ofNat 64 (4 * m2 - 1 - mmShift))
    (h18 : rb.x18 = BitVec.ofNat 64 e2)
    (hJ : F32J1 onExit pl mm rb0 buf bs sign
      (let q := log10Pow2 e2
       let lrd := mulShift32 (4 * m2) ((pow5InvSplit (q - 1)).2 + 1) (f32PosI1 e2) % 10
       if q ≤ 9 then f32Q9 q m2 mmShift vr vp vm lrd (m2 % 2 == 0)
       else ⟨vr, vp, vm, q, false, false, lrd⟩) (m2 % 2 == 0) post) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x22c#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bs) post := by
  have hc2 := f32PosCert2_spec he2 hq0
  have hTlen := invPow5SplitBytes_length
  have hqm1 : BitVec.truncate 32 (BitVec.ofNat 64 (log10Pow2 e2)) - 1#32 =
      BitVec.ofNat 32 (log10Pow2 e2 - 1) := by
    rw [f32_tr_ofNat]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hq4' := f32_uxtw4 (log10Pow2 e2 - 1) (by omega)
  sep_apply (@f32_ctx_invPow5 onExit pl mm)
  norm_regs
  sym_steps to 0x238
  -- Focus 8-byte entry at `16 * (q - 1) + 8` inside `DOUBLE_POW5_INV_SPLIT`
  ptsTo_focus (pl.atomAddr invPow5SplitAtomId) (16 * (log10Pow2 e2 - 1) + 8) 8
  have haddr : rb.x12 +
      BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x9 - BitVec.truncate 32 1#64) <<< 4 + 8#64 =
      pl.atomAddr invPow5SplitAtomId + BitVec.ofNat 64 (16 * (log10Pow2 e2 - 1) + 8) := by
    rw [h12, h9, show BitVec.truncate 32 1#64 = 1#32 from rfl, hqm1, hq4', BitVec.add_assoc]
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hpt : ptsTo (pl.atomAddr invPow5SplitAtomId + BitVec.ofNat 64 (16 * (log10Pow2 e2 - 1) + 8))
      .discarded (AtomSep.Pure.readSlice invPow5SplitBytes (16 * (log10Pow2 e2 - 1) + 8) 8) =
    ptsTo (rb.x12 + BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x9 - BitVec.truncate 32 1#64) <<< 4 + 8#64)
      .discarded (Arm64.leBytes64 (BitVec.ofNat 64 (pow5InvSplit (log10Pow2 e2 - 1)).2)) := by
    rw [haddr, invPow5Split_readSlice_hi _ (by omega)]
  sep_rw [hpt]
  sym_step
  sym_steps to 0x27c
  have hsh1 : (BitVec.zeroExtend 64
      (BitVec.truncate 32 rb.x2 +
        (BitVec.truncate 32 0#64 +
          (BitVec.truncate 32 rb.x9 - BitVec.truncate 32 1#64) * BitVec.truncate 32 rb.x1) >>> 19 +
        BitVec.truncate 32 28#64)).toNat % 64 = f32PosI1 e2 - 32 := by
    rw [h2, h9, h1]
    have hx2 : BitVec.truncate 32 (BitVec.zeroExtend 64
        (BitVec.ofNat 32 (log10Pow2 e2) - BitVec.truncate 32 (BitVec.ofNat 64 e2))) =
        BitVec.ofNat 32 (log10Pow2 e2) - BitVec.truncate 32 (BitVec.ofNat 64 e2) := by
      simp [BitVec.truncate_eq_setWidth]
    rw [hx2, show BitVec.truncate 32 1#64 = 1#32 from rfl, hqm1,
      show BitVec.truncate 32 0#64 = 0#32 from rfl,
      show BitVec.truncate 32 1217359#64 = 1217359#32 from rfl,
      show BitVec.truncate 32 28#64 = 28#32 from rfl]
    exact hc2
  have hF1 := f32_succ_toNat (pow5InvSplit (log10Pow2 e2 - 1)).2 hfb1
  have hlane := f32_lane_eq (BitVec.ofNat 64 (pow5InvSplit (log10Pow2 e2 - 1)).2 + 1#64)
    ((pow5InvSplit (log10Pow2 e2 - 1)).2 + 1) (4 * m2) (f32PosI1 e2 - 32) hF1 (by omega)
  rw [Nat.sub_add_cancel hj1] at hlane
  have hL : mulShift32 (4 * m2) ((pow5InvSplit (log10Pow2 e2 - 1)).2 + 1) (f32PosI1 e2) < 2 ^ 32 := by
    unfold mulShift32; exact Nat.mod_lt _ (by decide)
  have hmsub := f32_msub10 _ hL
  sym_branch hbr34
  · -- `34 ≤ e2` → `0x3f0` (J1 common)
    have hge : ¬ e2 < 34 := by
      rw [h18, f32_tr_ofNat e2, show BitVec.truncate 32 34#64 = 34#32 from rfl] at hbr34
      simp only [BitVec.le_def, BitVec.toNat_ofNat] at hbr34
      have := of_decide_eq_true hbr34; omega
    rcases hB with ⟨hsp, h0, h8, h22, h23, h24, h25, h26, h27, h28,
      hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩
    sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x11, x12, x13, x14,
      x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      as [gsp, g0, g8, g9, g11, g12, g13, g14,
        g22, g23, g24, g25, g26, g27, g28, gv8, gv9, gv10, gv11, gv12, gv13, gv14, gv15]
    refine Reaches.mono_pre (by sep_perm)
      (f32_pos_fin_com rb0 rb1 buf bs sign e2 (log10Pow2 e2) m2 mmShift vr vp vm _ post
        ⟨by rw [gsp, hsp], by rw [g0, h0], by rw [g8, h8],
          by rw [g22, h22], by rw [g23, h23], by rw [g24, h24], by rw [g25, h25],
          by rw [g26, h26], by rw [g27, h27], by rw [g28, h28],
          by rw [gv8, hv8], by rw [gv9, hv9], by rw [gv10, hv10], by rw [gv11, hv11],
          by rw [gv12, hv12], by rw [gv13, hv13], by rw [gv14, hv14], by rw [gv15, hv15]⟩
        hge h34 (by rw [g9, h9]) (by rw [g11, h11]) ?_
        (by rw [g13, h13]) (by rw [g14, h14]) hJ)
    rw [g12, hsh1, h15, f32_pos_c3435973837, f32_mov_w32, hlane,
      show BitVec.truncate 32 10#64 = 10#32 from rfl, hmsub, f32_sw_ofNat]
  · -- `e2 < 34` → `0x280` (`f32_q9_block`)
    have hlt : e2 < 34 := by
      rw [h18, f32_tr_ofNat e2, show BitVec.truncate 32 34#64 = 34#32 from rfl] at hbr34
      simp only [BitVec.le_def, BitVec.toNat_ofNat] at hbr34
      have := of_decide_eq_false hbr34; omega
    rcases hB with ⟨hsp, h0, h8, h22, h23, h24, h25, h26, h27, h28,
      hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩
    sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17,
      x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      as [gsp, g0, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17,
        g22, g23, g24, g25, g26, g27, g28, gv8, gv9, gv10, gv11, gv12, gv13, gv14, gv15]
    refine Reaches.mono_pre (by sep_perm)
      (f32_pos_fin_q9 rb0 rb1 buf bs sign e2 (log10Pow2 e2) m2 mmShift vr vp vm _ post
        ⟨by rw [gsp, hsp], by rw [g0, h0], by rw [g8, h8],
          by rw [g22, h22], by rw [g23, h23], by rw [g24, h24], by rw [g25, h25],
          by rw [g26, h26], by rw [g27, h27], by rw [g28, h28],
          by rw [gv8, hv8], by rw [gv9, hv9], by rw [gv10, hv10], by rw [gv11, hv11],
          by rw [gv12, hv12], by rw [gv13, hv13], by rw [gv14, hv14], by rw [gv15, hv15]⟩
        hlt h34 hm1 hm2 hms hvpl (by rw [g9, h9]) (by rw [g10, h10]) (by rw [g11, h11])
        ?_ (by rw [g13, h13]) (by rw [g14, h14])
        (by rw [g15, h15]) (by rw [g16, h16]) (by rw [g17, h17]) hJ)
    rw [g12, hsh1, h15, f32_pos_c3435973837, f32_mov_w32, hlane,
      show BitVec.truncate 32 10#64 = 10#32 from rfl, hmsub, f32_sw_ofNat]

/-! ## 4. Mid Dispatch (`+0x0e8` → `lrd` or `0x110`) -/

private theorem f32_pos_mid {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (e2 m2 mmShift vr vp vm : Nat) (post : BitVec 64 → SepProp)
    (hB : F32S3Base rb0 rb buf sign)
    (hm1 : 1 ≤ m2) (hm2 : m2 < 2 ^ 24) (hms : mmShift ≤ 1) (he2 : e2 ≤ 102)
    (hvpl : vp < 2 ^ 32) (hvml : vm < 2 ^ 32)
    (hqle : log10Pow2 e2 ≤ 31)
    (h34 : e2 < 34 ↔ log10Pow2 e2 ≤ 9)
    (hlrd : log10Pow2 e2 ≠ 0 →
      32 ≤ f32PosI1 e2 ∧ f32PosI1 e2 < 64 ∧ (pow5InvSplit (log10Pow2 e2 - 1)).2 + 1 < 2 ^ 64)
    (h1 : rb.x1 = 1217359#64)
    (h2 : rb.x2 = BitVec.zeroExtend 64
      (BitVec.ofNat 32 (log10Pow2 e2) - BitVec.truncate 32 (BitVec.ofNat 64 e2)))
    (h9 : rb.x9 = BitVec.ofNat 64 (log10Pow2 e2))
    (h10 : rb.x10 = BitVec.ofNat 64 m2)
    (h11 : rb.x11 = BitVec.ofNat 64 vm)
    (h12 : rb.x12 = pl.atomAddr invPow5SplitAtomId)
    (h13 : rb.x13 = BitVec.ofNat 64 vp)
    (h14 : rb.x14.setWidth 32 = BitVec.ofNat 32 vr)
    (h15 : rb.x15 = BitVec.ofNat 64 (4 * m2))
    (h16 : rb.x16 = BitVec.ofNat 64 (4 * m2 + 2))
    (h17 : rb.x17 = BitVec.ofNat 64 (4 * m2 - 1 - mmShift))
    (h18 : rb.x18 = BitVec.ofNat 64 e2)
    (hJ : F32J1 onExit pl mm rb0 buf bs sign
      (let q := log10Pow2 e2
       let lrd := if q ≠ 0 ∧ wsub32 vp 1 / 10 ≤ vm / 10 then
           mulShift32 (4 * m2) ((pow5InvSplit (q - 1)).2 + 1) (f32PosI1 e2) % 10 else 0
       if q ≤ 9 then f32Q9 q m2 mmShift vr vp vm lrd (m2 % 2 == 0)
       else ⟨vr, vp, vm, q, false, false, lrd⟩) (m2 % 2 == 0) post) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x0e8#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bs) post := by
  have hzero110 : ∀ (rb' : MachineRegs),
      F32S3Base rb0 rb' buf sign →
      rb'.x9 = BitVec.ofNat 64 (log10Pow2 e2) →
      rb'.x10 = BitVec.ofNat 64 m2 →
      rb'.x11 = BitVec.ofNat 64 vm →
      rb'.x13 = BitVec.ofNat 64 vp →
      rb'.x14.setWidth 32 = BitVec.ofNat 32 vr →
      rb'.x15 = BitVec.ofNat 64 (4 * m2) →
      rb'.x16 = BitVec.ofNat 64 (4 * m2 + 2) →
      rb'.x17 = BitVec.ofNat 64 (4 * m2 - 1 - mmShift) →
      rb'.x18 = BitVec.ofNat 64 e2 →
      ¬ (log10Pow2 e2 ≠ 0 ∧ wsub32 vp 1 / 10 ≤ vm / 10) →
      Reaches onExit (pl.atomAddr format32AtomId + 0x110#64)
        (Format32Ctx onExit pl mm ∗ regsOwn rb' ∗ f32Frame rb0 ∗ ptsTo buf .full bs) post := by
    intro rb' hB' h9' h10' h11' h13' h14' h15' h16' h17' h18' hno
    have hJ0 := hJ
    simp only [hno, ↓reduceIte] at hJ0
    norm_regs
    sym_steps to 0x118
    sym_branch hbr34
    · have hlt : e2 < 34 := by
        rw [h18', f32_tr_ofNat, show BitVec.truncate 32 34#64 = 34#32 from rfl] at hbr34
        simp only [BitVec.lt_def, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show e2 < 2 ^ 32 by omega)] at hbr34
        have := of_decide_eq_true hbr34; omega
      exact f32_pos_fin_q9 rb0 _ buf bs sign e2 (log10Pow2 e2) m2 mmShift vr vp vm 0 post
        hB' hlt h34 hm1 hm2 hms hvpl h9' h10' h11' (by rfl) h13' h14' h15' h16' h17' hJ0
    · have hge : ¬ e2 < 34 := by
        rw [h18', f32_tr_ofNat, show BitVec.truncate 32 34#64 = 34#32 from rfl] at hbr34
        simp only [BitVec.lt_def, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show e2 < 2 ^ 32 by omega)] at hbr34
        have := of_decide_eq_false hbr34; omega
      sym_steps to 0x3f0
      exact f32_pos_fin_com rb0 _ buf bs sign e2 (log10Pow2 e2) m2 mmShift vr vp vm 0 post
        hB' hge h34 h9' h11' (by rfl) h13' h14' hJ0
  norm_regs
  sym_branch hbrq0
  · -- `q = 0` → `0x110`
    have hq0 : log10Pow2 e2 = 0 := by
      rw [h9, f32_tr_ofNat] at hbrq0
      have := congrArg BitVec.toNat (beq_iff_eq.mp hbrq0)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show log10Pow2 e2 < 2 ^ 32 by omega)] at this
      omega
    exact hzero110 rb hB h9 h10 h11 h13 h14 h15 h16 h17 h18 (by simp [hq0])
  · -- `q ≠ 0` → `0x0ec..0x10c`
    have hq0 : log10Pow2 e2 ≠ 0 := by
      rw [h9, f32_tr_ofNat] at hbrq0
      intro h; rw [h] at hbrq0; revert hbrq0; decide
    obtain ⟨hj1, _, hfb1⟩ := hlrd hq0
    have hws : wsub32 vp 1 < 2 ^ 32 := by unfold wsub32; omega
    have hd1 : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 vp) - 1#32) *
        3435973837#64) >>> 35 = BitVec.ofNat 64 (wsub32 vp 1 / 10) := by
      have := f32_umull_div10 (wsub32 vp 1) hws
      rw [f32_tr_ofNat] at this
      rw [f32_tr_ofNat, f32_wsub1, this]
    have hd2 := f32_umull_div10 vm hvml
    sym_steps to 0x10c
    sym_branch hbrle
    · -- `wsub32 vp 1 / 10 ≤ vm / 10` → `0x22c` (`f32_pos_lrd`)
      have hle : wsub32 vp 1 / 10 ≤ vm / 10 := by
        have h34c : BitVec.zeroExtend 64 (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 52429#64) &&& 18446744069414649855#64 |||
              3435921408#64)) = 3435973837#64 := f32_pos_c3435973837
        rw [h13, h11, show BitVec.truncate 32 1#64 = 1#32 from rfl, h34c, hd1, hd2,
          f32_tr_ofNat, f32_tr_ofNat] at hbrle
        simp only [BitVec.le_def, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show wsub32 vp 1 / 10 < 2 ^ 32 by omega),
          Nat.mod_eq_of_lt (show vm / 10 < 2 ^ 32 by omega)] at hbrle
        exact of_decide_eq_true hbrle
      simp only [ne_eq, hq0, not_false_eq_true, hle, and_self, ↓reduceIte] at hJ
      rcases hB with ⟨hsp, h0, h8, h22, h23, h24, h25, h26, h27, h28,
        hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩
      sym_generalize_regs rb1 keeping [sp, x0, x1, x2, x8, x9, x10, x11, x12, x13, x14, x15, x16,
        x17, x18, x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
        as [gsp, g0, g1, g2, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18,
          g22, g23, g24, g25, g26, g27, g28, gv8, gv9, gv10, gv11, gv12, gv13, gv14, gv15]
      exact f32_pos_lrd rb0 rb1 buf bs sign e2 m2 mmShift vr vp vm post
        ⟨by rw [gsp, hsp], by rw [g0, h0], by rw [g8, h8],
          by rw [g22, h22], by rw [g23, h23], by rw [g24, h24], by rw [g25, h25],
          by rw [g26, h26], by rw [g27, h27], by rw [g28, h28],
          by rw [gv8, hv8], by rw [gv9, hv9], by rw [gv10, hv10], by rw [gv11, hv11],
          by rw [gv12, hv12], by rw [gv13, hv13], by rw [gv14, hv14], by rw [gv15, hv15]⟩
        hm1 hm2 hms he2 hvpl hq0 hqle hj1 hfb1 h34
        (by rw [g1, h1]) (by rw [g2, h2]) (by rw [g9, h9]) (by rw [g10, h10]) (by rw [g11, h11])
        (by rw [g12, h12]) (by rw [g13, h13]) (by rw [g14, h14]) (by rw [g15, h15])
        (by rw [g16, h16]) (by rw [g17, h17]) (by rw [g18, h18]) hJ
    · -- `¬ wsub32 vp 1 / 10 ≤ vm / 10` → `0x110`
      have hnle : ¬ wsub32 vp 1 / 10 ≤ vm / 10 := by
        have h34c : BitVec.zeroExtend 64 (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 52429#64) &&& 18446744069414649855#64 |||
              3435921408#64)) = 3435973837#64 := f32_pos_c3435973837
        rw [h13, h11, show BitVec.truncate 32 1#64 = 1#32 from rfl, h34c, hd1, hd2,
          f32_tr_ofNat, f32_tr_ofNat] at hbrle
        simp only [BitVec.le_def, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show wsub32 vp 1 / 10 < 2 ^ 32 by omega),
          Nat.mod_eq_of_lt (show vm / 10 < 2 ^ 32 by omega)] at hbrle
        exact of_decide_eq_false hbrle
      rcases hB with ⟨hsp, h0, h8, h22, h23, h24, h25, h26, h27, h28,
        hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩
      sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x10, x11, x13, x14, x15, x16, x17, x18,
        x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
        as [gsp, g0, g8, g9, g10, g11, g13, g14, g15, g16, g17, g18,
          g22, g23, g24, g25, g26, g27, g28, gv8, gv9, gv10, gv11, gv12, gv13, gv14, gv15]
      exact hzero110 rb1
        ⟨by rw [gsp, hsp], by rw [g0, h0], by rw [g8, h8],
          by rw [g22, h22], by rw [g23, h23], by rw [g24, h24], by rw [g25, h25],
          by rw [g26, h26], by rw [g27, h27], by rw [g28, h28],
          by rw [gv8, hv8], by rw [gv9, hv9], by rw [gv10, hv10], by rw [gv11, hv11],
          by rw [gv12, hv12], by rw [gv13, hv13], by rw [gv14, hv14], by rw [gv15, hv15]⟩
        (by rw [g9, h9]) (by rw [g10, h10]) (by rw [g11, h11]) (by rw [g13, h13])
        (by rw [g14, h14]) (by rw [g15, h15]) (by rw [g16, h16]) (by rw [g17, h17])
        (by rw [g18, h18]) (by simp [hnle])

/-! ## 5. Positive-Exponent Step 3 Block (`+0x068` → J1) -/

/-- The `e2 ≥ 0` branch of Step 3 (`format32 + 0x068` → J1). -/
theorem f32_pos_block {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (e2 m2 mmShift : Nat) (post : BitVec 64 → SepProp)
    (hB : F32S3Base rb0 rb buf sign)
    (hm1 : 1 ≤ m2) (hm2 : m2 < 2 ^ 24) (hms : mmShift ≤ 1) (he2 : e2 ≤ 102)
    (h18 : rb.x18 = BitVec.ofNat 64 e2)
    (h10 : rb.x10 = BitVec.ofNat 64 m2)
    (h15 : rb.x15 = BitVec.ofNat 64 (4 * m2))
    (h16 : rb.x16 = BitVec.ofNat 64 (4 * m2 + 2))
    (h17 : rb.x17 = BitVec.ofNat 64 (4 * m2 - 1 - mmShift))
    (hJ : F32J1 onExit pl mm rb0 buf bs sign
      (f2dStep3Pos e2 m2 mmShift (m2 % 2 == 0)) (m2 % 2 == 0) post) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x068#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bs) post := by
  have hc := f32PosCert_spec he2
  simp only at hc
  obtain ⟨hqle, hi1, hi2, hfb, hq, hsh, h34, hlrd⟩ := hc
  have hTlen := invPow5SplitBytes_length
  have hq4 := f32_uxtw4 (log10Pow2 e2) (by omega)
  rw [f32_pos_model] at hJ
  simp only at hJ
  sep_apply (@f32_ctx_invPow5 onExit pl mm)
  norm_regs
  sym_steps to 0x094
  -- Focus 8-byte entry at `16 * q + 8` inside `DOUBLE_POW5_INV_SPLIT`
  ptsTo_focus (pl.atomAddr invPow5SplitAtomId) (16 * log10Pow2 e2 + 8) 8
  have hq_expr : BitVec.truncate 32
      (BitVec.zeroExtend 64
        (BitVec.truncate 32 0#64 +
          BitVec.truncate 32 rb.x18 *
            BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.truncate 32 13377#64) &&& 18446744069414649855#64 |||
                65536#64)) >>> 18) = BitVec.ofNat 32 (log10Pow2 e2) := by
    rw [h18, f32_pos_c78913, show BitVec.truncate 32 0#64 = 0#32 from rfl]
    exact hq
  have haddr : pl.atomAddr invPow5SplitAtomId +
      BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64
          (BitVec.truncate 32 0#64 +
            BitVec.truncate 32 rb.x18 *
              BitVec.truncate 32
                (BitVec.zeroExtend 64 (BitVec.truncate 32 13377#64) &&& 18446744069414649855#64 |||
                  65536#64)) >>> 18)) <<< 4 + 8#64 =
      pl.atomAddr invPow5SplitAtomId + BitVec.ofNat 64 (16 * log10Pow2 e2 + 8) := by
    rw [hq_expr, hq4, BitVec.add_assoc]
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hpt : ptsTo (pl.atomAddr invPow5SplitAtomId + BitVec.ofNat 64 (16 * log10Pow2 e2 + 8))
      .discarded (AtomSep.Pure.readSlice invPow5SplitBytes (16 * log10Pow2 e2 + 8) 8) =
    ptsTo (pl.atomAddr invPow5SplitAtomId +
      BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64
          (BitVec.truncate 32 0#64 +
            BitVec.truncate 32 rb.x18 *
              BitVec.truncate 32
                (BitVec.zeroExtend 64 (BitVec.truncate 32 13377#64) &&& 18446744069414649855#64 |||
                  65536#64)) >>> 18)) <<< 4 + 8#64)
      .discarded (Arm64.leBytes64 (BitVec.ofNat 64 (pow5InvSplit (log10Pow2 e2)).2)) := by
    rw [haddr, invPow5Split_readSlice_hi _ (by omega)]
  sep_rw [hpt]
  sym_step
  sym_steps to 0x0e8
  -- Evaluate shift amount `x13` and the three `mul_shift_32` lanes (`x13=vp`, `x11=vm`, `x14=vr`)
  have hF := f32_succ_toNat (pow5InvSplit (log10Pow2 e2)).2 hfb
  have hsh_eq : (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64
          (BitVec.truncate 32
            (BitVec.zeroExtend 64
              (BitVec.truncate 32 0#64 +
                BitVec.truncate 32 rb.x18 *
                  BitVec.truncate 32
                    (BitVec.zeroExtend 64 (BitVec.truncate 32 13377#64) &&&
                        18446744069414649855#64 |||
                      65536#64)) >>> 18) -
            BitVec.truncate 32 rb.x18 +
          (BitVec.truncate 32 0#64 +
            BitVec.truncate 32
              (BitVec.zeroExtend 64
                (BitVec.truncate 32 0#64 +
                  BitVec.truncate 32 rb.x18 *
                    BitVec.truncate 32
                      (BitVec.zeroExtend 64 (BitVec.truncate 32 13377#64) &&&
                          18446744069414649855#64 |||
                        65536#64)) >>> 18) *
              BitVec.truncate 32
                (BitVec.zeroExtend 64 (BitVec.truncate 32 37711#64) &&&
                    18446744069414649855#64 |||
                  1179648#64)) >>> 19 +
          BitVec.truncate 32 61#64) &&& 270582939711#64)) ^^^ 137438953504#64))).toNat % 64 =
      f32PosI e2 - 32 := by
    rw [hq_expr, h18, f32_pos_c1217359_32, show BitVec.truncate 32 0#64 = 0#32 from rfl,
      show BitVec.truncate 32 61#64 = 61#32 from rfl, f32_and3f_64, hsh]
    simp only [BitVec.toNat_ofNat]
    omega
  have hvp_lane := f32_lane_eq64 (BitVec.ofNat 64 (pow5InvSplit (log10Pow2 e2)).2 + 1#64)
    ((pow5InvSplit (log10Pow2 e2)).2 + 1) (4 * m2 + 2) (f32PosI e2 - 32) hF (by omega)
  have hvm_lane := f32_lane_eq64 (BitVec.ofNat 64 (pow5InvSplit (log10Pow2 e2)).2 + 1#64)
    ((pow5InvSplit (log10Pow2 e2)).2 + 1) (4 * m2 - 1 - mmShift) (f32PosI e2 - 32) hF (by omega)
  have hvr_lane := f32_lane_eq (BitVec.ofNat 64 (pow5InvSplit (log10Pow2 e2)).2 + 1#64)
    ((pow5InvSplit (log10Pow2 e2)).2 + 1) (4 * m2) (f32PosI e2 - 32) hF (by omega)
  rw [Nat.sub_add_cancel hi1] at hvp_lane hvm_lane hvr_lane
  rcases hB with ⟨hsp, h0, h8, h22, h23, h24, h25, h26, h27, h28,
    hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩
  sym_generalize_regs rb1 keeping [sp, x0, x1, x2, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17,
    x18, x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
    as [gsp, g0, g1, g2, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18,
      g22, g23, g24, g25, g26, g27, g28, gv8, gv9, gv10, gv11, gv12, gv13, gv14, gv15]
  refine Reaches.mono_pre (by sep_perm)
    (f32_pos_mid rb0 rb1 buf bs sign e2 m2 mmShift
      (mulShift32 (4 * m2) ((pow5InvSplit (log10Pow2 e2)).2 + 1) (f32PosI e2))
      (mulShift32 (4 * m2 + 2) ((pow5InvSplit (log10Pow2 e2)).2 + 1) (f32PosI e2))
      (mulShift32 (4 * m2 - 1 - mmShift) ((pow5InvSplit (log10Pow2 e2)).2 + 1) (f32PosI e2))
      post
      ⟨by rw [gsp, hsp], by rw [g0, h0], by rw [g8, h8],
        by rw [g22, h22], by rw [g23, h23], by rw [g24, h24], by rw [g25, h25],
        by rw [g26, h26], by rw [g27, h27], by rw [g28, h28],
        by rw [gv8, hv8], by rw [gv9, hv9], by rw [gv10, hv10], by rw [gv11, hv11],
        by rw [gv12, hv12], by rw [gv13, hv13], by rw [gv14, hv14], by rw [gv15, hv15]⟩
      hm1 hm2 hms he2 (by unfold mulShift32; exact Nat.mod_lt _ (by decide))
      (by unfold mulShift32; exact Nat.mod_lt _ (by decide)) hqle h34 hlrd
      (by rw [g1]; exact f32_pos_c1217359_64)
      (by rw [g2, hq_expr, h18])
      (by rw [g9, hq_expr]; exact f32_ze_q _ (by omega))
      (by rw [g10, h10])
      (by rw [g11, f32_mov_w64, hsh_eq, h17]; exact hvm_lane)
      (by rw [g12])
      (by rw [g13, f32_mov_w64, hsh_eq, h16]; exact hvp_lane)
      (by rw [g14, hsh_eq, h15]; simpa [BitVec.truncate_eq_setWidth] using hvr_lane)
      (by rw [g15, h15]) (by rw [g16, h16]) (by rw [g17, h17]) (by rw [g18, h18]) hJ)

end CaseStudies.Ryu.Proofs.V2
