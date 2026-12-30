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
import CaseStudies.Ryu.Proofs.V2.Format32.Step3NegTail
import CaseStudies.Ryu.Proofs.Shared.Format32.Step3Arith
import CaseStudies.Ryu.Proofs.Shared.RoTables

/-!
# `ryu::pretty::format32` Step 3, `e2 < 0` (`CaseStudies.Ryu.Proofs.Format32.Step3Neg`)

- **Role:** `Role::Proof` (untrusted).
- **Coverage:** Negative-exponent Step 3 branch (`+0x160..+0x204`, `+0x2c8..+0x31c`):
  table lookup in `DOUBLE_POW5_SPLIT`, three `mul_pow5_div_pow2` lanes, `(vp - 1) / 10 ≤ vm / 10`
  test, `last_removed_digit` computation, and dispatch to `Step3NegTail` (`+0x204` / `+0x31c`).
-/

public section

set_option autoImplicit false

namespace CaseStudies.Ryu.Proofs.V2
open CaseStudies.Ryu

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Pure Helpers & `.rodata` Context Extraction -/

private theorem f32neg_step3_eq (me2 m2 mmShift : Nat) :
    f2dStep3Neg me2 m2 mmShift (m2 % 2 == 0) =
      f32NegTail (log10Pow5 me2)
        (mulPow5DivPow2 (4 * m2) (me2 - log10Pow5 me2)
          (log10Pow5 me2 + 61 - pow5bits (me2 - log10Pow5 me2)))
        (mulPow5DivPow2 (4 * m2 + 2) (me2 - log10Pow5 me2)
          (log10Pow5 me2 + 61 - pow5bits (me2 - log10Pow5 me2)))
        (mulPow5DivPow2 (4 * m2 - 1 - mmShift) (me2 - log10Pow5 me2)
          (log10Pow5 me2 + 61 - pow5bits (me2 - log10Pow5 me2)))
        ((log10Pow5 me2 : Int) - (me2 : Int))
        (if log10Pow5 me2 ≠ 0 ∧
            wsub32 (mulPow5DivPow2 (4 * m2 + 2) (me2 - log10Pow5 me2)
              (log10Pow5 me2 + 61 - pow5bits (me2 - log10Pow5 me2))) 1 / 10 ≤
            mulPow5DivPow2 (4 * m2 - 1 - mmShift) (me2 - log10Pow5 me2)
              (log10Pow5 me2 + 61 - pow5bits (me2 - log10Pow5 me2)) / 10 then
          mulPow5DivPow2 (4 * m2) (me2 - log10Pow5 me2 + 1)
            (log10Pow5 me2 + 60 - pow5bits (me2 - log10Pow5 me2 + 1)) % 10 else 0)
        (4 * m2) mmShift (m2 % 2 == 0) := rfl

private theorem f32neg_idx (k : Nat) (hk : k < 2 ^ 28) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 k) <<< 4 = BitVec.ofNat 64 (16 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

private theorem f32neg_c4294234373 :
    BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 53509#64) &&& 18446744069414649855#64 |||
        4294180864#64) = 4294234373#32 := by decide

private theorem f32neg_c32337073 :
    BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 27825#64) &&& 18446744069414649855#64 |||
        32309248#64) = 32337073#32 := by decide

private theorem f32neg_c1217359 :
    BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 37711#64) &&& 18446744069414649855#64 |||
        1179648#64) = 1217359#32 := by decide

private theorem f32neg_c3435973837 :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 52429#64) &&& 18446744069414649855#64 |||
        3435921408#64)) = 3435973837#64 := by decide

private theorem f32neg_and3f_64 (x : BitVec 32) :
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

private theorem f32neg_mov_w64 (x : BitVec 64) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 x))) =
      BitVec.zeroExtend 64 (BitVec.truncate 32 x) := by
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
  omega

private theorem f32neg_mov_w32 (x : BitVec 64) :
    BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 x)) = BitVec.truncate 32 x := by
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
  omega

private theorem f32_ctx_pow5 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")} :
    Format32Ctx onExit pl mm ⊢
      Format32Ctx onExit pl mm ∗
      ptsTo (pl.atomAddr pow5SplitAtomId) .discarded pow5SplitBytes := by
  have h1 : Format32Ctx onExit pl mm ⊢
      Format32Ctx onExit pl mm ∗ RODataAtomLoaded pow5SplitAtom pl := by
    unfold Format32Ctx; sep_perm
  exact Entails.trans h1 (sepConj_mono (Entails.refl _) (ro_pow5_split_loaded pl))

/-! ## 2. `last_removed_digit` Block (`+0x2c8` → `+0x31c`) -/

private theorem f32_neg_lrd {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (m2 mmShift q w2 k vr vp vm : Nat) (e10 : Int)
    (post : BitVec 64 → SepProp)
    (hB : F32S3Base rb0 rb buf sign) (hmm : mmShift ≤ 1)
    (hm1 : 1 ≤ m2) (hm2 : m2 < 2 ^ 24) (hw2 : w2 < 2 ^ 32) (hq : w2 / 2 ^ 20 = q)
    (hk : k < 326) (hk1 : 1#32 - BitVec.ofInt 32 e10 = BitVec.ofNat 32 k)
    (hsh1 : (BitVec.zeroExtend 64 (BitVec.ofNat 32 q -
        (0#32 + BitVec.ofNat 32 k * 1217359#32) >>> 19 + 27#32)).toNat % 64 =
      q + 60 - pow5bits k - 32)
    (hj : 32 ≤ q + 60 - pow5bits k) (hlt : (pow5Split k).2 < 2 ^ 64)
    (h1 : rb.x1.setWidth 32 = BitVec.ofNat 32 q)
    (h2 : rb.x2.setWidth 32 = BitVec.ofNat 32 w2)
    (h9 : rb.x9.setWidth 32 = BitVec.ofInt 32 e10)
    (h10 : rb.x10 = BitVec.ofNat 64 m2)
    (h11 : rb.x11.setWidth 32 = BitVec.ofNat 32 vm)
    (h12 : rb.x12 = pl.atomAddr pow5SplitAtomId)
    (h13 : rb.x13.setWidth 32 = BitVec.ofNat 32 vp)
    (h14 : rb.x14 = BitVec.ofNat 64 mmShift)
    (h15 : rb.x15 = BitVec.ofNat 64 (4 * m2))
    (h17 : rb.x17.setWidth 32 = BitVec.ofNat 32 vr)
    (hJ : F32J1 onExit pl mm rb0 buf bs sign
      (f32NegTail q vr vp vm e10
        (mulPow5DivPow2 (4 * m2) k (q + 60 - pow5bits k) % 10)
        (4 * m2) mmShift (m2 % 2 == 0)) (m2 % 2 == 0) post) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x2c8#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bs) post := by
  have hTlen := pow5SplitBytes_length
  have hidx := f32neg_idx k (by omega)
  sep_apply (@f32_ctx_pow5 onExit pl mm)
  norm_regs
  sym_steps to 0x2e0
  ptsTo_focus (pl.atomAddr pow5SplitAtomId) (16 * k + 8) 8
  have hk_expr : BitVec.truncate 32 1#64 - BitVec.truncate 32 rb.x9 = BitVec.ofNat 32 k := by
    rw [show BitVec.truncate 32 rb.x9 = BitVec.ofInt 32 e10 from h9,
      show BitVec.truncate 32 1#64 = 1#32 from rfl]
    exact hk1
  have haddr : rb.x12 +
      BitVec.zeroExtend 64 (BitVec.truncate 32 1#64 - BitVec.truncate 32 rb.x9) <<< 4 + 8#64 =
      pl.atomAddr pow5SplitAtomId + BitVec.ofNat 64 (16 * k + 8) := by
    rw [h12, hk_expr, hidx, BitVec.add_assoc]
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hpt : ptsTo (pl.atomAddr pow5SplitAtomId + BitVec.ofNat 64 (16 * k + 8))
      .discarded (AtomSep.Pure.readSlice pow5SplitBytes (16 * k + 8) 8) =
    ptsTo (rb.x12 + BitVec.zeroExtend 64 (BitVec.truncate 32 1#64 - BitVec.truncate 32 rb.x9) <<< 4 + 8#64)
      .discarded (Arm64.leBytes64 (BitVec.ofNat 64 (pow5Split k).2)) := by
    rw [haddr, pow5Split_readSlice_hi _ hk]
  sep_rw [hpt]
  sym_step
  sym_steps to 0x31c
  -- Evaluate `x12` = `mulPow5DivPow2 (4 * m2) k (q + 60 - pow5bits k) % 10`
  have hsh_eq : (BitVec.zeroExtend 64
      (BitVec.truncate 32 rb.x1 -
        (BitVec.truncate 32 0#64 +
          (BitVec.truncate 32 1#64 - BitVec.truncate 32 rb.x9) *
          BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 37711#64) &&&
              18446744069414649855#64 ||| 1179648#64)) >>> 19 +
        BitVec.truncate 32 27#64)).toNat % 64 = q + 60 - pow5bits k - 32 := by
    rw [show BitVec.truncate 32 rb.x1 = BitVec.ofNat 32 q from h1, hk_expr, f32neg_c1217359,
      show BitVec.truncate 32 0#64 = 0#32 from rfl, show BitVec.truncate 32 27#64 = 27#32 from rfl]
    exact hsh1
  have hFn : (BitVec.ofNat 64 (pow5Split k).2).toNat = (pow5Split k).2 := by
    simp [Nat.mod_eq_of_lt hlt]
  have hlane := f32_lane_eq (BitVec.ofNat 64 (pow5Split k).2) (pow5Split k).2 (4 * m2)
    (q + 60 - pow5bits k - 32) hFn (by omega)
  rw [Nat.sub_add_cancel hj] at hlane
  have hLlt : mulShift32 (4 * m2) (pow5Split k).2 (q + 60 - pow5bits k) < 2 ^ 32 := by
    unfold mulShift32; exact Nat.mod_lt _ (by decide)
  have hmsub := f32_msub10 _ hLlt
  rcases hB with ⟨hsp, h0, h8, h22, h23, h24, h25, h26, h27, h28,
    hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩
  sym_generalize_regs rb1 keeping [sp, x0, x1, x2, x8, x9, x10, x11, x12, x13, x14, x15, x17,
    x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
    as [gsp, g0, g1, g2, g8, g9, g10, g11, g12, g13, g14, g15, g17,
      g22, g23, g24, g25, g26, g27, g28, gv8, gv9, gv10, gv11, gv12, gv13, gv14, gv15]
  refine Reaches.mono_pre (by sep_perm)
    (f32_neg_cmp rb0 rb1 buf bs sign m2 mmShift q w2 vr vp vm
      (mulPow5DivPow2 (4 * m2) k (q + 60 - pow5bits k) % 10) e10 post
      ⟨by rw [gsp, hsp], by rw [g0, h0], by rw [g8, h8],
        by rw [g22, h22], by rw [g23, h23], by rw [g24, h24], by rw [g25, h25],
        by rw [g26, h26], by rw [g27, h27], by rw [g28, h28],
        by rw [gv8, hv8], by rw [gv9, hv9], by rw [gv10, hv10], by rw [gv11, hv11],
        by rw [gv12, hv12], by rw [gv13, hv13], by rw [gv14, hv14], by rw [gv15, hv15]⟩
      hmm hm2 hw2 hq.symm (by rw [g1, h1]) (by rw [g2, h2]) (by rw [g9, h9]) (by rw [g10, h10])
      (by rw [g11, h11]) ?_ (by rw [g13, h13]) (by rw [g14, h14]) (by rw [g15, h15, f32_sw_ofNat])
      (by rw [g17, h17]) hJ)
  rw [g12, hsh_eq, h15, f32neg_c3435973837, f32neg_mov_w32, hlane]
  rw [show BitVec.truncate 32 10#64 = 10#32 from rfl, hmsub, f32_sw_ofNat]
  rfl

/-! ## 3. Mid Test (`+0x1dc` → `lrd` or `0x204`) -/

private theorem f32_neg_mid {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (m2 mmShift q w2 k vr vp vm : Nat) (e10 : Int)
    (post : BitVec 64 → SepProp)
    (hB : F32S3Base rb0 rb buf sign) (hmm : mmShift ≤ 1)
    (hm1 : 1 ≤ m2) (hm2 : m2 < 2 ^ 24) (hw2 : w2 < 2 ^ 32) (hq : w2 / 2 ^ 20 = q)
    (hvm : vm < 2 ^ 32) (hk : k < 326)
    (hk1 : 1#32 - BitVec.ofInt 32 e10 = BitVec.ofNat 32 k)
    (hsh : q ≠ 0 → (BitVec.zeroExtend 64 (BitVec.ofNat 32 q -
        (0#32 + BitVec.ofNat 32 k * 1217359#32) >>> 19 + 27#32)).toNat % 64 =
      q + 60 - pow5bits k - 32 ∧ 32 ≤ q + 60 - pow5bits k ∧ (pow5Split k).2 < 2 ^ 64)
    (h1 : rb.x1.setWidth 32 = BitVec.ofNat 32 q)
    (h2 : rb.x2.setWidth 32 = BitVec.ofNat 32 w2)
    (h9 : rb.x9.setWidth 32 = BitVec.ofInt 32 e10)
    (h10 : rb.x10 = BitVec.ofNat 64 m2)
    (h11 : rb.x11 = BitVec.ofNat 64 vm)
    (h12 : rb.x12 = pl.atomAddr pow5SplitAtomId)
    (h13 : rb.x13.setWidth 32 = BitVec.ofNat 32 vp)
    (h14 : rb.x14 = BitVec.ofNat 64 mmShift)
    (h15 : rb.x15 = BitVec.ofNat 64 (4 * m2))
    (h17 : rb.x17.setWidth 32 = BitVec.ofNat 32 vr)
    (hJ : F32J1 onExit pl mm rb0 buf bs sign
      (f32NegTail q vr vp vm e10
        (if q ≠ 0 ∧ wsub32 vp 1 / 10 ≤ vm / 10 then
          mulPow5DivPow2 (4 * m2) k (q + 60 - pow5bits k) % 10 else 0)
        (4 * m2) mmShift (m2 % 2 == 0)) (m2 % 2 == 0) post) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x1dc#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bs) post := by
  norm_regs
  sym_branch hbrq0
  · -- `q = 0` → `0x204` (`f32_neg_cmp0`)
    have hq0 : q = 0 := by
      rw [show BitVec.truncate 32 rb.x1 = BitVec.ofNat 32 q from h1] at hbrq0
      have := congrArg BitVec.toNat (beq_iff_eq.mp hbrq0)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show q < 2 ^ 32 by omega)] at this
      omega
    simp only [hq0, ne_eq, not_true_eq_false, false_and, ↓reduceIte] at hJ
    exact f32_neg_cmp0 rb0 rb buf bs sign m2 mmShift q w2 vr vp vm e10 post
      hB hmm hm2 hw2 hq.symm h1 h2 h9 h10 (by rw [h11, f32_sw_ofNat]) h13 h14
      (by rw [h15, f32_sw_ofNat]) h17 (hq0 ▸ hJ)
  · -- `q ≠ 0` → `0x1e0..0x200`
    have hq0 : q ≠ 0 := by
      rw [show BitVec.truncate 32 rb.x1 = BitVec.ofNat 32 q from h1] at hbrq0
      intro h; rw [h] at hbrq0; revert hbrq0; decide
    obtain ⟨hsh1, hj, hlt⟩ := hsh hq0
    have hws : wsub32 vp 1 < 2 ^ 32 := by unfold wsub32; omega
    have hd1 : (BitVec.zeroExtend 64 (BitVec.ofNat 32 vp - 1#32) * 3435973837#64) >>> 35 =
        BitVec.ofNat 64 (wsub32 vp 1 / 10) := by
      have := f32_umull_div10 (wsub32 vp 1) hws
      rw [f32_tr_ofNat] at this
      rw [f32_wsub1, this]
    have hd2 := f32_umull_div10 vm hvm
    sym_steps to 0x200
    sym_branch hbrle
    · -- `wsub32 vp 1 / 10 ≤ vm / 10` → `0x2c8` (`f32_neg_lrd`)
      have hle : wsub32 vp 1 / 10 ≤ vm / 10 := by
        rw [show BitVec.truncate 32 rb.x13 = BitVec.ofNat 32 vp from h13, h11,
          show BitVec.truncate 32 1#64 = 1#32 from rfl, f32neg_c3435973837, hd1, hd2,
          f32_tr_ofNat, f32_tr_ofNat] at hbrle
        simp only [BitVec.le_def, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show wsub32 vp 1 / 10 < 2 ^ 32 by omega),
          Nat.mod_eq_of_lt (show vm / 10 < 2 ^ 32 by omega)] at hbrle
        exact of_decide_eq_true hbrle
      simp only [ne_eq, hq0, not_false_eq_true, hle, and_self, ↓reduceIte] at hJ
      rcases hB with ⟨hsp, h0, h8, h22, h23, h24, h25, h26, h27, h28,
        hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩
      sym_generalize_regs rb1 keeping [sp, x0, x1, x2, x8, x9, x10, x11, x12, x13, x14, x15, x17,
        x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
        as [gsp, g0, g1, g2, g8, g9, g10, g11, g12, g13, g14, g15, g17,
          g22, g23, g24, g25, g26, g27, g28, gv8, gv9, gv10, gv11, gv12, gv13, gv14, gv15]
      exact f32_neg_lrd rb0 rb1 buf bs sign m2 mmShift q w2 k vr vp vm e10 post
        ⟨by rw [gsp, hsp], by rw [g0, h0], by rw [g8, h8],
          by rw [g22, h22], by rw [g23, h23], by rw [g24, h24], by rw [g25, h25],
          by rw [g26, h26], by rw [g27, h27], by rw [g28, h28],
          by rw [gv8, hv8], by rw [gv9, hv9], by rw [gv10, hv10], by rw [gv11, hv11],
          by rw [gv12, hv12], by rw [gv13, hv13], by rw [gv14, hv14], by rw [gv15, hv15]⟩
        hmm hm1 hm2 hw2 hq hk hk1 hsh1 hj hlt
        (by rw [g1, h1]) (by rw [g2, h2]) (by rw [g9, h9]) (by rw [g10, h10])
        (by rw [g11, h11, f32_sw_ofNat]) (by rw [g12, h12]) (by rw [g13, h13])
        (by rw [g14, h14]) (by rw [g15, h15]) (by rw [g17, h17]) hJ
    · -- `¬ wsub32 vp 1 / 10 ≤ vm / 10` → `0x204` (`f32_neg_cmp0`)
      have hnle : ¬ wsub32 vp 1 / 10 ≤ vm / 10 := by
        rw [show BitVec.truncate 32 rb.x13 = BitVec.ofNat 32 vp from h13, h11,
          show BitVec.truncate 32 1#64 = 1#32 from rfl, f32neg_c3435973837, hd1, hd2,
          f32_tr_ofNat, f32_tr_ofNat] at hbrle
        simp only [BitVec.le_def, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show wsub32 vp 1 / 10 < 2 ^ 32 by omega),
          Nat.mod_eq_of_lt (show vm / 10 < 2 ^ 32 by omega)] at hbrle
        exact of_decide_eq_false hbrle
      simp only [hnle, and_false, ↓reduceIte] at hJ
      rcases hB with ⟨hsp, h0, h8, h22, h23, h24, h25, h26, h27, h28,
        hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩
      sym_generalize_regs rb1 keeping [sp, x0, x1, x2, x8, x9, x10, x11, x13, x14, x15, x17,
        x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
        as [gsp, g0, g1, g2, g8, g9, g10, g11, g13, g14, g15, g17,
          g22, g23, g24, g25, g26, g27, g28, gv8, gv9, gv10, gv11, gv12, gv13, gv14, gv15]
      exact f32_neg_cmp0 rb0 rb1 buf bs sign m2 mmShift q w2 vr vp vm e10 post
        ⟨by rw [gsp, hsp], by rw [g0, h0], by rw [g8, h8],
          by rw [g22, h22], by rw [g23, h23], by rw [g24, h24], by rw [g25, h25],
          by rw [g26, h26], by rw [g27, h27], by rw [g28, h28],
          by rw [gv8, hv8], by rw [gv9, hv9], by rw [gv10, hv10], by rw [gv11, hv11],
          by rw [gv12, hv12], by rw [gv13, hv13], by rw [gv14, hv14], by rw [gv15, hv15]⟩
        hmm hm2 hw2 hq.symm (by rw [g1, h1]) (by rw [g2, h2]) (by rw [g9, h9]) (by rw [g10, h10])
        (by rw [g11, h11, f32_sw_ofNat]) (by rw [g13, h13]) (by rw [g14, h14])
        (by rw [g15, h15, f32_sw_ofNat]) (by rw [g17, h17]) hJ

/-! ## 4. Negative-Exponent Step 3 Block (`+0x160` → J1) -/

/-- The `e2 < 0` branch of Step 3 (`format32 + 0x160` → J1). -/
theorem f32_step3_neg {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (me2 m2 mmShift : Nat) (post : BitVec 64 → SepProp)
    (hB : F32S3Base rb0 rb buf sign)
    (h18 : rb.x18 = BitVec.ofNat 64 (2 ^ 32 - me2))
    (h10 : rb.x10 = BitVec.ofNat 64 m2)
    (h15 : rb.x15 = BitVec.ofNat 64 (4 * m2))
    (h16 : rb.x16 = BitVec.ofNat 64 (4 * m2 + 2))
    (h17 : rb.x17 = BitVec.ofNat 64 (4 * m2 - 1 - mmShift))
    (h14 : rb.x14 = BitVec.ofNat 64 mmShift)
    (hme2 : 1 ≤ me2 ∧ me2 ≤ 151) (hm1 : 1 ≤ m2) (hm2 : m2 < 2 ^ 24) (hmm : mmShift ≤ 1)
    (hJ : F32J1 onExit pl mm rb0 buf bs sign
      (f2dStep3Neg me2 m2 mmShift (m2 % 2 == 0)) (m2 % 2 == 0) post) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x160#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bs) post := by
  obtain ⟨hA, hB', hE, hI, hil, hj, hsh, hlt, hk1, hsh1⟩ := f32NegCert_spec hme2.1 hme2.2
  rw [f32neg_step3_eq] at hJ
  have hTlen := pow5SplitBytes_length
  have hw : me2 * 732923 < 2 ^ 32 := by omega
  sep_apply (@f32_ctx_pow5 onExit pl mm)
  norm_regs
  sym_steps to 0x190
  ptsTo_focus (pl.atomAddr pow5SplitAtomId) (16 * (me2 - log10Pow5 me2) + 8) 8
  have hw2_expr : BitVec.truncate 32 0#64 +
      BitVec.truncate 32 rb.x18 *
        BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 53509#64) &&& 18446744069414649855#64 |||
            4294180864#64) = BitVec.ofNat 32 (me2 * 732923) := by
    rw [h18, f32neg_c4294234373, show BitVec.truncate 32 0#64 = 0#32 from rfl]
    exact hA
  have hq_expr : BitVec.truncate 32
      (BitVec.zeroExtend 64
        (BitVec.truncate 32 0#64 +
          BitVec.truncate 32 rb.x18 *
            BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.truncate 32 53509#64) &&& 18446744069414649855#64 |||
                4294180864#64)) >>> 20) = BitVec.ofNat 32 (log10Pow5 me2) := by
    rw [hw2_expr]; exact hB'
  have he_expr : BitVec.truncate 32
      (BitVec.zeroExtend 64
        (BitVec.truncate 32 0#64 +
          BitVec.truncate 32 rb.x18 *
            BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.truncate 32 53509#64) &&& 18446744069414649855#64 |||
                4294180864#64)) >>> 20) + BitVec.truncate 32 rb.x18 =
      BitVec.ofInt 32 ((log10Pow5 me2 : Int) - (me2 : Int)) := by
    rw [hq_expr, h18]; exact hE
  have haddr : pl.atomAddr pow5SplitAtomId +
      BitVec.zeroExtend 64
        (BitVec.truncate 32 0#64 -
          (BitVec.truncate 32
            (BitVec.zeroExtend 64
              (BitVec.truncate 32 0#64 +
                BitVec.truncate 32 rb.x18 *
                  BitVec.truncate 32
                    (BitVec.zeroExtend 64 (BitVec.truncate 32 53509#64) &&&
                      18446744069414649855#64 ||| 4294180864#64)) >>> 20) +
           BitVec.truncate 32 rb.x18)) <<< 4 + 8#64 =
      pl.atomAddr pow5SplitAtomId + BitVec.ofNat 64 (16 * (me2 - log10Pow5 me2) + 8) := by
    rw [he_expr, show BitVec.truncate 32 0#64 = 0#32 from rfl, hI, BitVec.add_assoc]
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hpt : ptsTo (pl.atomAddr pow5SplitAtomId + BitVec.ofNat 64 (16 * (me2 - log10Pow5 me2) + 8))
      .discarded (AtomSep.Pure.readSlice pow5SplitBytes (16 * (me2 - log10Pow5 me2) + 8) 8) =
    ptsTo (pl.atomAddr pow5SplitAtomId +
      BitVec.zeroExtend 64
        (BitVec.truncate 32 0#64 -
          (BitVec.truncate 32
            (BitVec.zeroExtend 64
              (BitVec.truncate 32 0#64 +
                BitVec.truncate 32 rb.x18 *
                  BitVec.truncate 32
                    (BitVec.zeroExtend 64 (BitVec.truncate 32 53509#64) &&&
                      18446744069414649855#64 ||| 4294180864#64)) >>> 20) +
           BitVec.truncate 32 rb.x18)) <<< 4 + 8#64)
      .discarded (Arm64.leBytes64 (BitVec.ofNat 64 (pow5Split (me2 - log10Pow5 me2)).2)) := by
    rw [haddr, pow5Split_readSlice_hi _ (by omega)]
  sep_rw [hpt]
  sym_step
  sym_steps to 0x1dc
  have hsh_eq : (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64
          (BitVec.truncate 32
            (BitVec.zeroExtend 64
              (BitVec.truncate 32 0#64 +
                BitVec.truncate 32 rb.x18 *
                  BitVec.truncate 32
                    (BitVec.zeroExtend 64 (BitVec.truncate 32 53509#64) &&&
                      18446744069414649855#64 ||| 4294180864#64)) >>> 20) -
            (BitVec.truncate 32 0#64 +
              (BitVec.truncate 32
                (BitVec.zeroExtend 64
                  (BitVec.truncate 32 0#64 +
                    BitVec.truncate 32 rb.x18 *
                      BitVec.truncate 32
                        (BitVec.zeroExtend 64 (BitVec.truncate 32 53509#64) &&&
                          18446744069414649855#64 ||| 4294180864#64)) >>> 20) +
                BitVec.truncate 32 rb.x18) *
              BitVec.truncate 32
                (BitVec.zeroExtend 64 (BitVec.truncate 32 27825#64) &&&
                  18446744069414649855#64 ||| 32309248#64)) >>> 19 +
            BitVec.truncate 32 60#64) &&& 270582939711#64)) ^^^ 137438953504#64))).toNat % 64 =
      log10Pow5 me2 + 61 - pow5bits (me2 - log10Pow5 me2) - 32 := by
    rw [he_expr, hq_expr, f32neg_c32337073, show BitVec.truncate 32 0#64 = 0#32 from rfl,
      show BitVec.truncate 32 60#64 = 60#32 from rfl, f32neg_and3f_64]
    exact hsh
  have hFn : (BitVec.ofNat 64 (pow5Split (me2 - log10Pow5 me2)).2).toNat =
      (pow5Split (me2 - log10Pow5 me2)).2 := by simp [Nat.mod_eq_of_lt hlt]
  have hvm := f32_lane_eq64 (BitVec.ofNat 64 (pow5Split (me2 - log10Pow5 me2)).2)
    (pow5Split (me2 - log10Pow5 me2)).2 (4 * m2 - 1 - mmShift)
    (log10Pow5 me2 + 61 - pow5bits (me2 - log10Pow5 me2) - 32) hFn (by omega)
  have hvp := f32_lane_eq (BitVec.ofNat 64 (pow5Split (me2 - log10Pow5 me2)).2)
    (pow5Split (me2 - log10Pow5 me2)).2 (4 * m2 + 2)
    (log10Pow5 me2 + 61 - pow5bits (me2 - log10Pow5 me2) - 32) hFn (by omega)
  have hvr := f32_lane_eq (BitVec.ofNat 64 (pow5Split (me2 - log10Pow5 me2)).2)
    (pow5Split (me2 - log10Pow5 me2)).2 (4 * m2)
    (log10Pow5 me2 + 61 - pow5bits (me2 - log10Pow5 me2) - 32) hFn (by omega)
  rw [Nat.sub_add_cancel hj] at hvm hvp hvr
  rcases hB with ⟨hsp, h0, h8, h22, h23, h24, h25, h26, h27, h28,
    hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩
  sym_generalize_regs rb1 keeping [sp, x0, x1, x2, x8, x9, x10, x11, x12, x13, x14, x15, x17,
    x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
    as [gsp, g0, g1, g2, g8, g9, g10, g11, g12, g13, g14, g15, g17,
      g22, g23, g24, g25, g26, g27, g28, gv8, gv9, gv10, gv11, gv12, gv13, gv14, gv15]
  refine Reaches.mono_pre (by sep_perm)
    (f32_neg_mid rb0 rb1 buf bs sign m2 mmShift (log10Pow5 me2) (me2 * 732923)
      (me2 - log10Pow5 me2 + 1)
      (mulPow5DivPow2 (4 * m2) (me2 - log10Pow5 me2)
        (log10Pow5 me2 + 61 - pow5bits (me2 - log10Pow5 me2)))
      (mulPow5DivPow2 (4 * m2 + 2) (me2 - log10Pow5 me2)
        (log10Pow5 me2 + 61 - pow5bits (me2 - log10Pow5 me2)))
      (mulPow5DivPow2 (4 * m2 - 1 - mmShift) (me2 - log10Pow5 me2)
        (log10Pow5 me2 + 61 - pow5bits (me2 - log10Pow5 me2)))
      ((log10Pow5 me2 : Int) - (me2 : Int)) post
      ⟨by rw [gsp, hsp], by rw [g0, h0], by rw [g8, h8],
        by rw [g22, h22], by rw [g23, h23], by rw [g24, h24], by rw [g25, h25],
        by rw [g26, h26], by rw [g27, h27], by rw [g28, h28],
        by rw [gv8, hv8], by rw [gv9, hv9], by rw [gv10, hv10], by rw [gv11, hv11],
        by rw [gv12, hv12], by rw [gv13, hv13], by rw [gv14, hv14], by rw [gv15, hv15]⟩
      hmm hm1 hm2 hw rfl (by unfold mulPow5DivPow2 mulShift32; exact Nat.mod_lt _ (by decide))
      (by omega) hk1 hsh1
      (by rw [g1, hq_expr]; simp)
      (by rw [g2, hw2_expr]; simp)
      (by rw [g9, he_expr]; simp)
      (by rw [g10, h10])
      (by rw [g11, f32neg_mov_w64, hsh_eq, h17]; exact hvm)
      (by rw [g12])
      (by rw [g13, hsh_eq, h16]; simpa [BitVec.truncate_eq_setWidth, mulPow5DivPow2] using hvp)
      (by rw [g14, h14]) (by rw [g15, h15])
      (by rw [g17, hsh_eq, h15]; simpa [BitVec.truncate_eq_setWidth, mulPow5DivPow2] using hvr) hJ)

end CaseStudies.Ryu.Proofs.V2
