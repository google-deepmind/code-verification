/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Pure.F128
public import VerifiedLibraries.Musl.Proofs.F128.Atoms
public import VerifiedLibraries.Musl.Proofs.AtomTemplate
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.V5
import ProofLib.Arm64.Object.PlacementTransport
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Generated.F128FixtfsiV4
import VerifiedLibraries.Musl.Generated.F128FixunstfsiV4
import VerifiedLibraries.Musl.Generated.F128FloatsitfV4
import VerifiedLibraries.Musl.Generated.F128FloatunsitfV4

/-!
# ProofLib V5 IEEE-754 `binary128` ↔ 32-bit Integer Conversions (`VerifiedLibraries.Musl.Proofs.F128.ConvInt`)

Canonical ProofLib V5 (Tier 0 `MidProg`) proofs for stock Zig 0.17.1 `compiler_rt` `binary128`
32-bit integer conversion routines (`stackNeed = 32`), backed by out-of-source generated `NoTpidr`
V4/V5 certificates (`Generated/F128{Fixtfsi,Fixunstfsi,Floatsitf,Floatunsitf}V4`):
1. `__fixtfsi` (`42` insns, `0` relocs): `fixtfsiSpec`, `fixtfsi_{codeAtom,atom,codeAtom_sym,sym}_ok`
2. `__fixunstfsi` (`37` insns, `0` relocs): `fixunstfsiSpec`, `fixunstfsi_{codeAtom,atom,codeAtom_sym,sym}_ok`
3. `__floatsitf` (`32` insns, `1` `.rodata` atom `cst16ZeroCanonAtom`): `floatsitfSpec`, `floatsitf_{codeAtom,atom,codeAtom_sym,sym}_ok`
4. `__floatunsitf` (`28` insns, `1` `.rodata` atom `cst16ZeroCanonAtom`): `floatunsitfSpec`, `floatunsitf_{codeAtom,atom,codeAtom_sym,sym}_ok`
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.F128

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.F128FixtfsiV4
open VerifiedLibraries.Musl.Generated.F128FixunstfsiV4
open VerifiedLibraries.Musl.Generated.F128FloatsitfV4
open VerifiedLibraries.Musl.Generated.F128FloatunsitfV4

/-! ## 1. Template & Bitvector Helpers -/

private theorem matches_fixtfsiAtomOf (id : AtomId) :
    matchesNoRelocAtom fixtfsiCanonAtom (fixtfsiAtomOf id) = true := by
  simp [matchesNoRelocAtom, fixtfsiAtomOf, fixtfsiCanonAtom]

private theorem matches_fixunstfsiAtomOf (id : AtomId) :
    matchesNoRelocAtom fixunstfsiCanonAtom (fixunstfsiAtomOf id) = true := by
  simp [matchesNoRelocAtom, fixunstfsiAtomOf, fixunstfsiCanonAtom]

private theorem v128_eq_hi_append_lo (x : BitVec 128) :
    x = x.extractLsb' 64 64 ++ x.extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_append]
  by_cases h64 : i < 64
  · simp [h64]
  · have hlt : i - 64 < 64 := by omega
    have hadd : 64 + (i - 64) = i := by omega
    simp [h64, hlt, hadd]

private theorem ptsTo_leBytes128_eq (a : BitVec 64) (dq : Dfrac) (hi lo : BitVec 64) :
    ptsTo a dq (AsmCore.leBytes128 (hi ++ lo)) =
      ptsTo a dq (AsmCore.leBytes64 lo) ∗ ptsTo (a + 8#64) dq (AsmCore.leBytes64 hi) := by
  rw [ProofLib.Core.V5.leBytes128_append64]
  have hlen : (AsmCore.leBytes64 lo ++ AsmCore.leBytes64 hi).length = 16 := by simp
  have h := ptsTo_split_at (L := AtomSep.IPM.instIpmLogicAtomSep)
    (addr := a) (dq := dq) (bs := AsmCore.leBytes64 lo ++ AsmCore.leBytes64 hi) (n := 8)
    (by omega) (by omega)
  simpa [List.take_left' (ProofLib.Core.V5.leBytes64_len lo),
    List.drop_left' (ProofLib.Core.V5.leBytes64_len lo)] using h

private theorem ptsTo_encodeLE_w128_split (a : BitVec 64) (dq : Dfrac) (v : BitVec 128) :
    ptsTo a dq (Val.encodeLE .w128 (.v128 v)) =
      ptsTo a dq (AsmCore.leBytes64 (v.extractLsb' 0 64)) ∗
        ptsTo (a + 8#64) dq (AsmCore.leBytes64 (v.extractLsb' 64 64)) := by
  rw [show Val.encodeLE .w128 (.v128 v) = AsmCore.leBytes128 v from rfl]
  rw [← ptsTo_leBytes128_eq, ← v128_eq_hi_append_lo]

private theorem hi_toNat_eq (v : BitVec 128) :
    (v.extractLsb' 64 64).toNat = v.toNat / 2 ^ 64 := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hv := v.isLt
  exact Nat.mod_eq_of_lt (by omega)

private theorem lo_toNat_eq (v : BitVec 128) :
    (v.extractLsb' 0 64).toNat = v.toNat % 2 ^ 64 := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

private theorem f128Sign_iff_hi (v : BitVec 128) :
    f128Sign v = decide ((v.extractLsb' 64 64).toNat ≥ 2 ^ 63) := by
  simp only [f128Sign, hi_toNat_eq]
  have hv := v.isLt
  by_cases h : v.toNat ≥ 2 ^ 127 <;> simp [h] <;> omega

private theorem f128Exp_toNat_eq (v : BitVec 128) :
    (f128Exp v).toNat = ((v.extractLsb' 64 64 >>> 48) &&& 32767#64).toNat := by
  have hv := v.isLt
  have h1 : (v.extractLsb' 64 64 >>> 48).toNat = v.toNat / 2 ^ 112 := by
    rw [BitVec.toNat_ushiftRight, hi_toNat_eq, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  have h2 : (((v.extractLsb' 64 64 >>> 48) &&& 32767#64)).toNat = (v.toNat / 2 ^ 112) % 2 ^ 15 := by
    rw [BitVec.toNat_and, h1]
    have h32767 : (32767#64).toNat = 2 ^ 15 - 1 := by decide
    rw [h32767, Nat.and_two_pow_sub_one_eq_mod]
  rw [h2, f128Exp, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

private theorem exp32_toNat_eq (v : BitVec 128) :
    (BitVec.truncate 32 (v.extractLsb' 64 64 >>> 48 &&& 32767#64)).toNat = (f128Exp v).toNat := by
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, ← f128Exp_toNat_eq]
  have hexp := (f128Exp v).isLt
  exact Nat.mod_eq_of_lt (by omega)

private theorem f128Mant_toNat_eq (v : BitVec 128) :
    (f128Mant v).toNat = ((v.extractLsb' 64 64).toNat % 2 ^ 48) * 2 ^ 64 + (v.extractLsb' 0 64).toNat := by
  rw [f128Mant, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hi_toNat_eq, lo_toNat_eq]
  have hv := v.isLt
  omega

private theorem bvInsertBits_hi48_toNat (hi : BitVec 64) :
    (bvInsertBits 0 48 281474976710656#64 hi).toNat = 2 ^ 48 + hi.toNat % 2 ^ 48 := by
  have hmod : hi.toNat % 2 ^ 48 < 2 ^ 48 := Nat.mod_lt _ (by decide)
  have hlt : 2 ^ 48 + hi.toNat % 2 ^ 48 < 2 ^ 64 := by omega
  have heq : bvInsertBits 0 48 281474976710656#64 hi =
      BitVec.ofNat 64 (2 ^ 48 + hi.toNat % 2 ^ 48) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi64
    rw [bvInsertBits_getLsbD 0 48 _ _ hi64, BitVec.getLsbD_ofNat]
    by_cases h48 : i < 48
    · have hdiv : (2 ^ 48 + hi.toNat % 2 ^ 48) / 2 ^ i = 2 ^ (48 - i) + (hi.toNat % 2 ^ 48) / 2 ^ i := by
        have hpow : 2 ^ 48 = 2 ^ i * 2 ^ (48 - i) := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hpow, Nat.mul_add_div (Nat.pow_pos (by decide))]
      have heven : 2 ^ (48 - i) % 2 = 0 := by
        have h2 : 2 ^ (48 - i) = 2 ^ (48 - i - 1) * 2 := by
          rw [← Nat.pow_succ]; congr 1; omega
        rw [h2]; omega
      have htb := Nat.testBit_mod_two_pow hi.toNat 48 i
      simp only [h48, decide_true, Bool.true_and] at htb
      have htb_add : (2 ^ 48 + hi.toNat % 2 ^ 48).testBit i = (hi.toNat % 2 ^ 48).testBit i := by
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, Nat.one_and_eq_mod_two]
        rw [Nat.add_mod, heven, Nat.zero_add, Nat.mod_mod]
      simp only [Nat.zero_le, h48, and_self, ↓reduceIte, Nat.sub_zero, BitVec.getLsbD]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, htb_add, htb]
    · have hdiv : (2 ^ 48 + hi.toNat % 2 ^ 48) / 2 ^ i = if i = 48 then 1 else 0 := by
        by_cases he : i = 48
        · subst he; simp only [↓reduceIte]
          have hpos : 0 < 2 ^ 48 := by decide
          have h1 : 2 ^ 48 + hi.toNat % 2 ^ 48 = 1 * 2 ^ 48 + hi.toNat % 2 ^ 48 := by omega
          rw [h1, Nat.mul_comm 1, Nat.mul_add_div hpos, Nat.div_eq_of_lt hmod, Nat.add_zero]
        · have hge49 : 49 ≤ i := by omega
          have hpow : 2 ^ 49 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge49
          have hlti : 2 ^ 48 + hi.toNat % 2 ^ 48 < 2 ^ i := by omega
          simp only [he, ↓reduceIte]
          exact Nat.div_eq_of_lt hlti
      simp only [Nat.zero_le, h48, and_false, ↓reduceIte, hi64, decide_true, Bool.true_and]
      rw [show (281474976710656 : Nat) = 2 ^ 48 by decide, Nat.testBit_two_pow,
        BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      by_cases he : i = 48
      · subst he; simp only [↓reduceIte]; decide
      · have hne48 : ¬(48 = i) := fun h => he h.symm
        simp only [he, hne48, decide_false, ↓reduceIte]; decide
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem sshiftRight63_trunc32_xor (hi : BitVec 64) :
    BitVec.truncate 32 (hi.sshiftRight 63) ^^^ 2147483647#32 =
      if hi.toNat ≥ 2 ^ 63 then 0x80000000#32 else 0x7fffffff#32 := by
  have hmsb : hi.msb = decide (hi.toNat ≥ 2 ^ 63) := by
    rw [BitVec.msb_eq_decide]
  have hsr : hi.sshiftRight 63 = if hi.msb then BitVec.allOnes 64 else 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi64
    rw [BitVec.getLsbD_sshiftRight]
    have hnot64 : ¬(64 ≤ i) := by omega
    by_cases hm : hi.msb
    · simp only [hm, ↓reduceIte, BitVec.getLsbD_allOnes, hi64, decide_true, hnot64, decide_false,
        Bool.not_false, Bool.true_and]
      by_cases hi0 : i = 0
      · subst hi0; simp [BitVec.msb_eq_getLsbD_last] at hm; simp [hm]
      · have hnot : ¬(63 + i < 64) := by omega
        simp [hnot]
    · simp only [hm, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_zero, hnot64, decide_false,
        Bool.not_false, Bool.true_and]
      by_cases hi0 : i = 0
      · subst hi0; simp [BitVec.msb_eq_getLsbD_last] at hm; simp [hm]
      · have hnot : ¬(63 + i < 64) := by omega
        simp [hnot]
  rw [hsr, hmsb]
  by_cases h : hi.toNat ≥ 2 ^ 63 <;> simp [h] <;> decide

private theorem cmn_one_gt_iff_nonneg (hi : BitVec 64) :
    (hi + 1#64 != 0#64 && !(hi + 1#64).slt 0#64 != evalOvfPred .addS .w64 hi 1#64) =
      decide (hi.toNat < 2 ^ 63) := by
  have hlt := hi.isLt
  have h1_toInt : (1#64 : BitVec 64).toInt = 1 := by decide
  have h0_toInt : (0#64 : BitVec 64).toInt = 0 := by decide
  have hhi_toInt : hi.toInt = if hi.toNat < 2 ^ 63 then (hi.toNat : Int) else (hi.toNat : Int) - 2 ^ 64 := by
    rw [BitVec.toInt_eq_toNat_cond]
    by_cases h : hi.toNat < 2 ^ 63
    · have h2 : 2 * hi.toNat < 2 ^ 64 := by omega
      simp [h, h2]
    · have h2 : ¬(2 * hi.toNat < 2 ^ 64) := by omega
      simp [h, h2]
  have hsum_toNat : (hi + 1#64).toNat = (hi.toNat + 1) % 2 ^ 64 := by
    rw [BitVec.toNat_add, show (1#64).toNat = 1 by decide]
  have hsum_toInt : (hi + 1#64).toInt =
      if (hi + 1#64).toNat < 2 ^ 63 then ((hi + 1#64).toNat : Int)
      else ((hi + 1#64).toNat : Int) - 2 ^ 64 := by
    rw [BitVec.toInt_eq_toNat_cond]
    by_cases h : (hi + 1#64).toNat < 2 ^ 63
    · have h2 : 2 * (hi + 1#64).toNat < 2 ^ 64 := by omega
      simp only [h, h2, ↓reduceIte]
    · have h2 : ¬(2 * (hi + 1#64).toNat < 2 ^ 64) := by omega
      simp only [h, h2, ↓reduceIte]
      rfl
  have hovf : evalOvfPred .addS .w64 hi 1#64 = decide (hi.toNat = 2 ^ 63 - 1) := by
    unfold evalOvfPred
    dsimp only [W.bits]
    rw [hhi_toInt, h1_toInt]
    by_cases h : hi.toNat = 2 ^ 63 - 1
    · rw [h]
      simp only [show (2 ^ 63 - 1 : Nat) < 2 ^ 63 by decide, ↓reduceIte, decide_true,
        decide_eq_true_eq]
      omega
    · simp only [h, decide_false, decide_eq_false_iff_not]
      split <;> omega
  have hslt : (hi + 1#64).slt 0#64 = decide ((hi + 1#64).toNat ≥ 2 ^ 63) := by
    rw [BitVec.slt, h0_toInt, hsum_toInt]
    by_cases h : (hi + 1#64).toNat ≥ 2 ^ 63
    · have hnot : ¬((hi + 1#64).toNat < 2 ^ 63) := by omega
      simp only [h, hnot, ↓reduceIte, decide_true, decide_eq_true_eq]
      have := (hi + 1#64).isLt; omega
    · have hlt2 : (hi + 1#64).toNat < 2 ^ 63 := by omega
      simp only [h, hlt2, ↓reduceIte, decide_false, decide_eq_false_iff_not]
      omega
  have hne : (hi + 1#64 != 0#64) = decide (hi.toNat ≠ 2 ^ 64 - 1) := by
    by_cases h : hi.toNat = 2 ^ 64 - 1
    · have hz : hi + 1#64 = 0#64 := BitVec.eq_of_toNat_eq (by rw [hsum_toNat, h]; decide)
      simp [h, hz]
    · have hnz : hi + 1#64 ≠ 0#64 := by
        intro hz; have := congrArg BitVec.toNat hz; rw [hsum_toNat] at this
        have : (0#64).toNat = 0 := rfl; omega
      simp [h, hnz]
  rw [hovf, hslt, hne, hsum_toNat]
  by_cases h1 : hi.toNat < 2 ^ 63 - 1
  · have : (hi.toNat + 1) % 2 ^ 64 = hi.toNat + 1 := Nat.mod_eq_of_lt (by omega)
    rw [this]
    have ha : hi.toNat ≠ 2 ^ 64 - 1 := by omega
    have hb : ¬(hi.toNat + 1 ≥ 2 ^ 63) := by omega
    have hc : ¬(hi.toNat = 2 ^ 63 - 1) := by omega
    have hd : hi.toNat < 2 ^ 63 := by omega
    simp [ha, hb, hc, hd]
  · by_cases h2 : hi.toNat = 2 ^ 63 - 1
    · simp [h2]
    · by_cases h3 : hi.toNat = 2 ^ 64 - 1
      · simp [h3]
      · have : (hi.toNat + 1) % 2 ^ 64 = hi.toNat + 1 := Nat.mod_eq_of_lt (by omega)
        rw [this]
        have ha : hi.toNat ≠ 2 ^ 64 - 1 := h3
        have hb : hi.toNat + 1 ≥ 2 ^ 63 := by omega
        have hc : ¬(hi.toNat = 2 ^ 63 - 1) := h2
        have hd : ¬(hi.toNat < 2 ^ 63) := by omega
        simp [ha, hb, hc, hd]

private theorem fixtfsi_range_cond (e : BitVec 32) (hlo : 16383 ≤ e.toNat) (hhi : e.toNat < 32768) :
    (evalOvfPred .addU .w32 (e + 4294950882#32) 32#32 && (e + 4294950914#32 != 0#32)) =
      decide (e.toNat < 16414) := by
  have hc1 : (4294950882#32).toNat = 4294950882 := rfl
  have hc2 : (4294950914#32).toNat = 4294950914 := rfl
  have hc3 : (32#32).toNat = 32 := rfl
  have hovf : evalOvfPred .addU .w32 (e + 4294950882#32) 32#32 = decide (e.toNat < 16414) := by
    unfold evalOvfPred
    dsimp only [W.bits]
    rw [BitVec.toNat_add, hc1, hc3]
    by_cases h : e.toNat < 16414
    · simp only [h, decide_true, decide_eq_true_eq]; omega
    · simp only [h, decide_false, decide_eq_false_iff_not]; omega
  have hne : (e + 4294950914#32 != 0#32) = true := by
    rw [bne_iff_ne, ne_eq]
    intro hz
    have := congrArg BitVec.toNat hz
    rw [BitVec.toNat_add, hc2] at this
    have h0 : (0#32).toNat = 0 := rfl
    omega
  rw [hovf, hne, Bool.and_true]

private theorem fixunstfsi_range_cond (e : BitVec 32) (hlo : 16383 ≤ e.toNat) (hhi : e.toNat < 32768) :
    evalOvfPred .addU .w32 (e + 4294950881#32) 32#32 = decide (e.toNat < 16415) := by
  have hc1 : (4294950881#32).toNat = 4294950881 := rfl
  have hc3 : (32#32).toNat = 32 := rfl
  unfold evalOvfPred
  dsimp only [W.bits]
  rw [BitVec.toNat_add, hc1, hc3]
  by_cases h : e.toNat < 16415
  · simp only [h, decide_true, decide_eq_true_eq]; omega
  · simp only [h, decide_false, decide_eq_false_iff_not]; omega

private theorem fix_shift_bit6_and_val (v0 : BitVec 128)
    (hlo : 16383 ≤ (f128Exp v0).toNat) (hhi : (f128Exp v0).toNat < 16415) :
    let hi := v0.extractLsb' 64 64
    let sh := BitVec.zeroExtend 64 (111#32 - BitVec.truncate 32 (hi >>> 48) &&& 127#32)
    (sh &&& 64#64 != 0#64) = true ∧
    (bvInsertBits 0 48 281474976710656#64 hi >>> (sh.toNat % 64)) =
      (BitVec.ofNat 32 ((2 ^ 112 + (f128Mant v0).toNat) /
        2 ^ (112 - ((f128Exp v0).toNat - 16383)))).zeroExtend 64 := by
  intro hi sh
  have hv := v0.isLt
  have hexp_eq : (f128Exp v0).toNat = (hi >>> 48).toNat % 2 ^ 15 := by
    rw [f128Exp_toNat_eq, BitVec.toNat_and]
    have : (32767#64).toNat = 2 ^ 15 - 1 := by decide
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
  have hhi48_lt : (hi >>> 48).toNat < 2 ^ 16 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := hi.isLt; omega
  have hsh_toNat : sh.toNat = 112 - ((f128Exp v0).toNat - 16383) := by
    simp only [sh, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and,
      BitVec.toNat_sub, BitVec.toNat_ofNat]
    have h127 : (127 : Nat) = 2 ^ 7 - 1 := by decide
    have hmod : ((2 ^ 32 - (hi >>> 48).toNat % 2 ^ 32 + 111) % 2 ^ 32 &&& 127) =
        ((2 ^ 32 - (hi >>> 48).toNat % 2 ^ 32 + 111) % 2 ^ 32) % 128 := by
      rw [h127, Nat.and_two_pow_sub_one_eq_mod]
    rw [hmod]
    have : ((2 ^ 32 - (hi >>> 48).toNat % 2 ^ 32 + 111) % 2 ^ 32) % 128 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt this]
    omega
  have hbit6 : (sh &&& 64#64 != 0#64) = true := by
    rw [bne_iff_ne, ne_eq]
    intro h0
    have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    have htb := Nat.testBit_and sh.toNat 64 6
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two] at htb
    have h64a : ((64 : Nat) / 2 ^ 6 % 2 != 0) = true := by decide
    have hsh6 : (sh.toNat / 2 ^ 6 % 2 != 0) = true := by
      have : sh.toNat / 2 ^ 6 % 2 = 1 := by omega
      simp [this]
    have hzero : ((sh.toNat &&& 64) / 2 ^ 6 % 2 != 0) = false := by
      have : sh.toNat &&& 64 = 0 := by omega
      rw [this]; decide
    rw [h64a, hsh6, hzero] at htb
    exact Bool.false_ne_true htb
  refine ⟨hbit6, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bvInsertBits_hi48_toNat, hsh_toNat]
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hd : 112 - ((f128Exp v0).toNat - 16383) = 64 + (48 - ((f128Exp v0).toNat - 16383)) := by omega
  have hmod64 : (112 - ((f128Exp v0).toNat - 16383)) % 64 = 48 - ((f128Exp v0).toNat - 16383) := by omega
  rw [hmod64, hd, Nat.pow_add, ← Nat.div_div_eq_div_mul]
  rw [f128Mant_toNat_eq]
  have hlo_lt : (v0.extractLsb' 0 64).toNat < 2 ^ 64 := (v0.extractLsb' 0 64).isLt
  have hdiv64 : (2 ^ 112 + (hi.toNat % 2 ^ 48 * 2 ^ 64 + (v0.extractLsb' 0 64).toNat)) / 2 ^ 64 =
      2 ^ 48 + hi.toNat % 2 ^ 48 := by
    have h2 : 2 ^ 112 + (hi.toNat % 2 ^ 48 * 2 ^ 64 + (v0.extractLsb' 0 64).toNat) =
        (2 ^ 48 + hi.toNat % 2 ^ 48) * 2 ^ 64 + (v0.extractLsb' 0 64).toNat := by
      have : (2 : Nat) ^ 112 = 2 ^ 48 * 2 ^ 64 := by rw [← Nat.pow_add]
      rw [this, Nat.add_mul]
      omega
    rw [h2, Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hlo_lt, Nat.add_zero]
  rw [hdiv64]
  have hbound : (2 ^ 48 + hi.toNat % 2 ^ 48) / 2 ^ (48 - ((f128Exp v0).toNat - 16383)) < 2 ^ 32 := by
    have hmod_lt : hi.toNat % 2 ^ 48 < 2 ^ 48 := Nat.mod_lt _ (by decide)
    have hpow_ge : 2 ^ 17 ≤ 2 ^ (48 - ((f128Exp v0).toNat - 16383)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hnum : 2 ^ 48 + hi.toNat % 2 ^ 48 < 2 ^ 49 := by omega
    have hq : (2 ^ 48 + hi.toNat % 2 ^ 48) / 2 ^ (48 - ((f128Exp v0).toNat - 16383)) ≤
        (2 ^ 48 + hi.toNat % 2 ^ 48) / 2 ^ 17 :=
      Nat.div_le_div_left hpow_ge (by decide)
    omega
  rw [Nat.mod_eq_of_lt hbound, Nat.mod_eq_of_lt (Nat.lt_trans hbound (by decide))]

/-! ## 2. `__fixtfsi` (`42` insns, `stackNeed = 32`, `0` relocs) -/

public section

/-- `compiler_rt` `__fixtfsi(x)` contract: saturating truncation from `binary128` (`q0`) to
    signed 32-bit integer, zero-extended into `x0`. -/
@[expose] def fixtfsiSpec : AbiSpec where
  stackNeed := 32
  pre := fun _ => emp
  post := fun rb rb' =>
    ⌜rb'.x0 = (f128ToInt32 rb.simd.v0).zeroExtend 64⌝

#derive_abi_frames fixtfsiSpec

end

private def fixtfsiV4Spec : V4CallSpec SepProp where
  cc := 0
  pre := fun args => ⌜∃ v0 : BitVec 128, args = [.v128 v0]⌝
  post := fun args rets =>
    match args with
    | [.v128 v0] => ⌜rets = [.int .w64 ((f128ToInt32 v0).zeroExtend 64)]⌝
    | _ => ⌜False⌝

private theorem fixtfsi_wp (onExit : ProcessOutcome → Prop) (symAddr : SymId → BitVec 64) :
    let ext : Arm64EnvCtx := Arm64EnvCtx.empty symAddr fixtfsi_ccTable
    let P : MidProg := MidProg.add MidProg.empty 0 { fn := fixtfsi_l2, cc := 0 }
    ∀ args, fixtfsiV4Spec.pre args ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o)
        0 0 args (fixtfsiV4Spec.post args) := by
  intro ext P args
  simp only [fixtfsiV4Spec]
  refine pure_elim fun ⟨v0, hArgs⟩ => ?_
  subst hArgs
  prog_inline
  intro ab _
  prog_alloca_split (ab 0) into [16]
  prog_steps
  rw [ptsTo_encodeLE_w128_split]
  prog_steps
  prog_branch
  · rename_i hge
    have hge_nat : 16383 ≤ (f128Exp v0).toNat := by
      rw [← exp32_toNat_eq v0]
      simp only [BitVec.ule, decide_eq_true_eq] at hge
      exact hge
    have hlt_exp : (f128Exp v0).toNat < 32768 := (f128Exp v0).isLt
    prog_steps
    split
    · rename_i hrange
      have hlt16414 : (f128Exp v0).toNat < 16414 := by
        have hr := fixtfsi_range_cond
          (BitVec.truncate 32 (v0.extractLsb' 64 64 >>> 48 &&& 32767#64))
          (by rw [exp32_toNat_eq]; exact hge_nat) (by rw [exp32_toNat_eq]; exact hlt_exp)
        rw [hr, exp32_toNat_eq] at hrange
        simpa using hrange
      prog_enter; prog_pure_n 10; prog_steps; prog_reclaim
      refine pure_intro ?_
      refine congrArg (fun x => [Val.int .w64 x]) ?_
      have ⟨hbit6, hval⟩ := fix_shift_bit6_and_val v0 hge_nat (by omega)
      simp only [hbit6, ↓reduceIte, hval, ProofLib.Core.V5.trunc32_zext64, cmn_one_gt_iff_nonneg,
        f128ToInt32, f128Sign_iff_hi]
      have hnotlt : ¬((f128Exp v0).toNat < 16383) := by omega
      have hnotge : ¬((f128Exp v0).toNat ≥ 16414) := by omega
      simp only [hnotlt, hnotge, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hneg : (v0.extractLsb' 64 64).toNat ≥ 2 ^ 63
      · have hnotpos : ¬((v0.extractLsb' 64 64).toNat < 2 ^ 63) := by omega
        simp only [hneg, hnotpos, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
      · have hpos : (v0.extractLsb' 64 64).toNat < 2 ^ 63 := by omega
        simp only [hneg, hpos, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
    · rename_i hrange
      have hge16414 : (f128Exp v0).toNat ≥ 16414 := by
        have hr := fixtfsi_range_cond
          (BitVec.truncate 32 (v0.extractLsb' 64 64 >>> 48 &&& 32767#64))
          (by rw [exp32_toNat_eq]; exact hge_nat) (by rw [exp32_toNat_eq]; exact hlt_exp)
        rw [hr, exp32_toNat_eq] at hrange
        simpa using hrange
      prog_steps; prog_reclaim
      refine pure_intro ?_
      congr 2
      rw [sshiftRight63_trunc32_xor, f128ToInt32, f128Sign_iff_hi]
      have hnotlt : ¬((f128Exp v0).toNat < 16383) := by omega
      simp [hnotlt, hge16414]
  · rename_i hlt
    have hlt_nat : (f128Exp v0).toNat < 16383 := by
      rw [← exp32_toNat_eq v0]
      simp only [BitVec.ule, decide_eq_true_eq, Nat.not_le] at hlt
      exact hlt
    prog_steps; prog_reclaim
    refine pure_intro ?_
    congr 2
    simp [f128ToInt32, hlt_nat]

public section

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for `__fixtfsi`. -/
theorem fixtfsi_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement)
    (hMatch : matchesNoRelocAtom fixtfsiCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl) fixtfsiSpec := by
  let pl' := constAtomAddrPlacement atom.id pl
  let ext : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => pl.atomAddr atom.id) fixtfsi_ccTable
  have hOk : AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (V4CallSpec.toAbiSpec fixtfsi_cc 32 fixtfsiV4Spec) .sysv := by
    refine abiCallOk_of_singleMidFn_noTpidr (ext := ext) (stackOf := fun _ => 32) (sym := 0)
      (ccId := 0) (cc := fixtfsi_cc) (sig := CallSig.mixed 0 1 1 0 32 .sysv)
      (fn := fixtfsi_l2) (spec := fixtfsiV4Spec)
      (fun _ _ _ _ _ h => False.elim h) rfl rfl ?_ ?_
    · intro envCtx _ _ _ _
      exact fixtfsi_lowerSound onExit pl' (CodeAtomLoaded atom pl) envCtx
        (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
        (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl))
    · exact fixtfsi_wp onExit (fun _ => pl.atomAddr atom.id)
  refine hOk.conseq (Nat.le_refl 32) ?_ ?_
  · intro rb
    exact pure_intro ⟨rb.simd.v0, rfl⟩
  · intro rb rb'
    refine pure_elim fun h => ?_
    injection h with h0
    injection h0 with _ hval
    exact pure_intro hval

/-- `AtomId`-parametric ProofLib V5 proof for `__fixtfsi` over `fixtfsiAtomOf id`. -/
theorem fixtfsi_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (fixtfsiAtomOf id) pl) fixtfsiSpec :=
  fixtfsi_codeAtom_ok onExit (fixtfsiAtomOf id) pl (matches_fixtfsiAtomOf id)

/-- Symbol-address ProofLib V5 proof for `__fixtfsi` over any matching `CodeAtom`. -/
theorem fixtfsi_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "__fixtfsi" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hMatch : matchesNoRelocAtom fixtfsiCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__fixtfsi") ctx fixtfsiSpec := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (fixtfsi_codeAtom_ok onExit atom pl hMatch)

/-- Symbol-address ProofLib V5 proof for `__fixtfsi` over `fixtfsiAtomOf id`. -/
theorem fixtfsi_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "__fixtfsi" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (fixtfsiAtomOf id) pl) :
    AbiCallOk onExit (pl.symAddr "__fixtfsi") ctx fixtfsiSpec :=
  fixtfsi_codeAtom_sym_ok hsym hcode (matches_fixtfsiAtomOf id)

/-! ## 3. `__fixunstfsi` (`37` insns, `stackNeed = 32`, `0` relocs) -/

/-- `compiler_rt` `__fixunstfsi(x)` contract: saturating truncation from `binary128` (`q0`) to
    unsigned 32-bit integer, zero-extended into `x0`. -/
@[expose] def fixunstfsiSpec : AbiSpec where
  stackNeed := 32
  pre := fun _ => emp
  post := fun rb rb' =>
    ⌜rb'.x0 = (f128ToUInt32 rb.simd.v0).zeroExtend 64⌝

#derive_abi_frames fixunstfsiSpec

end

private def fixunstfsiV4Spec : V4CallSpec SepProp where
  cc := 0
  pre := fun args => ⌜∃ v0 : BitVec 128, args = [.v128 v0]⌝
  post := fun args rets =>
    match args with
    | [.v128 v0] => ⌜rets = [.int .w64 ((f128ToUInt32 v0).zeroExtend 64)]⌝
    | _ => ⌜False⌝

private theorem hi_and_sign64_ne_zero (hi : BitVec 64) :
    (hi &&& 9223372036854775808#64 != 0#64) = decide (hi.toNat ≥ 2 ^ 63) := by
  have hlt := hi.isLt
  have h63 : (9223372036854775808#64).toNat = 2 ^ 63 := by decide
  have h0 : (0#64).toNat = 0 := rfl
  by_cases h : hi.toNat ≥ 2 ^ 63
  · simp only [h, decide_true, bne_iff_ne, ne_eq]
    intro hz
    have htb := congrArg (fun b : BitVec 64 => b.toNat.testBit 63) hz
    rw [BitVec.toNat_and, Nat.testBit_and, h63, h0, Nat.zero_testBit, Nat.testBit_two_pow_self] at htb
    have hbit : hi.toNat.testBit 63 = true := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
      have : hi.toNat / 2 ^ 63 = 1 := by omega
      simp [this]
    simp [hbit] at htb
  · simp only [h, decide_false, bne_eq_false_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, h63, h0]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_two_pow]
    by_cases hi63 : 63 = i
    · subst hi63
      have hlt2 : hi.toNat < 2 ^ 63 := by omega
      simp [Nat.testBit_lt_two_pow hlt2]
    · simp [hi63]

private theorem fixunstfsi_wp (onExit : ProcessOutcome → Prop) (symAddr : SymId → BitVec 64) :
    let ext : Arm64EnvCtx := Arm64EnvCtx.empty symAddr fixunstfsi_ccTable
    let P : MidProg := MidProg.add MidProg.empty 0 { fn := fixunstfsi_l2, cc := 0 }
    ∀ args, fixunstfsiV4Spec.pre args ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o)
        0 0 args (fixunstfsiV4Spec.post args) := by
  intro ext P args
  simp only [fixunstfsiV4Spec]
  refine pure_elim fun ⟨v0, hArgs⟩ => ?_
  subst hArgs
  prog_inline
  intro ab _
  prog_alloca_split (ab 0) into [16]
  prog_steps
  rw [ptsTo_encodeLE_w128_split]
  prog_steps
  split
  · rename_i hneg
    have hsign : f128Sign v0 = true := by
      rw [f128Sign_iff_hi, ← hi_and_sign64_ne_zero]; exact hneg
    prog_steps; prog_reclaim
    refine pure_intro ?_
    congr 2
    simp [f128ToUInt32, hsign]
  · rename_i hnonneg
    have hsign : f128Sign v0 = false := by
      rw [f128Sign_iff_hi, ← hi_and_sign64_ne_zero]
      exact Bool.eq_false_iff.mpr hnonneg
    prog_steps
    split
    · rename_i hlt
      have hlt_nat : (f128Exp v0).toNat < 16383 := by
        rw [← exp32_toNat_eq v0]
        simp only [BitVec.ult, decide_eq_true_eq] at hlt
        exact hlt
      prog_steps; prog_reclaim
      refine pure_intro ?_
      congr 2
      simp [f128ToUInt32, hsign, hlt_nat]
    · rename_i hge
      have hge_nat : 16383 ≤ (f128Exp v0).toNat := by
        rw [← exp32_toNat_eq v0]
        simp only [BitVec.ult, decide_eq_true_eq, Nat.not_lt] at hge
        exact hge
      have hlt_exp : (f128Exp v0).toNat < 32768 := (f128Exp v0).isLt
      prog_steps
      split
      · rename_i hrange
        have hlt16415 : (f128Exp v0).toNat < 16415 := by
          have hr := fixunstfsi_range_cond
            (BitVec.truncate 32 (v0.extractLsb' 64 64 >>> 48 &&& 32767#64))
            (by rw [exp32_toNat_eq]; exact hge_nat) (by rw [exp32_toNat_eq]; exact hlt_exp)
          rw [hr, exp32_toNat_eq] at hrange
          simpa using hrange
        prog_enter; prog_pure_n 10; prog_steps; prog_reclaim
        refine pure_intro ?_
        refine congrArg (fun x => [Val.int .w64 x]) ?_
        have ⟨hbit6, hval⟩ := fix_shift_bit6_and_val v0 hge_nat hlt16415
        have hnotlt : ¬((f128Exp v0).toNat < 16383) := by omega
        have hnotge : ¬((f128Exp v0).toNat ≥ 16415) := by omega
        simp only [hbit6, ↓reduceIte, hval, f128ToUInt32, hsign, hnotlt, hnotge,
          decide_false, Bool.or_false, Bool.false_eq_true]
      · rename_i hrange
        have hge16415 : (f128Exp v0).toNat ≥ 16415 := by
          have hr := fixunstfsi_range_cond
            (BitVec.truncate 32 (v0.extractLsb' 64 64 >>> 48 &&& 32767#64))
            (by rw [exp32_toNat_eq]; exact hge_nat) (by rw [exp32_toNat_eq]; exact hlt_exp)
          rw [hr, exp32_toNat_eq] at hrange
          simpa using hrange
        prog_steps; prog_reclaim
        refine pure_intro ?_
        congr 2
        have hnotlt : ¬((f128Exp v0).toNat < 16383) := by omega
        simp [f128ToUInt32, hsign, hnotlt, hge16415]

public section

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for `__fixunstfsi`. -/
theorem fixunstfsi_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement)
    (hMatch : matchesNoRelocAtom fixunstfsiCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl) fixunstfsiSpec := by
  let pl' := constAtomAddrPlacement atom.id pl
  let ext : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => pl.atomAddr atom.id) fixunstfsi_ccTable
  have hOk : AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (V4CallSpec.toAbiSpec fixunstfsi_cc 32 fixunstfsiV4Spec) .sysv := by
    refine abiCallOk_of_singleMidFn_noTpidr (ext := ext) (stackOf := fun _ => 32) (sym := 0)
      (ccId := 0) (cc := fixunstfsi_cc) (sig := CallSig.mixed 0 1 1 0 32 .sysv)
      (fn := fixunstfsi_l2) (spec := fixunstfsiV4Spec)
      (fun _ _ _ _ _ h => False.elim h) rfl rfl ?_ ?_
    · intro envCtx _ _ _ _
      exact fixunstfsi_lowerSound onExit pl' (CodeAtomLoaded atom pl) envCtx
        (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
        (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl))
    · exact fixunstfsi_wp onExit (fun _ => pl.atomAddr atom.id)
  refine hOk.conseq (Nat.le_refl 32) ?_ ?_
  · intro rb
    exact pure_intro ⟨rb.simd.v0, rfl⟩
  · intro rb rb'
    refine pure_elim fun h => ?_
    injection h with h0
    injection h0 with _ hval
    exact pure_intro hval

/-- `AtomId`-parametric ProofLib V5 proof for `__fixunstfsi` over `fixunstfsiAtomOf id`. -/
theorem fixunstfsi_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (fixunstfsiAtomOf id) pl) fixunstfsiSpec :=
  fixunstfsi_codeAtom_ok onExit (fixunstfsiAtomOf id) pl (matches_fixunstfsiAtomOf id)

/-- Symbol-address ProofLib V5 proof for `__fixunstfsi` over any matching `CodeAtom`. -/
theorem fixunstfsi_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "__fixunstfsi" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hMatch : matchesNoRelocAtom fixunstfsiCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__fixunstfsi") ctx fixunstfsiSpec := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (fixunstfsi_codeAtom_ok onExit atom pl hMatch)

/-- Symbol-address ProofLib V5 proof for `__fixunstfsi` over `fixunstfsiAtomOf id`. -/
theorem fixunstfsi_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "__fixunstfsi" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (fixunstfsiAtomOf id) pl) :
    AbiCallOk onExit (pl.symAddr "__fixunstfsi") ctx fixunstfsiSpec :=
  fixunstfsi_codeAtom_sym_ok hsym hcode (matches_fixunstfsiAtomOf id)

end

/-! ## 4. Shared `clz` / `f128OfUInt32` Bitvector Helpers -/

private theorem bvClz_go_eq {n : Nat} (v : BitVec n) (k : Nat) (hk : k < n)
    (ht : v.getLsbD k = true) (hf : ∀ j, k < j → j < n → v.getLsbD j = false) :
    ∀ m, k < m → m ≤ n → bvClz.go v m = n - 1 - k
  | 0, hm, _ => absurd hm (Nat.not_lt_zero k)
  | m + 1, hm, hle => by
    unfold bvClz.go
    by_cases heq : m = k
    · subst heq; simp [ht]
    · have hgt : k < m := by omega
      have hlt : m < n := by omega
      simp only [hf m hgt hlt, Bool.false_eq_true, ↓reduceIte]
      exact bvClz_go_eq v k hk ht hf m hgt (by omega)

private theorem bvClz_eq_sub_log2 {n : Nat} (v : BitVec n) (hne : v ≠ 0) :
    bvClz v = n - 1 - Nat.log2 v.toNat := by
  have hnz : v.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq (by simpa using h))
  let k := Nat.log2 v.toNat
  have hle : 2 ^ k ≤ v.toNat := Nat.log2_self_le hnz
  have hlt : v.toNat < 2 ^ (k + 1) := by
    have := (Nat.log2_lt hnz).mp (Nat.lt_succ_self k)
    exact this
  have hkn : k < n := by
    have hv := v.isLt
    by_cases h : k < n
    · exact h
    · have hge : n ≤ k := by omega
      have hpow : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hge
      omega
  have ht : v.getLsbD k = true := by
    rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
    have hdiv : v.toNat / 2 ^ k = 1 := by
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
      have hge1 : 1 ≤ v.toNat / 2 ^ k := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hle)
      have hlt2 : v.toNat / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
      omega
    rw [hdiv]; decide
  have hf : ∀ j, k < j → j < n → v.getLsbD j = false := by
    intro j hkj _
    rw [BitVec.getLsbD]
    have hpow : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt hpow)
  exact bvClz_go_eq v k hkn ht hf n hkn (Nat.le_refl n)

private theorem u32_xor31_sub (k : Nat) (hk : k < 32) :
    (BitVec.ofNat 32 (31 - k) ^^^ 31#32) = BitVec.ofNat 32 k := by
  have hall : ∀ m : Fin 32, (BitVec.ofNat 32 (31 - m.val) ^^^ 31#32) = BitVec.ofNat 32 m.val := by
    decide
  exact hall ⟨k, hk⟩

private theorem u32_to_f128_hi_eq (u : BitVec 32) (hne : u ≠ 0#32) :
    let clzXor : BitVec 32 := BitVec.ofNat 32 (bvClz u) ^^^ 31#32
    let sh : BitVec 32 := 112#32 - clzXor
    let sh64 : BitVec 64 := BitVec.zeroExtend 64 sh
    (sh64 &&& 64#64 != 0#64) = true ∧
    ((((BitVec.zeroExtend 64 u <<< (sh64.toNat % 64)) ^^^ 281474976710656#64) +
        (BitVec.zeroExtend 64 clzXor <<< 48) + 4611404543450677248#64) ++ 0#64) =
      f128OfUInt32 u := by
  intro clzXor sh sh64
  let k := Nat.log2 u.toNat
  have hnz : u.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq (by simpa using h))
  have hk_le : 2 ^ k ≤ u.toNat := Nat.log2_self_le hnz
  have hk_lt : u.toNat < 2 ^ (k + 1) := (Nat.log2_lt hnz).mp (Nat.lt_succ_self k)
  have hk32 : k < 32 := by
    have hu := u.isLt
    by_cases h : k < 32
    · exact h
    · have : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have hclz : clzXor = BitVec.ofNat 32 k := by
    dsimp only [clzXor]
    rw [bvClz_eq_sub_log2 u hne]
    exact u32_xor31_sub k hk32
  have hsh64_toNat : sh64.toNat = 112 - k := by
    simp only [sh64, sh, hclz, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hbit6 : (sh64 &&& 64#64 != 0#64) = true := by
    rw [bne_iff_ne, ne_eq]
    intro h0
    have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    have htb := Nat.testBit_and sh64.toNat 64 6
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two] at htb
    have h64a : ((64 : Nat) / 2 ^ 6 % 2 != 0) = true := by decide
    have hsh6 : (sh64.toNat / 2 ^ 6 % 2 != 0) = true := by
      have : sh64.toNat / 2 ^ 6 % 2 = 1 := by omega
      simp [this]
    have hzero : ((sh64.toNat &&& 64) / 2 ^ 6 % 2 != 0) = false := by
      have : sh64.toNat &&& 64 = 0 := by omega
      rw [this]; decide
    rw [h64a, hsh6, hzero] at htb
    exact Bool.false_ne_true htb
  refine ⟨hbit6, ?_⟩
  have hmod64 : sh64.toNat % 64 = 48 - k := by omega
  have hshift_toNat : (BitVec.zeroExtend 64 u <<< (48 - k)).toNat = u.toNat * 2 ^ (48 - k) := by
    rw [BitVec.toNat_shiftLeft, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans u.isLt (by decide)), Nat.shiftLeft_eq]
    have hbound : u.toNat * 2 ^ (48 - k) < 2 ^ 49 := by
      calc u.toNat * 2 ^ (48 - k) < 2 ^ (k + 1) * 2 ^ (48 - k) :=
            Nat.mul_lt_mul_of_pos_right hk_lt (Nat.pow_pos (by decide))
        _ = 2 ^ 49 := by rw [← Nat.pow_add]; congr 1; omega
    exact Nat.mod_eq_of_lt (Nat.lt_trans hbound (by decide))
  have hpow48 : 2 ^ 48 = 2 ^ k * 2 ^ (48 - k) := by rw [← Nat.pow_add]; congr 1; omega
  have hlo48 : (u.toNat - 2 ^ k) * 2 ^ (48 - k) < 2 ^ 48 := by
    have hdiff : u.toNat - 2 ^ k < 2 ^ k := by
      have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      omega
    calc (u.toNat - 2 ^ k) * 2 ^ (48 - k) < 2 ^ k * 2 ^ (48 - k) :=
          Nat.mul_lt_mul_of_pos_right hdiff (Nat.pow_pos (by decide))
      _ = 2 ^ 48 := hpow48.symm
  have hshift_eq : u.toNat * 2 ^ (48 - k) = 2 ^ 48 + (u.toNat - 2 ^ k) * 2 ^ (48 - k) := by
    rw [hpow48, ← Nat.add_mul, Nat.add_sub_cancel' hk_le]
  have hxor : ((BitVec.zeroExtend 64 u <<< (48 - k)) ^^^ 281474976710656#64).toNat =
      (u.toNat - 2 ^ k) * 2 ^ (48 - k) := by
    have hx : (BitVec.zeroExtend 64 u <<< (48 - k)) ^^^ 281474976710656#64 =
        BitVec.ofNat 64 ((u.toNat - 2 ^ k) * 2 ^ (48 - k)) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi64
      rw [BitVec.getLsbD_xor, BitVec.getLsbD, BitVec.getLsbD, BitVec.getLsbD,
        hshift_toNat, hshift_eq, show (281474976710656#64).toNat = 2 ^ 48 by decide,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlo48 (by decide)),
        Nat.testBit_two_pow]
      by_cases h48 : i < 48
      · have hne48 : ¬(48 = i) := by omega
        have hdiv : (2 ^ 48 + (u.toNat - 2 ^ k) * 2 ^ (48 - k)) / 2 ^ i =
            2 ^ (48 - i) + ((u.toNat - 2 ^ k) * 2 ^ (48 - k)) / 2 ^ i := by
          have hp : 2 ^ 48 = 2 ^ i * 2 ^ (48 - i) := by
            rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
          rw [hp, Nat.mul_add_div (Nat.pow_pos (by decide))]
        have heven : 2 ^ (48 - i) % 2 = 0 := by
          have h2 : 2 ^ (48 - i) = 2 ^ (48 - i - 1) * 2 := by
            rw [← Nat.pow_succ]; congr 1; omega
          rw [h2]; omega
        simp only [hne48, decide_false, Bool.xor_false, Nat.testBit, Nat.shiftRight_eq_div_pow,
          hdiv, Nat.one_and_eq_mod_two]
        rw [Nat.add_mod, heven, Nat.zero_add, Nat.mod_mod]
      · by_cases he : i = 48
        · subst he
          have h1 : (2 ^ 48 + (u.toNat - 2 ^ k) * 2 ^ (48 - k)) / 2 ^ 48 = 1 := by
            have hpos : 0 < 2 ^ 48 := by decide
            have h1' : 2 ^ 48 + (u.toNat - 2 ^ k) * 2 ^ (48 - k) =
                2 ^ 48 * 1 + (u.toNat - 2 ^ k) * 2 ^ (48 - k) := by omega
            rw [h1', Nat.mul_add_div hpos, Nat.div_eq_of_lt hlo48, Nat.add_zero]
          have h0 : ((u.toNat - 2 ^ k) * 2 ^ (48 - k)).testBit 48 = false :=
            Nat.testBit_lt_two_pow hlo48
          rw [h0]
          simp only [decide_true, Nat.testBit, Nat.shiftRight_eq_div_pow, h1]; decide
        · have hne48 : ¬(48 = i) := by omega
          have hge49 : 49 ≤ i := by omega
          have hp : 2 ^ 49 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge49
          have hb1 : (2 ^ 48 + (u.toNat - 2 ^ k) * 2 ^ (48 - k)).testBit i = false :=
            Nat.testBit_lt_two_pow (by omega)
          have hb2 : ((u.toNat - 2 ^ k) * 2 ^ (48 - k)).testBit i = false :=
            Nat.testBit_lt_two_pow (by omega)
          simp [hne48, hb1, hb2]
    rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlo48 (by decide))]
  have hhi_toNat :
      ((((BitVec.zeroExtend 64 u <<< (sh64.toNat % 64)) ^^^ 281474976710656#64) +
        (BitVec.zeroExtend 64 clzXor <<< 48) + 4611404543450677248#64)).toNat =
      (16383 + k) * 2 ^ 48 + (u.toNat - 2 ^ k) * 2 ^ (48 - k) := by
    rw [hmod64, BitVec.toNat_add, BitVec.toNat_add, hxor, hclz]
    have hclz64 : (BitVec.zeroExtend 64 (BitVec.ofNat 32 k) <<< 48).toNat = k * 2 ^ 48 := by
      rw [BitVec.toNat_shiftLeft, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hclz64]
    have h4611 : (4611404543450677248#64).toNat = 16383 * 2 ^ 48 := by decide
    rw [h4611]
    have hsum1 : (u.toNat - 2 ^ k) * 2 ^ (48 - k) + k * 2 ^ 48 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hsum1]
    have hsum2 : (u.toNat - 2 ^ k) * 2 ^ (48 - k) + k * 2 ^ 48 + 16383 * 2 ^ 48 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hsum2, Nat.add_mul]
    omega
  apply BitVec.eq_of_toNat_eq
  have hbeq : (u == 0#32) = false := by simp [hne]
  simp only [f128OfUInt32, hbeq, Bool.false_eq_true, ↓reduceIte]
  rw [BitVec.toNat_append, hhi_toNat, show (0#64).toNat = 0 by rfl, Nat.or_zero,
    Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  have hpow112 : 2 ^ 48 * 2 ^ 64 = 2 ^ 112 := by rw [← Nat.pow_add]
  have hpowk : 2 ^ (48 - k) * 2 ^ 64 = 2 ^ (112 - k) := by
    rw [← Nat.pow_add, show (48 - k) + 64 = 112 - k by omega]
  have hprod : ((16383 + k) * 2 ^ 48 + (u.toNat - 2 ^ k) * 2 ^ (48 - k)) * 2 ^ 64 =
      (16383 + k) * 2 ^ 112 + (u.toNat - 2 ^ k) * 2 ^ (112 - k) := by
    rw [Nat.add_mul, Nat.mul_assoc, hpow112, Nat.mul_assoc, hpowk]
  have hlt128 : (16383 + k) * 2 ^ 112 + (u.toNat - 2 ^ k) * 2 ^ (112 - k) < 2 ^ 128 := by
    rw [← hprod]
    have : (16383 + k) * 2 ^ 48 + (u.toNat - 2 ^ k) * 2 ^ (48 - k) < 2 ^ 64 := by omega
    calc ((16383 + k) * 2 ^ 48 + (u.toNat - 2 ^ k) * 2 ^ (48 - k)) * 2 ^ 64
        < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_pos_right this (by decide)
      _ = 2 ^ 128 := by decide
  rw [hprod, Nat.mod_eq_of_lt hlt128]

private theorem roData_cst16Zero_ptsTo (pl : LinkPlacement) :
    RODataAtomLoaded cst16ZeroCanonAtom pl ⊢
      ptsTo (pl.atomAddr cst16ZeroCanonId) .discarded cst16ZeroCanonAtom.bytes := by
  have h := RODataAtomLoaded.to_ptsTo_slice (atom := cst16ZeroCanonAtom) (pl := pl)
    (off := 0) (len := 16) rfl (by decide)
  simpa [cst16ZeroCanonAtom] using h

private theorem decodeLE_cst16Zero :
    Val.decodeLE .w128 cst16ZeroCanonAtom.bytes = .v128 0#128 := by
  decide

private theorem decodeLE_leBytes128 (v : BitVec 128) :
    Val.decodeLE .w128 (AsmCore.leBytes128 v) = .v128 v := by
  simp [Val.decodeLE]

private theorem ptsTo_merge_w64_to_w128 (a : BitVec 64) (lo hi : BitVec 64) (R : SepProp) :
    (ptsTo (a + 8#64) .full (Val.encodeLE .w64 (.int .w64 hi)) ∗
      ptsTo a .full (Val.encodeLE .w64 (.int .w64 lo)) ∗ R) ⊢
      (ptsTo a .full (AsmCore.leBytes128 (hi ++ lo)) ∗ R) := by
  rw [ptsTo_leBytes128_eq]
  change (ptsTo (a + 8#64) .full (AsmCore.leBytes64 hi) ∗
    ptsTo a .full (AsmCore.leBytes64 lo) ∗ R) ⊢ _
  sep_perm

private theorem append_or_sign64 (hi : BitVec 64) (neg : Bool) :
    ((hi ||| if neg then 9223372036854775808#64 else 0#64) ++ 0#64) =
      (if neg then 1#128 <<< 127 else 0#128) ||| (hi ++ 0#64) := by
  cases neg
  · simp
  · simp only [↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi128
    rw [BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_append]
    by_cases h64 : i < 64
    · simp only [h64, ↓reduceIte, BitVec.getLsbD_zero, Bool.or_false]
      have h127 : (1#128 <<< 127).getLsbD i = false := by
        rw [BitVec.getLsbD_shiftLeft]
        have : ¬(127 ≤ i) := by omega
        simp [this]
      rw [h127]
    · simp only [h64, ↓reduceIte]
      have h127 : (1#128 <<< 127).getLsbD i = decide (i = 127) := by
        rw [BitVec.getLsbD_shiftLeft]
        by_cases h : i = 127
        · subst h; decide
        · have : ¬(127 ≤ i) := by omega
          simp [h, this]
      have h63 : (9223372036854775808#64).getLsbD (i - 64) = decide (i = 127) := by
        rw [BitVec.getLsbD, show (9223372036854775808#64).toNat = 2 ^ 63 by decide,
          Nat.testBit_two_pow]
        by_cases h : i = 127
        · subst h; decide
        · have : ¬(63 = i - 64) := by omega
          simp [h, this]
      rw [h127, h63, Bool.or_comm]

private theorem pers_dup_and {P A B : SepProp} [SepPersistent P] (hA : P ⊢ A) (hB : P ⊢ B) :
    P ⊢ A ∗ B := by
  have h := sepConj_mono hA hB
  rwa [← pers_dup P] at h

private theorem sle_zero_eq_not_msb (s : BitVec 32) :
    (0#32).sle s = !s.msb := by
  have hs := s.isLt
  rw [BitVec.sle, BitVec.toInt_zero, BitVec.toInt_eq_toNat_cond, BitVec.msb_eq_decide]
  by_cases h : s.toNat < 2 ^ 31
  · have h2 : 2 * s.toNat < 2 ^ 32 := by omega
    have hge : ¬(s.toNat ≥ 2 ^ 31) := by omega
    simp only [h2, hge, ↓reduceIte, decide_false, Bool.not_false, decide_eq_true_eq]
    omega
  · have h2 : ¬(2 * s.toNat < 2 ^ 32) := by omega
    have hge : s.toNat ≥ 2 ^ 31 := by omega
    simp only [h2, hge, ↓reduceIte, decide_true, Bool.not_true, decide_eq_false_iff_not]
    omega

private theorem slt_zero_eq_msb (s : BitVec 32) :
    s.slt 0#32 = s.msb := by
  have hs := s.isLt
  rw [BitVec.slt, BitVec.toInt_zero, BitVec.toInt_eq_toNat_cond, BitVec.msb_eq_decide]
  by_cases h : s.toNat < 2 ^ 31
  · have h2 : 2 * s.toNat < 2 ^ 32 := by omega
    have hge : ¬(s.toNat ≥ 2 ^ 31) := by omega
    simp only [h2, hge, ↓reduceIte, decide_false, decide_eq_false_iff_not]
    omega
  · have h2 : ¬(2 * s.toNat < 2 ^ 32) := by omega
    have hge : s.toNat ≥ 2 ^ 31 := by omega
    simp only [h2, hge, ↓reduceIte, decide_true, decide_eq_true_eq]
    omega

/-! ## 5. `__floatunsitf` (`28` insns, `stackNeed = 32`, `1` `.rodata` atom) -/

public section

/-- Canonical-to-caller `AtomId` remapping for `__floatunsitf` and its `.rodata` zero constant. -/
@[expose] def floatunsitfIdMap (codeId zeroId : AtomId) (id : AtomId) : AtomId :=
  if id == floatunsitfCanonId then codeId
  else if id == cst16ZeroCanonId then zeroId
  else id

/-- `compiler_rt` `__floatunsitf(u)` contract: exact conversion of unsigned 32-bit integer (`w0`)
    to IEEE-754 `binary128` (`q0`). -/
@[expose] def floatunsitfSpec : AbiSpec where
  stackNeed := 32
  pre := fun _ => emp
  post := fun rb rb' =>
    ⌜rb'.simd.v0 = f128OfUInt32 (rb.x0.truncate 32)⌝

#derive_abi_frames floatunsitfSpec

end

private def floatunsitfV4Spec : V4CallSpec SepProp where
  cc := 0
  pre := fun args => ⌜∃ x0 : BitVec 64, args = [.int .w64 x0]⌝
  post := fun args rets =>
    match args with
    | [.int .w64 x0] => ⌜rets = [.v128 (f128OfUInt32 (x0.truncate 32))]⌝
    | _ => ⌜False⌝

private theorem floatunsitf_wp (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (codeAddr : BitVec 64) :
    let symAddr : SymId → BitVec 64 := fun s => if s == 99 then codeAddr else pl.atomAddr cst16ZeroCanonId
    let ext : Arm64EnvCtx := Arm64EnvCtx.empty symAddr floatunsitf_ccTable
    let P : MidProg := MidProg.add MidProg.empty 99 { fn := floatunsitf_l2, cc := 0 }
    ∀ args, (ptsTo (pl.atomAddr cst16ZeroCanonId) .discarded cst16ZeroCanonAtom.bytes ∗
        floatunsitfV4Spec.pre args) ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o)
        99 0 args (floatunsitfV4Spec.post args) := by
  intro symAddr ext P args
  simp only [floatunsitfV4Spec]
  refine pure_sepConj_elim_right fun ⟨x0, hArgs⟩ => ?_
  subst hArgs
  prog_inline
  intro ab _
  prog_steps
  split
  · rename_i hzero
    have hu0 : x0.truncate 32 = 0#32 := by simpa [beq_iff_eq] using hzero
    prog_steps
    have hSym0 : (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 }
        (fun o _ => onExit o)).symAddr ext 0 = pl.atomAddr cst16ZeroCanonId := rfl
    rw [hSym0]
    prog_steps
    prog_reclaim
    refine Entails.trans (show _ ⊢ emp by sep_cancel) (pure_intro ?_)
    simp only [f128OfUInt32, hu0, beq_self_eq_true, ↓reduceIte]
    decide
  · rename_i hnz
    have hne : x0.truncate 32 ≠ 0#32 := by simpa [beq_iff_eq] using hnz
    prog_alloca_split (ab 0) into [8, 8]
    prog_enter; prog_pure_n 10; prog_steps
    refine Entails.trans (ptsTo_merge_w64_to_w128 (ab 0) _ _ _) ?_
    prog_steps
    prog_reclaim
    refine Entails.trans (show _ ⊢ emp by sep_cancel) (pure_intro ?_)
    refine congrArg (fun v => [Val.v128 v]) ?_
    have ⟨hbit6, hval⟩ := u32_to_f128_hi_eq (x0.truncate 32) hne
    simp only [hbit6, ↓reduceIte]
    exact hval

public section

/-- Arbitrary-`CodeAtom` / `ObjDataAtom` ProofLib V5 proof for `__floatunsitf`. -/
theorem floatunsitf_codeAtom_ok (onExit : ProcessOutcome → Prop)
    (codeAtom : CodeAtom) (zeroAtom : ObjDataAtom) (pl : LinkPlacement)
    (hMatchCode : matchesCodeAtomTemplate (floatunsitfIdMap codeAtom.id zeroAtom.id)
      floatunsitfCanonAtom codeAtom = true := by decide)
    (hMatchZero : matchesRODataAtomTemplate (floatunsitfIdMap codeAtom.id zeroAtom.id)
      cst16ZeroCanonAtom zeroAtom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr codeAtom.id)
      (CodeAtomLoaded codeAtom pl ∗ RODataAtomLoaded zeroAtom pl) floatunsitfSpec := by
  let idMap := floatunsitfIdMap codeAtom.id zeroAtom.id
  let pl' := remapAtomPlacement idMap pl
  let ctx := CodeAtomLoaded codeAtom pl ∗ RODataAtomLoaded zeroAtom pl
  let symAddr : SymId → BitVec 64 :=
    fun s => if s == 99 then pl.atomAddr codeAtom.id else pl'.atomAddr cst16ZeroCanonId
  let ext : Arm64EnvCtx := Arm64EnvCtx.empty symAddr floatunsitf_ccTable
  have hCode : ctx ⊢ CodeAtomLoaded floatunsitfCanonAtom pl' :=
    Entails.trans (sepConj_elim_left _ _) (codeAtomLoaded_of_matchesCodeAtomTemplate hMatchCode)
  have hZero : ctx ⊢ RODataAtomLoaded cst16ZeroCanonAtom pl' :=
    Entails.trans (sepConj_elim_right _ _) (roDataAtomLoaded_of_matchesRODataAtomTemplate hMatchZero)
  have hOk : AbiCallOk onExit (pl.atomAddr codeAtom.id) ctx
      (V4CallSpec.toAbiSpec floatunsitf_cc 32 floatunsitfV4Spec) .sysv := by
    refine abiCallOk_of_singleMidFn_noTpidr_ctx (ext := ext) (stackOf := fun _ => 32) (sym := 99)
      (ccId := 0) (cc := floatunsitf_cc) (sig := CallSig.mixed 1 0 0 1 32 .sysv)
      (fn := floatunsitf_l2) (spec := floatunsitfV4Spec)
      (fun _ _ _ _ _ h => False.elim h) rfl rfl ?_ ?_
    · intro envCtx hSym _ _ _
      have hEntry : ext.symAddr 99 = pl'.atomAddr floatunsitfCanonAtom.id := rfl
      rw [hEntry]
      refine floatunsitf_lowerSound onExit pl' ctx envCtx hCode
        (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noCallRelocs (by decide))) ?_
      intro desc hmem
      simp only [floatunsitf_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem
      simp [hSym, ext, symAddr, LinkPlacement.resolveTarget]
      rfl
    · intro args
      refine Entails.trans (sepConj_mono (Entails.trans hZero (roData_cst16Zero_ptsTo pl')) (Entails.refl _)) ?_
      exact floatunsitf_wp onExit pl' (pl.atomAddr codeAtom.id) args
  refine hOk.conseq (Nat.le_refl 32) ?_ ?_
  · intro rb
    exact pure_intro ⟨rb.x0, rfl⟩
  · intro rb rb'
    refine pure_elim fun h => ?_
    injection h with h0
    injection h0 with hval
    exact pure_intro hval

/-- Canonical-atom ProofLib V5 proof for `__floatunsitf`. -/
theorem floatunsitf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr floatunsitfCanonId)
      (CodeAtomLoaded floatunsitfCanonAtom pl ∗ RODataAtomLoaded cst16ZeroCanonAtom pl)
      floatunsitfSpec :=
  floatunsitf_codeAtom_ok onExit floatunsitfCanonAtom cst16ZeroCanonAtom pl (by decide) (by decide)

/-- Symbol-address ProofLib V5 proof for `__floatunsitf` over any matching `CodeAtom` and `.rodata` atom. -/
theorem floatunsitf_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {codeAtom : CodeAtom} {zeroAtom : ObjDataAtom}
    (hsym : pl.symAddr "__floatunsitf" = pl.atomAddr codeAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded codeAtom pl)
    (hzero : ctx ⊢ RODataAtomLoaded zeroAtom pl)
    (hMatchCode : matchesCodeAtomTemplate (floatunsitfIdMap codeAtom.id zeroAtom.id)
      floatunsitfCanonAtom codeAtom = true := by decide)
    (hMatchZero : matchesRODataAtomTemplate (floatunsitfIdMap codeAtom.id zeroAtom.id)
      cst16ZeroCanonAtom zeroAtom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__floatunsitf") ctx floatunsitfSpec := by
  rw [hsym]
  refine AbiCallOk.mono_ctx (pers_dup_and hcode hzero) ?_
  exact floatunsitf_codeAtom_ok onExit codeAtom zeroAtom pl hMatchCode hMatchZero

/-- Symbol-address ProofLib V5 proof for `__floatunsitf` over canonical atoms. -/
theorem floatunsitf_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "__floatunsitf" = pl.atomAddr floatunsitfCanonId)
    (hcode : ctx ⊢ CodeAtomLoaded floatunsitfCanonAtom pl)
    (hzero : ctx ⊢ RODataAtomLoaded cst16ZeroCanonAtom pl) :
    AbiCallOk onExit (pl.symAddr "__floatunsitf") ctx floatunsitfSpec :=
  floatunsitf_codeAtom_sym_ok hsym hcode hzero (by decide) (by decide)

/-! ## 6. `__floatsitf` (`32` insns, `stackNeed = 32`, `1` `.rodata` atom) -/

/-- Canonical-to-caller `AtomId` remapping for `__floatsitf` and its `.rodata` zero constant. -/
@[expose] def floatsitfIdMap (codeId zeroId : AtomId) (id : AtomId) : AtomId :=
  if id == floatsitfCanonId then codeId
  else if id == cst16ZeroCanonId then zeroId
  else id

/-- `compiler_rt` `__floatsitf(s)` contract: exact conversion of signed 32-bit integer (`w0`)
    to IEEE-754 `binary128` (`q0`). -/
@[expose] def floatsitfSpec : AbiSpec where
  stackNeed := 32
  pre := fun _ => emp
  post := fun rb rb' =>
    ⌜rb'.simd.v0 = f128OfInt32 (rb.x0.truncate 32)⌝

#derive_abi_frames floatsitfSpec

end

private def floatsitfV4Spec : V4CallSpec SepProp where
  cc := 0
  pre := fun args => ⌜∃ x0 : BitVec 64, args = [.int .w64 x0]⌝
  post := fun args rets =>
    match args with
    | [.int .w64 x0] => ⌜rets = [.v128 (f128OfInt32 (x0.truncate 32))]⌝
    | _ => ⌜False⌝

private theorem floatsitf_wp (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (codeAddr : BitVec 64) :
    let symAddr : SymId → BitVec 64 := fun s => if s == 99 then codeAddr else pl.atomAddr cst16ZeroCanonId
    let ext : Arm64EnvCtx := Arm64EnvCtx.empty symAddr floatsitf_ccTable
    let P : MidProg := MidProg.add MidProg.empty 99 { fn := floatsitf_l2, cc := 0 }
    ∀ args, (ptsTo (pl.atomAddr cst16ZeroCanonId) .discarded cst16ZeroCanonAtom.bytes ∗
        floatsitfV4Spec.pre args) ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o)
        99 0 args (floatsitfV4Spec.post args) := by
  intro symAddr ext P args
  simp only [floatsitfV4Spec]
  refine pure_sepConj_elim_right fun ⟨x0, hArgs⟩ => ?_
  subst hArgs
  prog_inline
  intro ab _
  prog_steps
  split
  · rename_i hzero
    have hs0 : x0.truncate 32 = 0#32 := by simpa [beq_iff_eq] using hzero
    prog_steps
    have hSym0 : (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 }
        (fun o _ => onExit o)).symAddr ext 0 = pl.atomAddr cst16ZeroCanonId := rfl
    rw [hSym0]
    prog_steps
    prog_reclaim
    refine Entails.trans (show _ ⊢ emp by sep_cancel) (pure_intro ?_)
    simp only [f128OfInt32, hs0, beq_self_eq_true, ↓reduceIte]
    decide
  · rename_i hnz
    have hne : x0.truncate 32 ≠ 0#32 := by simpa [beq_iff_eq] using hnz
    prog_alloca_split (ab 0) into [8, 8]
    prog_enter; prog_pure_n 12; prog_steps
    refine Entails.trans (ptsTo_merge_w64_to_w128 (ab 0) _ _ _) ?_
    prog_steps
    prog_reclaim
    refine Entails.trans (show _ ⊢ emp by sep_cancel) (pure_intro ?_)
    refine congrArg (fun v => [Val.v128 v]) ?_
    have hmag_ne : (if (x0.truncate 32).msb then -(x0.truncate 32) else x0.truncate 32) ≠ 0#32 := by
      cases h : (x0.truncate 32).msb
      · simpa [h] using hne
      · simp only [↓reduceIte]
        intro h0
        have := congrArg Neg.neg h0
        simp at this
        exact hne this
    have hbeq : (x0.truncate 32 == 0#32) = false := by simp [hne]
    simp only [f128OfInt32, hbeq, Bool.false_eq_true, ↓reduceIte,
      sle_zero_eq_not_msb, slt_zero_eq_msb]
    have hcond_eq : ∀ (a b : BitVec 32),
        (if (!(x0.truncate 32).msb) = true then a else b) =
        (if (x0.truncate 32).msb then b else a) := by
      intro a b; cases (x0.truncate 32).msb <;> rfl
    simp only [hcond_eq]
    have ⟨hbit6, hval⟩ := u32_to_f128_hi_eq
      (if (x0.truncate 32).msb then -(x0.truncate 32) else x0.truncate 32) hmag_ne
    simp only [hbit6, ↓reduceIte]
    rw [append_or_sign64, hval]

public section

/-- Arbitrary-`CodeAtom` / `ObjDataAtom` ProofLib V5 proof for `__floatsitf`. -/
theorem floatsitf_codeAtom_ok (onExit : ProcessOutcome → Prop)
    (codeAtom : CodeAtom) (zeroAtom : ObjDataAtom) (pl : LinkPlacement)
    (hMatchCode : matchesCodeAtomTemplate (floatsitfIdMap codeAtom.id zeroAtom.id)
      floatsitfCanonAtom codeAtom = true := by decide)
    (hMatchZero : matchesRODataAtomTemplate (floatsitfIdMap codeAtom.id zeroAtom.id)
      cst16ZeroCanonAtom zeroAtom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr codeAtom.id)
      (CodeAtomLoaded codeAtom pl ∗ RODataAtomLoaded zeroAtom pl) floatsitfSpec := by
  let idMap := floatsitfIdMap codeAtom.id zeroAtom.id
  let pl' := remapAtomPlacement idMap pl
  let ctx := CodeAtomLoaded codeAtom pl ∗ RODataAtomLoaded zeroAtom pl
  let symAddr : SymId → BitVec 64 :=
    fun s => if s == 99 then pl.atomAddr codeAtom.id else pl'.atomAddr cst16ZeroCanonId
  let ext : Arm64EnvCtx := Arm64EnvCtx.empty symAddr floatsitf_ccTable
  have hCode : ctx ⊢ CodeAtomLoaded floatsitfCanonAtom pl' :=
    Entails.trans (sepConj_elim_left _ _) (codeAtomLoaded_of_matchesCodeAtomTemplate hMatchCode)
  have hZero : ctx ⊢ RODataAtomLoaded cst16ZeroCanonAtom pl' :=
    Entails.trans (sepConj_elim_right _ _) (roDataAtomLoaded_of_matchesRODataAtomTemplate hMatchZero)
  have hOk : AbiCallOk onExit (pl.atomAddr codeAtom.id) ctx
      (V4CallSpec.toAbiSpec floatsitf_cc 32 floatsitfV4Spec) .sysv := by
    refine abiCallOk_of_singleMidFn_noTpidr_ctx (ext := ext) (stackOf := fun _ => 32) (sym := 99)
      (ccId := 0) (cc := floatsitf_cc) (sig := CallSig.mixed 1 0 0 1 32 .sysv)
      (fn := floatsitf_l2) (spec := floatsitfV4Spec)
      (fun _ _ _ _ _ h => False.elim h) rfl rfl ?_ ?_
    · intro envCtx hSym _ _ _
      have hEntry : ext.symAddr 99 = pl'.atomAddr floatsitfCanonAtom.id := rfl
      rw [hEntry]
      refine floatsitf_lowerSound onExit pl' ctx envCtx hCode
        (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noCallRelocs (by decide))) ?_
      intro desc hmem
      simp only [floatsitf_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem
      simp [hSym, ext, symAddr, LinkPlacement.resolveTarget]
      rfl
    · intro args
      refine Entails.trans (sepConj_mono (Entails.trans hZero (roData_cst16Zero_ptsTo pl')) (Entails.refl _)) ?_
      exact floatsitf_wp onExit pl' (pl.atomAddr codeAtom.id) args
  refine hOk.conseq (Nat.le_refl 32) ?_ ?_
  · intro rb
    exact pure_intro ⟨rb.x0, rfl⟩
  · intro rb rb'
    refine pure_elim fun h => ?_
    injection h with h0
    injection h0 with hval
    exact pure_intro hval

/-- Canonical-atom ProofLib V5 proof for `__floatsitf`. -/
theorem floatsitf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr floatsitfCanonId)
      (CodeAtomLoaded floatsitfCanonAtom pl ∗ RODataAtomLoaded cst16ZeroCanonAtom pl)
      floatsitfSpec :=
  floatsitf_codeAtom_ok onExit floatsitfCanonAtom cst16ZeroCanonAtom pl (by decide) (by decide)

/-- Symbol-address ProofLib V5 proof for `__floatsitf` over any matching `CodeAtom` and `.rodata` atom. -/
theorem floatsitf_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {codeAtom : CodeAtom} {zeroAtom : ObjDataAtom}
    (hsym : pl.symAddr "__floatsitf" = pl.atomAddr codeAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded codeAtom pl)
    (hzero : ctx ⊢ RODataAtomLoaded zeroAtom pl)
    (hMatchCode : matchesCodeAtomTemplate (floatsitfIdMap codeAtom.id zeroAtom.id)
      floatsitfCanonAtom codeAtom = true := by decide)
    (hMatchZero : matchesRODataAtomTemplate (floatsitfIdMap codeAtom.id zeroAtom.id)
      cst16ZeroCanonAtom zeroAtom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__floatsitf") ctx floatsitfSpec := by
  rw [hsym]
  refine AbiCallOk.mono_ctx (pers_dup_and hcode hzero) ?_
  exact floatsitf_codeAtom_ok onExit codeAtom zeroAtom pl hMatchCode hMatchZero

/-- Symbol-address ProofLib V5 proof for `__floatsitf` over canonical atoms. -/
theorem floatsitf_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "__floatsitf" = pl.atomAddr floatsitfCanonId)
    (hcode : ctx ⊢ CodeAtomLoaded floatsitfCanonAtom pl)
    (hzero : ctx ⊢ RODataAtomLoaded cst16ZeroCanonAtom pl) :
    AbiCallOk onExit (pl.symAddr "__floatsitf") ctx floatsitfSpec :=
  floatsitf_codeAtom_sym_ok hsym hcode hzero (by decide) (by decide)

end

end VerifiedLibraries.Musl.F128
