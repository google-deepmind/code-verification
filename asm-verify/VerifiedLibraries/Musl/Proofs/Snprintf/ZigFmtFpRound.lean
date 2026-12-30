/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigFmtFpEnv
public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigFmtFpScale
public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigFmtFpRoundTail
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.FmtFpModel
import ProofLib.Arm64.V5
import ProofLib.Arm64.FastExec.FastSimdPure
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Core.BV.Solve
import VerifiedLibraries.Musl.Proofs.Snprintf.ZigRodataLemmas
import VerifiedLibraries.Musl.Generated.ZigSnprintfPrintfCoreV4

/-!
# ProofLib V5 Verification of `fmt_fp` Rounding Head (`b204..b208`, `b248..b274`)

Proves the head of Phase 4 of musl `fmt_fp` inlined inside `printf_core` on ProofLib V5
(`MidProg`, `CoreFpWpBlk`):
1. `bFloatRoundCheck` (`b204`): rounding necessity test (`9 * (z - r - 1) ≤ need` → `b287`).
2. `b205..b208`, `b248`: signed division by 9 (`q9`, `j`) and NEON `10^(9 - j)` computation.
3. `b249..b274`: limb focus (`*d` in active limbs or `%f` zero prefix), IEEE-754 RNE
   `0x1p113 + small` test via `__floatsitf` / `__divtf3` / `__addtf3` / `__extenddftf2` /
   `__multf3` / `__eqtf2`, and handoff to `ZigFmtFpRoundTail` (`b287`, `b286`, `b285`, `b275`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Snprintf.Zig

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open VerifiedLibraries.Musl VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.F128 VerifiedLibraries.Musl.Generated.ZigSnprintfPrintfCoreV4

local macro "v128_ret " v:ident h:ident : tactic => `(tactic| (
  intro rets
  cases rets <;> try exact pure_sepConj_elim_left False.elim
  rename_i r rest
  cases r <;> try exact pure_sepConj_elim_left False.elim
  rename_i $v:ident
  cases rest <;> try exact pure_sepConj_elim_left False.elim
  apply pure_sepConj_elim_left; intro $h:ident))

local macro "gpr_ret " v:ident h:ident : tactic => `(tactic| (
  intro rets
  cases rets <;> try exact pure_sepConj_elim_left False.elim
  rename_i r rest
  cases r <;> try exact pure_sepConj_elim_left False.elim
  rename_i w $v:ident
  cases w <;> try exact pure_sepConj_elim_left False.elim
  cases rest <;> try exact pure_sepConj_elim_left False.elim
  apply pure_sepConj_elim_left; intro $h:ident))

private theorem ptsTo_encodeLE_w32 (p : BitVec 64) (v : BitVec 32) :
    ptsTo p .full (Val.encodeLE MemW.w32 (Val.int W.w32 v)) = ptsToU32 p .full v := rfl

private theorem ptsTo_encodeLE_w64 (p : BitVec 64) (v : BitVec 64) :
    ptsTo p .full (Val.encodeLE MemW.w64 (Val.int W.w64 v)) = ptsToU64 p .full v := rfl

private theorem ptsTo_encodeLE_w128 (p : BitVec 64) (v : BitVec 128) :
    ptsTo p .full (Val.encodeLE MemW.w128 (Val.v128 v)) = ptsToU128 p .full v := rfl

/-! ## 1. `bupd` Absorption & Resource Helpers -/

/-- `bFloatRoundExit` (`b302`) absorbs `|==>` because it reaches a `.store` along pure steps. -/
public theorem coreFpWpBlk_bFloatRoundExit_bupd
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp} {args : List Val} :
    |==> CoreFpWpBlk onExit symAddr sc vc ab post bFloatRoundExit args ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bFloatRoundExit args := by
  unfold CoreFpWpBlk
  exact wpBlockTerm_bupd_of_absorbs_false (A := arm64V4Arch)
    (fn := zigPrintfCore_l2) (blkId := bFloatRoundExit) (fuel := 1) (by decide)

private theorem coreFpWpBlk_b273_bupd
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp} {args : List Val} :
    |==> CoreFpWpBlk onExit symAddr sc vc ab post 273 args ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 273 args := by
  unfold CoreFpWpBlk
  exact wpBlockTerm_bupd_of_absorbs_false (A := arm64V4Arch)
    (fn := zigPrintfCore_l2) (blkId := 273) (fuel := 1) (by decide)

private theorem coreFpWpBlk_b250_bupd
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp} {args : List Val} :
    |==> CoreFpWpBlk onExit symAddr sc vc ab post 250 args ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 250 args := by
  unfold CoreFpWpBlk
  exact wpBlockTerm_bupd_of_absorbs_false (A := arm64V4Arch)
    (fn := zigPrintfCore_l2) (blkId := 250) (fuel := 1) (by decide)

/-- Convert `%f` underflow ownership `BigBufOwnEmptySentinel` into `BigBufOwn` with `[sentinel]`
    at slot `aIdx`, matching `ZigFmtFpRoundTail`'s separate `zRawIdx` / `zMemIdx` representation. -/
public theorem bigBufOwnEmptySentinel_to_bigBufOwn
    (bigBase : BitVec 64) (rIdx aIdx : Nat) (sentinel : BitVec 32) :
    BigBufOwnEmptySentinel bigBase rIdx aIdx sentinel ⊢
      ⌜rIdx ≤ aIdx ∧ aIdx < 1844⌝ ∗ BigBufOwn bigBase rIdx aIdx (aIdx + 1) [sentinel] := by
  unfold BigBufOwnEmptySentinel BigBufOwn
  refine pure_sepConj_elim_left fun ⟨hLe, hLt⟩ => ?_
  have hMin : min aIdx rIdx = rIdx := Nat.min_eq_right hLe
  have hNe : ¬ (aIdx + 1 = aIdx ∧ aIdx < 1844) := by omega
  simp only [hMin, ptsToU32Array_singleton, hNe, ↓reduceIte]
  refine pure_sepConj_intro_left ⟨hLe, hLt⟩ ?_
  refine pure_sepConj_intro_left ⟨by omega, by omega, by omega, by simp⟩ ?_
  sep_perm

private theorem uninit16_split8 (p : BitVec 64) :
    ptsToUninit p 16 ⊢ ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 :=
  spatial_ptsToUninit_carve_prefix rfl rfl (by omega) (by omega)

private theorem uninit8_split4 (p : BitVec 64) :
    ptsToUninit p 8 ⊢ ptsToUninit p 4 ∗ ptsToUninit (p + 4#64) 4 :=
  spatial_ptsToUninit_carve_prefix rfl rfl (by omega) (by omega)

private theorem uninit_merge_16_8 (p : BitVec 64) :
    (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8) ⊢ ptsToUninit p 16 :=
  AtomSep.IPM.EnvsEntails.ptsToUninit_merge_entails rfl (by omega)

private theorem uninit_merge_8_4 (p : BitVec 64) :
    (ptsToUninit p 4 ∗ ptsToUninit (p + 4#64) 4) ⊢ ptsToUninit p 8 :=
  AtomSep.IPM.EnvsEntails.ptsToUninit_merge_entails rfl (by omega)

private theorem uninit_merge_16_4_12 (p : BitVec 64) :
    (ptsToUninit p 4 ∗ ptsToUninit (p + 4#64) 12) ⊢ ptsToUninit p 16 :=
  AtomSep.IPM.EnvsEntails.ptsToUninit_merge_entails rfl (by omega)

private theorem reclaim_u32_uninit12 (p : BitVec 64) (v : BitVec 32) :
    (ptsToU32 p .full v ∗ ptsToUninit (p + 4#64) 12) ⊢ |==> ptsToUninit p 16 :=
  Entails.trans (sepConj_mono (AtomSep.ptsToU32_to_uninit p v) (Entails.refl _))
    (Entails.trans (bupd_frame_r _ _) (bupd_mono (uninit_merge_16_4_12 p)))

private theorem reclaim_u64_uninit8 (p : BitVec 64) (v : BitVec 64) :
    (ptsToU64 p .full v ∗ ptsToUninit (p + 8#64) 8) ⊢ |==> ptsToUninit p 16 :=
  Entails.trans (sepConj_mono (AtomSep.ptsToU64_to_uninit p v) (Entails.refl _))
    (Entails.trans (bupd_frame_r _ _) (bupd_mono (uninit_merge_16_8 p)))

private theorem reclaim_u64_pair (p : BitVec 64) (a b : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) ⊢ |==> ptsToUninit p 16 :=
  Entails.trans
    (bupd_pair (AtomSep.ptsToU64_to_uninit p a) (AtomSep.ptsToU64_to_uninit (p + 8#64) b))
    (bupd_mono (uninit_merge_16_8 p))

private theorem reclaim_u32_pair (p : BitVec 64) (a b : BitVec 32) :
    (ptsToU32 p .full a ∗ ptsToU32 (p + 4#64) .full b) ⊢ |==> ptsToUninit p 8 :=
  Entails.trans
    (bupd_pair (AtomSep.ptsToU32_to_uninit p a) (AtomSep.ptsToU32_to_uninit (p + 4#64) b))
    (bupd_mono (uninit_merge_8_4 p))

private theorem reclaim_u128 (p : BitVec 64) (v : BitVec 128) :
    ptsToU128 p .full v ⊢ |==> ptsToUninit p 16 :=
  AtomSep.IPM.EnvsEntails.ptsToU128_uninit_of_full p v

/-- Reclaim the `b250`-spilled scratch slots back into `FloatRoundScratch ab`. -/
private theorem reclaim_round_scratch (ab : AllocaId → BitVec 64)
    (dBase q9Val dPtr : BitVec 64) (limbD xVal remVal : BitVec 32) (rnd : BitVec 128) :
    (ptsToU64 (ab 0) .full dBase ∗ ptsToU64 (ab 0 + 8#64) .full q9Val ∗
      ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToU32 (ab 0 + 44#64) .full limbD ∗
      ptsToU32 (ab 0 + 48#64) .full xVal ∗ ptsToU32 (ab 0 + 52#64) .full remVal ∗
      ptsToU64 (ab 0 + 112#64) .full dPtr ∗ ptsToU128 (ab 0 + 288#64) .full rnd) ⊢
      |==> FloatRoundScratch ab := by
  unfold FloatRoundScratch
  have h0 : (ptsToU64 (ab 0) .full dBase ∗ ptsToU64 (ab 0 + 8#64) .full q9Val) ⊢
      |==> ptsToUninit (ab 0) 16 := by
    have h := reclaim_u64_pair (ab 0) dBase q9Val
    simpa [BitVec.add_zero] using h
  have h48 : (ptsToU32 (ab 0 + 48#64) .full xVal ∗ ptsToU32 (ab 0 + 52#64) .full remVal) ⊢
      |==> ptsToUninit (ab 0 + 48#64) 8 := by
    have h := reclaim_u32_pair (ab 0 + 48#64) xVal remVal
    simpa [BitVec.add_assoc] using h
  have h44 := AtomSep.ptsToU32_to_uninit (ab 0 + 44#64) limbD
  have h112 := AtomSep.ptsToU64_to_uninit (ab 0 + 112#64) dPtr
  have h288 := reclaim_u128 (ab 0 + 288#64) rnd
  have hAll :=
    bupd_pair h0
      (bupd_pair (bupd_intro (ptsToUninit (ab 0 + 16#64) 16))
        (bupd_pair h44 (bupd_pair h48 (bupd_pair h112 h288))))
  refine Entails.trans (by sep_perm) (Entails.trans hAll (bupd_mono (by sep_perm)))

/-- Opaque rest of `FloatPrologueConst` excluding `+144`, `+160`, `+176`. -/
private def FloatPrologueRest (ab : AllocaId → BitVec 64) (nlArgAddr nlTypeAddr : BitVec 64) :
    SepProp :=
  ptsToU64 (ab 0 + 136#64) .full (ab 0 + 464#64 - 0x10000#64) ∗
  ptsToUninit (ab 0 + 192#64) 4 ∗
  ptsToU32 (ab 0 + 196#64) .full 1000000000#32 ∗
  ptsToU64 (ab 0 + 200#64) .full (ab 0 + 426#64) ∗
  ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
  ptsToU64 (ab 0 + 232#64) .full nlTypeAddr ∗
  ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
  ptsToU64 (ab 0 + 248#64) .full nlArgAddr ∗
  ptsToUninit (ab 0 + 264#64) 4 ∗
  ptsToU128 (ab 0 + 272#64) .full zigCst16Off0Val

private theorem floatPrologueConst_split (ab : AllocaId → BitVec 64)
    (nlArgAddr nlTypeAddr : BitVec 64) :
    FloatPrologueConst ab nlArgAddr nlTypeAddr ⊢
      ptsToU128 (ab 0 + 144#64) .full zigCst16Off30Val ∗
      ptsToU128 (ab 0 + 160#64) .full zigCst16Off20Val ∗
      ptsToU128 (ab 0 + 176#64) .full zigCst16Off10Val ∗
      FloatPrologueRest ab nlArgAddr nlTypeAddr := by
  unfold FloatPrologueConst FloatPrologueRest; sep_perm

private theorem floatPrologueConst_merge (ab : AllocaId → BitVec 64)
    (nlArgAddr nlTypeAddr : BitVec 64) :
    (ptsToU128 (ab 0 + 144#64) .full zigCst16Off30Val ∗
      ptsToU128 (ab 0 + 160#64) .full zigCst16Off20Val ∗
      ptsToU128 (ab 0 + 176#64) .full zigCst16Off10Val ∗
      FloatPrologueRest ab nlArgAddr nlTypeAddr) ⊢
      FloatPrologueConst ab nlArgAddr nlTypeAddr := by
  unfold FloatPrologueConst FloatPrologueRest; sep_perm

/-! ## 2. Pure Arithmetic & Model Helpers -/

private theorem bv32_ofInt_eq_ofNat (n : Nat) :
    BitVec.ofInt 32 (Int.ofNat n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat]

private theorem bv64_ofInt_eq_ofNat (n : Nat) :
    BitVec.ofInt 64 (Int.ofNat n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat]

private theorem bv_ofInt_sub (w : Nat) (a b : Int) :
    BitVec.ofInt w a - BitVec.ofInt w b = BitVec.ofInt w (a - b) := by
  rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
  exact congrArg (BitVec.ofInt w) (by omega)

private theorem bv64_zext32_ofNat (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [show (BitVec.ofNat 32 n).zeroExtend 64 = (BitVec.ofNat 32 n).setWidth 64 from rfl,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem list_mem_set {α : Type _} {xs : List α} {i : Nat} {v w : α}
    (hw : w ∈ xs.set i v) : w ∈ xs ∨ w = v := by
  rcases List.mem_iff_getElem.mp hw with ⟨j, hj, rfl⟩
  rw [List.length_set] at hj
  by_cases hEq : i = j
  · subst hEq; right; simp
  · left; rw [List.getElem_set_ne hEq]; exact List.getElem_mem hj

private theorem bv64_sext32_ofInt (z : Int) (hLo : -(2 ^ 31 : Int) ≤ z) (hHi : z < 2 ^ 31) :
    (BitVec.ofInt 32 z).signExtend 64 = BitVec.ofInt 64 z := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  have h1 : z.bmod (2 ^ 32) = z := Int.bmod_eq_of_le (by omega) (by omega)
  have h2 : z.bmod (2 ^ 64) = z := Int.bmod_eq_of_le (by omega) (by omega)
  rw [h1, h2]

private theorem bv64_trunc32_ofInt (z : Int) :
    (BitVec.ofInt 64 z).truncate 32 = BitVec.ofInt 32 z := by
  apply BitVec.eq_of_toNat_eq
  change ((BitVec.ofInt 64 z).toNat % 2 ^ 32) = (BitVec.ofInt 32 z).toNat
  simp only [BitVec.toNat_ofInt]
  have h64 : ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) := by decide
  have h32 : ((2 ^ 32 : Nat) : Int) = (2 ^ 32 : Int) := by decide
  rw [h64, h32]
  have hnn : 0 ≤ z % (2 ^ 64 : Int) := Int.emod_nonneg z (by decide)
  have h1 : (z % (2 ^ 64 : Int)).toNat % 2 ^ 32 =
      ((z % (2 ^ 64 : Int)) % (2 ^ 32 : Int)).toNat := by omega
  rw [h1]
  have h : (2 ^ 32 : Int) ∣ (2 ^ 64 : Int) := ⟨2 ^ 32, by decide⟩
  rw [Int.emod_emod_of_dvd z h]

private theorem sdiv9_magic_eq (n : Nat) (hHi : n < 2 ^ 20) :
    let m : BitVec 64 :=
      ((BitVec.ofNat 32 n).signExtend 64) *
        ((BitVec.ofNat 32 954437177).signExtend 64)
    (m.sshiftRight 33) + (m >>> 63) = BitVec.ofNat 64 (n / 9) := by
  intro m
  have hM : m = BitVec.ofNat 64 (n * 954437177) := by
    dsimp [m]
    have h1 : (BitVec.ofNat 32 n).signExtend 64 = BitVec.ofNat 64 n := by
      rw [← bv32_ofInt_eq_ofNat, bv64_sext32_ofInt (Int.ofNat n) (by simp) (by simp; omega),
        bv64_ofInt_eq_ofNat]
    have h2 : (BitVec.ofNat 32 954437177).signExtend 64 = BitVec.ofNat 64 954437177 := by
      decide +kernel
    rw [h1]
    change BitVec.ofNat 64 n * (BitVec.ofNat 32 954437177).signExtend 64 = _
    rw [h2, ← BitVec.ofNat_mul]
  rw [hM]
  have hTop0 : (BitVec.ofNat 64 (n * 954437177)) >>> 63 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
    have hMod : n * 954437177 % 2 ^ 64 = n * 954437177 := Nat.mod_eq_of_lt (by omega)
    rw [hMod]; simp; omega
  rw [hTop0, BitVec.add_zero]
  have hSshr : (BitVec.ofNat 64 (n * 954437177)).sshiftRight 33 =
      BitVec.ofNat 64 ((n * 954437177) / 2 ^ 33) := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_sshiftRight]
    have hMod1 : n * 954437177 % 2 ^ 64 = n * 954437177 := Nat.mod_eq_of_lt (by omega)
    have hMod2 : (n * 954437177) / 2 ^ 33 % 2 ^ 64 = (n * 954437177) / 2 ^ 33 :=
      Nat.mod_eq_of_lt (by omega)
    have hTi : (BitVec.ofNat 64 (n * 954437177)).toInt = ((n * 954437177 : Nat) : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofNat, hMod1]
      split <;> omega
    have hTi2 : (BitVec.ofNat 64 ((n * 954437177) / 2 ^ 33)).toInt =
        (((n * 954437177) / 2 ^ 33 : Nat) : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofNat, hMod2]
      split <;> omega
    rw [hTi, hTi2, Int.shiftRight_eq_div_pow]
    exact (Int.natCast_ediv (n * 954437177) (2 ^ 33)).symm
  rw [hSshr]; congr 1; omega

private theorem fdiv9_shift (need : Int) (hLo : -147456 ≤ need) :
    let n : Nat := (need + 147456).toNat
    Int.fdiv need 9 = Int.ofNat (n / 9) - 16384 ∧
    (need - 9 * Int.fdiv need 9).toNat = n % 9 := by
  intro n
  have hn : (n : Int) = need + 147456 := by dsimp [n]; omega
  have hFdiv : Int.fdiv need 9 = ((n / 9 : Nat) : Int) - 16384 := by
    rw [Int.fdiv_eq_ediv]; simp only [show (0 : Int) ≤ 9 by omega, true_or, ↓reduceIte, Int.sub_zero]
    have hNeedEq : need = (n : Int) - 9 * 16384 := by omega
    rw [hNeedEq]; omega
  constructor
  · simpa [Int.ofNat_eq_natCast] using hFdiv
  · rw [hFdiv]; omega

private theorem pow10_props (j : Nat) (hj : j ≤ 8) :
    let x : Nat := 10 ^ (9 - j)
    10 ≤ x ∧ x ≤ 1000000000 ∧ x % 2 = 0 ∧ x ∣ 1000000000 := by
  have hCase : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases hCase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem baseD_add_x_le_BASE (limbD j : Nat) (hLt : limbD < 1000000000) (hj : j ≤ 8) :
    let x := 10 ^ (9 - j)
    (limbD - limbD % x) + x ≤ FmtFp.BASE := by
  intro x
  have ⟨h10, _, _, hDvd⟩ := pow10_props j hj
  rcases hDvd with ⟨k, hk⟩
  have hDivMod : (limbD / x) * x + limbD % x = limbD := by
    have := Nat.div_add_mod limbD x; rw [Nat.mul_comm] at this; exact this
  have hSub : limbD - limbD % x = (limbD / x) * x := by omega
  rw [hSub]
  have hMulComm : k * x = 1000000000 := by rw [Nat.mul_comm]; exact hk.symm
  have hQ : limbD / x < k := by
    refine Nat.lt_of_not_le fun hGe => ?_
    have h1 : k * x ≤ (limbD / x) * x := Nat.mul_le_mul_right x hGe
    omega
  have h1 : (limbD / x + 1) * x ≤ k * x := Nat.mul_le_mul_right x (by omega)
  have h2 : (limbD / x) * x + x = (limbD / x + 1) * x := by rw [Nat.add_mul, Nat.one_mul]
  simp only [FmtFp.BASE]
  omega

private theorem sumIfZeroA_of_roundUp (limbD j : Nat) (hj : j ≤ 8)
    (hLtHalf : limbD < 500000000) (hGeHalf : 10 ^ (9 - j) / 2 ≤ limbD % 10 ^ (9 - j)) :
    (limbD - limbD % 10 ^ (9 - j)) + 10 ^ (9 - j) ≤ 999999999 := by
  by_cases hj0 : j = 0
  · subst hj0
    have hMod : limbD % 1000000000 = limbD := Nat.mod_eq_of_lt (by omega)
    simp only [Nat.sub_zero] at hGeHalf
    omega
  · have hXLe : 10 ^ (9 - j) ≤ 100000000 := by
      have hCase : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
      rcases hCase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    omega

private theorem floorLog10Limb_le_8 (v : Nat) (_hv : v < 1000000000) :
    FmtFp.floorLog10Limb v ≤ 8 := by
  unfold FmtFp.floorLog10Limb
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> omega

private theorem floorLog10Limb_mono {a b : Nat} (hab : a ≤ b) :
    FmtFp.floorLog10Limb a ≤ FmtFp.floorLog10Limb b := by
  unfold FmtFp.floorLog10Limb
  by_cases h1 : b < 10
  · have : a < 10 := by omega
    simp [h1, this]
  · by_cases h2 : b < 100
    · have : a < 100 := by omega
      simp only [h1, h2, ↓reduceIte]; repeat (first | omega | split)
    · by_cases h3 : b < 1000
      · have : a < 1000 := by omega
        simp only [h1, h2, h3, ↓reduceIte]; repeat (first | omega | split)
      · by_cases h4 : b < 10000
        · have : a < 10000 := by omega
          simp only [h1, h2, h3, h4, ↓reduceIte]; repeat (first | omega | split)
        · by_cases h5 : b < 100000
          · have : a < 100000 := by omega
            simp only [h1, h2, h3, h4, h5, ↓reduceIte]; repeat (first | omega | split)
          · by_cases h6 : b < 1000000
            · have : a < 1000000 := by omega
              simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]; repeat (first | omega | split)
            · by_cases h7 : b < 10000000
              · have : a < 10000000 := by omega
                simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]; repeat (first | omega | split)
              · by_cases h8 : b < 100000000
                · have : a < 100000000 := by omega
                  simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte]; repeat (first | omega | split)
                · simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte]; repeat (first | omega | split)

private theorem carryProp_go_calcE_ge :
    ∀ (k aIdx rIdx : Nat) (ls : List (BitVec 32)),
      (hne : ls ≠ []) →
      (1 ≤ aIdx ∨ (ls.head hne).toNat < 500000000) →
      let res := FmtFp.carryProp.go k aIdx ls
      res.2 ≠ [] ∧ FmtFp.fmtFpCalcE aIdx rIdx ls ≤ FmtFp.fmtFpCalcE res.1 rIdx res.2
  | 0, aIdx, rIdx, ls, hne, hACarry => by
      cases ls with
      | nil => exact False.elim (hne rfl)
      | cons hd tl =>
        simp only [FmtFp.carryProp.go, List.getD_cons_zero]
        by_cases hle : hd.toNat + 1 ≤ 999999999
        · simp only [hle, ↓reduceIte, List.set_cons_zero]
          refine ⟨List.cons_ne_nil _ _, ?_⟩
          simp only [FmtFp.fmtFpCalcE, Int.ofNat_eq_natCast]
          have hToNat : (BitVec.ofNat 32 (hd.toNat + 1)).toNat = hd.toNat + 1 := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rw [hToNat]
          have hMono : FmtFp.floorLog10Limb hd.toNat ≤ FmtFp.floorLog10Limb (hd.toNat + 1) :=
            floorLog10Limb_mono (by omega)
          omega
        · simp only [hle, ↓reduceIte, List.set_cons_zero]
          refine ⟨List.cons_ne_nil _ _, ?_⟩
          have hA1 : 1 ≤ aIdx := by
            rcases hACarry with h1 | hLt
            · exact h1
            · simp only [List.head_cons] at hLt; omega
          simp only [FmtFp.fmtFpCalcE, Int.ofNat_eq_natCast]
          have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
          rw [h1]
          have hFl8 : FmtFp.floorLog10Limb hd.toNat ≤ 8 := by
            unfold FmtFp.floorLog10Limb
            split <;> try omega
            split <;> try omega
            split <;> try omega
            split <;> try omega
            split <;> try omega
            split <;> try omega
            split <;> try omega
            split <;> omega
          have hFl1 : FmtFp.floorLog10Limb 1 = 0 := by decide
          rw [hFl1]; omega
  | k + 1, aIdx, rIdx, ls, hne, hACarry => by
      cases ls with
      | nil => exact False.elim (hne rfl)
      | cons hd tl =>
        simp only [FmtFp.carryProp.go]
        by_cases hle : ((hd :: tl).getD (k + 1) 0#32).toNat + 1 ≤ 999999999
        · simp only [hle, ↓reduceIte, List.set_cons_succ]
          exact ⟨List.cons_ne_nil _ _, Int.le_refl _⟩
        · simp only [hle, ↓reduceIte, List.set_cons_succ]
          have ih := carryProp_go_calcE_ge k aIdx rIdx (hd :: tl.set k 0#32)
            (List.cons_ne_nil _ _) hACarry
          simpa only [FmtFp.fmtFpCalcE] using ih

private theorem fmtFpCalcE_ge_9x {aIdx rIdx : Nat} {ls : List (BitVec 32)} (hne : ls ≠ []) :
    9 * (Int.ofNat rIdx - Int.ofNat aIdx) ≤ FmtFp.fmtFpCalcE aIdx rIdx ls := by
  cases ls with
  | nil => exact False.elim (hne rfl)
  | cons hd tl => simp only [FmtFp.fmtFpCalcE, Int.ofNat_eq_natCast]; omega

private theorem roundUp_calcE_ge
    {rIdx aIdx dIdx xVal : Nat} {limbs : List (BitVec 32)}
    (hALeD : aIdx ≤ dIdx) (hRelLt : dIdx - aIdx < limbs.length)
    (hXPos : 0 < xVal)
    (hACarry : 1 ≤ aIdx ∨ (∀ h : limbs ≠ [], (limbs.head h).toNat < 500000000))
    (hSumIfZeroA : aIdx = 0 → dIdx = 0 →
      ((limbs.getD (dIdx - aIdx) 0#32).toNat - (limbs.getD (dIdx - aIdx) 0#32).toNat % xVal) + xVal ≤ 999999999) :
    let relD := dIdx - aIdx
    let limbD := (limbs.getD relD 0#32).toNat
    let sumD := (limbD - limbD % xVal) + xVal
    let res :=
      if sumD ≤ 999999999 then
        (aIdx, (limbs.set relD (BitVec.ofNat 32 sumD)).take (relD + 1))
      else if relD == 0 then
        (aIdx - 1, 1#32 :: (limbs.set 0 0#32).take 1)
      else
        FmtFp.carryProp aIdx ((limbs.set relD 0#32).take (relD + 1)) (relD - 1)
    res.2 ≠ [] ∧ FmtFp.fmtFpCalcE aIdx rIdx limbs ≤ FmtFp.fmtFpCalcE res.1 rIdx res.2 := by
  cases limbs with
  | nil => simp at hRelLt
  | cons hd tl =>
    dsimp only
    by_cases hSumLe :
        ((hd :: tl).getD (dIdx - aIdx) 0#32).toNat -
          ((hd :: tl).getD (dIdx - aIdx) 0#32).toNat % xVal + xVal ≤ 999999999
    · simp only [hSumLe, ↓reduceIte]
      by_cases hRel0 : dIdx - aIdx = 0
      · rw [hRel0, List.getD_cons_zero] at hSumLe
        simp only [hRel0, List.getD_cons_zero, List.set_cons_zero, Nat.zero_add, List.take_succ_cons,
          List.take_zero]
        refine ⟨List.cons_ne_nil _ _, ?_⟩
        simp only [FmtFp.fmtFpCalcE, Int.ofNat_eq_natCast]
        have hToNat : (BitVec.ofNat 32 (hd.toNat - hd.toNat % xVal + xVal)).toNat =
            hd.toNat - hd.toNat % xVal + xVal := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [hToNat]
        have hModLt : hd.toNat % xVal < xVal := Nat.mod_lt hd.toNat hXPos
        have hModLe : hd.toNat % xVal ≤ hd.toNat := Nat.mod_le hd.toNat xVal
        have hMono := floorLog10Limb_mono (by omega : hd.toNat ≤ hd.toNat - hd.toNat % xVal + xVal)
        omega
      · obtain ⟨k, hk⟩ : ∃ k, dIdx - aIdx = k + 1 := Nat.exists_eq_succ_of_ne_zero hRel0
        rw [hk]
        simp only [List.set_cons_succ, List.take_succ_cons]
        exact ⟨List.cons_ne_nil _ _, Int.le_refl _⟩
    · simp only [hSumLe, ↓reduceIte]
      by_cases hRel0 : dIdx - aIdx = 0
      · simp only [hRel0, beq_self_eq_true, ↓reduceIte]
        refine ⟨List.cons_ne_nil _ _, ?_⟩
        have hA1 : 1 ≤ aIdx := by
          by_cases hA0 : aIdx = 0
          · have hD0 : dIdx = 0 := by omega
            exact False.elim (hSumLe (hSumIfZeroA hA0 hD0))
          · omega
        simp only [FmtFp.fmtFpCalcE, Int.ofNat_eq_natCast]
        have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
        rw [h1]
        have hFl8 : FmtFp.floorLog10Limb hd.toNat ≤ 8 := by
          unfold FmtFp.floorLog10Limb
          split <;> try omega
          split <;> try omega
          split <;> try omega
          split <;> try omega
          split <;> try omega
          split <;> try omega
          split <;> try omega
          split <;> omega
        have hFl1 : FmtFp.floorLog10Limb 1 = 0 := by decide
        rw [hFl1]; omega
      · have hBeqF : (dIdx - aIdx == 0) = false := beq_eq_false_iff_ne.mpr hRel0
        simp only [hBeqF, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨k, hk⟩ : ∃ k, dIdx - aIdx = k + 1 := Nat.exists_eq_succ_of_ne_zero hRel0
        rw [hk]
        simp only [List.set_cons_succ, List.take_succ_cons, Nat.add_sub_cancel]
        have hAC : 1 ≤ aIdx ∨ ((hd :: (tl.set k 0#32).take (k + 1)).head (List.cons_ne_nil _ _)).toNat < 500000000 := by
          rcases hACarry with h1 | hLt
          · exact Or.inl h1
          · exact Or.inr (hLt (List.cons_ne_nil _ _))
        have hCp := carryProp_go_calcE_ge k aIdx rIdx (hd :: (tl.set k 0#32).take (k + 1))
          (List.cons_ne_nil _ _) hAC
        simpa only [FmtFp.carryProp, FmtFp.fmtFpCalcE] using hCp

private theorem rIdx_lt_zOutMem_of_round
    {rIdx aIdx' dIdx zOutIdx zOutMem p0 : Nat}
    {fl t tLower : BitVec 32} {ls1 : List (BitVec 32)} {e e' : Int}
    (hDec : FmtFp.isDecFloatConv t = true)
    (hTLow : tLower = t ||| 0x20#32)
    (hEGe : e ≤ e')
    (hE'Ge9 : 9 * (Int.ofNat rIdx - Int.ofNat aIdx') ≤ e')
    (hNeedD : Int.ofNat dIdx = Int.ofNat rIdx +
      Int.fdiv (Int.ofNat p0 - (if tLower == 0x66#32 then 0 else e) -
        (if tLower == 0x67#32 && decide (p0 ≠ 0) then 1 else 0)) 9 + 1)
    (hZOutEq : zOutIdx = aIdx' + (FmtFp.stripTrailingZeroLimbs ls1).length)
    (hZOutLe : zOutIdx ≤ zOutMem)
    (hDLeOut : dIdx + 1 ≤ zOutMem)
    (hOutF : ((FmtFp.fmtFpAdjustG rIdx aIdx' p0 fl t (FmtFp.stripTrailingZeroLimbs ls1) e').1 ||| 0x20#32) = 0x66#32)
    (hALeR : aIdx' ≤ rIdx)
    (hNe : FmtFp.stripTrailingZeroLimbs ls1 ≠ []) :
    rIdx < zOutMem := by
  have hDecCases : tLower = 0x65#32 ∨ tLower = 0x66#32 ∨ tLower = 0x67#32 := by
    unfold FmtFp.isDecFloatConv at hDec
    rw [← hTLow] at hDec
    simp only [Bool.or_eq_true, beq_iff_eq] at hDec
    rcases hDec with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  rcases hDecCases with hE | hF | hG
  · unfold FmtFp.fmtFpAdjustG at hOutF
    have hNeG : ((t ||| 0x20#32) != 0x67#32) = true := by rw [← hTLow, hE]; decide
    simp only [hNeG, ↓reduceIte] at hOutF
    rw [← hTLow, hE] at hOutF
    exact False.elim ((by decide : (0x65#32 : BitVec 32) ≠ 0x66#32) hOutF)
  · have hNeedNonneg : 0 ≤ Int.ofNat p0 - (if tLower == 0x66#32 then 0 else e) -
        (if tLower == 0x67#32 && decide (p0 ≠ 0) then 1 else 0) := by
      rw [hF]; simp only [beq_self_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]
      have hNeG : (0x66#32 == 0x67#32) = false := by decide
      simp only [hNeG, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; omega
    have hFdivNonneg : 0 ≤ Int.fdiv (Int.ofNat p0 - (if tLower == 0x66#32 then 0 else e) -
        (if tLower == 0x67#32 && decide (p0 ≠ 0) then 1 else 0)) 9 :=
      Int.fdiv_nonneg hNeedNonneg (by omega)
    simp only [Int.ofNat_eq_natCast] at hNeedD hFdivNonneg; omega
  · unfold FmtFp.fmtFpAdjustG at hOutF
    have hEqG : ((t ||| 0x20#32) != 0x67#32) = false := by rw [← hTLow, hG]; decide
    simp only [hEqG, Bool.false_eq_true, ↓reduceIte] at hOutF
    have hLtP1 : Int.ofNat (if p0 == 0 then 1 else p0) > e' := by
      by_cases hCond : (decide (Int.ofNat (if p0 == 0 then 1 else p0) > e') && decide (e' ≥ -4)) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        exact hCond.1
      · have hCondF : (decide (Int.ofNat (if p0 == 0 then 1 else p0) > e') && decide (e' ≥ -4)) = false :=
          Bool.eq_false_iff.mpr hCond
        simp only [hCondF, Bool.false_eq_true, ↓reduceIte] at hOutF
        have hOr65 : ((t - 2#32) ||| 0x20#32) = 0x65#32 := by
          have hOrG : (t ||| 0x20#32) = 0x67#32 := hTLow.symm.trans hG
          have hTCases : t = 0x67#32 ∨ t = 0x47#32 := by
            by_cases h5 : t.getLsbD 5 = true
            · left; apply BitVec.eq_of_getLsbD_eq; intro i hi
              have hiOr := congrArg (fun v : BitVec 32 => v.getLsbD i) hOrG
              simp only [BitVec.getLsbD_or] at hiOr
              by_cases hi5 : i = 5
              · subst hi5; simp [h5]
              · have h20 : (0x20#32 : BitVec 32).getLsbD i = false := by
                  match i with
                  | 0 | 1 | 2 | 3 | 4 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
                  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => decide
                  | 5 => exact absurd rfl hi5
                  | n + 32 => omega
                simpa [h20] using hiOr
            · right; apply BitVec.eq_of_getLsbD_eq; intro i hi
              have hiOr := congrArg (fun v : BitVec 32 => v.getLsbD i) hOrG
              simp only [BitVec.getLsbD_or] at hiOr
              by_cases hi5 : i = 5
              · subst hi5; rw [Bool.eq_false_iff.mpr h5]; decide
              · have h20 : (0x20#32 : BitVec 32).getLsbD i = false := by
                  match i with
                  | 0 | 1 | 2 | 3 | 4 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
                  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => decide
                  | 5 => exact absurd rfl hi5
                  | n + 32 => omega
                have h47 : (0x47#32 : BitVec 32).getLsbD i = (0x67#32 : BitVec 32).getLsbD i := by
                  match i with
                  | 0 | 1 | 2 | 3 | 4 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
                  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => decide
                  | 5 => exact absurd rfl hi5
                  | n + 32 => omega
                rw [h47]; simpa [h20] using hiOr
          rcases hTCases with rfl | rfl <;> decide
        split at hOutF
        · dsimp only at hOutF; rw [hOr65] at hOutF
          exact False.elim ((by decide : (0x65#32 : BitVec 32) ≠ 0x66#32) hOutF)
        · dsimp only at hOutF; rw [hOr65] at hOutF
          exact False.elim ((by decide : (0x65#32 : BitVec 32) ≠ 0x66#32) hOutF)
    by_cases hp0 : p0 = 0
    · subst hp0
      simp only [beq_self_eq_true, ↓reduceIte, Int.ofNat_eq_natCast] at hLtP1
      simp only [Int.ofNat_eq_natCast] at hE'Ge9
      have hAEqR : aIdx' = rIdx := by omega
      have hLenPos : 0 < (FmtFp.stripTrailingZeroLimbs ls1).length :=
        List.length_pos_iff.mpr hNe
      omega
    · have hBeqF : (p0 == 0) = false := beq_eq_false_iff_ne.mpr hp0
      simp only [hBeqF, Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast] at hLtP1
      have hNeedNonneg : 0 ≤ Int.ofNat p0 - (if tLower == 0x66#32 then 0 else e) -
          (if tLower == 0x67#32 && decide (p0 ≠ 0) then 1 else 0) := by
        rw [hG]
        have hNeF : (0x67#32 == 0x66#32) = false := by decide
        simp only [hNeF, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_and,
          decide_eq_true hp0, Int.ofNat_eq_natCast]
        omega
      have hFdivNonneg : 0 ≤ Int.fdiv (Int.ofNat p0 - (if tLower == 0x66#32 then 0 else e) -
          (if tLower == 0x67#32 && decide (p0 ≠ 0) then 1 else 0)) 9 :=
        Int.fdiv_nonneg hNeedNonneg (by omega)
      simp only [Int.ofNat_eq_natCast] at hNeedD hFdivNonneg; omega

private theorem dIdx_bounds_of_roundCond
    {rIdx aIdx zRawIdx p0 : Nat} {tLower : BitVec 32} {limbs : List (BitVec 32)}
    (hLimbsLt : FmtFp.LimbsLtBase limbs)
    (hNonFNonEmpty : tLower ≠ 0x66#32 → limbs = [] → aIdx ≤ rIdx)
    (hZRawEq : zRawIdx = aIdx + limbs.length)
    (hCond :
      let e0 := FmtFp.fmtFpCalcE aIdx rIdx limbs
      let need : Int :=
        Int.ofNat p0
        - (if tLower == 0x66#32 then 0 else e0)
        - (if tLower == 0x67#32 && decide (p0 ≠ 0) then 1 else 0)
      9 * (Int.ofNat zRawIdx - Int.ofNat rIdx - 1) > need) :
    let e0 := FmtFp.fmtFpCalcE aIdx rIdx limbs
    let need : Int :=
      Int.ofNat p0
      - (if tLower == 0x66#32 then 0 else e0)
      - (if tLower == 0x67#32 && decide (p0 ≠ 0) then 1 else 0)
    let dIdxInt : Int := Int.ofNat rIdx + Int.fdiv need 9 + 1
    0 ≤ dIdxInt ∧ dIdxInt.toNat < zRawIdx ∧
    (tLower ≠ 0x66#32 → aIdx ≤ dIdxInt.toNat) ∧
    (tLower = 0x66#32 → rIdx < dIdxInt.toNat) := by
  intro e0 need dIdxInt
  have hFdivEq : Int.fdiv need 9 = need / 9 := by
    rw [Int.fdiv_eq_ediv]; simp [show (0 : Int) ≤ 9 by omega]
  have hCond' : 9 * ((zRawIdx : Int) - (rIdx : Int) - 1) > need := hCond
  have hLtZ : dIdxInt < (zRawIdx : Int) := by
    have : need / 9 < (zRawIdx : Int) - (rIdx : Int) - 1 := by omega
    dsimp [dIdxInt]; rw [hFdivEq]; omega
  by_cases hF : tLower = 0x66#32
  · have hNeedEq : need = (p0 : Int) := by
      dsimp [need]; rw [hF]
      have h1 : ((0x66#32 : BitVec 32) == 0x66#32) = true := by decide
      have h2 : ((0x66#32 : BitVec 32) == 0x67#32) = false := by decide
      rw [h1, h2]; simp
    have hGe : (rIdx : Int) < dIdxInt := by
      dsimp [dIdxInt]; rw [hFdivEq, hNeedEq]; omega
    exact ⟨by omega, by omega, fun h => False.elim (h hF), fun _ => by omega⟩
  · have hBeqF : (tLower == 0x66#32) = false := beq_false_of_ne hF
    have hGSub : (if tLower == 0x67#32 && decide (p0 ≠ 0) then (1 : Int) else 0) ≤ (p0 : Int) := by
      by_cases hp : p0 = 0
      · subst hp; simp
      · split <;> omega
    cases limbs with
    | nil =>
      have hALeR := hNonFNonEmpty hF rfl
      have hE0 : e0 = 0 := rfl
      have hNeedGe : 0 ≤ need := by
        have hG := hGSub
        dsimp [need]; rw [hBeqF, hE0]
        change 0 ≤ (p0 : Int) - (if false = true then 0 else 0) -
          (if tLower == 0x67#32 && decide (p0 ≠ 0) then (1 : Int) else 0)
        simp only [Bool.false_eq_true, ↓reduceIte]; omega
      have hZ : zRawIdx = aIdx := by simpa using hZRawEq
      omega
    | cons l0 rest =>
      have hL0Lt : l0.toNat < 1000000000 := hLimbsLt l0 (List.mem_cons_self ..)
      have hLogLe := floorLog10Limb_le_8 l0.toNat hL0Lt
      have hE0 : e0 = 9 * ((rIdx : Int) - (aIdx : Int)) + (FmtFp.floorLog10Limb l0.toNat : Int) := by
        show FmtFp.fmtFpCalcE aIdx rIdx (l0 :: rest) = _
        simp [FmtFp.fmtFpCalcE]
      have hNeedGe : 9 * ((aIdx : Int) - (rIdx : Int)) - 8 ≤ need := by
        have hG := hGSub
        dsimp [need]; rw [hBeqF, hE0]
        change 9 * ((aIdx : Int) - (rIdx : Int)) - 8 ≤
          (p0 : Int) - (if false = true then 0 else 9 * ((rIdx : Int) - (aIdx : Int)) + (FmtFp.floorLog10Limb l0.toNat : Int)) -
          (if tLower == 0x67#32 && decide (p0 ≠ 0) then (1 : Int) else 0)
        simp only [Bool.false_eq_true, ↓reduceIte]; omega
      have hDivGe : (aIdx : Int) - (rIdx : Int) - 1 ≤ need / 9 := by omega
      have hDGeA : (aIdx : Int) ≤ dIdxInt := by
        dsimp [dIdxInt]; rw [hFdivEq]; omega
      exact ⟨by omega, by omega, fun _ => by omega, fun h => False.elim (hF h)⟩

private theorem bigPtr_sub65532 (bigBase : BitVec 64) (rIdx dIdx : Nat) (q9 : Int)
    (hQ9Lo : -(2 ^ 31 : Int) ≤ q9) (hQ9Hi : q9 < 2 ^ 31)
    (hDIdx : Int.ofNat dIdx = Int.ofNat rIdx + q9 - 16383) :
    (bigBase + BitVec.ofNat 64 (4 * rIdx)) +
      ((BitVec.ofInt 64 q9).truncate 32).signExtend 64 <<< 2 +
      18446744073709486084#64 =
      bigBase + BitVec.ofNat 64 (4 * dIdx) := by
  rw [bv64_trunc32_ofInt, bv64_sext32_ofInt q9 hQ9Lo hQ9Hi]
  have hShl : BitVec.ofInt 64 q9 <<< 2 = BitVec.ofInt 64 (4 * q9) := by
    have : BitVec.ofInt 64 q9 <<< 2 = BitVec.ofInt 64 q9 * 4#64 := by bv_omega
    rw [this]; show BitVec.ofInt 64 q9 * BitVec.ofInt 64 4 = BitVec.ofInt 64 (4 * q9)
    rw [← BitVec.ofInt_mul]; congr 1; omega
  have hC : (18446744073709486084#64 : BitVec 64) = BitVec.ofInt 64 (-65532) := by decide
  rw [hShl, hC, BitVec.add_assoc, BitVec.add_assoc, ← bv64_ofInt_eq_ofNat, ← bv64_ofInt_eq_ofNat,
    ← BitVec.ofInt_add, ← BitVec.ofInt_add]
  congr 2; simp only [Int.ofNat_eq_natCast] at hDIdx ⊢; omega

private theorem bigPtr_sub65528 (bigBase : BitVec 64) (rIdx dIdx : Nat) (q9 : Int)
    (hQ9Lo : -(2 ^ 31 : Int) ≤ q9) (hQ9Hi : q9 < 2 ^ 31)
    (hDIdx : Int.ofNat dIdx = Int.ofNat rIdx + q9 - 16383) :
    (bigBase + BitVec.ofNat 64 (4 * rIdx)) +
      ((BitVec.ofInt 64 q9).truncate 32).signExtend 64 <<< 2 +
      18446744073709486088#64 =
      bigBase + BitVec.ofNat 64 (4 * (dIdx + 1)) := by
  have h := bigPtr_sub65532 bigBase rIdx dIdx q9 hQ9Lo hQ9Hi hDIdx
  have hStep : (18446744073709486088#64 : BitVec 64) = 18446744073709486084#64 + 4#64 := by decide
  rw [hStep, ← BitVec.add_assoc, h, bigPtr_add4]

private theorem bigPtr_sub65536 (bigBase : BitVec 64) (rIdx dIdx : Nat) (q9 : Int)
    (hQ9Lo : -(2 ^ 31 : Int) ≤ q9) (hQ9Hi : q9 < 2 ^ 31)
    (hDIdx : Int.ofNat dIdx = Int.ofNat rIdx + q9 - 16383) (hPos : 1 ≤ dIdx) :
    ((bigBase + BitVec.ofNat 64 (4 * rIdx)) +
      ((BitVec.ofInt 64 q9).truncate 32).signExtend 64 <<< 2) +
      18446744073709486080#64 =
      bigBase + BitVec.ofNat 64 (4 * (dIdx - 1)) := by
  have h := bigPtr_sub65532 bigBase rIdx dIdx q9 hQ9Lo hQ9Hi hDIdx
  have hStep : (18446744073709486080#64 : BitVec 64) =
      18446744073709486084#64 + 18446744073709551612#64 := by decide
  rw [hStep, ← BitVec.add_assoc, h, bigPtr_sub4 bigBase dIdx hPos]

/-! ## 3. Generic `b286` / `b285` Wrappers (Handling `%f` Underflow `zRawIdx < zMemIdx`) -/

/-- `b286` wrapper allowing separate `zRawIdx ≤ zMemIdx` (covering both `BigBufOwn` and
    `BigBufOwnEmptySentinel` via `core_fp_strip_ok`). -/
private theorem core_fp_b286_any_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {sPtr fAddr cntVal fp wVal eRaw : BitVec 64} {v8 : BitVec 128}
    {t tLower fl : BitVec 32} {rIdx aIdx stopIdx zRawIdx zMemIdx p0 : Nat} {e : Int}
    {limbs memLimbs : List (BitVec 32)} {R : SepProp}
    (hDec : FmtFp.isDecFloatConv t = true)
    (hTLow : tLower = t ||| 0x20#32)
    (hRLt : rIdx ≤ 1844) (hALt : aIdx ≤ 1844) (hZRawLe : zRawIdx ≤ 1844) (hZMemLe : zMemIdx ≤ 1844)
    (hStopLt : stopIdx < zRawIdx)
    (hP0 : p0 + 16605 < 2 ^ 31) (hELo : -16604 ≤ e) (hEHi : e ≤ 16604)
    (hERaw : eRaw.truncate 32 = BitVec.ofInt 32 e)
    (hLimbsLt : FmtFp.LimbsLtBase limbs)
    (hStopRel :
      (aIdx ≤ stopIdx ∧ stopIdx + 1 = aIdx + limbs.length ∧ limbs.length ≤ memLimbs.length ∧
        memLimbs.take limbs.length = limbs ∧
        ((zRawIdx = zMemIdx ∧ zMemIdx = aIdx + memLimbs.length) ∨
          (zRawIdx = stopIdx + 1 ∧ zRawIdx ≤ zMemIdx ∧
            memLimbs = limbs ++ List.replicate (zMemIdx - zRawIdx) 0#32))) ∨
      (tLower = 0x66#32 ∧ limbs = [] ∧ rIdx ≤ stopIdx ∧ stopIdx < aIdx ∧
        zRawIdx ≤ zMemIdx ∧ zMemIdx = aIdx + memLimbs.length))
    (hEmit :
      let limbs' := FmtFp.stripTrailingZeroLimbs limbs
      let (t', p') := FmtFp.fmtFpAdjustG rIdx aIdx p0 fl t limbs' e
      ∀ (zOutIdx zOutMem : Nat) (outMemLimbs : List (BitVec 32)) (z27 : BitVec 64),
        ((zOutIdx = aIdx + limbs'.length ∧ zOutIdx ≤ zOutMem ∧ stopIdx + 1 ≤ zOutMem ∧
            zOutMem ≤ 1844 ∧
            outMemLimbs = limbs' ++ List.replicate (zOutMem - zOutIdx) 0#32) ∨
          (tLower = 0x66#32 ∧ limbs' = [] ∧ rIdx < zOutIdx ∧ zOutIdx ≤ aIdx ∧
            zOutMem = aIdx + outMemLimbs.length)) →
        zOutIdx ≤ 1844 →
        (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗
          BigBufOwn (ab 0 + 464#64) rIdx aIdx zOutMem outMemLimbs) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post bFloatRoundExit
          [.int .w64 (t'.zeroExtend 64), .int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
           .int .w64 z27, .int .w64 fp, .v128 v8,
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zOutIdx)),
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
           .int .w64 (BitVec.ofNat 64 p'),
           .int .w64 ((fl &&& FmtFp.flAltForm).zeroExtend 64),
           .int .w64 wVal, .int .w64 eRaw]) :
    (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗
      BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx memLimbs) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 286
      [.int .w64 (t.zeroExtend 64), .int .w64 (tLower.zeroExtend 64),
       .int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zRawIdx)),
       .int .w64 fp, .v128 v8,
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
       .int .w64 (BitVec.ofNat 64 p0),
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * stopIdx)),
       .int .w64 wVal, .int .w64 eRaw] := by
  by_cases hEq : zRawIdx = zMemIdx
  · subst hEq
    refine core_fp_b286_ok hDec hTLow hRLt hALt hZMemLe hStopLt hP0 hELo hEHi hERaw hLimbsLt ?_ hEmit
    rcases hStopRel with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, _, h6⟩
    · rcases h5 with ⟨_, h6⟩ | ⟨hZRawEq, _, hMemEq⟩
      · exact Or.inl ⟨h1, h2, h3, h4, h6⟩
      · have hMemLen : memLimbs.length = limbs.length := by rw [hMemEq]; simp
        exact Or.inl ⟨h1, h2, h3, h4, by omega⟩
    · exact Or.inr ⟨h1, h2, h3, h4, h6⟩
  · -- `zRawIdx < zMemIdx`: step `b286` directly into `core_fp_strip_ok` (`b287`)
    let bigBase := ab 0 + 464#64
    refine Entails.trans (by sep_perm :
      (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗ BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs) ⊢
      ((R ∗ ptsToU32 (ab 0 + 104#64) .full fl) ∗ BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs)) ?_
    apply bigBufOwn_extract_noWrap; intro hNW
    refine Entails.trans (by sep_perm :
      ((R ∗ ptsToU32 (ab 0 + 104#64) .full fl) ∗ BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs) ⊢
      (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗ BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs)) ?_
    prog_steps_block
    have hAdd : bigBase + BitVec.ofNat 64 (4 * stopIdx) + 4#64 =
        bigBase + BitVec.ofNat 64 (4 * (stopIdx + 1)) := bigPtr_add4 bigBase stopIdx
    have hSel :
        (if (bigBase + BitVec.ofNat 64 (4 * stopIdx) + 4#64).ult
              (bigBase + BitVec.ofNat 64 (4 * zRawIdx)) = true then
          bigBase + BitVec.ofNat 64 (4 * stopIdx) + 4#64
        else bigBase + BitVec.ofNat 64 (4 * zRawIdx)) =
        bigBase + BitVec.ofNat 64 (4 * (stopIdx + 1)) := by
      rw [hAdd, bigPtr_ult_iff bigBase (stopIdx + 1) zRawIdx hNW (by omega) hZRawLe]
      by_cases hS : stopIdx + 1 < zRawIdx
      · simp [hS]
      · have hEqS : stopIdx + 1 = zRawIdx := by omega
        simp [hEqS]
    change _ ⊢ CoreFpWpBlk _ _ _ _ _ _ bFloatAfterRound _
    dsimp only [bigBase] at hSel
    rw [hSel]
    rcases hStopRel with ⟨h1, h2, _, _, h5⟩ | ⟨hF, hNil, hRLe, hStopLtA, _, hZMemEq⟩
    · rcases h5 with ⟨hEq', _⟩ | ⟨hZRawEq, hZLeMem, hMemEq⟩
      · exact False.elim (hEq hEq')
      · refine core_fp_strip_ok hDec hTLow hRLt hALt (by omega) hP0 hELo hEHi hERaw hLimbsLt
          (Or.inl ⟨h2, by omega, by rw [← hZRawEq]; exact hMemEq⟩) ?_
        dsimp only; intro zOutIdx zOutMem outMemLimbs z27 hRel hOutLe
        refine hEmit zOutIdx zOutMem outMemLimbs z27 ?_ hOutLe
        rcases hRel with ⟨hZ1, hZ2, hZ3, _, hZ5, hZ6⟩ | hR
        · exact Or.inl ⟨hZ1, hZ2, hZ3, hZ5, hZ6⟩
        · exact Or.inr hR
    · refine core_fp_strip_ok hDec hTLow hRLt hALt (by omega) hP0 hELo hEHi hERaw hLimbsLt
        (Or.inr ⟨hF, hNil, by omega, by omega, hZMemEq⟩) ?_
      dsimp only; intro zOutIdx zOutMem outMemLimbs z27 hRel hOutLe
      refine hEmit zOutIdx zOutMem outMemLimbs z27 ?_ hOutLe
      rcases hRel with ⟨hZ1, hZ2, hZ3, _, hZ5, hZ6⟩ | hR
      · exact Or.inl ⟨hZ1, hZ2, hZ3, hZ5, hZ6⟩
      · exact Or.inr hR

/-- `b285` wrapper allowing separate `zRawIdx ≤ zMemIdx`. -/
private theorem core_fp_b285_any_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {sPtr fAddr cntVal fp wVal eRaw : BitVec 64} {v8 : BitVec 128}
    {t tLower fl : BitVec 32} {rIdx aIdx dIdx zRawIdx zMemIdx p0 : Nat} {e : Int}
    {limbs memLimbs : List (BitVec 32)} {R : SepProp}
    (hDec : FmtFp.isDecFloatConv t = true)
    (hTLow : tLower = t ||| 0x20#32)
    (hRLt : rIdx ≤ 1844) (hALt : aIdx ≤ 1844) (hZRawLe : zRawIdx ≤ 1844) (hZMemLe : zMemIdx ≤ 1844)
    (hDLt : dIdx < zRawIdx)
    (hP0 : p0 + 16605 < 2 ^ 31) (hELo : -16604 ≤ e) (hEHi : e ≤ 16604)
    (hERaw : eRaw.truncate 32 = BitVec.ofInt 32 e)
    (hLimbsLt : FmtFp.LimbsLtBase limbs)
    (hStopRel :
      (aIdx ≤ dIdx ∧ dIdx + 1 = aIdx + limbs.length ∧ limbs.length ≤ memLimbs.length ∧
        memLimbs.take limbs.length = limbs ∧ zRawIdx = zMemIdx ∧ zMemIdx = aIdx + memLimbs.length) ∨
      (tLower = 0x66#32 ∧ limbs = [] ∧ rIdx ≤ dIdx ∧ dIdx < aIdx ∧
        zRawIdx ≤ zMemIdx ∧ zMemIdx = aIdx + memLimbs.length))
    (hEmit :
      let limbs' := FmtFp.stripTrailingZeroLimbs limbs
      let (t', p') := FmtFp.fmtFpAdjustG rIdx aIdx p0 fl t limbs' e
      ∀ (zOutIdx zOutMem : Nat) (outMemLimbs : List (BitVec 32)) (z27 : BitVec 64),
        ((zOutIdx = aIdx + limbs'.length ∧ zOutIdx ≤ zOutMem ∧ dIdx + 1 ≤ zOutMem ∧
            zOutMem ≤ 1844 ∧
            outMemLimbs = limbs' ++ List.replicate (zOutMem - zOutIdx) 0#32) ∨
          (tLower = 0x66#32 ∧ limbs' = [] ∧ rIdx < zOutIdx ∧ zOutIdx ≤ aIdx ∧
            zOutMem = aIdx + outMemLimbs.length)) →
        zOutIdx ≤ 1844 →
        (R ∗ ptsToU32 (ab 0 + 96#64) .full t ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗
          ptsToU32 (ab 0 + 108#64) .full tLower ∗
          ptsToU64 (ab 0 + 112#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * dIdx)) ∗
          BigBufOwn (ab 0 + 464#64) rIdx aIdx zOutMem outMemLimbs) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post bFloatRoundExit
          [.int .w64 (t'.zeroExtend 64), .int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
           .int .w64 z27, .int .w64 fp, .v128 v8,
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zOutIdx)),
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
           .int .w64 (BitVec.ofNat 64 p'),
           .int .w64 ((fl &&& FmtFp.flAltForm).zeroExtend 64),
           .int .w64 wVal, .int .w64 eRaw]) :
    (R ∗ ptsToU32 (ab 0 + 96#64) .full t ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗
      ptsToU32 (ab 0 + 108#64) .full tLower ∗
      ptsToU64 (ab 0 + 112#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * dIdx)) ∗
      BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx memLimbs) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 285
      [.int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zRawIdx)),
       .int .w64 fp, .v128 v8,
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
       .int .w64 (BitVec.ofNat 64 p0), .int .w64 wVal, .int .w64 eRaw] := by
  by_cases hEq : zRawIdx = zMemIdx
  · subst hEq
    refine core_fp_b285_ok hDec hTLow hRLt hALt hZMemLe hDLt hP0 hELo hEHi hERaw hLimbsLt ?_ hEmit
    rcases hStopRel with ⟨h1, h2, h3, h4, _, h6⟩ | ⟨h1, h2, h3, h4, _, h6⟩
    · exact Or.inl ⟨h1, h2, h3, h4, h6⟩
    · exact Or.inr ⟨h1, h2, h3, h4, h6⟩
  · prog_steps_block
    have hStopRel286 :
        (aIdx ≤ dIdx ∧ dIdx + 1 = aIdx + limbs.length ∧ limbs.length ≤ memLimbs.length ∧
          memLimbs.take limbs.length = limbs ∧
          ((zRawIdx = zMemIdx ∧ zMemIdx = aIdx + memLimbs.length) ∨
            (zRawIdx = dIdx + 1 ∧ zRawIdx ≤ zMemIdx ∧
              memLimbs = limbs ++ List.replicate (zMemIdx - zRawIdx) 0#32))) ∨
        (tLower = 0x66#32 ∧ limbs = [] ∧ rIdx ≤ dIdx ∧ dIdx < aIdx ∧
          zRawIdx ≤ zMemIdx ∧ zMemIdx = aIdx + memLimbs.length) := by
      rcases hStopRel with ⟨h1, h2, h3, h4, h5, h6⟩ | hR
      · exact Or.inl ⟨h1, h2, h3, h4, Or.inl ⟨h5, h6⟩⟩
      · exact Or.inr hR
    refine Entails.trans (by sep_perm)
      (core_fp_b286_any_ok (fl := fl) (R := R ∗ ptsToU32 (ab 0 + 96#64) .full t ∗
          ptsToU32 (ab 0 + 108#64) .full tLower ∗
          ptsToU64 (ab 0 + 112#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * dIdx)))
        hDec hTLow hRLt hALt hZRawLe hZMemLe hDLt hP0 hELo hEHi hERaw hLimbsLt hStopRel286 ?_)
    dsimp only; intro zOutIdx zOutMem outMemLimbs z27 hRel hOutLe
    exact Entails.trans (by sep_perm) (hEmit zOutIdx zOutMem outMemLimbs z27 hRel hOutLe)

/-! ## 4. Part 2b: `b274`, `b273`, `b272`, `b271`, `b256`/`b267`/`b270`, `b266`, `b255` -/

/-- Expected `round` F128 value for `(isNeg, odd)`. -/
private def rneRoundVal (isNeg odd : Bool) : BitVec 128 :=
  if isNeg then (if odd then f128NegRoundOdd else f128NegRoundEven)
  else (if odd then f128RoundOdd else f128RoundEven)

/-- Expected `small` F128 value for `(isNeg, sc : Fin 3)` (`0` = 0.5, `1` = 1.0, `2` = 1.5). -/
private def rneSmallVal (isNeg : Bool) (sc : Fin 3) : BitVec 128 :=
  match sc.val with
  | 0 => if isNeg then f128NegHalf else f128Half
  | 1 => if isNeg then f128NegOne else f128One
  | _ => if isNeg then f128NegThreeHalves else f128ThreeHalves

/-- Expected `roundUp` boolean for `(odd, sc)`. -/
private def rneRoundUp (odd : Bool) (sc : Fin 3) : Bool :=
  match sc.val with
  | 0 => false
  | 1 => odd
  | _ => true

/-- `b274` (active-limb mode): store `*d = limbD - rem`, run `__addtf3(round, small)` and
    `__eqtf2(sum, round)`, and dispatch to `b285` (not round-up) or `b275` (`core_fp_round_up_ok`). -/
private theorem core_fp_b274_active_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {sPtr fAddr cntVal fp wVal eRaw prefixPtr nlArgAddr nlTypeAddr dBase : BitVec 64}
    {v8 : BitVec 128} {t tLower fl : BitVec 32} {prefixDq : Dfrac} {prefixBytes : List (BitVec 8)}
    {rIdx aIdx dIdx zRawIdx p0 xVal limbD remVal : Nat} {e q9 : Int}
    {limbs : List (BitVec 32)} {isNeg odd : Bool} {scFin : Fin 3}
    {R Slot16 Slot64 : SepProp}
    (hSlot16 : Slot16 ⊢ |==> ptsToUninit (ab 0 + 16#64) 16)
    (hSlot64 : Slot64 ⊢ |==> ptsToUninit (ab 0 + 64#64) 16)
    (hDec : FmtFp.isDecFloatConv t = true)
    (hTLow : tLower = t ||| 0x20#32)
    (hRLt : rIdx ≤ 1844) (hALt : aIdx ≤ 1844) (hZRawLe : zRawIdx ≤ 1844)
    (hDLt : dIdx < zRawIdx)
    (hQ9Lo : -(2 ^ 31 : Int) ≤ q9) (hQ9Hi : q9 < 2 ^ 31)
    (hDIdxEq : Int.ofNat dIdx = Int.ofNat rIdx + q9 - 16383)
    (hP0 : p0 + 16605 < 2 ^ 31) (hELo : -16604 ≤ e) (hEHi : e ≤ 16604)
    (hERaw : eRaw.truncate 32 = BitVec.ofInt 32 e)
    (hXLo : 10 ≤ xVal) (_hXLe : xVal ≤ FmtFp.BASE)
    (hRemLe : remVal ≤ limbD) (hLimbDLt : limbD < FmtFp.BASE)
    (hBaseDLe : (limbD - remVal) + xVal ≤ FmtFp.BASE)
    (hLimbsLt : FmtFp.LimbsLtBase limbs)
    (hHeadPos : ∀ h : limbs ≠ [], 1 ≤ (limbs.head h).toNat)
    (hACarry : 1 ≤ aIdx ∨ (∀ h : limbs ≠ [], (limbs.head h).toNat < 500000000))
    (hSumIfZeroA : aIdx = 0 → dIdx = 0 → rneRoundUp odd scFin = true →
      (limbD - remVal) + xVal ≤ 999999999)
    (hALeD : aIdx ≤ dIdx) (hZRawEq : zRawIdx = aIdx + limbs.length)
    (hEmitDown :
      rneRoundUp odd scFin = false →
      let baseD := limbD - remVal
      let relD := dIdx - aIdx
      let ls' := FmtFp.stripTrailingZeroLimbs ((limbs.set relD (BitVec.ofNat 32 baseD)).take (relD + 1))
      let (t', p') := FmtFp.fmtFpAdjustG rIdx aIdx p0 fl t ls' e
      ∀ (zOutIdx zOutMem : Nat) (outMemLimbs : List (BitVec 32))
        (z27 e'Raw : BitVec 64) (v8' : BitVec 128),
        e'Raw.truncate 32 = BitVec.ofInt 32 e →
        v8'.truncate 64 = v8.truncate 64 →
        ((zOutIdx = aIdx + ls'.length ∧ zOutIdx ≤ zOutMem ∧ dIdx + 1 ≤ zOutMem ∧
            zOutMem ≤ 1844 ∧
            outMemLimbs = ls' ++ List.replicate (zOutMem - zOutIdx) 0#32) ∨
          (tLower = 0x66#32 ∧ ls' = [] ∧ rIdx < zOutIdx ∧ zOutIdx ≤ aIdx ∧
            zOutMem = aIdx + outMemLimbs.length)) →
        zOutIdx ≤ 1844 →
        (R ∗ FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
          FloatRoundScratch ab ∗ ptsToUninit (ab 0 + 64#64) 16 ∗
          FloatRoundReadOnly ab rIdx prefixPtr t fl tLower ∗
          ptsTo prefixPtr prefixDq prefixBytes ∗
          BigBufOwn (ab 0 + 464#64) rIdx aIdx zOutMem outMemLimbs) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post bFloatRoundExit
          [.int .w64 (t'.zeroExtend 64), .int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
           .int .w64 z27, .int .w64 fp, .v128 v8',
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zOutIdx)),
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
           .int .w64 (BitVec.ofNat 64 p'),
           .int .w64 ((fl &&& FmtFp.flAltForm).zeroExtend 64),
           .int .w64 wVal, .int .w64 e'Raw])
    (hEmitUp :
      rneRoundUp odd scFin = true →
      let baseD := limbD - remVal
      let relD := dIdx - aIdx
      let sumD := baseD + xVal
      let (aIdx', ls1) :=
        if sumD ≤ 999999999 then
          (aIdx, (limbs.set relD (BitVec.ofNat 32 sumD)).take (relD + 1))
        else if relD == 0 then
          (aIdx - 1, 1#32 :: (limbs.set 0 0#32).take 1)
        else
          FmtFp.carryProp aIdx ((limbs.set relD 0#32).take (relD + 1)) (relD - 1)
      let e' := FmtFp.fmtFpCalcE aIdx' rIdx ls1
      let ls' := FmtFp.stripTrailingZeroLimbs ls1
      let (t', p') := FmtFp.fmtFpAdjustG rIdx aIdx' p0 fl t ls' e'
      ∀ (zOutIdx zOutMem : Nat) (outMemLimbs : List (BitVec 32))
        (z27 e'Raw : BitVec 64) (v8' : BitVec 128),
        e'Raw.truncate 32 = BitVec.ofInt 32 e' →
        v8'.truncate 64 = v8.truncate 64 →
        ((zOutIdx = aIdx' + ls'.length ∧ zOutIdx ≤ zOutMem ∧ dIdx + 1 ≤ zOutMem ∧
            zOutMem ≤ 1844 ∧
            outMemLimbs = ls' ++ List.replicate (zOutMem - zOutIdx) 0#32) ∨
          (tLower = 0x66#32 ∧ ls' = [] ∧ rIdx < zOutIdx ∧ zOutIdx ≤ aIdx' ∧
            zOutMem = aIdx' + outMemLimbs.length)) →
        zOutIdx ≤ 1844 →
        (R ∗ FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
          FloatRoundScratch ab ∗ ptsToUninit (ab 0 + 64#64) 16 ∗
          FloatRoundReadOnly ab rIdx prefixPtr t fl tLower ∗
          ptsTo prefixPtr prefixDq prefixBytes ∗
          BigBufOwn (ab 0 + 464#64) rIdx aIdx' zOutMem outMemLimbs) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post bFloatRoundExit
          [.int .w64 (t'.zeroExtend 64), .int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
           .int .w64 z27, .int .w64 fp, .v128 v8',
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zOutIdx)),
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx')),
           .int .w64 (BitVec.ofNat 64 p'),
           .int .w64 ((fl &&& FmtFp.flAltForm).zeroExtend 64),
           .int .w64 wVal, .int .w64 e'Raw]) :
    (R ∗ FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
      FloatRoundReadOnly ab rIdx prefixPtr t fl tLower ∗
      ptsTo prefixPtr prefixDq prefixBytes ∗
      ptsToU64 (ab 0) .full dBase ∗
      ptsToU64 (ab 0 + 8#64) .full (BitVec.ofInt 64 q9) ∗
      Slot16 ∗
      ptsToU32 (ab 0 + 44#64) .full (BitVec.ofNat 32 limbD) ∗
      ptsToU32 (ab 0 + 48#64) .full (BitVec.ofNat 32 xVal) ∗
      ptsToU32 (ab 0 + 52#64) .full (BitVec.ofNat 32 remVal) ∗
      Slot64 ∗
      ptsToU64 (ab 0 + 112#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * dIdx)) ∗
      ptsToU128 (ab 0 + 288#64) .full (rneRoundVal isNeg odd) ∗
      BigBufOwn (ab 0 + 464#64) rIdx aIdx zRawIdx limbs) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 274
      [.int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zRawIdx)),
       .int .w64 fp, .v128 v8,
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
       .int .w64 (BitVec.ofNat 64 p0),
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * dIdx)),
       .int .w64 (BitVec.ofNat 64 limbD),
       .int .w64 wVal, .int .w64 eRaw, .v128 (rneSmallVal isNeg scFin)] := by
  let bigBase := ab 0 + 464#64
  let baseD := limbD - remVal
  have hSub32 : BitVec.ofNat 32 limbD - BitVec.ofNat 32 remVal = BitVec.ofNat 32 baseD := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, baseD]
    have : limbD % 2 ^ 32 = limbD := Nat.mod_eq_of_lt (by simp [FmtFp.BASE] at hLimbDLt; omega)
    have : remVal % 2 ^ 32 = remVal := Nat.mod_eq_of_lt (by simp [FmtFp.BASE] at hLimbDLt; omega)
    omega
  have hRne := f128Rne_cmp_eq isNeg odd scFin
  have hRelLt : dIdx - aIdx < limbs.length := by omega
  have hFocus := bigBufOwn_focus_limb bigBase rIdx aIdx zRawIdx limbs (dIdx - aIdx) hRelLt
  have hDPtr : bigBase + BitVec.ofNat 64 (4 * (aIdx + (dIdx - aIdx))) =
      bigBase + BitVec.ofNat 64 (4 * dIdx) := by congr 2; omega
  rw [hDPtr] at hFocus
  refine Entails.trans (by sep_perm : _ ⊢ BigBufOwn bigBase rIdx aIdx zRawIdx limbs ∗ _)
    (Entails.trans (sepConj_mono hFocus (Entails.refl _)) ?_)
  prog_steps_block
  have hStoreD :
      ((∀ₛ w : BitVec 32,
          ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full w -∗
            BigBufOwn bigBase rIdx aIdx zRawIdx (limbs.set (dIdx - aIdx) w)) ∗
        ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full (BitVec.ofNat 32 baseD)) ⊢
        BigBufOwn bigBase rIdx aIdx zRawIdx (limbs.set (dIdx - aIdx) (BitVec.ofNat 32 baseD)) :=
    Entails.trans (sepConj_mono (sepForall_elim _ (BitVec.ofNat 32 baseD)) (Entails.refl _))
      (AtomSep.sepImp_elim (Entails.refl _))
  rw [trunc32_ofNat64, hSub32]
  have hEnc :
      ptsTo (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full
        (Val.encodeLE MemW.w32 (Val.int W.w32 (BitVec.ofNat 32 baseD))) =
      ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full (BitVec.ofNat 32 baseD) := rfl
  rw [hEnc]
  refine Entails.trans (by sep_perm :
    _ ⊢ ((∀ₛ w : BitVec 32,
        ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full w -∗
          BigBufOwn bigBase rIdx aIdx zRawIdx (limbs.set (dIdx - aIdx) w)) ∗
      ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full (BitVec.ofNat 32 baseD)) ∗ _) ?_
  refine Entails.trans (sepConj_mono hStoreD (Entails.refl _)) ?_
  prog_ext_call! (printfCoreFpEnvCtx_calls_addtf3 symAddr sc vc)
  v128_ret sumV hSumEq
  have hSum : sumV = f128Add (rneRoundVal isNeg odd) (rneSmallVal isNeg scFin) :=
    f128ResultEq_eq hSumEq hRne.1
  subst hSum
  prog_steps_block
  prog_ext_call! (printfCoreFpEnvCtx_calls_eqtf2 symAddr sc vc)
  gpr_ret cmpV hCmpEq
  subst hCmpEq
  prog_steps_block
  prog_branch
  · -- `!roundUp`: branch to `b285`
    rename_i hBr
    have hNotUp : rneRoundUp odd scFin = false := by
      have hCmp : (f128CmpLe (f128Add (rneRoundVal isNeg odd) (rneSmallVal isNeg scFin))
          (rneRoundVal isNeg odd) == 0#32) = !(rneRoundUp odd scFin) := by
        have h := hRne.2
        dsimp only [rneRoundVal, rneSmallVal, rneRoundUp]
        rcases scFin with ⟨v, hv⟩
        have hCase : v = 0 ∨ v = 1 ∨ v = 2 := by omega
        rcases hCase with rfl | rfl | rfl <;> exact h
      rw [hBr] at hCmp; cases hU : rneRoundUp odd scFin <;> simp [hU] at hCmp ⊢
    let lsBase := limbs.set (dIdx - aIdx) (BitVec.ofNat 32 baseD)
    let lsCut := lsBase.take (dIdx - aIdx + 1)
    have hLsCutLt : FmtFp.LimbsLtBase lsCut := by
      intro w hw
      have hwBase := List.mem_of_mem_take hw
      rcases list_mem_set hwBase with hwIn | rfl
      · exact hLimbsLt w hwIn
      · simp only [BitVec.toNat_ofNat]
        have : baseD % 2 ^ 32 = baseD := Nat.mod_eq_of_lt (by simp [FmtFp.BASE] at hLimbDLt; omega)
        rw [this]; simp [FmtFp.BASE] at hLimbDLt ⊢; omega
    have hLenBase : lsBase.length = limbs.length := List.length_set
    have hLenCut : lsCut.length = dIdx - aIdx + 1 := by
      dsimp [lsCut]; rw [List.length_take, hLenBase]; omega
    have hStopRel : aIdx ≤ dIdx ∧ dIdx + 1 = aIdx + lsCut.length ∧
        lsCut.length ≤ lsBase.length ∧ lsBase.take lsCut.length = lsCut ∧
        zRawIdx = aIdx + lsBase.length := by
      refine ⟨hALeD, by omega, by omega, ?_, by omega⟩
      dsimp [lsCut]; rw [hLenCut]
    dsimp only [bigBase]
    unfold FloatRoundReadOnly
    refine Entails.trans (by sep_perm)
      (core_fp_b285_ok (fl := fl)
        (R := R ∗ FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
          ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 (4 * rIdx)) ∗
          ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
          ptsTo prefixPtr prefixDq prefixBytes ∗
          ptsToU64 (ab 0) .full dBase ∗
          ptsToU64 (ab 0 + 8#64) .full (BitVec.ofInt 64 q9) ∗
          Slot16 ∗
          ptsToU32 (ab 0 + 44#64) .full (BitVec.ofNat 32 limbD) ∗
          ptsToU32 (ab 0 + 48#64) .full (BitVec.ofNat 32 xVal) ∗
          ptsToU32 (ab 0 + 52#64) .full (BitVec.ofNat 32 remVal) ∗
          Slot64 ∗
          ptsToU128 (ab 0 + 288#64) .full (rneRoundVal isNeg odd))
        hDec hTLow hRLt hALt hZRawLe hDLt hP0 hELo hEHi hERaw hLsCutLt
        (Or.inl hStopRel) ?_)
    dsimp only; intro zOutIdx zOutMem outMemLimbs z27 hOutRel hOutLe
    refine Entails.trans ?_ coreFpWpBlk_bFloatRoundExit_bupd
    have h1 := bupd_pair hSlot16 hSlot64
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono h1 (Entails.refl _))
        (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
    refine Entails.trans ?_ coreFpWpBlk_bFloatRoundExit_bupd
    have hRec := reclaim_round_scratch ab dBase (BitVec.ofInt 64 q9)
      (bigBase + BitVec.ofNat 64 (4 * dIdx)) (BitVec.ofNat 32 limbD)
      (BitVec.ofNat 32 xVal) (BitVec.ofNat 32 remVal) (rneRoundVal isNeg odd)
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono hRec (Entails.refl _))
        (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
    refine Entails.trans ?_
      (hEmitDown hNotUp zOutIdx zOutMem outMemLimbs z27 eRaw _ hERaw (by bv_omega) hOutRel hOutLe)
    unfold FloatRoundReadOnly; sep_perm
  · -- `roundUp`: branch to `b275` (`core_fp_round_up_ok`)
    rename_i hBr
    have hBr' : (f128CmpLe (f128Add (rneRoundVal isNeg odd) (rneSmallVal isNeg scFin))
        (rneRoundVal isNeg odd) == 0#32) = false := by
      cases hEq : (f128CmpLe (f128Add (rneRoundVal isNeg odd) (rneSmallVal isNeg scFin))
          (rneRoundVal isNeg odd) == 0#32)
      · rfl
      · exact False.elim (hBr hEq)
    have hUp : rneRoundUp odd scFin = true := by
      have hCmp : (f128CmpLe (f128Add (rneRoundVal isNeg odd) (rneSmallVal isNeg scFin))
          (rneRoundVal isNeg odd) == 0#32) = !(rneRoundUp odd scFin) := by
        have h := hRne.2
        dsimp only [rneRoundVal, rneSmallVal, rneRoundUp]
        rcases scFin with ⟨v, hv⟩
        have hCase : v = 0 ∨ v = 1 ∨ v = 2 := by omega
        rcases hCase with rfl | rfl | rfl <;> exact h
      rw [hBr'] at hCmp; cases hU : rneRoundUp odd scFin <;> simp [hU] at hCmp ⊢
    have hBaseZext : (BitVec.ofNat 32 baseD).zeroExtend 64 = BitVec.ofNat 64 baseD :=
      bv64_zext32_ofNat baseD (by simp [FmtFp.BASE] at hLimbDLt; omega)
    rw [hBaseZext]
    dsimp only [bigBase]
    unfold FloatRoundReadOnly
    refine Entails.trans (by sep_perm)
      (core_fp_round_up_ok (fl := fl) (q9 := q9) (xVal := xVal) (baseD := baseD)
        (nlArgAddr := nlArgAddr) (nlTypeAddr := nlTypeAddr)
        (R := R ∗
          ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
          ptsTo prefixPtr prefixDq prefixBytes ∗
          ptsToU64 (ab 0) .full dBase ∗
          Slot16 ∗
          ptsToU32 (ab 0 + 44#64) .full (BitVec.ofNat 32 limbD) ∗
          ptsToU32 (ab 0 + 52#64) .full (BitVec.ofNat 32 remVal) ∗
          Slot64 ∗
          ptsToU128 (ab 0 + 288#64) .full (rneRoundVal isNeg odd))
        hDec hTLow hRLt hALt hZRawLe hZRawEq hALeD hDLt hQ9Lo hQ9Hi hDIdxEq hP0 hXLo
        hBaseDLe hLimbsLt hHeadPos hACarry (fun hA0 hD0 => hSumIfZeroA hA0 hD0 hUp) ?_)
    dsimp only; intro zOutIdx zOutMem outMemLimbs z27 e'Raw hE'Raw hOutRel hOutLe
    refine Entails.trans ?_ coreFpWpBlk_bFloatRoundExit_bupd
    have h1 := bupd_pair hSlot16 hSlot64
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono h1 (Entails.refl _))
        (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
    refine Entails.trans ?_ coreFpWpBlk_bFloatRoundExit_bupd
    have hRec := reclaim_round_scratch ab dBase (BitVec.ofInt 64 q9)
      (bigBase + BitVec.ofNat 64 (4 * dIdx)) (BitVec.ofNat 32 limbD)
      (BitVec.ofNat 32 xVal) (BitVec.ofNat 32 remVal) (rneRoundVal isNeg odd)
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono hRec (Entails.refl _))
        (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
    refine Entails.trans ?_
      (hEmitUp hUp zOutIdx zOutMem outMemLimbs z27 e'Raw _ hE'Raw (by bv_omega) hOutRel hOutLe)
    unfold FloatRoundReadOnly; sep_perm

/-- `b274` (`%f` zero-prefix mode): store `*d = 0`, run `__addtf3`/`__eqtf2`, dispatch to `b285`. -/
private theorem core_fp_b274_zero_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {sPtr fAddr cntVal fp wVal eRaw prefixPtr nlArgAddr nlTypeAddr dBase : BitVec 64}
    {v8 : BitVec 128} {t tLower fl : BitVec 32} {prefixDq : Dfrac} {prefixBytes : List (BitVec 8)}
    {rIdx aIdx dIdx zRawIdx zMemIdx p0 xVal : Nat} {e q9 : Int}
    {memLimbs : List (BitVec 32)} {isNeg odd : Bool} {scFin : Fin 3}
    {R Slot16 Slot64 : SepProp}
    (hSlot16 : Slot16 ⊢ |==> ptsToUninit (ab 0 + 16#64) 16)
    (hSlot64 : Slot64 ⊢ |==> ptsToUninit (ab 0 + 64#64) 16)
    (hDec : FmtFp.isDecFloatConv t = true)
    (hTLow : tLower = t ||| 0x20#32)
    (hRLt : rIdx ≤ 1844) (hALt : aIdx ≤ 1844) (hZRawLe : zRawIdx ≤ 1844) (hZMemLe : zMemIdx ≤ 1844)
    (hDLt : dIdx < zRawIdx)
    (hP0 : p0 + 16605 < 2 ^ 31) (hELo : -16604 ≤ e) (hEHi : e ≤ 16604)
    (hERaw : eRaw.truncate 32 = BitVec.ofInt 32 e)
    (hF : tLower = 0x66#32) (hRLeD : rIdx ≤ dIdx) (hDLtA : dIdx < aIdx)
    (hZRawLeMem : zRawIdx ≤ zMemIdx) (hZMemEq : zMemIdx = aIdx + memLimbs.length)
    (hSc0 : scFin.val = 0)
    (hEmit :
      let ls' := FmtFp.stripTrailingZeroLimbs []
      let (t', p') := FmtFp.fmtFpAdjustG rIdx aIdx p0 fl t ls' e
      ∀ (zOutIdx zOutMem : Nat) (outMemLimbs : List (BitVec 32))
        (z27 e'Raw : BitVec 64) (v8' : BitVec 128),
        e'Raw.truncate 32 = BitVec.ofInt 32 e →
        v8'.truncate 64 = v8.truncate 64 →
        ((zOutIdx = aIdx + ls'.length ∧ zOutIdx ≤ zOutMem ∧ dIdx + 1 ≤ zOutMem ∧
            zOutMem ≤ 1844 ∧
            outMemLimbs = ls' ++ List.replicate (zOutMem - zOutIdx) 0#32) ∨
          (tLower = 0x66#32 ∧ ls' = [] ∧ rIdx < zOutIdx ∧ zOutIdx ≤ aIdx ∧
            zOutMem = aIdx + outMemLimbs.length)) →
        zOutIdx ≤ 1844 →
        (R ∗ FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
          FloatRoundScratch ab ∗ ptsToUninit (ab 0 + 64#64) 16 ∗
          FloatRoundReadOnly ab rIdx prefixPtr t fl tLower ∗
          ptsTo prefixPtr prefixDq prefixBytes ∗
          BigBufOwn (ab 0 + 464#64) rIdx aIdx zOutMem outMemLimbs) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post bFloatRoundExit
          [.int .w64 (t'.zeroExtend 64), .int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
           .int .w64 z27, .int .w64 fp, .v128 v8',
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zOutIdx)),
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
           .int .w64 (BitVec.ofNat 64 p'),
           .int .w64 ((fl &&& FmtFp.flAltForm).zeroExtend 64),
           .int .w64 wVal, .int .w64 e'Raw]) :
    (R ∗ FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
      FloatRoundReadOnly ab rIdx prefixPtr t fl tLower ∗
      ptsTo prefixPtr prefixDq prefixBytes ∗
      ptsToU64 (ab 0) .full dBase ∗
      ptsToU64 (ab 0 + 8#64) .full (BitVec.ofInt 64 q9) ∗
      Slot16 ∗
      ptsToU32 (ab 0 + 44#64) .full 0#32 ∗
      ptsToU32 (ab 0 + 48#64) .full (BitVec.ofNat 32 xVal) ∗
      ptsToU32 (ab 0 + 52#64) .full 0#32 ∗
      Slot64 ∗
      ptsToU64 (ab 0 + 112#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * dIdx)) ∗
      ptsToU128 (ab 0 + 288#64) .full (rneRoundVal isNeg odd) ∗
      BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx memLimbs) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 274
      [.int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zRawIdx)),
       .int .w64 fp, .v128 v8,
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
       .int .w64 (BitVec.ofNat 64 p0),
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * dIdx)),
       .int .w64 0#64,
       .int .w64 wVal, .int .w64 eRaw, .v128 (rneSmallVal isNeg scFin)] := by
  let bigBase := ab 0 + 464#64
  have hRne := f128Rne_cmp_eq isNeg odd scFin
  have hFocus := bigBufOwn_focus_zero_prefix bigBase rIdx aIdx zMemIdx memLimbs dIdx (by omega) hDLtA
  refine Entails.trans (by sep_perm : _ ⊢ BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ _)
    (Entails.trans (sepConj_mono hFocus (Entails.refl _)) ?_)
  prog_steps_block
  have hZeroEnc :
      ptsTo (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full
        (Val.encodeLE MemW.w32 (Val.int W.w32 0#32)) =
      ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full 0#32 := rfl
  rw [hZeroEnc]
  refine Entails.trans (by sep_perm :
    _ ⊢ ((ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full 0#32 -∗
        BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs) ∗
      ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full 0#32) ∗ _) ?_
  refine Entails.trans (sepConj_mono (AtomSep.sepImp_elim (Entails.refl _)) (Entails.refl _)) ?_
  prog_ext_call! (printfCoreFpEnvCtx_calls_addtf3 symAddr sc vc)
  v128_ret sumV hSumEq
  have hSum : sumV = f128Add (rneRoundVal isNeg odd) (rneSmallVal isNeg scFin) :=
    f128ResultEq_eq hSumEq hRne.1
  subst hSum
  prog_steps_block
  prog_ext_call! (printfCoreFpEnvCtx_calls_eqtf2 symAddr sc vc)
  gpr_ret cmpV hCmpEq
  subst hCmpEq
  prog_steps_block
  have hCmpTrue :
      (f128CmpLe (f128Add (rneRoundVal isNeg odd) (rneSmallVal isNeg scFin))
        (rneRoundVal isNeg odd) == 0#32) = true := by
    rcases scFin with ⟨v, hv⟩
    dsimp only at hSc0; subst hSc0
    exact hRne.2
  prog_branch
  · dsimp only [bigBase]
    unfold FloatRoundReadOnly
    refine Entails.trans (by sep_perm)
      (core_fp_b285_any_ok (fl := fl) (limbs := [])
        (R := R ∗ FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
          ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 (4 * rIdx)) ∗
          ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
          ptsTo prefixPtr prefixDq prefixBytes ∗
          ptsToU64 (ab 0) .full dBase ∗
          ptsToU64 (ab 0 + 8#64) .full (BitVec.ofInt 64 q9) ∗
          Slot16 ∗
          ptsToU32 (ab 0 + 44#64) .full 0#32 ∗
          ptsToU32 (ab 0 + 48#64) .full (BitVec.ofNat 32 xVal) ∗
          ptsToU32 (ab 0 + 52#64) .full 0#32 ∗
          Slot64 ∗
          ptsToU128 (ab 0 + 288#64) .full (rneRoundVal isNeg odd))
        hDec hTLow hRLt hALt hZRawLe hZMemLe hDLt hP0 hELo hEHi hERaw
        (fun _ h => False.elim (List.not_mem_nil h))
        (Or.inr ⟨hF, rfl, hRLeD, hDLtA, hZRawLeMem, hZMemEq⟩) ?_)
    dsimp only; intro zOutIdx zOutMem outMemLimbs z27 hOutRel hOutLe
    refine Entails.trans ?_ coreFpWpBlk_bFloatRoundExit_bupd
    have h1 := bupd_pair hSlot16 hSlot64
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono h1 (Entails.refl _))
        (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
    refine Entails.trans ?_ coreFpWpBlk_bFloatRoundExit_bupd
    have hRec := reclaim_round_scratch ab dBase (BitVec.ofInt 64 q9)
      (bigBase + BitVec.ofNat 64 (4 * dIdx)) 0#32
      (BitVec.ofNat 32 xVal) 0#32 (rneRoundVal isNeg odd)
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono hRec (Entails.refl _))
        (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
    refine Entails.trans ?_
      (hEmit zOutIdx zOutMem outMemLimbs z27 eRaw _ hERaw (by bv_omega) hOutRel hOutLe)
    unfold FloatRoundReadOnly; sep_perm

/-- `b274`: store `*d = limbD - rem`, run `__addtf3(round, small)` and `__eqtf2(sum, round)`,
    and dispatch to `b285` (not round-up) or `b275` (`core_fp_round_up_ok`, round-up). -/
private theorem core_fp_b274_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {sPtr fAddr cntVal fp wVal eRaw prefixPtr nlArgAddr nlTypeAddr dBase : BitVec 64}
    {v8 : BitVec 128} {t tLower fl : BitVec 32} {prefixDq : Dfrac} {prefixBytes : List (BitVec 8)}
    {rIdx aIdx dIdx zRawIdx zMemIdx p0 xVal limbD remVal : Nat} {e q9 : Int}
    {limbs memLimbs : List (BitVec 32)} {isNeg odd : Bool} {scFin : Fin 3}
    {R Slot16 Slot64 : SepProp}
    (hSlot16 : Slot16 ⊢ |==> ptsToUninit (ab 0 + 16#64) 16)
    (hSlot64 : Slot64 ⊢ |==> ptsToUninit (ab 0 + 64#64) 16)
    (hDec : FmtFp.isDecFloatConv t = true)
    (hTLow : tLower = t ||| 0x20#32)
    (hRLt : rIdx ≤ 1844) (hALt : aIdx ≤ 1844) (hZRawLe : zRawIdx ≤ 1844) (hZMemLe : zMemIdx ≤ 1844)
    (hDLt : dIdx < zRawIdx)
    (hQ9Lo : -(2 ^ 31 : Int) ≤ q9) (hQ9Hi : q9 < 2 ^ 31)
    (hDIdxEq : Int.ofNat dIdx = Int.ofNat rIdx + q9 - 16383)
    (hP0 : p0 + 16605 < 2 ^ 31) (hELo : -16604 ≤ e) (hEHi : e ≤ 16604)
    (hERaw : eRaw.truncate 32 = BitVec.ofInt 32 e)
    (hXLo : 10 ≤ xVal) (hXLe : xVal ≤ FmtFp.BASE)
    (hRemLe : remVal ≤ limbD) (hLimbDLt : limbD < FmtFp.BASE)
    (hBaseDLe : (limbD - remVal) + xVal ≤ FmtFp.BASE)
    (hLimbsLt : FmtFp.LimbsLtBase limbs)
    (hHeadPos : ∀ h : limbs ≠ [], 1 ≤ (limbs.head h).toNat)
    (hACarry : 1 ≤ aIdx ∨ (∀ h : limbs ≠ [], (limbs.head h).toNat < 500000000))
    (hSumIfZeroA : aIdx = 0 → dIdx = 0 → rneRoundUp odd scFin = true →
      (limbD - remVal) + xVal ≤ 999999999)
    (hMode :
      (aIdx ≤ dIdx ∧ zRawIdx = aIdx + limbs.length ∧ zMemIdx = zRawIdx ∧ memLimbs = limbs ∧
        (limbs.getD (dIdx - aIdx) 0#32).toNat = limbD) ∨
      (tLower = 0x66#32 ∧ rIdx ≤ dIdx ∧ dIdx < aIdx ∧
        zRawIdx ≤ zMemIdx ∧ zMemIdx = aIdx + memLimbs.length ∧
        limbD = 0 ∧ remVal = 0 ∧ scFin.val = 0))
    (hEmit :
      let baseD := limbD - remVal
      let (aIdx', ls1, e') :=
        if dIdx < aIdx then (aIdx, [], e)
        else
          let relD := dIdx - aIdx
          if !(rneRoundUp odd scFin) then
            (aIdx, (limbs.set relD (BitVec.ofNat 32 baseD)).take (relD + 1), e)
          else
            let sumD := baseD + xVal
            let (a', l') :=
              if sumD ≤ 999999999 then
                (aIdx, (limbs.set relD (BitVec.ofNat 32 sumD)).take (relD + 1))
              else if relD == 0 then
                (aIdx - 1, 1#32 :: (limbs.set 0 0#32).take 1)
              else
                FmtFp.carryProp aIdx ((limbs.set relD 0#32).take (relD + 1)) (relD - 1)
            (a', l', FmtFp.fmtFpCalcE a' rIdx l')
      let ls' := FmtFp.stripTrailingZeroLimbs ls1
      let (t', p') := FmtFp.fmtFpAdjustG rIdx aIdx' p0 fl t ls' e'
      ∀ (zOutIdx zOutMem : Nat) (outMemLimbs : List (BitVec 32))
        (z27 e'Raw : BitVec 64) (v8' : BitVec 128),
        e'Raw.truncate 32 = BitVec.ofInt 32 e' →
        v8'.truncate 64 = v8.truncate 64 →
        ((zOutIdx = aIdx' + ls'.length ∧ zOutIdx ≤ zOutMem ∧ dIdx + 1 ≤ zOutMem ∧
            zOutMem ≤ 1844 ∧
            outMemLimbs = ls' ++ List.replicate (zOutMem - zOutIdx) 0#32) ∨
          (tLower = 0x66#32 ∧ ls' = [] ∧ rIdx < zOutIdx ∧ zOutIdx ≤ aIdx' ∧
            zOutMem = aIdx' + outMemLimbs.length)) →
        zOutIdx ≤ 1844 →
        (R ∗ FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
          FloatRoundScratch ab ∗ ptsToUninit (ab 0 + 64#64) 16 ∗
          FloatRoundReadOnly ab rIdx prefixPtr t fl tLower ∗
          ptsTo prefixPtr prefixDq prefixBytes ∗
          BigBufOwn (ab 0 + 464#64) rIdx aIdx' zOutMem outMemLimbs) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post bFloatRoundExit
          [.int .w64 (t'.zeroExtend 64), .int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
           .int .w64 z27, .int .w64 fp, .v128 v8',
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zOutIdx)),
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx')),
           .int .w64 (BitVec.ofNat 64 p'),
           .int .w64 ((fl &&& FmtFp.flAltForm).zeroExtend 64),
           .int .w64 wVal, .int .w64 e'Raw]) :
    (R ∗ FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
      FloatRoundReadOnly ab rIdx prefixPtr t fl tLower ∗
      ptsTo prefixPtr prefixDq prefixBytes ∗
      ptsToU64 (ab 0) .full dBase ∗
      ptsToU64 (ab 0 + 8#64) .full (BitVec.ofInt 64 q9) ∗
      Slot16 ∗
      ptsToU32 (ab 0 + 44#64) .full (BitVec.ofNat 32 limbD) ∗
      ptsToU32 (ab 0 + 48#64) .full (BitVec.ofNat 32 xVal) ∗
      ptsToU32 (ab 0 + 52#64) .full (BitVec.ofNat 32 remVal) ∗
      Slot64 ∗
      ptsToU64 (ab 0 + 112#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * dIdx)) ∗
      ptsToU128 (ab 0 + 288#64) .full (rneRoundVal isNeg odd) ∗
      BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx memLimbs) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 274
      [.int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zRawIdx)),
       .int .w64 fp, .v128 v8,
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
       .int .w64 (BitVec.ofNat 64 p0),
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * dIdx)),
       .int .w64 (BitVec.ofNat 64 limbD),
       .int .w64 wVal, .int .w64 eRaw, .v128 (rneSmallVal isNeg scFin)] := by
  rcases hMode with
    ⟨hALeD, hZRawEq, hZMemEq, hMemEq, _⟩ |
    ⟨hF, hRLeD, hDLtA, hZRawLeMem, hZMemEq, hLimb0, hRem0, hSc0⟩
  · subst hZMemEq; subst hMemEq
    have hNotLt : ¬ (dIdx < aIdx) := by omega
    dsimp only at hEmit
    simp only [hNotLt, ↓reduceIte] at hEmit
    exact core_fp_b274_active_ok hSlot16 hSlot64 hDec hTLow hRLt hALt hZRawLe hDLt
      hQ9Lo hQ9Hi hDIdxEq hP0 hELo hEHi hERaw hXLo hXLe hRemLe hLimbDLt hBaseDLe
      hLimbsLt hHeadPos hACarry hSumIfZeroA hALeD hZRawEq
      (fun hF => by simp only [hF, Bool.not_false, ↓reduceIte] at hEmit; exact hEmit)
      (fun hT => by simp only [hT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEmit; exact hEmit)
  · subst hLimb0; subst hRem0
    dsimp only at hEmit
    simp only [hDLtA, ↓reduceIte] at hEmit
    exact core_fp_b274_zero_ok (q9 := q9) (xVal := xVal) hSlot16 hSlot64 hDec hTLow
      hRLt hALt hZRawLe hZMemLe hDLt hP0 hELo hEHi hERaw hF hRLeD hDLtA hZRawLeMem hZMemEq hSc0 hEmit

/-- `b273`: negate `round` (`+288`) and `small` by multiplying with `__floatsitf(-1)`,
    spilling `small` at `+64..+80` and `-1.0L` at `+16..+32`, then jump to `b274`. -/
private theorem core_fp_b273_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {sPtr fAddr cntVal zPtr fp rPtr aPtr p0Reg wVal eRaw dPtr : BitVec 64}
    {v8 : BitVec 128} {limbD : BitVec 32} {odd : Bool} {scFin : Fin 3} {R : SepProp}
    (h274 :
      ∀ (v8' : BitVec 128), v8'.truncate 64 = v8.truncate 64 →
      (R ∗ ptsToU128 (ab 0 + 16#64) .full f128NegOne ∗
        ptsToU32 (ab 0 + 44#64) .full limbD ∗
        ptsToU128 (ab 0 + 64#64) .full (rneSmallVal false scFin) ∗
        ptsToU64 (ab 0 + 112#64) .full dPtr ∗
        ptsToU128 (ab 0 + 288#64) .full (rneRoundVal true odd)) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 274
        [.int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal, .int .w64 zPtr, .int .w64 fp,
         .v128 v8', .int .w64 rPtr, .int .w64 aPtr, .int .w64 p0Reg,
         .int .w64 dPtr, .int .w64 (limbD.zeroExtend 64),
         .int .w64 wVal, .int .w64 eRaw, .v128 (rneSmallVal true scFin)]) :
    (R ∗ ptsToUninit (ab 0 + 16#64) 16 ∗
      ptsToU32 (ab 0 + 44#64) .full limbD ∗
      ptsToUninit (ab 0 + 64#64) 16 ∗
      ptsToU64 (ab 0 + 112#64) .full dPtr ∗
      ptsToU128 (ab 0 + 288#64) .full (rneRoundVal false odd)) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 273
      [.int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal, .int .w64 zPtr, .int .w64 fp,
       .v128 v8, .int .w64 rPtr, .int .w64 aPtr, .int .w64 p0Reg,
       .int .w64 wVal, .int .w64 eRaw, .v128 (rneSmallVal false scFin)] := by
  prog_steps_block
  prog_ext_call! (printfCoreFpEnvCtx_calls_floatsitf symAddr sc vc)
  v128_ret negOneV hNegOne
  have hNegOneEq : negOneV = f128NegOne := by
    rw [hNegOne]; exact f128OfInt32_negOne
  subst hNegOneEq
  prog_steps_block
  simp only [BitVec.or_self]
  prog_ext_call! (printfCoreFpEnvCtx_calls_multf3 symAddr sc vc)
  · exact multf3CarryOk_negOne _
  v128_ret negRndV hNegRndEq
  have hMulRnd : f128Mul (rneRoundVal false odd) f128NegOne = rneRoundVal true odd := by
    cases odd <;> simp [rneRoundVal, f128Mul_roundEven_negOne, f128Mul_roundOdd_negOne]
  have hNotNaNRnd : f128IsNaN (rneRoundVal true odd) = false := by
    cases odd <;> decide
  have hNegRnd : negRndV = rneRoundVal true odd := by
    rw [hMulRnd] at hNegRndEq; exact f128ResultEq_eq hNegRndEq hNotNaNRnd
  subst hNegRnd
  prog_steps_block
  prog_ext_call! (printfCoreFpEnvCtx_calls_multf3 symAddr sc vc)
  · exact multf3CarryOk_negOne _
  v128_ret negSmallV hNegSmallEq
  have hMulSmall : f128Mul (rneSmallVal false scFin) f128NegOne = rneSmallVal true scFin := by
    rcases scFin with ⟨v, hv⟩
    have hCase : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases hCase with rfl | rfl | rfl <;>
      simp [rneSmallVal, f128Mul_half_negOne, f128Mul_one_negOne, f128Mul_threeHalves_negOne]
  have hNotNaNSmall : f128IsNaN (rneSmallVal true scFin) = false := by
    rcases scFin with ⟨v, hv⟩
    have hCase : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases hCase with rfl | rfl | rfl <;> (dsimp [rneSmallVal]; decide)
  have hNegSmall : negSmallV = rneSmallVal true scFin := by
    have hDecNeg1 :
        word128OfBytesLE (List.take MemW.w128.bytes (List.drop 0 (leBytes128 f128NegOne))) 0 =
          f128NegOne := by decide
    rw [hDecNeg1, hMulSmall] at hNegSmallEq
    exact f128ResultEq_eq hNegSmallEq hNotNaNSmall
  subst hNegSmall
  prog_steps_block
  simp only [BitVec.or_self]
  refine Entails.trans (by sep_perm) (h274 _ (by bv_omega))

/-- `b271 → (b274 | b272 → (b274 | b273 → b274))`: extend `small` from `double` to `binary128`
    via `__extenddftf2`, check `noPrefix` and `*prefixPtr == '-'`, and hand off to `b274`. -/
private theorem core_fp_b271_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {sPtr fAddr cntVal zPtr fp rPtr aPtr p0Reg wVal eRaw dPtr dPlus4 prefixPtr : BitVec 64}
    {v8 d0 : BitVec 128} {limbD noPrefix : BitVec 32}
    {prefixDq : Dfrac} {prefixBytes : List (BitVec 8)}
    {odd : Bool} {scFin : Fin 3} {R : SepProp}
    (hD0 : d0.truncate 64 =
      match scFin.val with
      | 0 => 0x3fe0000000000000#64
      | 1 => 0x3ff0000000000000#64
      | _ => 0x3ff8000000000000#64)
    (hPrefix : (noPrefix &&& 1#32) = 0#32 → prefixBytes ≠ [])
    (h274 :
      ∀ (isNeg : Bool) (Slot16 Slot64 : SepProp) (v8' : BitVec 128),
        (Slot16 ⊢ |==> ptsToUninit (ab 0 + 16#64) 16) →
        (Slot64 ⊢ |==> ptsToUninit (ab 0 + 64#64) 16) →
        v8'.truncate 64 = v8.truncate 64 →
        (R ∗ Slot16 ∗ ptsToU32 (ab 0 + 44#64) .full limbD ∗ Slot64 ∗
          ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗ ptsTo prefixPtr prefixDq prefixBytes ∗
          ptsToU64 (ab 0 + 112#64) .full dPtr ∗
          ptsToU128 (ab 0 + 288#64) .full (rneRoundVal isNeg odd)) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post 274
          [.int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal, .int .w64 zPtr, .int .w64 fp,
           .v128 v8', .int .w64 rPtr, .int .w64 aPtr, .int .w64 p0Reg,
           .int .w64 dPtr, .int .w64 (limbD.zeroExtend 64),
           .int .w64 wVal, .int .w64 eRaw, .v128 (rneSmallVal isNeg scFin)]) :
    (R ∗ ptsToU64 (ab 0 + 16#64) .full dPlus4 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
      ptsToU32 (ab 0 + 44#64) .full limbD ∗
      ptsToU32 (ab 0 + 64#64) .full noPrefix ∗ ptsToUninit (ab 0 + 68#64) 12 ∗
      ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗ ptsTo prefixPtr prefixDq prefixBytes ∗
      ptsToU64 (ab 0 + 112#64) .full dPtr ∗
      ptsToU128 (ab 0 + 288#64) .full (rneRoundVal false odd)) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 271
      [.int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal, .int .w64 zPtr, .int .w64 fp,
       .v128 v8, .int .w64 (noPrefix.zeroExtend 64), .int .w64 rPtr, .int .w64 aPtr,
       .int .w64 p0Reg, .int .w64 wVal, .int .w64 eRaw, .v128 d0] := by
  have hExt : Pure.f64ToF128 (d0.truncate 64) = rneSmallVal false scFin := by
    rw [hD0]
    rcases scFin with ⟨v, hv⟩
    have hCase : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases hCase with rfl | rfl | rfl <;>
      simp [rneSmallVal, f64ToF128_half, f64ToF128_one, f64ToF128_threeHalves]
  have hRecl16 :
      (ptsToU64 (ab 0 + 16#64) .full dPlus4 ∗ ptsToUninit (ab 0 + 24#64) 8) ⊢
        |==> ptsToUninit (ab 0 + 16#64) 16 := by
    have h := reclaim_u64_uninit8 (ab 0 + 16#64) dPlus4
    simpa [BitVec.add_assoc] using h
  have hRecl64 :
      (ptsToU32 (ab 0 + 64#64) .full noPrefix ∗ ptsToUninit (ab 0 + 68#64) 12) ⊢
        |==> ptsToUninit (ab 0 + 64#64) 16 := by
    have h := reclaim_u32_uninit12 (ab 0 + 64#64) noPrefix
    simpa [BitVec.add_assoc] using h
  prog_steps_block
  prog_ext_call! (printfCoreFpEnvCtx_calls_extenddftf2 symAddr sc vc)
  v128_ret smallV hSmallEq
  rw [hExt] at hSmallEq; subst hSmallEq
  prog_steps_block
  simp only [BitVec.or_self]
  prog_branch
  · -- `(noPrefix & 1) != 0` → skip negation directly to `b274`
    refine Entails.trans (by sep_perm)
      (h274 false
        (ptsToU64 (ab 0 + 16#64) .full dPlus4 ∗ ptsToUninit (ab 0 + 24#64) 8)
        (ptsToU32 (ab 0 + 64#64) .full noPrefix ∗ ptsToUninit (ab 0 + 68#64) 12)
        _ hRecl16 hRecl64 (by bv_omega))
  · -- `(noPrefix & 1) == 0` → `b272`: inspect byte 0 of `prefixPtr`
    rename_i hNoP0
    have hMask0 : (noPrefix &&& 1#32) = 0#32 := by
      have hZ0 : (noPrefix.setWidth 64 &&& 1#64) = 0#64 := by
        cases hEq : ((noPrefix.zeroExtend 64 &&& 1#64) == 0#64)
        · exfalso; apply hNoP0; simp [bne, hEq]
        · exact beq_iff_eq.mp hEq
      apply BitVec.eq_of_toNat_eq
      have h1 := congrArg BitVec.toNat hZ0
      simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1 ⊢
      have := noPrefix.isLt
      have hMod : noPrefix.toNat % 2 ^ 64 = noPrefix.toNat := Nat.mod_eq_of_lt (by omega)
      rw [hMod] at h1; exact h1
    have hNeNil : prefixBytes ≠ [] := hPrefix hMask0
    cases hPref : prefixBytes with
    | nil => exact False.elim (hNeNil hPref)
    | cons b0 brest =>
      have hPrefBound : ptsTo prefixPtr prefixDq (b0 :: brest) ⊢
          ⌜(b0 :: brest).length ≤ USER_VA_LIMIT⌝ ∗ ptsTo prefixPtr prefixDq (b0 :: brest) :=
        assert_pure_left (Entails.trans (ptsTo_va_bound (by simp))
          (pure_elim fun h => pure_intro (by omega)))
      refine Entails.trans (by sep_perm : _ ⊢ ptsTo prefixPtr prefixDq (b0 :: brest) ∗ _)
        (Entails.trans (sepConj_mono hPrefBound (Entails.refl _))
          (Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
            (pure_sepConj_elim_left fun hLenLim => ?_)))
      have hBrestLen : brest.length + 1 ≤ 2 ^ 64 := by
        have : USER_VA_LIMIT < 2 ^ 64 := by decide +kernel
        simp only [List.length_cons] at hLenLim; omega
      have hSplit : ptsTo prefixPtr prefixDq (b0 :: brest) =
          (ptsToU8 prefixPtr prefixDq b0 ∗ ptsTo (prefixPtr + 1#64) prefixDq brest) := by
        simpa [ptsToU8] using AtomSep.IPM.EnvsEntails.ptsTo_cons_eq prefixPtr prefixDq b0 brest hBrestLen
      rw [hSplit]
      prog_steps_block
      prog_branch
      · -- `b0 ≠ '-'` → skip negation to `b274`
        rw [← hSplit, ← hPref]
        refine Entails.trans (by sep_perm)
          (h274 false
            (ptsToU64 (ab 0 + 16#64) .full dPlus4 ∗ ptsToUninit (ab 0 + 24#64) 8)
            (ptsToU32 (ab 0 + 64#64) .full noPrefix ∗ ptsToUninit (ab 0 + 68#64) 12)
            _ hRecl16 hRecl64 (by bv_omega))
      · -- `b0 = '-'` → `b273`: downgrade `+16..+32` and `+64..+80` via `|==>` and negate
        rw [← hSplit, ← hPref]
        refine Entails.trans ?_ coreFpWpBlk_b273_bupd
        have hDowng := bupd_pair hRecl16 hRecl64
        refine Entails.trans (by sep_perm)
          (Entails.trans (sepConj_mono hDowng (Entails.refl _))
            (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
        refine Entails.trans (by sep_perm)
          (core_fp_b273_ok (limbD := limbD) (dPtr := dPtr)
            (R := R ∗ ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
              ptsTo prefixPtr prefixDq prefixBytes)
            (odd := odd) (scFin := scFin) ?_)
        intro v8'' hV8''
        refine Entails.trans (by sep_perm)
          (h274 true
            (ptsToU128 (ab 0 + 16#64) .full f128NegOne)
            (ptsToU128 (ab 0 + 64#64) .full (rneSmallVal false scFin))
            v8'' (reclaim_u128 _ _) (reclaim_u128 _ _) (by bv_omega))

/-- `b255 → (b256 | b266 → b270 | b267) → b271`: select `small ∈ {0.5, 1.0, 1.5}` based on
    `rem` vs `x / 2` and `d + 1 == z`. -/
private theorem core_fp_b255_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {sPtr fAddr cntVal fp wVal eRaw : BitVec 64} {v8 : BitVec 128}
    {noPrefix : BitVec 32} {rIdx aIdx dIdx zRawIdx p0 xVal remVal : Nat} {R : SepProp}
    (hNoWrap : (ab 0 + 464#64).toNat + 7376 < 2 ^ 64)
    (hDLt : dIdx < zRawIdx) (hZRawLe : zRawIdx ≤ 1844)
    (hXLo : 10 ≤ xVal) (hXLe : xVal ≤ FmtFp.BASE) (hRemLt : remVal < xVal)
    (h271 :
      let scFin : Fin 3 :=
        if remVal < xVal / 2 then ⟨0, by decide⟩
        else if remVal = xVal / 2 ∧ dIdx + 1 = zRawIdx then ⟨1, by decide⟩
        else ⟨2, by decide⟩
      ∀ d0 : BitVec 128,
        d0.truncate 64 = (match scFin.val with
          | 0 => 0x3fe0000000000000#64
          | 1 => 0x3ff0000000000000#64
          | _ => 0x3ff8000000000000#64) →
        (R ∗ ptsToU64 (ab 0 + 16#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (dIdx + 1))) ∗
          ptsToU32 (ab 0 + 52#64) .full (BitVec.ofNat 32 remVal) ∗
          ptsToU32 (ab 0 + 64#64) .full noPrefix) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post 271
          [.int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zRawIdx)),
           .int .w64 fp, .v128 v8, .int .w64 (noPrefix.zeroExtend 64),
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
           .int .w64 (BitVec.ofNat 64 p0), .int .w64 wVal, .int .w64 eRaw, .v128 d0]) :
    (R ∗ ptsToU64 (ab 0 + 16#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (dIdx + 1))) ∗
      ptsToU32 (ab 0 + 52#64) .full (BitVec.ofNat 32 remVal) ∗
      ptsToU32 (ab 0 + 64#64) .full noPrefix) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 255
      [.int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zRawIdx)),
       .int .w64 fp, .v128 v8,
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
       .int .w64 (BitVec.ofNat 64 p0), .int .w64 (BitVec.ofNat 64 xVal),
       .int .w64 wVal, .int .w64 eRaw] := by
  have hXBound : xVal < 2 ^ 32 := by simp [FmtFp.BASE] at hXLe; omega
  have hHalf : ((BitVec.ofNat 32 xVal) >>> 1).toNat = xVal / 2 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hXBound]; rfl
  have hRemToNat : (BitVec.ofNat 32 remVal).toNat = remVal := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  prog_steps_block
  prog_branch
  · -- `rem ≥ x / 2` → `b266`
    rename_i hGe
    have hNotLt : ¬ (remVal < xVal / 2) := by
      have hUge : ((BitVec.ofNat 32 xVal) >>> 1).toNat ≤ (BitVec.ofNat 32 remVal).toNat := by
        have h1 : BitVec.ule ((BitVec.ofNat 32 xVal) >>> 1) (BitVec.ofNat 32 remVal) = true := by
          simpa [trunc32_ofNat64] using hGe
        exact BitVec.ule_iff_toNat_le.mp h1
      omega
    prog_steps_block
    prog_branch
    · -- `rem == x / 2`: check `d + 1 == z`
      rename_i hRemEqH
      have hRemEq : remVal = xVal / 2 := by
        have h1 : BitVec.ofNat 32 remVal = (BitVec.ofNat 32 xVal) >>> 1 := by
          simpa [trunc32_ofNat64, beq_iff_eq] using hRemEqH
        have h2 := congrArg BitVec.toNat h1
        rw [hRemToNat, hHalf] at h2; exact h2
      prog_branch
      · -- `d + 1 == z` → `b270` (`1.0`)
        rename_i hPtrEqH
        have hPtrEq : dIdx + 1 = zRawIdx := by
          rw [bigPtr_eq_iff (ab 0 + 464#64) (dIdx + 1) zRawIdx hNoWrap (by omega) hZRawLe] at hPtrEqH
          exact of_decide_eq_true hPtrEqH
        prog_steps_block
        have hSc1 :
            (if remVal < xVal / 2 then (⟨0, by decide⟩ : Fin 3)
             else if remVal = xVal / 2 ∧ dIdx + 1 = zRawIdx then ⟨1, by decide⟩
             else ⟨2, by decide⟩) = ⟨1, by decide⟩ := by
          simp [hRemEq, hPtrEq]
        dsimp only at h271
        rw [hSc1] at h271
        refine h271 _ ?_; decide +kernel
      · -- `d + 1 ≠ z` → `b267` (`1.5`)
        rename_i hPtrNeH
        have hPtrNe : dIdx + 1 ≠ zRawIdx := by
          rw [bigPtr_eq_iff (ab 0 + 464#64) (dIdx + 1) zRawIdx hNoWrap (by omega) hZRawLe] at hPtrNeH
          intro hEq; exact hPtrNeH (decide_eq_true hEq)
        prog_steps_block
        have hNotTie : ¬ (remVal = xVal / 2 ∧ dIdx + 1 = zRawIdx) := fun ⟨_, h⟩ => hPtrNe h
        simp only [hNotLt, ↓reduceIte, hNotTie] at h271
        refine h271 _ ?_; decide +kernel
    · -- `rem ≠ x / 2` (so `rem > x / 2`) → `b267` (`1.5`)
      rename_i hRemNeH
      have hRemNe : remVal ≠ xVal / 2 := by
        intro hEq
        have hBv : BitVec.ofNat 32 remVal = (BitVec.ofNat 32 xVal) >>> 1 :=
          BitVec.eq_of_toNat_eq (by rw [hRemToNat, hHalf]; exact hEq)
        apply hRemNeH
        simpa [trunc32_ofNat64, beq_iff_eq] using hBv
      simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      have hNotTie : ¬ (remVal = xVal / 2 ∧ dIdx + 1 = zRawIdx) := fun ⟨h, _⟩ => hRemNe h
      simp only [hNotLt, ↓reduceIte, hNotTie] at h271
      refine h271 _ ?_; decide +kernel
  · -- `rem < x / 2` → `b256` (`0.5`)
    rename_i hLt
    have hLt' : remVal < xVal / 2 := by
      have hNotLe : ¬ (((BitVec.ofNat 32 xVal) >>> 1).toNat ≤ (BitVec.ofNat 32 remVal).toNat) := by
        intro hLe; apply hLt
        simpa [trunc32_ofNat64] using BitVec.ule_iff_toNat_le.mpr hLe
      omega
    prog_steps_block
    simp only [hLt', ↓reduceIte] at h271
    refine h271 _ ?_; decide +kernel

/-! ## 5. Part 2a: `b253`/`b254`, `b251`/`b252`, `b250`, `b249` -/

/-- `b253 → b254 → b255`: odd parity increment (`round += 2.0L`), reloading `x` for `b255`. -/
private theorem core_fp_b253_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {sPtr fAddr cntVal zPtr fp rPtr aPtr p0Reg wVal eRaw : BitVec 64} {v8 : BitVec 128}
    {xVal : Nat} {R : SepProp}
    (hXLe : xVal ≤ FmtFp.BASE)
    (h255 :
      ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (R ∗ ptsToU32 (ab 0 + 48#64) .full (BitVec.ofNat 32 xVal) ∗
        ptsToU128 (ab 0 + 288#64) .full f128RoundOdd) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 255
        [.int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal, .int .w64 zPtr, .int .w64 fp,
         .v128 v8', .int .w64 rPtr, .int .w64 aPtr, .int .w64 p0Reg,
         .int .w64 (BitVec.ofNat 64 xVal), .int .w64 wVal, .int .w64 eRaw]) :
    (R ∗ ptsToU32 (ab 0 + 48#64) .full (BitVec.ofNat 32 xVal) ∗
      ptsToU128 (ab 0 + 288#64) .full f128RoundEven) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 253
      [.int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal, .int .w64 zPtr, .int .w64 fp,
       .v128 v8, .int .w64 rPtr, .int .w64 aPtr, .int .w64 p0Reg,
       .int .w64 wVal, .int .w64 eRaw] := by
  have hXZext : (BitVec.ofNat 32 xVal).zeroExtend 64 = BitVec.ofNat 64 xVal :=
    bv64_zext32_ofNat xVal (by simp [FmtFp.BASE] at hXLe; omega)
  prog_steps_block
  prog_ext_call! (printfCoreFpEnvCtx_calls_floatsitf symAddr sc vc)
  v128_ret twoV hTwoEq
  have hTwo : twoV = f128Two := by rw [hTwoEq]; exact f128OfInt32_two
  subst hTwo
  prog_steps_block
  prog_ext_call! (printfCoreFpEnvCtx_calls_addtf3 symAddr sc vc)
  v128_ret oddV hOddEq
  have hOdd : oddV = f128RoundOdd := by
    simp only [BitVec.or_self] at hOddEq
    rw [f128Add_round_odd] at hOddEq
    exact f128ResultEq_eq hOddEq (by decide)
  subst hOdd
  prog_steps_block
  prog_steps_block
  rw [hXZext]
  simp only [ptsTo_encodeLE_w128]
  refine Entails.trans (by sep_perm) (h255 _ (by bv_omega))

/-- `b251 → (b255 | b252 → (b254 → b255 | b253 → b254 → b255))`: even-`q` parity check
    (`x == 10^9 ∧ aIdx < dIdx ∧ d[-1] % 2 == 1`). -/
private theorem core_fp_b251_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {sPtr fAddr cntVal fp wVal eRaw : BitVec 64} {v8 : BitVec 128}
    {rIdx aIdx dIdx zRawIdx zMemIdx p0 xVal : Nat} {q9 : Int}
    {limbs memLimbs : List (BitVec 32)} {R : SepProp}
    (hNoWrap : (ab 0 + 464#64).toNat + 7376 < 2 ^ 64)
    (hALe : aIdx ≤ 1844) (hDLe : dIdx ≤ 1844) (_hZRawLe : zRawIdx ≤ 1844)
    (hQ9Lo : -(2 ^ 31 : Int) ≤ q9) (hQ9Hi : q9 < 2 ^ 31)
    (hDIdxEq : Int.ofNat dIdx = Int.ofNat rIdx + q9 - 16383)
    (hXLe : xVal ≤ FmtFp.BASE)
    (hMemRel : aIdx < dIdx → zRawIdx = aIdx + limbs.length ∧ zMemIdx = zRawIdx ∧
      memLimbs = limbs ∧ dIdx < zRawIdx)
    (h255 :
      let odd : Bool :=
        if xVal == 1000000000 && aIdx < dIdx then
          ((limbs.getD (dIdx - aIdx - 1) 0#32).toNat % 2) == 1
        else false
      ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (R ∗
        ptsToU64 (ab 0) .full (((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)) +
          ((BitVec.ofInt 64 q9).truncate 32).signExtend 64 <<< 2) ∗
        ptsToU32 (ab 0 + 48#64) .full (BitVec.ofNat 32 xVal) ∗
        ptsToU64 (ab 0 + 112#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * dIdx)) ∗
        ptsToU128 (ab 0 + 288#64) .full (rneRoundVal false odd) ∗
        BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx memLimbs) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 255
        [.int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
         .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zRawIdx)),
         .int .w64 fp, .v128 v8',
         .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
         .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
         .int .w64 (BitVec.ofNat 64 p0), .int .w64 (BitVec.ofNat 64 xVal),
         .int .w64 wVal, .int .w64 eRaw]) :
    (R ∗
      ptsToU64 (ab 0) .full (((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)) +
        ((BitVec.ofInt 64 q9).truncate 32).signExtend 64 <<< 2) ∗
      ptsToU32 (ab 0 + 48#64) .full (BitVec.ofNat 32 xVal) ∗
      ptsToU64 (ab 0 + 112#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * dIdx)) ∗
      ptsToU128 (ab 0 + 288#64) .full f128RoundEven ∗
      BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx memLimbs) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 251
      [.int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zRawIdx)),
       .int .w64 fp, .v128 v8,
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
       .int .w64 (BitVec.ofNat 64 p0), .int .w64 wVal, .int .w64 eRaw] := by
  let bigBase := ab 0 + 464#64
  have hXBound : xVal < 2 ^ 32 := by simp [FmtFp.BASE] at hXLe; omega
  have hXZext : (BitVec.ofNat 32 xVal).zeroExtend 64 = BitVec.ofNat 64 xVal :=
    bv64_zext32_ofNat xVal hXBound
  have hXEqBillion : (BitVec.ofNat 32 xVal == 1000000000#32) = (xVal == 1000000000) := by
    by_cases h : xVal = 1000000000
    · subst h; decide
    · simp only [beq_false_of_ne h, beq_eq_false_iff_ne]
      intro hEq; have := congrArg BitVec.toNat hEq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hXBound] at this
      exact h (by simpa using this)
  prog_steps_block
  prog_branch
  · -- `x == 10^9`: check `aIdx < dIdx`
    rename_i hXEqH
    have hX10e9 : xVal = 1000000000 := by
      rw [hXEqBillion] at hXEqH; exact of_decide_eq_true hXEqH
    prog_branch
    · -- `aIdx < dIdx` (`ule && !eq` true) → `b252`: inspect byte 0 of `d[-1]`
      rename_i hLtH
      have hALtD : aIdx < dIdx := by
        have hUle := bigPtr_ule_iff bigBase aIdx dIdx hNoWrap hALe hDLe
        dsimp only [bigBase] at hUle
        have h1 : aIdx ≤ dIdx ∧ BitVec.ofNat 64 (4 * dIdx) ≠ BitVec.ofNat 64 (4 * aIdx) := by
          simpa [hUle] using hLtH
        have hNe : aIdx ≠ dIdx := fun hEq => h1.2 (by rw [hEq])
        omega
      have ⟨hZRawEq, hZMemEq, hMemEq, hDLtZ⟩ := hMemRel hALtD
      rcases hZMemEq.symm with rfl; rcases hMemEq.symm with rfl
      have hPrevLt : dIdx - aIdx - 1 < limbs.length := by omega
      have hFocus := bigBufOwn_focus_limb bigBase rIdx aIdx zRawIdx limbs (dIdx - aIdx - 1) hPrevLt
      have hPrevAddr :
          bigBase + BitVec.ofNat 64 (4 * (aIdx + (dIdx - aIdx - 1))) =
            bigBase + BitVec.ofNat 64 (4 * (dIdx - 1)) := by congr 2; omega
      rw [hPrevAddr] at hFocus
      have hSub65536 := bigPtr_sub65536 bigBase rIdx dIdx q9 hQ9Lo hQ9Hi hDIdxEq (by omega)
      rw [← hSub65536] at hFocus
      refine Entails.trans (by sep_perm : _ ⊢ BigBufOwn bigBase rIdx aIdx zRawIdx limbs ∗ _)
        (Entails.trans (sepConj_mono hFocus (Entails.refl _)) ?_)
      prog_steps_block
      have hSetSame : limbs.set (dIdx - aIdx - 1) (limbs[dIdx - aIdx - 1]'hPrevLt) = limbs :=
        List.set_getElem_self hPrevLt
      let prevPtr : BitVec 64 := ((bigBase + BitVec.ofNat 64 (4 * rIdx)) +
        ((BitVec.ofInt 64 q9).truncate 32).signExtend 64 <<< 2) + 18446744073709486080#64
      have hRepack :
          ((∀ₛ w : BitVec 32,
              ptsToU32 prevPtr .full w -∗
                BigBufOwn bigBase rIdx aIdx zRawIdx (limbs.set (dIdx - aIdx - 1) w)) ∗
            ptsToU32 prevPtr .full (limbs[dIdx - aIdx - 1]'hPrevLt)) ⊢
            BigBufOwn bigBase rIdx aIdx zRawIdx limbs := by
        have hE :
            ((∀ₛ w : BitVec 32,
                ptsToU32 prevPtr .full w -∗
                  BigBufOwn bigBase rIdx aIdx zRawIdx (limbs.set (dIdx - aIdx - 1) w)) ∗
              ptsToU32 prevPtr .full (limbs[dIdx - aIdx - 1]'hPrevLt)) ⊢
              BigBufOwn bigBase rIdx aIdx zRawIdx
                (limbs.set (dIdx - aIdx - 1) (limbs[dIdx - aIdx - 1]'hPrevLt)) :=
          Entails.trans
            (sepConj_mono (sepForall_elim _ (limbs[dIdx - aIdx - 1]'hPrevLt)) (Entails.refl _))
            (AtomSep.sepImp_elim (Entails.refl _))
        rw [hSetSame] at hE; exact hE
      have hGetD : limbs.getD (dIdx - aIdx - 1) 0#32 = limbs[dIdx - aIdx - 1]'hPrevLt := by
        simp [List.getD_eq_getElem?_getD, hPrevLt]
      refine Entails.trans (by sep_perm :
        _ ⊢ ((∀ₛ w : BitVec 32,
            ptsToU32 prevPtr .full w -∗
              BigBufOwn bigBase rIdx aIdx zRawIdx (limbs.set (dIdx - aIdx - 1) w)) ∗
          ptsToU32 prevPtr .full (limbs[dIdx - aIdx - 1]'hPrevLt)) ∗ _) ?_
      refine Entails.trans (sepConj_mono hRepack (Entails.refl _)) ?_
      have hBitEqGen : ∀ x : BitVec 32,
          (((x.truncate 8).zeroExtend 64 &&& 1#64) == 0#64) = decide (x.toNat % 2 = 0) := by
        intro x
        have hT : ((x.truncate 8).zeroExtend 64 &&& 1#64).toNat = x.toNat % 2 := by
          rw [show (x.truncate 8).zeroExtend 64 = (x.setWidth 8).setWidth 64 from rfl]
          simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          have h1 : x.toNat % 2 ^ 8 % 2 ^ 64 = x.toNat % 2 ^ 8 :=
            Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
          rw [h1, show (1 % 2 ^ 64 : Nat) = 1 by decide, Nat.and_one_is_mod]
          omega
        by_cases h0 : x.toNat % 2 = 0
        · simp only [h0, decide_true, beq_iff_eq]
          exact BitVec.eq_of_toNat_eq (by rw [hT, h0]; rfl)
        · simp only [h0, decide_false, beq_eq_false_iff_ne]
          intro hEq; have := congrArg BitVec.toNat hEq; rw [hT] at this; exact h0 this
      have hBitEq := hBitEqGen (limbs[dIdx - aIdx - 1]'hPrevLt)
      prog_branch
      · -- `d[-1] % 2 == 0` → `b254 → b255` (`odd = false`)
        rename_i hEven
        have hMod0 : (limbs[dIdx - aIdx - 1]'hPrevLt).toNat % 2 = 0 := by
          rw [hBitEq] at hEven; exact of_decide_eq_true hEven
        prog_steps_block
        rw [hXZext]
        have hOddFalse :
            (if xVal == 1000000000 && decide (aIdx < dIdx) then
              ((limbs.getD (dIdx - aIdx - 1) 0#32).toNat % 2) == 1
            else false) = false := by
          rw [hX10e9, hGetD, hMod0]; simp [hALtD]
        simp only [hOddFalse, rneRoundVal] at h255
        dsimp only [bigBase]
        refine Entails.trans (by sep_perm) (h255 v8 rfl)
      · -- `d[-1] % 2 == 1` → `b253 → b254 → b255` (`odd = true`)
        rename_i hOddBr
        have hMod1 : (limbs[dIdx - aIdx - 1]'hPrevLt).toNat % 2 = 1 := by
          rw [hBitEq] at hOddBr
          have : (limbs[dIdx - aIdx - 1]'hPrevLt).toNat % 2 ≠ 0 :=
            fun h0 => hOddBr (decide_eq_true h0)
          omega
        have hOddTrue :
            (if xVal == 1000000000 && decide (aIdx < dIdx) then
              ((limbs.getD (dIdx - aIdx - 1) 0#32).toNat % 2) == 1
            else false) = true := by
          rw [hX10e9, hGetD, hMod1]; simp [hALtD]
        simp only [hOddTrue, rneRoundVal] at h255
        dsimp only [bigBase]
        refine Entails.trans (by sep_perm)
          (core_fp_b253_ok
            (R := R ∗
              ptsToU64 (ab 0) .full (((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)) +
                ((BitVec.ofInt 64 q9).truncate 32).signExtend 64 <<< 2) ∗
              ptsToU64 (ab 0 + 112#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * dIdx)) ∗
              BigBufOwn (ab 0 + 464#64) rIdx aIdx zRawIdx limbs)
            hXLe ?_)
        intro v8' hV8'
        refine Entails.trans (by sep_perm) (h255 v8' hV8')
    · -- `d ≤ a` (i.e. `¬ (aIdx < dIdx)`) → skip `b252` to `b255` (`odd = false`)
      rename_i hNotLtH
      have hNotLt : ¬ (aIdx < dIdx) := by
        intro hlt
        have hUle := bigPtr_ule_iff bigBase aIdx dIdx hNoWrap hALe hDLe
        have hNeBv : BitVec.ofNat 64 (4 * dIdx) ≠ BitVec.ofNat 64 (4 * aIdx) := by
          intro hEq; have := congrArg BitVec.toNat hEq
          simp only [BitVec.toNat_ofNat] at this
          have h1 : 4 * dIdx % 2 ^ 64 = 4 * dIdx := Nat.mod_eq_of_lt (by omega)
          have h2 : 4 * aIdx % 2 ^ 64 = 4 * aIdx := Nat.mod_eq_of_lt (by omega)
          rw [h1, h2] at this; omega
        dsimp only [bigBase] at hUle
        apply hNotLtH
        have hLeD : decide (aIdx ≤ dIdx) = true := decide_eq_true (by omega)
        simp [hUle, hLeD, hNeBv]
      rw [hXZext]
      have hCondFalse : (xVal == 1000000000 && decide (aIdx < dIdx)) = false := by simp [hNotLt]
      simp only [hCondFalse, Bool.false_eq_true, ↓reduceIte, rneRoundVal] at h255
      exact h255 v8 rfl
  · -- `x ≠ 10^9` → skip `b252` directly to `b255` (`odd = false`)
    rename_i hXNeH
    have hXNe : (xVal == 1000000000) = false := by
      rw [hXEqBillion] at hXNeH
      cases h : (xVal == 1000000000)
      · rfl
      · exact False.elim (hXNeH h)
    dsimp only at h255
    simp only [hXNe, Bool.false_and, Bool.false_eq_true, ↓reduceIte, rneRoundVal] at h255
    rw [hXZext]
    rw [ite_eq_right (fun h => Bool.noConfusion h)]
    exact h255 v8 rfl

/-- `b250`: spill scratch slots, compute `round = __divtf3(__floatsitf(2), 0x1p-112L)`
    (`= f128RoundEven`), and dispatch on `q % 2` to `b253` or `b251`. -/
private theorem core_fp_b250_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {sPtr fAddr cntVal fp wVal eRaw : BitVec 64} {v8 : BitVec 128}
    {rIdx aIdx dIdx zRawIdx zMemIdx p0 xVal limbD qVal remVal : Nat} {q9 : Int}
    {limbs memLimbs : List (BitVec 32)} {R : SepProp}
    (hNoWrap : (ab 0 + 464#64).toNat + 7376 < 2 ^ 64)
    (hALe : aIdx ≤ 1844) (hDLe : dIdx ≤ 1844) (hZRawLe : zRawIdx ≤ 1844)
    (hQ9Lo : -(2 ^ 31 : Int) ≤ q9) (hQ9Hi : q9 < 2 ^ 31)
    (hDIdxEq : Int.ofNat dIdx = Int.ofNat rIdx + q9 - 16383)
    (hXLe : xVal ≤ FmtFp.BASE) (_hLimbDLt : limbD < FmtFp.BASE)
    (hQBound : qVal < 2 ^ 32) (_hRemBound : remVal < 2 ^ 32)
    (hMemRel : aIdx < dIdx → zRawIdx = aIdx + limbs.length ∧ zMemIdx = zRawIdx ∧
      memLimbs = limbs ∧ dIdx < zRawIdx)
    (h255 :
      let odd : Bool :=
        if qVal % 2 == 1 then true
        else if xVal == 1000000000 && aIdx < dIdx then
          ((limbs.getD (dIdx - aIdx - 1) 0#32).toNat % 2) == 1
        else false
      ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (R ∗ ptsToU128 (ab 0 + 144#64) .full zigCst16Off30Val ∗
        ptsToU64 (ab 0) .full (((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)) +
          ((BitVec.ofInt 64 q9).truncate 32).signExtend 64 <<< 2) ∗
        ptsToU64 (ab 0 + 8#64) .full (BitVec.ofInt 64 q9) ∗
        ptsToU64 (ab 0 + 16#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (dIdx + 1))) ∗
        ptsToUninit (ab 0 + 24#64) 8 ∗
        ptsToU32 (ab 0 + 44#64) .full (BitVec.ofNat 32 limbD) ∗
        ptsToU32 (ab 0 + 48#64) .full (BitVec.ofNat 32 xVal) ∗
        ptsToU32 (ab 0 + 52#64) .full (BitVec.ofNat 32 remVal) ∗
        ptsToU64 (ab 0 + 112#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * dIdx)) ∗
        ptsToU128 (ab 0 + 288#64) .full (rneRoundVal false odd) ∗
        BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx memLimbs) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 255
        [.int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
         .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zRawIdx)),
         .int .w64 fp, .v128 v8',
         .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
         .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
         .int .w64 (BitVec.ofNat 64 p0), .int .w64 (BitVec.ofNat 64 xVal),
         .int .w64 wVal, .int .w64 eRaw]) :
    (R ∗ ptsToU128 (ab 0 + 144#64) .full zigCst16Off30Val ∗
      FloatRoundScratch ab ∗
      BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx memLimbs) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 250
      [.int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zRawIdx)),
       .int .w64 fp, .v128 v8,
       .int .w64 (BitVec.ofNat 64 qVal),
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (dIdx + 1))),
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
       .int .w64 (BitVec.ofNat 64 p0), .int .w64 (BitVec.ofNat 64 xVal),
       .int .w64 (BitVec.ofNat 64 limbD), .int .w64 (BitVec.ofNat 64 remVal),
       .int .w64 (((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)) +
         ((BitVec.ofInt 64 q9).truncate 32).signExtend 64 <<< 2),
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * dIdx)),
       .int .w64 (BitVec.ofInt 64 q9), .int .w64 wVal, .int .w64 eRaw] := by
  -- Carve `+0..+16`, `+16..+32`, `+48..+56` inside `FloatRoundScratch`
  have hSplitScratch : FloatRoundScratch ab ⊢
      ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
      ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
      ptsToUninit (ab 0 + 44#64) 4 ∗
      ptsToUninit (ab 0 + 48#64) 4 ∗ ptsToUninit (ab 0 + 52#64) 4 ∗
      ptsToUninit (ab 0 + 112#64) 8 ∗ ptsToUninit (ab 0 + 288#64) 16 := by
    unfold FloatRoundScratch
    have s0 : ptsToUninit (ab 0) 16 ⊢ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 :=
      uninit16_split8 (ab 0)
    have s16 : ptsToUninit (ab 0 + 16#64) 16 ⊢
        ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 := by
      simpa [BitVec.add_assoc] using uninit16_split8 (ab 0 + 16#64)
    have s48 : ptsToUninit (ab 0 + 48#64) 8 ⊢
        ptsToUninit (ab 0 + 48#64) 4 ∗ ptsToUninit (ab 0 + 52#64) 4 := by
      simpa [BitVec.add_assoc] using uninit8_split4 (ab 0 + 48#64)
    refine Entails.trans (sepConj_mono s0 (sepConj_mono s16
      (sepConj_mono (Entails.refl _) (sepConj_mono s48 (Entails.refl _))))) (by sep_perm)
  refine Entails.trans (by sep_perm : _ ⊢ FloatRoundScratch ab ∗ _)
    (Entails.trans (sepConj_mono hSplitScratch (Entails.refl _)) ?_)
  prog_steps_block
  prog_ext_call! (printfCoreFpEnvCtx_calls_floatsitf symAddr sc vc)
  v128_ret twoV hTwoEq
  have hTwo : twoV = f128Two := by rw [hTwoEq]; exact f128OfInt32_two
  subst hTwo
  prog_steps_block
  prog_ext_call! (printfCoreFpEnvCtx_calls_divtf3 symAddr sc vc)
  v128_ret rndV hRndEq
  have hRnd : rndV = f128RoundEven := by
    have hRes := hRndEq f128DivNoUnderflow_round
    rw [f128Div_round] at hRes
    exact f128ResultEq_eq hRes (by decide)
  subst hRnd
  prog_steps_block
  simp only [trunc32_ofNat64, ptsTo_encodeLE_w32, ptsTo_encodeLE_w64, ptsTo_encodeLE_w128]
  have hQBit : ((BitVec.ofNat 64 qVal &&& 1#64) != 0#64) = (qVal % 2 == 1) := by
    have hT : (BitVec.ofNat 64 qVal &&& 1#64).toNat = qVal % 2 := by
      rw [BitVec.toNat_and, BitVec.toNat_ofNat]
      have : qVal % 2 ^ 64 = qVal := Nat.mod_eq_of_lt (by omega)
      rw [this]; simp [Nat.and_one_is_mod]
    by_cases h1 : qVal % 2 = 1
    · simp only [h1, beq_self_eq_true, bne_iff_ne]
      intro h0; have := congrArg BitVec.toNat h0; rw [hT, h1] at this; exact Nat.one_ne_zero this
    · have h0 : qVal % 2 = 0 := by omega
      simp only [h0, beq_false_of_ne (by omega : 0 ≠ 1), bne_eq_false_iff_eq]
      exact BitVec.eq_of_toNat_eq (by rw [hT, h0]; rfl)
  prog_branch
  · -- `q % 2 == 1` → `b253` (`odd = true`)
    rename_i hQOdd
    have hMod1 : (qVal % 2 == 1) = true := by
      rw [← hQBit]; simpa [bne_iff_ne] using hQOdd
    simp only [hMod1, ↓reduceIte, rneRoundVal] at h255
    refine Entails.trans (by sep_perm)
      (core_fp_b253_ok
        (R := R ∗ ptsToU128 (ab 0 + 144#64) .full zigCst16Off30Val ∗
          ptsToU64 (ab 0) .full (((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)) +
            ((BitVec.ofInt 64 q9).truncate 32).signExtend 64 <<< 2) ∗
          ptsToU64 (ab 0 + 8#64) .full (BitVec.ofInt 64 q9) ∗
          ptsToU64 (ab 0 + 16#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (dIdx + 1))) ∗
          ptsToUninit (ab 0 + 24#64) 8 ∗
          ptsToU32 (ab 0 + 44#64) .full (BitVec.ofNat 32 limbD) ∗
          ptsToU32 (ab 0 + 52#64) .full (BitVec.ofNat 32 remVal) ∗
          ptsToU64 (ab 0 + 112#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * dIdx)) ∗
          BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx memLimbs)
        hXLe ?_)
    intro v8'' hV8''
    refine Entails.trans (by sep_perm) (h255 v8'' (by bv_omega))
  · -- `q % 2 == 0` → `b251`
    rename_i hQEven
    have hMod0 : (qVal % 2 == 1) = false := by
      rw [← hQBit]; simp [bne_eq_false_iff_eq] at hQEven ⊢; exact hQEven
    simp only [hMod0, Bool.false_eq_true, ↓reduceIte] at h255
    refine Entails.trans (by sep_perm)
      (core_fp_b251_ok
        (R := R ∗ ptsToU128 (ab 0 + 144#64) .full zigCst16Off30Val ∗
          ptsToU64 (ab 0 + 8#64) .full (BitVec.ofInt 64 q9) ∗
          ptsToU64 (ab 0 + 16#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (dIdx + 1))) ∗
          ptsToUninit (ab 0 + 24#64) 8 ∗
          ptsToU32 (ab 0 + 44#64) .full (BitVec.ofNat 32 limbD) ∗
          ptsToU32 (ab 0 + 52#64) .full (BitVec.ofNat 32 remVal))
        hNoWrap hALe hDLe hZRawLe hQ9Lo hQ9Hi hDIdxEq hXLe hMemRel ?_)
    dsimp only; intro v8'' hV8''
    refine Entails.trans (by sep_perm) (h255 v8'' (by bv_omega))

private theorem bv32_udiv_rem (w : BitVec 32) {xVal : Nat}
    (_hXLo : 10 ≤ xVal) (hXBound : xVal < 2 ^ 32) :
    w / BitVec.ofNat 32 xVal = BitVec.ofNat 32 (w.toNat / xVal) ∧
    w - (w / BitVec.ofNat 32 xVal) * BitVec.ofNat 32 xVal = BitVec.ofNat 32 (w.toNat % xVal) := by
  have hDiv : w / BitVec.ofNat 32 xVal = BitVec.ofNat 32 (w.toNat / xVal) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hXBound,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) w.isLt)]
  refine ⟨hDiv, ?_⟩
  rw [hDiv]
  apply BitVec.eq_of_toNat_eq
  have hLe : (w.toNat / xVal) * xVal ≤ w.toNat := by
    have := Nat.div_add_mod w.toNat xVal; rw [Nat.mul_comm] at this; omega
  have hMulEq : (BitVec.ofNat 32 (w.toNat / xVal) * BitVec.ofNat 32 xVal).toNat =
      (w.toNat / xVal) * xVal := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hXBound,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) w.isLt)]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hLe w.isLt)
  have hSubEq : w.toNat - (w.toNat / xVal) * xVal = w.toNat % xVal := by
    have := Nat.div_add_mod w.toNat xVal; rw [Nat.mul_comm] at this; omega
  rw [BitVec.toNat_sub, hMulEq, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) w.isLt)]
  have hW2 : w.toNat < 2 ^ 32 := w.isLt
  omega

private theorem evalBinOp_udiv_w32 (w : BitVec 32) {xVal : Nat}
    (hXLo : 10 ≤ xVal) (hXBound : xVal < 2 ^ 32) :
    evalBinOp BinOp.udiv W.w32 w (BitVec.ofNat 32 xVal) = BitVec.ofNat 32 (w.toNat / xVal) ∧
    w - evalBinOp BinOp.udiv W.w32 w (BitVec.ofNat 32 xVal) * BitVec.ofNat 32 xVal =
      BitVec.ofNat 32 (w.toNat % xVal) := by
  have hNe0 : ((BitVec.ofNat 32 xVal).toNat == 0) = false := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hXBound]
    exact beq_false_of_ne (by omega)
  have hEval : evalBinOp BinOp.udiv W.w32 w (BitVec.ofNat 32 xVal) = w / BitVec.ofNat 32 xVal := by
    unfold evalBinOp; simp only [hNe0, Bool.false_eq_true, ↓reduceIte]
  rw [hEval]
  exact bv32_udiv_rem w hXLo hXBound

/-- `b249`: compute `dPtr = rPtr + 4 * (q9 - 16383)`, load `*d` (from active limbs or `%f`
    zero prefix), divide by `x` (`q`, `rem`), and dispatch on `rem == 0 ∧ d + 1 == z` to
    `b286` or `b250`. -/
private theorem core_fp_b249_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {sPtr fAddr cntVal fp wVal eRaw : BitVec 64} {v8 : BitVec 128}
    {t tLower : BitVec 32} {rIdx aIdx dIdx zRawIdx zMemIdx p0 xVal : Nat} {q9 : Int}
    {limbs memLimbs : List (BitVec 32)} {R : SepProp}
    (hNoWrap : (ab 0 + 464#64).toNat + 7376 < 2 ^ 64)
    (hZRawLe : zRawIdx ≤ 1844) (hDLt : dIdx < zRawIdx)
    (hQ9Lo : -(2 ^ 31 : Int) ≤ q9) (hQ9Hi : q9 < 2 ^ 31)
    (hDIdxEq : Int.ofNat dIdx = Int.ofNat rIdx + q9 - 16383)
    (hXLo : 10 ≤ xVal) (hXLe : xVal ≤ FmtFp.BASE)
    (hLimbsLt : FmtFp.LimbsLtBase limbs)
    (hDMode :
      (aIdx ≤ dIdx ∧ zRawIdx = aIdx + limbs.length ∧ zRawIdx ≤ zMemIdx ∧
        memLimbs = limbs ++ List.replicate (zMemIdx - zRawIdx) 0#32) ∨
      (tLower = 0x66#32 ∧ rIdx ≤ dIdx ∧ dIdx < aIdx ∧
        zRawIdx ≤ zMemIdx ∧ zMemIdx = aIdx + memLimbs.length))
    (h286 :
      let limbD : Nat := if dIdx < aIdx then 0 else (limbs.getD (dIdx - aIdx) 0#32).toNat
      limbD % xVal = 0 → dIdx + 1 = zRawIdx →
      (R ∗ BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx memLimbs) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 286
        [.int .w64 (t.zeroExtend 64), .int .w64 (tLower.zeroExtend 64),
         .int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
         .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zRawIdx)),
         .int .w64 fp, .v128 v8,
         .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
         .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
         .int .w64 (BitVec.ofNat 64 p0),
         .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * dIdx)),
         .int .w64 wVal, .int .w64 eRaw])
    (h250 :
      let limbD : Nat := if dIdx < aIdx then 0 else (limbs.getD (dIdx - aIdx) 0#32).toNat
      ¬ (limbD % xVal = 0 ∧ dIdx + 1 = zRawIdx) →
      (R ∗ BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx memLimbs) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 250
        [.int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
         .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zRawIdx)),
         .int .w64 fp, .v128 v8,
         .int .w64 (BitVec.ofNat 64 (limbD / xVal)),
         .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (dIdx + 1))),
         .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
         .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
         .int .w64 (BitVec.ofNat 64 p0), .int .w64 (BitVec.ofNat 64 xVal),
         .int .w64 (BitVec.ofNat 64 limbD), .int .w64 (BitVec.ofNat 64 (limbD % xVal)),
         .int .w64 (((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)) +
           ((BitVec.ofInt 64 q9).truncate 32).signExtend 64 <<< 2),
         .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * dIdx)),
         .int .w64 (BitVec.ofInt 64 q9), .int .w64 wVal, .int .w64 eRaw]) :
    (R ∗ BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx memLimbs) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 249
      [.int .w64 (t.zeroExtend 64), .int .w64 (tLower.zeroExtend 64),
       .int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zRawIdx)),
       .int .w64 fp, .v128 v8,
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
       .int .w64 (BitVec.ofNat 64 p0), .int .w64 (BitVec.ofNat 64 xVal),
       .int .w64 (BitVec.ofInt 64 q9), .int .w64 wVal, .int .w64 eRaw] := by
  let bigBase := ab 0 + 464#64
  have hSub65532 := bigPtr_sub65532 bigBase rIdx dIdx q9 hQ9Lo hQ9Hi hDIdxEq
  have hSub65528 := bigPtr_sub65528 bigBase rIdx dIdx q9 hQ9Lo hQ9Hi hDIdxEq
  have hXBound : xVal < 2 ^ 32 := by simp [FmtFp.BASE] at hXLe; omega
  have hPtrEqIff := bigPtr_eq_iff bigBase (dIdx + 1) zRawIdx hNoWrap (by omega) hZRawLe
  rcases hDMode with
    ⟨hALeD, hZRawEq, hZRawLeMem, hMemEq⟩ |
    ⟨hF, hRLeD, hDLtA, hZRawLeMem, hZMemEq⟩
  · -- Active limb case: `aIdx ≤ dIdx < zRawIdx ≤ zMemIdx`
    have hNotLt : ¬ (dIdx < aIdx) := by omega
    have hRelLt : dIdx - aIdx < limbs.length := by omega
    have hRelLtMem : dIdx - aIdx < memLimbs.length := by
      rw [hMemEq, List.length_append]; omega
    let wD : BitVec 32 := limbs[dIdx - aIdx]'hRelLt
    have hMemAt : memLimbs[dIdx - aIdx]'hRelLtMem = wD := by
      subst hMemEq
      exact List.getElem_append_left hRelLt
    have hWLt : wD.toNat < FmtFp.BASE := hLimbsLt wD (List.getElem_mem hRelLt)
    have hGetD : limbs.getD (dIdx - aIdx) 0#32 = wD := by
      simp [wD, List.getD_eq_getElem?_getD, hRelLt]
    have hFocus := bigBufOwn_focus_limb bigBase rIdx aIdx zMemIdx memLimbs (dIdx - aIdx) hRelLtMem
    have hDPtr : bigBase + BitVec.ofNat 64 (4 * (aIdx + (dIdx - aIdx))) =
        bigBase + BitVec.ofNat 64 (4 * dIdx) := by congr 2; omega
    rw [hDPtr, ← hSub65532, hMemAt] at hFocus
    refine Entails.trans (by sep_perm : _ ⊢ BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ _)
      (Entails.trans (sepConj_mono hFocus (Entails.refl _)) ?_)
    prog_steps_block
    have hSetSame : memLimbs.set (dIdx - aIdx) wD = memLimbs := by
      rw [← hMemAt]; exact List.set_getElem_self hRelLtMem
    have hRepack :
        ((∀ₛ w : BitVec 32,
            ptsToU32 (((bigBase + BitVec.ofNat 64 (4 * rIdx)) +
              ((BitVec.ofInt 64 q9).truncate 32).signExtend 64 <<< 2) +
              18446744073709486084#64) .full w -∗
              BigBufOwn bigBase rIdx aIdx zMemIdx (memLimbs.set (dIdx - aIdx) w)) ∗
          ptsToU32 (((bigBase + BitVec.ofNat 64 (4 * rIdx)) +
            ((BitVec.ofInt 64 q9).truncate 32).signExtend 64 <<< 2) +
            18446744073709486084#64) .full wD) ⊢
          BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs := by
      have hE :
          ((∀ₛ w : BitVec 32,
              ptsToU32 (((bigBase + BitVec.ofNat 64 (4 * rIdx)) +
                ((BitVec.ofInt 64 q9).truncate 32).signExtend 64 <<< 2) +
                18446744073709486084#64) .full w -∗
                BigBufOwn bigBase rIdx aIdx zMemIdx (memLimbs.set (dIdx - aIdx) w)) ∗
            ptsToU32 (((bigBase + BitVec.ofNat 64 (4 * rIdx)) +
              ((BitVec.ofInt 64 q9).truncate 32).signExtend 64 <<< 2) +
              18446744073709486084#64) .full wD) ⊢
            BigBufOwn bigBase rIdx aIdx zMemIdx (memLimbs.set (dIdx - aIdx) wD) :=
        Entails.trans (sepConj_mono (sepForall_elim _ wD) (Entails.refl _))
          (AtomSep.sepImp_elim (Entails.refl _))
      rw [hSetSame] at hE; exact hE
    refine Entails.trans (by sep_perm :
      _ ⊢ ((∀ₛ w : BitVec 32,
          ptsToU32 (((bigBase + BitVec.ofNat 64 (4 * rIdx)) +
            ((BitVec.ofInt 64 q9).truncate 32).signExtend 64 <<< 2) +
            18446744073709486084#64) .full w -∗
            BigBufOwn bigBase rIdx aIdx zMemIdx (memLimbs.set (dIdx - aIdx) w)) ∗
        ptsToU32 (((bigBase + BitVec.ofNat 64 (4 * rIdx)) +
          ((BitVec.ofInt 64 q9).truncate 32).signExtend 64 <<< 2) +
          18446744073709486084#64) .full wD) ∗ _) ?_
    refine Entails.trans (sepConj_mono hRepack (Entails.refl _)) ?_
    have ⟨hDiv, hRem⟩ := evalBinOp_udiv_w32 wD hXLo hXBound
    have hWZE : wD.zeroExtend 64 = BitVec.ofNat 64 wD.toNat := by
      apply BitVec.eq_of_toNat_eq
      change (wD.setWidth 64).toNat = (BitVec.ofNat 64 wD.toNat).toNat
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have hQZE : (BitVec.ofNat 32 (wD.toNat / xVal)).zeroExtend 64 = BitVec.ofNat 64 (wD.toNat / xVal) :=
      bv64_zext32_ofNat _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) wD.isLt)
    have hRZE : (BitVec.ofNat 32 (wD.toNat % xVal)).zeroExtend 64 = BitVec.ofNat 64 (wD.toNat % xVal) :=
      bv64_zext32_ofNat _ (Nat.lt_of_le_of_lt (Nat.mod_le _ _) wD.isLt)
    have hRemEq0 : (BitVec.ofNat 32 (wD.toNat % xVal) == 0#32) = decide (wD.toNat % xVal = 0) := by
      by_cases h0 : wD.toNat % xVal = 0
      · simp [h0]
      · simp only [h0, decide_false, beq_eq_false_iff_ne]
        intro hEq; have := congrArg BitVec.toNat hEq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) wD.isLt)] at this
        exact h0 this
    dsimp only [bigBase] at hSub65532 hSub65528 hPtrEqIff
    change _ ⊢ if (if (wD - evalBinOp BinOp.udiv W.w32 wD (BitVec.truncate 32 (BitVec.ofNat 64 xVal)) *
        BitVec.truncate 32 (BitVec.ofNat 64 xVal) == 0#32) = true then _ else false) = true then _ else _
    rw [trunc32_ofNat64, hRem, hDiv, hWZE, hQZE, hRZE, hRemEq0, hSub65532, hSub65528, hPtrEqIff]
    by_cases hRem0 : wD.toNat % xVal = 0
    · have hRem0T : decide (wD.toNat % xVal = 0) = true := decide_eq_true hRem0
      by_cases hPtrEq : dIdx + 1 = zRawIdx
      · have hPtrEqT : decide (dIdx + 1 = zRawIdx) = true := decide_eq_true hPtrEq
        simp only [hRem0T, hPtrEqT, ↓reduceIte]
        dsimp only at h286; simp only [hNotLt, ↓reduceIte, hGetD] at h286
        exact Entails.trans (by sep_perm) (h286 hRem0 hPtrEq)
      · have hPtrEqF : decide (dIdx + 1 = zRawIdx) = false := decide_eq_false hPtrEq
        simp only [hRem0T, hPtrEqF, ↓reduceIte, Bool.false_eq_true]
        dsimp only at h250; simp only [hNotLt, ↓reduceIte, hGetD] at h250
        exact Entails.trans (by sep_perm) (h250 (fun ⟨_, h⟩ => hPtrEq h))
    · have hRem0F : decide (wD.toNat % xVal = 0) = false := decide_eq_false hRem0
      simp only [hRem0F, Bool.false_eq_true, ↓reduceIte]
      dsimp only at h250; simp only [hNotLt, ↓reduceIte, hGetD] at h250
      exact Entails.trans (by sep_perm) (h250 (fun ⟨h, _⟩ => hRem0 h))
  · -- `%f` zero-prefix case: `rIdx ≤ dIdx < aIdx`, `*d = 0#32`, `q = 0`, `rem = 0`
    have hFocus := bigBufOwn_focus_zero_prefix bigBase rIdx aIdx zMemIdx memLimbs dIdx (by omega) hDLtA
    rw [← hSub65532] at hFocus
    refine Entails.trans (by sep_perm : _ ⊢ BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ _)
      (Entails.trans (sepConj_mono hFocus (Entails.refl _)) ?_)
    prog_steps_block
    refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsToU32 (((bigBase + BitVec.ofNat 64 (4 * rIdx)) +
            ((BitVec.ofInt 64 q9).truncate 32).signExtend 64 <<< 2) +
            18446744073709486084#64) .full 0#32 -∗
          BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs) ∗
        ptsToU32 (((bigBase + BitVec.ofNat 64 (4 * rIdx)) +
            ((BitVec.ofInt 64 q9).truncate 32).signExtend 64 <<< 2) +
            18446744073709486084#64) .full 0#32) ∗ _) ?_
    refine Entails.trans (sepConj_mono (AtomSep.sepImp_elim (Entails.refl _)) (Entails.refl _)) ?_
    have ⟨hDiv0, hRem0⟩ := evalBinOp_udiv_w32 0#32 hXLo hXBound
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_div] at hDiv0 hRem0
    dsimp only [bigBase] at hSub65532 hSub65528 hPtrEqIff
    rw [trunc32_ofNat64, hRem0, hDiv0, hSub65532, hSub65528, hPtrEqIff]
    have hZ0 : (0#32 : BitVec 32).zeroExtend 64 = 0#64 := by decide
    rw [hZ0]
    by_cases hPtrEq : dIdx + 1 = zRawIdx
    · simp only [hPtrEq, beq_self_eq_true, decide_true, ↓reduceIte]
      dsimp only at h286; simp only [hDLtA, ↓reduceIte] at h286
      exact Entails.trans (by sep_perm) (h286 (Nat.zero_mod xVal) hPtrEq)
    · simp only [hPtrEq, beq_self_eq_true, decide_false, ↓reduceIte, Bool.false_eq_true]
      dsimp only at h250; simp only [hDLtA, ↓reduceIte, Nat.zero_div, Nat.zero_mod] at h250
      exact Entails.trans (by sep_perm) (h250 (fun ⟨_, h⟩ => hPtrEq h))

/-! ## 6. Part 1: NEON `pow10` (`b206..b208`), `b248`, `b205`, & Main `bFloatRoundCheck` (`b204`) -/

private theorem wp249_eq_x
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {P : SepProp} {p0 p1 p2 p3 p4 p5 p6 p9 p10 p11 x x' p12 p13 p14 : BitVec 64} {v8 : BitVec 128}
    (hWp : P ⊢ CoreFpWpBlk onExit symAddr sc vc ab post 249
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4, .int .w64 p5,
       .int .w64 p6, .v128 v8, .int .w64 p9, .int .w64 p10, .int .w64 p11, .int .w64 x',
       .int .w64 p12, .int .w64 p13, .int .w64 p14])
    (h : x = x') :
    P ⊢ CoreFpWpBlk onExit symAddr sc vc ab post 249
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4, .int .w64 p5,
       .int .w64 p6, .v128 v8, .int .w64 p9, .int .w64 p10, .int .w64 p11, .int .w64 x,
       .int .w64 p12, .int .w64 p13, .int .w64 p14] := by
  rw [h]; exact hWp

/-- `b206 → b207 → b208 → b249`: NEON `10^(9 - j)` loop for `0 ≤ j ≤ 7`. -/
private theorem core_fp_b206_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {p0 p1 p2 p3 p4 p5 p6 p9 p10 p11 p12 p13 p14 : BitVec 64} {v8 : BitVec 128}
    {R : SepProp} {j : Nat} (hj : j ≤ 7)
    (h249 : (R ∗ ptsToU128 (ab 0 + 160#64) .full zigCst16Off20Val ∗
        ptsToU128 (ab 0 + 176#64) .full zigCst16Off10Val) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 249
        [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
         .int .w64 p5, .int .w64 p6, .v128 v8,
         .int .w64 p9, .int .w64 p10, .int .w64 p11,
         .int .w64 (BitVec.ofNat 64 (10 ^ (9 - j))),
         .int .w64 p12, .int .w64 p13, .int .w64 p14]) :
    (R ∗ ptsToU128 (ab 0 + 160#64) .full zigCst16Off20Val ∗
      ptsToU128 (ab 0 + 176#64) .full zigCst16Off10Val) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 206
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 p5, .int .w64 p6, .v128 v8,
       .int .w64 (BitVec.ofNat 64 j), .int .w64 p9, .int .w64 p10, .int .w64 p11,
       .int .w64 p12, .int .w64 p13, .int .w64 p14, .v128 fpV3Const] := by
  have hCase : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hCase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · prog_steps_block; prog_steps_block; prog_steps_block; prog_steps_block
    refine wp249_eq_x h249 ?_
    simp only [← ProofLib.Arm64.FastExec.fastMapSimdLanes_eq,
      ← ProofLib.Arm64.FastExec.fastZipSimdLanes_eq]; decide +kernel
  · prog_steps_block; prog_steps_block; prog_steps_block; prog_steps_block
    refine wp249_eq_x h249 ?_
    simp only [← ProofLib.Arm64.FastExec.fastMapSimdLanes_eq,
      ← ProofLib.Arm64.FastExec.fastZipSimdLanes_eq]; decide +kernel
  · prog_steps_block; prog_steps_block; prog_steps_block; prog_steps_block
    refine wp249_eq_x h249 ?_
    simp only [← ProofLib.Arm64.FastExec.fastMapSimdLanes_eq,
      ← ProofLib.Arm64.FastExec.fastZipSimdLanes_eq]; decide +kernel
  · prog_steps_block; prog_steps_block; prog_steps_block; prog_steps_block
    refine wp249_eq_x h249 ?_
    simp only [← ProofLib.Arm64.FastExec.fastMapSimdLanes_eq,
      ← ProofLib.Arm64.FastExec.fastZipSimdLanes_eq]; decide +kernel
  · prog_steps_block; prog_steps_block; prog_steps_block
    refine wp249_eq_x h249 ?_
    simp only [← ProofLib.Arm64.FastExec.fastMapSimdLanes_eq,
      ← ProofLib.Arm64.FastExec.fastZipSimdLanes_eq]; decide +kernel
  · prog_steps_block; prog_steps_block; prog_steps_block
    refine wp249_eq_x h249 ?_
    simp only [← ProofLib.Arm64.FastExec.fastMapSimdLanes_eq,
      ← ProofLib.Arm64.FastExec.fastZipSimdLanes_eq]; decide +kernel
  · prog_steps_block; prog_steps_block; prog_steps_block
    refine wp249_eq_x h249 ?_
    simp only [← ProofLib.Arm64.FastExec.fastMapSimdLanes_eq,
      ← ProofLib.Arm64.FastExec.fastZipSimdLanes_eq]; decide +kernel
  · prog_steps_block; prog_steps_block; prog_steps_block
    refine wp249_eq_x h249 ?_
    simp only [← ProofLib.Arm64.FastExec.fastMapSimdLanes_eq,
      ← ProofLib.Arm64.FastExec.fastZipSimdLanes_eq]; decide +kernel

/-- `b205 → (b248 | b206..b208) → b249`: signed division by 9 (`q9`, `j`) and `x = 10^(9 - j)`. -/
private theorem core_fp_b205_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {p0 p1 p2 p3 p4 p5 p6 p9 p10 p11 p12 p13 : BitVec 64} {v8 : BitVec 128}
    {R : SepProp} {need : Int}
    (hNeedLo : -16605 ≤ need) (hNeedHi : need < 16587)
    (h249 :
      let q9 : Int := Int.fdiv need 9 + 16384
      let j : Nat := (need - 9 * Int.fdiv need 9).toNat
      (R ∗ ptsToU128 (ab 0 + 160#64) .full zigCst16Off20Val ∗
        ptsToU128 (ab 0 + 176#64) .full zigCst16Off10Val) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 249
        [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
         .int .w64 p5, .int .w64 p6, .v128 v8,
         .int .w64 p9, .int .w64 p10, .int .w64 p11,
         .int .w64 (BitVec.ofNat 64 (10 ^ (9 - j))),
         .int .w64 (BitVec.ofInt 64 q9), .int .w64 p12, .int .w64 p13]) :
    (R ∗ ptsToU128 (ab 0 + 160#64) .full zigCst16Off20Val ∗
      ptsToU128 (ab 0 + 176#64) .full zigCst16Off10Val) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 205
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 p5, .int .w64 p6, .v128 v8,
       .int .w64 ((BitVec.ofInt 32 need).zeroExtend 64),
       .int .w64 p9, .int .w64 p10, .int .w64 p11,
       .int .w64 p12, .int .w64 p13, .v128 fpV3Const] := by
  let n : Nat := (need + 147456).toNat
  have hNLo : 130851 ≤ n := by dsimp [n]; omega
  have hNHi : n < 164043 := by dsimp [n]; omega
  have hShift := fdiv9_shift need (by omega)
  have hQ9Eq : Int.fdiv need 9 + 16384 = Int.ofNat (n / 9) := by
    have hS1 := hShift.1; dsimp only [n]; omega
  have hJEq : (need - 9 * Int.fdiv need 9).toNat = n % 9 := hShift.2
  have hNeedAdd : BitVec.ofInt 32 need + 147456#32 = BitVec.ofNat 32 n := by
    have h147 : (147456#32 : BitVec 32) = BitVec.ofInt 32 147456 := by decide
    rw [h147, ← BitVec.ofInt_add, ← bv32_ofInt_eq_ofNat]; congr 1; dsimp [n]; omega
  have hMagic := sdiv9_magic_eq n (by omega)
  have hQ9Bv : BitVec.ofNat 64 (n / 9) = BitVec.ofInt 64 (Int.fdiv need 9 + 16384) := by
    rw [hQ9Eq, bv64_ofInt_eq_ofNat]
  have hJ32 :
      BitVec.ofNat 32 n - (((BitVec.ofNat 64 (n / 9)).truncate 32) +
        (((BitVec.ofNat 64 (n / 9)).truncate 32) <<< 3)) =
        BitVec.ofNat 32 (n % 9) := by
    rw [trunc32_ofNat64]
    have hShl : (BitVec.ofNat 32 (n / 9)) <<< 3 = BitVec.ofNat 32 (8 * (n / 9)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : n / 9 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : 8 * (n / 9) < 2 ^ 32),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : n / 9 * 2 ^ 3 < 2 ^ 32)]
      omega
    rw [hShl, ← BitVec.ofNat_add]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : n / 9 + 8 * (n / 9) < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : n % 9 < 2 ^ 32)]
    omega
  have hJZE : (BitVec.ofNat 32 (n % 9)).zeroExtend 64 = BitVec.ofNat 64 (n % 9) :=
    bv64_zext32_ofNat _ (by omega)
  prog_steps_block
  rw [hNeedAdd, hMagic, hJ32, hJZE, hQ9Bv]
  by_cases hJ8 : n % 9 = 8
  · rw [hJ8]
    have hCmp : (7#32).slt (BitVec.ofNat 32 8) = true := by decide
    simp only [hCmp, ↓reduceIte]
    prog_steps_block
    dsimp only at h249
    rw [hJEq, hJ8] at h249
    exact h249
  · have hJLe7 : n % 9 ≤ 7 := by
      have := Nat.mod_lt n (by decide : 0 < 9); omega
    have hCmp : (7#32).slt (BitVec.ofNat 32 (n % 9)) = false := by
      have hCase : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨
          n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 6 ∨ n % 9 = 7 := by omega
      rcases hCase with h | h | h | h | h | h | h | h <;> (rw [h]; decide)
    simp only [hCmp, Bool.false_eq_true, ↓reduceIte]
    dsimp only at h249
    rw [hJEq] at h249
    exact core_fp_b206_ok hJLe7 h249

private theorem rneRoundUp_eq_model (rem x dIdx zIdx : Nat) (odd : Bool)
    (hDLt : dIdx < zIdx) :
    rneRoundUp odd
      (if rem < x / 2 then ⟨0, by decide⟩
       else if rem = x / 2 ∧ dIdx + 1 = zIdx then ⟨1, by decide⟩
       else ⟨2, by decide⟩) =
    (if rem > x / 2 then true
     else if rem < x / 2 then false
     else if dIdx + 1 < zIdx then true
     else odd) := by
  by_cases hLt : rem < x / 2
  · have hNotGt : ¬ (rem > x / 2) := by omega
    simp [hLt, hNotGt, rneRoundUp]
  · by_cases hGt : rem > x / 2
    · have hNe : rem ≠ x / 2 := by omega
      simp [hLt, hGt, hNe, rneRoundUp]
    · have hEq : rem = x / 2 := by omega
      by_cases hLast : dIdx + 1 = zIdx
      · simp [hEq, hLast, rneRoundUp]
      · have hLtZ : dIdx + 1 < zIdx := by omega
        simp [hEq, hLast, hLtZ, rneRoundUp]

/-- **Main Phase 4 Theorem (`bFloatRoundCheck = 204` → `bFloatRoundExit = 302`)**:
    Verifies the complete rounding phase (`b204..b208`, `b248..b274`, and tail `b275..b301`)
    of musl `fmt_fp` inlined inside `printf_core` on ProofLib V5 (`MidProg`), handling both
    active-limb rounding and `%f` zero-prefix / underflow cases, reclaiming all Phase 4 scratch
    slots (`FloatRoundScratch` + `ab 0 + 64..80`), and matching `FmtFp.fmtFpRoundPhase` +
    `FmtFp.fmtFpAdjustG` at `bFloatRoundExit`. -/
public theorem core_fp_round_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {sPtr fAddr cntVal fp wVal eRaw prefixPtr nlArgAddr nlTypeAddr : BitVec 64}
    {v8 : BitVec 128} {t tLower fl noPrefix : BitVec 32}
    {prefixDq : Dfrac} {prefixBytes : List (BitVec 8)}
    {rIdx aIdx zRawIdx zMemIdx p0 : Nat} {e : Int}
    {limbs memLimbs : List (BitVec 32)} {R : SepProp}
    (hDec : FmtFp.isDecFloatConv t = true)
    (hTLow : tLower = t ||| 0x20#32)
    (hRLt : rIdx ≤ 1844) (hALt : aIdx ≤ 1844) (hZRawLe : zRawIdx ≤ 1844) (hZMemLe : zMemIdx ≤ 1844)
    (hP0 : p0 + 16605 < 2 ^ 31)
    (hELo : -16604 ≤ e) (hEHi : e ≤ 16604)
    (hEEq : e = FmtFp.fmtFpCalcE aIdx rIdx limbs)
    (hERaw : eRaw.truncate 32 = BitVec.ofInt 32 e)
    (hLimbsLt : FmtFp.LimbsLtBase limbs)
    (hHeadPos : ∀ h : limbs ≠ [], 1 ≤ (limbs.head h).toNat)
    (hACarry : 1 ≤ aIdx ∨ (∀ h : limbs ≠ [], (limbs.head h).toNat < 500000000))
    (hNonFNonEmpty : tLower ≠ 0x66#32 → limbs = [] → aIdx ≤ rIdx)
    (hPrefix : (noPrefix &&& 1#32) = 0#32 → prefixBytes ≠ [])
    (hMemCovIn : aIdx ≤ rIdx → limbs ≠ [] → rIdx < zMemIdx)
    (hZRel :
      (zRawIdx = aIdx + limbs.length ∧ zRawIdx ≤ zMemIdx ∧
        memLimbs = limbs ++ List.replicate (zMemIdx - zRawIdx) 0#32) ∨
      (tLower = 0x66#32 ∧ limbs = [] ∧ rIdx < aIdx ∧ zRawIdx = aIdx ∧
        zMemIdx = aIdx + memLimbs.length))
    (hEmit :
      let (aIdx', limbs', e') := FmtFp.fmtFpRoundPhase rIdx aIdx p0 (decide (p0 ≠ 0)) tLower limbs
      let (t', p') := FmtFp.fmtFpAdjustG rIdx aIdx' p0 fl t limbs' e'
      ∀ (zOutIdx zOutMem : Nat) (outMemLimbs : List (BitVec 32))
        (z27 e'Raw : BitVec 64) (v8' : BitVec 128),
        e'Raw.truncate 32 = BitVec.ofInt 32 e' →
        v8'.truncate 64 = v8.truncate 64 →
        ((zOutIdx = aIdx' + limbs'.length ∧ zOutIdx ≤ zOutMem ∧ zOutMem ≤ 1844 ∧
            outMemLimbs = limbs' ++ List.replicate (zOutMem - zOutIdx) 0#32 ∧
            ((t' ||| 0x20#32) = 0x66#32 → aIdx' ≤ rIdx → limbs' ≠ [] → rIdx < zOutMem)) ∨
          (tLower = 0x66#32 ∧ limbs' = [] ∧ rIdx < zOutIdx ∧ zOutIdx ≤ aIdx' ∧
            zOutMem = aIdx' + outMemLimbs.length)) →
        zOutIdx ≤ 1844 →
        (R ∗ FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
          FloatRoundScratch ab ∗ ptsToUninit (ab 0 + 64#64) 16 ∗
          FloatRoundReadOnly ab rIdx prefixPtr t fl tLower ∗
          ptsTo prefixPtr prefixDq prefixBytes ∗
          BigBufOwn (ab 0 + 464#64) rIdx aIdx' zOutMem outMemLimbs) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post bFloatRoundExit
          [.int .w64 (t'.zeroExtend 64), .int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
           .int .w64 z27, .int .w64 fp, .v128 v8',
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zOutIdx)),
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx')),
           .int .w64 (BitVec.ofNat 64 p'),
           .int .w64 ((fl &&& FmtFp.flAltForm).zeroExtend 64),
           .int .w64 wVal, .int .w64 e'Raw]) :
    (R ∗ FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
      FloatRoundScratch ab ∗
      ptsToU32 (ab 0 + 64#64) .full noPrefix ∗ ptsToUninit (ab 0 + 68#64) 12 ∗
      FloatRoundReadOnly ab rIdx prefixPtr t fl tLower ∗
      ptsTo prefixPtr prefixDq prefixBytes ∗
      BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx memLimbs) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post bFloatRoundCheck
      (coreFpRoundCheckArgs t tLower sPtr fAddr cntVal
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zRawIdx)) fp v8
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx))
        (BitVec.ofNat 64 p0) wVal eRaw) := by
  let bigBase := ab 0 + 464#64
  have hZRawEq : zRawIdx = aIdx + limbs.length := by
    rcases hZRel with ⟨h1, _, _⟩ | ⟨_, hNil, _, hZ, _⟩
    · exact h1
    · subst hNil; simpa using hZ
  refine Entails.trans (by sep_perm :
    _ ⊢ ((R ∗ FloatPrologueConst ab nlArgAddr nlTypeAddr ∗ FloatRoundScratch ab ∗
        ptsToU32 (ab 0 + 64#64) .full noPrefix ∗ ptsToUninit (ab 0 + 68#64) 12 ∗
        FloatRoundReadOnly ab rIdx prefixPtr t fl tLower ∗
        ptsTo prefixPtr prefixDq prefixBytes) ∗
      BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs)) ?_
  apply bigBufOwn_extract_noWrap; intro hNoWrap
  let need : Int :=
    Int.ofNat p0
    - (if tLower == 0x66#32 then 0 else e)
    - (if tLower == 0x67#32 && decide (p0 ≠ 0) then 1 else 0)
  have hNeedLo : -16605 ≤ need := by
    dsimp [need]; split <;> split <;> omega
  have hNeedHi32 : need < 2 ^ 31 := by
    dsimp [need]; split <;> split <;> omega
  have hNeed32 :
      (BitVec.truncate 32 (BitVec.ofNat 64 p0) -
        if (tLower == 102#32) = true then 0#32 else BitVec.truncate 32 eRaw) -
        (if (!if (BitVec.truncate 32 (BitVec.ofNat 64 p0) != 0#32) = true then tLower == 103#32 else false) = true
         then 0#32 else 1#32) =
        BitVec.ofInt 32 need := by
    rw [trunc32_ofNat64, hERaw]
    have hP0Ne : (BitVec.ofNat 32 p0 != 0#32) = decide (p0 ≠ 0) := by
      by_cases h0 : p0 = 0
      · subst h0; decide
      · simp only [h0, ne_eq, not_false_eq_true, decide_true, bne_iff_ne]
        intro hEq; have := congrArg BitVec.toNat hEq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p0 < 2 ^ 32)] at this
        exact h0 this
    rw [hP0Ne]
    have h1 : (if (tLower == 102#32) = true then 0#32 else BitVec.ofInt 32 e) =
        BitVec.ofInt 32 (if tLower == 0x66#32 then 0 else e) := by
      cases h : (tLower == 102#32) <;> rfl
    have h2 :
        (if (!if decide (p0 ≠ 0) = true then tLower == 103#32 else false) = true then 0#32 else 1#32) =
        BitVec.ofInt 32 (if tLower == 0x67#32 && decide (p0 ≠ 0) then 1 else 0) := by
      cases hP : decide (p0 ≠ 0) <;> cases hG : (tLower == 103#32) <;> rfl
    rw [h1, h2, ← bv32_ofInt_eq_ofNat, bv_ofInt_sub, bv_ofInt_sub]
  have hDiff9 :
      ((bigBase + BitVec.ofNat 64 (4 * zRawIdx) - (bigBase + BitVec.ofNat 64 (4 * rIdx))) <<< 1) +
        (bigBase + BitVec.ofNat 64 (4 * zRawIdx) - (bigBase + BitVec.ofNat 64 (4 * rIdx))).sshiftRight 2 =
        BitVec.ofInt 64 (9 * (Int.ofNat zRawIdx - Int.ofNat rIdx)) := by
    rw [bigPtr_diff_eq]
    exact bigPtr_9x_diff zRawIdx rIdx hZRawLe hRLt
  have hDiff9Sub :
      BitVec.ofInt 64 (9 * (Int.ofNat zRawIdx - Int.ofNat rIdx)) - 9#64 =
        BitVec.ofInt 64 (9 * (Int.ofNat zRawIdx - Int.ofNat rIdx - 1)) := by
    have h9 : (9#64 : BitVec 64) = BitVec.ofInt 64 9 := by decide
    rw [h9, bv_ofInt_sub]; congr 1; omega
  have hSextNeed : (BitVec.ofInt 32 need).signExtend 64 = BitVec.ofInt 64 need :=
    bv64_sext32_ofInt need (by omega) (by omega)
  have hSleIff :
      (BitVec.ofInt 64 (9 * (Int.ofNat zRawIdx - Int.ofNat rIdx - 1))).sle (BitVec.ofInt 64 need) =
        decide (9 * (Int.ofNat zRawIdx - Int.ofNat rIdx - 1) ≤ need) := by
    have hZInt : (zRawIdx : Int) ≤ 1844 := Int.ofNat_le.mpr hZRawLe
    have hRInt : (rIdx : Int) ≤ 1844 := Int.ofNat_le.mpr hRLt
    apply Bool.eq_iff_iff.mpr
    rw [BitVec.sle_iff_toInt_le, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
    simp only [Int.ofNat_eq_natCast]
    rw [Int.bmod_eq_of_le (by omega) (by omega),
      Int.bmod_eq_of_le (by omega) (by omega), decide_eq_true_eq]
  have hRecl64 :
      (ptsToU32 (ab 0 + 64#64) .full noPrefix ∗ ptsToUninit (ab 0 + 68#64) 12) ⊢
        |==> ptsToUninit (ab 0 + 64#64) 16 := by
    simpa [BitVec.add_assoc] using reclaim_u32_uninit12 (ab 0 + 64#64) noPrefix
  unfold coreFpRoundCheckArgs
  prog_steps_block
  dsimp only [bigBase] at hDiff9
  rw [hDiff9, hDiff9Sub, hNeed32, hSextNeed, hSleIff]
  by_cases hSkip : 9 * (Int.ofNat zRawIdx - Int.ofNat rIdx - 1) ≤ need
  · -- `9 * (zRawIdx - rIdx - 1) ≤ need` → skip directly to `b287` (`core_fp_strip_ok`)
    simp only [hSkip, decide_true, ↓reduceIte]
    have hNotCond : ¬ (9 * (Int.ofNat zRawIdx - Int.ofNat rIdx - 1) > need) := by omega
    have hStripRel :
        (zRawIdx = aIdx + limbs.length ∧ zRawIdx ≤ zMemIdx ∧
          memLimbs = limbs ++ List.replicate (zMemIdx - zRawIdx) 0#32) ∨
        (tLower = 0x66#32 ∧ limbs = [] ∧ rIdx < zRawIdx ∧ zRawIdx ≤ aIdx ∧
          zMemIdx = aIdx + memLimbs.length) := by
      rcases hZRel with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5⟩
      · exact Or.inl ⟨h1, h2, h3⟩
      · exact Or.inr ⟨h1, h2, by omega, by omega, h5⟩
    dsimp only [bigBase]
    unfold FloatRoundReadOnly
    refine Entails.trans (by sep_perm)
      (core_fp_strip_ok (fl := fl)
        (R := R ∗ FloatPrologueConst ab nlArgAddr nlTypeAddr ∗ FloatRoundScratch ab ∗
          ptsToU32 (ab 0 + 64#64) .full noPrefix ∗ ptsToUninit (ab 0 + 68#64) 12 ∗
          ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 (4 * rIdx)) ∗
          ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
          ptsToU32 (ab 0 + 96#64) .full t ∗
          ptsToU32 (ab 0 + 108#64) .full tLower ∗
          ptsTo prefixPtr prefixDq prefixBytes)
        hDec hTLow hRLt hALt hZRawLe hP0 hELo hEHi hERaw hLimbsLt hStripRel ?_)
    dsimp only; intro zOutIdx zOutMem outMemLimbs z27 hOutRel hOutLe
    refine Entails.trans ?_ coreFpWpBlk_bFloatRoundExit_bupd
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono hRecl64 (Entails.refl _))
        (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
    have hPhaseEq :
        FmtFp.fmtFpRoundPhase rIdx aIdx p0 (decide (p0 ≠ 0)) tLower limbs =
          (aIdx, FmtFp.stripTrailingZeroLimbs limbs, e) := by
      unfold FmtFp.fmtFpRoundPhase
      rw [← hEEq, ← hZRawEq]
      have hCondF : decide (9 * (Int.ofNat zRawIdx - Int.ofNat rIdx - 1) > need) = false :=
        decide_eq_false hNotCond
      change (match (if !(decide (9 * (Int.ofNat zRawIdx - Int.ofNat rIdx - 1) > need)) = true then
          (aIdx, limbs, e) else _) with | (aIdx1, limbs1, e1) => (aIdx1, FmtFp.stripTrailingZeroLimbs limbs1, e1)) = _
      rw [hCondF]; rfl
    have hOutRel' :
        (zOutIdx = aIdx + (FmtFp.stripTrailingZeroLimbs limbs).length ∧ zOutIdx ≤ zOutMem ∧
          zOutMem ≤ 1844 ∧
          outMemLimbs = FmtFp.stripTrailingZeroLimbs limbs ++ List.replicate (zOutMem - zOutIdx) 0#32 ∧
          ((FmtFp.fmtFpAdjustG rIdx aIdx p0 fl t (FmtFp.stripTrailingZeroLimbs limbs) e).1 ||| 0x20#32 = 0x66#32 →
            aIdx ≤ rIdx → FmtFp.stripTrailingZeroLimbs limbs ≠ [] → rIdx < zOutMem)) ∨
        (tLower = 0x66#32 ∧ FmtFp.stripTrailingZeroLimbs limbs = [] ∧ rIdx < zOutIdx ∧ zOutIdx ≤ aIdx ∧
          zOutMem = aIdx + outMemLimbs.length) := by
      rcases hOutRel with ⟨hZ1, hZ2, _, hZMemLeOut, hOutLe1844, hMemOut⟩ | hR
      · refine Or.inl ⟨hZ1, hZ2, hOutLe1844, hMemOut, fun _ hALeR hNe => ?_⟩
        have hLimbsNe : limbs ≠ [] := fun hNil => hNe (by rw [hNil]; rfl)
        exact Nat.lt_of_lt_of_le (hMemCovIn hALeR hLimbsNe) hZMemLeOut
      · exact Or.inr hR
    dsimp only at hEmit
    rw [hPhaseEq] at hEmit
    refine Entails.trans ?_ (hEmit zOutIdx zOutMem outMemLimbs z27 eRaw v8 hERaw rfl hOutRel' hOutLe)
    unfold FloatRoundReadOnly; sep_perm
  · -- `9 * (zRawIdx - rIdx - 1) > need` → `b205`
    simp only [hSkip, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hCondTrue : 9 * (Int.ofNat zRawIdx - Int.ofNat rIdx - 1) > need := by omega
    have hNeedHi : need < 16587 := by
      have hZInt : Int.ofNat zRawIdx ≤ 1844 := Int.ofNat_le.mpr hZRawLe
      have hRInt : (0 : Int) ≤ Int.ofNat rIdx := Int.natCast_nonneg rIdx
      omega
    have hBounds := dIdx_bounds_of_roundCond hLimbsLt hNonFNonEmpty hZRawEq
      (by rw [← hEEq]; exact hCondTrue)
    dsimp only at hBounds
    rw [← hEEq] at hBounds
    let q9 : Int := Int.fdiv need 9 + 16384
    let j : Nat := (need - 9 * Int.fdiv need 9).toNat
    let xVal : Nat := 10 ^ (9 - j)
    let dIdx : Nat := (Int.ofNat rIdx + Int.fdiv need 9 + 1).toNat
    have hSh1 : Int.fdiv need 9 = Int.ofNat ((need + 147456).toNat / 9) - 16384 :=
      (fdiv9_shift need (by omega)).1
    have hNHi : (need + 147456).toNat < 164043 := by omega
    have hQ9Lo : -(2 ^ 31 : Int) ≤ q9 := by
      dsimp only [q9]; rw [hSh1]; simp only [Int.ofNat_eq_natCast]; omega
    have hQ9Hi : q9 < 2 ^ 31 := by
      dsimp only [q9]; rw [hSh1]; simp only [Int.ofNat_eq_natCast]; omega
    have hDIdxEq : Int.ofNat dIdx = Int.ofNat rIdx + q9 - 16383 := by
      have hDNonneg : 0 ≤ Int.ofNat rIdx + Int.fdiv need 9 + 1 := hBounds.1
      dsimp only [dIdx, q9]
      exact Int.ofNat_toNat (Int.ofNat rIdx + Int.fdiv need 9 + 1) |>.trans (by omega)
    have hDLtZ : dIdx < zRawIdx := hBounds.2.1
    have hJLe8 : j ≤ 8 := by
      have hSh := fdiv9_shift need (by omega)
      dsimp only [j]; rw [hSh.2]; exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have ⟨hXLo, hXLe, _, _⟩ := pow10_props j hJLe8
    have hDMode :
        (aIdx ≤ dIdx ∧ zRawIdx = aIdx + limbs.length ∧ zRawIdx ≤ zMemIdx ∧
          memLimbs = limbs ++ List.replicate (zMemIdx - zRawIdx) 0#32) ∨
        (tLower = 0x66#32 ∧ rIdx ≤ dIdx ∧ dIdx < aIdx ∧
          zRawIdx ≤ zMemIdx ∧ zMemIdx = aIdx + memLimbs.length) := by
      by_cases hDA : aIdx ≤ dIdx
      · left
        rcases hZRel with ⟨h1, h2, h3⟩ | ⟨_, _, _, hZ, _⟩
        · exact ⟨hDA, h1, h2, h3⟩
        · omega
      · right
        have hDLtA : dIdx < aIdx := by omega
        have hF : tLower = 0x66#32 := by
          by_cases h : tLower = 0x66#32
          · exact h
          · exact False.elim (hDA (hBounds.2.2.1 h))
        have hRLtD : rIdx < dIdx := hBounds.2.2.2 hF
        rcases hZRel with ⟨h1, h2, h3⟩ | ⟨_, _, _, hZ, hZM⟩
        · have hLenM : memLimbs.length = limbs.length + (zMemIdx - zRawIdx) := by
            rw [h3, List.length_append, List.length_replicate]
          exact ⟨hF, by omega, hDLtA, by omega, by omega⟩
        · exact ⟨hF, by omega, hDLtA, by omega, hZM⟩
    -- Split `FloatPrologueConst` for `b205..b208` (`+160`, `+176`) and `b250` (`+144`)
    refine Entails.trans (by sep_perm :
      _ ⊢ FloatPrologueConst ab nlArgAddr nlTypeAddr ∗ _)
      (Entails.trans (sepConj_mono (floatPrologueConst_split ab nlArgAddr nlTypeAddr) (Entails.refl _)) ?_)
    -- `b205 → (b248 | b206..b208) → b249`
    refine Entails.trans (by sep_perm)
      (core_fp_b205_ok
        (R := R ∗ ptsToU128 (ab 0 + 144#64) .full zigCst16Off30Val ∗
          FloatPrologueRest ab nlArgAddr nlTypeAddr ∗ FloatRoundScratch ab ∗
          ptsToU32 (ab 0 + 64#64) .full noPrefix ∗ ptsToUninit (ab 0 + 68#64) 12 ∗
          FloatRoundReadOnly ab rIdx prefixPtr t fl tLower ∗
          ptsTo prefixPtr prefixDq prefixBytes ∗
          BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs)
        hNeedLo hNeedHi ?_)
    dsimp only
    -- `b249`: load `*d`, divide by `xVal`, branch to `b286` or `b250`
    dsimp only [bigBase]
    refine Entails.trans (by sep_perm)
      (core_fp_b249_ok (dIdx := dIdx)
        (R := R ∗ ptsToU128 (ab 0 + 144#64) .full zigCst16Off30Val ∗
          ptsToU128 (ab 0 + 160#64) .full zigCst16Off20Val ∗
          ptsToU128 (ab 0 + 176#64) .full zigCst16Off10Val ∗
          FloatPrologueRest ab nlArgAddr nlTypeAddr ∗ FloatRoundScratch ab ∗
          ptsToU32 (ab 0 + 64#64) .full noPrefix ∗ ptsToUninit (ab 0 + 68#64) 12 ∗
          FloatRoundReadOnly ab rIdx prefixPtr t fl tLower ∗
          ptsTo prefixPtr prefixDq prefixBytes)
        hNoWrap hZRawLe hDLtZ hQ9Lo hQ9Hi hDIdxEq hXLo hXLe hLimbsLt hDMode ?_ ?_)
    · -- `h286`: `rem == 0 ∧ dIdx + 1 == zRawIdx` → `core_fp_b286_any_ok`
      dsimp only; intro hRem0 hDLast
      -- Merge `FloatPrologueConst` back
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU128 (ab 0 + 144#64) .full zigCst16Off30Val ∗
            ptsToU128 (ab 0 + 160#64) .full zigCst16Off20Val ∗
            ptsToU128 (ab 0 + 176#64) .full zigCst16Off10Val ∗
            FloatPrologueRest ab nlArgAddr nlTypeAddr) ∗ _)
        (Entails.trans (sepConj_mono (floatPrologueConst_merge ab nlArgAddr nlTypeAddr) (Entails.refl _)) ?_)
      rcases hDMode with ⟨hALeD, hZEq, hZRawLeMem, hMemEq⟩ | ⟨hF, hRLeD, hDLtA, hZRawLeMem, hZMemEq⟩
      · -- Active limb case (`aIdx ≤ dIdx`, `dIdx + 1 = zRawIdx`)
        have hNotLtA : ¬ (dIdx < aIdx) := by omega
        simp only [hNotLtA, ↓reduceIte] at hRem0
        have hStopRel :
            (aIdx ≤ dIdx ∧ dIdx + 1 = aIdx + limbs.length ∧ limbs.length ≤ memLimbs.length ∧
              memLimbs.take limbs.length = limbs ∧
              ((zRawIdx = zMemIdx ∧ zMemIdx = aIdx + memLimbs.length) ∨
                (zRawIdx = dIdx + 1 ∧ zRawIdx ≤ zMemIdx ∧
                  memLimbs = limbs ++ List.replicate (zMemIdx - zRawIdx) 0#32))) ∨
            (tLower = 0x66#32 ∧ limbs = [] ∧ rIdx ≤ dIdx ∧ dIdx < aIdx ∧
              zRawIdx ≤ zMemIdx ∧ zMemIdx = aIdx + memLimbs.length) := by
          left
          have hMemLen : limbs.length ≤ memLimbs.length := by
            rw [hMemEq, List.length_append]; omega
          have hTake : memLimbs.take limbs.length = limbs := by
            rw [hMemEq]; exact List.take_left
          exact ⟨hALeD, by omega, hMemLen, hTake, Or.inr ⟨hDLast.symm, hZRawLeMem, hMemEq⟩⟩
        unfold FloatRoundReadOnly
        refine Entails.trans (by sep_perm)
          (core_fp_b286_any_ok (fl := fl)
            (R := R ∗ FloatPrologueConst ab nlArgAddr nlTypeAddr ∗ FloatRoundScratch ab ∗
              ptsToU32 (ab 0 + 64#64) .full noPrefix ∗ ptsToUninit (ab 0 + 68#64) 12 ∗
              ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 (4 * rIdx)) ∗
              ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
              ptsToU32 (ab 0 + 96#64) .full t ∗
              ptsToU32 (ab 0 + 108#64) .full tLower ∗
              ptsTo prefixPtr prefixDq prefixBytes)
            hDec hTLow hRLt hALt hZRawLe hZMemLe hDLtZ hP0 hELo hEHi hERaw hLimbsLt hStopRel ?_)
        dsimp only; intro zOutIdx zOutMem outMemLimbs z27 hOutRel hOutLe
        refine Entails.trans ?_ coreFpWpBlk_bFloatRoundExit_bupd
        refine Entails.trans (by sep_perm)
          (Entails.trans (sepConj_mono hRecl64 (Entails.refl _))
            (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
        have hPhaseEq :
            FmtFp.fmtFpRoundPhase rIdx aIdx p0 (decide (p0 ≠ 0)) tLower limbs =
              (aIdx, FmtFp.stripTrailingZeroLimbs limbs, e) := by
          unfold FmtFp.fmtFpRoundPhase
          rw [← hEEq, ← hZRawEq]
          have hCondT : decide (9 * (Int.ofNat zRawIdx - Int.ofNat rIdx - 1) > need) = true :=
            decide_eq_true hCondTrue
          have hRemEqB : ((limbs.getD (dIdx - aIdx) 0#32).toNat % xVal == 0 &&
              (dIdx + 1 == zRawIdx)) = true :=
            Bool.and_eq_true _ _ |>.mpr ⟨beq_iff_eq.mpr hRem0, beq_iff_eq.mpr hDLast⟩
          change (match (if !(decide (9 * (Int.ofNat zRawIdx - Int.ofNat rIdx - 1) > need)) = true then
              (aIdx, limbs, e)
            else if dIdx < aIdx then (aIdx, [], e)
            else if ((limbs.getD (dIdx - aIdx) 0#32).toNat % xVal == 0 && (dIdx + 1 == zRawIdx)) = true then
              (aIdx, limbs, e)
            else _) with | (aIdx1, limbs1, e1) => (aIdx1, FmtFp.stripTrailingZeroLimbs limbs1, e1)) = _
          simp only [hCondT, hNotLtA, hRemEqB, ↓reduceIte]; rfl
        have hOutRel' :
            (zOutIdx = aIdx + (FmtFp.stripTrailingZeroLimbs limbs).length ∧ zOutIdx ≤ zOutMem ∧
              zOutMem ≤ 1844 ∧
              outMemLimbs = FmtFp.stripTrailingZeroLimbs limbs ++ List.replicate (zOutMem - zOutIdx) 0#32 ∧
              ((FmtFp.fmtFpAdjustG rIdx aIdx p0 fl t (FmtFp.stripTrailingZeroLimbs limbs) e).1 ||| 0x20#32 = 0x66#32 →
                aIdx ≤ rIdx → FmtFp.stripTrailingZeroLimbs limbs ≠ [] → rIdx < zOutMem)) ∨
            (tLower = 0x66#32 ∧ FmtFp.stripTrailingZeroLimbs limbs = [] ∧ rIdx < zOutIdx ∧ zOutIdx ≤ aIdx ∧
              zOutMem = aIdx + outMemLimbs.length) := by
          rcases hOutRel with ⟨hZ1, hZ2, hDLeOut, hOutLe1844, hMemOut⟩ | hR
          · refine Or.inl ⟨hZ1, hZ2, hOutLe1844, hMemOut, fun hOutF hALeR hNe => ?_⟩
            have hLimbsNe : limbs ≠ [] := fun hNil => hNe (by rw [hNil]; rfl)
            have hEGe9 : 9 * (Int.ofNat rIdx - Int.ofNat aIdx) ≤ e := by
              rw [hEEq]; exact fmtFpCalcE_ge_9x hLimbsNe
            exact rIdx_lt_zOutMem_of_round hDec hTLow (Int.le_refl e) hEGe9
              (by dsimp only [q9, need] at hDIdxEq ⊢; omega) hZ1 hZ2 hDLeOut hOutF hALeR hNe
          · exact Or.inr hR
        dsimp only at hEmit
        rw [hPhaseEq] at hEmit
        refine Entails.trans ?_ (hEmit zOutIdx zOutMem outMemLimbs z27 eRaw v8 hERaw rfl hOutRel' hOutLe)
        unfold FloatRoundReadOnly; sep_perm
      · -- `%f` zero-prefix case (`dIdx < aIdx`, `dIdx + 1 = zRawIdx`)
        unfold FloatRoundReadOnly
        refine Entails.trans (by sep_perm)
          (core_fp_b286_any_ok (fl := fl) (limbs := [])
            (R := R ∗ FloatPrologueConst ab nlArgAddr nlTypeAddr ∗ FloatRoundScratch ab ∗
              ptsToU32 (ab 0 + 64#64) .full noPrefix ∗ ptsToUninit (ab 0 + 68#64) 12 ∗
              ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 (4 * rIdx)) ∗
              ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
              ptsToU32 (ab 0 + 96#64) .full t ∗
              ptsToU32 (ab 0 + 108#64) .full tLower ∗
              ptsTo prefixPtr prefixDq prefixBytes)
            hDec hTLow hRLt hALt hZRawLe hZMemLe hDLtZ hP0 hELo hEHi hERaw
            (fun _ h => False.elim (List.not_mem_nil h))
            (Or.inr ⟨hF, rfl, hRLeD, hDLtA, hZRawLeMem, hZMemEq⟩) ?_)
        dsimp only; intro zOutIdx zOutMem outMemLimbs z27 hOutRel hOutLe
        refine Entails.trans ?_ coreFpWpBlk_bFloatRoundExit_bupd
        refine Entails.trans (by sep_perm)
          (Entails.trans (sepConj_mono hRecl64 (Entails.refl _))
            (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
        have hPhaseEq :
            FmtFp.fmtFpRoundPhase rIdx aIdx p0 (decide (p0 ≠ 0)) tLower limbs =
              (aIdx, FmtFp.stripTrailingZeroLimbs [], e) := by
          unfold FmtFp.fmtFpRoundPhase
          rw [← hEEq, ← hZRawEq]
          have hCondT : decide (9 * (Int.ofNat zRawIdx - Int.ofNat rIdx - 1) > need) = true :=
            decide_eq_true hCondTrue
          change (match (if !(decide (9 * (Int.ofNat zRawIdx - Int.ofNat rIdx - 1) > need)) = true then
              (aIdx, limbs, e)
            else if dIdx < aIdx then (aIdx, [], e)
            else _) with | (aIdx1, limbs1, e1) => (aIdx1, FmtFp.stripTrailingZeroLimbs limbs1, e1)) = _
          simp only [hCondT, hDLtA, ↓reduceIte]; rfl
        have hOutRel' :
            (zOutIdx = aIdx + (FmtFp.stripTrailingZeroLimbs []).length ∧ zOutIdx ≤ zOutMem ∧
              zOutMem ≤ 1844 ∧
              outMemLimbs = FmtFp.stripTrailingZeroLimbs [] ++ List.replicate (zOutMem - zOutIdx) 0#32 ∧
              ((FmtFp.fmtFpAdjustG rIdx aIdx p0 fl t (FmtFp.stripTrailingZeroLimbs []) e).1 ||| 0x20#32 = 0x66#32 →
                aIdx ≤ rIdx → FmtFp.stripTrailingZeroLimbs [] ≠ [] → rIdx < zOutMem)) ∨
            (tLower = 0x66#32 ∧ FmtFp.stripTrailingZeroLimbs [] = [] ∧ rIdx < zOutIdx ∧ zOutIdx ≤ aIdx ∧
              zOutMem = aIdx + outMemLimbs.length) := by
          rcases hOutRel with ⟨hZ1, hZ2, _, hOutLe1844, hMemOut⟩ | hR
          · exact Or.inl ⟨hZ1, hZ2, hOutLe1844, hMemOut, fun _ _ hNe => absurd rfl hNe⟩
          · exact Or.inr hR
        dsimp only at hEmit
        rw [hPhaseEq] at hEmit
        refine Entails.trans ?_ (hEmit zOutIdx zOutMem outMemLimbs z27 eRaw v8 hERaw rfl hOutRel' hOutLe)
        unfold FloatRoundReadOnly; sep_perm
    · -- `h250`: `¬ (rem == 0 ∧ dIdx + 1 == zRawIdx)` → drop trailing zeros in active case, then `b250 → b255 → b271 → b274`
      dsimp only; intro hNotSkip286
      refine Entails.trans ?_ coreFpWpBlk_b250_bupd
      have hNormBuf :
          BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx memLimbs ⊢
          |==> (∃ₛ zM' : Nat, ∃ₛ mL' : List (BitVec 32),
            ⌜zM' ≤ 1844 ∧
              ((aIdx ≤ dIdx ∧ zRawIdx = aIdx + limbs.length ∧ zM' = zRawIdx ∧ mL' = limbs) ∨
               (tLower = 0x66#32 ∧ rIdx ≤ dIdx ∧ dIdx < aIdx ∧
                 zRawIdx ≤ zM' ∧ zM' = aIdx + mL'.length))⌝ ∗
            BigBufOwn (ab 0 + 464#64) rIdx aIdx zM' mL') := by
        rcases hDMode with ⟨hALeD, hZEq, hZRawLeMem, hMemEq⟩ | ⟨hF, hRLeD, hDLtA, hZRawLeMem, hZMemEq⟩
        · have hDrop := bigBufOwn_drop_trailing_zeros (ab 0 + 464#64) rIdx aIdx zRawIdx limbs (zMemIdx - zRawIdx)
          rw [Nat.add_sub_of_le hZRawLeMem, ← hMemEq] at hDrop
          refine Entails.trans hDrop (bupd_mono ?_)
          refine Entails.trans ?_ (sepExists_intro _ zRawIdx)
          refine Entails.trans ?_ (sepExists_intro _ limbs)
          exact pure_sepConj_intro_left ⟨hZRawLe, Or.inl ⟨hALeD, hZEq, rfl, rfl⟩⟩ (Entails.refl _)
        · refine Entails.trans (bupd_intro _) (bupd_mono ?_)
          refine Entails.trans ?_ (sepExists_intro _ zMemIdx)
          refine Entails.trans ?_ (sepExists_intro _ memLimbs)
          exact pure_sepConj_intro_left ⟨hZMemLe, Or.inr ⟨hF, hRLeD, hDLtA, hZRawLeMem, hZMemEq⟩⟩ (Entails.refl _)
      refine Entails.trans (by sep_perm : _ ⊢ BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx memLimbs ∗ _) ?_
      refine Entails.trans (sepConj_mono hNormBuf (Entails.refl _))
        (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
      refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) ?_
      apply sepExists_elim; intro zMem'
      refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) ?_
      apply sepExists_elim; intro memLimbs'
      refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
      apply pure_sepConj_elim_left; intro ⟨hZMemLe', hDMode'⟩
      let limbD : Nat := if dIdx < aIdx then 0 else (limbs.getD (dIdx - aIdx) 0#32).toNat
      have hLimbDLt : limbD < FmtFp.BASE := by
        dsimp [limbD]
        split
        · simp [FmtFp.BASE]
        · rename_i hNotLtA
          rcases hDMode' with ⟨hALeD, hZEq, _, _⟩ | ⟨_, _, hDLtA, _, _⟩
          · have hRelLt : dIdx - aIdx < limbs.length := by omega
            have hGet : limbs.getD (dIdx - aIdx) 0#32 = limbs[dIdx - aIdx]'hRelLt := by
              simp [List.getD_eq_getElem?_getD, hRelLt]
            rw [hGet]
            exact hLimbsLt _ (List.getElem_mem hRelLt)
          · exact False.elim (hNotLtA hDLtA)
      have hQBound : limbD / xVal < 2 ^ 32 := by
        have := Nat.div_le_self limbD xVal; simp [FmtFp.BASE] at hLimbDLt; omega
      have hRemLt : limbD % xVal < xVal := Nat.mod_lt limbD (by omega)
      have hRemBound : limbD % xVal < 2 ^ 32 := by
        have : xVal ≤ 1000000000 := hXLe; omega
      have hMemRel : aIdx < dIdx → zRawIdx = aIdx + limbs.length ∧ zMem' = zRawIdx ∧
          memLimbs' = limbs ∧ dIdx < zRawIdx := by
        intro hALtD
        rcases hDMode' with ⟨_, h1, h2, h3⟩ | ⟨_, _, hDLtA, _, _⟩
        · exact ⟨h1, h2, h3, hDLtZ⟩
        · omega
      -- `b250`: compute `round` (`f128RoundEven` / `f128RoundOdd`)
      refine Entails.trans (by sep_perm)
        (core_fp_b250_ok
          (R := R ∗ ptsToU128 (ab 0 + 160#64) .full zigCst16Off20Val ∗
            ptsToU128 (ab 0 + 176#64) .full zigCst16Off10Val ∗
            FloatPrologueRest ab nlArgAddr nlTypeAddr ∗
            ptsToU32 (ab 0 + 64#64) .full noPrefix ∗ ptsToUninit (ab 0 + 68#64) 12 ∗
            FloatRoundReadOnly ab rIdx prefixPtr t fl tLower ∗
            ptsTo prefixPtr prefixDq prefixBytes)
          hNoWrap hALt (by omega) hZRawLe hQ9Lo hQ9Hi hDIdxEq hXLe hLimbDLt hQBound hRemBound hMemRel ?_)
      dsimp only; intro v8_1 hV8_1
      let odd : Bool :=
        if limbD / xVal % 2 == 1 then true
        else if xVal == 1000000000 && aIdx < dIdx then
          ((limbs.getD (dIdx - aIdx - 1) 0#32).toNat % 2) == 1
        else false
      -- `b255`: select `small ∈ {0.5, 1.0, 1.5}`
      refine Entails.trans (by dsimp only [q9, xVal, j, limbD, odd]; sep_perm)
        (core_fp_b255_ok (noPrefix := noPrefix)
          (R := R ∗ ptsToU128 (ab 0 + 144#64) .full zigCst16Off30Val ∗
            ptsToU128 (ab 0 + 160#64) .full zigCst16Off20Val ∗
            ptsToU128 (ab 0 + 176#64) .full zigCst16Off10Val ∗
            FloatPrologueRest ab nlArgAddr nlTypeAddr ∗
            ptsToU64 (ab 0) .full (((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)) +
              ((BitVec.ofInt 64 q9).truncate 32).signExtend 64 <<< 2) ∗
            ptsToU64 (ab 0 + 8#64) .full (BitVec.ofInt 64 q9) ∗
            ptsToUninit (ab 0 + 24#64) 8 ∗
            ptsToU32 (ab 0 + 44#64) .full (BitVec.ofNat 32 limbD) ∗
            ptsToU32 (ab 0 + 48#64) .full (BitVec.ofNat 32 xVal) ∗
            ptsToUninit (ab 0 + 68#64) 12 ∗
            FloatRoundReadOnly ab rIdx prefixPtr t fl tLower ∗
            ptsTo prefixPtr prefixDq prefixBytes ∗
            ptsToU64 (ab 0 + 112#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * dIdx)) ∗
            ptsToU128 (ab 0 + 288#64) .full (rneRoundVal false odd) ∗
            BigBufOwn (ab 0 + 464#64) rIdx aIdx zMem' memLimbs')
          hNoWrap hDLtZ hZRawLe hXLo hXLe hRemLt ?_)
      dsimp only; intro d0 hD0
      -- `b271`: extend `small` to `f128` and negate if `prefix == "-"`
      unfold FloatRoundReadOnly
      refine Entails.trans (by sep_perm)
        (core_fp_b271_ok
          (dPlus4 := (ab 0 + 464#64) + BitVec.ofNat 64 (4 * (dIdx + 1)))
          (limbD := BitVec.ofNat 32 limbD)
          (prefixPtr := prefixPtr) (prefixDq := prefixDq)
          (dPtr := (ab 0 + 464#64) + BitVec.ofNat 64 (4 * dIdx))
          (odd := odd)
          (R := R ∗ ptsToU128 (ab 0 + 144#64) .full zigCst16Off30Val ∗
            ptsToU128 (ab 0 + 160#64) .full zigCst16Off20Val ∗
            ptsToU128 (ab 0 + 176#64) .full zigCst16Off10Val ∗
            FloatPrologueRest ab nlArgAddr nlTypeAddr ∗
            ptsToU64 (ab 0) .full (((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)) +
              ((BitVec.ofInt 64 q9).truncate 32).signExtend 64 <<< 2) ∗
            ptsToU64 (ab 0 + 8#64) .full (BitVec.ofInt 64 q9) ∗
            ptsToU32 (ab 0 + 48#64) .full (BitVec.ofNat 32 xVal) ∗
            ptsToU32 (ab 0 + 52#64) .full (BitVec.ofNat 32 (limbD % xVal)) ∗
            ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 (4 * rIdx)) ∗
            ptsToU32 (ab 0 + 96#64) .full t ∗
            ptsToU32 (ab 0 + 104#64) .full fl ∗
            ptsToU32 (ab 0 + 108#64) .full tLower ∗
            BigBufOwn (ab 0 + 464#64) rIdx aIdx zMem' memLimbs')
          hD0 hPrefix ?_)
      intro isNeg Slot16 Slot64 v8_2 hSlot16 hSlot64 hV8_2
      -- Merge `FloatPrologueConst` back before `b274`
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU128 (ab 0 + 144#64) .full zigCst16Off30Val ∗
            ptsToU128 (ab 0 + 160#64) .full zigCst16Off20Val ∗
            ptsToU128 (ab 0 + 176#64) .full zigCst16Off10Val ∗
            FloatPrologueRest ab nlArgAddr nlTypeAddr) ∗ _)
        (Entails.trans (sepConj_mono (floatPrologueConst_merge ab nlArgAddr nlTypeAddr) (Entails.refl _)) ?_)
      have hLimbZE : (BitVec.ofNat 32 limbD).zeroExtend 64 = BitVec.ofNat 64 limbD :=
        bv64_zext32_ofNat limbD (by simp [FmtFp.BASE] at hLimbDLt; omega)
      rw [hLimbZE]
      have hBaseDLe : (limbD - limbD % xVal) + xVal ≤ FmtFp.BASE :=
        baseD_add_x_le_BASE limbD j hLimbDLt hJLe8
      have hSumIfZeroA : aIdx = 0 → dIdx = 0 →
          rneRoundUp
            (if limbD / xVal % 2 == 1 then true
             else if xVal == 1000000000 && aIdx < dIdx then
               ((limbs.getD (dIdx - aIdx - 1) 0#32).toNat % 2) == 1
             else false)
            (if limbD % xVal < xVal / 2 then ⟨0, by decide⟩
             else if limbD % xVal = xVal / 2 ∧ dIdx + 1 = zRawIdx then ⟨1, by decide⟩
             else ⟨2, by decide⟩) = true →
          (limbD - limbD % xVal) + xVal ≤ 999999999 := by
        intro hA0 hD0Eq hUp
        have hLtHalf : limbD < 500000000 := by
          have hNotNil : limbs ≠ [] := by
            intro hNil; simp [hNil] at hZRawEq; omega
          have hHeadEq : limbs.getD 0 0#32 = limbs.head hNotNil := by
            cases limbs with
            | nil => exact False.elim (hNotNil rfl)
            | cons hd tl => rfl
          have hLimbEq : limbD = (limbs.head hNotNil).toNat := by
            dsimp [limbD]; rw [hA0, hD0Eq]
            simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, hHeadEq]
          rw [hLimbEq]
          rcases hACarry with hA1 | hLt5
          · omega
          · exact hLt5 hNotNil
        have hGeHalf : xVal / 2 ≤ limbD % xVal := by
          refine Nat.le_of_not_lt fun hLt => ?_
          simp only [hLt, ↓reduceIte, rneRoundUp] at hUp
          exact Bool.noConfusion hUp
        exact sumIfZeroA_of_roundUp limbD j hJLe8 hLtHalf hGeHalf
      have hMode274 :
          (aIdx ≤ dIdx ∧ zRawIdx = aIdx + limbs.length ∧ zMem' = zRawIdx ∧ memLimbs' = limbs ∧
            (limbs.getD (dIdx - aIdx) 0#32).toNat = limbD) ∨
          (tLower = 0x66#32 ∧ rIdx ≤ dIdx ∧ dIdx < aIdx ∧
            zRawIdx ≤ zMem' ∧ zMem' = aIdx + memLimbs'.length ∧
            limbD = 0 ∧ limbD % xVal = 0 ∧
            (if limbD % xVal < xVal / 2 then (⟨0, by decide⟩ : Fin 3)
             else if limbD % xVal = xVal / 2 ∧ dIdx + 1 = zRawIdx then ⟨1, by decide⟩
             else ⟨2, by decide⟩).val = 0) := by
        rcases hDMode' with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩
        · left; refine ⟨h1, h2, h3, h4, ?_⟩
          have hNotLtA : ¬ (dIdx < aIdx) := by omega
          dsimp [limbD]; simp [hNotLtA]
        · right
          have hL0 : limbD = 0 := by dsimp [limbD]; simp [h3]
          have hR0 : limbD % xVal = 0 := by rw [hL0]; exact Nat.zero_mod xVal
          have h0Lt : 0 < xVal / 2 := by omega
          refine ⟨h1, h2, h3, h4, h5, hL0, hR0, ?_⟩
          simp [hR0, h0Lt]
      -- `b274`: write `*d -= rem`, IEEE RNE test, branch to `b285` or `b275` (`core_fp_round_up_ok`)
      refine Entails.trans (by unfold FloatRoundReadOnly; dsimp only [odd]; sep_perm)
        (core_fp_b274_ok (R := R) (fl := fl) (t := t) (tLower := tLower) (q9 := q9)
          (xVal := xVal) (limbD := limbD) (remVal := limbD % xVal)
          (prefixPtr := prefixPtr) (prefixDq := prefixDq) (prefixBytes := prefixBytes)
          (nlArgAddr := nlArgAddr) (nlTypeAddr := nlTypeAddr)
          (dBase := ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)) +
            ((BitVec.ofInt 64 q9).truncate 32).signExtend 64 <<< 2)
          hSlot16 hSlot64
          hDec hTLow hRLt hALt hZRawLe hZMemLe' hDLtZ hQ9Lo hQ9Hi hDIdxEq hP0 hELo hEHi hERaw
          hXLo hXLe (Nat.mod_le limbD xVal) hLimbDLt hBaseDLe hLimbsLt hHeadPos hACarry
          hSumIfZeroA hMode274 ?_)
      -- Match `core_fp_b274_ok`'s exit state with `FmtFp.fmtFpRoundPhase`
      have hPhaseEq :
          FmtFp.fmtFpRoundPhase rIdx aIdx p0 (decide (p0 ≠ 0)) tLower limbs =
            let baseD := limbD - limbD % xVal
            let (aIdx', ls1, e') :=
              if dIdx < aIdx then (aIdx, [], e)
              else
                let relD := dIdx - aIdx
                if !(rneRoundUp
                    (if limbD / xVal % 2 == 1 then true
                     else if xVal == 1000000000 && aIdx < dIdx then
                       ((limbs.getD (dIdx - aIdx - 1) 0#32).toNat % 2) == 1
                     else false)
                    (if limbD % xVal < xVal / 2 then ⟨0, by decide⟩
                     else if limbD % xVal = xVal / 2 ∧ dIdx + 1 = zRawIdx then ⟨1, by decide⟩
                     else ⟨2, by decide⟩)) then
                  (aIdx, (limbs.set relD (BitVec.ofNat 32 baseD)).take (relD + 1), e)
                else
                  let sumD := baseD + xVal
                  let (a', l') :=
                    if sumD ≤ 999999999 then
                      (aIdx, (limbs.set relD (BitVec.ofNat 32 sumD)).take (relD + 1))
                    else if relD == 0 then
                      (aIdx - 1, 1#32 :: (limbs.set 0 0#32).take 1)
                    else
                      FmtFp.carryProp aIdx ((limbs.set relD 0#32).take (relD + 1)) (relD - 1)
                  (a', l', FmtFp.fmtFpCalcE a' rIdx l')
            (aIdx', FmtFp.stripTrailingZeroLimbs ls1, e') := by
        unfold FmtFp.fmtFpRoundPhase
        rw [← hEEq, ← hZRawEq]
        have hCondT : decide (9 * (Int.ofNat zRawIdx - Int.ofNat rIdx - 1) > need) = true :=
          decide_eq_true hCondTrue
        by_cases hDLtA : dIdx < aIdx
        · change (match (if !(decide (9 * (Int.ofNat zRawIdx - Int.ofNat rIdx - 1) > need)) = true then
              (aIdx, limbs, e)
            else if dIdx < aIdx then (aIdx, [], e)
            else _) with | (aIdx1, limbs1, e1) => (aIdx1, FmtFp.stripTrailingZeroLimbs limbs1, e1)) = _
          simp only [hCondT, hDLtA, ↓reduceIte]; rfl
        · have hLimbEq : (limbs.getD (dIdx - aIdx) 0#32).toNat = limbD := by
            dsimp [limbD]; simp [hDLtA]
          have hSkipF : ((limbD % xVal == 0) && (dIdx + 1 == zRawIdx)) = false := by
            cases h1 : (limbD % xVal == 0)
            · rfl
            · cases h2 : (dIdx + 1 == zRawIdx)
              · rfl
              · exact False.elim (hNotSkip286 ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2⟩)
          have hRneEq := rneRoundUp_eq_model (limbD % xVal) xVal dIdx zRawIdx odd hDLtZ
          change (match (if !(decide (9 * (Int.ofNat zRawIdx - Int.ofNat rIdx - 1) > need)) = true then
              (aIdx, limbs, e)
            else if dIdx < aIdx then (aIdx, [], e)
            else if ((limbs.getD (dIdx - aIdx) 0#32).toNat % xVal == 0 && (dIdx + 1 == zRawIdx)) = true then
              (aIdx, limbs, e)
            else
              let roundUp : Bool :=
                if (limbs.getD (dIdx - aIdx) 0#32).toNat % xVal > xVal / 2 then true
                else if (limbs.getD (dIdx - aIdx) 0#32).toNat % xVal < xVal / 2 then false
                else if dIdx + 1 < zRawIdx then true
                else
                  if (limbs.getD (dIdx - aIdx) 0#32).toNat / xVal % 2 == 1 then true
                  else if xVal == 1000000000 && aIdx < dIdx then
                    ((limbs.getD (dIdx - aIdx - 1) 0#32).toNat % 2) == 1
                  else false
              let baseD : Nat :=
                (limbs.getD (dIdx - aIdx) 0#32).toNat - (limbs.getD (dIdx - aIdx) 0#32).toNat % xVal
              if !roundUp then
                (aIdx, (limbs.set (dIdx - aIdx) (BitVec.ofNat 32 baseD)).take (dIdx - aIdx + 1), e)
              else
                let sumD := baseD + xVal
                let (a', l') :=
                  if sumD ≤ 999999999 then
                    (aIdx, (limbs.set (dIdx - aIdx) (BitVec.ofNat 32 sumD)).take (dIdx - aIdx + 1))
                  else if (dIdx - aIdx) == 0 then
                    (aIdx - 1, 1#32 :: (limbs.set 0 0#32).take 1)
                  else
                    FmtFp.carryProp aIdx ((limbs.set (dIdx - aIdx) 0#32).take (dIdx - aIdx + 1)) (dIdx - aIdx - 1)
                (a', l', FmtFp.fmtFpCalcE a' rIdx l'))
            with | (aIdx1, limbs1, e1) => (aIdx1, FmtFp.stripTrailingZeroLimbs limbs1, e1)) = _
          simp only [hCondT, hDLtA, hLimbEq, hSkipF, ↓reduceIte]
          dsimp only [odd] at hRneEq
          rw [hRneEq]; rfl
      dsimp only at hEmit ⊢
      rw [hPhaseEq] at hEmit
      dsimp only at hEmit
      intro zOutIdx zOutMem outMemLimbs z27 e'Raw v8_3 hE'Raw hV8_3 hOutRel hOutLe
      refine hEmit zOutIdx zOutMem outMemLimbs z27 e'Raw v8_3 hE'Raw (by bv_omega) ?_ hOutLe
      rcases hOutRel with ⟨hZ1, hZ2, hDLeOut, hOutLe1844, hMemOut⟩ | hR
      · refine Or.inl ⟨hZ1, hZ2, hOutLe1844, hMemOut, fun hOutF hALeR hNe => ?_⟩
        by_cases hDLtA : dIdx < aIdx
        · simp only [hDLtA, ↓reduceIte] at hNe
          exact False.elim (hNe rfl)
        · have hALeD : aIdx ≤ dIdx := by omega
          have hLimbsNe : limbs ≠ [] := by
            intro hNil; simp [hNil] at hZRawEq; omega
          have hLimbEq : limbD = (limbs.getD (dIdx - aIdx) 0#32).toNat := by
            dsimp [limbD]; simp [hDLtA]
          have hNeedD : Int.ofNat dIdx = Int.ofNat rIdx +
              Int.fdiv (Int.ofNat p0 - (if tLower == 0x66#32 then 0 else e) -
                (if tLower == 0x67#32 && decide (p0 ≠ 0) then 1 else 0)) 9 + 1 := by
            dsimp only [q9, need] at hDIdxEq ⊢; omega
          by_cases hUp : rneRoundUp
              (if limbD / xVal % 2 == 1 then true
               else if xVal == 1000000000 && aIdx < dIdx then
                 ((limbs.getD (dIdx - aIdx - 1) 0#32).toNat % 2) == 1
               else false)
              (if limbD % xVal < xVal / 2 then ⟨0, by decide⟩
               else if limbD % xVal = xVal / 2 ∧ dIdx + 1 = zRawIdx then ⟨1, by decide⟩
               else ⟨2, by decide⟩) = true
          · simp only [hDLtA, ↓reduceIte] at hZ1 hOutF hALeR hNe
            dsimp only [xVal, j] at hUp hZ1 hOutF hALeR hNe
            simp only [hUp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hZ1 hOutF hALeR hNe
            have hRU := roundUp_calcE_ge (rIdx := rIdx) (aIdx := aIdx) (dIdx := dIdx) (xVal := xVal)
              (limbs := limbs) hALeD (by omega) (by omega) hACarry
              (fun hA0 hD0 => by rw [← hLimbEq]; exact hSumIfZeroA hA0 hD0 (by dsimp only [xVal, j]; exact hUp))
            dsimp only [xVal, j] at hRU
            rw [← hLimbEq] at hRU
            have hEGe := hEEq ▸ hRU.2
            exact rIdx_lt_zOutMem_of_round hDec hTLow hEGe (fmtFpCalcE_ge_9x hRU.1) hNeedD hZ1 hZ2 hDLeOut hOutF hALeR hNe
          · have hUpF : rneRoundUp
                (if limbD / xVal % 2 == 1 then true
                 else if xVal == 1000000000 && aIdx < dIdx then
                   ((limbs.getD (dIdx - aIdx - 1) 0#32).toNat % 2) == 1
                 else false)
                (if limbD % xVal < xVal / 2 then ⟨0, by decide⟩
                 else if limbD % xVal = xVal / 2 ∧ dIdx + 1 = zRawIdx then ⟨1, by decide⟩
                 else ⟨2, by decide⟩) = false := Bool.eq_false_iff.mpr hUp
            simp only [hDLtA, ↓reduceIte] at hZ1 hOutF hALeR hNe
            dsimp only [xVal, j] at hUpF hZ1 hOutF hALeR hNe
            simp only [hUpF, Bool.not_false, ↓reduceIte] at hZ1 hOutF hALeR hNe
            have hE'Ge9 : 9 * (Int.ofNat rIdx - Int.ofNat aIdx) ≤ e := by
              rw [hEEq]; exact fmtFpCalcE_ge_9x hLimbsNe
            exact rIdx_lt_zOutMem_of_round hDec hTLow (Int.le_refl e) hE'Ge9 hNeedD hZ1 hZ2 hDLeOut hOutF hALeR hNe
      · exact Or.inr hR

/-- Convenience wrapper over `BigBufOwnScaled` (directly matching `ZigFmtFpScale.core_fp_scale_any_ok`),
    unpacking `%f` underflow's `BigBufOwnEmptySentinel` into `BigBufOwn` and delegating to
    `core_fp_round_ok`. -/
public theorem core_fp_round_scaled_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {sPtr fAddr cntVal fp wVal eRaw prefixPtr nlArgAddr nlTypeAddr : BitVec 64}
    {v8 : BitVec 128} {t tLower fl noPrefix e2 : BitVec 32}
    {prefixDq : Dfrac} {prefixBytes : List (BitVec 8)}
    {rIdx aIdx zRawIdx p0 : Nat} {e : Int}
    {limbs : List (BitVec 32)} {R : SepProp}
    (hDec : FmtFp.isDecFloatConv t = true)
    (hTLow : tLower = t ||| 0x20#32)
    (hRLt : rIdx ≤ 1844) (hALt : aIdx ≤ 1844) (hZRawLe : zRawIdx ≤ 1844)
    (hZRawEq : zRawIdx = aIdx + limbs.length)
    (hP0 : p0 + 16605 < 2 ^ 31)
    (hELo : -16604 ≤ e) (hEHi : e ≤ 16604)
    (hEEq : e = FmtFp.fmtFpCalcE aIdx rIdx limbs)
    (hERaw : eRaw.truncate 32 = BitVec.ofInt 32 e)
    (hLimbsLt : FmtFp.LimbsLtBase limbs)
    (hHeadPos : ∀ h : limbs ≠ [], 1 ≤ (limbs.head h).toNat)
    (hACarry : 1 ≤ aIdx ∨ (∀ h : limbs ≠ [], (limbs.head h).toNat < 500000000))
    (hNonFNonEmpty : tLower ≠ 0x66#32 → limbs = [] → aIdx ≤ rIdx)
    (hUnderflow : limbs = [] → e2.toInt < 0 → tLower = 0x66#32 ∧ rIdx < aIdx)
    (hPrefix : (noPrefix &&& 1#32) = 0#32 → prefixBytes ≠ [])
    (hEmit :
      let (aIdx', limbs', e') := FmtFp.fmtFpRoundPhase rIdx aIdx p0 (decide (p0 ≠ 0)) tLower limbs
      let (t', p') := FmtFp.fmtFpAdjustG rIdx aIdx' p0 fl t limbs' e'
      ∀ (zOutIdx zOutMem : Nat) (outMemLimbs : List (BitVec 32))
        (z27 e'Raw : BitVec 64) (v8' : BitVec 128),
        e'Raw.truncate 32 = BitVec.ofInt 32 e' →
        v8'.truncate 64 = v8.truncate 64 →
        ((zOutIdx = aIdx' + limbs'.length ∧ zOutIdx ≤ zOutMem ∧ zOutMem ≤ 1844 ∧
            outMemLimbs = limbs' ++ List.replicate (zOutMem - zOutIdx) 0#32 ∧
            ((t' ||| 0x20#32) = 0x66#32 → aIdx' ≤ rIdx → limbs' ≠ [] → rIdx < zOutMem)) ∨
          (tLower = 0x66#32 ∧ limbs' = [] ∧ rIdx < zOutIdx ∧ zOutIdx ≤ aIdx' ∧
            zOutMem = aIdx' + outMemLimbs.length)) →
        zOutIdx ≤ 1844 →
        (R ∗ FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
          FloatRoundScratch ab ∗ ptsToUninit (ab 0 + 64#64) 16 ∗
          FloatRoundReadOnly ab rIdx prefixPtr t fl tLower ∗
          ptsTo prefixPtr prefixDq prefixBytes ∗
          BigBufOwn (ab 0 + 464#64) rIdx aIdx' zOutMem outMemLimbs) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post bFloatRoundExit
          [.int .w64 (t'.zeroExtend 64), .int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
           .int .w64 z27, .int .w64 fp, .v128 v8',
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zOutIdx)),
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx')),
           .int .w64 (BitVec.ofNat 64 p'),
           .int .w64 ((fl &&& FmtFp.flAltForm).zeroExtend 64),
           .int .w64 wVal, .int .w64 e'Raw]) :
    (R ∗ FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
      FloatRoundScratch ab ∗
      ptsToU32 (ab 0 + 64#64) .full noPrefix ∗ ptsToUninit (ab 0 + 68#64) 12 ∗
      FloatRoundReadOnly ab rIdx prefixPtr t fl tLower ∗
      ptsTo prefixPtr prefixDq prefixBytes ∗
      BigBufOwnScaled (ab 0 + 464#64) rIdx aIdx zRawIdx limbs e2) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post bFloatRoundCheck
      (coreFpRoundCheckArgs t tLower sPtr fAddr cntVal
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zRawIdx)) fp v8
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx))
        (BitVec.ofNat 64 p0) wVal eRaw) := by
  unfold BigBufOwnScaled
  by_cases hU : limbs = [] ∧ e2.toInt < 0
  · simp only [hU.1, hU.2, and_self, ite_true]
    rcases hU with ⟨hNil, hNeg⟩
    have ⟨hF, hRLtA⟩ := hUnderflow hNil hNeg
    refine Entails.trans (by sep_perm :
      _ ⊢ (∃ₛ s : BitVec 32, ⌜s ≠ 0#32⌝ ∗ BigBufOwnEmptySentinel (ab 0 + 464#64) rIdx aIdx s) ∗
        (R ∗ FloatPrologueConst ab nlArgAddr nlTypeAddr ∗ FloatRoundScratch ab ∗
          ptsToU32 (ab 0 + 64#64) .full noPrefix ∗ ptsToUninit (ab 0 + 68#64) 12 ∗
          FloatRoundReadOnly ab rIdx prefixPtr t fl tLower ∗
          ptsTo prefixPtr prefixDq prefixBytes)) ?_
    refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) ?_
    apply sepExists_elim; intro s
    refine Entails.trans (by sep_perm :
      _ ⊢ ⌜s ≠ 0#32⌝ ∗ (BigBufOwnEmptySentinel (ab 0 + 464#64) rIdx aIdx s ∗
        (R ∗ FloatPrologueConst ab nlArgAddr nlTypeAddr ∗ FloatRoundScratch ab ∗
          ptsToU32 (ab 0 + 64#64) .full noPrefix ∗ ptsToUninit (ab 0 + 68#64) 12 ∗
          FloatRoundReadOnly ab rIdx prefixPtr t fl tLower ∗
          ptsTo prefixPtr prefixDq prefixBytes))) ?_
    apply pure_sepConj_elim_left; intro _
    refine Entails.trans
      (sepConj_mono (bigBufOwnEmptySentinel_to_bigBufOwn (ab 0 + 464#64) rIdx aIdx s) (Entails.refl _)) ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
    apply pure_sepConj_elim_left; intro ⟨_, hALt1844⟩
    have hZEqA : zRawIdx = aIdx := by subst hNil; simpa using hZRawEq
    refine Entails.trans (by sep_perm)
      (core_fp_round_ok (zMemIdx := aIdx + 1) (memLimbs := [s])
        hDec hTLow hRLt hALt hZRawLe (by omega) hP0 hELo hEHi hEEq hERaw
        hLimbsLt hHeadPos hACarry hNonFNonEmpty hPrefix
        (fun _ hNe => absurd hNil hNe)
        (Or.inr ⟨hF, hNil, hRLtA, hZEqA, rfl⟩) hEmit)
  · simp only [hU, ite_false]
    refine Entails.trans (by sep_perm :
      _ ⊢ (∃ₛ zMemIdx : Nat,
            ⌜zRawIdx ≤ zMemIdx ∧ zMemIdx ≤ 1844 ∧ (aIdx ≤ rIdx → limbs ≠ [] → rIdx < zMemIdx)⌝ ∗
            BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx (limbs ++ List.replicate (zMemIdx - zRawIdx) 0#32)) ∗
        (R ∗ FloatPrologueConst ab nlArgAddr nlTypeAddr ∗ FloatRoundScratch ab ∗
          ptsToU32 (ab 0 + 64#64) .full noPrefix ∗ ptsToUninit (ab 0 + 68#64) 12 ∗
          FloatRoundReadOnly ab rIdx prefixPtr t fl tLower ∗
          ptsTo prefixPtr prefixDq prefixBytes)) ?_
    refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) ?_
    apply sepExists_elim; intro zMemIdx
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
    apply pure_sepConj_elim_left; intro ⟨hZLe, hZMemLe, hMemCovIn⟩
    refine Entails.trans (by sep_perm)
      (core_fp_round_ok (zMemIdx := zMemIdx)
        (memLimbs := limbs ++ List.replicate (zMemIdx - zRawIdx) 0#32)
        hDec hTLow hRLt hALt hZRawLe hZMemLe hP0 hELo hEHi hEEq hERaw
        hLimbsLt hHeadPos hACarry hNonFNonEmpty hPrefix hMemCovIn
        (Or.inl ⟨hZRawEq, hZLe, rfl⟩) hEmit)

end VerifiedLibraries.Musl.Snprintf.Zig
