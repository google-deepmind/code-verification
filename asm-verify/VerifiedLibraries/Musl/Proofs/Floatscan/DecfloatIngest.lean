/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Floatscan.DecfloatParse
public import VerifiedLibraries.Musl.Proofs.Floatscan.FloatscanPrefix
public import VerifiedLibraries.Musl.Proofs.Floatscan.FloatscanEnv

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Array
import ProofLib.Arm64.Sep.Tactics

/-!
# Phase 1b (`DecfloatIngest`): `decfloat` Entry, Leading Zeros, Digit Ingestion, & Phase 1 Export

ProofLib V5 (`MidProg` / `FloatscanWpBlk`) verification of the upper `decfloat` blocks of musl's
`__floatscan` (`B33..B34`, `B47..B51`, `B107..B167`), composing `wp_floatscan_prefix` and
`DecfloatParse` (`wp_b160`, `wp_b164`, `wp_b167`, `wp_b168_padPartial`, `wp_b178_midOrPhase2`) into
the complete Phase 1 theorem `wp_floatscan_phase1` handing off to `DecfloatScale.decfloatScale_wp`
at `bStripZeros = 187`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Floatscan

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure VerifiedLibraries.Musl.Generated.FloatscanFloatscanV4

local macro "unpack_v128_ret" r:ident : tactic =>
  `(tactic| (
    apply v128_ret_elim
    · intro rets hne
      cases rets with
      | nil => rfl
      | cons a rest =>
        cases a with
        | v128 rv =>
          cases rest with
          | nil => exact (hne rv rfl).elim
          | cons _ _ => rfl
        | _ => rfl
    intro $r:ident
    dsimp only [fsFloatsitfV4Spec, fsExtendsftf2V4Spec, fsFloatunsitfV4Spec,
      fsMultf3V4Spec, fsExtenddftf2V4Spec, fsDivtf3V4Spec, fsHexfloatV4Spec]))

/-! ## 1. Pure Helpers for Address Arithmetic, Stream Skips, & Memory Materialization -/

private theorem bv64_adrp_add_eq (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0x0000000000000fff#64) = a := by
  have hdisj : (a &&& 0xfffffffffffff000#64) &&& (a &&& 0xfff#64) = 0#64 := by
    rw [BitVec.and_assoc, ← BitVec.and_assoc 0xfffffffffffff000#64 a,
        BitVec.and_comm 0xfffffffffffff000#64 a, BitVec.and_assoc,
        show (0xfffffffffffff000#64 &&& 0xfff#64 : BitVec 64) = 0#64 by decide,
        BitVec.and_zero, BitVec.and_zero]
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ hdisj, ← BitVec.and_or_distrib_left,
      show (0xfffffffffffff000#64 ||| 0xfff#64 : BitVec 64) = BitVec.allOnes 64 by decide,
      BitVec.and_allOnes]

private theorem bv64_add_ofNat_sub_one' (a : BitVec 64) :
    ∀ {n : Nat}, 1 ≤ n → a + BitVec.ofNat 64 n - 1#64 = a + BitVec.ofNat 64 (n - 1)
  | 0, h => by omega
  | m + 1, _ => bv64_add_ofNat_sub_one a m

private theorem bv64_zext8_and_sign32 (c : BitVec 8) :
    ((c.zeroExtend 64) &&& 0x80000000#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  have hc : c.toNat < 256 := c.isLt
  simp only [BitVec.toNat_and, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 64)]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and]
  by_cases h8 : i < 8
  · have : (0x80000000 % 2 ^ 64).testBit i = false := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp [this]
  · have hpow : 256 ≤ 2 ^ i := by
      simpa using Nat.pow_le_pow_right (show 0 < 2 by omega) (show 8 ≤ i by omega)
    have hlt : c.toNat < 2 ^ i := Nat.lt_of_lt_of_le hc hpow
    simp [Nat.testBit_lt_two_pow hlt]

private theorem floatscanEmin_neg_lshr1 {prec : BitVec 32} (hp : prec.toNat ≤ 2) :
    let emin := floatscanEmin prec.toNat
    (((0#32 - emin) >>> 1#32).zeroExtend 64).toInt = (-emin.toInt).tdiv 2 := by
  have hpc : prec.toNat = 0 ∨ prec.toNat = 1 ∨ prec.toNat = 2 := by omega
  rcases hpc with h | h | h <;> (dsimp only; rw [h]; decide)

private theorem floatscanEmin_sub_226_sext {prec : BitVec 32} (hp : prec.toNat ≤ 2) :
    let emin := floatscanEmin prec.toNat
    ((emin - 226#32).signExtend 64).toInt = emin.toInt - 226 := by
  have hpc : prec.toNat = 0 ∨ prec.toNat = 1 ∨ prec.toNat = 2 := by omega
  rcases hpc with h | h | h <;> (dsimp only; rw [h]; decide)

private theorem decfloatSkipZeros_bounds :
    ∀ (rest : List (BitVec 8)) (c : BitVec 8) (gd : Bool),
      (c :: rest).getLast? = some 0#8 →
      let r := decfloatSkipZeros c gd rest
      r.2.1 ≤ rest.length ∧
      (c :: rest).getD r.2.1 0#8 = r.1 ∧
      r.1 ≠ 0x30#8 ∧
      (r.2.1 = 0 → r.2.2 = gd) ∧
      (0 < r.2.1 → r.2.2 = true)
  | [], c, gd, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h
    refine ⟨by simp [decfloatSkipZeros], by simp [decfloatSkipZeros], by simp [decfloatSkipZeros],
      fun _ => rfl, by simp [decfloatSkipZeros]⟩
  | b :: rest, c, gd, h => by
    have hlast : (b :: rest).getLast? = some 0#8 := by
      simpa [List.getLast?_cons_cons] using h
    by_cases hc : c = 0x30#8
    · have ih := decfloatSkipZeros_bounds rest b true hlast
      rcases hr : decfloatSkipZeros b true rest with ⟨c', n, gd'⟩
      simp only [hr] at ih
      rcases ih with ⟨hle, hget, hne, h0, hpos⟩
      have hdef : decfloatSkipZeros c gd (b :: rest) = (c', n + 1, gd') := by
        simp [decfloatSkipZeros, hc, hr]
      rw [hdef]
      refine ⟨by simp only [List.length_cons]; omega, by simpa only [List.getD_cons_succ] using hget,
        hne, by intro h; simp only at h; omega, fun _ => ?_⟩
      · by_cases hn0 : n = 0
        · exact h0 hn0
        · exact hpos (by omega)
    · have hdef : decfloatSkipZeros c gd (b :: rest) = (c, 0, gd) := by
        simp [decfloatSkipZeros, hc]
      rw [hdef]
      exact ⟨by simp, rfl, hc, fun _ => rfl, by simp⟩

private theorem decfloatSkipZeros_gotdig_true :
    ∀ (rest : List (BitVec 8)) (c : BitVec 8),
      (decfloatSkipZeros c true rest).2.2 = true
  | [], _ => by simp [decfloatSkipZeros]
  | b :: rest, c => by
    by_cases hc : c = 0x30#8
    · simp only [decfloatSkipZeros, hc, ↓reduceIte]
      have ih := decfloatSkipZeros_gotdig_true rest b
      rcases hr : decfloatSkipZeros b true rest with ⟨_, _, _⟩
      simp_all
    · simp [decfloatSkipZeros, hc]

private theorem decfloatSkipFracZeros_bounds :
    ∀ (rest : List (BitVec 8)) (c : BitVec 8) (lrp : BitVec 64) (gd : Bool),
      (c :: rest).getLast? = some 0#8 →
      let r := decfloatSkipFracZeros c lrp gd rest
      r.2.1 ≤ rest.length ∧
      (c :: rest).getD r.2.1 0#8 = r.1 ∧
      r.1 ≠ 0x30#8 ∧
      r.2.2.1 = lrp - BitVec.ofNat 64 r.2.1 ∧
      (r.2.1 = 0 → r.2.2.2 = gd) ∧
      (0 < r.2.1 → r.2.2.2 = true)
  | [], c, lrp, gd, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h
    refine ⟨by simp [decfloatSkipFracZeros], by simp [decfloatSkipFracZeros],
      by simp [decfloatSkipFracZeros], by simp [decfloatSkipFracZeros],
      fun _ => rfl, by simp [decfloatSkipFracZeros]⟩
  | b :: rest, c, lrp, gd, h => by
    have hlast : (b :: rest).getLast? = some 0#8 := by
      simpa [List.getLast?_cons_cons] using h
    by_cases hc : c = 0x30#8
    · have ih := decfloatSkipFracZeros_bounds rest b (lrp - 1#64) true hlast
      rcases hr : decfloatSkipFracZeros b (lrp - 1#64) true rest with ⟨c', n, lrp', gd'⟩
      simp only [hr] at ih
      rcases ih with ⟨hle, hget, hne, hlrp, h0, hpos⟩
      have hdef : decfloatSkipFracZeros c lrp gd (b :: rest) = (c', n + 1, lrp', gd') := by
        simp [decfloatSkipFracZeros, hc, hr]
      rw [hdef]
      refine ⟨by simp only [List.length_cons]; omega, by simpa only [List.getD_cons_succ] using hget,
        hne, ?_, by intro h; simp only at h; omega, fun _ => ?_⟩
      · rw [hlrp, BitVec.sub_sub, BitVec.add_comm 1#64, ← BitVec.ofNat_add]
      · by_cases hn0 : n = 0
        · exact h0 hn0
        · exact hpos (by omega)
    · have hdef : decfloatSkipFracZeros c lrp gd (b :: rest) = (c, 0, lrp, gd) := by
        simp [decfloatSkipFracZeros, hc]
      rw [hdef]
      exact ⟨by simp, rfl, hc, by simp, fun _ => rfl, by simp⟩

/-! ## 2. Post-Parse Fast Paths & Handoff (`B155..B167`) -/

local macro "fs_call_emp" h:term : tactic =>
  `(tactic| (
    refine fs_wpOps_call_emp $h rfl ?_
    dsimp only [envGetList, List.map, envGet, List.reverse, List.reverseAux, List.append]
    repeat (first | rw [List.getD_cons_succ] | rw [List.getD_cons_zero])))

private theorem fs_wpOps_call_w64 {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {spec : V4CallSpec SepProp} {Pre F : SepProp}
    (hExt : ext.calls sym cc spec)
    (hPre : Pre ⊢ spec.pre (envGetList env argVars) ∗ F)
    (hOther : ∀ rets, (∀ v : BitVec 64, rets ≠ [Val.int .w64 v]) →
      spec.post (envGetList env argVars) rets ⊢ ⌜False⌝)
    (hCont : ∀ r : BitVec 64, (spec.post (envGetList env argVars) [Val.int .w64 r] ∗ F) ⊢
      wpOps arm64V4Arch .erased ext cfg ab onExit rest (Val.int .w64 r :: env) k) :
    Pre ⊢ wpOps arm64V4Arch .erased ext cfg ab onExit (.call sym cc argVars :: rest) env k := by
  refine fs_wpOps_call hExt hPre fun rets => ?_
  by_cases h : ∃ v : BitVec 64, rets = [Val.int .w64 v]
  · rcases h with ⟨v, rfl⟩; exact hCont v
  · exact AtomSep.Entails.trans
      (sepConj_mono (hOther rets (fun v hv => h ⟨v, hv⟩)) (Entails.refl _))
      (pure_sepConj_elim_left False.elim)

local macro "fs_call_w64" h:term "=>" r:ident : tactic =>
  `(tactic| (
    refine fs_wpOps_call_w64 $h
      (by
        try dsimp only [envGetList, List.map, envGet]
        repeat (first | rw [List.getD_cons_succ] | rw [List.getD_cons_zero])
        try dsimp only [fsErrnoLocationV4Spec, fsScanexpV4Spec]
        sep_perm)
      (by
        intro rets hne
        try dsimp only [envGetList, List.map, envGet]
        repeat (first | rw [List.getD_cons_succ] | rw [List.getD_cons_zero])
        rcases rets with _ | ⟨val_, _ | _⟩
        · dsimp only [fsErrnoLocationV4Spec, fsScanexpV4Spec]; exact Entails.refl _
        · rcases val_ with ⟨w_, v_⟩ | _ | _
          · cases w_ with
            | w64 => exact (hne v_ rfl).elim
            | _ => dsimp only [fsErrnoLocationV4Spec, fsScanexpV4Spec]; exact Entails.refl _
          · dsimp only [fsErrnoLocationV4Spec, fsScanexpV4Spec]; exact Entails.refl _
          · dsimp only [fsErrnoLocationV4Spec, fsScanexpV4Spec]; exact Entails.refl _
        · cases val_ <;> (try rename_i w_ _; cases w_) <;>
            (dsimp only [fsErrnoLocationV4Spec, fsScanexpV4Spec]; exact Entails.refl _))
      (fun $r => ?_)
    try dsimp only [envGetList, List.map, envGet]
    repeat (first | rw [List.getD_cons_succ] | rw [List.getD_cons_zero])
    try dsimp only [fsErrnoLocationV4Spec, fsScanexpV4Spec]))

/-- `B155..B167`: post-digit-loop dispatch (`x[0] == 0` → `B164`, small-int fast path → `B159/B160`,
    overflow → `B163/B167`, underflow → `B166/B167`, else → `B168` → `B178` → `bStripZeros`). -/
private theorem wp_b155_postParse {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {F : SepProp} {prec bits emin sign lnz oldErrno : BitVec 32}
    {arr : List (BitVec 32)} {j64 lnz64 rp64 dc64 k64 : BitVec 64} {k j : Nat}
    (hPrecLe : prec.toNat ≤ 2)
    (hBits : bits = floatscanBits prec.toNat)
    (hEmin : emin = floatscanEmin prec.toNat)
    (hSign : sign = 1#32 ∨ sign = -1#32)
    (hlen : arr.length = 2048)
    (hk : k ≤ 2045) (hj : j < 9) (hk2045 : k = 2045 → j = 0)
    (hlimb : ∀ i < k, (arr.getD i 0#32).toNat < 1000000000)
    (hcur : j ≠ 0 → (arr.getD k 0#32).toNat < 10 ^ j)
    (hzero : k = 0 ∧ j = 0 → arr.getD 0 0#32 = 0#32)
    (hLnz : arr.getD 0 0#32 ≠ 0#32 → 1 ≤ lnz.toNat ∧ lnz.toNat ≤ 18405)
    (hjEq : j64.truncate 32 = BitVec.ofNat 32 j)
    (hkEq : k64.truncate 32 = BitVec.ofNat 32 k)
    (hLnzEq : lnz64.truncate 32 = lnz)
    (hZeroPost : arr.getD 0 0#32 = 0#32 →
      (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ F) ⊢
        post [.v128 (f128SignMulF64 sign 0#64)])
    (hSmallIntPost :
      arr.getD 0 0#32 ≠ 0#32 →
      rp64 = dc64 ∧ dc64.toInt < 10 ∧ (30 < bits.toInt ∨ (arr.getD 0 0#32 >>> bits.toNat) = 0#32) →
      (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ F) ⊢
        post [.v128 (f128Mul (f128OfInt32 sign) (f128OfUInt32 (arr.getD 0 0#32)))])
    (hOverflowPost :
      arr.getD 0 0#32 ≠ 0#32 →
      ¬ (rp64 = dc64 ∧ dc64.toInt < 10 ∧ (30 < bits.toInt ∨ (arr.getD 0 0#32 >>> bits.toNat) = 0#32)) →
      (-emin.toInt).tdiv 2 < rp64.toInt →
      (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 34#32 ∗ F) ⊢
        post [.v128 (f128Mul (f128Mul (f128OfInt32 sign) f128LdblMax) f128LdblMax)])
    (hUnderflowPost :
      arr.getD 0 0#32 ≠ 0#32 →
      ¬ (rp64 = dc64 ∧ dc64.toInt < 10 ∧ (30 < bits.toInt ∨ (arr.getD 0 0#32 >>> bits.toNat) = 0#32)) →
      rp64.toInt ≤ (-emin.toInt).tdiv 2 →
      rp64.toInt < emin.toInt - 226 →
      (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 34#32 ∗ F) ⊢
        post [.v128 (f128Mul (f128Mul (f128OfInt32 sign) f128LdblMin) f128LdblMin)])
    (hMidFastPost :
      arr.getD 0 0#32 ≠ 0#32 →
      ¬ (rp64 = dc64 ∧ dc64.toInt < 10 ∧ (30 < bits.toInt ∨ (arr.getD 0 0#32 >>> bits.toNat) = 0#32)) →
      emin.toInt - 226 ≤ rp64.toInt →
      rp64.toInt ≤ (-emin.toInt).tdiv 2 →
      let arrP := (decfloatPadPartial arr k j).1
      let rp32 := rp64.truncate 32
      let canSmall := lnz.toInt < 9 ∧ lnz.toInt ≤ rp32.toInt ∧ rp32.toInt < 18 ∧
        (rp32.toInt ≤ 9 ∨
          let bitlim := bits.toInt - 3 * (rp32.toInt - 9)
          30 < bitlim ∨ (arrP.getD 0 0#32 >>> bitlim.toNat) = 0#32)
      canSmall →
      let base := f128Mul (f128OfInt32 sign) (f128OfUInt32 (arrP.getD 0 0#32))
      let rv :=
        if rp32 = 9#32 then base
        else if rp32.toInt < 9 then
          f128Div base (f128OfInt32 (decfloatP10s (8 - rp32.toInt).toNat))
        else
          f128Mul base (f128OfInt32 (decfloatP10s (rp32.toInt - 10).toNat))
      (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ F) ⊢ post [.v128 rv])
    (hPhase2 :
      arr.getD 0 0#32 ≠ 0#32 →
      ¬ (rp64 = dc64 ∧ dc64.toInt < 10 ∧ (30 < bits.toInt ∨ (arr.getD 0 0#32 >>> bits.toNat) = 0#32)) →
      emin.toInt - 226 ≤ rp64.toInt →
      rp64.toInt ≤ (-emin.toInt).tdiv 2 →
      let (arrP, kP) := decfloatPadPartial arr k j
      let rp32 := rp64.truncate 32
      ¬ (lnz.toInt < 9 ∧ lnz.toInt ≤ rp32.toInt ∧ rp32.toInt < 18 ∧
        (rp32.toInt ≤ 9 ∨
          let bitlim := bits.toInt - 3 * (rp32.toInt - 9)
          30 < bitlim ∨ (arrP.getD 0 0#32 >>> bitlim.toNat) = 0#32)) →
      ∀ (kP64 : BitVec 64),
        DecfloatPhase2Pre arrP kP rp32 bits emin sign →
        rp64.msb = rp32.msb →
        kP64.truncate 32 = BitVec.ofNat 32 kP →
        (⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
         decfloatScaleStack (ab 0) bits arrP ∗
         (|==> decfloatRoundCarryStack (ab 0) bits emin sign) ∗
         floatscanRodataMem symAddr ∗
         tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ F) ⊢
          FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
            (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗ post rets))
            bStripZeros [.int .w64 rp64, .int .w64 kP64] tailPost) :
    (⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
     decfloatWorkStack (ab 0) (if prec = 0#32 then 0#32 else 1#32) bits emin sign f128Zero arr ∗
     floatscanRodataMem symAddr ∗
     tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ F) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗ post rets))
        155 [.int .w64 j64, .int .w64 lnz64, .int .w64 rp64, .int .w64 dc64, .int .w64 k64]
        tailPost := by
  let precNe0 : BitVec 32 := if prec = 0#32 then 0#32 else 1#32
  change (⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
      decfloatWorkStack (ab 0) precNe0 bits emin sign f128Zero arr ∗
      floatscanRodataMem symAddr ∗
      tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ F) ⊢ _
  have hArgs : HexfloatArgsValid bits emin sign :=
    ⟨⟨prec.toNat, by omega, hBits, hEmin⟩, hSign⟩
  have hfoc := ptsToWords32_focus_ro (base := ab 0 + 72#64) (addr := ab 0 + 72#64)
    (arr := arr) (i := 0) (by omega) (by omega) (by simp)
  have hget0 : arr[0]'(by omega) = arr.getD 0 0#32 := by
    simp [List.getD, List.getElem?_eq_getElem (by omega : 0 < arr.length)]
  rw [hget0] at hfoc
  have hRejoinWork :
      (ptsToU32 (ab 0 + 72#64) .full (arr.getD 0 0#32) ∗
       (ptsToU32 (ab 0 + 72#64) .full (arr.getD 0 0#32) -∗ ptsToWords32 (ab 0 + 72#64) arr) ∗
       ⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
       ptsToU32 (ab 0) .full ((0#32 - emin) - bits) ∗
       ptsToU32 (ab 0 + 4#64) .full precNe0 ∗
       ptsToU32 (ab 0 + 8#64) .full emin ∗
       ptsToU32 (ab 0 + 12#64) .full bits ∗
       ptsToU32 (ab 0 + 16#64) .full (0#32 - emin) ∗
       ptsToUninit (ab 0 + 20#64) 12 ∗
       ptsToU32 (ab 0 + 32#64) .full sign ∗
       ptsToUninit (ab 0 + 36#64) 12 ∗
       ptsToU128 (ab 0 + 48#64) .full f128Zero ∗
       ptsToUninit (ab 0 + 64#64) 4 ∗
       ptsToUninit (ab 0 + 68#64) 4 ∗
       ptsToUninit (ab 0 + 8264#64) 8) ⊢
      ⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗ decfloatWorkStack (ab 0) precNe0 bits emin sign f128Zero arr := by
    unfold decfloatWorkStack
    refine AtomSep.Entails.trans (by sep_perm : _ ⊢
        (ptsToU32 (ab 0 + 72#64) .full (arr.getD 0 0#32) ∗
          (ptsToU32 (ab 0 + 72#64) .full (arr.getD 0 0#32) -∗ ptsToWords32 (ab 0 + 72#64) arr)) ∗ _) ?_
    exact AtomSep.Entails.trans (sepConj_mono ptsToWords32_rejoin_ro (Entails.refl _)) (by sep_perm)
  have hB162 :
      ∀ (hx0 : arr.getD 0 0#32 ≠ 0#32)
        (hNotSmall : ¬ (rp64 = dc64 ∧ dc64.toInt < 10 ∧
          (30 < bits.toInt ∨ (arr.getD 0 0#32 >>> bits.toNat) = 0#32))),
      (⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
       decfloatWorkStack (ab 0) precNe0 bits emin sign f128Zero arr ∗
       floatscanRodataMem symAddr ∗
       tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ F) ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
          (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗ post rets))
          162 [.int .w64 j64, .int .w64 lnz64, .int .w64 rp64, .int .w64 k64] tailPost := by
    intro hx0 hNotSmall
    have hMaxEq := floatscanEmin_neg_lshr1 hPrecLe
    rw [← hEmin] at hMaxEq
    have hMinEq := floatscanEmin_sub_226_sext hPrecLe
    rw [← hEmin] at hMinEq
    dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
    unfold decfloatWorkStack
    prog_enter
    prog_steps_block
    by_cases hOv : (-emin.toInt).tdiv 2 < rp64.toInt
    · have hSle : BitVec.sle rp64 (((0#32 - emin) >>> 1#32).zeroExtend 64) = false := by
        rw [Bool.eq_false_iff, ne_eq, BitVec.sle_iff_toInt_le, hMaxEq]; omega
      prog_branch_false
      prog_steps_block
      fs_call_w64 (floatscanEnvCtx_calls_errnoLocation symAddr fPtr bufPtr tp bs) => eptr
      ipm enter as [[hTp, pure heptr], hRestE]
      subst heptr
      ipm exit
      prog_steps_block
      fs_call_emp (floatscanEnvCtx_calls_floatsitf symAddr fPtr bufPtr tp bs)
      unpack_v128_ret sf
      ipm enter as [pure hsf, hRest]
      rw [bv32_trunc_zext64] at hsf
      subst hsf
      ipm exit
      have hLdMax := floatscanRodataMem_ldblMax symAddr
      refine AtomSep.Entails.trans (by sep_perm : _ ⊢ floatscanRodataMem symAddr ∗ _) ?_
      refine AtomSep.Entails.trans (sepConj_mono hLdMax (Entails.refl _)) ?_
      prog_steps_block
      have hOk := hexfloat_overflow_mul_ok hSign
      refine AtomSep.Entails.trans ?_
        (wp_b167 (precNe0 := precNe0) (bits := bits) (emin := emin) (sign := sign)
          (v48 := f128Zero) (arr := arr) (signF := f128OfInt32 sign) (lim := f128LdblMax)
          hlen hOk (hOverflowPost hx0 hNotSmall hOv))
      unfold decfloatWorkStack
      refine AtomSep.Entails.trans ?_
        (sepConj_elim_left _
          (□ emp ∗ □ emp ∗ ptsToU128 (symAddr symCst16LdblMax) .discarded f128LdblMax ∗
            floatscanRodataMem symAddr))
      sep_perm
    · have hSle : BitVec.sle rp64 (((0#32 - emin) >>> 1#32).zeroExtend 64) = true := by
        rw [BitVec.sle_iff_toInt_le, hMaxEq]; omega
      prog_branch_true
      prog_steps_block
      by_cases hUn : rp64.toInt < emin.toInt - 226
      · have hSge : BitVec.sle ((emin - 226#32).signExtend 64) rp64 = false := by
          rw [Bool.eq_false_iff, ne_eq, BitVec.sle_iff_toInt_le, hMinEq]; omega
        prog_branch_false
        prog_steps_block
        fs_call_w64 (floatscanEnvCtx_calls_errnoLocation symAddr fPtr bufPtr tp bs) => eptr
        ipm enter as [[hTp, pure heptr], hRestE]
        subst heptr
        ipm exit
        prog_steps_block
        fs_call_emp (floatscanEnvCtx_calls_floatsitf symAddr fPtr bufPtr tp bs)
        unpack_v128_ret sf
        ipm enter as [pure hsf, hRest]
        rw [bv32_trunc_zext64] at hsf
        subst hsf
        ipm exit
        have hLdMin := floatscanRodataMem_ldblMin symAddr
        refine AtomSep.Entails.trans (by sep_perm : _ ⊢ floatscanRodataMem symAddr ∗ _) ?_
        refine AtomSep.Entails.trans (sepConj_mono hLdMin (Entails.refl _)) ?_
        prog_steps_block
        have hOk := hexfloat_underflow_mul_ok hSign
        refine AtomSep.Entails.trans ?_
          (wp_b167 (precNe0 := precNe0) (bits := bits) (emin := emin) (sign := sign)
            (v48 := f128Zero) (arr := arr) (signF := f128OfInt32 sign) (lim := f128LdblMin)
            hlen hOk (hUnderflowPost hx0 hNotSmall (by omega) hUn))
        unfold decfloatWorkStack
        refine AtomSep.Entails.trans ?_
          (sepConj_elim_left _
            (□ emp ∗ □ emp ∗ ptsToU128 (symAddr symCst16LdblMin) .discarded f128LdblMin ∗
              floatscanRodataMem symAddr))
        sep_perm
      · have hSge : BitVec.sle ((emin - 226#32).signExtend 64) rp64 = true := by
          rw [BitVec.sle_iff_toInt_le, hMinEq]; omega
        prog_branch_true
        have hPad := decfloatPadPartial_props hlen hk hj hk2045 hlimb hcur hzero hx0
        have hEminBounds : -16495 ≤ emin.toInt ∧ emin.toInt ≤ -149 ∧ (-emin.toInt).tdiv 2 ≤ 8247 := by
          have hpc : prec.toNat = 0 ∨ prec.toNat = 1 ∨ prec.toNat = 2 := by omega
          rcases hpc with h | h | h <;> (rw [hEmin, h]; decide)
        have hRpEq : (rp64.truncate 32).toInt = rp64.toInt := by
          have hlo : -2147483648 ≤ rp64.toInt := by omega
          have hhi : rp64.toInt < 2147483648 := by omega
          rw [BitVec.toInt_eq_toNat_cond] at hlo hhi ⊢
          rw [BitVec.toInt_eq_toNat_cond]
          simp only [BitVec.toNat_setWidth]
          by_cases hpos : 2 * rp64.toNat < 2 ^ 64
          · simp only [hpos, ↓reduceIte] at hlo hhi ⊢
            rw [Nat.mod_eq_of_lt (by omega : rp64.toNat < 2 ^ 32)]
            simp only [show 2 * rp64.toNat < 2 ^ 32 by omega, ↓reduceIte]
          · simp only [hpos, ↓reduceIte] at hlo hhi ⊢
            have hlt64 := rp64.isLt
            have hmod : rp64.toNat % 2 ^ 32 = rp64.toNat - (2 ^ 64 - 2 ^ 32) := by omega
            rw [hmod]
            simp only [show ¬ (2 * (rp64.toNat - (2 ^ 64 - 2 ^ 32)) < 2 ^ 32) by omega, ↓reduceIte]
            omega
        have hLnzBnd := hLnz hx0
        have hLnzLo : 1 ≤ lnz.toInt := by
          unfold BitVec.toInt
          simp [show 2 * lnz.toNat < 2 ^ 32 by omega]; omega
        refine AtomSep.Entails.trans (by unfold decfloatWorkStack; sep_perm)
          (wp_b168_padPartial (precNe0 := precNe0) (bits := bits) (emin := emin) (sign := sign)
            (F := floatscanRodataMem symAddr ∗ tpidrOwn .discarded tp ∗
                  ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ F)
            hlen hk hj hk2045 hjEq hkEq ?_)
        dsimp only at hPad ⊢
        intro kP64 hkP64
        have hP2Pre : DecfloatPhase2Pre (decfloatPadPartial arr k j).1 (decfloatPadPartial arr k j).2
            (rp64.truncate 32) bits emin sign :=
          ⟨hPad.1, hPad.2.1, hPad.2.2.1, hPad.2.2.2.1, hPad.2.2.2.2, hArgs, by omega, by omega⟩
        refine AtomSep.Entails.trans (by sep_perm)
          (wp_b178_midOrPhase2 (precNe0 := precNe0) (bits := bits) (emin := emin) (sign := sign)
            (lnz := lnz) (F := tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ F)
            hP2Pre hLnzEq hLnzLo hRpEq hkP64
            (hMidFastPost hx0 hNotSmall (by omega) (by omega))
            (fun hNotCan hMsb => hPhase2 hx0 hNotSmall (by omega) (by omega) hNotCan kP64 hP2Pre hMsb hkP64))
  dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
  unfold decfloatWorkStack
  refine AtomSep.Entails.trans (by sep_perm : _ ⊢ ptsToWords32 (ab 0 + 72#64) arr ∗ _) ?_
  refine AtomSep.Entails.trans (sepConj_mono hfoc (Entails.refl _)) ?_
  prog_enter
  prog_steps_block
  let FnoRo : SepProp := tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ F
  let FwithRo : SepProp := floatscanRodataMem symAddr ∗ FnoRo
  by_cases hx0 : arr.getD 0 0#32 = 0#32
  · prog_branch_true
    refine AtomSep.Entails.trans ?_
      (AtomSep.Entails.trans (sepConj_mono hRejoinWork (Entails.refl FnoRo))
        (AtomSep.Entails.trans (by dsimp only [FnoRo]; sep_perm)
          (wp_b164 (precNe0 := precNe0) (bits := bits) (emin := emin)
            (sign := sign) (v48 := f128Zero) (arr := arr) hlen hSign (hZeroPost hx0))))
    refine AtomSep.Entails.trans ?_ (sepConj_elim_left _ (floatscanRodataMem symAddr))
    dsimp only [FnoRo]; sep_perm
  · prog_branch_false
    prog_steps_block
    by_cases hDcGt9 : 9 < dc64.toInt
    · have hC : BitVec.slt 9#64 dc64 = true := by
        rw [BitVec.slt_iff_toInt_lt, show (9#64 : BitVec 64).toInt = 9 from rfl]; exact hDcGt9
      prog_branch_true
      refine AtomSep.Entails.trans ?_
        (AtomSep.Entails.trans (sepConj_mono hRejoinWork (Entails.refl FwithRo))
          (AtomSep.Entails.trans (by dsimp only [FwithRo, FnoRo]; sep_perm) (hB162 hx0 (by omega))))
      dsimp only [FwithRo, FnoRo]; sep_perm
    · have hC : BitVec.slt 9#64 dc64 = false := by
        rw [Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt, show (9#64 : BitVec 64).toInt = 9 from rfl]; omega
      prog_branch_false
      prog_steps_block
      by_cases hRpEqDc : rp64 = dc64
      · prog_branch_false
        prog_steps_block
        have hCanBits : (30 < bits.toInt ∨ (arr.getD 0 0#32 >>> bits.toNat) = 0#32) ↔
            (if ((arr.getD 0 0#32 >>> (bits.toNat % 32)) != 0#32) then precNe0 else 1#32) = 1#32 := by
          have hpc : prec.toNat = 0 ∨ prec.toNat = 1 ∨ prec.toNat = 2 := by omega
          rcases hpc with h | h | h
          · have hp0 : prec = 0#32 := BitVec.eq_of_toNat_eq h
            have hpn : precNe0 = 0#32 := by simp [precNe0, hp0]
            have hb : bits = 24#32 := by rw [hBits, h]; rfl
            rw [hpn, hb]
            have h24 : (24#32 : BitVec 32).toNat = 24 := rfl
            have h24i : (24#32 : BitVec 32).toInt = 24 := rfl
            rw [h24, h24i]
            by_cases hsh : arr.getD 0 0#32 >>> 24 = 0#32
            · simp
            · simp
          · have hp1 : prec = 1#32 := BitVec.eq_of_toNat_eq h
            have hpn : precNe0 = 1#32 := by simp [precNe0, hp1]
            have hb : bits = 53#32 := by rw [hBits, h]; rfl
            rw [hpn, hb]
            have h53i : (53#32 : BitVec 32).toInt = 53 := rfl
            rw [h53i]; simp
          · have hp2 : prec = 2#32 := BitVec.eq_of_toNat_eq h
            have hpn : precNe0 = 1#32 := by simp [precNe0, hp2]
            have hb : bits = 113#32 := by rw [hBits, h]; rfl
            rw [hpn, hb]
            have h113i : (113#32 : BitVec 32).toInt = 113 := rfl
            rw [h113i]; simp
        by_cases hSmallOk : 30 < bits.toInt ∨ (arr.getD 0 0#32 >>> bits.toNat) = 0#32
        · have hSel1 := hCanBits.mp hSmallOk
          prog_branch_false
          prog_steps_block
          fs_call_emp (floatscanEnvCtx_calls_floatsitf symAddr fPtr bufPtr tp bs)
          unpack_v128_ret sf
          ipm enter as [pure hsf, hRest]
          rw [bv32_trunc_zext64] at hsf
          subst hsf
          ipm exit
          prog_steps_block
          refine AtomSep.Entails.trans (sepConj_elim_right (□ emp) _) ?_
          refine AtomSep.Entails.trans ?_
            (AtomSep.Entails.trans (sepConj_mono hRejoinWork (Entails.refl FnoRo))
              (AtomSep.Entails.trans (by dsimp only [FnoRo]; sep_perm)
                (wp_b160 (precNe0 := precNe0) (bits := bits) (emin := emin) (sign := sign)
                  (v48 := f128Zero) (arr := arr) (u64 := (arr.getD 0 0#32).zeroExtend 64)
                  (F := tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ F)
                  hlen hSign
                  (by simpa [bv32_trunc_zext64] using hSmallIntPost hx0 ⟨hRpEqDc, by omega, hSmallOk⟩))))
          refine AtomSep.Entails.trans ?_ (sepConj_elim_left _ (floatscanRodataMem symAddr))
          dsimp only [FnoRo]; sep_perm
        · have hSelNe1 : (if ((arr.getD 0 0#32 >>> (bits.toNat % 32)) != 0#32) then precNe0 else 1#32) ≠ 1#32 :=
            fun h => hSmallOk (hCanBits.mpr h)
          prog_branch_true
          refine AtomSep.Entails.trans ?_
            (AtomSep.Entails.trans (sepConj_mono hRejoinWork (Entails.refl FwithRo))
              (AtomSep.Entails.trans (by dsimp only [FwithRo, FnoRo]; sep_perm)
                (hB162 hx0 (by intro ⟨_, _, h⟩; exact hSmallOk h))))
          dsimp only [FwithRo, FnoRo]; sep_perm
      · prog_branch_true
        refine AtomSep.Entails.trans ?_
          (AtomSep.Entails.trans (sepConj_mono hRejoinWork (Entails.refl FwithRo))
            (AtomSep.Entails.trans (by dsimp only [FwithRo, FnoRo]; sep_perm)
              (hB162 hx0 (by intro ⟨h, _, _⟩; exact hRpEqDc h))))
        dsimp only [FwithRo, FnoRo]; sep_perm

/-! ## 3. Post-Digits Dispatch, `scanexp`, & `shunget` (`B125..B130`, `B146..B154`) -/

/-- Pure Phase 2 + Phase 3 tail (`decfloatStripZeros` through `decfloatRound`), matching
    `decfloatPure` lines 589–593 definitionally. -/
@[expose] public def decfloatTail (ops : F128Ops) (arrP : List (BitVec 32)) (kP : Nat)
    (rp32 bits emin sign : BitVec 32) : BitVec 128 × Option (BitVec 32) :=
  let zStrip := decfloatStripZeros arrP kP
  let (arrA, aA, zA, rpA) := decfloatAlign9 arrP zStrip rp32
  let (arrL, aL, zL, rpL, e2L) := decfloatShiftLeftFuel arrA aA zA rpA 0#32 6000
  let (arrR, aR, zR, _, e2R) := decfloatShiftRightFuel arrL aL zL rpL e2L 60000
  decfloatRound ops arrR aR zR bits emin sign e2R

/-- Pure post-parse tail (`B155..B290`) of `decfloatPure` (lines 554–594). -/
private def decfloatPostParse (ops : F128Ops) (arr : List (BitVec 32)) (k j : Nat)
    (dc lrp2 : BitVec 64) (lnz bits emin sign : BitVec 32) (consAfter : Nat) : FloatscanResult :=
  let x0 := arr.getD 0 0#32
  if x0 = 0#32 then
    { retVal := f128SignMulF64 sign 0#64, consumed := consAfter,
      errnoOpt := none, didResetShlim := false }
  else if lrp2 = dc ∧ dc.toInt < 10 ∧ (30 < bits.toInt ∨ (x0 >>> bits.toNat) = 0#32) then
    { retVal := ops.mulFn (f128OfInt32 sign) (f128OfUInt32 x0), consumed := consAfter,
      errnoOpt := none, didResetShlim := false }
  else
    let signF := f128OfInt32 sign
    let maxLrp : Int := (-emin.toInt).tdiv 2
    if maxLrp < lrp2.toInt then
      { retVal := ops.mulFn (ops.mulFn signF f128LdblMax) f128LdblMax,
        consumed := consAfter, errnoOpt := some 34#32, didResetShlim := false }
    else if lrp2.toInt < emin.toInt - 226 then
      { retVal := ops.mulFn (ops.mulFn signF f128LdblMin) f128LdblMin,
        consumed := consAfter, errnoOpt := some 34#32, didResetShlim := false }
    else
      let p := decfloatPadPartial arr k j
      let rp32 := BitVec.truncate 32 lrp2
      let canSmall :=
        lnz.toInt < 9 ∧ lnz.toInt ≤ rp32.toInt ∧ rp32.toInt < 18 ∧
        (rp32.toInt ≤ 9 ∨
          let bitlim := bits.toInt - 3 * (rp32.toInt - 9)
          30 < bitlim ∨ (p.1.getD 0 0#32 >>> bitlim.toNat) = 0#32)
      if canSmall then
        let x0P := p.1.getD 0 0#32
        let base := ops.mulFn signF (f128OfUInt32 x0P)
        let rv :=
          if rp32 = 9#32 then base
          else if rp32.toInt < 9 then
            ops.divFn base (f128OfInt32 (decfloatP10s (8 - rp32.toInt).toNat))
          else
            ops.mulFn base (f128OfInt32 (decfloatP10s (rp32.toInt - 10).toNat))
        { retVal := rv, consumed := consAfter, errnoOpt := none, didResetShlim := false }
      else
        let t := decfloatTail ops p.1 p.2 rp32 bits emin sign
        { retVal := t.1, consumed := consAfter, errnoOpt := t.2, didResetShlim := false }

private theorem decfloatTail_congr_eq (ops : F128Ops) {arr1 arr2 : List (BitVec 32)} {kP : Nat}
    {rp32 bits emin sign : BitVec 32}
    (hLen1 : arr1.length = 2048) (hLen2 : arr2.length = 2048)
    (hk1 : 1 ≤ kP) (hk2 : kP ≤ 2045) (h0 : arr1.getD 0 0#32 ≠ 0#32)
    (hbnd : ∀ i < kP, (arr1.getD i 0#32).toNat < 1000000000)
    (hag : ∀ i < kP, arr1.getD i 0#32 = arr2.getD i 0#32) :
    decfloatTail ops arr1 kP rp32 bits emin sign =
      decfloatTail ops arr2 kP rp32 bits emin sign :=
  decfloatTail_congr ops 6000 60000 hLen1 hLen2 hk1 hk2 h0 hbnd hag

private theorem decfloatPostParse_consumed (ops : F128Ops) (arr : List (BitVec 32)) (k j : Nat)
    (dc lrp2 : BitVec 64) (lnz bits emin sign : BitVec 32) (c1 : Nat) :
    (decfloatPostParse ops arr k j dc lrp2 lnz bits emin sign c1).consumed = c1 := by
  unfold decfloatPostParse
  by_cases h1 : arr.getD 0 0#32 = 0#32
  · simp only [ite_eq_left h1]
  · simp only [ite_eq_right h1]
    by_cases h2 : lrp2 = dc ∧ dc.toInt < 10 ∧ (30 < bits.toInt ∨ (arr.getD 0 0#32 >>> bits.toNat) = 0#32)
    · simp only [ite_eq_left h2]
    · simp only [ite_eq_right h2]
      by_cases h3 : (-emin.toInt).tdiv 2 < lrp2.toInt
      · simp only [ite_eq_left h3]
      · simp only [ite_eq_right h3]
        by_cases h4 : lrp2.toInt < emin.toInt - 226
        · simp only [ite_eq_left h4]
        · simp only [ite_eq_right h4]
          by_cases h5 : lnz.toInt < 9 ∧ lnz.toInt ≤ (lrp2.truncate 32).toInt ∧ (lrp2.truncate 32).toInt < 18 ∧
              ((lrp2.truncate 32).toInt ≤ 9 ∨
                30 < bits.toInt - 3 * ((lrp2.truncate 32).toInt - 9) ∨
                ((decfloatPadPartial arr k j).1.getD 0 0#32 >>> (bits.toInt - 3 * ((lrp2.truncate 32).toInt - 9)).toNat) = 0#32)
          · simp only [ite_eq_left h5]
          · simp only [ite_eq_right h5]

private theorem decfloatPostParse_with_consumed (ops : F128Ops) (arr : List (BitVec 32)) (k j : Nat)
    (dc lrp2 : BitVec 64) (lnz bits emin sign : BitVec 32) (c1 c2 : Nat) :
    { decfloatPostParse ops arr k j dc lrp2 lnz bits emin sign c1 with consumed := c2 } =
      decfloatPostParse ops arr k j dc lrp2 lnz bits emin sign c2 := by
  unfold decfloatPostParse
  by_cases h1 : arr.getD 0 0#32 = 0#32
  · simp only [ite_eq_left h1]
  · simp only [ite_eq_right h1]
    by_cases h2 : lrp2 = dc ∧ dc.toInt < 10 ∧ (30 < bits.toInt ∨ (arr.getD 0 0#32 >>> bits.toNat) = 0#32)
    · simp only [ite_eq_left h2]
    · simp only [ite_eq_right h2]
      by_cases h3 : (-emin.toInt).tdiv 2 < lrp2.toInt
      · simp only [ite_eq_left h3]
      · simp only [ite_eq_right h3]
        by_cases h4 : lrp2.toInt < emin.toInt - 226
        · simp only [ite_eq_left h4]
        · simp only [ite_eq_right h4]
          by_cases h5 : lnz.toInt < 9 ∧ lnz.toInt ≤ (lrp2.truncate 32).toInt ∧ (lrp2.truncate 32).toInt < 18 ∧
              ((lrp2.truncate 32).toInt ≤ 9 ∨
                30 < bits.toInt - 3 * ((lrp2.truncate 32).toInt - 9) ∨
                ((decfloatPadPartial arr k j).1.getD 0 0#32 >>> (bits.toInt - 3 * ((lrp2.truncate 32).toInt - 9)).toNat) = 0#32)
          · simp only [ite_eq_left h5]
          · simp only [ite_eq_right h5]

private theorem decfloatPostParse_congr (ops : F128Ops) {arr1 arr2 : List (BitVec 32)}
    {k j : Nat} (dc lrp2 : BitVec 64) (lnz bits emin sign : BitVec 32) (consAfter : Nat)
    (hlen1 : arr1.length = 2048) (hk : k ≤ 2045) (hj : j < 9) (hk2045 : k = 2045 → j = 0)
    (hlimb : ∀ i < k, (arr1.getD i 0#32).toNat < 1000000000)
    (hcur : j ≠ 0 → (arr1.getD k 0#32).toNat < 10 ^ j)
    (hzero : k = 0 ∧ j = 0 → arr1.getD 0 0#32 = 0#32)
    (hae : DecArrEq arr1 arr2 k j) :
    decfloatPostParse ops arr1 k j dc lrp2 lnz bits emin sign consAfter =
      decfloatPostParse ops arr2 k j dc lrp2 lnz bits emin sign consAfter := by
  unfold decfloatPostParse
  have h0eq : arr1.getD 0 0#32 = arr2.getD 0 0#32 := hae.2.2.1
  rw [← h0eq]
  by_cases h1 : arr1.getD 0 0#32 = 0#32
  · simp only [ite_eq_left h1]
  · simp only [ite_eq_right h1]
    by_cases h2 : lrp2 = dc ∧ dc.toInt < 10 ∧ (30 < bits.toInt ∨ (arr1.getD 0 0#32 >>> bits.toNat) = 0#32)
    · simp only [ite_eq_left h2]
    · simp only [ite_eq_right h2]
      by_cases h3 : (-emin.toInt).tdiv 2 < lrp2.toInt
      · simp only [ite_eq_left h3]
      · simp only [ite_eq_right h3]
        by_cases h4 : lrp2.toInt < emin.toInt - 226
        · simp only [ite_eq_left h4]
        · simp only [ite_eq_right h4]
          have hPadEq := decfloatPadPartial_arrEq hk hj hk2045 hae
          have hPad1 := decfloatPadPartial_props hlen1 hk hj hk2045 hlimb hcur hzero h1
          rcases hp1 : decfloatPadPartial arr1 k j with ⟨arrP1, kP1⟩
          rcases hp2 : decfloatPadPartial arr2 k j with ⟨arrP2, kP2⟩
          simp only [hp1, hp2] at hPadEq hPad1 ⊢
          rcases hPadEq with ⟨hkEq, hLen1, hLen2, h0P, hAg⟩
          rcases hPad1 with ⟨_, hk1, hk2, hx0P, hBndP⟩
          subst hkEq
          rw [← h0P]
          by_cases h5 : lnz.toInt < 9 ∧ lnz.toInt ≤ (lrp2.truncate 32).toInt ∧ (lrp2.truncate 32).toInt < 18 ∧
              ((lrp2.truncate 32).toInt ≤ 9 ∨
                30 < bits.toInt - 3 * ((lrp2.truncate 32).toInt - 9) ∨
                (arrP1.getD 0 0#32 >>> (bits.toInt - 3 * ((lrp2.truncate 32).toInt - 9)).toNat) = 0#32)
          · simp only [ite_eq_left h5]
          · simp only [ite_eq_right h5]
            rw [decfloatTail_congr_eq ops hLen1 hLen2 hk1 hk2 hx0P hBndP hAg]

/-- Pure post-digits tail (`B125..B290`) of `decfloatPure` (lines 535–594). -/
private def decfloatAfterParse (ops : F128Ops) (st : DecParseState) (bs : List (BitVec 8))
    (bits emin sign pok : BitVec 32) : FloatscanResult :=
  let lrp1 := if st.gotrad then st.lrp else st.dc
  if !st.gotdig then
    { retVal := f128Zero, consumed := st.consumed - 1,
      errnoOpt := some 22#32, didResetShlim := true }
  else
    let bsAfter := bs.drop (st.consumed - 1)
    let s :=
      if (st.c ||| 0x20#8) = 0x65#8 then
        let sr := scanexpPure bsAfter pok
        if sr.1 = 0x8000000000000000#64 then
          if pok ≠ 0#32 then (lrp1, st.consumed + sr.2 - 1, false)
          else (lrp1, st.consumed + sr.2, true)
        else
          (lrp1 + sr.1, st.consumed + sr.2, false)
      else
        (lrp1, st.consumed - 1, false)
    if s.2.2 then
      { retVal := f128Zero, consumed := s.2.1, errnoOpt := none, didResetShlim := true }
    else
      decfloatPostParse ops st.arr st.k st.j st.dc s.1 st.lnz bits emin sign s.2.1

private theorem decfloatAfterParse_congr (ops : F128Ops) (bs : List (BitVec 8))
    (bits emin sign pok : BitVec 32) {st1 st2 : DecParseState}
    (hk : st1.k = st2.k) (hj : st1.j = st2.j) (hdc : st1.dc = st2.dc)
    (hlrp : st1.lrp = st2.lrp) (hlnz : st1.lnz = st2.lnz)
    (hgd : st1.gotdig = st2.gotdig) (hgr : st1.gotrad = st2.gotrad)
    (hc : st1.c = st2.c) (hcons : st1.consumed = st2.consumed)
    (hInv : DecParseInv st1) (hae : DecArrEq st1.arr st2.arr st1.k st1.j) :
    decfloatAfterParse ops st1 bs bits emin sign pok =
      decfloatAfterParse ops st2 bs bits emin sign pok := by
  unfold decfloatAfterParse
  rw [← hk, ← hj, ← hdc, ← hlrp, ← hlnz, ← hgd, ← hgr, ← hc, ← hcons]
  by_cases hgd1 : (!st1.gotdig) = true
  · simp only [ite_eq_left hgd1]
  · simp only [ite_eq_right hgd1]
    generalize (if (st1.c ||| 0x20#8) = 0x65#8 then
        let sr := scanexpPure (bs.drop (st1.consumed - 1)) pok
        if sr.1 = 0x8000000000000000#64 then
          if pok ≠ 0#32 then (if st1.gotrad = true then st1.lrp else st1.dc, st1.consumed + sr.2 - 1, false)
          else (if st1.gotrad = true then st1.lrp else st1.dc, st1.consumed + sr.2, true)
        else
          ((if st1.gotrad = true then st1.lrp else st1.dc) + sr.1, st1.consumed + sr.2, false)
      else (if st1.gotrad = true then st1.lrp else st1.dc, st1.consumed - 1, false)) = s
    rcases s with ⟨lrp2, consAfter, abortShlim⟩
    by_cases hab : abortShlim = true
    · simp only [ite_eq_left hab]
    · simp only [ite_eq_right hab]
      exact decfloatPostParse_congr ops st1.dc lrp2 st1.lnz bits emin sign consAfter
        hInv.1 hInv.2.1 hInv.2.2.1 hInv.2.2.2.1
        hInv.2.2.2.2.1 hInv.2.2.2.2.2.1 hInv.2.2.2.2.2.2.1 hae

/-- Shared Phase 1 → Phase 2 handoff contract at `bStripZeros = 187`, directly matching
    `DecfloatScale.decfloatScale_wp`. -/
private theorem floatscanPost_of_eq {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {pos : Nat} {shcnt : BitVec 64} {oldErrno prec pok : BitVec 32} {dq : Dfrac}
    {res : FloatscanResult}
    (hEq : floatscanPure muslF128Ops (bs.drop pos) prec pok = res)
    (hLt : pos + res.consumed < bs.length) :
    (tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full (res.errnoOpt.getD oldErrno) ∗
     shFileMem fPtr (bufPtr + BitVec.ofNat 64 (pos + res.consumed)) 0xffffffffffffffff#64
       bufPtr 0xffffffffffffffff#64 0#64
       (if res.didResetShlim then bufPtr - (bufPtr + BitVec.ofNat 64 (pos + res.consumed)) else shcnt) ∗
     ptsTo bufPtr dq bs) ⊢
      floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq [.v128 res.retVal] := by
  unfold floatscanPost; rw [hEq]
  refine AtomSep.Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
    (sepConj_mono (pure_intro ⟨rfl, hLt⟩) (Entails.refl _))

/-- Shared Phase 1 → Phase 2 handoff contract at `bStripZeros = 187`, directly matching
    `DecfloatScale.decfloatScale_wp`. -/
private abbrev Phase2Handoff (onExit : ProcessOutcome → Prop)
    (symAddr : SymId → BitVec 64) (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8))
    (ab : AllocaId → BitVec 64) (pos : Nat) (shcnt : BitVec 64)
    (oldErrno prec pok : BitVec 32) (dq : Dfrac) : Prop :=
  ∀ (arrP : List (BitVec 32)) (kP : Nat) (rp64 kP64 : BitVec 64)
    (bits emin sign : BitVec 32) (consAfter : Nat),
    DecfloatPhase2Pre arrP kP (rp64.truncate 32) bits emin sign →
    rp64.msb = (rp64.truncate 32).msb →
    kP64.truncate 32 = BitVec.ofNat 32 kP →
    pos + consAfter < bs.length →
    floatscanPure muslF128Ops (bs.drop pos) prec pok =
      (let t := decfloatTail muslF128Ops arrP kP (rp64.truncate 32) bits emin sign
       { retVal := t.1, consumed := consAfter, errnoOpt := t.2, didResetShlim := false }) →
    (⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
     decfloatScaleStack (ab 0) bits arrP ∗
     (|==> decfloatRoundCarryStack (ab 0) bits emin sign) ∗
     floatscanRodataMem symAddr ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
     shFileMem fPtr (bufPtr + BitVec.ofNat 64 (pos + consAfter)) 0xffffffffffffffff#64
       bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
     ptsTo bufPtr dq bs) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗
          floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets))
        bStripZeros [.int .w64 rp64, .int .w64 kP64]
        (fun rets => |==> floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets)

/-- Instantiate `wp_b155_postParse` against `floatscanPost` and `Phase2Handoff`. -/
private theorem wp_b155_floatscanPost {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {pos curIdx : Nat} {shcnt : BitVec 64}
    {oldErrno prec pok bits emin sign lnz : BitVec 32} {dq : Dfrac}
    {arr : List (BitVec 32)} {j64 lnz64 rp64 dc64 k64 : BitVec 64} {k j : Nat}
    (hPrecLe : prec.toNat ≤ 2)
    (hBits : bits = floatscanBits prec.toNat)
    (hEmin : emin = floatscanEmin prec.toNat)
    (hSign : sign = 1#32 ∨ sign = -1#32)
    (hPosLe : pos ≤ curIdx) (hCurLt : curIdx < bs.length)
    (hlen : arr.length = 2048)
    (hk : k ≤ 2045) (hj : j < 9) (hk2045 : k = 2045 → j = 0)
    (hlimb : ∀ i < k, (arr.getD i 0#32).toNat < 1000000000)
    (hcur : j ≠ 0 → (arr.getD k 0#32).toNat < 10 ^ j)
    (hzero : k = 0 ∧ j = 0 → arr.getD 0 0#32 = 0#32)
    (hLnz : arr.getD 0 0#32 ≠ 0#32 → 1 ≤ lnz.toNat ∧ lnz.toNat ≤ 18405)
    (hjEq : j64.truncate 32 = BitVec.ofNat 32 j)
    (hkEq : k64.truncate 32 = BitVec.ofNat 32 k)
    (hLnzEq : lnz64.truncate 32 = lnz)
    (hPureEq : floatscanPure muslF128Ops (bs.drop pos) prec pok =
      decfloatPostParse muslF128Ops arr k j dc64 rp64 lnz bits emin sign (curIdx - pos))
    (hPhase2 : Phase2Handoff onExit symAddr fPtr bufPtr tp bs ab pos shcnt oldErrno prec pok dq) :
    let precNe0 : BitVec 32 := if prec = 0#32 then 0#32 else 1#32
    (⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
     decfloatWorkStack (ab 0) precNe0 bits emin sign f128Zero arr ∗
     floatscanRodataMem symAddr ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
     shFileMem fPtr (bufPtr + BitVec.ofNat 64 curIdx) 0xffffffffffffffff#64
       bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
     ptsTo bufPtr dq bs) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗
          floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets))
        155 [.int .w64 j64, .int .w64 lnz64, .int .w64 rp64, .int .w64 dc64, .int .w64 k64]
        (fun rets => |==> floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets) (some dq) := by
  have hConsAdd : pos + (curIdx - pos) = curIdx := by omega
  have hConsLt : pos + (curIdx - pos) < bs.length := by omega
  refine AtomSep.Entails.trans ?_ floatscanWpBlk_lift_dq
  refine AtomSep.Entails.trans (by sep_perm)
    (wp_b155_postParse (prec := prec) (bits := bits) (emin := emin) (sign := sign)
      (lnz := lnz) (oldErrno := oldErrno)
      (F := shFileMem fPtr (bufPtr + BitVec.ofNat 64 curIdx) 0xffffffffffffffff#64
              bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗ ptsTo bufPtr dq bs)
      hPrecLe hBits hEmin hSign hlen hk hj hk2045 hlimb hcur hzero hLnz hjEq hkEq hLnzEq
      ?hZero ?hSmall ?hOv ?hUn ?hMid ?hP2)
  · intro hx0
    have hEq : floatscanPure muslF128Ops (bs.drop pos) prec pok =
        { retVal := f128SignMulF64 sign 0#64, consumed := curIdx - pos,
          errnoOpt := none, didResetShlim := false } := by
      rw [hPureEq]; unfold decfloatPostParse; simp only [ite_eq_left hx0]
    have hP := floatscanPost_of_eq (fPtr := fPtr) (bufPtr := bufPtr) (tp := tp) (shcnt := shcnt)
      (oldErrno := oldErrno) (dq := dq) hEq hConsLt
    dsimp only at hP ⊢
    simpa only [hConsAdd, Option.getD_none, Bool.false_eq_true, ↓reduceIte] using hP
  · intro hx0 hSm
    have hEq : floatscanPure muslF128Ops (bs.drop pos) prec pok =
        { retVal := f128Mul (f128OfInt32 sign) (f128OfUInt32 (arr.getD 0 0#32)),
          consumed := curIdx - pos, errnoOpt := none, didResetShlim := false } := by
      rw [hPureEq]; unfold decfloatPostParse
      simp only [ite_eq_right hx0, ite_eq_left hSm]; rfl
    have hP := floatscanPost_of_eq (fPtr := fPtr) (bufPtr := bufPtr) (tp := tp) (shcnt := shcnt)
      (oldErrno := oldErrno) (dq := dq) hEq hConsLt
    dsimp only at hP ⊢
    simpa only [hConsAdd, Option.getD_none, Bool.false_eq_true, ↓reduceIte] using hP
  · intro hx0 hNotSm hOv
    have hEq : floatscanPure muslF128Ops (bs.drop pos) prec pok =
        { retVal := f128Mul (f128Mul (f128OfInt32 sign) f128LdblMax) f128LdblMax,
          consumed := curIdx - pos, errnoOpt := some 34#32, didResetShlim := false } := by
      rw [hPureEq]; unfold decfloatPostParse
      simp only [ite_eq_right hx0, ite_eq_right hNotSm, ite_eq_left hOv]; rfl
    simpa only [hConsAdd, Option.getD_some, Bool.false_eq_true, ↓reduceIte] using
      floatscanPost_of_eq (fPtr := fPtr) (bufPtr := bufPtr) (tp := tp) (shcnt := shcnt)
        (oldErrno := oldErrno) (dq := dq) hEq hConsLt
  · intro hx0 hNotSm hNotOv hUn
    have hEq : floatscanPure muslF128Ops (bs.drop pos) prec pok =
        { retVal := f128Mul (f128Mul (f128OfInt32 sign) f128LdblMin) f128LdblMin,
          consumed := curIdx - pos, errnoOpt := some 34#32, didResetShlim := false } := by
      rw [hPureEq]; unfold decfloatPostParse
      simp only [ite_eq_right hx0, ite_eq_right hNotSm,
        ite_eq_right (show ¬ (-emin.toInt).tdiv 2 < rp64.toInt by omega),
        ite_eq_left hUn]; rfl
    simpa only [hConsAdd, Option.getD_some, Bool.false_eq_true, ↓reduceIte] using
      floatscanPost_of_eq (fPtr := fPtr) (bufPtr := bufPtr) (tp := tp) (shcnt := shcnt)
        (oldErrno := oldErrno) (dq := dq) hEq hConsLt
  · dsimp only
    intro hx0 hNotSm hGe hLe hCan
    have hCan' : lnz.toInt < 9 ∧ lnz.toInt ≤ (rp64.truncate 32).toInt ∧ (rp64.truncate 32).toInt < 18 ∧
        ((rp64.truncate 32).toInt ≤ 9 ∨
          30 < bits.toInt - 3 * ((rp64.truncate 32).toInt - 9) ∨
          ((decfloatPadPartial arr k j).1.getD 0 0#32 >>>
            (bits.toInt - 3 * ((rp64.truncate 32).toInt - 9)).toNat) = 0#32) := hCan
    have hEq : floatscanPure muslF128Ops (bs.drop pos) prec pok =
        (let arrP := (decfloatPadPartial arr k j).1
         let rp32 := rp64.truncate 32
         let base := f128Mul (f128OfInt32 sign) (f128OfUInt32 (arrP.getD 0 0#32))
         let rv :=
           if rp32 = 9#32 then base
           else if rp32.toInt < 9 then
             f128Div base (f128OfInt32 (decfloatP10s (8 - rp32.toInt).toNat))
           else
             f128Mul base (f128OfInt32 (decfloatP10s (rp32.toInt - 10).toNat))
         { retVal := rv, consumed := curIdx - pos, errnoOpt := none, didResetShlim := false }) := by
      rw [hPureEq]; unfold decfloatPostParse
      simp only [ite_eq_right hx0, ite_eq_right hNotSm,
        ite_eq_right (show ¬ (-emin.toInt).tdiv 2 < rp64.toInt by omega),
        ite_eq_right (show ¬ rp64.toInt < emin.toInt - 226 by omega),
        ite_eq_left hCan']; rfl
    simpa only [hConsAdd, Option.getD_none, Bool.false_eq_true, ↓reduceIte] using
      floatscanPost_of_eq (fPtr := fPtr) (bufPtr := bufPtr) (tp := tp) (shcnt := shcnt)
        (oldErrno := oldErrno) (dq := dq) hEq hConsLt
  · intro hx0 hNotSm hGe hLe hNotCan kP64 hP2Pre hMsb hkP64
    have hNotCan' : ¬ (lnz.toInt < 9 ∧ lnz.toInt ≤ (rp64.truncate 32).toInt ∧ (rp64.truncate 32).toInt < 18 ∧
        ((rp64.truncate 32).toInt ≤ 9 ∨
          30 < bits.toInt - 3 * ((rp64.truncate 32).toInt - 9) ∨
          ((decfloatPadPartial arr k j).1.getD 0 0#32 >>>
            (bits.toInt - 3 * ((rp64.truncate 32).toInt - 9)).toNat) = 0#32)) := hNotCan
    have hEq : floatscanPure muslF128Ops (bs.drop pos) prec pok =
        (let t := decfloatTail muslF128Ops (decfloatPadPartial arr k j).1
           (decfloatPadPartial arr k j).2 (rp64.truncate 32) bits emin sign
         { retVal := t.1, consumed := curIdx - pos, errnoOpt := t.2, didResetShlim := false }) := by
      rw [hPureEq]; unfold decfloatPostParse
      simp only [ite_eq_right hx0, ite_eq_right hNotSm,
        ite_eq_right (show ¬ (-emin.toInt).tdiv 2 < rp64.toInt by omega),
        ite_eq_right (show ¬ rp64.toInt < emin.toInt - 226 by omega),
        ite_eq_right hNotCan']
    refine AtomSep.Entails.trans ?_
      (hPhase2 (decfloatPadPartial arr k j).1 (decfloatPadPartial arr k j).2
        rp64 kP64 bits emin sign (curIdx - pos) hP2Pre hMsb hkP64 hConsLt hEq)
    rw [hConsAdd]; sep_perm

/-- `B148`: `shunget` (`rpos -= 1`), then if `notGotdig ≠ 0` jump to `B102` (`EINVAL`, `__shlim`,
    `0.0L`), else jump via `B149` to `B155` (`wp_b155_floatscanPost`). -/
private theorem wp_b148_shunget {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {pos curIdx : Nat} {shcnt : BitVec 64}
    {oldErrno prec pok bits emin sign lnz : BitVec 32} {dq : Dfrac}
    {arr : List (BitVec 32)} {j64 lnz64 lrp1 dc64 k64 : BitVec 64}
    {k j : Nat} {gotdig : Bool}
    (hPrecLe : prec.toNat ≤ 2)
    (hBits : bits = floatscanBits prec.toNat)
    (hEmin : emin = floatscanEmin prec.toNat)
    (hSign : sign = 1#32 ∨ sign = -1#32)
    (hCurGe : pos + 1 ≤ curIdx) (hCurLe : curIdx ≤ bs.length)
    (hlen : arr.length = 2048)
    (hk : k ≤ 2045) (hj : j < 9) (hk2045 : k = 2045 → j = 0)
    (hlimb : ∀ i < k, (arr.getD i 0#32).toNat < 1000000000)
    (hcur : j ≠ 0 → (arr.getD k 0#32).toNat < 10 ^ j)
    (hzero : k = 0 ∧ j = 0 → arr.getD 0 0#32 = 0#32)
    (hLnz : arr.getD 0 0#32 ≠ 0#32 → 1 ≤ lnz.toNat ∧ lnz.toNat ≤ 18405)
    (hjEq : j64.truncate 32 = BitVec.ofNat 32 j)
    (hkEq : k64.truncate 32 = BitVec.ofNat 32 k)
    (hLnzEq : lnz64.truncate 32 = lnz)
    (hPureEq : floatscanPure muslF128Ops (bs.drop pos) prec pok =
      if !gotdig then
        { retVal := f128Zero, consumed := curIdx - 1 - pos,
          errnoOpt := some 22#32, didResetShlim := true }
      else
        decfloatPostParse muslF128Ops arr k j dc64 lrp1 lnz bits emin sign (curIdx - 1 - pos))
    (hPhase2 : Phase2Handoff onExit symAddr fPtr bufPtr tp bs ab pos shcnt oldErrno prec pok dq) :
    let precNe0 : BitVec 32 := if prec = 0#32 then 0#32 else 1#32
    let notGotdig64 : BitVec 64 := if gotdig then 0#64 else 1#64
    (⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
     decfloatWorkStack (ab 0) precNe0 bits emin sign f128Zero arr ∗
     floatscanRodataMem symAddr ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
     shFileMem fPtr (bufPtr + BitVec.ofNat 64 curIdx) 0xffffffffffffffff#64
       bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
     ptsTo bufPtr dq bs) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗
          floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets))
        148 [.int .w64 fPtr, .int .w64 j64, .int .w64 lnz64, .int .w64 lrp1,
             .int .w64 notGotdig64, .int .w64 dc64, .int .w64 k64]
        (fun rets => |==> floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets) (some dq) := by
  dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
  unfold shFileMem
  prog_enter
  prog_steps_block
  rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_sub_one' bufPtr (by omega)]
  cases gotdig with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    prog_branch_true
    have hEq : floatscanPure muslF128Ops (bs.drop pos) prec pok =
        { retVal := f128Zero, consumed := curIdx - 1 - pos,
          errnoOpt := some 22#32, didResetShlim := true } := by simpa using hPureEq
    have hConsAdd : pos + (curIdx - 1 - pos) = curIdx - 1 := by omega
    refine AtomSep.Entails.trans ?_
      (wp_b102 (rpos := bufPtr + BitVec.ofNat 64 (curIdx - 1)) (shcnt := shcnt)
        (oldErrno := oldErrno) (F := ptsTo bufPtr dq bs)
        (decfloatWorkStack_to_alloca (precNe0 := if prec = 0#32 then 0#32 else 1#32)
          (bits := bits) (emin := emin) (sign := sign) (v48 := f128Zero) hlen) ?_)
    · refine AtomSep.Entails.trans ?_ (sepConj_elim_left _ (floatscanRodataMem symAddr))
      unfold shFileMem; sep_perm
    · simpa only [hConsAdd, Option.getD_some, ↓reduceIte] using
        floatscanPost_of_eq (fPtr := fPtr) (bufPtr := bufPtr) (tp := tp) (shcnt := shcnt)
          (oldErrno := oldErrno) (dq := dq) hEq (by dsimp only; omega)
  | true =>
    simp only [↓reduceIte]
    prog_branch_false
    prog_steps_block
    have hEq : floatscanPure muslF128Ops (bs.drop pos) prec pok =
        decfloatPostParse muslF128Ops arr k j dc64 lrp1 lnz bits emin sign (curIdx - 1 - pos) := by
      simpa using hPureEq
    refine AtomSep.Entails.trans ?_
      (wp_b155_floatscanPost (curIdx := curIdx - 1) (prec := prec) (pok := pok)
        (bits := bits) (emin := emin) (sign := sign) (lnz := lnz) (oldErrno := oldErrno)
        hPrecLe hBits hEmin hSign (by omega) (by omega)
        hlen hk hj hk2045 hlimb hcur hzero hLnz hjEq hkEq hLnzEq hEq hPhase2)
    unfold shFileMem; sep_perm

/-- `B150`: second decimal point (`c = '.'`, `gotrad = true`) → `B148` (`shunget` + `B102`/`B155`). -/
private theorem wp_b150_secondDot {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {pos curIdx : Nat} {shcnt : BitVec 64}
    {oldErrno prec pok bits emin sign lnz : BitVec 32} {dq : Dfrac}
    {arr : List (BitVec 32)} {j64 lnz64 lrp dc64 gotdig64 k64 : BitVec 64}
    {k j : Nat} {gotdig : Bool}
    (hPrecLe : prec.toNat ≤ 2)
    (hBits : bits = floatscanBits prec.toNat)
    (hEmin : emin = floatscanEmin prec.toNat)
    (hSign : sign = 1#32 ∨ sign = -1#32)
    (hCurGe : pos + 1 ≤ curIdx) (hCurLe : curIdx ≤ bs.length)
    (hlen : arr.length = 2048)
    (hk : k ≤ 2045) (hj : j < 9) (hk2045 : k = 2045 → j = 0)
    (hlimb : ∀ i < k, (arr.getD i 0#32).toNat < 1000000000)
    (hcur : j ≠ 0 → (arr.getD k 0#32).toNat < 10 ^ j)
    (hzero : k = 0 ∧ j = 0 → arr.getD 0 0#32 = 0#32)
    (hLnz : arr.getD 0 0#32 ≠ 0#32 → 1 ≤ lnz.toNat ∧ lnz.toNat ≤ 18405)
    (hjEq : j64.truncate 32 = BitVec.ofNat 32 j)
    (hkEq : k64.truncate 32 = BitVec.ofNat 32 k)
    (hLnzEq : lnz64.truncate 32 = lnz)
    (hGdEq : (gotdig64.truncate 32 ≠ 0#32) ↔ gotdig = true)
    (hPureEq : floatscanPure muslF128Ops (bs.drop pos) prec pok =
      if !gotdig then
        { retVal := f128Zero, consumed := curIdx - 1 - pos,
          errnoOpt := some 22#32, didResetShlim := true }
      else
        decfloatPostParse muslF128Ops arr k j dc64 lrp lnz bits emin sign (curIdx - 1 - pos))
    (hPhase2 : Phase2Handoff onExit symAddr fPtr bufPtr tp bs ab pos shcnt oldErrno prec pok dq) :
    let precNe0 : BitVec 32 := if prec = 0#32 then 0#32 else 1#32
    (⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
     decfloatWorkStack (ab 0) precNe0 bits emin sign f128Zero arr ∗
     floatscanRodataMem symAddr ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
     shFileMem fPtr (bufPtr + BitVec.ofNat 64 curIdx) 0xffffffffffffffff#64
       bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
     ptsTo bufPtr dq bs) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗
          floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets))
        150 [.int .w64 fPtr, .int .w64 j64, .int .w64 lnz64, .int .w64 lrp,
             .int .w64 dc64, .int .w64 gotdig64, .int .w64 k64]
        (fun rets => |==> floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets) (some dq) := by
  dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
  unfold shFileMem
  prog_enter
  prog_steps_block
  have hNotGd : ((if (gotdig64.truncate 32 != 0#32) then 0#32 else 1#32).zeroExtend 64) =
      (if gotdig then 0#64 else 1#64) := by
    cases gotdig with
    | false =>
      have h0 : gotdig64.truncate 32 = 0#32 := by
        by_cases h : gotdig64.truncate 32 = 0#32
        · exact h
        · exact (Bool.false_ne_true (hGdEq.mp h)).elim
      simp [h0]
    | true =>
      have hne : gotdig64.truncate 32 ≠ 0#32 := hGdEq.mpr rfl
      simp [hne]
  rw [hNotGd]
  refine AtomSep.Entails.trans ?_
    (wp_b148_shunget (curIdx := curIdx) (prec := prec) (pok := pok)
      (bits := bits) (emin := emin) (sign := sign) (lnz := lnz) (oldErrno := oldErrno)
      (gotdig := gotdig) hPrecLe hBits hEmin hSign hCurGe hCurLe
      hlen hk hj hk2045 hlimb hcur hzero hLnz hjEq hkEq hLnzEq hPureEq hPhase2)
  unfold shFileMem; sep_perm

/-- `B125..B130`, `B146..B154`: after the digit loop terminates with non-digit/non-dot `c`,
    computes `lrp1 = if gotrad then lrp else dc`, rejects `!gotdig` via `B146 → B148 → B102`,
    dispatches `'e'`/`'E'` to `scanexp(f, pok)` (`B127`), or ungets `c` via `B146 → B148 → B155`. -/
private theorem wp_b125_afterDigits {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {pos cIdx curIdx : Nat} {shcnt : BitVec 64}
    {oldErrno prec pok bits emin sign lnz : BitVec 32} {dq : Dfrac}
    {c : BitVec 8} {arr : List (BitVec 32)}
    {j64 lnz64 lrp dc64 gotdig64 k64 gotrad64 : BitVec 64}
    {k j : Nat} {gotdig gotrad : Bool}
    (hValid : ShStringValid bufPtr bs pos)
    (hPrecLe : prec.toNat ≤ 2)
    (hBits : bits = floatscanBits prec.toNat)
    (hEmin : emin = floatscanEmin prec.toNat)
    (hSign : sign = 1#32 ∨ sign = -1#32)
    (hPosLe : pos ≤ cIdx) (hCurGe : cIdx + 1 ≤ curIdx)
    (hCurLe : curIdx ≤ bs.length) (hCurLtNe0 : c ≠ 0#8 → curIdx < bs.length)
    (hlen : arr.length = 2048)
    (hk : k ≤ 2045) (hj : j < 9) (hk2045 : k = 2045 → j = 0)
    (hlimb : ∀ i < k, (arr.getD i 0#32).toNat < 1000000000)
    (hcur : j ≠ 0 → (arr.getD k 0#32).toNat < 10 ^ j)
    (hzero : k = 0 ∧ j = 0 → arr.getD 0 0#32 = 0#32)
    (hLnz : arr.getD 0 0#32 ≠ 0#32 → 1 ≤ lnz.toNat ∧ lnz.toNat ≤ 18405)
    (hjEq : j64.truncate 32 = BitVec.ofNat 32 j)
    (hkEq : k64.truncate 32 = BitVec.ofNat 32 k)
    (hLnzEq : lnz64.truncate 32 = lnz)
    (hGdEq : (gotdig64.truncate 32 ≠ 0#32) ↔ gotdig = true)
    (hGrEq : (gotrad64.truncate 32 ≠ 0#32) ↔ gotrad = true)
    (hPureEq : floatscanPure muslF128Ops (bs.drop pos) prec pok =
      let st : DecParseState :=
        { arr := arr, k := k, j := j, dc := dc64, lrp := lrp, lnz := lnz,
          gotdig := gotdig, gotrad := gotrad, c := c, consumed := curIdx - cIdx }
      let dr := decfloatAfterParse muslF128Ops st (bs.drop (cIdx + 1)) bits emin sign pok
      { dr with consumed := (cIdx - pos) + dr.consumed })
    (hPhase2 : Phase2Handoff onExit symAddr fPtr bufPtr tp bs ab pos shcnt oldErrno prec pok dq) :
    let precNe0 : BitVec 32 := if prec = 0#32 then 0#32 else 1#32
    (⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
     decfloatWorkStack (ab 0) precNe0 bits emin sign f128Zero arr ∗
     floatscanRodataMem symAddr ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
     shFileMem fPtr (bufPtr + BitVec.ofNat 64 curIdx) 0xffffffffffffffff#64
       bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
     ptsTo bufPtr dq bs) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗
          floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets))
        125 [.int .w64 (c.zeroExtend 64), .int .w64 fPtr, .int .w64 (pok.zeroExtend 64),
             .int .w64 j64, .int .w64 lnz64, .int .w64 lrp, .int .w64 dc64,
             .int .w64 gotdig64, .int .w64 k64, .int .w64 gotrad64]
        (fun rets => |==> floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets) (some dq) := by
  dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
  prog_enter
  prog_steps_block
  have hLrp1 : (if (gotrad64.truncate 32 == 0#32) then dc64 else lrp) =
      (if gotrad then lrp else dc64) := by
    cases gotrad with
    | false =>
      have h0 : gotrad64.truncate 32 = 0#32 := by
        by_cases h : gotrad64.truncate 32 = 0#32
        · exact h
        · exact (Bool.false_ne_true (hGrEq.mp h)).elim
      simp [h0]
    | true =>
      have hne : gotrad64.truncate 32 ≠ 0#32 := hGrEq.mpr rfl
      simp [hne]
  have hNotGd : ((if (gotdig64.truncate 32 != 0#32) then 0#32 else 1#32).zeroExtend 64) =
      (if gotdig then 0#64 else 1#64) := by
    cases gotdig with
    | false =>
      have h0 : gotdig64.truncate 32 = 0#32 := by
        by_cases h : gotdig64.truncate 32 = 0#32
        · exact h
        · exact (Bool.false_ne_true (hGdEq.mp h)).elim
      simp [h0]
    | true =>
      have hne : gotdig64.truncate 32 ≠ 0#32 := hGdEq.mpr rfl
      simp [hne]
  have hC31 : ((c.zeroExtend 64) &&& 0x80000000#64) = 0#64 := bv64_zext8_and_sign32 c
  have hDropAfter : (bs.drop (cIdx + 1)).drop (curIdx - cIdx - 1) = bs.drop curIdx := by
    rw [List.drop_drop]; congr 1; omega
  have hConsSub : cIdx - pos + (curIdx - cIdx - 1) = curIdx - 1 - pos := by omega
  cases gotdig with
  | false =>
    have hGd0 : gotdig64.truncate 32 = 0#32 := by
      by_cases h : gotdig64.truncate 32 = 0#32
      · exact h
      · exact (Bool.false_ne_true (hGdEq.mp h)).elim
    prog_branch_true
    prog_steps_block
    prog_branch_false
    unfold shFileMem
    prog_steps_block
    rw [hLrp1, hNotGd]
    have hEq : floatscanPure muslF128Ops (bs.drop pos) prec pok =
        { retVal := f128Zero, consumed := curIdx - 1 - pos,
          errnoOpt := some 22#32, didResetShlim := true } := by
      rw [hPureEq]; unfold decfloatAfterParse; simp [hConsSub]
    refine AtomSep.Entails.trans ?_
      (wp_b148_shunget (curIdx := curIdx) (prec := prec) (pok := pok)
        (bits := bits) (emin := emin) (sign := sign) (lnz := lnz) (oldErrno := oldErrno)
        (gotdig := false) hPrecLe hBits hEmin hSign (by omega) hCurLe
        hlen hk hj hk2045 hlimb hcur hzero hLnz hjEq hkEq hLnzEq (by simpa using hEq) hPhase2)
    unfold shFileMem; sep_perm
  | true =>
    have hGdNe : gotdig64.truncate 32 ≠ 0#32 := hGdEq.mpr rfl
    prog_branch_false
    prog_steps_block
    rw [trunc32_zext64_bv8]
    by_cases hIsE : (c ||| 0x20#8) = 0x65#8
    · have hAndE : (c.zeroExtend 32 &&& 0xffffffdf#32) = 0x45#32 := (lower_match_e c).mpr hIsE
      have hCurLt : curIdx < bs.length := hCurLtNe0 (by intro h0; rw [h0] at hIsE; revert hIsE; decide)
      prog_branch_false
      prog_steps_block
      have hValidCur : ShStringValid bufPtr bs curIdx :=
        ⟨hValid.1, hCurLt, hValid.2.2⟩
      refine AtomSep.Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
        (AtomSep.Entails.trans
          (sepConj_mono (pure_intro (show fPtr = fPtr ∧ ShStringValid bufPtr bs curIdx from ⟨rfl, hValidCur⟩))
            (Entails.refl _)) ?_)
      fs_call_w64 (floatscanEnvCtx_calls_scanexp symAddr fPtr bufPtr tp bs curIdx shcnt dq) => r0
      ipm enter as [[pure hr0, hFile, hBuf], hRest]
      rcases hr0 with ⟨he10, hConsLt⟩
      ipm exit
      prog_steps_block
      rw [bv32_trunc_zext64] at he10 hConsLt ⊢
      rw [hLrp1]
      by_cases hMin : r0 = 0x8000000000000000#64
      · prog_branch_false
        prog_steps_block
        by_cases hPok0 : pok = 0#32
        · prog_branch_true
          have hEq : floatscanPure muslF128Ops (bs.drop pos) prec pok =
              { retVal := f128Zero, consumed := curIdx + (scanexpPure (bs.drop curIdx) pok).2 - pos,
                errnoOpt := none, didResetShlim := true } := by
            rw [hPureEq]; unfold decfloatAfterParse
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hDropAfter, hIsE,
              ← he10, hMin, ite_eq_right (show ¬ pok ≠ 0#32 from fun h => h hPok0)]
            congr 1; omega
          have hConsAdd : pos + (curIdx + (scanexpPure (bs.drop curIdx) pok).2 - pos) =
              curIdx + (scanexpPure (bs.drop curIdx) pok).2 := by omega
          have hPost103 := floatscanPost_of_eq (fPtr := fPtr) (bufPtr := bufPtr) (tp := tp)
            (shcnt := shcnt) (oldErrno := oldErrno) (dq := dq) hEq (by dsimp only; omega)
          simp only [hConsAdd, Option.getD_none, ↓reduceIte] at hPost103
          refine AtomSep.Entails.trans ?_
            (wp_b103 (rpos := bufPtr + BitVec.ofNat 64 (curIdx + (scanexpPure (bs.drop curIdx) pok).2))
              (shcnt := shcnt)
              (F := tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
                    ptsTo bufPtr dq bs)
              (decfloatWorkStack_to_alloca (precNe0 := if prec = 0#32 then 0#32 else 1#32)
                (bits := bits) (emin := emin) (sign := sign) (v48 := f128Zero) hlen) ?_)
          · refine AtomSep.Entails.trans ?_
              (sepConj_elim_left _ (□ emp ∗ floatscanRodataMem symAddr))
            sep_perm
          · exact AtomSep.Entails.trans (by sep_perm) hPost103
        · prog_branch_false
          unfold shFileMem
          prog_steps_block
          prog_steps_block
          prog_steps_block
          rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_sub_one' bufPtr (by omega)]
          have hEq : floatscanPure muslF128Ops (bs.drop pos) prec pok =
              decfloatPostParse muslF128Ops arr k j dc64 (if gotrad then lrp else dc64)
                lnz bits emin sign (curIdx + (scanexpPure (bs.drop curIdx) pok).2 - 1 - pos) := by
            rw [hPureEq]; unfold decfloatAfterParse
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hDropAfter, hIsE,
              ← he10, hMin, ne_eq, hPok0, not_false_eq_true]
            have hC : cIdx - pos + (curIdx - cIdx + (scanexpPure (bs.drop curIdx) pok).2 - 1) =
                curIdx + (scanexpPure (bs.drop curIdx) pok).2 - 1 - pos := by omega
            rw [decfloatPostParse_consumed, hC, decfloatPostParse_with_consumed]
          refine AtomSep.Entails.trans ?_
            (wp_b155_floatscanPost (curIdx := curIdx + (scanexpPure (bs.drop curIdx) pok).2 - 1)
              (prec := prec) (pok := pok) (bits := bits) (emin := emin) (sign := sign)
              (lnz := lnz) (oldErrno := oldErrno)
              hPrecLe hBits hEmin hSign (by omega) (by omega)
              hlen hk hj hk2045 hlimb hcur hzero hLnz hjEq hkEq hLnzEq hEq hPhase2)
          refine AtomSep.Entails.trans ?_ (sepConj_elim_right (□ emp) _)
          unfold shFileMem; sep_perm
      · prog_branch_true
        prog_steps_block
        rw [BitVec.add_comm r0]
        have hEq : floatscanPure muslF128Ops (bs.drop pos) prec pok =
            decfloatPostParse muslF128Ops arr k j dc64 ((if gotrad then lrp else dc64) + r0)
              lnz bits emin sign (curIdx + (scanexpPure (bs.drop curIdx) pok).2 - pos) := by
          rw [hPureEq]; unfold decfloatAfterParse
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hDropAfter, hIsE,
            ← he10, hMin]
          have hC : cIdx - pos + (curIdx - cIdx + (scanexpPure (bs.drop curIdx) pok).2) =
              curIdx + (scanexpPure (bs.drop curIdx) pok).2 - pos := by omega
          rw [decfloatPostParse_consumed, hC, decfloatPostParse_with_consumed]
        refine AtomSep.Entails.trans ?_
          (wp_b155_floatscanPost (curIdx := curIdx + (scanexpPure (bs.drop curIdx) pok).2)
            (prec := prec) (pok := pok) (bits := bits) (emin := emin) (sign := sign)
            (lnz := lnz) (oldErrno := oldErrno)
            hPrecLe hBits hEmin hSign (by omega) hConsLt
            hlen hk hj hk2045 hlimb hcur hzero hLnz hjEq hkEq hLnzEq hEq hPhase2)
        refine AtomSep.Entails.trans ?_ (sepConj_elim_right (□ emp) _)
        sep_perm
    · have hAndNe : (c.zeroExtend 32 &&& 0xffffffdf#32) ≠ 0x45#32 :=
        fun h => hIsE ((lower_match_e c).mp h)
      prog_branch_true
      prog_steps_block
      prog_branch_false
      unfold shFileMem
      prog_steps_block
      rw [hLrp1, hNotGd]
      have hEq : floatscanPure muslF128Ops (bs.drop pos) prec pok =
          decfloatPostParse muslF128Ops arr k j dc64 (if gotrad then lrp else dc64)
            lnz bits emin sign (curIdx - 1 - pos) := by
        rw [hPureEq]; unfold decfloatAfterParse
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hIsE]
        rw [decfloatPostParse_consumed, hConsSub, decfloatPostParse_with_consumed]
      refine AtomSep.Entails.trans ?_
        (wp_b148_shunget (curIdx := curIdx) (prec := prec) (pok := pok)
          (bits := bits) (emin := emin) (sign := sign) (lnz := lnz) (oldErrno := oldErrno)
          (gotdig := true) hPrecLe hBits hEmin hSign (by omega) hCurLe
          hlen hk hj hk2045 hlimb hcur hzero hLnz hjEq hkEq hLnzEq (by simpa using hEq) hPhase2)
      unfold shFileMem; sep_perm

/-! ## 4. Base-`10^9` Digit Ingestion Loop (`B122..B124`, `B131`, `B133..B145`) -/

private theorem bv64_sext32_shl2_eq {k64 : BitVec 64} {k : Nat}
    (hk : k ≤ 2044) (hkEq : k64.truncate 32 = BitVec.ofNat 32 k) :
    ((k64.truncate 32).signExtend 64 <<< 2) = BitVec.ofNat 64 (4 * k) := by
  rw [hkEq]
  apply BitVec.eq_of_toNat_eq
  have hsext : ((BitVec.ofNat 32 k).signExtend 64).toNat = k := by
    rw [BitVec.signExtend_eq_setWidth_of_msb_false]
    · simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
    · rw [BitVec.msb_eq_decide, decide_eq_false_iff_not]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)]; omega
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, hsext, Nat.shiftLeft_eq]
  have h4 : k * 2 ^ 2 = 4 * k := by omega
  rw [h4]

private theorem decfloatParseDigits_step_dot (st : DecParseState) (b : BitVec 8)
    (rest : List (BitVec 8)) (hc : st.c = 0x2e#8) (hgr : st.gotrad = false) :
    decfloatParseDigits st (b :: rest) =
      decfloatParseDigits
        { st with lrp := st.dc, gotrad := true, c := b, consumed := st.consumed + 1 } rest := by
  rw [decfloatParseDigits]
  simp only [hc, hgr, Bool.false_eq_true, ↓reduceIte]

private theorem decfloatParseDigits_step_ge0 (st : DecParseState) (b : BitVec 8)
    (rest : List (BitVec 8)) (_hNotDot : st.c ≠ 0x2e#8) (_hDig : isDecimalDigitByte st.c = true)
    (hkGe : ¬ st.k < 2045) (hc0 : st.c = 0x30#8) :
    decfloatParseDigits st (b :: rest) =
      decfloatParseDigits
        { st with dc := st.dc + 1#64, c := b, consumed := st.consumed + 1 } rest := by
  rw [decfloatParseDigits]
  simp only [hkGe, hc0, ↓reduceIte]; rfl

private theorem decfloatParseDigits_step_geNz (st : DecParseState) (b : BitVec 8)
    (rest : List (BitVec 8)) (hNotDot : st.c ≠ 0x2e#8) (hDig : isDecimalDigitByte st.c = true)
    (hkGe : ¬ st.k < 2045) (hc0 : st.c ≠ 0x30#8) :
    decfloatParseDigits st (b :: rest) =
      decfloatParseDigits
        { st with arr := st.arr.set 2044 (st.arr.getD 2044 0#32 ||| 1#32),
                  dc := st.dc + 1#64, lnz := 18396#32, c := b, consumed := st.consumed + 1 } rest := by
  rw [decfloatParseDigits]
  simp only [hNotDot, hDig, hkGe, hc0, ↓reduceIte]

private theorem decfloatParseDigits_step_lt (st : DecParseState) (b : BitVec 8)
    (rest : List (BitVec 8)) (hNotDot : st.c ≠ 0x2e#8) (hDig : isDecimalDigitByte st.c = true)
    (hkLt : st.k < 2045) :
    decfloatParseDigits st (b :: rest) =
      decfloatParseDigits
        { st with
          arr := st.arr.set st.k
            (if st.j = 0 then (st.c - 0x30#8).zeroExtend 32
             else st.arr.getD st.k 0#32 * 10#32 + (st.c - 0x30#8).zeroExtend 32),
          k := if st.j + 1 = 9 then st.k + 1 else st.k,
          j := if st.j + 1 = 9 then 0 else st.j + 1,
          dc := st.dc + 1#64,
          lnz := if st.c = 0x30#8 then st.lnz else (st.dc + 1#64).truncate 32,
          gotdig := true, c := b, consumed := st.consumed + 1 } rest := by
  rw [decfloatParseDigits]
  by_cases h9 : st.j + 1 = 9
  · simp only [hNotDot, hDig, hkLt, h9, ↓reduceIte]
  · simp only [hNotDot, hDig, hkLt, h9, ↓reduceIte]

private theorem bv64_add72_add8176 (base : BitVec 64) :
    base + 8248#64 = (base + 72#64) + BitVec.ofNat 64 (4 * 2044) := by
  rw [BitVec.add_assoc]; rfl

private theorem decDigit_mul10_add {x : BitVec 32} {c : BitVec 8}
    (hd : isDecimalDigitByte c = true) :
    x * 10#32 + c.zeroExtend 32 - 0x30#32 = x * 10#32 + (c - 0x30#8).zeroExtend 32 := by
  rw [decDigit_sub_eq hd]; bv_omega

private theorem bv32_ofNat_add1_ne9 {j : Nat} (hj : j < 9) :
    (BitVec.ofNat 32 j + 1#32 == 9#32) = decide (j + 1 = 9) := by
  have h : BitVec.ofNat 32 j + 1#32 = BitVec.ofNat 32 (j + 1) := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : j < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 32)]
  rw [h]
  by_cases hj9 : j + 1 = 9
  · simp [hj9]
  · simp only [hj9, decide_false, beq_eq_false_iff_ne]
    intro heq
    have := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 32)] at this
    omega

private theorem decParseInv_step_digit_lt {st : DecParseState} {b : BitVec 8}
    (hInv : DecParseInv st) (hDig : isDecimalDigitByte st.c = true) (hkLt : st.k < 2045) :
    let d : BitVec 32 := (st.c - 0x30#8).zeroExtend 32
    let dc' := st.dc + 1#64
    let lnz' := if st.c = 0x30#8 then st.lnz else dc'.truncate 32
    let nv := if st.j = 0 then d else st.arr.getD st.k 0#32 * 10#32 + d
    let arr' := st.arr.set st.k nv
    let j' := st.j + 1
    let (k', j'') := if j' = 9 then (st.k + 1, 0) else (st.k, j')
    DecParseInv { st with arr := arr', k := k', j := j'', dc := dc', lnz := lnz',
                          gotdig := true, c := b, consumed := st.consumed + 1 } := by
  have hNotDot : st.c ≠ 0x2e#8 := by
    intro heq; rw [heq] at hDig; revert hDig; decide
  have hStep := decfloatParseDigits_inv [b] st hInv
  unfold decfloatParseDigits at hStep
  simp only [hNotDot, ↓reduceIte, hDig, hkLt] at hStep
  exact hStep

private theorem decParseInv_step_digit_ge {st : DecParseState} {b : BitVec 8}
    (hInv : DecParseInv st) (hDig : isDecimalDigitByte st.c = true) (hkGe : ¬ st.k < 2045) :
    let dc' := st.dc + 1#64
    let (arr', lnz') :=
      if st.c = 0x30#8 then (st.arr, st.lnz)
      else (st.arr.set 2044 (st.arr.getD 2044 0#32 ||| 1#32), 18396#32)
    DecParseInv { st with arr := arr', dc := dc', lnz := lnz',
                          c := b, consumed := st.consumed + 1 } := by
  have hNotDot : st.c ≠ 0x2e#8 := by
    intro heq; rw [heq] at hDig; revert hDig; decide
  have hStep := decfloatParseDigits_inv [b] st hInv
  unfold decfloatParseDigits at hStep
  simp only [hNotDot, ↓reduceIte, hDig, hkGe] at hStep
  exact hStep

/-- `B134..B145`, `B133`: base-`10^9` digit and decimal-point ingestion loop, proved by induction on
    remaining unread bytes `rem = bs.length - curIdx` matching `decfloatParseDigits`. -/
private theorem wp_b134_digitsLoop {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {pos cIdx : Nat} {shcnt : BitVec 64}
    {oldErrno prec pok bits emin sign : BitVec 32} {dq : Dfrac}
    (hValid : ShStringValid bufPtr bs pos)
    (hPrecLe : prec.toNat ≤ 2)
    (hBits : bits = floatscanBits prec.toNat)
    (hEmin : emin = floatscanEmin prec.toNat)
    (hSign : sign = 1#32 ∨ sign = -1#32)
    (hPosLe : pos ≤ cIdx)
    (hPhase2 : Phase2Handoff onExit symAddr fPtr bufPtr tp bs ab pos shcnt oldErrno prec pok dq) :
    ∀ (rem curIdx : Nat) (arr : List (BitVec 32)) (k j : Nat)
      (j64 lnz64 lrp dc64 gotdig64 k64 gotrad64 : BitVec 64)
      (lnz : BitVec 32) (gotdig gotrad : Bool) (c : BitVec 8),
      bs.length - curIdx = rem →
      cIdx + 1 ≤ curIdx → curIdx < bs.length →
      (c = 0x2e#8 ∨ isDecimalDigitByte c = true) →
      let st : DecParseState :=
        { arr := arr, k := k, j := j, dc := dc64, lrp := lrp, lnz := lnz,
          gotdig := gotdig, gotrad := gotrad, c := c, consumed := curIdx - cIdx }
      DecParseInv st →
      j64.truncate 32 = BitVec.ofNat 32 j →
      k64.truncate 32 = BitVec.ofNat 32 k →
      lnz64.truncate 32 = lnz →
      ((gotdig64.truncate 32 ≠ 0#32) ↔ gotdig = true) →
      ((gotrad64.truncate 32 ≠ 0#32) ↔ gotrad = true) →
      floatscanPure muslF128Ops (bs.drop pos) prec pok =
        (let stEnd := decfloatParseDigits st (bs.drop curIdx)
         let dr := decfloatAfterParse muslF128Ops stEnd (bs.drop (cIdx + 1)) bits emin sign pok
         { dr with consumed := (cIdx - pos) + dr.consumed }) →
      let precNe0 : BitVec 32 := if prec = 0#32 then 0#32 else 1#32
      let d64 : BitVec 64 := (c.zeroExtend 32 - 0x30#32).zeroExtend 64
      let isDot64 : BitVec 64 := if c = 0x2e#8 then 1#64 else 0#64
      (⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
       decfloatWorkStack (ab 0) precNe0 bits emin sign f128Zero arr ∗
       floatscanRodataMem symAddr ∗
       tpidrOwn .discarded tp ∗
       ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
       shFileMem fPtr (bufPtr + BitVec.ofNat 64 curIdx) 0xffffffffffffffff#64
         bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
       ptsTo bufPtr dq bs) ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
          (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗
            floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets))
          134 [.int .w64 (c.zeroExtend 64), .int .w64 fPtr, .int .w64 (pok.zeroExtend 64),
               .int .w64 j64, .int .w64 lnz64, .int .w64 lrp, .int .w64 d64,
               .int .w64 dc64, .int .w64 gotdig64, .int .w64 (ab 0 + 72#64),
               .int .w64 k64, .int .w64 gotrad64, .int .w64 isDot64]
          (fun rets => |==> floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets) (some dq) := by
  intro rem
  induction rem with
  | zero => intro curIdx _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrem _ hlt; omega
  | succ rem ih =>
    intro curIdx arr k j j64 lnz64 lrp dc64 gotdig64 k64 gotrad64 lnz gotdig gotrad c
      hrem hCurGe hCurLt hcValid st hInv hjEq hkEq hLnzEq hGdEq hGrEq hPureEq
    have hlenArr : arr.length = 2048 := hInv.1
    have hkLe : k ≤ 2045 := hInv.2.1
    have hjLt : j < 9 := hInv.2.2.1
    let precNe0 : BitVec 32 := if prec = 0#32 then 0#32 else 1#32
    -- Shared `B143` tail: reads next byte `c' = bs[curIdx]`, advances `rpos`, and dispatches
    -- `'.'` → `B145 → B134`, digit → `B133 → B134`, or non-digit → `B133 → B125`.
    have hB143 : ∀ (arr' : List (BitVec 32)) (k' j' : Nat)
        (j64' lnz64' lrp' dc64' gotdig64' k64' gotrad64' : BitVec 64)
        (lnz' : BitVec 32) (gotdig' gotrad' : Bool),
        let c' := bs[curIdx]
        let st' : DecParseState :=
          { arr := arr', k := k', j := j', dc := dc64', lrp := lrp', lnz := lnz',
            gotdig := gotdig', gotrad := gotrad', c := c', consumed := curIdx + 1 - cIdx }
        DecParseInv st' →
        j64'.truncate 32 = BitVec.ofNat 32 j' →
        k64'.truncate 32 = BitVec.ofNat 32 k' →
        lnz64'.truncate 32 = lnz' →
        ((gotdig64'.truncate 32 ≠ 0#32) ↔ gotdig' = true) →
        ((gotrad64'.truncate 32 ≠ 0#32) ↔ gotrad' = true) →
        floatscanPure muslF128Ops (bs.drop pos) prec pok =
          (let stEnd := decfloatParseDigits st' (bs.drop (curIdx + 1))
           let dr := decfloatAfterParse muslF128Ops stEnd (bs.drop (cIdx + 1)) bits emin sign pok
           { dr with consumed := (cIdx - pos) + dr.consumed }) →
        (⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
         decfloatWorkStack (ab 0) precNe0 bits emin sign f128Zero arr' ∗
         floatscanRodataMem symAddr ∗
         tpidrOwn .discarded tp ∗
         ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
         shFileMem fPtr (bufPtr + BitVec.ofNat 64 curIdx) 0xffffffffffffffff#64
           bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
         ptsTo bufPtr dq bs) ⊢
          FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
            (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗
              floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets))
            143 [.int .w64 fPtr, .int .w64 (pok.zeroExtend 64), .int .w64 j64',
                 .int .w64 lnz64', .int .w64 lrp', .int .w64 dc64', .int .w64 gotdig64',
                 .int .w64 (ab 0 + 72#64), .int .w64 k64', .int .w64 gotrad64']
            (fun rets => |==> floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets) (some dq) := by
      intro arr' k' j' j64' lnz64' lrp' dc64' gotdig64' k64' gotrad64' lnz' gotdig' gotrad'
        c' st' hInv' hjEq' hkEq' hLnzEq' hGdEq' hGrEq' hPure'
      dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
      unfold shFileMem
      prog_enter
      prog_steps_block
      have hNe : bufPtr + BitVec.ofNat 64 curIdx ≠ 0xffffffffffffffff#64 :=
        hValid.addr_ne_neg1 (by omega)
      prog_branch_false
      prog_steps_block
      rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one]
      have hNextNe0 : c' ≠ 0#8 → curIdx + 1 < bs.length := fun hne =>
        shString_next_lt hValid.1 hCurLt hne
      by_cases hcDot : c' = 0x2e#8
      · have hNeDotFalse : c'.zeroExtend 32 = 0x2e#32 := by rw [hcDot]; decide
        prog_branch_false
        prog_steps_block
        have hFlag1 : ((if (c'.zeroExtend 32 != 0x2e#32) then 0#32 else 1#32).zeroExtend 64) =
            (if c' = 0x2e#8 then 1#64 else 0#64) := by simp [hcDot]
        rw [hFlag1]
        have hCur1Lt : curIdx + 1 < bs.length := hNextNe0 (by rw [hcDot]; decide)
        refine AtomSep.Entails.trans ?_
          (ih (curIdx + 1) arr' k' j' j64' lnz64' lrp' dc64' gotdig64' k64' gotrad64'
            lnz' gotdig' gotrad' c' (by omega) (by omega) hCur1Lt (Or.inl hcDot)
            hInv' hjEq' hkEq' hLnzEq' hGdEq' hGrEq' hPure')
        unfold shFileMem; sep_perm
      · have hNeDotTrue : c'.zeroExtend 32 ≠ 0x2e#32 := by
          intro h; apply hcDot
          have := congrArg (BitVec.truncate 8) h
          simpa using this
        prog_branch_true
        prog_steps_block
        by_cases hDig : isDecimalDigitByte c' = true
        · have hLtNat : (c'.zeroExtend 32 - 0x30#32).toNat < (10#32 : BitVec 32).toNat :=
            BitVec.lt_def.mp ((isDecimalDigitByte_lt10 c').mp hDig)
          have hNotGe : ¬ ((10#32 : BitVec 32).toNat ≤ (c'.zeroExtend 32 - 0x30#32).toNat) := by omega
          have hGeFalse : BitVec.ule 10#32 (c'.zeroExtend 32 - 0x30#32) = false := by
            rw [Bool.eq_false_iff, ne_eq, BitVec.ule_iff_toNat_le]; exact hNotGe
          prog_branch_false
          have hFlag0 : ((if (c'.zeroExtend 32 != 0x2e#32) then 0#32 else 1#32).zeroExtend 64) =
              (if c' = 0x2e#8 then 1#64 else 0#64) := by simp [hcDot, hNeDotTrue]
          rw [hFlag0]
          have hCur1Lt : curIdx + 1 < bs.length := hNextNe0 (by
            intro h0; rw [h0] at hDig; rw [isDecimalDigitByte_zero] at hDig; cases hDig)
          refine AtomSep.Entails.trans ?_
            (ih (curIdx + 1) arr' k' j' j64' lnz64' lrp' dc64' gotdig64' k64' gotrad64'
              lnz' gotdig' gotrad' c' (by omega) (by omega) hCur1Lt (Or.inr hDig)
              hInv' hjEq' hkEq' hLnzEq' hGdEq' hGrEq' hPure')
          unfold shFileMem; sep_perm
        · have hGeNat : (10#32 : BitVec 32).toNat ≤ (c'.zeroExtend 32 - 0x30#32).toNat := by
            by_cases h : (c'.zeroExtend 32 - 0x30#32).toNat < (10#32 : BitVec 32).toNat
            · exact (hDig ((isDecimalDigitByte_lt10 c').mpr (BitVec.lt_def.mpr h))).elim
            · omega
          have hGeTrue : BitVec.ule 10#32 (c'.zeroExtend 32 - 0x30#32) = true :=
            BitVec.ule_iff_toNat_le.mpr hGeNat
          prog_branch_true
          have hStop : decfloatParseDigits st' (bs.drop (curIdx + 1)) = st' := by
            cases hdrop : bs.drop (curIdx + 1) with
            | nil => rfl
            | cons b' rest' =>
              unfold decfloatParseDigits
              simp only [st', hcDot, ↓reduceIte, Bool.eq_false_iff.mpr hDig, Bool.false_eq_true]
          rw [hStop] at hPure'
          refine AtomSep.Entails.trans ?_
            (wp_b125_afterDigits (pos := pos) (cIdx := cIdx) (curIdx := curIdx + 1)
              (prec := prec) (pok := pok) (bits := bits) (emin := emin) (sign := sign)
              (lnz := lnz') (oldErrno := oldErrno) (c := c') (arr := arr')
              (gotdig := gotdig') (gotrad := gotrad')
              hValid hPrecLe hBits hEmin hSign hPosLe (by omega) (by omega) hNextNe0
              hInv'.1 hInv'.2.1 hInv'.2.2.1 hInv'.2.2.2.1
              hInv'.2.2.2.2.1 hInv'.2.2.2.2.2.1 hInv'.2.2.2.2.2.2.1 hInv'.2.2.2.2.2.2.2.2
              hjEq' hkEq' hLnzEq' hGdEq' hGrEq' hPure' hPhase2)
          unfold shFileMem; sep_perm
    have hDropCur : bs.drop curIdx = bs[curIdx] :: bs.drop (curIdx + 1) :=
      List.drop_eq_getElem_cons hCurLt
    dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
    prog_enter
    prog_steps_block
    by_cases hcDot : c = 0x2e#8
    · simp only [hcDot, ↓reduceIte]
      prog_branch_false
      prog_steps_block
      cases gotrad with
      | true =>
        have hGrNe : gotrad64.truncate 32 ≠ 0#32 := hGrEq.mpr rfl
        prog_branch_true
        have hStop : decfloatParseDigits st (bs.drop curIdx) = st := by
          rw [hDropCur]; unfold decfloatParseDigits; simp [st, hcDot]
        rw [hStop] at hPureEq
        have hConsSub : cIdx - pos + (curIdx - cIdx - 1) = curIdx - 1 - pos := by omega
        have hEq150 : floatscanPure muslF128Ops (bs.drop pos) prec pok =
            if !gotdig then
              { retVal := f128Zero, consumed := curIdx - 1 - pos,
                errnoOpt := some 22#32, didResetShlim := true }
            else
              decfloatPostParse muslF128Ops arr k j dc64 lrp lnz bits emin sign (curIdx - 1 - pos) := by
          rw [hPureEq]; unfold decfloatAfterParse
          cases gotdig with
          | false => simp [st, hConsSub]
          | true =>
            have hDotNotE : (0x2e#8 ||| 0x20#8 : BitVec 8) ≠ 0x65#8 := by decide
            simp only [st, hcDot, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hDotNotE]
            rw [decfloatPostParse_consumed, hConsSub, decfloatPostParse_with_consumed]
        refine AtomSep.Entails.trans (by sep_perm)
          (wp_b150_secondDot (curIdx := curIdx) (prec := prec) (pok := pok)
            (bits := bits) (emin := emin) (sign := sign) (lnz := lnz) (oldErrno := oldErrno)
            (gotdig := gotdig) hPrecLe hBits hEmin hSign (by omega) (by omega)
            hInv.1 hInv.2.1 hInv.2.2.1 hInv.2.2.2.1
            hInv.2.2.2.2.1 hInv.2.2.2.2.2.1 hInv.2.2.2.2.2.2.1 hInv.2.2.2.2.2.2.2.2
            hjEq hkEq hLnzEq hGdEq hEq150 hPhase2)
      | false =>
        have hGr0 : gotrad64.truncate 32 = 0#32 := by
          by_cases h : gotrad64.truncate 32 = 0#32
          · exact h
          · exact (Bool.false_ne_true (hGrEq.mp h)).elim
        prog_branch_false
        prog_steps_block
        let stDot : DecParseState :=
          { arr := arr, k := k, j := j, dc := dc64, lrp := dc64, lnz := lnz,
            gotdig := gotdig, gotrad := true, c := bs[curIdx], consumed := curIdx + 1 - cIdx }
        have hPureNext : floatscanPure muslF128Ops (bs.drop pos) prec pok =
            (let stEnd := decfloatParseDigits stDot (bs.drop (curIdx + 1))
             let dr := decfloatAfterParse muslF128Ops stEnd (bs.drop (cIdx + 1)) bits emin sign pok
             { dr with consumed := (cIdx - pos) + dr.consumed }) := by
          have hC1 : curIdx - cIdx + 1 = curIdx + 1 - cIdx := by omega
          have hStep := decfloatParseDigits_step_dot st bs[curIdx] (bs.drop (curIdx + 1)) hcDot rfl
          have hStEq :
              { st with lrp := st.dc, gotrad := true, c := bs[curIdx], consumed := st.consumed + 1 } =
              stDot := by
            simp only [st, stDot, hC1]
          rw [hPureEq, hDropCur, hStep, hStEq]
        have hInv' : DecParseInv stDot := hInv
        refine AtomSep.Entails.trans (by sep_perm)
          (hB143 arr k j j64 lnz64 dc64 dc64 gotdig64 k64 1#64 lnz gotdig true
            hInv' hjEq hkEq hLnzEq hGdEq (by simp) hPureNext)
    · have hDig : isDecimalDigitByte c = true := hcValid.resolve_left hcDot
      simp only [hcDot, ↓reduceIte]
      prog_branch_true
      prog_steps_block
      have hkSltIff : BitVec.slt 0x7fc#32 (k64.truncate 32) = true ↔ k = 2045 := by
        rw [hkEq, BitVec.slt_iff_toInt_lt]
        have h7fc : (0x7fc#32 : BitVec 32).toInt = 2044 := by decide
        have hkInt : (BitVec.ofNat 32 k).toInt = (k : Int) := by
          rw [BitVec.toInt_eq_toNat_of_lt (by simp [Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)]; omega)]
          simp [Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)]
        rw [h7fc, hkInt]; omega
      by_cases hk2045 : k = 2045
      · have hSltT : BitVec.slt 0x7fc#32 (k64.truncate 32) = true := hkSltIff.mpr hk2045
        prog_branch_true
        prog_steps_block
        rw [trunc32_zext64_bv8]
        by_cases hc0 : c = 0x30#8
        · have hc0_32 : c.zeroExtend 32 = 0x30#32 := by rw [hc0]; decide
          prog_branch_true
          have hInv' := decParseInv_step_digit_ge (b := bs[curIdx]) hInv hDig (by dsimp only [st]; omega)
          simp only [st, hc0, ↓reduceIte] at hInv'
          have hC1 : curIdx - cIdx + 1 = curIdx + 1 - cIdx := by omega
          let stNext : DecParseState :=
            { arr := arr, k := k, j := j, dc := dc64 + 1#64, lrp := lrp, lnz := lnz,
              gotdig := gotdig, gotrad := gotrad, c := bs[curIdx], consumed := curIdx + 1 - cIdx }
          have hInv'' : DecParseInv stNext := by simpa [stNext, hC1] using hInv'
          have hPureNext : floatscanPure muslF128Ops (bs.drop pos) prec pok =
              (let stEnd := decfloatParseDigits stNext (bs.drop (curIdx + 1))
               let dr := decfloatAfterParse muslF128Ops stEnd (bs.drop (cIdx + 1)) bits emin sign pok
               { dr with consumed := (cIdx - pos) + dr.consumed }) := by
            have hStep := decfloatParseDigits_step_ge0 st bs[curIdx] (bs.drop (curIdx + 1))
              hcDot hDig (by dsimp only [st]; omega) hc0
            have hStEq :
                { st with dc := st.dc + 1#64, c := bs[curIdx], consumed := st.consumed + 1 } =
                stNext := by
              simp only [st, stNext, hC1]
            rw [hPureEq, hDropCur, hStep, hStEq]
          refine AtomSep.Entails.trans (by sep_perm)
            (hB143 arr k j j64 lnz64 lrp (dc64 + 1#64) gotdig64 k64 gotrad64 lnz gotdig gotrad
              hInv'' hjEq hkEq hLnzEq hGdEq hGrEq hPureNext)
        · have hc0_32 : c.zeroExtend 32 ≠ 0x30#32 := by
            intro h; apply hc0; have := congrArg (BitVec.truncate 8) h; simpa using this
          prog_branch_false
          unfold decfloatWorkStack
          have hfoc2044 := ptsToWords32_focus_rw (base := ab 0 + 72#64) (addr := ab 0 + 8248#64)
            (arr := arr) (i := 2044) (by omega) (by omega)
            (bv64_add72_add8176 (ab 0))
          refine AtomSep.Entails.trans (by sep_perm : _ ⊢ ptsToWords32 (ab 0 + 72#64) arr ∗ _) ?_
          refine AtomSep.Entails.trans (sepConj_mono hfoc2044 (Entails.refl _)) ?_
          prog_steps_block
          rw [ptsTo_encodeLE_w32_eq]
          have hGet2044 : arr[2044]'(by omega) = arr.getD 2044 0#32 := by
            simp [List.getD, List.getElem?_eq_getElem (by omega : 2044 < arr.length)]
          let arr' := arr.set 2044 (arr.getD 2044 0#32 ||| 1#32)
          have hRejoin : (ptsToU32 (ab 0 + 8248#64) .full (arr[2044]'(by omega) ||| 1#32) ∗
              (∀ₛ v : BitVec 32, ptsToU32 (ab 0 + 8248#64) .full v -∗
                ptsToWords32 (ab 0 + 72#64) (arr.set 2044 v))) ⊢
              ptsToWords32 (ab 0 + 72#64) arr' := by
            dsimp only [arr']; rw [← hGet2044]
            exact ptsToWords32_rejoin_rw _
          have hInv' := decParseInv_step_digit_ge (b := bs[curIdx]) hInv hDig (by dsimp only [st]; omega)
          simp only [st, hc0, ↓reduceIte] at hInv'
          have hC1 : curIdx - cIdx + 1 = curIdx + 1 - cIdx := by omega
          let stNext : DecParseState :=
            { arr := arr', k := k, j := j, dc := dc64 + 1#64, lrp := lrp, lnz := 18396#32,
              gotdig := gotdig, gotrad := gotrad, c := bs[curIdx], consumed := curIdx + 1 - cIdx }
          have hInv'' : DecParseInv stNext := by simpa [stNext, arr', hC1] using hInv'
          have hPureNext : floatscanPure muslF128Ops (bs.drop pos) prec pok =
              (let stEnd := decfloatParseDigits stNext (bs.drop (curIdx + 1))
               let dr := decfloatAfterParse muslF128Ops stEnd (bs.drop (cIdx + 1)) bits emin sign pok
               { dr with consumed := (cIdx - pos) + dr.consumed }) := by
            have hStep := decfloatParseDigits_step_geNz st bs[curIdx] (bs.drop (curIdx + 1))
              hcDot hDig (by dsimp only [st]; omega) hc0
            have hStEq :
                { st with arr := st.arr.set 2044 (st.arr.getD 2044 0#32 ||| 1#32), dc := st.dc + 1#64, lnz := 18396#32, c := bs[curIdx], consumed := st.consumed + 1 } =
                stNext := by
              simp only [st, stNext, arr', hC1]
            rw [hPureEq, hDropCur, hStep, hStEq]
          let Fb142 : SepProp :=
            ⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
            ptsToU32 (ab 0) .full ((0#32 - emin) - bits) ∗
            ptsToU32 (ab 0 + 4#64) .full precNe0 ∗
            ptsToU32 (ab 0 + 8#64) .full emin ∗
            ptsToU32 (ab 0 + 12#64) .full bits ∗
            ptsToU32 (ab 0 + 16#64) .full (0#32 - emin) ∗
            ptsToUninit (ab 0 + 20#64) 12 ∗
            ptsToU32 (ab 0 + 32#64) .full sign ∗
            ptsToUninit (ab 0 + 36#64) 12 ∗
            ptsToU128 (ab 0 + 48#64) .full f128Zero ∗
            ptsToUninit (ab 0 + 64#64) 4 ∗
            ptsToUninit (ab 0 + 68#64) 4 ∗
            ptsToUninit (ab 0 + 8264#64) 8 ∗
            floatscanRodataMem symAddr ∗
            tpidrOwn .discarded tp ∗
            ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
            shFileMem fPtr (bufPtr + BitVec.ofNat 64 curIdx) 0xffffffffffffffff#64
              bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
            ptsTo bufPtr dq bs
          refine AtomSep.Entails.trans ?_
            (AtomSep.Entails.trans (sepConj_mono hRejoin (Entails.refl Fb142))
              (AtomSep.Entails.trans (by dsimp only [Fb142]; unfold decfloatWorkStack; sep_perm)
                (hB143 arr' k j j64 0x47dc#64 lrp (dc64 + 1#64) gotdig64 k64 gotrad64 18396#32
                  gotdig gotrad hInv'' hjEq hkEq (by decide) hGdEq hGrEq hPureNext)))
          dsimp only [Fb142]; sep_perm
      · have hkLt : k < 2045 := by omega
        have hSltF : BitVec.slt 0x7fc#32 (k64.truncate 32) = false :=
          Bool.eq_false_iff.mpr (fun h => hk2045 (hkSltIff.mp h))
        prog_branch_false
        prog_steps_block
        rw [trunc32_zext64_bv8, hLnzEq]
        let lnz' : BitVec 32 := if c = 0x30#8 then lnz else (dc64 + 1#64).truncate 32
        have hLnzSel : (if (c.zeroExtend 32 == 0x30#32) then lnz else (dc64 + 1#64).truncate 32) = lnz' := by
          by_cases hc0 : c = 0x30#8
          · simp [lnz', hc0]
          · have hne : c.zeroExtend 32 ≠ 0x30#32 := by
              intro h; apply hc0; have := congrArg (BitVec.truncate 8) h; simpa using this
            simp [lnz', hc0, hne]
        rw [hLnzSel]
        let d : BitVec 32 := (c - 0x30#8).zeroExtend 32
        let nv : BitVec 32 := if j = 0 then d else arr.getD k 0#32 * 10#32 + d
        let arr' := arr.set k nv
        let k' : Nat := if j + 1 = 9 then k + 1 else k
        let j' : Nat := if j + 1 = 9 then 0 else j + 1
        have hAddrK : (ab 0 + 72#64) + ((k64.truncate 32).signExtend 64 <<< 2) =
            (ab 0 + 72#64) + BitVec.ofNat 64 (4 * k) := by
          rw [bv64_sext32_shl2_eq (by omega) hkEq]
        have hB140 : ∀ (val64 : BitVec 64),
            val64.truncate 32 = nv →
            (⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
             decfloatWorkStack (ab 0) precNe0 bits emin sign f128Zero arr ∗
             floatscanRodataMem symAddr ∗
             tpidrOwn .discarded tp ∗
             ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
             shFileMem fPtr (bufPtr + BitVec.ofNat 64 curIdx) 0xffffffffffffffff#64
               bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
             ptsTo bufPtr dq bs) ⊢
              FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
                (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗
                  floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets))
                140 [.int .w64 fPtr, .int .w64 (pok.zeroExtend 64), .int .w64 j64,
                     .int .w64 (lnz'.zeroExtend 64), .int .w64 lrp, .int .w64 val64,
                     .int .w64 (dc64 + 1#64), .int .w64 (ab 0 + 72#64),
                     .int .w64 k64, .int .w64 gotrad64]
                (fun rets => |==> floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets) (some dq) := by
          intro val64 hValEq
          dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
          unfold decfloatWorkStack
          have hfocK := ptsToWords32_focus_rw (base := ab 0 + 72#64)
            (addr := (ab 0 + 72#64) + BitVec.ofNat 64 (4 * k))
            (arr := arr) (i := k) (by omega) (by omega) rfl
          refine AtomSep.Entails.trans (by sep_perm : _ ⊢ ptsToWords32 (ab 0 + 72#64) arr ∗ _) ?_
          refine AtomSep.Entails.trans (sepConj_mono hfocK (Entails.refl _)) ?_
          prog_enter
          prog_steps_block
          rw [show ptsTo ((ab 0 + 72#64) + BitVec.ofNat 64 (4 * k)) .full
                (leBytes32 (val64.truncate 32)) =
              ptsToU32 ((ab 0 + 72#64) + BitVec.ofNat 64 (4 * k)) .full (val64.truncate 32) from rfl,
              hValEq]
          have hRejoin : (ptsToU32 ((ab 0 + 72#64) + BitVec.ofNat 64 (4 * k)) .full nv ∗
              (∀ₛ v : BitVec 32, ptsToU32 ((ab 0 + 72#64) + BitVec.ofNat 64 (4 * k)) .full v -∗
                ptsToWords32 (ab 0 + 72#64) (arr.set k v))) ⊢
              ptsToWords32 (ab 0 + 72#64) arr' := ptsToWords32_rejoin_rw nv
          have hj9Eq : (j64.truncate 32 + 1#32 == 9#32) = decide (j + 1 = 9) := by
            rw [hjEq]; exact bv32_ofNat_add1_ne9 hInv.2.2.1
          have hj9Ne : (j64.truncate 32 + 1#32 != 9#32) = !decide (j + 1 = 9) := by
            simp [bne, hj9Eq]
          have hk'Eq : ((if (j64.truncate 32 + 1#32 != 9#32) then k64.truncate 32
              else k64.truncate 32 + 1#32).zeroExtend 64).truncate 32 = BitVec.ofNat 32 k' := by
            rw [bv32_trunc_zext64, hj9Ne, hkEq]
            by_cases h9 : j + 1 = 9
            · simp only [h9, k', decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : k < 2 ^ 32),
                Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 32)]
            · simp [h9, k']
          have hj'Eq : ((if (j64.truncate 32 + 1#32 == 9#32) then 0#32
              else j64.truncate 32 + 1#32).zeroExtend 64).truncate 32 = BitVec.ofNat 32 j' := by
            rw [bv32_trunc_zext64, hj9Eq, hjEq]
            by_cases h9 : j + 1 = 9
            · simp [h9, j']
            · simp only [h9, j', decide_false, Bool.false_eq_true, ↓reduceIte]
              apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : j < 2 ^ 32),
                Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 32)]
          have hInv' := decParseInv_step_digit_lt (b := bs[curIdx]) hInv hDig hkLt
          have hC1 : curIdx - cIdx + 1 = curIdx + 1 - cIdx := by omega
          let stNext : DecParseState :=
            { arr := arr', k := k', j := j', dc := dc64 + 1#64, lrp := lrp, lnz := lnz',
              gotdig := true, gotrad := gotrad, c := bs[curIdx], consumed := curIdx + 1 - cIdx }
          have hInv'' : DecParseInv stNext := by
            by_cases h9 : j + 1 = 9
            · simpa [st, stNext, arr', k', j', nv, d, lnz', h9, hC1] using hInv'
            · simpa [st, stNext, arr', k', j', nv, d, lnz', h9, hC1] using hInv'
          have hPureNext : floatscanPure muslF128Ops (bs.drop pos) prec pok =
              (let stEnd := decfloatParseDigits stNext (bs.drop (curIdx + 1))
               let dr := decfloatAfterParse muslF128Ops stEnd (bs.drop (cIdx + 1)) bits emin sign pok
               { dr with consumed := (cIdx - pos) + dr.consumed }) := by
            have hStep := decfloatParseDigits_step_lt st bs[curIdx] (bs.drop (curIdx + 1)) hcDot hDig hkLt
            have hStEq :
                ({ st with
                   arr := st.arr.set st.k
                     (if st.j = 0 then (st.c - 0x30#8).zeroExtend 32
                      else st.arr.getD st.k 0#32 * 10#32 + (st.c - 0x30#8).zeroExtend 32),
                   k := if st.j + 1 = 9 then st.k + 1 else st.k,
                   j := if st.j + 1 = 9 then 0 else st.j + 1,
                   dc := st.dc + 1#64,
                   lnz := if st.c = 0x30#8 then st.lnz else (st.dc + 1#64).truncate 32,
                   gotdig := true, c := bs[curIdx], consumed := st.consumed + 1 } : DecParseState) =
                stNext := by
              simp only [st, stNext, arr', k', j', nv, d, lnz', hC1]
            rw [hPureEq, hDropCur, hStep, hStEq]
          let Fb140 : SepProp :=
            ⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
            ptsToU32 (ab 0) .full ((0#32 - emin) - bits) ∗
            ptsToU32 (ab 0 + 4#64) .full precNe0 ∗
            ptsToU32 (ab 0 + 8#64) .full emin ∗
            ptsToU32 (ab 0 + 12#64) .full bits ∗
            ptsToU32 (ab 0 + 16#64) .full (0#32 - emin) ∗
            ptsToUninit (ab 0 + 20#64) 12 ∗
            ptsToU32 (ab 0 + 32#64) .full sign ∗
            ptsToUninit (ab 0 + 36#64) 12 ∗
            ptsToU128 (ab 0 + 48#64) .full f128Zero ∗
            ptsToUninit (ab 0 + 64#64) 4 ∗
            ptsToUninit (ab 0 + 68#64) 4 ∗
            ptsToUninit (ab 0 + 8264#64) 8 ∗
            floatscanRodataMem symAddr ∗
            tpidrOwn .discarded tp ∗
            ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
            shFileMem fPtr (bufPtr + BitVec.ofNat 64 curIdx) 0xffffffffffffffff#64
              bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
            ptsTo bufPtr dq bs
          refine AtomSep.Entails.trans ?_
            (AtomSep.Entails.trans (sepConj_mono hRejoin (Entails.refl Fb140))
              (AtomSep.Entails.trans (by dsimp only [Fb140]; unfold decfloatWorkStack; sep_perm)
                (hB143 arr' k' j' _ (lnz'.zeroExtend 64) lrp (dc64 + 1#64) 1#64 _ gotrad64
                  lnz' true gotrad hInv'' hj'Eq hk'Eq (bv32_trunc_zext64 lnz') (by simp) hGrEq hPureNext)))
          dsimp only [Fb140]; sep_perm
        by_cases hj0 : j = 0
        · have hjEq0 : j64.truncate 32 = 0#32 := by rw [hjEq, hj0]
          prog_branch_true
          refine AtomSep.Entails.trans (by sep_perm) (hB140 _ ?_)
          rw [bv32_trunc_zext64]
          simp only [nv, hj0, ↓reduceIte, d, decDigit_sub_eq hDig]
        · have hjNe0 : j64.truncate 32 ≠ 0#32 := by
            rw [hjEq]; intro h
            have := congrArg BitVec.toNat h
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 32)] at this
            omega
          prog_branch_false
          unfold decfloatWorkStack
          have hfocK := ptsToWords32_focus_ro (base := ab 0 + 72#64)
            (addr := (ab 0 + 72#64) + BitVec.ofNat 64 (4 * k))
            (arr := arr) (i := k) (by omega) (by omega) rfl
          refine AtomSep.Entails.trans (by sep_perm : _ ⊢ ptsToWords32 (ab 0 + 72#64) arr ∗ _) ?_
          refine AtomSep.Entails.trans (sepConj_mono hfocK (Entails.refl _)) ?_
          prog_steps_block
          have hGetK : arr[k]'(by omega) = arr.getD k 0#32 := by
            simp [List.getD, List.getElem?_eq_getElem (by omega : k < arr.length)]
          let Fb139 : SepProp :=
            ⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
            ptsToU32 (ab 0) .full ((0#32 - emin) - bits) ∗
            ptsToU32 (ab 0 + 4#64) .full precNe0 ∗
            ptsToU32 (ab 0 + 8#64) .full emin ∗
            ptsToU32 (ab 0 + 12#64) .full bits ∗
            ptsToU32 (ab 0 + 16#64) .full (0#32 - emin) ∗
            ptsToUninit (ab 0 + 20#64) 12 ∗
            ptsToU32 (ab 0 + 32#64) .full sign ∗
            ptsToUninit (ab 0 + 36#64) 12 ∗
            ptsToU128 (ab 0 + 48#64) .full f128Zero ∗
            ptsToUninit (ab 0 + 64#64) 4 ∗
            ptsToUninit (ab 0 + 68#64) 4 ∗
            ptsToUninit (ab 0 + 8264#64) 8 ∗
            floatscanRodataMem symAddr ∗
            tpidrOwn .discarded tp ∗
            ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
            shFileMem fPtr (bufPtr + BitVec.ofNat 64 curIdx) 0xffffffffffffffff#64
              bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
            ptsTo bufPtr dq bs
          refine AtomSep.Entails.trans ?_
            (AtomSep.Entails.trans
              (sepConj_mono
                (ptsToWords32_rejoin_ro
                  (P := ptsToU32 ((ab 0 + 72#64) + BitVec.ofNat 64 (4 * k)) .full (arr[k]'(by omega)))
                  (Q := ptsToWords32 (ab 0 + 72#64) arr))
                (Entails.refl Fb139))
              (AtomSep.Entails.trans (by dsimp only [Fb139]; unfold decfloatWorkStack; sep_perm)
                (hB140 _ ?_)))
          · dsimp only [Fb139]; sep_perm
          · rw [bv32_trunc_zext64, hGetK]
            have hD := decDigit_sub_eq hDig
            simp only [nv, hj0, ↓reduceIte, d, hD]
            bv_omega

/-- `B122..B124`, `B131`: store `(bits, -emin)` to `[ab 0 + 12]` (`w64`), `f128Zero` to
    `[ab 0 + 48]`, `x[0] := 0`, and dispatch `'.'` / digit to `B131 → B134` or non-digit to
    `B124 → B125`, using `decfloatParseDigits_arrEq` + `decfloatAfterParse_congr` to equate the
    hardware array `arr0.set 0 0#32` with the pure zero-initialized `List.replicate 2048 0#32`. -/
private theorem wp_b122_decEntry {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {pos cIdx curIdx : Nat} {shcnt : BitVec 64}
    {oldErrno prec pok bits emin sign : BitVec 32} {dq : Dfrac}
    {c : BitVec 8} {lrp gotdig64 gotrad64 : BitVec 64}
    {gotdig gotrad : Bool} {bs48 : List (BitVec 8)} {arr0 : List (BitVec 32)}
    (hValid : ShStringValid bufPtr bs pos)
    (hPrecLe : prec.toNat ≤ 2)
    (hBits : bits = floatscanBits prec.toNat)
    (hEmin : emin = floatscanEmin prec.toNat)
    (hSign : sign = 1#32 ∨ sign = -1#32)
    (hPosLe : pos ≤ cIdx) (hCurGe : cIdx + 1 ≤ curIdx)
    (hCurLe : curIdx ≤ bs.length) (hCurLtNe0 : c ≠ 0#8 → curIdx < bs.length)
    (hbs48 : bs48.length = 16) (harr0 : arr0.length = 2048)
    (hGdEq : (gotdig64.truncate 32 ≠ 0#32) ↔ gotdig = true)
    (hGrEq : (gotrad64.truncate 32 ≠ 0#32) ↔ gotrad = true)
    (hPureEq : floatscanPure muslF128Ops (bs.drop pos) prec pok =
      let initSt : DecParseState :=
        { arr := List.replicate 2048 0#32, k := 0, j := 0, dc := 0#64, lrp := lrp,
          lnz := 0#32, gotdig := gotdig, gotrad := gotrad, c := c, consumed := curIdx - cIdx }
      let stEnd := decfloatParseDigits initSt (bs.drop curIdx)
      let dr := decfloatAfterParse muslF128Ops stEnd (bs.drop (cIdx + 1)) bits emin sign pok
      { dr with consumed := (cIdx - pos) + dr.consumed })
    (hPhase2 : Phase2Handoff onExit symAddr fPtr bufPtr tp bs ab pos shcnt oldErrno prec pok dq) :
    let precNe0 : BitVec 32 := if prec = 0#32 then 0#32 else 1#32
    (⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
     ptsToU32 (ab 0) .full ((0#32 - emin) - bits) ∗
     ptsToU32 (ab 0 + 4#64) .full precNe0 ∗
     ptsToU32 (ab 0 + 8#64) .full emin ∗
     ptsToUninit (ab 0 + 12#64) 8 ∗
     ptsToUninit (ab 0 + 20#64) 12 ∗
     ptsToU32 (ab 0 + 32#64) .full sign ∗
     ptsToUninit (ab 0 + 36#64) 12 ∗
     ptsTo (ab 0 + 48#64) .full bs48 ∗
     ptsToUninit (ab 0 + 64#64) 4 ∗
     ptsToUninit (ab 0 + 68#64) 4 ∗
     ptsToWords32 (ab 0 + 72#64) arr0 ∗
     ptsToUninit (ab 0 + 8264#64) 8 ∗
     floatscanRodataMem symAddr ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
     shFileMem fPtr (bufPtr + BitVec.ofNat 64 curIdx) 0xffffffffffffffff#64
       bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
     ptsTo bufPtr dq bs) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗
          floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets))
        122 [.int .w64 (c.zeroExtend 64), .int .w64 fPtr, .int .w64 (pok.zeroExtend 64),
             .int .w64 (bits.zeroExtend 64), .int .w64 lrp, .v128 f128Zero,
             .int .w64 gotdig64, .int .w64 ((0#32 - emin).zeroExtend 64), .int .w64 gotrad64]
        (fun rets => |==> floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets) (some dq) := by
  let arr1 := arr0.set 0 0#32
  have harr1Len : arr1.length = 2048 := by simp [arr1, harr0]
  have harr1_0 : arr1.getD 0 0#32 = 0#32 := by
    simp [arr1, List.getD, List.getElem?_set_self (by omega : 0 < arr0.length)]
  let stHw : DecParseState :=
    { arr := arr1, k := 0, j := 0, dc := 0#64, lrp := lrp, lnz := 0#32,
      gotdig := gotdig, gotrad := gotrad, c := c, consumed := curIdx - cIdx }
  let stModel : DecParseState :=
    { arr := List.replicate 2048 0#32, k := 0, j := 0, dc := 0#64, lrp := lrp, lnz := 0#32,
      gotdig := gotdig, gotrad := gotrad, c := c, consumed := curIdx - cIdx }
  have hInvHw : DecParseInv stHw := by
    dsimp only [DecParseInv, stHw]
    exact ⟨harr1Len, by omega, by omega, fun h => by omega,
      fun _ hi => by omega, fun h => by omega, fun _ => harr1_0,
      fun _ => rfl, fun h => (h harr1_0).elim⟩
  have hPureHw : floatscanPure muslF128Ops (bs.drop pos) prec pok =
      (let stEnd := decfloatParseDigits stHw (bs.drop curIdx)
       let dr := decfloatAfterParse muslF128Ops stEnd (bs.drop (cIdx + 1)) bits emin sign pok
       { dr with consumed := (cIdx - pos) + dr.consumed }) := by
    have hArrEq0 : DecArrEq arr1 (List.replicate 2048 0#32) 0 0 :=
      ⟨harr1Len, List.length_replicate,
       by rw [harr1_0]; simp only [List.getD, List.getElem?_replicate, show (0 : Nat) < 2048 by omega,
            ↓reduceIte, Option.getD_some],
       fun _ hi => by omega, fun h => by omega⟩
    have hEqEnd := decfloatParseDigits_arrEq (bs.drop curIdx) stHw stModel
      rfl rfl rfl rfl rfl rfl rfl rfl rfl (by dsimp only [stHw]; omega) hArrEq0
    have hInvEnd := decfloatParseDigits_inv (bs.drop curIdx) stHw hInvHw
    dsimp only at hEqEnd
    rcases hEqEnd with ⟨hkE, hjE, hdcE, hlrpE, hlnzE, hgdE, hgrE, hcE, hconsE, hArrEnd⟩
    have hAfterEq := decfloatAfterParse_congr muslF128Ops (bs.drop (cIdx + 1)) bits emin sign pok
      hkE hjE hdcE hlrpE hlnzE hgdE hgrE hcE hconsE hInvEnd hArrEnd
    rw [hPureEq]; dsimp only [stModel]; rw [hAfterEq]
  dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
  have hfoc0 := ptsToWords32_focus_rw (base := ab 0 + 72#64) (addr := ab 0 + 72#64)
    (arr := arr0) (i := 0) (by omega) (by omega) (by simp)
  refine AtomSep.Entails.trans (by sep_perm : _ ⊢ ptsToWords32 (ab 0 + 72#64) arr0 ∗ _) ?_
  refine AtomSep.Entails.trans (sepConj_mono hfoc0 (Entails.refl _)) ?_
  prog_enter
  prog_steps_block
  rw [ptsTo_encodeLE_w64_eq, ptsTo_encodeLE_w128_eq, ptsTo_encodeLE_w32_eq]
  have hSplit12 :
      ptsToU64 (ab 0 + 12#64) .full
        (bvInsertBits 32 32 (bits.zeroExtend 64) ((0#32 - emin).zeroExtend 64)) ⊢
      ptsToU32 (ab 0 + 12#64) .full bits ∗ ptsToU32 (ab 0 + 16#64) .full (0#32 - emin) := by
    have h16 : (ab 0 + 12#64) + 4#64 = ab 0 + 16#64 := by rw [BitVec.add_assoc]; rfl
    simpa only [h16] using ptsToU64_split_two_u32 (ab 0 + 12#64) bits (0#32 - emin)
  have hRejoin0 : (ptsToU32 (ab 0 + 72#64) .full 0#32 ∗
      (∀ₛ v : BitVec 32, ptsToU32 (ab 0 + 72#64) .full v -∗
        ptsToWords32 (ab 0 + 72#64) (arr0.set 0 v))) ⊢
      ptsToWords32 (ab 0 + 72#64) arr1 := ptsToWords32_rejoin_rw 0#32
  let FworkRest : SepProp :=
    ptsToU32 (ab 0) .full ((0#32 - emin) - bits) ∗
    ptsToU32 (ab 0 + 4#64) .full (if prec = 0#32 then 0#32 else 1#32) ∗
    ptsToU32 (ab 0 + 8#64) .full emin ∗
    ptsToUninit (ab 0 + 20#64) 12 ∗
    ptsToU32 (ab 0 + 32#64) .full sign ∗
    ptsToUninit (ab 0 + 36#64) 12 ∗
    ptsToU128 (ab 0 + 48#64) .full f128Zero ∗
    ptsToUninit (ab 0 + 64#64) 4 ∗
    ptsToUninit (ab 0 + 68#64) 4 ∗
    ptsToUninit (ab 0 + 8264#64) 8
  have hWork : (ptsToU64 (ab 0 + 12#64) .full
        (bvInsertBits 32 32 (bits.zeroExtend 64) ((0#32 - emin).zeroExtend 64)) ∗
      (ptsToU32 (ab 0 + 72#64) .full 0#32 ∗
        (∀ₛ v : BitVec 32, ptsToU32 (ab 0 + 72#64) .full v -∗
          ptsToWords32 (ab 0 + 72#64) (arr0.set 0 v))) ∗
      FworkRest) ⊢
      decfloatWorkStack (ab 0) (if prec = 0#32 then 0#32 else 1#32) bits emin sign f128Zero arr1 := by
    unfold decfloatWorkStack
    refine AtomSep.Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 (ab 0 + 12#64) .full
            (bvInsertBits 32 32 (bits.zeroExtend 64) ((0#32 - emin).zeroExtend 64)) ∗
          (ptsToU32 (ab 0 + 72#64) .full 0#32 ∗
            (∀ₛ v : BitVec 32, ptsToU32 (ab 0 + 72#64) .full v -∗
              ptsToWords32 (ab 0 + 72#64) (arr0.set 0 v)))) ∗ FworkRest) ?_
    refine AtomSep.Entails.trans
      (sepConj_mono (sepConj_mono hSplit12 hRejoin0) (Entails.refl FworkRest)) ?_
    dsimp only [FworkRest]; sep_perm
  let F122 : SepProp :=
    ⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗ floatscanRodataMem symAddr ∗
    tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
    shFileMem fPtr (bufPtr + BitVec.ofNat 64 curIdx) 0xffffffffffffffff#64
      bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
    ptsTo bufPtr dq bs
  rw [trunc32_zext64_bv8]
  by_cases hcDot : c = 0x2e#8
  · have hcDot32 : c.zeroExtend 32 = 0x2e#32 := by rw [hcDot]; decide
    prog_branch_true
    prog_steps_block
    have hFlag1 : ((if (c.zeroExtend 32 != 0x2e#32) then 0#32 else 1#32).zeroExtend 64) =
        (if c = 0x2e#8 then 1#64 else 0#64) := by simp [hcDot]
    rw [hFlag1]
    have hCurLt : curIdx < bs.length := hCurLtNe0 (by rw [hcDot]; decide)
    refine AtomSep.Entails.trans ?_
      (AtomSep.Entails.trans (sepConj_mono hWork (Entails.refl F122))
        (AtomSep.Entails.trans (by dsimp only [F122]; sep_perm)
          (wp_b134_digitsLoop hValid hPrecLe hBits hEmin hSign hPosLe hPhase2
            (bs.length - curIdx) curIdx arr1 0 0 0#64 0#64 lrp 0#64 gotdig64 0#64 gotrad64
            0#32 gotdig gotrad c rfl hCurGe hCurLt (Or.inl hcDot)
            hInvHw rfl rfl rfl hGdEq hGrEq hPureHw)))
    dsimp only [FworkRest, F122]; sep_perm
  · have hcNeDot32 : c.zeroExtend 32 ≠ 0x2e#32 := by
      intro h; apply hcDot; have := congrArg (BitVec.truncate 8) h; simpa using this
    prog_branch_false
    prog_steps_block
    by_cases hDig : isDecimalDigitByte c = true
    · have hLe9 : BitVec.ule (c.zeroExtend 32 - 0x30#32) 9#32 = true := by
        rw [BitVec.ule_iff_toNat_le]
        exact BitVec.le_def.mp ((isDecimalDigitByte_iff c).mp hDig)
      prog_branch_true
      prog_steps_block
      have hFlag0 : ((if (c.zeroExtend 32 != 0x2e#32) then 0#32 else 1#32).zeroExtend 64) =
          (if c = 0x2e#8 then 1#64 else 0#64) := by simp [hcDot, hcNeDot32]
      rw [hFlag0]
      have hCurLt : curIdx < bs.length := hCurLtNe0 (by
        intro h0; rw [h0] at hDig; rw [isDecimalDigitByte_zero] at hDig; cases hDig)
      refine AtomSep.Entails.trans ?_
        (AtomSep.Entails.trans (sepConj_mono hWork (Entails.refl F122))
          (AtomSep.Entails.trans (by dsimp only [F122]; sep_perm)
            (wp_b134_digitsLoop hValid hPrecLe hBits hEmin hSign hPosLe hPhase2
              (bs.length - curIdx) curIdx arr1 0 0 0#64 0#64 lrp 0#64 gotdig64 0#64 gotrad64
              0#32 gotdig gotrad c rfl hCurGe hCurLt (Or.inr hDig)
              hInvHw rfl rfl rfl hGdEq hGrEq hPureHw)))
      dsimp only [FworkRest, F122]; sep_perm
    · have hGt9 : BitVec.ule (c.zeroExtend 32 - 0x30#32) 9#32 = false := by
        rw [Bool.eq_false_iff, ne_eq, BitVec.ule_iff_toNat_le]
        intro hle; exact hDig ((isDecimalDigitByte_iff c).mpr (BitVec.le_def.mpr hle))
      prog_branch_false
      prog_steps_block
      have hStop : decfloatParseDigits stHw (bs.drop curIdx) = stHw := by
        cases hdrop : bs.drop curIdx with
        | nil => rfl
        | cons b' rest' =>
          unfold decfloatParseDigits
          simp only [stHw, hcDot, ↓reduceIte, Bool.eq_false_iff.mpr hDig, Bool.false_eq_true]
      rw [hStop] at hPureHw
      refine AtomSep.Entails.trans ?_
        (AtomSep.Entails.trans (sepConj_mono hWork (Entails.refl F122))
          (AtomSep.Entails.trans (by dsimp only [F122]; sep_perm)
            (wp_b125_afterDigits (pos := pos) (cIdx := cIdx) (curIdx := curIdx)
              (prec := prec) (pok := pok) (bits := bits) (emin := emin) (sign := sign)
              (lnz := 0#32) (oldErrno := oldErrno) (c := c) (arr := arr1)
              (k := 0) (j := 0) (gotdig := gotdig) (gotrad := gotrad)
              hValid hPrecLe hBits hEmin hSign hPosLe hCurGe hCurLe hCurLtNe0
              harr1Len (by omega) (by omega) (fun h => by omega)
              (fun _ hi => by omega) (fun h => by omega) (fun _ => harr1_0)
              (fun h => (h harr1_0).elim) rfl rfl rfl hGdEq hGrEq hPureHw hPhase2)))
      dsimp only [FworkRest, F122]; sep_perm

/-! ## 5. Leading-Zero Skips (`B107..B121`), Decimal Entry (`B33..B34`, `B47..B51`), & Phase 1 Export -/

private def decfloatTailZ (ops : F128Ops) (arrP : List (BitVec 32)) (zStrip : Nat)
    (rp32 bits emin sign : BitVec 32) : BitVec 128 × Option (BitVec 32) :=
  let (arrA, aA, zA, rpA) := decfloatAlign9 arrP zStrip rp32
  let (arrL, aL, zL, rpL, e2L) := decfloatShiftLeftFuel arrA aA zA rpA 0#32 6000
  let (arrR, aR, zR, _, e2R) := decfloatShiftRightFuel arrL aL zL rpL e2L 60000
  decfloatRound ops arrR aR zR bits emin sign e2R

private def decfloatPostParseZ (ops : F128Ops) (arr : List (BitVec 32)) (k j : Nat)
    (dc lrp2 : BitVec 64) (lnz bits emin sign : BitVec 32) (consAfter : Nat) : FloatscanResult :=
  let x0 := arr.getD 0 0#32
  if x0 = 0#32 then
    { retVal := f128SignMulF64 sign 0#64, consumed := consAfter,
      errnoOpt := none, didResetShlim := false }
  else if lrp2 = dc ∧ dc.toInt < 10 ∧ (30 < bits.toInt ∨ (x0 >>> bits.toNat) = 0#32) then
    { retVal := ops.mulFn (f128OfInt32 sign) (f128OfUInt32 x0), consumed := consAfter,
      errnoOpt := none, didResetShlim := false }
  else
    let signF := f128OfInt32 sign
    let maxLrp : Int := (-emin.toInt).tdiv 2
    if maxLrp < lrp2.toInt then
      { retVal := ops.mulFn (ops.mulFn signF f128LdblMax) f128LdblMax,
        consumed := consAfter, errnoOpt := some 34#32, didResetShlim := false }
    else if lrp2.toInt < emin.toInt - 226 then
      { retVal := ops.mulFn (ops.mulFn signF f128LdblMin) f128LdblMin,
        consumed := consAfter, errnoOpt := some 34#32, didResetShlim := false }
    else
      let p := decfloatPadPartial arr k j
      let rp32 := BitVec.truncate 32 lrp2
      let canSmall :=
        lnz.toInt < 9 ∧ lnz.toInt ≤ rp32.toInt ∧ rp32.toInt < 18 ∧
        (rp32.toInt ≤ 9 ∨
          let bitlim := bits.toInt - 3 * (rp32.toInt - 9)
          30 < bitlim ∨ (p.1.getD 0 0#32 >>> bitlim.toNat) = 0#32)
      if canSmall then
        let x0P := p.1.getD 0 0#32
        let base := ops.mulFn signF (f128OfUInt32 x0P)
        let rv :=
          if rp32 = 9#32 then base
          else if rp32.toInt < 9 then
            ops.divFn base (f128OfInt32 (decfloatP10s (8 - rp32.toInt).toNat))
          else
            ops.mulFn base (f128OfInt32 (decfloatP10s (rp32.toInt - 10).toNat))
        { retVal := rv, consumed := consAfter, errnoOpt := none, didResetShlim := false }
      else
        let zStrip := decfloatStripZeros p.1 p.2
        let t := decfloatTailZ ops p.1 zStrip rp32 bits emin sign
        { retVal := t.1, consumed := consAfter, errnoOpt := t.2, didResetShlim := false }

private def decfloatAfterParseZ (ops : F128Ops) (st : DecParseState) (bs : List (BitVec 8))
    (bits emin sign pok : BitVec 32) : FloatscanResult :=
  let lrp1 := if st.gotrad then st.lrp else st.dc
  if !st.gotdig then
    { retVal := f128Zero, consumed := st.consumed - 1,
      errnoOpt := some 22#32, didResetShlim := true }
  else
    let bsAfter := bs.drop (st.consumed - 1)
    let s :=
      if (st.c ||| 0x20#8) = 0x65#8 then
        let sr := scanexpPure bsAfter pok
        if sr.1 = 0x8000000000000000#64 then
          if pok ≠ 0#32 then (lrp1, st.consumed + sr.2 - 1, false)
          else (lrp1, st.consumed + sr.2, true)
        else
          (lrp1 + sr.1, st.consumed + sr.2, false)
      else
        (lrp1, st.consumed - 1, false)
    if s.2.2 then
      { retVal := f128Zero, consumed := s.2.1, errnoOpt := none, didResetShlim := true }
    else
      decfloatPostParseZ ops st.arr st.k st.j st.dc s.1 st.lnz bits emin sign s.2.1

private def decfloatViaAfterParseZ (ops : F128Ops) (bs : List (BitVec 8)) (c0 : BitVec 8)
    (bits emin sign pok : BitVec 32) : FloatscanResult :=
  let r1 := decfloatSkipZeros c0 false bs
  let bs1 := bs.drop r1.2.1
  let r2 :=
    if r1.1 = 0x2e#8 then
      List.casesOn bs1 (r1.1, 0, 0#64, r1.2.2, true) fun b rest =>
        let rf := decfloatSkipFracZeros b 0#64 r1.2.2 rest
        (rf.1, rf.2.1 + 1, rf.2.2.1, rf.2.2.2, true)
    else
      (r1.1, 0, 0#64, r1.2.2, false)
  let bs2 := bs1.drop r2.2.1
  let initSt : DecParseState :=
    { arr := List.replicate 2048 0#32, k := 0, j := 0, dc := 0#64, lrp := r2.2.2.1,
      lnz := 0#32, gotdig := r2.2.2.2.1, gotrad := r2.2.2.2.2, c := r2.1,
      consumed := 1 + r1.2.1 + r2.2.1 }
  let st := decfloatParseDigits initSt bs2
  decfloatAfterParseZ ops st bs bits emin sign pok

private theorem decfloatTailZ_eq (ops : F128Ops) (arrP : List (BitVec 32)) (kP : Nat)
    (rp32 bits emin sign : BitVec 32) :
    decfloatTailZ ops arrP (decfloatStripZeros arrP kP) rp32 bits emin sign =
      decfloatTail ops arrP kP rp32 bits emin sign := by
  delta decfloatTailZ decfloatTail
  generalize decfloatShiftLeftFuel = fShl
  generalize decfloatShiftRightFuel = fShr
  rfl

private theorem decfloatPostParseZ_eq (ops : F128Ops) (arr : List (BitVec 32)) (k j : Nat)
    (dc lrp2 : BitVec 64) (lnz bits emin sign : BitVec 32) (consAfter : Nat) :
    decfloatPostParseZ ops arr k j dc lrp2 lnz bits emin sign consAfter =
      decfloatPostParse ops arr k j dc lrp2 lnz bits emin sign consAfter := by
  have step_ite : ∀ {p : Prop} [Decidable p] {a b₁ b₂ : FloatscanResult},
      b₁ = b₂ → (if p then a else b₁) = (if p then a else b₂) := fun h => by rw [h]
  delta decfloatPostParseZ decfloatPostParse
  refine step_ite (step_ite (step_ite (step_ite (step_ite ?_))))
  exact congrArg
    (fun t => ({ retVal := t.1, consumed := consAfter, errnoOpt := t.2, didResetShlim := false } : FloatscanResult))
    (decfloatTailZ_eq ops (decfloatPadPartial arr k j).1 (decfloatPadPartial arr k j).2
      (BitVec.truncate 32 lrp2) bits emin sign)

private theorem decfloatAfterParseZ_eq (ops : F128Ops) (st : DecParseState) (bs : List (BitVec 8))
    (bits emin sign pok : BitVec 32) :
    decfloatAfterParseZ ops st bs bits emin sign pok =
      decfloatAfterParse ops st bs bits emin sign pok := by
  delta decfloatAfterParseZ decfloatAfterParse
  simp (config := { zetaDelta := false, zetaHave := false, iota := false, proj := false })
    only [decfloatPostParseZ_eq]

private theorem decfloatPure_eq_afterParse (ops : F128Ops) (bs : List (BitVec 8)) (c0 : BitVec 8)
    (bits emin sign pok : BitVec 32) :
    decfloatPure ops bs c0 bits emin sign pok =
      (let r1 := decfloatSkipZeros c0 false bs
       let bs1 := bs.drop r1.2.1
       let r2 :=
         if r1.1 = 0x2e#8 then
           match bs1 with
           | [] => (r1.1, 0, 0#64, r1.2.2, true)
           | b :: rest =>
             let rf := decfloatSkipFracZeros b 0#64 r1.2.2 rest
             (rf.1, rf.2.1 + 1, rf.2.2.1, rf.2.2.2, true)
         else
           (r1.1, 0, 0#64, r1.2.2, false)
       let bs2 := bs1.drop r2.2.1
       let initSt : DecParseState :=
         { arr := List.replicate 2048 0#32, k := 0, j := 0, dc := 0#64, lrp := r2.2.2.1,
           lnz := 0#32, gotdig := r2.2.2.2.1, gotrad := r2.2.2.2.2, c := r2.1,
           consumed := 1 + r1.2.1 + r2.2.1 }
       decfloatAfterParse ops (decfloatParseDigits initSt bs2) bs bits emin sign pok) := by
  have hVia : decfloatPure ops bs c0 bits emin sign pok =
      decfloatViaAfterParseZ ops bs c0 bits emin sign pok := by
    have hmSkipZ : ∀ (x : BitVec 8 × Nat × Bool) (f : BitVec 8 → Nat → Bool → FloatscanResult),
        decfloatSkipZeros.match_1 (fun _ => FloatscanResult) x f =
          (have r := x; f r.1 r.2.1 r.2.2) := fun ⟨_, _, _⟩ _ => rfl
    have hmR2 : ∀ (x : BitVec 8 × Nat × BitVec 64 × Bool × Bool)
        (f : BitVec 8 → Nat → BitVec 64 → Bool → Bool → FloatscanResult),
        decfloatPure.match_7 (fun _ => FloatscanResult) x f =
          (have r := x; f r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2) :=
      fun ⟨_, _, _, _, _⟩ _ => rfl
    have hmList : ∀ (l : List (BitVec 8))
        (f0 : Unit → BitVec 8 × Nat × BitVec 64 × Bool × Bool)
        (f1 : BitVec 8 → List (BitVec 8) → BitVec 8 × Nat × BitVec 64 × Bool × Bool),
        scanexpAccum.match_3 (fun _ => BitVec 8 × Nat × BitVec 64 × Bool × Bool) l f0 f1 =
          List.casesOn l (f0 ()) f1 := by
      intro l _ _; cases l <;> rfl
    have hmSkipF : ∀ (x : BitVec 8 × Nat × BitVec 64 × Bool)
        (f : BitVec 8 → Nat → BitVec 64 → Bool → BitVec 8 × Nat × BitVec 64 × Bool × Bool),
        decfloatSkipFracZeros.match_1 (fun _ => BitVec 8 × Nat × BitVec 64 × Bool × Bool) x f =
          (have r := x; f r.1 r.2.1 r.2.2.1 r.2.2.2) :=
      fun ⟨_, _, _, _⟩ _ => rfl
    have hmS : ∀ (x : BitVec 64 × Nat × Bool)
        (f : BitVec 64 → Nat → Bool → FloatscanResult),
        decfloatPure.match_5 (fun _ => FloatscanResult) x f =
          (have r := x; f r.1 r.2.1 r.2.2) := fun ⟨_, _, _⟩ _ => rfl
    have hmSr : ∀ (x : BitVec 64 × Nat)
        (f : BitVec 64 → Nat → BitVec 64 × Nat × Bool),
        decfloatPure.match_1 (fun _ => BitVec 64 × Nat × Bool) x f =
          (have r := x; f r.1 r.2) := fun ⟨_, _⟩ _ => rfl
    have hmPad : ∀ (x : List (BitVec 32) × Nat)
        (f : List (BitVec 32) → Nat → FloatscanResult),
        decfloatRound.match_7 (fun _ => FloatscanResult) x f =
          (have r := x; f r.1 r.2) := fun ⟨_, _⟩ _ => rfl
    have hmTail : ∀ (arrP : List (BitVec 32)) (zStrip : Nat) (rp32 : BitVec 32) (consAfter : Nat),
        (decfloatAlign9.match_1 (fun _ => FloatscanResult)
           (decfloatAlign9 arrP zStrip rp32)
           fun arrA aA zA rpA =>
           decfloatShiftLeftFuel.match_1 (fun _ => FloatscanResult)
             (decfloatShiftLeftFuel arrA aA zA rpA 0#32 6000) fun arrL aL zL rpL e2L =>
             decfloatShiftLeftFuel.match_1 (fun _ => FloatscanResult)
               (decfloatShiftRightFuel arrL aL zL rpL e2L 60000) fun arrR aR zR _ e2R =>
               decfloatPure.match_3 (fun _ => FloatscanResult)
                 (decfloatRound ops arrR aR zR bits emin sign e2R) fun rv eo =>
                 ({ retVal := rv, consumed := consAfter, errnoOpt := eo, didResetShlim := false } : FloatscanResult)) =
        (have t := decfloatTailZ ops arrP zStrip rp32 bits emin sign;
         ({ retVal := t.1, consumed := consAfter, errnoOpt := t.2, didResetShlim := false } : FloatscanResult)) := by
      intro arrP zStrip rp32 consAfter
      delta decfloatTailZ
      cases decfloatAlign9 arrP zStrip rp32 with
      | mk arrA rA =>
        cases rA with | mk aA rA2 => cases rA2 with | mk zA rpA =>
        cases decfloatShiftLeftFuel arrA aA zA rpA 0#32 6000 with
        | mk arrL rL =>
          cases rL with | mk aL rL2 => cases rL2 with | mk zL rL3 => cases rL3 with | mk rpL e2L =>
          cases decfloatShiftRightFuel arrL aL zL rpL e2L 60000 with
          | mk arrR rR =>
            cases rR with | mk aR rR2 => cases rR2 with | mk zR rR3 => cases rR3 with | mk _ e2R =>
            cases decfloatRound ops arrR aR zR bits emin sign e2R with
            | mk rv eo => rfl
    delta decfloatPure decfloatViaAfterParseZ decfloatAfterParseZ decfloatPostParseZ
    simp (config := { zetaDelta := false, zetaHave := false, iota := false, proj := false })
      only [hmSkipZ, hmR2, hmList, hmSkipF, hmS, hmSr, hmPad, hmTail]
    rfl
  rw [hVia]
  delta decfloatViaAfterParseZ
  simp (config := { zetaDelta := false, zetaHave := false, iota := false, proj := false })
    only [decfloatAfterParseZ_eq]
  have hList : ∀ (r1 : BitVec 8 × Nat × Bool) (bs1 : List (BitVec 8)),
      (let r2 :=
         if r1.1 = 0x2e#8 then
           List.casesOn bs1 (r1.1, 0, 0#64, r1.2.2, true) fun b rest =>
             let rf := decfloatSkipFracZeros b 0#64 r1.2.2 rest
             (rf.1, rf.2.1 + 1, rf.2.2.1, rf.2.2.2, true)
         else (r1.1, 0, 0#64, r1.2.2, false)
       let bs2 := bs1.drop r2.2.1
       let initSt : DecParseState :=
         { arr := List.replicate 2048 0#32, k := 0, j := 0, dc := 0#64, lrp := r2.2.2.1,
           lnz := 0#32, gotdig := r2.2.2.2.1, gotrad := r2.2.2.2.2, c := r2.1,
           consumed := 1 + r1.2.1 + r2.2.1 }
       decfloatAfterParse ops (decfloatParseDigits initSt bs2) bs bits emin sign pok) =
      (let r2 :=
         if r1.1 = 0x2e#8 then
           match bs1 with
           | [] => (r1.1, 0, 0#64, r1.2.2, true)
           | b :: rest =>
             let rf := decfloatSkipFracZeros b 0#64 r1.2.2 rest
             (rf.1, rf.2.1 + 1, rf.2.2.1, rf.2.2.2, true)
         else (r1.1, 0, 0#64, r1.2.2, false)
       let bs2 := bs1.drop r2.2.1
       let initSt : DecParseState :=
         { arr := List.replicate 2048 0#32, k := 0, j := 0, dc := 0#64, lrp := r2.2.2.1,
           lnz := 0#32, gotdig := r2.2.2.2.1, gotrad := r2.2.2.2.2, c := r2.1,
           consumed := 1 + r1.2.1 + r2.2.1 }
       decfloatAfterParse ops (decfloatParseDigits initSt bs2) bs bits emin sign pok) := by
    intro r1 bs1; cases bs1 <;> rfl
  exact hList (decfloatSkipZeros c0 false bs) (bs.drop (decfloatSkipZeros c0 false bs).2.1)

/-- `B117..B119`: fractional leading-zero skip loop after `'.'` (`while (c == '0') { lrp--; c = shgetc(f); }`). -/
private theorem wp_b117_skipFracZeros {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {pos cIdx : Nat} {shcnt : BitVec 64}
    {oldErrno prec pok bits emin sign : BitVec 32} {dq : Dfrac} {arr0 : List (BitVec 32)}
    (hValid : ShStringValid bufPtr bs pos)
    (hPrecLe : prec.toNat ≤ 2)
    (hBits : bits = floatscanBits prec.toNat)
    (hEmin : emin = floatscanEmin prec.toNat)
    (hSign : sign = 1#32 ∨ sign = -1#32)
    (hPosLe : pos ≤ cIdx) (harr0 : arr0.length = 2048)
    (hPhase2 : Phase2Handoff onExit symAddr fPtr bufPtr tp bs ab pos shcnt oldErrno prec pok dq) :
    ∀ (rem curIdx : Nat) (lrp : BitVec 64) (gd : Bool),
      bs.length - curIdx = rem →
      cIdx + 1 ≤ curIdx → curIdx < bs.length →
      floatscanPure muslF128Ops (bs.drop pos) prec pok =
        (let rf := decfloatSkipFracZeros 0x30#8 lrp gd (bs.drop curIdx)
         let initSt : DecParseState :=
           { arr := List.replicate 2048 0#32, k := 0, j := 0, dc := 0#64, lrp := rf.2.2.1,
             lnz := 0#32, gotdig := rf.2.2.2, gotrad := true, c := rf.1,
             consumed := (curIdx - cIdx) + rf.2.1 }
         let stEnd := decfloatParseDigits initSt (bs.drop (curIdx + rf.2.1))
         let dr := decfloatAfterParse muslF128Ops stEnd (bs.drop (cIdx + 1)) bits emin sign pok
         { dr with consumed := (cIdx - pos) + dr.consumed }) →
      let precNe0 : BitVec 32 := if prec = 0#32 then 0#32 else 1#32
      (⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
       ptsToU32 (ab 0) .full ((0#32 - emin) - bits) ∗
       ptsToU32 (ab 0 + 4#64) .full precNe0 ∗
       ptsToU32 (ab 0 + 8#64) .full emin ∗
       ptsToUninit (ab 0 + 12#64) 8 ∗
       ptsToUninit (ab 0 + 20#64) 12 ∗
       ptsToU32 (ab 0 + 32#64) .full sign ∗
       ptsToUninit (ab 0 + 36#64) 12 ∗
       ptsToU128 (ab 0 + 48#64) .full f128Zero ∗
       ptsToUninit (ab 0 + 64#64) 4 ∗
       ptsToUninit (ab 0 + 68#64) 4 ∗
       ptsToWords32 (ab 0 + 72#64) arr0 ∗
       ptsToUninit (ab 0 + 8264#64) 8 ∗
       floatscanRodataMem symAddr ∗
       tpidrOwn .discarded tp ∗
       ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
       shFileMem fPtr (bufPtr + BitVec.ofNat 64 curIdx) 0xffffffffffffffff#64
         bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
       ptsTo bufPtr dq bs) ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
          (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗
            floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets))
          117 [.int .w64 fPtr, .int .w64 (pok.zeroExtend 64), .int .w64 (bits.zeroExtend 64),
               .int .w64 lrp, .v128 f128Zero, .int .w64 ((0#32 - emin).zeroExtend 64)]
          (fun rets => |==> floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets) (some dq) := by
  intro rem
  induction rem with
  | zero => intro curIdx _ _ hrem _ hlt; omega
  | succ rem ih =>
    intro curIdx lrp gd hrem hCurGe hCurLt hPureEq
    dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
    unfold shFileMem
    prog_enter
    prog_steps_block
    have hNe : bufPtr + BitVec.ofNat 64 curIdx ≠ 0xffffffffffffffff#64 :=
      hValid.addr_ne_neg1 (by omega)
    prog_branch_false
    prog_steps_block
    rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one]
    have hDropCur : bs.drop curIdx = bs[curIdx] :: bs.drop (curIdx + 1) :=
      List.drop_eq_getElem_cons hCurLt
    by_cases hc0 : bs[curIdx] = 0x30#8
    · have hc0_32 : bs[curIdx].zeroExtend 32 = 0x30#32 := by rw [hc0]; decide
      prog_branch_true
      have hNextLt : curIdx + 1 < bs.length := shString_next_lt hValid.1 hCurLt (by rw [hc0]; decide)
      have hPureNext : floatscanPure muslF128Ops (bs.drop pos) prec pok =
          (let rf := decfloatSkipFracZeros 0x30#8 (lrp - 1#64) true (bs.drop (curIdx + 1))
           let initSt : DecParseState :=
             { arr := List.replicate 2048 0#32, k := 0, j := 0, dc := 0#64, lrp := rf.2.2.1,
               lnz := 0#32, gotdig := rf.2.2.2, gotrad := true, c := rf.1,
               consumed := (curIdx + 1 - cIdx) + rf.2.1 }
           let stEnd := decfloatParseDigits initSt (bs.drop (curIdx + 1 + rf.2.1))
           let dr := decfloatAfterParse muslF128Ops stEnd (bs.drop (cIdx + 1)) bits emin sign pok
           { dr with consumed := (cIdx - pos) + dr.consumed }) := by
        rw [hPureEq, hDropCur]
        have hStep : decfloatSkipFracZeros 0x30#8 lrp gd (bs[curIdx] :: bs.drop (curIdx + 1)) =
            (let rf := decfloatSkipFracZeros 0x30#8 (lrp - 1#64) true (bs.drop (curIdx + 1))
             (rf.1, rf.2.1 + 1, rf.2.2.1, rf.2.2.2)) := by
          rw [decfloatSkipFracZeros]; simp only [hc0, ↓reduceIte]
        rw [hStep]
        have h1 : curIdx - cIdx + ((decfloatSkipFracZeros 0x30#8 (lrp - 1#64) true (bs.drop (curIdx + 1))).2.1 + 1) =
            curIdx + 1 - cIdx + (decfloatSkipFracZeros 0x30#8 (lrp - 1#64) true (bs.drop (curIdx + 1))).2.1 := by omega
        have h2 : curIdx + ((decfloatSkipFracZeros 0x30#8 (lrp - 1#64) true (bs.drop (curIdx + 1))).2.1 + 1) =
            curIdx + 1 + (decfloatSkipFracZeros 0x30#8 (lrp - 1#64) true (bs.drop (curIdx + 1))).2.1 := by omega
        dsimp only; rw [h1, h2]
      refine AtomSep.Entails.trans ?_
        (ih (curIdx + 1) (lrp - 1#64) true (by omega) (by omega) hNextLt hPureNext)
      unfold shFileMem; sep_perm
    · have hc0_32 : bs[curIdx].zeroExtend 32 ≠ 0x30#32 := by
        intro h; apply hc0; have := congrArg (BitVec.truncate 8) h; simpa using this
      prog_branch_false
      prog_steps_block
      have hStep : decfloatSkipFracZeros 0x30#8 lrp gd (bs.drop curIdx) =
          (bs[curIdx], 1, lrp - 1#64, true) := by
        rw [hDropCur, decfloatSkipFracZeros]
        simp only [↓reduceIte]
        cases hdrop1 : bs.drop (curIdx + 1) with
        | nil => simp [decfloatSkipFracZeros]
        | cons _ _ => simp [decfloatSkipFracZeros, hc0]
      have hPure122 : floatscanPure muslF128Ops (bs.drop pos) prec pok =
          (let initSt : DecParseState :=
             { arr := List.replicate 2048 0#32, k := 0, j := 0, dc := 0#64, lrp := lrp - 1#64,
               lnz := 0#32, gotdig := true, gotrad := true, c := bs[curIdx],
               consumed := curIdx + 1 - cIdx }
           let stEnd := decfloatParseDigits initSt (bs.drop (curIdx + 1))
           let dr := decfloatAfterParse muslF128Ops stEnd (bs.drop (cIdx + 1)) bits emin sign pok
           { dr with consumed := (cIdx - pos) + dr.consumed }) := by
        rw [hPureEq, hStep]
        have hC1 : curIdx - cIdx + 1 = curIdx + 1 - cIdx := by omega
        dsimp only; rw [hC1]
      have hNextNe0 : bs[curIdx] ≠ 0#8 → curIdx + 1 < bs.length :=
        fun hne => shString_next_lt hValid.1 hCurLt hne
      refine AtomSep.Entails.trans ?_
        (wp_b122_decEntry (pos := pos) (cIdx := cIdx) (curIdx := curIdx + 1)
          (prec := prec) (pok := pok) (bits := bits) (emin := emin) (sign := sign)
          (c := bs[curIdx]) (lrp := lrp - 1#64) (gotdig := true) (gotrad := true)
          (bs48 := leBytes128 f128Zero) (arr0 := arr0)
          hValid hPrecLe hBits hEmin hSign hPosLe (by omega) (by omega) hNextNe0
          (by decide) harr0 (by simp) (by simp) hPure122 hPhase2)
      unfold shFileMem ptsToU128; sep_perm

/-- `B111..B115`: after seeing `'.'`, stores `f128Zero`, `emin`, `sign`, `(0 - emin) - bits`, reads
    the byte after `'.'`, and enters `B117` if `'0'` else `B113 → B115 → B122`. -/
private theorem wp_b111_afterDot {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {pos cIdx curIdx : Nat} {shcnt : BitVec 64}
    {oldErrno prec pok bits emin sign : BitVec 32} {dq : Dfrac}
    {gotdig64 : BitVec 64} {gotdig : Bool} {bs48 : List (BitVec 8)} {arr0 : List (BitVec 32)}
    (hValid : ShStringValid bufPtr bs pos)
    (hPrecLe : prec.toNat ≤ 2)
    (hBits : bits = floatscanBits prec.toNat)
    (hEmin : emin = floatscanEmin prec.toNat)
    (hSign : sign = 1#32 ∨ sign = -1#32)
    (hPosLe : pos ≤ cIdx) (hCurGe : cIdx + 1 ≤ curIdx) (hCurLt : curIdx < bs.length)
    (hbs48 : bs48.length = 16) (harr0 : arr0.length = 2048)
    (hGdEq : (gotdig64.truncate 32 ≠ 0#32) ↔ gotdig = true)
    (hPureEq : floatscanPure muslF128Ops (bs.drop pos) prec pok =
      let rf := decfloatSkipFracZeros bs[curIdx] 0#64 gotdig (bs.drop (curIdx + 1))
      let initSt : DecParseState :=
        { arr := List.replicate 2048 0#32, k := 0, j := 0, dc := 0#64, lrp := rf.2.2.1,
          lnz := 0#32, gotdig := rf.2.2.2, gotrad := true, c := rf.1,
          consumed := (curIdx + 1 - cIdx) + rf.2.1 }
      let stEnd := decfloatParseDigits initSt (bs.drop (curIdx + 1 + rf.2.1))
      let dr := decfloatAfterParse muslF128Ops stEnd (bs.drop (cIdx + 1)) bits emin sign pok
      { dr with consumed := (cIdx - pos) + dr.consumed })
    (hPhase2 : Phase2Handoff onExit symAddr fPtr bufPtr tp bs ab pos shcnt oldErrno prec pok dq) :
    let precNe0 : BitVec 32 := if prec = 0#32 then 0#32 else 1#32
    (⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
     ptsToUninit (ab 0) 4 ∗
     ptsToU32 (ab 0 + 4#64) .full precNe0 ∗
     ptsToUninit (ab 0 + 8#64) 4 ∗
     ptsToUninit (ab 0 + 12#64) 8 ∗
     ptsToUninit (ab 0 + 20#64) 12 ∗
     ptsToUninit (ab 0 + 32#64) 4 ∗
     ptsToUninit (ab 0 + 36#64) 12 ∗
     ptsTo (ab 0 + 48#64) .full bs48 ∗
     ptsToUninit (ab 0 + 64#64) 4 ∗
     ptsToUninit (ab 0 + 68#64) 4 ∗
     ptsToWords32 (ab 0 + 72#64) arr0 ∗
     ptsToUninit (ab 0 + 8264#64) 8 ∗
     floatscanRodataMem symAddr ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
     shFileMem fPtr (bufPtr + BitVec.ofNat 64 curIdx) 0xffffffffffffffff#64
       bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
     ptsTo bufPtr dq bs) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗
          floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets))
        111 [.int .w64 fPtr, .int .w64 (pok.zeroExtend 64), .int .w64 (bits.zeroExtend 64),
             .int .w64 (emin.zeroExtend 64), .v128 f128Zero, .int .w64 (sign.zeroExtend 64),
             .int .w64 gotdig64, .int .w64 (((0#32 - emin) - bits).zeroExtend 64),
             .int .w64 ((0#32 - emin).zeroExtend 64)]
        (fun rets => |==> floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets) (some dq) := by
  dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
  unfold shFileMem
  prog_enter
  prog_steps_block
  have hNe : bufPtr + BitVec.ofNat 64 curIdx ≠ 0xffffffffffffffff#64 :=
    hValid.addr_ne_neg1 (by omega)
  prog_branch_false
  prog_steps_block
  rw [ptsTo_encodeLE_w128_eq, ptsTo_encodeLE_w64_eq, ptsTo_encodeLE_w32_eq,
      ptsTo_encodeLE_w32_eq, ptsTo_encodeLE_w32_eq, bv64_add_ofNat_one]
  by_cases hc0 : bs[curIdx] = 0x30#8
  · have hc0_32 : bs[curIdx].zeroExtend 32 = 0x30#32 := by rw [hc0]; decide
    prog_branch_true
    have hNextLt : curIdx + 1 < bs.length := shString_next_lt hValid.1 hCurLt (by rw [hc0]; decide)
    rw [hc0] at hPureEq
    refine AtomSep.Entails.trans ?_
      (wp_b117_skipFracZeros hValid hPrecLe hBits hEmin hSign hPosLe harr0 hPhase2
        (bs.length - (curIdx + 1)) (curIdx + 1) 0#64 gotdig rfl (by omega) hNextLt hPureEq)
    unfold shFileMem; sep_perm
  · have hc0_32 : bs[curIdx].zeroExtend 32 ≠ 0x30#32 := by
      intro h; apply hc0; have := congrArg (BitVec.truncate 8) h; simpa using this
    prog_branch_false
    prog_steps_block
    prog_steps_block
    have hStep : decfloatSkipFracZeros bs[curIdx] 0#64 gotdig (bs.drop (curIdx + 1)) =
        (bs[curIdx], 0, 0#64, gotdig) := by
      cases hdrop1 : bs.drop (curIdx + 1) with
      | nil => simp [decfloatSkipFracZeros]
      | cons _ _ => simp [decfloatSkipFracZeros, hc0]
    rw [hStep] at hPureEq
    simp only [Nat.add_zero] at hPureEq
    have hNextNe0 : bs[curIdx] ≠ 0#8 → curIdx + 1 < bs.length :=
      fun hne => shString_next_lt hValid.1 hCurLt hne
    refine AtomSep.Entails.trans ?_
      (wp_b122_decEntry (pos := pos) (cIdx := cIdx) (curIdx := curIdx + 1)
        (prec := prec) (pok := pok) (bits := bits) (emin := emin) (sign := sign)
        (c := bs[curIdx]) (lrp := 0#64) (gotdig := gotdig) (gotrad := true)
        (bs48 := leBytes128 f128Zero) (arr0 := arr0)
        hValid hPrecLe hBits hEmin hSign hPosLe (by omega) (by omega) hNextNe0
        (by decide) harr0 hGdEq (by simp) hPureEq hPhase2)
    unfold shFileMem ptsToU128; sep_perm

/-- `B109..B110`, `B120..B121`: after leading zeros finish with non-`'0'` byte `c`,
    dispatches `'.'` → `B110 → B111` or non-`'.'` → `B120 → B121 → B122`. -/
private theorem wp_b109_afterZeros {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {pos cIdx curIdx : Nat} {shcnt : BitVec 64}
    {oldErrno prec pok bits emin sign : BitVec 32} {dq : Dfrac}
    {c : BitVec 8} {arr0 : List (BitVec 32)}
    (hValid : ShStringValid bufPtr bs pos)
    (hPrecLe : prec.toNat ≤ 2)
    (hBits : bits = floatscanBits prec.toNat)
    (hEmin : emin = floatscanEmin prec.toNat)
    (hSign : sign = 1#32 ∨ sign = -1#32)
    (hPosLe : pos ≤ cIdx) (hCurGe : cIdx + 1 ≤ curIdx)
    (hCurLe : curIdx ≤ bs.length) (hCurLtNe0 : c ≠ 0#8 → curIdx < bs.length)
    (harr0 : arr0.length = 2048)
    (hPureEq : floatscanPure muslF128Ops (bs.drop pos) prec pok =
      let r2 :=
        if c = 0x2e#8 then
          match bs.drop curIdx with
          | [] => (c, 0, 0#64, true, true)
          | b :: rest =>
            let rf := decfloatSkipFracZeros b 0#64 true rest
            (rf.1, rf.2.1 + 1, rf.2.2.1, rf.2.2.2, true)
        else
          (c, 0, 0#64, true, false)
      let initSt : DecParseState :=
        { arr := List.replicate 2048 0#32, k := 0, j := 0, dc := 0#64, lrp := r2.2.2.1,
          lnz := 0#32, gotdig := r2.2.2.2.1, gotrad := r2.2.2.2.2, c := r2.1,
          consumed := (curIdx - cIdx) + r2.2.1 }
      let stEnd := decfloatParseDigits initSt (bs.drop (curIdx + r2.2.1))
      let dr := decfloatAfterParse muslF128Ops stEnd (bs.drop (cIdx + 1)) bits emin sign pok
      { dr with consumed := (cIdx - pos) + dr.consumed })
    (hPhase2 : Phase2Handoff onExit symAddr fPtr bufPtr tp bs ab pos shcnt oldErrno prec pok dq) :
    let precNe0 : BitVec 32 := if prec = 0#32 then 0#32 else 1#32
    (⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
     ptsToUninit (ab 0) 4 ∗
     ptsToU32 (ab 0 + 4#64) .full precNe0 ∗
     ptsToUninit (ab 0 + 8#64) 4 ∗
     ptsToUninit (ab 0 + 12#64) 8 ∗
     ptsToUninit (ab 0 + 20#64) 12 ∗
     ptsToUninit (ab 0 + 32#64) 4 ∗
     ptsToUninit (ab 0 + 36#64) 12 ∗
     ptsToU128 (ab 0 + 48#64) .full f128Zero ∗
     ptsToUninit (ab 0 + 64#64) 4 ∗
     ptsToUninit (ab 0 + 68#64) 4 ∗
     ptsToWords32 (ab 0 + 72#64) arr0 ∗
     ptsToUninit (ab 0 + 8264#64) 8 ∗
     floatscanRodataMem symAddr ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
     shFileMem fPtr (bufPtr + BitVec.ofNat 64 curIdx) 0xffffffffffffffff#64
       bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
     ptsTo bufPtr dq bs) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗
          floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets))
        109 [.int .w64 (c.zeroExtend 64), .int .w64 fPtr, .int .w64 (pok.zeroExtend 64),
             .int .w64 (bits.zeroExtend 64), .int .w64 (emin.zeroExtend 64),
             .v128 f128Zero, .int .w64 (sign.zeroExtend 64),
             .int .w64 (((0#32 - emin) - bits).zeroExtend 64),
             .int .w64 ((0#32 - emin).zeroExtend 64)]
        (fun rets => |==> floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets) (some dq) := by
  dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
  prog_enter
  prog_steps_block
  rw [trunc32_zext64_bv8]
  by_cases hcDot : c = 0x2e#8
  · have hcDot32 : c.zeroExtend 32 = 0x2e#32 := by rw [hcDot]; decide
    prog_branch_false
    prog_steps_block
    have hCurLt : curIdx < bs.length := hCurLtNe0 (by rw [hcDot]; decide)
    have hDropCur : bs.drop curIdx = bs[curIdx] :: bs.drop (curIdx + 1) :=
      List.drop_eq_getElem_cons hCurLt
    have hPure111 : floatscanPure muslF128Ops (bs.drop pos) prec pok =
        (let rf := decfloatSkipFracZeros bs[curIdx] 0#64 true (bs.drop (curIdx + 1))
         let initSt : DecParseState :=
           { arr := List.replicate 2048 0#32, k := 0, j := 0, dc := 0#64, lrp := rf.2.2.1,
             lnz := 0#32, gotdig := rf.2.2.2, gotrad := true, c := rf.1,
             consumed := (curIdx + 1 - cIdx) + rf.2.1 }
         let stEnd := decfloatParseDigits initSt (bs.drop (curIdx + 1 + rf.2.1))
         let dr := decfloatAfterParse muslF128Ops stEnd (bs.drop (cIdx + 1)) bits emin sign pok
         { dr with consumed := (cIdx - pos) + dr.consumed }) := by
      rw [hPureEq]; simp only [ite_eq_left hcDot, hDropCur]
      have h1 : curIdx - cIdx + ((decfloatSkipFracZeros bs[curIdx] 0#64 true (bs.drop (curIdx + 1))).2.1 + 1) =
          curIdx + 1 - cIdx + (decfloatSkipFracZeros bs[curIdx] 0#64 true (bs.drop (curIdx + 1))).2.1 := by omega
      have h2 : curIdx + ((decfloatSkipFracZeros bs[curIdx] 0#64 true (bs.drop (curIdx + 1))).2.1 + 1) =
          curIdx + 1 + (decfloatSkipFracZeros bs[curIdx] 0#64 true (bs.drop (curIdx + 1))).2.1 := by omega
      rw [h1, h2]
    refine AtomSep.Entails.trans ?_
      (wp_b111_afterDot (pos := pos) (cIdx := cIdx) (curIdx := curIdx)
        (prec := prec) (pok := pok) (bits := bits) (emin := emin) (sign := sign)
        (gotdig := true) (bs48 := leBytes128 f128Zero) (arr0 := arr0)
        hValid hPrecLe hBits hEmin hSign hPosLe hCurGe hCurLt (by decide) harr0
        (by simp) hPure111 hPhase2)
    unfold ptsToU128; sep_perm
  · have hcNeDot32 : c.zeroExtend 32 ≠ 0x2e#32 := by
      intro h; apply hcDot; have := congrArg (BitVec.truncate 8) h; simpa using this
    prog_branch_true
    prog_steps_block
    prog_steps_block
    rw [ptsTo_encodeLE_w32_eq, ptsTo_encodeLE_w32_eq, ptsTo_encodeLE_w32_eq]
    have hPure122 : floatscanPure muslF128Ops (bs.drop pos) prec pok =
        (let initSt : DecParseState :=
           { arr := List.replicate 2048 0#32, k := 0, j := 0, dc := 0#64, lrp := 0#64,
             lnz := 0#32, gotdig := true, gotrad := false, c := c,
             consumed := curIdx - cIdx }
         let stEnd := decfloatParseDigits initSt (bs.drop curIdx)
         let dr := decfloatAfterParse muslF128Ops stEnd (bs.drop (cIdx + 1)) bits emin sign pok
         { dr with consumed := (cIdx - pos) + dr.consumed }) := by
      rw [hPureEq]; simp only [ite_eq_right hcDot, Nat.add_zero]
    refine AtomSep.Entails.trans ?_
      (wp_b122_decEntry (pos := pos) (cIdx := cIdx) (curIdx := curIdx)
        (prec := prec) (pok := pok) (bits := bits) (emin := emin) (sign := sign)
        (c := c) (lrp := 0#64) (gotdig := true) (gotrad := false)
        (bs48 := leBytes128 f128Zero) (arr0 := arr0)
        hValid hPrecLe hBits hEmin hSign hPosLe hCurGe hCurLe hCurLtNe0
        (by decide) harr0 (by simp) (by simp) hPure122 hPhase2)
    unfold ptsToU128; sep_perm

/-- `B107..B108`: leading-zero skip loop (`while (c == '0') c = shgetc(f);`) after seeing `'0'`. -/
private theorem wp_b107_skipZeros {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {pos cIdx : Nat} {shcnt : BitVec 64}
    {oldErrno prec pok bits emin sign : BitVec 32} {dq : Dfrac} {arr0 : List (BitVec 32)}
    (hValid : ShStringValid bufPtr bs pos)
    (hPrecLe : prec.toNat ≤ 2)
    (hBits : bits = floatscanBits prec.toNat)
    (hEmin : emin = floatscanEmin prec.toNat)
    (hSign : sign = 1#32 ∨ sign = -1#32)
    (hPosLe : pos ≤ cIdx) (harr0 : arr0.length = 2048)
    (hPhase2 : Phase2Handoff onExit symAddr fPtr bufPtr tp bs ab pos shcnt oldErrno prec pok dq) :
    ∀ (rem curIdx : Nat),
      bs.length - curIdx = rem →
      cIdx + 1 ≤ curIdx → curIdx < bs.length →
      floatscanPure muslF128Ops (bs.drop pos) prec pok =
        (let r1 := decfloatSkipZeros 0x30#8 true (bs.drop curIdx)
         let r2 :=
           if r1.1 = 0x2e#8 then
             match bs.drop (curIdx + r1.2.1) with
             | [] => (r1.1, 0, 0#64, true, true)
             | b :: rest =>
               let rf := decfloatSkipFracZeros b 0#64 true rest
               (rf.1, rf.2.1 + 1, rf.2.2.1, rf.2.2.2, true)
           else
             (r1.1, 0, 0#64, true, false)
         let initSt : DecParseState :=
           { arr := List.replicate 2048 0#32, k := 0, j := 0, dc := 0#64, lrp := r2.2.2.1,
             lnz := 0#32, gotdig := r2.2.2.2.1, gotrad := r2.2.2.2.2, c := r2.1,
             consumed := (curIdx - cIdx) + r1.2.1 + r2.2.1 }
         let stEnd := decfloatParseDigits initSt (bs.drop (curIdx + r1.2.1 + r2.2.1))
         let dr := decfloatAfterParse muslF128Ops stEnd (bs.drop (cIdx + 1)) bits emin sign pok
         { dr with consumed := (cIdx - pos) + dr.consumed }) →
      let precNe0 : BitVec 32 := if prec = 0#32 then 0#32 else 1#32
      (⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
       ptsToUninit (ab 0) 4 ∗
       ptsToU32 (ab 0 + 4#64) .full precNe0 ∗
       ptsToUninit (ab 0 + 8#64) 4 ∗
       ptsToUninit (ab 0 + 12#64) 8 ∗
       ptsToUninit (ab 0 + 20#64) 12 ∗
       ptsToUninit (ab 0 + 32#64) 4 ∗
       ptsToUninit (ab 0 + 36#64) 12 ∗
       ptsToU128 (ab 0 + 48#64) .full f128Zero ∗
       ptsToUninit (ab 0 + 64#64) 4 ∗
       ptsToUninit (ab 0 + 68#64) 4 ∗
       ptsToWords32 (ab 0 + 72#64) arr0 ∗
       ptsToUninit (ab 0 + 8264#64) 8 ∗
       floatscanRodataMem symAddr ∗
       tpidrOwn .discarded tp ∗
       ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
       shFileMem fPtr (bufPtr + BitVec.ofNat 64 curIdx) 0xffffffffffffffff#64
         bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
       ptsTo bufPtr dq bs) ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
          (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗
            floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets))
          107 [.int .w64 fPtr, .int .w64 (pok.zeroExtend 64), .int .w64 (bits.zeroExtend 64),
               .int .w64 (emin.zeroExtend 64), .v128 f128Zero, .int .w64 (sign.zeroExtend 64),
               .int .w64 (((0#32 - emin) - bits).zeroExtend 64),
               .int .w64 ((0#32 - emin).zeroExtend 64)]
          (fun rets => |==> floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets) (some dq) := by
  intro rem
  induction rem with
  | zero => intro curIdx hrem _ hlt; omega
  | succ rem ih =>
    intro curIdx hrem hCurGe hCurLt hPureEq
    dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
    unfold shFileMem
    prog_enter
    prog_steps_block
    have hNe : bufPtr + BitVec.ofNat 64 curIdx ≠ 0xffffffffffffffff#64 :=
      hValid.addr_ne_neg1 (by omega)
    prog_branch_false
    prog_steps_block
    rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one]
    have hDropCur : bs.drop curIdx = bs[curIdx] :: bs.drop (curIdx + 1) :=
      List.drop_eq_getElem_cons hCurLt
    by_cases hc0 : bs[curIdx] = 0x30#8
    · have hc0_32 : bs[curIdx].zeroExtend 32 = 0x30#32 := by rw [hc0]; decide
      prog_branch_true
      have hNextLt : curIdx + 1 < bs.length := shString_next_lt hValid.1 hCurLt (by rw [hc0]; decide)
      have hStep : decfloatSkipZeros 0x30#8 true (bs.drop curIdx) =
          (let r1 := decfloatSkipZeros 0x30#8 true (bs.drop (curIdx + 1))
           (r1.1, r1.2.1 + 1, r1.2.2)) := by
        rw [hDropCur, decfloatSkipZeros]; simp only [hc0, ↓reduceIte]
      have hPureNext : floatscanPure muslF128Ops (bs.drop pos) prec pok =
          (let r1 := decfloatSkipZeros 0x30#8 true (bs.drop (curIdx + 1))
           let r2 :=
             if r1.1 = 0x2e#8 then
               match bs.drop (curIdx + 1 + r1.2.1) with
               | [] => (r1.1, 0, 0#64, true, true)
               | b :: rest =>
                 let rf := decfloatSkipFracZeros b 0#64 true rest
                 (rf.1, rf.2.1 + 1, rf.2.2.1, rf.2.2.2, true)
             else
               (r1.1, 0, 0#64, true, false)
           let initSt : DecParseState :=
             { arr := List.replicate 2048 0#32, k := 0, j := 0, dc := 0#64, lrp := r2.2.2.1,
               lnz := 0#32, gotdig := r2.2.2.2.1, gotrad := r2.2.2.2.2, c := r2.1,
               consumed := (curIdx + 1 - cIdx) + r1.2.1 + r2.2.1 }
           let stEnd := decfloatParseDigits initSt (bs.drop (curIdx + 1 + r1.2.1 + r2.2.1))
           let dr := decfloatAfterParse muslF128Ops stEnd (bs.drop (cIdx + 1)) bits emin sign pok
           { dr with consumed := (cIdx - pos) + dr.consumed }) := by
        rw [hPureEq, hStep]
        have h1 : curIdx + ((decfloatSkipZeros 0x30#8 true (bs.drop (curIdx + 1))).2.1 + 1) =
            curIdx + 1 + (decfloatSkipZeros 0x30#8 true (bs.drop (curIdx + 1))).2.1 := by omega
        have h2 : curIdx - cIdx + ((decfloatSkipZeros 0x30#8 true (bs.drop (curIdx + 1))).2.1 + 1) =
            curIdx + 1 - cIdx + (decfloatSkipZeros 0x30#8 true (bs.drop (curIdx + 1))).2.1 := by omega
        dsimp only; rw [h1, h2]
      refine AtomSep.Entails.trans ?_
        (ih (curIdx + 1) (by omega) (by omega) hNextLt hPureNext)
      unfold shFileMem; sep_perm
    · have hc0_32 : bs[curIdx].zeroExtend 32 ≠ 0x30#32 := by
        intro h; apply hc0; have := congrArg (BitVec.truncate 8) h; simpa using this
      prog_branch_false
      have hStep : decfloatSkipZeros 0x30#8 true (bs.drop curIdx) = (bs[curIdx], 1, true) := by
        rw [hDropCur, decfloatSkipZeros]; simp only [↓reduceIte]
        cases hdrop1 : bs.drop (curIdx + 1) with
        | nil => simp [decfloatSkipZeros]
        | cons _ _ => simp [decfloatSkipZeros, hc0]
      have hPure109 : floatscanPure muslF128Ops (bs.drop pos) prec pok =
          (let r2 :=
             if bs[curIdx] = 0x2e#8 then
               match bs.drop (curIdx + 1) with
               | [] => (bs[curIdx], 0, 0#64, true, true)
               | b :: rest =>
                 let rf := decfloatSkipFracZeros b 0#64 true rest
                 (rf.1, rf.2.1 + 1, rf.2.2.1, rf.2.2.2, true)
             else
               (bs[curIdx], 0, 0#64, true, false)
           let initSt : DecParseState :=
             { arr := List.replicate 2048 0#32, k := 0, j := 0, dc := 0#64, lrp := r2.2.2.1,
               lnz := 0#32, gotdig := r2.2.2.2.1, gotrad := r2.2.2.2.2, c := r2.1,
               consumed := (curIdx + 1 - cIdx) + r2.2.1 }
           let stEnd := decfloatParseDigits initSt (bs.drop (curIdx + 1 + r2.2.1))
           let dr := decfloatAfterParse muslF128Ops stEnd (bs.drop (cIdx + 1)) bits emin sign pok
           { dr with consumed := (cIdx - pos) + dr.consumed }) := by
        rw [hPureEq, hStep]
        have hC1 : curIdx - cIdx + 1 = curIdx + 1 - cIdx := by omega
        dsimp only; rw [hC1]
      have hNextNe0 : bs[curIdx] ≠ 0#8 → curIdx + 1 < bs.length :=
        fun hne => shString_next_lt hValid.1 hCurLt hne
      refine AtomSep.Entails.trans ?_
        (wp_b109_afterZeros (pos := pos) (cIdx := cIdx) (curIdx := curIdx + 1)
          (prec := prec) (pok := pok) (bits := bits) (emin := emin) (sign := sign)
          (c := bs[curIdx]) (arr0 := arr0)
          hValid hPrecLe hBits hEmin hSign hPosLe (by omega) (by omega) hNextNe0
          harr0 hPure109 hPhase2)
      unfold shFileMem; sep_perm

/-- `B33..B34` (`bDecNonZero`): non-`'0'` decimal entry from `wp_floatscan_prefix`. -/
private theorem wp_bDecNonZero {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {pos cIdx : Nat} {shcnt : BitVec 64}
    {oldErrno prec pok bits emin sign : BitVec 32} {dq : Dfrac}
    (hValid : ShStringValid bufPtr bs pos)
    (hc : cIdx < bs.length)
    (hPrecLe : prec.toNat ≤ 2)
    (hBits : bits = floatscanBits prec.toNat)
    (hEmin : emin = floatscanEmin prec.toNat)
    (hSign : sign = 1#32 ∨ sign = -1#32)
    (hNe0 : bs[cIdx] ≠ 0x30#8)
    (hPureEq : floatscanPure muslF128Ops (bs.drop pos) prec pok =
      let dr := decfloatPure muslF128Ops (bs.drop (cIdx + 1)) bs[cIdx] bits emin sign pok
      { dr with consumed := (cIdx - pos) + dr.consumed })
    (hPosLe : pos ≤ cIdx)
    (hPhase2 : Phase2Handoff onExit symAddr fPtr bufPtr tp bs ab pos shcnt oldErrno prec pok dq) :
    (allocaRes floatscan_l2.allocas ab ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
     shFileMem fPtr (bufPtr + BitVec.ofNat 64 (cIdx + 1)) 0xffffffffffffffff#64
       bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
     ptsTo bufPtr dq bs ∗
     floatscanRodataMem symAddr) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗
          floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets))
        bDecNonZero
        [.int .w64 (bs[cIdx].zeroExtend 64), .int .w64 fPtr,
         .int .w64 (pok.zeroExtend 64),
         .int .w64 (if prec = 0#32 then 0#64 else 1#64),
         .int .w64 (bits.zeroExtend 64), .int .w64 (emin.zeroExtend 64),
         .int .w64 (sign.zeroExtend 64)]
        (fun rets => |==> floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets) (some dq) := by
  dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
  rw [allocaRes_floatscan_eq]
  have hJoin12 : (ptsToUninit (ab 0 + 12#64) 4 ∗ ptsToUninit (ab 0 + 16#64) 4) ⊢
      ptsToUninit (ab 0 + 12#64) 8 :=
    ptsToUninit_join (by rw [BitVec.add_assoc]; rfl)
  have hSplit : ptsToUninit (ab 0) 8272 ⊢
      ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 4#64) 4 ∗ ptsToUninit (ab 0 + 8#64) 4 ∗
      ptsToUninit (ab 0 + 12#64) 8 ∗ ptsToUninit (ab 0 + 20#64) 12 ∗
      ptsToUninit (ab 0 + 32#64) 4 ∗ ptsToUninit (ab 0 + 36#64) 12 ∗
      ptsToUninit (ab 0 + 48#64) 16 ∗ ptsToUninit (ab 0 + 64#64) 4 ∗
      ptsToUninit (ab 0 + 68#64) 4 ∗ ptsToUninit (ab 0 + 72#64) 8192 ∗
      ptsToUninit (ab 0 + 8264#64) 8 := by
    refine AtomSep.Entails.trans (floatscanAlloca_split (ab 0)) ?_
    refine AtomSep.Entails.trans (by sep_perm : _ ⊢
        (ptsToUninit (ab 0 + 12#64) 4 ∗ ptsToUninit (ab 0 + 16#64) 4) ∗ _) ?_
    refine AtomSep.Entails.trans (sepConj_mono hJoin12 (Entails.refl _)) ?_
    sep_perm
  refine AtomSep.Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0) 8272 ∗ _) ?_
  refine AtomSep.Entails.trans (sepConj_mono hSplit (Entails.refl _)) ?_
  prog_enter
  prog_steps_block
  refine AtomSep.Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 72#64) 8192 ∗ _)
    (fs_wpOps_call_elim_uninit
      (ab 0 + 72#64) 8192 _ (h := fun xBytes hxBytes => ?_))
  change (ptsTo (ab 0 + 72#64) .full xBytes ∗ _) ⊢ _
  refine AtomSep.Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 48#64) 16 ∗ _)
    (fs_wpOps_call_elim_uninit
      (ab 0 + 48#64) 16 _ (h := fun bs48 hbs48 => ?_))
  change (ptsTo (ab 0 + 48#64) .full bs48 ∗ _) ⊢ _
  refine AtomSep.Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 72#64) .full xBytes ∗ _) ?_
  refine AtomSep.Entails.trans (sepConj_mono (ptsTo_to_ptsToWords32 (n := 2048) hxBytes) (Entails.refl _)) ?_
  refine AtomSep.Entails.trans (by sep_perm : _ ⊢ (∃ₛ arr0, ⌜arr0.length = 2048⌝ ∗ ptsToWords32 (ab 0 + 72#64) arr0) ∗ _) ?_
  rw [sepExists_sepConj_left]
  apply sepExists_elim; intro arr0
  refine AtomSep.Entails.trans (by sep_perm : _ ⊢ ⌜arr0.length = 2048⌝ ∗ _) ?_
  apply pure_sepConj_elim_left; intro harr0
  fs_call_emp (floatscanEnvCtx_calls_floatsitf symAddr fPtr bufPtr tp bs)
  unpack_v128_ret z0
  ipm enter as [pure hz0, hRest]
  have hz0' : z0 = f128Zero := by simpa [f128OfInt32_zero_eq] using hz0
  subst hz0'
  ipm exit
  prog_steps_block
  rw [ptsTo_encodeLE_w32_eq]
  have hPrecTrunc : ((if prec = 0#32 then 0#64 else 1#64) : BitVec 64).truncate 32 =
      if prec = 0#32 then 0#32 else 1#32 := by by_cases hp : prec = 0#32 <;> simp [hp]
  rw [hPrecTrunc, trunc32_zext64_bv8]
  have hSkip0 : decfloatSkipZeros bs[cIdx] false (bs.drop (cIdx + 1)) = (bs[cIdx], 0, false) := by
    cases hdrop : bs.drop (cIdx + 1) with
    | nil => simp [decfloatSkipZeros]
    | cons _ _ => simp [decfloatSkipZeros, hNe0]
  rw [decfloatPure_eq_afterParse] at hPureEq
  simp only [hSkip0, List.drop_zero] at hPureEq
  have hNextNe0 : bs[cIdx] ≠ 0#8 → cIdx + 1 < bs.length :=
    fun hne => shString_next_lt hValid.1 hc hne
  by_cases hcDot : bs[cIdx] = 0x2e#8
  · have hcDot32 : bs[cIdx].zeroExtend 32 = 0x2e#32 := by rw [hcDot]; decide
    prog_branch_true
    have hc1Lt : cIdx + 1 < bs.length := hNextNe0 (by rw [hcDot]; decide)
    have hDrop1 : bs.drop (cIdx + 1) = bs[cIdx + 1] :: bs.drop (cIdx + 2) :=
      List.drop_eq_getElem_cons hc1Lt
    have hPure111 : floatscanPure muslF128Ops (bs.drop pos) prec pok =
        (let rf := decfloatSkipFracZeros bs[cIdx + 1] 0#64 false (bs.drop (cIdx + 2))
         let initSt : DecParseState :=
           { arr := List.replicate 2048 0#32, k := 0, j := 0, dc := 0#64, lrp := rf.2.2.1,
             lnz := 0#32, gotdig := rf.2.2.2, gotrad := true, c := rf.1,
             consumed := (cIdx + 1 + 1 - cIdx) + rf.2.1 }
         let stEnd := decfloatParseDigits initSt (bs.drop (cIdx + 1 + 1 + rf.2.1))
         let dr := decfloatAfterParse muslF128Ops stEnd (bs.drop (cIdx + 1)) bits emin sign pok
         { dr with consumed := (cIdx - pos) + dr.consumed }) := by
      rw [hPureEq]; simp only [ite_eq_left hcDot, hDrop1]
      have h1 : 1 + 0 + ((decfloatSkipFracZeros bs[cIdx + 1] 0#64 false (bs.drop (cIdx + 2))).2.1 + 1) =
          cIdx + 1 + 1 - cIdx + (decfloatSkipFracZeros bs[cIdx + 1] 0#64 false (bs.drop (cIdx + 2))).2.1 := by omega
      have h2 : List.drop ((decfloatSkipFracZeros bs[cIdx + 1] 0#64 false (bs.drop (cIdx + 2))).2.1 + 1)
            (bs[cIdx + 1] :: bs.drop (cIdx + 2)) =
          bs.drop (cIdx + 1 + 1 + (decfloatSkipFracZeros bs[cIdx + 1] 0#64 false (bs.drop (cIdx + 2))).2.1) := by
        rw [← hDrop1, List.drop_drop]; congr 1; omega
      rw [h1, h2]
    refine AtomSep.Entails.trans ?_
      (wp_b111_afterDot (pos := pos) (cIdx := cIdx) (curIdx := cIdx + 1)
        (prec := prec) (pok := pok) (bits := bits) (emin := emin) (sign := sign)
        (gotdig := false) (bs48 := bs48) (arr0 := arr0)
        hValid hPrecLe hBits hEmin hSign hPosLe (by omega) hc1Lt hbs48 harr0
        (by simp) hPure111 hPhase2)
    refine AtomSep.Entails.trans ?_ (sepConj_elim_right (□ emp) _)
    sep_perm
  · have hcNeDot32 : bs[cIdx].zeroExtend 32 ≠ 0x2e#32 := by
      intro h; apply hcDot; have := congrArg (BitVec.truncate 8) h; simpa using this
    prog_branch_false
    prog_steps_block
    prog_steps_block
    rw [ptsTo_encodeLE_w32_eq, ptsTo_encodeLE_w32_eq, ptsTo_encodeLE_w32_eq]
    have hPure122 : floatscanPure muslF128Ops (bs.drop pos) prec pok =
        (let initSt : DecParseState :=
           { arr := List.replicate 2048 0#32, k := 0, j := 0, dc := 0#64, lrp := 0#64,
             lnz := 0#32, gotdig := false, gotrad := false, c := bs[cIdx],
             consumed := cIdx + 1 - cIdx }
         let stEnd := decfloatParseDigits initSt (bs.drop (cIdx + 1))
         let dr := decfloatAfterParse muslF128Ops stEnd (bs.drop (cIdx + 1)) bits emin sign pok
         { dr with consumed := (cIdx - pos) + dr.consumed }) := by
      rw [hPureEq]; simp only [ite_eq_right hcDot, List.drop_zero]
      have h1 : 1 + 0 + 0 = cIdx + 1 - cIdx := by omega
      rw [h1]
    refine AtomSep.Entails.trans ?_
      (wp_b122_decEntry (pos := pos) (cIdx := cIdx) (curIdx := cIdx + 1)
        (prec := prec) (pok := pok) (bits := bits) (emin := emin) (sign := sign)
        (c := bs[cIdx]) (lrp := 0#64) (gotdig := false) (gotrad := false)
        (bs48 := bs48) (arr0 := arr0)
        hValid hPrecLe hBits hEmin hSign hPosLe (by omega) (by omega) hNextNe0
        hbs48 harr0 (by simp) (by simp) hPure122 hPhase2)
    refine AtomSep.Entails.trans ?_ (sepConj_elim_right (□ emp) _)
    sep_perm

/-- `B47..B51` (`bDecZero`): leading-`'0'` decimal entry from `wp_floatscan_prefix` (after
    determining the second byte is not `'x'`/`'X'`). -/
private theorem wp_bDecZero {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {pos cIdx : Nat} {shcnt : BitVec 64}
    {oldErrno prec pok bits emin sign : BitVec 32} {dq : Dfrac}
    (hValid : ShStringValid bufPtr bs pos)
    (hc1 : cIdx + 1 < bs.length)
    (hPrecLe : prec.toNat ≤ 2)
    (hBits : bits = floatscanBits prec.toNat)
    (hEmin : emin = floatscanEmin prec.toNat)
    (hSign : sign = 1#32 ∨ sign = -1#32)
    (hPureEq : floatscanPure muslF128Ops (bs.drop pos) prec pok =
      let dr := decfloatPure muslF128Ops (bs.drop (cIdx + 1)) 0x30#8 bits emin sign pok
      { dr with consumed := (cIdx - pos) + dr.consumed })
    (hPosLe : pos ≤ cIdx)
    (hPhase2 : Phase2Handoff onExit symAddr fPtr bufPtr tp bs ab pos shcnt oldErrno prec pok dq) :
    (allocaRes floatscan_l2.allocas ab ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
     shFileMem fPtr (bufPtr + BitVec.ofNat 64 (cIdx + 2)) 0xffffffffffffffff#64
       bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
     ptsTo bufPtr dq bs ∗
     floatscanRodataMem symAddr) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗
          floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets))
        bDecZero
        [.int .w64 fPtr, .int .w64 (pok.zeroExtend 64),
         .int .w64 (if prec = 0#32 then 0#64 else 1#64),
         .int .w64 (bits.zeroExtend 64), .int .w64 (emin.zeroExtend 64),
         .int .w64 (sign.zeroExtend 64)]
        (fun rets => |==> floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets) (some dq) := by
  dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
  rw [allocaRes_floatscan_eq]
  have hJoin12 : (ptsToUninit (ab 0 + 12#64) 4 ∗ ptsToUninit (ab 0 + 16#64) 4) ⊢
      ptsToUninit (ab 0 + 12#64) 8 :=
    ptsToUninit_join (by rw [BitVec.add_assoc]; rfl)
  have hSplit : ptsToUninit (ab 0) 8272 ⊢
      ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 4#64) 4 ∗ ptsToUninit (ab 0 + 8#64) 4 ∗
      ptsToUninit (ab 0 + 12#64) 8 ∗ ptsToUninit (ab 0 + 20#64) 12 ∗
      ptsToUninit (ab 0 + 32#64) 4 ∗ ptsToUninit (ab 0 + 36#64) 12 ∗
      ptsToUninit (ab 0 + 48#64) 16 ∗ ptsToUninit (ab 0 + 64#64) 4 ∗
      ptsToUninit (ab 0 + 68#64) 4 ∗ ptsToUninit (ab 0 + 72#64) 8192 ∗
      ptsToUninit (ab 0 + 8264#64) 8 := by
    refine AtomSep.Entails.trans (floatscanAlloca_split (ab 0)) ?_
    refine AtomSep.Entails.trans (by sep_perm : _ ⊢
        (ptsToUninit (ab 0 + 12#64) 4 ∗ ptsToUninit (ab 0 + 16#64) 4) ∗ _) ?_
    refine AtomSep.Entails.trans (sepConj_mono hJoin12 (Entails.refl _)) ?_
    sep_perm
  refine AtomSep.Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0) 8272 ∗ _) ?_
  refine AtomSep.Entails.trans (sepConj_mono hSplit (Entails.refl _)) ?_
  unfold shFileMem
  prog_enter
  prog_steps_block
  prog_steps_block
  rw [ptsTo_encodeLE_w32_eq, ptsTo_encodeLE_w64_eq, bv64_add_ofNat_sub_one' bufPtr (by omega)]
  have hSub2 : cIdx + 2 - 1 = cIdx + 1 := by omega
  rw [hSub2]
  prog_steps_block
  refine AtomSep.Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 72#64) 8192 ∗ _)
    (fs_wpOps_call_elim_uninit
      (ab 0 + 72#64) 8192 _ (h := fun xBytes hxBytes => ?_))
  change (ptsTo (ab 0 + 72#64) .full xBytes ∗ _) ⊢ _
  refine AtomSep.Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 72#64) .full xBytes ∗ _) ?_
  refine AtomSep.Entails.trans (sepConj_mono (ptsTo_to_ptsToWords32 (n := 2048) hxBytes) (Entails.refl _)) ?_
  refine AtomSep.Entails.trans (by sep_perm : _ ⊢ (∃ₛ arr0, ⌜arr0.length = 2048⌝ ∗ ptsToWords32 (ab 0 + 72#64) arr0) ∗ _) ?_
  rw [sepExists_sepConj_left]
  apply sepExists_elim; intro arr0
  refine AtomSep.Entails.trans (by sep_perm : _ ⊢ ⌜arr0.length = 2048⌝ ∗ _) ?_
  apply pure_sepConj_elim_left; intro harr0
  fs_call_emp (floatscanEnvCtx_calls_floatsitf symAddr fPtr bufPtr tp bs)
  unpack_v128_ret z0
  ipm enter as [pure hz0, hRest]
  have hz0' : z0 = f128Zero := by simpa [f128OfInt32_zero_eq] using hz0
  subst hz0'
  ipm exit
  prog_steps_block
  have hNe : bufPtr + BitVec.ofNat 64 (cIdx + 1) ≠ 0xffffffffffffffff#64 :=
    hValid.addr_ne_neg1 (by omega)
  prog_branch_false
  prog_steps_block
  rw [ptsTo_encodeLE_w128_eq, ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one]
  have hPrecTrunc : ((if prec = 0#32 then 0#64 else 1#64) : BitVec 64).truncate 32 =
      if prec = 0#32 then 0#32 else 1#32 := by by_cases hp : prec = 0#32 <;> simp [hp]
  rw [hPrecTrunc]
  rw [decfloatPure_eq_afterParse] at hPureEq
  have hDrop1 : bs.drop (cIdx + 1) = bs[cIdx + 1] :: bs.drop (cIdx + 2) :=
    List.drop_eq_getElem_cons hc1
  by_cases hc0 : bs[cIdx + 1] = 0x30#8
  · have hc0_32 : bs[cIdx + 1].zeroExtend 32 = 0x30#32 := by rw [hc0]; decide
    prog_branch_true
    have hc2Lt : cIdx + 2 < bs.length := shString_next_lt hValid.1 hc1 (by rw [hc0]; decide)
    have hStep : decfloatSkipZeros 0x30#8 false (bs.drop (cIdx + 1)) =
        (let r1 := decfloatSkipZeros 0x30#8 true (bs.drop (cIdx + 2))
         (r1.1, r1.2.1 + 1, r1.2.2)) := by
      rw [hDrop1, decfloatSkipZeros]; simp only [hc0, ↓reduceIte]
    have hGdTrue : (decfloatSkipZeros 0x30#8 true (bs.drop (cIdx + 2))).2.2 = true :=
      decfloatSkipZeros_gotdig_true (bs.drop (cIdx + 2)) 0x30#8
    have hPure107 : floatscanPure muslF128Ops (bs.drop pos) prec pok =
        (let r1 := decfloatSkipZeros 0x30#8 true (bs.drop (cIdx + 2))
         let r2 :=
           if r1.1 = 0x2e#8 then
             match bs.drop (cIdx + 2 + r1.2.1) with
             | [] => (r1.1, 0, 0#64, true, true)
             | b :: rest =>
               let rf := decfloatSkipFracZeros b 0#64 true rest
               (rf.1, rf.2.1 + 1, rf.2.2.1, rf.2.2.2, true)
           else
             (r1.1, 0, 0#64, true, false)
         let initSt : DecParseState :=
           { arr := List.replicate 2048 0#32, k := 0, j := 0, dc := 0#64, lrp := r2.2.2.1,
             lnz := 0#32, gotdig := r2.2.2.2.1, gotrad := r2.2.2.2.2, c := r2.1,
             consumed := (cIdx + 2 - cIdx) + r1.2.1 + r2.2.1 }
         let stEnd := decfloatParseDigits initSt (bs.drop (cIdx + 2 + r1.2.1 + r2.2.1))
         let dr := decfloatAfterParse muslF128Ops stEnd (bs.drop (cIdx + 1)) bits emin sign pok
         { dr with consumed := (cIdx - pos) + dr.consumed }) := by
      rw [hPureEq, hStep]
      have hDropEq : (bs.drop (cIdx + 1)).drop
          ((decfloatSkipZeros 0x30#8 true (bs.drop (cIdx + 2))).2.1 + 1) =
          bs.drop (cIdx + 2 + (decfloatSkipZeros 0x30#8 true (bs.drop (cIdx + 2))).2.1) := by
        rw [List.drop_drop]; congr 1; omega
      have hC2 : 1 + ((decfloatSkipZeros 0x30#8 true (bs.drop (cIdx + 2))).2.1 + 1) =
          cIdx + 2 - cIdx + (decfloatSkipZeros 0x30#8 true (bs.drop (cIdx + 2))).2.1 := by omega
      simp only []; rw [hGdTrue, hDropEq, hC2]
      by_cases hd : (decfloatSkipZeros 0x30#8 true (bs.drop (cIdx + 2))).1 = 0x2e#8
      · simp only [ite_eq_left hd]
        cases hdd : bs.drop (cIdx + 2 + (decfloatSkipZeros 0x30#8 true (bs.drop (cIdx + 2))).2.1) with
        | nil =>
          have hDrop0 : List.drop 0 ([] : List (BitVec 8)) =
              bs.drop (cIdx + 2 + (decfloatSkipZeros 0x30#8 true (bs.drop (cIdx + 2))).2.1 + 0) := by
            rw [List.drop_zero, Nat.add_zero, hdd]
          rw [hDrop0]
        | cons b rest =>
          have hDrop2 : List.drop ((decfloatSkipFracZeros b 0#64 true rest).2.1 + 1) (b :: rest) =
              bs.drop (cIdx + 2 + (decfloatSkipZeros 0x30#8 true (bs.drop (cIdx + 2))).2.1 +
                ((decfloatSkipFracZeros b 0#64 true rest).2.1 + 1)) := by
            rw [← hdd, List.drop_drop]
          rw [hDrop2]
      · simp only [ite_eq_right hd, List.drop_zero, Nat.add_zero]
    refine AtomSep.Entails.trans ?_
      (wp_b107_skipZeros hValid hPrecLe hBits hEmin hSign hPosLe harr0 hPhase2
        (bs.length - (cIdx + 2)) (cIdx + 2) rfl (by omega) hc2Lt hPure107)
    refine AtomSep.Entails.trans ?_ (sepConj_elim_right (□ emp) _)
    unfold shFileMem; sep_perm
  · have hc0_32 : bs[cIdx + 1].zeroExtend 32 ≠ 0x30#32 := by
      intro h; apply hc0; have := congrArg (BitVec.truncate 8) h; simpa using this
    prog_branch_false
    prog_steps_block
    have hStep : decfloatSkipZeros 0x30#8 false (bs.drop (cIdx + 1)) = (bs[cIdx + 1], 1, true) := by
      rw [hDrop1, decfloatSkipZeros]; simp only [↓reduceIte]
      cases hdrop2 : bs.drop (cIdx + 2) with
      | nil => simp [decfloatSkipZeros]
      | cons _ _ => simp [decfloatSkipZeros, hc0]
    have hPure109 : floatscanPure muslF128Ops (bs.drop pos) prec pok =
        (let r2 :=
           if bs[cIdx + 1] = 0x2e#8 then
             match bs.drop (cIdx + 2) with
             | [] => (bs[cIdx + 1], 0, 0#64, true, true)
             | b :: rest =>
               let rf := decfloatSkipFracZeros b 0#64 true rest
               (rf.1, rf.2.1 + 1, rf.2.2.1, rf.2.2.2, true)
           else
             (bs[cIdx + 1], 0, 0#64, true, false)
         let initSt : DecParseState :=
           { arr := List.replicate 2048 0#32, k := 0, j := 0, dc := 0#64, lrp := r2.2.2.1,
             lnz := 0#32, gotdig := r2.2.2.2.1, gotrad := r2.2.2.2.2, c := r2.1,
             consumed := (cIdx + 2 - cIdx) + r2.2.1 }
         let stEnd := decfloatParseDigits initSt (bs.drop (cIdx + 2 + r2.2.1))
         let dr := decfloatAfterParse muslF128Ops stEnd (bs.drop (cIdx + 1)) bits emin sign pok
         { dr with consumed := (cIdx - pos) + dr.consumed }) := by
      rw [hPureEq, hStep]
      have hDropEq : (bs.drop (cIdx + 1)).drop 1 = bs.drop (cIdx + 2) := by
        rw [List.drop_drop]
      have hC2 : 1 + 1 = cIdx + 2 - cIdx := by omega
      simp only []; rw [hDropEq, hC2]
      by_cases hd : bs[cIdx + 1] = 0x2e#8
      · simp only [ite_eq_left hd]
        cases hdd : bs.drop (cIdx + 2) with
        | nil =>
          have hDrop0 : List.drop 0 ([] : List (BitVec 8)) = bs.drop (cIdx + 2 + 0) := by
            rw [List.drop_zero, Nat.add_zero, hdd]
          rw [hDrop0]
        | cons b rest =>
          have hDrop2 : List.drop ((decfloatSkipFracZeros b 0#64 true rest).2.1 + 1) (b :: rest) =
              bs.drop (cIdx + 2 + ((decfloatSkipFracZeros b 0#64 true rest).2.1 + 1)) := by
            rw [← hdd, List.drop_drop]
          rw [hDrop2]
      · simp only [ite_eq_right hd, List.drop_zero, Nat.add_zero]
    have hNextNe0 : bs[cIdx + 1] ≠ 0#8 → cIdx + 2 < bs.length :=
      fun hne => shString_next_lt hValid.1 hc1 hne
    refine AtomSep.Entails.trans ?_
      (wp_b109_afterZeros (pos := pos) (cIdx := cIdx) (curIdx := cIdx + 2)
        (prec := prec) (pok := pok) (bits := bits) (emin := emin) (sign := sign)
        (c := bs[cIdx + 1]) (arr0 := arr0)
        hValid hPrecLe hBits hEmin hSign hPosLe (by omega) (by omega) hNextNe0
        harr0 hPure109 hPhase2)
    refine AtomSep.Entails.trans ?_ (sepConj_elim_right (□ emp) _)
    unfold shFileMem; sep_perm

/-- Complete Phase 1 theorem for musl `__floatscan`: executes from `bEntry = 0` through `prec`
    switch, whitespace skip, `±` sign, `inf`/`nan`/`0x` (`hexfloat` tail-call), `decfloat`
    leading-zero skip, base-`10^9` digit ingestion, `scanexp`, overflow/underflow/small/mid fast
    paths, and partial-limb padding (`B168..B177`), handing off directly to Phase 2
    (`DecfloatScale.decfloatScale_wp`) at `bStripZeros = 187`. -/
public theorem wp_floatscan_phase1 {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64}
    {pos : Nat} {shcnt prec64 pok64 : BitVec 64} {oldErrno : BitVec 32} {dq : Dfrac}
    (hValid : ShStringValid bufPtr bs pos)
    (hPhase2 : ∀ (arrP : List (BitVec 32)) (kP : Nat) (rp64 kP64 : BitVec 64)
      (bits emin sign : BitVec 32) (consAfter : Nat),
      let prec := prec64.truncate 32
      let pok := pok64.truncate 32
      DecfloatPhase2Pre arrP kP (rp64.truncate 32) bits emin sign →
      rp64.msb = (rp64.truncate 32).msb →
      kP64.truncate 32 = BitVec.ofNat 32 kP →
      pos + consAfter < bs.length →
      floatscanPure muslF128Ops (bs.drop pos) prec pok =
        (let t := decfloatTail muslF128Ops arrP kP (rp64.truncate 32) bits emin sign
         { retVal := t.1, consumed := consAfter, errnoOpt := t.2, didResetShlim := false }) →
      (⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
       decfloatScaleStack (ab 0) bits arrP ∗
       (|==> decfloatRoundCarryStack (ab 0) bits emin sign) ∗
       floatscanRodataMem symAddr ∗
       tpidrOwn .discarded tp ∗
       ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
       shFileMem fPtr (bufPtr + BitVec.ofNat 64 (pos + consAfter)) 0xffffffffffffffff#64
         bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
       ptsTo bufPtr dq bs) ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
          (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗
            floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets))
          bStripZeros [.int .w64 rp64, .int .w64 kP64]
          (fun rets => |==> floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets)) :
    (allocaRes floatscan_l2.allocas ab ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
     shFileMem fPtr (bufPtr + BitVec.ofNat 64 pos) 0xffffffffffffffff#64
       bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
     ptsTo bufPtr dq bs ∗
     floatscanRodataMem symAddr) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗
          floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno (prec64.truncate 32) (pok64.truncate 32) dq rets))
        bEntry [.int .w64 fPtr, .int .w64 prec64, .int .w64 pok64]
        (fun rets => |==> floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno (prec64.truncate 32) (pok64.truncate 32) dq rets) (some dq) :=
  wp_floatscan_prefix hValid
    (fun _cIdx hc _bits _emin _sign hPrecLe hBits hEmin hSign hNe0 hPureEq hPosLe =>
      wp_bDecNonZero hValid hc hPrecLe hBits hEmin hSign hNe0 hPureEq hPosLe hPhase2)
    (fun _cIdx hc1 _bits _emin _sign hPrecLe hBits hEmin hSign _ _ hPureEq hPosLe =>
      wp_bDecZero hValid hc1 hPrecLe hBits hEmin hSign hPureEq hPosLe hPhase2)

end VerifiedLibraries.Musl.Floatscan
