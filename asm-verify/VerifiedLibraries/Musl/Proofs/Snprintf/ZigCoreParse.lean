/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigCoreEnv
public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigCorePass1

import ProofLib.Arm64.V5.Arm64Bridge
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Proofs.Snprintf.ZigCoreEpilogue
import VerifiedLibraries.Musl.Proofs.Snprintf.ZigRodataLemmas
import VerifiedLibraries.Musl.Generated.ZigSnprintfPrintfCoreV4

/-!
# Pass-2 Prologue, Exit, Literal/`%%` Scan, Directive Parser, & Arm Dispatch for `printf_core`
(`VerifiedLibraries.Musl.Proofs.Snprintf.ZigCoreParse`)

ProofLib V5 (`MidProg`) Pass-2 (`f ≠ 0`) building blocks for Zig 0.17.1 / musl 1.2.5 `printf_core`
(`zigPrintfCoreAtom`), composing the shared `CoreAnyWpBlk` parser lemmas in `ZigCorePass1.lean`
with Pass-2 external calls (`__fwritex`, `pop_arg`), inline AAPCS64 `va_arg(ap, int)` for dynamic
`*` width and `.*` precision, and the jump-table switch into the 7 conversion arms (`bArmInt`,
`bArmUint`, `bArmPtr`, `bArmHex`, `bArmOct`, `bArmChar`, `bArmStr`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Snprintf.Zig

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.ZigSnprintfPrintfCoreV4

/-! ## 1. Pure Helpers, Arm Target Table, & `pop_arg` Narrowing Bridge -/

/-- Effective flags after applying `*` width sign normalization (`LEFT_ADJ` set when negative). -/
@[expose] public def fmtNormFlags (fl : FmtFlags) : FmtFlags :=
  if fl.leftAdj then { fl with zeroPad := false } else fl

/-- Exact `(BlockId, List Val)` arm handoff produced by `bSwitch` (`b93`) for every non-`%%`
    conversion, definitionally matching `ZigCoreInt`, `ZigCoreHexOct`, and `ZigCoreCharStr`. -/
@[expose] public def coreParseArmTarget (conv : FmtConv) (cnt : Nat) (fAddr sPtr fp : BitVec 64)
    (v8 : BitVec 128) (cntRem : BitVec 64) (flEff : FmtFlags) (xp : Bool)
    (w : Nat) (pVal : BitVec 32) : BlockId × List Val :=
  let flNorm := fmtNormFlags flEff
  let flNoZero := { flEff with zeroPad := false }.toMask
  match conv with
  | .d | .i =>
    (bArmInt,
      [Val.int .w64 coreMagic10, Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr,
       Val.int .w64 sPtr, Val.int .w64 fp, Val.v128 v8, Val.int .w64 cntRem,
       Val.int .w64 (flNorm.toMask.zeroExtend 64), Val.int .w64 (if xp then 1#64 else 0#64),
       Val.int .w64 (BitVec.ofNat 64 w), Val.int .w64 (pVal.zeroExtend 64)])
  | .u =>
    (bArmUint,
      [Val.int .w64 coreMagic10, Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr,
       Val.int .w64 sPtr, Val.int .w64 fp, Val.v128 v8, Val.int .w64 cntRem,
       Val.int .w64 (flNorm.toMask.zeroExtend 64), Val.int .w64 (if xp then 1#64 else 0#64),
       Val.int .w64 (BitVec.ofNat 64 w), Val.int .w64 (pVal.zeroExtend 64)])
  | .x | .X =>
    (bArmHex,
      [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr, Val.int .w64 sPtr, Val.int .w64 fp,
       Val.v128 v8, Val.int .w64 cntRem, Val.int .w64 (flNorm.toMask.zeroExtend 64),
       Val.int .w64 (if xp then 1#64 else 0#64), Val.int .w64 (conv.toByte.zeroExtend 64),
       Val.int .w64 (BitVec.ofNat 64 w), Val.int .w64 (pVal.zeroExtend 64)])
  | .p =>
    (bArmPtr,
      [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr, Val.int .w64 sPtr, Val.int .w64 fp,
       Val.v128 v8, Val.int .w64 cntRem, Val.int .w64 (flNorm.toMask.zeroExtend 64),
       Val.int .w64 (if xp then 1#64 else 0#64),
       Val.int .w64 (BitVec.ofNat 64 w), Val.int .w64 (pVal.zeroExtend 64)])
  | .o =>
    (bArmOct,
      [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr, Val.int .w64 sPtr, Val.int .w64 fp,
       Val.v128 v8, Val.int .w64 cntRem, Val.int .w64 (flNorm.toMask.zeroExtend 64),
       Val.int .w64 (if xp then 1#64 else 0#64),
       Val.int .w64 (BitVec.ofNat 64 w), Val.int .w64 (pVal.zeroExtend 64)])
  | .c =>
    (bArmChar,
      [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr, Val.int .w64 sPtr,
       Val.int .w64 (flNoZero.zeroExtend 64), Val.int .w64 fp, Val.v128 v8,
       Val.int .w64 cntRem, Val.int .w64 (BitVec.ofNat 64 w)])
  | .s =>
    (bArmStr,
      [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr, Val.int .w64 sPtr,
       Val.int .w64 (flNoZero.zeroExtend 64), Val.int .w64 fp, Val.v128 v8,
       Val.int .w64 cntRem, Val.int .w64 (BitVec.ofNat 64 w), Val.int .w64 (pVal.zeroExtend 64)])
  | .e | .E | .f | .F | .g | .G =>
    (102,
      [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr, Val.int .w64 sPtr,
       Val.int .w64 (flNoZero.zeroExtend 64), Val.int .w64 fp, Val.v128 v8,
       Val.int .w64 (flNorm.toMask.zeroExtend 64), Val.int .w64 (if xp then 1#64 else 0#64),
       Val.int .w64 (conv.toByte.zeroExtend 64), Val.int .w64 (BitVec.ofNat 64 w),
       Val.int .w64 (pVal.zeroExtend 64)])
  | .percent => (bLoop, [])

/-- Exact `popArgNarrow` value produced by `pop_arg(arg, zigConvArgType s.length s.conv, ap)`
    for every valid conversion. -/
public theorem popArgNarrow_spec_eq (s : FmtSpec) (hNotPct : s.conv ≠ .percent)
    (hSyn : FmtSpecSyntaxValid s) (precOpt : Option Nat) (valMem : FmtArgMem)
    (hVal : FmtConvValValid s.conv precOpt valMem) :
    let v := popArgNarrow ((zigConvArgType s.length s.conv).zeroExtend 32) valMem.rawVal
    match s.conv with
    | .d | .i => v = s.length.narrowSigned valMem.toArg.asInt64
    | .u | .x | .X | .o => v = s.length.narrowUnsigned valMem.toArg.asInt64
    | .p => v = valMem.toArg.asInt64
    | .c => ∃ x, valMem = .int x ∧ v = (x.truncate 32).signExtend 64
    | .s => v = valMem.rawVal
    | .e | .E | .f | .F | .g | .G | .percent => True := by
  unfold FmtSpecSyntaxValid at hSyn
  unfold FmtConvValValid at hVal
  cases hc : s.conv with
  | percent => exact absurd hc hNotPct
  | e | E | f | F | g | G => trivial
  | d =>
    rw [hc] at hSyn hVal
    cases valMem with
    | int x =>
      cases hl : s.length with
      | L => rw [hl] at hSyn; exact absurd (hSyn.1 (Or.inr (Or.inr (Or.inr rfl)))) (by decide)
      | _ =>
        simp [zigConvArgType, popArgNarrow, FmtLength.narrowSigned, FmtArgMem.rawVal,
          FmtArgMem.toArg, FmtArg.asInt64, BitVec.zeroExtend]
    | str _ _ _ _ | nullStr | f64 _ | f128 _ => cases hVal
  | i =>
    rw [hc] at hSyn hVal
    cases valMem with
    | int x =>
      cases hl : s.length with
      | L => rw [hl] at hSyn; exact absurd (hSyn.1 (Or.inr (Or.inr (Or.inr rfl)))) (by decide)
      | _ =>
        simp [zigConvArgType, popArgNarrow, FmtLength.narrowSigned, FmtArgMem.rawVal,
          FmtArgMem.toArg, FmtArg.asInt64, BitVec.zeroExtend]
    | str _ _ _ _ | nullStr | f64 _ | f128 _ => cases hVal
  | u =>
    rw [hc] at hSyn hVal
    cases valMem with
    | int x =>
      cases hl : s.length with
      | L => rw [hl] at hSyn; exact absurd (hSyn.1 (Or.inr (Or.inr (Or.inr rfl)))) (by decide)
      | _ =>
        simp [zigConvArgType, popArgNarrow, FmtLength.narrowUnsigned, FmtArgMem.rawVal,
          FmtArgMem.toArg, FmtArg.asInt64, BitVec.zeroExtend]
    | str _ _ _ _ | nullStr | f64 _ | f128 _ => cases hVal
  | x =>
    rw [hc] at hSyn hVal
    cases valMem with
    | int x =>
      cases hl : s.length with
      | L => rw [hl] at hSyn; exact absurd (hSyn.1 (Or.inr (Or.inr (Or.inr rfl)))) (by decide)
      | _ =>
        simp [zigConvArgType, popArgNarrow, FmtLength.narrowUnsigned, FmtArgMem.rawVal,
          FmtArgMem.toArg, FmtArg.asInt64, BitVec.zeroExtend]
    | str _ _ _ _ | nullStr | f64 _ | f128 _ => cases hVal
  | X =>
    rw [hc] at hSyn hVal
    cases valMem with
    | int x =>
      cases hl : s.length with
      | L => rw [hl] at hSyn; exact absurd (hSyn.1 (Or.inr (Or.inr (Or.inr rfl)))) (by decide)
      | _ =>
        simp [zigConvArgType, popArgNarrow, FmtLength.narrowUnsigned, FmtArgMem.rawVal,
          FmtArgMem.toArg, FmtArg.asInt64, BitVec.zeroExtend]
    | str _ _ _ _ | nullStr | f64 _ | f128 _ => cases hVal
  | o =>
    rw [hc] at hSyn hVal
    cases valMem with
    | int x =>
      cases hl : s.length with
      | L => rw [hl] at hSyn; exact absurd (hSyn.1 (Or.inr (Or.inr (Or.inr rfl)))) (by decide)
      | _ =>
        simp [zigConvArgType, popArgNarrow, FmtLength.narrowUnsigned, FmtArgMem.rawVal,
          FmtArgMem.toArg, FmtArg.asInt64, BitVec.zeroExtend]
    | str _ _ _ _ | nullStr | f64 _ | f128 _ => cases hVal
  | p =>
    rw [hc] at hSyn hVal
    have hl : s.length = .none := hSyn.1 (Or.inr (Or.inr (Or.inl rfl)))
    cases valMem with
    | int x =>
      simp [hl, zigConvArgType, popArgNarrow, FmtArgMem.rawVal, FmtArgMem.toArg, FmtArg.asInt64]
    | nullStr =>
      simp [hl, zigConvArgType, popArgNarrow, FmtArgMem.rawVal, FmtArgMem.toArg, FmtArg.asInt64]
    | str _ _ _ _ | f64 _ | f128 _ => cases hVal
  | c =>
    rw [hc] at hSyn hVal
    have hl : s.length = .none := hSyn.1 (Or.inl rfl)
    cases valMem with
    | int x =>
      exact ⟨x, rfl, by simp [hl, zigConvArgType, popArgNarrow, FmtArgMem.rawVal]⟩
    | str _ _ _ _ | nullStr | f64 _ | f128 _ => cases hVal
  | s =>
    rw [hc] at hSyn hVal
    have hl : s.length = .none := hSyn.1 (Or.inr (Or.inl rfl))
    simp [hl, zigConvArgType, popArgNarrow]

private theorem fmtFlags_or_leftAdj (fl : FmtFlags) :
    (fl.toMask ||| 0x2000#32) = ({ fl with leftAdj := true }).toMask := by
  cases fl with
  | mk alt zeroPad leftAdj spacePos signPos =>
    cases alt <;> cases zeroPad <;> cases leftAdj <;> cases spacePos <;> cases signPos <;> decide

private theorem fmtFlags_norm_csel (fl : FmtFlags) :
    (if (fl.toMask &&& 0x2000#32 == 0#32) = true then fl.toMask
     else fl.toMask &&& 0xfffeffff#32) = (fmtNormFlags fl).toMask := by
  cases fl with
  | mk alt zeroPad leftAdj spacePos signPos =>
    cases alt <;> cases zeroPad <;> cases leftAdj <;> cases spacePos <;> cases signPos <;> decide

private theorem sepExists_sepConj_elim_left {α : Sort _} {Φ : α → SepProp} {F Q : SepProp}
    (h : ∀ x, (Φ x ∗ F) ⊢ Q) : ((∃ₛ x, Φ x) ∗ F) ⊢ Q := by
  rw [AtomSep.sepExists_sepConj_left]; exact sepExists_elim h

private theorem ptsTo_split_slice {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off len : Nat} (hBounds : off + len ≤ bs.length) (hLen : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs ⊢
      ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) ∗
      (ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) -∗ ptsTo base dq bs) := by
  have hEq1 : bs = bs.take off ++ ((bs.drop off).take len ++ bs.drop (off + len)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have h1 := ptsTo_append (addr := base) (dq := dq) (bs1 := bs.take off)
    (bs2 := (bs.drop off).take len ++ bs.drop (off + len))
    (by simp only [List.length_take, List.length_append, List.length_drop]; omega)
  rw [← hEq1] at h1
  have hTakeOffLen : (bs.take off).length = off := List.length_take_of_le (by omega)
  rw [hTakeOffLen] at h1
  have h2 := ptsTo_append (addr := base + BitVec.ofNat 64 off) (dq := dq)
    (bs1 := (bs.drop off).take len) (bs2 := bs.drop (off + len))
    (by rw [List.length_take, List.length_drop, List.length_drop]; omega)
  rw [h2] at h1
  refine Entails.trans (Entails.of_eq h1) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) ∗
    (ptsTo base dq (bs.take off) ∗
     ptsTo (base + BitVec.ofNat 64 off + BitVec.ofNat 64 ((bs.drop off).take len).length) dq
       (bs.drop (off + len)))) ?_
  refine sepConj_mono (Entails.refl _) (sepImp_intro ?_)
  exact Entails.trans (by sep_perm : _ ⊢
    ptsTo base dq (bs.take off) ∗
    (ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) ∗
     ptsTo (base + BitVec.ofNat 64 off + BitVec.ofNat 64 ((bs.drop off).take len).length) dq
       (bs.drop (off + len)))) (Entails.of_eq h1.symm)

private theorem close_slice_wand {A B C D : SepProp} (h : (B ∗ C) ⊢ D) :
    (A ∗ (A -∗ B) ∗ C) ⊢ D :=
  Entails.trans (by sep_perm : _ ⊢ ((A -∗ B) ∗ A) ∗ C)
    (Entails.trans (sepConj_mono (sepImp_mp A B) (Entails.refl C)) h)

private theorem take_lit_pct_slice {allFmtZ litBs restZ : List (BitVec 8)} {off pctCount : Nat}
    (hDrop : allFmtZ.drop off = litBs ++ List.replicate (2 * pctCount) 0x25#8 ++ restZ) :
    (allFmtZ.drop off).take (litBs.length + pctCount) =
      litBs ++ List.replicate pctCount 0x25#8 := by
  rw [hDrop, List.append_assoc, List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.take_append,
    List.take_replicate, List.length_replicate, Nat.min_eq_left (by omega)]
  have hSub0 : pctCount - 2 * pctCount = 0 := by omega
  rw [hSub0, List.take_zero, List.append_nil]

private theorem bv32_signed_neg_props (w : BitVec 32) (hMsb : w.msb = true) (hNeMin : w ≠ 0x80000000#32) :
    (-w).toNat = w.toInt.natAbs ∧
    (-w).toNat < 2 ^ 31 ∧
    (-w).zeroExtend 64 = BitVec.ofNat 64 w.toInt.natAbs ∧
    w.toInt < 0 := by
  have hw := w.isLt
  have hwGe : 2 ^ 31 ≤ w.toNat := by
    have h := BitVec.msb_eq_decide (x := w); rw [hMsb] at h
    exact of_decide_eq_true h.symm
  have hwGt : 2 ^ 31 < w.toNat := by
    by_cases hEq : w.toNat = 2 ^ 31
    · exfalso; apply hNeMin; apply BitVec.eq_of_toNat_eq; exact hEq
    · omega
  have hNegToNat : (-w).toNat = 2 ^ 32 - w.toNat := by
    rw [BitVec.toNat_neg]; exact Nat.mod_eq_of_lt (by omega)
  have hToInt : w.toInt = (w.toNat : Int) - (2 ^ 32 : Int) := by
    unfold BitVec.toInt
    rw [ite_eq_right_iff.2 (fun h => by omega)]
    rfl
  have hNatAbs : w.toInt.natAbs = 2 ^ 32 - w.toNat := by omega
  have hZext : (-w).zeroExtend 64 = BitVec.ofNat 64 w.toInt.natAbs := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth, hNegToNat, BitVec.toNat_ofNat, hNatAbs,
      Nat.mod_eq_of_lt (by omega : 2 ^ 32 - w.toNat < 2 ^ 64)]
  exact ⟨by omega, by omega, hZext, by omega⟩

private theorem bv32_signed_nonneg_props (w : BitVec 32) (hMsb : w.msb = false) :
    w.toNat = w.toInt.toNat ∧
    w.toNat < 2 ^ 31 ∧
    w.zeroExtend 64 = BitVec.ofNat 64 w.toInt.toNat ∧
    ¬ (w.toInt < 0) := by
  have hw := w.isLt
  have hwLt : w.toNat < 2 ^ 31 := by
    have h := BitVec.msb_eq_decide (x := w); rw [hMsb] at h
    have hF := of_decide_eq_false h.symm
    omega
  have hToInt : w.toInt = (w.toNat : Int) := by
    unfold BitVec.toInt
    rw [ite_eq_left_iff.2 (fun h => absurd (by omega) h)]
  have hZext : w.zeroExtend 64 = BitVec.ofNat 64 w.toInt.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hToInt, Int.toNat_natCast,
      Nat.mod_eq_of_lt (by omega : w.toNat < 2 ^ 64)]
  exact ⟨by omega, hwLt, hZext, by omega⟩

private theorem bv64_shl32_ashr32 {n : Nat} (hn : n < 2 ^ 31) :
    (BitVec.ofNat 64 n <<< 32).sshiftRight 32 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  simp only [show ¬(64 ≤ i) by omega, decide_false, Bool.not_false, Bool.true_and]
  by_cases hlt : 32 + i < 64
  · rw [ite_eq_left_iff.2 (fun h => absurd hlt h), BitVec.getLsbD_shiftLeft]
    simp [hlt, hi, show ¬(32 + i < 32) by omega]
  · rw [ite_eq_right_iff.2 (fun h => absurd h hlt), BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft]
    simp only [show (63 : Nat) < 64 by decide, show ¬((63 : Nat) < 32) by decide,
      decide_true, decide_false, Bool.not_false, Bool.true_and,
      BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
    have h31 : n / 2 ^ 31 = 0 := Nat.div_eq_of_lt hn
    have hi32 : n / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [h31, hi32]

private theorem bv32_trunc_sext64 (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.signExtend 64 x) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  simp [hi, show i < 64 by omega]

private theorem bv64_extractLsb'_0_32 (v : BitVec 64) :
    v.extractLsb' 0 32 = v.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, hi]

private theorem va_gpr_arith {gprLen idx : Nat} (hLen : gprLen ≤ 8) (hIdx : idx < gprLen)
    (grTop : BitVec 64) :
    let grOffs : BitVec 32 := -BitVec.ofNat 32 (8 * (gprLen - idx))
    grOffs.msb = true ∧
    (BitVec.signExtend 64 grOffs &&& 0x80000000#64 == 0#64) = false ∧
    grOffs + 8#32 = -BitVec.ofNat 32 (8 * (gprLen - (idx + 1))) ∧
    ((evalOvfPred .addU .w32 grOffs 8#32 && (grOffs + 8#32 != 0#32)) = false) ∧
    grTop + grOffs.signExtend 64 =
      (grTop - BitVec.ofNat 64 (8 * gprLen)) + BitVec.ofNat 64 (8 * idx) := by
  dsimp only
  have hCases : gprLen - idx = 1 ∨ gprLen - idx = 2 ∨ gprLen - idx = 3 ∨ gprLen - idx = 4 ∨
      gprLen - idx = 5 ∨ gprLen - idx = 6 ∨ gprLen - idx = 7 ∨ gprLen - idx = 8 := by omega
  have hNext : gprLen - (idx + 1) = (gprLen - idx) - 1 := by omega
  rw [hNext]
  have hFour : (-BitVec.ofNat 32 (8 * (gprLen - idx))).msb = true ∧
      (BitVec.signExtend 64 (-BitVec.ofNat 32 (8 * (gprLen - idx))) &&& 0x80000000#64 == 0#64) = false ∧
      (-BitVec.ofNat 32 (8 * (gprLen - idx))) + 8#32 = -BitVec.ofNat 32 (8 * ((gprLen - idx) - 1)) ∧
      ((evalOvfPred .addU .w32 (-BitVec.ofNat 32 (8 * (gprLen - idx))) 8#32 &&
        ((-BitVec.ofNat 32 (8 * (gprLen - idx))) + 8#32 != 0#32)) = false) ∧
      (-BitVec.ofNat 32 (8 * (gprLen - idx))).signExtend 64 = -BitVec.ofNat 64 (8 * (gprLen - idx)) := by
    rcases hCases with h | h | h | h | h | h | h | h <;> rw [h] <;>
      exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  have hAddr : grTop + (-BitVec.ofNat 32 (8 * (gprLen - idx))).signExtend 64 =
      (grTop - BitVec.ofNat 64 (8 * gprLen)) + BitVec.ofNat 64 (8 * idx) := by
    rw [hFour.2.2.2.2]
    apply BitVec.eq_of_toNat_eq
    have hN : (-BitVec.ofNat 64 (8 * (gprLen - idx))).toNat = 2 ^ 64 - 8 * (gprLen - idx) := by
      rw [BitVec.toNat_neg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * (gprLen - idx) < 2 ^ 64)]
      exact Nat.mod_eq_of_lt (by omega)
    have hgt := grTop.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, hN, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8 * gprLen < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 * idx < 2 ^ 64)]
    omega
  exact ⟨hFour.1, hFour.2.1, hFour.2.2.1, hFour.2.2.2.1, hAddr⟩

private theorem va_stack_addr_add8 (stackBase : BitVec 64) {gprLen idx : Nat}
    (hGe : gprLen ≤ idx) :
    (stackBase + BitVec.ofNat 64 (8 * (idx - gprLen))) + 8#64 =
      stackBase + BitVec.ofNat 64 (8 * (idx + 1 - gprLen)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h8 : 8 * (idx - gprLen) + 8 = 8 * (idx + 1 - gprLen) := by omega
  rw [← Nat.add_mod, h8]

private theorem va_cursor_advance_gpr {apAddr grTop stackBase vrTop : BitVec 64} {vrOffs : BitVec 32}
    {gprLen idx : Nat} (hLen : gprLen ≤ 8) (hIdx : idx < gprLen) :
    (ptsToU64 apAddr .full stackBase ∗
     ptsToU64 (apAddr + 8#64) .full grTop ∗
     ptsToU64 (apAddr + 16#64) .full vrTop ∗
     ptsToU32 (apAddr + 24#64) .full (-BitVec.ofNat 32 (8 * (gprLen - (idx + 1)))) ∗
     ptsToU32 (apAddr + 28#64) .full vrOffs) ⊢
      VaListCursor apAddr grTop stackBase gprLen (idx + 1) vrTop vrOffs := by
  unfold VaListCursor
  simp only [show idx + 1 ≤ gprLen by omega, ↓reduceIte]
  exact pure_sepConj_intro_left hLen (Entails.refl _)

private theorem va_cursor_advance_stack {apAddr grTop stackBase vrTop : BitVec 64} {vrOffs : BitVec 32}
    {gprLen idx : Nat} (hLen : gprLen ≤ 8) (hGe : gprLen ≤ idx) :
    (ptsToU64 apAddr .full (stackBase + BitVec.ofNat 64 (8 * (idx + 1 - gprLen))) ∗
     ptsToU64 (apAddr + 8#64) .full grTop ∗
     ptsToU64 (apAddr + 16#64) .full vrTop ∗
     ptsToU32 (apAddr + 24#64) .full 0#32 ∗
     ptsToU32 (apAddr + 28#64) .full vrOffs) ⊢
      VaListCursor apAddr grTop stackBase gprLen (idx + 1) vrTop vrOffs := by
  unfold VaListCursor
  simp only [show ¬(idx + 1 ≤ gprLen) by omega, ↓reduceIte]
  exact pure_sepConj_intro_left hLen (Entails.refl _)

/-! ## 2. Pass-2 Prologue (`core_pass2_entry_ok`) & Exit (`core_pass2_exit_ok`) -/

/-- Pass-2 entry prologue (`bEntry` → `bLoop`), establishing `CoreLoopState`. -/
public theorem core_pass2_entry_ok {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaListCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fmtAddr nlArgAddr nlTypeAddr : BitVec 64} {fmtDq : Dfrac}
    {allFmtZ acc : List (BitVec 8)} {idx : Nat} {allMems : List FmtArgMem} {F : SepProp}
    (hLoop : (CoreLoopState symAddr sc vc ab fmtAddr nlArgAddr nlTypeAddr fmtDq allFmtZ acc idx allMems ∗ F) ⊢
      CoreWpBlk onExit symAddr sc vc ab post bLoop
        (coreLoopArgs 0 sc.fAddr fmtAddr 0 (ab 0 + 7856#64) coreInitV8)) :
    (allocaRes zigPrintfCore_l2.allocas ab ∗ printfCoreRodataMem symAddr ∗
      ptsTo fmtAddr fmtDq allFmtZ ∗ sc.fileOwn true acc ∗ vc.own idx ∗ fmtArgsMem allMems ∗ F) ⊢
      CoreWpBlk onExit symAddr sc vc ab post bEntry
        [Val.int .w64 sc.fAddr, Val.int .w64 fmtAddr, Val.int .w64 vc.apAddr,
         Val.int .w64 nlArgAddr, Val.int .w64 nlTypeAddr] := by
  refine Entails.trans (by sep_perm : _ ⊢
    printfCoreRodataMem symAddr ∗ allocaRes zigPrintfCore_l2.allocas ab ∗
      (ptsTo fmtAddr fmtDq allFmtZ ∗ sc.fileOwn true acc ∗ vc.own idx ∗ fmtArgsMem allMems ∗ F)) ?_
  refine core_entry_any_ok (ext := printfCoreEnvCtx symAddr sc vc)
    (fAddr := sc.fAddr) (fmtAddr := fmtAddr) (apAddr := vc.apAddr)
    (nlArgAddr := nlArgAddr) (nlTypeAddr := nlTypeAddr) ?_
  refine Entails.trans ?_ hLoop
  unfold CoreLoopState; sep_perm

/-- Pass-2 raw exit from `bLoop` on NUL (`*sPtr = 0#8`) returning `BitVec.ofNat 64 (cnt + l)`. -/
public theorem core_pass2_exit_raw_ok {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaListCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fmtAddr nlArgAddr nlTypeAddr fp : BitVec 64} {fmtDq : Dfrac} {v8 : BitVec 128}
    {cnt l off idx : Nat} {allFmtZ acc : List (BitVec 8)} {allMems : List FmtArgMem} {F : SepProp}
    (hFNe : sc.fAddr ≠ 0#64)
    (hNoOvf : cnt + l < 2 ^ 31)
    (hOff : off < allFmtZ.length)
    (hFmtLen : allFmtZ.length ≤ 2 ^ 64)
    (hNul : allFmtZ[off]'hOff = 0#8)
    (hPost : (CoreLoopState symAddr sc vc ab fmtAddr nlArgAddr nlTypeAddr fmtDq allFmtZ acc idx allMems ∗ F) ⊢
      post [Val.int .w64 (BitVec.ofNat 64 (cnt + l))]) :
    (CoreLoopState symAddr sc vc ab fmtAddr nlArgAddr nlTypeAddr fmtDq allFmtZ acc idx allMems ∗ F) ⊢
      CoreWpBlk onExit symAddr sc vc ab post bLoop
        (coreLoopArgs cnt sc.fAddr (fmtAddr + BitVec.ofNat 64 off) l fp v8) := by
  refine Entails.trans (by unfold CoreLoopState; sep_perm : _ ⊢
    CoreFrameLoop ab vc.apAddr nlArgAddr nlTypeAddr ∗ ptsTo fmtAddr fmtDq allFmtZ ∗
      (printfCoreRodataMem symAddr ∗ sc.fileOwn true acc ∗ vc.own idx ∗ fmtArgsMem allMems ∗ F)) ?_
  refine core_exit_at_nul_any_ok (ext := printfCoreEnvCtx symAddr sc vc) hNoOvf hOff hFmtLen hNul ?_
  rw [ite_eq_right_iff.2 (fun h => absurd h hFNe)]
  exact Entails.trans (by unfold CoreLoopState; sep_perm) hPost

/-- Pass-2 exit from `bLoop` on NUL (`items = []`), reclaiming `CoreFrameLoop` into
    `|==> (allocaRes zigPrintfCore_l2.allocas ab ∗ callerPost [cnt + l])`. -/
public theorem core_pass2_exit_ok {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaListCfg} {ab : AllocaId → BitVec 64} {callerPost : List Val → SepProp}
    {fmtAddr nlArgAddr nlTypeAddr fp : BitVec 64} {fmtDq : Dfrac} {v8 : BitVec 128}
    {cnt l off idx : Nat} {allFmtZ acc : List (BitVec 8)} {allMems : List FmtArgMem} {F : SepProp}
    (hFNe : sc.fAddr ≠ 0#64)
    (hNoOvf : cnt + l < 2 ^ 31)
    (hOff : off < allFmtZ.length)
    (hFmtLen : allFmtZ.length ≤ 2 ^ 64)
    (hNul : allFmtZ[off]'hOff = 0#8)
    (hPost : (ptsTo fmtAddr fmtDq allFmtZ ∗ sc.fileOwn true acc ∗ vc.own idx ∗ fmtArgsMem allMems ∗ F) ⊢
      callerPost [Val.int .w64 (BitVec.ofNat 64 (cnt + l))]) :
    (CoreLoopState symAddr sc vc ab fmtAddr nlArgAddr nlTypeAddr fmtDq allFmtZ acc idx allMems ∗ F) ⊢
      CoreWpBlk onExit symAddr sc vc ab
        (fun rets => |==> (allocaRes zigPrintfCore_l2.allocas ab ∗ callerPost rets)) bLoop
        (coreLoopArgs cnt sc.fAddr (fmtAddr + BitVec.ofNat 64 off) l fp v8) := by
  refine core_pass2_exit_raw_ok hFNe hNoOvf hOff hFmtLen hNul ?_
  have hReclaim := coreFrame_reclaim ab vc.apAddr nlArgAddr nlTypeAddr
  refine Entails.trans (by unfold CoreLoopState; sep_perm : _ ⊢
    CoreFrameLoop ab vc.apAddr nlArgAddr nlTypeAddr ∗
      (ptsTo fmtAddr fmtDq allFmtZ ∗ sc.fileOwn true acc ∗ vc.own idx ∗ fmtArgsMem allMems ∗ F)) ?_
  refine Entails.trans (sepConj_mono hReclaim hPost) (bupd_frame_r _ _)

/-! ## 3. Pass-2 Coalesced Literal / `%%` Run Step (`bLoop → __fwritex → bLoop`) -/

/-- Environment-generic Pass-2 non-empty coalesced literal + `%%` run
    (`bLoop → b11 → b12 → __fwritex → b14 → bLoop`): emits `litBs ++ List.replicate pctCount 0x25#8`
    in one `__fwritex` call and advances `sPtr` by `litBs.length + 2 * pctCount`, reusable under
    both `CoreWpBlk` and `CoreFpWpBlk`. -/
public theorem core_lit_run_step_any_ok {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {sc : SnStreamCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fmtAddr fp : BitVec 64} {fmtDq : Dfrac} {v8 : BitVec 128}
    {cnt lPrev off : Nat} {allFmtZ acc : List (BitVec 8)}
    {items : List FmtItem} {litBs : List (BitVec 8)} {pctCount : Nat} {rest : List FmtItem}
    {F : SepProp}
    (hFNe : sc.fAddr ≠ 0#64)
    (hFwritex : ext.calls symFwritex 1
      (coreFwritexV4Spec sc (fmtAddr + BitVec.ofNat 64 off, fmtDq, true, acc,
        litBs ++ List.replicate pctCount 0x25#8)))
    (hRun : peelLitPctRun items = (litBs, pctCount, rest))
    (hSyn : FmtItemsSyntaxValid items)
    (hDrop : allFmtZ.drop off = fmtItemsFmtBytesZ items)
    (hPos : 0 < litBs.length + pctCount)
    (hNoOvf1 : cnt + lPrev < 2 ^ 31)
    (hNoOvf2 : cnt + lPrev + (litBs.length + pctCount) < 2 ^ 31)
    (hFmtVa : fmtAddr.toNat + allFmtZ.length ≤ 2 ^ 64)
    (hNextLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (ptsTo fmtAddr fmtDq allFmtZ ∗
       sc.fileOwn true (acc ++ (litBs ++ List.replicate pctCount 0x25#8)) ∗ F) ⊢
      CoreAnyWpBlk onExit ext ab post bLoop
        (coreLoopArgs (cnt + lPrev) sc.fAddr
          (fmtAddr + BitVec.ofNat 64 (off + litBs.length + 2 * pctCount))
          (litBs.length + pctCount) fp v8')) :
    (ptsTo fmtAddr fmtDq allFmtZ ∗ sc.fileOwn true acc ∗ F) ⊢
      CoreAnyWpBlk onExit ext ab post bLoop
        (coreLoopArgs cnt sc.fAddr (fmtAddr + BitVec.ofNat 64 off) lPrev fp v8) := by
  have hFmtLen : allFmtZ.length ≤ 2 ^ 64 := by omega
  have hP := peelLitPctRun_props items hSyn
  rw [hRun] at hP
  have hDropRun : allFmtZ.drop off = litBs ++ List.replicate (2 * pctCount) 0x25#8 ++ fmtItemsFmtBytesZ rest := by
    rw [hDrop, hP.2.1]
  have hDropLen := congrArg List.length hDropRun
  simp only [List.length_drop, List.length_append, List.length_replicate,
    fmtItemsFmtBytesZ, List.length_singleton] at hDropLen
  have hSliceEq := take_lit_pct_slice hDropRun
  let outBs := litBs ++ List.replicate pctCount 0x25#8
  have hOutLen : outBs.length = litBs.length + pctCount := by simp [outBs]
  refine core_scan_peelLitPctRun_any_ok (ext := ext)
    hRun hSyn hDrop (Or.inl hPos) hNoOvf1 hNoOvf2 hFmtLen ?_
  -- `b11`: `sc.fAddr ≠ 0#64` → `b12`
  prog_steps_block
  rw [ite_eq_right_iff.2 (fun h => absurd (beq_iff_eq.1 h) hFNe)]
  -- `b12`: expose flag byte `0#8` of `sc.fileOwn` → `b13`
  refine Entails.trans (sepConj_mono (Entails.refl _)
    (sepConj_mono (snFileOwn_expose_flag0 sc true acc) (Entails.refl _))) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo sc.fAddr .full [0#8] ∗ (ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn true acc) ∗
      (ptsTo fmtAddr fmtDq allFmtZ ∗ F)) ?_
  prog_steps_block
  rw [ite_eq_right_iff.2 (fun h => by cases h)]
  refine close_slice_wand ?_
  -- `b13`: slice `outBs` out of `allFmtZ` and call `__fwritex(fmtAddr + off, outBs.length, sc.fAddr)`
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo fmtAddr fmtDq allFmtZ ∗ (sc.fileOwn true acc ∗ F)) ?_
  refine Entails.trans (sepConj_mono (ptsTo_split_slice (off := off) (len := litBs.length + pctCount)
    (by omega) hFmtLen) (Entails.refl _)) ?_
  rw [hSliceEq]
  have hSxtw : (BitVec.ofNat 64 (litBs.length + pctCount) <<< 32).sshiftRight 32 =
      BitVec.ofNat 64 outBs.length := by
    rw [hOutLen]; exact bv64_shl32_ashr32 (by omega)
  have hSrcVa : (fmtAddr + BitVec.ofNat 64 off).toNat + outBs.length ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : fmtAddr.toNat + off < 2 ^ 64), hOutLen]
    omega
  prog_steps_block
  rw [hSxtw]
  refine arm64WpProgOps_call_ext
    (F := (ptsTo (fmtAddr + BitVec.ofNat 64 off) fmtDq outBs -∗ ptsTo fmtAddr fmtDq allFmtZ) ∗ F)
    rfl hFwritex
    (by
      simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, coreFwritexV4Spec]
      refine Entails.trans ?_
        (sepConj_mono (pure_sepConj_intro_left ⟨trivial, rfl, trivial, by change outBs.length < 2 ^ 64; omega, hSrcVa⟩ (Entails.refl _))
          (Entails.refl _))
      dsimp only [outBs]; sep_perm)
    (fun rets => by
      cases rets with
      | nil =>
        simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, coreFwritexV4Spec]
        exact pure_sepConj_elim_left fun h => False.elim h
      | cons r0 rs =>
        cases rs with
        | cons _ _ =>
          simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some, coreFwritexV4Spec]
          exact pure_sepConj_elim_left fun h => False.elim h
        | nil =>
          cases r0 with
          | int w r0 =>
            cases w with
            | w64 =>
              simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
                List.getElem?_cons_succ, Option.getD_some, coreFwritexV4Spec, List.reverse_cons,
                List.reverse_nil, List.nil_append, List.singleton_append]
              refine Entails.trans (by sep_perm : _ ⊢
                ⌜r0 = BitVec.ofNat 64 outBs.length⌝ ∗
                  (ptsTo (fmtAddr + BitVec.ofNat 64 off) fmtDq outBs ∗
                    (ptsTo (fmtAddr + BitVec.ofNat 64 off) fmtDq outBs -∗ ptsTo fmtAddr fmtDq allFmtZ) ∗
                    sc.fileOwn true (acc ++ outBs) ∗ F)) ?_
              refine pure_sepConj_elim_left fun _ => ?_
              -- `b14`: `lRun ≠ 0` → `bLoop`
              have hLRunNz : (BitVec.truncate 32 (BitVec.ofNat 64 (litBs.length + pctCount)) != 0#32) = true := by
                refine bne_iff_ne.2 fun h => ?_
                have ht := congrArg BitVec.toNat h
                simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at ht
                omega
              prog_steps_block
              prog_steps_block
              rw [hLRunNz, ite_eq_left_iff.2 (fun h => absurd rfl h)]
              refine close_slice_wand ?_
              exact Entails.trans (by sep_perm) (hNextLoop _ (by assumption))
            | _ =>
              simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
                List.getElem?_cons_succ, Option.getD_some, coreFwritexV4Spec]
              exact pure_sepConj_elim_left fun h => False.elim h
          | _ =>
            simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some, coreFwritexV4Spec]
            exact pure_sepConj_elim_left fun h => False.elim h)

/-- Pass-2 non-empty coalesced literal + `%%` run (`bLoop → b11 → b12 → __fwritex → b14 → bLoop`):
    emits `litBs ++ List.replicate pctCount 0x25#8` in one `__fwritex` call and advances `sPtr`
    by `litBs.length + 2 * pctCount`. -/
public theorem core_pass2_lit_run_step_ok {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaListCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fmtAddr nlArgAddr nlTypeAddr fp : BitVec 64} {fmtDq : Dfrac} {v8 : BitVec 128}
    {cnt lPrev off idx : Nat} {allFmtZ acc : List (BitVec 8)} {allMems : List FmtArgMem}
    {items : List FmtItem} {litBs : List (BitVec 8)} {pctCount : Nat} {rest : List FmtItem}
    {F : SepProp}
    (hFNe : sc.fAddr ≠ 0#64)
    (hRun : peelLitPctRun items = (litBs, pctCount, rest))
    (hSyn : FmtItemsSyntaxValid items)
    (hDrop : allFmtZ.drop off = fmtItemsFmtBytesZ items)
    (hPos : 0 < litBs.length + pctCount)
    (hNoOvf1 : cnt + lPrev < 2 ^ 31)
    (hNoOvf2 : cnt + lPrev + (litBs.length + pctCount) < 2 ^ 31)
    (hFmtVa : fmtAddr.toNat + allFmtZ.length ≤ 2 ^ 64)
    (hNextLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (CoreLoopState symAddr sc vc ab fmtAddr nlArgAddr nlTypeAddr fmtDq allFmtZ
        (acc ++ (litBs ++ List.replicate pctCount 0x25#8)) idx allMems ∗ F) ⊢
      CoreWpBlk onExit symAddr sc vc ab post bLoop
        (coreLoopArgs (cnt + lPrev) sc.fAddr
          (fmtAddr + BitVec.ofNat 64 (off + litBs.length + 2 * pctCount))
          (litBs.length + pctCount) fp v8')) :
    (CoreLoopState symAddr sc vc ab fmtAddr nlArgAddr nlTypeAddr fmtDq allFmtZ acc idx allMems ∗ F) ⊢
      CoreWpBlk onExit symAddr sc vc ab post bLoop
        (coreLoopArgs cnt sc.fAddr (fmtAddr + BitVec.ofNat 64 off) lPrev fp v8) := by
  refine Entails.trans (by unfold CoreLoopState; sep_perm : _ ⊢
    ptsTo fmtAddr fmtDq allFmtZ ∗ sc.fileOwn true acc ∗
      (printfCoreRodataMem symAddr ∗ CoreFrameLoop ab vc.apAddr nlArgAddr nlTypeAddr ∗
       vc.own idx ∗ fmtArgsMem allMems ∗ F)) ?_
  refine core_lit_run_step_any_ok (ext := printfCoreEnvCtx symAddr sc vc) hFNe
    (printfCoreEnvCtx_calls_fwritex symAddr sc vc
      (fmtAddr + BitVec.ofNat 64 off) fmtDq true acc (litBs ++ List.replicate pctCount 0x25#8))
    hRun hSyn hDrop hPos hNoOvf1 hNoOvf2 hFmtVa ?_
  intro v8' hV8'
  exact Entails.trans (by unfold CoreLoopState; sep_perm) (hNextLoop v8' hV8')

/-- Pass-2 specialization for a single literal item `.lit bs :: rest` when `peelLitPctRun` stops
    immediately after `bs` (`peelLitPctRun (.lit bs :: rest) = (bs, 0, rest)`, `bs ≠ []`). -/
public theorem core_pass2_lit_step_ok {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaListCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fmtAddr nlArgAddr nlTypeAddr fp : BitVec 64} {fmtDq : Dfrac} {v8 : BitVec 128}
    {cnt lPrev off idx : Nat} {allFmtZ acc bs : List (BitVec 8)} {allMems : List FmtArgMem}
    {rest : List FmtItem} {F : SepProp}
    (hFNe : sc.fAddr ≠ 0#64)
    (hRun : peelLitPctRun (.lit bs :: rest) = (bs, 0, rest))
    (hSyn : FmtItemsSyntaxValid (.lit bs :: rest))
    (hDrop : allFmtZ.drop off = fmtItemsFmtBytesZ (.lit bs :: rest))
    (hBsPos : 0 < bs.length)
    (hNoOvf1 : cnt + lPrev < 2 ^ 31)
    (hNoOvf2 : cnt + lPrev + bs.length < 2 ^ 31)
    (hFmtVa : fmtAddr.toNat + allFmtZ.length ≤ 2 ^ 64)
    (hNextLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (CoreLoopState symAddr sc vc ab fmtAddr nlArgAddr nlTypeAddr fmtDq allFmtZ
        (acc ++ bs) idx allMems ∗ F) ⊢
      CoreWpBlk onExit symAddr sc vc ab post bLoop
        (coreLoopArgs (cnt + lPrev) sc.fAddr
          (fmtAddr + BitVec.ofNat 64 (off + bs.length)) bs.length fp v8')) :
    (CoreLoopState symAddr sc vc ab fmtAddr nlArgAddr nlTypeAddr fmtDq allFmtZ acc idx allMems ∗ F) ⊢
      CoreWpBlk onExit symAddr sc vc ab post bLoop
        (coreLoopArgs cnt sc.fAddr (fmtAddr + BitVec.ofNat 64 off) lPrev fp v8) :=
  core_pass2_lit_run_step_ok hFNe hRun hSyn hDrop (by omega) hNoOvf1 (by omega) hFmtVa
    (fun v8' hV8' => by simpa using hNextLoop v8' hV8')

/-- Pass-2 specialization for a single `%%` item `.spec s :: rest` (`s.conv = .percent`) when
    `peelLitPctRun` stops immediately after one `%%`. -/
public theorem core_pass2_percent_step_ok {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaListCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fmtAddr nlArgAddr nlTypeAddr fp : BitVec 64} {fmtDq : Dfrac} {v8 : BitVec 128}
    {cnt lPrev off idx : Nat} {allFmtZ acc : List (BitVec 8)} {allMems : List FmtArgMem}
    {s : FmtSpec} {rest : List FmtItem} {F : SepProp}
    (hFNe : sc.fAddr ≠ 0#64)
    (hRun : peelLitPctRun (.spec s :: rest) = ([], 1, rest))
    (hSyn : FmtItemsSyntaxValid (.spec s :: rest))
    (hDrop : allFmtZ.drop off = fmtItemsFmtBytesZ (.spec s :: rest))
    (hNoOvf1 : cnt + lPrev < 2 ^ 31)
    (hNoOvf2 : cnt + lPrev + 1 < 2 ^ 31)
    (hFmtVa : fmtAddr.toNat + allFmtZ.length ≤ 2 ^ 64)
    (hNextLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (CoreLoopState symAddr sc vc ab fmtAddr nlArgAddr nlTypeAddr fmtDq allFmtZ
        (acc ++ [0x25#8]) idx allMems ∗ F) ⊢
      CoreWpBlk onExit symAddr sc vc ab post bLoop
        (coreLoopArgs (cnt + lPrev) sc.fAddr
          (fmtAddr + BitVec.ofNat 64 (off + 2)) 1 fp v8')) :
    (CoreLoopState symAddr sc vc ab fmtAddr nlArgAddr nlTypeAddr fmtDq allFmtZ acc idx allMems ∗ F) ⊢
      CoreWpBlk onExit symAddr sc vc ab post bLoop
        (coreLoopArgs cnt sc.fAddr (fmtAddr + BitVec.ofNat 64 off) lPrev fp v8) :=
  core_pass2_lit_run_step_ok hFNe hRun hSyn hDrop (by decide) hNoOvf1 (by omega) hFmtVa
    (fun v8' hV8' => by simpa using hNextLoop v8' hV8')

/-! ## 4. Pass-2 Inline `va_arg` (`*` Width & `.*` Precision) -/

/-- Pass-2 (`f ≠ 0`, `l10n = 0`) dynamic `*` width (`b26 → b27 → b39..b46 → {b47,b51} → b52`),
    consuming one `int` from `vc.own idx` and normalizing negative width into `LEFT_ADJ`. -/
private theorem core_pass2_star_width_ok {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaListCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fmtAddr fp cntRem aPtr : BitVec 64} {fmtDq : Dfrac} {v8 : BitVec 128}
    {cnt off idx : Nat} {fl : FmtFlags} {allFmtZ : List (BitVec 8)} {stopB : BitVec 8} {F : SepProp}
    (hFNe : sc.fAddr ≠ 0#64)
    (hFmtLen : allFmtZ.length ≤ 2 ^ 64)
    (hStopNotDig : ¬ isAsciiDigit stopB)
    (hRange : off + 1 < allFmtZ.length)
    (hStop : allFmtZ[off + 1]'hRange = stopB)
    (hIdx : idx < vc.allSlots.length)
    (hNeMin : (vc.allSlots[idx]'hIdx).truncate 32 ≠ 0x80000000#32)
    (hB52 :
      let wi := ((vc.allSlots[idx]'hIdx).truncate 32).toInt
      let fl1 := if wi < 0 then { fl with leftAdj := true } else fl
      let w1 := if wi < 0 then wi.natAbs else wi.toNat
      (ptsTo fmtAddr fmtDq allFmtZ ∗ ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗
       ptsToU32 (ab 0 + 268#64) .full 0#32 ∗ vc.own (idx + 1) ∗ F) ⊢
      CoreWpBlk onExit symAddr sc vc ab post 52
        (coreB52Args (printfCoreEnvCtx symAddr sc vc) cnt sc.fAddr
          (fmtAddr + BitVec.ofNat 64 (off + 1)) fp v8 cntRem aPtr fl1.toMask w1)) :
    (ptsTo fmtAddr fmtDq allFmtZ ∗ ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗
     ptsToU32 (ab 0 + 268#64) .full 0#32 ∗ vc.own idx ∗ F) ⊢
      CoreWpBlk onExit symAddr sc vc ab post 26
        (coreB26Args (printfCoreEnvCtx symAddr sc vc) cnt sc.fAddr fp v8 cntRem aPtr
          fl.toMask (fmtAddr + BitVec.ofNat 64 off) 0x2a#8) := by
  have hStopHi : (9#32).ult (stopB.zeroExtend 32 - 0x30#32) = true := by
    have hN := mt (isAsciiDigit_iff_sub_le9 stopB).2 hStopNotDig
    cases h : (9#32).ult (stopB.zeroExtend 32 - 0x30#32) <;> simp_all
  prog_steps_block
  rw [ite_eq_right_iff.2 (fun h => absurd h (by decide))]
  refine with_fmt_byte hRange hFmtLen hStop ?_
  rw [← bv64_add_off_add fmtAddr off 1]
  prog_steps_block
  rw [hStopHi, ite_eq_left_iff.2 (fun h => absurd rfl h)]
  rw [bv64_add_off_add fmtAddr off 1]
  refine close_fmt_byte ?_
  -- `b39` (`l10n = 0`) → `b40` (`f ≠ 0`) → `b41` (`ldr x11, [ab 0 + 256]`)
  prog_steps_block
  prog_steps_block
  rw [ite_eq_right_iff.2 (fun h => absurd (beq_iff_eq.1 h) hFNe)]
  -- Unpack `vc.own idx` = `∃ vrTop vrOffs, VaListCursor ... ∗ VaListBacking ...`
  refine Entails.trans (by sep_perm : _ ⊢
    vc.own idx ∗ (ptsTo fmtAddr fmtDq allFmtZ ∗ ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗
      ptsToU32 (ab 0 + 268#64) .full 0#32 ∗ F)) ?_
  unfold VaListCfg.own VaListOwn
  refine sepExists_sepConj_elim_left fun vrTop => sepExists_sepConj_elim_left fun vrOffs => ?_
  unfold VaListCursor VaListBacking; dsimp only
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜vc.gprSlots.length ≤ 8⌝ ∗
      (ptsToU64 vc.apAddr .full
        (if idx ≤ vc.gprSlots.length then vc.stackBase
         else vc.stackBase + BitVec.ofNat 64 (8 * (idx - vc.gprSlots.length))) ∗
       ptsToU64 (vc.apAddr + 8#64) .full vc.grTop ∗
       ptsToU64 (vc.apAddr + 16#64) .full vrTop ∗
       ptsToU32 (vc.apAddr + 24#64) .full
        (if idx ≤ vc.gprSlots.length then -BitVec.ofNat 32 (8 * (vc.gprSlots.length - idx)) else 0#32) ∗
       ptsToU32 (vc.apAddr + 28#64) .full vrOffs ∗
       ptsToU64List (vc.grTop - BitVec.ofNat 64 (8 * vc.gprSlots.length)) vc.dq vc.gprSlots ∗
       ptsToU64List vc.stackBase vc.dq vc.stackSlots ∗
       ptsTo fmtAddr fmtDq allFmtZ ∗ ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗
       ptsToU32 (ab 0 + 268#64) .full 0#32 ∗ F)) ?_
  refine pure_sepConj_elim_left fun hGprLen => ?_
  -- Shared `b46` (`ldr w26, [slotAddr]`, `str wzr, [sp, #0x10c]`, sign normalization → `b52`)
  have hAtB46 : ∀ (slotAddr : BitVec 64),
      let slotVal := vc.allSlots[idx]'hIdx
      (ptsToU64 slotAddr vc.dq slotVal ∗ (ptsToU64 slotAddr vc.dq slotVal -∗ vc.own (idx + 1)) ∗
       ptsTo fmtAddr fmtDq allFmtZ ∗ ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗
       ptsToU32 (ab 0 + 268#64) .full 0#32 ∗ F) ⊢
      CoreWpBlk onExit symAddr sc vc ab post 46
        [Val.int .w64 coreMagic10, Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr,
         Val.int .w64 (fmtAddr + BitVec.ofNat 64 (off + 1)), Val.int .w64 fp, Val.v128 v8,
         Val.int .w64 cntRem, Val.int .w64 0xffffffff#64, Val.int .w64 aPtr,
         Val.int .w64 (fl.toMask.zeroExtend 64), Val.int .w64 slotAddr, Val.int .w64 10#64,
         Val.int .w64 0x0ccccccc#64,
         Val.int .w64 ((printfCoreEnvCtx symAddr sc vc).symAddr symStates), Val.int .w64 58#64] := by
    intro slotAddr slotVal
    dsimp only at hB52
    let w32 := slotVal.truncate 32
    refine Entails.trans (sepConj_mono (by rw [AtomSep.ptsToU64_split32]; exact Entails.refl _) (Entails.refl _)) ?_
    prog_steps_block
    have hEnc0 : ptsTo (ab 0 + 268#64) .full (Val.encodeLE MemW.w32 (Val.int W.w32 0#32)) =
        ptsToU32 (ab 0 + 268#64) .full 0#32 := rfl
    rw [hEnc0]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU32 slotAddr vc.dq (slotVal.extractLsb' 0 32) ∗
       ptsToU32 (slotAddr + 4#64) vc.dq (slotVal.extractLsb' 32 32)) ∗
        (ptsToU64 slotAddr vc.dq slotVal -∗ vc.own (idx + 1)) ∗
        (ptsTo fmtAddr fmtDq allFmtZ ∗ ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗
         ptsToU32 (ab 0 + 268#64) .full 0#32 ∗ F)) ?_
    refine Entails.trans (sepConj_mono (by rw [← AtomSep.ptsToU64_split32]; exact Entails.refl _) (Entails.refl _)) ?_
    rw [bv64_extractLsb'_0_32 slotVal]
    refine close_slice_wand ?_
    by_cases hMsb : w32.msb = true
    · obtain ⟨hNegNat, hNegLt, hNegZext, hLt0⟩ := bv32_signed_neg_props w32 hMsb hNeMin
      have hTest : ((BitVec.zeroExtend 64 w32 &&& 0x80000000#64) != 0#64) = true := by
        refine bne_iff_ne.2 fun h => ?_
        have hb := congrArg (fun x => x.getLsbD 31) h
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.zeroExtend, BitVec.getLsbD_setWidth] at hb
        have h31 : w32.getLsbD 31 = true := by simpa [BitVec.msb_eq_getLsbD_last] using hMsb
        have hm31 : (0x80000000#64 : BitVec 64).getLsbD 31 = true := rfl
        rw [h31, hm31] at hb; cases hb
      rw [hTest, ite_eq_left_iff.2 (fun h => absurd rfl h)]
      prog_steps_block
      have hNeg32 : 0#32 - w32 = -w32 := by simp
      rw [fmtFlags_or_leftAdj, hNeg32, hNegZext]
      dsimp only [w32, slotVal] at hLt0
      simp only [hLt0, ↓reduceIte] at hB52
      exact Entails.trans (by sep_perm) hB52
    · have hMsbF : w32.msb = false := by cases h : w32.msb <;> simp_all
      obtain ⟨hPosNat, hPosLt, hPosZext, hNotLt0⟩ := bv32_signed_nonneg_props w32 hMsbF
      have hTest : ((BitVec.zeroExtend 64 w32 &&& 0x80000000#64) != 0#64) = false := by
        have hEq : (BitVec.zeroExtend 64 w32 &&& 0x80000000#64) = 0#64 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          rw [show (0x80000000#64 : BitVec 64) = 1#64 <<< 31 from rfl]
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
            BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
          by_cases h31 : i = 31
          · subst h31
            have h31f : w32.getLsbD 31 = false := by simpa [BitVec.msb_eq_getLsbD_last] using hMsbF
            rw [h31f]; simp
          · by_cases hlt : i < 31
            · simp [hlt]
            · simp [hlt, show i - 31 ≠ 0 by omega]
        simp [hEq]
      rw [hTest, ite_eq_right_iff.2 (fun h => by cases h)]
      prog_steps_block
      rw [hPosZext]
      dsimp only [w32, slotVal] at hNotLt0
      simp only [hNotLt0, ↓reduceIte] at hB52
      exact Entails.trans (by sep_perm) hB52
  by_cases hGpr : idx < vc.gprSlots.length
  · -- GPR register-save area path
    simp only [show idx ≤ vc.gprSlots.length by omega, ↓reduceIte]
    have hSlotEq : vc.allSlots[idx]'hIdx = vc.gprSlots[idx]'hGpr := by
      simp [VaListCfg.allSlots, List.getElem_append_left hGpr]
    obtain ⟨_, hAndF, hAdd8, hHiF, hAddrEq⟩ := va_gpr_arith hGprLen hGpr vc.grTop
    prog_steps_block
    rw [hAndF, ite_eq_right_iff.2 (fun h => by cases h)]
    prog_steps_block
    rw [bv32_trunc_sext64, hHiF, ite_eq_right_iff.2 (fun h => by cases h)]
    prog_steps_block
    rw [hAddrEq]
    have hEncOffs : ptsTo (vc.apAddr + 24#64) .full
        (Val.encodeLE MemW.w32 (Val.int W.w32 (-BitVec.ofNat 32 (8 * (vc.gprSlots.length - idx)) + 8#32))) =
        ptsToU32 (vc.apAddr + 24#64) .full (-BitVec.ofNat 32 (8 * (vc.gprSlots.length - (idx + 1)))) := by
      rw [hAdd8]; rfl
    rw [hEncOffs]
    -- Focus `vc.gprSlots[idx]` and package the restoring wand directly into `vc.own (idx + 1)`
    let slotAddr := (vc.grTop - BitVec.ofNat 64 (8 * vc.gprSlots.length)) + BitVec.ofNat 64 (8 * idx)
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToU64List (vc.grTop - BitVec.ofNat 64 (8 * vc.gprSlots.length)) vc.dq vc.gprSlots ∗
        ((ptsToU64 vc.apAddr .full vc.stackBase ∗
          ptsToU64 (vc.apAddr + 8#64) .full vc.grTop ∗
          ptsToU64 (vc.apAddr + 16#64) .full vrTop ∗
          ptsToU32 (vc.apAddr + 24#64) .full (-BitVec.ofNat 32 (8 * (vc.gprSlots.length - (idx + 1)))) ∗
          ptsToU32 (vc.apAddr + 28#64) .full vrOffs) ∗
         ptsToU64List vc.stackBase vc.dq vc.stackSlots ∗
         ptsTo fmtAddr fmtDq allFmtZ ∗ ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗
         ptsToU32 (ab 0 + 268#64) .full 0#32 ∗ F)) ?_
    refine Entails.trans (sepConj_mono (ptsToU64List_focus vc.gprSlots idx hGpr) (Entails.refl _)) ?_
    rw [← hSlotEq]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToU64 slotAddr vc.dq (vc.allSlots[idx]'hIdx) ∗
        ((ptsToU64 slotAddr vc.dq (vc.allSlots[idx]'hIdx) -∗
          ptsToU64List (vc.grTop - BitVec.ofNat 64 (8 * vc.gprSlots.length)) vc.dq vc.gprSlots) ∗
         (ptsToU64 vc.apAddr .full vc.stackBase ∗
          ptsToU64 (vc.apAddr + 8#64) .full vc.grTop ∗
          ptsToU64 (vc.apAddr + 16#64) .full vrTop ∗
          ptsToU32 (vc.apAddr + 24#64) .full (-BitVec.ofNat 32 (8 * (vc.gprSlots.length - (idx + 1)))) ∗
          ptsToU32 (vc.apAddr + 28#64) .full vrOffs) ∗
         ptsToU64List vc.stackBase vc.dq vc.stackSlots) ∗
        (ptsTo fmtAddr fmtDq allFmtZ ∗ ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗
         ptsToU32 (ab 0 + 268#64) .full 0#32 ∗ F)) ?_
    have hPackWand :
        ((ptsToU64 slotAddr vc.dq (vc.allSlots[idx]'hIdx) -∗
          ptsToU64List (vc.grTop - BitVec.ofNat 64 (8 * vc.gprSlots.length)) vc.dq vc.gprSlots) ∗
         (ptsToU64 vc.apAddr .full vc.stackBase ∗
          ptsToU64 (vc.apAddr + 8#64) .full vc.grTop ∗
          ptsToU64 (vc.apAddr + 16#64) .full vrTop ∗
          ptsToU32 (vc.apAddr + 24#64) .full (-BitVec.ofNat 32 (8 * (vc.gprSlots.length - (idx + 1)))) ∗
          ptsToU32 (vc.apAddr + 28#64) .full vrOffs) ∗
         ptsToU64List vc.stackBase vc.dq vc.stackSlots) ⊢
        (ptsToU64 slotAddr vc.dq (vc.allSlots[idx]'hIdx) -∗ vc.own (idx + 1)) := by
      refine sepImp_intro ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ((ptsToU64 slotAddr vc.dq (vc.allSlots[idx]'hIdx) -∗
          ptsToU64List (vc.grTop - BitVec.ofNat 64 (8 * vc.gprSlots.length)) vc.dq vc.gprSlots) ∗
         ptsToU64 slotAddr vc.dq (vc.allSlots[idx]'hIdx)) ∗
        ((ptsToU64 vc.apAddr .full vc.stackBase ∗
          ptsToU64 (vc.apAddr + 8#64) .full vc.grTop ∗
          ptsToU64 (vc.apAddr + 16#64) .full vrTop ∗
          ptsToU32 (vc.apAddr + 24#64) .full (-BitVec.ofNat 32 (8 * (vc.gprSlots.length - (idx + 1)))) ∗
          ptsToU32 (vc.apAddr + 28#64) .full vrOffs) ∗
         ptsToU64List vc.stackBase vc.dq vc.stackSlots)) ?_
      refine Entails.trans (sepConj_mono (sepImp_mp _ _) (Entails.refl _)) ?_
      unfold VaListCfg.own VaListOwn
      refine Entails.trans ?_ (sepExists_intro _ vrTop)
      refine Entails.trans ?_ (sepExists_intro _ vrOffs)
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 vc.apAddr .full vc.stackBase ∗
         ptsToU64 (vc.apAddr + 8#64) .full vc.grTop ∗
         ptsToU64 (vc.apAddr + 16#64) .full vrTop ∗
         ptsToU32 (vc.apAddr + 24#64) .full (-BitVec.ofNat 32 (8 * (vc.gprSlots.length - (idx + 1)))) ∗
         ptsToU32 (vc.apAddr + 28#64) .full vrOffs) ∗
        (ptsToU64List (vc.grTop - BitVec.ofNat 64 (8 * vc.gprSlots.length)) vc.dq vc.gprSlots ∗
         ptsToU64List vc.stackBase vc.dq vc.stackSlots)) ?_
      exact sepConj_mono (va_cursor_advance_gpr hGprLen hGpr)
        (pure_sepConj_intro_left hGprLen (Entails.refl _))
    exact Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono hPackWand (Entails.refl _)))
      (hAtB46 slotAddr)
  · -- Stack argument area path (`vc.gprSlots.length ≤ idx`)
    have hGe : vc.gprSlots.length ≤ idx := by omega
    have hStackLt : idx - vc.gprSlots.length < vc.stackSlots.length := by
      simp only [VaListCfg.allSlots, List.length_append] at hIdx; omega
    have hSlotEq : vc.allSlots[idx]'hIdx = vc.stackSlots[idx - vc.gprSlots.length]'hStackLt := by
      simp [VaListCfg.allSlots, List.getElem_append_right hGe]
    have hGrOffs0 : (if idx ≤ vc.gprSlots.length then -BitVec.ofNat 32 (8 * (vc.gprSlots.length - idx)) else 0#32) = 0#32 := by
      by_cases hEq : idx = vc.gprSlots.length
      · subst hEq; simp
      · simp [show ¬(idx ≤ vc.gprSlots.length) by omega]
    have hStackPtrEq : (if idx ≤ vc.gprSlots.length then vc.stackBase
        else vc.stackBase + BitVec.ofNat 64 (8 * (idx - vc.gprSlots.length))) =
        vc.stackBase + BitVec.ofNat 64 (8 * (idx - vc.gprSlots.length)) := by
      by_cases hEq : idx = vc.gprSlots.length
      · subst hEq; simp
      · simp [show ¬(idx ≤ vc.gprSlots.length) by omega]
    rw [hGrOffs0, hStackPtrEq]
    prog_steps_block
    rw [show (BitVec.signExtend 64 0#32 &&& 0x80000000#64 == 0#64) = true from rfl,
      ite_eq_left_iff.2 (fun h => absurd rfl h)]
    prog_steps_block
    have hEncSp : ptsTo vc.apAddr .full
        (Val.encodeLE MemW.w64 (Val.int W.w64 (vc.stackBase + BitVec.ofNat 64 (8 * (idx - vc.gprSlots.length)) + 8#64))) =
        ptsToU64 vc.apAddr .full (vc.stackBase + BitVec.ofNat 64 (8 * (idx + 1 - vc.gprSlots.length))) := by
      rw [va_stack_addr_add8 vc.stackBase hGe]; rfl
    rw [hEncSp]
    let slotAddr := vc.stackBase + BitVec.ofNat 64 (8 * (idx - vc.gprSlots.length))
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToU64List vc.stackBase vc.dq vc.stackSlots ∗
        ((ptsToU64 vc.apAddr .full (vc.stackBase + BitVec.ofNat 64 (8 * (idx + 1 - vc.gprSlots.length))) ∗
          ptsToU64 (vc.apAddr + 8#64) .full vc.grTop ∗
          ptsToU64 (vc.apAddr + 16#64) .full vrTop ∗
          ptsToU32 (vc.apAddr + 24#64) .full 0#32 ∗
          ptsToU32 (vc.apAddr + 28#64) .full vrOffs) ∗
         ptsToU64List (vc.grTop - BitVec.ofNat 64 (8 * vc.gprSlots.length)) vc.dq vc.gprSlots ∗
         ptsTo fmtAddr fmtDq allFmtZ ∗ ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗
         ptsToU32 (ab 0 + 268#64) .full 0#32 ∗ F)) ?_
    refine Entails.trans (sepConj_mono (ptsToU64List_focus vc.stackSlots (idx - vc.gprSlots.length) hStackLt) (Entails.refl _)) ?_
    rw [← hSlotEq]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToU64 slotAddr vc.dq (vc.allSlots[idx]'hIdx) ∗
        ((ptsToU64 slotAddr vc.dq (vc.allSlots[idx]'hIdx) -∗
          ptsToU64List vc.stackBase vc.dq vc.stackSlots) ∗
         (ptsToU64 vc.apAddr .full (vc.stackBase + BitVec.ofNat 64 (8 * (idx + 1 - vc.gprSlots.length))) ∗
          ptsToU64 (vc.apAddr + 8#64) .full vc.grTop ∗
          ptsToU64 (vc.apAddr + 16#64) .full vrTop ∗
          ptsToU32 (vc.apAddr + 24#64) .full 0#32 ∗
          ptsToU32 (vc.apAddr + 28#64) .full vrOffs) ∗
         ptsToU64List (vc.grTop - BitVec.ofNat 64 (8 * vc.gprSlots.length)) vc.dq vc.gprSlots) ∗
        (ptsTo fmtAddr fmtDq allFmtZ ∗ ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗
         ptsToU32 (ab 0 + 268#64) .full 0#32 ∗ F)) ?_
    have hPackWand :
        ((ptsToU64 slotAddr vc.dq (vc.allSlots[idx]'hIdx) -∗
          ptsToU64List vc.stackBase vc.dq vc.stackSlots) ∗
         (ptsToU64 vc.apAddr .full (vc.stackBase + BitVec.ofNat 64 (8 * (idx + 1 - vc.gprSlots.length))) ∗
          ptsToU64 (vc.apAddr + 8#64) .full vc.grTop ∗
          ptsToU64 (vc.apAddr + 16#64) .full vrTop ∗
          ptsToU32 (vc.apAddr + 24#64) .full 0#32 ∗
          ptsToU32 (vc.apAddr + 28#64) .full vrOffs) ∗
         ptsToU64List (vc.grTop - BitVec.ofNat 64 (8 * vc.gprSlots.length)) vc.dq vc.gprSlots) ⊢
        (ptsToU64 slotAddr vc.dq (vc.allSlots[idx]'hIdx) -∗ vc.own (idx + 1)) := by
      refine sepImp_intro ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ((ptsToU64 slotAddr vc.dq (vc.allSlots[idx]'hIdx) -∗
          ptsToU64List vc.stackBase vc.dq vc.stackSlots) ∗
         ptsToU64 slotAddr vc.dq (vc.allSlots[idx]'hIdx)) ∗
        ((ptsToU64 vc.apAddr .full (vc.stackBase + BitVec.ofNat 64 (8 * (idx + 1 - vc.gprSlots.length))) ∗
          ptsToU64 (vc.apAddr + 8#64) .full vc.grTop ∗
          ptsToU64 (vc.apAddr + 16#64) .full vrTop ∗
          ptsToU32 (vc.apAddr + 24#64) .full 0#32 ∗
          ptsToU32 (vc.apAddr + 28#64) .full vrOffs) ∗
         ptsToU64List (vc.grTop - BitVec.ofNat 64 (8 * vc.gprSlots.length)) vc.dq vc.gprSlots)) ?_
      refine Entails.trans (sepConj_mono (sepImp_mp _ _) (Entails.refl _)) ?_
      unfold VaListCfg.own VaListOwn
      refine Entails.trans ?_ (sepExists_intro _ vrTop)
      refine Entails.trans ?_ (sepExists_intro _ vrOffs)
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 vc.apAddr .full (vc.stackBase + BitVec.ofNat 64 (8 * (idx + 1 - vc.gprSlots.length))) ∗
         ptsToU64 (vc.apAddr + 8#64) .full vc.grTop ∗
         ptsToU64 (vc.apAddr + 16#64) .full vrTop ∗
         ptsToU32 (vc.apAddr + 24#64) .full 0#32 ∗
         ptsToU32 (vc.apAddr + 28#64) .full vrOffs) ∗
        (ptsToU64List (vc.grTop - BitVec.ofNat 64 (8 * vc.gprSlots.length)) vc.dq vc.gprSlots ∗
         ptsToU64List vc.stackBase vc.dq vc.stackSlots)) ?_
      exact sepConj_mono (va_cursor_advance_stack hGprLen hGe)
        (pure_sepConj_intro_left hGprLen (Entails.refl _))
    exact Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono hPackWand (Entails.refl _)))
      (hAtB46 slotAddr)

/-- Pass-2 (`f ≠ 0`, `l10n = 0`) dynamic `.*` precision (`b52 → b53 → b54 → b63..b71 → b75 → b76 → b77`),
    consuming one `int` from `vc.own idx` and setting `xp = !p32.msb`. -/
private theorem core_pass2_star_prec_ok {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaListCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fmtAddr fp cntRem aPtr : BitVec 64} {fmtDq : Dfrac} {v8 : BitVec 128}
    {cnt off w idx : Nat} {fl : BitVec 32} {allFmtZ : List (BitVec 8)} {stopB : BitVec 8} {F : SepProp}
    (hFNe : sc.fAddr ≠ 0#64)
    (hFmtLen : allFmtZ.length ≤ 2 ^ 64)
    (hStopNotDig : ¬ isAsciiDigit stopB)
    (hRange : off + 2 < allFmtZ.length)
    (hDot : allFmtZ[off]'(by omega) = 0x2e#8)
    (hStar : allFmtZ[off + 1]'(by omega) = 0x2a#8)
    (hStop : allFmtZ[off + 2]'hRange = stopB)
    (hIdx : idx < vc.allSlots.length)
    (hB77 :
      let p32 := (vc.allSlots[idx]'hIdx).truncate 32
      (ptsTo fmtAddr fmtDq allFmtZ ∗ ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗
       ptsToU32 (ab 0 + 268#64) .full 0#32 ∗ vc.own (idx + 1) ∗ F) ⊢
      CoreWpBlk onExit symAddr sc vc ab post 77
        (coreB77Args (printfCoreEnvCtx symAddr sc vc) cnt sc.fAddr
          (fmtAddr + BitVec.ofNat 64 (off + 2)) fp v8 cntRem aPtr fl (!p32.msb) w p32)) :
    (ptsTo fmtAddr fmtDq allFmtZ ∗ ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗
     ptsToU32 (ab 0 + 268#64) .full 0#32 ∗ vc.own idx ∗ F) ⊢
      CoreWpBlk onExit symAddr sc vc ab post 52
        (coreB52Args (printfCoreEnvCtx symAddr sc vc) cnt sc.fAddr
          (fmtAddr + BitVec.ofNat 64 off) fp v8 cntRem aPtr fl w) := by
  have hStopHi : (9#32).ult (stopB.zeroExtend 32 - 0x30#32) = true := by
    have hN := mt (isAsciiDigit_iff_sub_le9 stopB).2 hStopNotDig
    cases h : (9#32).ult (stopB.zeroExtend 32 - 0x30#32) <;> simp_all
  refine with_fmt_byte (by omega : off < allFmtZ.length) hFmtLen hDot ?_
  prog_steps_block
  rw [ite_eq_right_iff.2 (fun h => absurd h (by decide))]
  refine close_fmt_byte ?_
  refine with_fmt_byte (by omega : off + 1 < allFmtZ.length) hFmtLen hStar ?_
  rw [← bv64_add_off_add fmtAddr off 1]
  prog_steps_block
  rw [ite_eq_right_iff.2 (fun h => absurd h (by decide))]
  refine close_fmt_byte ?_
  refine with_fmt_byte hRange hFmtLen hStop ?_
  rw [← bv64_add_off_add fmtAddr off 2]
  prog_steps_block
  rw [hStopHi, ite_eq_left_iff.2 (fun h => absurd rfl h)]
  rw [bv64_add_off_add fmtAddr off 2]
  refine close_fmt_byte ?_
  -- `b63` (`l10n = 0`) → `b64` (`f ≠ 0`) → `b65`
  prog_steps_block
  prog_steps_block
  rw [ite_eq_right_iff.2 (fun h => absurd (beq_iff_eq.1 h) hFNe)]
  -- Unpack `vc.own idx`
  refine Entails.trans (by sep_perm : _ ⊢
    vc.own idx ∗ (ptsTo fmtAddr fmtDq allFmtZ ∗ ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗
      ptsToU32 (ab 0 + 268#64) .full 0#32 ∗ F)) ?_
  unfold VaListCfg.own VaListOwn
  refine sepExists_sepConj_elim_left fun vrTop => sepExists_sepConj_elim_left fun vrOffs => ?_
  unfold VaListCursor VaListBacking; dsimp only
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜vc.gprSlots.length ≤ 8⌝ ∗
      (ptsToU64 vc.apAddr .full
        (if idx ≤ vc.gprSlots.length then vc.stackBase
         else vc.stackBase + BitVec.ofNat 64 (8 * (idx - vc.gprSlots.length))) ∗
       ptsToU64 (vc.apAddr + 8#64) .full vc.grTop ∗
       ptsToU64 (vc.apAddr + 16#64) .full vrTop ∗
       ptsToU32 (vc.apAddr + 24#64) .full
        (if idx ≤ vc.gprSlots.length then -BitVec.ofNat 32 (8 * (vc.gprSlots.length - idx)) else 0#32) ∗
       ptsToU32 (vc.apAddr + 28#64) .full vrOffs ∗
       ptsToU64List (vc.grTop - BitVec.ofNat 64 (8 * vc.gprSlots.length)) vc.dq vc.gprSlots ∗
       ptsToU64List vc.stackBase vc.dq vc.stackSlots ∗
       ptsTo fmtAddr fmtDq allFmtZ ∗ ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗
       ptsToU32 (ab 0 + 268#64) .full 0#32 ∗ F)) ?_
  refine pure_sepConj_elim_left fun hGprLen => ?_
  -- Shared `b71` (`ldr w24, [slotAddr]`) → `b75` (`mvn`/`lsr`) → `b76` → `b77`
  have hAtB71 : ∀ (slotAddr : BitVec 64),
      let slotVal := vc.allSlots[idx]'hIdx
      (ptsToU64 slotAddr vc.dq slotVal ∗ (ptsToU64 slotAddr vc.dq slotVal -∗ vc.own (idx + 1)) ∗
       ptsTo fmtAddr fmtDq allFmtZ ∗ ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗
       ptsToU32 (ab 0 + 268#64) .full 0#32 ∗ F) ⊢
      CoreWpBlk onExit symAddr sc vc ab post 71
        [Val.int .w64 coreMagic10, Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr,
         Val.int .w64 fp, Val.v128 v8, Val.int .w64 cntRem, Val.int .w64 0xffffffff#64,
         Val.int .w64 aPtr, Val.int .w64 (fl.zeroExtend 64),
         Val.int .w64 (fmtAddr + BitVec.ofNat 64 (off + 2)), Val.int .w64 slotAddr,
         Val.int .w64 ((printfCoreEnvCtx symAddr sc vc).symAddr symStates), Val.int .w64 58#64,
         Val.int .w64 (BitVec.ofNat 64 w)] := by
    intro slotAddr slotVal
    dsimp only at hB77
    let p32 := slotVal.truncate 32
    refine Entails.trans (sepConj_mono (by rw [AtomSep.ptsToU64_split32]; exact Entails.refl _) (Entails.refl _)) ?_
    prog_steps_block
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU32 slotAddr vc.dq (slotVal.extractLsb' 0 32) ∗
       ptsToU32 (slotAddr + 4#64) vc.dq (slotVal.extractLsb' 32 32)) ∗
        (ptsToU64 slotAddr vc.dq slotVal -∗ vc.own (idx + 1)) ∗
        (ptsTo fmtAddr fmtDq allFmtZ ∗ ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗
         ptsToU32 (ab 0 + 268#64) .full 0#32 ∗ F)) ?_
    refine Entails.trans (sepConj_mono (by rw [← AtomSep.ptsToU64_split32]; exact Entails.refl _) (Entails.refl _)) ?_
    rw [bv64_extractLsb'_0_32 slotVal]
    refine close_slice_wand ?_
    prog_steps_block
    prog_steps_block
    have hXp : BitVec.zeroExtend 64 (~~~p32 >>> 31) =
        if (!p32.msb) = true then 1#64 else 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
      by_cases h0 : i = 0
      · subst h0
        have h31 : p32.getLsbD 31 = p32.msb := (BitVec.msb_eq_getLsbD_last p32).symm
        cases hm : p32.msb <;>
          simp only [show (0 : Nat) < 64 by decide, decide_true, Bool.true_and, Nat.add_zero,
            BitVec.getLsbD_not, show (31 : Nat) < 32 by decide, h31, hm] <;> decide
      · have hge : ¬(31 + i < 32) := by omega
        cases hm : p32.msb <;>
          simp only [hi, decide_true, BitVec.getLsbD_not, hge, decide_false,
            Bool.false_and, Bool.and_false, BitVec.getLsbD_zero, BitVec.getLsbD_one, h0,
            Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hXp]
    exact Entails.trans (by sep_perm) hB77
  by_cases hGpr : idx < vc.gprSlots.length
  · simp only [show idx ≤ vc.gprSlots.length by omega, ↓reduceIte]
    have hSlotEq : vc.allSlots[idx]'hIdx = vc.gprSlots[idx]'hGpr := by
      simp [VaListCfg.allSlots, List.getElem_append_left hGpr]
    obtain ⟨_, hAndF, hAdd8, hHiF, hAddrEq⟩ := va_gpr_arith hGprLen hGpr vc.grTop
    prog_steps_block
    rw [hAndF, ite_eq_right_iff.2 (fun h => by cases h)]
    prog_steps_block
    rw [bv32_trunc_sext64, hHiF, ite_eq_right_iff.2 (fun h => by cases h)]
    prog_steps_block
    rw [hAddrEq]
    have hEncOffs : ptsTo (vc.apAddr + 24#64) .full
        (Val.encodeLE MemW.w32 (Val.int W.w32 (-BitVec.ofNat 32 (8 * (vc.gprSlots.length - idx)) + 8#32))) =
        ptsToU32 (vc.apAddr + 24#64) .full (-BitVec.ofNat 32 (8 * (vc.gprSlots.length - (idx + 1)))) := by
      rw [hAdd8]; rfl
    rw [hEncOffs]
    let slotAddr := (vc.grTop - BitVec.ofNat 64 (8 * vc.gprSlots.length)) + BitVec.ofNat 64 (8 * idx)
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToU64List (vc.grTop - BitVec.ofNat 64 (8 * vc.gprSlots.length)) vc.dq vc.gprSlots ∗
        ((ptsToU64 vc.apAddr .full vc.stackBase ∗
          ptsToU64 (vc.apAddr + 8#64) .full vc.grTop ∗
          ptsToU64 (vc.apAddr + 16#64) .full vrTop ∗
          ptsToU32 (vc.apAddr + 24#64) .full (-BitVec.ofNat 32 (8 * (vc.gprSlots.length - (idx + 1)))) ∗
          ptsToU32 (vc.apAddr + 28#64) .full vrOffs) ∗
         ptsToU64List vc.stackBase vc.dq vc.stackSlots ∗
         ptsTo fmtAddr fmtDq allFmtZ ∗ ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗
         ptsToU32 (ab 0 + 268#64) .full 0#32 ∗ F)) ?_
    refine Entails.trans (sepConj_mono (ptsToU64List_focus vc.gprSlots idx hGpr) (Entails.refl _)) ?_
    rw [← hSlotEq]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToU64 slotAddr vc.dq (vc.allSlots[idx]'hIdx) ∗
        ((ptsToU64 slotAddr vc.dq (vc.allSlots[idx]'hIdx) -∗
          ptsToU64List (vc.grTop - BitVec.ofNat 64 (8 * vc.gprSlots.length)) vc.dq vc.gprSlots) ∗
         (ptsToU64 vc.apAddr .full vc.stackBase ∗
          ptsToU64 (vc.apAddr + 8#64) .full vc.grTop ∗
          ptsToU64 (vc.apAddr + 16#64) .full vrTop ∗
          ptsToU32 (vc.apAddr + 24#64) .full (-BitVec.ofNat 32 (8 * (vc.gprSlots.length - (idx + 1)))) ∗
          ptsToU32 (vc.apAddr + 28#64) .full vrOffs) ∗
         ptsToU64List vc.stackBase vc.dq vc.stackSlots) ∗
        (ptsTo fmtAddr fmtDq allFmtZ ∗ ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗
         ptsToU32 (ab 0 + 268#64) .full 0#32 ∗ F)) ?_
    have hPackWand :
        ((ptsToU64 slotAddr vc.dq (vc.allSlots[idx]'hIdx) -∗
          ptsToU64List (vc.grTop - BitVec.ofNat 64 (8 * vc.gprSlots.length)) vc.dq vc.gprSlots) ∗
         (ptsToU64 vc.apAddr .full vc.stackBase ∗
          ptsToU64 (vc.apAddr + 8#64) .full vc.grTop ∗
          ptsToU64 (vc.apAddr + 16#64) .full vrTop ∗
          ptsToU32 (vc.apAddr + 24#64) .full (-BitVec.ofNat 32 (8 * (vc.gprSlots.length - (idx + 1)))) ∗
          ptsToU32 (vc.apAddr + 28#64) .full vrOffs) ∗
         ptsToU64List vc.stackBase vc.dq vc.stackSlots) ⊢
        (ptsToU64 slotAddr vc.dq (vc.allSlots[idx]'hIdx) -∗ vc.own (idx + 1)) := by
      refine sepImp_intro ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ((ptsToU64 slotAddr vc.dq (vc.allSlots[idx]'hIdx) -∗
          ptsToU64List (vc.grTop - BitVec.ofNat 64 (8 * vc.gprSlots.length)) vc.dq vc.gprSlots) ∗
         ptsToU64 slotAddr vc.dq (vc.allSlots[idx]'hIdx)) ∗
        ((ptsToU64 vc.apAddr .full vc.stackBase ∗
          ptsToU64 (vc.apAddr + 8#64) .full vc.grTop ∗
          ptsToU64 (vc.apAddr + 16#64) .full vrTop ∗
          ptsToU32 (vc.apAddr + 24#64) .full (-BitVec.ofNat 32 (8 * (vc.gprSlots.length - (idx + 1)))) ∗
          ptsToU32 (vc.apAddr + 28#64) .full vrOffs) ∗
         ptsToU64List vc.stackBase vc.dq vc.stackSlots)) ?_
      refine Entails.trans (sepConj_mono (sepImp_mp _ _) (Entails.refl _)) ?_
      unfold VaListCfg.own VaListOwn
      refine Entails.trans ?_ (sepExists_intro _ vrTop)
      refine Entails.trans ?_ (sepExists_intro _ vrOffs)
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 vc.apAddr .full vc.stackBase ∗
         ptsToU64 (vc.apAddr + 8#64) .full vc.grTop ∗
         ptsToU64 (vc.apAddr + 16#64) .full vrTop ∗
         ptsToU32 (vc.apAddr + 24#64) .full (-BitVec.ofNat 32 (8 * (vc.gprSlots.length - (idx + 1)))) ∗
         ptsToU32 (vc.apAddr + 28#64) .full vrOffs) ∗
        (ptsToU64List (vc.grTop - BitVec.ofNat 64 (8 * vc.gprSlots.length)) vc.dq vc.gprSlots ∗
         ptsToU64List vc.stackBase vc.dq vc.stackSlots)) ?_
      exact sepConj_mono (va_cursor_advance_gpr hGprLen hGpr)
        (pure_sepConj_intro_left hGprLen (Entails.refl _))
    exact Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono hPackWand (Entails.refl _)))
      (hAtB71 slotAddr)
  · have hGe : vc.gprSlots.length ≤ idx := by omega
    have hStackLt : idx - vc.gprSlots.length < vc.stackSlots.length := by
      simp only [VaListCfg.allSlots, List.length_append] at hIdx; omega
    have hSlotEq : vc.allSlots[idx]'hIdx = vc.stackSlots[idx - vc.gprSlots.length]'hStackLt := by
      simp [VaListCfg.allSlots, List.getElem_append_right hGe]
    have hGrOffs0 : (if idx ≤ vc.gprSlots.length then -BitVec.ofNat 32 (8 * (vc.gprSlots.length - idx)) else 0#32) = 0#32 := by
      by_cases hEq : idx = vc.gprSlots.length
      · subst hEq; simp
      · simp [show ¬(idx ≤ vc.gprSlots.length) by omega]
    have hStackPtrEq : (if idx ≤ vc.gprSlots.length then vc.stackBase
        else vc.stackBase + BitVec.ofNat 64 (8 * (idx - vc.gprSlots.length))) =
        vc.stackBase + BitVec.ofNat 64 (8 * (idx - vc.gprSlots.length)) := by
      by_cases hEq : idx = vc.gprSlots.length
      · subst hEq; simp
      · simp [show ¬(idx ≤ vc.gprSlots.length) by omega]
    rw [hGrOffs0, hStackPtrEq]
    prog_steps_block
    rw [show (BitVec.signExtend 64 0#32 &&& 0x80000000#64 == 0#64) = true from rfl,
      ite_eq_left_iff.2 (fun h => absurd rfl h)]
    prog_steps_block
    have hEncSp : ptsTo vc.apAddr .full
        (Val.encodeLE MemW.w64 (Val.int W.w64 (vc.stackBase + BitVec.ofNat 64 (8 * (idx - vc.gprSlots.length)) + 8#64))) =
        ptsToU64 vc.apAddr .full (vc.stackBase + BitVec.ofNat 64 (8 * (idx + 1 - vc.gprSlots.length))) := by
      rw [va_stack_addr_add8 vc.stackBase hGe]; rfl
    rw [hEncSp]
    let slotAddr := vc.stackBase + BitVec.ofNat 64 (8 * (idx - vc.gprSlots.length))
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToU64List vc.stackBase vc.dq vc.stackSlots ∗
        ((ptsToU64 vc.apAddr .full (vc.stackBase + BitVec.ofNat 64 (8 * (idx + 1 - vc.gprSlots.length))) ∗
          ptsToU64 (vc.apAddr + 8#64) .full vc.grTop ∗
          ptsToU64 (vc.apAddr + 16#64) .full vrTop ∗
          ptsToU32 (vc.apAddr + 24#64) .full 0#32 ∗
          ptsToU32 (vc.apAddr + 28#64) .full vrOffs) ∗
         ptsToU64List (vc.grTop - BitVec.ofNat 64 (8 * vc.gprSlots.length)) vc.dq vc.gprSlots ∗
         ptsTo fmtAddr fmtDq allFmtZ ∗ ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗
         ptsToU32 (ab 0 + 268#64) .full 0#32 ∗ F)) ?_
    refine Entails.trans (sepConj_mono (ptsToU64List_focus vc.stackSlots (idx - vc.gprSlots.length) hStackLt) (Entails.refl _)) ?_
    rw [← hSlotEq]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToU64 slotAddr vc.dq (vc.allSlots[idx]'hIdx) ∗
        ((ptsToU64 slotAddr vc.dq (vc.allSlots[idx]'hIdx) -∗
          ptsToU64List vc.stackBase vc.dq vc.stackSlots) ∗
         (ptsToU64 vc.apAddr .full (vc.stackBase + BitVec.ofNat 64 (8 * (idx + 1 - vc.gprSlots.length))) ∗
          ptsToU64 (vc.apAddr + 8#64) .full vc.grTop ∗
          ptsToU64 (vc.apAddr + 16#64) .full vrTop ∗
          ptsToU32 (vc.apAddr + 24#64) .full 0#32 ∗
          ptsToU32 (vc.apAddr + 28#64) .full vrOffs) ∗
         ptsToU64List (vc.grTop - BitVec.ofNat 64 (8 * vc.gprSlots.length)) vc.dq vc.gprSlots) ∗
        (ptsTo fmtAddr fmtDq allFmtZ ∗ ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗
         ptsToU32 (ab 0 + 268#64) .full 0#32 ∗ F)) ?_
    have hPackWand :
        ((ptsToU64 slotAddr vc.dq (vc.allSlots[idx]'hIdx) -∗
          ptsToU64List vc.stackBase vc.dq vc.stackSlots) ∗
         (ptsToU64 vc.apAddr .full (vc.stackBase + BitVec.ofNat 64 (8 * (idx + 1 - vc.gprSlots.length))) ∗
          ptsToU64 (vc.apAddr + 8#64) .full vc.grTop ∗
          ptsToU64 (vc.apAddr + 16#64) .full vrTop ∗
          ptsToU32 (vc.apAddr + 24#64) .full 0#32 ∗
          ptsToU32 (vc.apAddr + 28#64) .full vrOffs) ∗
         ptsToU64List (vc.grTop - BitVec.ofNat 64 (8 * vc.gprSlots.length)) vc.dq vc.gprSlots) ⊢
        (ptsToU64 slotAddr vc.dq (vc.allSlots[idx]'hIdx) -∗ vc.own (idx + 1)) := by
      refine sepImp_intro ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ((ptsToU64 slotAddr vc.dq (vc.allSlots[idx]'hIdx) -∗
          ptsToU64List vc.stackBase vc.dq vc.stackSlots) ∗
         ptsToU64 slotAddr vc.dq (vc.allSlots[idx]'hIdx)) ∗
        ((ptsToU64 vc.apAddr .full (vc.stackBase + BitVec.ofNat 64 (8 * (idx + 1 - vc.gprSlots.length))) ∗
          ptsToU64 (vc.apAddr + 8#64) .full vc.grTop ∗
          ptsToU64 (vc.apAddr + 16#64) .full vrTop ∗
          ptsToU32 (vc.apAddr + 24#64) .full 0#32 ∗
          ptsToU32 (vc.apAddr + 28#64) .full vrOffs) ∗
         ptsToU64List (vc.grTop - BitVec.ofNat 64 (8 * vc.gprSlots.length)) vc.dq vc.gprSlots)) ?_
      refine Entails.trans (sepConj_mono (sepImp_mp _ _) (Entails.refl _)) ?_
      unfold VaListCfg.own VaListOwn
      refine Entails.trans ?_ (sepExists_intro _ vrTop)
      refine Entails.trans ?_ (sepExists_intro _ vrOffs)
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 vc.apAddr .full (vc.stackBase + BitVec.ofNat 64 (8 * (idx + 1 - vc.gprSlots.length))) ∗
         ptsToU64 (vc.apAddr + 8#64) .full vc.grTop ∗
         ptsToU64 (vc.apAddr + 16#64) .full vrTop ∗
         ptsToU32 (vc.apAddr + 24#64) .full 0#32 ∗
         ptsToU32 (vc.apAddr + 28#64) .full vrOffs) ∗
        (ptsToU64List (vc.grTop - BitVec.ofNat 64 (8 * vc.gprSlots.length)) vc.dq vc.gprSlots ∗
         ptsToU64List vc.stackBase vc.dq vc.stackSlots)) ?_
      exact sepConj_mono (va_cursor_advance_stack hGprLen hGe)
        (pure_sepConj_intro_left hGprLen (Entails.refl _))
    exact Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono hPackWand (Entails.refl _)))
      (hAtB71 slotAddr)

/-! ## 5. Pass-2 Directive Parse (`bLoop → bDispatch`) & Switch (`bDispatch → bArm*`) -/

private theorem fmtSpecConsume_nonpct_fst (s : FmtSpec) (args : List FmtArg) (hNotPct : s.conv ≠ .percent) :
    (fmtSpecConsume s args).fst =
      let (fl1, w, args1) :=
        match s.width with
        | .none => (s.flags, 0, args)
        | .fixed n => (s.flags, n, args)
        | .star =>
          let wi := ((args.headD (.int 0#64)).asInt64.truncate 32).toInt
          if wi < 0 then ({ s.flags with leftAdj := true }, wi.natAbs, args.tail)
          else (s.flags, wi.toNat, args.tail)
      let (prec, args2) :=
        match s.prec with
        | .none => (none, args1)
        | .fixed p => (some p, args1)
        | .star =>
          let pi := ((args1.headD (.int 0#64)).asInt64.truncate 32).toInt
          if pi < 0 then (none, args1.tail) else (some pi.toNat, args1.tail)
      fmtDirectiveBytes fl1 w prec s.length s.conv (args2.headD (.int 0#64)) := by
  unfold fmtSpecConsume
  have hbeq : (s.conv == .percent) = false := beq_false_of_ne hNotPct
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem fmtSpecMemValid_nonpct (s : FmtSpec) (curMems : List FmtArgMem)
    (hNotPct : s.conv ≠ .percent) :
    FmtSpecMemValid s curMems →
    match s.width, curMems with
    | .star, .int wv :: mems1 => wv.truncate 32 ≠ 0x80000000#32 ∧ FmtSpecPrecMemValid s mems1
    | .star, _ => False
    | _, mems1 => FmtSpecPrecMemValid s mems1 := by
  intro hMemValid
  unfold FmtSpecMemValid at hMemValid
  cases hc : s.conv with
  | percent => exact absurd hc hNotPct
  | _ => rw [hc] at hMemValid; exact hMemValid

private theorem b91_char_reduce (b : BitVec 8) (stVal : BitVec W.w64.bits)
    (hAnd : (BitVec.zeroExtend 32 b &&& 15#32 == 3#32) = false) :
    (if (!if (BitVec.zeroExtend 32 b &&& 15#32 == 3#32) = true
          then BitVec.truncate 32 stVal == 0#32 else true) = true
     then BitVec.zeroExtend 32 b &&& 211#32
     else BitVec.zeroExtend 32 b) = BitVec.zeroExtend 32 b := by
  rw [hAnd]; rfl

private theorem b91_char_reduce_st0 (b : BitVec 8) :
    (if (!if (BitVec.zeroExtend 32 b &&& 15#32 == 3#32) = true
          then BitVec.truncate 32 0#64 == 0#32
          else true) = true
     then BitVec.zeroExtend 32 b &&& 211#32
     else BitVec.zeroExtend 32 b) = BitVec.zeroExtend 32 b := by
  by_cases h : (BitVec.zeroExtend 32 b &&& 15#32 == 3#32) = true <;> simp [h]

/-- Parse a non-`%%` directive `.spec s :: rest` from `bLoop` (`b1`) through `bLitScan` (`l = 0`),
    zero-length `__fwritex`, `bParseEntry` (`b15`), flags, width (`*` or fixed), precision
    (`.*` or fixed), `states[]`, and `pop_arg` (`b89`) into `bDispatch` (`b90`) with exact
    `coreDispatchArgs`. -/
public theorem core_pass2_parse_to_dispatch_ok {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {sc : SnStreamCfg} {vc : VaListCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fmtAddr nlArgAddr nlTypeAddr fp : BitVec 64} {fmtDq : Dfrac} {v8 : BitVec 128}
    {cnt lPrev off idx : Nat} {allFmtZ acc : List (BitVec 8)}
    {allMems curMems : List FmtArgMem} {s : FmtSpec} {rest : List FmtItem} {F : SepProp}
    (hFNe : sc.fAddr ≠ 0#64)
    (hNotPct : s.conv ≠ .percent)
    (hSyn : FmtItemsSyntaxValid (.spec s :: rest))
    (hMemValid : FmtSpecMemValid s curMems)
    (hVaMatch : VaSlotsMatch vc idx curMems)
    (hDrop : allFmtZ.drop off = fmtItemsFmtBytesZ (.spec s :: rest))
    (hNoOvf : cnt + lPrev < 2 ^ 31)
    (hFmtVa : fmtAddr.toNat + allFmtZ.length ≤ 2 ^ 64)
    (hDispatch :
      ∀ (v8' : BitVec 128) (flEff : FmtFlags) (wNat : Nat) (prec : Option Nat) (xp : Bool)
        (pVal : BitVec 32) (valMem : FmtArgMem),
        wNat < 2 ^ 31 →
        xp = prec.isSome →
        (match prec with
          | none => xp = false ∧ pVal.msb = true
          | some pNat => xp = true ∧ pNat < 2 ^ 31 ∧ pVal = BitVec.ofNat 32 pNat) →
        FmtConvValValid s.conv prec valMem →
        valMem ∈ curMems →
        (fmtSpecConsume s (curMems.map FmtArgMem.toArg)).1 =
          fmtDirectiveBytes flEff wNat prec s.length s.conv valMem.toArg →
        (printfCoreRodataMem symAddr ∗
         CoreFrameStatic ab vc.apAddr nlArgAddr nlTypeAddr ∗
         ptsToUninit (ab 0 + 104#64) 4 ∗
         ptsToUninit (ab 0 + 360#64) 24 ∗
         ptsToU64 (ab 0 + 384#64) .full
           (popArgNarrow ((zigConvArgType s.length s.conv).zeroExtend 32) valMem.rawVal) ∗
         ptsTo fmtAddr fmtDq allFmtZ ∗
         sc.fileOwn true acc ∗
         vc.own (idx + s.argCount) ∗
         fmtArgsMem allMems ∗ F) ⊢
        CoreWpBlk onExit symAddr sc vc ab post bDispatch
          (coreDispatchArgs (cnt + lPrev) sc.fAddr
            (fmtAddr + BitVec.ofNat 64 (off + s.toBytes.length)) fp v8'
            (BitVec.ofNat 64 (0x7fffffff - (cnt + lPrev)))
            (fmtAddr + BitVec.ofNat 64 off) flEff.toMask s.length.stateIdx xp wNat pVal)) :
    (CoreLoopState symAddr sc vc ab fmtAddr nlArgAddr nlTypeAddr fmtDq allFmtZ acc idx allMems ∗ F) ⊢
      CoreWpBlk onExit symAddr sc vc ab post bLoop
        (coreLoopArgs cnt sc.fAddr (fmtAddr + BitVec.ofNat 64 off) lPrev fp v8) := by
  have hFmtLen : allFmtZ.length ≤ 2 ^ 64 := by omega
  have hSynS : FmtSpecSyntaxValid s := hSyn (.spec s) (by simp)
  have hRun : peelLitPctRun (.spec s :: rest) = ([], 0, .spec s :: rest) := by
    simp [peelLitPctRun, peelLeadingLits, peelLeadingPcts, hNotPct]
  have hDropS : allFmtZ.drop off = s.toBytes ++ fmtItemsFmtBytesZ rest := by
    simpa [fmtItemsFmtBytesZ, fmtItemsFmtBytes, FmtItem.toFmtBytes, List.append_assoc] using hDrop
  have hDropSpec : allFmtZ.drop off =
      [0x25#8] ++ (s.flags.toBytes ++ s.width.toBytes ++ s.prec.toBytes ++
        s.length.toBytes ++ [s.conv.toByte]) ++ fmtItemsFmtBytesZ rest := by
    rw [hDropS]; simp [FmtSpec.toBytes, List.append_assoc]
  have hSpecLenEq : s.toBytes.length =
      1 + s.flags.toBytes.length + s.width.toBytes.length +
      s.prec.toBytes.length + s.length.toBytes.length + 1 := by
    simp [FmtSpec.toBytes, List.length_append]; omega
  have hLenDrop := congrArg List.length hDropSpec
  simp only [List.length_drop, List.length_append, List.length_singleton] at hLenDrop
  -- 1. `bLoop → b11` (`lRun = 0`)
  refine Entails.trans (by unfold CoreLoopState; sep_perm : _ ⊢
    ptsTo fmtAddr fmtDq allFmtZ ∗
      (sc.fileOwn true acc ∗ printfCoreRodataMem symAddr ∗
       CoreFrameLoop ab vc.apAddr nlArgAddr nlTypeAddr ∗ vc.own idx ∗ fmtArgsMem allMems ∗ F)) ?_
  refine core_scan_peelLitPctRun_any_ok (ext := printfCoreEnvCtx symAddr sc vc)
    hRun hSyn hDrop (Or.inr (by simp)) hNoOvf (by omega) hFmtLen ?_
  simp only [List.length_nil, Nat.add_zero, Nat.mul_zero]
  -- 2. `b11 → b12 → b13` (`__fwritex(sPtr, 0, f)` with `srcBytes = []`) → `b14` (`lRun = 0`) → `b15`
  prog_steps_block
  rw [ite_eq_right_iff.2 (fun h => absurd (beq_iff_eq.1 h) hFNe)]
  refine Entails.trans (sepConj_mono (Entails.refl _)
    (sepConj_mono (snFileOwn_expose_flag0 sc true acc) (Entails.refl _))) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo sc.fAddr .full [0#8] ∗ (ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn true acc) ∗
      (ptsTo fmtAddr fmtDq allFmtZ ∗ printfCoreRodataMem symAddr ∗
       CoreFrameLoop ab vc.apAddr nlArgAddr nlTypeAddr ∗ vc.own idx ∗ fmtArgsMem allMems ∗ F)) ?_
  prog_steps_block
  rw [ite_eq_right_iff.2 (fun h => by cases h)]
  refine close_slice_wand ?_
  have hEmptyPts : (emp : SepProp) = ptsTo (fmtAddr + BitVec.ofNat 64 off) fmtDq [] := by
    simp [AtomSep.ptsTo_nil]
  have hSrcVa0 : (fmtAddr + BitVec.ofNat 64 off).toNat + ([] : List (BitVec 8)).length ≤ 2 ^ 64 := by
    have := (fmtAddr + BitVec.ofNat 64 off).isLt; simp; omega
  refine Entails.trans (by rw [← hEmptyPts]; sep_perm : _ ⊢
    ptsTo (fmtAddr + BitVec.ofNat 64 off) fmtDq [] ∗ sc.fileOwn true acc ∗
      (ptsTo fmtAddr fmtDq allFmtZ ∗ printfCoreRodataMem symAddr ∗
       CoreFrameLoop ab vc.apAddr nlArgAddr nlTypeAddr ∗ vc.own idx ∗ fmtArgsMem allMems ∗ F)) ?_
  prog_steps_block
  prog_ext_call! (printfCoreEnvCtx_calls_fwritex symAddr sc vc
    (fmtAddr + BitVec.ofNat 64 off) fmtDq true acc []) => r0
  simp only [List.append_nil]
  prog_steps_block
  prog_steps_block
  -- Now at `bParseEntry` (`b15`)!
  let ext := printfCoreEnvCtx symAddr sc vc
  let afterFlags := s.width.toBytes ++ s.prec.toBytes ++ s.length.toBytes ++ [s.conv.toByte]
  let afterWidth := s.prec.toBytes ++ s.length.toBytes ++ [s.conv.toByte]
  let afterPrec := s.length.toBytes ++ [s.conv.toByte]
  have hAFPos : 0 < afterFlags.length := by simp only [afterFlags, List.length_append, List.length_singleton]; omega
  have hAWPos : 0 < afterWidth.length := by simp only [afterWidth, List.length_append, List.length_singleton]; omega
  have hAPPos : 0 < afterPrec.length := by simp only [afterPrec, List.length_append, List.length_singleton]; omega
  let bAfterFlags := afterFlags[0]'hAFPos
  let bAfterWidth := afterWidth[0]'hAWPos
  let bAfterPrec := afterPrec[0]'hAPPos
  have hAfterFlagsProps : ¬ isSpecFlagByte bAfterFlags ∧ bAfterFlags ≠ 0x27#8 := by
    cases h : afterFlags with
    | nil => simp [h] at hAFPos
    | cons b tl =>
      have hb : bAfterFlags = b := by simp [bAfterFlags, h]
      rw [hb]; exact fmtSpec_after_flags_not_flag s hNotPct hSynS b tl h
  have hAfterWidthProps : ¬ isAsciiDigit bAfterWidth ∧ bAfterWidth ≠ 0x2a#8 := by
    cases h : afterWidth with
    | nil => simp [h] at hAWPos
    | cons b tl =>
      have hb : bAfterWidth = b := by simp [bAfterWidth, h]
      rw [hb]; exact fmtSpec_after_width_props s hNotPct b tl h
  have hAfterPrecProps : ¬ isAsciiDigit bAfterPrec ∧ bAfterPrec ≠ 0x2e#8 ∧ bAfterPrec ≠ 0x2a#8 := by
    cases h : afterPrec with
    | nil => simp [h] at hAPPos
    | cons b tl =>
      have hb : bAfterPrec = b := by simp [bAfterPrec, h]
      rw [hb]; exact fmtSpec_after_prec_props s hNotPct b tl h
  let firstB := match s.flags.toBytes with | [] => bAfterFlags | b :: _ => b
  have hOff1 : off + 1 < allFmtZ.length := by omega
  have hB1 : allFmtZ[off + 1]'hOff1 = firstB := by
    have hD1 : allFmtZ.drop off = [0x25#8] ++ (s.flags.toBytes ++ afterFlags) ++ fmtItemsFmtBytesZ rest := by
      simpa [afterFlags, List.append_assoc] using hDropSpec
    have hFApos : 0 < (s.flags.toBytes ++ afterFlags).length := by simp only [List.length_append]; omega
    have h0 := fmtSlice_getElem_at (idx := off + 1) hD1 hFApos (by simp)
    let pick : List (BitVec 8) → BitVec 8 | [] => bAfterFlags | b :: _ => b
    have hE : ∀ (fs : List (BitVec 8)) (h : 0 < (fs ++ afterFlags).length),
        (fs ++ afterFlags)[0]'h = pick fs := by
      intro fs; cases fs with | nil => intro _; rfl | cons b bs => intro _; rfl
    exact h0.trans (hE s.flags.toBytes hFApos)
  have hNotDollar : isAsciiDigit firstB →
      ∃ (h2 : off + 2 < allFmtZ.length), allFmtZ[off + 2]'h2 ≠ 0x24#8 := by
    intro hDig
    have hSpecLen2 : 2 < s.toBytes.length := by
      cases hf : s.flags.toBytes with
      | nil =>
        have hF : firstB = bAfterFlags := by simp [firstB, hf]
        rw [hF] at hDig
        have hWne : s.width.toBytes ≠ [] := by
          intro hW
          have : bAfterFlags = bAfterWidth := by simp [bAfterFlags, bAfterWidth, afterFlags, afterWidth, hW]
          rw [this] at hDig; exact hAfterWidthProps.1 hDig
        have hWlen : 1 ≤ s.width.toBytes.length := List.length_pos_iff.2 hWne
        omega
      | cons b bs =>
        have hFlen : 1 ≤ s.flags.toBytes.length := by simp [hf]
        omega
    have hOff2 : off + 2 < allFmtZ.length := by
      have hSL := congrArg List.length hDropS
      simp only [List.length_drop, List.length_append] at hSL; omega
    refine ⟨hOff2, ?_⟩
    have hD0 : allFmtZ.drop off = [] ++ s.toBytes ++ fmtItemsFmtBytesZ rest := by simpa using hDropS
    have hEq2 : allFmtZ[off + 2]'hOff2 = s.toBytes[2]'hSpecLen2 :=
      fmtSlice_getElem_at (idx := off + 2) hD0 hSpecLen2 (by simp)
    rw [hEq2]; exact fmtSpec_toBytes_ne_dollar s hNotPct _ (List.getElem_mem hSpecLen2)
  -- Reorder to expose `ptsTo fmtAddr` for `b15 → b20 → b26`
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo fmtAddr fmtDq allFmtZ ∗
      (CoreFrameLoop ab vc.apAddr nlArgAddr nlTypeAddr ∗ vc.own idx ∗
       printfCoreRodataMem symAddr ∗ sc.fileOwn true acc ∗ fmtArgsMem allMems ∗ F)) ?_
  -- 3. `b15 → b20`
  refine core_b15_to_b20_any_ok (ext := ext) hFmtLen hOff1 hB1 hNotDollar ?_
  -- 4. `b20 → b26` (flags)
  let offF := off + 1
  have hDropF : allFmtZ.drop off = [0x25#8] ++ s.flags.toBytes ++ (afterFlags ++ fmtItemsFmtBytesZ rest) := by
    simpa [afterFlags, List.append_assoc] using hDropSpec
  have hDropAF : allFmtZ.drop off = ([0x25#8] ++ s.flags.toBytes) ++ afterFlags ++ fmtItemsFmtBytesZ rest := by
    simpa [afterFlags, List.append_assoc] using hDropSpec
  have hStopF : allFmtZ[offF + s.flags.toBytes.length]'(by omega) = bAfterFlags :=
    fmtSlice_getElem_at (idx := offF + s.flags.toBytes.length) hDropAF hAFPos (by simp [offF]; omega)
  refine core_parse_flags_b20_any_ok (ext := ext) hFmtLen hAfterFlagsProps (by omega)
    (fun i hi => fmtSlice_getElem_at (idx := offF + i) hDropF hi (by simp [offF]))
    hStopF (by cases hf : s.flags.toBytes <;> simp [firstB, hf]) ?_
  -- 5. `b26 → b52` (width: fixed or `*`)
  let offW := offF + s.flags.toBytes.length
  let offP := offW + s.width.toBytes.length
  let offL := offP + s.prec.toBytes.length
  have hDropW : allFmtZ.drop off = ([0x25#8] ++ s.flags.toBytes) ++ s.width.toBytes ++ (afterWidth ++ fmtItemsFmtBytesZ rest) := by
    simpa [afterWidth, List.append_assoc] using hDropSpec
  have hDropAW : allFmtZ.drop off = ([0x25#8] ++ s.flags.toBytes ++ s.width.toBytes) ++ afterWidth ++ fmtItemsFmtBytesZ rest := by
    simpa [afterWidth, List.append_assoc] using hDropSpec
  have hStopW : allFmtZ[offP]'(by omega) = bAfterWidth :=
    fmtSlice_getElem_at (idx := offP) hDropAW hAWPos
      (by simp only [offP, offW, offF, List.length_append, List.length_singleton]; omega)
  have hDropP : allFmtZ.drop off = ([0x25#8] ++ s.flags.toBytes ++ s.width.toBytes) ++ s.prec.toBytes ++ (afterPrec ++ fmtItemsFmtBytesZ rest) := by
    simpa [afterPrec, List.append_assoc] using hDropSpec
  have hDropAP : allFmtZ.drop off = ([0x25#8] ++ s.flags.toBytes ++ s.width.toBytes ++ s.prec.toBytes) ++ afterPrec ++ fmtItemsFmtBytesZ rest := by
    simpa [afterPrec, List.append_assoc] using hDropSpec
  have hStopP : allFmtZ[offL]'(by omega) = bAfterPrec :=
    fmtSlice_getElem_at (idx := offL) hDropAP hAPPos
      (by simp only [offL, offP, offW, offF, List.length_append, List.length_singleton]; omega)
  have hDropL : allFmtZ.drop off =
      ([0x25#8] ++ s.flags.toBytes ++ s.width.toBytes ++ s.prec.toBytes) ++ s.length.toBytes ++
      ([s.conv.toByte] ++ fmtItemsFmtBytesZ rest) := by
    simpa [List.append_assoc] using hDropSpec
  have hDropC : allFmtZ.drop off =
      ([0x25#8] ++ s.flags.toBytes ++ s.width.toBytes ++ s.prec.toBytes ++ s.length.toBytes) ++
      [s.conv.toByte] ++ fmtItemsFmtBytesZ rest := by
    simpa [List.append_assoc] using hDropSpec
  have hEndOff : offL + s.length.toBytes.length + 1 = off + s.toBytes.length := by
    dsimp only [offL, offP, offW, offF]; omega
  -- Continuation from `b52` given `(v8', flEff, wNat, idx1, mems1)`
  have hAfterWidth :
      ∀ (v8' : BitVec 128) (flEff : FmtFlags) (wNat idx1 : Nat) (mems1 : List FmtArgMem),
        wNat < 2 ^ 31 →
        FmtSpecPrecMemValid s mems1 →
        VaSlotsMatch vc idx1 mems1 →
        (∀ m, m ∈ mems1 → m ∈ curMems) →
        idx1 + (match s.prec with | .star => 2 | _ => 1) = idx + s.argCount →
        (∀ (prec : Option Nat) (valMem : FmtArgMem),
          (match s.prec, mems1 with
            | .star, .int pv :: vm :: _ =>
              let pi := (pv.truncate 32).toInt
              prec = (if pi < 0 then none else some pi.toNat) ∧ valMem = vm
            | .none, vm :: _ => prec = none ∧ valMem = vm
            | .fixed p, vm :: _ => prec = some p ∧ valMem = vm
            | _, _ => False) →
          (fmtSpecConsume s (curMems.map FmtArgMem.toArg)).1 =
            fmtDirectiveBytes flEff wNat prec s.length s.conv valMem.toArg) →
        (ptsTo fmtAddr fmtDq allFmtZ ∗
         CoreFrameLoop ab vc.apAddr nlArgAddr nlTypeAddr ∗ vc.own idx1 ∗
         printfCoreRodataMem symAddr ∗ sc.fileOwn true acc ∗ fmtArgsMem allMems ∗ F) ⊢
        CoreWpBlk onExit symAddr sc vc ab post 52
          (coreB52Args ext (cnt + lPrev) sc.fAddr (fmtAddr + BitVec.ofNat 64 offP) fp v8'
            (BitVec.ofNat 64 (0x7fffffff - (cnt + lPrev))) (fmtAddr + BitVec.ofNat 64 off)
            flEff.toMask wNat) := by
    intro v8' flEff wNat idx1 mems1 hWLt hPrecMem hVa1 hMemSub hIdxSum hConsume
    -- Continuation from `b77` given `(prec, xp, pVal, idx2, valMem)`
    have hAfterPrec :
        ∀ (prec : Option Nat) (xp : Bool) (pVal : BitVec 32) (idx2 : Nat) (valMem : FmtArgMem)
          (hIdx2 : idx2 < vc.allSlots.length),
          vc.allSlots[idx2]'hIdx2 = valMem.rawVal →
          idx2 + 1 = idx + s.argCount →
          xp = prec.isSome →
          (match prec with
            | none => xp = false ∧ pVal.msb = true
            | some pNat => xp = true ∧ pNat < 2 ^ 31 ∧ pVal = BitVec.ofNat 32 pNat) →
          FmtConvValValid s.conv prec valMem →
          valMem ∈ curMems →
          (fmtSpecConsume s (curMems.map FmtArgMem.toArg)).1 =
            fmtDirectiveBytes flEff wNat prec s.length s.conv valMem.toArg →
          (ptsTo fmtAddr fmtDq allFmtZ ∗
           CoreFrameLoop ab vc.apAddr nlArgAddr nlTypeAddr ∗ vc.own idx2 ∗
           printfCoreRodataMem symAddr ∗ sc.fileOwn true acc ∗ fmtArgsMem allMems ∗ F) ⊢
          CoreWpBlk onExit symAddr sc vc ab post 77
            (coreB77Args ext (cnt + lPrev) sc.fAddr (fmtAddr + BitVec.ofNat 64 offL) fp v8'
              (BitVec.ofNat 64 (0x7fffffff - (cnt + lPrev))) (fmtAddr + BitVec.ofNat 64 off)
              flEff.toMask xp wNat pVal) := by
      intro prec xp pVal idx2 valMem hIdx2 hSlotVal hIdxEnd hXp hPrecRel hValOk hValIn hConsEq
      -- Expose persistent `symStates` from `printfCoreRodataMem` without consuming it
      have hDupRod : printfCoreRodataMem symAddr ⊢
          ptsTo (ext.symAddr symStates) .discarded zigStatesAtom.bytes ∗ printfCoreRodataMem symAddr := by
        have h1 : printfCoreRodataMem symAddr ⊢ printfCoreRodataMem symAddr ∗ printfCoreRodataMem symAddr := by
          rw [← pers_dup (printfCoreRodataMem symAddr)]; exact Entails.refl _
        have h2 : printfCoreRodataMem symAddr ⊢ ptsTo (ext.symAddr symStates) .discarded zigStatesAtom.bytes := by
          unfold printfCoreRodataMem; sep_perm
        exact Entails.trans h1 (sepConj_mono h2 (Entails.refl _))
      refine Entails.trans (by sep_perm : _ ⊢
        printfCoreRodataMem symAddr ∗
          (ptsTo fmtAddr fmtDq allFmtZ ∗ CoreFrameLoop ab vc.apAddr nlArgAddr nlTypeAddr ∗
           vc.own idx2 ∗ sc.fileOwn true acc ∗ fmtArgsMem allMems ∗ F)) ?_
      refine Entails.trans (sepConj_mono hDupRod (Entails.refl _)) ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ptsTo fmtAddr fmtDq allFmtZ ∗ ptsTo (ext.symAddr symStates) .discarded zigStatesAtom.bytes ∗
          (printfCoreRodataMem symAddr ∗ CoreFrameLoop ab vc.apAddr nlArgAddr nlTypeAddr ∗
           vc.own idx2 ∗ sc.fileOwn true acc ∗ fmtArgsMem allMems ∗ F)) ?_
      -- 6. `b77 → b88` (`states[]`)
      refine core_parse_states_any_ok (ext := ext) hNotPct hSynS hFmtLen (by dsimp only [offL, offP, offW, offF]; omega)
        (fun i hi => fmtSlice_getElem_at (idx := offL + i) hDropL hi
          (by simp only [offL, offP, offW, offF, List.length_append, List.length_singleton]; omega))
        (fmtSlice_getElem_at (idx := offL + s.length.toBytes.length) hDropC
          (by simp : 0 < ([s.conv.toByte] : List (BitVec 8)).length)
          (by simp only [offL, offP, offW, offF, List.length_append, List.length_singleton]; omega)) ?_
      -- 7. `b88` (`f ≠ 0`) → `b89` (`pop_arg`) → `b90` (`bDispatch`)
      prog_steps_block
      rw [ite_eq_right_iff.2 (fun h => absurd (beq_iff_eq.1 h) hFNe)]
      unfold CoreFrameLoop CoreFrameStatic
      refine Entails.trans (by sep_perm : _ ⊢
        ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗ ptsToUninit (ab 0 + 384#64) 8 ∗ vc.own idx2 ∗
          (⌜(ab 0).toNat + 7840 ≤ 2 ^ 64 ∧ (ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗
           ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
           ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
           ptsToU32 (ab 0 + 268#64) .full 0#32 ∗
           CoreFrameDead ab nlArgAddr nlTypeAddr ∗
           ptsToUninit (ab 0 + 104#64) 4 ∗
           ptsToUninit (ab 0 + 360#64) 24 ∗
           printfCoreRodataMem symAddr ∗ ptsTo fmtAddr fmtDq allFmtZ ∗
           sc.fileOwn true acc ∗ fmtArgsMem allMems ∗ F)) ?_
      have hArgBounds := zigConvArgType_int_bounds s hNotPct hSynS (fmtConvValValid_noFloat hValOk)
      let popP : PopArgCallParam vc := {
        argAddr := ab 0 + 384#64
        idx := idx2
        st := (zigConvArgType s.length s.conv).zeroExtend 32
        hIdx := hIdx2
      }
      have hStBounds : 9 ≤ popP.st.toNat ∧ popP.st.toNat ≤ 24 := by
        dsimp only [popP]; rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
        exact hArgBounds
      have hTruncSt : BitVec.truncate 32 ((zigConvArgType s.length s.conv).zeroExtend 64) = popP.st :=
        bv32_trunc_zext64_bv8 _
      prog_steps_block
      prog_ext_call! (printfCoreEnvCtx_calls_popArg symAddr sc vc popP) => _
      prog_steps_block
      rw [hEndOff]
      have hSlotEq' : popArgNarrow popP.st (vc.allSlots[idx2]'hIdx2) =
          popArgNarrow ((zigConvArgType s.length s.conv).zeroExtend 32) valMem.rawVal := by
        rw [hSlotVal]
      have hXpZext : BitVec.zeroExtend 64 (BitVec.truncate 32 (if xp = true then 1#64 else 0#64)) =
          if xp = true then 1#64 else 0#64 := by
        cases xp <;> rfl
      rw [hSlotEq', hIdxEnd, hXpZext]
      refine Entails.trans ?_ (hDispatch _ flEff wNat prec xp pVal valMem hWLt hXp hPrecRel hValOk hValIn hConsEq)
      unfold CoreFrameStatic; sep_perm
    -- Dispatch on `s.prec`
    have hPLtSyn : match s.prec with | .fixed p => p < 2 ^ 31 | _ => True := by
      unfold FmtSpecSyntaxValid at hSynS
      cases hc : s.conv with
      | percent => exact absurd hc hNotPct
      | _ => rw [hc] at hSynS; exact hSynS.2.2
    unfold FmtSpecPrecMemValid at hPrecMem
    cases hp : s.prec with
    | star =>
      rw [hp] at hPrecMem hIdxSum
      cases mems1 with
      | nil => cases hPrecMem
      | cons m0 mems1' =>
        cases m0 with
        | str _ _ _ _ | nullStr | f64 _ | f128 _ => cases hPrecMem
        | int pv =>
          cases mems1' with
          | nil => cases hPrecMem
          | cons valMem restM =>
            dsimp only at hPrecMem
            obtain ⟨hVaLen, hVaGet⟩ := hVa1
            have hIdx1Lt : idx1 < vc.allSlots.length := by simp at hVaLen; omega
            have hIdx2Lt : idx1 + 1 < vc.allSlots.length := by simp at hVaLen; omega
            have hSlotP : vc.allSlots[idx1]'hIdx1Lt = pv := by
              have := hVaGet 0 (by simp); simpa [FmtArgMem.rawVal] using this
            have hSlotV : vc.allSlots[idx1 + 1]'hIdx2Lt = valMem.rawVal := by
              have := hVaGet 1 (by simp); simpa using this
            have hP2 : s.prec.toBytes.length = 2 := by simp [hp, FmtPrec.toBytes]
            have hOffL : offL = offP + 2 := by simp [offL, hP2]
            have hOffPLt : offP + 2 < allFmtZ.length := by dsimp only [offP, offW, offF]; omega
            have hDot : allFmtZ[offP]'(by omega) = 0x2e#8 := by
              have h0 := fmtSlice_getElem_at (idx := offP) hDropP (by omega : 0 < s.prec.toBytes.length)
                (by simp only [offP, offW, offF, List.length_append, List.length_singleton]; omega)
              simpa [hp, FmtPrec.toBytes] using h0
            have hStar : allFmtZ[offP + 1]'(by omega) = 0x2a#8 := by
              have h1 := fmtSlice_getElem_at (idx := offP + 1) hDropP (by omega : 1 < s.prec.toBytes.length)
                (by simp only [offP, offW, offF, List.length_append, List.length_singleton]; omega)
              simpa [hp, FmtPrec.toBytes] using h1
            unfold CoreFrameLoop CoreFrameStatic
            refine Entails.trans (by sep_perm : _ ⊢
              ptsTo fmtAddr fmtDq allFmtZ ∗ ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗
                ptsToU32 (ab 0 + 268#64) .full 0#32 ∗ vc.own idx1 ∗
                (⌜(ab 0).toNat + 7840 ≤ 2 ^ 64 ∧ (ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗
                 ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
                 ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
                 CoreFrameDead ab nlArgAddr nlTypeAddr ∗
                 ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
                 ptsToUninit (ab 0 + 384#64) 8 ∗
                 printfCoreRodataMem symAddr ∗ sc.fileOwn true acc ∗ fmtArgsMem allMems ∗ F)) ?_
            refine core_pass2_star_prec_ok hFNe hFmtLen hAfterPrecProps.1 hOffPLt
              hDot hStar (by simpa [hOffL] using hStopP) hIdx1Lt ?_
            dsimp only
            rw [← hOffL, hSlotP]
            let p32 := pv.truncate 32
            let precOpt := if p32.msb then none else some p32.toNat
            have hPrecRel : match precOpt with
                | none => (!p32.msb) = false ∧ p32.msb = true
                | some pNat => (!p32.msb) = true ∧ pNat < 2 ^ 31 ∧ p32 = BitVec.ofNat 32 pNat := by
              by_cases hm : p32.msb = true
              · simp [precOpt, hm]
              · have hmF : p32.msb = false := by cases h : p32.msb <;> simp_all
                obtain ⟨_, hLt, _, _⟩ := bv32_signed_nonneg_props p32 hmF
                simp [precOpt, hmF, hLt, BitVec.ofNat_toNat]
            have hPrecEq : precOpt = if p32.toInt < 0 then none else some p32.toInt.toNat := by
              by_cases hm : p32.msb = true
              · have hNeg : p32.toInt < 0 := by
                  have h := BitVec.msb_eq_decide (x := p32); rw [hm] at h
                  have hge := of_decide_eq_true h.symm
                  unfold BitVec.toInt
                  rw [ite_eq_right_iff.2 (fun h' => by omega)]; omega
                simp [precOpt, hm, hNeg]
              · have hmF : p32.msb = false := by cases h : p32.msb <;> simp_all
                obtain ⟨hToNat, _, _, hNotLt⟩ := bv32_signed_nonneg_props p32 hmF
                simp [precOpt, hmF, hNotLt, hToNat]
            have hXpEq : (!p32.msb) = precOpt.isSome := by
              dsimp only [precOpt]; cases p32.msb <;> rfl
            have hConsEq := hConsume precOpt valMem (by rw [hp]; exact ⟨hPrecEq, rfl⟩)
            refine Entails.trans (by unfold CoreFrameLoop CoreFrameStatic; sep_perm : _ ⊢
              ptsTo fmtAddr fmtDq allFmtZ ∗ CoreFrameLoop ab vc.apAddr nlArgAddr nlTypeAddr ∗
                vc.own (idx1 + 1) ∗ printfCoreRodataMem symAddr ∗ sc.fileOwn true acc ∗
                fmtArgsMem allMems ∗ F) ?_
            exact hAfterPrec precOpt (!p32.msb) p32 (idx1 + 1) valMem hIdx2Lt hSlotV
              (by omega) hXpEq hPrecRel hPrecMem (hMemSub valMem (by simp)) hConsEq
    | none =>
      rw [hp] at hPrecMem hIdxSum
      cases mems1 with
      | nil => cases hPrecMem
      | cons valMem restM =>
        dsimp only at hPrecMem
        obtain ⟨hVaLen, hVaGet⟩ := hVa1
        have hIdx1Lt : idx1 < vc.allSlots.length := by simp at hVaLen; omega
        have hSlotV : vc.allSlots[idx1]'hIdx1Lt = valMem.rawVal := by
          have := hVaGet 0 (by simp); simpa using this
        have hConsEq := hConsume none valMem (by rw [hp]; exact ⟨rfl, rfl⟩)
        refine core_parse_fixed_prec_any_ok (ext := ext) (prec := .none) (fun h => by cases h) trivial
          hFmtLen ⟨hAfterPrecProps.1, hAfterPrecProps.2.1⟩ (by simp [FmtPrec.toBytes]; omega)
          (fun i hi => by simp [FmtPrec.toBytes] at hi)
          (by simpa [offL, hp, FmtPrec.toBytes] using hStopP) ?_
        have hOffEq : offP + FmtPrec.none.toBytes.length = offL := by simp [offL, hp, FmtPrec.toBytes]
        rw [hOffEq]
        exact hAfterPrec none false 0xffffffff#32 idx1 valMem hIdx1Lt hSlotV hIdxSum rfl
          ⟨rfl, rfl⟩ hPrecMem (hMemSub valMem (by simp)) hConsEq
    | fixed p =>
      rw [hp] at hPrecMem hIdxSum hPLtSyn
      cases mems1 with
      | nil => cases hPrecMem
      | cons valMem restM =>
        dsimp only at hPrecMem
        obtain ⟨hVaLen, hVaGet⟩ := hVa1
        have hIdx1Lt : idx1 < vc.allSlots.length := by simp at hVaLen; omega
        have hSlotV : vc.allSlots[idx1]'hIdx1Lt = valMem.rawVal := by
          have := hVaGet 0 (by simp); simpa using this
        have hConsEq := hConsume (some p) valMem (by rw [hp]; exact ⟨rfl, rfl⟩)
        have hPLen : (FmtPrec.fixed p).toBytes.length = s.prec.toBytes.length := by rw [hp]
        have hPRange : offP + (FmtPrec.fixed p).toBytes.length < allFmtZ.length := by
          dsimp only [offP, offW, offF]; omega
        refine core_parse_fixed_prec_any_ok (ext := ext) (prec := .fixed p) (fun h => by cases h) hPLtSyn
          hFmtLen ⟨hAfterPrecProps.1, hAfterPrecProps.2.1⟩ hPRange
          (fun i hi => by
            have hi' : i < s.prec.toBytes.length := by omega
            have h1 := fmtSlice_getElem_at (idx := offP + i) hDropP hi'
              (by simp only [offP, offW, offF, List.length_append, List.length_singleton]; omega)
            simpa [hp] using h1)
          (by simpa [offL, hp] using hStopP) ?_
        have hOffEq : offP + (FmtPrec.fixed p).toBytes.length = offL := by simp [offL, hp]
        rw [hOffEq]
        exact hAfterPrec (some p) true (BitVec.ofNat 32 p) idx1 valMem hIdx1Lt hSlotV hIdxSum rfl
          ⟨rfl, hPLtSyn, rfl⟩ hPrecMem (hMemSub valMem (by simp)) hConsEq
  -- Dispatch on `s.width`
  have hWLtSyn : match s.width with | .fixed w => w < 2 ^ 31 | _ => True := by
    unfold FmtSpecSyntaxValid at hSynS
    cases hc : s.conv with
    | percent => exact absurd hc hNotPct
    | _ => rw [hc] at hSynS; exact hSynS.2.1
  have hMemSpec := fmtSpecMemValid_nonpct s curMems hNotPct hMemValid
  cases hw : s.width with
  | star =>
    rw [hw] at hMemSpec
    cases curMems with
    | nil => cases hMemSpec
    | cons m0 mems1 =>
      cases m0 with
      | str _ _ _ _ | nullStr | f64 _ | f128 _ => cases hMemSpec
      | int wv =>
        obtain ⟨hNeMin, hPrecMem⟩ := hMemSpec
        obtain ⟨hVaLen, hVaGet⟩ := hVaMatch
        have hIdxLt : idx < vc.allSlots.length := by simp at hVaLen; omega
        have hSlotW : vc.allSlots[idx]'hIdxLt = wv := by
          have := hVaGet 0 (by simp); simpa [FmtArgMem.rawVal] using this
        have hVa1 : VaSlotsMatch vc (idx + 1) mems1 :=
          ⟨by simp at hVaLen; omega, fun k hk => by
            have := hVaGet (k + 1) (by simp; omega)
            have hEq : idx + (k + 1) = idx + 1 + k := by omega
            simpa [hEq] using this⟩
        have hW1 : s.width.toBytes.length = 1 := by simp [hw, FmtWidth.toBytes]
        have hOffP : offP = offW + 1 := by simp [offP, hW1]
        have hbAF : bAfterFlags = 0x2a#8 := by simp [bAfterFlags, afterFlags, hw, FmtWidth.toBytes]
        rw [hbAF]
        unfold CoreFrameLoop CoreFrameStatic
        refine Entails.trans (by sep_perm : _ ⊢
          ptsTo fmtAddr fmtDq allFmtZ ∗ ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗
            ptsToU32 (ab 0 + 268#64) .full 0#32 ∗ vc.own idx ∗
            (⌜(ab 0).toNat + 7840 ≤ 2 ^ 64 ∧ (ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗
             ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
             ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
             CoreFrameDead ab nlArgAddr nlTypeAddr ∗
             ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
             ptsToUninit (ab 0 + 384#64) 8 ∗
             printfCoreRodataMem symAddr ∗ sc.fileOwn true acc ∗ fmtArgsMem allMems ∗ F)) ?_
        have hOffW1 : offW + 1 < allFmtZ.length := by dsimp only [offW, offF]; omega
        refine core_pass2_star_width_ok hFNe hFmtLen hAfterWidthProps.1
          hOffW1 (by simpa [hOffP] using hStopW) hIdxLt
          (by rw [hSlotW]; exact hNeMin) ?_
        rw [← hOffP, hSlotW]
        let wi := (wv.truncate 32).toInt
        let fl1 := if wi < 0 then { s.flags with leftAdj := true } else s.flags
        let w1 := if wi < 0 then wi.natAbs else wi.toNat
        have hW1Lt : w1 < 2 ^ 31 := by
          by_cases hm : (wv.truncate 32).msb = true
          · obtain ⟨_, hLt, _, hNeg⟩ := bv32_signed_neg_props (wv.truncate 32) hm hNeMin
            simp only [w1, wi, hNeg, ↓reduceIte]; omega
          · have hmF : (wv.truncate 32).msb = false := by cases h : (wv.truncate 32).msb <;> simp_all
            obtain ⟨hNat, hLt, _, hNotNeg⟩ := bv32_signed_nonneg_props (wv.truncate 32) hmF
            simp only [w1, wi, hNotNeg, ↓reduceIte]; omega
        have hIdxSum : idx + 1 + (match s.prec with | .star => 2 | _ => 1) = idx + s.argCount := by
          unfold FmtSpec.argCount
          cases hc : s.conv with
          | percent => exact absurd hc hNotPct
          | _ => rw [hw]; cases s.prec <;> simp <;> omega
        refine Entails.trans (by unfold CoreFrameLoop CoreFrameStatic; sep_perm : _ ⊢
          ptsTo fmtAddr fmtDq allFmtZ ∗ CoreFrameLoop ab vc.apAddr nlArgAddr nlTypeAddr ∗
            vc.own (idx + 1) ∗ printfCoreRodataMem symAddr ∗ sc.fileOwn true acc ∗
            fmtArgsMem allMems ∗ F) ?_
        refine hAfterWidth _ fl1 w1 (idx + 1) mems1 hW1Lt hPrecMem hVa1 (fun _ hm => List.mem_cons_of_mem _ hm) hIdxSum ?_
        intro prec valMem hRel
        rw [fmtSpecConsume_nonpct_fst s _ hNotPct]
        simp only [hw, List.map_cons, List.headD_cons, List.tail_cons, FmtArgMem.toArg, FmtArg.asInt64]
        by_cases hWNeg : wi < 0
        · simp only [wi, hWNeg, ↓reduceIte, fl1, w1]
          cases hp' : s.prec with
          | none =>
            rw [hp'] at hRel
            cases mems1 with
            | nil => cases hRel
            | cons vm tl => obtain ⟨rfl, rfl⟩ := hRel; rfl
          | fixed p =>
            rw [hp'] at hRel
            cases mems1 with
            | nil => cases hRel
            | cons vm tl => obtain ⟨rfl, rfl⟩ := hRel; rfl
          | star =>
            rw [hp'] at hRel
            cases mems1 with
            | nil => cases hRel
            | cons m1 tl1 =>
              cases m1 with
              | str _ _ _ _ | nullStr | f64 _ | f128 _ => cases hRel
              | int pv =>
                cases tl1 with
                | nil => cases hRel
                | cons vm tl2 =>
                  obtain ⟨rfl, rfl⟩ := hRel
                  dsimp only
                  simp only [List.map_cons, List.headD_cons, List.tail_cons, FmtArgMem.toArg]
                  by_cases hPNeg : (pv.truncate 32).toInt < 0 <;> simp only [hPNeg, ↓reduceIte, List.headD_cons]
        · simp only [wi, hWNeg, ↓reduceIte, fl1, w1]
          cases hp' : s.prec with
          | none =>
            rw [hp'] at hRel
            cases mems1 with
            | nil => cases hRel
            | cons vm tl => obtain ⟨rfl, rfl⟩ := hRel; rfl
          | fixed p =>
            rw [hp'] at hRel
            cases mems1 with
            | nil => cases hRel
            | cons vm tl => obtain ⟨rfl, rfl⟩ := hRel; rfl
          | star =>
            rw [hp'] at hRel
            cases mems1 with
            | nil => cases hRel
            | cons m1 tl1 =>
              cases m1 with
              | str _ _ _ _ | nullStr | f64 _ | f128 _ => cases hRel
              | int pv =>
                cases tl1 with
                | nil => cases hRel
                | cons vm tl2 =>
                  obtain ⟨rfl, rfl⟩ := hRel
                  dsimp only
                  simp only [List.map_cons, List.headD_cons, List.tail_cons, FmtArgMem.toArg]
                  by_cases hPNeg : (pv.truncate 32).toInt < 0 <;> simp only [hPNeg, ↓reduceIte, List.headD_cons]
  | none =>
    rw [hw] at hMemSpec
    have hbAF : bAfterFlags = bAfterWidth := by
      simp [bAfterFlags, bAfterWidth, afterFlags, afterWidth, hw, FmtWidth.toBytes]
    have hIdxSum : idx + (match s.prec with | .star => 2 | _ => 1) = idx + s.argCount := by
      unfold FmtSpec.argCount
      cases hc : s.conv with
      | percent => exact absurd hc hNotPct
      | _ => rw [hw]; cases s.prec <;> simp
    refine core_parse_fixed_width_any_ok (ext := ext) (width := .none) (fun h => by cases h) trivial
      hFmtLen hAfterWidthProps (by simp [FmtWidth.toBytes]; omega)
      (fun i hi => by simp [FmtWidth.toBytes] at hi)
      (by simpa [offP, hw, FmtWidth.toBytes] using hStopW) (by simp [FmtWidth.toBytes, hbAF]) ?_
    have hOffEq : offW + FmtWidth.none.toBytes.length = offP := by simp [offP, hw, FmtWidth.toBytes]
    rw [hOffEq]
    refine hAfterWidth _ s.flags 0 idx curMems (by decide) hMemSpec hVaMatch (fun _ hm => hm) hIdxSum ?_
    intro prec valMem hRel
    rw [fmtSpecConsume_nonpct_fst s _ hNotPct]
    simp only [hw]
    cases hp' : s.prec with
    | none =>
      rw [hp'] at hRel
      cases curMems with
      | nil => cases hRel
      | cons vm tl => obtain ⟨rfl, rfl⟩ := hRel; rfl
    | fixed p =>
      rw [hp'] at hRel
      cases curMems with
      | nil => cases hRel
      | cons vm tl => obtain ⟨rfl, rfl⟩ := hRel; rfl
    | star =>
      rw [hp'] at hRel
      cases curMems with
      | nil => cases hRel
      | cons m1 tl1 =>
        cases m1 with
        | str _ _ _ _ | nullStr | f64 _ | f128 _ => cases hRel
        | int pv =>
          cases tl1 with
          | nil => cases hRel
          | cons vm tl2 =>
            obtain ⟨rfl, rfl⟩ := hRel
            dsimp only
            simp only [List.map_cons, List.headD_cons, List.tail_cons, FmtArgMem.toArg, FmtArg.asInt64]
            by_cases hPNeg : (pv.truncate 32).toInt < 0 <;> simp only [hPNeg, ↓reduceIte, List.headD_cons]
  | fixed w =>
    rw [hw] at hMemSpec hWLtSyn
    have hWLen : (FmtWidth.fixed w).toBytes.length = s.width.toBytes.length := by rw [hw]
    have hWRange : offW + (FmtWidth.fixed w).toBytes.length < allFmtZ.length := by
      dsimp only [offW, offF]; omega
    have hFirstW : match (FmtWidth.fixed w).toBytes with | [] => bAfterFlags = bAfterWidth | b :: _ => bAfterFlags = b := by
      cases hw' : (FmtWidth.fixed w).toBytes with
      | nil => simp [bAfterFlags, bAfterWidth, afterFlags, afterWidth, hw, hw']
      | cons b bs => simp [bAfterFlags, afterFlags, hw, hw']
    have hIdxSum : idx + (match s.prec with | .star => 2 | _ => 1) = idx + s.argCount := by
      unfold FmtSpec.argCount
      cases hc : s.conv with
      | percent => exact absurd hc hNotPct
      | _ => rw [hw]; cases s.prec <;> simp
    refine core_parse_fixed_width_any_ok (ext := ext) (width := .fixed w) (fun h => by cases h) hWLtSyn
      hFmtLen hAfterWidthProps hWRange
      (fun i hi => by
        have hi' : i < s.width.toBytes.length := by omega
        have h1 := fmtSlice_getElem_at (idx := offW + i) hDropW hi'
          (by simp only [offW, offF, List.length_append, List.length_singleton]; omega)
        simpa [hw] using h1)
      (by simpa [offP, hw] using hStopW) hFirstW ?_
    have hOffEq : offW + (FmtWidth.fixed w).toBytes.length = offP := by simp [offP, hw]
    rw [hOffEq]
    refine hAfterWidth _ s.flags w idx curMems hWLtSyn hMemSpec hVaMatch (fun _ hm => hm) hIdxSum ?_
    intro prec valMem hRel
    rw [fmtSpecConsume_nonpct_fst s _ hNotPct]
    simp only [hw]
    cases hp' : s.prec with
    | none =>
      rw [hp'] at hRel
      cases curMems with
      | nil => cases hRel
      | cons vm tl => obtain ⟨rfl, rfl⟩ := hRel; rfl
    | fixed p =>
      rw [hp'] at hRel
      cases curMems with
      | nil => cases hRel
      | cons vm tl => obtain ⟨rfl, rfl⟩ := hRel; rfl
    | star =>
      rw [hp'] at hRel
      cases curMems with
      | nil => cases hRel
      | cons m1 tl1 =>
        cases m1 with
        | str _ _ _ _ | nullStr | f64 _ | f128 _ => cases hRel
        | int pv =>
          cases tl1 with
          | nil => cases hRel
          | cons vm tl2 =>
            obtain ⟨rfl, rfl⟩ := hRel
            dsimp only
            simp only [List.map_cons, List.headD_cons, List.tail_cons, FmtArgMem.toArg, FmtArg.asInt64]
            by_cases hPNeg : (pv.truncate 32).toInt < 0 <;> simp only [hPNeg, ↓reduceIte, List.headD_cons]

private theorem arm64_wpTerm_switch {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {blkId : BlockId} {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {scrutVar : VarId} {arms : List (BlockId × List VarId)} {defTgt : Option (BlockId × List VarId)}
    {env : List Val} {P : SepProp} (idx : Nat) {tgt : BlockId} {argVars : List VarId}
    (hScrut : (envGet env scrutVar).asNat = idx)
    (hTarget : (arms[idx]? <|> defTgt) = some (tgt, argVars))
    (hJump : P ⊢ jump tgt (envGetList env argVars)) :
    P ⊢ wpTerm (progArch arm64V4Arch .erased printfCoreProg ext {} (fun o _ => onExit o))
          .erased ext blkId jump post tailPost (.switch scrutVar arms defTgt) env :=
  wpTerm_switch_erased (A := progArch arm64V4Arch .erased printfCoreProg ext {} (fun o _ => onExit o))
    hScrut hTarget rfl hJump

/-- Environment-generic dispatch from `bDispatch` (`b90`) through `b91`, `b92`/`b96`, and `bSwitch`
    (`b93`) into the exact target arm block `coreParseArmTarget s.conv ...` (`bArmInt`, `bArmUint`,
    `bArmPtr`, `bArmHex`, `bArmOct`, `bArmChar`, `bArmStr`, or `bFloatEntry = 102`). -/
public theorem core_dispatch_to_arm_any_ok {onExit : ProcessOutcome → Prop}
    {ext : Arm64EnvCtx} {sc : SnStreamCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fmtAddr fp cntRem aPtr : BitVec 64} {fmtDq : Dfrac} {v8 : BitVec 128}
    {cnt offEnd wNat : Nat} {flEff : FmtFlags} {xp : Bool} {pVal : BitVec 32}
    {allFmtZ acc : List (BitVec 8)} {s : FmtSpec} {F : SepProp}
    (hNotPct : s.conv ≠ .percent)
    (hSyn : FmtSpecSyntaxValid s)
    (hFmtLen : allFmtZ.length ≤ 2 ^ 64)
    (hOff : offEnd < allFmtZ.length)
    (hConvByte : allFmtZ[offEnd]'hOff = s.conv.toByte)
    (hArm :
      let tgt := coreParseArmTarget s.conv cnt sc.fAddr
        (fmtAddr + BitVec.ofNat 64 (offEnd + 1)) fp v8 cntRem flEff xp wNat pVal
      (ptsTo fmtAddr fmtDq allFmtZ ∗ sc.fileOwn true acc ∗ F) ⊢
        CoreAnyWpBlk onExit ext ab post tgt.1 tgt.2) :
    (ptsTo fmtAddr fmtDq allFmtZ ∗ sc.fileOwn true acc ∗ F) ⊢
      CoreAnyWpBlk onExit ext ab post bDispatch
        (coreDispatchArgs cnt sc.fAddr (fmtAddr + BitVec.ofNat 64 (offEnd + 1)) fp v8 cntRem aPtr
          flEff.toMask s.length.stateIdx xp wNat pVal) := by
  -- 1. `b90`: check `f->flags & F_ERR` via `snFileOwn_expose_flag0`
  dsimp only [bDispatch, coreDispatchArgs]
  generalize hXpVal : (if xp then 1#64 else 0#64) = xpVal
  generalize hStVal : (BitVec.ofNat 64 s.length.stateIdx : BitVec W.w64.bits) = stVal
  refine Entails.trans (by sep_perm : _ ⊢
    sc.fileOwn true acc ∗ (ptsTo fmtAddr fmtDq allFmtZ ∗ F)) ?_
  refine Entails.trans (sepConj_mono (snFileOwn_expose_flag0 sc true acc) (Entails.refl _)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo sc.fAddr .full [0#8] ∗ (ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn true acc) ∗
      (ptsTo fmtAddr fmtDq allFmtZ ∗ F)) ?_
  prog_steps_block
  rw [show (BitVec.zeroExtend W.w64.bits ([0#8] : List (BitVec 8))[0] &&& 32#64 != 0#64) = false from rfl,
    ite_eq_right_iff.2 (fun h => by cases h)]
  refine close_slice_wand ?_
  -- 2. `b91`: `ldurb w8, [sPtr, #-1]` reads `s.conv.toByte` at `fmtAddr + offEnd`
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo fmtAddr fmtDq allFmtZ ∗ (sc.fileOwn true acc ∗ F)) ?_
  refine with_fmt_byte hOff hFmtLen hConvByte ?_
  have hSub1 : (fmtAddr + BitVec.ofNat 64 (offEnd + 1)) + 0xffffffffffffffff#64 =
      fmtAddr + BitVec.ofNat 64 offEnd := by
    have h1 : BitVec.ofNat 64 (offEnd + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 offEnd := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    rw [BitVec.add_assoc, h1]
  rw [← hSub1]
  prog_steps_block
  have hFlNoZero : flEff.toMask &&& 0xfffeffff#32 =
      ({ flEff with zeroPad := false }).toMask := fmtFlags_and_noZeroPad flEff
  have hFlNorm :
      (if (flEff.toMask &&& 0x2000#32 == 0#32) = true
       then flEff.toMask
       else flEff.toMask &&& 0xfffeffff#32) =
      (fmtNormFlags flEff).toMask := fmtFlags_norm_csel flEff
  rw [hFlNorm]
  have hLenNone : (s.conv = .c ∨ s.conv = .s ∨ s.conv = .p) → s.length = .none := by
    intro hCsp
    unfold FmtSpecSyntaxValid at hSyn
    rcases hCsp with hc | hc | hc
    · rw [hc] at hSyn; exact hSyn.1 (Or.inl rfl)
    · rw [hc] at hSyn; exact hSyn.1 (Or.inr (Or.inl rfl))
    · rw [hc] at hSyn; exact hSyn.1 (Or.inr (Or.inr (Or.inl rfl)))
  -- Case split on all 15 concrete non-percent conversions so `b91`, `b92`/`b96`, and `bSwitch` (`b93`) reduce directly!
  cases hc : s.conv with
  | percent => exact absurd hc hNotPct
  | d =>
    rw [b91_char_reduce FmtConv.d.toByte stVal rfl]
    rw [ite_eq_right_iff.2 (fun h => absurd h (by decide))]
    prog_steps_block
    rw [ite_eq_right_iff.2 (fun h => absurd h (by decide))]
    prog_steps_block
    apply arm64_wpTerm_switch 17
    · dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.asNat]; decide
    · rfl
    dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    rw [← hXpVal, hSub1]
    exact close_fmt_byte (by rw [hc] at hArm; exact hArm)
  | i =>
    rw [b91_char_reduce FmtConv.i.toByte stVal rfl]
    rw [ite_eq_right_iff.2 (fun h => absurd h (by decide))]
    prog_steps_block
    rw [ite_eq_right_iff.2 (fun h => absurd h (by decide))]
    prog_steps_block
    apply arm64_wpTerm_switch 22
    · dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.asNat]; decide
    · rfl
    dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    rw [← hXpVal, hSub1]
    exact close_fmt_byte (by rw [hc] at hArm; exact hArm)
  | u =>
    rw [b91_char_reduce FmtConv.u.toByte stVal rfl]
    rw [ite_eq_right_iff.2 (fun h => absurd h (by decide))]
    prog_steps_block
    rw [ite_eq_right_iff.2 (fun h => absurd h (by decide))]
    prog_steps_block
    apply arm64_wpTerm_switch 34
    · dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.asNat]; decide
    · rfl
    dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    rw [← hXpVal, hSub1]
    exact close_fmt_byte (by rw [hc] at hArm; exact hArm)
  | x =>
    rw [b91_char_reduce FmtConv.x.toByte stVal rfl]
    rw [ite_eq_right_iff.2 (fun h => absurd h (by decide))]
    prog_steps_block
    rw [ite_eq_right_iff.2 (fun h => absurd h (by decide))]
    prog_steps_block
    apply arm64_wpTerm_switch 37
    · dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.asNat]; decide
    · rfl
    dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    rw [← hXpVal, hSub1]
    exact close_fmt_byte (by rw [hc] at hArm; exact hArm)
  | X =>
    rw [b91_char_reduce FmtConv.X.toByte stVal rfl]
    rw [ite_eq_right_iff.2 (fun h => absurd h (by decide))]
    prog_steps_block
    rw [ite_eq_right_iff.2 (fun h => absurd h (by decide))]
    prog_steps_block
    apply arm64_wpTerm_switch 5
    · dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.asNat]; decide
    · rfl
    dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    rw [← hXpVal, hSub1]
    exact close_fmt_byte (by rw [hc] at hArm; exact hArm)
  | o =>
    rw [b91_char_reduce FmtConv.o.toByte stVal rfl]
    rw [ite_eq_right_iff.2 (fun h => absurd h (by decide))]
    prog_steps_block
    rw [ite_eq_right_iff.2 (fun h => absurd h (by decide))]
    prog_steps_block
    apply arm64_wpTerm_switch 28
    · dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.asNat]; decide
    · rfl
    dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    rw [← hXpVal, hSub1]
    exact close_fmt_byte (by rw [hc] at hArm; exact hArm)
  | p =>
    rw [b91_char_reduce FmtConv.p.toByte stVal rfl]
    rw [ite_eq_right_iff.2 (fun h => absurd h (by decide))]
    prog_steps_block
    rw [ite_eq_right_iff.2 (fun h => absurd h (by decide))]
    prog_steps_block
    apply arm64_wpTerm_switch 29
    · dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.asNat]; decide
    · rfl
    dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    rw [← hXpVal, hSub1]
    exact close_fmt_byte (by rw [hc] at hArm; exact hArm)
  | c =>
    have hl : s.length = .none := hLenNone (Or.inl hc)
    have hSt0 : stVal = 0#64 := by rw [← hStVal, hl]; rfl
    simp only [hc, hSt0, FmtConv.toByte] at *
    simp only [b91_char_reduce_st0 99#8]
    rw [ite_eq_right_iff.2 (fun h => absurd h (by decide))]
    prog_steps_block
    rw [ite_eq_right_iff.2 (fun h => absurd h (by decide))]
    prog_steps_block
    apply arm64_wpTerm_switch 16
    · dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.asNat]; decide
    · rfl
    dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    rw [hFlNoZero, hSub1]
    exact close_fmt_byte hArm
  | s =>
    have hl : s.length = .none := hLenNone (Or.inr (Or.inl hc))
    have hSt0 : stVal = 0#64 := by rw [← hStVal, hl]; rfl
    simp only [hc, hSt0, FmtConv.toByte] at *
    simp only [b91_char_reduce_st0 115#8]
    rw [ite_eq_right_iff.2 (fun h => absurd h (by decide))]
    prog_steps_block
    rw [ite_eq_right_iff.2 (fun h => absurd h (by decide))]
    prog_steps_block
    apply arm64_wpTerm_switch 32
    · dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.asNat]; decide
    · rfl
    dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    rw [hFlNoZero, hSub1]
    exact close_fmt_byte hArm
  | e =>
    rw [b91_char_reduce FmtConv.e.toByte stVal rfl]
    rw [ite_eq_right_iff.2 (fun h => absurd h (by decide))]
    prog_steps_block
    rw [ite_eq_right_iff.2 (fun h => absurd h (by decide))]
    prog_steps_block
    apply arm64_wpTerm_switch 18
    · dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.asNat]; decide
    · rfl
    dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    rw [hFlNoZero, ← hXpVal, hSub1]
    exact close_fmt_byte (by rw [hc] at hArm; exact hArm)
  | f =>
    rw [b91_char_reduce FmtConv.f.toByte stVal rfl]
    rw [ite_eq_right_iff.2 (fun h => absurd h (by decide))]
    prog_steps_block
    rw [ite_eq_right_iff.2 (fun h => absurd h (by decide))]
    prog_steps_block
    apply arm64_wpTerm_switch 19
    · dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.asNat]; decide
    · rfl
    dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    rw [hFlNoZero, ← hXpVal, hSub1]
    exact close_fmt_byte (by rw [hc] at hArm; exact hArm)
  | g =>
    rw [b91_char_reduce FmtConv.g.toByte stVal rfl]
    rw [ite_eq_right_iff.2 (fun h => absurd h (by decide))]
    prog_steps_block
    rw [ite_eq_right_iff.2 (fun h => absurd h (by decide))]
    prog_steps_block
    apply arm64_wpTerm_switch 20
    · dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.asNat]; decide
    · rfl
    dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    rw [hFlNoZero, ← hXpVal, hSub1]
    exact close_fmt_byte (by rw [hc] at hArm; exact hArm)
  | E =>
    rw [b91_char_reduce FmtConv.E.toByte stVal rfl]
    rw [ite_eq_left_iff.2 (fun h => absurd (by decide) h)]
    prog_steps_block
    rw [ite_eq_left_iff.2 (fun h => absurd (by decide) h)]
    rw [hFlNoZero, ← hXpVal, hSub1]
    exact close_fmt_byte (by rw [hc] at hArm; exact hArm)
  | F =>
    rw [b91_char_reduce FmtConv.F.toByte stVal rfl]
    rw [ite_eq_left_iff.2 (fun h => absurd (by decide) h)]
    prog_steps_block
    rw [ite_eq_left_iff.2 (fun h => absurd (by decide) h)]
    rw [hFlNoZero, ← hXpVal, hSub1]
    exact close_fmt_byte (by rw [hc] at hArm; exact hArm)
  | G =>
    rw [b91_char_reduce FmtConv.G.toByte stVal rfl]
    rw [ite_eq_left_iff.2 (fun h => absurd (by decide) h)]
    prog_steps_block
    rw [ite_eq_left_iff.2 (fun h => absurd (by decide) h)]
    rw [hFlNoZero, ← hXpVal, hSub1]
    exact close_fmt_byte (by rw [hc] at hArm; exact hArm)

/-- Dispatch from `bDispatch` (`b90`) through `b91`, `b92`/`b96`, and `bSwitch` (`b93`) into the
    exact target arm block `coreParseArmTarget s.conv ...`. -/
public theorem core_pass2_dispatch_to_arm_ok {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {sc : SnStreamCfg} {vc : VaListCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fmtAddr fp cntRem aPtr : BitVec 64} {fmtDq : Dfrac} {v8 : BitVec 128}
    {cnt offEnd wNat : Nat} {flEff : FmtFlags} {xp : Bool} {pVal : BitVec 32}
    {allFmtZ acc : List (BitVec 8)} {s : FmtSpec} {F : SepProp}
    (hNotPct : s.conv ≠ .percent)
    (hSyn : FmtSpecSyntaxValid s)
    (hFmtLen : allFmtZ.length ≤ 2 ^ 64)
    (hOff : offEnd < allFmtZ.length)
    (hConvByte : allFmtZ[offEnd]'hOff = s.conv.toByte)
    (hArm :
      let tgt := coreParseArmTarget s.conv cnt sc.fAddr
        (fmtAddr + BitVec.ofNat 64 (offEnd + 1)) fp v8 cntRem flEff xp wNat pVal
      (ptsTo fmtAddr fmtDq allFmtZ ∗ sc.fileOwn true acc ∗ F) ⊢
        CoreWpBlk onExit symAddr sc vc ab post tgt.1 tgt.2) :
    (ptsTo fmtAddr fmtDq allFmtZ ∗ sc.fileOwn true acc ∗ F) ⊢
      CoreWpBlk onExit symAddr sc vc ab post bDispatch
        (coreDispatchArgs cnt sc.fAddr (fmtAddr + BitVec.ofNat 64 (offEnd + 1)) fp v8 cntRem aPtr
          flEff.toMask s.length.stateIdx xp wNat pVal) :=
  core_dispatch_to_arm_any_ok (ext := printfCoreEnvCtx symAddr sc vc)
    hNotPct hSyn hFmtLen hOff hConvByte hArm

/-- End-to-end Pass-2 directive parse & dispatch from `bLoop` (`b1`) on `.spec s :: rest`
    (`s.conv ≠ .percent`) directly into `coreParseArmTarget s.conv ...` (`bArmInt`, `bArmUint`,
    `bArmPtr`, `bArmHex`, `bArmOct`, `bArmChar`, `bArmStr`), ready to stitch with `ZigCoreInt`,
    `ZigCoreHexOct`, and `ZigCoreCharStr` in `ZigCore.lean`. -/
public theorem core_pass2_parse_to_arm_ok {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {sc : SnStreamCfg} {vc : VaListCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fmtAddr nlArgAddr nlTypeAddr fp : BitVec 64} {fmtDq : Dfrac} {v8 : BitVec 128}
    {cnt lPrev off idx : Nat} {allFmtZ acc : List (BitVec 8)}
    {allMems curMems : List FmtArgMem} {s : FmtSpec} {rest : List FmtItem} {F : SepProp}
    (hFNe : sc.fAddr ≠ 0#64)
    (hNotPct : s.conv ≠ .percent)
    (hSyn : FmtItemsSyntaxValid (.spec s :: rest))
    (hMemValid : FmtSpecMemValid s curMems)
    (hVaMatch : VaSlotsMatch vc idx curMems)
    (hDrop : allFmtZ.drop off = fmtItemsFmtBytesZ (.spec s :: rest))
    (hNoOvf : cnt + lPrev < 2 ^ 31)
    (hFmtVa : fmtAddr.toNat + allFmtZ.length ≤ 2 ^ 64)
    (hArm :
      ∀ (v8' : BitVec 128) (flEff : FmtFlags) (wNat : Nat) (prec : Option Nat) (xp : Bool)
        (pVal : BitVec 32) (valMem : FmtArgMem),
        wNat < 2 ^ 31 →
        xp = prec.isSome →
        (match prec with
          | none => xp = false ∧ pVal.msb = true
          | some pNat => xp = true ∧ pNat < 2 ^ 31 ∧ pVal = BitVec.ofNat 32 pNat) →
        FmtConvValValid s.conv prec valMem →
        valMem ∈ curMems →
        (fmtSpecConsume s (curMems.map FmtArgMem.toArg)).1 =
          fmtDirectiveBytes flEff wNat prec s.length s.conv valMem.toArg →
        let tgt := coreParseArmTarget s.conv (cnt + lPrev) sc.fAddr
          (fmtAddr + BitVec.ofNat 64 (off + s.toBytes.length)) fp v8'
          (BitVec.ofNat 64 (0x7fffffff - (cnt + lPrev))) flEff xp wNat pVal
        (printfCoreRodataMem symAddr ∗
         CoreFrameStatic ab vc.apAddr nlArgAddr nlTypeAddr ∗
         ptsToUninit (ab 0 + 104#64) 4 ∗
         ptsToUninit (ab 0 + 360#64) 24 ∗
         ptsToU64 (ab 0 + 384#64) .full
           (popArgNarrow ((zigConvArgType s.length s.conv).zeroExtend 32) valMem.rawVal) ∗
         ptsTo fmtAddr fmtDq allFmtZ ∗
         sc.fileOwn true acc ∗
         vc.own (idx + s.argCount) ∗
         fmtArgsMem allMems ∗ F) ⊢
        CoreWpBlk onExit symAddr sc vc ab post tgt.1 tgt.2) :
    (CoreLoopState symAddr sc vc ab fmtAddr nlArgAddr nlTypeAddr fmtDq allFmtZ acc idx allMems ∗ F) ⊢
      CoreWpBlk onExit symAddr sc vc ab post bLoop
        (coreLoopArgs cnt sc.fAddr (fmtAddr + BitVec.ofNat 64 off) lPrev fp v8) := by
  have hSynS : FmtSpecSyntaxValid s := hSyn (.spec s) (by simp)
  have hFmtLen : allFmtZ.length ≤ 2 ^ 64 := by omega
  have hDropS : allFmtZ.drop off = s.toBytes ++ fmtItemsFmtBytesZ rest := by
    simpa [fmtItemsFmtBytesZ, fmtItemsFmtBytes, FmtItem.toFmtBytes, List.append_assoc] using hDrop
  have hDropC : allFmtZ.drop off =
      ([0x25#8] ++ s.flags.toBytes ++ s.width.toBytes ++ s.prec.toBytes ++ s.length.toBytes) ++
      [s.conv.toByte] ++ fmtItemsFmtBytesZ rest := by
    rw [hDropS]; simp [FmtSpec.toBytes, List.append_assoc]
  have hSpecLenEq : s.toBytes.length =
      ([0x25#8] ++ s.flags.toBytes ++ s.width.toBytes ++ s.prec.toBytes ++ s.length.toBytes).length + 1 := by
    simp [FmtSpec.toBytes, List.length_append]; omega
  let offEnd := off + ([0x25#8] ++ s.flags.toBytes ++ s.width.toBytes ++ s.prec.toBytes ++ s.length.toBytes).length
  have hEndEq : offEnd + 1 = off + s.toBytes.length := by dsimp only [offEnd]; omega
  have hOffEnd : offEnd < allFmtZ.length := by
    have hL := congrArg List.length hDropC
    simp only [List.length_drop, List.length_append, List.length_singleton] at hL
    dsimp only [offEnd]
    simp only [List.length_append, List.length_singleton]
    omega
  have hConvByte : allFmtZ[offEnd]'hOffEnd = s.conv.toByte :=
    fmtSlice_getElem_at (idx := offEnd) hDropC
      (by simp : 0 < ([s.conv.toByte] : List (BitVec 8)).length)
      (by simp only [offEnd]; omega)
  refine core_pass2_parse_to_dispatch_ok hFNe hNotPct hSyn hMemValid hVaMatch hDrop hNoOvf hFmtVa ?_
  intro v8' flEff wNat prec xp pVal valMem hWLt hXp hPrecRel hValOk hValIn hConsEq
  rw [← hEndEq]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo fmtAddr fmtDq allFmtZ ∗ sc.fileOwn true acc ∗
      (printfCoreRodataMem symAddr ∗ CoreFrameStatic ab vc.apAddr nlArgAddr nlTypeAddr ∗
       ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
       ptsToU64 (ab 0 + 384#64) .full
         (popArgNarrow ((zigConvArgType s.length s.conv).zeroExtend 32) valMem.rawVal) ∗
       vc.own (idx + s.argCount) ∗ fmtArgsMem allMems ∗ F)) ?_
  refine core_pass2_dispatch_to_arm_ok hNotPct hSynS hFmtLen hOffEnd hConvByte ?_
  dsimp only
  rw [hEndEq]
  exact Entails.trans (by sep_perm) (hArm v8' flEff wNat prec xp pVal valMem hWLt hXp hPrecRel hValOk hValIn hConsEq)

end VerifiedLibraries.Musl.Snprintf.Zig
