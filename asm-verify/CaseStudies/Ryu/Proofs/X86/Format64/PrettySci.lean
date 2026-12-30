/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.X86.Format64.Common
public import CaseStudies.Ryu.Proofs.Shared.Format64.PrettyLemmas

/-!
# Case 4 (Scientific Notation, `blk 85..102`) & Call Helpers (`CaseStudies.Ryu.Proofs.X86.Format64.PrettySci`)

Provides reusable `write_mantissa_long` and `memmove` V5 call helpers for `format64` and proves
scientific-notation formatting (`blk 85..102` → `blk 84`) matching `layout_case4a` / `layout_case4b`.
-/

set_option autoImplicit false

namespace CaseStudies.Ryu.X86.Format64

open AsmCore AtomSep AtomSep.Pure
open _root_.X86.ObjLink (LinkPlacement)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.Program
open CaseStudies.Ryu CaseStudies.Ryu.X86 CaseStudies.Ryu.Format64Pretty
open scoped X86.SepNotation

local macro "norm_l2" : tactic =>
  `(tactic| simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, W.bits, evalBinOp])

local macro "prog_finish_block" : tactic =>
  `(tactic| ((repeat (first | prog_pure_n 200 | prog_load | prog_store)); prog_term))

private theorem u64_ule_const (e c : Nat) (he : e < 2 ^ 64) (hc : c < 2 ^ 64) :
    (BitVec.ofNat 64 e).ule (BitVec.ofNat 64 c) = decide (e ≤ c) := by
  apply Bool.eq_iff_iff.mpr
  simp only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt hc, decide_eq_true_eq]

private theorem exp_shr63_63 (exp : Int) (h1 : -2 ^ 63 ≤ exp) (h2 : exp < 2 ^ 63) :
    BitVec.ofInt 64 exp >>> 63 = BitVec.ofNat 64 (decide (exp < 0)).toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofInt, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  by_cases hneg : exp < 0
  · have hE : (exp % ↑(2 ^ 64 : Nat)).toNat = 2 ^ 64 - exp.natAbs := by
      have hMod : exp % (↑(2 ^ 64 : Nat) : Int) = exp + (2 ^ 64 : Nat) := by
        rw [Int.emod_eq_add_self_emod]; exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [hMod]; omega
    rw [hE]; simp only [hneg, decide_true, Bool.toNat_true]; omega
  · have hE : (exp % ↑(2 ^ 64 : Nat)).toNat = exp.natAbs := by
      have hMod : exp % (↑(2 ^ 64 : Nat) : Int) = exp := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hMod]; omega
    rw [hE]; simp only [hneg, decide_false, Bool.toNat_false]; omega

private theorem exp_shr63 (exp : Int) (h1 : -2 ^ 63 ≤ exp) (h2 : exp < 2 ^ 63) :
    BitVec.ofInt 64 exp >>> ((BitVec.ofNat 64 (63#8).toNat).toNat % 64) =
      BitVec.ofNat 64 (decide (exp < 0)).toNat :=
  exp_shr63_63 exp h1 h2

private theorem or2_bit0 (b : Bool) : BitVec.ofNat 64 b.toNat ||| 2#64 = BitVec.ofNat 64 (b.toNat + 2) := by
  cases b <;> decide

private theorem exp_magic100_div (e : Nat) (he : e < 1000) :
    (BitVec.ofNat 64 e * 1374389535#64) >>> ((BitVec.ofNat 64 (37#8).toNat).toNat % 64) =
      BitVec.ofNat 64 (e / 100) := by
  have hS : (BitVec.ofNat 64 (37#8).toNat).toNat % 64 = 37 := rfl
  rw [hS]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : e < 2 ^ 64),
    show 1374389535 % 2 ^ 64 = 1374389535 by omega,
    Nat.mod_eq_of_lt (by omega : e * 1374389535 < 2 ^ 64),
    Nat.shiftRight_eq_div_pow, magic100 he, Nat.mod_eq_of_lt (by omega)]

private theorem exp_rem100 (e : Nat) (he : e < 1000) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.ofNat 64 e) - BitVec.truncate 32 (BitVec.ofNat 64 (e / 100)) * 100#32) =
      BitVec.ofNat 64 (e % 100) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_sub,
    BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

private theorem exp_byte_add48 (n : Nat) (_hn : n < 10) :
    BitVec.truncate 8 (BitVec.truncate 32 (BitVec.ofNat 64 n + 48#64)) = BitVec.ofNat 8 (48 + n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem exp_byte_or48 (e : Nat) (he : e < 10) :
    BitVec.truncate 8 (BitVec.ofNat 64 e) ||| 48#8 = BitVec.ofNat 8 (48 + e) := by
  match e with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
  | _ + 10 => omega

private theorem digitTable_pair_w16 (i : Nat) (hi : i < 100) :
    AsmCore.leBytes16 (AsmCore.word16OfBytesLE digitTableBytes (2 * i)) =
      [BitVec.ofNat 8 (48 + i / 10), BitVec.ofNat 8 (48 + i % 10)] := by
  rw [digitTable_word16 i hi, leBytes16_append_bytes]

private theorem digitTable_pair_leBytes16 (i : Nat) (hi : i < 100) :
    AsmCore.leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32
        (AsmCore.word16OfBytesLE digitTableBytes (2 * i))))) =
      [BitVec.ofNat 8 (48 + i / 10), BitVec.ofNat 8 (48 + i % 10)] := by
  have hT : BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32
      (AsmCore.word16OfBytesLE digitTableBytes (2 * i)))) =
      AsmCore.word16OfBytesLE digitTableBytes (2 * i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    have hlt := (AsmCore.word16OfBytesLE digitTableBytes (2 * i)).isLt
    omega
  rw [hT, digitTable_pair_w16 i hi]

private theorem expBytes_neg (exp : Int) (h : exp < 0) :
    expBytes exp = ascii!"-" ++ digitsToAscii (natToDigits10 exp.natAbs) := by
  simp [expBytes, h]

private theorem expBytes_nonneg (exp : Int) (h : ¬exp < 0) :
    expBytes exp = digitsToAscii (natToDigits10 exp.natAbs) := by
  simp [expBytes, h]

private theorem digitsOf_len1 (d : Nat) (h1 : decimalLength d = 1) :
    digitsOf d = [BitVec.ofNat 8 (48 + d)] := by
  have hd10 : d < 10 := by
    by_cases h : d < 10
    · exact h
    · have := decimalLength_ge (Nat.not_lt.mp h)
      have := decimalLength_pos (d / 10)
      omega
  simp [digitsOf, natToDigits10_lt hd10, digitsToAscii]

private theorem getD_digitsOf_head (bs : List (BitVec 8)) (sign : Bool) (d : Nat)
    (a : BitVec 8) (rest : List (BitVec 8)) (hd : digitsOf d = a :: rest)
    (hBnd : sign.toNat + 1 + (digitsOf d).length ≤ bs.length) :
    (writeSlice (writeSlice bs 0 (signBytes sign)) (sign.toNat + 1) (digitsOf d))[sign.toNat + 1]'(by
      have hSL := signBytes_length sign
      have hPos : 1 ≤ (digitsOf d).length := by rw [hd]; simp
      rw [writeSlice_length (by rw [writeSlice_length (by omega)]; omega),
          writeSlice_length (by omega)]; omega) = a := by
  have hSL := signBytes_length sign
  have hPos : 0 < (digitsOf d).length := by rw [hd]; simp
  have hL1 : (writeSlice bs 0 (signBytes sign)).length = bs.length := writeSlice_length (by omega)
  have hL2 : (writeSlice (writeSlice bs 0 (signBytes sign)) (sign.toNat + 1) (digitsOf d)).length =
      bs.length := by rw [writeSlice_length (by rw [hL1]; omega), hL1]
  have hG := getD_writeSlice (writeSlice bs 0 (signBytes sign)) (digitsOf d)
    (sign.toNat + 1) (sign.toNat + 1) 0#8 (by rw [hL1]; omega)
  rw [getD_at (by omega)] at hG
  have hIn : sign.toNat + 1 ≤ sign.toNat + 1 ∧ sign.toNat + 1 < sign.toNat + 1 + (digitsOf d).length := by omega
  simp only [hIn, Nat.sub_self] at hG
  rw [hG, hd]; rfl

private theorem case4b_buf_eq (bs : List (BitVec 8)) (sign : Bool) (d : Nat)
    (a : BitVec 8) (rest : List (BitVec 8)) (hd : digitsOf d = a :: rest)
    (hBnd : sign.toNat + (decimalLength d + 2) ≤ bs.length) :
    writeSlice (writeSlice (writeSlice (writeSlice (writeSlice bs 0 (signBytes sign))
        (sign.toNat + 1) (digitsOf d))
      sign.toNat [a]) (sign.toNat + 1) [46#8]) (sign.toNat + decimalLength d + 1) [101#8] =
      writeSlice bs 0 (signBytes sign ++ (a :: asciic!"." :: rest ++ ascii!"e")) := by
  have hDL : (digitsOf d).length = decimalLength d := digitsOf_length d
  have hRL : rest.length + 1 = decimalLength d := by rw [← hDL, hd]; simp
  have hSL : (signBytes sign).length = sign.toNat := signBytes_length sign
  have hTot : (signBytes sign ++ (a :: asciic!"." :: rest ++ ascii!"e")).length =
      sign.toNat + decimalLength d + 2 := by simp [hSL]; omega
  have hL1 : (writeSlice bs 0 (signBytes sign)).length = bs.length := writeSlice_length (by omega)
  have hL2 : (writeSlice (writeSlice bs 0 (signBytes sign)) (sign.toNat + 1) (digitsOf d)).length =
      bs.length := by rw [writeSlice_length (by rw [hL1, hDL]; omega), hL1]
  have hL3 : (writeSlice (writeSlice (writeSlice bs 0 (signBytes sign)) (sign.toNat + 1) (digitsOf d))
      sign.toNat [a]).length = bs.length := by rw [writeSlice_length (by rw [hL2]; simp; omega), hL2]
  have hL4 : (writeSlice (writeSlice (writeSlice (writeSlice bs 0 (signBytes sign))
      (sign.toNat + 1) (digitsOf d)) sign.toNat [a]) (sign.toNat + 1) [46#8]).length = bs.length := by
    rw [writeSlice_length (by rw [hL3]; simp; omega), hL3]
  have hL5 : (writeSlice (writeSlice (writeSlice (writeSlice (writeSlice bs 0 (signBytes sign))
      (sign.toNat + 1) (digitsOf d)) sign.toNat [a]) (sign.toNat + 1) [46#8])
      (sign.toNat + decimalLength d + 1) [101#8]).length = bs.length := by
    rw [writeSlice_length (by rw [hL4]; simp; omega), hL4]
  have hLR : (writeSlice bs 0 (signBytes sign ++ (a :: asciic!"." :: rest ++ ascii!"e"))).length =
      bs.length := writeSlice_length (by rw [hTot]; omega)
  apply List.ext_getElem
  · rw [hL5, hLR]
  · intro i hi1 _
    have hi : i < bs.length := by omega
    rw [← getD_at, ← getD_at]
    rw [getD_writeSlice _ _ _ _ _ (by rw [hL4]; simp; omega),
        getD_writeSlice _ _ _ _ _ (by rw [hL3]; simp; omega),
        getD_writeSlice _ _ _ _ _ (by rw [hL2]; simp; omega),
        getD_writeSlice _ _ _ _ _ (by rw [hL1, hDL]; omega),
        getD_writeSlice _ _ _ _ _ (by omega),
        getD_writeSlice _ _ _ _ _ (by rw [hTot]; omega)]
    by_cases hE : i = sign.toNat + decimalLength d + 1
    · subst hE
      simp only [List.length_cons, List.length_nil, Nat.le_refl,
        show sign.toNat + decimalLength d + 1 < sign.toNat + decimalLength d + 1 + 1 by omega,
        and_self, ↓reduceIte, Nat.sub_self, List.getD_cons_zero, Nat.zero_le,
        show sign.toNat + decimalLength d + 1 < 0 + (signBytes sign ++ (a :: asciic!"." :: rest ++ ascii!"e")).length by
          rw [hTot]; omega, Nat.sub_zero]
      have hIdx : sign.toNat + decimalLength d + 1 =
          (signBytes sign ++ (a :: asciic!"." :: rest)).length := by simp [hSL]; omega
      rw [← List.append_assoc, getD_at (by rw [List.append_assoc, hTot]; omega),
        List.getElem_append_right (by omega : (signBytes sign ++ (a :: asciic!"." :: rest)).length ≤ _)]
      simp [hIdx]
    · simp only [List.length_cons, List.length_nil,
        show ¬(sign.toNat + decimalLength d + 1 ≤ i ∧ i < sign.toNat + decimalLength d + 1 + 1) by omega,
        ↓reduceIte]
      by_cases hDot : i = sign.toNat + 1
      · subst hDot
        simp only [Nat.le_refl, show sign.toNat + 1 < sign.toNat + 1 + 1 by omega, and_self,
          ↓reduceIte, Nat.sub_self, List.getD_cons_zero, Nat.zero_le,
          show sign.toNat + 1 < 0 + (signBytes sign ++ (a :: asciic!"." :: rest ++ ascii!"e")).length by
            rw [hTot]; omega, Nat.sub_zero]
        rw [getD_at (by rw [hTot]; omega), List.getElem_append_right (by rw [hSL]; omega)]
        simp [hSL]
      · simp only [show ¬(sign.toNat + 1 ≤ i ∧ i < sign.toNat + 1 + 1) by omega, ↓reduceIte]
        by_cases hA : i = sign.toNat
        · subst hA
          simp only [Nat.le_refl, show sign.toNat < sign.toNat + 1 by omega, and_self,
            ↓reduceIte, Nat.sub_self, List.getD_cons_zero, Nat.zero_le,
            show sign.toNat < 0 + (signBytes sign ++ (a :: asciic!"." :: rest ++ ascii!"e")).length by
              rw [hTot]; omega, Nat.sub_zero]
          rw [getD_at (by rw [hTot]; omega), List.getElem_append_right (by rw [hSL]; omega)]
          simp [hSL]
        · simp only [show ¬(sign.toNat ≤ i ∧ i < sign.toNat + 1) by omega, ↓reduceIte]
          by_cases hRest : sign.toNat + 2 ≤ i ∧ i < sign.toNat + decimalLength d + 1
          · simp only [show sign.toNat + 1 ≤ i ∧ i < sign.toNat + 1 + (digitsOf d).length by omega,
              ↓reduceIte, Nat.zero_le, true_and,
              show i < 0 + (signBytes sign ++ (a :: asciic!"." :: rest ++ ascii!"e")).length by
                rw [hTot]; omega, Nat.sub_zero]
            have hK : i - (sign.toNat + 1) = (i - (sign.toNat + 2)) + 1 := by omega
            rw [hd, hK, List.getD_cons_succ, getD_at (by omega : i - (sign.toNat + 2) < rest.length),
              getD_at (by rw [hTot]; omega), List.getElem_append_right (by rw [hSL]; omega)]
            have hSub : i - (signBytes sign).length = (i - (sign.toNat + 2)) + 2 := by rw [hSL]; omega
            simp only [List.cons_append, hSub, List.getElem_cons_succ,
              List.getElem_append_left (by omega : i - (sign.toNat + 2) < rest.length)]
          · simp only [show ¬(sign.toNat + 1 ≤ i ∧ i < sign.toNat + 1 + (digitsOf d).length) by omega,
              ↓reduceIte]
            by_cases hS : i < sign.toNat
            · simp only [Nat.zero_le, true_and, show i < 0 + (signBytes sign).length by omega,
                ↓reduceIte, Nat.sub_zero,
                show i < 0 + (signBytes sign ++ (a :: asciic!"." :: rest ++ ascii!"e")).length by
                  rw [hTot]; omega]
              rw [getD_at (by omega), getD_at (by rw [hTot]; omega),
                List.getElem_append_left (by omega)]
            · simp only [show ¬(0 ≤ i ∧ i < 0 + (signBytes sign).length) by omega,
                show ¬(0 ≤ i ∧ i < 0 + (signBytes sign ++ (a :: asciic!"." :: rest ++ ascii!"e")).length) by
                  rw [hTot]; omega, ↓reduceIte]

private theorem f64_focus_dig {pl : LinkPlacement} {S B G : X86.SepProp}
    (h : (X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes ∗
      (X86.ptsTo (pl.atomAddr invPow5SplitAtomId) .discarded invPow5SplitBytes ∗
       X86.ptsTo (pl.atomAddr pow5SplitAtomId) .discarded pow5SplitBytes ∗ S ∗ B)) ⊢ G) :
    (B ∗ (f64Ro pl ∗ S)) ⊢ G := by
  unfold f64Ro
  exact X86.Entails.trans (by sep_perm) h

private theorem f64_unfocus_dig {pl : LinkPlacement} {S B G : X86.SepProp}
    (h : (B ∗ (f64Ro pl ∗ S)) ⊢ G) :
    (X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes ∗
      (X86.ptsTo (pl.atomAddr invPow5SplitAtomId) .discarded invPow5SplitBytes ∗
       X86.ptsTo (pl.atomAddr pow5SplitAtomId) .discarded pow5SplitBytes ∗ S ∗ B)) ⊢ G := by
  unfold f64Ro at h
  exact X86.Entails.trans (by sep_perm) h

private theorem s64_le_zero_and_self (z : Int) (h1 : -2 ^ 63 ≤ z) (h2 : z < 2 ^ 63) :
    ((BitVec.ofInt 64 z &&& BitVec.ofInt 64 z == 0#64) ||
      (BitVec.ofInt 64 z &&& BitVec.ofInt 64 z).slt 0#64) = decide (z ≤ 0) := by
  rw [BitVec.and_self]
  have hMod : z.bmod (2 ^ 64) = z := Int.bmod_eq_of_le (by omega) (by omega)
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, beq_iff_eq, BitVec.slt, BitVec.toInt_ofInt, hMod,
    show (0#64).toInt = 0 from rfl, decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · have h0 := congrArg BitVec.toInt h
      rw [BitVec.toInt_ofInt, hMod] at h0
      have : (0#64).toInt = 0 := rfl; omega
    · omega
  · intro hle
    by_cases hz : z = 0
    · left; rw [hz]; rfl
    · right; omega

private theorem exp_neg_sub (kk : Int) (hlo : -2 ^ 63 < kk) (hneg : kk ≤ 0) :
    1#64 - BitVec.ofInt 64 kk = BitVec.ofNat 64 (kk - 1).natAbs := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  by_cases hz : kk = 0
  · subst hz; decide
  · have hMod : kk % (↑(2 ^ 64 : Nat) : Int) = kk + (2 ^ 64 : Nat) := by
      rw [Int.emod_eq_add_self_emod]; exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hMod, BitVec.toNat_ofNat]; omega

private theorem exp_pos_eq (exp : Int) (hpos : ¬exp < 0) :
    BitVec.ofInt 64 exp = BitVec.ofNat 64 exp.natAbs := by
  rw [show exp = (exp.natAbs : Int) by omega]; rfl

public section

set_option maxRecDepth 32768 in
private theorem blk91_exp_correct {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {tls : Option (BitVec 64)} {x p : BitVec 64}
    {ab : AllocaId → BitVec 64} {buf0 pre : List (BitVec 8)} {sign : Bool}
    (m2 : Nat) (exp : Int)
    (hBound : (ab 0).toNat + 24 ≤ 2 ^ 64)
    (hBufLen : buf0.length = ryuBufferBytes)
    (hExpLo : -324 ≤ exp) (hExpHi : exp ≤ 324)
    (hPreLen : pre.length = sign.toNat + 2 + (decide (exp < 0)).toNat)
    (hRender : render64 x = pre ++ digitsToAscii (natToDigits10 exp.natAbs)) :
    (X86.ptsTo p .full (writeSlice buf0 0 pre) ∗
      (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat))) ⊢
      f64Wp runCfg pl ctx tls x p ab 91
        [.int .w64 (p + BitVec.ofNat 64 pre.length),
         .int .w64 (BitVec.ofNat 64 exp.natAbs),
         .int .w64 (BitVec.ofInt 64 exp),
         .int .w64 (BitVec.ofNat 64 sign.toNat)] := by
  have hSB : sign.toNat ≤ 1 := by cases sign <;> decide
  have hBuf24 : ryuBufferBytes = 24 := rfl
  have hPre20 : pre.length ≤ 4 := by
    have : (decide (exp < 0)).toNat ≤ 1 := by cases decide (exp < 0) <;> decide
    omega
  have hLPre : (writeSlice buf0 0 pre).length = 24 := by
    rw [writeSlice_length (by omega), hBufLen]
  have he1000 : exp.natAbs < 1000 := by omega
  unfold f64Wp
  prog_steps_block; try norm_l2
  rw [u64_ule_const exp.natAbs 99 (by omega) (by omega)]
  by_cases h99 : exp.natAbs ≤ 99
  · simp only [h99, decide_true, ↓reduceIte]
    prog_steps_block; try norm_l2
    rw [u64_ule_const exp.natAbs 9 (by omega) (by omega)]
    by_cases h9 : exp.natAbs ≤ 9
    · -- e ≤ 9 (`blk 100`): 1 digit
      simp only [h9, decide_true, ↓reduceIte]
      have hDig := digits_lt10 (by omega : exp.natAbs < 10)
      prog_steps_block; norm_l2
      rw [exp_byte_or48 exp.natAbs (by omega)]
      change (X86.ptsTo p .full (writeSlice (writeSlice buf0 0 pre) pre.length
        [BitVec.ofNat 8 (48 + exp.natAbs)]) ∗ _) ⊢ _
      rw [write_append0 buf0 pre _ (by simp; omega), ← hDig, ← hRender,
        exp_shr63 exp (by omega) (by omega), or2_bit0 sign]
      exact f64_ret84_buf hBound hBufLen (by rw [hRender, hDig]; simp; omega)
        (by rw [hRender, hDig]; simp; bv_omega)
    · -- 10 ≤ e ≤ 99 (`blk 94`): 2 digits from digitTable
      simp only [h9, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hDig := digits_lt100 (by omega : 10 ≤ exp.natAbs) (by omega : exp.natAbs < 100)
      prog_steps
      refine f64_focus_dig ?_
      refine f64_load_u16_slice (off := 2 * exp.natAbs)
        (by simp only [envGet, f64_symAddr_7]; norm_l2; bv_omega)
        (by rw [digitTableBytes_length]; omega) ?_
      refine f64_unfocus_dig ?_
      prog_finish_block; norm_l2
      first | rw [digitTable_pair_w16 exp.natAbs (by omega)]
            | rw [digitTable_pair_leBytes16 exp.natAbs (by omega)]
      change (X86.ptsTo p .full (writeSlice (writeSlice buf0 0 pre) pre.length
        [BitVec.ofNat 8 (48 + exp.natAbs / 10), BitVec.ofNat 8 (48 + exp.natAbs % 10)]) ∗ _) ⊢ _
      rw [write_append0 buf0 pre _ (by simp; omega), ← hDig, ← hRender,
        exp_shr63 exp (by omega) (by omega), or2_bit0 sign, or2_bit0 (decide (exp < 0))]
      exact f64_ret84_buf hBound hBufLen (by rw [hRender, hDig]; simp; omega)
        (by rw [hRender, hDig]; simp; bv_omega)
  · -- 100 ≤ e < 1000 (`blk 92`): 3 digits
    simp only [h99, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hDig := digits_lt1000 (by omega : 100 ≤ exp.natAbs) he1000
    prog_steps; norm_l2
    rw [exp_magic100_div exp.natAbs he1000, exp_byte_add48 (exp.natAbs / 100) (by omega)]
    change (X86.ptsTo p .full (writeSlice (writeSlice buf0 0 pre) pre.length
      [BitVec.ofNat 8 (48 + exp.natAbs / 100)]) ∗ _) ⊢ _
    rw [write_append0 buf0 pre _ (by simp; omega)]
    have hLPre1 : (writeSlice buf0 0 (pre ++ [BitVec.ofNat 8 (48 + exp.natAbs / 100)])).length = 24 := by
      rw [writeSlice_length (by simp; omega), hBufLen]
    refine f64_focus_dig ?_
    refine f64_load_u16_slice (off := 2 * (exp.natAbs % 100))
      (by simp only [envGet, f64_symAddr_7]; norm_l2
          rw [exp_rem100 exp.natAbs he1000]; bv_omega)
      (by rw [digitTableBytes_length]; omega) ?_
    refine f64_unfocus_dig ?_
    prog_steps 1
    refine f64_store_writeSlice (w := .w16) (base := p) (off := pre.length + 1)
      (src := [BitVec.ofNat 8 (48 + exp.natAbs % 100 / 10), BitVec.ofNat 8 (48 + exp.natAbs % 100 % 10)])
      (by simp only [envGet]; norm_l2; bv_omega)
      (by simp only [envGet, Val.encodeLE]; norm_l2
          first | exact digitTable_pair_w16 (exp.natAbs % 100) (by omega)
                | exact digitTable_pair_leBytes16 (exp.natAbs % 100) (by omega))
      (by rw [hLPre1]; simp [MemW.bytes]; omega) ?_
    rw [show pre.length + 1 = (pre ++ [BitVec.ofNat 8 (48 + exp.natAbs / 100)]).length by simp,
      write_append0 buf0 (pre ++ [BitVec.ofNat 8 (48 + exp.natAbs / 100)]) _ (by simp; omega),
      List.append_assoc, show [BitVec.ofNat 8 (48 + exp.natAbs / 100)] ++
        [BitVec.ofNat 8 (48 + exp.natAbs % 100 / 10), BitVec.ofNat 8 (48 + exp.natAbs % 100 % 10)] =
        [BitVec.ofNat 8 (48 + exp.natAbs / 100), BitVec.ofNat 8 (48 + exp.natAbs % 100 / 10),
         BitVec.ofNat 8 (48 + exp.natAbs % 100 % 10)] from rfl, ← hDig, ← hRender]
    prog_finish_block; try norm_l2
    rw [exp_shr63_63 exp (by omega) (by omega), or2_bit0 sign]
    exact f64_ret84_buf hBound hBufLen (by rw [hRender, hDig]; simp; omega)
      (by rw [hRender, hDig]; simp; bv_omega)

set_option maxRecDepth 32768 in
private theorem blk96_exp_correct {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {tls : Option (BitVec 64)} {x p : BitVec 64}
    {ab : AllocaId → BitVec 64} {buf0 pre : List (BitVec 8)} {sign : Bool}
    (m2 olength : Nat) (exp : Int)
    (hBound : (ab 0).toNat + 24 ≤ 2 ^ 64)
    (hBufLen : buf0.length = ryuBufferBytes)
    (hOlen : olength ≤ 17)
    (hExpLo : -324 ≤ exp) (hExpHi : exp ≤ 324)
    (hPreLen : pre.length = sign.toNat + olength + 2 + (decide (exp < 0)).toNat)
    (hRender : render64 x = pre ++ digitsToAscii (natToDigits10 exp.natAbs)) :
    (X86.ptsTo p .full (writeSlice buf0 0 pre) ∗
      (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat))) ⊢
      f64Wp runCfg pl ctx tls x p ab 96
        [.int .w64 (p + BitVec.ofNat 64 pre.length),
         .int .w64 (BitVec.ofNat 64 exp.natAbs),
         .int .w64 (BitVec.ofInt 64 exp),
         .int .w64 (BitVec.ofNat 64 sign.toNat),
         .int .w64 (BitVec.ofNat 64 olength)] := by
  have hSB : sign.toNat ≤ 1 := by cases sign <;> decide
  have hBuf24 : ryuBufferBytes = 24 := rfl
  have hPre21 : pre.length ≤ 21 := by
    have : (decide (exp < 0)).toNat ≤ 1 := by cases decide (exp < 0) <;> decide
    omega
  have hLPre : (writeSlice buf0 0 pre).length = 24 := by
    rw [writeSlice_length (by omega), hBufLen]
  have he1000 : exp.natAbs < 1000 := by omega
  have hRet102 : ∀ (v1 v2 : BitVec 64), (render64 x).length ≤ 24 →
      v2 + v1 = BitVec.ofNat 64 (render64 x).length →
      (X86.ptsTo p .full (writeSlice buf0 0 (render64 x)) ∗
        (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat))) ⊢
      wpBlockTerm (f64Arch runCfg pl ctx tls) .erased (f64Env pl ctx tls).toV4
        (f64Env pl ctx tls).callCfg f64Fn ab (f64Post x p ab) (f64Post x p ab)
        (fun o _ => runCfg.onExit o) 102 [.int .w64 v1, .int .w64 v2] := by
    intro v1 v2 hLe hSum
    prog_steps_block; prog_steps_block
    exact f64_ret84_buf hBound hBufLen hLe hSum
  unfold f64Wp
  prog_steps_block; try norm_l2
  rw [u64_ule_const exp.natAbs 99 (by omega) (by omega)]
  by_cases h99 : exp.natAbs ≤ 99
  · simp only [h99, decide_true, ↓reduceIte]
    prog_steps_block; try norm_l2
    rw [u64_ule_const exp.natAbs 9 (by omega) (by omega)]
    by_cases h9 : exp.natAbs ≤ 9
    · -- e ≤ 9 (`blk 101` → `blk 102` → `blk 73` → `blk 84`): 1 digit
      simp only [h9, decide_true, ↓reduceIte]
      have hDig := digits_lt10 (by omega : exp.natAbs < 10)
      prog_steps_block; norm_l2
      rw [exp_byte_or48 exp.natAbs (by omega)]
      change (X86.ptsTo p .full (writeSlice (writeSlice buf0 0 pre) pre.length
        [BitVec.ofNat 8 (48 + exp.natAbs)]) ∗ _) ⊢ _
      rw [write_append0 buf0 pre _ (by simp; omega), ← hDig, ← hRender,
        exp_shr63 exp (by omega) (by omega)]
      exact hRet102 _ _ (by rw [hRender, hDig]; simp; omega) (by rw [hRender, hDig]; simp; bv_omega)
    · -- 10 ≤ e ≤ 99 (`blk 99` → `blk 102` → `blk 73` → `blk 84`): 2 digits
      simp only [h9, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hDig := digits_lt100 (by omega : 10 ≤ exp.natAbs) (by omega : exp.natAbs < 100)
      prog_steps
      refine f64_focus_dig ?_
      refine f64_load_u16_slice (off := 2 * exp.natAbs)
        (by simp only [envGet, f64_symAddr_7]; norm_l2; bv_omega)
        (by rw [digitTableBytes_length]; omega) ?_
      refine f64_unfocus_dig ?_
      prog_finish_block; norm_l2
      first | rw [digitTable_pair_w16 exp.natAbs (by omega)]
            | rw [digitTable_pair_leBytes16 exp.natAbs (by omega)]
      change (X86.ptsTo p .full (writeSlice (writeSlice buf0 0 pre) pre.length
        [BitVec.ofNat 8 (48 + exp.natAbs / 10), BitVec.ofNat 8 (48 + exp.natAbs % 10)]) ∗ _) ⊢ _
      rw [write_append0 buf0 pre _ (by simp; omega), ← hDig, ← hRender,
        exp_shr63 exp (by omega) (by omega), or2_bit0 (decide (exp < 0))]
      exact hRet102 _ _ (by rw [hRender, hDig]; simp; omega) (by rw [hRender, hDig]; simp; bv_omega)
  · -- 100 ≤ e < 1000 (`blk 97` → `blk 102` → `blk 73` → `blk 84`): 3 digits
    simp only [h99, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hDig := digits_lt1000 (by omega : 100 ≤ exp.natAbs) he1000
    prog_steps; norm_l2
    rw [exp_magic100_div exp.natAbs he1000, exp_byte_add48 (exp.natAbs / 100) (by omega)]
    change (X86.ptsTo p .full (writeSlice (writeSlice buf0 0 pre) pre.length
      [BitVec.ofNat 8 (48 + exp.natAbs / 100)]) ∗ _) ⊢ _
    rw [write_append0 buf0 pre _ (by simp; omega)]
    have hLPre1 : (writeSlice buf0 0 (pre ++ [BitVec.ofNat 8 (48 + exp.natAbs / 100)])).length = 24 := by
      rw [writeSlice_length (by simp; omega), hBufLen]
    refine f64_focus_dig ?_
    refine f64_load_u16_slice (off := 2 * (exp.natAbs % 100))
      (by simp only [envGet, f64_symAddr_7]; norm_l2
          rw [exp_rem100 exp.natAbs he1000]; bv_omega)
      (by rw [digitTableBytes_length]; omega) ?_
    refine f64_unfocus_dig ?_
    prog_steps 1
    refine f64_store_writeSlice (w := .w16) (base := p) (off := pre.length + 1)
      (src := [BitVec.ofNat 8 (48 + exp.natAbs % 100 / 10), BitVec.ofNat 8 (48 + exp.natAbs % 100 % 10)])
      (by simp only [envGet]; norm_l2; bv_omega)
      (by simp only [envGet, Val.encodeLE]; norm_l2
          first | exact digitTable_pair_w16 (exp.natAbs % 100) (by omega)
                | exact digitTable_pair_leBytes16 (exp.natAbs % 100) (by omega))
      (by rw [hLPre1]; simp [MemW.bytes]; omega) ?_
    rw [show pre.length + 1 = (pre ++ [BitVec.ofNat 8 (48 + exp.natAbs / 100)]).length by simp,
      write_append0 buf0 (pre ++ [BitVec.ofNat 8 (48 + exp.natAbs / 100)]) _ (by simp; omega),
      List.append_assoc, show [BitVec.ofNat 8 (48 + exp.natAbs / 100)] ++
        [BitVec.ofNat 8 (48 + exp.natAbs % 100 / 10), BitVec.ofNat 8 (48 + exp.natAbs % 100 % 10)] =
        [BitVec.ofNat 8 (48 + exp.natAbs / 100), BitVec.ofNat 8 (48 + exp.natAbs % 100 / 10),
         BitVec.ofNat 8 (48 + exp.natAbs % 100 % 10)] from rfl, ← hDig, ← hRender]
    prog_finish_block; try norm_l2
    rw [exp_shr63_63 exp (by omega) (by omega)]
    exact hRet102 _ _ (by rw [hRender, hDig]; simp; omega) (by rw [hRender, hDig]; simp; bv_omega)

set_option maxRecDepth 32768 in
/-- Case 4 (`blk 85..102` → `blk 84`): scientific notation for `kk < -4 ∨ 16 < kk`. -/
theorem pretty_case4_correct {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {tls : Option (BitVec 64)} {x p : BitVec 64}
    {ab : AllocaId → BitVec 64} {buf0 : List (BitVec 8)} {sign : Bool}
    (m2 d : Nat) (k : Int) (junk4 junk3 junk1 junk2 : BitVec 64)
    (hBound : (ab 0).toNat + 24 ≤ 2 ^ 64)
    (hBufLen : buf0.length = ryuBufferBytes)
    (hP : p.toNat + ryuBufferBytes ≤ 2 ^ 64)
    (hd2 : d < 10 ^ 17) (hk1 : -324 ≤ k) (hk2 : k ≤ 308)
    (hCase4 : (decimalLength d : Int) + k < -4 ∨ 16 < (decimalLength d : Int) + k)
    (hRender : render64 x = ryuLayout64 sign d k) :
    (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗
      X86.ptsTo p .full (writeSlice buf0 0 (signBytes sign))) ⊢
      f64Wp runCfg pl ctx tls x p ab 85
        [.int .w64 (BitVec.ofNat 64 d),
         .int .w64 junk4,
         .int .w64 junk3,
         .int .w64 (BitVec.ofInt 64 ((decimalLength d : Int) + k - 1)),
         .int .w64 (BitVec.ofNat 64 sign.toNat),
         .int .w64 junk1,
         .int .w64 junk2,
         .int .w64 (BitVec.ofNat 64 (decimalLength d)),
         .int .w64 p,
         .int .w64 (BitVec.ofInt 64 ((decimalLength d : Int) + k))] := by
  have hLpos : 1 ≤ decimalLength d := decimalLength_pos d
  have hL17 : decimalLength d ≤ 17 := decimalLength_le_17 hd2
  have hSL : (signBytes sign).length = sign.toNat := signBytes_length sign
  have hSB : sign.toNat ≤ 1 := by cases sign <;> decide
  have hBuf24 : ryuBufferBytes = 24 := rfl
  have hMax24 : ryuMaxF64Len = 24 := rfl
  have hLBuf0 : (writeSlice buf0 0 (signBytes sign)).length = 24 := by
    rw [writeSlice_length (by omega)]; omega
  unfold f64Wp
  prog_steps_block; try norm_l2
  have hNe1 : evalCmpPred (L2.cmpPredInvert CmpPred.eq) W.w32
      (BitVec.truncate 32 (BitVec.ofNat 64 (decimalLength d))) (BitVec.truncate 32 1#64) =
      decide (decimalLength d ≠ 1) := by
    simp only [L2.cmpPredInvert, evalCmpPred]
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne, decide_eq_true_eq, ne_eq]
    constructor
    · intro h heq; apply h; rw [heq]
    · intro h heq; apply h
      have := congrArg BitVec.toNat heq
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this; omega
  rw [hNe1]
  by_cases h1 : decimalLength d = 1
  · -- Case 4a: single digit (`d < 10`, `exp = k`)
    simp only [show ¬(decimalLength d ≠ 1) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hd10 : d < 10 := by
      by_cases h : d < 10
      · exact h
      · have := decimalLength_ge (Nat.not_lt.mp h); have := decimalLength_pos (d / 10); omega
    have hDig1 : digitsOf d = [BitVec.ofNat 8 (48 + d)] := digitsOf_len1 d h1
    have hLay := layout_case4a sign d k h1 hCase4
    -- blk 86: `prog_steps` automatically steps store of digit `d + 48` at `p + signIdx`!
    prog_steps
    norm_l2
    have hD8 : BitVec.truncate 8 (BitVec.ofNat 64 d) + 48#8 = BitVec.ofNat 8 (48 + d) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat]; omega
    rw [hD8]
    have hW1 : (writeSlice buf0 0 (signBytes sign)).take sign.toNat ++
        [BitVec.ofNat 8 (48 + d)] ++ (writeSlice buf0 0 (signBytes sign)).drop (sign.toNat + 1) =
        writeSlice buf0 0 (signBytes sign ++ digitsOf d) := by
      change writeSlice (writeSlice buf0 0 (signBytes sign)) sign.toNat [BitVec.ofNat 8 (48 + d)] = _
      rw [← hDig1, show sign.toNat = (signBytes sign).length from hSL.symm]
      exact write_append0 buf0 (signBytes sign) (digitsOf d) (by rw [hSL, digitsOf_length]; omega)
    rw [hW1]
    have hL1a : (writeSlice buf0 0 (signBytes sign ++ digitsOf d)).length = 24 := by
      rw [writeSlice_length (by simp [hSL, digitsOf_length, h1]; omega)]; omega
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (X86.ptsTo p .full (writeSlice buf0 0 (signBytes sign ++ digitsOf d)) ∗
        (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat)))) ?_
    refine f64_store_writeSlice (w := .w8) (off := sign.toNat + 1) (src := [101#8])
      (by simp only [envGet]; norm_l2; bv_omega)
      (by simp only [envGet, Val.encodeLE]; norm_l2; rfl)
      (by rw [hL1a]; simp [MemW.bytes]; omega) ?_
    rw [show sign.toNat + 1 = (signBytes sign ++ digitsOf d).length from by
          simp [hSL, digitsOf_length, h1],
      write_append0 buf0 (signBytes sign ++ digitsOf d) [101#8]
        (by simp [hSL, digitsOf_length, h1]; omega)]
    prog_steps; try norm_l2
    rw [s64_le_zero_and_self ((decimalLength d : Int) + k) (by omega) (by omega)]
    by_cases hNeg : (decimalLength d : Int) + k ≤ 0
    · simp only [hNeg, decide_true, ↓reduceIte]
      prog_steps
      refine f64_store_writeSlice (w := .w8) (off := sign.toNat + 2) (src := [45#8])
        (by simp only [envGet]; norm_l2; bv_omega)
        (by simp only [envGet, Val.encodeLE]; norm_l2; rfl)
        (by rw [writeSlice_length (by simp [hSL, digitsOf_length, h1]; omega)]; simp [MemW.bytes]; omega) ?_
      prog_finish_block; try norm_l2
      rw [show sign.toNat + 2 = (signBytes sign ++ digitsOf d ++ [101#8]).length by
            simp [hSL, digitsOf_length, h1],
        write_append0 buf0 (signBytes sign ++ digitsOf d ++ [101#8]) [45#8]
          (by simp [hSL, digitsOf_length, h1]; omega),
        exp_neg_sub ((decimalLength d : Int) + k) (by omega) hNeg]
      have hKneg : (decimalLength d : Int) + k - 1 < 0 := by omega
      have hPreL : (signBytes sign ++ digitsOf d ++ [101#8] ++ [45#8]).length =
          sign.toNat + 2 + (decide ((decimalLength d : Int) + k - 1 < 0)).toNat := by
        rw [decide_eq_true hKneg]
        simp only [Bool.toNat_true, List.length_append, List.length_cons, List.length_nil,
          hSL, digitsOf_length, h1]
      have hPtr : BitVec.ofNat 64 sign.toNat + 2#64 + p + 1#64 =
          p + BitVec.ofNat 64 (signBytes sign ++ digitsOf d ++ [101#8] ++ [45#8]).length := by
        rw [hPreL]; simp only [hKneg, decide_true, Bool.toNat_true]; bv_omega
      rw [hPtr]
      refine blk91_exp_correct m2 ((decimalLength d : Int) + k - 1) hBound hBufLen
        (by omega) (by omega) hPreL ?_
      rw [hRender, hLay, show (decimalLength d : Int) + k - 1 = k by omega,
        expBytes_neg k (by omega)]
      simp [List.append_assoc]
    · simp only [hNeg, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block; try norm_l2
      have hKpos : ¬((decimalLength d : Int) + k - 1 < 0) := by omega
      have hPreL : (signBytes sign ++ digitsOf d ++ [101#8]).length =
          sign.toNat + 2 + (decide ((decimalLength d : Int) + k - 1 < 0)).toNat := by
        rw [decide_eq_false hKpos]
        simp only [Bool.toNat_false, List.length_append, List.length_cons, List.length_nil,
          hSL, digitsOf_length, h1]
      have hPtr : BitVec.ofNat 64 sign.toNat + 2#64 + p =
          p + BitVec.ofNat 64 (signBytes sign ++ digitsOf d ++ [101#8]).length := by
        rw [hPreL]; simp only [hKpos, decide_false, Bool.toNat_false]; bv_omega
      rw [hPtr]
      have hE := exp_pos_eq ((decimalLength d : Int) + k - 1) hKpos
      simpa only [f64Wp, hE] using
        blk91_exp_correct (runCfg := runCfg) (pl := pl) (ctx := ctx) (tls := tls) (x := x) (p := p)
          (ab := ab) (buf0 := buf0) (pre := signBytes sign ++ digitsOf d ++ [101#8]) (sign := sign)
          m2 ((decimalLength d : Int) + k - 1) hBound hBufLen (by omega) (by omega) hPreL
          (by rw [hRender, hLay, show (decimalLength d : Int) + k - 1 = k by omega,
                expBytes_nonneg k (by omega)]; simp [List.append_assoc])
  · -- Case 4b: multi-digit (`2 ≤ decimalLength d ≤ 17`, `exp = decimalLength d + k - 1`)
    simp only [decide_eq_true h1, ↓reduceIte]
    obtain ⟨a, rest, hDig⟩ : ∃ a rest, digitsOf d = a :: rest := by
      cases hEq : digitsOf d with
      | nil => exact absurd hEq (digitsOf_ne_nil d)
      | cons a rest => exact ⟨a, rest, rfl⟩
    have hRestNe : rest ≠ [] := by
      intro hr; subst hr
      have := digitsOf_length d; rw [hDig] at this; simp at this; omega
    have hLay := layout_case4b sign d k a rest hDig hRestNe hCase4
    -- blk 88: call write_mantissa_long(d, p + signIdx + olength + 1)
    prog_steps
    refine f64_focus_buf ?_
    refine f64_call_wm (d := d) (off := sign.toNat + 1)
      (by simp only [envGetList, envGet, List.map]; norm_l2; congr 1; congr 1; congr 1; bv_omega)
      hd2 (by rw [hLBuf0]; omega) (by rw [hLBuf0]; omega) fun _ => ?_
    prog_steps
    -- load byte a at p + signIdx + 1
    refine ProofLib.Core.V5.wpOps_load_slice_u8_erased (A := f64Arch runCfg pl ctx tls)
      (base := p) (dq := .full) (off := sign.toNat + 1)
      (by simp only [envGet]; norm_l2; bv_omega)
      (by rw [writeSlice_length (by rw [hLBuf0, digitsOf_length]; omega), hLBuf0]; omega) ?_
    rw [getD_digitsOf_head buf0 sign d a rest hDig (by rw [hBufLen, digitsOf_length]; omega)]
    prog_steps
    -- store a at p + signIdx, '.' at p + signIdx + 1, 'e' at p + signIdx + olength + 1
    have hL2 : (writeSlice (writeSlice buf0 0 (signBytes sign)) (sign.toNat + 1) (digitsOf d)).length = 24 := by
      rw [writeSlice_length (by rw [hLBuf0, digitsOf_length]; omega), hLBuf0]
    refine f64_store_writeSlice (w := .w8) (off := sign.toNat) (src := [a])
      (by simp only [envGet]; norm_l2)
      (by simp only [envGet, Val.encodeLE]; norm_l2; rfl)
      (by rw [hL2]; simp [MemW.bytes]; omega) ?_
    prog_steps
    have hL3 : (writeSlice (writeSlice (writeSlice buf0 0 (signBytes sign)) (sign.toNat + 1) (digitsOf d))
        sign.toNat [a]).length = 24 := by rw [writeSlice_length (by rw [hL2]; simp; omega), hL2]
    refine f64_store_writeSlice (w := .w8) (off := sign.toNat + 1) (src := [46#8])
      (by simp only [envGet]; norm_l2; bv_omega)
      (by simp only [envGet, Val.encodeLE]; norm_l2; rfl)
      (by rw [hL3]; simp [MemW.bytes]; omega) ?_
    prog_steps
    have hL4 : (writeSlice (writeSlice (writeSlice (writeSlice buf0 0 (signBytes sign))
        (sign.toNat + 1) (digitsOf d)) sign.toNat [a]) (sign.toNat + 1) [46#8]).length = 24 := by
      rw [writeSlice_length (by rw [hL3]; simp; omega), hL3]
    refine f64_store_writeSlice (w := .w8) (off := sign.toNat + decimalLength d + 1) (src := [101#8])
      (by simp only [envGet]; norm_l2; bv_omega)
      (by simp only [envGet, Val.encodeLE]; norm_l2; rfl)
      (by rw [hL4]; simp [MemW.bytes]; omega) ?_
    rw [case4b_buf_eq buf0 sign d a rest hDig (by omega)]
    prog_steps; try norm_l2
    rw [s64_le_zero_and_self ((decimalLength d : Int) + k) (by omega) (by omega)]
    have hRL : rest.length + 1 = decimalLength d := by rw [← digitsOf_length d, hDig]; simp
    let pre0 : List (BitVec 8) := signBytes sign ++ a :: 46#8 :: (rest ++ [101#8])
    have hPre0Len : pre0.length = sign.toNat + decimalLength d + 2 := by
      simp only [pre0, List.length_append, List.length_cons, List.length_nil, hSL]; omega
    by_cases hNeg : (decimalLength d : Int) + k ≤ 0
    · simp only [hNeg, decide_true, ↓reduceIte]
      prog_steps
      refine f64_store_writeSlice (w := .w8) (off := sign.toNat + decimalLength d + 2) (src := [45#8])
        (by simp only [envGet]; norm_l2; bv_omega)
        (by simp only [envGet, Val.encodeLE]; norm_l2; rfl)
        (by change sign.toNat + decimalLength d + 2 + MemW.w8.bytes ≤ (writeSlice buf0 0 pre0).length
            rw [writeSlice_length (by rw [hPre0Len]; omega)]; simp [MemW.bytes]; omega) ?_
      prog_finish_block; try norm_l2
      change (X86.ptsTo p .full (writeSlice (writeSlice buf0 0 pre0) (sign.toNat + decimalLength d + 2) [45#8]) ∗ _) ⊢ _
      rw [show sign.toNat + decimalLength d + 2 = pre0.length from hPre0Len.symm,
        write_append0 buf0 pre0 [45#8] (by rw [hPre0Len]; simp; omega),
        exp_neg_sub ((decimalLength d : Int) + k) (by omega) hNeg]
      have hKneg : (decimalLength d : Int) + k - 1 < 0 := by omega
      have hPreL : (pre0 ++ [45#8]).length =
          sign.toNat + decimalLength d + 2 + (decide ((decimalLength d : Int) + k - 1 < 0)).toNat := by
        simp only [List.length_append, List.length_cons, List.length_nil, hPre0Len, hKneg,
          decide_true, Bool.toNat_true]
      have hPtr : BitVec.ofNat 64 (decimalLength d) + BitVec.ofNat 64 sign.toNat + p + 3#64 =
          p + BitVec.ofNat 64 (pre0 ++ [45#8]).length := by
        rw [hPreL]; simp only [hKneg, decide_true, Bool.toNat_true]; bv_omega
      rw [hPtr]
      refine blk96_exp_correct m2 (decimalLength d) ((decimalLength d : Int) + k - 1)
        hBound hBufLen hL17 (by omega) (by omega) hPreL ?_
      rw [hRender, hLay, expBytes_neg _ hKneg]; simp [pre0, List.append_assoc]
    · simp only [hNeg, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block; try norm_l2
      change (X86.ptsTo p .full (writeSlice buf0 0 pre0) ∗ _) ⊢ _
      have hKpos : ¬((decimalLength d : Int) + k - 1 < 0) := by omega
      have hPreL : pre0.length =
          sign.toNat + decimalLength d + 2 + (decide ((decimalLength d : Int) + k - 1 < 0)).toNat := by
        simp only [hPre0Len, hKpos, decide_false, Bool.toNat_false, Nat.add_zero]
      have hPtr : BitVec.ofNat 64 (decimalLength d) + BitVec.ofNat 64 sign.toNat + p + 2#64 =
          p + BitVec.ofNat 64 pre0.length := by
        rw [hPreL]; simp only [hKpos, decide_false, Bool.toNat_false]; bv_omega
      rw [hPtr]
      have hE := exp_pos_eq ((decimalLength d : Int) + k - 1) hKpos
      simpa only [f64Wp, hE] using
        blk96_exp_correct (runCfg := runCfg) (pl := pl) (ctx := ctx) (tls := tls) (x := x) (p := p)
          (ab := ab) (buf0 := buf0) (pre := pre0) (sign := sign)
          m2 (decimalLength d) ((decimalLength d : Int) + k - 1)
          hBound hBufLen hL17 (by omega) (by omega) hPreL
          (by rw [hRender, hLay, expBytes_nonneg _ hKpos]; simp [pre0, List.append_assoc])

end

end CaseStudies.Ryu.X86.Format64
