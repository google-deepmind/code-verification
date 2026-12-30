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
# Pretty-Printing (`blk 49..83`) of `format64` (`CaseStudies.Ryu.Proofs.X86.Format64.Pretty`)

Proves the decimal-length cascade (`blk 49..64`) and fixed-point Cases 1–3 (`blk 65..83`),
dispatching Case 4 (`blk 85..102`) to a caller-supplied continuation hypothesis `hSci`.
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

private theorem u64_ugt_const (d c : Nat) (hd : d < 2 ^ 64) (hc : c < 2 ^ 64) :
    evalCmpPred (L2.cmpPredInvert CmpPred.ule) W.w64 (BitVec.ofNat 64 d) (BitVec.ofNat 64 c) =
      decide (c < d) := by
  simp only [L2.cmpPredInvert, evalCmpPred]
  apply Bool.eq_iff_iff.mpr
  simp only [BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hc, decide_eq_true_eq]

private theorem u64_shr_ofNat (d s : Nat) (hd : d < 2 ^ 64) (hs : s < 64) :
    BitVec.ofNat 64 d >>> ((BitVec.ofNat 64 (BitVec.ofNat 8 s).toNat).toNat % 64) =
      BitVec.ofNat 64 (d / 2 ^ s) := by
  have hS : (BitVec.ofNat 64 (BitVec.ofNat 8 s).toNat).toNat % 64 = s := by
    simp only [BitVec.toNat_ofNat]; omega
  rw [hS]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hd, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self d _) hd)]

private theorem blk49_d_eq (vr : Nat) (upReg : BitVec 64) (d : Nat)
    (hd : (vr + upReg.toNat % 2) % 2 ^ 64 = d) :
    BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (BitVec.truncate 8 upReg) &&& 1#32) +
      BitVec.ofNat 64 vr = BitVec.ofNat 64 d := by
  rw [← hd]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_add,
    BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat,
    show (1 : Nat) % 2 ^ 32 = 1 from rfl, Nat.and_one_is_mod]
  omega

private theorem blk49_k_eq (e10 : Int) (removed : Nat) (k : Int)
    (hk : e10 + (removed : Int) = k) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 removed)) + BitVec.ofInt 32 e10 =
      BitVec.ofInt 32 k := by
  have hT : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 removed)) =
      BitVec.ofNat 32 removed := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [hT, ← hk, BitVec.add_comm]
  apply BitVec.eq_of_toInt_eq
  rw [show BitVec.ofNat 32 removed = BitVec.ofInt 32 (removed : Int) from rfl, ← BitVec.ofInt_add]

private theorem s32_slt_zero (k : Int) (h1 : -2 ^ 31 ≤ k) (h2 : k < 2 ^ 31) :
    (BitVec.ofInt 32 k).slt 0#32 = decide (k < 0) := by
  simp only [BitVec.slt, BitVec.toInt_ofInt, t_bmod32 k h1 h2, show (0#32).toInt = 0 from rfl]

private theorem u64_uge_ofInt (z : Int) (c : Nat) (h1 : -2 ^ 62 ≤ z) (h2 : z < 2 ^ 62) (hc : c < 2 ^ 62) :
    evalCmpPred (L2.cmpPredInvert CmpPred.ult) W.w64 (BitVec.ofInt 64 z) (BitVec.ofNat 64 c) =
      decide (z < 0 ∨ (c : Int) ≤ z) := by
  simp only [L2.cmpPredInvert, evalCmpPred]
  apply Bool.eq_iff_iff.mpr
  simp only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofInt,
    Nat.mod_eq_of_lt (by omega : c < 2 ^ 64), decide_eq_true_eq]
  by_cases hneg : z < 0
  · have hMod : z % (↑(2 ^ 64 : Nat) : Int) = z + (2 ^ 64 : Nat) := by
      rw [Int.emod_eq_add_self_emod]; exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hMod]; constructor <;> intro _ <;> omega
  · have hMod : z % (↑(2 ^ 64 : Nat) : Int) = z := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hMod]; omega

private theorem bv_ofNat_add_ofInt (a : Nat) (b : Int) :
    BitVec.ofNat 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 ((a : Int) + b) := by
  rw [show BitVec.ofNat 64 a = BitVec.ofInt 64 (a : Int) from rfl, ← BitVec.ofInt_add]

private theorem bv_ofInt_add_neg1 (z : Int) (c : BitVec 64) (hc : c = -1#64) :
    BitVec.ofInt 64 z + c = BitVec.ofInt 64 (z - 1) := by
  rw [hc, show (-1#64 : BitVec 64) = BitVec.ofInt 64 (-1) from rfl, ← BitVec.ofInt_add]
  rfl

private theorem bv_ofInt_add_4 (z : Int) :
    BitVec.ofInt 64 z + 4#64 = BitVec.ofInt 64 (z + 4) := by
  rw [show (4#64 : BitVec 64) = BitVec.ofInt 64 4 from rfl, ← BitVec.ofInt_add]

private theorem case2_buf_eq (bs : List (BitVec 8)) (sign : Bool) (d kk : Nat)
    (hkk1 : 1 ≤ kk) (hkk2 : kk < decimalLength d)
    (hBnd : sign.toNat + decimalLength d + 1 ≤ bs.length) :
    writeSlice (listMove (writeSlice (writeSlice bs 0 (signBytes sign))
        (sign.toNat + 1) (digitsOf d)) sign.toNat (sign.toNat + 1) kk)
      (sign.toNat + kk) [46#8] =
      writeSlice bs 0 (signBytes sign ++
        ((digitsOf d).take kk ++ ascii!"." ++ (digitsOf d).drop kk)) := by
  have hDL : (digitsOf d).length = decimalLength d := digitsOf_length d
  have hSL : (signBytes sign).length = sign.toNat := signBytes_length sign
  have hTakeL : ((digitsOf d).take kk).length = kk := by simp [hDL]; omega
  have hDropL : ((digitsOf d).drop kk).length = decimalLength d - kk := by simp [hDL]
  have hTot : (signBytes sign ++ ((digitsOf d).take kk ++ ascii!"." ++ (digitsOf d).drop kk)).length =
      sign.toNat + decimalLength d + 1 := by simp [hSL, hTakeL, hDropL]; omega
  have hL1 : (writeSlice bs 0 (signBytes sign)).length = bs.length := writeSlice_length (by omega)
  have hL2 : (writeSlice (writeSlice bs 0 (signBytes sign)) (sign.toNat + 1) (digitsOf d)).length =
      bs.length := by rw [writeSlice_length (by rw [hL1, hDL]; omega), hL1]
  have hL3 : (listMove (writeSlice (writeSlice bs 0 (signBytes sign))
      (sign.toNat + 1) (digitsOf d)) sign.toNat (sign.toNat + 1) kk).length = bs.length := by
    rw [listMove_length (by rw [hL2]; omega) (by rw [hL2]; omega), hL2]
  have hL4 : (writeSlice (listMove (writeSlice (writeSlice bs 0 (signBytes sign))
      (sign.toNat + 1) (digitsOf d)) sign.toNat (sign.toNat + 1) kk)
      (sign.toNat + kk) [46#8]).length = bs.length := by
    rw [writeSlice_length (by rw [hL3]; simp; omega), hL3]
  have hLR : (writeSlice bs 0 (signBytes sign ++
      ((digitsOf d).take kk ++ ascii!"." ++ (digitsOf d).drop kk))).length = bs.length :=
    writeSlice_length (by rw [hTot]; omega)
  apply List.ext_getElem
  · rw [hL4, hLR]
  · intro i hi1 _
    have hi : i < bs.length := by omega
    rw [← getD_at, ← getD_at]
    rw [getD_writeSlice _ [46#8] (sign.toNat + kk) i 0#8 (by rw [hL3]; simp; omega),
        getD_listMove _ sign.toNat (sign.toNat + 1) kk i 0#8 (by rw [hL2]; omega) (by rw [hL2]; omega),
        getD_writeSlice bs (signBytes sign ++ ((digitsOf d).take kk ++ ascii!"." ++ (digitsOf d).drop kk))
          0 i 0#8 (by rw [hTot]; omega)]
    by_cases hDot : i = sign.toNat + kk
    · subst hDot
      simp only [List.length_cons, List.length_nil, Nat.le_refl,
        show sign.toNat + kk < sign.toNat + kk + 1 by omega, and_self, ↓reduceIte, Nat.sub_self,
        List.getD_cons_zero, Nat.zero_le,
        show sign.toNat + kk < 0 + (signBytes sign ++ ((digitsOf d).take kk ++ [46#8] ++ (digitsOf d).drop kk)).length by
          rw [hTot]; omega, Nat.sub_zero]
      rw [getD_at (by rw [hTot]; omega), List.getElem_append_right (by rw [hSL]; omega)]
      simp only [hSL, show sign.toNat + kk - sign.toNat = kk by omega, List.append_assoc]
      rw [List.getElem_append_right (by rw [hTakeL]; omega)]
      simp [hTakeL]
    · simp only [List.length_cons, List.length_nil,
        show ¬(sign.toNat + kk ≤ i ∧ i < sign.toNat + kk + 1) by omega, ↓reduceIte]
      by_cases hPre : sign.toNat ≤ i ∧ i < sign.toNat + kk
      · simp only [hPre, ↓reduceIte, Nat.zero_le, true_and,
          show i < 0 + (signBytes sign ++ ((digitsOf d).take kk ++ [46#8] ++ (digitsOf d).drop kk)).length by
            rw [hTot]; omega, Nat.sub_zero]
        rw [getD_writeSlice (writeSlice bs 0 (signBytes sign)) (digitsOf d)
          (sign.toNat + 1) (sign.toNat + 1 + (i - sign.toNat)) 0#8 (by rw [hL1, hDL]; omega)]
        have hIn1 : sign.toNat + 1 ≤ sign.toNat + 1 + (i - sign.toNat) ∧
            sign.toNat + 1 + (i - sign.toNat) < sign.toNat + 1 + (digitsOf d).length := by omega
        simp only [eq_true hIn1, ↓reduceIte,
          show sign.toNat + 1 + (i - sign.toNat) - (sign.toNat + 1) = i - sign.toNat by omega]
        rw [getD_at (by rw [hDL]; omega), getD_at (by rw [hTot]; omega),
          List.getElem_append_right (by rw [hSL]; omega)]
        simp only [hSL, List.append_assoc]
        rw [List.getElem_append_left (by rw [hTakeL]; omega), List.getElem_take]
      · simp only [hPre, ↓reduceIte]
        rw [getD_writeSlice (writeSlice bs 0 (signBytes sign)) (digitsOf d)
          (sign.toNat + 1) i 0#8 (by rw [hL1, hDL]; omega)]
        by_cases hPost : sign.toNat + kk + 1 ≤ i ∧ i < sign.toNat + decimalLength d + 1
        · have hIn2 : sign.toNat + 1 ≤ i ∧ i < sign.toNat + 1 + (digitsOf d).length := by omega
          simp only [eq_true hIn2, ↓reduceIte, Nat.zero_le, true_and,
            show i < 0 + (signBytes sign ++ ((digitsOf d).take kk ++ [46#8] ++ (digitsOf d).drop kk)).length by
              rw [hTot]; omega, ↓reduceIte, Nat.sub_zero]
          rw [getD_at (by rw [hDL]; omega), getD_at (by rw [hTot]; omega),
            List.getElem_append_right (by rw [hSL]; omega)]
          simp only [hSL, List.append_assoc]
          rw [List.getElem_append_right (by rw [hTakeL]; omega)]
          have hSub : i - sign.toNat - ((digitsOf d).take kk).length =
              (i - (sign.toNat + kk + 1)) + 1 := by rw [hTakeL]; omega
          simp only [List.cons_append, List.nil_append, hSub, List.getElem_cons_succ, List.getElem_drop]
          congr 1; omega
        · simp only [show ¬(sign.toNat + 1 ≤ i ∧ i < sign.toNat + 1 + (digitsOf d).length) by omega,
            ↓reduceIte]
          rw [getD_writeSlice bs (signBytes sign) 0 i 0#8 (by omega)]
          by_cases hS : i < sign.toNat
          · simp only [Nat.zero_le, true_and, show i < 0 + (signBytes sign).length by omega,
              ↓reduceIte, Nat.sub_zero,
              show i < 0 + (signBytes sign ++ ((digitsOf d).take kk ++ [46#8] ++ (digitsOf d).drop kk)).length by
                rw [hTot]; omega]
            rw [getD_at (by omega), getD_at (by rw [hTot]; omega),
              List.getElem_append_left (by omega)]
          · simp only [show ¬(0 ≤ i ∧ i < 0 + (signBytes sign).length) by omega,
              show ¬(0 ≤ i ∧ i < 0 + (signBytes sign ++ ((digitsOf d).take kk ++ [46#8] ++ (digitsOf d).drop kk)).length) by
                rw [hTot]; omega, ↓reduceIte]

private theorem leBytes16_dotZero : AsmCore.leBytes16 (12334#16) = ascii!".0" := by decide
private theorem leBytes16_zeroDot : AsmCore.leBytes16 (11824#16) = ascii!"0." := by decide

private theorem case3_r8_lt7 (kk : Int) (h1 : -4 ≤ kk) (h2 : kk < 0)
    (c3 : BitVec 64) (hc3 : c3 = -3#64) :
    ((if (4#64).ule (2#64 - BitVec.ofInt 64 kk) = true then 2#64 - BitVec.ofInt 64 kk else 3#64) +
      c3).ult 7#64 = true := by
  subst hc3
  have hk : kk = -4 ∨ kk = -3 ∨ kk = -2 ∨ kk = -1 := by omega
  rcases hk with rfl | rfl | rfl | rfl <;> decide

private theorem case3_rem_eq (kk : Int) (h1 : -4 ≤ kk) (h2 : kk < 0)
    (c2 : BitVec 64) (hc2 : c2 = -2#64) :
    BitVec.zeroExtend W.w64.bits (BitVec.truncate W.w32.bits
      ((if (4#64).ule (2#64 - BitVec.ofInt 64 kk) = true then 2#64 - BitVec.ofInt 64 kk else 3#64) +
        c2) &&& 7#32) = BitVec.ofNat 64 (-kk).toNat := by
  subst hc2
  have hk : kk = -4 ∨ kk = -3 ∨ kk = -2 ∨ kk = -1 := by omega
  rcases hk with rfl | rfl | rfl | rfl <;> decide

private theorem case1_loop_correct {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {tls : Option (BitVec 64)} {x p : BitVec 64}
    {ab : AllocaId → BitVec 64} {buf0 : List (BitVec 8)} {sign : Bool}
    (m2 d : Nat) (k : Int)
    (hBound : (ab 0).toNat + 24 ≤ 2 ^ 64)
    (hBufLen : buf0.length = ryuBufferBytes)
    (hk1 : 1 ≤ k) (hkk : (decimalLength d : Int) + k ≤ 16)
    (hRender : render64 x = ryuLayout64 sign d k) :
    ∀ (rem z : Nat), rem + z = k.toNat → z < k.toNat →
      (X86.ptsTo p .full (writeSlice buf0 0
          (signBytes sign ++ digitsOf d ++ List.replicate z 48#8)) ∗
        (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat))) ⊢
      f64Wp runCfg pl ctx tls x p ab 69
        [.int .w64 p,
         .int .w64 (BitVec.ofNat 64 sign.toNat),
         .int .w64 (BitVec.ofNat 64 (decimalLength d + z)),
         .int .w64 (p + BitVec.ofNat 64 sign.toNat),
         .int .w64 (BitVec.ofNat 64 (decimalLength d + k.toNat))] := by
  have hSB : sign.toNat ≤ 1 := by cases sign <;> decide
  have hSL : (signBytes sign).length = sign.toNat := signBytes_length sign
  have hDL : (digitsOf d).length = decimalLength d := digitsOf_length d
  have hBuf24 : ryuBufferBytes = 24 := rfl
  have hLay := layout_case1 sign d k (by omega) hkk
  intro rem
  induction rem with
  | zero => intro z hrz hlt; omega
  | succ rem ih =>
    intro z hrz hlt
    have hLcur : (writeSlice buf0 0 (signBytes sign ++ digitsOf d ++ List.replicate z 48#8)).length = 24 := by
      rw [writeSlice_length (by simp [hSL, hDL]; omega), hBufLen]
    unfold f64Wp
    prog_steps
    refine f64_store_writeSlice (w := .w8) (base := p) (off := sign.toNat + (decimalLength d + z))
      (src := [48#8])
      (by simp only [envGet]; norm_l2; bv_omega)
      (by simp only [envGet, Val.encodeLE]; norm_l2; rfl)
      (by rw [hLcur]; simp [MemW.bytes]; omega) ?_
    have hStep := t_step buf0 (signBytes sign ++ digitsOf d) 0 z
      (by simp [hSL, hDL]; omega)
    simp only [Nat.zero_add, List.length_append, hSL, hDL] at hStep
    rw [show sign.toNat + (decimalLength d + z) = sign.toNat + decimalLength d + z by omega, hStep]
    prog_steps; try norm_l2
    rw [t_slt (decimalLength d + z) (decimalLength d + k.toNat) (by omega) (by omega)]
    by_cases hMore : decimalLength d + z + 1 < decimalLength d + k.toNat
    · simp only [hMore, decide_true, ↓reduceIte]
      have hInc : BitVec.ofNat 64 (decimalLength d + z) + 1#64 =
          BitVec.ofNat 64 (decimalLength d + (z + 1)) := by bv_omega
      rw [hInc]
      exact ih (z + 1) (by omega) (by omega)
    · simp only [hMore, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hzEq : z + 1 = k.toNat := by omega
      rw [hzEq]
      have hLend : (writeSlice buf0 0 (signBytes sign ++ digitsOf d ++ List.replicate k.toNat 48#8)).length = 24 := by
        rw [writeSlice_length (by simp [hSL, hDL]; omega), hBufLen]
      prog_steps
      refine f64_store_writeSlice (w := .w16) (base := p)
        (off := sign.toNat + (decimalLength d + k.toNat)) (src := ascii!".0")
        (by simp only [envGet]; norm_l2; bv_omega)
        (by simp only [envGet, Val.encodeLE]; norm_l2; exact leBytes16_dotZero)
        (by rw [hLend]; simp [MemW.bytes]; omega) ?_
      rw [show sign.toNat + (decimalLength d + k.toNat) =
            (signBytes sign ++ digitsOf d ++ List.replicate k.toNat 48#8).length by simp [hSL, hDL],
        write_append0 buf0 _ ascii!".0" (by simp [hSL, hDL]; omega)]
      have hEqR : signBytes sign ++ digitsOf d ++ List.replicate k.toNat 48#8 ++ ascii!".0" =
          render64 x := by rw [hRender, hLay]; simp [List.append_assoc]
      rw [hEqR]
      prog_finish_block; try norm_l2
      exact f64_ret84_buf hBound hBufLen (by rw [← hEqR]; simp [hSL, hDL]; omega)
        (by rw [← hEqR]; simp [hSL, hDL]; bv_omega)

private theorem pretty_case1_correct {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {tls : Option (BitVec 64)} {x p : BitVec 64}
    {ab : AllocaId → BitVec 64} {buf0 : List (BitVec 8)} {sign : Bool}
    (m2 d : Nat) (k : Int) (junk3 junk1 junk2 : BitVec 64)
    (hBound : (ab 0).toNat + 24 ≤ 2 ^ 64)
    (hBufLen : buf0.length = ryuBufferBytes)
    (hP : p.toNat + ryuBufferBytes ≤ 2 ^ 64)
    (hd2 : d < 10 ^ 17) (hk0 : 0 ≤ k) (hkk : (decimalLength d : Int) + k ≤ 16)
    (hRender : render64 x = ryuLayout64 sign d k) :
    (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗
      X86.ptsTo p .full (writeSlice buf0 0 (signBytes sign))) ⊢
      f64Wp runCfg pl ctx tls x p ab 67
        [.int .w64 (BitVec.ofNat 64 d),
         .int .w64 (BitVec.ofInt 64 k),
         .int .w64 junk3,
         .int .w64 (BitVec.ofNat 64 sign.toNat),
         .int .w64 junk1,
         .int .w64 junk2,
         .int .w64 (BitVec.ofNat 64 (decimalLength d)),
         .int .w64 p,
         .int .w64 (BitVec.ofInt 64 ((decimalLength d : Int) + k)),
         .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 k))] := by
  have hSL : (signBytes sign).length = sign.toNat := signBytes_length sign
  have hDL : (digitsOf d).length = decimalLength d := digitsOf_length d
  have hSB : sign.toNat ≤ 1 := by cases sign <;> decide
  have hBuf24 : ryuBufferBytes = 24 := rfl
  have hLBuf0 : (writeSlice buf0 0 (signBytes sign)).length = 24 := by
    rw [writeSlice_length (by omega), hBufLen]
  have hLay := layout_case1 sign d k hk0 hkk
  unfold f64Wp
  prog_steps
  refine f64_focus_buf ?_
  refine f64_call_wm (d := d) (off := sign.toNat)
    (by simp only [envGetList, envGet, List.map]; norm_l2; congr 1; congr 1; congr 1; bv_omega)
    hd2 (by rw [hLBuf0]; omega) (by rw [hLBuf0]; omega) fun _ => ?_
  have hBufEq1 : writeSlice (writeSlice buf0 0 (signBytes sign)) sign.toNat (digitsOf d) =
      writeSlice buf0 0 (signBytes sign ++ digitsOf d) := by
    rw [show sign.toNat = (signBytes sign).length from hSL.symm]
    exact write_append0 buf0 (signBytes sign) (digitsOf d) (by simp [hSL, hDL]; omega)
  rw [hBufEq1]
  prog_steps; try norm_l2
  have hkEq0 : ((BitVec.ofInt 32 k &&& BitVec.ofInt 32 k) == 0#32) = decide (k = 0) := by
    rw [BitVec.and_self]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h; have := congrArg BitVec.toInt h
      rw [BitVec.toInt_ofInt, t_bmod32 k (by omega) (by omega)] at this; exact this
    · intro h; rw [h]; rfl
  rw [hkEq0]
  by_cases hkz : k = 0
  · simp only [hkz, decide_true, ↓reduceIte]
    have hLend : (writeSlice buf0 0 (signBytes sign ++ digitsOf d)).length = 24 := by
      rw [writeSlice_length (by simp [hSL, hDL]; omega), hBufLen]
    have hkk0 : BitVec.ofInt 64 ((decimalLength d : Int) + 0) = BitVec.ofNat 64 (decimalLength d) := by
      rw [Int.add_zero]; rfl
    prog_steps
    refine f64_store_writeSlice (w := .w16) (base := p)
      (off := sign.toNat + decimalLength d) (src := ascii!".0")
      (by simp only [envGet]; norm_l2; rw [hkk0]; bv_omega)
      (by simp only [envGet, Val.encodeLE]; norm_l2; exact leBytes16_dotZero)
      (by rw [hLend]; simp [MemW.bytes]; omega) ?_
    rw [show sign.toNat + decimalLength d = (signBytes sign ++ digitsOf d).length by simp [hSL, hDL],
      write_append0 buf0 (signBytes sign ++ digitsOf d) ascii!".0" (by simp [hSL, hDL]; omega)]
    have hEqR : signBytes sign ++ digitsOf d ++ ascii!".0" = render64 x := by
      rw [hRender, hLay, hkz]; simp [List.append_assoc]
    rw [hEqR]
    prog_finish_block; try norm_l2
    exact f64_ret84_buf hBound hBufLen (by rw [← hEqR]; simp [hSL, hDL]; omega)
      (by rw [← hEqR, hkk0]; simp [hSL, hDL]; bv_omega)
  · simp only [hkz, decide_false, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block; try norm_l2
    have hkkNatBv : BitVec.ofInt 64 ((decimalLength d : Int) + k) =
        BitVec.ofNat 64 (decimalLength d + k.toNat) := by
      rw [show ((decimalLength d : Int) + k) = ((decimalLength d + k.toNat : Nat) : Int) by omega]; rfl
    rw [hkkNatBv]
    simpa only [f64Wp, List.replicate_zero, List.append_nil, Nat.add_zero] using
      case1_loop_correct (runCfg := runCfg) (pl := pl) (ctx := ctx) (tls := tls)
        (x := x) (p := p) (ab := ab) (buf0 := buf0) (sign := sign)
        m2 d k hBound hBufLen (by omega) hkk hRender k.toNat 0 (by omega) (by omega)

private theorem pretty_case2_correct {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {tls : Option (BitVec 64)} {x p : BitVec 64}
    {ab : AllocaId → BitVec 64} {buf0 : List (BitVec 8)} {sign : Bool}
    (m2 d : Nat) (k : Int) (junk3 junk1 junk2 : BitVec 64)
    (hBound : (ab 0).toNat + 24 ≤ 2 ^ 64)
    (hBufLen : buf0.length = ryuBufferBytes)
    (hP : p.toNat + ryuBufferBytes ≤ 2 ^ 64)
    (hd2 : d < 10 ^ 17) (hkNeg : k < 0)
    (hkk1 : 1 ≤ (decimalLength d : Int) + k) (hkk2 : (decimalLength d : Int) + k ≤ 16)
    (hRender : render64 x = ryuLayout64 sign d k) :
    (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗
      X86.ptsTo p .full (writeSlice buf0 0 (signBytes sign))) ⊢
      f64Wp runCfg pl ctx tls x p ab 72
        [.int .w64 (BitVec.ofNat 64 d),
         .int .w64 junk3,
         .int .w64 (BitVec.ofNat 64 sign.toNat),
         .int .w64 junk1,
         .int .w64 junk2,
         .int .w64 (BitVec.ofNat 64 (decimalLength d)),
         .int .w64 p,
         .int .w64 (BitVec.ofInt 64 ((decimalLength d : Int) + k))] := by
  have hSL : (signBytes sign).length = sign.toNat := signBytes_length sign
  have hDL : (digitsOf d).length = decimalLength d := digitsOf_length d
  have hSB : sign.toNat ≤ 1 := by cases sign <;> decide
  have hBuf24 : ryuBufferBytes = 24 := rfl
  have hLBuf0 : (writeSlice buf0 0 (signBytes sign)).length = 24 := by
    rw [writeSlice_length (by omega), hBufLen]
  have hL17 : decimalLength d ≤ 17 := decimalLength_le_17 hd2
  have hkkNat : ((decimalLength d : Int) + k).toNat < decimalLength d := by omega
  have hLay := layout_case2 sign d k hkNeg (by omega) hkk2
  have hkkBv : BitVec.ofInt 64 ((decimalLength d : Int) + k) =
      BitVec.ofNat 64 ((decimalLength d : Int) + k).toNat := by
    rw [show ((decimalLength d : Int) + k) = (((decimalLength d : Int) + k).toNat : Int) by omega]; rfl
  have hkkToNat : (BitVec.ofInt 64 ((decimalLength d : Int) + k)).toNat =
      ((decimalLength d : Int) + k).toNat := by
    rw [hkkBv, BitVec.toNat_ofNat]; omega
  unfold f64Wp
  wp_erased_enter_l2
  prog_steps
  refine f64_focus_buf ?_
  refine f64_call_wm (d := d) (off := sign.toNat + 1)
    (by simp only [envGetList, envGet, List.map]; norm_l2; congr 1; congr 1; congr 1; bv_omega)
    hd2 (by rw [hLBuf0]; omega) (by rw [hLBuf0]; omega) fun _ => ?_
  have hL2 : (writeSlice (writeSlice buf0 0 (signBytes sign)) (sign.toNat + 1) (digitsOf d)).length = 24 := by
    rw [writeSlice_length (by rw [hLBuf0, hDL]; omega), hLBuf0]
  prog_steps
  refine f64_call_memmove (dstOff := sign.toNat) (srcOff := sign.toNat + 1)
    (cnt := BitVec.ofInt 64 ((decimalLength d : Int) + k))
    (by simp only [envGetList, envGet, List.map]; norm_l2
        simp only [List.cons.injEq]
        exact ⟨by congr 1; bv_omega, by congr 1; bv_omega, trivial, rfl, rfl, rfl, trivial⟩)
    (by rw [hL2, hkkToNat]; omega) (by rw [hL2, hkkToNat]; omega) (by rw [hL2]; omega) ?_
  refine f64_rw_buf (by rw [hkkToNat]) ?_
  prog_steps
  refine f64_store_writeSlice (w := .w8) (base := p)
    (off := sign.toNat + ((decimalLength d : Int) + k).toNat) (src := [46#8])
    (by simp only [envGet]; norm_l2; rw [hkkBv]; bv_omega)
    (by simp only [envGet, Val.encodeLE]; norm_l2; rfl)
    (by rw [listMove_length (by rw [hL2]; omega) (by rw [hL2]; omega), hL2]; simp [MemW.bytes]; omega) ?_
  refine f64_rw_buf (by
    rw [case2_buf_eq buf0 sign d ((decimalLength d : Int) + k).toNat (by omega) hkkNat (by rw [hBufLen]; omega),
        ← hLay, ← hRender]) ?_
  prog_steps
  wp_erased_term
  prog_steps_block; try norm_l2
  exact f64_ret84_buf hBound hBufLen
    (by rw [hRender, hLay]; simp [hSL, hDL]; omega)
    (by rw [hRender, hLay]; simp [hSL, hDL]; bv_omega)

private theorem pretty_case3_correct {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {tls : Option (BitVec 64)} {x p : BitVec 64}
    {ab : AllocaId → BitVec 64} {buf0 : List (BitVec 8)} {sign : Bool}
    (m2 d : Nat) (k : Int) (junk1 junk2 : BitVec 64)
    (hBound : (ab 0).toNat + 24 ≤ 2 ^ 64)
    (hBufLen : buf0.length = ryuBufferBytes)
    (hP : p.toNat + ryuBufferBytes ≤ 2 ^ 64)
    (hd2 : d < 10 ^ 17)
    (hkk1 : -4 ≤ (decimalLength d : Int) + k) (hkk2 : (decimalLength d : Int) + k ≤ 0)
    (hRender : render64 x = ryuLayout64 sign d k) :
    (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗
      X86.ptsTo p .full (writeSlice buf0 0 (signBytes sign))) ⊢
      f64Wp runCfg pl ctx tls x p ab 75
        [.int .w64 (BitVec.ofNat 64 d),
         .int .w64 (BitVec.ofNat 64 sign.toNat),
         .int .w64 junk1,
         .int .w64 junk2,
         .int .w64 (BitVec.ofNat 64 (decimalLength d)),
         .int .w64 p,
         .int .w64 (BitVec.ofInt 64 ((decimalLength d : Int) + k))] := by
  have hSL : (signBytes sign).length = sign.toNat := signBytes_length sign
  have hDL : (digitsOf d).length = decimalLength d := digitsOf_length d
  have hSB : sign.toNat ≤ 1 := by cases sign <;> decide
  have hBuf24 : ryuBufferBytes = 24 := rfl
  have hLBuf0 : (writeSlice buf0 0 (signBytes sign)).length = 24 := by
    rw [writeSlice_length (by omega), hBufLen]
  have hLay := layout_case3 sign d k hkk1 hkk2
  unfold f64Wp
  refine f64_focus_buf ?_
  prog_steps
  refine f64_store_writeSlice (w := .w16) (base := p) (off := sign.toNat) (src := ascii!"0.")
    (by simp only [envGet]; norm_l2)
    (by simp only [envGet, Val.encodeLE]; norm_l2; exact leBytes16_zeroDot)
    (by rw [hLBuf0]; simp [MemW.bytes]; omega) ?_
  have hBuf0Dot : writeSlice (writeSlice buf0 0 (signBytes sign)) sign.toNat ascii!"0." =
      writeSlice buf0 0 (signBytes sign ++ ascii!"0.") := by
    rw [show sign.toNat = (signBytes sign).length from hSL.symm]
    exact write_append0 buf0 (signBytes sign) ascii!"0." (by simp [hSL]; omega)
  rw [hBuf0Dot]
  prog_steps; try norm_l2
  have hSge0 : evalCmpPred (L2.cmpPredInvert CmpPred.slt) W.w64
      (BitVec.ofInt 64 ((decimalLength d : Int) + k) &&&
       BitVec.ofInt 64 ((decimalLength d : Int) + k)) 0#64 =
      decide (0 ≤ (decimalLength d : Int) + k) := by
    rw [BitVec.and_self]
    simp only [L2.cmpPredInvert, evalCmpPred, BitVec.sle, W.bits, BitVec.toInt_ofInt,
      t_bmod64 ((decimalLength d : Int) + k) (by omega) (by omega), show (0#64).toInt = 0 from rfl]
  rw [hSge0]
  by_cases hkk0 : (decimalLength d : Int) + k = 0
  · -- `kk = 0`: skips loop directly to `blk 83`
    simp only [show 0 ≤ (decimalLength d : Int) + k by omega, decide_true, ↓reduceIte]
    rw [hkk0, show (2#64 : BitVec 64) - BitVec.ofInt 64 0 = 2#64 from rfl]
    have hLend : (writeSlice buf0 0 (signBytes sign ++ ascii!"0.")).length = 24 := by
      rw [writeSlice_length (by simp [hSL]; omega), hBufLen]
    have hL17 : decimalLength d ≤ 17 := decimalLength_le_17 hd2
    prog_steps
    refine f64_call_wm (d := d) (off := sign.toNat + 2)
      (by simp only [envGetList, envGet, List.map]; norm_l2
          simp only [List.cons.injEq]
          exact ⟨trivial, by congr 1; bv_omega, rfl, rfl, rfl, rfl, trivial⟩)
      hd2 (by rw [hLend]; omega) (by rw [hLend]; omega) fun _ => ?_
    have hBufEq : writeSlice (writeSlice buf0 0 (signBytes sign ++ ascii!"0.")) (sign.toNat + 2) (digitsOf d) =
        writeSlice buf0 0 (render64 x) := by
      rw [show sign.toNat + 2 = (signBytes sign ++ ascii!"0.").length by simp [hSL],
        write_append0 buf0 (signBytes sign ++ ascii!"0.") (digitsOf d) (by simp [hSL, hDL]; omega)]
      congr 1; rw [hRender, hLay, hkk0]; simp [List.append_assoc]
    refine f64_rw_buf hBufEq ?_
    prog_finish_block; try norm_l2
    exact f64_ret84_buf hBound hBufLen
      (by rw [hRender, hLay, hkk0]; simp [hSL, hDL]; omega)
      (by rw [hRender, hLay, hkk0]; simp [hSL, hDL]; bv_omega)
  · -- `-4 ≤ kk < 0`: `r8 - 3 < 7` skips dead 8-byte loop (`blk 78`), jumps to `blk 81` → `blk 82`
    simp only [show ¬(0 ≤ (decimalLength d : Int) + k) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
    dsimp only [f64Fn, f64Cert, ProofLib.X86.Lowering.X86AtomCert.toMidFn,
      CaseStudies.Ryu.Generated.RyuX86Format64Certs.rNvNtCshBn3uuIH8zE_3ryu6pretty8format64Cert,
      CaseStudies.Ryu.Generated.RyuX86Format64Certs.rNvNtCshBn3uuIH8zE_3ryu6pretty8format64L2Fn]
    wp_erased_enter_l2
    prog_steps
    rw [case3_r8_lt7 ((decimalLength d : Int) + k) hkk1 (by omega) _ (by decide),
        case3_rem_eq ((decimalLength d : Int) + k) hkk1 (by omega) _ (by decide)]
    simp only [↓reduceIte]
    wp_erased_enter_l2
    prog_finish_block; prog_term
    let nZ : Nat := (-((decimalLength d : Int) + k)).toNat
    have hkkEq : (decimalLength d : Int) + k = -(nZ : Int) := by omega
    have hEnd : (2#64 : BitVec 64) - BitVec.ofInt 64 ((decimalLength d : Int) + k) =
        BitVec.ofNat 64 (2 + nZ) := by
      rw [hkkEq]; have : nZ = 1 ∨ nZ = 2 ∨ nZ = 3 ∨ nZ = 4 := by omega
      rcases this with h | h | h | h <;> rw [h] <;> decide
    have hL17 : decimalLength d ≤ 17 := decimalLength_le_17 hd2
    rw [hEnd]
    have hLoop : ∀ (junkA : BitVec 64) (rem z : Nat), rem + z = nZ → z < nZ →
        (X86.ptsTo p .full (writeSlice buf0 0 (signBytes sign ++ ascii!"0." ++ List.replicate z 48#8)) ∗
          f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat)) ⊢
        wpBlockTerm (f64Arch runCfg pl ctx tls) .erased (f64Env pl ctx tls).toV4
          (f64Env pl ctx tls).callCfg
          (L2.raiseFn .erased
            CaseStudies.Ryu.Generated.RyuX86Format64Certs.rNvNtCshBn3uuIH8zE_3ryu6pretty8format64L1Fn
            CaseStudies.Ryu.Generated.RyuX86Format64Certs.rNvNtCshBn3uuIH8zE_3ryu6pretty8format64L2Hints)
          ab (f64Post x p ab) (f64Post x p ab) (fun o _ => runCfg.onExit o) 82
          [.int .w64 (BitVec.ofNat 64 d), .int .w64 (BitVec.ofNat 64 (2 + nZ)),
           .int .w64 (2#64 + p + BitVec.ofNat 64 sign.toNat),
           .int .w64 (BitVec.ofNat 64 sign.toNat), .int .w64 (BitVec.ofNat 64 nZ),
           .int .w64 (BitVec.ofNat 64 z), .int .w64 junkA, .int .w64 junk2,
           .int .w64 (BitVec.ofNat 64 (decimalLength d)), .int .w64 p] := by
      intro junkA rem
      induction rem with
      | zero => intro z hrz hlt; omega
      | succ rem ih =>
        intro z hrz hlt
        have hLcur : (writeSlice buf0 0 (signBytes sign ++ ascii!"0." ++ List.replicate z 48#8)).length = 24 := by
          rw [writeSlice_length (by simp [hSL]; omega), hBufLen]
        wp_erased_enter_l2
        prog_steps
        have hStep := t_step buf0 (signBytes sign ++ ascii!"0.") 0 z (by simp [hSL]; omega)
        simp only [Nat.zero_add, List.length_append, hSL, List.length_cons, List.length_nil] at hStep
        refine f64_rw_buf
          (bs2 := writeSlice buf0 0 (signBytes sign ++ ascii!"0." ++ List.replicate (z + 1) 48#8))
          (by change writeSlice _ (2 + sign.toNat + z) [48#8] = _
              rw [show 2 + sign.toNat + z = sign.toNat + (1 + 1) + z by omega]; exact hStep) ?_
        have hNe : (BitVec.ofNat 64 nZ != BitVec.ofNat 64 z + 1#64) = decide (z + 1 < nZ) := by
          apply Bool.eq_iff_iff.mpr
          simp only [bne_iff_ne, decide_eq_true_eq]
          constructor
          · intro hne
            rcases Nat.lt_or_eq_of_le (by omega : z + 1 ≤ nZ) with hlt' | heq'
            · exact hlt'
            · exact absurd (by rw [← heq']; bv_omega) hne
          · intro hlt' heq
            have := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
        rw [hNe]
        by_cases hMore : z + 1 < nZ
        · simp only [hMore, decide_true, ↓reduceIte]
          rw [show BitVec.ofNat 64 z + 1#64 = BitVec.ofNat 64 (z + 1) by bv_omega]
          exact ih (z + 1) (by omega) (by omega)
        · simp only [hMore, decide_false, Bool.false_eq_true, ↓reduceIte]
          refine f64_rw_buf (by rw [show z + 1 = nZ by omega]) ?_
          have hLend : (writeSlice buf0 0 (signBytes sign ++ ascii!"0." ++ List.replicate nZ 48#8)).length = 24 := by
            rw [writeSlice_length (by simp [hSL]; omega), hBufLen]
          wp_erased_enter_l2
          prog_steps
          refine f64_call_wm (d := d) (off := sign.toNat + (2 + nZ))
            (by simp only [envGetList, envGet, List.map]; norm_l2
                simp only [List.cons.injEq]
                exact ⟨trivial, by congr 1; bv_omega, rfl, rfl, rfl, rfl, trivial⟩)
            hd2 (by rw [hLend]; omega) (by rw [hLend]; omega) fun _ => ?_
          have hBufEq : writeSlice (writeSlice buf0 0 (signBytes sign ++ ascii!"0." ++ List.replicate nZ 48#8))
              (sign.toNat + (2 + nZ)) (digitsOf d) = writeSlice buf0 0 (render64 x) := by
            rw [show sign.toNat + (2 + nZ) = (signBytes sign ++ ascii!"0." ++ List.replicate nZ 48#8).length by
                  simp [hSL]; omega,
              write_append0 buf0 _ (digitsOf d) (by simp [hSL, hDL]; omega)]
            congr 1; rw [hRender, hLay]; simp [nZ, List.append_assoc]
          refine f64_rw_buf hBufEq ?_
          prog_finish_block; try norm_l2
          exact f64_ret84_buf hBound hBufLen
            (by rw [hRender, hLay]; simp [hSL, hDL]; omega)
            (by rw [hRender, hLay]; simp [hSL, hDL]; bv_omega)
    simpa only [List.replicate_zero, List.append_nil] using hLoop _ nZ 0 (by omega) (by omega)

public section

/-- Full pretty-printer correctness (`blk 49..102` → `blk 84`) for finite non-zero `x`. -/
theorem pretty_correct {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {tls : Option (BitVec 64)} {x p : BitVec 64}
    {ab : AllocaId → BitVec 64} {buf0 : List (BitVec 8)} {sign : Bool}
    (m2 vr removed d : Nat) (e10 k : Int) (upReg junk1 junk2 : BitVec 64)
    (hBound : (ab 0).toNat + 24 ≤ 2 ^ 64)
    (hBufLen : buf0.length = ryuBufferBytes)
    (hP : p.toNat + ryuBufferBytes ≤ 2 ^ 64)
    (hd1 : 1 ≤ d) (hd2 : d < 10 ^ 17) (hk1 : -324 ≤ k) (hk2 : k ≤ 308)
    (hD : (vr + upReg.toNat % 2) % 2 ^ 64 = d) (hK : e10 + (removed : Int) = k)
    (hRender : render64 x = ryuLayout64 sign d k)
    (hSci : ∀ (junk4 junk3 : BitVec 64),
      ((decimalLength d : Int) + k < -4 ∨ 16 < (decimalLength d : Int) + k) →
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
           .int .w64 (BitVec.ofInt 64 ((decimalLength d : Int) + k))]) :
    (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗
      X86.ptsTo p .full (writeSlice buf0 0 (signBytes sign))) ⊢
      f64Wp runCfg pl ctx tls x p ab 49
        [.int .w64 upReg,
         .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 e10)),
         .int .w64 (BitVec.ofNat 64 sign.toNat),
         .int .w64 (BitVec.ofNat 64 vr),
         .int .w64 junk1,
         .int .w64 junk2,
         .int .w64 p,
         .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 removed))] := by
  have hLpos : 1 ≤ decimalLength d := decimalLength_pos d
  have hL17 : decimalLength d ≤ 17 := decimalLength_le_17 hd2
  -- Common handler for `blk 71` (Cases 2, 3, and 4: whenever `k < 0 ∨ 16 < kk`).
  have hBlk71 : ∀ (junk3 : BitVec 64), (k < 0 ∨ 16 < (decimalLength d : Int) + k) →
      (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗
        X86.ptsTo p .full (writeSlice buf0 0 (signBytes sign))) ⊢
      f64Wp runCfg pl ctx tls x p ab 71
        [.int .w64 (BitVec.ofNat 64 d),
         .int .w64 junk3,
         .int .w64 (BitVec.ofNat 64 sign.toNat),
         .int .w64 junk1,
         .int .w64 junk2,
         .int .w64 (BitVec.ofNat 64 (decimalLength d)),
         .int .w64 p,
         .int .w64 (BitVec.ofInt 64 ((decimalLength d : Int) + k))] := by
    intro junk3 hNot1
    unfold f64Wp
    prog_steps_block; try norm_l2
    rw [bv_ofInt_add_neg1 ((decimalLength d : Int) + k) _ (by decide),
        u64_uge_ofInt ((decimalLength d : Int) + k - 1) 16 (by omega) (by omega) (by omega)]
    by_cases hC2 : 1 ≤ (decimalLength d : Int) + k ∧ (decimalLength d : Int) + k ≤ 16
    · have hDec2 : decide ((decimalLength d : Int) + k - 1 < 0 ∨ (16 : Nat) ≤ (decimalLength d : Int) + k - 1) =
          false := decide_eq_false (by omega)
      simp only [hDec2, Bool.false_eq_true, ↓reduceIte]
      exact pretty_case2_correct m2 d k junk3 junk1 junk2 hBound hBufLen hP hd2
        (by omega) hC2.1 hC2.2 hRender
    · have hDec2 : decide ((decimalLength d : Int) + k - 1 < 0 ∨ (16 : Nat) ≤ (decimalLength d : Int) + k - 1) =
          true := decide_eq_true (by omega)
      simp only [hDec2, ↓reduceIte]
      prog_steps_block; try norm_l2
      rw [bv_ofInt_add_4 _, u64_uge_ofInt ((decimalLength d : Int) + k + 4) 5 (by omega) (by omega) (by omega)]
      by_cases hC3 : -4 ≤ (decimalLength d : Int) + k ∧ (decimalLength d : Int) + k ≤ 0
      · have hDec3 : decide ((decimalLength d : Int) + k + 4 < 0 ∨ (5 : Nat) ≤ (decimalLength d : Int) + k + 4) =
            false := decide_eq_false (by omega)
        simp only [hDec3, Bool.false_eq_true, ↓reduceIte]
        exact pretty_case3_correct m2 d k junk1 junk2 hBound hBufLen hP hd2 hC3.1 hC3.2 hRender
      · have hDec3 : decide ((decimalLength d : Int) + k + 4 < 0 ∨ (5 : Nat) ≤ (decimalLength d : Int) + k + 4) =
            true := decide_eq_true (by omega)
        simp only [hDec3, ↓reduceIte]
        exact hSci _ junk3 (by omega)
  -- Handler for `blk 65` (branch on `k < 0` vs `blk 66` `kk ≥ 17` vs Case 1)
  have hCont65 : ∀ junk3 : BitVec 64,
      (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗
        X86.ptsTo p .full (writeSlice buf0 0 (signBytes sign))) ⊢
      f64Wp runCfg pl ctx tls x p ab 65
        [.int .w64 (BitVec.ofNat 64 d),
         .int .w64 (BitVec.ofNat 64 (decimalLength d)),
         .int .w64 junk3,
         .int .w64 (BitVec.ofNat 64 sign.toNat),
         .int .w64 junk1,
         .int .w64 junk2,
         .int .w64 p,
         .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 k))] := by
    intro junk3
    unfold f64Wp
    prog_steps_block; norm_l2
    rw [t_zext (decimalLength d) (by omega), t_sext k (by omega) (by omega),
        bv_ofNat_add_ofInt (decimalLength d) k, s32_slt_zero k (by omega) (by omega)]
    by_cases hkNeg : k < 0
    · simp only [hkNeg, decide_true, ↓reduceIte]
      exact hBlk71 junk3 (Or.inl hkNeg)
    · simp only [hkNeg, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block; try norm_l2
      have hSge17 : evalCmpPred (L2.cmpPredInvert CmpPred.slt) W.w64
          (BitVec.ofInt 64 ((decimalLength d : Int) + k)) 17#64 =
          decide (17 ≤ (decimalLength d : Int) + k) := by
        simp only [L2.cmpPredInvert, evalCmpPred, BitVec.sle, W.bits, BitVec.toInt_ofInt,
          t_bmod64 ((decimalLength d : Int) + k) (by omega) (by omega),
          show (17#64).toInt = 17 from rfl]
      rw [hSge17]
      by_cases h17 : 17 ≤ (decimalLength d : Int) + k
      · simp only [h17, decide_true, ↓reduceIte]
        exact hBlk71 junk3 (Or.inr (by omega))
      · simp only [h17, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact pretty_case1_correct m2 d k junk3 junk1 junk2 hBound hBufLen hP hd2
          (by omega) (by omega) hRender
  -- Decimal-length cascade (`blk 49..64`) into `hCont65`
  have hd64 : d < 2 ^ 64 := by omega
  unfold f64Wp
  prog_steps_block; norm_l2
  rw [blk49_d_eq vr upReg d hD, blk49_k_eq e10 removed k hK]
  have hStepDirect : ∀ (j thresh : Nat) (hhi : d < 10 ^ (j + 1)) (hTh : thresh + 1 = 10 ^ j)
      (hTh64 : thresh < 2 ^ 64) {blkNext : BlockId} {nextArgs : List Val} {j3 : BitVec 64},
      ((¬(10 ^ j ≤ d)) →
        (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗
          X86.ptsTo p .full (writeSlice buf0 0 (signBytes sign))) ⊢ f64Wp runCfg pl ctx tls x p ab blkNext nextArgs) →
      (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗
        X86.ptsTo p .full (writeSlice buf0 0 (signBytes sign))) ⊢
        (if evalCmpPred (L2.cmpPredInvert CmpPred.ule) W.w64 (BitVec.ofNat 64 d) (BitVec.ofNat 64 thresh) = true then
          f64Wp runCfg pl ctx tls x p ab 65
            [.int .w64 (BitVec.ofNat 64 d), .int .w64 (BitVec.ofNat 64 (j + 1)), .int .w64 j3,
             .int .w64 (BitVec.ofNat 64 sign.toNat), .int .w64 junk1, .int .w64 junk2,
             .int .w64 p, .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 k))]
         else f64Wp runCfg pl ctx tls x p ab blkNext nextArgs) := by
    intro j thresh hhi hTh hTh64 blkNext nextArgs j3 hElse
    rw [u64_ugt_const d thresh hd64 hTh64]
    by_cases hge : 10 ^ j ≤ d
    · simp only [show thresh < d by omega, decide_true, ↓reduceIte]
      have hL : decimalLength d = j + 1 := decimalLength_eq_of (j := j) hge hhi
      simpa only [f64Wp, hL] using hCont65 j3
    · simp only [show ¬(thresh < d) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hElse hge
  have hStepShift : ∀ (j sh thresh : Nat) (hhi : d < 10 ^ (j + 1)) (hSh : sh < 64)
      (hTh : (thresh + 1) * 2 ^ sh = 10 ^ j) (hTh64 : thresh < 2 ^ 64)
      {blkNext : BlockId} {nextArgs : List Val} {j3 : BitVec 64},
      ((¬(10 ^ j ≤ d)) →
        (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗
          X86.ptsTo p .full (writeSlice buf0 0 (signBytes sign))) ⊢ f64Wp runCfg pl ctx tls x p ab blkNext nextArgs) →
      (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗
        X86.ptsTo p .full (writeSlice buf0 0 (signBytes sign))) ⊢
        (if evalCmpPred (L2.cmpPredInvert CmpPred.ule) W.w64
              (BitVec.ofNat 64 d >>> ((BitVec.ofNat 64 (BitVec.ofNat 8 sh).toNat).toNat % 64))
              (BitVec.ofNat 64 thresh) = true then
          f64Wp runCfg pl ctx tls x p ab 65
            [.int .w64 (BitVec.ofNat 64 d), .int .w64 (BitVec.ofNat 64 (j + 1)), .int .w64 j3,
             .int .w64 (BitVec.ofNat 64 sign.toNat), .int .w64 junk1, .int .w64 junk2,
             .int .w64 p, .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 k))]
         else f64Wp runCfg pl ctx tls x p ab blkNext nextArgs) := by
    intro j sh thresh hhi hSh hTh hTh64 blkNext nextArgs j3 hElse
    rw [u64_shr_ofNat d sh hd64 hSh,
        u64_ugt_const (d / 2 ^ sh) thresh (Nat.lt_of_le_of_lt (Nat.div_le_self d _) hd64) hTh64]
    have hIff : thresh < d / 2 ^ sh ↔ 10 ^ j ≤ d := by
      have h1 : thresh < d / 2 ^ sh ↔ thresh + 1 ≤ d / 2 ^ sh := by omega
      rw [h1, Nat.le_div_iff_mul_le (Nat.pow_pos (by omega)), hTh]
    by_cases hge : 10 ^ j ≤ d
    · simp only [hIff.mpr hge, decide_true, ↓reduceIte]
      have hL : decimalLength d = j + 1 := decimalLength_eq_of (j := j) hge hhi
      simpa only [f64Wp, hL] using hCont65 j3
    · simp only [show ¬(thresh < d / 2 ^ sh) from fun h => hge (hIff.mp h),
        decide_false, Bool.false_eq_true, ↓reduceIte]; exact hElse hge
  refine hStepDirect 16 9999999999999999 hd2 (by omega) (by omega) fun h16 => ?_; unfold f64Wp; prog_steps_block; try norm_l2
  refine hStepDirect 15 999999999999999 (by omega) (by omega) (by omega) fun h15 => ?_; unfold f64Wp; prog_steps_block; try norm_l2
  refine hStepDirect 14 99999999999999 (by omega) (by omega) (by omega) fun h14 => ?_; unfold f64Wp; prog_steps_block; try norm_l2
  refine hStepShift 13 13 1220703124 (by omega) (by omega) (by omega) (by omega) fun h13 => ?_; unfold f64Wp; prog_steps_block; try norm_l2
  refine hStepShift 12 12 244140624 (by omega) (by omega) (by omega) (by omega) fun h12 => ?_; unfold f64Wp; prog_steps_block; try norm_l2
  refine hStepShift 11 11 48828124 (by omega) (by omega) (by omega) (by omega) fun h11 => ?_; unfold f64Wp; prog_steps_block; try norm_l2
  refine hStepShift 10 10 9765624 (by omega) (by omega) (by omega) (by omega) fun h10 => ?_; unfold f64Wp; prog_steps_block; try norm_l2
  refine hStepDirect 9 999999999 (by omega) (by omega) (by omega) fun h9 => ?_; unfold f64Wp; prog_steps_block; try norm_l2
  refine hStepDirect 8 99999999 (by omega) (by omega) (by omega) fun h8 => ?_; unfold f64Wp; prog_steps_block; try norm_l2
  refine hStepDirect 7 9999999 (by omega) (by omega) (by omega) fun h7 => ?_; unfold f64Wp; prog_steps_block; try norm_l2
  refine hStepDirect 6 999999 (by omega) (by omega) (by omega) fun h6 => ?_; unfold f64Wp; prog_steps_block; try norm_l2
  refine hStepDirect 5 99999 (by omega) (by omega) (by omega) fun h5 => ?_; unfold f64Wp; prog_steps_block; try norm_l2
  refine hStepDirect 4 9999 (by omega) (by omega) (by omega) fun h4 => ?_; unfold f64Wp; prog_steps_block; try norm_l2
  refine hStepDirect 3 999 (by omega) (by omega) (by omega) fun h3 => ?_; unfold f64Wp; prog_steps_block; try norm_l2
  refine hStepDirect 2 99 (by omega) (by omega) (by omega) fun h2 => ?_; unfold f64Wp; prog_steps_block; try norm_l2
  have hSbb : evalSbb W.w32 (BitVec.truncate 32 1#64) 4294967295#32 ((BitVec.ofNat 64 d).ult 10#64) =
      BitVec.ofNat 32 (decimalLength d) := by
    have hU : (BitVec.ofNat 64 d).ult 10#64 = decide (d < 10) := by
      apply Bool.eq_iff_iff.mpr
      simp only [BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hd64, show 10 % 2 ^ 64 = 10 from rfl, decide_eq_true_eq]
    rw [hU]; unfold evalSbb
    by_cases h1 : 10 ≤ d
    · have hL : decimalLength d = 2 := decimalLength_eq_of (j := 1) h1 (by omega)
      simp [show ¬(d < 10) by omega, hL]
    · have hL : decimalLength d = 1 := decimalLength_eq_of (j := 0) (by omega) (by omega)
      simp [show d < 10 by omega, hL]; rfl
  rw [hSbb]
  have hZ : BitVec.zeroExtend 64 (BitVec.ofNat 32 (decimalLength d)) =
      BitVec.ofNat 64 (decimalLength d) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [hZ]
  exact hCont65 _

end

end CaseStudies.Ryu.X86.Format64
