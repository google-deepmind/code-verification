/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.X86.Format32.Common
public import CaseStudies.Ryu.Proofs.Shared.Format32.PrettyLemmas

import CaseStudies.Ryu.Proofs.X86.Format32.PrettyArith
import CaseStudies.Ryu.Proofs.Math.Render32Length

/-!
# `format32` Scientific Notation Pretty-Printer (`CaseStudies.Ryu.Proofs.X86.Format32.PrettySci`)

Proves Case 4 (`kk < -5 ∨ 13 < kk`, blocks `B99`–`B102`, `B104`–`B110`, `B112`–`B120`) of
`ryu::pretty::format32`.
-/

set_option autoImplicit false

namespace CaseStudies.Ryu.X86.Format32

open AtomSep.Pure (writeSlice)
open _root_.X86.ObjLink (LinkPlacement)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4
open CaseStudies.Ryu.Generated.RyuX86Format32Certs
open CaseStudies.Ryu.Format32Pretty
open CaseStudies.Ryu.X86
open scoped X86.SepNotation

local macro "norm_l2" : tactic =>
  `(tactic| simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, L2.cmpPredInvert,
    evalCmpPred, W.bits, Bool.false_eq_true, ↓reduceIte,
    lshr64_63, lshr64_45, lshr64_37, lshr32_2, lshr32_17,
    List.length_nil, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, ↓reduceDIte])

local macro "prog_finish_block" : tactic =>
  `(tactic| ((repeat (first | prog_pure_n 200 | prog_load | prog_store)); prog_term))

private theorem sci_ret_ge10 {base : Nat} {e : Int} (hlo : -45 ≤ e) (hhi : e ≤ 46) :
    BitVec.ofNat 64 base + (BitVec.ofInt 64 e >>> (63#64 : BitVec 64) ||| 2#64) = BitVec.ofNat 64 (base + (decide (e < 0)).toNat + 2) := by
  rw [bv64_ofInt_lshr63 (by omega) (by omega), show (if e < 0 then (1#64 : BitVec 64) else 0#64) = if decide (e < 0) = true then 1#64 else 0#64 by simp,
    bv64_or2_bit, ← BitVec.ofNat_add]; congr 1

private theorem sci_ret_lt10 {base : Nat} {e : Int} (hlo : -9 ≤ e) (hhi : e ≤ 9) :
    BitVec.ofNat 64 base + (BitVec.ofInt 64 e >>> (63#64 : BitVec 64) + 1#64) = BitVec.ofNat 64 (base + (decide (e < 0)).toNat + 1) := by
  rw [bv64_ofInt_lshr63 (by omega) (by omega)]
  by_cases he : e < 0
  · simp only [he, ↓reduceIte, decide_true, Bool.toNat_true]; rw [show (1#64 : BitVec 64) + 1#64 = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
  · simp only [he, ↓reduceIte, decide_false, Bool.toNat_false]; rw [show (0#64 : BitVec 64) + 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]

private theorem bv64_kk_le0_iff {kk : Int} (hlo : -100 ≤ kk) (hhi : kk ≤ 100) :
    (((BitVec.ofInt 64 kk &&& BitVec.ofInt 64 kk) == 0#64) || (BitVec.ofInt 64 kk &&& BitVec.ofInt 64 kk).slt 0#64) = true ↔ kk ≤ 0 := by
  simp only [BitVec.and_self, Bool.or_eq_true, bv64_ofInt_eq_zero hlo hhi, bv64_ofInt_slt_zero hlo hhi]; omega

private theorem bv64_ult9_iff {n : Nat} (hn : n < 100) :
    evalCmpPred (L2.cmpPredInvert .ule) W.w64 (BitVec.ofNat 64 n) 9#64 = true ↔ 10 ≤ n := by
  simp only [L2.cmpPredInvert, evalCmpPred, W.bits, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), decide_eq_true_eq]; omega

public section

section
variable {runCfg : X86.RunCfg} {tls : Option (BitVec 64)} {pl : LinkPlacement}
  {ctx : X86.SepProp} [X86.SepPersistent ctx] {x : BitVec 32} {p : BitVec 64}
  {ab : AllocaId → BitVec 64} {s1 s2 : BitVec 64} {sign : Bool}

private theorem fmt32_sci_exp_ge10 {body : List (BitVec 8)} {base : Nat} {e : Int} {buf : List (BitVec 8)} {blk : BlockId}
    (hBlk : blk = 102 ∨ blk = 115) (hBound : (ab 0).toNat + 24 ≤ 2 ^ 64) (hLen : buf.length = ryuBufferBytes)
    (hBase : base ≤ 12) (heLo : -45 ≤ e) (heHi : e ≤ 46) (hGe10 : 10 ≤ e.natAbs)
    (hPre : buf.take (base + (decide (e < 0)).toNat) = signBytes sign ++ body ++ ascii!"e" ++ (if e < 0 then [asciic!"-"] else []))
    (hRend : render32 x = signBytes sign ++ (body ++ ascii!"e" ++ expBytes e)) :
    (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32Wp runCfg pl ctx tls x p ab blk
        [.int .w64 (p + BitVec.ofNat 64 (base + (decide (e < 0)).toNat)), .int .w64 (BitVec.ofNat 64 e.natAbs),
         .int .w64 (BitVec.ofInt 64 e), .int .w64 (BitVec.ofNat 64 base)] := by
  have hRyu : ryuBufferBytes = 24 := rfl; have hIdx : e.natAbs < 100 := by omega
  have hOff : base + (decide (e < 0)).toNat + 2 ≤ buf.length := by rw [hLen, hRyu]; cases decide (e < 0) <;> simp <;> omega
  have hClose : (X86.ptsTo p .full (writeSlice buf (base + (decide (e < 0)).toNat) (pr e.natAbs)) ∗ fmt32RoTables pl ∗ fmt32Spill ab s1 s2) ⊢
      fmt32Wp runCfg pl ctx tls x p ab 98 [.int .w64 (BitVec.ofNat 64 (base + (decide (e < 0)).toNat + 2))] := by
    refine fmt32_rot_buf (fmt32_exit_nat hBound (by rw [writeSlice_len (by simpa [pr] using hOff), hLen]) (by rw [← hLen]; exact hOff) ?_)
    simpa [pr, hRend] using writeSlice_exp_take (by simpa [pr] using hOff) hPre (expBytes_of_ge10 hGe10 hIdx)
  rcases hBlk with rfl | rfl
  · dsimp only [fmt32Wp, fmt32Arch]; prog_steps
    refine wp_load_digitTable (i := e.natAbs) hIdx (by simp only [envGet, Val.as64, fmt32_symAddr_3]; norm_l2; rw [bv64_add_self_ofNat, BitVec.add_comm]) ?_
    prog_finish_block; norm_l2; rw [leBytes16_append_bytes, sci_ret_ge10 heLo heHi]; exact hClose
  · dsimp only [fmt32Wp, fmt32Arch]; prog_steps
    refine wp_load_digitTable (i := e.natAbs) hIdx (by simp only [envGet, Val.as64, fmt32_symAddr_3]; norm_l2; rw [bv64_add_self_ofNat, BitVec.add_comm]) ?_
    prog_finish_block; prog_steps_block; norm_l2
    rw [leBytes16_append_bytes, BitVec.add_comm, show BitVec.ofInt 64 e >>> ((BitVec.ofNat 64 (63#8).toNat).toNat % 64) = BitVec.ofInt 64 e >>> (63#64 : BitVec 64) from rfl, sci_ret_ge10 heLo heHi]
    exact hClose

private theorem fmt32_sci_exp_lt10 {body : List (BitVec 8)} {base : Nat} {e : Int} {buf : List (BitVec 8)} {blk : BlockId}
    (hBlk : blk = 117 ∨ blk = 119) (hBound : (ab 0).toNat + 24 ≤ 2 ^ 64) (hLen : buf.length = ryuBufferBytes)
    (hBase : base ≤ 12) (heLo : -9 ≤ e) (heHi : e ≤ 9)
    (hPre : buf.take (base + (decide (e < 0)).toNat) = signBytes sign ++ body ++ ascii!"e" ++ (if e < 0 then [asciic!"-"] else []))
    (hRend : render32 x = signBytes sign ++ (body ++ ascii!"e" ++ expBytes e)) :
    (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32Wp runCfg pl ctx tls x p ab blk
        [.int .w64 (p + BitVec.ofNat 64 (base + (decide (e < 0)).toNat)), .int .w64 (BitVec.ofNat 64 e.natAbs),
         .int .w64 (BitVec.ofInt 64 e), .int .w64 (BitVec.ofNat 64 base)] := by
  have hRyu : ryuBufferBytes = 24 := rfl
  have hOff : base + (decide (e < 0)).toNat < buf.length := by rw [hLen, hRyu]; cases decide (e < 0) <;> simp <;> omega
  have hClose : (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full (writeSlice buf (base + (decide (e < 0)).toNat) [BitVec.ofNat 8 (48 + e.natAbs)])) ⊢
      fmt32Wp runCfg pl ctx tls x p ab 98 [.int .w64 (BitVec.ofNat 64 (base + (decide (e < 0)).toNat + 1))] := by
    refine fmt32_exit_nat hBound (by rw [writeSlice_len (by simp; omega), hLen]) (by rw [← hLen]; omega) ?_
    simpa [hRend] using writeSlice_exp_take (by simp; omega) hPre (expBytes_of_lt10 heLo heHi)
  rcases hBlk with rfl | rfl
  · dsimp only [fmt32Wp, fmt32Arch]; prog_steps_block; norm_l2; rw [bv8_or48_eq (by omega), sci_ret_lt10 heLo heHi]; exact fmt32_rot_buf hClose
  · dsimp only [fmt32Wp, fmt32Arch]; prog_steps_block; prog_steps_block; norm_l2
    rw [bv8_or48_eq (by omega), BitVec.add_comm, show BitVec.ofInt 64 e >>> ((BitVec.ofNat 64 (63#8).toNat).toNat % 64) = BitVec.ofInt 64 e >>> (63#64 : BitVec 64) from rfl, sci_ret_lt10 heLo heHi]
    exact fmt32_rot_buf hClose

private theorem fmt32_sci_exp_ge10_pos {body : List (BitVec 8)} {base : Nat} {e : Int} {buf : List (BitVec 8)} {blk : BlockId}
    (hBlk : blk = 102 ∨ blk = 115) (hBound : (ab 0).toNat + 24 ≤ 2 ^ 64) (hLen : buf.length = ryuBufferBytes)
    (hBase : base ≤ 12) (hePos : 0 ≤ e) (heHi : e ≤ 46) (hGe10 : 10 ≤ e.natAbs)
    (hPre : buf.take base = signBytes sign ++ body ++ ascii!"e")
    (hRend : render32 x = signBytes sign ++ (body ++ ascii!"e" ++ expBytes e)) :
    (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32Wp runCfg pl ctx tls x p ab blk
        [.int .w64 (p + BitVec.ofNat 64 base), .int .w64 (BitVec.ofInt 64 e),
         .int .w64 (BitVec.ofInt 64 e), .int .w64 (BitVec.ofNat 64 base)] := by
  have h0 : decide (e < 0) = false := decide_eq_false (by omega)
  have hE : BitVec.ofInt 64 e = BitVec.ofNat 64 e.natAbs := by rw [bv64_ofInt_eq_ofNat hePos]; congr 1; omega
  have h := fmt32_sci_exp_ge10 (sign := sign) (x := x) (p := p) (ab := ab) (s1 := s1) (s2 := s2) (runCfg := runCfg) (pl := pl) (ctx := ctx) (tls := tls)
    hBlk hBound hLen hBase (by omega) heHi hGe10 (by simpa [h0, show ¬ (e < 0) by omega] using hPre) hRend
  rw [h0, Bool.toNat_false, Nat.add_zero] at h
  exact Eq.subst (motive := fun v => _ ⊢ fmt32Wp runCfg pl ctx tls x p ab blk [.int .w64 (p + BitVec.ofNat 64 base), .int .w64 v, .int .w64 (BitVec.ofInt 64 e), .int .w64 (BitVec.ofNat 64 base)]) hE.symm h

/-! ## Case 4b Tail (`B113`) and Digit Loop (`B104`–`B112`) -/

local macro "sci_exp_split" "(" kk:term "," hBound:term "," preE:term "," bufE:term "," hLenE:term "," hTakeE:term "," baseE:term "," hRendE:term "," blkSide:term ")" "{" addrTac:tacticSeq "}" "{" baseRw:tacticSeq "}" : tactic =>
  `(tactic| (
    have hRyu : ryuBufferBytes = 24 := rfl; have hLen0 := $hLenE; have hTake0 := $hTakeE
    split
    · rename_i hKkLe0
      have hNeg : $kk ≤ 0 := (bv64_kk_le0_iff (by omega) (by omega)).mp hKkLe0; have heNeg : $kk - 1 < 0 := by omega
      prog_steps
      refine wp_store_buf_u8 (bs := $bufE) (off := $baseE) (b := asciic!"-") (by simp only [envGet, Val.as64]; norm_l2; ($addrTac:tacticSeq))
        (by simp only [envGet]; norm_l2; rfl) (by rw [hLen0, hRyu]; omega) ?_
      dsimp only [fmt32Arch]; prog_steps; let bufN := writeSlice $bufE $baseE [asciic!"-"]
      have hLenN : bufN.length = ryuBufferBytes := by rw [writeSlice_len (by simp [hLen0, hRyu]; omega), hLen0]
      have hPreN : bufN.take ($baseE + (decide ($kk - 1 < 0)).toNat) = $preE ++ ascii!"e" ++ (if $kk - 1 < 0 then [asciic!"-"] else []) := by
        simp only [heNeg, decide_true, Bool.toNat_true, ↓reduceIte]; simpa [List.length_singleton, hTake0] using take_write $bufE [asciic!"-"] $baseE (by simp [hLen0, hRyu]; omega)
      have hSubEq : 1#64 - BitVec.ofInt 64 $kk = BitVec.ofNat 64 ($kk - 1).natAbs := by rw [bv64_one_sub_kk (by omega) hNeg, show (1 - $kk).toNat = ($kk - 1).natAbs by omega]
      split
      · rename_i hGt9; rw [hSubEq] at hGt9; have hGe10 := (bv64_ult9_iff (by omega)).mp hGt9
        rw [hSubEq]; ($baseRw:tacticSeq); exact fmt32_sci_exp_ge10 $blkSide $hBound hLenN (by omega) (by omega) (by omega) hGe10 hPreN $hRendE
      · rename_i hLe9; rw [hSubEq] at hLe9; have hLt10 : ($kk - 1).natAbs ≤ 9 := by have := mt (bv64_ult9_iff (by omega)).mpr hLe9; omega
        rw [hSubEq]; ($baseRw:tacticSeq); exact fmt32_sci_exp_lt10 $blkSide $hBound hLenN (by omega) (by omega) (by omega) hPreN $hRendE
    · rename_i hKkPos
      have hPos : 0 < $kk := by have := mt (bv64_kk_le0_iff (by omega) (by omega)).mpr hKkPos; omega
      have hExpNat : BitVec.ofInt 64 ($kk - 1) = BitVec.ofNat 64 ($kk - 1).natAbs := by rw [bv64_ofInt_eq_ofNat (by omega)]; congr 1; omega
      prog_steps; split
      · rename_i hLe9; exfalso; rw [hExpNat, bv64_ule_ofNat (by omega) (by decide)] at hLe9; omega
      · ($baseRw:tacticSeq); exact fmt32_sci_exp_ge10_pos $blkSide $hBound hLen0 (by omega) (by omega) (by omega) (by omega) hTake0 $hRendE))

set_option maxRecDepth 8192 in
private theorem fmt32_sci_4b_b113 {d : Nat} {k : Int} {buf : List (BitVec 8)}
    (hOut : Fmt32OutSpec x ab sign buf d k) (hDlGe2 : 2 ≤ decimalLength d)
    (hCase4 : (decimalLength d : Int) + k < -5 ∨ 13 < (decimalLength d : Int) + k)
    (hDigits : (buf.drop (sign.toNat + 1)).take (decimalLength d) = asc d) :
    let kk : Int := (decimalLength d : Int) + k
    (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32Wp runCfg pl ctx tls x p ab 113
        [.int .w64 (BitVec.ofInt 64 (kk - 1)), .int .w64 (BitVec.ofInt 64 kk),
         .int .w64 (BitVec.ofNat 64 (sign.toNat + decimalLength d)), .int .w64 p, .int .w64 (BitVec.ofNat 64 sign.toNat)] := by
  intro kk; have ⟨hBound, hLen, _, hd2, hkLo, hkHi, hSignBuf, hRend⟩ := hOut
  have hRyu : ryuBufferBytes = 24 := rfl; have hSignLe := sign_toNat_le1 sign; have hDlLe9 := dl_le9 hd2; have hAscLen := asc_length d
  cases hAsc : asc d with
  | nil => rw [hAsc] at hAscLen; simp at hAscLen; omega
  | cons a rest =>
    have hRestLen : rest.length + 1 = decimalLength d := by rw [hAsc, List.length_cons] at hAscLen; exact hAscLen
    have hRend4b : render32 x = signBytes sign ++ (a :: asciic!"." :: rest ++ ascii!"e" ++ expBytes (kk - 1)) := by
      rw [hRend]; exact layout_case4b sign d k a rest hAsc (fun hNil => by subst hNil; simp at hRestLen; omega) hCase4
    have hByteAt : buf[sign.toNat + 1]'(by rw [hLen, hRyu]; omega) = a := by
      have h0 : ((buf.drop (sign.toNat + 1)).take (decimalLength d))[0]'(by rw [hDigits, hAsc]; simp) = a := by simp [hDigits, hAsc]
      simpa [List.getElem_take, List.getElem_drop] using h0
    dsimp only [fmt32Wp, fmt32Arch]; prog_steps
    refine wp_load_buf_u8 (off := sign.toNat + 1) (by simp only [envGet, Val.as64]; norm_l2; rw [bv64_add_ofNat]) (by rw [hLen, hRyu]; omega) ?_
    rw [hByteAt]; prog_steps; let buf1 := writeSlice buf sign.toNat [a]; refine fmt32_rot_buf (bs := buf1) ?_
    have hLen1 : buf1.length = ryuBufferBytes := by rw [writeSlice_len (by simp [hLen, hRyu]; omega), hLen]
    refine wp_store_buf_u8 (bs := buf1) (off := sign.toNat + 1) (b := asciic!".")
      (by simp only [envGet, Val.as64]; norm_l2; rw [bv64_add_ofNat]) (by simp only [envGet]; norm_l2; rfl) (by rw [hLen1, hRyu]; omega) ?_
    prog_steps; let buf2 := writeSlice buf1 (sign.toNat + 1) [asciic!"."]
    have hLen2 : buf2.length = ryuBufferBytes := by rw [writeSlice_len (by simp [hLen1, hRyu]; omega), hLen1]
    refine wp_store_buf_u8 (bs := buf2) (off := sign.toNat + decimalLength d + 1) (b := asciic!"e")
      (by simp only [envGet, Val.as64]; norm_l2; rw [bv64_add_ofNat]) (by simp only [envGet]; norm_l2; rfl) (by rw [hLen2, hRyu]; omega) ?_
    prog_steps; let buf3 := writeSlice buf2 (sign.toNat + decimalLength d + 1) [asciic!"e"]
    have hLen3 : buf3.length = ryuBufferBytes := by rw [writeSlice_len (by simp [hLen2, hRyu]; omega), hLen2]
    let base := sign.toNat + (rest.length + 1) + 2
    have hBuf3Take : buf3.take base = signBytes sign ++ (a :: asciic!"." :: rest) ++ ascii!"e" := by
      have hRestEq : (buf.drop (sign.toNat + 2)).take rest.length = rest := by
        have hTail := congrArg (List.drop 1) (show (buf.drop (sign.toNat + 1)).take (rest.length + 1) = a :: rest by rw [hRestLen, hDigits, hAsc])
        simp only [List.drop_succ_cons, List.drop_zero, List.drop_take, List.drop_drop] at hTail; simpa [Nat.add_assoc] using hTail
      have hEq1 : buf2.take (sign.toNat + decimalLength d + 1) = signBytes sign ++ (a :: asciic!"." :: rest) := by
        rw [show buf2 = writeSlice buf sign.toNat [a, asciic!"."] from write_append' buf [a] [asciic!"."] sign.toNat (by simp [hLen, hRyu]; omega), ← hRestLen]
        simp only [writeSlice]
        have hPre2 : (buf.take sign.toNat ++ [a, asciic!"."]).length = sign.toNat + 2 := by simp [Nat.min_eq_left (by rw [hLen, hRyu]; omega : sign.toNat ≤ buf.length)]
        rw [List.take_append, List.take_of_length_le (by omega), hPre2]; simp only [List.length_cons, List.length_nil]
        rw [show sign.toNat + (rest.length + 1) + 1 - (sign.toNat + 2) = rest.length by omega, hSignBuf, hRestEq]; simp [List.append_assoc]
      have hT3 := take_write buf2 [asciic!"e"] (sign.toNat + decimalLength d + 1) (by simp [hLen2, hRyu]; omega)
      simp only [List.length_singleton] at hT3; rw [show base = sign.toNat + decimalLength d + 1 + 1 by omega, hT3, hEq1]
    have hBaseEq : BitVec.ofNat 64 (sign.toNat + decimalLength d) + 2#64 = BitVec.ofNat 64 base := by rw [← BitVec.ofNat_add]; congr 1; omega
    sci_exp_split (kk, hBound, signBytes sign ++ (a :: asciic!"." :: rest), buf3, hLen3, hBuf3Take, base, hRend4b, Or.inr rfl)
      { rw [bv64_add_ofNat, ← hRestLen] }
      { rw [hBaseEq, bv64_add_ofNat]; try rw [show sign.toNat + decimalLength d + 3 = base + (decide (kk - 1 < 0)).toNat by simp [base, show kk - 1 < 0 by omega]; omega]
        try rw [show sign.toNat + decimalLength d + 2 = base by simp [base]; omega] }

set_option maxRecDepth 8192 in
private theorem fmt32_sci_4b_b109 {d v : Nat} {k : Int} {buf suf : List (BitVec 8)}
    (hOut : Fmt32OutSpec x ab sign buf d k) (hDlGe2 : 2 ≤ decimalLength d)
    (hv : v < 100) (hSplit : asc d = asc v ++ suf)
    (hCase4 : (decimalLength d : Int) + k < -5 ∨ 13 < (decimalLength d : Int) + k)
    (hSuf : (buf.drop (sign.toNat + 1 + decimalLength v)).take suf.length = suf) :
    let kk : Int := (decimalLength d : Int) + k
    (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32Wp runCfg pl ctx tls x p ab 109
        [.int .w64 (p + BitVec.ofNat 64 (sign.toNat + 1 + decimalLength v)), .int .w64 (BitVec.ofNat 64 v),
         .int .w64 (BitVec.ofInt 64 (kk - 1)), .int .w64 (BitVec.ofInt 64 kk),
         .int .w64 (BitVec.ofNat 64 (sign.toNat + decimalLength d)), .int .w64 p, .int .w64 (BitVec.ofNat 64 sign.toNat)] := by
  intro kk
  have hRyu : ryuBufferBytes = 24 := rfl; have hLen := hOut.hLen; have hSignLe := sign_toNat_le1 sign; have hDlEq := dl_split_eq hSplit; have hDlLe9 := dl_le9 hOut.hd2
  dsimp only [fmt32Wp, fmt32Arch]; prog_steps; norm_l2; split
  · rename_i hLe9; have hv10 := (bv32_ule_9 hv).mp hLe9; have hDlV := dl_lt10 hv10; prog_steps
    refine wp_store_buf_u8 (off := sign.toNat + 1) (b := BitVec.ofNat 8 (48 + v))
      (by simp only [envGet, Val.as64]; norm_l2; rw [hDlV, bv64_add_neg1 (by omega)]; rfl)
      (by simp only [envGet]; norm_l2; rw [bv8_or48_eq hv10]; rfl) (by rw [hLen, hRyu]; omega) ?_
    prog_finish_block
    refine fmt32_sci_4b_b113 (hOut.withBuf (by rw [writeSlice_len (by simp [hLen, hRyu]; omega), hLen])
      (by rw [writeSlice_take_before (by omega) (by rw [hLen, hRyu]; omega), hOut.hSignBuf])) hDlGe2 hCase4 ?_
    rw [hSplit, asc_lt10 hv10, hDlEq, hDlV, show 1 + suf.length = ([BitVec.ofNat 8 (48 + v)] ++ suf).length by simp; omega]
    exact writeSlice_drop_take_prepend (by simp [hLen, hRyu]; omega) (by simpa [hDlV, Nat.add_assoc] using hSuf)
  · rename_i hGt9; have hvGe10 : 10 ≤ v := by have := mt (bv32_ule_9 hv).mpr hGt9; omega
    have hDlV := dl_2 hvGe10 hv; prog_steps
    refine wp_load_digitTable (i := v) hv (by simp only [envGet, Val.as64, fmt32_symAddr_3]; norm_l2; rw [bv64_zext32_ofNat (by omega), bv64_add_self_ofNat, BitVec.add_comm]) ?_
    prog_steps
    refine wp_store_pair (off := sign.toNat + 1) (i := v) (by simp only [envGet, Val.as64]; norm_l2; rw [hDlV, bv64_add_neg2 (by omega)]; rfl)
      (by simp only [envGet]; norm_l2; exact encodeLE_w16_pair v) (by rw [hLen, hRyu]; omega) ?_
    prog_finish_block
    refine fmt32_sci_4b_b113 (hOut.withBuf (by rw [writeSlice_len (by simp [pr, hLen, hRyu]; omega), hLen])
      (by rw [writeSlice_take_before (by omega) (by rw [hLen, hRyu]; omega), hOut.hSignBuf])) hDlGe2 hCase4 ?_
    rw [hSplit, asc_2 hvGe10 hv, hDlEq, hDlV, show 2 + suf.length = (pr v ++ suf).length by simp [pr]; omega]
    exact writeSlice_drop_take_prepend (by simp [hLen, hRyu, pr]; omega) (by simpa [pr, hDlV, Nat.add_assoc] using hSuf)

set_option maxRecDepth 8192 in
private theorem fmt32_sci_4b_b107 {d v : Nat} {k : Int} {buf suf : List (BitVec 8)}
    (hOut : Fmt32OutSpec x ab sign buf d k) (hDlGe2 : 2 ≤ decimalLength d)
    (hv : v < 10000) (hSplit : asc d = asc v ++ suf)
    (hCase4 : (decimalLength d : Int) + k < -5 ∨ 13 < (decimalLength d : Int) + k)
    (hSuf : (buf.drop (sign.toNat + 1 + decimalLength v)).take suf.length = suf) :
    let kk : Int := (decimalLength d : Int) + k
    (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32Wp runCfg pl ctx tls x p ab 107
        [.int .w64 (p + BitVec.ofNat 64 (sign.toNat + 1 + decimalLength v)), .int .w64 (BitVec.ofNat 64 v),
         .int .w64 (BitVec.ofInt 64 (kk - 1)), .int .w64 (BitVec.ofInt 64 kk),
         .int .w64 (BitVec.ofNat 64 (sign.toNat + decimalLength d)), .int .w64 p, .int .w64 (BitVec.ofNat 64 sign.toNat)] := by
  intro kk
  have hRyu : ryuBufferBytes = 24 := rfl; have hLen := hOut.hLen; have hSignLe := sign_toNat_le1 sign; have hDlEq := dl_split_eq hSplit; have hDlLe9 := dl_le9 hOut.hd2
  dsimp only [fmt32Wp, fmt32Arch]; prog_steps; norm_l2; split
  · rename_i hLe99; exact fmt32_sci_4b_b109 hOut hDlGe2 ((bv32_ule_99 hv).mp hLe99) hSplit hCase4 hSuf
  · rename_i hGt99; have hvGe100 : 100 ≤ v := by have := mt (bv32_ule_99 hv).mpr hGt99; omega
    have hDlStep := dl_ge100 hvGe100; prog_steps
    refine wp_load_digitTable (i := v % 100) (Nat.mod_lt v (by decide))
      (by simp only [envGet, Val.as64, fmt32_symAddr_3]; norm_l2
          rw [bv32_div100_small hv, bv32_mod100_small hv, bv64_zext16_ofNat_2x (Nat.mod_lt v (by decide)), BitVec.add_comm]) ?_
    prog_steps
    refine wp_store_pair (off := sign.toNat + 1 + decimalLength (v / 100)) (i := v % 100)
      (by simp only [envGet, Val.as64]; norm_l2; rw [bv64_add_neg2 (by omega), show sign.toNat + 1 + decimalLength v - 2 = sign.toNat + 1 + decimalLength (v / 100) by omega])
      (by simp only [envGet]; norm_l2; exact encodeLE_w16_pair (v % 100)) (by rw [hLen, hRyu]; omega) ?_
    prog_finish_block; norm_l2
    rw [bv64_add_neg2 (by omega), show sign.toNat + 1 + decimalLength v - 2 = sign.toNat + 1 + decimalLength (v / 100) by omega, bv32_div100_small hv, bv64_zext_ofNat32 (by omega)]
    have ⟨hL', hS', hSf', hSp'⟩ := writeSlice_step_2d (base := sign.toNat) (off := 1 + decimalLength (v / 100))
      (by rw [hLen, hRyu]) (by omega) hOut.hSignBuf (by simpa [hDlStep, Nat.add_assoc] using hSuf) hvGe100 hSplit
    exact fmt32_sci_4b_b109 (hOut.withBuf (by simpa [hRyu, Nat.add_assoc] using hL') (by simpa [Nat.add_assoc] using hS')) hDlGe2 (by omega) hSp' hCase4 (by simpa [Nat.add_assoc] using hSf')

set_option maxRecDepth 16384 in
private theorem fmt32_sci_4b_b106 {d : Nat} {k : Int} (hBound : (ab 0).toNat + 24 ≤ 2 ^ 64)
    (hd1 : 1 ≤ d) (hd2 : d < 10 ^ 9) (hDlGe2 : 2 ≤ decimalLength d) (hkLo : -45 ≤ k) (hkHi : k ≤ 38)
    (hCase4 : (decimalLength d : Int) + k < -5 ∨ 13 < (decimalLength d : Int) + k) (hRend : render32 x = ryuLayout32 sign d k) :
    ∀ (fuel v : Nat) (buf suf : List (BitVec 8)), v < 10 ^ 9 → 10000 ≤ v → v < 10000 ^ (fuel + 1) →
      buf.length = ryuBufferBytes → asc d = asc v ++ suf → buf.take sign.toNat = signBytes sign →
      (buf.drop (sign.toNat + 1 + decimalLength v)).take suf.length = suf →
      let kk : Int := (decimalLength d : Int) + k
      (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
        fmt32Wp runCfg pl ctx tls x p ab 106
          [.int .w64 (p + BitVec.ofNat 64 (sign.toNat + 1 + decimalLength v)), .int .w64 (BitVec.ofNat 64 v),
           .int .w64 (BitVec.ofInt 64 (kk - 1)), .int .w64 (BitVec.ofInt 64 kk),
           .int .w64 (BitVec.ofNat 64 (sign.toNat + decimalLength d)), .int .w64 p, .int .w64 0xd1b71759#64, .int .w64 (BitVec.ofNat 64 sign.toNat)] := by
  intro fuel; induction fuel with
  | zero => intro v _ _ _ h10k hLt _ _ _ _; exfalso; omega
  | succ fuel' ih =>
    intro v buf suf hv9 hv10k hvFuel hLen hSplit hSignBuf hSuf kk
    have hRyu : ryuBufferBytes = 24 := rfl; have hSignLe := sign_toNat_le1 sign; have hDlEq := dl_split_eq hSplit
    have hDlLe9 := dl_le9 hd2; have hDlStep := dl_ge1e4 hv10k; let r := v % 10000; have hrLt : r < 10000 := Nat.mod_lt v (by decide)
    dsimp only [fmt32Wp, fmt32Arch]; prog_steps
    refine wp_load_digitTable (i := r % 100) (Nat.mod_lt r (by decide))
      (by simp only [envGet, Val.as64, fmt32_symAddr_3]; norm_l2
          rw [bv64_div1e4 hv9, bv32_mod1e4 hv9, bv64_div100_rem hrLt, bv32_rem100 hrLt, bv64_zext_ofNat_2x (Nat.mod_lt r (by decide)), BitVec.add_comm]) ?_
    prog_steps
    refine wp_store_pair (off := sign.toNat + 1 + decimalLength (v / 10000) + 2) (i := r % 100)
      (by simp only [envGet, Val.as64]; norm_l2; rw [bv64_add_neg2 (by omega), show sign.toNat + 1 + decimalLength v - 2 = sign.toNat + 1 + decimalLength (v / 10000) + 2 by omega])
      (by simp only [envGet]; norm_l2; exact encodeLE_w16_pair (r % 100)) (by rw [hLen, hRyu]; omega) ?_
    prog_steps
    let buf1 := writeSlice buf (sign.toNat + 1 + decimalLength (v / 10000) + 2) (pr (r % 100))
    have hLen1 : buf1.length = ryuBufferBytes := by rw [writeSlice_len (by simp [hLen, hRyu, pr]; omega), hLen]
    refine wp_load_digitTable (i := r / 100) (by omega)
      (by simp only [envGet, Val.as64, fmt32_symAddr_3]; norm_l2
          rw [bv64_div1e4 hv9, bv32_mod1e4 hv9, bv64_div100_rem hrLt, bv64_add_self_ofNat, BitVec.add_comm]) ?_
    prog_steps
    refine wp_store_pair (off := sign.toNat + 1 + decimalLength (v / 10000)) (i := r / 100)
      (by simp only [envGet, Val.as64]; norm_l2; rw [bv64_add_neg4 (by omega), show sign.toNat + 1 + decimalLength v - 4 = sign.toNat + 1 + decimalLength (v / 10000) by omega])
      (by simp only [envGet]; norm_l2; exact encodeLE_w16_pair (r / 100)) (by rw [hLen1, hRyu]; omega) ?_
    prog_steps; norm_l2
    have ⟨hL2, hS2, hSf2, hSp2⟩ := writeSlice_step_4d (base := sign.toNat) (off := 1 + decimalLength (v / 10000))
      (by rw [hLen, hRyu]) (by omega) hSignBuf (by simpa [hDlStep, Nat.add_assoc] using hSuf) hv10k hSplit
    rw [bv64_div1e4 hv9, bv64_add_neg4 (by omega), show sign.toNat + 1 + decimalLength v - 4 = sign.toNat + 1 + decimalLength (v / 10000) by omega]
    split
    · rename_i hGt; have : 100000000 ≤ v := (bv32_ugt_1e8m1 hv9).mp hGt
      exact ih (v / 10000) _ (pr (r / 100) ++ pr (r % 100) ++ suf) (by omega) (by omega) (pow10k_div_lt hvFuel)
        (by simpa [r, buf1, hRyu, Nat.add_assoc] using hL2) hSp2 (by simpa [r, buf1, Nat.add_assoc] using hS2) (by simpa [r, buf1, Nat.add_assoc] using hSf2)
    · rename_i hLe; have : v < 100000000 := by have := mt (bv32_ugt_1e8m1 hv9).mpr hLe; omega
      exact fmt32_sci_4b_b107 ⟨hBound, by simpa [r, buf1, hRyu, Nat.add_assoc] using hL2, hd1, hd2, hkLo, hkHi,
        by simpa [r, buf1, Nat.add_assoc] using hS2, hRend⟩ hDlGe2 (by omega) hSp2 hCase4 (by simpa [r, buf1, Nat.add_assoc] using hSf2)

set_option maxRecDepth 8192 in
/-- Case 4 (`kk < -5 ∨ 13 < kk`) scientific-notation formatter starting at `B99`. -/
theorem fmt32_pretty_sci_b99 {d : Nat} {k : Int} {buf : List (BitVec 8)}
    (hOut : Fmt32OutSpec x ab sign buf d k) (hCase4 : (decimalLength d : Int) + k < -5 ∨ 13 < (decimalLength d : Int) + k) :
    let kk : Int := (decimalLength d : Int) + k
    (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32Wp runCfg pl ctx tls x p ab 99
        [.int .w64 (BitVec.ofNat 64 d), .int .w64 (BitVec.ofInt 64 (kk - 1)), .int .w64 (BitVec.ofInt 64 kk),
         .int .w64 (BitVec.ofNat 64 (decimalLength d)), .int .w64 p, .int .w64 (BitVec.ofNat 64 sign.toNat)] := by
  intro kk
  have ⟨hBound, hLen, hd1, hd2, hkLo, hkHi, hSignBuf, hRend⟩ := hOut
  have hRyu : ryuBufferBytes = 24 := rfl; have hSignLe := sign_toNat_le1 sign; have hDlPos := dl_pos d; have hDlLe9 := dl_le9 hd2
  dsimp only [fmt32Wp, fmt32Arch]; prog_steps; norm_l2; split
  · rename_i hNe1
    have hDlGe2 : 2 ≤ decimalLength d := by have : decimalLength d ≠ 1 := fun h1 => by rw [h1] at hNe1; revert hNe1; decide
                                            omega
    prog_steps; norm_l2
    rw [show p + (BitVec.ofNat 64 (decimalLength d) + BitVec.ofNat 64 sign.toNat) + 1#64 = p + BitVec.ofNat 64 (sign.toNat + 1 + decimalLength d) by
        rw [← BitVec.ofNat_add, bv64_add_ofNat]; congr 1; congr 1; omega,
      show BitVec.ofNat 64 (decimalLength d) + BitVec.ofNat 64 sign.toNat = BitVec.ofNat 64 (sign.toNat + decimalLength d) by rw [← BitVec.ofNat_add]; congr 1; omega]
    split
    · rename_i hLt10k; exact fmt32_sci_4b_b107 (suf := []) hOut hDlGe2 ((bv32_ult_10k hd2).mp hLt10k) (by simp) hCase4 (by simp)
    · rename_i hGe10k; have hdGe10k : 10000 ≤ d := by have := mt (bv32_ult_10k hd2).mpr hGe10k; omega
      prog_steps_block; exact fmt32_sci_4b_b106 hBound hd1 hd2 hDlGe2 hkLo hkHi hCase4 hRend 2 d buf [] hd2 hdGe10k (by omega) hLen (by simp) hSignBuf (by simp)
  · rename_i hEq1
    have hDl1 : decimalLength d = 1 := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hEq1; have hNat := congrArg BitVec.toNat hEq1
      simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : decimalLength d < 2 ^ 64), Nat.mod_eq_of_lt (by omega : decimalLength d < 2 ^ 32)] at hNat; exact hNat
    have hdLt10 : d < 10 := by have := (dl_bounds d hd1).2; rwa [hDl1] at this
    have hRend4a : render32 x = signBytes sign ++ (asc d ++ ascii!"e" ++ expBytes (kk - 1)) := by rw [hRend, show kk - 1 = k by omega]; exact layout_case4a sign d k hDl1 hCase4
    prog_steps; norm_l2; rw [bv8_add48_eq hdLt10]
    let buf1 := writeSlice buf sign.toNat [BitVec.ofNat 8 (48 + d)]
    refine fmt32_rot_buf (bs := buf1) ?_
    have hLen1 : buf1.length = ryuBufferBytes := by rw [writeSlice_len (by simp [hLen, hRyu]; omega), hLen]
    refine wp_store_buf_u8 (bs := buf1) (off := sign.toNat + 1) (b := asciic!"e")
      (by simp only [envGet, Val.as64]; norm_l2; rw [bv64_add_ofNat]) (by simp only [envGet]; norm_l2; rfl) (by rw [hLen1, hRyu]; omega) ?_
    prog_steps
    let buf2 := writeSlice buf1 (sign.toNat + 1) [asciic!"e"]
    have hLen2 : buf2.length = ryuBufferBytes := by rw [writeSlice_len (by simp [hLen1, hRyu]; omega), hLen1]
    have hBuf2Take : buf2.take (sign.toNat + 2) = signBytes sign ++ asc d ++ ascii!"e" := by
      have hW := write_append' buf [BitVec.ofNat 8 (48 + d)] [asciic!"e"] sign.toNat (by simp [hLen, hRyu]; omega)
      have hT := take_write buf ([BitVec.ofNat 8 (48 + d)] ++ [asciic!"e"]) sign.toNat (by simp [hLen, hRyu]; omega)
      simp only [List.length_append, List.length_singleton] at hW hT
      change (writeSlice (writeSlice buf sign.toNat [BitVec.ofNat 8 (48 + d)]) (sign.toNat + 1) [asciic!"e"]).take (sign.toNat + 2) = _
      rw [hW, hT, hSignBuf, asc_lt10 hdLt10]; simp [List.append_assoc]
    sci_exp_split (kk, hBound, signBytes sign ++ asc d, buf2, hLen2, hBuf2Take, sign.toNat + 2, hRend4a, Or.inl rfl)
      { rw [bv64_add_ofNat] }
      { rw [bv64_or2_sign, bv64_add_ofNat]; try rw [show sign.toNat + 3 = sign.toNat + 2 + (decide (kk - 1 < 0)).toNat by simp [show kk - 1 < 0 by omega]] }

end
end

end CaseStudies.Ryu.X86.Format32
