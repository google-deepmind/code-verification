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
# `format32` Plain-Decimal Cases 1 & 2 (`CaseStudies.Ryu.Proofs.X86.Format32.PrettyCase12`)

Proves Case 1 (`0 ≤ k ∧ kk ≤ 13`, blocks `B60`–`B67`, `B92`–`B95`) and Case 2
(`k < 0 ∧ 0 < kk ≤ 13`, blocks `B69`–`B75`, `B96`–`B97`, including the `memmove` call)
of `ryu::pretty::format32`.
-/

set_option autoImplicit false

namespace CaseStudies.Ryu.X86.Format32

open AtomSep.Pure (writeSlice readSlice)
open _root_.X86.ObjLink (LinkPlacement)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4
open CaseStudies.Ryu.Generated.RyuX86Format32Certs
open CaseStudies.Ryu.Format32Pretty
open CaseStudies.Ryu.X86
open scoped X86.SepNotation

local macro "norm_l2" : tactic =>
  `(tactic| simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, L2.cmpPredInvert,
    evalCmpPred, W.bits, Bool.false_eq_true, ↓reduceIte,
    lshr64_45, lshr64_37, lshr32_2, lshr32_17,
    List.length_nil, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, ↓reduceDIte])

local macro "prog_finish_block" : tactic =>
  `(tactic| ((repeat (first | prog_pure_n 200 | prog_load | prog_store)); prog_term))

local macro "step_pair_2d" "(" sign:term "," base0:term "," pad:term "," d:term "," v:term "," buf:term "," hOut:term "," hv:term "," hSplit:term "," hSuf:term "," fLt:term "," fGe:term ")" : tactic =>
  `(tactic| (
    have hRyu : ryuBufferBytes = 24 := rfl; have hLen := ($hOut).hLen
    have hSignLe := sign_toNat_le1 $sign; have hDlLe9 := dl_le9 ($hOut).hd2; have hDlEq := dl_split_eq $hSplit
    dsimp only [fmt32Wp, fmt32Arch]; prog_steps; norm_l2; split
    · rename_i hLe99; exact $fLt ((bv32_ule_99 $hv).mp hLe99)
    · rename_i hGt99
      have hvGe100 : 100 ≤ $v := by have := mt (bv32_ule_99 $hv).mpr hGt99; omega
      have hDlStep := dl_ge100 hvGe100; prog_steps
      refine wp_load_digitTable (i := $v % 100) (Nat.mod_lt $v (by decide))
        (by simp only [envGet, Val.as64, fmt32_symAddr_3]; norm_l2; rw [bv32_div100_small $hv, bv32_mod100_small $hv, bv64_zext16_ofNat_2x (Nat.mod_lt $v (by decide)), BitVec.add_comm]) ?_
      prog_steps
      refine wp_store_pair (bs := $buf) (off := $base0 + decimalLength ($v / 100)) (i := $v % 100)
        (by simp only [envGet, Val.as64]; norm_l2; rw [bv64_add_neg2 (by omega), show $base0 + decimalLength $v - 2 = $base0 + decimalLength ($v / 100) by omega])
        (by simp only [envGet]; norm_l2; exact encodeLE_w16_pair ($v % 100)) (by rw [hLen, hRyu]; omega) ?_
      dsimp only [fmt32Arch]; prog_finish_block; norm_l2
      rw [bv64_add_neg2 (by omega), show $base0 + decimalLength $v - 2 = $base0 + decimalLength ($v / 100) by omega, bv32_div100_small $hv, bv64_zext_ofNat32 (by omega)]
      have ⟨hL', hS', hSf', hSp'⟩ := writeSlice_step_2d (base := ($sign).toNat) (off := $pad + decimalLength ($v / 100)) (d := $d) (v := $v)
        (by rw [hLen, hRyu]) (by omega) ($hOut).hSignBuf (by simpa [hDlStep, Nat.add_assoc] using $hSuf) hvGe100 $hSplit
      exact $fGe (by simpa [hRyu, Nat.add_assoc] using hL') (by simpa [Nat.add_assoc] using hS') (by omega) hSp' (by simpa [Nat.add_assoc] using hSf')))

local macro "step_4d_loop" "(" sign:term "," base0:term "," pad:term "," d:term "," hd2:term "," v:term "," buf:term "," suf:term "," hv9:term "," hv10k:term "," hvFuel:term "," hLen:term "," hSplit:term "," hSignBuf:term "," hSuf:term "," ih:term "," fExit:term ")" : tactic =>
  `(tactic| (
    have hRyu : ryuBufferBytes = 24 := rfl; have hLen0 := $hLen; have hSignLe := sign_toNat_le1 $sign; have hDlEq := dl_split_eq $hSplit
    have hDlLe9 := dl_le9 $hd2; have hDlStep := dl_ge1e4 $hv10k; let r := $v % 10000; have hrLt : r < 10000 := Nat.mod_lt $v (by decide)
    dsimp only [fmt32Wp, fmt32Arch]; prog_steps
    refine wp_load_digitTable (i := r % 100) (Nat.mod_lt r (by decide))
      (by simp only [envGet, Val.as64, fmt32_symAddr_3]; norm_l2
          rw [bv64_div1e4 $hv9, bv32_mod1e4 $hv9, bv64_div100_rem hrLt, bv32_rem100 hrLt, bv64_zext_ofNat_2x (Nat.mod_lt r (by decide)), BitVec.add_comm]) ?_
    prog_steps
    refine wp_store_pair (bs := $buf) (off := $base0 + decimalLength ($v / 10000) + 2) (i := r % 100)
      (by simp only [envGet, Val.as64]; norm_l2; rw [bv64_add_neg2 (by omega), show $base0 + decimalLength $v - 2 = $base0 + decimalLength ($v / 10000) + 2 by omega])
      (by simp only [envGet]; norm_l2; exact encodeLE_w16_pair (r % 100)) (by rw [hLen0, hRyu]; omega) ?_
    prog_steps
    let buf1 := writeSlice $buf ($base0 + decimalLength ($v / 10000) + 2) (pr (r % 100))
    have hLen1 : buf1.length = ryuBufferBytes := by rw [writeSlice_len (by simp [hLen0, hRyu, pr]; omega), hLen0]
    refine wp_load_digitTable (i := r / 100) (by omega)
      (by simp only [envGet, Val.as64, fmt32_symAddr_3]; norm_l2
          rw [bv64_div1e4 $hv9, bv32_mod1e4 $hv9, bv64_div100_rem hrLt, bv64_add_self_ofNat, BitVec.add_comm]) ?_
    prog_steps
    refine wp_store_pair (bs := buf1) (off := $base0 + decimalLength ($v / 10000)) (i := r / 100)
      (by simp only [envGet, Val.as64]; norm_l2; rw [bv64_add_neg4 (by omega), show $base0 + decimalLength $v - 4 = $base0 + decimalLength ($v / 10000) by omega])
      (by simp only [envGet]; norm_l2; exact encodeLE_w16_pair (r / 100)) (by rw [hLen1, hRyu]; omega) ?_
    dsimp only [fmt32Arch]; prog_steps; norm_l2
    rw [bv64_div1e4 $hv9, bv64_add_neg4 (by omega), show $base0 + decimalLength $v - 4 = $base0 + decimalLength ($v / 10000) by omega]
    have ⟨hL2, hS2, hSf2, hSp2⟩ := writeSlice_step_4d (base := ($sign).toNat) (off := $pad + decimalLength ($v / 10000)) (d := $d) (v := $v)
      (by rw [hLen0, hRyu]) (by omega) $hSignBuf (by simpa [hDlStep, Nat.add_assoc] using $hSuf) $hv10k $hSplit
    split
    · rename_i hGt; have : 100000000 ≤ $v := (bv32_ugt_1e8m1 $hv9).mp hGt
      exact $ih ($v / 10000) _ (pr (r / 100) ++ pr (r % 100) ++ $suf) (by omega) (by omega) (pow10k_div_lt $hvFuel)
        (by simpa [r, buf1, hRyu, Nat.add_assoc] using hL2) hSp2 (by simpa [r, buf1, Nat.add_assoc] using hS2) (by simpa [r, buf1, Nat.add_assoc] using hSf2)
    · rename_i hLe; have : $v < 100000000 := by have := mt (bv32_ugt_1e8m1 $hv9).mpr hLe; omega
      exact $fExit (by simpa [r, buf1, hRyu, Nat.add_assoc] using hL2) (by simpa [r, buf1, Nat.add_assoc] using hS2) (by omega) hSp2 (by simpa [r, buf1, Nat.add_assoc] using hSf2)))

private theorem bv32_trunc_ofInt_eq_zero {k : Int} (hk0 : 0 ≤ k) (hkHi : k ≤ 38) : (BitVec.truncate 32 (BitVec.ofInt 64 k) &&& BitVec.truncate 32 (BitVec.ofInt 64 k) == 0#32) = true ↔ k = 0 := by
  rw [BitVec.and_self, beq_iff_eq, bv64_ofInt_eq_ofNat hk0]
  exact ⟨fun h => by have hN := congrArg BitVec.toNat h; simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k.toNat < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k.toNat < 2 ^ 32)] at hN; omega, fun h => by subst h; decide⟩
private theorem bv32_trunc_ofInt_ne_zero {k : Int} (hk0 : 0 ≤ k) (hkHi : k ≤ 38) :
    evalCmpPred (L2.cmpPredInvert .eq) W.w32 (BitVec.truncate 32 (BitVec.ofInt 64 k) &&& BitVec.truncate 32 (BitVec.ofInt 64 k)) 0#32 = true ↔ k ≠ 0 := by
  simp only [L2.cmpPredInvert, evalCmpPred, W.bits, bne_iff_ne, ne_eq]; rw [← beq_iff_eq]
  exact ⟨fun h h0 => h ((bv32_trunc_ofInt_eq_zero hk0 hkHi).mpr h0), fun hne heq => hne ((bv32_trunc_ofInt_eq_zero hk0 hkHi).mp heq)⟩
private theorem bv64_slt_ofNat {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) : (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b) = true ↔ a < b := by
  simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), show 2 * a < 2 ^ 64 by omega, show 2 * b < 2 ^ 64 by omega, ↓reduceIte, decide_eq_true_eq]; omega
private theorem encodeLE_w16_dot0 : Val.encodeLE .w16 (.int .w16 0x302e#16) = ascii!".0" := by decide

public section

section
variable {runCfg : X86.RunCfg} {tls : Option (BitVec 64)} {pl : LinkPlacement}
  {ctx : X86.SepProp} [X86.SepPersistent ctx] {x : BitVec 32} {p : BitVec 64}
  {ab : AllocaId → BitVec 64} {s1 s2 : BitVec 64} {sign : Bool}

/-! ## Case 1: Integer + Trailing Zeros + `".0"` (`B60`–`B67`, `B92`–`B95`) -/

private theorem fmt32_c1_b95 {d : Nat} {k : Int} {buf : List (BitVec 8)}
    (hBound : (ab 0).toNat + 24 ≤ 2 ^ 64) (hLen : buf.length = ryuBufferBytes) (hk0 : 0 ≤ k) (hkk : (decimalLength d : Int) + k ≤ 13)
    (hPre : buf.take (sign.toNat + (decimalLength d + k.toNat)) = signBytes sign ++ asc d ++ List.replicate k.toNat (asciic!"0")) (hRend : render32 x = ryuLayout32 sign d k) :
    (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32Wp runCfg pl ctx tls x p ab 95 [.int .w64 (BitVec.ofNat 64 (decimalLength d + k.toNat)), .int .w64 p, .int .w64 (BitVec.ofNat 64 sign.toNat)] := by
  have hRyu : ryuBufferBytes = 24 := rfl; have hSignLe := sign_toNat_le1 sign; let kkN := decimalLength d + k.toNat
  dsimp only [fmt32Wp, fmt32Arch]; prog_steps
  refine wp_store_buf_u16 (off := sign.toNat + kkN) (b0 := asciic!".") (b1 := asciic!"0")
    (by simp only [envGet, Val.as64]; norm_l2; rw [← BitVec.ofNat_add]; congr 1; congr 1; dsimp only [kkN]; omega)
    (by simp only [envGet]; norm_l2; exact encodeLE_w16_dot0) (by rw [hLen, hRyu]; dsimp only [kkN]; omega) ?_
  dsimp only [fmt32Arch]; prog_finish_block
  rw [show BitVec.ofNat 64 sign.toNat + BitVec.ofNat 64 kkN + 2#64 = BitVec.ofNat 64 (sign.toNat + kkN + 2) by rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]]
  refine fmt32_exit_nat hBound (by rw [writeSlice_len (by simp [hLen, hRyu]; dsimp only [kkN]; omega), hLen]) (by rw [hRyu]; dsimp only [kkN]; omega) ?_
  have hT := take_write buf (ascii!".0") (sign.toNat + kkN) (by simp [hLen, hRyu]; dsimp only [kkN]; omega)
  simp only [List.length_cons, List.length_nil] at hT; rw [hT, hPre, hRend, layout_case1 sign d k hk0 hkk]; simp [List.append_assoc]

private theorem fmt32_c1_b94 {d : Nat} {k : Int} (hBound : (ab 0).toNat + 24 ≤ 2 ^ 64)
    (hk0 : 0 ≤ k) (hkk : (decimalLength d : Int) + k ≤ 13) (hRend : render32 x = ryuLayout32 sign d k) :
    ∀ (rem cur : Nat) (buf : List (BitVec 8)), decimalLength d ≤ cur → cur + rem = decimalLength d + k.toNat → 1 ≤ rem →
      buf.length = ryuBufferBytes → buf.take (sign.toNat + cur) = signBytes sign ++ asc d ++ List.replicate (cur - decimalLength d) (asciic!"0") →
      (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
        fmt32Wp runCfg pl ctx tls x p ab 94 [.int .w64 (p + BitVec.ofNat 64 sign.toNat), .int .w64 (BitVec.ofNat 64 (decimalLength d + k.toNat)),
          .int .w64 (BitVec.ofNat 64 cur), .int .w64 p, .int .w64 (BitVec.ofNat 64 sign.toNat)] := by
  have hRyu : ryuBufferBytes = 24 := rfl; have hSignLe := sign_toNat_le1 sign; intro rem; induction rem with
  | zero => intro _ _ _ _ h1 _ _; omega
  | succ rem' ih =>
    intro cur buf hDlLe hSum _ hLen hPre; dsimp only [fmt32Wp, fmt32Arch]; prog_steps
    refine wp_store_buf_u8 (bs := buf) (off := sign.toNat + cur) (b := asciic!"0")
      (by simp only [envGet, Val.as64]; norm_l2; rw [bv64_add_ofNat]) (by simp only [envGet]; norm_l2; rfl) (by rw [hLen, hRyu]; omega) ?_
    dsimp only [fmt32Arch]; prog_steps; let buf1 := writeSlice buf (sign.toNat + cur) [asciic!"0"]
    have hLen1 : buf1.length = ryuBufferBytes := by rw [writeSlice_len (by simp [hLen, hRyu]; omega), hLen]
    have hPre1 : buf1.take (sign.toNat + (cur + 1)) = signBytes sign ++ asc d ++ List.replicate (cur + 1 - decimalLength d) (asciic!"0") := by
      have hT := take_write buf [asciic!"0"] (sign.toNat + cur) (by simp [hLen, hRyu]; omega); simp only [List.length_singleton] at hT
      rw [show sign.toNat + (cur + 1) = sign.toNat + cur + 1 by omega, hT, hPre, show cur + 1 - decimalLength d = (cur - decimalLength d) + 1 by omega, List.replicate_succ', List.append_assoc]
    have hCur1 : BitVec.ofNat 64 cur + 1#64 = BitVec.ofNat 64 (cur + 1) := (BitVec.ofNat_add cur 1).symm; split
    · rename_i hLt; rw [hCur1] at hLt ⊢; have := (bv64_slt_ofNat (by omega) (by omega)).mp hLt; exact ih (cur + 1) buf1 (by omega) (by omega) (by omega) hLen1 hPre1
    · rename_i hGe; rw [hCur1] at hGe; have hCurEq : cur + 1 = decimalLength d + k.toNat := by have := mt (bv64_slt_ofNat (by omega) (by omega)).mpr hGe; omega
      exact fmt32_c1_b95 hBound hLen1 hk0 hkk (by rw [← hCurEq, hPre1, show cur + 1 - decimalLength d = k.toNat by omega]) hRend

set_option maxRecDepth 8192 in
private theorem fmt32_c1_b65 {d v : Nat} {k : Int} {buf suf : List (BitVec 8)}
    (hOut : Fmt32OutSpec x ab sign buf d k) (hv : v < 100) (hSplit : asc d = asc v ++ suf)
    (hk0 : 0 ≤ k) (hkk : (decimalLength d : Int) + k ≤ 13) (hSuf : (buf.drop (sign.toNat + decimalLength v)).take suf.length = suf) :
    (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32Wp runCfg pl ctx tls x p ab 65 [.int .w64 (p + BitVec.ofNat 64 sign.toNat), .int .w64 (BitVec.ofNat 64 v),
        .int .w64 (BitVec.ofInt 64 k), .int .w64 (BitVec.ofNat 64 (decimalLength d + k.toNat)), .int .w64 (BitVec.ofNat 64 (decimalLength d)),
        .int .w64 p, .int .w64 (p + BitVec.ofNat 64 (sign.toNat + decimalLength v)), .int .w64 (BitVec.ofNat 64 sign.toNat)] := by
  have ⟨hBound, hLen, _, hd2, _, _, hSignBuf, hRend⟩ := hOut
  have hRyu : ryuBufferBytes = 24 := rfl; have hSignLe := sign_toNat_le1 sign; have hDlLe9 := dl_le9 hd2; have hDlEq := dl_split_eq hSplit
  dsimp only [fmt32Wp, fmt32Arch]; prog_steps; norm_l2; split
  · rename_i hLe9; have hv10 := (bv32_ule_9 hv).mp hLe9; have hDlV := dl_lt10 hv10; prog_steps
    refine wp_store_buf_u8 (bs := buf) (off := sign.toNat) (b := BitVec.ofNat 8 (48 + v))
      (by simp only [envGet, Val.as64]; norm_l2; rw [hDlV, bv64_add_neg1 (by omega)]; rfl)
      (by simp only [envGet]; norm_l2; rw [bv8_or48_eq hv10]; rfl) (by rw [hLen, hRyu]; omega) ?_
    dsimp only [fmt32Arch]; prog_steps; let buf' := writeSlice buf sign.toNat [BitVec.ofNat 8 (48 + v)]
    have hLen' : buf'.length = ryuBufferBytes := by rw [writeSlice_len (by simp [hLen, hRyu]; omega), hLen]
    have hTakeD : buf'.take (sign.toNat + decimalLength d) = signBytes sign ++ asc d := by
      rw [← asc_length d]; exact take_combine_prefix (buf' := buf') (base := sign.toNat) (by rw [writeSlice_take_before (by omega) (by rw [hLen, hRyu]; omega), hSignBuf])
        (by rw [asc_length, hSplit, asc_lt10 hv10, hDlEq, hDlV, show 1 + suf.length = ([BitVec.ofNat 8 (48 + v)] ++ suf).length by simp; omega]
            exact writeSlice_drop_take_prepend (by simp [hLen, hRyu]; omega) (by simpa [hDlV] using hSuf))
    split
    · rename_i hK0; exact fmt32_c1_b95 hBound hLen' hk0 hkk (by rw [(bv32_trunc_ofInt_eq_zero hk0 (by omega)).mp hK0]; simpa using hTakeD) hRend
    · rename_i hKNe0; have : 0 < k := by have := mt (bv32_trunc_ofInt_eq_zero hk0 (by omega)).mpr hKNe0; omega
      prog_steps 1; exact fmt32_c1_b94 hBound hk0 hkk hRend k.toNat (decimalLength d) buf' (Nat.le_refl _) (by omega) (by omega) hLen' (by simpa using hTakeD)
  · rename_i hGt9; have hvGe10 : 10 ≤ v := by have := mt (bv32_ule_9 hv).mpr hGt9; omega
    have hDlV := dl_2 hvGe10 hv; prog_steps
    refine wp_load_digitTable (i := v) hv (by simp only [envGet, Val.as64, fmt32_symAddr_3]; norm_l2; rw [bv64_zext32_ofNat (by omega), bv64_add_self_ofNat, BitVec.add_comm]) ?_
    prog_steps
    refine wp_store_pair (bs := buf) (off := sign.toNat) (i := v) (by simp only [envGet, Val.as64]; norm_l2; rw [hDlV, bv64_add_neg2 (by omega)]; rfl)
      (by simp only [envGet]; norm_l2; exact encodeLE_w16_pair v) (by rw [hLen, hRyu]; omega) ?_
    dsimp only [fmt32Arch]; prog_steps; let buf' := writeSlice buf sign.toNat (pr v)
    have hLen' : buf'.length = ryuBufferBytes := by rw [writeSlice_len (by simp [hLen, hRyu, pr]; omega), hLen]
    have hTakeD : buf'.take (sign.toNat + decimalLength d) = signBytes sign ++ asc d := by
      rw [← asc_length d]; exact take_combine_prefix (buf' := buf') (base := sign.toNat) (by rw [writeSlice_take_before (by omega) (by rw [hLen, hRyu]; omega), hSignBuf])
        (by rw [asc_length, hSplit, asc_2 hvGe10 hv, hDlEq, hDlV, show 2 + suf.length = (pr v ++ suf).length by simp [pr]; omega]
            exact writeSlice_drop_take_prepend (by simp [hLen, hRyu, pr]; omega) (by simpa [pr, hDlV] using hSuf))
    split
    · rename_i hKNe0; have : 0 < k := by have := (bv32_trunc_ofInt_ne_zero hk0 (by omega)).mp hKNe0; omega
      exact fmt32_c1_b94 hBound hk0 hkk hRend k.toNat (decimalLength d) buf' (Nat.le_refl _) (by omega) (by omega) hLen' (by simpa using hTakeD)
    · rename_i hK0; have hkEq0 : k = 0 := by have := mt (bv32_trunc_ofInt_ne_zero hk0 (by omega)).mpr hK0; omega
      prog_steps 1; exact fmt32_c1_b95 hBound hLen' hk0 hkk (by rw [hkEq0]; simpa using hTakeD) hRend

set_option maxRecDepth 8192 in
private theorem fmt32_c1_b63 {d v : Nat} {k : Int} {buf suf : List (BitVec 8)}
    (hOut : Fmt32OutSpec x ab sign buf d k) (hv : v < 10000) (hSplit : asc d = asc v ++ suf)
    (hk0 : 0 ≤ k) (hkk : (decimalLength d : Int) + k ≤ 13) (hSuf : (buf.drop (sign.toNat + decimalLength v)).take suf.length = suf) :
    (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32Wp runCfg pl ctx tls x p ab 63 [.int .w64 (p + BitVec.ofNat 64 sign.toNat), .int .w64 (BitVec.ofNat 64 v),
        .int .w64 (BitVec.ofInt 64 k), .int .w64 (BitVec.ofNat 64 (decimalLength d + k.toNat)), .int .w64 (BitVec.ofNat 64 (decimalLength d)),
        .int .w64 p, .int .w64 (p + BitVec.ofNat 64 (sign.toNat + decimalLength v)), .int .w64 (BitVec.ofNat 64 sign.toNat)] := by
  step_pair_2d (sign, sign.toNat, 0, d, v, buf, hOut, hv, hSplit, hSuf,
    fun hvLt => fmt32_c1_b65 hOut hvLt hSplit hk0 hkk hSuf,
    fun hL' hS' hv' hSp' hSf' => fmt32_c1_b65 (hOut.withBuf hL' hS') hv' hSp' hk0 hkk hSf')

set_option maxRecDepth 16384 in
private theorem fmt32_c1_b62 {d : Nat} {k : Int} (hBound : (ab 0).toNat + 24 ≤ 2 ^ 64)
    (hd1 : 1 ≤ d) (hd2 : d < 10 ^ 9) (hkLo : -45 ≤ k) (hk0 : 0 ≤ k) (hkk : (decimalLength d : Int) + k ≤ 13) (hRend : render32 x = ryuLayout32 sign d k) :
    ∀ (fuel v : Nat) (buf suf : List (BitVec 8)), v < 10 ^ 9 → 10000 ≤ v → v < 10000 ^ (fuel + 1) →
      buf.length = ryuBufferBytes → asc d = asc v ++ suf → buf.take sign.toNat = signBytes sign →
      (buf.drop (sign.toNat + decimalLength v)).take suf.length = suf →
      (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
        fmt32Wp runCfg pl ctx tls x p ab 62 [.int .w64 (p + BitVec.ofNat 64 sign.toNat), .int .w64 (BitVec.ofNat 64 v),
          .int .w64 (BitVec.ofInt 64 k), .int .w64 (BitVec.ofNat 64 (decimalLength d + k.toNat)), .int .w64 (BitVec.ofNat 64 (decimalLength d)),
          .int .w64 p, .int .w64 (p + BitVec.ofNat 64 (sign.toNat + decimalLength v)), .int .w64 0xd1b71759#64, .int .w64 (BitVec.ofNat 64 sign.toNat)] := by
  intro fuel; induction fuel with
  | zero => intro v _ _ _ h10k hLt _ _ _ _; exfalso; omega
  | succ fuel' ih =>
    intro v buf suf hv9 hv10k hvFuel hLen hSplit hSignBuf hSuf
    step_4d_loop (sign, sign.toNat, 0, d, hd2, v, buf, suf, hv9, hv10k, hvFuel, hLen, hSplit, hSignBuf, hSuf, ih,
      fun hL2 hS2 hv' hSp2 hSf2 => fmt32_c1_b63 ⟨hBound, hL2, hd1, hd2, hkLo, by omega, hS2, hRend⟩ hv' hSp2 hk0 hkk hSf2)

/-- Case 1 (`0 ≤ k ∧ kk ≤ 13`) entry at `B60`. -/
theorem fmt32_c1_b60 {d : Nat} {k : Int} {buf : List (BitVec 8)}
    (hOut : Fmt32OutSpec x ab sign buf d k) (hk0 : 0 ≤ k) (hkk : (decimalLength d : Int) + k ≤ 13) :
    (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32Wp runCfg pl ctx tls x p ab 60 [.int .w64 (BitVec.ofNat 64 d), .int .w64 (BitVec.ofInt 64 k),
        .int .w64 (BitVec.ofNat 64 (decimalLength d + k.toNat)), .int .w64 (BitVec.ofNat 64 (decimalLength d)), .int .w64 p, .int .w64 (BitVec.ofNat 64 sign.toNat)] := by
  have ⟨hBound, hLen, hd1, hd2, hkLo, _, hSignBuf, hRend⟩ := hOut
  dsimp only [fmt32Wp, fmt32Arch]; prog_steps; norm_l2; rw [bv64_add_ofNat p _ _]; split
  · rename_i hLt10k; exact fmt32_c1_b63 (suf := []) hOut ((bv32_ult_10k hd2).mp hLt10k) (by simp) hk0 hkk (by simp)
  · rename_i hGe10k; have hdGe10k : 10000 ≤ d := by have := mt (bv32_ult_10k hd2).mpr hGe10k; omega
    prog_steps_block; exact fmt32_c1_b62 hBound hd1 hd2 hkLo hk0 hkk hRend 2 d buf [] hd2 hdGe10k (by omega) hLen (by simp) hSignBuf (by simp)

/-! ## Case 2: Fixed-Point with Decimal Point (`B69`–`B75`, `B96`–`B97`) -/

private theorem fmt32_c2_b97 {u4 u5 u6 : BitVec 64} {d : Nat} {k : Int} {buf : List (BitVec 8)}
    (hOut : Fmt32OutSpec x ab sign buf d k) (hkNeg : k < 0)
    (hkkPos : 0 < (decimalLength d : Int) + k) (hkkHi : (decimalLength d : Int) + k ≤ 13)
    (hDigits : (buf.drop (sign.toNat + 1)).take (decimalLength d) = asc d) :
    let kkN := ((decimalLength d : Int) + k).toNat
    (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32Wp runCfg pl ctx tls x p ab 97 [.int .w64 u6, .int .w64 (BitVec.ofNat 64 kkN), .int .w64 (BitVec.ofNat 64 (decimalLength d)),
        .int .w64 p, .int .w64 u4, .int .w64 u5, .int .w64 (BitVec.ofNat 64 sign.toNat)] := by
  intro kkN; have ⟨hBound, hLen, _, hd2, _, _, hSignBuf, hRend⟩ := hOut
  have hRyu : ryuBufferBytes = 24 := rfl; have hSignLe := sign_toNat_le1 sign; have hDlLe9 := dl_le9 hd2; have hKkLt : kkN < decimalLength d := by dsimp only [kkN]; omega
  refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsTo p .full buf ∗ (fmt32RoTables pl ∗ fmt32Spill ab s1 s2)))
    (X86.Entails.trans (X86.sepConj_mono_left _ (X86.assert_pure_left (X86.ptsTo_va_bound (by intro h; rw [h] at hLen; simp [ryuBufferBytes] at hLen))))
      (X86.Entails.trans (by sep_perm : ((⌜p.toNat + buf.length ≤ X86.X86_USER_VA_LIMIT.toNat⌝ ∗ X86.ptsTo p .full buf) ∗ (fmt32RoTables pl ∗ fmt32Spill ab s1 s2)) ⊢
        (⌜p.toNat + buf.length ≤ X86.X86_USER_VA_LIMIT.toNat⌝ ∗ (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf)))
        (X86.pure_sepConj_elim_left fun hpVa => ?_)))
  have hpBnd : p.toNat + buf.length ≤ 2 ^ 64 := Nat.le_trans hpVa (by decide)
  apply fmt32_wp_to_l2; dsimp only [fmt32WpL2, fmt32Arch]; wp_erased_enter_l2; prog_steps
  prog_ext_call (show x86V4Arch.hasCall (fmt32Env pl ctx tls).toV4 4 ccSysv6 (memmoveSpec p buf sign.toNat (sign.toNat + 1)) from ⟨rfl, rfl, p, buf, sign.toNat, sign.toNat + 1, rfl⟩)
    with (fmt32RoTables pl ∗ fmt32Spill ab s1 s2)
  · dsimp only [memmoveSpec]; rw [bv64_add_ofNat]
    refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsTo p .full buf ∗ (fmt32RoTables pl ∗ fmt32Spill ab s1 s2)))
      (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left ⟨rfl, rfl, ?_, ?_, hpBnd⟩ X86.Entails.rfl)) <;>
      (rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : kkN < 2 ^ 64), hLen, hRyu]; omega)
  · intro rets; dsimp only [memmoveSpec]
    refine X86.Entails.trans (by
      change ((⌜rets = [.int .w64 (p + BitVec.ofNat 64 sign.toNat)]⌝ ∗ X86.ptsTo p .full (listMove buf sign.toNat (sign.toNat + 1) (BitVec.ofNat 64 kkN).toNat)) ∗ (fmt32RoTables pl ∗ fmt32Spill ab s1 s2)) ⊢
        (⌜rets = [.int .w64 (p + BitVec.ofNat 64 sign.toNat)]⌝ ∗ (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full (listMove buf sign.toNat (sign.toNat + 1) (BitVec.ofNat 64 kkN).toNat))); sep_perm)
      (X86.pure_sepConj_elim_left fun hRets => ?_)
    rw [hRets, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : kkN < 2 ^ 64)]
    let buf1 := listMove buf sign.toNat (sign.toNat + 1) kkN
    have hLen1 : buf1.length = ryuBufferBytes := by rw [listMove_length (by rw [hLen, hRyu]; omega) (by rw [hLen, hRyu]; omega), hLen]
    prog_steps
    refine wp_store_buf_u8 (bs := buf1) (off := sign.toNat + kkN) (b := asciic!".")
      (by simp only [envGet, Val.as64]; norm_l2; rw [BitVec.add_comm, bv64_add_ofNat]) (by simp only [envGet]; norm_l2; rfl) (by rw [hLen1, hRyu]; omega) ?_
    dsimp only [fmt32Arch]; prog_finish_block
    rw [show BitVec.ofNat 64 sign.toNat + BitVec.ofNat 64 (decimalLength d) + 1#64 = BitVec.ofNat 64 (sign.toNat + decimalLength d + 1) by rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]]
    apply fmt32_wp_from_l2
    refine fmt32_exit_nat hBound (by rw [writeSlice_len (by simp [hLen1, hRyu]; omega), hLen1]) (by rw [hRyu]; omega) ?_
    have hReadEq : readSlice buf (sign.toNat + 1) kkN = (asc d).take kkN := by
      simp only [readSlice]; have := congrArg (List.take kkN) hDigits; rwa [List.take_take, Nat.min_eq_left (by omega)] at this
    have hRestEq : (buf.drop (sign.toNat + 1 + kkN)).take (decimalLength d - kkN) = (asc d).drop kkN := by
      have := congrArg (List.drop kkN) hDigits; rw [List.drop_take, List.drop_drop] at this; simpa [Nat.add_assoc] using this
    have hTkLen : ((asc d).take kkN).length = kkN := by simp [asc_length]; omega
    have hBuf1Take : buf1.take (sign.toNat + kkN) = signBytes sign ++ (asc d).take kkN := by
      simp only [buf1, listMove, hReadEq]; have hT := take_write buf ((asc d).take kkN) sign.toNat (by rw [hTkLen, hLen, hRyu]; omega); rwa [hTkLen, hSignBuf] at hT
    have hBuf1Drop : (buf1.drop (sign.toNat + kkN + 1)).take (decimalLength d - kkN) = (asc d).drop kkN := by
      simp only [buf1, listMove, writeSlice, hReadEq]
      have hPreLen : (buf.take sign.toNat ++ (asc d).take kkN).length = sign.toNat + kkN := by simp [List.length_take, Nat.min_eq_left (by rw [hLen, hRyu]; omega : sign.toNat ≤ buf.length), hTkLen]
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hPreLen, show sign.toNat + kkN + 1 - (sign.toNat + kkN) = 1 by omega, List.drop_drop, hTkLen]
      simpa [Nat.add_assoc, Nat.add_comm 1 kkN] using hRestEq
    simp only [writeSlice]
    have hPL : (buf1.take (sign.toNat + kkN) ++ [asciic!"."]).length = sign.toNat + kkN + 1 := by simp [List.length_take, Nat.min_eq_left (by rw [hLen1, hRyu]; omega : sign.toNat + kkN ≤ buf1.length)]
    rw [List.take_append, List.take_of_length_le (by omega), hPL, hBuf1Take]; simp only [List.length_singleton]
    rw [show sign.toNat + decimalLength d + 1 - (sign.toNat + kkN + 1) = decimalLength d - kkN by omega, hBuf1Drop, hRend, layout_case2 sign d k hkNeg hkkPos hkkHi]; simp [List.append_assoc]; rfl

set_option maxRecDepth 8192 in
private theorem fmt32_c2_b74 {u4 u5 : BitVec 64} {d v : Nat} {k : Int} {buf suf : List (BitVec 8)}
    (hOut : Fmt32OutSpec x ab sign buf d k) (hv : v < 100) (hSplit : asc d = asc v ++ suf)
    (hkNeg : k < 0) (hkkPos : 0 < (decimalLength d : Int) + k) (hkkHi : (decimalLength d : Int) + k ≤ 13)
    (hSuf : (buf.drop (sign.toNat + 1 + decimalLength v)).take suf.length = suf) :
    let kkN := ((decimalLength d : Int) + k).toNat
    (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32Wp runCfg pl ctx tls x p ab 74 [.int .w64 (p + BitVec.ofNat 64 (sign.toNat + 1 + decimalLength v)), .int .w64 (BitVec.ofNat 64 v),
        .int .w64 (BitVec.ofNat 64 kkN), .int .w64 (BitVec.ofNat 64 (decimalLength d)), .int .w64 p, .int .w64 u4, .int .w64 u5, .int .w64 (BitVec.ofNat 64 sign.toNat)] := by
  intro kkN
  have hRyu : ryuBufferBytes = 24 := rfl; have hLen := hOut.hLen; have hSignLe := sign_toNat_le1 sign; have hDlLe9 := dl_le9 hOut.hd2; have hDlEq := dl_split_eq hSplit
  dsimp only [fmt32Wp, fmt32Arch]; prog_steps; norm_l2; split
  · rename_i hLe9; have hv10 := (bv32_ule_9 hv).mp hLe9; have hDlV := dl_lt10 hv10; prog_steps
    refine wp_store_buf_u8 (bs := buf) (off := sign.toNat + 1) (b := BitVec.ofNat 8 (48 + v))
      (by simp only [envGet, Val.as64]; norm_l2; rw [hDlV, bv64_add_neg1 (by omega)]; rfl)
      (by simp only [envGet]; norm_l2; rw [bv8_or48_eq hv10]; rfl) (by rw [hLen, hRyu]; omega) ?_
    dsimp only [fmt32Arch]; prog_finish_block
    refine fmt32_c2_b97 (hOut.withBuf (by rw [writeSlice_len (by simp [hLen, hRyu]; omega), hLen]) (by rw [writeSlice_take_before (by omega) (by rw [hLen, hRyu]; omega), hOut.hSignBuf])) hkNeg hkkPos hkkHi ?_
    rw [hSplit, asc_lt10 hv10, hDlEq, hDlV, show 1 + suf.length = ([BitVec.ofNat 8 (48 + v)] ++ suf).length by simp; omega]
    exact writeSlice_drop_take_prepend (by simp [hLen, hRyu]; omega) (by simpa [hDlV, Nat.add_assoc] using hSuf)
  · rename_i hGt9; have hvGe10 : 10 ≤ v := by have := mt (bv32_ule_9 hv).mpr hGt9; omega
    have hDlV := dl_2 hvGe10 hv; prog_steps
    refine wp_load_digitTable (i := v) hv (by simp only [envGet, Val.as64, fmt32_symAddr_3]; norm_l2; rw [bv64_zext32_ofNat (by omega), bv64_add_self_ofNat, BitVec.add_comm]) ?_
    prog_steps
    refine wp_store_pair (bs := buf) (off := sign.toNat + 1) (i := v) (by simp only [envGet, Val.as64]; norm_l2; rw [hDlV, bv64_add_neg2 (by omega)]; rfl)
      (by simp only [envGet]; norm_l2; exact encodeLE_w16_pair v) (by rw [hLen, hRyu]; omega) ?_
    dsimp only [fmt32Arch]; prog_finish_block
    refine fmt32_c2_b97 (hOut.withBuf (by rw [writeSlice_len (by simp [pr, hLen, hRyu]; omega), hLen]) (by rw [writeSlice_take_before (by omega) (by rw [hLen, hRyu]; omega), hOut.hSignBuf])) hkNeg hkkPos hkkHi ?_
    rw [hSplit, asc_2 hvGe10 hv, hDlEq, hDlV, show 2 + suf.length = (pr v ++ suf).length by simp [pr]; omega]
    exact writeSlice_drop_take_prepend (by simp [hLen, hRyu, pr]; omega) (by simpa [pr, hDlV, Nat.add_assoc] using hSuf)

set_option maxRecDepth 8192 in
private theorem fmt32_c2_b72 {u4 u5 : BitVec 64} {d v : Nat} {k : Int} {buf suf : List (BitVec 8)}
    (hOut : Fmt32OutSpec x ab sign buf d k) (hv : v < 10000) (hSplit : asc d = asc v ++ suf)
    (hkNeg : k < 0) (hkkPos : 0 < (decimalLength d : Int) + k) (hkkHi : (decimalLength d : Int) + k ≤ 13)
    (hSuf : (buf.drop (sign.toNat + 1 + decimalLength v)).take suf.length = suf) :
    let kkN := ((decimalLength d : Int) + k).toNat
    (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32Wp runCfg pl ctx tls x p ab 72 [.int .w64 (p + BitVec.ofNat 64 (sign.toNat + 1 + decimalLength v)), .int .w64 (BitVec.ofNat 64 v),
        .int .w64 (BitVec.ofNat 64 kkN), .int .w64 (BitVec.ofNat 64 (decimalLength d)), .int .w64 p, .int .w64 u4, .int .w64 u5, .int .w64 (BitVec.ofNat 64 sign.toNat)] := by
  intro kkN
  step_pair_2d (sign, sign.toNat + 1, 1, d, v, buf, hOut, hv, hSplit, hSuf,
    fun hvLt => fmt32_c2_b74 hOut hvLt hSplit hkNeg hkkPos hkkHi hSuf,
    fun hL' hS' hv' hSp' hSf' => fmt32_c2_b74 (hOut.withBuf hL' hS') hv' hSp' hkNeg hkkPos hkkHi hSf')

set_option maxRecDepth 16384 in
private theorem fmt32_c2_b71 {d : Nat} {k : Int} (hBound : (ab 0).toNat + 24 ≤ 2 ^ 64)
    (hd1 : 1 ≤ d) (hd2 : d < 10 ^ 9) (hkLo : -45 ≤ k) (hkNeg : k < 0)
    (hkkPos : 0 < (decimalLength d : Int) + k) (hkkHi : (decimalLength d : Int) + k ≤ 13) (hRend : render32 x = ryuLayout32 sign d k) :
    ∀ (fuel v : Nat) (buf suf : List (BitVec 8)), v < 10 ^ 9 → 10000 ≤ v → v < 10000 ^ (fuel + 1) →
      buf.length = ryuBufferBytes → asc d = asc v ++ suf → buf.take sign.toNat = signBytes sign →
      (buf.drop (sign.toNat + 1 + decimalLength v)).take suf.length = suf →
      let kkN := ((decimalLength d : Int) + k).toNat
      (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
        fmt32Wp runCfg pl ctx tls x p ab 71 [.int .w64 (p + BitVec.ofNat 64 (sign.toNat + 1 + decimalLength v)), .int .w64 (BitVec.ofNat 64 v),
          .int .w64 0xd1b71759#64, .int .w64 (BitVec.ofNat 64 kkN), .int .w64 (BitVec.ofNat 64 (decimalLength d)), .int .w64 p, .int .w64 (BitVec.ofNat 64 sign.toNat)] := by
  intro fuel; induction fuel with
  | zero => intro v _ _ _ h10k hLt _ _ _ _; exfalso; omega
  | succ fuel' ih =>
    intro v buf suf hv9 hv10k hvFuel hLen hSplit hSignBuf hSuf kkN
    step_4d_loop (sign, sign.toNat + 1, 1, d, hd2, v, buf, suf, hv9, hv10k, hvFuel, hLen, hSplit, hSignBuf, hSuf, ih,
      fun hL2 hS2 hv' hSp2 hSf2 => fmt32_c2_b72 ⟨hBound, hL2, hd1, hd2, hkLo, by omega, hS2, hRend⟩ hv' hSp2 hkNeg hkkPos hkkHi hSf2)

/-- Case 2 (`k < 0 ∧ 0 < kk ≤ 13`) entry at `B69`. -/
theorem fmt32_c2_b69 {u4 u5 : BitVec 64} {d : Nat} {k : Int} {buf : List (BitVec 8)}
    (hOut : Fmt32OutSpec x ab sign buf d k) (hkNeg : k < 0) (hkkPos : 0 < (decimalLength d : Int) + k) (hkkHi : (decimalLength d : Int) + k ≤ 13) :
    let kkN := ((decimalLength d : Int) + k).toNat
    (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32Wp runCfg pl ctx tls x p ab 69 [.int .w64 (BitVec.ofNat 64 d), .int .w64 (BitVec.ofNat 64 kkN),
        .int .w64 (BitVec.ofNat 64 (decimalLength d)), .int .w64 p, .int .w64 u4, .int .w64 u5, .int .w64 (BitVec.ofNat 64 sign.toNat)] := by
  intro kkN; have ⟨hBound, hLen, hd1, hd2, hkLo, _, hSignBuf, hRend⟩ := hOut
  dsimp only [fmt32Wp, fmt32Arch]; prog_steps; norm_l2
  rw [show BitVec.ofNat 64 sign.toNat + BitVec.ofNat 64 (decimalLength d) + p + 1#64 = p + BitVec.ofNat 64 (sign.toNat + 1 + decimalLength d) by
    rw [BitVec.add_comm (BitVec.ofNat 64 sign.toNat + BitVec.ofNat 64 (decimalLength d)) p, ← BitVec.ofNat_add, bv64_add_ofNat]; congr 1; congr 1; omega]
  split
  · rename_i hLt10k; exact fmt32_c2_b72 (suf := []) hOut ((bv32_ult_10k hd2).mp hLt10k) (by simp) hkNeg hkkPos hkkHi (by simp)
  · rename_i hGe10k; have hdGe10k : 10000 ≤ d := by have := mt (bv32_ult_10k hd2).mpr hGe10k; omega
    prog_steps_block; exact fmt32_c2_b71 hBound hd1 hd2 hkLo hkNeg hkkPos hkkHi hRend 2 d buf [] hd2 hdGe10k (by omega) hLen (by simp) hSignBuf (by simp)

end
end

end CaseStudies.Ryu.X86.Format32
