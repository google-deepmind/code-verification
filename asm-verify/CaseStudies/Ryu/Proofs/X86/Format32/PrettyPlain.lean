/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.X86.Format32.Common

import CaseStudies.Ryu.Proofs.X86.Format32.PrettyArith
import CaseStudies.Ryu.Proofs.Math.Render32Length

/-!
# `format32` Case 3 & Pretty-Printer Dispatcher (`CaseStudies.Ryu.Proofs.X86.Format32.PrettyPlain`)

Proves Case 3 (`-5 ≤ kk ≤ 0`, blocks `B77`–`B91`, `B103`, where the 8-byte fast zero loop
`B79`–`B82` is provably unreachable) and the top pretty-printer dispatcher `fmt32_pretty_b58`
(`B58`, `B59`, `B68`, `B76`), parameterized by continuation hypotheses for Cases 1, 2, and 4.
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
    lshr64_45, lshr64_37, lshr32_2, lshr32_17,
    List.length_nil, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, ↓reduceDIte])

local macro "prog_finish_block" : tactic =>
  `(tactic| ((repeat (first | prog_pure_n 200 | prog_load | prog_store)); prog_term))

local macro "norm_h " h:ident : tactic =>
  `(tactic| simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, L2.cmpPredInvert,
    evalCmpPred, W.bits, Bool.false_eq_true, ↓reduceIte,
    List.length_nil, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, ↓reduceDIte] at $h:ident)

private theorem encodeLE_w16_0dot : Val.encodeLE .w16 (.int .w16 0x2e30#16) = ascii!"0." := by decide

private theorem bv32_trunc_ofInt64 {k : Int} (hlo : -45 ≤ k) (hhi : k ≤ 38) : BitVec.truncate 32 (BitVec.ofInt 64 k) = BitVec.ofInt 32 k := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have := Int.emod_emod_of_dvd k (by decide : ((2 ^ 32 : Nat) : Int) ∣ ((2 ^ 64 : Nat) : Int)); omega

private theorem bv32_trunc_ofInt_slt0 {k : Int} (hlo : -45 ≤ k) (hhi : k ≤ 38) : (BitVec.truncate 32 (BitVec.ofInt 64 k)).slt 0#32 = true ↔ k < 0 := by
  rw [bv32_trunc_ofInt64 hlo hhi]; simp only [BitVec.slt, BitVec.toInt_ofInt, BitVec.toInt_zero]; rw [Int.bmod_eq_of_le (by omega) (by omega), decide_eq_true_iff]

private theorem bv64_sext_ofInt32 {k : Int} (hlo : -45 ≤ k) (hhi : k ≤ 38) : BitVec.signExtend 64 (BitVec.ofInt 32 k) = BitVec.ofInt 64 k := by
  apply BitVec.eq_of_toInt_eq; have h1 : k.bmod (2 ^ 32) = k := Int.bmod_eq_of_le (by omega) (by omega)
  rw [BitVec.toInt_signExtend, BitVec.toInt_ofInt, BitVec.toInt_ofInt, Nat.min_eq_right (by decide : 32 ≤ 64), h1, h1, Int.bmod_eq_of_le (by omega) (by omega)]

private theorem bv64_add_dl_k (dl : Nat) (k : Int) : BitVec.ofNat 64 dl + BitVec.ofInt 64 k = BitVec.ofInt 64 ((dl : Int) + k) := by
  rw [← BitVec.ofInt_natCast 64 dl, ← BitVec.ofInt_add]

private theorem bv64_ofInt_sge14 {z : Int} (hlo : -100 ≤ z) (hhi : z ≤ 100) : (14#64 : BitVec 64).sle (BitVec.ofInt 64 z) = true ↔ 14 ≤ z := by
  simp only [BitVec.sle, BitVec.toInt_ofInt, show (14#64 : BitVec 64).toInt = 14 by decide]; rw [Int.bmod_eq_of_le (by omega) (by omega), decide_eq_true_iff]

private theorem bv64_ofInt_sub1 {z : Int} : BitVec.ofInt 64 z + 0xffffffffffffffff#64 = BitVec.ofInt 64 (z - 1) := by
  rw [show (0xffffffffffffffff#64 : BitVec 64) = BitVec.ofInt 64 (-1) by decide, ← BitVec.ofInt_add]; congr 1

private theorem bv64_ofInt_shift_uge {c : Nat} {z off : Int} (hc : c < 2 ^ 63) (hlo : -200 ≤ z + off) (hhi : z + off ≤ 200) :
    (BitVec.ofNat 64 c).ule (BitVec.ofInt 64 (z + off)) = true ↔ z + off < 0 ∨ (c : Int) ≤ z + off := by
  simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64), decide_eq_true_iff, BitVec.toNat_ofInt]
  by_cases h : 0 ≤ z + off
  · rw [Int.emod_eq_of_lt h (by omega)]; omega
  · rw [show (z + off) % ((2 ^ 64 : Nat) : Int) = ((2 ^ 64 : Nat) : Int) + (z + off) by omega]; omega

private theorem bv64_two_sub_kk {kk : Int} (hlo : -5 ≤ kk) (hhi : kk ≤ 0) : 2#64 - BitVec.ofInt 64 kk = BitVec.ofNat 64 (2 + (-kk).toNat) := by
  apply BitVec.eq_of_toInt_eq; have h1 : kk.bmod (2 ^ 64) = kk := Int.bmod_eq_of_le (by omega) (by omega)
  rw [BitVec.toInt_sub, show (2#64 : BitVec 64).toInt = 2 by decide, BitVec.toInt_ofInt, ← BitVec.ofInt_natCast 64 (2 + (-kk).toNat), BitVec.toInt_ofInt,
    h1, Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)]; omega

private theorem bv64_ofInt_sge0 {z : Int} (hlo : -100 ≤ z) (hhi : z ≤ 100) : (0#64 : BitVec 64).sle (BitVec.ofInt 64 z &&& BitVec.ofInt 64 z) = true ↔ 0 ≤ z := by
  rw [BitVec.and_self]; simp only [BitVec.sle, BitVec.toInt_ofInt, BitVec.toInt_zero]; rw [Int.bmod_eq_of_le (by omega) (by omega), decide_eq_true_iff]

public section

section Case3

variable {runCfg : X86.RunCfg} {tls : Option (BitVec 64)} {pl : LinkPlacement}
  {ctx : X86.SepProp} [X86.SepPersistent ctx] {x : BitVec 32} {p : BitVec 64}
  {ab : AllocaId → BitVec 64} {s1 s2 : BitVec 64} {sign : Bool} {d : Nat} {k : Int}

private structure C3Spec (x : BitVec 32) (ab : AllocaId → BitVec 64) (sign : Bool) (d : Nat) (k : Int) : Prop where
  hBound : (ab 0).toNat + 24 ≤ 2 ^ 64
  hd2 : d < 10 ^ 9
  hkkLo : -5 ≤ (decimalLength d : Int) + k
  hkkHi : (decimalLength d : Int) + k ≤ 0
  hRend : render32 x = ryuLayout32 sign d k

private abbrev c3Base (sign : Bool) (d : Nat) (k : Int) : Nat := sign.toNat + 2 + (-((decimalLength d : Int) + k)).toNat
private abbrev c3Pre (sign : Bool) (d : Nat) (k : Int) : List (BitVec 8) :=
  signBytes sign ++ ascii!"0." ++ List.replicate (-((decimalLength d : Int) + k)).toNat (asciic!"0")

private theorem fmt32_c3_b90 {v : Nat} {buf suf : List (BitVec 8)} (hC3 : C3Spec x ab sign d k)
    (hLen : buf.length = ryuBufferBytes) (hv : v < 100) (hSplit : asc d = asc v ++ suf)
    (hPre : buf.take (c3Base sign d k) = c3Pre sign d k)
    (hSuf : (buf.drop (c3Base sign d k + decimalLength v)).take suf.length = suf) :
    (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32Wp runCfg pl ctx tls x p ab 90 [.int .w64 (BitVec.ofNat 64 v),
        .int .w64 (p + BitVec.ofNat 64 (c3Base sign d k + decimalLength v)), .int .w64 (BitVec.ofNat 64 (c3Base sign d k + decimalLength d))] := by
  have ⟨hBound, hd2, hkkLo, hkkHi, hRend⟩ := hC3
  have hRyu : ryuBufferBytes = 24 := rfl; have hSignLe := sign_toNat_le1 sign; have hDlLe9 := dl_le9 hd2; have hDlEq := dl_split_eq hSplit
  have hBaseLe : c3Base sign d k ≤ 8 := by dsimp only [c3Base]; omega
  dsimp only [fmt32Wp, fmt32Arch]; prog_steps; norm_l2; split
  · rename_i hLe9; have hv10 := (bv32_ule_9 hv).mp hLe9; have hDlV := dl_lt10 hv10; prog_steps
    refine wp_store_buf_u8 (bs := buf) (off := c3Base sign d k) (b := BitVec.ofNat 8 (48 + v))
      (by simp only [envGet, Val.as64]; norm_l2; rw [hDlV, bv64_add_neg1 (by omega)]; rfl)
      (by simp only [envGet]; norm_l2; rw [bv8_or48_eq hv10]; rfl) (by rw [hLen, hRyu]; omega) ?_
    dsimp only [fmt32Arch]; prog_finish_block
    refine fmt32_exit_nat hBound (by rw [writeSlice_len (by simp [hLen, hRyu]; omega), hLen]) (by rw [hRyu]; omega) ?_
    rw [← asc_length d, take_combine_prefix (base := c3Base sign d k)
      (by rw [writeSlice_take_before (Nat.le_refl _) (by rw [hLen, hRyu]; omega), hPre])
      (by rw [asc_length, hSplit, asc_lt10 hv10, hDlEq, hDlV, show 1 + suf.length = ([BitVec.ofNat 8 (48 + v)] ++ suf).length by simp; omega]
          exact writeSlice_drop_take_prepend (by simp [hLen, hRyu]; omega) (by simpa [hDlV] using hSuf)),
      hRend, layout_case3 sign d k hkkLo hkkHi]; simp [c3Pre, List.append_assoc]
  · rename_i hGt9; have hvGe10 : 10 ≤ v := by have := mt (bv32_ule_9 hv).mpr hGt9; omega
    have hDlV := dl_2 hvGe10 hv; prog_steps
    refine wp_load_digitTable (i := v) hv (by simp only [envGet, Val.as64, fmt32_symAddr_3]; norm_l2; rw [bv64_zext32_ofNat (by omega), bv64_add_self_ofNat, BitVec.add_comm]) ?_
    prog_steps
    refine wp_store_pair (bs := buf) (off := c3Base sign d k) (i := v) (by simp only [envGet, Val.as64]; norm_l2; rw [hDlV, bv64_add_neg2 (by omega)]; rfl)
      (by simp only [envGet]; norm_l2; exact encodeLE_w16_pair v) (by rw [hLen, hRyu]; omega) ?_
    dsimp only [fmt32Arch]; prog_finish_block
    refine fmt32_exit_nat hBound (by rw [writeSlice_len (by simp [pr, hLen, hRyu]; omega), hLen]) (by rw [hRyu]; omega) ?_
    rw [← asc_length d, take_combine_prefix (base := c3Base sign d k)
      (by rw [writeSlice_take_before (Nat.le_refl _) (by rw [hLen, hRyu]; omega), hPre])
      (by rw [asc_length, hSplit, asc_2 hvGe10 hv, hDlEq, hDlV, show 2 + suf.length = (pr v ++ suf).length by simp [pr]; omega]
          exact writeSlice_drop_take_prepend (by simp [hLen, hRyu, pr]; omega) (by simpa [pr, hDlV] using hSuf)),
      hRend, layout_case3 sign d k hkkLo hkkHi]; simp [c3Pre, List.append_assoc]

private theorem fmt32_c3_b88 {v : Nat} {buf suf : List (BitVec 8)} (hC3 : C3Spec x ab sign d k)
    (hLen : buf.length = ryuBufferBytes) (hv : v < 10000) (hSplit : asc d = asc v ++ suf)
    (hPre : buf.take (c3Base sign d k) = c3Pre sign d k)
    (hSuf : (buf.drop (c3Base sign d k + decimalLength v)).take suf.length = suf) :
    (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32Wp runCfg pl ctx tls x p ab 88 [.int .w64 (BitVec.ofNat 64 v),
        .int .w64 (p + BitVec.ofNat 64 (c3Base sign d k + decimalLength v)), .int .w64 (BitVec.ofNat 64 (c3Base sign d k + decimalLength d))] := by
  have ⟨_, hd2, hkkLo, hkkHi, _⟩ := hC3
  have hRyu : ryuBufferBytes = 24 := rfl; have hSignLe := sign_toNat_le1 sign; have hDlLe9 := dl_le9 hd2; have hDlEq := dl_split_eq hSplit
  have hBaseLe : c3Base sign d k ≤ 8 := by dsimp only [c3Base]; omega
  dsimp only [fmt32Wp, fmt32Arch]; prog_steps; norm_l2; split
  · rename_i hLe99; exact fmt32_c3_b90 hC3 hLen ((bv32_ule_99 hv).mp hLe99) hSplit hPre hSuf
  · rename_i hGt99; have hvGe100 : 100 ≤ v := by have := mt (bv32_ule_99 hv).mpr hGt99; omega
    have hDlStep := dl_ge100 hvGe100; prog_steps
    refine wp_load_digitTable (i := v % 100) (Nat.mod_lt v (by decide))
      (by simp only [envGet, Val.as64, fmt32_symAddr_3]; norm_l2; rw [bv32_div100_small hv, bv32_mod100_small hv, bv64_zext16_ofNat_2x (Nat.mod_lt v (by decide)), BitVec.add_comm]) ?_
    prog_steps
    refine wp_store_pair (bs := buf) (off := c3Base sign d k + decimalLength (v / 100)) (i := v % 100)
      (by simp only [envGet, Val.as64]; norm_l2; rw [bv64_add_neg2 (by omega), show c3Base sign d k + decimalLength v - 2 = c3Base sign d k + decimalLength (v / 100) by omega])
      (by simp only [envGet]; norm_l2; exact encodeLE_w16_pair (v % 100)) (by rw [hLen, hRyu]; omega) ?_
    dsimp only [fmt32Arch]; prog_finish_block; norm_l2
    rw [bv64_add_neg2 (by omega), show c3Base sign d k + decimalLength v - 2 = c3Base sign d k + decimalLength (v / 100) by omega, bv32_div100_small hv, bv64_zext_ofNat32 (by omega)]
    have ⟨hL', hP', hSf', hSp'⟩ := writeSlice_step_2d (base := c3Base sign d k) (off := decimalLength (v / 100)) (d := d) (v := v)
      (by rw [hLen, hRyu]) (by omega) hPre (by simpa [hDlStep, Nat.add_assoc] using hSuf) hvGe100 hSplit
    exact fmt32_c3_b90 hC3 (by simpa [hRyu] using hL') (by omega) hSp' hP' hSf'

private theorem fmt32_c3_b87 (hC3 : C3Spec x ab sign d k) :
    ∀ (fuel v : Nat) (buf suf : List (BitVec 8)), v < 10 ^ 9 → 10000 ≤ v → v < 10000 ^ (fuel + 1) → buf.length = ryuBufferBytes → asc d = asc v ++ suf →
      buf.take (c3Base sign d k) = c3Pre sign d k → (buf.drop (c3Base sign d k + decimalLength v)).take suf.length = suf →
      (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
        fmt32Wp runCfg pl ctx tls x p ab 87 [.int .w64 0xd1b71759#64, .int .w64 (BitVec.ofNat 64 v),
          .int .w64 (p + BitVec.ofNat 64 (c3Base sign d k + decimalLength v)), .int .w64 (BitVec.ofNat 64 (c3Base sign d k + decimalLength d))] := by
  have ⟨_, hd2, hkkLo, hkkHi, _⟩ := hC3; intro fuel; induction fuel with
  | zero => intro v _ _ _ h10k hLt _ _ _ _; exfalso; omega
  | succ fuel' ih =>
    intro v buf suf hv9 hv10k hvFuel hLen hSplit hPre hSuf
    have hRyu : ryuBufferBytes = 24 := rfl; have hSignLe := sign_toNat_le1 sign; have hDlLe9 := dl_le9 hd2; have hBaseLe : c3Base sign d k ≤ 8 := by dsimp only [c3Base]; omega
    have hDlEq := dl_split_eq hSplit; have hDlStep := dl_ge1e4 hv10k; let r := v % 10000; have hrLt : r < 10000 := Nat.mod_lt v (by decide)
    dsimp only [fmt32Wp, fmt32Arch]; prog_steps
    refine wp_load_digitTable (i := r % 100) (Nat.mod_lt r (by decide))
      (by simp only [envGet, Val.as64, fmt32_symAddr_3]; norm_l2
          rw [bv64_div1e4 hv9, bv32_mod1e4 hv9, bv64_div100_rem hrLt, bv32_rem100 hrLt, bv64_zext_ofNat_2x (Nat.mod_lt r (by decide)), BitVec.add_comm]) ?_
    prog_steps
    refine wp_store_pair (bs := buf) (off := c3Base sign d k + decimalLength (v / 10000) + 2) (i := r % 100)
      (by simp only [envGet, Val.as64]; norm_l2; rw [bv64_add_neg2 (by omega), show c3Base sign d k + decimalLength v - 2 = c3Base sign d k + decimalLength (v / 10000) + 2 by omega])
      (by simp only [envGet]; norm_l2; exact encodeLE_w16_pair (r % 100)) (by rw [hLen, hRyu]; omega) ?_
    prog_steps
    let buf1 := writeSlice buf (c3Base sign d k + decimalLength (v / 10000) + 2) (pr (r % 100))
    have hLen1 : buf1.length = ryuBufferBytes := by rw [writeSlice_len (by simp [hLen, hRyu, pr]; omega), hLen]
    refine wp_load_digitTable (i := r / 100) (by omega)
      (by simp only [envGet, Val.as64, fmt32_symAddr_3]; norm_l2
          rw [bv64_div1e4 hv9, bv32_mod1e4 hv9, bv64_div100_rem hrLt, bv64_add_self_ofNat, BitVec.add_comm]) ?_
    prog_steps
    refine wp_store_pair (bs := buf1) (off := c3Base sign d k + decimalLength (v / 10000)) (i := r / 100)
      (by simp only [envGet, Val.as64]; norm_l2; rw [bv64_add_neg4 (by omega), show c3Base sign d k + decimalLength v - 4 = c3Base sign d k + decimalLength (v / 10000) by omega])
      (by simp only [envGet]; norm_l2; exact encodeLE_w16_pair (r / 100)) (by rw [hLen1, hRyu]; omega) ?_
    dsimp only [fmt32Arch]; prog_steps; norm_l2
    have ⟨hL2, hP2, hSf2, hSp2⟩ := writeSlice_step_4d (base := c3Base sign d k) (off := decimalLength (v / 10000)) (d := d) (v := v)
      (by rw [hLen, hRyu]) (by omega) hPre (by simpa [hDlStep, Nat.add_assoc] using hSuf) hv10k hSplit
    rw [bv64_div1e4 hv9, bv64_add_neg4 (by omega), show c3Base sign d k + decimalLength v - 4 = c3Base sign d k + decimalLength (v / 10000) by omega]
    split
    · rename_i hGt; have : 100000000 ≤ v := (bv32_ugt_1e8m1 hv9).mp hGt
      exact ih (v / 10000) _ (pr (r / 100) ++ pr (r % 100) ++ suf) (by omega) (by omega) (pow10k_div_lt hvFuel)
        (by simpa [r, buf1, hRyu] using hL2) hSp2 (by simpa [r, buf1] using hP2) (by simpa [r, buf1] using hSf2)
    · rename_i hLe; have : v < 100000000 := by have := mt (bv32_ugt_1e8m1 hv9).mpr hLe; omega
      exact fmt32_c3_b88 hC3 (by simpa [r, buf1, hRyu] using hL2) (by omega) hSp2 (by simpa [r, buf1] using hP2) (by simpa [r, buf1] using hSf2)

private theorem fmt32_c3_b85 {buf : List (BitVec 8)} (hC3 : C3Spec x ab sign d k)
    (hLen : buf.length = ryuBufferBytes) (hPre : buf.take (c3Base sign d k) = c3Pre sign d k) :
    let nz := (-((decimalLength d : Int) + k)).toNat
    (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32Wp runCfg pl ctx tls x p ab 85 [.int .w64 (BitVec.ofNat 64 (2 + nz)), .int .w64 (BitVec.ofNat 64 d),
        .int .w64 (BitVec.ofNat 64 (decimalLength d)), .int .w64 p, .int .w64 (BitVec.ofNat 64 sign.toNat)] := by
  intro nz; dsimp only [fmt32Wp, fmt32Arch]; prog_steps; norm_l2
  rw [show BitVec.ofNat 64 sign.toNat + BitVec.ofNat 64 (decimalLength d) + BitVec.ofNat 64 (2 + nz) =
    BitVec.ofNat 64 (c3Base sign d k + decimalLength d) by rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1; dsimp only [c3Base, nz]; omega]
  split
  · rename_i hLt10k; exact fmt32_c3_b88 (suf := []) hC3 hLen ((bv32_ult_10k hC3.hd2).mp hLt10k) (by simp) hPre (by simp)
  · rename_i hGe10k; have hdGe10k : 10000 ≤ d := by have := mt (bv32_ult_10k hC3.hd2).mpr hGe10k; omega
    prog_steps_block; exact fmt32_c3_b87 hC3 2 d buf [] hC3.hd2 hdGe10k (by have := hC3.hd2; omega) hLen (by simp) hPre (by simp)

private theorem fmt32_c3_b84 (hC3 : C3Spec x ab sign d k) (hkkNeg : (decimalLength d : Int) + k < 0) :
    let nz := (-((decimalLength d : Int) + k)).toNat
    ∀ (rem i : Nat) (buf : List (BitVec 8)), i + rem = nz → 1 ≤ rem → buf.length = ryuBufferBytes →
      buf.take (sign.toNat + 2 + i) = signBytes sign ++ ascii!"0." ++ List.replicate i (asciic!"0") →
      (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
        fmt32Wp runCfg pl ctx tls x p ab 84 [.int .w64 (BitVec.ofNat 64 (2 + nz)), .int .w64 (BitVec.ofNat 64 d),
          .int .w64 (p + BitVec.ofNat 64 (sign.toNat + 2)), .int .w64 (BitVec.ofNat 64 (decimalLength d)),
          .int .w64 p, .int .w64 (BitVec.ofNat 64 nz), .int .w64 (BitVec.ofNat 64 i), .int .w64 (BitVec.ofNat 64 sign.toNat)] := by
  intro nz rem; have hRyu : ryuBufferBytes = 24 := rfl; have hSignLe := sign_toNat_le1 sign; have hNzLe5 : nz ≤ 5 := by have := hC3.hkkLo; dsimp only [nz]; omega
  induction rem with
  | zero => intro _ _ _ h1 _ _; omega
  | succ rem' ih =>
    intro i buf hSum _ hLen hPre; dsimp only [fmt32Wp, fmt32Arch]; prog_steps
    refine wp_store_buf_u8 (bs := buf) (off := sign.toNat + 2 + i) (b := asciic!"0")
      (by simp only [envGet, Val.as64]; norm_l2; rw [bv64_add_ofNat]) (by simp only [envGet]; norm_l2; rfl) (by rw [hLen, hRyu]; omega) ?_
    dsimp only [fmt32Arch]; prog_steps
    let buf1 := writeSlice buf (sign.toNat + 2 + i) [asciic!"0"]
    have hLen1 : buf1.length = ryuBufferBytes := by rw [writeSlice_len (by simp [hLen, hRyu]; omega), hLen]
    have hPre1 : buf1.take (sign.toNat + 2 + (i + 1)) = signBytes sign ++ ascii!"0." ++ List.replicate (i + 1) (asciic!"0") := by
      have hT := take_write buf [asciic!"0"] (sign.toNat + 2 + i) (by simp [hLen, hRyu]; omega); simp only [List.length_singleton] at hT
      rw [show sign.toNat + 2 + (i + 1) = sign.toNat + 2 + i + 1 by omega, hT, hPre, List.replicate_succ', List.append_assoc]
    have hI1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := (BitVec.ofNat_add i 1).symm
    split
    · rename_i hNe; rw [hI1] at hNe ⊢
      have hiNe : nz ≠ i + 1 := fun hEq => by rw [hEq] at hNe; simp only [L2.cmpPredInvert, evalCmpPred, W.bits, bne_self_eq_false] at hNe; exact Bool.false_ne_true hNe
      exact ih (i + 1) buf1 (by omega) (by omega) hLen1 hPre1
    · rename_i hEq; rw [hI1] at hEq
      have hiEq : nz = i + 1 := by
        simp only [L2.cmpPredInvert, evalCmpPred, W.bits, bne_iff_ne, ne_eq, Decidable.not_not] at hEq; have hN := congrArg BitVec.toNat hEq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nz < 2 ^ 64), Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)] at hN; exact hN
      rw [← hiEq] at hPre1; exact fmt32_c3_b85 hC3 hLen1 hPre1

private theorem fmt32_c3_b77 {buf : List (BitVec 8)} (hOut : Fmt32OutSpec x ab sign buf d k)
    (hkkLo : -5 ≤ (decimalLength d : Int) + k) (hkkHi : (decimalLength d : Int) + k ≤ 0) :
    let kk : Int := (decimalLength d : Int) + k
    (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32Wp runCfg pl ctx tls x p ab 77 [.int .w64 (BitVec.ofNat 64 d), .int .w64 (BitVec.ofInt 64 kk),
        .int .w64 (BitVec.ofNat 64 (decimalLength d)), .int .w64 p, .int .w64 (BitVec.ofNat 64 sign.toNat)] := by
  intro kk; have hC3 : C3Spec x ab sign d k := ⟨hOut.hBound, hOut.hd2, hkkLo, hkkHi, hOut.hRend⟩
  have hLen := hOut.hLen; have hSignBuf := hOut.hSignBuf; have hRyu : ryuBufferBytes = 24 := rfl; have hSignLe := sign_toNat_le1 sign; have hKkDef : kk = (decimalLength d : Int) + k := rfl
  dsimp only [fmt32Wp, fmt32Arch]; prog_steps
  refine wp_store_buf_u16 (bs := buf) (off := sign.toNat) (b0 := asciic!"0") (b1 := asciic!".")
    (by simp only [envGet, Val.as64]; norm_l2) (by simp only [envGet]; norm_l2; exact encodeLE_w16_0dot) (by rw [hLen, hRyu]; omega) ?_
  dsimp only [fmt32Arch]; prog_steps
  let buf1 := writeSlice buf sign.toNat (ascii!"0.")
  have hLen1 : buf1.length = ryuBufferBytes := by rw [writeSlice_len (by simp [hLen, hRyu]; omega), hLen]
  have hPre1 : buf1.take (sign.toNat + 2) = signBytes sign ++ ascii!"0." := by simpa [List.length_cons, List.length_nil, hSignBuf] using take_write buf (ascii!"0.") sign.toNat (by simp [hLen, hRyu]; omega)
  split
  · rename_i hGe0; norm_h hGe0; have hKk0 : kk = 0 := by have := (bv64_ofInt_sge0 (by omega) (by omega)).mp hGe0; omega
    rw [bv64_two_sub_kk (by omega) (by omega)]
    exact fmt32_c3_b85 hC3 hLen1 (by simpa [c3Base, c3Pre, ← hKkDef, show (-kk).toNat = 0 by omega] using hPre1)
  · rename_i hLt0; norm_h hLt0
    have hKkNeg : kk < 0 := by have := mt (bv64_ofInt_sge0 (by omega) (by omega)).mpr hLt0; omega
    let nz := (-kk).toNat; have hNzDef : nz = (-kk).toNat := rfl; have hNzRng : 1 ≤ nz ∧ nz ≤ 5 := by omega
    rw [bv64_two_sub_kk (by omega) (by omega), ← hNzDef]
    have hSub2 : BitVec.ofNat 64 (2 + nz) + 0xfffffffffffffffe#64 = BitVec.ofNat 64 nz := by simpa [BitVec.zero_add] using bv64_add_neg2 (p := 0#64) (a := 2 + nz) (by omega)
    have hSub3 : BitVec.ofNat 64 (2 + nz) + 0xfffffffffffffffd#64 = BitVec.ofNat 64 (nz - 1) := by
      rw [show (0xfffffffffffffffd#64 : BitVec 64) = -BitVec.ofNat 64 3 by decide]
      simpa [BitVec.zero_add, show 2 + nz - 3 = nz - 1 by omega] using bv64_sub_ofNat (p := 0#64) (a := 2 + nz) (b := 3) (by omega)
    have hAnd7 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 nz) &&& 7#32) = BitVec.ofNat 64 nz :=
      (by decide : ∀ m ≤ 5, BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 m) &&& 7#32) = BitVec.ofNat 64 m) nz hNzRng.2
    have hB83 : (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf1) ⊢
        fmt32Wp runCfg pl ctx tls x p ab 83 [.int .w64 (BitVec.ofNat 64 (2 + nz)), .int .w64 (BitVec.ofNat 64 d), .int .w64 2#64,
          .int .w64 (BitVec.ofNat 64 (decimalLength d)), .int .w64 p, .int .w64 (BitVec.ofNat 64 nz), .int .w64 (BitVec.ofNat 64 sign.toNat)] := by
      dsimp only [fmt32Wp, fmt32Arch]; prog_steps_block; norm_l2
      rw [show 2#64 + p + BitVec.ofNat 64 sign.toNat = p + BitVec.ofNat 64 (sign.toNat + 2) by
        rw [BitVec.add_comm 2#64 p, BitVec.add_assoc, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]; congr 2; omega]
      exact fmt32_c3_b84 hC3 hKkNeg nz 0 buf1 (by omega) (by omega) hLen1 (by simpa using hPre1)
    prog_steps; split
    · split
      · try norm_l2
        rw [hSub2, hAnd7]; exact hB83
      · rename_i hUnreach; exfalso; rw [hSub3] at hUnreach
        exact hUnreach (by simp only [BitVec.ult, BitVec.toNat_ofNat, show (7#64 : BitVec 64).toNat = 7 by decide, Nat.mod_eq_of_lt (by omega : nz - 1 < 2 ^ 64), decide_eq_true_iff]; omega)
    · rename_i hLt4; norm_h hLt4; have hNz1 : nz = 1 := by have := mt (bv64_ule_ofNat (by decide) (by omega)).mpr hLt4; omega
      split
      · try norm_l2
        rw [show (3#64 : BitVec 64) = BitVec.ofNat 64 (2 + nz) by rw [hNz1], hSub2, hAnd7]; exact hB83
      · rename_i hUnreach; exfalso; revert hUnreach; decide

end Case3

/-! ## Top Pretty-Printer Dispatcher (`B58`, `B59`, `B68`, `B76`) -/

/-- Full pretty-printer correctness starting at `B58` (`[olength, d, k, p, u4, u5, signIdx]`). -/
theorem fmt32_pretty_b58 {runCfg : X86.RunCfg} {tls : Option (BitVec 64)} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {x : BitVec 32} {p : BitVec 64} {ab : AllocaId → BitVec 64}
    {s1 s2 u4 u5 : BitVec 64} {sign : Bool} {d : Nat} {k : Int} {buf : List (BitVec 8)} (hOut : Fmt32OutSpec x ab sign buf d k)
    (hC1 : 0 ≤ k → (decimalLength d : Int) + k ≤ 13 →
      (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
        fmt32Wp runCfg pl ctx tls x p ab 60 [.int .w64 (BitVec.ofNat 64 d), .int .w64 (BitVec.ofInt 64 k),
          .int .w64 (BitVec.ofNat 64 (decimalLength d + k.toNat)), .int .w64 (BitVec.ofNat 64 (decimalLength d)),
          .int .w64 p, .int .w64 (BitVec.ofNat 64 sign.toNat)])
    (hC2 : k < 0 → 0 < (decimalLength d : Int) + k → (decimalLength d : Int) + k ≤ 13 →
      (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
        fmt32Wp runCfg pl ctx tls x p ab 69 [.int .w64 (BitVec.ofNat 64 d), .int .w64 (BitVec.ofNat 64 ((decimalLength d : Int) + k).toNat),
          .int .w64 (BitVec.ofNat 64 (decimalLength d)), .int .w64 p, .int .w64 u4, .int .w64 u5, .int .w64 (BitVec.ofNat 64 sign.toNat)])
    (hSci : (decimalLength d : Int) + k < -5 ∨ 13 < (decimalLength d : Int) + k →
      (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
        fmt32Wp runCfg pl ctx tls x p ab 99 [.int .w64 (BitVec.ofNat 64 d), .int .w64 (BitVec.ofInt 64 ((decimalLength d : Int) + k - 1)),
          .int .w64 (BitVec.ofInt 64 ((decimalLength d : Int) + k)), .int .w64 (BitVec.ofNat 64 (decimalLength d)),
          .int .w64 p, .int .w64 (BitVec.ofNat 64 sign.toNat)]) :
    (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32Wp runCfg pl ctx tls x p ab 58 [.int .w64 (BitVec.ofNat 64 (decimalLength d)), .int .w64 (BitVec.ofNat 64 d),
        .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 k)), .int .w64 p, .int .w64 u4, .int .w64 u5, .int .w64 (BitVec.ofNat 64 sign.toNat)] := by
  have ⟨_, _, _, hd2, hkLo, hkHi, _, _⟩ := hOut
  have hDlLe9 := dl_le9 hd2; have hDlPos := dl_pos d; let kk : Int := (decimalLength d : Int) + k
  have hTrK := bv32_trunc_ofInt64 hkLo hkHi; have hSeK := bv64_sext_ofInt32 hkLo hkHi; have hKkVal := bv64_add_dl_k (decimalLength d) k
  have hSub13 : (13#64 : BitVec 64).ule (BitVec.ofInt 64 (kk - 1)) = true ↔ kk ≤ 0 ∨ 14 ≤ kk := by
    rw [show (13#64 : BitVec 64) = BitVec.ofNat 64 13 from rfl, show kk - 1 = kk + (-1) by omega, bv64_ofInt_shift_uge (by decide) (by omega) (by omega)]; omega
  have hAdd5 : (6#64 : BitVec 64).ule (BitVec.ofInt 64 kk + 5#64) = true ↔ kk < -5 ∨ 1 ≤ kk := by
    rw [show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, show BitVec.ofInt 64 kk + 5#64 = BitVec.ofInt 64 (kk + 5) by rw [show (5#64 : BitVec 64) = BitVec.ofInt 64 5 by decide, ← BitVec.ofInt_add],
      bv64_ofInt_shift_uge (by decide) (by omega) (by omega)]; omega
  apply fmt32_wp_to_l2; dsimp only [fmt32WpL2, fmt32Arch]; wp_erased_enter_l2; prog_steps; split
  · rename_i hKLt0; rw [← hTrK] at hKLt0; have hkNeg := (bv32_trunc_ofInt_slt0 hkLo hkHi).mp hKLt0
    rw [bv64_zext32_ofNat (by omega), hSeK, hKkVal]; wp_erased_enter_l2; prog_steps; split
    · rename_i hOut13; rw [bv64_ofInt_sub1] at hOut13 ⊢; have hNotC2 := hSub13.mp hOut13; wp_erased_enter_l2; prog_steps; split
      · rename_i hIsSci; exact fmt32_wp_from_l2 (hSci (by have := hAdd5.mp hIsSci; omega))
      · rename_i hC3; have : -5 ≤ kk ∧ kk ≤ 0 := by have := mt hAdd5.mpr hC3; omega
        exact fmt32_wp_from_l2 (fmt32_c3_b77 hOut this.1 this.2)
    · rename_i hIn13; rw [bv64_ofInt_sub1] at hIn13; have hInC2 : 0 < kk ∧ kk ≤ 13 := by have := mt hSub13.mpr hIn13; omega
      rw [bv64_ofInt_eq_ofNat (by omega)]; exact fmt32_wp_from_l2 (hC2 hkNeg hInC2.1 hInC2.2)
  · rename_i hKGe0; rw [← hTrK] at hKGe0; have hk0 : 0 ≤ k := by have := mt (bv32_trunc_ofInt_slt0 hkLo hkHi).mpr hKGe0; omega
    have hKZeEq : BitVec.zeroExtend 64 (BitVec.ofInt 32 k) = BitVec.ofInt 64 k := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofInt]
      rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)]; exact Nat.mod_eq_of_lt (by omega)
    rw [bv64_zext32_ofNat (by omega), hSeK, hKkVal]; wp_erased_enter_l2; prog_steps; split
    · rename_i hGe14; have hKkGe14 := (bv64_ofInt_sge14 (by omega) (by omega)).mp hGe14; wp_erased_enter_l2; prog_steps; split
      · rw [bv64_ofInt_sub1]; wp_erased_enter_l2; prog_steps; split
        · exact fmt32_wp_from_l2 (hSci (by omega))
        · rename_i hNo; exfalso; exact hNo (hAdd5.mpr (Or.inr (by omega)))
      · rename_i hNo; exfalso; rw [bv64_ofInt_sub1] at hNo; exact hNo (hSub13.mpr (Or.inr hKkGe14))
    · rename_i hLe13; have hKkLe13 : kk ≤ 13 := by have := mt (bv64_ofInt_sge14 (by omega) (by omega)).mpr hLe13; omega
      rw [show BitVec.ofInt 64 kk = BitVec.ofNat 64 (decimalLength d + k.toNat) by rw [bv64_ofInt_eq_ofNat (by omega)]; congr 1; omega, hKZeEq]
      exact fmt32_wp_from_l2 (hC1 hk0 hKkLe13)

end

end CaseStudies.Ryu.X86.Format32
