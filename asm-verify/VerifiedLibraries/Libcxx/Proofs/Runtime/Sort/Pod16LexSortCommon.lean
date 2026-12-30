/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.V5
public import ProofLib.Arm64.Sep.Tactics
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16Defs
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16V5Helpers
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexCmp

/-!
# Shared Tactics and Memory Abbreviations for `__sort3`, `__sort4`, and `__sort5` (16-Byte Lex Sort)

Provides the two-word `Pod16` cell abbreviation `pod16PairMem` and direct-`split` variants
(`lex_cmp_loop_fast`, `lex_cmp_std_fast`) of the inlined lexicographical byte-comparison
tactics for runtime branches that always split rather than resolving statically.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5

/-- Two consecutive 64-bit `ptsToU64` atoms representing a 16-byte `(data, len)` `Pod16` slot. -/
abbrev pod16PairMem (p : BitVec 64) (a : Pod16) : SepProp :=
  ptsToU64 p .full a.1 ∗ ptsToU64 (p + 8#64) .full a.2

/-- Direct-`split` variant of `lex_cmp_loop` for runtime branches that cannot resolve statically. -/
macro "lex_cmp_loop_fast"
    reader:term:max a:term:max b:term:max
    hvA:term:max hvB:term:max hAne:term:max hBne:term:max
    loopBlk:term:max frameExpr:term:max mkArgs:term:max
    hTrue:term:max hFalse:term:max : tactic =>
  `(tactic| (
    have hApos_lc : 0 < ($a : Pod16).2.toNat := bv64_pos_of_ne_zero $hAne
    have hBpos_lc : 0 < ($b : Pod16).2.toNat := bv64_pos_of_ne_zero $hBne
    refine wpBlockTerm_eq_args (args₂ := ($mkArgs) 0)
      (by simp only [bv64_sub_one_eq_ofNat $hAne, bv64_sub_one_eq_ofNat $hBne, bv64_add_ofNat_zero, Nat.sub_zero]) ?_
    refine wpBlockTerm_lexCmp_loop (reader := $reader) (a := $a) (b := $b)
      hApos_lc hBpos_lc $loopBlk $mkArgs fun i_lc hiA_lc hiB_lc hInv_lc ih_lc => ?_
    prog_enter
    prog_pure_n 2
    refine wpOps_load_reader_byte_pulled (reader := $reader) (s := $a) (i := i_lc) (F := $frameExpr)
      (by sep_perm) $hvA hiA_lc rfl ?_
    prog_pure_n 3
    refine wpOps_load_reader_byte_pulled (reader := $reader) (s := $b) (i := i_lc) (F := $frameExpr)
      (by sep_perm) $hvB hiB_lc rfl ?_
    prog_steps_block
    split
    · rename_i hLtRaw_lc
      exact $hTrue (bytesLt_drop_step_lt $hvA $hvB hiA_lc hiB_lc hInv_lc
        (bv8_lt_of_zext32_ult_true hLtRaw_lc))
    · rename_i hNotLtRaw_lc
      have hNotLt_lc := bv8_not_lt_of_zext32_ult_false hNotLtRaw_lc
      prog_steps_block
      split
      · rename_i hGtRaw_lc
        exact $hFalse (bytesLt_drop_step_gt $hvA $hvB hiA_lc hiB_lc hInv_lc
          (bv8_lt_of_trunc32_zext64_ult_true hGtRaw_lc))
      · rename_i hNotGtRaw_lc
        have hNotGt_lc := bv8_not_lt_of_trunc32_zext64_ult_false hNotGtRaw_lc
        have hInv'_lc := bytesLt_drop_step_eq $hvA $hvB hiA_lc hiB_lc hInv_lc hNotLt_lc hNotGt_lc
        prog_steps_block
        split
        · rename_i hRemAz_lc
          have hEndA_lc := bv64_rem_eq_zero_of_beq hRemAz_lc
          have hDone_lc := bytesLt_drop_done_left $hvA $hvB hEndA_lc hInv'_lc
          by_cases hRemB_lc : i_lc + 1 < ($b : Pod16).2.toNat
          · have hBeqF_lc := bv64_rem_beq_zero_false hRemB_lc
            refine wpBlockTerm_eq_args (by simp only [hBeqF_lc, Bool.false_eq_true, ↓reduceIte]; try rfl) ?_
            prog_steps_block
            exact $hTrue (by rw [hDone_lc]; exact decide_eq_true hRemB_lc)
          · have hBeqT_lc := bv64_rem_beq_zero_true hRemB_lc
            refine wpBlockTerm_eq_args (by simp only [hBeqT_lc, ↓reduceIte]; try rfl) ?_
            prog_steps_block
            exact $hFalse (by rw [hDone_lc]; exact decide_eq_false hRemB_lc)
        · rename_i hRemAnz_lc
          have hHiA'_lc := bv64_rem_lt_of_not_beq hiA_lc hRemAnz_lc
          prog_steps_block
          split
          · rename_i hRemBnz_lc
            have hHiB'_lc := bv64_rem_lt_of_bne_true hiB_lc hRemBnz_lc
            refine wpBlockTerm_eq_args (args₂ := ($mkArgs) (i_lc + 1))
              (by simp only [bv64_add_ofNat_succ, bv64_rem_sub_one hHiA'_lc, bv64_rem_sub_one hHiB'_lc]) ?_
            exact ih_lc hHiA'_lc hHiB'_lc hInv'_lc
          · rename_i hRemBz_lc
            have hEndB_lc := bv64_rem_eq_zero_of_not_bne_true hRemBz_lc
            have hBeqT_lc := bv64_rem_beq_zero_true (show ¬ i_lc + 1 < ($b : Pod16).2.toNat by omega)
            have hLtF_lc := bytesLt_drop_done_right $hvB hEndB_lc hInv'_lc
            refine wpBlockTerm_eq_args (by simp only [hBeqT_lc, ↓reduceIte]; try rfl) ?_
            prog_steps_block
            exact $hFalse hLtF_lc))

/-- Direct-`split` variant of `lex_cmp_std` for runtime branches that cannot resolve statically. -/
macro "lex_cmp_std_fast"
    reader:term:max a:term:max b:term:max
    hvA:term:max hvB:term:max
    loopBlk:term:max frameExpr:term:max mkArgs:term:max
    hTrue:term:max hFalse:term:max : tactic =>
  `(tactic| (
    prog_steps_block
    split
    · rename_i hAz_lcs
      have hA0_lcs : ($a : Pod16).2 = 0#64 := beq_iff_eq.mp hAz_lcs
      by_cases hB0_lcs : ($b : Pod16).2 = 0#64
      · have hLt_lcs : ($reader : SliceBytesReader).lexLt $a $b = false := by
          rw [lexLt_of_lenA_zero $hvA $hvB hA0_lcs]; simp [hB0_lcs]
        try refine wpBlockTerm_eq_args (by simp only [hB0_lcs, beq_self_eq_true, ↓reduceIte]; try rfl) ?_
        prog_steps_block
        exact $hFalse hLt_lcs
      · have hLt_lcs : ($reader : SliceBytesReader).lexLt $a $b = true := by
          rw [lexLt_of_lenA_zero $hvA $hvB hA0_lcs]; simp [hB0_lcs]
        have hBbeq_lcs : (($b : Pod16).2 == 0#64) = false := beq_false_of_ne hB0_lcs
        try refine wpBlockTerm_eq_args (by simp only [hBbeq_lcs, Bool.false_eq_true, ↓reduceIte]; try rfl) ?_
        prog_steps_block
        exact $hTrue hLt_lcs
    · rename_i hAnz_lcs
      have hAne_lcs : ($a : Pod16).2 ≠ 0#64 := fun h => hAnz_lcs (beq_iff_eq.mpr h)
      prog_steps_block
      split
      · rename_i hBz_lcs
        have hB0_lcs : ($b : Pod16).2 = 0#64 := beq_iff_eq.mp hBz_lcs
        have hLt_lcs : ($reader : SliceBytesReader).lexLt $a $b = false :=
          lexLt_of_lenB_zero $hvB hB0_lcs
        try refine wpBlockTerm_eq_args (by simp only [hB0_lcs, beq_self_eq_true, ↓reduceIte]; try rfl) ?_
        prog_steps_block
        exact $hFalse hLt_lcs
      · rename_i hBnz_lcs
        have hBne_lcs : ($b : Pod16).2 ≠ 0#64 := fun h => hBnz_lcs (beq_iff_eq.mpr h)
        prog_steps_block
        lex_cmp_loop_fast $reader $a $b $hvA $hvB hAne_lcs hBne_lcs $loopBlk $frameExpr $mkArgs $hTrue $hFalse))

end VerifiedLibraries.Libcxx.Sort

end
