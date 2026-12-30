/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.Core.ObjUnit
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16Defs
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexDefs
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexAtoms
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.V5
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16V5Helpers
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexCmp
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexSortCommon
import VerifiedLibraries.Libcxx.Generated.StdSort3Pod16LexDecomp

/-!
# ProofLib V5 Verification of `libc++` `__sort3` (16-Byte Lexicographical Slice Sort)

Proves placement-generic `FnSpecAt` and `AbiCallOk` specifications for LLVM 22 `libc++`
`std::__1::__sort3` (`142` insns, `0` relocs) instantiated on 16-byte `(data, len)` byte
slices with an inlined unsigned lexicographical comparator over `SliceBytesReader`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Generated.StdSort3Pod16LexDecomp

private theorem sort3_retag_parts {atom : CodeAtom} (h : isStdSort3Pod16LexAtom atom = true) :
    atom.bytes = stdSort3Pod16LexCanonAtom.bytes ∧
    atom.relocs = [] ∧
    Nat.max atom.align 4 % 4 = 0 := by
  unfold isStdSort3Pod16LexAtom at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem sortedBy_3 {α : Type} {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {x0 x1 x2 : α} (h01 : lt x1 x0 = false) (h12 : lt x2 x1 = false) :
    SortedBy lt [x0, x1, x2] := by
  refine sortedBy_of_adjacent hord fun i hi => ?_
  match i with
  | 0 => exact h01
  | 1 => exact h12

private theorem sort3_cmp4
    (c : MidBlockCtx arm64V4Arch .erased) (hFn : c.fn = stdSort3Pod16Lex_l2)
    (reader : SliceBytesReader) (p0 p1 p2 : BitVec 64) (a0 a1 a2 : Pod16)
    (hv0 : reader.valid a0) (hv2 : reader.valid a2)
    (h10 : reader.lexLt a1 a0 = false) (h21 : reader.lexLt a2 a1 = true)
    (hRetPairs : ∀ b0 b1 b2 : Pod16,
      [b0, b1, b2].Perm [a0, a1, a2] → SortedBy reader.lexLt [b0, b1, b2] →
      (pod16PairMem p0 b0 ∗ pod16PairMem p1 b1 ∗ pod16PairMem p2 b2 ∗ reader.mem) ⊢ c.post []) :
    (pod16PairMem p0 a0 ∗ pod16PairMem p1 a1 ∗ pod16PairMem p2 a2 ∗ reader.mem) ⊢
      c.wpBlk 25 [.int .w64 p0, .int .w64 p1, .int .w64 p2] := by
  have hord := strictWeakOrder_lexLt reader
  cases c with
  | mk prog ext cfg onExit fn ab post tailPost =>
    dsimp only at hFn; subst hFn
    let c : MidBlockCtx arm64V4Arch .erased :=
      ⟨prog, ext, cfg, onExit, stdSort3Pod16Lex_l2, ab, post, tailPost⟩
    dsimp only [pod16PairMem] at hRetPairs ⊢
    rw [ptsToPod16_pair_eq_u128 p1, ptsToPod16_pair_eq_u128 p2]
    prog_steps_block
    rw [ptsToPod16_encodeLE_w128_eq_pair p1, ptsToPod16_encodeLE_w128_eq_pair p2]
    have hCmp4T : reader.lexLt a2 a0 = true →
        ((ptsToU64 p2 .full a1.1 ∗ ptsToU64 (p2 + 8#64) .full a1.2) ∗
         (ptsToU64 p1 .full a2.1 ∗ ptsToU64 (p1 + 8#64) .full a2.2) ∗
         (ptsToU64 p0 .full a0.1 ∗ ptsToU64 (p0 + 8#64) .full a0.2) ∗ reader.mem) ⊢
        c.wpBlk 33 [.int .w64 p0, .int .w64 p1] := by
      intro h20
      rw [ptsToPod16_pair_eq_u128 p0, ptsToPod16_pair_eq_u128 p1]
      prog_steps
      rw [ptsToPod16_encodeLE_w128_eq_pair p0, ptsToPod16_encodeLE_w128_eq_pair p1]
      have hPerm : [a2, a0, a1].Perm [a0, a1, a2] :=
        (List.Perm.swap a0 a2 [a1]).trans (List.Perm.cons a0 (List.Perm.swap a1 a2 []))
      exact Entails.trans (by sep_perm)
        (hRetPairs a2 a0 a1 hPerm (sortedBy_3 hord (hord.le_of_lt h20) h10))
    have hCmp4F : reader.lexLt a2 a0 = false →
        ((ptsToU64 p2 .full a1.1 ∗ ptsToU64 (p2 + 8#64) .full a1.2) ∗
         (ptsToU64 p1 .full a2.1 ∗ ptsToU64 (p1 + 8#64) .full a2.2) ∗
         (ptsToU64 p0 .full a0.1 ∗ ptsToU64 (p0 + 8#64) .full a0.2) ∗ reader.mem) ⊢
        c.wpBlk 44 [] := by
      intro h20
      prog_steps_block
      have hPerm : [a0, a2, a1].Perm [a0, a1, a2] :=
        List.Perm.cons a0 (List.Perm.swap a1 a2 [])
      exact Entails.trans (by sep_perm)
        (hRetPairs a0 a2 a1 hPerm (sortedBy_3 hord h20 (hord.le_of_lt h21)))
    lex_cmp_std_fast reader a2 a0 hv2 hv0 28
      ((ptsToU64 p2 .full a1.1 ∗ ptsToU64 (p2 + 8#64) .full a1.2) ∗
       (ptsToU64 p1 .full a2.1 ∗ ptsToU64 (p1 + 8#64) .full a2.2) ∗
       (ptsToU64 p0 .full a0.1 ∗ ptsToU64 (p0 + 8#64) .full a0.2))
      (fun i =>
        [.int .w64 p0, .int .w64 p1,
         .int .w64 (a2.1 + BitVec.ofNat 64 i),
         .int .w64 (a0.1 + BitVec.ofNat 64 i),
         .int .w64 (BitVec.ofNat 64 (a2.2.toNat - 1 - i)),
         .int .w64 (BitVec.ofNat 64 (a0.2.toNat - 1 - i))])
      hCmp4T hCmp4F

private theorem sort3_cmp5
    (c : MidBlockCtx arm64V4Arch .erased) (hFn : c.fn = stdSort3Pod16Lex_l2)
    (reader : SliceBytesReader) (p0 p1 p2 : BitVec 64) (a0 a1 a2 : Pod16)
    (hv0 : reader.valid a0) (hv2 : reader.valid a2)
    (h10 : reader.lexLt a1 a0 = true) (h21 : reader.lexLt a2 a1 = false)
    (hRetPairs : ∀ b0 b1 b2 : Pod16,
      [b0, b1, b2].Perm [a0, a1, a2] → SortedBy reader.lexLt [b0, b1, b2] →
      (pod16PairMem p0 b0 ∗ pod16PairMem p1 b1 ∗ pod16PairMem p2 b2 ∗ reader.mem) ⊢ c.post []) :
    (pod16PairMem p0 a0 ∗ pod16PairMem p1 a1 ∗ pod16PairMem p2 a2 ∗ reader.mem) ⊢
      c.wpBlk 34 [.int .w64 p0, .int .w64 p1, .int .w64 p2] := by
  have hord := strictWeakOrder_lexLt reader
  cases c with
  | mk prog ext cfg onExit fn ab post tailPost =>
    dsimp only at hFn; subst hFn
    let c : MidBlockCtx arm64V4Arch .erased :=
      ⟨prog, ext, cfg, onExit, stdSort3Pod16Lex_l2, ab, post, tailPost⟩
    dsimp only [pod16PairMem] at hRetPairs ⊢
    rw [ptsToPod16_pair_eq_u128 p0, ptsToPod16_pair_eq_u128 p1]
    prog_steps_block
    rw [ptsToPod16_encodeLE_w128_eq_pair p0, ptsToPod16_encodeLE_w128_eq_pair p1]
    have hCmp5T : reader.lexLt a2 a0 = true →
        ((ptsToU64 p1 .full a0.1 ∗ ptsToU64 (p1 + 8#64) .full a0.2) ∗
         (ptsToU64 p0 .full a1.1 ∗ ptsToU64 (p0 + 8#64) .full a1.2) ∗
         (ptsToU64 p2 .full a2.1 ∗ ptsToU64 (p2 + 8#64) .full a2.2) ∗ reader.mem) ⊢
        c.wpBlk 42 [.int .w64 p1, .int .w64 p2] := by
      intro h20
      rw [ptsToPod16_pair_eq_u128 p1, ptsToPod16_pair_eq_u128 p2]
      prog_steps
      rw [ptsToPod16_encodeLE_w128_eq_pair p1, ptsToPod16_encodeLE_w128_eq_pair p2]
      have hPerm : [a1, a2, a0].Perm [a0, a1, a2] :=
        (List.Perm.cons a1 (List.Perm.swap a0 a2 [])).trans (List.Perm.swap a0 a1 [a2])
      exact Entails.trans (by sep_perm)
        (hRetPairs a1 a2 a0 hPerm (sortedBy_3 hord h21 (hord.le_of_lt h20)))
    have hCmp5F : reader.lexLt a2 a0 = false →
        ((ptsToU64 p1 .full a0.1 ∗ ptsToU64 (p1 + 8#64) .full a0.2) ∗
         (ptsToU64 p0 .full a1.1 ∗ ptsToU64 (p0 + 8#64) .full a1.2) ∗
         (ptsToU64 p2 .full a2.1 ∗ ptsToU64 (p2 + 8#64) .full a2.2) ∗ reader.mem) ⊢
        c.wpBlk 44 [] := by
      intro h20
      prog_steps_block
      have hPerm : [a1, a0, a2].Perm [a0, a1, a2] := List.Perm.swap a0 a1 [a2]
      exact Entails.trans (by sep_perm)
        (hRetPairs a1 a0 a2 hPerm (sortedBy_3 hord (hord.le_of_lt h10) h20))
    lex_cmp_std_fast reader a2 a0 hv2 hv0 37
      ((ptsToU64 p1 .full a0.1 ∗ ptsToU64 (p1 + 8#64) .full a0.2) ∗
       (ptsToU64 p0 .full a1.1 ∗ ptsToU64 (p0 + 8#64) .full a1.2) ∗
       (ptsToU64 p2 .full a2.1 ∗ ptsToU64 (p2 + 8#64) .full a2.2))
      (fun i =>
        [.int .w64 p1, .int .w64 p2,
         .int .w64 (a2.1 + BitVec.ofNat 64 i),
         .int .w64 (a0.1 + BitVec.ofNat 64 i),
         .int .w64 (BitVec.ofNat 64 (a2.2.toNat - 1 - i)),
         .int .w64 (BitVec.ofNat 64 (a0.2.toNat - 1 - i))])
      hCmp5T hCmp5F

private theorem sort3_branch_ge
    (c : MidBlockCtx arm64V4Arch .erased) (hFn : c.fn = stdSort3Pod16Lex_l2)
    (reader : SliceBytesReader) (p0 p1 p2 : BitVec 64) (a0 a1 a2 : Pod16)
    (hv0 : reader.valid a0) (hv1 : reader.valid a1) (hv2 : reader.valid a2)
    (h10 : reader.lexLt a1 a0 = false)
    (hRetPairs : ∀ b0 b1 b2 : Pod16,
      [b0, b1, b2].Perm [a0, a1, a2] → SortedBy reader.lexLt [b0, b1, b2] →
      (pod16PairMem p0 b0 ∗ pod16PairMem p1 b1 ∗ pod16PairMem p2 b2 ∗ reader.mem) ⊢ c.post []) :
    (pod16PairMem p0 a0 ∗ pod16PairMem p1 a1 ∗ pod16PairMem p2 a2 ∗ reader.mem) ⊢
      c.wpBlk 17 [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 a1.1,
        .int .w64 (BitVec.zeroExtend 64 (if (a1.2 == 0#64) then 0#32 else 1#32)),
        .int .w64 a1.2] := by
  have hord := strictWeakOrder_lexLt reader
  cases c with
  | mk prog ext cfg onExit fn ab post tailPost =>
    dsimp only at hFn; subst hFn
    let c : MidBlockCtx arm64V4Arch .erased :=
      ⟨prog, ext, cfg, onExit, stdSort3Pod16Lex_l2, ab, post, tailPost⟩
    have hCmp3T : reader.lexLt a2 a1 = true →
        (pod16PairMem p0 a0 ∗ pod16PairMem p1 a1 ∗ pod16PairMem p2 a2 ∗ reader.mem) ⊢
        c.wpBlk 25 [.int .w64 p0, .int .w64 p1, .int .w64 p2] :=
      fun h21 => sort3_cmp4 c rfl reader p0 p1 p2 a0 a1 a2 hv0 hv2 h10 h21 hRetPairs
    have hCmp3F : reader.lexLt a2 a1 = false →
        (pod16PairMem p0 a0 ∗ pod16PairMem p1 a1 ∗ pod16PairMem p2 a2 ∗ reader.mem) ⊢
        c.wpBlk 45 [] := by
      intro h21
      prog_steps_block
      exact hRetPairs a0 a1 a2 (List.Perm.refl _) (sortedBy_3 hord h10 h21)
    dsimp only [pod16PairMem] at hCmp3T hCmp3F ⊢
    prog_steps_block
    split
    · rename_i hA1z
      have hA1 : a1.2 = 0#64 := beq_iff_eq.mp hA1z
      have hLt : reader.lexLt a2 a1 = false := lexLt_of_lenB_zero hv1 hA1
      prog_steps_block
      exact hCmp3F hLt
    · rename_i hA1nz
      have hA1 : a1.2 ≠ 0#64 := fun h => hA1nz (beq_iff_eq.mpr h)
      prog_steps_block
      split
      · rename_i hA2z
        have hA2 : a2.2 = 0#64 := beq_iff_eq.mp hA2z
        have hLt : reader.lexLt a2 a1 = true := by rw [lexLt_of_lenA_zero hv2 hv1 hA2]; simp [hA1]
        prog_steps_block
        exact hCmp3T hLt
      · rename_i hA2nz
        have hA2 : a2.2 ≠ 0#64 := fun h => hA2nz (beq_iff_eq.mpr h)
        prog_steps_block
        lex_cmp_loop_fast reader a2 a1 hv2 hv1 hA2 hA1 20
          ((ptsToU64 p0 .full a0.1 ∗ ptsToU64 (p0 + 8#64) .full a0.2) ∗
           (ptsToU64 p1 .full a1.1 ∗ ptsToU64 (p1 + 8#64) .full a1.2) ∗
           (ptsToU64 p2 .full a2.1 ∗ ptsToU64 (p2 + 8#64) .full a2.2))
          (fun i =>
            [.int .w64 p0, .int .w64 p1, .int .w64 p2,
             .int .w64 (a1.1 + BitVec.ofNat 64 i),
             .int .w64 (BitVec.ofNat 64 (a1.2.toNat - 1 - i)),
             .int .w64 (a2.1 + BitVec.ofNat 64 i),
             .int .w64 (BitVec.ofNat 64 (a2.2.toNat - 1 - i))])
          hCmp3T hCmp3F

private theorem sort3_branch_lt
    (c : MidBlockCtx arm64V4Arch .erased) (hFn : c.fn = stdSort3Pod16Lex_l2)
    (reader : SliceBytesReader) (p0 p1 p2 : BitVec 64) (a0 a1 a2 : Pod16)
    (hv0 : reader.valid a0) (hv1 : reader.valid a1) (hv2 : reader.valid a2)
    (h10 : reader.lexLt a1 a0 = true)
    (hRetPairs : ∀ b0 b1 b2 : Pod16,
      [b0, b1, b2].Perm [a0, a1, a2] → SortedBy reader.lexLt [b0, b1, b2] →
      (pod16PairMem p0 b0 ∗ pod16PairMem p1 b1 ∗ pod16PairMem p2 b2 ∗ reader.mem) ⊢ c.post []) :
    (pod16PairMem p0 a0 ∗ pod16PairMem p1 a1 ∗ pod16PairMem p2 a2 ∗ reader.mem) ⊢
      c.wpBlk 8 [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 a1.1,
        .int .w64 (BitVec.zeroExtend 64 (if (a1.2 == 0#64) then 0#32 else 1#32)),
        .int .w64 a1.2] := by
  have hord := strictWeakOrder_lexLt reader
  cases c with
  | mk prog ext cfg onExit fn ab post tailPost =>
    dsimp only at hFn; subst hFn
    let c : MidBlockCtx arm64V4Arch .erased :=
      ⟨prog, ext, cfg, onExit, stdSort3Pod16Lex_l2, ab, post, tailPost⟩
    have hCmp2T : reader.lexLt a2 a1 = true →
        (pod16PairMem p0 a0 ∗ pod16PairMem p1 a1 ∗ pod16PairMem p2 a2 ∗ reader.mem) ⊢
        c.wpBlk 16 [.int .w64 p0, .int .w64 p2] := by
      intro h21
      dsimp only [pod16PairMem] at hRetPairs ⊢
      rw [ptsToPod16_pair_eq_u128 p0, ptsToPod16_pair_eq_u128 p2]
      prog_steps
      rw [ptsToPod16_encodeLE_w128_eq_pair p0, ptsToPod16_encodeLE_w128_eq_pair p2]
      have hPerm : [a2, a1, a0].Perm [a0, a1, a2] :=
        (List.Perm.swap a1 a2 [a0]).trans
          ((List.Perm.cons a1 (List.Perm.swap a0 a2 [])).trans (List.Perm.swap a0 a1 [a2]))
      exact Entails.trans (by sep_perm)
        (hRetPairs a2 a1 a0 hPerm (sortedBy_3 hord (hord.le_of_lt h21) (hord.le_of_lt h10)))
    have hCmp2F : reader.lexLt a2 a1 = false →
        (pod16PairMem p0 a0 ∗ pod16PairMem p1 a1 ∗ pod16PairMem p2 a2 ∗ reader.mem) ⊢
        c.wpBlk 34 [.int .w64 p0, .int .w64 p1, .int .w64 p2] :=
      fun h21 => sort3_cmp5 c rfl reader p0 p1 p2 a0 a1 a2 hv0 hv2 h10 h21 hRetPairs
    dsimp only [pod16PairMem] at hCmp2T hCmp2F ⊢
    prog_steps_block
    split
    · rename_i hA1z
      have hA1 : a1.2 = 0#64 := beq_iff_eq.mp hA1z
      have hLt : reader.lexLt a2 a1 = false := lexLt_of_lenB_zero hv1 hA1
      prog_steps_block
      exact hCmp2F hLt
    · rename_i hA1nz
      have hA1 : a1.2 ≠ 0#64 := fun h => hA1nz (beq_iff_eq.mpr h)
      prog_steps_block
      split
      · rename_i hA2z
        have hA2 : a2.2 = 0#64 := beq_iff_eq.mp hA2z
        have hLt : reader.lexLt a2 a1 = true := by rw [lexLt_of_lenA_zero hv2 hv1 hA2]; simp [hA1]
        prog_steps_block
        exact hCmp2T hLt
      · rename_i hA2nz
        have hA2 : a2.2 ≠ 0#64 := fun h => hA2nz (beq_iff_eq.mpr h)
        prog_steps_block
        lex_cmp_loop_fast reader a2 a1 hv2 hv1 hA2 hA1 11
          ((ptsToU64 p0 .full a0.1 ∗ ptsToU64 (p0 + 8#64) .full a0.2) ∗
           (ptsToU64 p1 .full a1.1 ∗ ptsToU64 (p1 + 8#64) .full a1.2) ∗
           (ptsToU64 p2 .full a2.1 ∗ ptsToU64 (p2 + 8#64) .full a2.2))
          (fun i =>
            [.int .w64 p0, .int .w64 p1, .int .w64 p2,
             .int .w64 (a1.1 + BitVec.ofNat 64 i),
             .int .w64 (BitVec.ofNat 64 (a1.2.toNat - 1 - i)),
             .int .w64 (a2.1 + BitVec.ofNat 64 i),
             .int .w64 (BitVec.ofNat 64 (a2.2.toNat - 1 - i))])
          hCmp2T hCmp2F

private theorem sort3_body
    (c : MidBlockCtx arm64V4Arch .erased)
    (hFn : c.fn = stdSort3Pod16Lex_l2)
    (reader : SliceBytesReader) (p0 p1 p2 comp : BitVec 64) (a0 a1 a2 : Pod16)
    (hv0 : reader.valid a0) (hv1 : reader.valid a1) (hv2 : reader.valid a2)
    (hRet : ∀ b0 b1 b2 : Pod16,
      [b0, b1, b2].Perm [a0, a1, a2] → SortedBy reader.lexLt [b0, b1, b2] →
      (ptsTo p0 .full (pod16Bytes b0) ∗ ptsTo p1 .full (pod16Bytes b1) ∗
        ptsTo p2 .full (pod16Bytes b2) ∗ reader.mem) ⊢ c.post []) :
    (ptsTo p0 .full (pod16Bytes a0) ∗ ptsTo p1 .full (pod16Bytes a1) ∗
      ptsTo p2 .full (pod16Bytes a2) ∗ reader.mem) ⊢
      c.wpFn [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 comp] := by
  cases c with
  | mk prog ext cfg onExit fn ab post tailPost =>
    dsimp only at hFn; subst hFn
    let c : MidBlockCtx arm64V4Arch .erased :=
      ⟨prog, ext, cfg, onExit, stdSort3Pod16Lex_l2, ab, post, tailPost⟩
    have hRetPairs : ∀ b0 b1 b2 : Pod16,
        [b0, b1, b2].Perm [a0, a1, a2] → SortedBy reader.lexLt [b0, b1, b2] →
        (pod16PairMem p0 b0 ∗ pod16PairMem p1 b1 ∗ pod16PairMem p2 b2 ∗ reader.mem) ⊢ c.post [] := by
      intro b0 b1 b2 hP hS
      dsimp only [pod16PairMem]
      rw [← ptsToPod16_eq_pair64 p0, ← ptsToPod16_eq_pair64 p1, ← ptsToPod16_eq_pair64 p2]
      exact hRet b0 b1 b2 hP hS
    have hCmp1F := fun h => sort3_branch_ge c rfl reader p0 p1 p2 a0 a1 a2 hv0 hv1 hv2 h hRetPairs
    have hCmp1T := fun h => sort3_branch_lt c rfl reader p0 p1 p2 a0 a1 a2 hv0 hv1 hv2 h hRetPairs
    rw [ptsToPod16_eq_pair64 p0, ptsToPod16_eq_pair64 p1, ptsToPod16_eq_pair64 p2]
    dsimp only [pod16PairMem] at hCmp1F hCmp1T
    prog_steps_block
    split
    · rename_i hA1z
      have hA1 : a1.2 = 0#64 := beq_iff_eq.mp hA1z
      by_cases hA0 : a0.2 = 0#64
      · have hLt : reader.lexLt a1 a0 = false := by rw [lexLt_of_lenA_zero hv1 hv0 hA1]; simp [hA0]
        refine wpBlockTerm_eq_args (args₂ := [.int .w64 p0, .int .w64 p1, .int .w64 p2,
          .int .w64 a1.1, .int .w64 0#64, .int .w64 a1.2, .int .w64 0#64])
          (by simp [hA1, hA0]) ?_
        prog_steps_block
        exact wpBlockTerm_eq_args (by simp [hA1]) (hCmp1F hLt)
      · have hLt : reader.lexLt a1 a0 = true := by rw [lexLt_of_lenA_zero hv1 hv0 hA1]; simp [hA0]
        have hBeqF : (a0.2 == 0#64) = false := beq_false_of_ne hA0
        refine wpBlockTerm_eq_args (args₂ := [.int .w64 p0, .int .w64 p1, .int .w64 p2,
          .int .w64 a1.1, .int .w64 0#64, .int .w64 a1.2, .int .w64 1#64])
          (by simp [hA1, hBeqF]) ?_
        prog_steps_block
        exact wpBlockTerm_eq_args (by simp [hA1]) (hCmp1T hLt)
    · rename_i hA1nz
      have hA1 : a1.2 ≠ 0#64 := fun h => hA1nz (beq_iff_eq.mpr h)
      have hA1beq : (a1.2 == 0#64) = false := beq_false_of_ne hA1
      prog_steps_block
      split
      · rename_i hA0z
        have hA0 : a0.2 = 0#64 := beq_iff_eq.mp hA0z
        have hLt : reader.lexLt a1 a0 = false := lexLt_of_lenB_zero hv0 hA0
        refine wpBlockTerm_eq_args (args₂ := [.int .w64 p0, .int .w64 p1, .int .w64 p2,
          .int .w64 a1.1, .int .w64 1#64, .int .w64 a1.2, .int .w64 0#64])
          (by simp) ?_
        prog_steps_block
        exact wpBlockTerm_eq_args (by simp [hA1beq]) (hCmp1F hLt)
      · rename_i hA0nz
        have hA0 : a0.2 ≠ 0#64 := fun h => hA0nz (beq_iff_eq.mpr h)
        prog_steps_block
        lex_cmp_loop_fast reader a1 a0 hv1 hv0 hA1 hA0 3
          ((ptsToU64 p0 .full a0.1 ∗ ptsToU64 (p0 + 8#64) .full a0.2) ∗
           (ptsToU64 p1 .full a1.1 ∗ ptsToU64 (p1 + 8#64) .full a1.2) ∗
           (ptsToU64 p2 .full a2.1 ∗ ptsToU64 (p2 + 8#64) .full a2.2))
          (fun i =>
            [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 a1.1,
             .int .w64 (BitVec.zeroExtend 64 1#32), .int .w64 a1.2,
             .int .w64 (BitVec.ofNat 64 (a0.2.toNat - 1 - i)),
             .int .w64 (a0.1 + BitVec.ofNat 64 i),
             .int .w64 (BitVec.ofNat 64 (a1.2.toNat - 1 - i)),
             .int .w64 (a1.1 + BitVec.ofNat 64 i)])
          (fun hLt => wpBlockTerm_eq_args (by simp [hA1beq]) (hCmp1T hLt))
          (fun hLt => wpBlockTerm_eq_args (by simp [hA1beq]) (hCmp1F hLt))

public section

/-- Placement-generic `FnSpecAt` for `std::__1::__sort3` on 16-byte slices with an inlined
    unsigned lexicographical comparator over `SliceBytesReader`. -/
theorem libcxx_std_sort3_pod16_lex_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (reader : SliceBytesReader) (a0 a1 a2 : Pod16)
    {atom : CodeAtom}
    (hMatch : isStdSort3Pod16LexAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) (stdSort3Pod16LexSpec reader a0 a1 a2) := by
  let idMap := sortIdMap1 canonStdSort3Pod16LexId atom.id
  let pl' := pullPlacement0 pl idMap id
  have ⟨hBytes, hRels, hAlign⟩ := sort3_retag_parts hMatch
  have hId : atom.id = idMap stdSort3Pod16LexCanonAtom.id := by
    change atom.id = sortIdMap1 canonStdSort3Pod16LexId atom.id canonStdSort3Pod16LexId
    simp [sortIdMap1]
  have hRelsMap : atom.relocs = stdSort3Pod16LexCanonAtom.relocs.map (remapReloc0 idMap id) := by
    rw [hRels]; rfl
  have hCode' : ctx ⊢ CodeAtomLoaded stdSort3Pod16LexCanonAtom pl' :=
    hCode.trans (codeAtomLoaded_of_retag0_match hId rfl hAlign hBytes hRelsMap (by decide))
  have hVen' : ctx ⊢ AtomVeneersLoaded stdSort3Pod16LexCanonAtom pl' :=
    hVen.trans (atomVeneersLoaded_of_retag0 hId hRelsMap)
  have hEntry : pl'.atomAddr stdSort3Pod16LexCanonAtom.id = pl.atomAddr atom.id := by
    change pl.atomAddr (sortIdMap1 canonStdSort3Pod16LexId atom.id canonStdSort3Pod16LexId) =
      pl.atomAddr atom.id
    simp [sortIdMap1]
  rw [← hEntry]
  let symAddr : SymId → BitVec 64 := fun _ => pl'.atomAddr stdSort3Pod16LexCanonAtom.id
  let ext : Arm64EnvCtx := Arm64EnvCtx.empty symAddr stdSort3Pod16Lex_ccTable
  let stackOf : SymId → Nat := fun _ => 80
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr (ext := ext) (stackOf := stackOf)
    (sym := 0) (ccId := 0) (nArgs := 4) (nRets := 0) (sn := 80) (fn := stdSort3Pod16Lex_l2)
    (arm64ExtSound_empty symAddr stdSort3Pod16Lex_ccTable stackOf)
    rfl rfl (Nat.le_refl 80)
    (fun envCtx _ _ _ _ =>
      stdSort3Pod16Lex_lowerSound onExit pl' ctx envCtx hCode' hVen')
    (fun args => by
      dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec]
      refine matchGprList_elim4
        (Q := fun args => wpProgCall arm64V4Arch .erased
          (MidProg.add MidProg.empty 0 { fn := stdSort3Pod16Lex_l2, cc := 0 }) ext
          { tlsBase := 0#64 } (fun o _ => onExit o) 0 0 args
          (fun rets => matchGprList 4 args fun xs => matchGprList 0 rets fun rs =>
            (stdSort3Pod16LexSpec reader a0 a1 a2).post (xs.map AbiVal.gpr) (rs.map AbiVal.gpr)))
        fun p0 p1 p2 comp => ?_
      dsimp only [stdSort3Pod16LexSpec, CallSpec.fn4_void, CallSpec.a64, CallSpec.listGetD,
        AbiVal.as64, List.map]
      refine pure_sepConj_elim_left fun ⟨hv0, hv1, hv2⟩ => ?_
      prog_inline
      intro ab _
      refine sort3_body
        ⟨MidProg.add MidProg.empty 0 { fn := stdSort3Pod16Lex_l2, cc := 0 }, ext,
         { tlsBase := 0#64 }, (fun o _ => onExit o), stdSort3Pod16Lex_l2, ab, _, _⟩
        rfl reader p0 p1 p2 comp a0 a1 a2 hv0 hv1 hv2 ?_
      intro b0 b1 b2 hPerm hSort
      dsimp only [matchGprList]
      refine Entails.trans ?_ (sepExists_intro _ b0)
      refine Entails.trans ?_ (sepExists_intro _ b1)
      refine Entails.trans ?_ (sepExists_intro _ b2)
      ipm enter as [h0, h1, h2, hR]
      ipm goal split
      · ipm goal pure; exact ⟨hPerm, hSort⟩
      · ipm frame!)

/-- Placement-generic `AbiCallOk` for `std::__1::__sort3` on 16-byte slices with an inlined
    unsigned lexicographical comparator over `SliceBytesReader`. -/
theorem libcxx_std_sort3_pod16_lex_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (reader : SliceBytesReader) (a0 a1 a2 : Pod16)
    {atom : CodeAtom}
    (hMatch : isStdSort3Pod16LexAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (stdSort3Pod16LexSpec reader a0 a1 a2).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_std_sort3_pod16_lex_fnSpecAt reader a0 a1 a2 hMatch hCode hVen)

end

end VerifiedLibraries.Libcxx.Sort
