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
import VerifiedLibraries.Libcxx.Generated.StdSort5Pod16LexDecomp

/-!
# ProofLib V5 Verification of `libc++` `__sort5` (16-Byte Lexicographical Slice Sort)

Proves placement-generic `FnSpecAt` and `AbiCallOk` specifications for LLVM 22 `libc++`
`std::__1::__sort5` (`131` insns, `1` reloc `BL sort4`) instantiated on 16-byte `(data, len)`
byte slices with an inlined unsigned lexicographical comparator over `SliceBytesReader`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Generated.StdSort5Pod16LexDecomp

public section

/-- Decidable (`by decide`) matcher for `std::__1::__sort5` parameterized by `sort4Sym`
    (definitionally equal to `isStdSort5Pod16LexAtom` when `sort4Sym = stdSort4Pod16LexSym`). -/
@[expose] def isStdSort5Pod16LexAtomFor (atom : CodeAtom)
    (sort4Sym : String := stdSort4Pod16LexSym) : Bool :=
  let idMap := sortIdMap1 canonStdSort5Pod16LexId atom.id
  let symMap := pod16LexSymMap (sort4Sym := sort4Sym)
  atom.bytes == stdSort5Pod16LexCanonAtom.bytes &&
  atom.relocs == stdSort5Pod16LexCanonAtom.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

end

private theorem sort5_retag_parts {atom : CodeAtom} {sort4Sym : String}
    (h : isStdSort5Pod16LexAtomFor atom sort4Sym = true) :
    atom.bytes = stdSort5Pod16LexCanonAtom.bytes ∧
    atom.relocs = stdSort5Pod16LexCanonAtom.relocs.map
      (remapReloc0 (sortIdMap1 canonStdSort5Pod16LexId atom.id)
        (pod16LexSymMap (sort4Sym := sort4Sym))) ∧
    Nat.max atom.align 4 % 4 = 0 := by
  unfold isStdSort5Pod16LexAtomFor at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem sortedBy_5 {α : Type} {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {x0 x1 x2 x3 x4 : α}
    (h01 : lt x1 x0 = false) (h12 : lt x2 x1 = false)
    (h23 : lt x3 x2 = false) (h34 : lt x4 x3 = false) :
    SortedBy lt [x0, x1, x2, x3, x4] := by
  refine sortedBy_of_adjacent hord fun i hi => ?_
  match i with
  | 0 => exact h01
  | 1 => exact h12
  | 2 => exact h23
  | 3 => exact h34

private theorem sortedBy_4_adj {α : Type} {lt : α → α → Bool} {b0 b1 b2 b3 : α}
    (hs : SortedBy lt [b0, b1, b2, b3]) :
    lt b1 b0 = false ∧ lt b2 b1 = false ∧ lt b3 b2 = false := by
  have h := sortedBy_iff_forall_lt.mp hs
  exact ⟨h 0 1 (by simp) (by simp) (by omega),
         h 1 2 (by simp) (by simp) (by omega),
         h 2 3 (by simp) (by simp) (by omega)⟩

private theorem sort5_cmp4
    (c : MidBlockCtx arm64V4Arch .erased) (hFn : c.fn = stdSort5Pod16Lex_l2)
    (reader : SliceBytesReader) (p0 p1 p2 p3 p4 : BitVec 64)
    (a0 a1 a2 a3 a4 b0 b1 b2 b3 : Pod16)
    (hv0 : reader.valid b0) (hv4 : reader.valid a4)
    (hPerm4 : [b0, b1, b2, b3].Perm [a0, a1, a2, a3])
    (h01 : reader.lexLt b1 b0 = false) (h12 : reader.lexLt b2 b1 = false)
    (h23 : reader.lexLt b3 b2 = false) (h41 : reader.lexLt a4 b1 = true)
    (hRetPairs : ∀ c0 c1 c2 c3 c4 : Pod16,
      [c0, c1, c2, c3, c4].Perm [a0, a1, a2, a3, a4] → SortedBy reader.lexLt [c0, c1, c2, c3, c4] →
      (pod16PairMem p0 c0 ∗ pod16PairMem p1 c1 ∗ pod16PairMem p2 c2 ∗ pod16PairMem p3 c3 ∗
        pod16PairMem p4 c4 ∗ reader.mem) ⊢ c.post []) :
    (pod16PairMem p0 b0 ∗ pod16PairMem p1 b1 ∗ pod16PairMem p2 a4 ∗ pod16PairMem p3 b2 ∗
      pod16PairMem p4 b3 ∗ reader.mem) ⊢
      c.wpBlk 24 [.int .w64 p1, .int .w64 p0, .int .w64 p2] := by
  have hord := strictWeakOrder_lexLt reader
  cases c with
  | mk prog ext cfg onExit fn ab post tailPost =>
    dsimp only at hFn; subst hFn
    let c : MidBlockCtx arm64V4Arch .erased :=
      ⟨prog, ext, cfg, onExit, stdSort5Pod16Lex_l2, ab, post, tailPost⟩
    dsimp only [pod16PairMem] at hRetPairs ⊢
    rw [ptsToPod16_pair_eq_u128 p1, ptsToPod16_pair_eq_u128 p2]
    prog_steps_block
    rw [ptsToPod16_encodeLE_w128_eq_pair p1, ptsToPod16_encodeLE_w128_eq_pair p2]
    have hPermBase : [b0, b1, b2, b3, a4].Perm [a0, a1, a2, a3, a4] :=
      List.Perm.append_right [a4] hPerm4
    have hPermIns1 : [b0, a4, b1, b2, b3].Perm [a0, a1, a2, a3, a4] :=
      ((List.Perm.cons b0 (List.Perm.swap b1 a4 [b2, b3])).trans
        ((List.Perm.cons b0 (List.Perm.cons b1 (List.Perm.swap b2 a4 [b3]))).trans
          (List.Perm.cons b0 (List.Perm.cons b1 (List.Perm.cons b2 (List.Perm.swap b3 a4 [])))))).trans
        hPermBase
    have hCmp4T : reader.lexLt a4 b0 = true →
        ((ptsToU64 p2 .full b1.1 ∗ ptsToU64 (p2 + 8#64) .full b1.2) ∗
         (ptsToU64 p1 .full a4.1 ∗ ptsToU64 (p1 + 8#64) .full a4.2) ∗
         (ptsToU64 p0 .full b0.1 ∗ ptsToU64 (p0 + 8#64) .full b0.2) ∗
         (ptsToU64 p3 .full b2.1 ∗ ptsToU64 (p3 + 8#64) .full b2.2) ∗
         (ptsToU64 p4 .full b3.1 ∗ ptsToU64 (p4 + 8#64) .full b3.2) ∗ reader.mem) ⊢
        c.wpBlk 32 [.int .w64 p1, .int .w64 p0] := by
      intro h40
      rw [ptsToPod16_pair_eq_u128 p0, ptsToPod16_pair_eq_u128 p1]
      prog_steps
      rw [ptsToPod16_encodeLE_w128_eq_pair p0, ptsToPod16_encodeLE_w128_eq_pair p1]
      have hPerm : [a4, b0, b1, b2, b3].Perm [a0, a1, a2, a3, a4] :=
        (List.Perm.swap b0 a4 [b1, b2, b3]).trans hPermIns1
      exact Entails.trans (by sep_perm)
        (hRetPairs a4 b0 b1 b2 b3 hPerm (sortedBy_5 hord (hord.le_of_lt h40) h01 h12 h23))
    have hCmp4F : reader.lexLt a4 b0 = false →
        ((ptsToU64 p2 .full b1.1 ∗ ptsToU64 (p2 + 8#64) .full b1.2) ∗
         (ptsToU64 p1 .full a4.1 ∗ ptsToU64 (p1 + 8#64) .full a4.2) ∗
         (ptsToU64 p0 .full b0.1 ∗ ptsToU64 (p0 + 8#64) .full b0.2) ∗
         (ptsToU64 p3 .full b2.1 ∗ ptsToU64 (p3 + 8#64) .full b2.2) ∗
         (ptsToU64 p4 .full b3.1 ∗ ptsToU64 (p4 + 8#64) .full b3.2) ∗ reader.mem) ⊢
        c.wpBlk 33 [] := by
      intro h40
      prog_steps_block
      exact Entails.trans (by sep_perm)
        (hRetPairs b0 a4 b1 b2 b3 hPermIns1 (sortedBy_5 hord h40 (hord.le_of_lt h41) h12 h23))
    lex_cmp_std_fast reader a4 b0 hv4 hv0 27
      ((ptsToU64 p2 .full b1.1 ∗ ptsToU64 (p2 + 8#64) .full b1.2) ∗
       (ptsToU64 p1 .full a4.1 ∗ ptsToU64 (p1 + 8#64) .full a4.2) ∗
       (ptsToU64 p0 .full b0.1 ∗ ptsToU64 (p0 + 8#64) .full b0.2) ∗
       (ptsToU64 p3 .full b2.1 ∗ ptsToU64 (p3 + 8#64) .full b2.2) ∗
       (ptsToU64 p4 .full b3.1 ∗ ptsToU64 (p4 + 8#64) .full b3.2))
      (fun i =>
        [.int .w64 p1, .int .w64 p0,
         .int .w64 (BitVec.ofNat 64 (a4.2.toNat - 1 - i)),
         .int .w64 (BitVec.ofNat 64 (b0.2.toNat - 1 - i)),
         .int .w64 (a4.1 + BitVec.ofNat 64 i),
         .int .w64 (b0.1 + BitVec.ofNat 64 i)])
      hCmp4T hCmp4F

private theorem sort5_cmp3
    (c : MidBlockCtx arm64V4Arch .erased) (hFn : c.fn = stdSort5Pod16Lex_l2)
    (reader : SliceBytesReader) (p0 p1 p2 p3 p4 : BitVec 64)
    (a0 a1 a2 a3 a4 b0 b1 b2 b3 : Pod16)
    (hv0 : reader.valid b0) (hv1 : reader.valid b1) (hv4 : reader.valid a4)
    (hPerm4 : [b0, b1, b2, b3].Perm [a0, a1, a2, a3])
    (h01 : reader.lexLt b1 b0 = false) (h12 : reader.lexLt b2 b1 = false)
    (h23 : reader.lexLt b3 b2 = false) (h42 : reader.lexLt a4 b2 = true)
    (hRetPairs : ∀ c0 c1 c2 c3 c4 : Pod16,
      [c0, c1, c2, c3, c4].Perm [a0, a1, a2, a3, a4] → SortedBy reader.lexLt [c0, c1, c2, c3, c4] →
      (pod16PairMem p0 c0 ∗ pod16PairMem p1 c1 ∗ pod16PairMem p2 c2 ∗ pod16PairMem p3 c3 ∗
        pod16PairMem p4 c4 ∗ reader.mem) ⊢ c.post []) :
    (pod16PairMem p0 b0 ∗ pod16PairMem p1 b1 ∗ pod16PairMem p2 b2 ∗ pod16PairMem p3 a4 ∗
      pod16PairMem p4 b3 ∗ reader.mem) ⊢
      c.wpBlk 16 [.int .w64 p1, .int .w64 p0, .int .w64 p2, .int .w64 p3] := by
  have hord := strictWeakOrder_lexLt reader
  cases c with
  | mk prog ext cfg onExit fn ab post tailPost =>
    dsimp only at hFn; subst hFn
    let c : MidBlockCtx arm64V4Arch .erased :=
      ⟨prog, ext, cfg, onExit, stdSort5Pod16Lex_l2, ab, post, tailPost⟩
    have hCmp3T : reader.lexLt a4 b1 = true →
        ((ptsToU64 p3 .full b2.1 ∗ ptsToU64 (p3 + 8#64) .full b2.2) ∗
         (ptsToU64 p2 .full a4.1 ∗ ptsToU64 (p2 + 8#64) .full a4.2) ∗
         (ptsToU64 p0 .full b0.1 ∗ ptsToU64 (p0 + 8#64) .full b0.2) ∗
         (ptsToU64 p1 .full b1.1 ∗ ptsToU64 (p1 + 8#64) .full b1.2) ∗
         (ptsToU64 p4 .full b3.1 ∗ ptsToU64 (p4 + 8#64) .full b3.2) ∗ reader.mem) ⊢
        c.wpBlk 24 [.int .w64 p1, .int .w64 p0, .int .w64 p2] := by
      intro h41
      have hSub := sort5_cmp4 c rfl reader p0 p1 p2 p3 p4 a0 a1 a2 a3 a4 b0 b1 b2 b3
        hv0 hv4 hPerm4 h01 h12 h23 h41 hRetPairs
      dsimp only [pod16PairMem] at hSub
      exact Entails.trans (by sep_perm) hSub
    have hCmp3F : reader.lexLt a4 b1 = false →
        ((ptsToU64 p3 .full b2.1 ∗ ptsToU64 (p3 + 8#64) .full b2.2) ∗
         (ptsToU64 p2 .full a4.1 ∗ ptsToU64 (p2 + 8#64) .full a4.2) ∗
         (ptsToU64 p0 .full b0.1 ∗ ptsToU64 (p0 + 8#64) .full b0.2) ∗
         (ptsToU64 p1 .full b1.1 ∗ ptsToU64 (p1 + 8#64) .full b1.2) ∗
         (ptsToU64 p4 .full b3.1 ∗ ptsToU64 (p4 + 8#64) .full b3.2) ∗ reader.mem) ⊢
        c.wpBlk 33 [] := by
      intro h41
      prog_steps_block
      have hPerm : [b0, b1, a4, b2, b3].Perm [a0, a1, a2, a3, a4] :=
        ((List.Perm.cons b0 (List.Perm.cons b1 (List.Perm.swap b2 a4 [b3]))).trans
          (List.Perm.cons b0 (List.Perm.cons b1 (List.Perm.cons b2 (List.Perm.swap b3 a4 []))))).trans
          (List.Perm.append_right [a4] hPerm4)
      have hDone := hRetPairs b0 b1 a4 b2 b3 hPerm (sortedBy_5 hord h01 h41 (hord.le_of_lt h42) h23)
      dsimp only [pod16PairMem] at hDone
      exact Entails.trans (by sep_perm) hDone
    dsimp only [pod16PairMem] at hRetPairs ⊢
    rw [ptsToPod16_pair_eq_u128 p2, ptsToPod16_pair_eq_u128 p3]
    prog_steps_block
    rw [ptsToPod16_encodeLE_w128_eq_pair p2, ptsToPod16_encodeLE_w128_eq_pair p3]
    lex_cmp_std_fast reader a4 b1 hv4 hv1 19
      ((ptsToU64 p3 .full b2.1 ∗ ptsToU64 (p3 + 8#64) .full b2.2) ∗
       (ptsToU64 p2 .full a4.1 ∗ ptsToU64 (p2 + 8#64) .full a4.2) ∗
       (ptsToU64 p0 .full b0.1 ∗ ptsToU64 (p0 + 8#64) .full b0.2) ∗
       (ptsToU64 p1 .full b1.1 ∗ ptsToU64 (p1 + 8#64) .full b1.2) ∗
       (ptsToU64 p4 .full b3.1 ∗ ptsToU64 (p4 + 8#64) .full b3.2))
      (fun i =>
        [.int .w64 p1, .int .w64 p0, .int .w64 p2,
         .int .w64 (BitVec.ofNat 64 (a4.2.toNat - 1 - i)),
         .int .w64 (BitVec.ofNat 64 (b1.2.toNat - 1 - i)),
         .int .w64 (a4.1 + BitVec.ofNat 64 i),
         .int .w64 (b1.1 + BitVec.ofNat 64 i)])
      hCmp3T hCmp3F

private theorem sort5_cmp2
    (c : MidBlockCtx arm64V4Arch .erased) (hFn : c.fn = stdSort5Pod16Lex_l2)
    (reader : SliceBytesReader) (p0 p1 p2 p3 p4 : BitVec 64)
    (a0 a1 a2 a3 a4 b0 b1 b2 b3 : Pod16)
    (hv0 : reader.valid b0) (hv1 : reader.valid b1) (hv2 : reader.valid b2) (hv4 : reader.valid a4)
    (hPerm4 : [b0, b1, b2, b3].Perm [a0, a1, a2, a3])
    (h01 : reader.lexLt b1 b0 = false) (h12 : reader.lexLt b2 b1 = false)
    (h23 : reader.lexLt b3 b2 = false) (h43 : reader.lexLt a4 b3 = true)
    (hRetPairs : ∀ c0 c1 c2 c3 c4 : Pod16,
      [c0, c1, c2, c3, c4].Perm [a0, a1, a2, a3, a4] → SortedBy reader.lexLt [c0, c1, c2, c3, c4] →
      (pod16PairMem p0 c0 ∗ pod16PairMem p1 c1 ∗ pod16PairMem p2 c2 ∗ pod16PairMem p3 c3 ∗
        pod16PairMem p4 c4 ∗ reader.mem) ⊢ c.post []) :
    (pod16PairMem p0 b0 ∗ pod16PairMem p1 b1 ∗ pod16PairMem p2 b2 ∗ pod16PairMem p3 b3 ∗
      pod16PairMem p4 a4 ∗ reader.mem) ⊢
      c.wpBlk 8 [.int .w64 p1, .int .w64 p0, .int .w64 p2, .int .w64 p3, .int .w64 p4] := by
  have hord := strictWeakOrder_lexLt reader
  cases c with
  | mk prog ext cfg onExit fn ab post tailPost =>
    dsimp only at hFn; subst hFn
    let c : MidBlockCtx arm64V4Arch .erased :=
      ⟨prog, ext, cfg, onExit, stdSort5Pod16Lex_l2, ab, post, tailPost⟩
    have hCmp2T : reader.lexLt a4 b2 = true →
        ((ptsToU64 p4 .full b3.1 ∗ ptsToU64 (p4 + 8#64) .full b3.2) ∗
         (ptsToU64 p3 .full a4.1 ∗ ptsToU64 (p3 + 8#64) .full a4.2) ∗
         (ptsToU64 p0 .full b0.1 ∗ ptsToU64 (p0 + 8#64) .full b0.2) ∗
         (ptsToU64 p1 .full b1.1 ∗ ptsToU64 (p1 + 8#64) .full b1.2) ∗
         (ptsToU64 p2 .full b2.1 ∗ ptsToU64 (p2 + 8#64) .full b2.2) ∗ reader.mem) ⊢
        c.wpBlk 16 [.int .w64 p1, .int .w64 p0, .int .w64 p2, .int .w64 p3] := by
      intro h42
      have hSub := sort5_cmp3 c rfl reader p0 p1 p2 p3 p4 a0 a1 a2 a3 a4 b0 b1 b2 b3
        hv0 hv1 hv4 hPerm4 h01 h12 h23 h42 hRetPairs
      dsimp only [pod16PairMem] at hSub
      exact Entails.trans (by sep_perm) hSub
    have hCmp2F : reader.lexLt a4 b2 = false →
        ((ptsToU64 p4 .full b3.1 ∗ ptsToU64 (p4 + 8#64) .full b3.2) ∗
         (ptsToU64 p3 .full a4.1 ∗ ptsToU64 (p3 + 8#64) .full a4.2) ∗
         (ptsToU64 p0 .full b0.1 ∗ ptsToU64 (p0 + 8#64) .full b0.2) ∗
         (ptsToU64 p1 .full b1.1 ∗ ptsToU64 (p1 + 8#64) .full b1.2) ∗
         (ptsToU64 p2 .full b2.1 ∗ ptsToU64 (p2 + 8#64) .full b2.2) ∗ reader.mem) ⊢
        c.wpBlk 33 [] := by
      intro h42
      prog_steps_block
      have hPerm : [b0, b1, b2, a4, b3].Perm [a0, a1, a2, a3, a4] :=
        (List.Perm.cons b0 (List.Perm.cons b1 (List.Perm.cons b2 (List.Perm.swap b3 a4 [])))).trans
          (List.Perm.append_right [a4] hPerm4)
      have hDone := hRetPairs b0 b1 b2 a4 b3 hPerm (sortedBy_5 hord h01 h12 h42 (hord.le_of_lt h43))
      dsimp only [pod16PairMem] at hDone
      exact Entails.trans (by sep_perm) hDone
    dsimp only [pod16PairMem] at hRetPairs ⊢
    rw [ptsToPod16_pair_eq_u128 p3, ptsToPod16_pair_eq_u128 p4]
    prog_steps_block
    rw [ptsToPod16_encodeLE_w128_eq_pair p3, ptsToPod16_encodeLE_w128_eq_pair p4]
    lex_cmp_std_fast reader a4 b2 hv4 hv2 11
      ((ptsToU64 p4 .full b3.1 ∗ ptsToU64 (p4 + 8#64) .full b3.2) ∗
       (ptsToU64 p3 .full a4.1 ∗ ptsToU64 (p3 + 8#64) .full a4.2) ∗
       (ptsToU64 p0 .full b0.1 ∗ ptsToU64 (p0 + 8#64) .full b0.2) ∗
       (ptsToU64 p1 .full b1.1 ∗ ptsToU64 (p1 + 8#64) .full b1.2) ∗
       (ptsToU64 p2 .full b2.1 ∗ ptsToU64 (p2 + 8#64) .full b2.2))
      (fun i =>
        [.int .w64 p1, .int .w64 p0, .int .w64 p2, .int .w64 p3,
         .int .w64 (BitVec.ofNat 64 (a4.2.toNat - 1 - i)),
         .int .w64 (BitVec.ofNat 64 (b2.2.toNat - 1 - i)),
         .int .w64 (a4.1 + BitVec.ofNat 64 i),
         .int .w64 (b2.1 + BitVec.ofNat 64 i)])
      hCmp2T hCmp2F

private theorem sort5_cmp1
    (c : MidBlockCtx arm64V4Arch .erased) (hFn : c.fn = stdSort5Pod16Lex_l2)
    (reader : SliceBytesReader) (p0 p1 p2 p3 p4 comp : BitVec 64)
    (a0 a1 a2 a3 a4 b0 b1 b2 b3 : Pod16)
    (hvB0 : reader.valid b0) (hvB1 : reader.valid b1)
    (hvB2 : reader.valid b2) (hvB3 : reader.valid b3) (hv4 : reader.valid a4)
    (hPerm4 : [b0, b1, b2, b3].Perm [a0, a1, a2, a3])
    (h01 : reader.lexLt b1 b0 = false) (h12 : reader.lexLt b2 b1 = false)
    (h23 : reader.lexLt b3 b2 = false)
    (hRetPairs : ∀ c0 c1 c2 c3 c4 : Pod16,
      [c0, c1, c2, c3, c4].Perm [a0, a1, a2, a3, a4] → SortedBy reader.lexLt [c0, c1, c2, c3, c4] →
      (pod16PairMem p0 c0 ∗ pod16PairMem p1 c1 ∗ pod16PairMem p2 c2 ∗ pod16PairMem p3 c3 ∗
        pod16PairMem p4 c4 ∗ reader.mem) ⊢ c.post []) :
    (pod16PairMem p0 b0 ∗ pod16PairMem p1 b1 ∗ pod16PairMem p2 b2 ∗ pod16PairMem p3 b3 ∗
      pod16PairMem p4 a4 ∗ reader.mem) ⊢
      wpOps (progArch arm64V4Arch .erased c.prog c.ext c.cfg c.onExit) .erased c.ext c.cfg c.ab c.onExit
        [Op.pure (CorePureOp.const W.w64 8#64) [], Op.pure (CorePureOp.bin BinOp.add W.w64) [7, 0],
         Op.load MemW.w64 0, Op.pure (CorePureOp.const W.w64 8#64) [],
         Op.pure (CorePureOp.bin BinOp.add W.w64) [15, 0], Op.load MemW.w64 0,
         Op.pure (CorePureOp.const W.w64 0#64) [], Op.pure (CorePureOp.cmp CmpPred.eq W.w64) [4, 0],
         Op.pure (CorePureOp.const W.w32 0#32) [], Op.pure (CorePureOp.const W.w32 1#32) [],
         Op.pure (CorePureOp.select (Ty.int W.w32)) [2, 1, 0], Op.pure (CorePureOp.zext W.w32 W.w64) [0],
         Op.pure (CorePureOp.const W.w64 0#64) [], Op.pure (CorePureOp.cmp CmpPred.eq W.w64) [7, 0]]
        [.int .w64 p0, .int .w64 0#64, .int .w64 p1, .int .w64 0#64, .int .w64 p2, .int .w64 0#64,
         .int .w64 p3, .int .w64 0#64, .int .w64 (c.ab 0 + 64#64), .int .w64 comp, .int .w64 0#64,
         .int .w64 p4, .int .w64 0#64, .int .w64 comp, .int .w64 p4, .int .w64 p3, .int .w64 p2,
         .int .w64 p1, .int .w64 p0]
        (fun env' => wpTerm (progArch arm64V4Arch .erased c.prog c.ext c.cfg c.onExit) .erased c.ext
          stdSort5Pod16Lex_l2.entry
          (wpBlockTerm (progArch arm64V4Arch .erased c.prog c.ext c.cfg c.onExit) .erased c.ext c.cfg
            c.fn c.ab c.post c.tailPost c.onExit)
          c.post c.tailPost
          (Term.condBr 0 7 [2, 16, 14, 18, 20, 25] 1 [2, 16, 14, 18, 20, 25, 8, 11]) env') := by
  have hord := strictWeakOrder_lexLt reader
  cases c with
  | mk prog ext cfg onExit fn ab post tailPost =>
    dsimp only at hFn; subst hFn
    let c : MidBlockCtx arm64V4Arch .erased :=
      ⟨prog, ext, cfg, onExit, stdSort5Pod16Lex_l2, ab, post, tailPost⟩
    have hCmp1T : reader.lexLt a4 b3 = true →
        (pod16PairMem p0 b0 ∗ pod16PairMem p1 b1 ∗ pod16PairMem p2 b2 ∗ pod16PairMem p3 b3 ∗
          pod16PairMem p4 a4 ∗ reader.mem) ⊢
        c.wpBlk 8 [.int .w64 p1, .int .w64 p0, .int .w64 p2, .int .w64 p3, .int .w64 p4] :=
      fun h43 => sort5_cmp2 c rfl reader p0 p1 p2 p3 p4 a0 a1 a2 a3 a4 b0 b1 b2 b3
        hvB0 hvB1 hvB2 hv4 hPerm4 h01 h12 h23 h43 hRetPairs
    have hCmp1F : reader.lexLt a4 b3 = false →
        (pod16PairMem p0 b0 ∗ pod16PairMem p1 b1 ∗ pod16PairMem p2 b2 ∗ pod16PairMem p3 b3 ∗
          pod16PairMem p4 a4 ∗ reader.mem) ⊢
        c.wpBlk 33 [] := by
      intro h43
      prog_steps_block
      exact hRetPairs b0 b1 b2 b3 a4 (List.Perm.append_right [a4] hPerm4)
        (sortedBy_5 hord h01 h12 h23 h43)
    dsimp only [pod16PairMem] at hCmp1T hCmp1F ⊢
    lex_cmp_std_fast reader a4 b3 hv4 hvB3 3
      ((ptsToU64 p0 .full b0.1 ∗ ptsToU64 (p0 + 8#64) .full b0.2) ∗
       (ptsToU64 p1 .full b1.1 ∗ ptsToU64 (p1 + 8#64) .full b1.2) ∗
       (ptsToU64 p2 .full b2.1 ∗ ptsToU64 (p2 + 8#64) .full b2.2) ∗
       (ptsToU64 p3 .full b3.1 ∗ ptsToU64 (p3 + 8#64) .full b3.2) ∗
       (ptsToU64 p4 .full a4.1 ∗ ptsToU64 (p4 + 8#64) .full a4.2))
      (fun i =>
        [.int .w64 p1, .int .w64 p0, .int .w64 p2, .int .w64 p3, .int .w64 p4,
         .int .w64 (BitVec.ofNat 64 (a4.2.toNat - 1 - i)),
         .int .w64 (BitVec.ofNat 64 (b3.2.toNat - 1 - i)),
         .int .w64 (a4.1 + BitVec.ofNat 64 i),
         .int .w64 (b3.1 + BitVec.ofNat 64 i)])
      hCmp1T hCmp1F

public section

/-- Placement-generic `FnSpecAt` for `std::__1::__sort5` on 16-byte slices with an inlined
    unsigned lexicographical comparator over `SliceBytesReader`. -/
theorem libcxx_std_sort5_pod16_lex_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (reader : SliceBytesReader) (a0 a1 a2 a3 a4 : Pod16)
    (sort4Sym : String := stdSort4Pod16LexSym)
    {atom : CodeAtom}
    (hMatch : isStdSort5Pod16LexAtomFor atom sort4Sym = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hWeak : pl.isUndefWeakTarget (.sym sort4Sym true) = false)
    (hSort4 : ∀ x0 x1 x2 x3 : Pod16,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort4Sym) (stdSort4Pod16LexSpec reader x0 x1 x2 x3)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) (stdSort5Pod16LexSpec reader a0 a1 a2 a3 a4) := by
  let idMap := sortIdMap1 canonStdSort5Pod16LexId atom.id
  let symMap := pod16LexSymMap (sort4Sym := sort4Sym)
  let pl' := pullPlacement0 pl idMap symMap
  have ⟨hBytes, hRels, hAlign⟩ := sort5_retag_parts hMatch
  have hId : atom.id = idMap stdSort5Pod16LexCanonAtom.id := by
    change atom.id = sortIdMap1 canonStdSort5Pod16LexId atom.id canonStdSort5Pod16LexId
    simp [sortIdMap1]
  have hCode' : ctx ⊢ CodeAtomLoaded stdSort5Pod16LexCanonAtom pl' :=
    hCode.trans (codeAtomLoaded_of_retag0_match hId rfl hAlign hBytes hRels (by decide))
  have hVen' : ctx ⊢ AtomVeneersLoaded stdSort5Pod16LexCanonAtom pl' :=
    hVen.trans (atomVeneersLoaded_of_retag0 hId hRels)
  have hEntry : pl'.atomAddr stdSort5Pod16LexCanonAtom.id = pl.atomAddr atom.id := by
    change pl.atomAddr (sortIdMap1 canonStdSort5Pod16LexId atom.id canonStdSort5Pod16LexId) =
      pl.atomAddr atom.id
    simp [sortIdMap1]
  have hSort4Addr : pl'.symAddr stdSort4Pod16LexSym = pl.symAddr sort4Sym := by
    change pl.symAddr (symMap stdSort4Pod16LexSym) = pl.symAddr sort4Sym
    simp [symMap, pod16LexSymMap, stdSort4Pod16LexSym, stdSort3Pod16LexSym, stdIntrosortPod16LexSym]
  have hWeak' : pl'.isUndefWeakTarget (.sym stdSort4Pod16LexSym true) = false := by
    change pl.isUndefWeakTarget (.sym (symMap stdSort4Pod16LexSym) true) = false
    simpa [symMap, pod16LexSymMap, stdSort4Pod16LexSym, stdSort3Pod16LexSym,
      stdIntrosortPod16LexSym] using hWeak
  rw [← hEntry]
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then pl'.symAddr stdSort4Pod16LexSym
    else pl'.atomAddr stdSort5Pod16LexCanonAtom.id
  let stackOf : SymId → Nat := fun s => if s == 0 then 176 else 304
  let sort4V4Spec := V4CallSpec.ofCallSpecExact 1 5 0 (stdSort4Pod16LexSpec reader a0 a1 a2 a3)
  let ext : Arm64EnvCtx :=
    (Arm64EnvCtx.empty symAddr stdSort5Pod16Lex_ccTable).withCall 0 1 sort4V4Spec
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_callSpec
      (arm64ExtSound_empty symAddr stdSort5Pod16Lex_ccTable stackOf)
      rfl rfl (Nat.le_refl 176)
      (by simpa [Arm64EnvCtx.empty, symAddr, hSort4Addr] using hSort4 a0 a1 a2 a3)
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr (ext := ext) (stackOf := stackOf)
    (sym := 1) (ccId := 0) (nArgs := 6) (nRets := 0) (sn := 304) (fn := stdSort5Pod16Lex_l2)
    hExt rfl rfl (Nat.le_refl 304)
    (fun envCtx _ _ _ hEnvCalls =>
      (stdSort5Pod16Lex_lowerSoundWith onExit pl' ctx envCtx 176 (fun _ => 176) hCode' hVen'
        (fun _ _ => Nat.le_refl 176)
        (fun desc calleeCc sig spec hMem hCc hSig hCall => by
          simp only [stdSort5Pod16Lex_hints, List.mem_singleton] at hMem
          subst hMem
          dsimp only at hCc hSig hCall ⊢
          have hRes : pl'.resolveTarget (TargetRef.sym stdSort4Pod16LexSym true) 0 =
              ext.symAddr 0 := by
            dsimp [ext, ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr]
            simp
          refine ⟨hWeak', ?_⟩
          change ctx ⊢ FnSpecAt onExit
            (pl'.resolveTarget (TargetRef.sym stdSort4Pod16LexSym true) 0) _
          rw [hRes]
          exact hEnvCalls 0 1 calleeCc sig spec hCc hSig hCall)).forget)
    (fun args => by
      dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec]
      let postOf : List Val → List Val → SepProp := fun args rets =>
        matchGprList 6 args fun xs => matchGprList 0 rets fun rs =>
          (stdSort5Pod16LexSpec reader a0 a1 a2 a3 a4).post (xs.map AbiVal.gpr) (rs.map AbiVal.gpr)
      refine matchGprList_elim 6 args _
        (fun args => wpProgCall arm64V4Arch .erased
          (MidProg.add MidProg.empty 1 { fn := stdSort5Pod16Lex_l2, cc := 0 }) ext
          { tlsBase := 0#64 } (fun o _ => onExit o) 1 0 args (postOf args))
        fun xs hLen => ?_
      rcases xs with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨comp, _ | _⟩⟩⟩⟩⟩⟩ <;>
        simp only [List.length_nil, List.length_cons, Nat.reduceAdd,
          Nat.succ.injEq, Nat.zero_ne_add_one, Nat.add_one_ne_zero] at hLen
      let post5 : List Val → SepProp := postOf
        [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4, .int .w64 comp]
      change _ ⊢ wpProgCall arm64V4Arch .erased
        (MidProg.add MidProg.empty 1 { fn := stdSort5Pod16Lex_l2, cc := 0 }) ext
        { tlsBase := 0#64 } (fun o _ => onExit o) 1 0
        [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4, .int .w64 comp] post5
      dsimp only [stdSort5Pod16LexSpec, CallSpec.fn6_void, CallSpec.a64, CallSpec.listGetD,
        AbiVal.as64, List.map]
      refine pure_sepConj_elim_left fun ⟨hv0, hv1, hv2, hv3, hv4⟩ => ?_
      prog_inline
      intro ab _
      prog_steps_block
      prog_ext_call! => _
      dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map]
      rw [sepExists_sepConj_left]; refine sepExists_elim fun b0 => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun b1 => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun b2 => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun b3 => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hPerm4, hSorted4⟩ => ?_
      have hVal4 : ∀ x ∈ [b0, b1, b2, b3], reader.valid x :=
        valid_of_perm
          (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption) hPerm4
      have hvB0 : reader.valid b0 := hVal4 b0 (by simp)
      have hvB1 : reader.valid b1 := hVal4 b1 (by simp)
      have hvB2 : reader.valid b2 := hVal4 b2 (by simp)
      have hvB3 : reader.valid b3 := hVal4 b3 (by simp)
      have ⟨h01, h12, h23⟩ := sortedBy_4_adj hSorted4
      let c : MidBlockCtx arm64V4Arch .erased :=
        ⟨MidProg.add MidProg.empty 1 { fn := stdSort5Pod16Lex_l2, cc := 0 }, ext,
         { tlsBase := 0#64 }, (fun o _ => onExit o), stdSort5Pod16Lex_l2, ab, post5, post5⟩
      have hRetPairs : ∀ c0 c1 c2 c3 c4 : Pod16,
          [c0, c1, c2, c3, c4].Perm [a0, a1, a2, a3, a4] → SortedBy reader.lexLt [c0, c1, c2, c3, c4] →
          (pod16PairMem p0 c0 ∗ pod16PairMem p1 c1 ∗ pod16PairMem p2 c2 ∗ pod16PairMem p3 c3 ∗
            pod16PairMem p4 c4 ∗ reader.mem) ⊢ c.post [] := by
        intro c0 c1 c2 c3 c4 hP hS
        dsimp only [c, post5, postOf, stdSort5Pod16LexSpec, CallSpec.fn6_void, CallSpec.a64,
          CallSpec.listGetD, AbiVal.as64, List.map, pod16PairMem, matchGprList]
        rw [← ptsToPod16_eq_pair64 p0, ← ptsToPod16_eq_pair64 p1,
          ← ptsToPod16_eq_pair64 p2, ← ptsToPod16_eq_pair64 p3, ← ptsToPod16_eq_pair64 p4]
        refine Entails.trans ?_ (sepExists_intro _ c0)
        refine Entails.trans ?_ (sepExists_intro _ c1)
        refine Entails.trans ?_ (sepExists_intro _ c2)
        refine Entails.trans ?_ (sepExists_intro _ c3)
        refine Entails.trans ?_ (sepExists_intro _ c4)
        ipm enter as [h0, h1, h2, h3, h4, hR']
        ipm goal split
        · ipm goal pure; exact ⟨hP, hS⟩
        · ipm frame!
      refine Entails.trans (Q := pod16PairMem p0 b0 ∗ pod16PairMem p1 b1 ∗ pod16PairMem p2 b2 ∗
          pod16PairMem p3 b3 ∗ pod16PairMem p4 a4 ∗ reader.mem)
        (by dsimp only [pod16PairMem]
            rw [← ptsToPod16_eq_pair64 p0, ← ptsToPod16_eq_pair64 p1,
              ← ptsToPod16_eq_pair64 p2, ← ptsToPod16_eq_pair64 p3,
              ← ptsToPod16_eq_pair64 p4]
            sep_perm) ?_
      exact sort5_cmp1 c rfl reader p0 p1 p2 p3 p4 comp a0 a1 a2 a3 a4 b0 b1 b2 b3
        hvB0 hvB1 hvB2 hvB3 hv4 hPerm4 h01 h12 h23 hRetPairs)

/-- Placement-generic `AbiCallOk` for `std::__1::__sort5` on 16-byte slices with an inlined
    unsigned lexicographical comparator over `SliceBytesReader`. -/
theorem libcxx_std_sort5_pod16_lex_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (reader : SliceBytesReader) (a0 a1 a2 a3 a4 : Pod16)
    (sort4Sym : String := stdSort4Pod16LexSym)
    {atom : CodeAtom}
    (hMatch : isStdSort5Pod16LexAtomFor atom sort4Sym = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hWeak : pl.isUndefWeakTarget (.sym sort4Sym true) = false)
    (hSort4 : ∀ x0 x1 x2 x3 : Pod16,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort4Sym) (stdSort4Pod16LexSpec reader x0 x1 x2 x3)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (stdSort5Pod16LexSpec reader a0 a1 a2 a3 a4).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_std_sort5_pod16_lex_fnSpecAt reader a0 a1 a2 a3 a4 sort4Sym hMatch hCode hVen hWeak hSort4)

end

end VerifiedLibraries.Libcxx.Sort
