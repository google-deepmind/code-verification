/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortPairDefs
public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortPairAtoms
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortPairV5Helpers
import VerifiedLibraries.RustStd.Generated.Sort.Sort4StableU32UsizeDecomp

/-!
# ProofLib V5 Machine-Code Proof for Rust 1.98.1 `sort4_stable<(u32, usize)>`

Proves placement-generic `FnSpecAt` and `AbiCallOk` contracts for any AArch64 `CodeAtom` matching
`isSort4StableU32UsizeAtom` (`core::slice::sort::shared::smallsort::sort4_stable` on 16-byte
`(u32, usize)` pairs under lexicographic `PartialOrd::lt`).

The 4-element sorting network is proved in Tier-1 `BufReaches` over `sort4StableU32Usize_l2` using
`sort4_stable_net_ok` and `unstableSortedByKey_u32UsizeKey_iff`, then transported onto any matching
atom via `pullPlacement0`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Generated.Sort.Sort4StableU32UsizeDecomp

private theorem decodeU32UsizeAt_readSlice {bs : List (BitVec 8)} {k : Nat}
    (hk : 16 * k + 16 ≤ bs.length) :
    decodeU32UsizeAt (readSlice bs (16 * k) 16) 0 = decodeU32UsizeAt bs k := by
  simp only [decodeU32UsizeAt, Nat.mul_zero, Nat.zero_add,
    word32OfBytesLE_readSlice (by omega : 0 + 4 ≤ 16) hk,
    word64OfBytesLE_readSlice (by omega : 8 + 8 ≤ 16) hk, Nat.add_zero]

private theorem sort4StableU32Usize_buf_ok (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (src dst : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8)) (hlen : bs.length = 64) :
    ∃ c0 c1 c2 c3 : List (BitVec 8),
      c0.length = 16 ∧ c1.length = 16 ∧ c2.length = 16 ∧ c3.length = 16 ∧
      UnstableSortedByKey u32UsizeKey (decodeU32UsizeSlice bs)
        (decodeU32UsizeSlice (c0 ++ c1 ++ c2 ++ c3)) ∧
      BufReaches (promoteFn sort4StableU32Usize_l2 Mem2RegPlan.empty) symAddr ab 0#64
        (fun out m' => (∃ nrs, out = .ret [] nrs) ∧
          m' = [.init src dqSrc bs, .init dst .full c0, .init (dst + 16#64) .full c1,
                .init (dst + 32#64) .full c2, .init (dst + 48#64) .full c3])
        sort4StableU32Usize_l2.entry [.int .w64 src, .int .w64 dst] []
        [.init src dqSrc bs, .uninit dst 16, .uninit (dst + 16#64) 16,
         .uninit (dst + 32#64) 16, .uninit (dst + 48#64) 16] := by
  let pfn := promoteFn sort4StableU32Usize_l2 Mem2RegPlan.empty
  let ord := bvLexOrd 32 64
  letI := ord.decLt
  let e k := decodeU32UsizeAt bs k
  let c k := readSlice bs (16 * k) 16
  have hc_len : ∀ k < 4, (c k).length = 16 := fun k hk => readSlice_length (by omega)
  let ia0 := if ord.lt (e 1) (e 0) then 1 else 0
  let ia1 := if ord.lt (e 1) (e 0) then 0 else 1
  let ib0 := if ord.lt (e 3) (e 2) then 3 else 2
  let ib1 := if ord.lt (e 3) (e 2) then 2 else 3
  have hia0 : ia0 < 4 := by dsimp only [ia0]; split <;> omega
  have hia1 : ia1 < 4 := by dsimp only [ia1]; split <;> omega
  have hib0 : ib0 < 4 := by dsimp only [ib0]; split <;> omega
  have hib1 : ib1 < 4 := by dsimp only [ib1]; split <;> omega
  let b_c1 : Bool := @decide (ord.lt (e ib0) (e ia0)) (ord.decLt _ _)
  let b_c2 : Bool := @decide (ord.lt (e ib1) (e ia1)) (ord.decLt _ _)
  let im1 := if b_c1 then ia0 else if b_c2 then ib0 else ia1
  let im2 := if b_c2 then ib1 else if b_c1 then ia1 else ib0
  have him1 : im1 < 4 := by dsimp only [im1]; split <;> (try split) <;> omega
  have him2 : im2 < 4 := by dsimp only [im2]; split <;> (try split) <;> omega
  let io0 := if b_c1 then ib0 else ia0
  let io3 := if b_c2 then ia1 else ib1
  let io1 := if ord.lt (e im2) (e im1) then im2 else im1
  let io2 := if ord.lt (e im2) (e im1) then im1 else im2
  have hio0 : io0 < 4 := by dsimp only [io0]; split <;> omega
  have hio1 : io1 < 4 := by dsimp only [io1]; split <;> omega
  have hio2 : io2 < 4 := by dsimp only [io2]; split <;> omega
  have hio3 : io3 < 4 := by dsimp only [io3]; split <;> omega
  let bsDst := c io0 ++ c io1 ++ c io2 ++ c io3
  have hdecDst : decodeU32UsizeSlice bsDst = [e io0, e io1, e io2, e io3] := by
    have hf := decodeU32UsizeSlice_flatten [c io0, c io1, c io2, c io3]
      (by simp [hc_len, hio0, hio1, hio2, hio3])
    simpa [bsDst, List.append_assoc, c, e,
      decodeU32UsizeAt_readSlice (by omega : 16 * io0 + 16 ≤ bs.length),
      decodeU32UsizeAt_readSlice (by omega : 16 * io1 + 16 ≤ bs.length),
      decodeU32UsizeAt_readSlice (by omega : 16 * io2 + 16 ≤ bs.length),
      decodeU32UsizeAt_readSlice (by omega : 16 * io3 + 16 ≤ bs.length)] using hf
  have hdecSrc : decodeU32UsizeSlice bs = [e 0, e 1, e 2, e 3] :=
    List.ext_getElem (by simp [decodeU32UsizeSlice, hlen]) fun i hi _ => by
      simp only [decodeU32UsizeSlice, List.length_ofFn, List.getElem_ofFn, hlen] at hi ⊢
      rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega with rfl | rfl | rfl | rfl <;> rfl
  have hite : ∀ (P : Prop) [Decidable P] (a b : Nat),
      e (if P then a else b) = if P then e a else e b := fun _ _ _ _ => by split <;> rfl
  have hnet' : List.Pairwise ord.le [e io0, e io1, e io2, e io3] ∧
      List.Perm [e io0, e io1, e io2, e io3] [e 0, e 1, e 2, e 3] := by
    simpa only [io0, io1, io2, io3, im1, im2, b_c1, b_c2, ia0, ia1, ib0, ib1, hite,
      decide_eq_true_eq] using sort4_stable_net_ok ord (e 0) (e 1) (e 2) (e 3)
  have hSorted : UnstableSortedByKey u32UsizeKey (decodeU32UsizeSlice bs)
      (decodeU32UsizeSlice bsDst) :=
    unstableSortedByKey_u32UsizeKey_iff.mpr ⟨by rw [hdecDst, hdecSrc]; exact hnet'.2,
      by rw [hdecDst]; exact hnet'.1⟩
  refine ⟨c io0, c io1, c io2, c io3, hc_len _ hio0, hc_len _ hio1, hc_len _ hio2, hc_len _ hio3,
    hSorted, ?_⟩
  let m0 : BufMem := [.init src dqSrc bs, .uninit dst 16, .uninit (dst + 16#64) 16,
    .uninit (dst + 32#64) 16, .uninit (dst + 48#64) 16]
  let Stop (out : StepOutcome) (m' : BufMem) : Prop :=
    (∃ nrs, out = .ret [] nrs) ∧
    m' = [.init src dqSrc bs, .init dst .full (c io0), .init (dst + 16#64) .full (c io1),
          .init (dst + 32#64) .full (c io2), .init (dst + 48#64) .full (c io3)]
  have h10 : ∀ (b3 : Bool), b3 = !@decide (ord.lt (e im2) (e im1)) (ord.decLt _ _) →
      BufReaches pfn symAddr ab 0#64 Stop 10
        [.int .w64 dst, .bool b3, .int .w64 (src + BitVec.ofNat 64 (16 * ia1)),
         .int .w64 (src + BitVec.ofNat 64 (16 * ia0)),
         .int .w64 (src + BitVec.ofNat 64 (16 * ib0)),
         .int .w64 (src + BitVec.ofNat 64 (16 * ib1)),
         .int .w64 (if b_c1 then 1#64 else 0#64), .int .w64 (if b_c2 then 1#64 else 0#64),
         .int .w64 (src + BitVec.ofNat 64 (16 * im1)),
         .int .w64 (src + BitVec.ofNat 64 (16 * im2))] [] m0 := fun b3 hb3 => by
    buf_enter; buf_pure
    have hsel0 : (if b_c1 then src + BitVec.ofNat 64 (16 * ib0)
        else src + BitVec.ofNat 64 (16 * ia0)) = src + BitVec.ofNat 64 (16 * io0) := by
      dsimp only [io0]; cases b_c1 <;> rfl
    have hsel3 : (if b_c2 then src + BitVec.ofNat 64 (16 * ia1)
        else src + BitVec.ofNat 64 (16 * ib1)) = src + BitVec.ofNat 64 (16 * io3) := by
      dsimp only [io3]; cases b_c2 <;> rfl
    have hsel1 : (if !b3 then src + BitVec.ofNat 64 (16 * im2)
        else src + BitVec.ofNat 64 (16 * im1)) = src + BitVec.ofNat 64 (16 * io1) := by
      rw [hb3, Bool.not_not]; dsimp only [io1]; by_cases h : ord.lt (e im2) (e im1) <;> simp [h]
    have hsel2 : (if !b3 then src + BitVec.ofNat 64 (16 * im1)
        else src + BitVec.ofNat 64 (16 * im2)) = src + BitVec.ofNat 64 (16 * io2) := by
      rw [hb3, Bool.not_not]; dsimp only [io2]; by_cases h : ord.lt (e im2) (e im1) <;> simp [h]
    have hbc1_nz : ((if b_c1 then 1#64 else 0#64).truncate 32 != 0#32) = b_c1 := by
      cases b_c1 <;> decide
    have hbc2_nz : ((if b_c2 then 1#64 else 0#64).truncate 32 != 0#32) = b_c2 := by
      cases b_c2 <;> decide
    simp only [hbc1_nz, hbc2_nz, hsel0, hsel3]
    buf_load 0; · exact BufCell.read_init_w128 src dqSrc bs (16 * io0) (by omega) (by omega)
    buf_pure
    buf_store 1; · exact BufCell.write_uninit_zero_eq dst .w128 _
    buf_load 0
    · rw [show (if ((if b3 then 0#32 else 1#32) != 0#32) then src + BitVec.ofNat 64 (16 * im2)
          else src + BitVec.ofNat 64 (16 * im1)) = src + BitVec.ofNat 64 (16 * io1) by
        rw [← hsel1]; cases b3 <;> simp]
      exact BufCell.read_init_w128 src dqSrc bs (16 * io1) (by omega) (by omega)
    buf_pure
    buf_store 2; · exact BufCell.write_uninit_zero_eq (dst + 16#64) .w128 _
    buf_load 0
    · rw [show (if ((if b3 then 0#32 else 1#32) != 0#32) then src + BitVec.ofNat 64 (16 * im1)
          else src + BitVec.ofNat 64 (16 * im2)) = src + BitVec.ofNat 64 (16 * io2) by
        rw [← hsel2]; cases b3 <;> simp]
      exact BufCell.read_init_w128 src dqSrc bs (16 * io2) (by omega) (by omega)
    buf_pure
    buf_store 3; · exact BufCell.write_uninit_zero_eq (dst + 32#64) .w128 _
    buf_load 0; · exact BufCell.read_init_w128 src dqSrc bs (16 * io3) (by omega) (by omega)
    buf_pure
    buf_store 4; · exact BufCell.write_uninit_zero_eq (dst + 48#64) .w128 _
    buf_ret
    refine ⟨⟨[], rfl⟩, ?_⟩
    simp only [val_encodeLE_w128,
      leBytes128_word128OfBytesLE_eq_readSlice (by omega : 16 * io0 + 16 ≤ bs.length),
      leBytes128_word128OfBytesLE_eq_readSlice (by omega : 16 * io1 + 16 ≤ bs.length),
      leBytes128_word128OfBytesLE_eq_readSlice (by omega : 16 * io2 + 16 ≤ bs.length),
      leBytes128_word128OfBytesLE_eq_readSlice (by omega : 16 * io3 + 16 ≤ bs.length), c]
  have h8 : ∀ (b2 : Bool), b2 = !b_c2 →
      BufReaches pfn symAddr ab 0#64 Stop 8
        [.int .w64 dst, .bool b2, .int .w64 (src + BitVec.ofNat 64 (16 * ia1)),
         .int .w64 (src + BitVec.ofNat 64 (16 * ia0)),
         .int .w64 (src + BitVec.ofNat 64 (16 * ib0)),
         .int .w64 (src + BitVec.ofNat 64 (16 * ib1)),
         .int .w64 (if b_c1 then 1#64 else 0#64)] [] m0 := fun b2 hb2 => by
    buf_enter; buf_pure
    have hb2_val : (if b2 then 0#32 else 1#32).zeroExtend 64 = (if b_c2 then 1#64 else 0#64) := by
      rw [hb2]; cases b_c2 <;> decide
    have him1_eq : (if b_c1 then src + BitVec.ofNat 64 (16 * ia0)
        else if b_c2 then src + BitVec.ofNat 64 (16 * ib0)
        else src + BitVec.ofNat 64 (16 * ia1)) = src + BitVec.ofNat 64 (16 * im1) := by
      dsimp only [im1]; cases b_c1 <;> cases b_c2 <;> rfl
    have him2_eq : (if b_c2 then src + BitVec.ofNat 64 (16 * ib1)
        else if b_c1 then src + BitVec.ofNat 64 (16 * ia1)
        else src + BitVec.ofNat 64 (16 * ib0)) = src + BitVec.ofNat 64 (16 * im2) := by
      dsimp only [im2]; cases b_c1 <;> cases b_c2 <;> rfl
    have hsel_m1 : (if ((if b_c1 then 1#64 else 0#64).truncate 32 != 0#32)
        then src + BitVec.ofNat 64 (16 * ia0)
        else if ((if b2 then 0#32 else 1#32) != 0#32)
        then src + BitVec.ofNat 64 (16 * ib0)
        else src + BitVec.ofNat 64 (16 * ia1)) = src + BitVec.ofNat 64 (16 * im1) := by
      rw [hb2, ← him1_eq]; cases b_c1 <;> cases b_c2 <;> simp
    have hsel_m2 : (if ((if b2 then 0#32 else 1#32) != 0#32)
        then src + BitVec.ofNat 64 (16 * ib1)
        else if ((if b_c1 then 1#64 else 0#64).truncate 32 != 0#32)
        then src + BitVec.ofNat 64 (16 * ia1)
        else src + BitVec.ofNat 64 (16 * ib0)) = src + BitVec.ofNat 64 (16 * im2) := by
      rw [hb2, ← him2_eq]; cases b_c1 <;> cases b_c2 <;> simp
    buf_load 0
    · rw [hsel_m1]; exact BufCell.read_init_w32 src dqSrc bs (16 * im1) (by omega) (by omega)
    buf_load 0
    · rw [hsel_m2]; exact BufCell.read_init_w32 src dqSrc bs (16 * im2) (by omega) (by omega)
    buf_pure; buf_branch
    · rename_i hne
      have hne' : (e im2).1 ≠ (e im1).1 := by simpa [e, decodeU32UsizeAt] using hne
      rw [hb2_val, hsel_m1, hsel_m2]
      simpa only [e, decodeU32UsizeAt] using h10 _ (uge_bvLex_ne (e im2) (e im1) hne')
    · rename_i heq
      have heq' : (e im2).1 = (e im1).1 := by simpa [e, decodeU32UsizeAt] using heq
      buf_enter; buf_pure; rw [hsel_m1, hsel_m2, ptr_add_add]
      buf_load 0; · exact BufCell.read_init_w64 src dqSrc bs (16 * im2 + 8) (by omega) (by omega)
      buf_pure; rw [ptr_add_add]
      buf_load 0; · exact BufCell.read_init_w64 src dqSrc bs (16 * im1 + 8) (by omega) (by omega)
      buf_pure
      rw [hb2_val]
      simpa only [e, decodeU32UsizeAt] using h10 _ (uge_bvLex_eq (e im2) (e im1) heq')
  have h6 : ∀ (b1 : Bool), b1 = !b_c1 →
      BufReaches pfn symAddr ab 0#64 Stop 6
        [.int .w64 dst, .bool b1, .int .w64 (src + BitVec.ofNat 64 (16 * ia1)),
         .int .w64 (src + BitVec.ofNat 64 (16 * ia0)),
         .int .w64 (src + BitVec.ofNat 64 (16 * ib0)),
         .int .w64 (src + BitVec.ofNat 64 (16 * ib1))] [] m0 := fun b1 hb1 => by
    buf_enter
    buf_load 0; · exact BufCell.read_init_w32 src dqSrc bs (16 * ib1) (by omega) (by omega)
    buf_load 0; · exact BufCell.read_init_w32 src dqSrc bs (16 * ia1) (by omega) (by omega)
    buf_pure
    have hb1_val : (if b1 then 0#32 else 1#32).zeroExtend 64 = (if b_c1 then 1#64 else 0#64) := by
      rw [hb1]; cases b_c1 <;> decide
    buf_branch
    · rename_i hne
      have hne' : (e ib1).1 ≠ (e ia1).1 := by simpa [e, decodeU32UsizeAt] using hne
      simpa [e, decodeU32UsizeAt, hb1_val] using h8 _ (uge_bvLex_ne (e ib1) (e ia1) hne')
    · rename_i heq
      have heq' : (e ib1).1 = (e ia1).1 := by simpa [e, decodeU32UsizeAt] using heq
      buf_enter; buf_pure; rw [ptr_add_add]
      buf_load 0; · exact BufCell.read_init_w64 src dqSrc bs (16 * ib1 + 8) (by omega) (by omega)
      buf_pure; rw [ptr_add_add]
      buf_load 0; · exact BufCell.read_init_w64 src dqSrc bs (16 * ia1 + 8) (by omega) (by omega)
      buf_pure
      simpa [e, decodeU32UsizeAt, hb1_val] using h8 _ (uge_bvLex_eq (e ib1) (e ia1) heq')
  have h4 : ∀ (bB : Bool), bB = !@decide (ord.lt (e 3) (e 2)) (ord.decLt _ _) →
      BufReaches pfn symAddr ab 0#64 Stop 4
        [.int .w64 src, .int .w64 dst, .bool bB,
         .int .w64 (if ord.lt (e 1) (e 0) then 1#64 else 0#64)] [] m0 := fun bB hbB => by
    buf_enter; buf_pure
    have h_a0 : src + (((if ord.lt (e 1) (e 0) then 1#64 else 0#64).truncate 32).zeroExtend 64 <<< 4) =
        src + BitVec.ofNat 64 (16 * ia0) := by
      dsimp only [ia0]; by_cases h : ord.lt (e 1) (e 0) <;> simp [h]
    have h_a1 : src + (((((if ord.lt (e 1) (e 0) then 1#64 else 0#64).truncate 32) ^^^ 1#32)).zeroExtend 64 <<< 4) =
        src + BitVec.ofNat 64 (16 * ia1) := by
      dsimp only [ia1]; by_cases h : ord.lt (e 1) (e 0) <;> simp [h]
    have h_b0 : src + (if ((if bB then 0#32 else 1#32) != 0#32) then 48#64 else 32#64) =
        src + BitVec.ofNat 64 (16 * ib0) := by
      rw [hbB]; dsimp only [ib0]; by_cases h : ord.lt (e 3) (e 2) <;> simp [h]
    have h_b1 : src + (if ((if bB then 0#32 else 1#32) != 0#32) then 32#64 else 48#64) =
        src + BitVec.ofNat 64 (16 * ib1) := by
      rw [hbB]; dsimp only [ib1]; by_cases h : ord.lt (e 3) (e 2) <;> simp [h]
    buf_load 0
    · rw [h_a0]; exact BufCell.read_init_w32 src dqSrc bs (16 * ia0) (by omega) (by omega)
    buf_pure
    buf_load 0
    · rw [h_b0]; exact BufCell.read_init_w32 src dqSrc bs (16 * ib0) (by omega) (by omega)
    buf_pure; buf_branch
    · rename_i hne
      have hne' : (e ib0).1 ≠ (e ia0).1 := by simpa [e, decodeU32UsizeAt] using hne
      rw [h_a0, h_a1, h_b0, h_b1]
      simpa only [e, decodeU32UsizeAt] using h6 _ (uge_bvLex_ne (e ib0) (e ia0) hne')
    · rename_i heq
      have heq' : (e ib0).1 = (e ia0).1 := by simpa [e, decodeU32UsizeAt] using heq
      buf_enter; buf_pure; rw [h_a0, h_b0, ptr_add_add]
      buf_load 0; · exact BufCell.read_init_w64 src dqSrc bs (16 * ib0 + 8) (by omega) (by omega)
      buf_pure; rw [ptr_add_add]
      buf_load 0; · exact BufCell.read_init_w64 src dqSrc bs (16 * ia0 + 8) (by omega) (by omega)
      buf_pure
      rw [h_a1, h_b1]
      simpa only [e, decodeU32UsizeAt] using h6 _ (uge_bvLex_eq (e ib0) (e ia0) heq')
  have h2 : ∀ (bA : Bool), bA = !@decide (ord.lt (e 1) (e 0)) (ord.decLt _ _) →
      BufReaches pfn symAddr ab 0#64 Stop 2 [.int .w64 src, .int .w64 dst, .bool bA] [] m0 :=
    fun bA hbA => by
    buf_enter; buf_pure
    buf_load 0; · exact BufCell.read_init_w32 src dqSrc bs 48 (by omega) (by omega)
    buf_pure
    buf_load 0; · exact BufCell.read_init_w32 src dqSrc bs 32 (by omega) (by omega)
    buf_pure
    have hbA_val : (if bA then 0#32 else 1#32).zeroExtend 64 =
        (if ord.lt (e 1) (e 0) then 1#64 else 0#64) := by
      rw [hbA]; by_cases h : ord.lt (e 1) (e 0) <;> simp [h]
    buf_branch
    · rename_i hne
      have hne' : (e 3).1 ≠ (e 2).1 := by simpa [e, decodeU32UsizeAt] using hne
      simpa [e, decodeU32UsizeAt, hbA_val] using h4 _ (uge_bvLex_ne (e 3) (e 2) hne')
    · rename_i heq
      have heq' : (e 3).1 = (e 2).1 := by simpa [e, decodeU32UsizeAt] using heq
      buf_enter; buf_pure
      buf_load 0; · exact BufCell.read_init_w64 src dqSrc bs 56 (by omega) (by omega)
      buf_pure
      buf_load 0; · exact BufCell.read_init_w64 src dqSrc bs 40 (by omega) (by omega)
      buf_pure
      simpa [e, decodeU32UsizeAt, hbA_val] using h4 _ (uge_bvLex_eq (e 3) (e 2) heq')
  buf_enter; buf_pure
  buf_load 0; · exact BufCell.read_init_w32 src dqSrc bs 16 (by omega) (by omega)
  buf_load 0; · simpa using BufCell.read_init_w32 src dqSrc bs 0 (by omega) (by omega)
  buf_pure; buf_branch
  · rename_i hne
    have hne' : (e 1).1 ≠ (e 0).1 := by simpa [e, decodeU32UsizeAt] using hne
    simpa [e, decodeU32UsizeAt] using h2 _ (uge_bvLex_ne (e 1) (e 0) hne')
  · rename_i heq
    have heq' : (e 1).1 = (e 0).1 := by simpa [e, decodeU32UsizeAt] using heq
    buf_enter; buf_pure
    buf_load 0; · exact BufCell.read_init_w64 src dqSrc bs 24 (by omega) (by omega)
    buf_pure
    buf_load 0; · exact BufCell.read_init_w64 src dqSrc bs 8 (by omega) (by omega)
    buf_pure
    simpa [e, decodeU32UsizeAt] using h2 _ (uge_bvLex_eq (e 1) (e 0) heq')

private theorem ruststd_sort4_stable_u32_usize_canon_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (srcBs : List (BitVec 8)) (mcs : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded sort4StableU32UsizeCanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded sort4StableU32UsizeCanonAtom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr sort4StableU32UsizeCanonAtom.id)
      (sort4StableU32UsizeSpec dq srcBs mcs) := by
  let env0 := Arm64EnvCtx.empty (fun _ => 0#64) sort4StableU32Usize_ccTable
  have hLower := sort4StableU32Usize_lowerSound onExit pl ctx env0 hCode hVen
  have hCcEq : sort4StableU32Usize_cc = aapcs64CallConv 2 0 0 0 false := rfl
  have hStackEq : sort4StableU32Usize_hints.frameSize + sort4StableU32Usize_hints.maxCalleeStack = 0 := rfl
  rw [hCcEq, hStackEq] at hLower
  refine fnSpecAt_of_callSpec_funcIR_buf_noTpidr (ccId := 0) (nArgs := 2) (nRets := 0)
    (sn := mcs) (stackNeed := 0) (plan := Mem2RegPlan.empty)
    (checkMem2Reg_empty _) rfl rfl (Nat.zero_le mcs) hLower ?_
  intro args ab
  dsimp only [V4CallSpec.ofCallSpecExact, ProofLib.Arm64.V4.Bridges.mkV4GprSpec]
  refine Entails.trans matchGprList_2_elim ?_
  refine sepExists_elim fun src => sepExists_elim fun dst => pure_sepConj_elim_left fun hArgs => ?_
  subst hArgs
  dsimp only [sort4StableU32UsizeSpec, CallSpec.fn2_void, List.map]
  refine pure_sepConj_elim_left fun hLen => ?_
  rcases sort4StableU32Usize_buf_ok env0.symAddr ab src dst dq srcBs hLen with
    ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, hSorted, hReach⟩
  refine bufWitness_intro
    (m₀ := [.init src dq srcBs, .uninit dst 16, .uninit (dst + 16#64) 16,
            .uninit (dst + 32#64) 16, .uninit (dst + 48#64) 16])
    (m₁ := [.init src dq srcBs, .init dst .full c0, .init (dst + 16#64) .full c1,
            .init (dst + 32#64) .full c2, .init (dst + 48#64) .full c3])
    (F := emp) (rets := []) hReach ?_ ?_
  · rw [ptsToUninit_split4 dst]
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_uninit, interpBufMem_arm64_nil]
    sep_perm
  · simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil,
      ProofLib.Arm64.V4.Bridges.matchGprList]
    have hMerge := ptsTo_merge4 dst hc0 hc1 hc2 hc3
    refine Entails.trans (by sep_perm :
      (ptsTo src dq srcBs ∗ ptsTo dst .full c0 ∗ ptsTo (dst + 16#64) .full c1 ∗
        ptsTo (dst + 32#64) .full c2 ∗ ptsTo (dst + 48#64) .full c3 ∗ emp) ∗ emp ⊢
      ptsTo src dq srcBs ∗ (ptsTo dst .full c0 ∗ ptsTo (dst + 16#64) .full c1 ∗
        ptsTo (dst + 32#64) .full c2 ∗ ptsTo (dst + 48#64) .full c3)) ?_
    rw [hMerge]
    refine sepConj_mono (.refl _) ?_
    refine Entails.trans ?_ (sepExists_intro _ (c0 ++ c1 ++ c2 ++ c3))
    exact pure_sepConj_intro_left ⟨by simp [hc0, hc1, hc2, hc3], hSorted⟩ (.refl _)

/-- Placement-generic `FnSpecAt` template for any `CodeAtom` matching `isSort4StableU32UsizeAtom`. -/
public theorem ruststd_sort4_stable_u32_usize_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (hMatch : isSort4StableU32UsizeAtom atom = true)
    (dq : Dfrac) (srcBs : List (BitVec 8)) (mcs : Nat := 0)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) (sort4StableU32UsizeSpec dq srcBs mcs) := by
  have hM : atom.bytes = sort4StableU32UsizeCanonAtom.bytes ∧
      atom.relocs = [] ∧ Nat.max atom.align 4 % 4 = 0 := by
    unfold isSort4StableU32UsizeAtom isZeroRelocSortAtom at hMatch
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hMatch
    exact ⟨hMatch.1.1, hMatch.1.2, hMatch.2⟩
  let idMap := ipnsortIdMap1 canonSort4StableU32UsizeAtomId atom.id
  let pl' : LinkPlacement := pullPlacement0 pl idMap id
  have hIdSelf : atom.id = idMap sort4StableU32UsizeCanonAtom.id := by
    change atom.id = ipnsortIdMap1 canonSort4StableU32UsizeAtomId atom.id
      canonSort4StableU32UsizeAtomId
    simp [ipnsortIdMap1]
  have hRels : atom.relocs = sort4StableU32UsizeCanonAtom.relocs.map (remapReloc0 idMap id) := by
    rw [hM.2.1]; rfl
  have hCode' : ctx ⊢ CodeAtomLoaded sort4StableU32UsizeCanonAtom pl' :=
    Entails.trans hCode
      (codeAtomLoaded_of_retag0_match hIdSelf rfl hM.2.2 hM.1 hRels rfl)
  have hVen' : ctx ⊢ AtomVeneersLoaded sort4StableU32UsizeCanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_retag0 hIdSelf hRels)
  have hRes := ruststd_sort4_stable_u32_usize_canon_fnSpecAt (onExit := onExit) (pl := pl')
    dq srcBs mcs hCode' hVen'
  simpa [pl', pullPlacement0_atomAddr, ← hIdSelf] using hRes

/-- Placement-generic `AbiCallOk` wrapper for any `CodeAtom` matching `isSort4StableU32UsizeAtom`. -/
public theorem ruststd_sort4_stable_u32_usize_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (hMatch : isSort4StableU32UsizeAtom atom = true)
    (dq : Dfrac) (srcBs : List (BitVec 8)) (mcs : Nat := 0)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (sort4StableU32UsizeSpec dq srcBs mcs).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_sort4_stable_u32_usize_fnSpecAt atom hMatch dq srcBs mcs hCode hVen)

end VerifiedLibraries.RustStd.Sort
