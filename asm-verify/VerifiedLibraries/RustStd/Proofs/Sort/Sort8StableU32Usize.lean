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
import VerifiedLibraries.RustStd.Generated.Sort.Sort8StableU32UsizeDecomp

/-!
# ProofLib V5 Machine-Code Proof for Rust 1.98.1 `sort8_stable<(u32, usize)>`

Proves placement-generic `FnSpecAt` and `AbiCallOk` contracts for any AArch64 `CodeAtom` matching
`isSort8StableU32UsizeAtom` (`core::slice::sort::shared::smallsort::sort8_stable` on 16-byte
`(u32, usize)` pairs under lexicographic `PartialOrd::lt`).

After two `sort4_stable` calls sort the two 4-element halves into `scratch`, the bidirectional
8-element merge is proved in Tier-1 `BufReaches` over `sort8StableU32Usize_l2` using
`merge8_bidir_ok`, showing that the forward and backward merge pointers meet so the cold
`panic_on_ord_violation` branch is dead. Transported onto any matching atom via `pullPlacement0`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Generated.Sort.Sort8StableU32UsizeDecomp

private theorem decodeU32UsizeAt_readSlice {bs : List (BitVec 8)} {k : Nat}
    (hk : 16 * k + 16 ≤ bs.length) :
    decodeU32UsizeAt (readSlice bs (16 * k) 16) 0 = decodeU32UsizeAt bs k := by
  simp only [decodeU32UsizeAt, Nat.mul_zero, Nat.zero_add,
    word32OfBytesLE_readSlice (by omega : 0 + 4 ≤ 16) hk,
    word64OfBytesLE_readSlice (by omega : 8 + 8 ≤ 16) hk, Nat.add_zero]

private theorem ptr_add_shift4_ite (p : BitVec 64) (k : Nat) (b : Bool) :
    p + BitVec.ofNat 64 (16 * k) + (((if b then 1#64 else 0#64).truncate 32).zeroExtend 64 <<< 4) =
      p + BitVec.ofNat 64 (16 * (if b then k + 1 else k)) := by
  cases b
  · simp
  · simp only [↓reduceIte]
    rw [show ((1#64 : BitVec 64).truncate 32).zeroExtend 64 <<< 4 = BitVec.ofNat 64 16 by decide,
      ptr_add_add]
    congr 2

private theorem ptr_add_shift4_ite32 (p : BitVec 64) (k : Nat) (hk : 1 ≤ k) (b : Bool) :
    p + BitVec.ofNat 64 (16 * (k - 1)) + ((if !b then 0#32 else 1#32).zeroExtend 64 <<< 4) =
      p + BitVec.ofNat 64 (16 * (if b then k else k - 1)) := by
  cases b
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [show (1#32 : BitVec 32).zeroExtend 64 <<< 4 = BitVec.ofNat 64 16 by decide, ptr_add_add]
    congr 2; omega

private theorem ptr_add_zext_shift4_ite32 (p : BitVec 64) (k : Nat) (b : Bool) :
    p + BitVec.ofNat 64 (16 * k) + ((if !b then 0#32 else 1#32).zeroExtend 64 <<< 4) =
      p + BitVec.ofNat 64 (16 * (if b then k + 1 else k)) := by
  cases b
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [show (1#32 : BitVec 32).zeroExtend 64 <<< 4 = BitVec.ofNat 64 16 by decide, ptr_add_add]
    congr 2

private theorem ptr_add_xor1_shift4_ite32 (p : BitVec 64) (k : Nat) (b : Bool) :
    p + BitVec.ofNat 64 (16 * k) + ((((if !b then 0#32 else 1#32) ^^^ 1#32).zeroExtend 64) <<< 4) =
      p + BitVec.ofNat 64 (16 * (if b then k else k + 1)) := by
  cases b
  · simp only [Bool.not_false, ↓reduceIte]
    rw [show ((0#32 ^^^ 1#32 : BitVec 32).zeroExtend 64) <<< 4 = BitVec.ofNat 64 16 by decide,
      ptr_add_add]
    congr 2
  · simp

private theorem ptr_add_ashr_shift4_ite32 (p : BitVec 64) (k : Nat) (hk : 2 ≤ k) (b : Bool) :
    p + BitVec.ofNat 64 (16 * (k - 1)) +
        ((((if !b then 0#32 else 1#32).zeroExtend 64 <<< 63).sshiftRight 63) <<< 4) =
      p + BitVec.ofNat 64 (16 * ((if b then k - 1 else k) - 1)) := by
  cases b
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [show (((1#32 : BitVec 32).zeroExtend 64 <<< 63).sshiftRight 63) <<< 4 =
        -(BitVec.ofNat 64 16) by decide]
    rw [BitVec.add_assoc, ← BitVec.sub_eq_add_neg, ofNat64_sub_ofNat (by omega)]
    congr 1; congr 1; omega

private theorem ptr_add_ashr_shift4_add16_ite32 (p : BitVec 64) (k : Nat) (hk : 1 ≤ k) (b : Bool) :
    p + BitVec.ofNat 64 (16 * (k - 1)) +
        ((((if !b then 0#32 else 1#32).zeroExtend 64 <<< 63).sshiftRight 63) <<< 4) + 16#64 =
      p + BitVec.ofNat 64 (16 * (if b then k - 1 else k)) := by
  cases b
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    rw [show (((0#32 : BitVec 32).zeroExtend 64 <<< 63).sshiftRight 63) <<< 4 = 0#64 by decide,
      BitVec.add_zero]
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ptr_add_add]
    congr 1; congr 1; omega
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [show (((1#32 : BitVec 32).zeroExtend 64 <<< 63).sshiftRight 63) <<< 4 = -(16#64) by decide]
    bv_solve

private theorem ptr_add_shift4_sub16_ite32 (p : BitVec 64) (k : Nat) (hk : 2 ≤ k) (b : Bool) :
    p + BitVec.ofNat 64 (16 * (k - 1)) +
        ((if !b then 0#32 else 1#32).zeroExtend 64 <<< 4) - 16#64 =
      p + BitVec.ofNat 64 (16 * ((if b then k else k - 1) - 1)) := by
  cases b
  · simp only [Bool.not_false, ↓reduceIte]
    rw [show (0#32 : BitVec 32).zeroExtend 64 <<< 4 = 0#64 by decide]
    have h16 : BitVec.ofNat 64 (16 * (k - 1)) = BitVec.ofNat 64 (16 * (k - 1 - 1)) + 16#64 := by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ofNat64_add_ofNat]
      congr 1; omega
    rw [h16]; bv_solve
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [show (1#32 : BitVec 32).zeroExtend 64 <<< 4 = 16#64 by decide]
    bv_solve

private theorem ptr_sel_ite_nat (p : BitVec 64) (a b : Nat) (c : Bool) :
    (if ((if !c then 0#32 else 1#32) != 0#32) then p + BitVec.ofNat 64 (16 * a)
     else p + BitVec.ofNat 64 (16 * b)) =
      p + BitVec.ofNat 64 (16 * (if c then a else b)) := by
  cases c <;> simp

private theorem sort8_merge_buf_hi (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (dst scr : BitVec 64) (bs : List (BitVec 8)) (hbl : bs.length = 128)
    (ui0 ui1 ui2 ui3 di0 di1 di2 di3 l2 r2 l3 r3 l4 r4 rl2 rr2 rl3 rr3 rl4 rr4 : Nat)
    (bu2 bu3 bd2 bd3 : Bool)
    (_hbu2_def : bu2 = @decide ((bvLexOrd 32 64).lt (decodeU32UsizeAt bs r2) (decodeU32UsizeAt bs l2)) ((bvLexOrd 32 64).decLt _ _))
    (hui2_def : ui2 = if bu2 then r2 else l2)
    (hl3_def : l3 = if bu2 then l2 else l2 + 1)
    (hr3_def : r3 = if bu2 then r2 + 1 else r2)
    (hbd2_def : bd2 = @decide ((bvLexOrd 32 64).lt (decodeU32UsizeAt bs (rr2 - 1)) (decodeU32UsizeAt bs (rl2 - 1))) ((bvLexOrd 32 64).decLt _ _))
    (hdi2_def : di2 = if bd2 then rl2 - 1 else rr2 - 1)
    (hrl3_def : rl3 = if bd2 then rl2 - 1 else rl2)
    (hrr3_def : rr3 = if bd2 then rr2 else rr2 - 1)
    (hbu3_def : bu3 = @decide ((bvLexOrd 32 64).lt (decodeU32UsizeAt bs r3) (decodeU32UsizeAt bs l3)) ((bvLexOrd 32 64).decLt _ _))
    (hui3_def : ui3 = if bu3 then r3 else l3)
    (hl4_def : l4 = if bu3 then l3 else l3 + 1)
    (hr4_def : r4 = if bu3 then r3 + 1 else r3)
    (hbd3_def : bd3 = @decide ((bvLexOrd 32 64).lt (decodeU32UsizeAt bs (rr3 - 1)) (decodeU32UsizeAt bs (rl3 - 1))) ((bvLexOrd 32 64).decLt _ _))
    (hdi3_def : di3 = if bd3 then rl3 - 1 else rr3 - 1)
    (hrl4_def : rl4 = if bd3 then rl3 - 1 else rl3)
    (hrr4_def : rr4 = if bd3 then rr3 else rr3 - 1)
    (_hl2 : l2 ≤ 4) (_hr2_lo : 4 ≤ r2) (_hr2_hi : r2 ≤ 8)
    (hl3 : l3 ≤ 4) (_hr3_lo : 4 ≤ r3) (hr3_hi : r3 ≤ 8)
    (hui2 : ui2 < 8) (hui3 : ui3 < 8) (_hl2_lt : l2 < 4) (_hr2_lt : r2 < 8) (hl3_lt : l3 < 4) (hr3_lt : r3 < 8)
    (hrl2_lo : 2 ≤ rl2) (hrl2_hi : rl2 ≤ 4) (hrr2_lo : 5 ≤ rr2) (hrr2_hi : rr2 ≤ 8)
    (hrl3_lo : 1 ≤ rl3) (hrl3_hi : rl3 ≤ 4) (hrr3_lo : 5 ≤ rr3) (hrr3_hi : rr3 ≤ 8)
    (hdi2 : di2 < 8) (hdi3 : di3 < 8)
    (hl4_eq_rl4 : l4 = rl4) (hr4_eq_rr4 : r4 = rr4)
    (v0 v1 : Val) (bu2_flag : Bool) (hbu2 : bu2_flag = !bu2) :
    let c k := readSlice bs (16 * k) 16
    let Stop (out : StepOutcome) (m' : BufMem) : Prop :=
      (∃ rv nrs, out = .ret [rv] nrs) ∧
      m' = [.init scr .full bs,
            .init dst .full (c ui0), .init (dst + 16#64) .full (c ui1),
            .init (dst + 32#64) .full (c ui2), .init (dst + 48#64) .full (c ui3),
            .init (dst + 64#64) .full (c di3), .init (dst + 80#64) .full (c di2),
            .init (dst + 96#64) .full (c di1), .init (dst + 112#64) .full (c di0)]
    BufReaches (promoteFn sort8StableU32Usize_l2 Mem2RegPlan.empty) symAddr ab 0#64 Stop 10
      [v0, v1, .int .w64 dst, .bool bu2_flag,
       .int .w64 (scr + BitVec.ofNat 64 (16 * r2)), .int .w64 (scr + BitVec.ofNat 64 (16 * l2)),
       .int .w64 (scr + BitVec.ofNat 64 (16 * (rl2 - 1))),
       .int .w64 (scr + BitVec.ofNat 64 (16 * (rr2 - 1)))] []
      [.init scr .full bs, .init dst .full (c ui0), .init (dst + 16#64) .full (c ui1),
       .uninit (dst + 32#64) 16, .uninit (dst + 48#64) 16, .uninit (dst + 64#64) 16,
       .uninit (dst + 80#64) 16, .init (dst + 96#64) .full (c di1),
       .init (dst + 112#64) .full (c di0)] := by
  intro c Stop
  let pfn := promoteFn sort8StableU32Usize_l2 Mem2RegPlan.empty
  let s k := decodeU32UsizeAt bs k
  let m5 : BufMem := [.init scr .full bs, .init dst .full (c ui0), .init (dst + 16#64) .full (c ui1),
    .init (dst + 32#64) .full (c ui2), .uninit (dst + 48#64) 16, .uninit (dst + 64#64) 16,
    .uninit (dst + 80#64) 16, .init (dst + 96#64) .full (c di1), .init (dst + 112#64) .full (c di0)]
  let m6 : BufMem := [.init scr .full bs, .init dst .full (c ui0), .init (dst + 16#64) .full (c ui1),
    .init (dst + 32#64) .full (c ui2), .uninit (dst + 48#64) 16, .uninit (dst + 64#64) 16,
    .init (dst + 80#64) .full (c di2), .init (dst + 96#64) .full (c di1), .init (dst + 112#64) .full (c di0)]
  let m7 : BufMem := [.init scr .full bs, .init dst .full (c ui0), .init (dst + 16#64) .full (c ui1),
    .init (dst + 32#64) .full (c ui2), .init (dst + 48#64) .full (c ui3), .uninit (dst + 64#64) 16,
    .init (dst + 80#64) .full (c di2), .init (dst + 96#64) .full (c di1), .init (dst + 112#64) .full (c di0)]
  have h16 : ∀ (v0 v1 : Val) (bd3_flag : Bool), bd3_flag = !bd3 →
      BufReaches pfn symAddr ab 0#64 Stop 16
        [v0, v1, .int .w64 dst, .bool bd3_flag,
         .int .w64 (scr + BitVec.ofNat 64 (16 * r3)),
         .int .w64 (scr + BitVec.ofNat 64 (16 * (rr3 - 1))),
         .int .w64 (scr + BitVec.ofNat 64 (16 * (rl3 - 1))),
         .int .w64 (if bu3 then 1#64 else 0#64),
         .int .w64 (scr + BitVec.ofNat 64 (16 * l4))] [] m7 := fun v0 v1 bd3_flag hbd3 => by
    buf_enter; buf_pure
    have hrl4_eq : scr + BitVec.ofNat 64 (16 * (rl3 - 1)) +
        ((((if bd3_flag then 0#32 else 1#32).zeroExtend 64 <<< 63).sshiftRight 63) <<< 4) + 16#64 =
        scr + BitVec.ofNat 64 (16 * rl4) := by
      rw [hbd3, hrl4_def]; exact ptr_add_ashr_shift4_add16_ite32 scr rl3 (by omega) bd3
    buf_load 0
    · rw [hbd3, ptr_sel_ite_nat]
      exact BufCell.read_init_w128 scr .full bs (16 * (if bd3 then rl3 - 1 else rr3 - 1))
        (by omega) (by omega)
    buf_pure
    buf_store 5; · exact BufCell.write_uninit_zero_eq (dst + 64#64) .w128 _
    buf_pure
    have hm8_eq : Val.encodeLE .w128 (.v128 (Arm64.word128OfBytesLE bs (16 * (if bd3 then rl3 - 1 else rr3 - 1)))) = c di3 := by
      rw [← hdi3_def, val_encodeLE_w128, leBytes128_word128OfBytesLE_eq_readSlice (by omega)]
    rw [hm8_eq, hrl4_eq, hl4_eq_rl4]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    buf_enter
    refine BufFuncMReaches.undef fun _ _ => ?_
    buf_pure
    have hrr4_eq : scr + BitVec.ofNat 64 (16 * r3) +
        (((if bu3 then 1#64 else 0#64).truncate 32).zeroExtend 64 <<< 4) =
        scr + BitVec.ofNat 64 (16 * r4) := by
      rw [hr4_def]; exact ptr_add_shift4_ite scr r3 bu3
    have hrr4_eq2 : scr + BitVec.ofNat 64 (16 * (rr3 - 1)) +
        ((if bd3_flag then 0#32 else 1#32).zeroExtend 64 <<< 4) =
        scr + BitVec.ofNat 64 (16 * rr4) := by
      rw [hbd3, hrr4_def]; exact ptr_add_shift4_ite32 scr rr3 (by omega) bd3
    rw [hrr4_eq, hrr4_eq2, hr4_eq_rr4]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    buf_enter; buf_ret; exact ⟨⟨_, [], rfl⟩, rfl⟩
  have h14 : ∀ (v0 v1 : Val) (bu3_flag : Bool), bu3_flag = !bu3 →
      BufReaches pfn symAddr ab 0#64 Stop 14
        [v0, v1, .int .w64 dst, .bool bu3_flag,
         .int .w64 (scr + BitVec.ofNat 64 (16 * r3)),
         .int .w64 (scr + BitVec.ofNat 64 (16 * (rr3 - 1))),
         .int .w64 (scr + BitVec.ofNat 64 (16 * (rl3 - 1))),
         .int .w64 (scr + BitVec.ofNat 64 (16 * l3))] [] m6 := fun v0 v1 bu3_flag hbu3 => by
    buf_enter; buf_pure
    have hl4_eq : scr + BitVec.ofNat 64 (16 * l3) +
        ((((if bu3_flag then 0#32 else 1#32) ^^^ 1#32).zeroExtend 64) <<< 4) =
        scr + BitVec.ofNat 64 (16 * l4) := by
      rw [hbu3, hl4_def]; exact ptr_add_xor1_shift4_ite32 scr l3 bu3
    have hbu3_val : (if bu3_flag then 0#32 else 1#32).zeroExtend 64 =
        (if bu3 then 1#64 else 0#64) := by
      rw [hbu3]; cases bu3 <;> decide
    buf_load 0
    · rw [hbu3, ptr_sel_ite_nat]
      exact BufCell.read_init_w128 scr .full bs (16 * (if bu3 then r3 else l3)) (by omega) (by omega)
    buf_pure
    buf_store 4; · exact BufCell.write_uninit_zero_eq (dst + 48#64) .w128 _
    have hm7_eq : Val.encodeLE .w128 (.v128 (Arm64.word128OfBytesLE bs (16 * (if bu3 then r3 else l3)))) = c ui3 := by
      rw [← hui3_def, val_encodeLE_w128, leBytes128_word128OfBytesLE_eq_readSlice (by omega)]
    rw [hm7_eq]
    buf_load 0; · exact BufCell.read_init_w32 scr .full bs (16 * (rr3 - 1)) (by omega) (by omega)
    buf_load 0; · exact BufCell.read_init_w32 scr .full bs (16 * (rl3 - 1)) (by omega) (by omega)
    buf_pure; buf_branch
    · rename_i hne
      have hne' : (s (rr3 - 1)).1 ≠ (s (rl3 - 1)).1 := by simpa [s, decodeU32UsizeAt] using hne
      rw [hl4_eq, hbu3_val]
      exact h16 _ _ _ (by rw [hbd3_def]; simpa [s, decodeU32UsizeAt] using uge_bvLex_ne (s (rr3 - 1)) (s (rl3 - 1)) hne')
    · rename_i heq
      have heq' : (s (rr3 - 1)).1 = (s (rl3 - 1)).1 := by simpa [s, decodeU32UsizeAt] using heq
      buf_enter; refine BufFuncMReaches.undef fun _ _ => ?_
      buf_pure; rw [ptr_add_add]
      buf_load 0; · exact BufCell.read_init_w64 scr .full bs (16 * (rr3 - 1) + 8) (by omega) (by omega)
      buf_pure; rw [ptr_add_add]
      buf_load 0; · exact BufCell.read_init_w64 scr .full bs (16 * (rl3 - 1) + 8) (by omega) (by omega)
      buf_pure
      rw [hl4_eq, hbu3_val]
      exact h16 _ _ _ (by rw [hbd3_def]; simpa [s, decodeU32UsizeAt] using uge_bvLex_eq (s (rr3 - 1)) (s (rl3 - 1)) heq')
  have h12 : ∀ (v0 v1 : Val) (bd2_flag : Bool), bd2_flag = !bd2 →
      BufReaches pfn symAddr ab 0#64 Stop 12
        [v0, v1, .int .w64 dst, .bool bd2_flag,
         .int .w64 (scr + BitVec.ofNat 64 (16 * r3)),
         .int .w64 (scr + BitVec.ofNat 64 (16 * (rl2 - 1))),
         .int .w64 (scr + BitVec.ofNat 64 (16 * (rr2 - 1))),
         .int .w64 (scr + BitVec.ofNat 64 (16 * l3))] [] m5 := fun v0 v1 bd2_flag hbd2 => by
    buf_enter; buf_pure
    have hrl3_eq : scr + BitVec.ofNat 64 (16 * (rl2 - 1)) +
        ((((if bd2_flag then 0#32 else 1#32).zeroExtend 64 <<< 63).sshiftRight 63) <<< 4) =
        scr + BitVec.ofNat 64 (16 * (rl3 - 1)) := by
      rw [hbd2, hrl3_def]; exact ptr_add_ashr_shift4_ite32 scr rl2 (by omega) bd2
    have hrr3_eq : scr + BitVec.ofNat 64 (16 * (rr2 - 1)) +
        ((if bd2_flag then 0#32 else 1#32).zeroExtend 64 <<< 4) - 16#64 =
        scr + BitVec.ofNat 64 (16 * (rr3 - 1)) := by
      rw [hbd2, hrr3_def]; exact ptr_add_shift4_sub16_ite32 scr rr2 (by omega) bd2
    buf_load 0
    · rw [hbd2, ptr_sel_ite_nat]
      exact BufCell.read_init_w128 scr .full bs (16 * (if bd2 then rl2 - 1 else rr2 - 1))
        (by omega) (by omega)
    buf_pure
    buf_store 6; · exact BufCell.write_uninit_zero_eq (dst + 80#64) .w128 _
    have hm6_eq : Val.encodeLE .w128 (.v128 (Arm64.word128OfBytesLE bs (16 * (if bd2 then rl2 - 1 else rr2 - 1)))) = c di2 := by
      rw [← hdi2_def, val_encodeLE_w128, leBytes128_word128OfBytesLE_eq_readSlice (by omega)]
    rw [hm6_eq]; buf_pure
    buf_load 0; · exact BufCell.read_init_w32 scr .full bs (16 * r3) (by omega) (by omega)
    buf_load 0; · exact BufCell.read_init_w32 scr .full bs (16 * l3) (by omega) (by omega)
    buf_pure; buf_branch
    · rename_i hne
      have hne' : (s r3).1 ≠ (s l3).1 := by simpa [s, decodeU32UsizeAt] using hne
      rw [hrl3_eq, hrr3_eq]
      exact h14 _ _ _ (by rw [hbu3_def]; simpa [s, decodeU32UsizeAt] using uge_bvLex_ne (s r3) (s l3) hne')
    · rename_i heq
      have heq' : (s r3).1 = (s l3).1 := by simpa [s, decodeU32UsizeAt] using heq
      buf_enter; refine BufFuncMReaches.undef fun _ _ => ?_
      buf_pure; rw [ptr_add_add]
      buf_load 0; · exact BufCell.read_init_w64 scr .full bs (16 * r3 + 8) (by omega) (by omega)
      buf_pure; rw [ptr_add_add]
      buf_load 0; · exact BufCell.read_init_w64 scr .full bs (16 * l3 + 8) (by omega) (by omega)
      buf_pure
      rw [hrl3_eq, hrr3_eq]
      exact h14 _ _ _ (by rw [hbu3_def]; simpa [s, decodeU32UsizeAt] using uge_bvLex_eq (s r3) (s l3) heq')
  buf_enter; buf_pure
  have hr3_eq : scr + BitVec.ofNat 64 (16 * r2) +
      ((if bu2_flag then 0#32 else 1#32).zeroExtend 64 <<< 4) =
      scr + BitVec.ofNat 64 (16 * r3) := by
    rw [hbu2, hr3_def]; exact ptr_add_zext_shift4_ite32 scr r2 bu2
  have hl3_eq : scr + BitVec.ofNat 64 (16 * l2) +
      ((((if bu2_flag then 0#32 else 1#32) ^^^ 1#32).zeroExtend 64) <<< 4) =
      scr + BitVec.ofNat 64 (16 * l3) := by
    rw [hbu2, hl3_def]; exact ptr_add_xor1_shift4_ite32 scr l2 bu2
  buf_load 0
  · rw [hbu2, ptr_sel_ite_nat]
    exact BufCell.read_init_w128 scr .full bs (16 * (if bu2 then r2 else l2)) (by omega) (by omega)
  buf_pure
  buf_store 3; · exact BufCell.write_uninit_zero_eq (dst + 32#64) .w128 _
  have hm5_eq : Val.encodeLE .w128 (.v128 (Arm64.word128OfBytesLE bs (16 * (if bu2 then r2 else l2)))) = c ui2 := by
    rw [← hui2_def, val_encodeLE_w128, leBytes128_word128OfBytesLE_eq_readSlice (by omega)]
  rw [hm5_eq]
  buf_load 0; · exact BufCell.read_init_w32 scr .full bs (16 * (rr2 - 1)) (by omega) (by omega)
  buf_load 0; · exact BufCell.read_init_w32 scr .full bs (16 * (rl2 - 1)) (by omega) (by omega)
  buf_pure; buf_branch
  · rename_i hne
    have hne' : (s (rr2 - 1)).1 ≠ (s (rl2 - 1)).1 := by simpa [s, decodeU32UsizeAt] using hne
    rw [hr3_eq, hl3_eq]
    exact h12 _ _ _ (by rw [hbd2_def]; simpa [s, decodeU32UsizeAt] using uge_bvLex_ne (s (rr2 - 1)) (s (rl2 - 1)) hne')
  · rename_i heq
    have heq' : (s (rr2 - 1)).1 = (s (rl2 - 1)).1 := by simpa [s, decodeU32UsizeAt] using heq
    buf_enter; refine BufFuncMReaches.undef fun _ _ => ?_
    buf_pure; rw [ptr_add_add]
    buf_load 0; · exact BufCell.read_init_w64 scr .full bs (16 * (rr2 - 1) + 8) (by omega) (by omega)
    buf_pure; rw [ptr_add_add]
    buf_load 0; · exact BufCell.read_init_w64 scr .full bs (16 * (rl2 - 1) + 8) (by omega) (by omega)
    buf_pure
    rw [hr3_eq, hl3_eq]
    exact h12 _ _ _ (by rw [hbd2_def]; simpa [s, decodeU32UsizeAt] using uge_bvLex_eq (s (rr2 - 1)) (s (rl2 - 1)) heq')

private theorem sort8_merge_buf_mid (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (dst scr : BitVec 64) (bs : List (BitVec 8)) (hbl : bs.length = 128)
    (ui0 ui1 di0 di1 l1 r1 l2 r2 rl1 rr1 rl2 rr2 : Nat)
    (bu1 bd1 bu2 : Bool)
    (_hbu1_def : bu1 = @decide ((bvLexOrd 32 64).lt (decodeU32UsizeAt bs r1) (decodeU32UsizeAt bs l1)) ((bvLexOrd 32 64).decLt _ _))
    (hui1_def : ui1 = if bu1 then r1 else l1)
    (hl2_def : l2 = if bu1 then l1 else l1 + 1)
    (hr2_def : r2 = if bu1 then r1 + 1 else r1)
    (hbd1_def : bd1 = @decide ((bvLexOrd 32 64).lt (decodeU32UsizeAt bs (rr1 - 1)) (decodeU32UsizeAt bs (rl1 - 1))) ((bvLexOrd 32 64).decLt _ _))
    (hdi1_def : di1 = if bd1 then rl1 - 1 else rr1 - 1)
    (hrl2_def : rl2 = if bd1 then rl1 - 1 else rl1)
    (hrr2_def : rr2 = if bd1 then rr1 else rr1 - 1)
    (hbu2_def : bu2 = @decide ((bvLexOrd 32 64).lt (decodeU32UsizeAt bs r2) (decodeU32UsizeAt bs l2)) ((bvLexOrd 32 64).decLt _ _))
    (_hl1 : l1 ≤ 4) (_hr1_lo : 4 ≤ r1) (_hr1_hi : r1 ≤ 8)
    (hl2 : l2 ≤ 4) (_hr2_lo : 4 ≤ r2) (hr2_hi : r2 ≤ 8)
    (hui1 : ui1 < 8) (_hl1_lt : l1 < 4) (_hr1_lt : r1 < 8) (hl2_lt : l2 < 4) (hr2_lt : r2 < 8)
    (hrl1_lo : 3 ≤ rl1) (hrl1_hi : rl1 ≤ 4) (hrr1_lo : 5 ≤ rr1) (hrr1_hi : rr1 ≤ 8)
    (_hrl2_lo : 2 ≤ rl2) (_hrl2_hi : rl2 ≤ 4) (_hrr2_lo : 5 ≤ rr2) (_hrr2_hi : rr2 ≤ 8)
    (hdi1 : di1 < 8)
    (Stop : StepOutcome → BufMem → Prop)
    (h10 : ∀ (v0 v1 : Val) (bu2_flag : Bool), bu2_flag = !bu2 →
      BufReaches (promoteFn sort8StableU32Usize_l2 Mem2RegPlan.empty) symAddr ab 0#64 Stop 10
        [v0, v1, .int .w64 dst, .bool bu2_flag,
         .int .w64 (scr + BitVec.ofNat 64 (16 * r2)), .int .w64 (scr + BitVec.ofNat 64 (16 * l2)),
         .int .w64 (scr + BitVec.ofNat 64 (16 * (rl2 - 1))),
         .int .w64 (scr + BitVec.ofNat 64 (16 * (rr2 - 1)))] []
        [.init scr .full bs, .init dst .full (readSlice bs (16 * ui0) 16),
         .init (dst + 16#64) .full (readSlice bs (16 * ui1) 16),
         .uninit (dst + 32#64) 16, .uninit (dst + 48#64) 16, .uninit (dst + 64#64) 16,
         .uninit (dst + 80#64) 16, .init (dst + 96#64) .full (readSlice bs (16 * di1) 16),
         .init (dst + 112#64) .full (readSlice bs (16 * di0) 16)])
    (v0 v1 : Val) (bu1_flag : Bool) (hbu1 : bu1_flag = !bu1) :
    BufReaches (promoteFn sort8StableU32Usize_l2 Mem2RegPlan.empty) symAddr ab 0#64 Stop 6
      [v0, v1, .int .w64 dst, .bool bu1_flag,
       .int .w64 (scr + BitVec.ofNat 64 (16 * r1)), .int .w64 (scr + BitVec.ofNat 64 (16 * l1)),
       .int .w64 (scr + BitVec.ofNat 64 (16 * (rl1 - 1))),
       .int .w64 (scr + BitVec.ofNat 64 (16 * (rr1 - 1)))] []
      [.init scr .full bs, .init dst .full (readSlice bs (16 * ui0) 16), .uninit (dst + 16#64) 16,
       .uninit (dst + 32#64) 16, .uninit (dst + 48#64) 16, .uninit (dst + 64#64) 16,
       .uninit (dst + 80#64) 16, .uninit (dst + 96#64) 16,
       .init (dst + 112#64) .full (readSlice bs (16 * di0) 16)] := by
  let pfn := promoteFn sort8StableU32Usize_l2 Mem2RegPlan.empty
  let s k := decodeU32UsizeAt bs k
  let c k := readSlice bs (16 * k) 16
  let m3 : BufMem := [.init scr .full bs, .init dst .full (c ui0), .init (dst + 16#64) .full (c ui1),
    .uninit (dst + 32#64) 16, .uninit (dst + 48#64) 16, .uninit (dst + 64#64) 16,
    .uninit (dst + 80#64) 16, .uninit (dst + 96#64) 16, .init (dst + 112#64) .full (c di0)]
  have h8 : ∀ (v0 v1 : Val) (bd1_flag : Bool), bd1_flag = !bd1 →
      BufReaches pfn symAddr ab 0#64 Stop 8
        [v0, v1, .int .w64 dst, .bool bd1_flag,
         .int .w64 (scr + BitVec.ofNat 64 (16 * r2)), .int .w64 (scr + BitVec.ofNat 64 (16 * l2)),
         .int .w64 (scr + BitVec.ofNat 64 (16 * (rl1 - 1))),
         .int .w64 (scr + BitVec.ofNat 64 (16 * (rr1 - 1)))] [] m3 := fun v0 v1 bd1_flag hbd1 => by
    buf_enter; buf_pure
    have hrl2_eq : scr + BitVec.ofNat 64 (16 * (rl1 - 1)) +
        ((((if bd1_flag then 0#32 else 1#32).zeroExtend 64 <<< 63).sshiftRight 63) <<< 4) =
        scr + BitVec.ofNat 64 (16 * (rl2 - 1)) := by
      rw [hbd1, hrl2_def]; exact ptr_add_ashr_shift4_ite32 scr rl1 (by omega) bd1
    have hrr2_eq : scr + BitVec.ofNat 64 (16 * (rr1 - 1)) +
        ((if bd1_flag then 0#32 else 1#32).zeroExtend 64 <<< 4) - 16#64 =
        scr + BitVec.ofNat 64 (16 * (rr2 - 1)) := by
      rw [hbd1, hrr2_def]; exact ptr_add_shift4_sub16_ite32 scr rr1 (by omega) bd1
    buf_load 0
    · rw [hbd1, ptr_sel_ite_nat]
      exact BufCell.read_init_w128 scr .full bs (16 * (if bd1 then rl1 - 1 else rr1 - 1))
        (by omega) (by omega)
    buf_pure
    buf_store 7; · exact BufCell.write_uninit_zero_eq (dst + 96#64) .w128 _
    have hm4_eq : Val.encodeLE .w128 (.v128 (Arm64.word128OfBytesLE bs (16 * (if bd1 then rl1 - 1 else rr1 - 1)))) = c di1 := by
      rw [← hdi1_def, val_encodeLE_w128, leBytes128_word128OfBytesLE_eq_readSlice (by omega)]
    rw [hm4_eq]; buf_pure
    buf_load 0; · exact BufCell.read_init_w32 scr .full bs (16 * r2) (by omega) (by omega)
    buf_load 0; · exact BufCell.read_init_w32 scr .full bs (16 * l2) (by omega) (by omega)
    buf_pure; buf_branch
    · rename_i hne
      have hne' : (s r2).1 ≠ (s l2).1 := by simpa [s, decodeU32UsizeAt] using hne
      rw [hrl2_eq, hrr2_eq]
      exact h10 _ _ _ (by rw [hbu2_def]; simpa [s, decodeU32UsizeAt] using uge_bvLex_ne (s r2) (s l2) hne')
    · rename_i heq
      have heq' : (s r2).1 = (s l2).1 := by simpa [s, decodeU32UsizeAt] using heq
      buf_enter; refine BufFuncMReaches.undef fun _ _ => ?_
      buf_pure; rw [ptr_add_add]
      buf_load 0; · exact BufCell.read_init_w64 scr .full bs (16 * r2 + 8) (by omega) (by omega)
      buf_pure; rw [ptr_add_add]
      buf_load 0; · exact BufCell.read_init_w64 scr .full bs (16 * l2 + 8) (by omega) (by omega)
      buf_pure
      rw [hrl2_eq, hrr2_eq]
      exact h10 _ _ _ (by rw [hbu2_def]; simpa [s, decodeU32UsizeAt] using uge_bvLex_eq (s r2) (s l2) heq')
  buf_enter; buf_pure
  have hr2_eq : scr + BitVec.ofNat 64 (16 * r1) +
      ((if bu1_flag then 0#32 else 1#32).zeroExtend 64 <<< 4) =
      scr + BitVec.ofNat 64 (16 * r2) := by
    rw [hbu1, hr2_def]; exact ptr_add_zext_shift4_ite32 scr r1 bu1
  have hl2_eq : scr + BitVec.ofNat 64 (16 * l1) +
      ((((if bu1_flag then 0#32 else 1#32) ^^^ 1#32).zeroExtend 64) <<< 4) =
      scr + BitVec.ofNat 64 (16 * l2) := by
    rw [hbu1, hl2_def]; exact ptr_add_xor1_shift4_ite32 scr l1 bu1
  buf_load 0
  · rw [hbu1, ptr_sel_ite_nat]
    exact BufCell.read_init_w128 scr .full bs (16 * (if bu1 then r1 else l1)) (by omega) (by omega)
  buf_pure
  buf_store 2; · exact BufCell.write_uninit_zero_eq (dst + 16#64) .w128 _
  have hm3_eq : Val.encodeLE .w128 (.v128 (Arm64.word128OfBytesLE bs (16 * (if bu1 then r1 else l1)))) = c ui1 := by
    rw [← hui1_def, val_encodeLE_w128, leBytes128_word128OfBytesLE_eq_readSlice (by omega)]
  rw [hm3_eq]
  buf_load 0; · exact BufCell.read_init_w32 scr .full bs (16 * (rr1 - 1)) (by omega) (by omega)
  buf_load 0; · exact BufCell.read_init_w32 scr .full bs (16 * (rl1 - 1)) (by omega) (by omega)
  buf_pure; buf_branch
  · rename_i hne
    have hne' : (s (rr1 - 1)).1 ≠ (s (rl1 - 1)).1 := by simpa [s, decodeU32UsizeAt] using hne
    rw [hr2_eq, hl2_eq]
    exact h8 _ _ _ (by rw [hbd1_def]; simpa [s, decodeU32UsizeAt] using uge_bvLex_ne (s (rr1 - 1)) (s (rl1 - 1)) hne')
  · rename_i heq
    have heq' : (s (rr1 - 1)).1 = (s (rl1 - 1)).1 := by simpa [s, decodeU32UsizeAt] using heq
    buf_enter; refine BufFuncMReaches.undef fun _ _ => ?_
    buf_pure; rw [ptr_add_add]
    buf_load 0; · exact BufCell.read_init_w64 scr .full bs (16 * (rr1 - 1) + 8) (by omega) (by omega)
    buf_pure; rw [ptr_add_add]
    buf_load 0; · exact BufCell.read_init_w64 scr .full bs (16 * (rl1 - 1) + 8) (by omega) (by omega)
    buf_pure
    rw [hr2_eq, hl2_eq]
    exact h8 _ _ _ (by rw [hbd1_def]; simpa [s, decodeU32UsizeAt] using uge_bvLex_eq (s (rr1 - 1)) (s (rl1 - 1)) heq')

private theorem sort8_merge_buf_lo (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (dst scr : BitVec 64) (bs : List (BitVec 8)) (hbl : bs.length = 128)
    (ui0 di0 l1 r1 rl1 rr1 : Nat) (bu0 bd0 bu1 : Bool)
    (hbu0_def : bu0 = @decide ((bvLexOrd 32 64).lt (decodeU32UsizeAt bs 4) (decodeU32UsizeAt bs 0)) ((bvLexOrd 32 64).decLt _ _))
    (hui0_def : ui0 = if bu0 then 4 else 0)
    (hl1_def : l1 = if bu0 then 0 else 1)
    (hr1_def : r1 = if bu0 then 5 else 4)
    (hbd0_def : bd0 = @decide ((bvLexOrd 32 64).lt (decodeU32UsizeAt bs 7) (decodeU32UsizeAt bs 3)) ((bvLexOrd 32 64).decLt _ _))
    (hdi0_def : di0 = if bd0 then 3 else 7)
    (hrl1_def : rl1 = if bd0 then 3 else 4)
    (hrr1_def : rr1 = if bd0 then 8 else 7)
    (hbu1_def : bu1 = @decide ((bvLexOrd 32 64).lt (decodeU32UsizeAt bs r1) (decodeU32UsizeAt bs l1)) ((bvLexOrd 32 64).decLt _ _))
    (hui0 : ui0 < 8) (hdi0 : di0 < 8) (hl1_lt : l1 < 4) (hr1_lt : r1 < 8)
    (Stop : StepOutcome → BufMem → Prop)
    (h6 : ∀ (v0 v1 : Val) (bu1_flag : Bool), bu1_flag = !bu1 →
      BufReaches (promoteFn sort8StableU32Usize_l2 Mem2RegPlan.empty) symAddr ab 0#64 Stop 6
        [v0, v1, .int .w64 dst, .bool bu1_flag,
         .int .w64 (scr + BitVec.ofNat 64 (16 * r1)), .int .w64 (scr + BitVec.ofNat 64 (16 * l1)),
         .int .w64 (scr + BitVec.ofNat 64 (16 * (rl1 - 1))),
         .int .w64 (scr + BitVec.ofNat 64 (16 * (rr1 - 1)))] []
        [.init scr .full bs, .init dst .full (readSlice bs (16 * ui0) 16), .uninit (dst + 16#64) 16,
         .uninit (dst + 32#64) 16, .uninit (dst + 48#64) 16, .uninit (dst + 64#64) 16,
         .uninit (dst + 80#64) 16, .uninit (dst + 96#64) 16,
         .init (dst + 112#64) .full (readSlice bs (16 * di0) 16)])
    (v0 : Val) :
    BufReaches (promoteFn sort8StableU32Usize_l2 Mem2RegPlan.empty) symAddr ab 0#64 Stop 20
      [v0, .int .w64 dst, .int .w64 scr, .int .w64 (scr + 64#64)] []
      [.init scr .full bs,
       .uninit dst 16, .uninit (dst + 16#64) 16, .uninit (dst + 32#64) 16, .uninit (dst + 48#64) 16,
       .uninit (dst + 64#64) 16, .uninit (dst + 80#64) 16, .uninit (dst + 96#64) 16,
       .uninit (dst + 112#64) 16] := by
  let pfn := promoteFn sort8StableU32Usize_l2 Mem2RegPlan.empty
  let s k := decodeU32UsizeAt bs k
  let c k := readSlice bs (16 * k) 16
  let m0 : BufMem := [.init scr .full bs, .uninit dst 16, .uninit (dst + 16#64) 16,
    .uninit (dst + 32#64) 16, .uninit (dst + 48#64) 16, .uninit (dst + 64#64) 16,
    .uninit (dst + 80#64) 16, .uninit (dst + 96#64) 16, .uninit (dst + 112#64) 16]
  let m1 : BufMem := [.init scr .full bs, .init dst .full (c ui0), .uninit (dst + 16#64) 16,
    .uninit (dst + 32#64) 16, .uninit (dst + 48#64) 16, .uninit (dst + 64#64) 16,
    .uninit (dst + 80#64) 16, .uninit (dst + 96#64) 16, .uninit (dst + 112#64) 16]
  have h4 : ∀ (v0 v1 : Val) (bd0_flag : Bool), bd0_flag = !bd0 →
      BufReaches pfn symAddr ab 0#64 Stop 4
        [v0, v1, .int .w64 dst, .bool bd0_flag,
         .int .w64 (scr + BitVec.ofNat 64 (16 * r1)), .int .w64 (scr + BitVec.ofNat 64 (16 * l1)),
         .int .w64 (scr + 112#64), .int .w64 (scr + 48#64)] [] m1 := fun v0 v1 bd0_flag hbd0 => by
    buf_enter; buf_pure
    have hrl1_eq : scr + 48#64 +
        ((((if bd0_flag then 0#32 else 1#32).zeroExtend 64 <<< 63).sshiftRight 63) <<< 4) =
        scr + BitVec.ofNat 64 (16 * (rl1 - 1)) := by
      rw [hbd0, hrl1_def]; exact ptr_add_ashr_shift4_ite32 scr 4 (by omega) bd0
    have hrr1_eq : scr + 112#64 +
        ((if bd0_flag then 0#32 else 1#32).zeroExtend 64 <<< 4) - 16#64 =
        scr + BitVec.ofNat 64 (16 * (rr1 - 1)) := by
      rw [hbd0, hrr1_def]; exact ptr_add_shift4_sub16_ite32 scr 8 (by omega) bd0
    buf_load 0
    · rw [hbd0]
      simpa using (show (BufCell.init scr .full bs).read
          (if ((if !bd0 then 0#32 else 1#32) != 0#32) then scr + BitVec.ofNat 64 (16 * 3)
           else scr + BitVec.ofNat 64 (16 * 7)) .w128 =
          some (.v128 (Arm64.word128OfBytesLE bs (16 * (if bd0 then 3 else 7)))) by
        rw [ptr_sel_ite_nat]
        exact BufCell.read_init_w128 scr .full bs (16 * (if bd0 then 3 else 7)) (by omega) (by omega))
    buf_pure
    buf_store 8; · exact BufCell.write_uninit_zero_eq (dst + 112#64) .w128 _
    have hm2_eq : Val.encodeLE .w128 (.v128 (Arm64.word128OfBytesLE bs (16 * (if bd0 then 3 else 7)))) = c di0 := by
      rw [← hdi0_def, val_encodeLE_w128, leBytes128_word128OfBytesLE_eq_readSlice (by omega)]
    rw [hm2_eq]; buf_pure
    buf_load 0; · exact BufCell.read_init_w32 scr .full bs (16 * r1) (by omega) (by omega)
    buf_load 0; · exact BufCell.read_init_w32 scr .full bs (16 * l1) (by omega) (by omega)
    buf_pure; buf_branch
    · rename_i hne
      have hne' : (s r1).1 ≠ (s l1).1 := by simpa [s, decodeU32UsizeAt] using hne
      rw [hrl1_eq, hrr1_eq]
      exact h6 _ _ _ (by rw [hbu1_def]; simpa [s, decodeU32UsizeAt] using uge_bvLex_ne (s r1) (s l1) hne')
    · rename_i heq
      have heq' : (s r1).1 = (s l1).1 := by simpa [s, decodeU32UsizeAt] using heq
      buf_enter; refine BufFuncMReaches.undef fun _ _ => ?_
      buf_pure; rw [ptr_add_add]
      buf_load 0; · exact BufCell.read_init_w64 scr .full bs (16 * r1 + 8) (by omega) (by omega)
      buf_pure; rw [ptr_add_add]
      buf_load 0; · exact BufCell.read_init_w64 scr .full bs (16 * l1 + 8) (by omega) (by omega)
      buf_pure
      rw [hrl1_eq, hrr1_eq]
      exact h6 _ _ _ (by rw [hbu1_def]; simpa [s, decodeU32UsizeAt] using uge_bvLex_eq (s r1) (s l1) heq')
  have h2 : ∀ (v0 v1 : Val) (bu0_flag : Bool), bu0_flag = !bu0 →
      BufReaches pfn symAddr ab 0#64 Stop 2
        [v0, v1, .int .w64 dst, .int .w64 scr, .int .w64 (scr + 64#64), .bool bu0_flag] [] m0 :=
    fun v0 v1 bu0_flag hbu0 => by
    buf_enter; buf_pure
    have hr1_eq : scr + 64#64 + ((if bu0_flag then 0#32 else 1#32).zeroExtend 64 <<< 4) =
        scr + BitVec.ofNat 64 (16 * r1) := by
      rw [hbu0, hr1_def]; exact ptr_add_zext_shift4_ite32 scr 4 bu0
    have hl1_eq : scr + ((((if bu0_flag then 0#32 else 1#32) ^^^ 1#32).zeroExtend 64) <<< 4) =
        scr + BitVec.ofNat 64 (16 * l1) := by
      rw [hbu0, hl1_def]; simpa using ptr_add_xor1_shift4_ite32 scr 0 bu0
    buf_load 0
    · rw [hbu0]
      simpa using (show (BufCell.init scr .full bs).read
          (if ((if !bu0 then 0#32 else 1#32) != 0#32) then scr + BitVec.ofNat 64 (16 * 4)
           else scr + BitVec.ofNat 64 (16 * 0)) .w128 =
          some (.v128 (Arm64.word128OfBytesLE bs (16 * (if bu0 then 4 else 0)))) by
        rw [ptr_sel_ite_nat]
        exact BufCell.read_init_w128 scr .full bs (16 * (if bu0 then 4 else 0)) (by omega) (by omega))
    buf_pure
    buf_store 1; · exact BufCell.write_uninit_zero_eq dst .w128 _
    have hm1_eq : Val.encodeLE .w128 (.v128 (Arm64.word128OfBytesLE bs (16 * (if bu0 then 4 else 0)))) = c ui0 := by
      rw [← hui0_def, val_encodeLE_w128, leBytes128_word128OfBytesLE_eq_readSlice (by omega)]
    rw [hm1_eq]; buf_pure
    buf_load 0; · exact BufCell.read_init_w32 scr .full bs 112 (by omega) (by omega)
    buf_pure
    buf_load 0; · exact BufCell.read_init_w32 scr .full bs 48 (by omega) (by omega)
    buf_pure; buf_branch
    · rename_i hne
      have hne' : (s 7).1 ≠ (s 3).1 := by simpa [s, decodeU32UsizeAt] using hne
      rw [hr1_eq, hl1_eq]
      exact h4 _ _ _ (by rw [hbd0_def]; simpa [s, decodeU32UsizeAt] using uge_bvLex_ne (s 7) (s 3) hne')
    · rename_i heq
      have heq' : (s 7).1 = (s 3).1 := by simpa [s, decodeU32UsizeAt] using heq
      buf_enter; refine BufFuncMReaches.undef fun _ _ => ?_; buf_pure
      buf_load 0; · exact BufCell.read_init_w64 scr .full bs 120 (by omega) (by omega)
      buf_pure
      buf_load 0; · exact BufCell.read_init_w64 scr .full bs 56 (by omega) (by omega)
      buf_pure
      rw [hr1_eq, hl1_eq]
      exact h4 _ _ _ (by rw [hbd0_def]; simpa [s, decodeU32UsizeAt] using uge_bvLex_eq (s 7) (s 3) heq')
  buf_enter; refine BufFuncMReaches.undef fun _ _ => ?_; buf_pure
  buf_load 0; · exact BufCell.read_init_w32 scr .full bs 64 (by omega) (by omega)
  buf_load 0; · simpa using BufCell.read_init_w32 scr .full bs 0 (by omega) (by omega)
  buf_pure; buf_branch
  · rename_i hne
    have hne' : (s 4).1 ≠ (s 0).1 := by simpa [s, decodeU32UsizeAt] using hne
    exact h2 _ _ _ (by rw [hbu0_def]; simpa [s, decodeU32UsizeAt] using uge_bvLex_ne (s 4) (s 0) hne')
  · rename_i heq
    have heq' : (s 4).1 = (s 0).1 := by simpa [s, decodeU32UsizeAt] using heq
    buf_enter; refine BufFuncMReaches.undef fun _ _ => ?_; buf_pure
    buf_load 0; · exact BufCell.read_init_w64 scr .full bs 72 (by omega) (by omega)
    buf_pure
    buf_load 0; · exact BufCell.read_init_w64 scr .full bs 8 (by omega) (by omega)
    buf_pure
    exact h2 _ _ _ (by rw [hbu0_def]; simpa [s, decodeU32UsizeAt] using uge_bvLex_eq (s 4) (s 0) heq')

private theorem sort8_merge_buf_ok (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (v0 : Val) (dst scr : BitVec 64) (bsL bsR : List (BitVec 8))
    (hLlen : bsL.length = 64) (hRlen : bsR.length = 64)
    (hLpw : List.Pairwise u32UsizeLe (decodeU32UsizeSlice bsL))
    (hRpw : List.Pairwise u32UsizeLe (decodeU32UsizeSlice bsR)) :
    ∃ u0 u1 u2 u3 d0 d1 d2 d3 : List (BitVec 8),
      u0.length = 16 ∧ u1.length = 16 ∧ u2.length = 16 ∧ u3.length = 16 ∧
      d0.length = 16 ∧ d1.length = 16 ∧ d2.length = 16 ∧ d3.length = 16 ∧
      List.Perm (decodeU32UsizeSlice (u0 ++ u1 ++ u2 ++ u3 ++ d0 ++ d1 ++ d2 ++ d3))
        (decodeU32UsizeSlice (bsL ++ bsR)) ∧
      List.Pairwise u32UsizeLe
        (decodeU32UsizeSlice (u0 ++ u1 ++ u2 ++ u3 ++ d0 ++ d1 ++ d2 ++ d3)) ∧
      BufReaches (promoteFn sort8StableU32Usize_l2 Mem2RegPlan.empty) symAddr ab 0#64
        (fun out m' => (∃ rv nrs, out = .ret [rv] nrs) ∧
          m' = [.init scr .full (bsL ++ bsR),
                .init dst .full u0, .init (dst + 16#64) .full u1,
                .init (dst + 32#64) .full u2, .init (dst + 48#64) .full u3,
                .init (dst + 64#64) .full d0, .init (dst + 80#64) .full d1,
                .init (dst + 96#64) .full d2, .init (dst + 112#64) .full d3])
        20 [v0, .int .w64 dst, .int .w64 scr, .int .w64 (scr + 64#64)] []
        [.init scr .full (bsL ++ bsR),
         .uninit dst 16, .uninit (dst + 16#64) 16, .uninit (dst + 32#64) 16,
         .uninit (dst + 48#64) 16, .uninit (dst + 64#64) 16, .uninit (dst + 80#64) 16,
         .uninit (dst + 96#64) 16, .uninit (dst + 112#64) 16] := by
  let pfn := promoteFn sort8StableU32Usize_l2 Mem2RegPlan.empty
  let bs := bsL ++ bsR
  have hbl : bs.length = 128 := by simp [bs, hLlen, hRlen]
  let ord := bvLexOrd 32 64
  letI := ord.decLt
  let s k := decodeU32UsizeAt bs k
  let c k := readSlice bs (16 * k) 16
  have hc_len : ∀ k < 8, (c k).length = 16 := fun k hk => readSlice_length (by omega)
  have hsL : ∀ i j, i ≤ j → j < 4 → ord.le (s i) (s j) := fun i j hij hj => by
    by_cases he : i = j
    · subst he; exact ord.le_refl _
    · have hpw := pairwise_iff_forall_lt.mp hLpw i j
        (by simp [decodeU32UsizeSlice, hLlen]; omega)
        (by simp [decodeU32UsizeSlice, hLlen]; omega) (by omega)
      simp only [decodeU32UsizeSlice, List.getElem_ofFn] at hpw
      have heq : ∀ k < 4, s k = decodeU32UsizeAt bsL k := fun k hk =>
        decodeU32UsizeAt_congr fun t ht => by
          simp [bs, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega : 16 * k + t < bsL.length)]
      rw [heq i (by omega), heq j hj]; exact hpw
  have hsR : ∀ i j, 4 ≤ i → i ≤ j → j < 8 → ord.le (s i) (s j) := fun i j hi4 hij hj => by
    by_cases he : i = j
    · subst he; exact ord.le_refl _
    · have hpw := pairwise_iff_forall_lt.mp hRpw (i - 4) (j - 4)
        (by simp [decodeU32UsizeSlice, hRlen]; omega)
        (by simp [decodeU32UsizeSlice, hRlen]; omega) (by omega)
      simp only [decodeU32UsizeSlice, List.getElem_ofFn] at hpw
      have heq : ∀ k, 4 ≤ k → k < 8 → s k = decodeU32UsizeAt bsR (k - 4) := fun k hk4 hk8 =>
        decodeU32UsizeAt_congr fun t ht => by
          simp only [bs, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by omega : bsL.length ≤ 16 * k + t)]
          congr 2; omega
      rw [heq i hi4 (by omega), heq j (by omega) hj]; exact hpw
  have hm8 := merge8_bidir_ok ord s hsL hsR
  obtain ⟨bu0, hbu0_def⟩ : ∃ b : Bool, b = @decide (ord.lt (s 4) (s 0)) (ord.decLt _ _) := ⟨_, rfl⟩
  obtain ⟨ui0, hui0_def⟩ : ∃ v, v = if bu0 then 4 else 0 := ⟨_, rfl⟩
  obtain ⟨l1, hl1_def⟩ : ∃ v, v = if bu0 then 0 else 1 := ⟨_, rfl⟩
  obtain ⟨r1, hr1_def⟩ : ∃ v, v = if bu0 then 5 else 4 := ⟨_, rfl⟩
  obtain ⟨bd0, hbd0_def⟩ : ∃ b : Bool, b = @decide (ord.lt (s 7) (s 3)) (ord.decLt _ _) := ⟨_, rfl⟩
  obtain ⟨di0, hdi0_def⟩ : ∃ v, v = if bd0 then 3 else 7 := ⟨_, rfl⟩
  obtain ⟨rl1, hrl1_def⟩ : ∃ v, v = if bd0 then 3 else 4 := ⟨_, rfl⟩
  obtain ⟨rr1, hrr1_def⟩ : ∃ v, v = if bd0 then 8 else 7 := ⟨_, rfl⟩
  obtain ⟨bu1, hbu1_def⟩ : ∃ b : Bool, b = @decide (ord.lt (s r1) (s l1)) (ord.decLt _ _) := ⟨_, rfl⟩
  obtain ⟨ui1, hui1_def⟩ : ∃ v, v = if bu1 then r1 else l1 := ⟨_, rfl⟩
  obtain ⟨l2, hl2_def⟩ : ∃ v, v = if bu1 then l1 else l1 + 1 := ⟨_, rfl⟩
  obtain ⟨r2, hr2_def⟩ : ∃ v, v = if bu1 then r1 + 1 else r1 := ⟨_, rfl⟩
  obtain ⟨bd1, hbd1_def⟩ : ∃ b : Bool, b = @decide (ord.lt (s (rr1 - 1)) (s (rl1 - 1))) (ord.decLt _ _) := ⟨_, rfl⟩
  obtain ⟨di1, hdi1_def⟩ : ∃ v, v = if bd1 then rl1 - 1 else rr1 - 1 := ⟨_, rfl⟩
  obtain ⟨rl2, hrl2_def⟩ : ∃ v, v = if bd1 then rl1 - 1 else rl1 := ⟨_, rfl⟩
  obtain ⟨rr2, hrr2_def⟩ : ∃ v, v = if bd1 then rr1 else rr1 - 1 := ⟨_, rfl⟩
  obtain ⟨bu2, hbu2_def⟩ : ∃ b : Bool, b = @decide (ord.lt (s r2) (s l2)) (ord.decLt _ _) := ⟨_, rfl⟩
  obtain ⟨ui2, hui2_def⟩ : ∃ v, v = if bu2 then r2 else l2 := ⟨_, rfl⟩
  obtain ⟨l3, hl3_def⟩ : ∃ v, v = if bu2 then l2 else l2 + 1 := ⟨_, rfl⟩
  obtain ⟨r3, hr3_def⟩ : ∃ v, v = if bu2 then r2 + 1 else r2 := ⟨_, rfl⟩
  obtain ⟨bd2, hbd2_def⟩ : ∃ b : Bool, b = @decide (ord.lt (s (rr2 - 1)) (s (rl2 - 1))) (ord.decLt _ _) := ⟨_, rfl⟩
  obtain ⟨di2, hdi2_def⟩ : ∃ v, v = if bd2 then rl2 - 1 else rr2 - 1 := ⟨_, rfl⟩
  obtain ⟨rl3, hrl3_def⟩ : ∃ v, v = if bd2 then rl2 - 1 else rl2 := ⟨_, rfl⟩
  obtain ⟨rr3, hrr3_def⟩ : ∃ v, v = if bd2 then rr2 else rr2 - 1 := ⟨_, rfl⟩
  obtain ⟨bu3, hbu3_def⟩ : ∃ b : Bool, b = @decide (ord.lt (s r3) (s l3)) (ord.decLt _ _) := ⟨_, rfl⟩
  obtain ⟨ui3, hui3_def⟩ : ∃ v, v = if bu3 then r3 else l3 := ⟨_, rfl⟩
  obtain ⟨l4, hl4_def⟩ : ∃ v, v = if bu3 then l3 else l3 + 1 := ⟨_, rfl⟩
  obtain ⟨r4, hr4_def⟩ : ∃ v, v = if bu3 then r3 + 1 else r3 := ⟨_, rfl⟩
  obtain ⟨bd3, hbd3_def⟩ : ∃ b : Bool, b = @decide (ord.lt (s (rr3 - 1)) (s (rl3 - 1))) (ord.decLt _ _) := ⟨_, rfl⟩
  obtain ⟨di3, hdi3_def⟩ : ∃ v, v = if bd3 then rl3 - 1 else rr3 - 1 := ⟨_, rfl⟩
  obtain ⟨rl4, hrl4_def⟩ : ∃ v, v = if bd3 then rl3 - 1 else rl3 := ⟨_, rfl⟩
  obtain ⟨rr4, hrr4_def⟩ : ∃ v, v = if bd3 then rr3 else rr3 - 1 := ⟨_, rfl⟩
  have hu_eq : mergeUp4 ord s 4 0 4 = ([s ui0, s ui1, s ui2, s ui3], l4, r4) := by
    have h0 : upStep ord s 0 4 = (s ui0, l1, r1) := by
      rw [upStep_eq_ite, ← hbu0_def, ← hui0_def, ← hl1_def, ← hr1_def]
    have h1 : upStep ord s l1 r1 = (s ui1, l2, r2) := by
      rw [upStep_eq_ite, ← hbu1_def, ← hui1_def, ← hl2_def, ← hr2_def]
    have h2 : upStep ord s l2 r2 = (s ui2, l3, r3) := by
      rw [upStep_eq_ite, ← hbu2_def, ← hui2_def, ← hl3_def, ← hr3_def]
    have h3 : upStep ord s l3 r3 = (s ui3, l4, r4) := by
      rw [upStep_eq_ite, ← hbu3_def, ← hui3_def, ← hl4_def, ← hr4_def]
    dsimp only [mergeUp4]; rw [h0, h1, h2, h3]
  have hd_eq : mergeDn4 ord s 4 4 8 = ([s di3, s di2, s di1, s di0], rl4, rr4) := by
    have h0 : dnStep ord s 4 8 = (s di0, rl1, rr1) := by
      rw [dnStep_eq_ite, ← hbd0_def, ← hdi0_def, ← hrl1_def, ← hrr1_def]
    have h1 : dnStep ord s rl1 rr1 = (s di1, rl2, rr2) := by
      rw [dnStep_eq_ite, ← hbd1_def, ← hdi1_def, ← hrl2_def, ← hrr2_def]
    have h2 : dnStep ord s rl2 rr2 = (s di2, rl3, rr3) := by
      rw [dnStep_eq_ite, ← hbd2_def, ← hdi2_def, ← hrl3_def, ← hrr3_def]
    have h3 : dnStep ord s rl3 rr3 = (s di3, rl4, rr4) := by
      rw [dnStep_eq_ite, ← hbd3_def, ← hdi3_def, ← hrl4_def, ← hrr4_def]
    dsimp only [mergeDn4]; rw [h0, h1, h2, h3]; rfl
  rw [hu_eq, hd_eq] at hm8; dsimp only [] at hm8
  have hbndU : l1 ≤ 4 ∧ 4 ≤ r1 ∧ r1 ≤ 8 ∧ l2 ≤ 4 ∧ 4 ≤ r2 ∧ r2 ≤ 8 ∧ l3 ≤ 4 ∧ 4 ≤ r3 ∧ r3 ≤ 8 ∧
      l4 ≤ 4 ∧ 4 ≤ r4 ∧ r4 ≤ 8 ∧ ui0 < 8 ∧ ui1 < 8 ∧ ui2 < 8 ∧ ui3 < 8 ∧
      l1 < 4 ∧ r1 < 8 ∧ l2 < 4 ∧ r2 < 8 ∧ l3 < 4 ∧ r3 < 8 := by
    have h1 : l1 ≤ 1 ∧ 4 ≤ r1 ∧ r1 ≤ 5 ∧ ui0 < 8 := by
      rw [hui0_def, hl1_def, hr1_def]; cases bu0 <;> decide
    have h2 : l2 ≤ 2 ∧ 4 ≤ r2 ∧ r2 ≤ 6 ∧ ui1 < 8 := by
      rw [hui1_def, hl2_def, hr2_def]; split <;> omega
    have h3 : l3 ≤ 3 ∧ 4 ≤ r3 ∧ r3 ≤ 7 ∧ ui2 < 8 := by
      rw [hui2_def, hl3_def, hr3_def]; split <;> omega
    have h4 : l4 ≤ 4 ∧ 4 ≤ r4 ∧ r4 ≤ 8 ∧ ui3 < 8 := by
      rw [hui3_def, hl4_def, hr4_def]; split <;> omega
    omega
  have hbndD : 3 ≤ rl1 ∧ rl1 ≤ 4 ∧ 5 ≤ rr1 ∧ rr1 ≤ 8 ∧ 2 ≤ rl2 ∧ rl2 ≤ 4 ∧ 5 ≤ rr2 ∧ rr2 ≤ 8 ∧
      1 ≤ rl3 ∧ rl3 ≤ 4 ∧ 5 ≤ rr3 ∧ rr3 ≤ 8 ∧ rl4 ≤ 4 ∧ 4 ≤ rr4 ∧ rr4 ≤ 8 ∧
      di0 < 8 ∧ di1 < 8 ∧ di2 < 8 ∧ di3 < 8 := by
    have h1 : 3 ≤ rl1 ∧ rl1 ≤ 4 ∧ 7 ≤ rr1 ∧ rr1 ≤ 8 ∧ di0 < 8 := by
      rw [hdi0_def, hrl1_def, hrr1_def]; cases bd0 <;> decide
    have h2 : 2 ≤ rl2 ∧ rl2 ≤ 4 ∧ 6 ≤ rr2 ∧ rr2 ≤ 8 ∧ di1 < 8 := by
      rw [hdi1_def, hrl2_def, hrr2_def]; split <;> omega
    have h3 : 1 ≤ rl3 ∧ rl3 ≤ 4 ∧ 5 ≤ rr3 ∧ rr3 ≤ 8 ∧ di2 < 8 := by
      rw [hdi2_def, hrl3_def, hrr3_def]; split <;> omega
    have h4 : rl4 ≤ 4 ∧ 4 ≤ rr4 ∧ rr4 ≤ 8 ∧ di3 < 8 := by
      rw [hdi3_def, hrl4_def, hrr4_def]; split <;> omega
    omega
  rcases hbndU with ⟨hl1, hr1_lo, hr1_hi, hl2, hr2_lo, hr2_hi, hl3, hr3_lo, hr3_hi,
    hl4, hr4_lo, hr4_hi, hui0, hui1, hui2, hui3, hl1_lt, hr1_lt, hl2_lt, hr2_lt, hl3_lt, hr3_lt⟩
  rcases hbndD with ⟨hrl1_lo, hrl1_hi, hrr1_lo, hrr1_hi, hrl2_lo, hrl2_hi, hrr2_lo, hrr2_hi,
    hrl3_lo, hrl3_hi, hrr3_lo, hrr3_hi, hrl4_hi, hrr4_lo, hrr4_hi, hdi0, hdi1, hdi2, hdi3⟩
  let bsDst := c ui0 ++ c ui1 ++ c ui2 ++ c ui3 ++ c di3 ++ c di2 ++ c di1 ++ c di0
  have hdecDst : decodeU32UsizeSlice bsDst =
      [s ui0, s ui1, s ui2, s ui3] ++ [s di3, s di2, s di1, s di0] := by
    have hf := decodeU32UsizeSlice_flatten
      [c ui0, c ui1, c ui2, c ui3, c di3, c di2, c di1, c di0]
      (by simp [hc_len, hui0, hui1, hui2, hui3, hdi0, hdi1, hdi2, hdi3])
    simpa [bsDst, List.append_assoc, c, s,
      decodeU32UsizeAt_readSlice (by omega : 16 * ui0 + 16 ≤ bs.length),
      decodeU32UsizeAt_readSlice (by omega : 16 * ui1 + 16 ≤ bs.length),
      decodeU32UsizeAt_readSlice (by omega : 16 * ui2 + 16 ≤ bs.length),
      decodeU32UsizeAt_readSlice (by omega : 16 * ui3 + 16 ≤ bs.length),
      decodeU32UsizeAt_readSlice (by omega : 16 * di3 + 16 ≤ bs.length),
      decodeU32UsizeAt_readSlice (by omega : 16 * di2 + 16 ≤ bs.length),
      decodeU32UsizeAt_readSlice (by omega : 16 * di1 + 16 ≤ bs.length),
      decodeU32UsizeAt_readSlice (by omega : 16 * di0 + 16 ≤ bs.length)] using hf
  have hdecSrc : decodeU32UsizeSlice bs = List.ofFn (fun i : Fin 8 => s i.val) := by
    apply List.ext_getElem (by simp [decodeU32UsizeSlice, hbl])
    intro i hi1 hi2; simp only [decodeU32UsizeSlice, List.getElem_ofFn, s]
  refine ⟨c ui0, c ui1, c ui2, c ui3, c di3, c di2, c di1, c di0,
    hc_len _ (by omega), hc_len _ (by omega), hc_len _ (by omega), hc_len _ (by omega),
    hc_len _ (by omega), hc_len _ (by omega), hc_len _ (by omega), hc_len _ (by omega),
    by rw [hdecDst, hdecSrc]; exact hm8.2.2.2, by rw [hdecDst]; exact hm8.2.2.1, ?_⟩
  let Stop (out : StepOutcome) (m' : BufMem) : Prop :=
    (∃ rv nrs, out = .ret [rv] nrs) ∧
    m' = [.init scr .full bs,
          .init dst .full (c ui0), .init (dst + 16#64) .full (c ui1),
          .init (dst + 32#64) .full (c ui2), .init (dst + 48#64) .full (c ui3),
          .init (dst + 64#64) .full (c di3), .init (dst + 80#64) .full (c di2),
          .init (dst + 96#64) .full (c di1), .init (dst + 112#64) .full (c di0)]
  let m2 : BufMem := [.init scr .full bs, .init dst .full (c ui0), .uninit (dst + 16#64) 16,
    .uninit (dst + 32#64) 16, .uninit (dst + 48#64) 16, .uninit (dst + 64#64) 16,
    .uninit (dst + 80#64) 16, .uninit (dst + 96#64) 16, .init (dst + 112#64) .full (c di0)]
  let m4 : BufMem := [.init scr .full bs, .init dst .full (c ui0), .init (dst + 16#64) .full (c ui1),
    .uninit (dst + 32#64) 16, .uninit (dst + 48#64) 16, .uninit (dst + 64#64) 16,
    .uninit (dst + 80#64) 16, .init (dst + 96#64) .full (c di1), .init (dst + 112#64) .full (c di0)]
  have h10 : ∀ (v0 v1 : Val) (bu2_flag : Bool), bu2_flag = !bu2 →
      BufReaches pfn symAddr ab 0#64 Stop 10
        [v0, v1, .int .w64 dst, .bool bu2_flag,
         .int .w64 (scr + BitVec.ofNat 64 (16 * r2)), .int .w64 (scr + BitVec.ofNat 64 (16 * l2)),
         .int .w64 (scr + BitVec.ofNat 64 (16 * (rl2 - 1))),
         .int .w64 (scr + BitVec.ofNat 64 (16 * (rr2 - 1)))] [] m4 :=
    fun v0 v1 bu2_flag hbu2 =>
      sort8_merge_buf_hi symAddr ab dst scr bs hbl
        ui0 ui1 ui2 ui3 di0 di1 di2 di3 l2 r2 l3 r3 l4 r4 rl2 rr2 rl3 rr3 rl4 rr4
        bu2 bu3 bd2 bd3 hbu2_def hui2_def hl3_def hr3_def hbd2_def hdi2_def hrl3_def hrr3_def
        hbu3_def hui3_def hl4_def hr4_def hbd3_def hdi3_def hrl4_def hrr4_def
        hl2 hr2_lo hr2_hi hl3 hr3_lo hr3_hi hui2 hui3 hl2_lt hr2_lt hl3_lt hr3_lt
        hrl2_lo hrl2_hi hrr2_lo hrr2_hi hrl3_lo hrl3_hi hrr3_lo hrr3_hi hdi2 hdi3
        hm8.1.symm hm8.2.1.symm v0 v1 bu2_flag hbu2
  have h6 : ∀ (v0 v1 : Val) (bu1_flag : Bool), bu1_flag = !bu1 →
      BufReaches pfn symAddr ab 0#64 Stop 6
        [v0, v1, .int .w64 dst, .bool bu1_flag,
         .int .w64 (scr + BitVec.ofNat 64 (16 * r1)), .int .w64 (scr + BitVec.ofNat 64 (16 * l1)),
         .int .w64 (scr + BitVec.ofNat 64 (16 * (rl1 - 1))),
         .int .w64 (scr + BitVec.ofNat 64 (16 * (rr1 - 1)))] [] m2 :=
    fun v0 v1 bu1_flag hbu1 =>
      sort8_merge_buf_mid symAddr ab dst scr bs hbl
        ui0 ui1 di0 di1 l1 r1 l2 r2 rl1 rr1 rl2 rr2 bu1 bd1 bu2
        hbu1_def hui1_def hl2_def hr2_def hbd1_def hdi1_def hrl2_def hrr2_def hbu2_def
        hl1 hr1_lo hr1_hi hl2 hr2_lo hr2_hi hui1 hl1_lt hr1_lt hl2_lt hr2_lt
        hrl1_lo hrl1_hi hrr1_lo hrr1_hi hrl2_lo hrl2_hi hrr2_lo hrr2_hi hdi1
        Stop h10 v0 v1 bu1_flag hbu1
  exact sort8_merge_buf_lo symAddr ab dst scr bs hbl ui0 di0 l1 r1 rl1 rr1 bu0 bd0 bu1
    hbu0_def hui0_def hl1_def hr1_def hbd0_def hdi0_def hrl1_def hrr1_def hbu1_def
    hui0 hdi0 hl1_lt hr1_lt Stop h6 v0

private theorem ruststd_sort8_stable_u32_usize_canon_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (srcBs : List (BitVec 8)) (mcs : Nat) (hStack : 48 ≤ mcs)
    (hCode : ctx ⊢ CodeAtomLoaded sort8StableU32UsizeCanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded sort8StableU32UsizeCanonAtom pl)
    (hSort4 : ∀ (subBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.atomAddr canonSort4StableU32UsizeAtomId)
        (sort4StableU32UsizeSpec dq subBs 0)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr sort8StableU32UsizeCanonAtom.id)
      (sort8StableU32UsizeSpec dq srcBs mcs) := by
  by_cases hlen : srcBs.length = 128
  · let sort4Fam : List (BitVec 8) → V4CallSpec SepProp := fun bs =>
      { cc := 1
        pre := fun args => Bridges.matchGprList 2 args fun xs =>
          (sort4StableU32UsizeSpec dq bs 0).pre (xs.map AbiVal.gpr)
        post := fun args rets => Bridges.matchGprList 1 rets fun _ =>
          Bridges.matchGprList 2 args fun xs =>
            (sort4StableU32UsizeSpec dq bs 0).post (xs.map AbiVal.gpr) [] }
    let baseExt : Arm64EnvCtx :=
      { symAddr := fun s =>
          if s = 0 then pl.atomAddr canonSort4StableU32UsizeAtomId
          else if s = 1 then pl.resolveTarget (.sym ipnsortPanicOnOrdViolationSym false) 0
          else if s = 2 then pl.atomAddr sort8StableU32UsizeCanonAtom.id
          else 0#64
        calls := fun _ _ _ => False
        callsInd := fun _ _ _ => False
        callConvs := sort8StableU32Usize_ccTable }
    let ext := baseExt.withCallFam 0 1 sort4Fam
    let stackOf : SymId → Nat := fun s => if s = 2 then 48 else 0
    have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv :=
      arm64ExtSound_withCallFam (ext := baseExt) (stackOf := stackOf) (sym := 0) (ccId := 1)
        (cc := aapcs64CallConv 2 1 0 0 false)
        (sig := CallSig.c 2 1 0 .sysv) (specFam := sort4Fam)
        (fun _ _ _ _ _ h => False.elim h) rfl rfl fun bs => by
          dsimp only [baseExt]
          refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _)
            (fun rb => by
              simp only [V4CallSpec.toCallSpec, sort4Fam, CallSpec.toAbiSpec,
                sort4StableU32UsizeSpec, CallSpec.fn2_void, CallSig.readArgs, CallSig.c,
                RegLoc.gprs, CallSpec.a64, AbiVal.as64]
              exact .refl _)
            (fun rb _ _ => by
              simp only [V4CallSpec.toCallSpec, sort4Fam, CallSpec.toAbiSpec,
                sort4StableU32UsizeSpec, CallSpec.fn2_void, CallSig.readArgs, CallSig.readRets,
                CallSig.c, RegLoc.gprs, CallSpec.a64, AbiVal.as64]
              exact .refl _)
            (abiCallOk_of_fnSpecAt (hSort4 bs))
    let spec : V4CallSpec SepProp :=
      { cc := 0
        pre := fun args => Bridges.matchGprList 3 args fun xs =>
          (sort8StableU32UsizeSpec dq srcBs mcs).pre (xs.map AbiVal.gpr)
        post := fun args _ => Bridges.matchGprList 3 args fun xs =>
          (sort8StableU32UsizeSpec dq srcBs mcs).post (xs.map AbiVal.gpr) [] }
    have hOk := abiCallOk_of_singleMidFn_noTpidr (ext := ext) (stackOf := stackOf) (sym := 2)
      (ccId := 0) (cc := sort8StableU32Usize_cc) (sig := CallSig.c 3 1 48 .sysv)
      (fn := sort8StableU32Usize_l2) (spec := spec)
      hExtSound rfl rfl
      (fun envCtx hSym _ hCc hEnvCalls =>
        sort8StableU32Usize_lowerSound onExit pl ctx envCtx hCode hVen
          fun desc calleeCc sig sp hmem hcc hsig hcall => by
            simp only [sort8StableU32Usize_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl
            · refine ⟨rfl, ?_⟩
              dsimp only []
              rw [LinkPlacement.resolveTarget_atom_zero]
              exact hEnvCalls 0 1 calleeCc sig sp hcc hsig hcall
            · refine ⟨rfl, ?_⟩
              exact hEnvCalls 1 2 calleeCc sig sp hcc hsig hcall)
      (fun args => by
        dsimp only [spec]
        refine Bridges.matchGprList_elim3
          (Q := fun a => wpProgCall arm64V4Arch .erased
            (MidProg.add MidProg.empty 2 { fn := sort8StableU32Usize_l2, cc := 0 }) ext
            { tlsBase := 0#64 } (fun o _ => onExit o) 2 0 a
            (fun _ => Bridges.matchGprList 3 a fun xs =>
              (sort8StableU32UsizeSpec dq srcBs mcs).post (xs.map AbiVal.gpr) []))
          fun src dst scratch => ?_
        dsimp only [sort8StableU32UsizeSpec, CallSpec.fn3_void, List.map]
        refine pure_sepConj_elim_left fun _ => ?_
        refine wpProgCall_of_wpPromotedBlock_noKept
          (A := arm64V4Arch)
          (P := MidProg.add MidProg.empty 2 { fn := sort8StableU32Usize_l2, cc := 0 })
          (sym := 2) (mf := { fn := sort8StableU32Usize_l2, cc := 0 })
          Mem2RegPlan.empty (MidProg.lookup_add_eq MidProg.empty 2 _) rfl
          (checkMem2Reg_empty _) rfl fun ab _ => ?_
        dsimp only []
        funcm_enter <;> try exact arm64WpSyscall_frame_l .erased _ _
        funcm_steps
        have hsrc_split : ptsTo src dq srcBs =
            (ptsTo src dq (srcBs.take 64) ∗ ptsTo (src + 64#64) dq (srcBs.drop 64)) := by
          simpa [List.take_append_drop, hlen] using
            ptsTo_append (addr := src) (dq := dq) (bs1 := srcBs.take 64) (bs2 := srcBs.drop 64)
              (by simp [hlen])
        have hscr_split : ptsToUninit scratch 128 =
            (ptsToUninit scratch 64 ∗ ptsToUninit (scratch + 64#64) 64) := by
          simpa using ptsToUninit_add (addr := scratch) (n := 64) (m := 64) (by omega)
        refine wpFuncM_call_bupd (sym := 0) (cc := 1)
          (spec := sort4Fam (srcBs.take 64))
          (F := ptsTo (src + 64#64) dq (srcBs.drop 64) ∗ ptsToUninit dst 128 ∗
            ptsToUninit (scratch + 64#64) 64)
          (MidProg.lookup_add_ne MidProg.empty _ (by decide))
          (Arm64EnvCtx.withCallFam_self _ _ _ _ _)
          (by
            change ptsTo src dq srcBs ∗ ptsToUninit dst 128 ∗ ptsToUninit scratch 128 ⊢
              |==> ((sort4Fam (srcBs.take 64)).pre _ ∗ _)
            dsimp only [sort4Fam, Bridges.matchGprList, sort4StableU32UsizeSpec,
              CallSpec.fn2_void, List.map]
            rw [hsrc_split, hscr_split]
            refine Entails.trans ?_ (bupd_intro _)
            sep_frame)
          fun rs1 => ?_
        change (sort4Fam (srcBs.take 64)).post _ rs1 ∗
          (ptsTo (src + 64#64) dq (srcBs.drop 64) ∗ ptsToUninit dst 128 ∗
            ptsToUninit (scratch + 64#64) 64) ⊢ _
        dsimp only [sort4Fam]
        refine Entails.trans (sepConj_mono matchGprList_1_elim (.refl _)) ?_
        rw [sepExists_sepConj_left]
        refine sepExists_elim fun _ => ?_
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun hrs1 => ?_; subst hrs1
        dsimp only [Bridges.matchGprList, sort4StableU32UsizeSpec, CallSpec.fn2_void, List.map]
        rw [sepExists_sepConj_right, sepExists_sepConj_left]
        refine sepExists_elim fun bsL => Entails.trans (by sep_perm :
          (ptsTo src dq (srcBs.take 64) ∗
            ⌜bsL.length = 64 ∧
              UnstableSortedByKey u32UsizeKey (decodeU32UsizeSlice (srcBs.take 64))
                (decodeU32UsizeSlice bsL)⌝ ∗
            ptsTo scratch .full bsL) ∗
          ptsTo (src + 64#64) dq (srcBs.drop 64) ∗ ptsToUninit dst 128 ∗
          ptsToUninit (scratch + 64#64) 64 ⊢
          ⌜bsL.length = 64 ∧
            UnstableSortedByKey u32UsizeKey (decodeU32UsizeSlice (srcBs.take 64))
              (decodeU32UsizeSlice bsL)⌝ ∗
          (ptsTo src dq (srcBs.take 64) ∗ ptsTo scratch .full bsL ∗
            ptsTo (src + 64#64) dq (srcBs.drop 64) ∗ ptsToUninit dst 128 ∗
            ptsToUninit (scratch + 64#64) 64))
          (pure_sepConj_elim_left fun ⟨hLlen, hLsort⟩ => ?_)
        rcases unstableSortedByKey_u32UsizeKey_iff.mp hLsort with ⟨hLperm, hLpw⟩
        funcm_steps
        refine wpFuncM_call_bupd (sym := 0) (cc := 1)
          (spec := sort4Fam (srcBs.drop 64))
          (F := ptsTo src dq (srcBs.take 64) ∗ ptsTo scratch .full bsL ∗ ptsToUninit dst 128)
          (MidProg.lookup_add_ne MidProg.empty _ (by decide))
          (Arm64EnvCtx.withCallFam_self _ _ _ _ _)
          (by
            change _ ⊢ |==> ((sort4Fam (srcBs.drop 64)).pre _ ∗ _)
            dsimp only [sort4Fam, Bridges.matchGprList, sort4StableU32UsizeSpec,
              CallSpec.fn2_void, List.map]
            refine Entails.trans ?_ (bupd_intro _); sep_frame)
          fun rs2 => ?_
        change (sort4Fam (srcBs.drop 64)).post _ rs2 ∗
          (ptsTo src dq (srcBs.take 64) ∗ ptsTo scratch .full bsL ∗ ptsToUninit dst 128) ⊢ _
        dsimp only [sort4Fam]
        refine Entails.trans (sepConj_mono matchGprList_1_elim (.refl _)) ?_
        rw [sepExists_sepConj_left]
        refine sepExists_elim fun r2 => ?_
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun hrs2 => ?_; subst hrs2
        dsimp only [Bridges.matchGprList, sort4StableU32UsizeSpec, CallSpec.fn2_void, List.map]
        rw [sepExists_sepConj_right, sepExists_sepConj_left]
        refine sepExists_elim fun bsR => Entails.trans (by sep_perm :
          (ptsTo (src + 64#64) dq (srcBs.drop 64) ∗
            ⌜bsR.length = 64 ∧
              UnstableSortedByKey u32UsizeKey (decodeU32UsizeSlice (srcBs.drop 64))
                (decodeU32UsizeSlice bsR)⌝ ∗
            ptsTo (scratch + 64#64) .full bsR) ∗
          ptsTo src dq (srcBs.take 64) ∗ ptsTo scratch .full bsL ∗ ptsToUninit dst 128 ⊢
          ⌜bsR.length = 64 ∧
            UnstableSortedByKey u32UsizeKey (decodeU32UsizeSlice (srcBs.drop 64))
              (decodeU32UsizeSlice bsR)⌝ ∗
          (ptsTo (src + 64#64) dq (srcBs.drop 64) ∗ ptsTo (scratch + 64#64) .full bsR ∗
            ptsTo src dq (srcBs.take 64) ∗ ptsTo scratch .full bsL ∗ ptsToUninit dst 128))
          (pure_sepConj_elim_left fun ⟨hRlen, hRsort⟩ => ?_)
        rcases unstableSortedByKey_u32UsizeKey_iff.mp hRsort with ⟨hRperm, hRpw⟩
        funcm_pure
        rcases sort8_merge_buf_ok ext.symAddr ab (.int .w64 r2) dst scratch bsL bsR
            hLlen hRlen hLpw hRpw with
          ⟨u0, u1, u2, u3, d0, d1, d2, d3, hu0, hu1, hu2, hu3, hd0, hd1, hd2, hd3,
           hpermS, hpwDst, hreach⟩
        have hpermAll :
            List.Perm (decodeU32UsizeSlice (u0 ++ u1 ++ u2 ++ u3 ++ d0 ++ d1 ++ d2 ++ d3))
              (decodeU32UsizeSlice srcBs) :=
          hpermS.trans (by
            rw [decodeU32UsizeSlice_append (by omega : bsL.length % 16 = 0),
              show decodeU32UsizeSlice srcBs =
                decodeU32UsizeSlice (srcBs.take 64) ++ decodeU32UsizeSlice (srcBs.drop 64) by
                  simpa [List.take_append_drop] using
                    decodeU32UsizeSlice_append (a := srcBs.take 64) (b := srcBs.drop 64)
                      (by simp [hlen])]
            exact hLperm.append hRperm)
        have hSortedAll :
            UnstableSortedByKey u32UsizeKey (decodeU32UsizeSlice srcBs)
              (decodeU32UsizeSlice (u0 ++ u1 ++ u2 ++ u3 ++ d0 ++ d1 ++ d2 ++ d3)) :=
          unstableSortedByKey_u32UsizeKey_iff.mpr ⟨hpermAll, hpwDst⟩
        haveI : BufRawSound BufRawSem.empty
            (progArch arm64V4Arch .erased
              (MidProg.add MidProg.empty 2 { fn := sort8StableU32Usize_l2, cc := 0 })
              ext { tlsBase := 0#64 } (fun o _ => onExit o))
            { tlsBase := 0#64 } :=
          instBufRawSoundEmpty _ _
        have hwp := wpPromotedBlock_of_bufReaches
          (A := progArch arm64V4Arch .erased
            (MidProg.add MidProg.empty 2 { fn := sort8StableU32Usize_l2, cc := 0 })
            ext { tlsBase := 0#64 } (fun o _ => onExit o))
          (envCtx := ext) (cfg := { tlsBase := 0#64 }) (ab := ab) (onExit := fun o _ => onExit o)
          (hSysFrame := arm64WpSyscall_frame_l .erased { tlsBase := 0#64 } (fun o _ => onExit o))
          (raw := BufRawSem.empty)
          sort8StableU32Usize_l2 Mem2RegPlan.empty (checkMem2Reg_empty _)
          (spec.post [.int .w64 src, .int .w64 dst, .int .w64 scratch])
          (spec.post [.int .w64 src, .int .w64 dst, .int .w64 scratch]) _
          (ptsTo src dq srcBs) hreach
          (fun _ _ _ _ h => by rcases h with ⟨⟨_, _, h⟩, _⟩; cases h)
          (fun vals _ m' ⟨⟨rv, _, hret⟩, hm'⟩ => by
            cases hret; subst hm'
            have hmerge := ptsTo_merge8 dst hu0 hu1 hu2 hu3 hd0 hd1 hd2 hd3
            have hscrU : ptsTo scratch .full (bsL ++ bsR) ⊢ |==> ptsToUninit scratch 128 :=
              ProofLib.V4.Tactics.bupd_reclaim_ptsTo_len scratch (bsL ++ bsR) 128
                (by simp [hLlen, hRlen])
            change ((ptsTo scratch .full (bsL ++ bsR) ∗ ptsTo dst .full u0 ∗
              ptsTo (dst + 16#64) .full u1 ∗ ptsTo (dst + 32#64) .full u2 ∗
              ptsTo (dst + 48#64) .full u3 ∗ ptsTo (dst + 64#64) .full d0 ∗
              ptsTo (dst + 80#64) .full d1 ∗ ptsTo (dst + 96#64) .full d2 ∗
              ptsTo (dst + 112#64) .full d3 ∗ emp) ∗ ptsTo src dq srcBs) ⊢
              |==> (emp ∗ spec.post _ [rv])
            refine Entails.trans (by sep_frame : _ ⊢
              ptsTo scratch .full (bsL ++ bsR) ∗
              (ptsTo src dq srcBs ∗
                (ptsTo dst .full u0 ∗ ptsTo (dst + 16#64) .full u1 ∗
                  ptsTo (dst + 32#64) .full u2 ∗ ptsTo (dst + 48#64) .full u3 ∗
                  ptsTo (dst + 64#64) .full d0 ∗ ptsTo (dst + 80#64) .full d1 ∗
                  ptsTo (dst + 96#64) .full d2 ∗ ptsTo (dst + 112#64) .full d3))) ?_
            rw [hmerge]
            refine Entails.trans (sepConj_mono hscrU (.refl _))
              (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
            dsimp only [spec, Bridges.matchGprList,
              sort8StableU32UsizeSpec, CallSpec.fn3_void, List.map]
            have hPure : (u0 ++ u1 ++ u2 ++ u3 ++ d0 ++ d1 ++ d2 ++ d3).length = 128 ∧
                UnstableSortedByKey u32UsizeKey (decodeU32UsizeSlice srcBs)
                  (decodeU32UsizeSlice (u0 ++ u1 ++ u2 ++ u3 ++ d0 ++ d1 ++ d2 ++ d3)) :=
              ⟨by simp [hu0, hu1, hu2, hu3, hd0, hd1, hd2, hd3], hSortedAll⟩
            refine Entails.trans ?_ (sepConj_mono (.refl _) (sepConj_mono (.refl _)
              (sepConj_mono (sepExists_intro _ (u0 ++ u1 ++ u2 ++ u3 ++ d0 ++ d1 ++ d2 ++ d3))
                (.refl _))))
            sep_frame)
        refine Entails.trans ?_ hwp
        have hscr_cat : (ptsTo scratch .full bsL ∗ ptsTo (scratch + 64#64) .full bsR) =
            ptsTo scratch .full (bsL ++ bsR) := by
          symm
          simpa [hLlen] using ptsTo_append (addr := scratch) (dq := .full) (bs1 := bsL)
            (bs2 := bsR) (by omega)
        change _ ⊢ (ptsTo scratch .full (bsL ++ bsR) ∗ ptsToUninit dst 16 ∗
          ptsToUninit (dst + 16#64) 16 ∗ ptsToUninit (dst + 32#64) 16 ∗
          ptsToUninit (dst + 48#64) 16 ∗ ptsToUninit (dst + 64#64) 16 ∗
          ptsToUninit (dst + 80#64) 16 ∗ ptsToUninit (dst + 96#64) 16 ∗
          ptsToUninit (dst + 112#64) 16 ∗ emp) ∗ ptsTo src dq srcBs
        rw [← hscr_cat, hsrc_split, ptsToUninit_split8 dst]
        sep_frame)
    have hOk' : AbiCallOk onExit (pl.atomAddr sort8StableU32UsizeCanonAtom.id) ctx
        (V4CallSpec.toAbiSpec sort8StableU32Usize_cc 48 spec) .sysv := by
      simpa [baseExt, ext, stackOf] using hOk
    refine fnSpecAt_of_abiCallOk_conseq (abi := V4CallSpec.toAbiSpec sort8StableU32Usize_cc 48 spec)
      (spec := sort8StableU32UsizeSpec dq srcBs mcs) hStack
      (fun rb => by
        simp only [V4CallSpec.toAbiSpec, spec, readCallConvArgs, sort8StableU32Usize_cc,
          Bridges.matchGprList, Arm64Loc.readMachineRegs, MachineRegs.readGpr,
          Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2, sort8StableU32UsizeSpec, CallSpec.fn3_void,
          CallSig.readArgs, CallSig.c, RegLoc.gprs, CallSpec.a64, CallSpec.listGetD,
          AbiVal.as64, List.map]
        exact .refl _)
      (fun rb _ _ => by
        simp only [V4CallSpec.toAbiSpec, spec, readCallConvArgs, sort8StableU32Usize_cc,
          Bridges.matchGprList, Arm64Loc.readMachineRegs, MachineRegs.readGpr,
          Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2, sort8StableU32UsizeSpec, CallSpec.fn3_void,
          CallSig.readArgs, CallSig.c, RegLoc.gprs, CallSpec.a64, CallSpec.listGetD,
          AbiVal.as64, List.map]
        exact .refl _)
      hOk'
  · exact fnSpecAt_of_abiCallOk (abiCallOk_of_false_pre fun rb => by
      simp only [CallSpec.toAbiSpec, sort8StableU32UsizeSpec, CallSpec.fn3_void,
        CallSig.readArgs, CallSig.c]
      exact pure_sepConj_elim_left fun h => False.elim (hlen h))

/-- Placement-generic `FnSpecAt` template for any `CodeAtom` matching `isSort8StableU32UsizeAtom`. -/
public theorem ruststd_sort8_stable_u32_usize_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (sort4Id : AtomId) (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (hMatch : isSort8StableU32UsizeAtom atom sort4Id panicSym = true)
    (dq : Dfrac) (srcBs : List (BitVec 8)) (mcs : Nat := 48) (hStack : 48 ≤ mcs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSort4 : ∀ (subBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.atomAddr sort4Id) (sort4StableU32UsizeSpec dq subBs 0)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) (sort8StableU32UsizeSpec dq srcBs mcs) := by
  let idMap := ipnsortIdMap2 canonSort8StableU32UsizeAtomId atom.id
    canonSort4StableU32UsizeAtomId sort4Id
  let symMap := sort8SymMap panicSym
  let pl' := pullPlacement0 pl idMap symMap
  have hBytes : atom.bytes = sort8StableU32UsizeCanonAtom.bytes := by
    simp only [isSort8StableU32UsizeAtom, Bool.and_eq_true, beq_iff_eq] at hMatch
    exact hMatch.1.1
  have hRels : atom.relocs = sort8StableU32UsizeCanonAtom.relocs.map (remapReloc0 idMap symMap) := by
    simp only [isSort8StableU32UsizeAtom, Bool.and_eq_true, beq_iff_eq] at hMatch
    exact hMatch.1.2
  have hAlign : Nat.max atom.align 4 % 4 = 0 := by
    simp only [isSort8StableU32UsizeAtom, Bool.and_eq_true, beq_iff_eq] at hMatch
    exact hMatch.2
  have hIdSelf : atom.id = idMap sort8StableU32UsizeCanonAtom.id := by
    change atom.id = ipnsortIdMap2 canonSort8StableU32UsizeAtomId atom.id
      canonSort4StableU32UsizeAtomId sort4Id canonSort8StableU32UsizeAtomId
    simp [ipnsortIdMap2]
  have hIdSort4 : sort4Id = idMap canonSort4StableU32UsizeAtomId := by
    have hNe : (canonSort4StableU32UsizeAtomId == canonSort8StableU32UsizeAtomId) = false := by decide
    simp [idMap, ipnsortIdMap2, hNe]
  have hCode' : ctx ⊢ CodeAtomLoaded sort8StableU32UsizeCanonAtom pl' :=
    Entails.trans hCode
      (codeAtomLoaded_of_retag0_match hIdSelf (by decide) hAlign hBytes hRels (by decide))
  have hVen' : ctx ⊢ AtomVeneersLoaded sort8StableU32UsizeCanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_retag0 hIdSelf hRels)
  have hSort4' : ∀ (subBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl'.atomAddr canonSort4StableU32UsizeAtomId)
        (sort4StableU32UsizeSpec dq subBs 0) := fun subBs => by
    simpa [pl', pullPlacement0_atomAddr, ← hIdSort4] using hSort4 subBs
  have hRes := ruststd_sort8_stable_u32_usize_canon_fnSpecAt (onExit := onExit) (pl := pl')
    dq srcBs mcs hStack hCode' hVen' hSort4'
  simpa [pl', pullPlacement0_atomAddr, ← hIdSelf] using hRes

/-- Placement-generic `AbiCallOk` wrapper for any `CodeAtom` matching `isSort8StableU32UsizeAtom`. -/
public theorem ruststd_sort8_stable_u32_usize_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (sort4Id : AtomId) (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (hMatch : isSort8StableU32UsizeAtom atom sort4Id panicSym = true)
    (dq : Dfrac) (srcBs : List (BitVec 8)) (mcs : Nat := 48) (hStack : 48 ≤ mcs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSort4 : ∀ (subBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.atomAddr sort4Id) (sort4StableU32UsizeSpec dq subBs 0)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (sort8StableU32UsizeSpec dq srcBs mcs).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_sort8_stable_u32_usize_fnSpecAt atom sort4Id panicSym hMatch dq srcBs mcs hStack
      hCode hVen hSort4)

end VerifiedLibraries.RustStd.Sort
