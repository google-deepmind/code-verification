/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Sort.QuicksortU32UsizeHelpers

/-!
# ProofLib V5 Pivot Selection & Partitioning for `quicksort<(u32, usize)>`

Proves the three call-free `BufReaches` components of Rust 1.98.1 `quicksort<(u32, usize)>`:
- `choose_pivot_inline_buf_ok`: inline 3-element pivot median (`blk 10..17 -> blk 19`) for `33 ≤ len < 64`.
- `partition_lt_buf_ok`: 2-element unrolled branchless cyclic `<`-partition (`blk 30..41 -> blk 42`).
- `partition_le_buf_ok`: 2-element unrolled branchless cyclic `≤`-partition (`blk 22..28, 43..46 -> blk 7`)
  when the chosen pivot equals the ancestor pivot.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Sort.QuicksortU32Usize

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5 ProofLib.V4.Tactics
open VerifiedLibraries.RustStd.Pure VerifiedLibraries.RustStd.Sort
open VerifiedLibraries.RustStd.Generated.Sort.QuicksortU32UsizeDecomp

local instance : DecidableRel u32UsizeLt := decU32UsizeLt
local instance : DecidableRel u32UsizeLe := decU32UsizeLe

/-! ## 1. Inline Pivot Selection (`blk 10..17 -> blk 19`) -/

theorem choose_pivot_inline_buf_ok (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (ptr : BitVec 64) (len i1 i2 : Nat) (v21 v22 v23 v24 v25 v26 : Val)
    (bs : List (BitVec 8))
    (hbs : bs.length = 16 * len) (hlim : 16 * len < 2 ^ 64)
    (hi0 : 0 < len) (hi1 : i1 < len) (hi2 : i2 < len) :
    BufReaches qsPfn symAddr ab 0#64
      (fun out m' =>
        (∃ pivIdx : Nat, pivIdx < len ∧
          out = .jump 19 [.int .w64 (ptr + BitVec.ofNat 64 (16 * pivIdx)),
            .int .w64 (ptr + BitVec.ofNat 64 (16 * i1)), .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len),
            v21, v22, v23, v24, v25, v26] []) ∧
        m' = [.init ptr .full bs])
      10 [.int .w64 (ptr + BitVec.ofNat 64 (16 * i1)), .int .w64 (ptr + BitVec.ofNat 64 (16 * i2)),
          .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), v21, v22, v23, v24, v25, v26] []
      [.init ptr .full bs] := by
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    (∃ pivIdx : Nat, pivIdx < len ∧
      out = .jump 19 [.int .w64 (ptr + BitVec.ofNat 64 (16 * pivIdx)),
        .int .w64 (ptr + BitVec.ofNat 64 (16 * i1)), .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len),
        v21, v22, v23, v24, v25, v26] []) ∧
    m' = [.init ptr .full bs]
  have h17 : ∀ (fC : Bool) (x8 : BitVec 64),
      BufReaches qsPfn symAddr ab 0#64 Stop 17
        [.int .w64 (ptr + BitVec.ofNat 64 (16 * i1)), .int .w64 (ptr + BitVec.ofNat 64 (16 * i2)),
         .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), v21, v22, v23, v24, v25, v26, .bool fC, .int .w64 x8] []
        [.init ptr .full bs] := fun fC x8 => by
    buf_enter; buf_pure; refine .done _ _ _ _ ?_
    by_cases hcond : ((x8.truncate 32 ^^^ (if fC then 0#32 else 1#32)) != 0#32) = true
    · simp only [hcond, ↓reduceIte]; exact ⟨⟨i2, hi2, rfl⟩, rfl⟩
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact ⟨⟨i1, hi1, rfl⟩, rfl⟩
  have h15 : ∀ (x9 x10 x8 : BitVec 64),
      BufReaches qsPfn symAddr ab 0#64 Stop 15
        [.int .w64 (ptr + BitVec.ofNat 64 (16 * i1)), .int .w64 (ptr + BitVec.ofNat 64 (16 * i2)),
         .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), v21, v22, v23, v24, v25, v26,
         .int .w64 x9, .int .w64 x10, .int .w64 x8] []
        [.init ptr .full bs] := fun x9 x10 x8 => by
    buf_enter; buf_pure; buf_branch
    · exact h17 _ x8
    · buf_enter; buf_pure; rw [ptr_add_add]
      buf_load 0; · exact BufCell.read_init_w64 ptr .full bs (16 * i1 + 8) (by omega) (by omega)
      buf_pure; rw [ptr_add_add]
      buf_load 0; · exact BufCell.read_init_w64 ptr .full bs (16 * i2 + 8) (by omega) (by omega)
      buf_pure; exact h17 _ x8
  have h14 : ∀ (x9 : BitVec 64) (fC : Bool) (x10 x8 : BitVec 64),
      BufReaches qsPfn symAddr ab 0#64 Stop 14
        [.int .w64 (ptr + BitVec.ofNat 64 (16 * i1)), .int .w64 (ptr + BitVec.ofNat 64 (16 * i2)),
         .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), v21, v22, v23, v24, v25, v26,
         .int .w64 x9, .bool fC, .int .w64 x10, .int .w64 x8] []
        [.init ptr .full bs] := fun x9 fC x10 x8 => by
    buf_enter; buf_pure
    by_cases hc : ((x8.truncate 32 != (if fC then 0#32 else 1#32)) = true)
    · simp only [hc, ↓reduceIte]; refine .done _ _ _ _ ?_
      exact ⟨⟨0, hi0, by simp [Nat.mul_zero]⟩, rfl⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact h15 x9 x10 x8
  have h12 : ∀ (x9 x11 : BitVec 64) (fC : Bool),
      BufReaches qsPfn symAddr ab 0#64 Stop 12
        [.int .w64 (ptr + BitVec.ofNat 64 (16 * i1)), .int .w64 (ptr + BitVec.ofNat 64 (16 * i2)),
         .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), v21, v22, v23, v24, v25, v26,
         .int .w64 x9, .int .w64 x11, .bool fC] []
        [.init ptr .full bs] := fun x9 x11 fC => by
    buf_enter
    buf_load 0; · exact BufCell.read_init_w32 ptr .full bs (16 * i2) (by omega) (by omega)
    buf_pure; buf_branch
    · exact h14 x9 _ _ _
    · buf_enter; buf_pure
      buf_load 0; · exact BufCell.read_init_w64 ptr .full bs 8 (by omega) (by omega)
      buf_pure; rw [ptr_add_add]
      buf_load 0; · exact BufCell.read_init_w64 ptr .full bs (16 * i2 + 8) (by omega) (by omega)
      buf_pure; exact h14 x9 _ _ _
  buf_enter
  buf_load 0; · exact buf_read_init_w32_0 ptr .full bs (by omega) (by omega)
  buf_pure
  buf_load 0; · exact BufCell.read_init_w32 ptr .full bs (16 * i1) (by omega) (by omega)
  buf_pure; buf_branch
  · exact h12 _ _ _
  · buf_enter; buf_pure
    buf_load 0; · exact BufCell.read_init_w64 ptr .full bs 8 (by omega) (by omega)
    buf_pure; rw [ptr_add_add]
    buf_load 0; · exact BufCell.read_init_w64 ptr .full bs (16 * i1 + 8) (by omega) (by omega)
    buf_pure; exact h12 _ _ _

/-! ## 2. Normal Branchless Partition (`partition_lt`, `blk 30..41 -> blk 42`) -/

theorem partition_lt_buf_ok (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (ptr : BitVec 64) (len pivIdx : Nat) (v21 v22 v23 : Val) (bs : List (BitVec 8))
    (abCell : BufCell)
    (habCell : abCell = .uninit (ab 0) 16 ∨ ∃ scr : List (BitVec 8), scr.length = 16 ∧ abCell = .init (ab 0) .full scr)
    (hge33 : 33 ≤ len) (hpiv : pivIdx < len) (hbs : bs.length = 16 * len)
    (hva : ptr.toNat + 16 * len ≤ USER_VA_LIMIT) :
    BufReaches qsPfn symAddr ab 0#64
      (fun out m' =>
        ∃ (leftOut : Nat) (bsOut scrOut : List (BitVec 8)),
          leftOut < len ∧ bsOut.length = 16 * len ∧ scrOut.length = 16 ∧
          decodeU32UsizeAt bsOut 0 = decodeU32UsizeAt bs pivIdx ∧
          List.Perm (decodeU32UsizeSlice bsOut) (decodeU32UsizeSlice bs) ∧
          (∀ k, 1 ≤ k → k < 1 + leftOut → u32UsizeLt (decodeU32UsizeAt bsOut k) (decodeU32UsizeAt bs pivIdx)) ∧
          (∀ k, 1 + leftOut ≤ k → k < len → u32UsizeLe (decodeU32UsizeAt bs pivIdx) (decodeU32UsizeAt bsOut k)) ∧
          out = .jump 42 [.int .w64 (BitVec.ofNat 64 leftOut), .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len),
            v21, v22, v23, .int .w64 (ab 0), .int .w64 (ab 0 + 8#64), .int .w64 112#64] [] ∧
          m' = [.init ptr .full bsOut, .init (ab 0) .full scrOut])
      30 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), v21, v22, v23,
          .int .w64 (ab 0), .int .w64 (ab 0 + 8#64), .int .w64 112#64,
          .int .w64 (BitVec.ofNat 64 (16 * pivIdx)), .int .w64 (ptr + BitVec.ofNat 64 (16 * len))] []
      [.init ptr .full bs, abCell] := by
  have hlim : 16 * len < 2 ^ 64 := by have : USER_VA_LIMIT = 281474976710656 := rfl; omega
  let pivVal := decodeU32UsizeAt bs pivIdx
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ (leftOut : Nat) (bsOut scrOut : List (BitVec 8)),
      leftOut < len ∧ bsOut.length = 16 * len ∧ scrOut.length = 16 ∧
      decodeU32UsizeAt bsOut 0 = pivVal ∧
      List.Perm (decodeU32UsizeSlice bsOut) (decodeU32UsizeSlice bs) ∧
      (∀ k, 1 ≤ k → k < 1 + leftOut → u32UsizeLt (decodeU32UsizeAt bsOut k) pivVal) ∧
      (∀ k, 1 + leftOut ≤ k → k < len → u32UsizeLe pivVal (decodeU32UsizeAt bsOut k)) ∧
      out = .jump 42 [.int .w64 (BitVec.ofNat 64 leftOut), .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len),
        v21, v22, v23, .int .w64 (ab 0), .int .w64 (ab 0 + 8#64), .int .w64 112#64] [] ∧
      m' = [.init ptr .full bsOut, .init (ab 0) .full scrOut]
  buf_enter
  buf_load 0; · exact buf_read_init_w128_0 ptr .full bs (by omega) (by omega)
  buf_pure
  buf_load 0; · exact BufCell.read_init_w128 ptr .full bs (16 * pivIdx) (by omega) (by omega)
  buf_pure
  buf_store 1; · exact buf_write_ab16_w128 (ab 0) abCell _ habCell
  buf_pure
  buf_load 1; · exact buf_read_init_w128_0 (ab 0) .full _ (by rw [val_encodeLE_w128]; simp [Arm64.leBytes128]) (by rw [val_encodeLE_w128]; simp [Arm64.leBytes128])
  buf_store 0; · exact buf_write_init_w128_0 ptr bs _ (by omega) (by omega)
  buf_pure
  buf_store 0; · exact buf_write_init_w128 ptr .full _ (16 * pivIdx) _ (by rw [val_encodeLE_w128, updateBytes_eq_writeSlice, writeSlice_length (by simp [Arm64.leBytes128]; omega)]; omega) (by rw [val_encodeLE_w128, updateBytes_eq_writeSlice, writeSlice_length (by simp [Arm64.leBytes128]; omega)]; omega)
  buf_pure
  rw [val_encodeLE_w128, val_encodeLE_w128, val_encodeLE_w128, updateBytes_eq_writeSlice, updateBytes_eq_writeSlice,
      leBytes128_word128OfBytesLE_eq_readSlice (bs := bs) (off := 0) (by omega),
      leBytes128_word128OfBytesLE_eq_readSlice (bs := bs) (off := 16 * pivIdx) (by omega),
      leBytes128_word128OfBytesLE_eq_readSlice (bs := readSlice bs 0 16) (off := 0) (by rw [readSlice_length (by omega)]; omega),
      show readSlice (readSlice bs 0 16) 0 16 = readSlice bs 0 16 by
        rw [readSlice, List.drop_zero, List.take_of_length_le (by rw [readSlice_length (by omega)]; exact Nat.le_refl _)]]
  let bs0 := writeSlice (writeSlice bs 0 (readSlice bs (16 * pivIdx) 16)) (16 * pivIdx) (readSlice bs 0 16)
  rcases swap0_perm hbs hpiv with ⟨hbs0', hpiv0, hperm0⟩
  have hbs0 : bs0.length = 16 * len := hbs0'
  have hpiv0' : decodeU32UsizeAt bs0 0 = pivVal := hpiv0
  buf_load 0; · exact BufCell.read_init_w32 ptr .full bs0 16 (by omega) (by omega)
  buf_pure
  buf_load 0; · exact BufCell.read_init_w64 ptr .full bs0 24 (by omega) (by omega)
  buf_load 0; · exact buf_read_init_w32_0 ptr .full bs0 (by omega) (by omega)
  buf_pure
  buf_store 1; · exact buf_write_init_w32_0 (ab 0) (readSlice bs 0 16) _ (by rw [readSlice_length (by omega)]; omega) (by rw [readSlice_length (by omega)]; omega)
  buf_pure
  buf_load 0; · exact BufCell.read_init_w64 ptr .full bs0 8 (by omega) (by omega)
  buf_pure
  buf_store 1; · exact buf_write_init_w64 (ab 0) .full _ 8 _ (by rw [updateBytes_w32_length (by rw [readSlice_length (by omega)]; omega), readSlice_length (by omega)]; omega) (by rw [updateBytes_w32_length (by rw [readSlice_length (by omega)]; omega), readSlice_length (by omega)]; omega)
  buf_pure
  rw [val_encodeLE_w32, val_encodeLE_w64, updateBytes_eq_writeSlice, updateBytes_eq_writeSlice]
  let saved16 := writeSlice (writeSlice (readSlice bs 0 16) 0 (Arm64.leBytes32 (Arm64.word32OfBytesLE bs0 16))) 8 (Arm64.leBytes64 (Arm64.word64OfBytesLE bs0 24))
  have hwfS := decodeU32UsizeAt_writeFields (bs := readSlice bs 0 16) (i := 0) (a := Arm64.word32OfBytesLE bs0 16) (b := Arm64.word64OfBytesLE bs0 24) (by rw [readSlice_length (by omega)]; omega)
  have hsaved16_len : saved16.length = 16 := by simpa [saved16, readSlice_length (by omega : 0 + 16 ≤ bs.length)] using hwfS.1
  have hsaved16_dec : decodeU32UsizeAt saved16 0 = decodeU32UsizeAt bs0 1 := by
    simpa [saved16, decodeU32UsizeAt] using hwfS.2.1
  have hp1_eq : Arm64.word32OfBytesLE bs0 0 = pivVal.1 := by simpa [decodeU32UsizeAt] using congrArg Prod.fst hpiv0'
  have hp2_eq : Arm64.word64OfBytesLE bs0 8 = pivVal.2 := by simpa [decodeU32UsizeAt] using congrArg Prod.snd hpiv0'
  rw [hp1_eq, hp2_eq]
  have hsub16 : ptr + BitVec.ofNat 64 (16 * len) - 16#64 = ptr + BitVec.ofNat 64 (16 * (len - 1)) := ptr_sub16 ptr len (by omega)
  have hlt_init : BitVec.ult (ptr + 32#64) (ptr + BitVec.ofNat 64 (16 * (len - 1))) = true := by
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, ← BitVec.lt_def, show (32#64 : BitVec 64) = BitVec.ofNat 64 (16 * 2) from rfl,
        ptr_va_lt_iff hva (by omega) (by omega)]; omega
  rw [hsub16, hlt_init]; simp only [↓reduceIte]
  have htail : ∀ (rem r leftCnt : Nat) (bsCur : List (BitVec 8)),
      (rem = 1 ∨ rem = 2) → r + rem = len + 1 →
      CyclicInv bs0 bsCur (decodeU32UsizeAt saved16 0) len leftCnt r (fun x => u32UsizeLt x pivVal) →
      BufReaches qsPfn symAddr ab 0#64 Stop 39
        [.int .w64 (BitVec.ofNat 64 leftCnt), .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len),
         v21, v22, v23, .int .w64 (ab 0), .int .w64 (ab 0 + 8#64), .int .w64 112#64,
         .int .w64 (ptr + 16#64), .int .w64 (pivVal.1.zeroExtend 64),
         .int .w64 (ptr + BitVec.ofNat 64 (16 * r)), .int .w64 (ptr + BitVec.ofNat 64 (16 * len)),
         .int .w64 pivVal.2, .int .w64 (ptr + BitVec.ofNat 64 (16 * (r - 1)))] []
        [.init ptr .full bsCur, .init (ab 0) .full saved16] := by
    intro rem; induction rem with
    | zero => intro _ _ _ h; omega
    | succ rem' ih =>
      intro r leftCnt bsCur hrem hr hinv
      have hbl := hinv.hlen
      have hleft_le := hinv.hleft
      have hbase16 : ptr + 16#64 + BitVec.ofNat 64 (16 * leftCnt) = ptr + BitVec.ofNat 64 (16 * (1 + leftCnt)) := by
        rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ptr_add_add, show 16 + 16 * leftCnt = 16 * (1 + leftCnt) by omega]
      cases rem' with
      | zero =>
        have hr_eq : r = len := by omega
        subst r
        have h38 : ∀ fC : Bool, fC = !@decide (u32UsizeLt (decodeU32UsizeAt saved16 0) pivVal) (decU32UsizeLt _ _) →
            BufReaches qsPfn symAddr ab 0#64 Stop 38
              [.int .w64 (BitVec.ofNat 64 leftCnt), .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len),
               v21, v22, v23, .int .w64 (ab 0), .int .w64 (ab 0 + 8#64), .int .w64 112#64,
               .int .w64 (ptr + 16#64), .int .w64 (pivVal.1.zeroExtend 64), .bool fC,
               .int .w64 (ptr + BitVec.ofNat 64 (16 * len)), .int .w64 (ptr + BitVec.ofNat 64 (16 * len)),
               .int .w64 pivVal.2, .int .w64 (ptr + BitVec.ofNat 64 (16 * (len - 1))), .int .w64 (ab 0)] []
              [.init ptr .full bsCur, .init (ab 0) .full saved16] := by
          intro fC hfC
          buf_enter; buf_pure; rw [bv64_shl4, hbase16]
          buf_load 0; · exact BufCell.read_init_w128 ptr .full bsCur (16 * (1 + leftCnt)) (by omega) (by omega)
          buf_store 0; · exact buf_write_init_w128 ptr .full bsCur (16 * (len - 1)) _ (by omega) (by omega)
          buf_pure
          buf_load 1; · exact buf_read_init_w128_0 (ab 0) .full saved16 (by omega) (by omega)
          buf_pure; rw [hbase16]
          buf_store 0; · exact buf_write_init_w128 ptr .full _ (16 * (1 + leftCnt)) _ (by rw [updateBytes_w128_length (by omega)]; omega) (by rw [updateBytes_w128_length (by omega)]; omega)
          buf_pure
          try rw [bv32_trunc_zext64]
          rw [val_encodeLE_w128, val_encodeLE_w128, updateBytes_eq_writeSlice, updateBytes_eq_writeSlice,
              leBytes128_word128OfBytesLE_eq_readSlice (by omega), leBytes128_word128OfBytesLE_eq hsaved16_len,
              hfC, bv_flag_lt_add leftCnt (u32UsizeLt (decodeU32UsizeAt saved16 0) pivVal)]
          simp only [beq_self_eq_true, ↓reduceIte]
          have hfin := cyclicInv_finish (P := fun x => u32UsizeLt x pivVal) hsaved16_len hinv
          rcases hfin with ⟨hblOut, hltLenOut, hpivOut, hltOut, hgeOut, hpermOut⟩
          buf_enter; buf_pure
          have hge_false : BitVec.ule (BitVec.ofNat 64 len) (BitVec.ofNat 64 (leftCnt + if u32UsizeLt (decodeU32UsizeAt saved16 0) pivVal then 1 else 0)) = false := by
            rw [BitVec.ule_eq_decide, decide_eq_false_iff_not]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64), Nat.mod_eq_of_lt (by omega : leftCnt + (if u32UsizeLt (decodeU32UsizeAt saved16 0) pivVal then 1 else 0) < 2 ^ 64)]; omega
          rw [hge_false]; simp only [Bool.false_eq_true, ↓reduceIte]; refine .done _ _ _ _ ?_
          exact ⟨_, _, saved16, hltLenOut, hblOut, hsaved16_len, hpivOut.trans hpiv0', hpermOut.trans hperm0,
            hltOut, fun k hk1 hk2 => (u32UsizeLe_iff_not_lt _ _).mpr (hgeOut k hk1 hk2), rfl, rfl⟩
        buf_enter; buf_pure; simp only [beq_self_eq_true, ↓reduceIte]
        buf_load 1; · exact buf_read_init_w32_0 (ab 0) .full saved16 (by omega) (by omega)
        buf_pure
        buf_branch
        · rename_i hne
          have hne' : (decodeU32UsizeAt saved16 0).1 ≠ pivVal.1 := by simpa [decodeU32UsizeAt] using hne
          exact h38 _ (by simpa [decodeU32UsizeAt] using ule_u32Usize_ne (decodeU32UsizeAt saved16 0) pivVal hne')
        · rename_i heq
          have heq' : (decodeU32UsizeAt saved16 0).1 = pivVal.1 := by simpa [decodeU32UsizeAt] using heq
          buf_enter; buf_pure; simp only [beq_self_eq_true, ↓reduceIte]
          buf_load 1; · exact BufCell.read_init_w64 (ab 0) .full saved16 8 (by omega) (by omega)
          buf_pure
          exact h38 _ (by simpa [decodeU32UsizeAt] using ule_u32Usize_eq (decodeU32UsizeAt saved16 0) pivVal heq')
      | succ rem'' =>
        have hr_eq : r = len - 1 := by omega
        have hrem'' : rem'' = 0 := by omega
        subst r; subst rem''
        have hne_ptr : (ptr + BitVec.ofNat 64 (16 * (len - 1)) == ptr + BitVec.ofNat 64 (16 * len)) = false :=
          beq_eq_false_iff_ne.mpr (ptr_va_ne hva (by omega) (Nat.le_refl _) (by omega))
        let curVal := decodeU32UsizeAt bsCur (len - 1)
        have h38 : ∀ fC : Bool, fC = !@decide (u32UsizeLt curVal pivVal) (decU32UsizeLt _ _) →
            BufReaches qsPfn symAddr ab 0#64 Stop 38
              [.int .w64 (BitVec.ofNat 64 leftCnt), .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len),
               v21, v22, v23, .int .w64 (ab 0), .int .w64 (ab 0 + 8#64), .int .w64 112#64,
               .int .w64 (ptr + 16#64), .int .w64 (pivVal.1.zeroExtend 64), .bool fC,
               .int .w64 (ptr + BitVec.ofNat 64 (16 * (len - 1))), .int .w64 (ptr + BitVec.ofNat 64 (16 * len)),
               .int .w64 pivVal.2, .int .w64 (ptr + BitVec.ofNat 64 (16 * (len - 1 - 1))),
               .int .w64 (ptr + BitVec.ofNat 64 (16 * (len - 1)))] []
              [.init ptr .full bsCur, .init (ab 0) .full saved16] := by
          intro fC hfC
          buf_enter; buf_pure; rw [bv64_shl4, hbase16]
          buf_load 0; · exact BufCell.read_init_w128 ptr .full bsCur (16 * (1 + leftCnt)) (by omega) (by omega)
          buf_store 0; · exact buf_write_init_w128 ptr .full bsCur (16 * (len - 1 - 1)) _ (by omega) (by omega)
          buf_pure
          buf_load 0; · exact BufCell.read_init_w128 ptr .full _ (16 * (len - 1)) (by rw [updateBytes_w128_length (by omega)]; omega) (by rw [updateBytes_w128_length (by omega)]; omega)
          buf_pure; rw [hbase16]
          buf_store 0; · exact buf_write_init_w128 ptr .full _ (16 * (1 + leftCnt)) _ (by rw [updateBytes_w128_length (by omega)]; omega) (by rw [updateBytes_w128_length (by omega)]; omega)
          buf_pure
          try rw [bv32_trunc_zext64]
          rw [val_encodeLE_w128, val_encodeLE_w128, updateBytes_eq_writeSlice, updateBytes_eq_writeSlice,
              leBytes128_word128OfBytesLE_eq_readSlice (by omega),
              leBytes128_word128OfBytesLE_eq_readSlice (by rw [writeSlice_length (by rw [readSlice_length (by omega)]; omega)]; omega),
              readSlice_writeSlice_disjoint (by rw [readSlice_length (by omega)]; omega) (by omega) (by rw [readSlice_length (by omega)]; omega),
              hfC, bv_flag_lt_add leftCnt (u32UsizeLt curVal pivVal), hne_ptr]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hadd16 : ptr + BitVec.ofNat 64 (16 * (len - 1)) + 16#64 = ptr + BitVec.ofNat 64 (16 * len) := by
            rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ptr_add_add]; congr 2; omega
          rw [hadd16]
          have hinv' := cyclicInv_step hinv (by omega)
          exact ih len (leftCnt + if u32UsizeLt curVal pivVal then 1 else 0) _ (Or.inl rfl) (by omega) (by simpa [show len - 1 + 1 = len by omega] using hinv')
        buf_enter; buf_pure; rw [hne_ptr]; simp only [Bool.false_eq_true, ↓reduceIte]
        buf_load 0; · exact BufCell.read_init_w32 ptr .full bsCur (16 * (len - 1)) (by omega) (by omega)
        buf_pure
        buf_branch
        · rename_i hne
          have hne' : curVal.1 ≠ pivVal.1 := by simpa [curVal, decodeU32UsizeAt] using hne
          exact h38 _ (by simpa [curVal, decodeU32UsizeAt] using ule_u32Usize_ne curVal pivVal hne')
        · rename_i heq
          have heq' : curVal.1 = pivVal.1 := by simpa [curVal, decodeU32UsizeAt] using heq
          buf_enter; buf_pure; rw [hne_ptr, ptr_add_add]; simp only [Bool.false_eq_true, ↓reduceIte]
          buf_load 0; · exact BufCell.read_init_w64 ptr .full bsCur (16 * (len - 1) + 8) (by omega) (by omega)
          buf_pure
          exact h38 _ (by simpa [curVal, decodeU32UsizeAt] using ule_u32Usize_eq curVal pivVal heq')
  have hmain : ∀ (k r leftCnt : Nat) (bsCur : List (BitVec 8)),
      r + 2 * k ≤ len → len - 2 < r + 2 * k → r < len - 1 →
      CyclicInv bs0 bsCur (decodeU32UsizeAt saved16 0) len leftCnt r (fun x => u32UsizeLt x pivVal) →
      BufReaches qsPfn symAddr ab 0#64 Stop 33
        [.int .w64 (BitVec.ofNat 64 leftCnt), .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len),
         v21, v22, v23, .int .w64 (ab 0), .int .w64 (ab 0 + 8#64), .int .w64 112#64,
         .int .w64 (ptr + 16#64), .int .w64 (pivVal.1.zeroExtend 64),
         .int .w64 (ptr + BitVec.ofNat 64 (16 * r)), .int .w64 (ptr + BitVec.ofNat 64 (16 * len)),
         .int .w64 pivVal.2, .int .w64 (ptr + BitVec.ofNat 64 (16 * (len - 1)))] []
        [.init ptr .full bsCur, .init (ab 0) .full saved16] := by
    intro k; induction k with
    | zero => intro r _ _ _ h1 h2; omega
    | succ k' ih =>
      intro r leftCnt bsCur hle hgt hrlt hinv
      have hbl := hinv.hlen
      have hleft_le := hinv.hleft
      have hbase16 : ptr + 16#64 + BitVec.ofNat 64 (16 * leftCnt) = ptr + BitVec.ofNat 64 (16 * (1 + leftCnt)) := by
        rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ptr_add_add, show 16 + 16 * leftCnt = 16 * (1 + leftCnt) by omega]
      let v1 := decodeU32UsizeAt bsCur r
      let left1 := leftCnt + if u32UsizeLt v1 pivVal then 1 else 0
      have h35 : ∀ fC1 : Bool, fC1 = !@decide (u32UsizeLt v1 pivVal) (decU32UsizeLt _ _) →
          BufReaches qsPfn symAddr ab 0#64 Stop 35
            [.int .w64 (BitVec.ofNat 64 leftCnt), .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len),
             v21, v22, v23, .int .w64 (ab 0), .int .w64 (ab 0 + 8#64), .int .w64 112#64,
             .int .w64 (ptr + 16#64), .int .w64 (pivVal.1.zeroExtend 64), .bool fC1,
             .int .w64 (ptr + BitVec.ofNat 64 (16 * r)), .int .w64 (ptr + BitVec.ofNat 64 (16 * len)),
             .int .w64 pivVal.2, .int .w64 (ptr + BitVec.ofNat 64 (16 * (len - 1))),
             .int .w64 (ptr + BitVec.ofNat 64 (16 * (r - 1)))] []
            [.init ptr .full bsCur, .init (ab 0) .full saved16] := by
        intro fC1 hfC1
        buf_enter; buf_pure
        buf_load 0; · exact BufCell.read_init_w128 ptr .full bsCur (16 * r) (by omega) (by omega)
        buf_pure; rw [bv64_shl4, hbase16]
        buf_load 0; · exact BufCell.read_init_w128 ptr .full bsCur (16 * (1 + leftCnt)) (by omega) (by omega)
        buf_store 0; · exact buf_write_init_w128 ptr .full bsCur (16 * (r - 1)) _ (by omega) (by omega)
        buf_pure; rw [hbase16]
        buf_store 0; · exact buf_write_init_w128 ptr .full _ (16 * (1 + leftCnt)) _ (by rw [updateBytes_w128_length (by omega)]; omega) (by rw [updateBytes_w128_length (by omega)]; omega)
        buf_pure
        rw [val_encodeLE_w128, val_encodeLE_w128, updateBytes_eq_writeSlice, updateBytes_eq_writeSlice,
            leBytes128_word128OfBytesLE_eq_readSlice (by omega), leBytes128_word128OfBytesLE_eq_readSlice (by omega)]
        let bs1 := writeSlice (writeSlice bsCur (16 * (r - 1)) (readSlice bsCur (16 * (1 + leftCnt)) 16)) (16 * (1 + leftCnt)) (readSlice bsCur (16 * r) 16)
        have hinv1 := cyclicInv_step hinv (by omega)
        have hbs1 : bs1.length = 16 * len := hinv1.hlen
        have hleft1_le : 1 + left1 ≤ r := by simpa [left1] using hinv1.hleft
        have hr1_addr : ptr + BitVec.ofNat 64 (16 * r) + 16#64 = ptr + BitVec.ofNat 64 (16 * (r + 1)) := by
          rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ptr_add_add]; congr 2
        buf_load 0; · rw [hr1_addr]; exact BufCell.read_init_w32 ptr .full bs1 (16 * (r + 1)) (by omega) (by omega)
        buf_pure; try rw [bv32_trunc_zext64]; rw [hr1_addr]
        let v2 := decodeU32UsizeAt bs1 (r + 1)
        let left2 := left1 + if u32UsizeLt v2 pivVal then 1 else 0
        have h32 : ∀ fC2 : Bool, fC2 = !@decide (u32UsizeLt v2 pivVal) (decU32UsizeLt _ _) →
            BufReaches qsPfn symAddr ab 0#64 Stop 32
              [.int .w64 (BitVec.ofNat 64 leftCnt), .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len),
               v21, v22, v23, .int .w64 (ab 0), .int .w64 (ab 0 + 8#64), .int .w64 112#64,
               .int .w64 (ptr + 16#64), .int .w64 (pivVal.1.zeroExtend 64), .bool fC2,
               .int .w64 (ptr + BitVec.ofNat 64 (16 * r)), .int .w64 (ptr + BitVec.ofNat 64 (16 * len)),
               .int .w64 pivVal.2, .int .w64 (ptr + BitVec.ofNat 64 (16 * (len - 1))),
               .int .w64 (ptr + BitVec.ofNat 64 (16 * (r + 1))),
               .int .w64 ((if fC1 then 0#32 else 1#32).zeroExtend 64)] []
              [.init ptr .full bs1, .init (ab 0) .full saved16] := by
          intro fC2 hfC2
          buf_enter; buf_pure
          try rw [bv32_trunc_zext64]
          have hbase16_1 : ptr + 16#64 + BitVec.ofNat 64 (16 * left1) = ptr + BitVec.ofNat 64 (16 * (1 + left1)) := by
            rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ptr_add_add, show 16 + 16 * left1 = 16 * (1 + left1) by omega]
          rw [hfC1, bv_flag_lt_add leftCnt (u32UsizeLt v1 pivVal), bv64_shl4, hbase16_1]
          buf_load 0; · exact BufCell.read_init_w128 ptr .full bs1 (16 * (1 + left1)) (by omega) (by omega)
          buf_pure
          buf_store 0; · exact buf_write_init_w128 ptr .full bs1 (16 * r) _ (by omega) (by omega)
          buf_load 0; · exact BufCell.read_init_w128 ptr .full _ (16 * (r + 1)) (by rw [updateBytes_w128_length (by omega)]; omega) (by rw [updateBytes_w128_length (by omega)]; omega)
          buf_pure; rw [hbase16_1]
          buf_store 0; · exact buf_write_init_w128 ptr .full _ (16 * (1 + left1)) _ (by rw [updateBytes_w128_length (by omega)]; omega) (by rw [updateBytes_w128_length (by omega)]; omega)
          buf_pure
          try rw [bv32_trunc_zext64]
          have hdisj : readSlice (writeSlice bs1 (16 * r) (readSlice bs1 (16 * (1 + left1)) 16)) (16 * (r + 1)) 16 =
              readSlice bs1 (16 * (r + 1)) 16 :=
            readSlice_writeSlice_disjoint (by rw [readSlice_length (by omega)]; omega) (by omega) (by rw [readSlice_length (by omega)]; omega)
          rw [val_encodeLE_w128, val_encodeLE_w128, updateBytes_eq_writeSlice, updateBytes_eq_writeSlice,
              leBytes128_word128OfBytesLE_eq_readSlice (by omega),
              leBytes128_word128OfBytesLE_eq_readSlice (by rw [writeSlice_length (by rw [readSlice_length (by omega)]; omega)]; omega),
              hdisj, hfC2, bv_flag_lt_add left1 (u32UsizeLt v2 pivVal)]
          have hr2_addr : ptr + BitVec.ofNat 64 (16 * r) + 32#64 = ptr + BitVec.ofNat 64 (16 * (r + 2)) := by
            rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ptr_add_add]; congr 2
          rw [hr2_addr]
          have hinv2 := cyclicInv_step hinv1 (by omega)
          cases k' with
          | zero =>
            have hge_done : BitVec.ule (ptr + BitVec.ofNat 64 (16 * (len - 1))) (ptr + BitVec.ofNat 64 (16 * (r + 2))) = true := by
              rw [BitVec.ule_eq_decide, decide_eq_true_eq, ← BitVec.le_def, ptr_va_le_iff hva (by omega) (by omega)]; omega
            rw [hge_done]; simp only [↓reduceIte]
            buf_enter; buf_pure; rw [ptr_sub16 ptr (r + 2) (by omega)]
            exact htail (len + 1 - (r + 2)) (r + 2) left2 _ (by omega) (by omega) (by simpa [left2, show r + 1 + 1 = r + 2 by omega] using hinv2)
          | succ k'' =>
            have hge_cont : BitVec.ule (ptr + BitVec.ofNat 64 (16 * (len - 1))) (ptr + BitVec.ofNat 64 (16 * (r + 2))) = false := by
              rw [BitVec.ule_eq_decide, decide_eq_false_iff_not, ← BitVec.le_def, ptr_va_le_iff hva (by omega) (by omega)]; omega
            rw [hge_cont]; simp only [Bool.false_eq_true, ↓reduceIte]
            exact ih (r + 2) left2 _ (by omega) (by omega) (by omega) (by simpa [left2, show r + 1 + 1 = r + 2 by omega] using hinv2)
        buf_branch
        · rename_i hne2
          have hne2' : v2.1 ≠ pivVal.1 := by simpa [v2, decodeU32UsizeAt] using hne2
          rw [hr1_addr]
          exact h32 _ (by simpa [v2, decodeU32UsizeAt] using ule_u32Usize_ne v2 pivVal hne2')
        · rename_i heq2
          have heq2' : v2.1 = pivVal.1 := by simpa [v2, decodeU32UsizeAt] using heq2
          buf_enter; buf_pure
          have haddr24 : ptr + BitVec.ofNat 64 (16 * r) + 24#64 = ptr + BitVec.ofNat 64 (16 * (r + 1) + 8) := by
            rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ptr_add_add]; congr 2
          buf_load 0; · rw [haddr24]; exact BufCell.read_init_w64 ptr .full bs1 (16 * (r + 1) + 8) (by omega) (by omega)
          buf_pure; rw [hr1_addr]
          exact h32 _ (by simpa [v2, decodeU32UsizeAt] using ule_u32Usize_eq v2 pivVal heq2')
      buf_enter; buf_pure
      buf_load 0; · exact BufCell.read_init_w32 ptr .full bsCur (16 * r) (by omega) (by omega)
      buf_pure
      have hprev : ptr + BitVec.ofNat 64 (16 * r) + 18446744073709551600#64 = ptr + BitVec.ofNat 64 (16 * (r - 1)) := by
        rw [show (18446744073709551600#64 : BitVec 64) = 0xfffffffffffffff0#64 from rfl, ptr_add_neg16 ptr r (by have := hinv.hr_lo; omega)]
      rw [hprev]
      buf_branch
      · rename_i hne1
        have hne1' : v1.1 ≠ pivVal.1 := by simpa [v1, decodeU32UsizeAt] using hne1
        exact h35 _ (by simpa [v1, decodeU32UsizeAt] using ule_u32Usize_ne v1 pivVal hne1')
      · rename_i heq1
        have heq1' : v1.1 = pivVal.1 := by simpa [v1, decodeU32UsizeAt] using heq1
        buf_enter; buf_pure; rw [ptr_add_add]
        buf_load 0; · exact BufCell.read_init_w64 ptr .full bsCur (16 * r + 8) (by omega) (by omega)
        buf_pure
        exact h35 _ (by simpa [v1, decodeU32UsizeAt] using ule_u32Usize_eq v1 pivVal heq1')
  have hinv0 := cyclicInv_init hbs0 (by omega) (fun x => u32UsizeLt x pivVal)
  rw [← hsaved16_dec] at hinv0
  have hres := hmain ((len - 2) / 2) 2 0 bs0 (by omega) (by omega) (by omega) hinv0
  rw [show BitVec.ofNat 64 (16 * 2) = 32#64 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl] at hres
  exact hres

/-! ## 3. Equal-Ancestor Partition (`partition_le`, `blk 22..28, 43..46 -> blk 7`) -/

theorem partition_le_buf_ok (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (v0 v1_reg : Val) (ptr : BitVec 64) (len pivIdx : Nat) (v21 v22 : Val) (bs : List (BitVec 8))
    (abCell : BufCell)
    (habCell : abCell = .uninit (ab 0) 16 ∨ ∃ scr : List (BitVec 8), scr.length = 16 ∧ abCell = .init (ab 0) .full scr)
    (hge33 : 33 ≤ len) (hpiv : pivIdx < len) (hbs : bs.length = 16 * len)
    (hva : ptr.toNat + 16 * len ≤ USER_VA_LIMIT) :
    BufReaches qsPfn symAddr ab 0#64
      (fun out m' =>
        ∃ (leftOut : Nat) (bsSw scrOut : List (BitVec 8)),
          leftOut < len ∧ bsSw.length = 16 * len ∧ scrOut.length = 16 ∧
          decodeU32UsizeAt bsSw leftOut = decodeU32UsizeAt bs pivIdx ∧
          List.Perm (decodeU32UsizeSlice bsSw) (decodeU32UsizeSlice bs) ∧
          (∀ k, k < leftOut → u32UsizeLe (decodeU32UsizeAt bsSw k) (decodeU32UsizeAt bs pivIdx)) ∧
          (∀ k, leftOut + 1 ≤ k → k < len → u32UsizeLt (decodeU32UsizeAt bs pivIdx) (decodeU32UsizeAt bsSw k)) ∧
          out = .jump 7 [v0, v1_reg, .int .w64 (ptr + BitVec.ofNat 64 (16 * (leftOut + 1))),
            .int .w64 (BitVec.ofNat 64 (len - (leftOut + 1))), v21, v22, .int .w64 0#64,
            .int .w64 (ab 0), .int .w64 (ab 0 + 8#64), .int .w64 112#64] [] ∧
          m' = [.init ptr .full bsSw, .init (ab 0) .full scrOut])
      22 [v0, v1_reg, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), v21, v22,
          .int .w64 (ab 0), .int .w64 (ab 0 + 8#64), .int .w64 112#64,
          .int .w64 (ptr + BitVec.ofNat 64 (16 * pivIdx)), .int .w64 (ptr + BitVec.ofNat 64 (16 * len))] []
      [.init ptr .full bs, abCell] := by
  have hlim : 16 * len < 2 ^ 64 := by have : USER_VA_LIMIT = 281474976710656 := rfl; omega
  let pivVal := decodeU32UsizeAt bs pivIdx
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ (leftOut : Nat) (bsSw scrOut : List (BitVec 8)),
      leftOut < len ∧ bsSw.length = 16 * len ∧ scrOut.length = 16 ∧
      decodeU32UsizeAt bsSw leftOut = pivVal ∧
      List.Perm (decodeU32UsizeSlice bsSw) (decodeU32UsizeSlice bs) ∧
      (∀ k, k < leftOut → u32UsizeLe (decodeU32UsizeAt bsSw k) pivVal) ∧
      (∀ k, leftOut + 1 ≤ k → k < len → u32UsizeLt pivVal (decodeU32UsizeAt bsSw k)) ∧
      out = .jump 7 [v0, v1_reg, .int .w64 (ptr + BitVec.ofNat 64 (16 * (leftOut + 1))),
        .int .w64 (BitVec.ofNat 64 (len - (leftOut + 1))), v21, v22, .int .w64 0#64,
        .int .w64 (ab 0), .int .w64 (ab 0 + 8#64), .int .w64 112#64] [] ∧
      m' = [.init ptr .full bsSw, .init (ab 0) .full scrOut]
  buf_enter
  buf_load 0; · exact buf_read_init_w128_0 ptr .full bs (by omega) (by omega)
  buf_load 0; · exact BufCell.read_init_w128 ptr .full bs (16 * pivIdx) (by omega) (by omega)
  buf_pure
  buf_store 1; · exact buf_write_ab16_w128 (ab 0) abCell _ habCell
  buf_pure
  buf_load 1; · exact buf_read_init_w128_0 (ab 0) .full _ (by rw [val_encodeLE_w128]; simp [Arm64.leBytes128]) (by rw [val_encodeLE_w128]; simp [Arm64.leBytes128])
  buf_store 0; · exact buf_write_init_w128_0 ptr bs _ (by omega) (by omega)
  buf_store 0; · exact buf_write_init_w128 ptr .full _ (16 * pivIdx) _ (by rw [val_encodeLE_w128, updateBytes_eq_writeSlice, writeSlice_length (by simp [Arm64.leBytes128]; omega)]; omega) (by rw [val_encodeLE_w128, updateBytes_eq_writeSlice, writeSlice_length (by simp [Arm64.leBytes128]; omega)]; omega)
  buf_pure
  rw [val_encodeLE_w128, val_encodeLE_w128, val_encodeLE_w128, updateBytes_eq_writeSlice, updateBytes_eq_writeSlice,
      leBytes128_word128OfBytesLE_eq_readSlice (bs := bs) (off := 0) (by omega),
      leBytes128_word128OfBytesLE_eq_readSlice (bs := bs) (off := 16 * pivIdx) (by omega),
      leBytes128_word128OfBytesLE_eq_readSlice (bs := readSlice bs 0 16) (off := 0) (by rw [readSlice_length (by omega)]; omega),
      show readSlice (readSlice bs 0 16) 0 16 = readSlice bs 0 16 by
        rw [readSlice, List.drop_zero, List.take_of_length_le (by rw [readSlice_length (by omega)]; exact Nat.le_refl _)]]
  let bs0 := writeSlice (writeSlice bs 0 (readSlice bs (16 * pivIdx) 16)) (16 * pivIdx) (readSlice bs 0 16)
  rcases swap0_perm hbs hpiv with ⟨hbs0', hpiv0, hperm0⟩
  have hbs0 : bs0.length = 16 * len := hbs0'
  have hpiv0' : decodeU32UsizeAt bs0 0 = pivVal := hpiv0
  buf_load 0; · exact BufCell.read_init_w32 ptr .full bs0 16 (by omega) (by omega)
  buf_pure
  buf_load 0; · exact BufCell.read_init_w64 ptr .full bs0 24 (by omega) (by omega)
  buf_load 0; · exact buf_read_init_w32_0 ptr .full bs0 (by omega) (by omega)
  buf_pure
  buf_store 1; · exact buf_write_init_w32_0 (ab 0) (readSlice bs 0 16) _ (by rw [readSlice_length (by omega)]; omega) (by rw [readSlice_length (by omega)]; omega)
  buf_pure
  buf_load 0; · exact BufCell.read_init_w64 ptr .full bs0 8 (by omega) (by omega)
  buf_pure
  buf_store 1; · exact buf_write_init_w64 (ab 0) .full _ 8 _ (by rw [updateBytes_w32_length (by rw [readSlice_length (by omega)]; omega), readSlice_length (by omega)]; omega) (by rw [updateBytes_w32_length (by rw [readSlice_length (by omega)]; omega), readSlice_length (by omega)]; omega)
  buf_pure
  rw [val_encodeLE_w32, val_encodeLE_w64, updateBytes_eq_writeSlice, updateBytes_eq_writeSlice]
  let saved16 := writeSlice (writeSlice (readSlice bs 0 16) 0 (Arm64.leBytes32 (Arm64.word32OfBytesLE bs0 16))) 8 (Arm64.leBytes64 (Arm64.word64OfBytesLE bs0 24))
  have hwfS := decodeU32UsizeAt_writeFields (bs := readSlice bs 0 16) (i := 0) (a := Arm64.word32OfBytesLE bs0 16) (b := Arm64.word64OfBytesLE bs0 24) (by rw [readSlice_length (by omega)]; omega)
  have hsaved16_len : saved16.length = 16 := by simpa [saved16, readSlice_length (by omega : 0 + 16 ≤ bs.length)] using hwfS.1
  have hsaved16_dec : decodeU32UsizeAt saved16 0 = decodeU32UsizeAt bs0 1 := by
    simpa [saved16, decodeU32UsizeAt] using hwfS.2.1
  have hp1_eq : Arm64.word32OfBytesLE bs0 0 = pivVal.1 := by simpa [decodeU32UsizeAt] using congrArg Prod.fst hpiv0'
  have hp2_eq : Arm64.word64OfBytesLE bs0 8 = pivVal.2 := by simpa [decodeU32UsizeAt] using congrArg Prod.snd hpiv0'
  rw [hp1_eq, hp2_eq]
  have hsub16 : ptr + BitVec.ofNat 64 (16 * len) - 16#64 = ptr + BitVec.ofNat 64 (16 * (len - 1)) := ptr_sub16 ptr len (by omega)
  have hlt_init : BitVec.ult (ptr + 32#64) (ptr + BitVec.ofNat 64 (16 * (len - 1))) = true := by
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, ← BitVec.lt_def, show (32#64 : BitVec 64) = BitVec.ofNat 64 (16 * 2) from rfl,
        ptr_va_lt_iff hva (by omega) (by omega)]; omega
  rw [hsub16, hlt_init]; simp only [↓reduceIte]
  have htail : ∀ (rem r leftCnt : Nat) (bsCur : List (BitVec 8)),
      (rem = 1 ∨ rem = 2) → r + rem = len + 1 →
      CyclicInv bs0 bsCur (decodeU32UsizeAt saved16 0) len leftCnt r (fun x => u32UsizeLe x pivVal) →
      BufReaches qsPfn symAddr ab 0#64 Stop 45
        [v0, v1_reg, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), v21, v22,
         .int .w64 (ab 0), .int .w64 (ab 0 + 8#64), .int .w64 112#64,
         .int .w64 (ptr + 16#64), .int .w64 (pivVal.1.zeroExtend 64),
         .int .w64 (ptr + BitVec.ofNat 64 (16 * r)), .int .w64 (ptr + BitVec.ofNat 64 (16 * len)),
         .int .w64 pivVal.2, .int .w64 (BitVec.ofNat 64 leftCnt),
         .int .w64 (ptr + BitVec.ofNat 64 (16 * (r - 1)))] []
        [.init ptr .full bsCur, .init (ab 0) .full saved16] := by
    intro rem; induction rem with
    | zero => intro _ _ _ h; omega
    | succ rem' ih =>
      intro r leftCnt bsCur hrem hr hinv
      have hbl := hinv.hlen
      have hleft_le := hinv.hleft
      have hbase16 : ptr + 16#64 + BitVec.ofNat 64 (16 * leftCnt) = ptr + BitVec.ofNat 64 (16 * (1 + leftCnt)) := by
        rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ptr_add_add, show 16 + 16 * leftCnt = 16 * (1 + leftCnt) by omega]
      cases rem' with
      | zero =>
        have hr_eq : r = len := by omega
        subst r
        have h44 : ∀ fC : Bool, fC = !@decide (u32UsizeLt pivVal (decodeU32UsizeAt saved16 0)) (decU32UsizeLt _ _) →
            BufReaches qsPfn symAddr ab 0#64 Stop 44
              [v0, v1_reg, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), v21, v22,
               .int .w64 (ab 0), .int .w64 (ab 0 + 8#64), .int .w64 112#64,
               .int .w64 (ptr + 16#64), .int .w64 (pivVal.1.zeroExtend 64), .bool fC,
               .int .w64 (ptr + BitVec.ofNat 64 (16 * len)), .int .w64 (ptr + BitVec.ofNat 64 (16 * len)),
               .int .w64 pivVal.2, .int .w64 (BitVec.ofNat 64 leftCnt), .int .w64 (ab 0),
               .int .w64 (ptr + BitVec.ofNat 64 (16 * (len - 1)))] []
              [.init ptr .full bsCur, .init (ab 0) .full saved16] := by
          intro fC hfC
          buf_enter; buf_pure; rw [bv64_shl4, hbase16]
          buf_load 0; · exact BufCell.read_init_w128 ptr .full bsCur (16 * (1 + leftCnt)) (by omega) (by omega)
          buf_pure
          buf_store 0; · exact buf_write_init_w128 ptr .full bsCur (16 * (len - 1)) _ (by omega) (by omega)
          buf_pure
          buf_load 1; · exact buf_read_init_w128_0 (ab 0) .full saved16 (by omega) (by omega)
          buf_pure; rw [hbase16]
          buf_store 0; · exact buf_write_init_w128 ptr .full _ (16 * (1 + leftCnt)) _ (by rw [updateBytes_w128_length (by omega)]; omega) (by rw [updateBytes_w128_length (by omega)]; omega)
          buf_pure
          try rw [bv32_trunc_zext64]
          rw [val_encodeLE_w128, val_encodeLE_w128, updateBytes_eq_writeSlice, updateBytes_eq_writeSlice,
              leBytes128_word128OfBytesLE_eq_readSlice (by omega), leBytes128_word128OfBytesLE_eq hsaved16_len,
              hfC, bv_flag_le_add leftCnt (decodeU32UsizeAt saved16 0) pivVal]
          simp only [beq_self_eq_true, ↓reduceIte]
          have hfin := cyclicInv_finish (P := fun x => u32UsizeLe x pivVal) hsaved16_len hinv
          rcases hfin with ⟨hblOut', hltLenOut', hpivOut, hleOut, hgtOut, hpermOut⟩
          let leftOut := leftCnt + if u32UsizeLe (decodeU32UsizeAt saved16 0) pivVal then 1 else 0
          let bsOut := writeSlice (writeSlice bsCur (16 * (len - 1)) (readSlice bsCur (16 * (1 + leftCnt)) 16)) (16 * (1 + leftCnt)) saved16
          have hblOut : bsOut.length = 16 * len := hblOut'
          have hltLenOut : leftOut < len := hltLenOut'
          buf_enter; buf_pure
          have hge_false : BitVec.ule (BitVec.ofNat 64 len) (BitVec.ofNat 64 leftOut) = false := by
            rw [BitVec.ule_eq_decide, decide_eq_false_iff_not]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64), Nat.mod_eq_of_lt (by omega : leftOut < 2 ^ 64)]; omega
          rw [hge_false]; simp only [Bool.false_eq_true, ↓reduceIte]
          buf_enter; buf_pure; rw [bv64_shl4]
          buf_load 0; · exact buf_read_init_w128_0 ptr .full bsOut (by omega) (by omega)
          buf_pure
          buf_load 0; · exact BufCell.read_init_w128 ptr .full bsOut (16 * leftOut) (by omega) (by omega)
          buf_pure
          buf_store 1; · exact buf_write_init_w128_0 (ab 0) saved16 _ (by omega) (by omega)
          buf_pure
          buf_load 1; · exact buf_read_init_w128_0 (ab 0) .full _ (by rw [updateBytes_w128_length (by omega)]; omega) (by rw [updateBytes_w128_length (by omega)]; omega)
          buf_store 0; · exact buf_write_init_w128_0 ptr bsOut _ (by omega) (by omega)
          buf_pure
          buf_store 0; · exact buf_write_init_w128 ptr .full _ (16 * leftOut) _ (by rw [updateBytes_w128_length (by omega)]; omega) (by rw [updateBytes_w128_length (by omega)]; omega)
          buf_pure; refine .done _ _ _ _ ?_
          rw [val_encodeLE_w128, val_encodeLE_w128, val_encodeLE_w128, updateBytes_eq_writeSlice, updateBytes_eq_writeSlice, updateBytes_eq_writeSlice,
              leBytes128_word128OfBytesLE_eq_readSlice (bs := bsOut) (off := 0) (by omega),
              leBytes128_word128OfBytesLE_eq_readSlice (bs := bsOut) (off := 16 * leftOut) (by omega),
              show writeSlice saved16 0 (readSlice bsOut 0 16) = readSlice bsOut 0 16 by
                dsimp only [writeSlice]; simp [hsaved16_len, readSlice_length (by omega : 0 + 16 ≤ bsOut.length)],
              leBytes128_word128OfBytesLE_eq (readSlice_length (by omega)),
              show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ofNat64_add_ofNat, ofNat64_sub_ofNat (by omega : leftOut + 1 ≤ len), bv64_shl4]
          have hsw := swap0_partition_props (P := fun x => u32UsizeLe x pivVal) (Q := fun x => u32UsizeLt pivVal x)
            hblOut hltLenOut hleOut (fun k hk1 hk2 => (u32UsizeLt_iff_not_le _ _).mpr (hgtOut k hk1 hk2))
          rcases hsw with ⟨hbsSw, hpSw, hpivSw, hLSw, hRSw⟩
          exact ⟨leftOut, _, readSlice bsOut 0 16, hltLenOut, hbsSw, readSlice_length (by omega),
            hpivSw.trans (hpivOut.trans hpiv0'), hpSw.trans (hpermOut.trans hperm0), hLSw, hRSw, rfl, rfl⟩
        buf_enter; buf_pure; simp only [beq_self_eq_true, ↓reduceIte]
        buf_load 1; · exact buf_read_init_w32_0 (ab 0) .full saved16 (by omega) (by omega)
        buf_pure
        buf_branch
        · rename_i hne
          have hne' : pivVal.1 ≠ (decodeU32UsizeAt saved16 0).1 := by simpa [decodeU32UsizeAt] using hne
          exact h44 _ (by simpa [decodeU32UsizeAt] using ule_u32Usize_ne pivVal (decodeU32UsizeAt saved16 0) hne')
        · rename_i heq
          have heq' : pivVal.1 = (decodeU32UsizeAt saved16 0).1 := by simpa [decodeU32UsizeAt] using heq
          buf_enter; buf_pure; simp only [beq_self_eq_true, ↓reduceIte]
          buf_load 1; · exact BufCell.read_init_w64 (ab 0) .full saved16 8 (by omega) (by omega)
          buf_pure
          exact h44 _ (by simpa [decodeU32UsizeAt] using ule_u32Usize_eq pivVal (decodeU32UsizeAt saved16 0) heq')
      | succ rem'' =>
        have hr_eq : r = len - 1 := by omega
        have hrem'' : rem'' = 0 := by omega
        subst r; subst rem''
        have hne_ptr : (ptr + BitVec.ofNat 64 (16 * (len - 1)) == ptr + BitVec.ofNat 64 (16 * len)) = false :=
          beq_eq_false_iff_ne.mpr (ptr_va_ne hva (by omega) (Nat.le_refl _) (by omega))
        let curVal := decodeU32UsizeAt bsCur (len - 1)
        have h44 : ∀ fC : Bool, fC = !@decide (u32UsizeLt pivVal curVal) (decU32UsizeLt _ _) →
            BufReaches qsPfn symAddr ab 0#64 Stop 44
              [v0, v1_reg, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), v21, v22,
               .int .w64 (ab 0), .int .w64 (ab 0 + 8#64), .int .w64 112#64,
               .int .w64 (ptr + 16#64), .int .w64 (pivVal.1.zeroExtend 64), .bool fC,
               .int .w64 (ptr + BitVec.ofNat 64 (16 * (len - 1))), .int .w64 (ptr + BitVec.ofNat 64 (16 * len)),
               .int .w64 pivVal.2, .int .w64 (BitVec.ofNat 64 leftCnt),
               .int .w64 (ptr + BitVec.ofNat 64 (16 * (len - 1))),
               .int .w64 (ptr + BitVec.ofNat 64 (16 * (len - 1 - 1)))] []
              [.init ptr .full bsCur, .init (ab 0) .full saved16] := by
          intro fC hfC
          buf_enter; buf_pure; rw [bv64_shl4, hbase16]
          buf_load 0; · exact BufCell.read_init_w128 ptr .full bsCur (16 * (1 + leftCnt)) (by omega) (by omega)
          buf_pure
          buf_store 0; · exact buf_write_init_w128 ptr .full bsCur (16 * (len - 1 - 1)) _ (by omega) (by omega)
          buf_pure
          buf_load 0; · exact BufCell.read_init_w128 ptr .full _ (16 * (len - 1)) (by rw [updateBytes_w128_length (by omega)]; omega) (by rw [updateBytes_w128_length (by omega)]; omega)
          buf_pure; rw [hbase16]
          buf_store 0; · exact buf_write_init_w128 ptr .full _ (16 * (1 + leftCnt)) _ (by rw [updateBytes_w128_length (by omega)]; omega) (by rw [updateBytes_w128_length (by omega)]; omega)
          buf_pure
          try rw [bv32_trunc_zext64]
          rw [val_encodeLE_w128, val_encodeLE_w128, updateBytes_eq_writeSlice, updateBytes_eq_writeSlice,
              leBytes128_word128OfBytesLE_eq_readSlice (by omega),
              leBytes128_word128OfBytesLE_eq_readSlice (by rw [writeSlice_length (by rw [readSlice_length (by omega)]; omega)]; omega),
              readSlice_writeSlice_disjoint (by rw [readSlice_length (by omega)]; omega) (by omega) (by rw [readSlice_length (by omega)]; omega),
              hfC, bv_flag_le_add leftCnt curVal pivVal, hne_ptr]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hadd16 : ptr + BitVec.ofNat 64 (16 * (len - 1)) + 16#64 = ptr + BitVec.ofNat 64 (16 * len) := by
            rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ptr_add_add]; congr 2; omega
          rw [hadd16]
          have hinv' := cyclicInv_step hinv (by omega)
          exact ih len (leftCnt + if u32UsizeLe curVal pivVal then 1 else 0) _ (Or.inl rfl) (by omega) (by simpa [show len - 1 + 1 = len by omega] using hinv')
        buf_enter; buf_pure; rw [hne_ptr]; simp only [Bool.false_eq_true, ↓reduceIte]
        buf_load 0; · exact BufCell.read_init_w32 ptr .full bsCur (16 * (len - 1)) (by omega) (by omega)
        buf_pure
        buf_branch
        · rename_i hne
          have hne' : pivVal.1 ≠ curVal.1 := by simpa [curVal, decodeU32UsizeAt] using hne
          exact h44 _ (by simpa [curVal, decodeU32UsizeAt] using ule_u32Usize_ne pivVal curVal hne')
        · rename_i heq
          have heq' : pivVal.1 = curVal.1 := by simpa [curVal, decodeU32UsizeAt] using heq
          buf_enter; buf_pure; rw [hne_ptr, ptr_add_add]; simp only [Bool.false_eq_true, ↓reduceIte]
          buf_load 0; · exact BufCell.read_init_w64 ptr .full bsCur (16 * (len - 1) + 8) (by omega) (by omega)
          buf_pure
          exact h44 _ (by simpa [curVal, decodeU32UsizeAt] using ule_u32Usize_eq pivVal curVal heq')
  have hmain : ∀ (k r leftCnt : Nat) (bsCur : List (BitVec 8)),
      r + 2 * k ≤ len → len - 2 < r + 2 * k → r < len - 1 →
      CyclicInv bs0 bsCur (decodeU32UsizeAt saved16 0) len leftCnt r (fun x => u32UsizeLe x pivVal) →
      BufReaches qsPfn symAddr ab 0#64 Stop 25
        [v0, v1_reg, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), v21, v22,
         .int .w64 (ab 0), .int .w64 (ab 0 + 8#64), .int .w64 112#64,
         .int .w64 (ptr + 16#64), .int .w64 (pivVal.1.zeroExtend 64),
         .int .w64 (ptr + BitVec.ofNat 64 (16 * r)), .int .w64 (ptr + BitVec.ofNat 64 (16 * len)),
         .int .w64 pivVal.2, .int .w64 (BitVec.ofNat 64 leftCnt),
         .int .w64 (ptr + BitVec.ofNat 64 (16 * (len - 1)))] []
        [.init ptr .full bsCur, .init (ab 0) .full saved16] := by
    intro k; induction k with
    | zero => intro r _ _ _ h1 h2; omega
    | succ k' ih =>
      intro r leftCnt bsCur hle hgt hrlt hinv
      have hbl := hinv.hlen
      have hleft_le := hinv.hleft
      have hbase16 : ptr + 16#64 + BitVec.ofNat 64 (16 * leftCnt) = ptr + BitVec.ofNat 64 (16 * (1 + leftCnt)) := by
        rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ptr_add_add, show 16 + 16 * leftCnt = 16 * (1 + leftCnt) by omega]
      let v1 := decodeU32UsizeAt bsCur r
      let left1 := leftCnt + if u32UsizeLe v1 pivVal then 1 else 0
      have h27 : ∀ fC1 : Bool, fC1 = !@decide (u32UsizeLt pivVal v1) (decU32UsizeLt _ _) →
          BufReaches qsPfn symAddr ab 0#64 Stop 27
            [v0, v1_reg, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), v21, v22,
             .int .w64 (ab 0), .int .w64 (ab 0 + 8#64), .int .w64 112#64,
             .int .w64 (ptr + 16#64), .int .w64 (pivVal.1.zeroExtend 64), .bool fC1,
             .int .w64 (ptr + BitVec.ofNat 64 (16 * r)), .int .w64 (ptr + BitVec.ofNat 64 (16 * len)),
             .int .w64 pivVal.2, .int .w64 (BitVec.ofNat 64 leftCnt),
             .int .w64 (ptr + BitVec.ofNat 64 (16 * (len - 1))),
             .int .w64 (ptr + BitVec.ofNat 64 (16 * (r - 1)))] []
            [.init ptr .full bsCur, .init (ab 0) .full saved16] := by
        intro fC1 hfC1
        buf_enter; buf_pure
        buf_load 0; · exact BufCell.read_init_w128 ptr .full bsCur (16 * r) (by omega) (by omega)
        buf_pure; rw [bv64_shl4, hbase16]
        buf_load 0; · exact BufCell.read_init_w128 ptr .full bsCur (16 * (1 + leftCnt)) (by omega) (by omega)
        buf_store 0; · exact buf_write_init_w128 ptr .full bsCur (16 * (r - 1)) _ (by omega) (by omega)
        buf_pure; rw [hbase16]
        buf_store 0; · exact buf_write_init_w128 ptr .full _ (16 * (1 + leftCnt)) _ (by rw [updateBytes_w128_length (by omega)]; omega) (by rw [updateBytes_w128_length (by omega)]; omega)
        buf_pure
        rw [val_encodeLE_w128, val_encodeLE_w128, updateBytes_eq_writeSlice, updateBytes_eq_writeSlice,
            leBytes128_word128OfBytesLE_eq_readSlice (by omega), leBytes128_word128OfBytesLE_eq_readSlice (by omega)]
        let bs1 := writeSlice (writeSlice bsCur (16 * (r - 1)) (readSlice bsCur (16 * (1 + leftCnt)) 16)) (16 * (1 + leftCnt)) (readSlice bsCur (16 * r) 16)
        have hinv1 := cyclicInv_step hinv (by omega)
        have hbs1 : bs1.length = 16 * len := hinv1.hlen
        have hleft1_le : 1 + left1 ≤ r := by simpa [left1] using hinv1.hleft
        have hr1_addr : ptr + BitVec.ofNat 64 (16 * r) + 16#64 = ptr + BitVec.ofNat 64 (16 * (r + 1)) := by
          rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ptr_add_add]; congr 2
        buf_load 0; · rw [hr1_addr]; exact BufCell.read_init_w32 ptr .full bs1 (16 * (r + 1)) (by omega) (by omega)
        buf_pure; try rw [bv32_trunc_zext64]; rw [hr1_addr]
        let v2 := decodeU32UsizeAt bs1 (r + 1)
        let left2 := left1 + if u32UsizeLe v2 pivVal then 1 else 0
        have h24 : ∀ fC2 : Bool, fC2 = !@decide (u32UsizeLt pivVal v2) (decU32UsizeLt _ _) →
            BufReaches qsPfn symAddr ab 0#64 Stop 24
              [v0, v1_reg, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), v21, v22,
               .int .w64 (ab 0), .int .w64 (ab 0 + 8#64), .int .w64 112#64,
               .int .w64 (ptr + 16#64), .int .w64 (pivVal.1.zeroExtend 64), .bool fC2,
               .int .w64 (ptr + BitVec.ofNat 64 (16 * r)), .int .w64 (ptr + BitVec.ofNat 64 (16 * len)),
               .int .w64 pivVal.2, .int .w64 (BitVec.ofNat 64 leftCnt),
               .int .w64 ((if fC1 then 0#32 else 1#32).zeroExtend 64),
               .int .w64 (ptr + BitVec.ofNat 64 (16 * (len - 1))),
               .int .w64 (ptr + BitVec.ofNat 64 (16 * (r + 1)))] []
              [.init ptr .full bs1, .init (ab 0) .full saved16] := by
          intro fC2 hfC2
          buf_enter; buf_pure
          try rw [bv32_trunc_zext64]
          have hbase16_1 : ptr + 16#64 + BitVec.ofNat 64 (16 * left1) = ptr + BitVec.ofNat 64 (16 * (1 + left1)) := by
            rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ptr_add_add, show 16 + 16 * left1 = 16 * (1 + left1) by omega]
          rw [hfC1, bv_flag_le_add leftCnt v1 pivVal, bv64_shl4, hbase16_1]
          buf_load 0; · exact BufCell.read_init_w128 ptr .full bs1 (16 * (1 + left1)) (by omega) (by omega)
          buf_pure
          buf_store 0; · exact buf_write_init_w128 ptr .full bs1 (16 * r) _ (by omega) (by omega)
          buf_load 0; · exact BufCell.read_init_w128 ptr .full _ (16 * (r + 1)) (by rw [updateBytes_w128_length (by omega)]; omega) (by rw [updateBytes_w128_length (by omega)]; omega)
          buf_pure; rw [hbase16_1]
          buf_store 0; · exact buf_write_init_w128 ptr .full _ (16 * (1 + left1)) _ (by rw [updateBytes_w128_length (by omega)]; omega) (by rw [updateBytes_w128_length (by omega)]; omega)
          buf_pure
          try rw [bv32_trunc_zext64]
          have hdisj : readSlice (writeSlice bs1 (16 * r) (readSlice bs1 (16 * (1 + left1)) 16)) (16 * (r + 1)) 16 =
              readSlice bs1 (16 * (r + 1)) 16 :=
            readSlice_writeSlice_disjoint (by rw [readSlice_length (by omega)]; omega) (by omega) (by rw [readSlice_length (by omega)]; omega)
          rw [val_encodeLE_w128, val_encodeLE_w128, updateBytes_eq_writeSlice, updateBytes_eq_writeSlice,
              leBytes128_word128OfBytesLE_eq_readSlice (by omega),
              leBytes128_word128OfBytesLE_eq_readSlice (by rw [writeSlice_length (by rw [readSlice_length (by omega)]; omega)]; omega),
              hdisj, hfC2, bv_flag_le_add left1 v2 pivVal]
          have hr2_addr : ptr + BitVec.ofNat 64 (16 * r) + 32#64 = ptr + BitVec.ofNat 64 (16 * (r + 2)) := by
            rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ptr_add_add]; congr 2
          rw [hr2_addr]
          have hinv2 := cyclicInv_step hinv1 (by omega)
          cases k' with
          | zero =>
            have hge_done : BitVec.ule (ptr + BitVec.ofNat 64 (16 * (len - 1))) (ptr + BitVec.ofNat 64 (16 * (r + 2))) = true := by
              rw [BitVec.ule_eq_decide, decide_eq_true_eq, ← BitVec.le_def, ptr_va_le_iff hva (by omega) (by omega)]; omega
            rw [hge_done]; simp only [↓reduceIte]
            buf_enter; buf_pure; rw [ptr_sub16 ptr (r + 2) (by omega)]
            exact htail (len + 1 - (r + 2)) (r + 2) left2 _ (by omega) (by omega) (by simpa [left2, show r + 1 + 1 = r + 2 by omega] using hinv2)
          | succ k'' =>
            have hge_cont : BitVec.ule (ptr + BitVec.ofNat 64 (16 * (len - 1))) (ptr + BitVec.ofNat 64 (16 * (r + 2))) = false := by
              rw [BitVec.ule_eq_decide, decide_eq_false_iff_not, ← BitVec.le_def, ptr_va_le_iff hva (by omega) (by omega)]; omega
            rw [hge_cont]; simp only [Bool.false_eq_true, ↓reduceIte]
            exact ih (r + 2) left2 _ (by omega) (by omega) (by omega) (by simpa [left2, show r + 1 + 1 = r + 2 by omega] using hinv2)
        buf_branch
        · rename_i hne2
          have hne2' : pivVal.1 ≠ v2.1 := by simpa [v2, decodeU32UsizeAt] using hne2
          rw [hr1_addr]
          exact h24 _ (by simpa [v2, decodeU32UsizeAt] using ule_u32Usize_ne pivVal v2 hne2')
        · rename_i heq2
          have heq2' : pivVal.1 = v2.1 := by simpa [v2, decodeU32UsizeAt] using heq2
          buf_enter; buf_pure
          have haddr24 : ptr + BitVec.ofNat 64 (16 * r) + 24#64 = ptr + BitVec.ofNat 64 (16 * (r + 1) + 8) := by
            rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ptr_add_add]; congr 2
          buf_load 0; · rw [haddr24]; exact BufCell.read_init_w64 ptr .full bs1 (16 * (r + 1) + 8) (by omega) (by omega)
          buf_pure; rw [hr1_addr]
          exact h24 _ (by simpa [v2, decodeU32UsizeAt] using ule_u32Usize_eq pivVal v2 heq2')
      buf_enter; buf_pure
      buf_load 0; · exact BufCell.read_init_w32 ptr .full bsCur (16 * r) (by omega) (by omega)
      buf_pure
      have hprev : ptr + BitVec.ofNat 64 (16 * r) + 18446744073709551600#64 = ptr + BitVec.ofNat 64 (16 * (r - 1)) := by
        rw [show (18446744073709551600#64 : BitVec 64) = 0xfffffffffffffff0#64 from rfl, ptr_add_neg16 ptr r (by have := hinv.hr_lo; omega)]
      rw [hprev]
      buf_branch
      · rename_i hne1
        have hne1' : pivVal.1 ≠ v1.1 := by simpa [v1, decodeU32UsizeAt] using hne1
        exact h27 _ (by simpa [v1, decodeU32UsizeAt] using ule_u32Usize_ne pivVal v1 hne1')
      · rename_i heq1
        have heq1' : pivVal.1 = v1.1 := by simpa [v1, decodeU32UsizeAt] using heq1
        buf_enter; buf_pure; rw [ptr_add_add]
        buf_load 0; · exact BufCell.read_init_w64 ptr .full bsCur (16 * r + 8) (by omega) (by omega)
        buf_pure
        exact h27 _ (by simpa [v1, decodeU32UsizeAt] using ule_u32Usize_eq pivVal v1 heq1')
  have hinv0 := cyclicInv_init hbs0 (by omega) (fun x => u32UsizeLe x pivVal)
  rw [← hsaved16_dec] at hinv0
  have hres := hmain ((len - 2) / 2) 2 0 bs0 (by omega) (by omega) (by omega) hinv0
  rw [show BitVec.ofNat 64 (16 * 2) = 32#64 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl] at hres
  exact hres

end VerifiedLibraries.RustStd.Sort.QuicksortU32Usize

end
