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
import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortPairV5Helpers
import VerifiedLibraries.RustStd.Generated.Sort.HeapsortU32U32Decomp

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open AtomSep AtomSep.Pure AtomSep.ABI AtomSep.ABI.V2 AtomSep.ObjLink AsmCore.Process
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Generated.Sort.HeapsortU32U32Decomp

/-! ## 1. Calling-Convention & Stack Facts -/

private theorem heapsortU32U32_cc_eq : heapsortU32U32_cc = aapcs64CallConv 2 0 0 0 false := by
  decide

private theorem heapsortU32U32_stack_eq :
    heapsortU32U32_hints.frameSize + heapsortU32U32_hints.maxCalleeStack = 0 := rfl

/-! ## 2. Buffer-Level Symbolic Execution (`BufReaches`) -/

private theorem heapsortU32U32_bufReaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (ptr : BitVec 64) (n : Nat) (bsInit : List (BitVec 8))
    (hlen : bsInit.length = 8 * n) (hn : 8 * n < 2 ^ 64) :
    ∃ bsOut : List (BitVec 8),
      bsOut.length = 8 * n ∧
      UnstableSortedByKey u32PairKey (decodeU32PairSlice bsInit) (decodeU32PairSlice bsOut) ∧
      BufReaches (promoteFn heapsortU32U32_l2 Mem2RegPlan.empty) symAddr ab 0#64
        (fun out m' => (∃ nrs, out = .ret [] nrs) ∧ m' = [.init ptr .full bsOut])
        heapsortU32U32_l2.entry
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n)]
        (initRegs Mem2RegPlan.empty)
        [.init ptr .full bsInit] := by
  let pfn := promoteFn heapsortU32U32_l2 Mem2RegPlan.empty
  let Reach (b : BlockId) (vs : List Val) (bs : List (BitVec 8)) : Prop :=
    ∃ bsOut : List (BitVec 8),
      bsOut.length = 8 * n ∧
      UnstableSortedByKey u32PairKey (decodeU32PairSlice bsInit) (decodeU32PairSlice bsOut) ∧
      BufReaches pfn symAddr ab 0#64
        (fun out m' => (∃ nrs, out = .ret [] nrs) ∧ m' = [.init ptr .full bsOut])
        b vs [] [.init ptr .full bs]
  let R2 (m : Nat) (bs : List (BitVec 8)) : Prop :=
    if m = 0 then
      Reach 2 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n), .int .w64 0#64] bs
    else
      Reach 3 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n), .int .w64 (BitVec.ofNat 64 m)] bs
  let R5 (m node : Nat) (bs : List (BitVec 8)) : Prop :=
    Reach 5
      [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n), .int .w64 (BitVec.ofNat 64 m),
        .int .w64 (BitVec.ofNat 64 node)] bs
  let R9 (m hi node : Nat) (bs : List (BitVec 8)) : Prop :=
    Reach 9
      [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n), .int .w64 (BitVec.ofNat 64 m),
        .int .w64 (BitVec.ofNat 64 node), .int .w64 (BitVec.ofNat 64 hi),
        .int .w64 (BitVec.ofNat 64 (2 * node + 1)), .int .w64 (BitVec.ofNat 64 (2 * node))] bs
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨bsInit, hlen, ?_, ?_⟩
    · rw [unstableSortedByKey_u32PairKey_iff]
      exact ⟨.refl _, pairwise_iff_forall_lt.mpr fun _ _ hi => by
        rw [decodeU32PairSlice_length hlen] at hi; omega⟩
    · buf_enter; buf_pure; buf_branch
      · exfalso; rename_i h; exact absurd h (by decide)
      · buf_enter; buf_ret; exact ⟨⟨[], rfl⟩, rfl⟩
  · have h2_enter : ∀ m bs, m ≤ n + n / 2 → R2 m bs →
        Reach 2 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n), .int .w64 (BitVec.ofNat 64 m)] bs := by
      intro m bs hm h
      dsimp only [R2] at h
      cases m with
      | zero => simpa using h
      | succ m' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte] at h
        rcases h with ⟨bsOut, hl, hs, hreach⟩
        refine ⟨bsOut, hl, hs, ?_⟩
        buf_enter; buf_pure; buf_branch
        · exfalso; rename_i h0
          exact bv64_ne (by omega : m' + 1 < 2 ^ 64) (by omega : 0 < 2 ^ 64) (by omega)
            (beq_iff_eq.mp h0)
        · exact hreach
    have h2_zero : ∀ bs, bs.length = bsInit.length →
        List.Perm (decodeU32PairSlice bs) (decodeU32PairSlice bsInit) →
        List.Pairwise u32PairLe (decodeU32PairSlice bs) → R2 0 bs := by
      intro bs hl hp hs
      dsimp only [R2]; simp only [↓reduceIte]
      refine ⟨bs, hl.trans hlen, unstableSortedByKey_u32PairKey_iff.mpr ⟨hp, hs⟩, ?_⟩
      buf_enter; buf_pure; buf_branch
      · buf_enter; buf_ret; exact ⟨⟨[], rfl⟩, rfl⟩
      · exfalso; rename_i h0; exact absurd (by decide : (0#64 == 0#64) = true) h0
    have h2_ph1 : ∀ m bs, n ≤ m → m < n + n / 2 → bs.length = 8 * n →
        R5 m (m - n) bs → R2 (m + 1) bs := by
      intro m bs hnm hm _ hcont
      dsimp only [R2, R5] at hcont ⊢; simp only [Nat.succ_ne_zero, ↓reduceIte]
      rcases hcont with ⟨bsOut, hl, hs, hcont⟩
      refine ⟨bsOut, hl, hs, ?_⟩
      buf_enter; buf_pure
      rw [ofNat64_sub_ofNat (by omega : 1 ≤ m + 1), Nat.add_sub_cancel]
      buf_branch
      · rw [ofNat64_sub_ofNat hnm]; exact hcont
      · exfalso
        simp only [BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : m < 2 ^ 64)] at *
        omega
    have h2_ph2 : ∀ m bs, m < n → bs.length = 8 * n →
        R5 m 0 (swapSlice 8 bs 0 m) → R2 (m + 1) bs := by
      intro m bs hmn hbl hcont
      dsimp only [R2, R5] at hcont ⊢; simp only [Nat.succ_ne_zero, ↓reduceIte]
      rcases hcont with ⟨bsOut, hl, hs, hcont⟩
      refine ⟨bsOut, hl, hs, ?_⟩
      buf_enter; buf_pure
      rw [ofNat64_sub_ofNat (by omega : 1 ≤ m + 1), Nat.add_sub_cancel]
      buf_branch
      · exfalso
        simp only [BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : m < 2 ^ 64)] at *
        omega
      · buf_enter; buf_pure; rw [bv64_shl3]
        buf_load 0
        · exact bufCell_read_raw_w64 ptr _ .full bs rfl (by omega) (by omega)
        buf_pure
        buf_load 0
        · exact bufCell_read_raw_w64 ptr ptr .full bs (off := 0) (by simp) (by omega) (by omega)
        buf_store 0
        · exact bufCell_write_raw_w64 ptr ptr bs _ (off := 0) (by simp) (by omega) (by omega)
        buf_pure; rw [bv64_shl3]
        buf_store 0
        · exact bufCell_write_raw_w64 ptr _ _ _ rfl
            (by rw [writeSlice_length (by simp [AsmCore.leBytes64]; omega)]; omega)
            (by rw [writeSlice_length (by simp [AsmCore.leBytes64]; omega)]; omega)
        buf_br
        simp only [leBytes64_word64OfBytesLE_eq_readSlice (by omega : 8 * m + 8 ≤ bs.length),
          leBytes64_word64OfBytesLE_eq_readSlice (by omega : 0 + 8 ≤ bs.length)]
        simpa [swapSlice] using hcont
    have h5_step : ∀ m node bs, m < n + n / 2 → node < n → bs.length = 8 * n →
        (if min n m ≤ 2 * node + 1 then R2 m bs else R9 m (min n m) node bs) →
        R5 m node bs := by
      intro m node bs hm hnode _ hcont
      have hmin :
          (if (BitVec.ofNat 64 n).ult (BitVec.ofNat 64 m) = true then
            BitVec.ofNat 64 n else BitVec.ofNat 64 m) = BitVec.ofNat 64 (min n m) := by
        simp only [BitVec.ult_eq_decide, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : m < 2 ^ 64),
          Nat.min_def]
        by_cases h1 : n < m
        · simp [h1, show n ≤ m by omega]
        · by_cases h2 : n = m
          · subst h2; simp
          · simp [h1, show ¬ (n ≤ m) by omega]
      by_cases hle : min n m ≤ 2 * node + 1
      · have hcont' : Reach 2 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n),
            .int .w64 (BitVec.ofNat 64 m)] bs :=
          h2_enter m bs (by omega) (by simpa [hle] using hcont)
        rcases hcont' with ⟨bsOut, hl, hs, hreach⟩
        refine ⟨bsOut, hl, hs, ?_⟩
        buf_enter; buf_pure; rw [bvInsertBits64_1_62_ofNat (by omega), hmin]; buf_branch
        · exact hreach
        · exfalso
          simp only [BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : min n m < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 2 * node + 1 < 2 ^ 64)] at *
          omega
      · have hcont' : R9 m (min n m) node bs := by simpa [hle] using hcont
        dsimp only [R9] at hcont'
        rcases hcont' with ⟨bsOut, hl, hs, hreach⟩
        refine ⟨bsOut, hl, hs, ?_⟩
        buf_enter; buf_pure; rw [bvInsertBits64_1_62_ofNat (by omega), hmin]; buf_branch
        · exfalso
          simp only [BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : min n m < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 2 * node + 1 < 2 ^ 64)] at *
          omega
        · buf_enter; buf_pure; rw [bv64_shl1]; exact hreach
    have h9_step : ∀ m hi node bs, m < n + n / 2 → hi ≤ n → 2 * node + 1 < hi → bs.length = 8 * n →
        letI := u32PairOrd.decLt
        let c :=
          if _ : 2 * node + 2 < hi then
            if u32PairOrd.lt (decodeU32PairAt bs (2 * node + 1)) (decodeU32PairAt bs (2 * node + 2))
            then 2 * node + 2 else 2 * node + 1
          else 2 * node + 1
        (u32PairOrd.le (decodeU32PairAt bs c) (decodeU32PairAt bs node) →
          R2 m bs → R9 m hi node bs) ∧
        (u32PairOrd.lt (decodeU32PairAt bs node) (decodeU32PairAt bs c) →
          (if hi ≤ 2 * c + 1 then R2 m (swapSlice 8 bs node c)
            else R9 m hi c (swapSlice 8 bs node c)) →
          R9 m hi node bs) := by
      intro m hi node bs hm hhi hc1 hbl
      letI := u32PairOrd.decLt
      let c :=
        if _ : 2 * node + 2 < hi then
          if u32PairOrd.lt (decodeU32PairAt bs (2 * node + 1)) (decodeU32PairAt bs (2 * node + 2))
          then 2 * node + 2 else 2 * node + 1
        else 2 * node + 1
      have hcb : c < hi := by dsimp only [c]; split <;> (try split) <;> omega
      have h9_to_14 :
          Reach 14
            [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n), .int .w64 (BitVec.ofNat 64 m),
              .int .w64 (BitVec.ofNat 64 node), .int .w64 (BitVec.ofNat 64 hi),
              .int .w64 (BitVec.ofNat 64 c)] bs →
          R9 m hi node bs := by
        rintro ⟨bsOut, hl, hs, h14⟩
        refine ⟨bsOut, hl, hs, ?_⟩
        buf_enter; buf_pure; rw [ofNat64_add_ofNat]
        by_cases hc2 : 2 * node + 2 < hi
        · have hc_def : c =
              if u32PairOrd.lt (decodeU32PairAt bs (2 * node + 1)) (decodeU32PairAt bs (2 * node + 2))
              then 2 * node + 2 else 2 * node + 1 := by
            dsimp only [c]; rw [dite_eq_left_of_eq_true (eq_true hc2)]
          buf_branch
          · exfalso
            simp only [BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : hi < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 2 * node + 2 < 2 ^ 64)] at *
            omega
          · buf_enter; buf_pure; rw [bv64_shl3, bv64_shl3]
            buf_load 0
            · exact bufCell_read_raw_w32 ptr _ .full bs rfl (by omega) (by omega)
            buf_load 0
            · exact bufCell_read_raw_w32 ptr _ .full bs rfl (by omega) (by omega)
            buf_pure
            have h12 : ∀ (b : Bool),
                b = !@decide (u32PairOrd.lt (decodeU32PairAt bs (2 * node + 1))
                      (decodeU32PairAt bs (2 * node + 2))) (u32PairOrd.decLt _ _) →
                BufReaches pfn symAddr ab 0#64
                  (fun out m' => (∃ nrs, out = .ret [] nrs) ∧ m' = [.init ptr .full bsOut])
                  12
                  [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n), .int .w64 (BitVec.ofNat 64 m),
                    .int .w64 (BitVec.ofNat 64 node), .int .w64 (BitVec.ofNat 64 hi),
                    .int .w64 (BitVec.ofNat 64 (2 * node + 1)), .bool b]
                  [] [.init ptr .full bs] := fun b hb => by
              buf_enter; buf_pure; subst hb
              by_cases hlt :
                  u32PairOrd.lt (decodeU32PairAt bs (2 * node + 1))
                    (decodeU32PairAt bs (2 * node + 2))
              · simp only [hlt, decide_true, Bool.not_true, hc_def, ↓reduceIte] at h14 ⊢
                simpa [show BitVec.ofNat 64 (2 * node + 1) + 1#64 = BitVec.ofNat 64 (2 * node + 2)
                  by rw [ofNat64_add_ofNat]] using h14
              · simp only [hlt, decide_false, Bool.not_false, hc_def, ↓reduceIte] at h14 ⊢
                simpa using h14
            buf_branch
            · rename_i hne1
              have hne1' : (decodeU32PairAt bs (2 * node + 1)).1 ≠
                  (decodeU32PairAt bs (2 * node + 2)).1 := by simpa [decodeU32PairAt] using hne1
              exact h12 _ (uge_bvLex_ne (decodeU32PairAt bs (2 * node + 1))
                (decodeU32PairAt bs (2 * node + 2)) hne1')
            · rename_i heq1
              have heq1' : (decodeU32PairAt bs (2 * node + 1)).1 =
                  (decodeU32PairAt bs (2 * node + 2)).1 := by simpa [decodeU32PairAt] using heq1
              buf_enter; buf_pure; rw [ptr_add_add]
              buf_load 0
              · exact bufCell_read_raw_w32 ptr _ .full bs rfl (by omega) (by omega)
              buf_pure; rw [ptr_add_add]
              buf_load 0
              · exact bufCell_read_raw_w32 ptr _ .full bs rfl (by omega) (by omega)
              buf_pure
              exact h12 _ (uge_bvLex_eq (decodeU32PairAt bs (2 * node + 1))
                (decodeU32PairAt bs (2 * node + 2)) heq1')
        · have hc_def : c = 2 * node + 1 := by
            dsimp only [c]; rw [dite_eq_right_of_eq_false (eq_false hc2)]
          buf_branch
          · buf_enter; buf_pure; simpa [hc_def] using h14
          · exfalso
            simp only [BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : hi < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 2 * node + 2 < 2 ^ 64)] at *
            omega
      have h8_step :
          (if hi ≤ 2 * c + 1 then R2 m (swapSlice 8 bs node c)
            else R9 m hi c (swapSlice 8 bs node c)) →
          Reach 8
            [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n), .int .w64 (BitVec.ofNat 64 m),
              .int .w64 (ptr + BitVec.ofNat 64 (8 * c)), .int .w64 (BitVec.ofNat 64 hi),
              .int .w64 (ptr + BitVec.ofNat 64 (8 * node)), .int .w64 (BitVec.ofNat 64 c)] bs := by
        intro hcont
        have hsw_eq :
            writeSlice (writeSlice bs (8 * node) (AsmCore.leBytes64 (AsmCore.word64OfBytesLE bs (8 * c))))
              (8 * c) (AsmCore.leBytes64 (AsmCore.word64OfBytesLE bs (8 * node))) =
            swapSlice 8 bs node c := by
          simp only [leBytes64_word64OfBytesLE_eq_readSlice (by omega : 8 * c + 8 ≤ bs.length),
            leBytes64_word64OfBytesLE_eq_readSlice (by omega : 8 * node + 8 ≤ bs.length), swapSlice]
        by_cases hle : hi ≤ 2 * c + 1
        · have hcont' : Reach 2 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n),
              .int .w64 (BitVec.ofNat 64 m)] (swapSlice 8 bs node c) :=
            h2_enter m _ (by omega) (by simpa [hle] using hcont)
          rcases hcont' with ⟨bsOut, hl, hs, hreach⟩
          refine ⟨bsOut, hl, hs, ?_⟩
          buf_enter; buf_pure
          buf_load 0
          · exact bufCell_read_raw_w64 ptr _ .full bs rfl (by omega) (by omega)
          buf_load 0
          · exact bufCell_read_raw_w64 ptr _ .full bs rfl (by omega) (by omega)
          buf_pure; rw [bvInsertBits64_1_62_ofNat (by omega)]
          buf_store 0
          · exact bufCell_write_raw_w64 ptr _ bs _ rfl (by omega) (by omega)
          buf_pure; rw [bv64_shl1]
          buf_store 0
          · exact bufCell_write_raw_w64 ptr _ _ _ rfl
              (by rw [writeSlice_length (by simp [AsmCore.leBytes64]; omega)]; omega)
              (by rw [writeSlice_length (by simp [AsmCore.leBytes64]; omega)]; omega)
          buf_pure; rw [hsw_eq]; buf_branch
          · exact hreach
          · exfalso
            simp only [BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : hi < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 2 * c + 1 < 2 ^ 64)] at *
            omega
        · have hcont' : R9 m hi c (swapSlice 8 bs node c) := by simpa [hle] using hcont
          dsimp only [R9] at hcont'
          rcases hcont' with ⟨bsOut, hl, hs, hreach⟩
          refine ⟨bsOut, hl, hs, ?_⟩
          buf_enter; buf_pure
          buf_load 0
          · exact bufCell_read_raw_w64 ptr _ .full bs rfl (by omega) (by omega)
          buf_load 0
          · exact bufCell_read_raw_w64 ptr _ .full bs rfl (by omega) (by omega)
          buf_pure; rw [bvInsertBits64_1_62_ofNat (by omega)]
          buf_store 0
          · exact bufCell_write_raw_w64 ptr _ bs _ rfl (by omega) (by omega)
          buf_pure; rw [bv64_shl1]
          buf_store 0
          · exact bufCell_write_raw_w64 ptr _ _ _ rfl
              (by rw [writeSlice_length (by simp [AsmCore.leBytes64]; omega)]; omega)
              (by rw [writeSlice_length (by simp [AsmCore.leBytes64]; omega)]; omega)
          buf_pure; rw [hsw_eq]; buf_branch
          · exfalso
            simp only [BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : hi < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 2 * c + 1 < 2 ^ 64)] at *
            omega
          · exact hreach
      refine ⟨fun hle hcont => h9_to_14 ?_, fun hlt hcont => h9_to_14 ?_⟩
      · rcases h2_enter m bs (by omega) hcont with ⟨bsOut, hl, hs, hreach⟩
        refine ⟨bsOut, hl, hs, ?_⟩
        buf_enter; buf_pure; rw [bv64_shl3, bv64_shl3]
        buf_load 0
        · exact bufCell_read_raw_w32 ptr _ .full bs rfl (by omega) (by omega)
        buf_load 0
        · exact bufCell_read_raw_w32 ptr _ .full bs rfl (by omega) (by omega)
        buf_pure; buf_branch
        · rename_i heq1
          have heq1' : (decodeU32PairAt bs node).1 = (decodeU32PairAt bs c).1 := by
            simpa [decodeU32PairAt] using heq1
          have h2le := ((bvLex_cmp_cases (decodeU32PairAt bs node) (decodeU32PairAt bs c)).1 heq1').1.mpr hle
          buf_enter; buf_pure; rw [ptr_add_add]
          buf_load 0
          · exact bufCell_read_raw_w32 ptr _ .full bs rfl (by omega) (by omega)
          buf_pure; rw [ptr_add_add]
          buf_load 0
          · exact bufCell_read_raw_w32 ptr _ .full bs rfl (by omega) (by omega)
          buf_pure; buf_branch
          · exact hreach
          · exfalso; simp only [BitVec.ule_eq_decide, decide_eq_true_eq, decodeU32PairAt] at *; omega
        · rename_i hne1
          have hne1' : (decodeU32PairAt bs node).1 ≠ (decodeU32PairAt bs c).1 := by
            simpa [decodeU32PairAt] using hne1
          have h1le := ((bvLex_cmp_cases (decodeU32PairAt bs node) (decodeU32PairAt bs c)).2 hne1').1.mpr hle
          buf_enter; buf_pure; buf_branch
          · buf_enter; buf_br; exact hreach
          · exfalso; simp only [BitVec.ule_eq_decide, decide_eq_true_eq, decodeU32PairAt] at *; omega
      · rcases h8_step hcont with ⟨bsOut, hl, hs, hreach⟩
        refine ⟨bsOut, hl, hs, ?_⟩
        buf_enter; buf_pure; rw [bv64_shl3, bv64_shl3]
        buf_load 0
        · exact bufCell_read_raw_w32 ptr _ .full bs rfl (by omega) (by omega)
        buf_load 0
        · exact bufCell_read_raw_w32 ptr _ .full bs rfl (by omega) (by omega)
        buf_pure; buf_branch
        · rename_i heq1
          have heq1' : (decodeU32PairAt bs node).1 = (decodeU32PairAt bs c).1 := by
            simpa [decodeU32PairAt] using heq1
          have h2lt := ((bvLex_cmp_cases (decodeU32PairAt bs node) (decodeU32PairAt bs c)).1 heq1').2.mpr hlt
          buf_enter; buf_pure; rw [ptr_add_add]
          buf_load 0
          · exact bufCell_read_raw_w32 ptr _ .full bs rfl (by omega) (by omega)
          buf_pure; rw [ptr_add_add]
          buf_load 0
          · exact bufCell_read_raw_w32 ptr _ .full bs rfl (by omega) (by omega)
          buf_pure; buf_branch
          · exfalso; simp only [BitVec.ule_eq_decide, decide_eq_true_eq, decodeU32PairAt] at *; omega
          · exact hreach
        · rename_i hne1
          have hne1' : (decodeU32PairAt bs node).1 ≠ (decodeU32PairAt bs c).1 := by
            simpa [decodeU32PairAt] using hne1
          have h1lt := ((bvLex_cmp_cases (decodeU32PairAt bs node) (decodeU32PairAt bs c)).2 hne1').2.mpr hlt
          buf_enter; buf_pure; buf_branch
          · exfalso; simp only [BitVec.ule_eq_decide, decide_eq_true_eq, decodeU32PairAt] at *; omega
          · exact hreach
    have hdrv := heapsort_buf_driver_ok u32PairOrd 8 n bsInit decodeU32PairSlice decodeU32PairAt hlen
      (fun _ hb => decodeU32PairSlice_length hb)
      (fun _ _ hk hb => decodeU32PairSlice_getElem hb hk)
      (fun bs i j hb hi hj => by rw [swapSlice_length hb hi hj, hb])
      (fun bs i j hb hi hj => decodeU32PairSlice_swapSlice hb hi hj)
      R2 R5 R9 h2_zero h2_ph1 h2_ph2 h5_step h9_step
    dsimp only [R2] at hdrv; simp only [show n + n / 2 ≠ 0 by omega, ↓reduceIte] at hdrv
    rcases hdrv with ⟨bsOut, hl, hs, hreach⟩
    refine ⟨bsOut, hl, hs, ?_⟩
    buf_enter; buf_pure; rw [bv64_shr (s := 1) (by omega), ofNat64_add_ofNat]
    buf_branch
    · exact hreach
    · exfalso; rename_i h0
      exact bv64_ne (by omega : n + n / 2 < 2 ^ 64) (by omega : 0 < 2 ^ 64) (by omega)
        (by simpa [Nat.pow_one] using h0)

/-! ## 3. Public Machine-Level Contracts (`FnSpecAt` & `AbiCallOk`) -/

private theorem ruststd_heapsort_u32_u32_canon_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (bs : List (BitVec 8)) (len : Nat) (mcs : Nat := 0)
    (hCode : ctx ⊢ CodeAtomLoaded heapsortU32U32CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded heapsortU32U32CanonAtom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr heapsortU32U32CanonAtom.id)
      (heapsortU32U32Spec bs len mcs) := by
  let envCtx := Arm64EnvCtx.empty (fun _ => 0#64) heapsortU32U32_ccTable
  have hLower : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr heapsortU32U32CanonAtom.id) ctx
      envCtx (aapcs64CallConv 2 0 0 0 false) 0 .sysv heapsortU32U32_l2 := by
    have h := heapsortU32U32_lowerSound onExit pl ctx envCtx hCode hVen
    rwa [heapsortU32U32_cc_eq, heapsortU32U32_stack_eq] at h
  refine fnSpecAt_of_callSpec_funcIR_buf_noTpidr (ccId := 0) (plan := Mem2RegPlan.empty)
    (checkMem2Reg_empty heapsortU32U32_l2) rfl rfl (Nat.zero_le mcs) hLower ?_
  intro args ab
  dsimp only [V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, heapsortU32U32Spec, CallSpec.fn2_void]
  refine Bridges.matchGprList_elim2
    (Q := fun a => BufWitness (promoteFn heapsortU32U32_l2 Mem2RegPlan.empty) envCtx.symAddr ab 0#64
      heapsortU32U32_l2.entry a (initRegs Mem2RegPlan.empty)
      (fun rets => Bridges.matchGprList 2 a fun xs_1 => Bridges.matchGprList 0 rets fun _ =>
        ∃ₛ bs' : List (BitVec 8),
          ⌜bs'.length = 8 * len ∧
            UnstableSortedByKey u32PairKey (decodeU32PairSlice bs) (decodeU32PairSlice bs')⌝ ∗
          ptsTo (CallSpec.a64 (xs_1.map AbiVal.gpr) 0) .full bs'))
    fun ptr aLen => ?_
  dsimp only [List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
  refine pure_sepConj_elim_left fun ⟨hLenEq, hBsLen, hLenLt⟩ => ?_
  subst hLenEq
  rcases heapsortU32U32_bufReaches envCtx.symAddr ab ptr len bs hBsLen hLenLt with
    ⟨bs', hBsLen', hSort, hReach⟩
  refine bufWitness_intro (m₀ := [.init ptr .full bs]) (m₁ := [.init ptr .full bs'])
    (F := emp) (rets := []) hReach ?_ ?_
  · simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]
    exact Entails.refl _
  · simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp,
      Bridges.matchGprList]
    dsimp only [List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
    exact Entails.trans (pure_sepConj_intro_left ⟨hBsLen', hSort⟩ (Entails.refl _))
      (sepExists_intro (fun y =>
        ⌜y.length = 8 * len ∧
          UnstableSortedByKey u32PairKey (decodeU32PairSlice bs) (decodeU32PairSlice y)⌝ ∗
        ptsTo ptr .full y) bs')

/-- Machine-level V2 `FnSpecAt` contract for any ELF `CodeAtom` matching
    `isHeapsortU32U32Atom`. -/
public theorem ruststd_heapsort_u32_u32_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (bs : List (BitVec 8)) (len : Nat) (mcs : Nat := 0)
    (hMatch : isHeapsortU32U32Atom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) (heapsortU32U32Spec bs len mcs) := by
  have hM : atom.bytes = heapsortU32U32CanonAtom.bytes ∧
      atom.relocs = [] ∧ Nat.max atom.align 4 % 4 = 0 := by
    unfold isHeapsortU32U32Atom isZeroRelocSortAtom at hMatch
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hMatch
    exact ⟨hMatch.1.1, hMatch.1.2, hMatch.2⟩
  let idMap := ipnsortIdMap1 canonHeapsortU32U32AtomId atom.id
  let pl' : LinkPlacement := pullPlacement0 pl idMap id
  have hCanonId : heapsortU32U32CanonAtom.id = canonHeapsortU32U32AtomId := rfl
  have hCanonRel : heapsortU32U32CanonAtom.relocs = [] := rfl
  have hId : atom.id = idMap heapsortU32U32CanonAtom.id := by
    simp [idMap, ipnsortIdMap1, hCanonId]
  have hRels : atom.relocs = heapsortU32U32CanonAtom.relocs.map (remapReloc0 idMap id) := by
    simp [hM.2.1, hCanonRel]
  have hAddr : pl'.atomAddr heapsortU32U32CanonAtom.id = pl.atomAddr atom.id := by
    simp [pl', pullPlacement0, hId]
  have hCode' : ctx ⊢ CodeAtomLoaded heapsortU32U32CanonAtom pl' :=
    Entails.trans hCode
      (codeAtomLoaded_of_retag0_match hId rfl hM.2.2 hM.1 hRels rfl)
  have hVen' : ctx ⊢ AtomVeneersLoaded heapsortU32U32CanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_retag0 hId hRels)
  rw [← hAddr]
  exact ruststd_heapsort_u32_u32_canon_fnSpecAt bs len mcs hCode' hVen'

/-- V1 `AbiCallOk` wrapper for any ELF `CodeAtom` matching `isHeapsortU32U32Atom`. -/
public theorem ruststd_heapsort_u32_u32_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (bs : List (BitVec 8)) (len : Nat) (mcs : Nat := 0)
    (hMatch : isHeapsortU32U32Atom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (heapsortU32U32Spec bs len mcs).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt (ruststd_heapsort_u32_u32_fnSpecAt atom bs len mcs hMatch hCode hVen)

end VerifiedLibraries.RustStd.Sort
