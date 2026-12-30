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
import VerifiedLibraries.RustStd.Generated.Sort.IpnsortU32UsizeDecomp

/-!
# ProofLib V5 Machine-Code Proof for Rust 1.98.1 `ipnsort<(u32, usize)>`

Verifies `core::slice::sort::unstable::ipnsort<(u32, usize), PartialOrd::lt>` (89 AArch64
instructions, `frameSize = 0`, single `.jump26` tail-call relocation to `quicksort<(u32, usize)>`)
via ProofLib V5 (`BufReaches` + `MidProg`) over `IpnsortU32UsizeDecomp.ipnsortU32Usize_l2`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Generated.Sort.IpnsortU32UsizeDecomp

/-! ## 1. Reverse-Loop Driver & Tier-1 `BufReaches` Proof -/

private theorem rev_buf_driver_u32usize (len : Nat) (bs0 : List (BitVec 8))
    (R : Nat → Nat → List (BitVec 8) → Prop) (hlen : bs0.length = 16 * len) (hge2 : 2 ≤ len)
    (hdone : ∀ bs', bs'.length = 16 * len →
      decodeU32UsizeSlice bs' = (decodeU32UsizeSlice bs0).reverse →
      ∀ i cur, cur.length = 16 * len → i + 1 = len / 2 →
      bs' = swapSlice16Split cur i (len - 1 - i) → R i 1 cur)
    (hstep : ∀ rem i cur, cur.length = 16 * len → i + (rem + 2) = len / 2 →
      R (i + 1) (rem + 1) (swapSlice16Split cur i (len - 1 - i)) → R i (rem + 2) cur) :
    R 0 (len / 2) bs0 := by
  have hlen0 : (decodeU32UsizeSlice bs0).length = len := decodeU32UsizeSlice_length hlen
  have hloop : ∀ rem i cur (hcl : cur.length = 16 * len), 1 ≤ rem → i + rem = len / 2 →
      (∀ k (hk : k < len),
        (decodeU32UsizeSlice cur)[k]'(by rw [decodeU32UsizeSlice_length hcl]; exact hk) =
          if k < i ∨ len - i ≤ k then
            (decodeU32UsizeSlice bs0)[len - 1 - k]'(by rw [hlen0]; omega)
          else (decodeU32UsizeSlice bs0)[k]'(by rw [hlen0]; exact hk)) →
      R i rem cur := by
    intro rem
    induction rem with
    | zero => intro _ _ _ h; omega
    | succ rem ih =>
      intro i cur hcl _ hsum hinv
      let cur' := swapSlice16Split cur i (len - 1 - i)
      have hcl' : cur'.length = 16 * len :=
        (swapSlice16Split_length (by omega) (by omega)).trans hcl
      have hinv' : ∀ k (hk : k < len),
          (decodeU32UsizeSlice cur')[k]'(by rw [decodeU32UsizeSlice_length hcl']; exact hk) =
            if k < i + 1 ∨ len - (i + 1) ≤ k then
              (decodeU32UsizeSlice bs0)[len - 1 - k]'(by rw [hlen0]; omega)
            else (decodeU32UsizeSlice bs0)[k]'(by rw [hlen0]; exact hk) := fun k hk => by
        have hdec : decodeU32UsizeSlice cur' =
            listSwap (decodeU32UsizeSlice cur) i (len - 1 - i) :=
          decodeU32UsizeSlice_swapSlice16Split hcl (by omega) (by omega) (by omega)
        have hg :
            (decodeU32UsizeSlice cur')[k]'(by rw [decodeU32UsizeSlice_length hcl']; exact hk) =
            (listSwap (decodeU32UsizeSlice cur) i (len - 1 - i))[k]'(by
              rw [listSwap_length, decodeU32UsizeSlice_length hcl]; exact hk) := by
          grind
        rw [hg]
        simpa [hlen0] using listSwap_rev_step (decodeU32UsizeSlice bs0) (decodeU32UsizeSlice cur) i
          (by rw [decodeU32UsizeSlice_length hcl, hlen0]) (by omega)
          (fun k' hk' => by simpa [hlen0] using hinv k' (by omega)) k (by omega)
      cases rem with
      | zero =>
        exact hdone cur' hcl'
          (listSwap_rev_done (decodeU32UsizeSlice bs0) (decodeU32UsizeSlice cur')
            (by rw [decodeU32UsizeSlice_length hcl', hlen0])
            (fun k hk => by
              simpa [hlen0, show i + 1 = len / 2 by omega] using hinv' k (by omega)))
          i cur hcl hsum rfl
      | succ rem' =>
        exact hstep rem' i cur hcl hsum (ih (i + 1) cur' hcl' (by omega) (by omega) hinv')
  exact hloop (len / 2) 0 bs0 hlen (by omega) (by omega)
    (fun k hk => by simp [Nat.not_lt_zero, show ¬ len ≤ k by omega])

private theorem ipnsort_u32usize_buf_ok (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (ptr : BitVec 64) (len : Nat) (isLess : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 16 * len) (hlim : 16 * len < 2 ^ 64) :
    BufReaches (promoteFn ipnsortU32Usize_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' =>
        (∃ bs' nrs, out = .ret [] nrs ∧ m' = [.init ptr .full bs'] ∧ bs'.length = 16 * len ∧
          List.Perm (decodeU32UsizeSlice bs') (decodeU32UsizeSlice bs) ∧
          List.Pairwise u32UsizeLe (decodeU32UsizeSlice bs')) ∨
        (∃ nrs, out = .jump 31
            [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 isLess] nrs ∧
          m' = [.init ptr .full bs] ∧ 2 ≤ len))
      0 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 isLess] []
      [.init ptr .full bs] := by
  let pfn := promoteFn ipnsortU32Usize_l2 Mem2RegPlan.empty
  let Stop (out : StepOutcome) (m' : BufMem) : Prop :=
    (∃ bs' nrs, out = .ret [] nrs ∧ m' = [.init ptr .full bs'] ∧ bs'.length = 16 * len ∧
      List.Perm (decodeU32UsizeSlice bs') (decodeU32UsizeSlice bs) ∧
      List.Pairwise u32UsizeLe (decodeU32UsizeSlice bs')) ∨
    (∃ nrs, out = .jump 31
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 isLess] nrs ∧
      m' = [.init ptr .full bs] ∧ 2 ≤ len)
  have hblk1 : ∀ bs', bs'.length = 16 * len →
      List.Perm (decodeU32UsizeSlice bs') (decodeU32UsizeSlice bs) →
      List.Pairwise u32UsizeLe (decodeU32UsizeSlice bs') →
      BufReaches pfn symAddr ab 0#64 Stop 1 [] [] [.init ptr .full bs'] := fun bs' hbl hp hs => by
    buf_enter; buf_ret; exact Or.inl ⟨bs', [], rfl, rfl, hbl, hp, hs⟩
  buf_enter; buf_pure
  by_cases hge2 : 2 ≤ len
  · have hblk31 : BufReaches pfn symAddr ab 0#64 Stop 31
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 isLess] []
        [.init ptr .full bs] := by
      apply BufReaches.done; exact Or.inr ⟨[], rfl, rfl, hge2⟩
    have hblk10_0 : List.Pairwise u32UsizeLe (decodeU32UsizeSlice bs) →
        BufReaches pfn symAddr ab 0#64 Stop 10
          [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 0#64] []
          [.init ptr .full bs] := fun hpw => by
      buf_enter; buf_pure; buf_branch
      · exact hblk1 bs hlen (.refl _) hpw
      · exfalso; simp_all
    have hblk10_1 :
        (∀ k, k + 1 < len →
          u32UsizeOrd.lt (decodeU32UsizeAt bs (k + 1)) (decodeU32UsizeAt bs k)) →
        BufReaches pfn symAddr ab 0#64 Stop 10
          [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 1#64] []
          [.init ptr .full bs] := fun hdec => by
      buf_enter; buf_pure; buf_branch
      · exfalso; simp_all
      · buf_enter; buf_pure
        rw [bv64_shl4, bv64_shr (s := 1) (by omega), show len / 2 ^ 1 = len / 2 by omega,
          show ptr + BitVec.ofNat 64 (16 * len) - 16#64 = ptr + BitVec.ofNat 64 (16 * (len - 1 - 0)) by
            rw [show (16 * len : Nat) = 16 * (len - 1 - 0) + 16 by omega, ← ofNat64_add_ofNat]
            bv_solve]
        let Rrev i rem cur :=
          BufReaches pfn symAddr ab 0#64 Stop 12
            [.int .w64 (ptr + BitVec.ofNat 64 (16 * i)),
             .int .w64 (ptr + BitVec.ofNat 64 (16 * (len - 1 - i))),
             .int .w64 (BitVec.ofNat 64 rem)] [] [.init ptr .full cur]
        have hrev_step : ∀ i rem cur, cur.length = 16 * len → i < len / 2 → 1 ≤ rem → rem < 2 ^ 64 →
            (if rem = 1 then
               BufReaches pfn symAddr ab 0#64 Stop 13 [] []
                 [.init ptr .full (swapSlice16Split cur i (len - 1 - i))]
             else Rrev (i + 1) (rem - 1) (swapSlice16Split cur i (len - 1 - i))) →
            Rrev i rem cur := fun i rem cur hcl hi hrem hrem64 hcont => by
          dsimp only [Rrev] at hcont ⊢
          buf_enter
          buf_load 0
          · exact BufCell.read_init_w128 ptr .full cur (16 * (len - 1 - i)) (by omega) (by omega)
          buf_load 0; · exact BufCell.read_init_w32 ptr .full cur (16 * i) (by omega) (by omega)
          buf_pure; rw [ptr_add_add]
          buf_load 0; · exact BufCell.read_init_w64 ptr .full cur (16 * i + 8) (by omega) (by omega)
          buf_pure; rw [ofNat64_sub_ofNat hrem]
          buf_store 0
          · exact BufCell.write_init_at ptr cur (16 * i) .w128 _ (by omega)
              (by simp [MemW.bytes]; omega)
          have h1_eq :
              updateBytes cur (16 * i)
                (Val.encodeLE .w128 (.v128 (Arm64.word128OfBytesLE cur (16 * (len - 1 - i))))) =
              writeSlice cur (16 * i) (readSlice cur (16 * (len - 1 - i)) 16) := by
            simp only [updateBytes_eq_writeSlice, val_encodeLE_w128,
              leBytes128_word128OfBytesLE_eq_readSlice
                (by omega : 16 * (len - 1 - i) + 16 ≤ cur.length)]
          rw [h1_eq]
          have hl1 : (writeSlice cur (16 * i) (readSlice cur (16 * (len - 1 - i)) 16)).length =
              16 * len := by
            rw [writeSlice_length (by rw [readSlice_length (by omega)]; omega), hcl]
          buf_store 0
          · exact BufCell.write_init_at ptr _ (16 * (len - 1 - i)) .w32 _ (by omega)
              (by simp [MemW.bytes]; omega)
          have h2_eq :
              updateBytes (writeSlice cur (16 * i) (readSlice cur (16 * (len - 1 - i)) 16))
                (16 * (len - 1 - i))
                (Val.encodeLE .w32 (.int .w32 (Arm64.word32OfBytesLE cur (16 * i)))) =
              writeSlice (writeSlice cur (16 * i) (readSlice cur (16 * (len - 1 - i)) 16))
                (16 * (len - 1 - i)) (readSlice cur (16 * i) 4) := by
            simp only [updateBytes_eq_writeSlice, val_encodeLE_w32,
              leBytes32_word32OfBytesLE_eq_readSlice (by omega : 16 * i + 4 ≤ cur.length)]
          try simp only [bv32_trunc_zext64]
          rw [h2_eq]
          have hl2 :
              (writeSlice (writeSlice cur (16 * i) (readSlice cur (16 * (len - 1 - i)) 16))
                (16 * (len - 1 - i)) (readSlice cur (16 * i) 4)).length = 16 * len := by
            rw [writeSlice_length (by rw [hl1, readSlice_length (by omega)]; omega), hl1]
          buf_pure; rw [ptr_add_add]
          buf_store 0
          · exact BufCell.write_init_at ptr _ (16 * (len - 1 - i) + 8) .w64 _ (by omega)
              (by simp [MemW.bytes]; omega)
          buf_pure
          have hsw_eq :
              updateBytes
                (writeSlice (writeSlice cur (16 * i) (readSlice cur (16 * (len - 1 - i)) 16))
                  (16 * (len - 1 - i)) (readSlice cur (16 * i) 4))
                (16 * (len - 1 - i) + 8)
                (Val.encodeLE .w64 (.int .w64 (Arm64.word64OfBytesLE cur (16 * i + 8)))) =
              swapSlice16Split cur i (len - 1 - i) := by
            simp only [updateBytes_eq_writeSlice, val_encodeLE_w64,
              leBytes64_word64OfBytesLE_eq_readSlice (by omega : 16 * i + 8 + 8 ≤ cur.length),
              swapSlice16Split]
          rw [hsw_eq]
          by_cases hr1 : rem = 1
          · subst hr1; simp only [Nat.sub_self, ↓reduceIte] at hcont ⊢; buf_branch
            · exfalso; simp_all
            · exact hcont
          · simp only [hr1, ↓reduceIte] at hcont
            buf_branch
            · rw [show ptr + BitVec.ofNat 64 (16 * i) + 16#64 = ptr + BitVec.ofNat 64 (16 * (i + 1)) by
                    rw [ptr_add_add]; congr 2,
                  show ptr + BitVec.ofNat 64 (16 * (len - 1 - i)) - 16#64 =
                      ptr + BitVec.ofNat 64 (16 * (len - 1 - (i + 1))) by
                    rw [show (16 * (len - 1 - i) : Nat) = 16 * (len - 1 - (i + 1)) + 16 by omega,
                      ← ofNat64_add_ofNat]
                    bv_solve]
              exact hcont
            · rename_i h0
              exfalso
              exact bv64_ne hrem64 (by omega : 1 < 2 ^ 64) hr1 (by simpa [bne_iff_ne] using h0)
        simpa [Rrev] using rev_buf_driver_u32usize len bs Rrev hlen hge2
          (fun bs' hbl' hrev' i cur hcl hsum hsw =>
            hrev_step i 1 cur hcl (by omega) (by omega) (by omega) (by
              simp only [↓reduceIte, ← hsw]; buf_enter; buf_br
              exact hblk1 bs' hbl' (hrev' ▸ List.reverse_perm _)
                (hrev' ▸ pairwise_reverse_of_adj_gt u32UsizeOrd fun k hk => by
                  simp only [decodeU32UsizeSlice, List.length_ofFn, hlen] at hk
                  simp only [decodeU32UsizeSlice, List.getElem_ofFn]
                  exact hdec k (by omega))))
          (fun rem i cur hcl hsum hnext =>
            hrev_step i (rem + 2) cur hcl (by omega) (by omega) (by omega) (by simpa using hnext))
    have hblk17 : ∀ rem k, k + rem = len → 2 ≤ k → 1 ≤ rem →
        (∀ j, j + 1 < k → u32UsizeLe (decodeU32UsizeAt bs j) (decodeU32UsizeAt bs (j + 1))) →
        BufReaches pfn symAddr ab 0#64 Stop 17
          [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 isLess,
           .int .w64 ((decodeU32UsizeAt bs (k - 1)).1.zeroExtend 64),
           .int .w64 (BitVec.ofNat 64 k),
           .int .w64 (ptr + BitVec.ofNat 64 (16 * k + 8))] [] [.init ptr .full bs] := by
      intro rem
      induction rem with
      | zero => intro _ _ _ h; omega
      | succ rem ih =>
        intro k hsum hk2 _ hadj
        have hblk16 : u32UsizeLe (decodeU32UsizeAt bs (k - 1)) (decodeU32UsizeAt bs k) →
            BufReaches pfn symAddr ab 0#64 Stop 16
              [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 isLess,
               .int .w64 (BitVec.ofNat 64 k),
               .int .w64 (ptr + BitVec.ofNat 64 (16 * k + 8)),
               .int .w64 ((decodeU32UsizeAt bs k).1.zeroExtend 64)] []
              [.init ptr .full bs] := fun hle => by
          have hadj' := extend_adj
            (P := fun j => u32UsizeLe (decodeU32UsizeAt bs j) (decodeU32UsizeAt bs (j + 1)))
            (by omega) hadj (by simpa [show k - 1 + 1 = k by omega] using hle)
          buf_enter; buf_pure; rw [ofNat64_add_ofNat, ptr_add_add]
          cases rem with
          | zero =>
            simp only [show k + 1 = len by omega]
            buf_branch
            · buf_enter; buf_pure; buf_enter; buf_pure; buf_branch
              · exact hblk10_0 (pairwise_of_adj (R := u32UsizeLe)
                  (fun h1 h2 => u32UsizeOrd.le_trans h1 h2) fun j hj => by
                    simp only [decodeU32UsizeSlice, List.length_ofFn, hlen] at hj
                    simp only [decodeU32UsizeSlice, List.getElem_ofFn]
                    exact hadj' j (by omega))
              · exfalso; simp_all
            · exfalso; simp_all
          | succ rem' =>
            buf_branch
            · rename_i heq
              exfalso
              exact bv64_ne (by omega : len < 2 ^ 64) (by omega : k + 1 < 2 ^ 64) (by omega)
                (by simpa [beq_iff_eq] using heq)
            · simpa [bv32_trunc_zext64, show 16 * k + 8 + 16 = 16 * (k + 1) + 8 by omega,
                show k + 1 - 1 = k by omega] using
                ih (k + 1) (by omega) (by omega) (by omega) hadj'
        have hblk19 : BufReaches pfn symAddr ab 0#64 Stop 19
            [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 isLess,
             .int .w64 (BitVec.ofNat 64 k)] [] [.init ptr .full bs] := by
          buf_enter; buf_pure; buf_branch
          · rename_i heq
            exfalso
            exact bv64_ne (by omega : k < 2 ^ 64) (by omega : len < 2 ^ 64) (by omega)
              (by simpa [beq_iff_eq] using heq)
          · buf_enter; buf_br; exact hblk31
        buf_enter; buf_pure
        rw [show ptr + BitVec.ofNat 64 (16 * k + 8) + 0xfffffffffffffff8#64 =
              ptr + BitVec.ofNat 64 (16 * k) by
            rw [← ofNat64_add_ofNat]; bv_solve]
        buf_load 0; · exact BufCell.read_init_w32 ptr .full bs (16 * k) (by omega) (by omega)
        buf_pure; try rw [bv32_trunc_zext64]
        buf_branch
        · rename_i hne1
          have hne1' : (decodeU32UsizeAt bs k).1 ≠ (decodeU32UsizeAt bs (k - 1)).1 := by
            simpa [decodeU32UsizeAt, bne_iff_ne] using hne1
          buf_enter; buf_pure; buf_branch
          · rename_i hle1
            exact hblk16 (Or.inl (by
              simp only [BitVec.ule_eq_decide, decide_eq_true_eq, decodeU32UsizeAt] at hle1 ⊢
              have : (decodeU32UsizeAt bs k).1.toNat ≠ (decodeU32UsizeAt bs (k - 1)).1.toNat :=
                fun h => hne1' (BitVec.eq_of_toNat_eq h)
              simp only [decodeU32UsizeAt] at this
              omega))
          · exact hblk19
        · rename_i heq1
          have heq1' : (decodeU32UsizeAt bs k).1 = (decodeU32UsizeAt bs (k - 1)).1 := by
            simpa [decodeU32UsizeAt, bne_iff_ne] using heq1
          buf_enter
          buf_load 0; · exact BufCell.read_init_w64 ptr .full bs (16 * k + 8) (by omega) (by omega)
          buf_pure
          rw [show ptr + BitVec.ofNat 64 (16 * k + 8) + 0xfffffffffffffff0#64 =
                ptr + BitVec.ofNat 64 (16 * (k - 1) + 8) by
              rw [show (16 * k + 8 : Nat) = 16 * (k - 1) + 8 + 16 by omega, ← ofNat64_add_ofNat]
              bv_solve]
          buf_load 0
          · exact BufCell.read_init_w64 ptr .full bs (16 * (k - 1) + 8) (by omega) (by omega)
          buf_pure; buf_branch
          · rename_i hle2
            exact hblk16 (Or.inr ⟨heq1'.symm, by
              simpa [BitVec.ule_eq_decide, decodeU32UsizeAt] using hle2⟩)
          · exact hblk19
    have hblk24 : ∀ rem k, k + rem = len → 2 ≤ k → 1 ≤ rem →
        (∀ j, j + 1 < k → u32UsizeOrd.lt (decodeU32UsizeAt bs (j + 1)) (decodeU32UsizeAt bs j)) →
        BufReaches pfn symAddr ab 0#64 Stop 24
          [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 isLess,
           .int .w64 ((decodeU32UsizeAt bs (k - 1)).1.zeroExtend 64),
           .int .w64 (BitVec.ofNat 64 k),
           .int .w64 (ptr + BitVec.ofNat 64 (16 * k + 8))] [] [.init ptr .full bs] := by
      intro rem
      induction rem with
      | zero => intro _ _ _ h; omega
      | succ rem ih =>
        intro k hsum hk2 _ hdec
        have hblk23 : u32UsizeOrd.lt (decodeU32UsizeAt bs k) (decodeU32UsizeAt bs (k - 1)) →
            BufReaches pfn symAddr ab 0#64 Stop 23
              [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 isLess,
               .int .w64 (BitVec.ofNat 64 k),
               .int .w64 (ptr + BitVec.ofNat 64 (16 * k + 8)),
               .int .w64 ((decodeU32UsizeAt bs k).1.zeroExtend 64)] []
              [.init ptr .full bs] := fun hlt => by
          have hdec' := extend_adj
            (P := fun j => u32UsizeOrd.lt (decodeU32UsizeAt bs (j + 1)) (decodeU32UsizeAt bs j))
            (by omega) hdec (by simpa [show k - 1 + 1 = k by omega] using hlt)
          buf_enter; buf_pure; rw [ofNat64_add_ofNat, ptr_add_add]
          cases rem with
          | zero =>
            simp only [show k + 1 = len by omega]
            buf_branch
            · buf_enter; buf_pure; buf_enter; buf_pure; buf_branch
              · exact hblk10_1 (fun j hj => hdec' j (by omega))
              · exfalso; simp_all
            · exfalso; simp_all
          | succ rem' =>
            buf_branch
            · rename_i heq
              exfalso
              exact bv64_ne (by omega : len < 2 ^ 64) (by omega : k + 1 < 2 ^ 64) (by omega)
                (by simpa [beq_iff_eq] using heq)
            · simpa [bv32_trunc_zext64, show 16 * k + 8 + 16 = 16 * (k + 1) + 8 by omega,
                show k + 1 - 1 = k by omega] using
                ih (k + 1) (by omega) (by omega) (by omega) hdec'
        have hblk26 : BufReaches pfn symAddr ab 0#64 Stop 26
            [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 isLess,
             .int .w64 (BitVec.ofNat 64 k)] [] [.init ptr .full bs] := by
          buf_enter; buf_pure; buf_branch
          · exact hblk31
          · rename_i heq
            exfalso
            exact bv64_ne (by omega : k < 2 ^ 64) (by omega : len < 2 ^ 64) (by omega)
              (by simpa [bne_iff_ne] using heq)
        buf_enter; buf_pure
        rw [show ptr + BitVec.ofNat 64 (16 * k + 8) + 0xfffffffffffffff8#64 =
              ptr + BitVec.ofNat 64 (16 * k) by
            rw [← ofNat64_add_ofNat]; bv_solve]
        buf_load 0; · exact BufCell.read_init_w32 ptr .full bs (16 * k) (by omega) (by omega)
        buf_pure; try rw [bv32_trunc_zext64]
        buf_branch
        · rename_i hne1
          buf_enter; buf_branch
          · exact hblk26
          · rename_i hlt1
            exact hblk23 (Or.inl (by
              simp only [BitVec.ule_eq_decide, decide_eq_true_eq, decodeU32UsizeAt] at hlt1 ⊢
              omega))
        · rename_i heq1
          have heq1' : (decodeU32UsizeAt bs k).1 = (decodeU32UsizeAt bs (k - 1)).1 := by
            simpa [decodeU32UsizeAt, bne_iff_ne] using heq1
          buf_enter
          buf_load 0; · exact BufCell.read_init_w64 ptr .full bs (16 * k + 8) (by omega) (by omega)
          buf_pure
          rw [show ptr + BitVec.ofNat 64 (16 * k + 8) + 0xfffffffffffffff0#64 =
                ptr + BitVec.ofNat 64 (16 * (k - 1) + 8) by
              rw [show (16 * k + 8 : Nat) = 16 * (k - 1) + 8 + 16 by omega, ← ofNat64_add_ofNat]
              bv_solve]
          buf_load 0
          · exact BufCell.read_init_w64 ptr .full bs (16 * (k - 1) + 8) (by omega) (by omega)
          buf_pure; buf_branch
          · rename_i hlt2
            exact hblk23 (Or.inr ⟨heq1', by
              simp only [BitVec.ult_eq_decide, decide_eq_true_eq] at hlt2
              simp only [decodeU32UsizeAt]
              omega⟩)
          · exact hblk26
    have hblk4 : u32UsizeLe (decodeU32UsizeAt bs 0) (decodeU32UsizeAt bs 1) →
        BufReaches pfn symAddr ab 0#64 Stop 4
          [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 isLess,
           .int .w64 ((decodeU32UsizeAt bs 1).1.zeroExtend 64)] [] [.init ptr .full bs] := fun h01 => by
      buf_enter; buf_pure
      by_cases hlen2 : len = 2
      · subst hlen2; buf_branch
        · exfalso; simp_all
        · buf_enter; buf_pure; buf_enter; buf_pure; buf_branch
          · exfalso; simp_all
          · exact hblk10_0 (pairwise_of_adj (R := u32UsizeLe)
              (fun h1 h2 => u32UsizeOrd.le_trans h1 h2) fun j hj => by
                simp only [decodeU32UsizeSlice, List.length_ofFn, hlen] at hj
                have : j = 0 := by omega
                subst this
                simpa [decodeU32UsizeSlice] using h01)
      · buf_branch
        · buf_enter; buf_pure
          exact hblk17 (len - 2) 2 (by omega) (by omega) (by omega) fun j hj => by
            have : j = 0 := by omega
            subst this
            exact h01
        · rename_i heq
          exfalso
          exact bv64_ne (by omega : len < 2 ^ 64) (by omega : 2 < 2 ^ 64) hlen2
            (by simpa [bne_iff_ne] using heq)
    have hblk7 : u32UsizeOrd.lt (decodeU32UsizeAt bs 1) (decodeU32UsizeAt bs 0) →
        BufReaches pfn symAddr ab 0#64 Stop 7
          [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 isLess,
           .int .w64 ((decodeU32UsizeAt bs 1).1.zeroExtend 64)] [] [.init ptr .full bs] := fun h10 => by
      buf_enter; buf_pure
      by_cases hlen2 : len = 2
      · subst hlen2; buf_branch
        · exfalso; simp_all
        · buf_enter; buf_pure; buf_enter; buf_pure; buf_branch
          · exfalso; simp_all
          · exact hblk10_1 fun j hj => by
              have : j = 0 := by omega
              subst this
              exact h10
      · buf_branch
        · buf_enter; buf_pure
          exact hblk24 (len - 2) 2 (by omega) (by omega) (by omega) fun j hj => by
            have : j = 0 := by omega
            subst this
            exact h10
        · rename_i heq
          exfalso
          exact bv64_ne (by omega : len < 2 ^ 64) (by omega : 2 < 2 ^ 64) hlen2
            (by simpa [bne_iff_ne] using heq)
    buf_branch
    · buf_enter; buf_pure
      buf_load 0; · exact BufCell.read_init_w32 ptr .full bs 16 (by omega) (by omega)
      buf_pure
      buf_load 0; · simpa using BufCell.read_init_w32 ptr .full bs 0 (by omega) (by omega)
      buf_pure; buf_branch
      · rename_i hne1
        have hne1' : (decodeU32UsizeAt bs 1).1 ≠ (decodeU32UsizeAt bs 0).1 := by
          simpa [decodeU32UsizeAt, bne_iff_ne] using hne1
        buf_enter; buf_branch
        · rename_i hle1
          exact hblk4 (Or.inl (by
            simp only [BitVec.ule_eq_decide, decide_eq_true_eq] at hle1
            have : (decodeU32UsizeAt bs 1).1.toNat ≠ (decodeU32UsizeAt bs 0).1.toNat :=
              fun h => hne1' (BitVec.eq_of_toNat_eq h)
            simp only [decodeU32UsizeAt, Nat.mul_zero, Nat.mul_one] at this ⊢
            omega))
        · rename_i hlt1
          exact hblk7 (Or.inl (by
            simp only [BitVec.ule_eq_decide, decide_eq_true_eq] at hlt1
            simp only [decodeU32UsizeAt, Nat.mul_zero, Nat.mul_one]
            omega))
      · rename_i heq1
        have heq1' : (decodeU32UsizeAt bs 1).1 = (decodeU32UsizeAt bs 0).1 := by
          simpa [decodeU32UsizeAt, bne_iff_ne] using heq1
        buf_enter; buf_pure
        buf_load 0; · exact BufCell.read_init_w64 ptr .full bs 24 (by omega) (by omega)
        buf_pure
        buf_load 0; · exact BufCell.read_init_w64 ptr .full bs 8 (by omega) (by omega)
        buf_pure; buf_branch
        · rename_i hlt2
          exact hblk7 (Or.inr ⟨heq1', by
            simp only [BitVec.ult_eq_decide, decide_eq_true_eq] at hlt2
            simp only [decodeU32UsizeAt, Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.reduceAdd]
            omega⟩)
        · rename_i hle2
          exact hblk4 (Or.inr ⟨heq1'.symm, by
            simp only [BitVec.ult_eq_decide, decide_eq_true_eq] at hle2
            simp only [decodeU32UsizeAt, Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.reduceAdd]
            omega⟩)
    · exfalso
      simp only [BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)] at *
      omega
  · buf_branch
    · exfalso
      simp only [BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)] at *
      omega
    · exact hblk1 bs hlen (.refl _) (pairwise_of_adj (R := u32UsizeLe)
        (fun h1 h2 => u32UsizeOrd.le_trans h1 h2) fun j hj => by
          simp only [decodeU32UsizeSlice, List.length_ofFn, hlen] at hj
          omega)

/-! ## 2. V5 Environment, Canonical `FnSpecAt`, & Exported Public Theorems -/

private def ipnsortU32UsizeSym : SymId := 1
private def quicksortU32UsizeSym : SymId := 0

private def ipnsortU32UsizeBaseEnv (pl : LinkPlacement) : Arm64EnvCtx :=
  { symAddr := fun s =>
      if s == quicksortU32UsizeSym then pl.atomAddr canonQuicksortU32UsizeAtomId
      else pl.atomAddr ipnsortU32UsizeCanonAtom.id
    calls := fun _ _ _ => False
    callsInd := fun _ _ _ => False
    callConvs := ipnsortU32Usize_ccTable }

private def ipnsortU32UsizeExt (pl : LinkPlacement) (bs : List (BitVec 8))
    (len stackNeed : Nat) : Arm64EnvCtx :=
  (ipnsortU32UsizeBaseEnv pl).withCall quicksortU32UsizeSym 1
    (V4CallSpec.ofCallSpecExact 1 5 0
      (quicksortU32UsizeSpec bs len none (Pure.ipnsortLimit len) stackNeed))

private def ipnsortU32UsizeProg : MidProg :=
  MidProg.add MidProg.empty ipnsortU32UsizeSym { fn := ipnsortU32Usize_l2, cc := 0 }

private theorem ipnsortU32UsizeExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (bs : List (BitVec 8)) (len stackNeed : Nat)
    (hQuick : ctx ⊢ FnSpecAt onExit (pl.atomAddr canonQuicksortU32UsizeAtomId)
      (quicksortU32UsizeSpec bs len none (Pure.ipnsortLimit len) stackNeed)) :
    Arm64ExtSound onExit ctx (ipnsortU32UsizeExt pl bs len stackNeed) (fun _ => stackNeed) .sysv :=
  arm64ExtSound_withCall_callSpec (fun _ _ _ _ _ h => False.elim h) rfl rfl (Nat.le_refl _) hQuick

private theorem ipnsortU32Usize_wp {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (bs : List (BitVec 8)) (len stackNeed : Nat) (args : List Val) :
    (V4CallSpec.ofCallSpecExact 0 3 0 (ipnsortU32UsizeSpec bs len stackNeed)).pre args ⊢
      wpProgCall arm64V4Arch .erased ipnsortU32UsizeProg (ipnsortU32UsizeExt pl bs len stackNeed)
        { tlsBase := 0#64 } (fun o _ => onExit o) ipnsortU32UsizeSym 0 args
        ((V4CallSpec.ofCallSpecExact 0 3 0 (ipnsortU32UsizeSpec bs len stackNeed)).post args) := by
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec]
  refine matchGprList_elim3 (Q := fun a =>
    wpProgCall arm64V4Arch .erased ipnsortU32UsizeProg (ipnsortU32UsizeExt pl bs len stackNeed)
      { tlsBase := 0#64 } (fun o _ => onExit o) ipnsortU32UsizeSym 0 a
      (fun rets => matchGprList 3 a fun xs₁ => matchGprList 0 rets fun rs =>
        (ipnsortU32UsizeSpec bs len stackNeed).post (xs₁.map AbiVal.gpr) (rs.map AbiVal.gpr)))
    fun ptr aLen isLess => ?_
  dsimp only [matchGprList, ipnsortU32UsizeSpec, CallSpec.fn3_void, List.map,
    CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
  refine pure_sepConj_elim_left fun ⟨haLen, hlen, hlim⟩ => ?_
  subst haLen
  let ext := ipnsortU32UsizeExt pl bs len stackNeed
  let postFn : List Val → SepProp :=
    fun rets => matchGprList 0 rets fun _ =>
      ∃ₛ bs' : List (BitVec 8),
        ⌜bs'.length = 16 * len ∧
          UnstableSortedByKey u32UsizeKey (decodeU32UsizeSlice bs) (decodeU32UsizeSlice bs')⌝ ∗
        ptsTo ptr .full bs'
  change ptsTo ptr .full bs ⊢
    wpProgCall arm64V4Arch .erased ipnsortU32UsizeProg ext { tlsBase := 0#64 } (fun o _ => onExit o)
      ipnsortU32UsizeSym 0
      [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 isLess] postFn
  refine wpProgCall_of_wpPromotedBlock_noKept (A := arm64V4Arch)
    (P := ipnsortU32UsizeProg) (sym := ipnsortU32UsizeSym) (mf := { fn := ipnsortU32Usize_l2, cc := 0 })
    Mem2RegPlan.empty (MidProg.lookup_add_eq MidProg.empty ipnsortU32UsizeSym _) rfl
    (checkMem2Reg_empty _) rfl fun ab _ => ?_
  have hreach := ipnsort_u32usize_buf_ok ext.symAddr ab ptr len isLess bs hlen hlim
  haveI : BufRawSound BufRawSem.empty
      (progArch arm64V4Arch .erased ipnsortU32UsizeProg ext { tlsBase := 0#64 }
        (fun o _ => onExit o)) { tlsBase := 0#64 } :=
    instBufRawSoundProgArch
  have hwp := wpPromotedBlock_of_bufReaches
    (A := progArch arm64V4Arch .erased ipnsortU32UsizeProg ext { tlsBase := 0#64 }
      (fun o _ => onExit o))
    (envCtx := ext) (cfg := { tlsBase := 0#64 }) (ab := ab) (onExit := fun o _ => onExit o)
    (hSysFrame := arm64WpSyscall_frame_l .erased { tlsBase := 0#64 } (fun o _ => onExit o))
    (raw := BufRawSem.empty)
    ipnsortU32Usize_l2 Mem2RegPlan.empty (checkMem2Reg_empty _) postFn postFn _ emp hreach
    (fun nb nvs nrs m' hstop => by
      rcases hstop with ⟨_, _, h, _⟩ | ⟨_, h, hm', _⟩
      · cases h
      · cases h; subst hm'
        funcm_enter <;> try exact arm64WpSyscall_frame_l .erased _ _
        funcm_steps
        let limBv : BitVec 64 :=
          BitVec.zeroExtend 64
            ((BitVec.truncate 32
              (BitVec.ofNat 64 (ProofLib.V4.bvClz (BitVec.ofNat 64 len ||| 1#64))) <<< 1) ^^^ 126#32)
        have hLimEq : limBv.truncate 32 = BitVec.ofNat 32 (Pure.ipnsortLimit len) := by
          have h1 := ipnsortLimit_bv64_eq (BitVec.ofNat 64 len)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)] at h1
          apply BitVec.eq_of_toNat_eq
          dsimp only [limBv]
          rw [bv32_trunc_zext64, h1, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by have := Pure.ipnsortLimit_le_126 len; omega)]
        let qsSpec := V4CallSpec.ofCallSpecExact 1 5 0
          (quicksortU32UsizeSpec bs len none (Pure.ipnsortLimit len) stackNeed)
        let tcArgs : List Val :=
          [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 0#64,
           .int .w64 limBv, .int .w64 isLess]
        refine wpFuncM_progTailCall_lemma (F := emp)
          (P_callee := qsSpec.pre tcArgs) (Q_callee := qsSpec.post tcArgs)
          (hSpec := wpProgCall_ext (args := tcArgs)
            (MidProg.lookup_add_ne MidProg.empty _ (by decide))
            (Arm64EnvCtx.withCall_self _ _ _ _) (F := emp)
            (by change _ ⊢ _ ∗ emp; rw [sepConj_emp]; exact .refl _)
            (fun _ => by change _ ∗ emp ⊢ _; rw [sepConj_emp]; exact .refl _))
          (by
            change (ptsTo ptr .full bs ∗ emp) ∗ emp ⊢ qsSpec.pre tcArgs ∗ emp
            dsimp only [qsSpec, V4CallSpec.ofCallSpecExact, mkV4GprSpec, matchGprList,
              quicksortU32UsizeSpec, CallSpec.fn5_void, List.map, CallSpec.a64, CallSpec.listGetD,
              AbiVal.as64, ancPivotU32UsizeRes, tcArgs]
            sep_frame
            exact ⟨hLimEq, by have := Pure.ipnsortLimit_le_126 len; omega, hlen, hlim⟩)
          (fun rv => by
            change qsSpec.post tcArgs rv ∗ emp ⊢ |==> postFn rv
            dsimp only [qsSpec, V4CallSpec.ofCallSpecExact, mkV4GprSpec, matchGprList,
              quicksortU32UsizeSpec, CallSpec.fn5_void, List.map, CallSpec.a64, CallSpec.listGetD,
              AbiVal.as64, ancPivotU32UsizeRes, tcArgs, postFn]
            refine Entails.trans (sepConj_mono matchGprList_0_elim (.refl _)) ?_
            rw [sepConj_assoc]
            refine pure_sepConj_elim_left fun hrv => ?_
            subst hrv
            dsimp only [matchGprList]
            refine Entails.trans (by sep_frame : _ ⊢
              ∃ₛ bs' : List (BitVec 8),
                ⌜bs'.length = 16 * len ∧
                  UnstableSortedByKey u32UsizeKey (decodeU32UsizeSlice bs)
                    (decodeU32UsizeSlice bs')⌝ ∗
                ptsTo ptr .full bs' ∗ ⌜(0#64 : BitVec 64) = 0#64⌝) ?_
            refine sepExists_elim fun bs' => pure_sepConj_elim_left fun hPost => ?_
            refine Entails.trans (pure_sepConj_elim_right fun _ => Entails.refl _) ?_
            refine Entails.trans ?_ (bupd_intro _)
            refine Entails.trans ?_ (sepExists_intro _ bs')
            exact pure_sepConj_intro_left hPost (Entails.refl _)))
    (fun vals _ m' hstop => by
      rcases hstop with ⟨bs', _, hret, hm', hl, hp, hs⟩ | ⟨_, h, _⟩
      · cases hret; subst hm'
        change (ptsTo ptr .full bs' ∗ emp) ∗ emp ⊢ |==> (emp ∗ postFn [])
        dsimp only [postFn, matchGprList]
        refine Entails.trans ?_ (bupd_intro _)
        refine Entails.trans ?_ (sepConj_mono (.refl _) (sepExists_intro _ bs'))
        sep_frame
        exact ⟨hl, unstableSortedByKey_u32UsizeKey_iff.mpr ⟨hp, hs⟩⟩
      · cases h)
  exact Entails.trans (by change ptsTo ptr .full bs ⊢ (ptsTo ptr .full bs ∗ emp) ∗ emp; sep_frame)
    hwp

private theorem ruststd_ipnsort_u32_usize_canon_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bs : List (BitVec 8)) (len stackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded ipnsortU32UsizeCanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded ipnsortU32UsizeCanonAtom pl)
    (hQuick : ctx ⊢ FnSpecAt onExit (pl.atomAddr canonQuicksortU32UsizeAtomId)
      (quicksortU32UsizeSpec bs len none (Pure.ipnsortLimit len) stackNeed)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr ipnsortU32UsizeCanonAtom.id)
      (ipnsortU32UsizeSpec bs len stackNeed) := by
  have hExt := ipnsortU32UsizeExt_sound bs len stackNeed hQuick
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (ext := ipnsortU32UsizeExt pl bs len stackNeed) (stackOf := fun _ => stackNeed)
    (sym := ipnsortU32UsizeSym) (ccId := 0) (nArgs := 3) (nRets := 0) (sn := stackNeed)
    (fn := ipnsortU32Usize_l2) (spec := ipnsortU32UsizeSpec bs len stackNeed)
    hExt rfl rfl (Nat.le_refl _) ?_ (ipnsortU32Usize_wp pl bs len stackNeed)
  intro envCtx _ _ _ hEnvCalls
  have hAddr1 : (ipnsortU32UsizeExt pl bs len stackNeed).symAddr ipnsortU32UsizeSym =
      pl.atomAddr ipnsortU32UsizeCanonAtom.id := rfl
  have hAddr0 : (ipnsortU32UsizeExt pl bs len stackNeed).symAddr 0 =
      pl.atomAddr canonQuicksortU32UsizeAtomId := rfl
  have hFrame : ipnsortU32Usize_hints.frameSize + stackNeed = stackNeed := Nat.zero_add stackNeed
  have hLower := (ipnsortU32Usize_lowerSoundWith onExit pl ctx envCtx stackNeed (fun _ => stackNeed)
    hCode hVen (fun _ _ => Nat.le_refl _) ?_).forget
  · rw [hFrame] at hLower
    change Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr ipnsortU32UsizeCanonAtom.id) ctx envCtx
      (aapcs64CallConv 3 0 0 0 false) stackNeed .sysv ipnsortU32Usize_l2 at hLower
    rwa [hAddr1]
  · intro desc calleeCc sig spec hMem hLk hSig hCall
    simp only [ipnsortU32Usize_hints, List.mem_singleton] at hMem
    subst hMem
    have hCall' := hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall
    rw [hAddr0] at hCall'
    exact ⟨rfl, by simpa [LinkPlacement.resolveTarget] using hCall'⟩

public theorem ruststd_ipnsort_u32_usize_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (quicksortId : AtomId)
    (bs : List (BitVec 8)) (len stackNeed : Nat)
    (hMatch : isIpnsortU32UsizeAtom atom quicksortId = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hQuick : ctx ⊢ FnSpecAt onExit (pl.atomAddr quicksortId)
      (quicksortU32UsizeSpec bs len none (Pure.ipnsortLimit len) stackNeed)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) (ipnsortU32UsizeSpec bs len stackNeed) := by
  let idMap :=
    ipnsortIdMap2 canonIpnsortU32UsizeAtomId atom.id canonQuicksortU32UsizeAtomId quicksortId
  let pl' := pullPlacement0 pl idMap id
  have hBytes : atom.bytes = ipnsortU32UsizeCanonAtom.bytes := by
    simp only [isIpnsortU32UsizeAtom, Bool.and_eq_true, beq_iff_eq] at hMatch; exact hMatch.1.1
  have hRels : atom.relocs = ipnsortU32UsizeCanonAtom.relocs.map (remapReloc0 idMap id) := by
    simp only [isIpnsortU32UsizeAtom, Bool.and_eq_true, beq_iff_eq] at hMatch; exact hMatch.1.2
  have hAlign : Nat.max atom.align 4 % 4 = 0 := by
    simp only [isIpnsortU32UsizeAtom, Bool.and_eq_true, beq_iff_eq] at hMatch; exact hMatch.2
  have hCanonId : ipnsortU32UsizeCanonAtom.id = canonIpnsortU32UsizeAtomId := rfl
  have hid : atom.id = idMap ipnsortU32UsizeCanonAtom.id := by
    rw [hCanonId]; simp [idMap, ipnsortIdMap2]
  have hCode' : ctx ⊢ CodeAtomLoaded ipnsortU32UsizeCanonAtom pl' :=
    hCode.trans (codeAtomLoaded_of_retag0_match hid rfl hAlign hBytes hRels (by decide))
  have hVen' : ctx ⊢ AtomVeneersLoaded ipnsortU32UsizeCanonAtom pl' :=
    hVen.trans (atomVeneersLoaded_of_retag0 hid hRels)
  have hQuick' : ctx ⊢ FnSpecAt onExit (pl'.atomAddr canonQuicksortU32UsizeAtomId)
      (quicksortU32UsizeSpec bs len none (Pure.ipnsortLimit len) stackNeed) := by
    simpa [pl', pullPlacement0, idMap, ipnsortIdMap2, canonIpnsortU32UsizeAtomId,
      canonQuicksortU32UsizeAtomId] using hQuick
  have hRes :=
    ruststd_ipnsort_u32_usize_canon_fnSpecAt (pl := pl') bs len stackNeed hCode' hVen' hQuick'
  have hAddrEq : pl'.atomAddr ipnsortU32UsizeCanonAtom.id = pl.atomAddr atom.id := by
    rw [hCanonId]; simp [pl', pullPlacement0, idMap, ipnsortIdMap2]
  rwa [hAddrEq] at hRes

public theorem ruststd_ipnsort_u32_usize_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (quicksortId : AtomId)
    (bs : List (BitVec 8)) (len stackNeed : Nat)
    (hMatch : isIpnsortU32UsizeAtom atom quicksortId = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hQuick : ctx ⊢ FnSpecAt onExit (pl.atomAddr quicksortId)
      (quicksortU32UsizeSpec bs len none (Pure.ipnsortLimit len) stackNeed)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (ipnsortU32UsizeSpec bs len stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_ipnsort_u32_usize_fnSpecAt atom quicksortId bs len stackNeed hMatch hCode hVen hQuick)

end VerifiedLibraries.RustStd.Sort
