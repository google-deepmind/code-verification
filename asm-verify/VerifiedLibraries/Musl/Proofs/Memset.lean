/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Generated.MemsetV4

/-!
# Musl `memset` Proof (`VerifiedLibraries.Musl.Proofs.Memset`)

Verifies `memsetAtom` (size-tiered 1/2/4/8/16-byte overlapping stores for `n ≤ 32` and aligned
16-byte `stp` loop for `n > 32`) against `memsetSpec` and `memsetUninitSpec` using ProofLib V5
Tier 1 (`BufReaches` + `Mem2RegPlan.empty`) over the out-of-source generated `NoTpidr` certificate
(`Generated/MemsetV4`), and registers `@[fn_spec "memset"]` contracts.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Generated.MemsetV4

/-! ## 1. Pure Byte & BitVec Helpers -/

private def rep8 (b : BitVec 8) : BitVec 64 :=
  b.zeroExtend 64 * 0x0101010101010101#64

private theorem replicate_append_eq {α : Type} (m k : Nat) (x : α) :
    List.replicate m x ++ List.replicate k x = List.replicate (m + k) x := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, Nat.succ_add, ih]

private theorem updateBytes_length {bs patch : List (BitVec 8)} {off : Nat}
    (hbnd : off + patch.length ≤ bs.length) :
    (updateBytes bs off patch).length = bs.length := by
  unfold updateBytes
  rw [List.length_append, List.length_append, List.length_take_of_le (by omega), List.length_drop]
  omega

private theorem updateBytes_take_replicate {bs : List (BitVec 8)} {covered off k : Nat} {b : BitVec 8}
    (hpref : bs.take covered = List.replicate covered b)
    (hoff : off ≤ covered) (hbnd : off + k ≤ bs.length) :
    (updateBytes bs off (List.replicate k b)).take (off + k) = List.replicate (off + k) b := by
  have htake : bs.take off = List.replicate off b := by
    have h := congrArg (List.take off) hpref
    simpa [List.take_take, Nat.min_eq_left hoff, List.take_replicate] using h
  simp only [updateBytes]
  have hlen1 : (bs.take off).length = off := by simp [Nat.le_trans (Nat.le_add_right off k) hbnd]
  have hlen2 : (bs.take off ++ List.replicate k b).length = off + k := by simp [hlen1]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      htake, replicate_append_eq]

private theorem updateBytes_take_replicate_eq {bs : List (BitVec 8)} {covered off k covered' : Nat} {b : BitVec 8}
    (hpref : bs.take covered = List.replicate covered b)
    (hoff : off ≤ covered) (hbnd : off + k ≤ bs.length) (heq : off + k = covered') :
    (updateBytes bs off (List.replicate k b)).take covered' = List.replicate covered' b := by
  subst heq
  exact updateBytes_take_replicate hpref hoff hbnd

private theorem bv64_add_ofNat_add (dst : BitVec 64) (a b : Nat) :
    dst + BitVec.ofNat 64 a + BitVec.ofNat 64 b = dst + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem bv64_ofNat_succ_sub_one (k : Nat) :
    BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k := by
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

private theorem bv64_add_neg_ofNat (dst n neg : BitVec 64) {k : Nat}
    (hk : k ≤ n.toNat) (hneg : neg = 0#64 - BitVec.ofNat 64 k := by decide) :
    dst + n + neg = dst + BitVec.ofNat 64 (n.toNat - k) := by
  subst hneg
  have hsub : n + (0#64 - BitVec.ofNat 64 k) = BitVec.ofNat 64 (n.toNat - k) := by
    apply BitVec.eq_of_toNat_eq
    have hn : n.toNat < 2 ^ 64 := n.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [BitVec.add_assoc, hsub]

private theorem bv64_and_ff (c : BitVec 64) :
    c &&& 0xff#64 = (c.truncate 8).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hMask : ∀ j : Fin 64, (0xff#64).getLsbD j.val = decide (j.val < 8) := by decide
  rw [BitVec.getLsbD_and, hMask ⟨i, hi⟩]
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8 <;> simp [h8]

private theorem bv32_and_ff (c : BitVec 64) :
    c.truncate 32 &&& 0xff#32 = (c.truncate 8).zeroExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hMask : ∀ j : Fin 32, (0xff#32).getLsbD j.val = decide (j.val < 8) := by decide
  rw [BitVec.getLsbD_and, hMask ⟨i, hi⟩]
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8 <;> simp [h8]

private theorem bv64_zext32_trunc32_and_ff (c : BitVec 64) :
    (c.truncate 32).zeroExtend 64 &&& 0xff#64 = (c.truncate 8).zeroExtend 64 := by
  rw [bv64_and_ff]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth]
  have h32 : i < 32 := by omega
  have h64 : i < 64 := by omega
  simp [hi, h32, h64]

private theorem val_encodeLE_w8_trunc (c : BitVec 64) :
    Val.encodeLE .w8 (.int .w8 (c.truncate 8)) = List.replicate 1 (c.truncate 8) := rfl

private theorem val_encodeLE_w16_bfi (c : BitVec 64) :
    Val.encodeLE .w16 (.int .w16 ((bvInsertBits 8 8 (c.truncate 32) (c.truncate 32)).truncate 16)) =
      List.replicate 2 (c.truncate 8) := by
  dsimp only [Val.encodeLE, Val.asInt]
  simp only [↓reduceDIte, AsmCore.leBytes16, List.replicate_succ, List.replicate_zero, List.cons.injEq, and_true]
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb']
    simp only [hi, decide_true, Bool.true_and, Nat.zero_add, BitVec.truncate, BitVec.getLsbD_setWidth,
      show i < 16 by omega]
    rw [bvInsertBits_getLsbD (hi := by omega)]
    simp only [show ¬ (8 ≤ i ∧ i < 8 + 8) by omega, ↓reduceIte, BitVec.getLsbD_setWidth,
      show i < 32 by omega, decide_true, Bool.true_and]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb']
    simp only [hi, decide_true, Bool.true_and, BitVec.truncate, BitVec.getLsbD_setWidth,
      show 8 + i < 16 by omega]
    rw [bvInsertBits_getLsbD (hi := by omega)]
    simp only [show 8 ≤ 8 + i ∧ 8 + i < 8 + 8 by omega, and_self, ↓reduceIte, Nat.add_sub_cancel_left,
      BitVec.getLsbD_setWidth, show i < 32 by omega, decide_true, Bool.true_and]

private theorem leBytes32_rep4 : ∀ b : BitVec 8,
    AsmCore.leBytes32 (b.zeroExtend 32 * 0x01010101#32) = List.replicate 4 b := by
  decide

private theorem leBytes64_rep8 : ∀ b : BitVec 8,
    AsmCore.leBytes64 (rep8 b) = List.replicate 8 b := by
  decide

private theorem val_encodeLE_w32_rep4 (c : BitVec 64) :
    Val.encodeLE .w32 (.int .w32 ((c.truncate 32 &&& 0xff#32) * 0x01010101#32)) =
      List.replicate 4 (c.truncate 8) := by
  rw [bv32_and_ff]
  exact leBytes32_rep4 (c.truncate 8)

private theorem val_encodeLE_w64_rep8 (b : BitVec 8) :
    Val.encodeLE .w64 (.int .w64 (rep8 b)) = List.replicate 8 b :=
  leBytes64_rep8 b

private theorem bv64_align16 (dst : BitVec 64) :
    dst &&& 0xfffffffffffffff0#64 = dst - BitVec.ofNat 64 (dst.toNat % 16) := by
  have hshift : dst &&& 0xfffffffffffffff0#64 = (dst >>> 4) <<< 4 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hMask : ∀ j : Fin 64, (0xfffffffffffffff0#64).getLsbD j.val = decide (4 ≤ j.val) := by decide
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      hMask ⟨i, hi⟩, hi, decide_true, Bool.true_and]
    by_cases h4 : 4 ≤ i
    · simp [h4]
    · simp [h4]
  rw [hshift]
  apply BitVec.eq_of_toNat_eq
  have hdst : dst.toNat < 2 ^ 64 := dst.isLt
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem bv64_align16_add16 (dst : BitVec 64) :
    (dst &&& 0xfffffffffffffff0#64) + 0x10#64 = dst + BitVec.ofNat 64 (16 - dst.toNat % 16) := by
  rw [bv64_align16]
  apply BitVec.eq_of_toNat_eq
  have hdst : dst.toNat < 2 ^ 64 := dst.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem bv64_loop_count (dst n : BitVec 64) (hgt : 32 < n.toNat) :
    ((dst + n - (dst &&& 0xfffffffffffffff0#64)) - 0x11#64) >>> 4 =
      BitVec.ofNat 64 ((n.toNat + dst.toNat % 16 - 17) / 16) := by
  rw [bv64_align16]
  have hdst : dst.toNat < 2 ^ 64 := dst.isLt
  have hn : n.toNat < 2 ^ 64 := n.isLt
  have hdiff : dst + n - (dst - BitVec.ofNat 64 (dst.toNat % 16)) =
      n + BitVec.ofNat 64 (dst.toNat % 16) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [hdiff]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem bufCell_write_rep (dst : BitVec 64) (bs : List (BitVec 8)) (off : Nat)
    (w : MemW) (v : Val) (b : BitVec 8)
    (hBound : bs.length ≤ 2 ^ 64) (hRange : off + w.bytes ≤ bs.length)
    (hEnc : Val.encodeLE w v = List.replicate w.bytes b) :
    (BufCell.init dst .full bs).write (dst + BitVec.ofNat 64 off) w v =
      some [.init dst .full (updateBytes bs off (List.replicate w.bytes b))] := by
  rw [BufCell.write_init_at dst bs off w v hBound hRange, hEnc]

private theorem bufCell_write_rep_zero (dst : BitVec 64) (bs : List (BitVec 8))
    (w : MemW) (v : Val) (b : BitVec 8)
    (hBound : bs.length ≤ 2 ^ 64) (hRange : w.bytes ≤ bs.length)
    (hEnc : Val.encodeLE w v = List.replicate w.bytes b) :
    (BufCell.init dst .full bs).write dst w v =
      some [.init dst .full (updateBytes bs 0 (List.replicate w.bytes b))] := by
  rw [BufCell.write_init_zero dst bs w v hBound hRange, hEnc]

/-! ## 2. ProofLib V5 Tier 1 (`BufReaches`) Proof of `memset_l2` -/

private def memsetV4Spec (oldBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [.int .w64 dst, .int .w64 _, .int .w64 n] =>
        ⌜oldBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64⌝ ∗ ptsTo dst .full oldBs
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 dst, .int .w64 c, .int .w64 n], [.int .w64 ret] =>
        ptsTo dst .full (List.replicate n.toNat (c.truncate 8)) ∗ ⌜ret = dst⌝
    | _, _ => ⌜False⌝

private theorem memset_bufReaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (dst c n : BitVec 64) (oldBs : List (BitVec 8))
    (hlen : oldBs.length = n.toNat) (hNoWrap : dst.toNat + n.toNat ≤ 2 ^ 64) :
    BufReaches (promoteFn memset_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' =>
        (∃ nrs, out = .ret [.int .w64 dst] nrs) ∧
        m' = [.init dst .full (List.replicate n.toNat (c.truncate 8))])
      0 [.int .w64 dst, .int .w64 c, .int .w64 n] (initRegs Mem2RegPlan.empty)
      [.init dst .full oldBs] := by
  let b := c.truncate 8
  let pfn := promoteFn memset_l2 Mem2RegPlan.empty
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    (∃ nrs, out = .ret [.int .w64 dst] nrs) ∧ m' = [.init dst .full (List.replicate n.toNat b)]
  have hFinish : ∀ curBs : List (BitVec 8),
      curBs.length = n.toNat → curBs.take n.toNat = List.replicate n.toNat b →
      curBs = List.replicate n.toNat b := fun curBs hl hf => by
    rwa [← List.take_of_length_le (Nat.le_of_eq hl)]
  have hVal8 : Val.encodeLE .w64 (.int .w64 ((c &&& 0xff#64) * 0x0101010101010101#64)) =
      List.replicate 8 b := by
    rw [bv64_and_ff]; exact val_encodeLE_w64_rep8 b
  have hVal14 : Val.encodeLE .w64 (.int .w64 (((c.truncate 32).zeroExtend 64 &&& 0xff#64) * 0x0101010101010101#64)) =
      List.replicate 8 b := by
    rw [bv64_zext32_trunc32_and_ff]; exact val_encodeLE_w64_rep8 b
  -- Block 13: `ret [dst]`
  have hBlk13 : ∀ curBs : List (BitVec 8),
      curBs.length = n.toNat → curBs.take n.toNat = List.replicate n.toNat b →
      BufReaches pfn symAddr ab 0#64 Stop 13 [.int .w64 dst] [] [.init dst .full curBs] := by
    intro curBs hl hf
    buf_enter; buf_pure
    exact ⟨⟨[], rfl⟩, by rw [hFinish curBs hl hf]⟩
  -- Block 3: `n > 32` tail epilogue (`covered ≥ n - 16`)
  have hBlk3 : ∀ (covered : Nat) (curBs : List (BitVec 8)),
      32 < n.toNat → n.toNat - 16 ≤ covered → curBs.length = n.toNat →
      curBs.take covered = List.replicate covered b →
      BufReaches pfn symAddr ab 0#64 Stop 3
        [.int .w64 dst, .int .w64 c, .int .w64 n] [] [.init dst .full curBs] := by
    intro covered curBs hgt hcov hl hpref
    have hAddr1 : dst + n + 0xfffffffffffffff0#64 = dst + BitVec.ofNat 64 (n.toNat - 16) :=
      bv64_add_neg_ofNat dst n _ (k := 16) (by omega)
    have hAddr2 : dst + n + 0xfffffffffffffff0#64 + 8#64 = dst + BitVec.ofNat 64 (n.toNat - 8) := by
      rw [hAddr1, bv64_add_ofNat_add]; congr 2; omega
    let bs1 := updateBytes curBs (n.toNat - 16) (List.replicate 8 b)
    have hl1 : bs1.length = n.toNat :=
      (updateBytes_length (by rw [List.length_replicate, hl]; omega)).trans hl
    have hpref1 : bs1.take (n.toNat - 8) = List.replicate (n.toNat - 8) b :=
      updateBytes_take_replicate_eq hpref (by omega) (by omega) (by omega)
    let bs2 := updateBytes bs1 (n.toNat - 8) (List.replicate 8 b)
    have hl2 : bs2.length = n.toNat :=
      (updateBytes_length (by rw [List.length_replicate, hl1]; omega)).trans hl1
    have hpref2 : bs2.take n.toNat = List.replicate n.toNat b :=
      updateBytes_take_replicate_eq hpref1 (by omega) (by omega) (by omega)
    buf_enter; buf_pure
    buf_store 0
    · rw [hAddr1]
      exact bufCell_write_rep dst curBs (n.toNat - 16) .w64 _ b (by omega) (by dsimp [MemW.bytes]; omega) hVal8
    buf_pure
    buf_store 0
    · rw [hAddr2]
      exact bufCell_write_rep dst bs1 (n.toNat - 8) .w64 _ b (by omega) (by dsimp [MemW.bytes]; omega) hVal8
    buf_pure
    exact ⟨⟨[], rfl⟩, congrArg (fun x => [BufCell.init dst .full x]) (hFinish bs2 hl2 hpref2)⟩
  -- Block 2: aligned 16-byte loop
  have hBlk2 : ∀ (rem off covered : Nat) (curBs : List (BitVec 8)),
      32 < n.toNat →
      off + 16 * (rem + 1) ≤ n.toNat - 1 →
      n.toNat - 16 ≤ off + 16 * (rem + 1) →
      off ≤ covered → curBs.length = n.toNat →
      curBs.take covered = List.replicate covered b →
      BufReaches pfn symAddr ab 0#64 Stop 2
        [.int .w64 dst, .int .w64 c, .int .w64 n,
         .int .w64 (rep8 b), .int .w64 (BitVec.ofNat 64 (rem + 1)),
         .int .w64 (dst + BitVec.ofNat 64 off)]
        [] [.init dst .full curBs] := by
    intro rem
    induction rem with
    | zero =>
      intro off covered curBs hgt hhi hlo hcov hl hpref
      let bs1 := updateBytes curBs off (List.replicate 8 b)
      have hl1 : bs1.length = n.toNat := (updateBytes_length (by rw [List.length_replicate, hl]; omega)).trans hl
      have hpref1 : bs1.take (off + 8) = List.replicate (off + 8) b :=
        updateBytes_take_replicate hpref hcov (by omega)
      let bs2 := updateBytes bs1 (off + 8) (List.replicate 8 b)
      have hl2 : bs2.length = n.toNat := (updateBytes_length (by rw [List.length_replicate, hl1]; omega)).trans hl1
      have hpref2 : bs2.take (off + 16) = List.replicate (off + 16) b :=
        updateBytes_take_replicate_eq hpref1 (Nat.le_refl _) (by omega) (by omega)
      buf_enter; buf_pure
      buf_store 0
      · exact bufCell_write_rep dst curBs off .w64 _ b (by omega) (by dsimp [MemW.bytes]; omega) (val_encodeLE_w64_rep8 b)
      buf_pure
      buf_store 0
      · rw [bv64_add_ofNat_add]
        exact bufCell_write_rep dst bs1 (off + 8) .w64 _ b (by omega) (by dsimp [MemW.bytes]; omega) (val_encodeLE_w64_rep8 b)
      buf_pure
      buf_branch
      · rename_i hT; simp at hT
      · exact hBlk3 (off + 16) bs2 hgt (by omega) hl2 hpref2
    | succ rem' ih =>
      intro off covered curBs hgt hhi hlo hcov hl hpref
      let bs1 := updateBytes curBs off (List.replicate 8 b)
      have hl1 : bs1.length = n.toNat := (updateBytes_length (by rw [List.length_replicate, hl]; omega)).trans hl
      have hpref1 : bs1.take (off + 8) = List.replicate (off + 8) b :=
        updateBytes_take_replicate hpref hcov (by omega)
      let bs2 := updateBytes bs1 (off + 8) (List.replicate 8 b)
      have hl2 : bs2.length = n.toNat := (updateBytes_length (by rw [List.length_replicate, hl1]; omega)).trans hl1
      have hpref2 : bs2.take (off + 16) = List.replicate (off + 16) b :=
        updateBytes_take_replicate_eq hpref1 (Nat.le_refl _) (by omega) (by omega)
      buf_enter; buf_pure
      buf_store 0
      · exact bufCell_write_rep dst curBs off .w64 _ b (by omega) (by dsimp [MemW.bytes]; omega) (val_encodeLE_w64_rep8 b)
      buf_pure
      buf_store 0
      · rw [bv64_add_ofNat_add]
        exact bufCell_write_rep dst bs1 (off + 8) .w64 _ b (by omega) (by dsimp [MemW.bytes]; omega) (val_encodeLE_w64_rep8 b)
      buf_pure
      buf_branch
      · rw [bv64_ofNat_succ_sub_one (rem' + 1), bv64_add_ofNat_add dst off 16]
        exact ih (off + 16) (off + 16) bs2 hgt (by omega) (by omega) (Nat.le_refl _) hl2 hpref2
      · rename_i hF
        exfalso
        have hnlt := n.isLt
        have hEq : BitVec.ofNat 64 (rem' + 1 + 1) = 1#64 := by simpa using hF
        have ht := congrArg BitVec.toNat hEq
        simp [Nat.mod_eq_of_lt (by omega : rem' + 1 + 1 < 2 ^ 64)] at ht
  -- Block 0: entry size-dispatch tree
  buf_enter; buf_pure
  buf_branch
  · -- `n ≤ 32` → Block 4
    rename_i hLe32
    have hnLe32 : n.toNat ≤ 32 := by simpa [BitVec.ule] using hLe32
    buf_enter; buf_pure
    buf_branch
    · -- `n = 0` → Block 13
      rename_i hZero
      have hn0 : n.toNat = 0 := by have := LawfulBEq.eq_of_beq hZero; simp [this]
      exact hBlk13 oldBs hlen (by simp [hn0])
    · -- `1 ≤ n ≤ 32` → Block 5
      rename_i hNz
      have hnPos : 1 ≤ n.toNat := by
        have hne : n ≠ 0#64 := fun heq => by simp [heq] at hNz
        have : n.toNat ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq (by simpa using hz))
        omega
      buf_enter; buf_pure
      buf_branch
      · -- `1 ≤ n < 5` → Block 9
        rename_i hLt5
        have hnLt5 : n.toNat < 5 := by simpa [BitVec.ult] using hLt5
        buf_enter; buf_pure
        buf_branch
        · -- `1 ≤ n ≤ 2` → Block 12
          rename_i hLt3
          have hnLt3 : n.toNat < 3 := by simpa [BitVec.ult] using hLt3
          let bs1 := updateBytes oldBs 0 (List.replicate 1 b)
          have hl1 : bs1.length = n.toNat := (updateBytes_length (by rw [List.length_replicate, hlen]; omega)).trans hlen
          have hpref1 : bs1.take 1 = List.replicate 1 b :=
            updateBytes_take_replicate_eq (covered := 0) (by simp) (by omega) (by omega) (by omega)
          let bs2 := updateBytes bs1 (n.toNat - 1) (List.replicate 1 b)
          have hl2 : bs2.length = n.toNat := (updateBytes_length (by rw [List.length_replicate, hl1]; omega)).trans hl1
          have hpref2 : bs2.take n.toNat = List.replicate n.toNat b :=
            updateBytes_take_replicate_eq hpref1 (by omega) (by omega) (by omega)
          buf_enter; buf_pure
          buf_store 0
          · exact bufCell_write_rep_zero dst oldBs .w8 _ b (by omega) (by dsimp [MemW.bytes]; omega) (val_encodeLE_w8_trunc c)
          buf_pure
          buf_store 0
          · rw [bv64_add_neg_ofNat dst n _ (k := 1) (by omega)]
            exact bufCell_write_rep dst bs1 (n.toNat - 1) .w8 _ b (by omega) (by dsimp [MemW.bytes]; omega) (val_encodeLE_w8_trunc c)
          buf_pure
          exact hBlk13 bs2 hl2 hpref2
        · -- `3 ≤ n ≤ 4` → Block 10
          rename_i hGe3
          have hnGe3 : 3 ≤ n.toNat := by
            have : ¬ n.toNat < 3 := by simpa [BitVec.ult] using hGe3
            omega
          let bs1 := updateBytes oldBs 0 (List.replicate 2 b)
          have hl1 : bs1.length = n.toNat := (updateBytes_length (by rw [List.length_replicate, hlen]; omega)).trans hlen
          have hpref1 : bs1.take 2 = List.replicate 2 b :=
            updateBytes_take_replicate_eq (covered := 0) (by simp) (by omega) (by omega) (by omega)
          let bs2 := updateBytes bs1 (n.toNat - 2) (List.replicate 2 b)
          have hl2 : bs2.length = n.toNat := (updateBytes_length (by rw [List.length_replicate, hl1]; omega)).trans hl1
          have hpref2 : bs2.take n.toNat = List.replicate n.toNat b :=
            updateBytes_take_replicate_eq hpref1 (by omega) (by omega) (by omega)
          buf_enter; buf_pure
          buf_store 0
          · exact bufCell_write_rep_zero dst oldBs .w16 _ b (by omega) (by dsimp [MemW.bytes]; omega) (val_encodeLE_w16_bfi c)
          buf_pure
          buf_store 0
          · rw [bv64_add_neg_ofNat dst n _ (k := 2) (by omega)]
            exact bufCell_write_rep dst bs1 (n.toNat - 2) .w16 _ b (by omega) (by dsimp [MemW.bytes]; omega) (val_encodeLE_w16_bfi c)
          buf_pure
          exact ⟨⟨[], rfl⟩, congrArg (fun x => [BufCell.init dst .full x]) (hFinish bs2 hl2 hpref2)⟩
      · -- `5 ≤ n ≤ 32` → Block 6
        rename_i hGe5
        have hnGe5 : 5 ≤ n.toNat := by
          have : ¬ n.toNat < 5 := by simpa [BitVec.ult] using hGe5
          omega
        buf_enter; buf_pure
        buf_branch
        · -- `5 ≤ n ≤ 8` → Block 11
          rename_i hLt9
          have hnLt9 : n.toNat < 9 := by simpa [BitVec.ult] using hLt9
          let bs1 := updateBytes oldBs 0 (List.replicate 4 b)
          have hl1 : bs1.length = n.toNat := (updateBytes_length (by rw [List.length_replicate, hlen]; omega)).trans hlen
          have hpref1 : bs1.take 4 = List.replicate 4 b :=
            updateBytes_take_replicate_eq (covered := 0) (by simp) (by omega) (by omega) (by omega)
          let bs2 := updateBytes bs1 (n.toNat - 4) (List.replicate 4 b)
          have hl2 : bs2.length = n.toNat := (updateBytes_length (by rw [List.length_replicate, hl1]; omega)).trans hl1
          have hpref2 : bs2.take n.toNat = List.replicate n.toNat b :=
            updateBytes_take_replicate_eq hpref1 (by omega) (by omega) (by omega)
          buf_enter; buf_pure
          buf_store 0
          · exact bufCell_write_rep_zero dst oldBs .w32 _ b (by omega) (by dsimp [MemW.bytes]; omega) (val_encodeLE_w32_rep4 c)
          buf_pure
          buf_store 0
          · rw [bv64_add_neg_ofNat dst n _ (k := 4) (by omega)]
            exact bufCell_write_rep dst bs1 (n.toNat - 4) .w32 _ b (by omega) (by dsimp [MemW.bytes]; omega) (val_encodeLE_w32_rep4 c)
          buf_pure
          exact ⟨⟨[], rfl⟩, congrArg (fun x => [BufCell.init dst .full x]) (hFinish bs2 hl2 hpref2)⟩
        · -- `9 ≤ n ≤ 32` → Block 7
          rename_i hGe9
          have hnGe9 : 9 ≤ n.toNat := by
            have : ¬ n.toNat < 9 := by simpa [BitVec.ult] using hGe9
            omega
          buf_enter; buf_pure
          buf_branch
          · -- `9 ≤ n ≤ 16` → Block 14
            rename_i hLt17
            have hnLt17 : n.toNat < 17 := by simpa [BitVec.ult] using hLt17
            let bs1 := updateBytes oldBs 0 (List.replicate 8 b)
            have hl1 : bs1.length = n.toNat := (updateBytes_length (by rw [List.length_replicate, hlen]; omega)).trans hlen
            have hpref1 : bs1.take 8 = List.replicate 8 b :=
              updateBytes_take_replicate_eq (covered := 0) (by simp) (by omega) (by omega) (by omega)
            let bs2 := updateBytes bs1 (n.toNat - 8) (List.replicate 8 b)
            have hl2 : bs2.length = n.toNat := (updateBytes_length (by rw [List.length_replicate, hl1]; omega)).trans hl1
            have hpref2 : bs2.take n.toNat = List.replicate n.toNat b :=
              updateBytes_take_replicate_eq hpref1 (by omega) (by omega) (by omega)
            buf_enter; buf_pure
            buf_store 0
            · exact bufCell_write_rep_zero dst oldBs .w64 _ b (by omega) (by dsimp [MemW.bytes]; omega) hVal14
            buf_pure
            buf_store 0
            · rw [bv64_add_neg_ofNat dst n _ (k := 8) (by omega)]
              exact bufCell_write_rep dst bs1 (n.toNat - 8) .w64 _ b (by omega) (by dsimp [MemW.bytes]; omega) hVal14
            buf_pure
            exact ⟨⟨[], rfl⟩, congrArg (fun x => [BufCell.init dst .full x]) (hFinish bs2 hl2 hpref2)⟩
          · -- `17 ≤ n ≤ 32` → Block 8
            rename_i hGe17
            have hnGe17 : 17 ≤ n.toNat := by
              have : ¬ n.toNat < 17 := by simpa [BitVec.ult] using hGe17
              omega
            have hAddr1 : dst + n + 0xfffffffffffffff0#64 = dst + BitVec.ofNat 64 (n.toNat - 16) :=
              bv64_add_neg_ofNat dst n _ (k := 16) (by omega)
            have hAddr2 : dst + n + 0xfffffffffffffff0#64 + 8#64 = dst + BitVec.ofNat 64 (n.toNat - 8) := by
              rw [hAddr1, bv64_add_ofNat_add]; congr 2; omega
            let bs1 := updateBytes oldBs 0 (List.replicate 8 b)
            have hl1 : bs1.length = n.toNat := (updateBytes_length (by rw [List.length_replicate, hlen]; omega)).trans hlen
            have hpref1 : bs1.take 8 = List.replicate 8 b :=
              updateBytes_take_replicate_eq (covered := 0) (by simp) (by omega) (by omega) (by omega)
            let bs2 := updateBytes bs1 8 (List.replicate 8 b)
            have hl2 : bs2.length = n.toNat := (updateBytes_length (by rw [List.length_replicate, hl1]; omega)).trans hl1
            have hpref2 : bs2.take 16 = List.replicate 16 b :=
              updateBytes_take_replicate_eq hpref1 (by omega) (by omega) (by omega)
            let bs3 := updateBytes bs2 (n.toNat - 16) (List.replicate 8 b)
            have hl3 : bs3.length = n.toNat := (updateBytes_length (by rw [List.length_replicate, hl2]; omega)).trans hl2
            have hpref3 : bs3.take (n.toNat - 8) = List.replicate (n.toNat - 8) b :=
              updateBytes_take_replicate_eq hpref2 (by omega) (by omega) (by omega)
            let bs4 := updateBytes bs3 (n.toNat - 8) (List.replicate 8 b)
            have hl4 : bs4.length = n.toNat := (updateBytes_length (by rw [List.length_replicate, hl3]; omega)).trans hl3
            have hpref4 : bs4.take n.toNat = List.replicate n.toNat b :=
              updateBytes_take_replicate_eq hpref3 (by omega) (by omega) (by omega)
            buf_enter; buf_pure
            buf_store 0
            · exact bufCell_write_rep_zero dst oldBs .w64 _ b (by omega) (by dsimp [MemW.bytes]; omega) hVal8
            buf_pure
            buf_store 0
            · exact bufCell_write_rep dst bs1 8 .w64 _ b (by omega) (by dsimp [MemW.bytes]; omega) hVal8
            buf_pure
            buf_store 0
            · rw [hAddr1]
              exact bufCell_write_rep dst bs2 (n.toNat - 16) .w64 _ b (by omega) (by dsimp [MemW.bytes]; omega) hVal8
            buf_pure
            buf_store 0
            · rw [hAddr2]
              exact bufCell_write_rep dst bs3 (n.toNat - 8) .w64 _ b (by omega) (by dsimp [MemW.bytes]; omega) hVal8
            buf_pure
            exact ⟨⟨[], rfl⟩, congrArg (fun x => [BufCell.init dst .full x]) (hFinish bs4 hl4 hpref4)⟩
  · -- `n > 32` → Block 1 → Block 2 → Block 3
    rename_i hGt32
    have hnGt32 : 32 < n.toNat := by
      have : ¬ n.toNat ≤ 32 := by simpa [BitVec.ule] using hGt32
      omega
    let bs1 := updateBytes oldBs 0 (List.replicate 8 b)
    have hl1 : bs1.length = n.toNat := (updateBytes_length (by rw [List.length_replicate, hlen]; omega)).trans hlen
    have hpref1 : bs1.take 8 = List.replicate 8 b :=
      updateBytes_take_replicate_eq (covered := 0) (by simp) (by omega) (by omega) (by omega)
    let bs2 := updateBytes bs1 8 (List.replicate 8 b)
    have hl2 : bs2.length = n.toNat := (updateBytes_length (by rw [List.length_replicate, hl1]; omega)).trans hl1
    have hpref2 : bs2.take 16 = List.replicate 16 b :=
      updateBytes_take_replicate_eq hpref1 (by omega) (by omega) (by omega)
    buf_enter; buf_pure
    buf_store 0
    · exact bufCell_write_rep_zero dst oldBs .w64 _ b (by omega) (by dsimp [MemW.bytes]; omega) hVal8
    buf_pure
    buf_store 0
    · exact bufCell_write_rep dst bs1 8 .w64 _ b (by omega) (by dsimp [MemW.bytes]; omega) hVal8
    buf_pure
    let off0 := 16 - dst.toNat % 16
    let k0 := (n.toNat + dst.toNat % 16 - 17) / 16
    have hk0Pos : 1 ≤ k0 := by dsimp [k0]; omega
    have hRepEq : (c.truncate 32).zeroExtend 64 &&& 0xff#64 = b.zeroExtend 64 :=
      bv64_zext32_trunc32_and_ff c
    have hPtrEq : (dst &&& 0xfffffffffffffff0#64) + 0x10#64 = dst + BitVec.ofNat 64 off0 :=
      bv64_align16_add16 dst
    have hCntEq : ((dst + n - (dst &&& 0xfffffffffffffff0#64)) - 0x11#64) >>> 4 =
        BitVec.ofNat 64 ((k0 - 1) + 1) := by
      rw [show (k0 - 1) + 1 = k0 by omega]
      exact bv64_loop_count dst n hnGt32
    rw [hRepEq, hPtrEq, hCntEq]
    exact hBlk2 (k0 - 1) off0 16 bs2 hnGt32
      (by dsimp [off0, k0]; omega) (by dsimp [off0, k0]; omega) (by dsimp [off0]; omega) hl2 hpref2

private theorem memset_l2_ct_ok :
    checkV4FnCt memset_l2 [true, false, true] true = true := by
  decide +kernel

/-- Zero-reproof V5 CT lift of `memset_bufReaches`: upgrades the entire 66-instruction
    `compiler_rt.fastMemset` body into `.traced` `wpTracedFn` pinned to `canonicalV4IrDelta`
    depending only on `(dst, n)` (both fill byte `c` and prior buffer bytes `oldBs` stay secret). -/
private theorem memset_wpTracedFn_ct
    (envCtx : Arm64EnvCtx) (callRec : TracedCallHandler SepProp AsmCore.RegWidth)
    (callInd : TracedCallIndEnv SepProp AsmCore.RegWidth)
    (hCallMono : TracedCallHandlerMono arm64V4Arch.logic callRec)
    (ab : AllocaId → BitVec 64)
    (dst c n : BitVec 64) (oldBs : List (BitVec 8))
    (hlen : oldBs.length = n.toNat) (hNoWrap : dst.toNat + n.toNat ≤ 2 ^ 64)
    (F : SepProp) (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List Arm64.Effect → Prop)
    (hPost : (ptsTo dst .full (List.replicate n.toNat (c.truncate 8)) ∗ F) ⊢
      post [.int .w64 dst]) :
    (AtomSep.Effects.ctUnboundedCtx ∗ ditOwn .discarded true ∗ ptsTo dst .full oldBs ∗ F) ⊢
      wpTracedFn arm64TracedArch envCtx ({} : Arm64CallCfg) callRec callInd memset_l2 ab
        (fun rs delta =>
          ⌜delta = canonicalV4IrDelta memset_l2 (arm64V4Arch.symAddr envCtx) ab 0#64
            [some (.int .w64 dst), none, some (.int .w64 n)]⌝ ∗ post rs)
        (fun rs delta =>
          ⌜delta = canonicalV4IrDelta memset_l2 (arm64V4Arch.symAddr envCtx) ab 0#64
            [some (.int .w64 dst), none, some (.int .w64 n)]⌝ ∗ tailPost rs)
        onExit [.int .w64 dst, .int .w64 c, .int .w64 n] [] := by
  have h := bufReaches_to_wpTracedFn_ct (envCtx := envCtx) (cfg := ({} : Arm64CallCfg))
    (raw := BufRawSem.empty) (callRec := callRec) (callInd := callInd)
    (fn := memset_l2) (ab := ab) (entryPub := [true, false, true])
    (args := [.int .w64 dst, .int .w64 c, .int .w64 n])
    (rets := [.int .w64 dst])
    (m₀ := [.init dst .full oldBs])
    (m₁ := [.init dst .full (List.replicate n.toNat (c.truncate 8))])
    (F := F) (post := post) (tailPost := tailPost) (onExit := onExit)
    hCallMono memset_l2_ct_ok rfl
    (memset_bufReaches (arm64V4Arch.symAddr envCtx) ab dst c n oldBs hlen hNoWrap)
    (by simpa only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp] using hPost)
  exact Entails.trans (by simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]; exact Entails.refl _) h

/-! ## 3. Exported `AbiCallOk` & `@[fn_spec "memset"]` Contracts -/

public section

/-- `memsetAtom` satisfies `memsetSpec oldBs`. -/
theorem memset_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (oldBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr memsetAtom.id)
      (CodeAtomLoaded memsetAtom pl) (memsetSpec oldBs) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) memset_ccTable
  have hLower := memset_lowerSound onExit pl (CodeAtomLoaded memsetAtom pl) envCtx
    (Entails.refl _) (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl))
  refine abiCallOk_of_funcIR_buf_noTpidr_conseq (plan := Mem2RegPlan.empty)
    (checkMem2Reg_empty _) rfl (by dsimp only [memsetSpec, memset_hints]; omega) hLower
    (memsetV4Spec oldBs) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) fun args ab => ?_
  dsimp only [memsetV4Spec]
  split
  · rename_i dst c n
    refine pure_sepConj_elim_left fun ⟨hlen, hNoWrap⟩ => ?_
    refine bufWitness_intro (m₀ := [.init dst .full oldBs])
      (m₁ := [.init dst .full (List.replicate n.toNat (c.truncate 8))])
      (F := emp) (rets := [.int .w64 dst])
      (memset_bufReaches envCtx.symAddr ab dst c n oldBs hlen hNoWrap)
      (by simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
      (by simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]
          exact pure_sepConj_intro_right trivial (Entails.refl _))
  · exact pure_elim False.elim

/-- `memsetAtom` satisfies `memsetUninitSpec`. -/
theorem memset_uninit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr memsetAtom.id)
      (CodeAtomLoaded memsetAtom pl) memsetUninitSpec := by
  intro rb cap hsp hcap
  dsimp only [memsetUninitSpec]
  refine Reaches.mono_pre
    (P' := ptsToUninit rb.x0 rb.x2.toNat ∗
      (CodeAtomLoaded memsetAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ⌜rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝)) (by sep_perm) ?_
  refine Reaches.materialize_uninit rb.x0 rb.x2.toNat fun oldBs hlen => ?_
  refine Reaches.mono_pre ?_ (memset_atom_ok onExit pl oldBs rb cap hsp hcap)
  dsimp only [memsetSpec]
  refine Entails.trans (Q := ⌜rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
      (CodeAtomLoaded memsetAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsTo rb.x0 .full oldBs))
    (by sep_perm) (pure_sepConj_elim_left fun hbound =>
      Entails.trans (pure_sepConj_intro_left (And.intro hlen hbound) Entails.rfl) (by sep_perm))

@[fn_spec "memset"]
theorem memset_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "memset" = pl.atomAddr memsetAtom.id) :
    AbiCallOk onExit (pl.symAddr "memset")
      (CodeAtomLoaded memsetAtom pl) memsetUninitSpec := by
  rw [hsym]; exact memset_uninit_atom_ok onExit pl

@[fn_spec "memset"]
theorem memset_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (oldBs : List (BitVec 8))
    (hsym : pl.symAddr "memset" = pl.atomAddr memsetAtom.id) :
    AbiCallOk onExit (pl.symAddr "memset")
      (CodeAtomLoaded memsetAtom pl) (memsetSpec oldBs) := by
  rw [hsym]; exact memset_atom_ok onExit pl oldBs

end

end VerifiedLibraries.Musl
