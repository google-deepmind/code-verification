/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertDefs
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32VacantInsertBase
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32VacantInsertLeaf
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32VacantInsertDecomp

/-!
# Full-Leaf Split Path for `VacantEntry<K, V>::insert_entry` (`BTreeMap24x32`)

Verifies the full-leaf split path (`b0 -> b1 -> b7..b15 -> b16..b18 -> (b19 | b20) -> b21 -> b22`)
and hands off to the ascend loop at `b22`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.BTreeMap

open Arm64 Arm64.Obj Arm64.Process AsmCore.Process
open AtomSep AtomSep.ABI AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.BTree
open VerifiedLibraries.RustStd.Collections
open VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32VacantInsertDecomp

/-- Split a fixed-stride `ptsTo` array at `splitIdx < xs.length` into three chunks:
    `xs.take splitIdx`, `xs[splitIdx]`, and `xs.drop (splitIdx + 1)`. -/
public theorem ptsTo_allLen_split_triple {stride : Nat} (base : BitVec 64)
    {xs : List (List (BitVec 8))} (hAll : AllLen stride xs)
    {splitIdx : Nat} (hLt : splitIdx < xs.length) (hNoWrap : stride * xs.length < 2 ^ 64) :
    ptsTo base .full xs.flatten =
      (ptsTo base .full (xs.take splitIdx).flatten ∗
       ptsTo (base + BitVec.ofNat 64 (stride * splitIdx)) .full (xs[splitIdx]'hLt) ∗
       ptsTo (base + BitVec.ofNat 64 (stride * (splitIdx + 1))) .full (xs.drop (splitIdx + 1)).flatten) := by
  have h1 := ptsTo_allLen_split_at (base := base) (stride := stride) hAll (i := splitIdx)
    (by omega) (by have := Nat.mul_le_mul_left stride (Nat.le_of_lt hLt); omega)
  have hDrop : xs.drop splitIdx = (xs[splitIdx]'hLt) :: xs.drop (splitIdx + 1) :=
    (List.getElem_cons_drop hLt).symm
  have hElemLen : (xs[splitIdx]'hLt).length = stride := hAll _ (List.getElem_mem hLt)
  have hMul : stride * splitIdx + stride = stride * (splitIdx + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
  rw [h1, hDrop, List.flatten_cons, ptsTo_append, hElemLen,
      BitVec.add_assoc, ← BitVec.ofNat_add, hMul]
  rw [hElemLen, allLen_flatten_length (fun a ha => hAll a (List.mem_of_mem_drop ha)), List.length_drop]
  have hle := Nat.mul_le_mul_left stride (by omega : 1 + (xs.length - (splitIdx + 1)) ≤ xs.length)
  rw [Nat.mul_add, Nat.mul_one] at hle; omega

/-- Full-leaf split parameter selection (`b7..b15 -> b16`): computes
    `(goRight, splitIdx, insIdx) = btreeSplitParams11 idx` with opaque frame `F`. -/
public theorem vac24_leaf_split_params_b7_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (valPtr sretPtr entryPtr leafPtr : BitVec 64) (idx : Nat) (F : SepProp)
    (hidx : idx ≤ 11)
    (hCont :
      let p := btreeSplitParams11 idx
      F ⊢
        (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 16
          [.int .w64 valPtr, .int .w64 sretPtr, .int .w64 entryPtr, .int .w64 leafPtr,
           .int .w64 (ab 0 + 0x110#64),
           .int .w64 (if p.1 then 1#64 else 0#64),
           .int .w64 (BitVec.ofNat 64 p.2.2),
           .int .w64 (BitVec.ofNat 64 p.2.1)]) :
    F ⊢
      (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 7
        [.int .w64 valPtr, .int .w64 sretPtr, .int .w64 entryPtr, .int .w64 leafPtr,
         .int .w64 (ab 0 + 0x110#64), .int .w64 (BitVec.ofNat 64 idx)] := by
  dsimp only at hCont
  prog_steps_block
  by_cases hLt5 : idx < 5
  · have hNotGe5 : ¬ (5#64 : BitVec 64).ule (BitVec.ofNat 64 idx) = true := by
      simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]; omega
    prog_branch
    prog_steps_block
    have hp : btreeSplitParams11 idx = (false, 4, idx) := by simp [btreeSplitParams11, hLt5]
    rw [hp] at hCont
    exact hCont
  · have hGe5 : (5#64 : BitVec 64).ule (BitVec.ofNat 64 idx) = true := by
      simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]; omega
    prog_branch
    prog_steps_block
    by_cases hEq5 : idx = 5
    · have hBvEq5 : BitVec.ofNat 64 idx = 5#64 := by subst hEq5; rfl
      prog_branch
      prog_steps_block
      have hp : btreeSplitParams11 idx = (false, 5, 5) := by simp [btreeSplitParams11, hEq5]
      rw [hp] at hCont
      subst hEq5
      exact hCont
    · have hBvNe5 : BitVec.ofNat 64 idx ≠ 5#64 := by
        intro heq
        have h0 := congrArg BitVec.toNat heq
        simp [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)] at h0; omega
      prog_branch
      prog_steps_block
      by_cases hEq6 : idx = 6
      · have hBvEq6 : BitVec.ofNat 64 idx = 6#64 := by subst hEq6; rfl
        prog_branch
        prog_steps_block
        have hp : btreeSplitParams11 idx = (true, 5, 0) := by simp [btreeSplitParams11, hEq6]
        rw [hp] at hCont
        exact hCont
      · have hBvNe6 : BitVec.ofNat 64 idx ≠ 6#64 := by
          intro heq
          have h0 := congrArg BitVec.toNat heq
          simp [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)] at h0; omega
        prog_branch
        prog_steps_block
        have hSub7 : BitVec.ofNat 64 idx - 7#64 = BitVec.ofNat 64 (idx - 7) := by
          apply BitVec.eq_of_toNat_eq
          simp [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : idx - 7 < 2 ^ 64)]; omega
        rw [hSub7]
        have hp : btreeSplitParams11 idx = (true, 6, idx - 7) := by
          simp [btreeSplitParams11, hLt5, hEq5, hEq6]
        rw [hp] at hCont
        exact hCont

/-- Join point `b21 -> b22` after key write & value shift in a full-leaf split. -/
public theorem vac24_leaf_split_b21_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (leafPtr rightPtr tgtPtr : BitVec 64)
    (valBs medKeyBs medValBs : List (BitVec 8))
    (tgtLen insIdx : Nat) (slotRes F : SepProp)
    (hvLen : valBs.length = 32) (hTgtLt11 : tgtLen < 11)
    (hNoNiche : rawKeyNoNiche medKeyBs)
    (hSlotToUninit : slotRes ⊢ |==> ptsToUninit (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) 32)
    (hCont :
      (ptsToU64 (ab 0 + 0x08#64) .full tgtPtr ∗
       ptsToUninit (ab 0 + 0x70#64) 32 ∗
       ptsToU128 (ab 0 + 0xa0#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
       ptsToU128 (ab 0 + 0xb0#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
       ptsToU128 (ab 0 + 0xc0#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
       ptsToUninit (ab 0 + 0xd0#64) 48 ∗
       ptsTo (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) .full valBs ∗
       ptsToU16 (tgtPtr + 0x272#64) .full (BitVec.ofNat 16 (tgtLen + 1)) ∗ F) ⊢
        (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 22
          [.int .w64 (AsmCore.word64OfBytesLE medKeyBs 0), .int .w64 leafPtr,
           .int .w64 (ab 0 + 0x110#64), .int .w64 rightPtr]) :
    (ptsToUninit (ab 0 + 0x08#64) 8 ∗
     ptsToU128 (ab 0 + 0x70#64) .full (AsmCore.word128OfBytesLE valBs 0) ∗
     ptsToU128 (ab 0 + 0x80#64) .full (AsmCore.word128OfBytesLE valBs 16) ∗
     ptsToUninit (ab 0 + 0xa0#64) 48 ∗
     ptsToU128 (ab 0 + 0xd0#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
     ptsToU128 (ab 0 + 0xe0#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
     ptsToU128 (ab 0 + 0xf0#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
     slotRes ∗
     ptsToU16 (tgtPtr + 0x272#64) .full (BitVec.ofNat 16 tgtLen) ∗ F) ⊢
      (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 21
        [.int .w64 (AsmCore.word64OfBytesLE medKeyBs 0), .int .w64 leafPtr,
         .int .w64 (ab 0 + 0x110#64), .int .w64 (BitVec.ofNat 64 tgtLen),
         .int .w64 tgtPtr, .int .w64 rightPtr,
         .int .w64 (tgtPtr + BitVec.ofNat 64 (32 * insIdx))] := by
  have hUninitSlot : slotRes ⊢
      |==> (ptsToUninit (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) 16 ∗
            ptsToUninit ((tgtPtr + BitVec.ofNat 64 (32 * insIdx)) + 16#64) 16) := by
    rw [← ptsToUninit_32_split_v128_v128]; exact hSlotToUninit
  have hA0Split : ptsToUninit (ab 0 + 0xa0#64) 48 =
      (ptsToUninit (ab 0 + 0xa0#64) 16 ∗ ptsToUninit (ab 0 + 0xb0#64) 16 ∗
       ptsToUninit (ab 0 + 0xc0#64) 16) := by
    have h1 := ptsToUninit_split (ab 0 + 0xa0#64) 32 16 (by decide)
    have h2 := ptsToUninit_split (ab 0 + 0xa0#64) 16 16 (by decide)
    rw [BitVec.add_assoc, show (0xa0#64 : BitVec 64) + 32#64 = 0xc0#64 by decide] at h1
    rw [BitVec.add_assoc, show (0xa0#64 : BitVec 64) + 16#64 = 0xb0#64 by decide] at h2
    rw [h1, h2]; apply Entails.antisymm <;> sep_perm
  have hX29m70 : (ab 0 + 0x110#64) + 18446744073709551504#64 = ab 0 + 0xa0#64 := by
    rw [BitVec.add_assoc, show (0x110#64 : BitVec 64) + 18446744073709551504#64 = 0xa0#64 by decide]
  have hX29m60 : (ab 0 + 0xa0#64) + 16#64 = ab 0 + 0xb0#64 := by
    rw [BitVec.add_assoc, show (0xa0#64 : BitVec 64) + 16#64 = 0xb0#64 by decide]
  have hX29m50 : (ab 0 + 0x110#64) + 18446744073709551536#64 = ab 0 + 0xc0#64 := by
    rw [BitVec.add_assoc, show (0x110#64 : BitVec 64) + 18446744073709551536#64 = 0xc0#64 by decide]
  have hX29m40 : (ab 0 + 0x110#64) + 18446744073709551552#64 = ab 0 + 0xd0#64 := by
    rw [BitVec.add_assoc, show (0x110#64 : BitVec 64) + 18446744073709551552#64 = 0xd0#64 by decide]
  have hX29m30 : (ab 0 + 0xd0#64) + 16#64 = ab 0 + 0xe0#64 := by
    rw [BitVec.add_assoc, show (0xd0#64 : BitVec 64) + 16#64 = 0xe0#64 by decide]
  have hX29m20 : (ab 0 + 0x110#64) + 18446744073709551584#64 = ab 0 + 0xf0#64 := by
    rw [BitVec.add_assoc, show (0x110#64 : BitVec 64) + 18446744073709551584#64 = 0xf0#64 by decide]
  rw [hA0Split]
  prog_steps 11
  refine Entails.trans (by sep_perm : _ ⊢ slotRes ∗ _) ?_
  refine Entails.trans (sepConj_mono hUninitSlot (bupd_intro _)) ?_
  refine Entails.trans (bupd_sepConj _ _) (Entails.trans (bupd_mono ?_)
    (vac24_wpOps_store_bupd allocOps plCanon cfg ab _ _ _ _ _ _))
  -- Step past `stp valBs`, `ldp med[d0,e0]`, `strh tgtLen+1`, `stp med[a0,b0]`, `ldur med[f0]`, addr `[c0]`
  prog_steps 2
  rw [← hX29m40]
  prog_steps 3
  rw [hX29m40, ← hX29m30]
  prog_steps 2
  rw [hX29m30, ← hX29m70]
  prog_steps 4
  rw [hX29m70, ← hX29m60]
  prog_steps 2
  rw [hX29m60, ← hX29m20]
  prog_steps 3
  rw [hX29m20, ← hX29m50]
  -- Now next op is `Op.store MemW.w128 0 2` at `x29 - 0x50` (`ab 0 + 0xc0`), so reclaim `0x70..0x90` & `0xd0..0x100`
  have hReclaimScratch :
      (ptsToU128 (ab 0 + 0x70#64) .full (AsmCore.word128OfBytesLE valBs 0) ∗
       ptsToU128 (ab 0 + 0x80#64) .full (AsmCore.word128OfBytesLE valBs 16) ∗
       ptsToU128 (ab 0 + 0xd0#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
       ptsToU128 (ab 0 + 0xe0#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
       ptsToU128 (ab 0 + 0xf0#64) .full (AsmCore.word128OfBytesLE medValBs 16)) ⊢
      |==> (ptsToUninit (ab 0 + 0x70#64) 32 ∗ ptsToUninit (ab 0 + 0xd0#64) 48) := by
    have h70 : (ptsToU128 (ab 0 + 0x70#64) .full (AsmCore.word128OfBytesLE valBs 0) ∗
                ptsToU128 (ab 0 + 0x80#64) .full (AsmCore.word128OfBytesLE valBs 16)) ⊢
        |==> ptsToUninit (ab 0 + 0x70#64) 32 := by
      refine Entails.trans (sepConj_mono (ptsToU128_to_uninit _ _) (ptsToU128_to_uninit _ _))
        (Entails.trans (bupd_sepConj _ _) (bupd_mono (Entails.of_eq ?_)))
      have hsp := ptsToUninit_split (ab 0 + 0x70#64) 16 16 (by decide)
      rw [BitVec.add_assoc, show (0x70#64 : BitVec 64) + 16#64 = 0x80#64 by decide] at hsp
      exact hsp.symm
    have hd0 : (ptsToU128 (ab 0 + 0xd0#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
                ptsToU128 (ab 0 + 0xe0#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
                ptsToU128 (ab 0 + 0xf0#64) .full (AsmCore.word128OfBytesLE medValBs 16)) ⊢
        |==> ptsToUninit (ab 0 + 0xd0#64) 48 := by
      have h12 : (ptsToU128 (ab 0 + 0xe0#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
                  ptsToU128 (ab 0 + 0xf0#64) .full (AsmCore.word128OfBytesLE medValBs 16)) ⊢
          |==> (ptsToUninit (ab 0 + 0xe0#64) 16 ∗ ptsToUninit (ab 0 + 0xf0#64) 16) :=
        Entails.trans (sepConj_mono (ptsToU128_to_uninit _ _) (ptsToU128_to_uninit _ _))
          (bupd_sepConj _ _)
      refine Entails.trans (sepConj_mono (ptsToU128_to_uninit _ _) h12)
        (Entails.trans (bupd_sepConj _ _) (bupd_mono (Entails.of_eq ?_)))
      have h1 := ptsToUninit_split (ab 0 + 0xd0#64) 32 16 (by decide)
      have h2 := ptsToUninit_split (ab 0 + 0xd0#64) 16 16 (by decide)
      rw [BitVec.add_assoc, show (0xd0#64 : BitVec 64) + 32#64 = 0xf0#64 by decide] at h1
      rw [BitVec.add_assoc, show (0xd0#64 : BitVec 64) + 16#64 = 0xe0#64 by decide] at h2
      rw [h1, h2]; apply Entails.antisymm <;> sep_perm
    exact Entails.trans (by sep_perm : _ ⊢
      (ptsToU128 (ab 0 + 0x70#64) .full (AsmCore.word128OfBytesLE valBs 0) ∗
       ptsToU128 (ab 0 + 0x80#64) .full (AsmCore.word128OfBytesLE valBs 16)) ∗
      (ptsToU128 (ab 0 + 0xd0#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
       ptsToU128 (ab 0 + 0xe0#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
       ptsToU128 (ab 0 + 0xf0#64) .full (AsmCore.word128OfBytesLE medValBs 16)))
      (Entails.trans (sepConj_mono h70 hd0) (bupd_sepConj _ _))
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU128 (ab 0 + 0x70#64) .full (AsmCore.word128OfBytesLE valBs 0) ∗
     ptsToU128 (ab 0 + 0x80#64) .full (AsmCore.word128OfBytesLE valBs 16) ∗
     ptsToU128 (ab 0 + 0xd0#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
     ptsToU128 (ab 0 + 0xe0#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
     ptsToU128 (ab 0 + 0xf0#64) .full (AsmCore.word128OfBytesLE medValBs 16)) ∗ _) ?_
  refine Entails.trans (sepConj_mono hReclaimScratch (bupd_intro _)) ?_
  refine Entails.trans (bupd_sepConj _ _) (Entails.trans (bupd_mono ?_)
    (vac24_wpOps_store_bupd allocOps plCanon cfg ab _ _ _ _ _ _))
  prog_steps_block
  have hNe0 : AsmCore.word64OfBytesLE medKeyBs 0 + 1#64 ≠ 0#64 :=
    rawKeyNoNiche_add_one_ne_zero hNoNiche
  prog_branch
  simp only [ptsTo_encodeLE_w128]
  rw [hX29m50]
  have hLen16 : BitVec.truncate 16 (BitVec.truncate 32 (BitVec.ofNat 64 tgtLen) + 1#32) =
      BitVec.ofNat 16 (tgtLen + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : tgtLen < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : tgtLen + 1 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : tgtLen + 1 < 2 ^ 16)]
  have hRejoinVal :
      (ptsToU128 (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) .full (AsmCore.word128OfBytesLE valBs 0) ∗
       ptsToU128 ((tgtPtr + BitVec.ofNat 64 (32 * insIdx)) + 16#64) .full (AsmCore.word128OfBytesLE valBs 16)) =
      ptsTo (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) .full valBs := by
    rw [ptsTo_32_join_v128_v128, leBytes128_append_leBytes128_of_len32 hvLen]
  rw [hLen16]
  refine Entails.trans (by
    rw [← hRejoinVal]; sep_perm : _ ⊢
    ptsToU64 (ab 0 + 0x08#64) .full tgtPtr ∗
    ptsToUninit (ab 0 + 0x70#64) 32 ∗
    ptsToU128 (ab 0 + 0xa0#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
    ptsToU128 (ab 0 + 0xb0#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
    ptsToU128 (ab 0 + 0xc0#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
    ptsToUninit (ab 0 + 0xd0#64) 48 ∗
    ptsTo (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) .full valBs ∗
    ptsToU16 (tgtPtr + 0x272#64) .full (BitVec.ofNat 16 (tgtLen + 1)) ∗ F) hCont

/-- Append-at-end (`insIdx = tgtLen`) leaf-split insertion (`b20 -> b21`), minimal footprint. -/
public theorem vac24_leaf_split_b20_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (valPtr entryPtr leafPtr rightPtr tgtPtr medKeyWord0 : BitVec 64)
    (keyBs valBs : List (BitVec 8)) (tgtLen : Nat) (F : SepProp)
    (hkLen : keyBs.length = 24) (hvLen : valBs.length = 32)
    (hCont :
      (ptsToU64 (ab 0 + 0x20#64) .full entryPtr ∗
       ptsToU128 (ab 0 + 0x70#64) .full (AsmCore.word128OfBytesLE valBs 0) ∗
       ptsToU128 (ab 0 + 0x80#64) .full (AsmCore.word128OfBytesLE valBs 16) ∗
       ptsTo entryPtr .full keyBs ∗
       ptsTo valPtr .full valBs ∗
       ptsTo ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * tgtLen)) .full keyBs ∗ F) ⊢
        (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 21
          [.int .w64 medKeyWord0, .int .w64 leafPtr, .int .w64 (ab 0 + 0x110#64),
           .int .w64 (BitVec.ofNat 64 tgtLen), .int .w64 tgtPtr, .int .w64 rightPtr,
           .int .w64 (tgtPtr + BitVec.ofNat 64 (32 * tgtLen))]) :
    (ptsToU64 (ab 0 + 0x20#64) .full entryPtr ∗
     ptsToUninit (ab 0 + 0x70#64) 32 ∗
     ptsTo entryPtr .full keyBs ∗
     ptsTo valPtr .full valBs ∗
     ptsToUninit ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * tgtLen)) 24 ∗ F) ⊢
      (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 20
        [.int .w64 valPtr,
         .int .w64 ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * tgtLen)),
         .int .w64 medKeyWord0,
         .int .w64 leafPtr,
         .int .w64 (ab 0 + 0x110#64),
         .int .w64 (BitVec.ofNat 64 tgtLen),
         .int .w64 tgtPtr,
         .int .w64 rightPtr,
         .int .w64 (tgtPtr + BitVec.ofNat 64 (32 * tgtLen))] := by
  have h70Split : ptsToUninit (ab 0 + 0x70#64) 32 =
      (ptsToUninit (ab 0 + 0x70#64) 16 ∗ ptsToUninit (ab 0 + 0x80#64) 16) := by
    have hsp := ptsToUninit_split (ab 0 + 0x70#64) 16 16 (by decide)
    rw [BitVec.add_assoc, show (0x70#64 : BitVec 64) + 16#64 = 0x80#64 by decide] at hsp
    exact hsp
  have hkSplit := ptsTo_24_split_v128_u64 hkLen (p := entryPtr)
  have hvSplit := ptsTo_32_split_v128_v128 hvLen (p := valPtr)
  have hKSlotUninit := ptsToUninit_24_split_v128_u64
    ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * tgtLen))
  rw [h70Split, hkSplit, hvSplit, hKSlotUninit]
  prog_steps_block
  simp only [ptsTo_encodeLE_w128, ptsTo_encodeLE_w64_v]
  have hRejoinKSlot :
      (ptsToU128 ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * tgtLen)) .full (AsmCore.word128OfBytesLE keyBs 0) ∗
       ptsToU64 (((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * tgtLen)) + 16#64) .full (AsmCore.word64OfBytesLE keyBs 16)) =
      ptsTo ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * tgtLen)) .full keyBs := by
    rw [ptsTo_24_join_v128_u64, leBytes128_append_leBytes64_of_len24 hkLen]
  refine Entails.trans ?_ hCont
  rw [hkSplit, hvSplit, ← hRejoinKSlot]
  sep_perm

/-- Mid-node (`insIdx < tgtLen`) leaf-split shift & key store (`b19 -> b21`, 2 `memmove`s),
    minimal footprint (`10` atoms). -/
public theorem vac24_leaf_split_b19_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (valPtr entryPtr leafPtr rightPtr tgtPtr medKeyWord0 : BitVec 64)
    (keyBs valBs : List (BitVec 8))
    (dropKeysBs dropValsBs : List (BitVec 8)) (tgtLen insIdx : Nat) (F : SepProp)
    (htWrap : tgtPtr.toNat + 632 ≤ 2 ^ 64)
    (hkLen : keyBs.length = 24) (hvLen : valBs.length = 32)
    (hInsLt : insIdx < tgtLen) (hTgtLt11 : tgtLen < 11)
    (hDropKLen : dropKeysBs.length = 24 * (tgtLen - insIdx))
    (hDropVLen : dropValsBs.length = 32 * (tgtLen - insIdx))
    (hCont : ∀ staleV : List (BitVec 8), staleV.length = 32 →
      (ptsToU64 (ab 0 + 0x20#64) .full entryPtr ∗
       ptsToU128 (ab 0 + 0x70#64) .full (AsmCore.word128OfBytesLE valBs 0) ∗
       ptsToU128 (ab 0 + 0x80#64) .full (AsmCore.word128OfBytesLE valBs 16) ∗
       ptsTo entryPtr .full keyBs ∗
       ptsTo valPtr .full valBs ∗
       ptsTo ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) .full keyBs ∗
       ptsTo ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * (insIdx + 1))) .full dropKeysBs ∗
       ptsTo (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) .full staleV ∗
       ptsTo (tgtPtr + BitVec.ofNat 64 (32 * (insIdx + 1))) .full dropValsBs ∗ F) ⊢
        (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 21
          [.int .w64 medKeyWord0, .int .w64 leafPtr, .int .w64 (ab 0 + 0x110#64),
           .int .w64 (BitVec.ofNat 64 tgtLen), .int .w64 tgtPtr, .int .w64 rightPtr,
           .int .w64 (tgtPtr + BitVec.ofNat 64 (32 * insIdx))]) :
    (ptsToU64 (ab 0 + 0x20#64) .full entryPtr ∗
     ptsToUninit (ab 0 + 0x70#64) 32 ∗
     ptsTo entryPtr .full keyBs ∗
     ptsTo valPtr .full valBs ∗
     ptsTo ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) .full dropKeysBs ∗
     ptsToUninit ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * tgtLen)) 24 ∗
     ptsTo (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) .full dropValsBs ∗
     ptsToUninit (tgtPtr + BitVec.ofNat 64 (32 * tgtLen)) 32 ∗ F) ⊢
      (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 19
        [.int .w64 (tgtPtr + 0x168#64),
         .int .w64 valPtr,
         .int .w64 ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)),
         .int .w64 medKeyWord0,
         .int .w64 leafPtr,
         .int .w64 (ab 0 + 0x110#64),
         .int .w64 (BitVec.ofNat 64 tgtLen),
         .int .w64 (BitVec.ofNat 64 insIdx),
         .int .w64 (BitVec.ofNat 64 (tgtLen - insIdx)),
         .int .w64 tgtPtr,
         .int .w64 rightPtr,
         .int .w64 (tgtPtr + BitVec.ofNat 64 (32 * insIdx))] := by
  have h70Split : ptsToUninit (ab 0 + 0x70#64) 32 =
      (ptsToUninit (ab 0 + 0x70#64) 16 ∗ ptsToUninit (ab 0 + 0x80#64) 16) := by
    have hsp := ptsToUninit_split (ab 0 + 0x70#64) 16 16 (by decide)
    rw [BitVec.add_assoc, show (0x70#64 : BitVec 64) + 16#64 = 0x80#64 by decide] at hsp
    exact hsp
  have hkSplit := ptsTo_24_split_v128_u64 hkLen (p := entryPtr)
  have hvSplit := ptsTo_32_split_v128_v128 hvLen (p := valPtr)
  have hKShift : ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) +
      BitVec.ofNat 64 dropKeysBs.length =
      (tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * tgtLen) := by
    rw [hDropKLen, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 24 * insIdx + 24 * (tgtLen - insIdx) = 24 * tgtLen by omega]
  have hVShift : (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) +
      BitVec.ofNat 64 dropValsBs.length =
      tgtPtr + BitVec.ofNat 64 (32 * tgtLen) := by
    rw [hDropVLen, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 32 * insIdx + 32 * (tgtLen - insIdx) = 32 * tgtLen by omega]
  have hKDst : (tgtPtr + 0x168#64) + (BitVec.ofNat 64 insIdx + 1#64) * 24#64 =
      ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) + BitVec.ofNat 64 24 := by
    rw [show BitVec.ofNat 64 insIdx + 1#64 = BitVec.ofNat 64 (insIdx + 1) by rw [← BitVec.ofNat_add],
        vac24_mul24_ofNat (insIdx + 1) (by omega)]
    conv => rhs; rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * insIdx + 24 = 24 * (insIdx + 1) by omega]
  have hKBytes : (BitVec.ofNat 64 (tgtLen - insIdx) +
      (BitVec.ofNat 64 (tgtLen - insIdx) <<< 1)) <<< 3 =
      BitVec.ofNat 64 dropKeysBs.length := by
    rw [vac24_mul24_shl3 _ (by omega), hDropKLen]
  have hVDst : tgtPtr + ((BitVec.ofNat 64 insIdx + 1#64) <<< 5) =
      (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) + BitVec.ofNat 64 32 := by
    rw [show BitVec.ofNat 64 insIdx + 1#64 = BitVec.ofNat 64 (insIdx + 1) by rw [← BitVec.ofNat_add],
        vac24_shl5_mul32 (insIdx + 1) (by omega)]
    conv => rhs; rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * insIdx + 32 = 32 * (insIdx + 1) by omega]
  have hVBytes : BitVec.ofNat 64 (tgtLen - insIdx) <<< 5 =
      BitVec.ofNat 64 dropValsBs.length := by
    rw [vac24_shl5_mul32 _ (by omega), hDropVLen]
  rw [h70Split, hkSplit, hvSplit, ← hKShift]
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) .full dropKeysBs ∗
    ptsToUninit (((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) +
      BitVec.ofNat 64 dropKeysBs.length) 24 ∗ _) ?_
  refine vac24_call_memmove allocOps plCanon cfg ab
    ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) dropKeysBs 24 _ _ _ _ _
    (by simp only [envGetList, envGet, List.map, hKDst, hKBytes]; rfl)
    (by omega)
    (by have : ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)).toNat =
            tgtPtr.toNat + 360 + 24 * insIdx := by
          rw [BitVec.toNat_add, BitVec.toNat_add]
          simp [Nat.mod_eq_of_lt (by omega : 360 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 24 * insIdx < 2 ^ 64)]; omega
        omega)
    fun staleK hStaleKLen => ?_
  have hStaleKToUninit :
      ptsTo ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) .full staleK ⊢
      |==> (ptsToUninit ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) 16 ∗
            ptsToUninit (((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) + 16#64) 8) := by
    have hu := ptsTo_uninit_of_full ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) staleK
    rw [hStaleKLen, ptsToUninit_24_split_v128_u64] at hu; exact hu
  prog_steps 1
  refine Entails.trans (sepConj_mono hStaleKToUninit (bupd_intro _)) ?_
  refine Entails.trans (bupd_sepConj _ _) (Entails.trans (bupd_mono ?_)
    (vac24_wpOps_load_bupd allocOps plCanon cfg ab _ _ _ _ _))
  prog_steps 24
  rw [← hVShift]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) .full dropValsBs ∗
    ptsToUninit ((tgtPtr + BitVec.ofNat 64 (32 * insIdx)) +
      BitVec.ofNat 64 dropValsBs.length) 32 ∗ _) ?_
  refine vac24_call_memmove allocOps plCanon cfg ab
    (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) dropValsBs 32 _ _ _ _ _
    (by simp only [envGetList, envGet, List.map, hVDst, hVBytes]; rfl)
    (by omega)
    (by have : (tgtPtr + BitVec.ofNat 64 (32 * insIdx)).toNat = tgtPtr.toNat + 32 * insIdx := by
          rw [BitVec.toNat_add]
          simp [Nat.mod_eq_of_lt (by omega : 32 * insIdx < 2 ^ 64)]; omega
        omega)
    fun staleV hStaleVLen => ?_
  dsimp only [wpOps, wpTerm]
  rw [show envGetList _ [43, 42, 41, 40, 37, 36, 35] =
      [Val.int .w64 medKeyWord0, .int .w64 leafPtr,
       .int .w64 (ab 0 + 0x110#64), .int .w64 (BitVec.ofNat 64 tgtLen),
       .int .w64 tgtPtr, .int .w64 rightPtr,
       .int .w64 (tgtPtr + BitVec.ofNat 64 (32 * insIdx))] from rfl]
  simp only [ptsTo_encodeLE_w128, ptsTo_encodeLE_w64_v]
  have hRejoinKSlot :
      (ptsToU128 ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) .full (AsmCore.word128OfBytesLE keyBs 0) ∗
       ptsToU64 (((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) + 16#64) .full (AsmCore.word64OfBytesLE keyBs 16)) =
      ptsTo ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) .full keyBs := by
    rw [ptsTo_24_join_v128_u64, leBytes128_append_leBytes64_of_len24 hkLen]
  have hKShifted : ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) + BitVec.ofNat 64 24 =
      (tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * (insIdx + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * insIdx + 24 = 24 * (insIdx + 1) by omega]
  have hVShifted : (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) + BitVec.ofNat 64 32 =
      tgtPtr + BitVec.ofNat 64 (32 * (insIdx + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * insIdx + 32 = 32 * (insIdx + 1) by omega]
  rw [hKShifted, hVShifted]
  refine Entails.trans ?_ (hCont staleV hStaleVLen)
  rw [hkSplit, hvSplit, ← hRejoinKSlot]
  sep_perm

/-- Canonical `ab 0` (272 B) alloca layout upon entering `b22` after a full-leaf split. -/
@[expose] public def vac24B22Alloca (ab : AllocaId → BitVec 64)
    (outHeight outIdx : Nat) (outNodePtr sretPtr entryPtr : BitVec 64)
    (medKeyBs medValBs : List (BitVec 8)) : SepProp :=
  ptsToU64 (ab 0) .full (BitVec.ofNat 64 outHeight) ∗
  ptsToU64 (ab 0 + 0x08#64) .full outNodePtr ∗
  ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 outIdx) ∗
  ptsToU64 (ab 0 + 0x18#64) .full sretPtr ∗
  ptsToU64 (ab 0 + 0x20#64) .full entryPtr ∗
  ptsToUninit (ab 0 + 0x28#64) 16 ∗
  ptsToU64 (ab 0 + 0x38#64) .full 0#64 ∗
  ptsToUninit (ab 0 + 0x40#64) 96 ∗
  ptsToU128 (ab 0 + 0xa0#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
  ptsToU128 (ab 0 + 0xb0#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
  ptsToU128 (ab 0 + 0xc0#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
  ptsToUninit (ab 0 + 0xd0#64) 64

/-- Combined branch (`b20 | b19 -> b21 -> b22`) inserting `(keyBs, valBs)` into `tgtPtr` at
    `insIdx ≤ tgtKeysBs.length < 11`. -/
public theorem vac24_leaf_split_branch_b19_20_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (valPtr entryPtr leafPtr rightPtr tgtPtr : BitVec 64)
    (keyBs valBs medKeyBs medValBs : List (BitVec 8))
    (tgtKeysBs tgtValsBs : List (List (BitVec 8))) (insIdx : Nat) (F : SepProp)
    (htWrap : tgtPtr.toNat + 632 ≤ 2 ^ 64)
    (hkLen : keyBs.length = 24) (hvLen : valBs.length = 32)
    (htkAll : AllLen 24 tgtKeysBs) (htvAll : AllLen 32 tgtValsBs)
    (htvEqLen : tgtValsBs.length = tgtKeysBs.length)
    (hInsLe : insIdx ≤ tgtKeysBs.length)
    (htNotFull : tgtKeysBs.length < BTREE_CAPACITY)
    (hNoNiche : rawKeyNoNiche medKeyBs)
    (hCont :
      (ptsToU64 (ab 0 + 0x08#64) .full tgtPtr ∗
       ptsToU64 (ab 0 + 0x20#64) .full entryPtr ∗
       ptsToUninit (ab 0 + 0x70#64) 32 ∗
       ptsToU128 (ab 0 + 0xa0#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
       ptsToU128 (ab 0 + 0xb0#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
       ptsToU128 (ab 0 + 0xc0#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
       ptsToUninit (ab 0 + 0xd0#64) 48 ∗
       ptsTo entryPtr .full keyBs ∗
       ptsTo valPtr .full valBs ∗
       ptsTo (tgtPtr + 0x168#64) .full (listInsertAt tgtKeysBs insIdx keyBs).flatten ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (360 + 24 * (tgtKeysBs.length + 1)))
         (24 * (BTREE_CAPACITY - (tgtKeysBs.length + 1))) ∗
       ptsTo tgtPtr .full (listInsertAt tgtValsBs insIdx valBs).flatten ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (32 * (tgtKeysBs.length + 1)))
         (32 * (BTREE_CAPACITY - (tgtKeysBs.length + 1))) ∗
       ptsToU16 (tgtPtr + 0x272#64) .full (BitVec.ofNat 16 (tgtKeysBs.length + 1)) ∗ F) ⊢
        (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 22
          [.int .w64 (AsmCore.word64OfBytesLE medKeyBs 0), .int .w64 leafPtr,
           .int .w64 (ab 0 + 0x110#64), .int .w64 rightPtr]) :
    (ptsToUninit (ab 0 + 0x08#64) 8 ∗
     ptsToU64 (ab 0 + 0x20#64) .full entryPtr ∗
     ptsToUninit (ab 0 + 0x70#64) 32 ∗
     ptsToUninit (ab 0 + 0xa0#64) 48 ∗
     ptsToU128 (ab 0 + 0xd0#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
     ptsToU128 (ab 0 + 0xe0#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
     ptsToU128 (ab 0 + 0xf0#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
     ptsTo entryPtr .full keyBs ∗
     ptsTo valPtr .full valBs ∗
     ptsTo (tgtPtr + 0x168#64) .full tgtKeysBs.flatten ∗
     ptsToUninit (tgtPtr + BitVec.ofNat 64 (360 + 24 * tgtKeysBs.length))
       (24 * (BTREE_CAPACITY - tgtKeysBs.length)) ∗
     ptsTo tgtPtr .full tgtValsBs.flatten ∗
     ptsToUninit (tgtPtr + BitVec.ofNat 64 (32 * tgtKeysBs.length))
       (32 * (BTREE_CAPACITY - tgtKeysBs.length)) ∗
     ptsToU16 (tgtPtr + 0x272#64) .full (BitVec.ofNat 16 tgtKeysBs.length) ∗ F) ⊢
      if (BitVec.ofNat 64 tgtKeysBs.length).ule (BitVec.ofNat 64 insIdx) = true then
        (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 20
          [.int .w64 valPtr,
           .int .w64 ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)),
           .int .w64 (AsmCore.word64OfBytesLE medKeyBs 0),
           .int .w64 leafPtr,
           .int .w64 (ab 0 + 0x110#64),
           .int .w64 (BitVec.ofNat 64 tgtKeysBs.length),
           .int .w64 tgtPtr,
           .int .w64 rightPtr,
           .int .w64 (tgtPtr + BitVec.ofNat 64 (32 * insIdx))]
      else
        (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 19
          [.int .w64 (tgtPtr + 0x168#64),
           .int .w64 valPtr,
           .int .w64 ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)),
           .int .w64 (AsmCore.word64OfBytesLE medKeyBs 0),
           .int .w64 leafPtr,
           .int .w64 (ab 0 + 0x110#64),
           .int .w64 (BitVec.ofNat 64 tgtKeysBs.length),
           .int .w64 (BitVec.ofNat 64 insIdx),
           .int .w64 (BitVec.ofNat 64 tgtKeysBs.length - BitVec.ofNat 64 insIdx),
           .int .w64 tgtPtr,
           .int .w64 rightPtr,
           .int .w64 (tgtPtr + BitVec.ofNat 64 (32 * insIdx))] := by
  have hCap11 : BTREE_CAPACITY = 11 := by simp [BTREE_CAPACITY, BTREE_B]
  have hLenLt11 : tgtKeysBs.length < 11 := by omega
  have hKOffEq : tgtPtr + BitVec.ofNat 64 (360 + 24 * tgtKeysBs.length) =
      (tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * tgtKeysBs.length) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hKOffEq1 : tgtPtr + BitVec.ofNat 64 (360 + 24 * (tgtKeysBs.length + 1)) =
      (tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * (tgtKeysBs.length + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hKPop := ptsToUninit_stride_pop (stride := 24) (cap := BTREE_CAPACITY)
    (len := tgtKeysBs.length) (tgtPtr + 0x168#64) htNotFull (by omega)
  have hVPop := ptsToUninit_stride_pop (stride := 32) (cap := BTREE_CAPACITY)
    (len := tgtKeysBs.length) tgtPtr htNotFull (by omega)
  have hRejoinKeys := ptsTo_allLen_insert_rejoin (stride := 24) (idx := insIdx)
    (tgtPtr + 0x168#64) htkAll hkLen hInsLe (by omega)
  have hRejoinVals := ptsTo_allLen_insert_rejoin (stride := 32) (idx := insIdx)
    tgtPtr htvAll hvLen (by omega) (by omega)
  rw [hKOffEq, hKPop, hVPop]
  by_cases hInsLt : insIdx < tgtKeysBs.length
  · have hNotLe : (BitVec.ofNat 64 tgtKeysBs.length).ule (BitVec.ofNat 64 insIdx) = false := by
      simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : tgtKeysBs.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : insIdx < 2 ^ 64)]; omega
    rw [hNotLe]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hDiffEq : BitVec.ofNat 64 tgtKeysBs.length - BitVec.ofNat 64 insIdx =
        BitVec.ofNat 64 (tgtKeysBs.length - insIdx) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : tgtKeysBs.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : insIdx < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : tgtKeysBs.length - insIdx < 2 ^ 64)]; omega
    rw [hDiffEq]
    have hKArrSplit := ptsTo_allLen_split_at (base := tgtPtr + 0x168#64) (stride := 24) htkAll
      (i := insIdx) (by omega) (by omega)
    have hVArrSplit := ptsTo_allLen_split_at (base := tgtPtr) (stride := 32) htvAll
      (i := insIdx) (by omega) (by omega)
    rw [hKArrSplit, hVArrSplit]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToU64 (ab 0 + 0x20#64) .full entryPtr ∗
      ptsToUninit (ab 0 + 0x70#64) 32 ∗
      ptsTo entryPtr .full keyBs ∗
      ptsTo valPtr .full valBs ∗
      ptsTo ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) .full (tgtKeysBs.drop insIdx).flatten ∗
      ptsToUninit ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * tgtKeysBs.length)) 24 ∗
      ptsTo (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) .full (tgtValsBs.drop insIdx).flatten ∗
      ptsToUninit (tgtPtr + BitVec.ofNat 64 (32 * tgtKeysBs.length)) 32 ∗ _) ?_
    refine vac24_leaf_split_b19_wp allocOps cfg ab post valPtr entryPtr leafPtr rightPtr tgtPtr
      (AsmCore.word64OfBytesLE medKeyBs 0) keyBs valBs
      (tgtKeysBs.drop insIdx).flatten (tgtValsBs.drop insIdx).flatten tgtKeysBs.length insIdx _
      htWrap hkLen hvLen hInsLt hLenLt11
      (by rw [allLen_flatten_length (fun a ha => htkAll a (List.mem_of_mem_drop ha)), List.length_drop])
      (by rw [allLen_flatten_length (fun a ha => htvAll a (List.mem_of_mem_drop ha)), List.length_drop, htvEqLen])
      fun staleV hStaleVLen => ?_
    have hStaleVToUninit :
        ptsTo (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) .full staleV ⊢
        |==> ptsToUninit (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) 32 := by
      have hu := ptsTo_uninit_of_full (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) staleV
      rw [hStaleVLen] at hu; exact hu
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToUninit (ab 0 + 0x08#64) 8 ∗
      ptsToU128 (ab 0 + 0x70#64) .full (AsmCore.word128OfBytesLE valBs 0) ∗
      ptsToU128 (ab 0 + 0x80#64) .full (AsmCore.word128OfBytesLE valBs 16) ∗
      ptsToUninit (ab 0 + 0xa0#64) 48 ∗
      ptsToU128 (ab 0 + 0xd0#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
      ptsToU128 (ab 0 + 0xe0#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
      ptsToU128 (ab 0 + 0xf0#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
      ptsTo (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) .full staleV ∗
      ptsToU16 (tgtPtr + 0x272#64) .full (BitVec.ofNat 16 tgtKeysBs.length) ∗ _) ?_
    refine vac24_leaf_split_b21_wp allocOps cfg ab post leafPtr rightPtr tgtPtr
      valBs medKeyBs medValBs tgtKeysBs.length insIdx
      (ptsTo (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) .full staleV) _
      hvLen hLenLt11 hNoNiche hStaleVToUninit ?_
    refine Entails.trans ?_ hCont
    rw [← hRejoinKeys, ← hRejoinVals, hKOffEq1]
    sep_perm
  · have hInsEq : insIdx = tgtKeysBs.length := by omega
    have hLe : (BitVec.ofNat 64 tgtKeysBs.length).ule (BitVec.ofNat 64 insIdx) = true := by
      rw [hInsEq]; simp [BitVec.ule]
    rw [hLe]; simp only [↓reduceIte]
    rw [hInsEq] at hRejoinKeys hRejoinVals ⊢
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToU64 (ab 0 + 0x20#64) .full entryPtr ∗
      ptsToUninit (ab 0 + 0x70#64) 32 ∗
      ptsTo entryPtr .full keyBs ∗
      ptsTo valPtr .full valBs ∗
      ptsToUninit ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * tgtKeysBs.length)) 24 ∗ _) ?_
    refine vac24_leaf_split_b20_wp allocOps cfg ab post valPtr entryPtr leafPtr rightPtr tgtPtr
      (AsmCore.word64OfBytesLE medKeyBs 0) keyBs valBs tgtKeysBs.length _ hkLen hvLen ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToUninit (ab 0 + 0x08#64) 8 ∗
      ptsToU128 (ab 0 + 0x70#64) .full (AsmCore.word128OfBytesLE valBs 0) ∗
      ptsToU128 (ab 0 + 0x80#64) .full (AsmCore.word128OfBytesLE valBs 16) ∗
      ptsToUninit (ab 0 + 0xa0#64) 48 ∗
      ptsToU128 (ab 0 + 0xd0#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
      ptsToU128 (ab 0 + 0xe0#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
      ptsToU128 (ab 0 + 0xf0#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
      ptsToUninit (tgtPtr + BitVec.ofNat 64 (32 * tgtKeysBs.length)) 32 ∗
      ptsToU16 (tgtPtr + 0x272#64) .full (BitVec.ofNat 16 tgtKeysBs.length) ∗ _) ?_
    refine vac24_leaf_split_b21_wp allocOps cfg ab post leafPtr rightPtr tgtPtr
      valBs medKeyBs medValBs tgtKeysBs.length tgtKeysBs.length
      (ptsToUninit (tgtPtr + BitVec.ofNat 64 (32 * tgtKeysBs.length)) 32) _
      hvLen hLenLt11 hNoNiche (bupd_intro _) ?_
    refine Entails.trans ?_ hCont
    have hTakeK : tgtKeysBs.take tgtKeysBs.length = tgtKeysBs := List.take_of_length_le (Nat.le_refl _)
    have hDropK : tgtKeysBs.drop tgtKeysBs.length = [] := List.drop_eq_nil_of_le (Nat.le_refl _)
    have hTakeV : tgtValsBs.take tgtKeysBs.length = tgtValsBs := List.take_of_length_le (by omega)
    have hDropV : tgtValsBs.drop tgtKeysBs.length = [] := List.drop_eq_nil_of_le (by omega)
    rw [hInsEq, ← hRejoinKeys, ← hRejoinVals, hTakeK, hDropK, hTakeV, hDropV,
        List.flatten_nil, ptsTo_nil, ptsTo_nil, hKOffEq1]
    sep_perm

/-- Core full-leaf split (`b16 -> b17 -> b18 -> (b19 | b20) -> b21 -> b22`) with opaque frame `F`. -/
public theorem vac24_leaf_split_core_b16_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (valPtr sretPtr entryPtr leafPtr : BitVec 64)
    (goRight : Bool) (splitIdx insIdx : Nat)
    (keyBs valBs : List (BitVec 8))
    (keysBs valsBs : List (List (BitVec 8))) (b0 : B) (F : SepProp)
    (hlWrap : leafPtr.toNat + 632 ≤ 2 ^ 64)
    (hkLen : keyBs.length = 24) (hvLen : valBs.length = 32)
    (hkAll : AllLen 24 keysBs) (hvAll : AllLen 32 valsBs)
    (hkListLen : keysBs.length = 11) (hvListLen : valsBs.length = 11)
    (hSplitRange : splitIdx = 4 ∨ splitIdx = 5 ∨ splitIdx = 6)
    (hInsBounds : if goRight then insIdx ≤ 10 - splitIdx else insIdx ≤ splitIdx)
    (hNoNiche : rawKeyNoNiche (keysBs[splitIdx]'(by omega)))
    (hCanAlloc : allocOps.canAlloc b0 632)
    (hCont : ∀ (rightPtr : BitVec 64) (b1 : B),
      allocOps.validAlloc rightPtr 632 →
      allocOps.allocStep b0 632 b1 →
      let outNodePtr := if goRight then rightPtr else leafPtr
      let lKeys := (splitInsertEntries goRight splitIdx insIdx keysBs keyBs).1
      let rKeys := (splitInsertEntries goRight splitIdx insIdx keysBs keyBs).2
      let lVals := (splitInsertEntries goRight splitIdx insIdx valsBs valBs).1
      let rVals := (splitInsertEntries goRight splitIdx insIdx valsBs valBs).2
      let medKeyBs := keysBs[splitIdx]'(by omega)
      let medValBs := valsBs[splitIdx]'(by omega)
      (vac24B22Alloca ab 0 insIdx outNodePtr sretPtr entryPtr medKeyBs medValBs ∗
       ptsTo entryPtr .full keyBs ∗
       ptsTo valPtr .full valBs ∗
       allocOps.block rightPtr 632 ∗
       ptsToU64 (rightPtr + 0x160#64) .full 0#64 ∗
       ptsToUninit (rightPtr + 0x270#64) 2 ∗
       ptsToU16 (rightPtr + 0x272#64) .full (BitVec.ofNat 16 rKeys.length) ∗
       ptsToUninit (rightPtr + 0x274#64) 4 ∗
       ptsTo (rightPtr + 0x168#64) .full rKeys.flatten ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (360 + 24 * rKeys.length))
         (24 * (BTREE_CAPACITY - rKeys.length)) ∗
       ptsTo rightPtr .full rVals.flatten ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * rKeys.length))
         (32 * (BTREE_CAPACITY - rKeys.length)) ∗
       ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 lKeys.length) ∗
       ptsTo (leafPtr + 0x168#64) .full lKeys.flatten ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (360 + 24 * lKeys.length))
         (24 * (BTREE_CAPACITY - lKeys.length)) ∗
       ptsTo leafPtr .full lVals.flatten ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (32 * lKeys.length))
         (32 * (BTREE_CAPACITY - lKeys.length)) ∗
       allocOps.pool b1 ∗ F) ⊢
        (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 22
          [.int .w64 (AsmCore.word64OfBytesLE medKeyBs 0), .int .w64 leafPtr,
           .int .w64 (ab 0 + 0x110#64), .int .w64 rightPtr]) :
    (ptsToUninit (ab 0) 56 ∗
     ptsToU64 (ab 0 + 0x38#64) .full 0#64 ∗
     ptsToUninit (ab 0 + 0x40#64) 208 ∗
     ptsTo entryPtr .full keyBs ∗
     ptsTo valPtr .full valBs ∗
     ptsTo (leafPtr + 0x168#64) .full keysBs.flatten ∗
     ptsTo leafPtr .full valsBs.flatten ∗
     ptsToU16 (leafPtr + 0x272#64) .full 11#16 ∗
     allocOps.pool b0 ∗ F) ⊢
      (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 16
        [.int .w64 valPtr, .int .w64 sretPtr, .int .w64 entryPtr, .int .w64 leafPtr,
         .int .w64 (ab 0 + 0x110#64),
         .int .w64 (if goRight then 1#64 else 0#64),
         .int .w64 (BitVec.ofNat 64 insIdx),
         .int .w64 (BitVec.ofNat 64 splitIdx)] := by
  have hCap11 : BTREE_CAPACITY = 11 := by simp [BTREE_CAPACITY, BTREE_B]
  have hSplitLt11 : splitIdx < 11 := by omega
  have hAbPre : ptsToUninit (ab 0) 56 =
      (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 0x08#64) 8 ∗
       ptsToUninit (ab 0 + 0x10#64) 8 ∗ ptsToUninit (ab 0 + 0x18#64) 8 ∗
       ptsToUninit (ab 0 + 0x20#64) 8 ∗ ptsToUninit (ab 0 + 0x28#64) 16) := by
    have h1 := ptsToUninit_split (ab 0) 40 16 (by decide)
    have h2 := ptsToUninit_split (ab 0) 32 8 (by decide)
    have h3 := ptsToUninit_split (ab 0) 24 8 (by decide)
    have h4 := ptsToUninit_split (ab 0) 16 8 (by decide)
    have h5 := ptsToUninit_split (ab 0) 8 8 (by decide)
    rw [h1, h2, h3, h4, h5]; apply Entails.antisymm <;> sep_perm
  have hAbPost : ptsToUninit (ab 0 + 0x40#64) 208 =
      (ptsToUninit (ab 0 + 0x40#64) 48 ∗ ptsToUninit (ab 0 + 0x70#64) 32 ∗
       ptsToUninit (ab 0 + 0x90#64) 16 ∗ ptsToUninit (ab 0 + 0xa0#64) 48 ∗
       ptsToUninit (ab 0 + 0xd0#64) 16 ∗ ptsToUninit (ab 0 + 0xe0#64) 16 ∗
       ptsToUninit (ab 0 + 0xf0#64) 16 ∗ ptsToUninit (ab 0 + 0x100#64) 16) := by
    have h1 := ptsToUninit_split (ab 0 + 0x40#64) 192 16 (by decide)
    have h2 := ptsToUninit_split (ab 0 + 0x40#64) 176 16 (by decide)
    have h3 := ptsToUninit_split (ab 0 + 0x40#64) 160 16 (by decide)
    have h4 := ptsToUninit_split (ab 0 + 0x40#64) 144 16 (by decide)
    have h5 := ptsToUninit_split (ab 0 + 0x40#64) 96 48 (by decide)
    have h6 := ptsToUninit_split (ab 0 + 0x40#64) 80 16 (by decide)
    have h7 := ptsToUninit_split (ab 0 + 0x40#64) 48 32 (by decide)
    rw [BitVec.add_assoc, show (0x40#64 : BitVec 64) + 192#64 = 0x100#64 by decide] at h1
    rw [BitVec.add_assoc, show (0x40#64 : BitVec 64) + 176#64 = 0xf0#64 by decide] at h2
    rw [BitVec.add_assoc, show (0x40#64 : BitVec 64) + 160#64 = 0xe0#64 by decide] at h3
    rw [BitVec.add_assoc, show (0x40#64 : BitVec 64) + 144#64 = 0xd0#64 by decide] at h4
    rw [BitVec.add_assoc, show (0x40#64 : BitVec 64) + 96#64 = 0xa0#64 by decide] at h5
    rw [BitVec.add_assoc, show (0x40#64 : BitVec 64) + 80#64 = 0x90#64 by decide] at h6
    rw [BitVec.add_assoc, show (0x40#64 : BitVec 64) + 48#64 = 0x70#64 by decide] at h7
    rw [h1, h2, h3, h4, h5, h6, h7]; apply Entails.antisymm <;> sep_perm
  have hUninit40Join : (ptsToUninit (ab 0 + 0x40#64) 48 ∗ ptsToUninit (ab 0 + 0x70#64) 32 ∗
      ptsToUninit (ab 0 + 0x90#64) 16) = ptsToUninit (ab 0 + 0x40#64) 96 := by
    have h1 := ptsToUninit_split (ab 0 + 0x40#64) 80 16 (by decide)
    have h2 := ptsToUninit_split (ab 0 + 0x40#64) 48 32 (by decide)
    rw [BitVec.add_assoc, show (0x40#64 : BitVec 64) + 80#64 = 0x90#64 by decide] at h1
    rw [BitVec.add_assoc, show (0x40#64 : BitVec 64) + 48#64 = 0x70#64 by decide] at h2
    rw [h1, h2]; apply Entails.antisymm <;> sep_perm
  have hUninitD0Join : (ptsToUninit (ab 0 + 0xd0#64) 48 ∗ ptsToUninit (ab 0 + 0x100#64) 16) =
      ptsToUninit (ab 0 + 0xd0#64) 64 := by
    have h1 := ptsToUninit_split (ab 0 + 0xd0#64) 48 16 (by decide)
    rw [BitVec.add_assoc, show (0xd0#64 : BitVec 64) + 48#64 = 0x100#64 by decide] at h1
    exact h1.symm
  rw [hAbPre, hAbPost]
  prog_steps_block
  refine vac24_call_no_alloc_shim allocOps plCanon cfg ab _ _ _ _ _ rfl ?_
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢ allocOps.pool b0 ∗ _) ?_
  refine vac24_call_alloc allocOps plCanon cfg ab b0 632 hCanAlloc _ _ _ _ _ rfl ?_
  intro rightPtr b1 hvalid hstep
  have ⟨hrNe, _, _, hrWrap⟩ := allocOps.validAlloc_basic rightPtr 632 hvalid
  prog_steps_block
  prog_branch
  have hRightSplit := ptsToUninit_632_split_leaf rightPtr
  have hRKeysSplit : ptsToUninit (rightPtr + 0x168#64) 264 =
      (ptsToUninit (rightPtr + 0x168#64) (24 * (10 - splitIdx)) ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (360 + 24 * (10 - splitIdx)))
         (24 * (BTREE_CAPACITY - (10 - splitIdx)))) := by
    have hsum : 24 * (10 - splitIdx) + 24 * (BTREE_CAPACITY - (10 - splitIdx)) = 264 := by omega
    have h1 := ptsToUninit_split (rightPtr + 0x168#64) (24 * (10 - splitIdx))
      (24 * (BTREE_CAPACITY - (10 - splitIdx))) (by omega)
    rw [hsum, BitVec.add_assoc, ← BitVec.ofNat_add] at h1; exact h1
  have hRValsSplit : ptsToUninit rightPtr 352 =
      (ptsToUninit rightPtr (32 * (10 - splitIdx)) ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * (10 - splitIdx)))
         (32 * (BTREE_CAPACITY - (10 - splitIdx)))) := by
    have hsum : 32 * (10 - splitIdx) + 32 * (BTREE_CAPACITY - (10 - splitIdx)) = 352 := by omega
    have h1 := ptsToUninit_split rightPtr (32 * (10 - splitIdx))
      (32 * (BTREE_CAPACITY - (10 - splitIdx))) (by omega)
    rw [hsum] at h1; exact h1
  rw [hRightSplit, hRKeysSplit, hRValsSplit]
  have hRightLenEq : (11#64 : BitVec 64) + ~~~BitVec.ofNat 64 splitIdx =
      BitVec.ofNat 64 (10 - splitIdx) := by
    rcases hSplitRange with rfl | rfl | rfl <;> decide
  have hNotGe12 : ¬ (12#64 : BitVec 64).ule (BitVec.ofNat 64 (10 - splitIdx)) = true := by
    rcases hSplitRange with rfl | rfl | rfl <;> decide
  have hRLen16 : BitVec.truncate 16 (BitVec.ofNat 64 (10 - splitIdx)) =
      BitVec.ofNat 16 (10 - splitIdx) := by
    rcases hSplitRange with rfl | rfl | rfl <;> decide
  prog_steps_block
  rw [hRightLenEq, ptsTo_encodeLE_w16_v, hRLen16]
  prog_branch
  prog_steps_block
  have hKSplit := ptsTo_allLen_split_triple (leafPtr + 0x168#64) hkAll (splitIdx := splitIdx)
    (by omega) (by omega)
  have hVSplit := ptsTo_allLen_split_triple leafPtr hvAll (splitIdx := splitIdx)
    (by omega) (by omega)
  rw [hKSplit, hVSplit]
  have hRKLen : (keysBs.drop (splitIdx + 1)).flatten.length = 24 * (10 - splitIdx) := by
    rw [allLen_flatten_length (fun a ha => hkAll a (List.mem_of_mem_drop ha)), List.length_drop, hkListLen]
    omega
  have hRVLen : (valsBs.drop (splitIdx + 1)).flatten.length = 32 * (10 - splitIdx) := by
    rw [allLen_flatten_length (fun a ha => hvAll a (List.mem_of_mem_drop ha)), List.length_drop, hvListLen]
    omega
  have hSrcK : leafPtr + BitVec.ofNat 64 splitIdx * 24#64 + 0x180#64 =
      (leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * (splitIdx + 1)) := by
    rw [BitVec.add_assoc leafPtr, BitVec.add_assoc leafPtr]
    congr 1; rcases hSplitRange with rfl | rfl | rfl <;> decide
  have hNBytesK : (BitVec.ofNat 64 (10 - splitIdx) + (BitVec.ofNat 64 (10 - splitIdx) <<< 1)) <<< 3 =
      BitVec.ofNat 64 (keysBs.drop (splitIdx + 1)).flatten.length := by
    rw [vac24_mul24_shl3 _ (by omega), hRKLen]
  rw [← hRKLen]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToUninit (rightPtr + 0x168#64) (keysBs.drop (splitIdx + 1)).flatten.length ∗
    ptsTo ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * (splitIdx + 1))) .full
      (keysBs.drop (splitIdx + 1)).flatten ∗ _) ?_
  refine vac24_call_memcpy allocOps plCanon cfg ab (rightPtr + 0x168#64)
    ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * (splitIdx + 1)))
    (keysBs.drop (splitIdx + 1)).flatten _ _ _ _ _
    (by simp only [envGetList, envGet, List.map, hSrcK, hNBytesK]; rfl)
    (by omega)
    (by rw [hRKLen, BitVec.toNat_add]; simp; omega)
    (by rw [hRKLen, BitVec.toNat_add, BitVec.toNat_add]
        simp [Nat.mod_eq_of_lt (by omega : 24 * (splitIdx + 1) < 2 ^ 64)]; omega) ?_
  prog_steps_block
  have hSrcV : leafPtr + (BitVec.ofNat 64 splitIdx <<< 5) + 0x20#64 =
      leafPtr + BitVec.ofNat 64 (32 * (splitIdx + 1)) := by
    rw [BitVec.add_assoc leafPtr]
    congr 1; rcases hSplitRange with rfl | rfl | rfl <;> decide
  have hNBytesV : BitVec.ofNat 64 (10 - splitIdx) <<< 5 =
      BitVec.ofNat 64 (valsBs.drop (splitIdx + 1)).flatten.length := by
    rw [vac24_shl5_mul32 _ (by omega), hRVLen]
  rw [← hRVLen]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToUninit rightPtr (valsBs.drop (splitIdx + 1)).flatten.length ∗
    ptsTo (leafPtr + BitVec.ofNat 64 (32 * (splitIdx + 1))) .full
      (valsBs.drop (splitIdx + 1)).flatten ∗ _) ?_
  refine vac24_call_memcpy allocOps plCanon cfg ab rightPtr
    (leafPtr + BitVec.ofNat 64 (32 * (splitIdx + 1)))
    (valsBs.drop (splitIdx + 1)).flatten _ _ _ _ _
    (by simp only [envGetList, envGet, List.map, hSrcV, hNBytesV]; rfl)
    (by omega)
    (by rw [hRVLen]; omega)
    (by rw [hRVLen, BitVec.toNat_add]
        simp [Nat.mod_eq_of_lt (by omega : 32 * (splitIdx + 1) < 2 ^ 64)]; omega) ?_
  have hMedKLen : (keysBs[splitIdx]'(by omega)).length = 24 := hkAll _ (List.getElem_mem (by omega))
  have hMedVLen : (valsBs[splitIdx]'(by omega)).length = 32 := hvAll _ (List.getElem_mem (by omega))
  have hMedKSplit := ptsTo_24_split_u64_v128 hMedKLen
    (p := (leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx))
  have hMedVSplit := ptsTo_32_split_v128_v128 hMedVLen
    (p := leafPtr + BitVec.ofNat 64 (32 * splitIdx))
  have hMedVAddr : leafPtr + (BitVec.ofNat 64 splitIdx <<< 5) =
      leafPtr + BitVec.ofNat 64 (32 * splitIdx) := by
    congr 1; rcases hSplitRange with rfl | rfl | rfl <;> decide
  have hMedKAddr0 : leafPtr + BitVec.ofNat 64 splitIdx * 24#64 + 0x168#64 =
      (leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx) := by
    rw [BitVec.add_assoc leafPtr, BitVec.add_assoc leafPtr]
    congr 1; rcases hSplitRange with rfl | rfl | rfl <;> decide
  have hMedKAddr8 : leafPtr + BitVec.ofNat 64 splitIdx * 24#64 + 0x170#64 =
      ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx)) + 8#64 := by
    rw [BitVec.add_assoc leafPtr, BitVec.add_assoc leafPtr, BitVec.add_assoc leafPtr]
    congr 1; rcases hSplitRange with rfl | rfl | rfl <;> decide
  have hSplit16 : BitVec.truncate 16 (BitVec.ofNat 64 splitIdx) = BitVec.ofNat 16 splitIdx := by
    rcases hSplitRange with rfl | rfl | rfl <;> decide
  have hX29m20 : (ab 0 + 0x110#64) + 18446744073709551584#64 = ab 0 + 0xf0#64 := by
    rw [BitVec.add_assoc, show (0x110#64 : BitVec 64) + 18446744073709551584#64 = 0xf0#64 by decide]
  have hX29m40 : (ab 0 + 0x110#64) + 18446744073709551552#64 = ab 0 + 0xd0#64 := by
    rw [BitVec.add_assoc, show (0x110#64 : BitVec 64) + 18446744073709551552#64 = 0xd0#64 by decide]
  have hD0Add16 : (ab 0 + 0xd0#64) + 16#64 = ab 0 + 0xe0#64 := by
    rw [BitVec.add_assoc, show (0xd0#64 : BitVec 64) + 16#64 = 0xe0#64 by decide]
  have hX29m30 : ((ab 0 + 0x110#64) + 18446744073709551552#64) + 16#64 = ab 0 + 0xe0#64 := by
    rw [hX29m40, hD0Add16]
  -- Convert `leafPtr`'s `[splitIdx..11)` keys and vals into `ptsToUninit` once median is loaded
  have hLeafTailToUninit :
      ((ptsToU64 (leafPtr + BitVec.ofNat 64 splitIdx * 24#64 + 0x168#64) .full
          (AsmCore.word64OfBytesLE (keysBs[splitIdx]'(by omega)) 0) ∗
        ptsToU128 (leafPtr + BitVec.ofNat 64 splitIdx * 24#64 + 0x170#64) .full
          (AsmCore.word128OfBytesLE (keysBs[splitIdx]'(by omega)) 8)) ∗
       ptsTo ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * (splitIdx + 1))) .full
          (keysBs.drop (splitIdx + 1)).flatten ∗
       (ptsToU128 (leafPtr + (BitVec.ofNat 64 splitIdx <<< 5)) .full
          (AsmCore.word128OfBytesLE (valsBs[splitIdx]'(by omega)) 0) ∗
        ptsToU128 ((leafPtr + (BitVec.ofNat 64 splitIdx <<< 5)) + 16#64) .full
          (AsmCore.word128OfBytesLE (valsBs[splitIdx]'(by omega)) 16)) ∗
       ptsTo (leafPtr + BitVec.ofNat 64 (32 * (splitIdx + 1))) .full
          (valsBs.drop (splitIdx + 1)).flatten) ⊢
      |==> (ptsToUninit (leafPtr + BitVec.ofNat 64 (360 + 24 * splitIdx))
              (24 * (BTREE_CAPACITY - splitIdx)) ∗
            ptsToUninit (leafPtr + BitVec.ofNat 64 (32 * splitIdx))
              (32 * (BTREE_CAPACITY - splitIdx))) := by
    rw [hMedKAddr8, hMedKAddr0, hMedVAddr, ← hMedKSplit, ← hMedVSplit]
    have hKU : (ptsTo ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx)) .full (keysBs[splitIdx]'(by omega)) ∗
                ptsTo ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * (splitIdx + 1))) .full
                  (keysBs.drop (splitIdx + 1)).flatten) ⊢
        |==> ptsToUninit (leafPtr + BitVec.ofNat 64 (360 + 24 * splitIdx))
               (24 * (BTREE_CAPACITY - splitIdx)) := by
      have h1 := ptsTo_uninit_of_full ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx))
        (keysBs[splitIdx]'(by omega))
      rw [hMedKLen] at h1
      have h2 := ptsTo_uninit_of_full ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * (splitIdx + 1)))
        (keysBs.drop (splitIdx + 1)).flatten
      rw [hRKLen] at h2
      refine Entails.trans (sepConj_mono h1 h2) (Entails.trans (bupd_sepConj _ _) (bupd_mono (Entails.of_eq ?_)))
      have hsp := ptsToUninit_split (leafPtr + BitVec.ofNat 64 (360 + 24 * splitIdx))
        24 (24 * (10 - splitIdx)) (by omega)
      rw [show 24 + 24 * (10 - splitIdx) = 24 * (BTREE_CAPACITY - splitIdx) by omega,
          BitVec.add_assoc, ← BitVec.ofNat_add,
          show 360 + 24 * splitIdx + 24 = 360 + 24 * (splitIdx + 1) by omega] at hsp
      rw [BitVec.add_assoc leafPtr 0x168#64, BitVec.add_assoc leafPtr 0x168#64,
          ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact hsp.symm
    have hVU : (ptsTo (leafPtr + BitVec.ofNat 64 (32 * splitIdx)) .full (valsBs[splitIdx]'(by omega)) ∗
                ptsTo (leafPtr + BitVec.ofNat 64 (32 * (splitIdx + 1))) .full
                  (valsBs.drop (splitIdx + 1)).flatten) ⊢
        |==> ptsToUninit (leafPtr + BitVec.ofNat 64 (32 * splitIdx))
               (32 * (BTREE_CAPACITY - splitIdx)) := by
      have h1 := ptsTo_uninit_of_full (leafPtr + BitVec.ofNat 64 (32 * splitIdx))
        (valsBs[splitIdx]'(by omega))
      rw [hMedVLen] at h1
      have h2 := ptsTo_uninit_of_full (leafPtr + BitVec.ofNat 64 (32 * (splitIdx + 1)))
        (valsBs.drop (splitIdx + 1)).flatten
      rw [hRVLen] at h2
      refine Entails.trans (sepConj_mono h1 h2) (Entails.trans (bupd_sepConj _ _) (bupd_mono (Entails.of_eq ?_)))
      have hsp := ptsToUninit_split (leafPtr + BitVec.ofNat 64 (32 * splitIdx))
        32 (32 * (10 - splitIdx)) (by omega)
      rw [show 32 + 32 * (10 - splitIdx) = 32 * (BTREE_CAPACITY - splitIdx) by omega,
          BitVec.add_assoc, ← BitVec.ofNat_add,
          show 32 * splitIdx + 32 = 32 * (splitIdx + 1) by omega] at hsp
      exact hsp.symm
    exact Entails.trans (by sep_perm : _ ⊢
      (ptsTo ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx)) .full (keysBs[splitIdx]'(by omega)) ∗
       ptsTo ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * (splitIdx + 1))) .full
         (keysBs.drop (splitIdx + 1)).flatten) ∗
      (ptsTo (leafPtr + BitVec.ofNat 64 (32 * splitIdx)) .full (valsBs[splitIdx]'(by omega)) ∗
       ptsTo (leafPtr + BitVec.ofNat 64 (32 * (splitIdx + 1))) .full
         (valsBs.drop (splitIdx + 1)).flatten))
      (Entails.trans (sepConj_mono hKU hVU) (bupd_sepConj _ _))
  rw [hMedKSplit, hMedVSplit, ← hMedVAddr, ← hMedKAddr8, ← hMedKAddr0,
      ← hX29m20, ← hX29m30, ← hX29m40]
  cases goRight with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hInsBounds ⊢
    -- Step past `strh splitIdx`, `ldr`, `ldp medVal`, `ldrh tgtLen`, `ldr medKey[8..24]`, `ldr medKey[0..8]`
    -- right to `Op.store MemW.w128 0 23` (`stur medVal16, [x29 - 0x20]`)
    prog_steps 15
    refine Entails.trans (by sep_perm : _ ⊢
      ((ptsToU64 (leafPtr + BitVec.ofNat 64 splitIdx * 24#64 + 0x168#64) .full
          (AsmCore.word64OfBytesLE (keysBs[splitIdx]'(by omega)) 0) ∗
        ptsToU128 (leafPtr + BitVec.ofNat 64 splitIdx * 24#64 + 0x170#64) .full
          (AsmCore.word128OfBytesLE (keysBs[splitIdx]'(by omega)) 8)) ∗
       ptsTo ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * (splitIdx + 1))) .full
          (keysBs.drop (splitIdx + 1)).flatten ∗
       (ptsToU128 (leafPtr + (BitVec.ofNat 64 splitIdx <<< 5)) .full
          (AsmCore.word128OfBytesLE (valsBs[splitIdx]'(by omega)) 0) ∗
        ptsToU128 ((leafPtr + (BitVec.ofNat 64 splitIdx <<< 5)) + 16#64) .full
          (AsmCore.word128OfBytesLE (valsBs[splitIdx]'(by omega)) 16)) ∗
       ptsTo (leafPtr + BitVec.ofNat 64 (32 * (splitIdx + 1))) .full
          (valsBs.drop (splitIdx + 1)).flatten) ∗ _) ?_
    refine Entails.trans (sepConj_mono hLeafTailToUninit (bupd_intro _)) ?_
    refine Entails.trans (bupd_sepConj _ _) (Entails.trans (bupd_mono ?_)
      (vac24_wpOps_store_bupd allocOps plCanon cfg ab _ _ _ _ _ _))
    prog_steps_block
    have hC0 : (BitVec.truncate 32 (0#64 : BitVec 64) != 0#32) = false := by decide
    simp only [hC0, Bool.false_eq_true, ↓reduceIte, hSplit16, vac24_bv16_zext64 splitIdx (by omega),
      vac24_mul24_ofNat insIdx (by omega), vac24_shl5_mul32 insIdx (by omega),
      ptsTo_encodeLE_w64_v, hX29m40, hD0Add16, hX29m20, hRKLen, hRVLen]
    have hLTakeKLen : (keysBs.take splitIdx).length = splitIdx := by simp [hkListLen]; omega
    have hLTakeVLen : (valsBs.take splitIdx).length = splitIdx := by simp [hvListLen]; omega
    have hBr := vac24_leaf_split_branch_b19_20_wp allocOps cfg ab post valPtr entryPtr leafPtr rightPtr leafPtr
      keyBs valBs (keysBs[splitIdx]'(by omega)) (valsBs[splitIdx]'(by omega))
      (keysBs.take splitIdx) (valsBs.take splitIdx) insIdx
      (ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 insIdx) ∗
       ptsToU64 (ab 0 + 0x18#64) .full sretPtr ∗ ptsToUninit (ab 0 + 0x28#64) 16 ∗
       ptsToU64 (ab 0 + 0x38#64) .full 0#64 ∗ ptsToUninit (ab 0 + 0x40#64) 48 ∗
       ptsToUninit (ab 0 + 0x90#64) 16 ∗ ptsToUninit (ab 0 + 0x100#64) 16 ∗
       allocOps.block rightPtr 632 ∗ ptsToU64 (rightPtr + 0x160#64) .full 0#64 ∗
       ptsToUninit (rightPtr + 0x270#64) 2 ∗
       ptsToU16 (rightPtr + 0x272#64) .full (BitVec.ofNat 16 (10 - splitIdx)) ∗
       ptsToUninit (rightPtr + 0x274#64) 4 ∗
       ptsTo (rightPtr + 0x168#64) .full (keysBs.drop (splitIdx + 1)).flatten ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (360 + 24 * (10 - splitIdx)))
         (24 * (BTREE_CAPACITY - (10 - splitIdx))) ∗
       ptsTo rightPtr .full (valsBs.drop (splitIdx + 1)).flatten ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * (10 - splitIdx)))
         (32 * (BTREE_CAPACITY - (10 - splitIdx))) ∗
       allocOps.pool b1 ∗ F)
      hlWrap hkLen hvLen
      (fun a ha => hkAll a (List.mem_of_mem_take ha))
      (fun a ha => hvAll a (List.mem_of_mem_take ha))
      (by omega) (by omega) (by omega) hNoNiche
      (by
        refine Entails.trans ?_ (hCont rightPtr b1 hvalid hstep)
        have hLNewLen : (listInsertAt (keysBs.take splitIdx) insIdx keyBs).length = (keysBs.take splitIdx).length + 1 :=
          listInsertAt_length _ _ _ (by omega)
        have hRLenEq : (keysBs.drop (splitIdx + 1)).length = 10 - splitIdx := by simp [hkListLen]
        simp only [splitInsertEntries, Bool.false_eq_true, ↓reduceIte, vac24B22Alloca]
        rw [hLNewLen, hRLenEq, ← hUninit40Join, ← hUninitD0Join]
        sep_perm)
    rw [hLTakeKLen] at hBr
    refine Entails.trans ?_ hBr
    sep_perm
  | true =>
    simp only [↓reduceIte] at hInsBounds ⊢
    prog_steps 15
    refine Entails.trans (by sep_perm : _ ⊢
      ((ptsToU64 (leafPtr + BitVec.ofNat 64 splitIdx * 24#64 + 0x168#64) .full
          (AsmCore.word64OfBytesLE (keysBs[splitIdx]'(by omega)) 0) ∗
        ptsToU128 (leafPtr + BitVec.ofNat 64 splitIdx * 24#64 + 0x170#64) .full
          (AsmCore.word128OfBytesLE (keysBs[splitIdx]'(by omega)) 8)) ∗
       ptsTo ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * (splitIdx + 1))) .full
          (keysBs.drop (splitIdx + 1)).flatten ∗
       (ptsToU128 (leafPtr + (BitVec.ofNat 64 splitIdx <<< 5)) .full
          (AsmCore.word128OfBytesLE (valsBs[splitIdx]'(by omega)) 0) ∗
        ptsToU128 ((leafPtr + (BitVec.ofNat 64 splitIdx <<< 5)) + 16#64) .full
          (AsmCore.word128OfBytesLE (valsBs[splitIdx]'(by omega)) 16)) ∗
       ptsTo (leafPtr + BitVec.ofNat 64 (32 * (splitIdx + 1))) .full
          (valsBs.drop (splitIdx + 1)).flatten) ∗ _) ?_
    refine Entails.trans (sepConj_mono hLeafTailToUninit (bupd_intro _)) ?_
    refine Entails.trans (bupd_sepConj _ _) (Entails.trans (bupd_mono ?_)
      (vac24_wpOps_store_bupd allocOps plCanon cfg ab _ _ _ _ _ _))
    prog_steps_block
    have hC1 : (BitVec.truncate 32 (1#64 : BitVec 64) != 0#32) = true := by decide
    simp only [hC1, ↓reduceIte, hSplit16, vac24_bv16_zext64 (10 - splitIdx) (by omega),
      vac24_mul24_ofNat insIdx (by omega), vac24_shl5_mul32 insIdx (by omega),
      ptsTo_encodeLE_w64_v, hX29m40, hD0Add16, hX29m20, hRKLen, hRVLen]
    have hRDropKLen : (keysBs.drop (splitIdx + 1)).length = 10 - splitIdx := by simp [hkListLen]
    have hRDropVLen : (valsBs.drop (splitIdx + 1)).length = 10 - splitIdx := by simp [hvListLen]
    have hBr := vac24_leaf_split_branch_b19_20_wp allocOps cfg ab post valPtr entryPtr leafPtr rightPtr rightPtr
      keyBs valBs (keysBs[splitIdx]'(by omega)) (valsBs[splitIdx]'(by omega))
      (keysBs.drop (splitIdx + 1)) (valsBs.drop (splitIdx + 1)) insIdx
      (ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 insIdx) ∗
       ptsToU64 (ab 0 + 0x18#64) .full sretPtr ∗ ptsToUninit (ab 0 + 0x28#64) 16 ∗
       ptsToU64 (ab 0 + 0x38#64) .full 0#64 ∗ ptsToUninit (ab 0 + 0x40#64) 48 ∗
       ptsToUninit (ab 0 + 0x90#64) 16 ∗ ptsToUninit (ab 0 + 0x100#64) 16 ∗
       allocOps.block rightPtr 632 ∗ ptsToU64 (rightPtr + 0x160#64) .full 0#64 ∗
       ptsToUninit (rightPtr + 0x270#64) 2 ∗ ptsToUninit (rightPtr + 0x274#64) 4 ∗
       ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 splitIdx) ∗
       ptsTo (leafPtr + 0x168#64) .full (keysBs.take splitIdx).flatten ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (360 + 24 * splitIdx))
         (24 * (BTREE_CAPACITY - splitIdx)) ∗
       ptsTo leafPtr .full (valsBs.take splitIdx).flatten ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (32 * splitIdx))
         (32 * (BTREE_CAPACITY - splitIdx)) ∗
       allocOps.pool b1 ∗ F)
      hrWrap hkLen hvLen
      (fun a ha => hkAll a (List.mem_of_mem_drop ha))
      (fun a ha => hvAll a (List.mem_of_mem_drop ha))
      (by omega) (by omega) (by omega) hNoNiche
      (by
        refine Entails.trans ?_ (hCont rightPtr b1 hvalid hstep)
        have hRNewLen : (listInsertAt (keysBs.drop (splitIdx + 1)) insIdx keyBs).length =
            (keysBs.drop (splitIdx + 1)).length + 1 :=
          listInsertAt_length _ _ _ (by omega)
        have hLLenEq : (keysBs.take splitIdx).length = splitIdx := by simp [hkListLen]; omega
        simp only [splitInsertEntries, ↓reduceIte, vac24B22Alloca]
        rw [hRNewLen, hLLenEq, ← hUninit40Join, ← hUninitD0Join]
        sep_perm)
    rw [hRDropKLen] at hBr
    refine Entails.trans ?_ hBr
    sep_perm

/-- Insert one `(bs, x)` element into `HeapElemsOwn` at position `idx`. -/
public theorem heapElemsOwn_listInsertAt {α : Type}
    (elemHeap : List (BitVec 8) → α → SepProp)
    {bss : List (List (BitVec 8))} {xs : List α}
    (hlen : bss.length = xs.length) (idx : Nat) (bs : List (BitVec 8)) (x : α) :
    (elemHeap bs x ∗ HeapElemsOwn elemHeap bss xs) ⊢
      HeapElemsOwn elemHeap (listInsertAt bss idx bs) (listInsertAt xs idx x) := by
  unfold listInsertAt
  rw [HeapElemsOwn_split_at elemHeap hlen idx,
      HeapElemsOwn_append elemHeap (bss.take idx) (bs :: bss.drop idx)
        (xs.take idx) (x :: xs.drop idx) (by simp [hlen]),
      HeapElemsOwn_cons]
  sep_perm

/-- Full-leaf split from entry `b0` (`leafEntries.length = 11`) down to ascend entry `b22`.
    Owns `leafPtr`'s full `BTreeNodeOwnKV` on entry; hands off to `b22` with:
    - `BTreeParentHdrAt` of `leafPtr` and `rightPtr` exposed for the ascend loop,
    - `relocRep 32 valHeap (outNodePtr + 32 * insIdx) v` (the initial inserted value), and
    - a ramified wand rebuilding both `BTreeNodeBodyKV`s for any replacement value `v'`. -/
public theorem vac24_full_leaf_split_entry_wp {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (entryPtr valPtr sretPtr mapPtr leafPtr parPtr : BitVec 64)
    (pIdx? : Option Nat) (keyBs valBs : List (BitVec 8))
    (leafEntries : List (K × V)) (idx : Nat) (k : K) (v : V) (b0 : B) (F : SepProp)
    (hNoNicheKey : ∀ bs a, keyHeap bs a ⊢ ⌜rawKeyNoNiche bs⌝)
    (hLeafNe : leafPtr ≠ 0#64)
    (hkLen : keyBs.length = 24) (hvLen : valBs.length = 32)
    (hFull : leafEntries.length = BTREE_CAPACITY)
    (hIdxLe : idx ≤ leafEntries.length)
    (hCanAlloc : allocOps.canAlloc b0 632)
    (hCont :
      let p := btreeSplitParams11 idx
      let goRight := p.1
      let splitIdx := p.2.1
      let insIdx := p.2.2
      have hSplitLt : splitIdx < leafEntries.length := by
        simp only [splitIdx, p, btreeSplitParams11, BTREE_CAPACITY, BTREE_B] at hFull ⊢
        split
        · dsimp; omega
        · split
          · dsimp; omega
          · split <;> (dsimp; omega)
      let medKV := leafEntries[splitIdx]'hSplitLt
      ∀ (rightPtr : BitVec 64) (b1 : B) (medKeyBs medValBs : List (BitVec 8)),
        allocOps.validAlloc rightPtr 632 →
        allocOps.allocStep b0 632 b1 →
        medKeyBs.length = 24 →
        medValBs.length = 32 →
        rawKeyNoNiche medKeyBs →
        let outNodePtr := if goRight then rightPtr else leafPtr
        (vac24B22Alloca ab 0 insIdx outNodePtr sretPtr entryPtr medKeyBs medValBs ∗
         RustBTreeVacantEntryAt entryPtr keyBs mapPtr leafPtr 0 idx ∗
         ptsTo valPtr .full valBs ∗
         keyHeap medKeyBs medKV.1 ∗
         valHeap medValBs medKV.2 ∗
         BTreeParentHdrAt btreeLayout24x32 leafPtr parPtr pIdx? ∗
         BTreeParentHdrAt btreeLayout24x32 rightPtr 0#64 none ∗
         relocRep 32 valHeap (outNodePtr + BitVec.ofNat 64 (insIdx * 32)) v ∗
         (∀ₛ v' : V,
           relocRep 32 valHeap (outNodePtr + BitVec.ofNat 64 (insIdx * 32)) v' -∗
             (BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap leafPtr
                (.leaf (splitInsertEntries goRight splitIdx insIdx leafEntries (k, v')).1) ∗
              BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightPtr
                (.leaf (splitInsertEntries goRight splitIdx insIdx leafEntries (k, v')).2))) ∗
         allocOps.pool b1 ∗ F) ⊢
          (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 22
            [.int .w64 (AsmCore.word64OfBytesLE medKeyBs 0), .int .w64 leafPtr,
             .int .w64 (ab 0 + 0x110#64), .int .w64 rightPtr]) :
    (ptsToUninit (ab 0) 272 ∗
     RustBTreeVacantEntryAt entryPtr keyBs mapPtr leafPtr 0 idx ∗
     keyHeap keyBs k ∗
     ptsTo valPtr .full valBs ∗
     valHeap valBs v ∗
     BTreeNodeOwnKV allocOps.block btreeLayout24x32 keyHeap valHeap leafPtr parPtr pIdx? (.leaf leafEntries) ∗
     allocOps.pool b0 ∗ F) ⊢
      (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 0
        [.int .w64 entryPtr, .int .w64 valPtr, .int .w64 sretPtr] := by
  have hCap11 : BTREE_CAPACITY = 11 := by simp [BTREE_CAPACITY, BTREE_B]
  have hLeafLen11 : leafEntries.length = 11 := by omega
  have hAbSplit : ptsToUninit (ab 0) 272 =
      (ptsToUninit (ab 0) 56 ∗ ptsToUninit (ab 0 + 0x38#64) 8 ∗ ptsToUninit (ab 0 + 0x40#64) 208) := by
    have h1 := ptsToUninit_split (ab 0) 64 208 (by decide)
    have h2 := ptsToUninit_split (ab 0) 56 8 (by decide)
    rw [h1, h2]; apply Entails.antisymm <;> sep_perm
  -- Unpack `BTreeNodeOwnKV` into `BTreeParentHdrAt` + `BTreeNodeBodyKV`
  rw [btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_leaf_raw]
  refine Entails.trans (by sep_perm : _ ⊢
    (∃ₛ valsBs keysBs : List (List (BitVec 8)),
      ⌜leafPtr ≠ 0#64 ∧ leafPtr.toNat % btreeLayout24x32.nodeAlign = 0 ∧
        leafPtr.toNat + btreeLayout24x32.leafBytes ≤ 2 ^ 64 ∧
        leafEntries.length ≤ BTREE_CAPACITY ∧
        keysBs.length = leafEntries.length ∧ AllLen btreeLayout24x32.keySize keysBs ∧
        valsBs.length = leafEntries.length ∧ AllLen btreeLayout24x32.valSize valsBs⌝ ∗
      allocOps.block leafPtr btreeLayout24x32.leafBytes ∗
      ptsTo (leafPtr + BitVec.ofNat 64 btreeLayout24x32.keysOff) .full keysBs.flatten ∗
      ptsToUninit (leafPtr + BitVec.ofNat 64 (btreeLayout24x32.keysOff + btreeLayout24x32.keySize * leafEntries.length))
        (btreeLayout24x32.keySize * (BTREE_CAPACITY - leafEntries.length)) ∗
      ptsTo (leafPtr + BitVec.ofNat 64 btreeLayout24x32.valsOff) .full valsBs.flatten ∗
      ptsToUninit (leafPtr + BitVec.ofNat 64 (btreeLayout24x32.valsOff + btreeLayout24x32.valSize * leafEntries.length))
        (btreeLayout24x32.valSize * (BTREE_CAPACITY - leafEntries.length)) ∗
      ptsToU16 (btreeLayout24x32.lenPtr leafPtr) .full (BitVec.ofNat 16 leafEntries.length) ∗
      btreeLayout24x32.leafPadOwn leafPtr ∗
      HeapElemsOwn keyHeap keysBs (leafEntries.map Prod.fst) ∗
      HeapElemsOwn valHeap valsBs (leafEntries.map Prod.snd)) ∗ _) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun valsBs => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun keysBs => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜leafPtr ≠ 0#64 ∧ leafPtr.toNat % btreeLayout24x32.nodeAlign = 0 ∧
      leafPtr.toNat + btreeLayout24x32.leafBytes ≤ 2 ^ 64 ∧
      leafEntries.length ≤ BTREE_CAPACITY ∧
      keysBs.length = leafEntries.length ∧ AllLen btreeLayout24x32.keySize keysBs ∧
      valsBs.length = leafEntries.length ∧ AllLen btreeLayout24x32.valSize valsBs⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨_, hlAl, hlWrap0, _, hkLenEq, hkAll0, hvLenEq, hvAll0⟩ => ?_
  have hlWrap : leafPtr.toNat + 632 ≤ 2 ^ 64 := by simpa [btreeLayout24x32] using hlWrap0
  have hvAll : AllLen 32 valsBs := by simpa [btreeLayout24x32] using hvAll0
  have hkAll : AllLen 24 keysBs := by simpa [btreeLayout24x32] using hkAll0
  have hkListLen : keysBs.length = 11 := by omega
  have hvListLen : valsBs.length = 11 := by omega
  have hLeafRawEq :
      (allocOps.block leafPtr btreeLayout24x32.leafBytes ∗
       ptsTo (leafPtr + BitVec.ofNat 64 btreeLayout24x32.keysOff) .full keysBs.flatten ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (btreeLayout24x32.keysOff + btreeLayout24x32.keySize * leafEntries.length))
         (btreeLayout24x32.keySize * (BTREE_CAPACITY - leafEntries.length)) ∗
       ptsTo (leafPtr + BitVec.ofNat 64 btreeLayout24x32.valsOff) .full valsBs.flatten ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (btreeLayout24x32.valsOff + btreeLayout24x32.valSize * leafEntries.length))
         (btreeLayout24x32.valSize * (BTREE_CAPACITY - leafEntries.length)) ∗
       ptsToU16 (btreeLayout24x32.lenPtr leafPtr) .full (BitVec.ofNat 16 leafEntries.length) ∗
       btreeLayout24x32.leafPadOwn leafPtr) =
      (allocOps.block leafPtr 632 ∗
       ptsTo (leafPtr + 0x168#64) .full keysBs.flatten ∗
       ptsTo leafPtr .full valsBs.flatten ∗
       ptsToU16 (leafPtr + 0x272#64) .full 11#16 ∗
       ptsToUninit (leafPtr + 0x274#64) 4) := by
    rw [btreeLayout24x32_lenPtr, btreeLayout24x32_leafPadOwn, hLeafLen11]
    simp only [btreeLayout24x32, hCap11, Nat.sub_self, Nat.mul_zero, ptsToUninit_zero,
      BitVec.add_zero, emp_sepConj]
  refine Entails.trans (by sep_perm : _ ⊢
    (allocOps.block leafPtr btreeLayout24x32.leafBytes ∗
     ptsTo (leafPtr + BitVec.ofNat 64 btreeLayout24x32.keysOff) .full keysBs.flatten ∗
     ptsToUninit (leafPtr + BitVec.ofNat 64 (btreeLayout24x32.keysOff + btreeLayout24x32.keySize * leafEntries.length))
       (btreeLayout24x32.keySize * (BTREE_CAPACITY - leafEntries.length)) ∗
     ptsTo (leafPtr + BitVec.ofNat 64 btreeLayout24x32.valsOff) .full valsBs.flatten ∗
     ptsToUninit (leafPtr + BitVec.ofNat 64 (btreeLayout24x32.valsOff + btreeLayout24x32.valSize * leafEntries.length))
       (btreeLayout24x32.valSize * (BTREE_CAPACITY - leafEntries.length)) ∗
     ptsToU16 (btreeLayout24x32.lenPtr leafPtr) .full (BitVec.ofNat 16 leafEntries.length) ∗
     btreeLayout24x32.leafPadOwn leafPtr) ∗ _) ?_
  rw [hLeafRawEq]
  -- Extract `rawKeyNoNiche keysBs[splitIdx]` non-destructively via `AtomSep.assert_pure_left`
  let p := btreeSplitParams11 idx
  let goRight := p.1
  let splitIdx := p.2.1
  let insIdx := p.2.2
  have hSplitRange : splitIdx = 4 ∨ splitIdx = 5 ∨ splitIdx = 6 := by
    simp only [splitIdx, p, btreeSplitParams11]
    split
    · dsimp; omega
    · split
      · dsimp; omega
      · split <;> (dsimp; omega)
  have hSplitLt : splitIdx < leafEntries.length := by omega
  have hInsBounds : if goRight then insIdx ≤ 10 - splitIdx else insIdx ≤ splitIdx := by
    simp only [goRight, splitIdx, insIdx, p, btreeSplitParams11]
    split
    · simp; omega
    · split
      · simp
      · split
        · simp
        · simp; omega
  have hKHeapSplit := HeapElemsOwn_split_slot keyHeap (bss := keysBs)
    (xs := leafEntries.map Prod.fst) (by simp [hkLenEq]) (i := splitIdx) (by simp [hSplitLt])
  have hVHeapSplit := HeapElemsOwn_split_slot valHeap (bss := valsBs)
    (xs := leafEntries.map Prod.snd) (by simp [hvLenEq]) (i := splitIdx) (by simp [hSplitLt])
  rw [hKHeapSplit, hVHeapSplit]
  refine Entails.trans (by sep_perm : _ ⊢
    keyHeap (keysBs[splitIdx]'(by omega)) ((leafEntries.map Prod.fst)[splitIdx]'(by simp [hSplitLt])) ∗ _) ?_
  refine Entails.trans (sepConj_mono (AtomSep.assert_pure_left (hNoNicheKey _ _)) Entails.rfl) ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hNoNiche => ?_
  -- Unpack `RustBTreeVacantEntryAt` and step `b0 -> b1 -> b7`
  unfold RustBTreeVacantEntryAt
  refine Entails.trans (by sep_perm : _ ⊢ ⌜keyBs.length = 24⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun _ => ?_
  rw [hAbSplit]
  prog_steps_block
  prog_branch
  prog_steps_block
  simp only [ptsTo_encodeLE_w64_v]
  -- Dispatch `b7..b15 -> b16` then `b16..b21 -> b22`
  refine vac24_leaf_split_params_b7_wp allocOps cfg ab post valPtr sretPtr entryPtr leafPtr idx _
    (by omega) ?_
  dsimp only
  change _ ⊢ (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 16
    [.int .w64 valPtr, .int .w64 sretPtr, .int .w64 entryPtr, .int .w64 leafPtr,
     .int .w64 (ab 0 + 0x110#64), .int .w64 (if goRight then 1#64 else 0#64),
     .int .w64 (BitVec.ofNat 64 insIdx), .int .w64 (BitVec.ofNat 64 splitIdx)]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToUninit (ab 0) 56 ∗
    ptsToU64 (ab 0 + 0x38#64) .full 0#64 ∗
    ptsToUninit (ab 0 + 0x40#64) 208 ∗
    ptsTo entryPtr .full keyBs ∗
    ptsTo valPtr .full valBs ∗
    ptsTo (leafPtr + 0x168#64) .full keysBs.flatten ∗
    ptsTo leafPtr .full valsBs.flatten ∗
    ptsToU16 (leafPtr + 0x272#64) .full 11#16 ∗
    allocOps.pool b0 ∗ _) ?_
  refine vac24_leaf_split_core_b16_wp allocOps cfg ab post valPtr sretPtr entryPtr leafPtr
    goRight splitIdx insIdx keyBs valBs keysBs valsBs b0 _
    hlWrap hkLen hvLen hkAll hvAll hkListLen hvListLen hSplitRange hInsBounds hNoNiche hCanAlloc
    fun rightPtr b1 hvalid hstep => ?_
  dsimp only
  have ⟨hrNe, hrAl, _, hrWrap⟩ := allocOps.validAlloc_basic rightPtr 632 hvalid
  have hMedKLen : (keysBs[splitIdx]'(by omega)).length = 24 := hkAll _ (List.getElem_mem (by omega))
  have hMedVLen : (valsBs[splitIdx]'(by omega)).length = 32 := hvAll _ (List.getElem_mem (by omega))
  -- Pack `BTreeNodeBodyKV` for `leafPtr` and `rightPtr` and focus the inserted value slot
  let lKeys := (splitInsertEntries goRight splitIdx insIdx keysBs keyBs).1
  let rKeys := (splitInsertEntries goRight splitIdx insIdx keysBs keyBs).2
  let lVals := (splitInsertEntries goRight splitIdx insIdx valsBs valBs).1
  let rVals := (splitInsertEntries goRight splitIdx insIdx valsBs valBs).2
  let lEs := (splitInsertEntries goRight splitIdx insIdx leafEntries (k, v)).1
  let rEs := (splitInsertEntries goRight splitIdx insIdx leafEntries (k, v)).2
  have hKAllLR := allLen_splitInsertEntries (goRight := goRight) (splitIdx := splitIdx) (insIdx := insIdx)
    hkAll hkLen
  have hVAllLR := allLen_splitInsertEntries (goRight := goRight) (splitIdx := splitIdx) (insIdx := insIdx)
    hvAll hvLen
  have hKLenLR := splitInsertEntries_lengths (goRight := goRight) (splitIdx := splitIdx) (insIdx := insIdx)
    keysBs keyBs (by omega)
    (by cases hGo : goRight <;> (simp [hGo] at hInsBounds ⊢; (try rw [hkListLen]); omega))
  have hVLenLR := splitInsertEntries_lengths (goRight := goRight) (splitIdx := splitIdx) (insIdx := insIdx)
    valsBs valBs (by omega)
    (by cases hGo : goRight <;> (simp [hGo] at hInsBounds ⊢; (try rw [hvListLen]); omega))
  have hELenLR := splitInsertEntries_lengths (goRight := goRight) (splitIdx := splitIdx) (insIdx := insIdx)
    leafEntries (k, v) (by omega)
    (by cases hGo : goRight <;> (simp [hGo] at hInsBounds ⊢; (try rw [hLeafLen11]); omega))
  have hLeftBodyPack :
      (allocOps.block leafPtr 632 ∗
       ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 lKeys.length) ∗
       ptsToUninit (leafPtr + 0x274#64) 4 ∗
       ptsTo (leafPtr + 0x168#64) .full lKeys.flatten ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (360 + 24 * lKeys.length))
         (24 * (BTREE_CAPACITY - lKeys.length)) ∗
       ptsTo leafPtr .full lVals.flatten ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (32 * lKeys.length))
         (32 * (BTREE_CAPACITY - lKeys.length)) ∗
       HeapElemsOwn keyHeap lKeys (lEs.map Prod.fst) ∗
       HeapElemsOwn valHeap lVals (lEs.map Prod.snd)) ⊢
      BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap leafPtr (.leaf lEs) := by
    rw [btreeNodeBodyKV_leaf_raw]
    refine Entails.trans ?_ (sepExists_intro _ lVals)
    refine Entails.trans ?_ (sepExists_intro _ lKeys)
    have hLKEq : lKeys.length = lEs.length := by
      change (splitInsertEntries goRight splitIdx insIdx keysBs keyBs).1.length =
        (splitInsertEntries goRight splitIdx insIdx leafEntries (k, v)).1.length
      rw [hKLenLR.1, hELenLR.1]
    have hLVEq : lVals.length = lEs.length := by
      change (splitInsertEntries goRight splitIdx insIdx valsBs valBs).1.length =
        (splitInsertEntries goRight splitIdx insIdx leafEntries (k, v)).1.length
      rw [hVLenLR.1, hELenLR.1]
    have hLLeCap : lEs.length ≤ BTREE_CAPACITY := by
      change (splitInsertEntries goRight splitIdx insIdx leafEntries (k, v)).1.length ≤ BTREE_CAPACITY
      rw [hELenLR.1]; cases goRight <;> simp <;> omega
    refine pure_sepConj_intro_left ⟨hLeafNe, hlAl, hlWrap0, hLLeCap,
      hLKEq, by simpa [btreeLayout24x32] using hKAllLR.1,
      hLVEq, by simpa [btreeLayout24x32] using hVAllLR.1⟩ ?_
    rw [btreeLayout24x32_lenPtr, btreeLayout24x32_leafPadOwn, hLKEq]
    simp only [btreeLayout24x32, BitVec.add_zero, Nat.zero_add]
    sep_perm
  have hRightBodyPack :
      (allocOps.block rightPtr 632 ∗
       ptsToU16 (rightPtr + 0x272#64) .full (BitVec.ofNat 16 rKeys.length) ∗
       ptsToUninit (rightPtr + 0x274#64) 4 ∗
       ptsTo (rightPtr + 0x168#64) .full rKeys.flatten ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (360 + 24 * rKeys.length))
         (24 * (BTREE_CAPACITY - rKeys.length)) ∗
       ptsTo rightPtr .full rVals.flatten ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * rKeys.length))
         (32 * (BTREE_CAPACITY - rKeys.length)) ∗
       HeapElemsOwn keyHeap rKeys (rEs.map Prod.fst) ∗
       HeapElemsOwn valHeap rVals (rEs.map Prod.snd)) ⊢
      BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightPtr (.leaf rEs) := by
    rw [btreeNodeBodyKV_leaf_raw]
    refine Entails.trans ?_ (sepExists_intro _ rVals)
    refine Entails.trans ?_ (sepExists_intro _ rKeys)
    have hRKEq : rKeys.length = rEs.length := by
      change (splitInsertEntries goRight splitIdx insIdx keysBs keyBs).2.length =
        (splitInsertEntries goRight splitIdx insIdx leafEntries (k, v)).2.length
      rw [hKLenLR.2, hELenLR.2, hkListLen, hLeafLen11]
    have hRVEq : rVals.length = rEs.length := by
      change (splitInsertEntries goRight splitIdx insIdx valsBs valBs).2.length =
        (splitInsertEntries goRight splitIdx insIdx leafEntries (k, v)).2.length
      rw [hVLenLR.2, hELenLR.2, hvListLen, hLeafLen11]
    have hRLeCap : rEs.length ≤ BTREE_CAPACITY := by
      change (splitInsertEntries goRight splitIdx insIdx leafEntries (k, v)).2.length ≤ BTREE_CAPACITY
      rw [hELenLR.2]; cases goRight <;> simp [hLeafLen11] <;> omega
    refine pure_sepConj_intro_left ⟨hrNe, hrAl, by simpa [btreeLayout24x32] using hrWrap, hRLeCap,
      hRKEq, by simpa [btreeLayout24x32] using hKAllLR.2,
      hRVEq, by simpa [btreeLayout24x32] using hVAllLR.2⟩ ?_
    rw [btreeLayout24x32_lenPtr, btreeLayout24x32_leafPadOwn, hRKEq]
    simp only [btreeLayout24x32, BitVec.add_zero, Nat.zero_add]
    sep_perm
  have hRightHdrPack :
      (ptsToU64 (rightPtr + 0x160#64) .full 0#64 ∗ ptsToUninit (rightPtr + 0x270#64) 2) ⊢
      BTreeParentHdrAt btreeLayout24x32 rightPtr 0#64 none := by
    unfold BTreeParentHdrAt
    simp only [btreeLayout24x32]
    exact Entails.rfl
  have hEntryRepack :
      (ptsTo entryPtr .full keyBs ∗
       ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
       ptsToU64 (entryPtr + 0x20#64) .full leafPtr ∗
       ptsToU64 (entryPtr + 0x28#64) .full 0#64 ∗
       ptsToU64 (entryPtr + 0x30#64) .full (BitVec.ofNat 64 idx)) ⊢
      RustBTreeVacantEntryAt entryPtr keyBs mapPtr leafPtr 0 idx := by
    unfold RustBTreeVacantEntryAt
    exact pure_sepConj_intro_left hkLen Entails.rfl
  -- Combine `HeapElemsOwn` for left/right halves depending on `goRight`
  have hHeapSplitInsert :
      (keyHeap keyBs k ∗ valHeap valBs v ∗
       HeapElemsOwn keyHeap (keysBs.take splitIdx) ((leafEntries.map Prod.fst).take splitIdx) ∗
       HeapElemsOwn keyHeap (keysBs.drop (splitIdx + 1)) ((leafEntries.map Prod.fst).drop (splitIdx + 1)) ∗
       HeapElemsOwn valHeap (valsBs.take splitIdx) ((leafEntries.map Prod.snd).take splitIdx) ∗
       HeapElemsOwn valHeap (valsBs.drop (splitIdx + 1)) ((leafEntries.map Prod.snd).drop (splitIdx + 1))) ⊢
      (HeapElemsOwn keyHeap lKeys (lEs.map Prod.fst) ∗
       HeapElemsOwn valHeap lVals (lEs.map Prod.snd) ∗
       HeapElemsOwn keyHeap rKeys (rEs.map Prod.fst) ∗
       HeapElemsOwn valHeap rVals (rEs.map Prod.snd)) := by
    cases hGo : goRight with
    | false =>
      have hkIns := heapElemsOwn_listInsertAt keyHeap (bss := keysBs.take splitIdx)
        (xs := (leafEntries.map Prod.fst).take splitIdx) (by simp [hkLenEq]) insIdx keyBs k
      have hvIns := heapElemsOwn_listInsertAt valHeap (bss := valsBs.take splitIdx)
        (xs := (leafEntries.map Prod.snd).take splitIdx) (by simp [hvLenEq]) insIdx valBs v
      simp only [lKeys, rKeys, lVals, rVals, lEs, rEs, splitInsertEntries, hGo,
        Bool.false_eq_true, ↓reduceIte, listInsertAt_map_fst, listInsertAt_map_snd,
        List.map_take, List.map_drop]
      refine Entails.trans (by sep_perm : _ ⊢
        (keyHeap keyBs k ∗ HeapElemsOwn keyHeap (keysBs.take splitIdx) ((leafEntries.map Prod.fst).take splitIdx)) ∗
        (valHeap valBs v ∗ HeapElemsOwn valHeap (valsBs.take splitIdx) ((leafEntries.map Prod.snd).take splitIdx)) ∗
        HeapElemsOwn keyHeap (keysBs.drop (splitIdx + 1)) ((leafEntries.map Prod.fst).drop (splitIdx + 1)) ∗
        HeapElemsOwn valHeap (valsBs.drop (splitIdx + 1)) ((leafEntries.map Prod.snd).drop (splitIdx + 1))) ?_
      exact sepConj_mono hkIns (sepConj_mono hvIns (sepConj_mono Entails.rfl Entails.rfl))
    | true =>
      have hkIns := heapElemsOwn_listInsertAt keyHeap (bss := keysBs.drop (splitIdx + 1))
        (xs := (leafEntries.map Prod.fst).drop (splitIdx + 1)) (by simp [hkLenEq]) insIdx keyBs k
      have hvIns := heapElemsOwn_listInsertAt valHeap (bss := valsBs.drop (splitIdx + 1))
        (xs := (leafEntries.map Prod.snd).drop (splitIdx + 1)) (by simp [hvLenEq]) insIdx valBs v
      simp only [lKeys, rKeys, lVals, rVals, lEs, rEs, splitInsertEntries, hGo, ↓reduceIte,
        listInsertAt_map_fst, listInsertAt_map_snd, List.map_take, List.map_drop]
      refine Entails.trans (by sep_perm : _ ⊢
        HeapElemsOwn keyHeap (keysBs.take splitIdx) ((leafEntries.map Prod.fst).take splitIdx) ∗
        HeapElemsOwn valHeap (valsBs.take splitIdx) ((leafEntries.map Prod.snd).take splitIdx) ∗
        (keyHeap keyBs k ∗ HeapElemsOwn keyHeap (keysBs.drop (splitIdx + 1)) ((leafEntries.map Prod.fst).drop (splitIdx + 1))) ∗
        (valHeap valBs v ∗ HeapElemsOwn valHeap (valsBs.drop (splitIdx + 1)) ((leafEntries.map Prod.snd).drop (splitIdx + 1)))) ?_
      exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono hkIns hvIns))
  -- Focus the inserted value slot on `outNodePtr = if goRight then rightPtr else leafPtr`
  have hFocusBodies :
      (BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap leafPtr (.leaf lEs) ∗
       BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightPtr (.leaf rEs)) ⊢
      (relocRep 32 valHeap ((if goRight then rightPtr else leafPtr) + BitVec.ofNat 64 (insIdx * 32)) v ∗
       ∀ₛ v' : V,
         relocRep 32 valHeap ((if goRight then rightPtr else leafPtr) + BitVec.ofNat 64 (insIdx * 32)) v' -∗
           (BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap leafPtr
              (.leaf (splitInsertEntries goRight splitIdx insIdx leafEntries (k, v')).1) ∗
            BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightPtr
              (.leaf (splitInsertEntries goRight splitIdx insIdx leafEntries (k, v')).2))) := by
    cases hGo : goRight with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hInsLtL : insIdx < lEs.length := by
        simp only [lEs, splitInsertEntries, hGo, Bool.false_eq_true, ↓reduceIte]
        rw [listInsertAt_length _ _ _ (by simp [hLeafLen11]; simp [hGo] at hInsBounds; omega)]
        simp [hLeafLen11]; simp [hGo] at hInsBounds; omega
      have hGetL : lEs[insIdx]'hInsLtL = (k, v) := by
        simp only [lEs, splitInsertEntries, hGo, Bool.false_eq_true, ↓reduceIte]
        exact listInsertAt_getElem_eq (leafEntries.take splitIdx) (k, v)
          (by simp [hLeafLen11]; simp [hGo] at hInsBounds; omega)
      have hFoc := btreeNodeBodyKV_leaf_focus_val allocOps.block keyHeap valHeap leafPtr lEs insIdx k v hInsLtL hGetL
      refine Entails.trans (sepConj_mono hFoc Entails.rfl) ?_
      refine Entails.trans (by sep_perm : _ ⊢
        relocRep 32 valHeap (leafPtr + BitVec.ofNat 64 (insIdx * 32)) v ∗
        ((∀ₛ v' : V,
            relocRep 32 valHeap (leafPtr + BitVec.ofNat 64 (insIdx * 32)) v' -∗
              BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap leafPtr (.leaf (lEs.set insIdx (k, v')))) ∗
         BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightPtr (.leaf rEs))) ?_
      refine sepConj_mono Entails.rfl (sepForall_intro fun v' => sepImp_intro ?_)
      have hSetEq : lEs.set insIdx (k, v') =
          (splitInsertEntries false splitIdx insIdx leafEntries (k, v')).1 := by
        have hInsLeT : insIdx ≤ (leafEntries.take splitIdx).length := by
          simp [hLeafLen11]; simp [hGo] at hInsBounds; omega
        simp only [lEs, splitInsertEntries, hGo, Bool.false_eq_true, ↓reduceIte]
        apply List.ext_getElem
        · rw [List.length_set, listInsertAt_length _ _ _ hInsLeT, listInsertAt_length _ _ _ hInsLeT]
        · intro j hj1 hj2
          by_cases hje : j = insIdx
          · subst hje; rw [List.getElem_set_self, listInsertAt_getElem_eq _ _ hInsLeT]
          · rw [List.getElem_set_ne (by omega)]
            by_cases hlt : j < insIdx
            · rw [listInsertAt_getElem_lt _ _ hlt hInsLeT, listInsertAt_getElem_lt _ _ hlt hInsLeT]
            · have hjLe : j ≤ (leafEntries.take splitIdx).length := by
                rw [List.length_set, listInsertAt_length _ _ _ hInsLeT] at hj1; omega
              rw [listInsertAt_getElem_gt _ _ (by omega) hjLe, listInsertAt_getElem_gt _ _ (by omega) hjLe]
      rw [← hSetEq]
      simp only [rEs, splitInsertEntries, hGo, Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans (by sep_perm : _ ⊢
        ((∀ₛ v'' : V,
            relocRep 32 valHeap (leafPtr + BitVec.ofNat 64 (insIdx * 32)) v'' -∗
              BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap leafPtr (.leaf (lEs.set insIdx (k, v'')))) ∗
         relocRep 32 valHeap (leafPtr + BitVec.ofNat 64 (insIdx * 32)) v') ∗
        BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightPtr
          (.leaf (leafEntries.drop (splitIdx + 1)))) ?_
      exact sepConj_mono (Entails.trans (sepConj_mono (sepForall_elim _ v') Entails.rfl) (sepImp_mp _ _)) Entails.rfl
    | true =>
      simp only [↓reduceIte]
      have hInsLtR : insIdx < rEs.length := by
        simp only [rEs, splitInsertEntries, hGo, ↓reduceIte]
        rw [listInsertAt_length _ _ _ (by simp [hLeafLen11]; simp [hGo] at hInsBounds; omega)]
        simp [hLeafLen11]; simp [hGo] at hInsBounds; omega
      have hGetR : rEs[insIdx]'hInsLtR = (k, v) := by
        simp only [rEs, splitInsertEntries, hGo, ↓reduceIte]
        exact listInsertAt_getElem_eq (leafEntries.drop (splitIdx + 1)) (k, v)
          (by simp [hLeafLen11]; simp [hGo] at hInsBounds; omega)
      have hFoc := btreeNodeBodyKV_leaf_focus_val allocOps.block keyHeap valHeap rightPtr rEs insIdx k v hInsLtR hGetR
      refine Entails.trans (sepConj_mono Entails.rfl hFoc) ?_
      refine Entails.trans (by sep_perm : _ ⊢
        relocRep 32 valHeap (rightPtr + BitVec.ofNat 64 (insIdx * 32)) v ∗
        (BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap leafPtr (.leaf lEs) ∗
         ∀ₛ v' : V,
           relocRep 32 valHeap (rightPtr + BitVec.ofNat 64 (insIdx * 32)) v' -∗
             BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightPtr (.leaf (rEs.set insIdx (k, v'))))) ?_
      refine sepConj_mono Entails.rfl (sepForall_intro fun v' => sepImp_intro ?_)
      have hSetEq : rEs.set insIdx (k, v') =
          (splitInsertEntries true splitIdx insIdx leafEntries (k, v')).2 := by
        have hInsLeD : insIdx ≤ (leafEntries.drop (splitIdx + 1)).length := by
          simp [hLeafLen11]; simp [hGo] at hInsBounds; omega
        simp only [rEs, splitInsertEntries, hGo, ↓reduceIte]
        apply List.ext_getElem
        · rw [List.length_set, listInsertAt_length _ _ _ hInsLeD, listInsertAt_length _ _ _ hInsLeD]
        · intro j hj1 hj2
          by_cases hje : j = insIdx
          · subst hje; rw [List.getElem_set_self, listInsertAt_getElem_eq _ _ hInsLeD]
          · rw [List.getElem_set_ne (by omega)]
            by_cases hlt : j < insIdx
            · rw [listInsertAt_getElem_lt _ _ hlt hInsLeD, listInsertAt_getElem_lt _ _ hlt hInsLeD]
            · have hjLe : j ≤ (leafEntries.drop (splitIdx + 1)).length := by
                rw [List.length_set, listInsertAt_length _ _ _ hInsLeD] at hj1; omega
              rw [listInsertAt_getElem_gt _ _ (by omega) hjLe, listInsertAt_getElem_gt _ _ (by omega) hjLe]
      rw [← hSetEq]
      simp only [lEs, splitInsertEntries, hGo, ↓reduceIte]
      refine Entails.trans (by sep_perm : _ ⊢
        BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap leafPtr (.leaf (leafEntries.take splitIdx)) ∗
        ((∀ₛ v'' : V,
            relocRep 32 valHeap (rightPtr + BitVec.ofNat 64 (insIdx * 32)) v'' -∗
              BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightPtr (.leaf (rEs.set insIdx (k, v'')))) ∗
         relocRep 32 valHeap (rightPtr + BitVec.ofNat 64 (insIdx * 32)) v')) ?_
      exact sepConj_mono Entails.rfl (Entails.trans (sepConj_mono (sepForall_elim _ v') Entails.rfl) (sepImp_mp _ _))
  -- Assemble everything and apply `hCont`
  have hCont' := hCont rightPtr b1 (keysBs[splitIdx]'(by omega)) (valsBs[splitIdx]'(by omega))
    hvalid hstep hMedKLen hMedVLen hNoNiche
  dsimp only at hCont'
  refine Entails.trans ?_ hCont'
  have hMedFst : (leafEntries.map Prod.fst)[splitIdx]'(by simp [hSplitLt]) = (leafEntries[splitIdx]'hSplitLt).1 :=
    List.getElem_map Prod.fst
  have hMedSnd : (leafEntries.map Prod.snd)[splitIdx]'(by simp [hSplitLt]) = (leafEntries[splitIdx]'hSplitLt).2 :=
    List.getElem_map Prod.snd
  rw [hMedFst, hMedSnd]
  refine Entails.trans (by sep_perm : _ ⊢
    (keyHeap keyBs k ∗ valHeap valBs v ∗
     HeapElemsOwn keyHeap (keysBs.take splitIdx) ((leafEntries.map Prod.fst).take splitIdx) ∗
     HeapElemsOwn keyHeap (keysBs.drop (splitIdx + 1)) ((leafEntries.map Prod.fst).drop (splitIdx + 1)) ∗
     HeapElemsOwn valHeap (valsBs.take splitIdx) ((leafEntries.map Prod.snd).take splitIdx) ∗
     HeapElemsOwn valHeap (valsBs.drop (splitIdx + 1)) ((leafEntries.map Prod.snd).drop (splitIdx + 1))) ∗ _) ?_
  refine Entails.trans (sepConj_mono hHeapSplitInsert Entails.rfl) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ((allocOps.block leafPtr 632 ∗
      ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 lKeys.length) ∗
      ptsToUninit (leafPtr + 0x274#64) 4 ∗
      ptsTo (leafPtr + 0x168#64) .full lKeys.flatten ∗
      ptsToUninit (leafPtr + BitVec.ofNat 64 (360 + 24 * lKeys.length))
        (24 * (BTREE_CAPACITY - lKeys.length)) ∗
      ptsTo leafPtr .full lVals.flatten ∗
      ptsToUninit (leafPtr + BitVec.ofNat 64 (32 * lKeys.length))
        (32 * (BTREE_CAPACITY - lKeys.length)) ∗
      HeapElemsOwn keyHeap lKeys (lEs.map Prod.fst) ∗
      HeapElemsOwn valHeap lVals (lEs.map Prod.snd)) ∗
     (allocOps.block rightPtr 632 ∗
      ptsToU16 (rightPtr + 0x272#64) .full (BitVec.ofNat 16 rKeys.length) ∗
      ptsToUninit (rightPtr + 0x274#64) 4 ∗
      ptsTo (rightPtr + 0x168#64) .full rKeys.flatten ∗
      ptsToUninit (rightPtr + BitVec.ofNat 64 (360 + 24 * rKeys.length))
        (24 * (BTREE_CAPACITY - rKeys.length)) ∗
      ptsTo rightPtr .full rVals.flatten ∗
      ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * rKeys.length))
        (32 * (BTREE_CAPACITY - rKeys.length)) ∗
      HeapElemsOwn keyHeap rKeys (rEs.map Prod.fst) ∗
      HeapElemsOwn valHeap rVals (rEs.map Prod.snd))) ∗
    (ptsToU64 (rightPtr + 0x160#64) .full 0#64 ∗ ptsToUninit (rightPtr + 0x270#64) 2) ∗
    (ptsTo entryPtr .full keyBs ∗
     ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
     ptsToU64 (entryPtr + 0x20#64) .full leafPtr ∗
     ptsToU64 (entryPtr + 0x28#64) .full 0#64 ∗
     ptsToU64 (entryPtr + 0x30#64) .full (BitVec.ofNat 64 idx)) ∗ _) ?_
  refine Entails.trans (sepConj_mono (Entails.trans (sepConj_mono hLeftBodyPack hRightBodyPack) hFocusBodies)
    (sepConj_mono hRightHdrPack (sepConj_mono hEntryRepack Entails.rfl))) ?_
  dsimp only [goRight, splitIdx, insIdx, p]
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜leafPtr ≠ 0#64 ∧ leafPtr.toNat % btreeLayout24x32.nodeAlign = 0 ∧
      leafPtr.toNat + btreeLayout24x32.leafBytes ≤ 2 ^ 64 ∧
      leafEntries.length ≤ BTREE_CAPACITY ∧
      keysBs.length = leafEntries.length ∧ AllLen btreeLayout24x32.keySize keysBs ∧
      valsBs.length = leafEntries.length ∧ AllLen btreeLayout24x32.valSize valsBs⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun _ => ?_
  sep_perm

end VerifiedLibraries.RustStd.BTreeMap
