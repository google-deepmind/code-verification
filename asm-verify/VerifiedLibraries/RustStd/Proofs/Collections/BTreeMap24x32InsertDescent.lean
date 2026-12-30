/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertBase

import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Sep.Focus

/-!
# Empty-Tree Insert, Duplicate Overwrite, Key Search, & Tree Descent (`BTreeMap<String, V>::insert`)

Covers:
- `empty_insert_wp`: `blk 14` → `blk 15` → `blk 16` → `blk 17` → `blk 18`
- `overwrite_wp`: `blk 10` → (`blk 11` | `blk 12`) → `blk 13` → `blk 18`
- `node_search_wp`: `blk 3` → `blk 4` → `blk 5` → (`blk 6` → `blk 10` | `blk 7` → `blk 8` | `blk 8`)
- `descent_loop_wp`: `blk 2` → `blk 3`..`blk 8` → (`blk 9` → `blk 2` | `blk 20`)
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.BTreeMap

open _root_.Arm64 _root_.Arm64.Obj _root_.Arm64.Process AsmCore.Process
open AtomSep AtomSep.ABI AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.BTree
open VerifiedLibraries.RustStd.Collections
open VerifiedLibraries.RustStd.Collections.BTreeInsertUsizeAux
open VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32InsertDecomp

/-! ## 1. `rustStringKeyHeap` Prefix Access & `blk 4` Bitvector Comparison -/

/-- Expose the `m`-byte prefix of a `rustStringKeyHeap` string buffer for `memcmp` (uniformly
    handling both `cap = 0` empty strings and `cap > 0` heap-allocated strings), together with a
    re-packing entailment. -/
theorem rustStringKeyHeap_split_prefix (strBlock : BitVec 64 → Nat → SepProp)
    (bs k : List (BitVec 8)) (m : Nat) (hm : m ≤ k.length) :
    rustStringKeyHeap strBlock bs k ⊢
      ∃ₛ (cap ptr len : BitVec 64) (rest : SepProp),
        ⌜bs = AsmCore.leBytes64 cap ++ AsmCore.leBytes64 ptr ++ AsmCore.leBytes64 len ∧
          len = BitVec.ofNat 64 k.length ∧
          k.length < 2 ^ 63 ∧
          ptr.toNat + m ≤ 2 ^ 64 ∧
          (ptsTo ptr .full (k.take m) ∗ rest ⊢ rustStringKeyHeap strBlock bs k)⌝ ∗
        ptsTo ptr .full (k.take m) ∗ rest := by
  have h1 := rustStringKeyHeap_noNiche strBlock bs k
  -- Unfold LHS only
  change (∃ₛ (cap ptr len : BitVec 64),
    ⌜bs = AsmCore.leBytes64 cap ++ AsmCore.leBytes64 ptr ++ AsmCore.leBytes64 len ∧
      len.toNat = k.length ∧ len.toNat ≤ cap.toNat ∧ cap.toNat < 2 ^ 63 ∧
      (cap.toNat > 0 → ptr ≠ 0#64 ∧ ptr.toNat + cap.toNat ≤ 2 ^ 64)⌝ ∗
    (if cap = 0#64 then emp
     else ptsTo ptr .full k ∗ ptsToUninit (ptr + len) (cap.toNat - len.toNat) ∗
          strBlock ptr cap.toNat)) ⊢ _
  refine sepExists_elim fun cap => sepExists_elim fun ptr => sepExists_elim fun len =>
    pure_sepConj_elim_left fun ⟨hbs, hlen, hle, hcapLt, hpos⟩ => ?_
  have hkLt : k.length < 2 ^ 63 := by omega
  have hlenEq : len = BitVec.ofNat 64 k.length := by
    apply BitVec.eq_of_toNat_eq
    rw [hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  by_cases hc0 : cap = 0#64
  · subst hc0
    have hm0 : m = 0 := by
      have : (0#64 : BitVec 64).toNat = 0 := rfl
      omega
    have htake : k.take m = [] := by simp [hm0]
    have hptrBnd : ptr.toNat + m ≤ 2 ^ 64 := by rw [hm0]; omega
    have hpack : ptsTo ptr .full (k.take m) ∗ emp ⊢ rustStringKeyHeap strBlock bs k := by
      rw [htake, ptsTo_nil, sepConj_emp]
      unfold rustStringKeyHeap
      refine Entails.trans ?_ (sepExists_intro _ 0#64)
      refine Entails.trans ?_ (sepExists_intro _ ptr)
      refine Entails.trans ?_ (sepExists_intro _ len)
      refine pure_sepConj_intro_left ⟨hbs, hlen, hle, hcapLt, hpos⟩ ?_
      simp only [↓reduceIte]; exact Entails.rfl
    simp only [↓reduceIte]
    refine Entails.trans ?_ (sepExists_intro _ 0#64)
    refine Entails.trans ?_ (sepExists_intro _ ptr)
    refine Entails.trans ?_ (sepExists_intro _ len)
    refine Entails.trans ?_ (sepExists_intro _ emp)
    refine pure_sepConj_intro_left ⟨hbs, hlenEq, hkLt, hptrBnd, hpack⟩ ?_
    rw [htake, ptsTo_nil, sepConj_emp]
    exact Entails.rfl
  · have hcPos : cap.toNat > 0 := by
      cases Nat.eq_zero_or_pos cap.toNat with
      | inl h0 =>
        exact False.elim (hc0 (BitVec.eq_of_toNat_eq (by simpa using h0)))
      | inr hpos' => exact hpos'
    have ⟨_, hptrCap⟩ := hpos hcPos
    have hptrBnd : ptr.toNat + m ≤ 2 ^ 64 := by omega
    have hsp := ptsTo_append (addr := ptr) (dq := .full)
      (bs1 := k.take m) (bs2 := k.drop m) (by simp; omega)
    simp only [hc0, ↓reduceIte]
    let rest : SepProp :=
      ptsTo (ptr + BitVec.ofNat 64 (k.take m).length) .full (k.drop m) ∗
      ptsToUninit (ptr + len) (cap.toNat - len.toNat) ∗
      strBlock ptr cap.toNat
    have hpack : ptsTo ptr .full (k.take m) ∗ rest ⊢ rustStringKeyHeap strBlock bs k := by
      unfold rustStringKeyHeap
      refine Entails.trans ?_ (sepExists_intro _ cap)
      refine Entails.trans ?_ (sepExists_intro _ ptr)
      refine Entails.trans ?_ (sepExists_intro _ len)
      refine pure_sepConj_intro_left ⟨hbs, hlen, hle, hcapLt, hpos⟩ ?_
      simp only [hc0, ↓reduceIte]
      dsimp only [rest]
      conv => rhs; rw [← List.take_append_drop m k, hsp]
      sep_perm
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ ptr)
    refine Entails.trans ?_ (sepExists_intro _ len)
    refine Entails.trans ?_ (sepExists_intro _ rest)
    refine pure_sepConj_intro_left ⟨hbs, hlenEq, hkLt, hptrBnd, hpack⟩ ?_
    dsimp only [rest]
    conv => lhs; rw [← List.take_append_drop m k, hsp]
    sep_perm

/-- Match the exact V5 L2 IR ops of `blk 4` (`shl 32`, `ashr 32`, `sle`, `sge`, `and 0xff`) to
    `btree_str_cmp_code_eq`. -/
theorem btree_str_cmp_code_v5 (k curK : List (BitVec 8)) (ret0 : BitVec 64)
    (hkLt : k.length < 2 ^ 63) (hcLt : curK.length < 2 ^ 63)
    (h0 : ret0.truncate 32 = 0#32 ↔
      k.take (min k.length curK.length) = curK.take (min k.length curK.length))
    (hLt : (ret0.truncate 32).toInt < 0 ↔
      lexBytesCmp (k.take (min k.length curK.length)) (curK.take (min k.length curK.length)) = .lt)
    (hGt : 0 < (ret0.truncate 32).toInt ↔
      lexBytesCmp (k.take (min k.length curK.length)) (curK.take (min k.length curK.length)) = .gt) :
    let sx : BitVec 64 := BitVec.sshiftRight (ret0 <<< 32) 32
    let lenDiff : BitVec 64 := BitVec.ofNat 64 k.length - BitVec.ofNat 64 curK.length
    let x8 : BitVec 64 := if ret0.truncate 32 == 0#32 then lenDiff else sx
    let w8 : BitVec 32 := if x8.sle 0#64 then 0#32 else 1#32
    let res : BitVec 32 := (if (0#64 : BitVec 64).sle x8 then w8 else 0xffffffff#32) &&& 0xff#32
    (lexBytesCmp k curK = .gt → res = 1#32) ∧
    (lexBytesCmp k curK = .eq → res = 0#32) ∧
    (lexBytesCmp k curK = .lt → res = 0xff#32) := by
  have hbase := btree_str_cmp_code_eq k curK ret0 hkLt hcLt h0 hLt hGt
  have hsx : BitVec.sshiftRight (ret0 <<< 32) 32 =
      (ret0.truncate 32).signExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi64
    simp only [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend,
      BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.msb_eq_getLsbD_last]
    by_cases hi : i < 32
    · simp [hi, hi64, show ¬(64 ≤ i) by omega, show 32 + i < 64 by omega,
        show ¬(32 + i < 32) by omega, show 32 + i - 32 = i by omega]
    · simp [hi, hi64, show ¬(64 ≤ i) by omega, show ¬(32 + i < 64) by omega]
  have hsle (x : BitVec 64) : (if x.sle 0#64 then (0#32 : BitVec 32) else 1#32) =
      (if (0#64 : BitVec 64).slt x then 1#32 else 0#32) := by
    cases h1 : x.sle 0#64 <;> cases h2 : (0#64 : BitVec 64).slt x <;> try rfl
    · exfalso; simp [BitVec.sle, BitVec.slt] at h1 h2; omega
    · exfalso; simp [BitVec.sle, BitVec.slt] at h1 h2; omega
  have hsge (x : BitVec 64) (a : BitVec 32) :
      (if (0#64 : BitVec 64).sle x then a else 0xffffffff#32) =
      (if x.slt 0#64 then ~~~(0#32 : BitVec 32) else a) := by
    cases h1 : (0#64 : BitVec 64).sle x <;> cases h2 : x.slt 0#64 <;> try rfl
    · exfalso; simp [BitVec.sle, BitVec.slt] at h1 h2; omega
    · exfalso; simp [BitVec.sle, BitVec.slt] at h1 h2; omega
  simpa only [hsx, hsle, hsge] using hbase

/-! ## 2. Empty-Tree Insert (`blk 14` → `blk 15` → `blk 16` → `blk 17` → `blk 18`) -/

theorem empty_insert_wp {V B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (valHeap : List (BitVec 8) → V → SepProp)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr keyPtr valPtr sretPtr : BitVec 64)
    (k : List (BitVec 8)) (v : V) (b0 : B)
    (hmap : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64)
    (hcan : allocOps.canAlloc b0 btree24x32LeafSize)
    (hpost : (midAllocaRes arm64V4Arch.logic btreeMap24x32Insert_l2.allocas ab ∗
      btreeMap24x32InsertPost allocOps strDeallocOps valHeap
        mapPtr keyPtr valPtr sretPtr .empty k v b0) ⊢ post []) :
    (midAllocaRes arm64V4Arch.logic btreeMap24x32Insert_l2.allocas ab ∗
     ptsToU64 mapPtr .full 0#64 ∗
     ptsToUninit (mapPtr + 8#64) 8 ∗
     ptsToU64 (mapPtr + 16#64) .full 0#64 ∗
     relocRep 24 (rustStringKeyHeap strDeallocOps.block) keyPtr k ∗
     relocRep 32 valHeap valPtr v ∗
     ptsToUninit sretPtr 32 ∗
     allocOps.pool b0) ⊢
      (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 14
        [.int .w64 valPtr, .int .w64 keyPtr, .int .w64 sretPtr, .int .w64 mapPtr,
         .int .w64 (ab 0 + 256#64)] := by
  -- Unpack `relocRep` on `keyPtr` and `valPtr`
  unfold relocRep
  refine Entails.trans (by sep_perm : _ ⊢
    (∃ₛ keyBs : List (BitVec 8), ⌜keyBs.length = 24⌝ ∗ ptsTo keyPtr .full keyBs ∗
      rustStringKeyHeap strDeallocOps.block keyBs k) ∗
    (∃ₛ valBs : List (BitVec 8), ⌜valBs.length = 32⌝ ∗ ptsTo valPtr .full valBs ∗ valHeap valBs v) ∗
    (midAllocaRes arm64V4Arch.logic btreeMap24x32Insert_l2.allocas ab ∗
     ptsToU64 mapPtr .full 0#64 ∗ ptsToUninit (mapPtr + 8#64) 8 ∗ ptsToU64 (mapPtr + 16#64) .full 0#64 ∗
     ptsToUninit sretPtr 32 ∗ allocOps.pool b0)) ?_
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun keyBs => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜keyBs.length = 24⌝ ∗
    (∃ₛ valBs : List (BitVec 8), ⌜valBs.length = 32⌝ ∗ ptsTo valPtr .full valBs ∗ valHeap valBs v) ∗
    (ptsTo keyPtr .full keyBs ∗ rustStringKeyHeap strDeallocOps.block keyBs k ∗
     midAllocaRes arm64V4Arch.logic btreeMap24x32Insert_l2.allocas ab ∗
     ptsToU64 mapPtr .full 0#64 ∗ ptsToUninit (mapPtr + 8#64) 8 ∗ ptsToU64 (mapPtr + 16#64) .full 0#64 ∗
     ptsToUninit sretPtr 32 ∗ allocOps.pool b0)) ?_
  refine pure_sepConj_elim_left fun hKeyLen => ?_
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun valBs => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜valBs.length = 32⌝ ∗
    (ptsTo keyPtr .full keyBs ∗ rustStringKeyHeap strDeallocOps.block keyBs k ∗
     ptsTo valPtr .full valBs ∗ valHeap valBs v ∗
     midAllocaRes arm64V4Arch.logic btreeMap24x32Insert_l2.allocas ab ∗
     ptsToU64 mapPtr .full 0#64 ∗ ptsToUninit (mapPtr + 8#64) 8 ∗ ptsToU64 (mapPtr + 16#64) .full 0#64 ∗
     ptsToUninit sretPtr 32 ∗ allocOps.pool b0)) ?_
  refine pure_sepConj_elim_left fun hValLen => ?_
  -- Extract `rawKeyNoNiche keyBs` from `rustStringKeyHeap`
  have hNN : rustStringKeyHeap strDeallocOps.block keyBs k ⊢
      ⌜rawKeyNoNiche keyBs⌝ ∗ rustStringKeyHeap strDeallocOps.block keyBs k := by
    change (∃ₛ (cap ptr len : BitVec 64),
      ⌜keyBs = AsmCore.leBytes64 cap ++ AsmCore.leBytes64 ptr ++ AsmCore.leBytes64 len ∧
        len.toNat = k.length ∧ len.toNat ≤ cap.toNat ∧ cap.toNat < 2 ^ 63 ∧
        (cap.toNat > 0 → ptr ≠ 0#64 ∧ ptr.toNat + cap.toNat ≤ 2 ^ 64)⌝ ∗
      (if cap = 0#64 then emp
       else ptsTo ptr .full k ∗ ptsToUninit (ptr + len) (cap.toNat - len.toNat) ∗
            strDeallocOps.block ptr cap.toNat)) ⊢ _
    refine sepExists_elim fun cap => sepExists_elim fun ptr => sepExists_elim fun len =>
      pure_sepConj_elim_left fun h => ?_
    have hnn : rawKeyNoNiche keyBs := by
      rw [h.1, List.append_assoc]
      exact rawKeyNoNiche_of_u64_lt_pow63 (by simp [AsmCore.leBytes64]) h.2.2.2.1
    refine pure_sepConj_intro_left hnn ?_
    unfold rustStringKeyHeap
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ ptr)
    refine Entails.trans ?_ (sepExists_intro _ len)
    exact pure_sepConj_intro_left h Entails.rfl
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono hNN Entails.rfl)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜rawKeyNoNiche keyBs⌝ ∗
    (ptsTo keyPtr .full keyBs ∗ rustStringKeyHeap strDeallocOps.block keyBs k ∗
     ptsTo valPtr .full valBs ∗ valHeap valBs v ∗
     midAllocaRes arm64V4Arch.logic btreeMap24x32Insert_l2.allocas ab ∗
     ptsToU64 mapPtr .full 0#64 ∗ ptsToUninit (mapPtr + 8#64) 8 ∗ ptsToU64 (mapPtr + 16#64) .full 0#64 ∗
     ptsToUninit sretPtr 32 ∗ allocOps.pool b0)) ?_
  refine pure_sepConj_elim_left fun hNoNiche => ?_
  have hCapNe : AsmCore.word64OfBytesLE keyBs 0 + 1#64 ≠ 0#64 :=
    rawKeyNoNiche_add_one_ne_zero hNoNiche
  rw [ptsTo_24_split_u64_u64_u64 hKeyLen, ptsTo_32_split_v128_v128 hValLen]
  prog_steps_block
  have hCmpFalse : (AsmCore.word64OfBytesLE keyBs 0 + 1#64 == 0#64) = false := by
    simp [hCapNe]
  rw [hCmpFalse]
  prog_branch
  prog_steps_block
  refine ins24_call_no_alloc_shim allocOps strDeallocOps memcmpOps plCanon cfg ab _ _ _ _ _ rfl ?_
  prog_steps_block
  refine Entails.trans (by sep_perm)
    (ins24_call_alloc allocOps strDeallocOps memcmpOps plCanon cfg ab b0 632 hcan _ _ _ _ _ rfl ?_)
  intro leafPtr b1 hValAlloc hStep
  have ⟨hlNe, hlMod, _, hlVa⟩ := allocOps.validAlloc_basic leafPtr 632 hValAlloc
  prog_steps_block
  have hlNeF : (leafPtr == 0#64) = false := by simp [hlNe]
  rw [hlNeF]
  prog_branch
  rw [ptsToUninit_632_split_leaf leafPtr]
  have hVsp : ptsToUninit leafPtr 352 =
      (ptsToUninit leafPtr 16 ∗ ptsToUninit (leafPtr + 16#64) 16 ∗ ptsToUninit (leafPtr + 32#64) 320) := by
    have a := ptsToUninit_split leafPtr 32 320 (by decide)
    have b := ptsToUninit_split leafPtr 16 16 (by decide)
    rw [a, b]; apply Entails.antisymm <;> sep_perm
  have hKsp : ptsToUninit (leafPtr + 0x168#64) 264 =
      (ptsToUninit (leafPtr + 0x168#64) 8 ∗ ptsToUninit (leafPtr + 0x170#64) 8 ∗
       ptsToUninit (leafPtr + 0x178#64) 8 ∗ ptsToUninit (leafPtr + 0x180#64) 240) := by
    have a := ptsToUninit_split (leafPtr + 0x168#64) 24 240 (by decide)
    have b := ptsToUninit_split (leafPtr + 0x168#64) 16 8 (by decide)
    have c := ptsToUninit_split (leafPtr + 0x168#64) 8 8 (by decide)
    rw [a, b, c]
    have h1 : (leafPtr + 0x168#64) + BitVec.ofNat 64 24 = leafPtr + 0x180#64 := by bv_omega
    have h2 : (leafPtr + 0x168#64) + BitVec.ofNat 64 16 = leafPtr + 0x178#64 := by bv_omega
    have h3 : (leafPtr + 0x168#64) + BitVec.ofNat 64 8 = leafPtr + 0x170#64 := by bv_omega
    rw [h1, h2, h3]; apply Entails.antisymm <;> sep_perm
  rw [hVsp, hKsp]
  prog_steps_block
  refine Entails.trans ?_
    (ret_none_wp allocOps strDeallocOps memcmpOps cfg ab post sretPtr mapPtr 0
      (midAllocaRes arm64V4Arch.logic btreeMap24x32Insert_l2.allocas ab ∗
       ptsToU64 mapPtr .full leafPtr ∗
       ptsToU64 (mapPtr + 8#64) .full 0#64 ∗
       allocOps.block leafPtr 632 ∗
       ptsToU64 (leafPtr + 0x160#64) .full 0#64 ∗
       ptsToUninit (leafPtr + 0x270#64) 2 ∗
       ptsToU16 (leafPtr + 0x272#64) .full 1#16 ∗
       ptsToUninit (leafPtr + 0x274#64) 4 ∗
       ptsToU64 (leafPtr + 0x168#64) .full (AsmCore.word64OfBytesLE keyBs 0) ∗
       ptsToU64 (leafPtr + 0x170#64) .full (AsmCore.word64OfBytesLE keyBs 8) ∗
       ptsToU64 (leafPtr + 0x178#64) .full (AsmCore.word64OfBytesLE keyBs 16) ∗
       ptsToUninit (leafPtr + 0x180#64) 240 ∗
       ptsToU128 leafPtr .full (AsmCore.word128OfBytesLE valBs 0) ∗
       ptsToU128 (leafPtr + 16#64) .full (AsmCore.word128OfBytesLE valBs 16) ∗
       ptsToUninit (leafPtr + 32#64) 320 ∗
       rustStringKeyHeap strDeallocOps.block keyBs k ∗
       valHeap valBs v ∗
       ptsToU64 keyPtr .full (AsmCore.word64OfBytesLE keyBs 0) ∗
       ptsToU64 (keyPtr + 8#64) .full (AsmCore.word64OfBytesLE keyBs 8) ∗
       ptsToU64 (keyPtr + 16#64) .full (AsmCore.word64OfBytesLE keyBs 16) ∗
       ptsToU128 valPtr .full (AsmCore.word128OfBytesLE valBs 0) ∗
       ptsToU128 (valPtr + 16#64) .full (AsmCore.word128OfBytesLE valBs 16) ∗
       allocOps.pool b1) ?_)
  · change (ptsToU128 (leafPtr + 16#64) .full (AsmCore.word128OfBytesLE valBs 16) ∗
      ptsToU128 leafPtr .full (AsmCore.word128OfBytesLE valBs 0) ∗
      ptsToU64 (leafPtr + 0x178#64) .full (AsmCore.word64OfBytesLE keyBs 16) ∗
      ptsToU64 (leafPtr + 0x170#64) .full (AsmCore.word64OfBytesLE keyBs 8) ∗
      ptsToU64 (leafPtr + 0x168#64) .full (AsmCore.word64OfBytesLE keyBs 0) ∗
      ptsToU64 (leafPtr + 0x160#64) .full 0#64 ∗
      ptsToU16 (leafPtr + 0x272#64) .full 1#16 ∗
      ptsToU64 (mapPtr + 8#64) .full 0#64 ∗
      ptsToU64 mapPtr .full leafPtr ∗ _) ⊢ _
    sep_perm
  · refine Entails.trans ?_ hpost
    -- Assemble `btreeMap24x32InsertPost` for `.root 0 (.leaf [(k, v)])`
    refine Entails.trans (by sep_perm : _ ⊢
      midAllocaRes arm64V4Arch.logic btreeMap24x32Insert_l2.allocas ab ∗
      (ptsToU64 mapPtr .full leafPtr ∗
       ptsToU64 (mapPtr + 8#64) .full 0#64 ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 1) ∗
       allocOps.block leafPtr 632 ∗
       ptsToU64 (leafPtr + 0x160#64) .full 0#64 ∗
       ptsToUninit (leafPtr + 0x270#64) 2 ∗
       ptsToU16 (leafPtr + 0x272#64) .full 1#16 ∗
       ptsToUninit (leafPtr + 0x274#64) 4 ∗
       ptsToU64 (leafPtr + 0x168#64) .full (AsmCore.word64OfBytesLE keyBs 0) ∗
       ptsToU64 (leafPtr + 0x170#64) .full (AsmCore.word64OfBytesLE keyBs 8) ∗
       ptsToU64 (leafPtr + 0x178#64) .full (AsmCore.word64OfBytesLE keyBs 16) ∗
       ptsToUninit (leafPtr + 0x180#64) 240 ∗
       ptsToU128 leafPtr .full (AsmCore.word128OfBytesLE valBs 0) ∗
       ptsToU128 (leafPtr + 16#64) .full (AsmCore.word128OfBytesLE valBs 16) ∗
       ptsToUninit (leafPtr + 32#64) 320 ∗
       rustStringKeyHeap strDeallocOps.block keyBs k ∗
       valHeap valBs v ∗
       ptsTo sretPtr .full [0xff#8] ∗ ptsToUninit (sretPtr + 1#64) 31 ∗
       ptsToU64 keyPtr .full (AsmCore.word64OfBytesLE keyBs 0) ∗
       ptsToU64 (keyPtr + 8#64) .full (AsmCore.word64OfBytesLE keyBs 8) ∗
       ptsToU64 (keyPtr + 16#64) .full (AsmCore.word64OfBytesLE keyBs 16) ∗
       ptsToU128 valPtr .full (AsmCore.word128OfBytesLE valBs 0) ∗
       ptsToU128 (valPtr + 16#64) .full (AsmCore.word128OfBytesLE valBs 16) ∗
       allocOps.pool b1)) ?_
    refine sepConj_mono_right _ ?_
    unfold btreeMap24x32InsertPost
    refine Entails.trans ?_ (sepExists_intro _ (.root 0 (.leaf [(k, v)])))
    refine Entails.trans ?_ (sepExists_intro _ b1)
    refine pure_sepConj_intro_left ?_ ?_
    · refine ⟨BTreeRootInv_singleton lexBytesOrder k v,
        by simp [BTreeRoot.toList, BTreeNode.toList_leaf, insertListSorted],
        by simp [BTreeRoot.size, BTreeRoot.toList, BTreeNode.toList_leaf, lookupList],
        BTreeMap24x32InsertReach.ofAlloc (BTreeAllocReach24x32.single (Or.inl rfl) hStep)⟩
    · -- Rejoin leaf key & val, keyPtr raw, valPtr raw, and build `RustBTreeAt`
      have hKeyLeaf :
          (ptsToU64 (leafPtr + 0x168#64) .full (AsmCore.word64OfBytesLE keyBs 0) ∗
           ptsToU64 (leafPtr + 0x170#64) .full (AsmCore.word64OfBytesLE keyBs 8) ∗
           ptsToU64 (leafPtr + 0x178#64) .full (AsmCore.word64OfBytesLE keyBs 16)) =
          ptsTo (leafPtr + 0x168#64) .full keyBs := by
        rw [ptsTo_24_split_u64_u64_u64 hKeyLen]
        have h1 : (leafPtr + 0x168#64) + 8#64 = leafPtr + 0x170#64 := by bv_omega
        have h2 : (leafPtr + 0x168#64) + 16#64 = leafPtr + 0x178#64 := by bv_omega
        rw [h1, h2]
      have hValLeaf :
          (ptsToU128 leafPtr .full (AsmCore.word128OfBytesLE valBs 0) ∗
           ptsToU128 (leafPtr + 16#64) .full (AsmCore.word128OfBytesLE valBs 16)) =
          ptsTo leafPtr .full valBs := by
        rw [ptsTo_32_split_v128_v128 hValLen]
      have hKeyRaw :
          (ptsToU64 keyPtr .full (AsmCore.word64OfBytesLE keyBs 0) ∗
           ptsToU64 (keyPtr + 8#64) .full (AsmCore.word64OfBytesLE keyBs 8) ∗
           ptsToU64 (keyPtr + 16#64) .full (AsmCore.word64OfBytesLE keyBs 16)) =
          ptsTo keyPtr .full keyBs := (ptsTo_24_split_u64_u64_u64 hKeyLen).symm
      have hValRaw :
          (ptsToU128 valPtr .full (AsmCore.word128OfBytesLE valBs 0) ∗
           ptsToU128 (valPtr + 16#64) .full (AsmCore.word128OfBytesLE valBs 16)) =
          ptsTo valPtr .full valBs := (ptsTo_32_split_v128_v128 hValLen).symm
      have hTree :
          (ptsToU64 mapPtr .full leafPtr ∗
           ptsToU64 (mapPtr + 8#64) .full 0#64 ∗
           ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 1) ∗
           allocOps.block leafPtr 632 ∗
           ptsToU64 (leafPtr + 0x160#64) .full 0#64 ∗
           ptsToUninit (leafPtr + 0x270#64) 2 ∗
           ptsToU16 (leafPtr + 0x272#64) .full 1#16 ∗
           ptsToUninit (leafPtr + 0x274#64) 4 ∗
           ptsTo (leafPtr + 0x168#64) .full keyBs ∗
           ptsToUninit (leafPtr + 0x180#64) 240 ∗
           ptsTo leafPtr .full valBs ∗
           ptsToUninit (leafPtr + 32#64) 320 ∗
           rustStringKeyHeap strDeallocOps.block keyBs k ∗
           valHeap valBs v) ⊢
          RustBTreeAt allocOps.block btreeLayout24x32 lexBytesOrder
            (relocRep 24 (rustStringKeyHeap strDeallocOps.block)) (relocRep 32 valHeap)
            mapPtr (.root 0 (.leaf [(k, v)])) := by
        refine Entails.trans ?_
          (rustBTreeMapHeaderAt_to_rustBTreeAt allocOps.block lexBytesOrder
            (rustStringKeyHeap strDeallocOps.block) valHeap mapPtr (.root 0 (.leaf [(k, v)]))
            ((btreeRootInv_iff_structWf_sorted lexBytesOrder _).mp
              (BTreeRootInv_singleton lexBytesOrder k v)).2)
        unfold RustBTreeMapHeaderAt
        refine pure_sepConj_intro_left ⟨hmap.1, hmap.2.1, hmap.2.2,
          ((btreeRootInv_iff_structWf_sorted lexBytesOrder _).mp
            (BTreeRootInv_singleton lexBytesOrder k v)).1⟩ ?_
        dsimp only
        refine Entails.trans ?_ (sepExists_intro _ leafPtr)
        rw [BTreeNode.size_leaf, List.length_singleton]
        rw [btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_leaf_raw]
        unfold BTreeParentHdrAt BTreeParentIdxAt
        simp only [btreeLayout24x32_parentPtr, btreeLayout24x32_parentIdxPtr]
        refine Entails.trans (by sep_perm : _ ⊢
          ptsToU64 mapPtr .full leafPtr ∗
          ptsToU64 (mapPtr + 8#64) .full 0#64 ∗
          ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 1) ∗
          ((ptsToU64 (leafPtr + 0x160#64) .full 0#64 ∗ ptsToUninit (leafPtr + 0x270#64) 2) ∗
           (allocOps.block leafPtr 632 ∗
            ptsTo (leafPtr + 0x168#64) .full keyBs ∗
            ptsToUninit (leafPtr + 0x180#64) 240 ∗
            ptsTo leafPtr .full valBs ∗
            ptsToUninit (leafPtr + 32#64) 320 ∗
            ptsToU16 (leafPtr + 0x272#64) .full 1#16 ∗
            ptsToUninit (leafPtr + 0x274#64) 4 ∗
            rustStringKeyHeap strDeallocOps.block keyBs k ∗
            valHeap valBs v))) ?_
        refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono Entails.rfl ?_)))
        refine Entails.trans ?_ (sepExists_intro _ [valBs])
        refine Entails.trans ?_ (sepExists_intro _ [keyBs])
        have hAllK : AllLen 24 [keyBs] := by
          intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact hKeyLen
        have hAllV : AllLen 32 [valBs] := by
          intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact hValLen
        refine pure_sepConj_intro_left
          ⟨hlNe, hlMod, hlVa, by simp [BTREE_CAPACITY, BTREE_B], rfl, hAllK, rfl, hAllV⟩ ?_
        simp only [btreeLayout24x32_lenPtr, btreeLayout24x32_leafPadOwn]
        simp only [btreeLayout24x32, BTREE_CAPACITY, BTREE_B, List.flatten_cons,
          List.flatten_nil, List.append_nil, List.map_cons, List.map_nil, HeapElemsOwn_singleton,
          List.length_singleton]
        have h0 : leafPtr + BitVec.ofNat 64 0 = leafPtr := by bv_omega
        have h32 : leafPtr + BitVec.ofNat 64 32 = leafPtr + 32#64 := by bv_omega
        have h168 : leafPtr + BitVec.ofNat 64 0x168 = leafPtr + 0x168#64 := by bv_omega
        have h180 : leafPtr + BitVec.ofNat 64 (0x168 + 24 * 1) = leafPtr + 0x180#64 := by bv_omega
        have h240 : 24 * (2 * 6 - 1 - 1) = 240 := rfl
        have h320 : 32 * (2 * 6 - 1 - 1) = 320 := rfl
        rw [h0, h32, h168, h180, h240, h320]
        sep_perm
      have hKeyEx : ptsTo keyPtr .full keyBs ⊢
          ∃ₛ kRaw : List (BitVec 8), ⌜kRaw.length = 24⌝ ∗ ptsTo keyPtr .full kRaw :=
        Entails.trans (pure_sepConj_intro_left hKeyLen Entails.rfl)
          (sepExists_intro (fun kRaw => ⌜kRaw.length = 24⌝ ∗ ptsTo keyPtr .full kRaw) keyBs)
      have hValEx : ptsTo valPtr .full valBs ⊢
          ∃ₛ vRaw : List (BitVec 8), ⌜vRaw.length = 32⌝ ∗ ptsTo valPtr .full vRaw :=
        Entails.trans (pure_sepConj_intro_left hValLen Entails.rfl)
          (sepExists_intro (fun vRaw => ⌜vRaw.length = 32⌝ ∗ ptsTo valPtr .full vRaw) valBs)
      refine Entails.trans (by
        rw [← hKeyLeaf, ← hValLeaf, ← hKeyRaw, ← hValRaw]; sep_perm : _ ⊢
        (ptsToU64 mapPtr .full leafPtr ∗
         ptsToU64 (mapPtr + 8#64) .full 0#64 ∗
         ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 1) ∗
         allocOps.block leafPtr 632 ∗
         ptsToU64 (leafPtr + 0x160#64) .full 0#64 ∗
         ptsToUninit (leafPtr + 0x270#64) 2 ∗
         ptsToU16 (leafPtr + 0x272#64) .full 1#16 ∗
         ptsToUninit (leafPtr + 0x274#64) 4 ∗
         ptsTo (leafPtr + 0x168#64) .full keyBs ∗
         ptsToUninit (leafPtr + 0x180#64) 240 ∗
         ptsTo leafPtr .full valBs ∗
         ptsToUninit (leafPtr + 32#64) 320 ∗
         rustStringKeyHeap strDeallocOps.block keyBs k ∗
         valHeap valBs v) ∗
        (ptsTo sretPtr .full [0xff#8] ∗ ptsToUninit (sretPtr + 1#64) 31) ∗
        ptsTo keyPtr .full keyBs ∗
        ptsTo valPtr .full valBs ∗
        allocOps.pool b1) ?_
      refine sepConj_mono hTree (sepConj_mono Entails.rfl
        (sepConj_mono hKeyEx (sepConj_mono hValEx Entails.rfl)))

/-! ## 3. Duplicate-Key Overwrite (`blk 10` → `blk 11`/`blk 12` → `blk 13` → `blk 18`) -/

/-- Execute `blk 10`..`blk 13` → `blk 18` when a duplicate key is found at `(nodePtr, idx)`:
    drops the duplicate `String` key buffer if `cap ≠ 0`, swaps the `32`-byte value at
    `nodePtr + 32 * idx` with `valPtr` via `[ab 0 + 192 .. +224)`, writes the old value to
    `sretPtr`, and returns via `blk 18`. -/
theorem overwrite_wp {V B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (valHeap : List (BitVec 8) → V → SepProp)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (keyPtr keyBufPtr valPtr sretPtr nodePtr : BitVec 64)
    (idx : Nat) (k : List (BitVec 8)) (vOld vNew : V)
    (keyCap keyLen : BitVec 64) (oldValBs newValBs : List (BitVec 8)) (b0 : B)
    (hPoolEq : strDeallocOps.pool = allocOps.pool)
    (hKeyLen : keyLen.toNat = k.length)
    (hKeyLe : keyLen.toNat ≤ keyCap.toNat)
    (hKeyCapLt : keyCap.toNat < 2 ^ 63)
    (hKeyPos : keyCap.toNat > 0 → keyBufPtr ≠ 0#64 ∧ keyBufPtr.toNat + keyCap.toNat ≤ 2 ^ 64)
    (hOldValLen : oldValBs.length = 32) (hNewValLen : newValBs.length = 32)
    (hIdxLt : idx < BTREE_CAPACITY)
    (s192 s208 : Option (BitVec 128)) (F : SepProp)
    (hCont : ∀ b' : B,
      BTreeMap24x32InsertReach allocOps.allocStep strDeallocOps.deallocStep b0 b' →
      (ptsToU64 (ab 0 + 32#64) .full valPtr ∗
       ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
       ptsToU128 (ab 0 + 192#64) .full (AsmCore.word128OfBytesLE oldValBs 0) ∗
       ptsToU128 (ab 0 + 208#64) .full (AsmCore.word128OfBytesLE oldValBs 16) ∗
       ptsToU64 keyPtr .full keyCap ∗
       ptsTo valPtr .full newValBs ∗
       ptsTo (nodePtr + BitVec.ofNat 64 (32 * idx)) .full newValBs ∗
       ptsTo sretPtr .full oldValBs ∗
       valHeap oldValBs vOld ∗
       valHeap newValBs vNew ∗
       allocOps.pool b' ∗ F) ⊢ post []) :
    (ptsToU64 (ab 0 + 32#64) .full valPtr ∗
     ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
     ins24Slot16 (ab 0 + 192#64) s192 ∗
     ins24Slot16 (ab 0 + 208#64) s208 ∗
     ptsToU64 keyPtr .full keyCap ∗
     (if keyCap = 0#64 then emp
      else ptsTo keyBufPtr .full k ∗
           ptsToUninit (keyBufPtr + keyLen) (keyCap.toNat - keyLen.toNat) ∗
           strDeallocOps.block keyBufPtr keyCap.toNat) ∗
     ptsTo valPtr .full newValBs ∗
     ptsTo (nodePtr + BitVec.ofNat 64 (32 * idx)) .full oldValBs ∗
     ptsToUninit sretPtr 32 ∗
     valHeap oldValBs vOld ∗
     valHeap newValBs vNew ∗
     allocOps.pool b0 ∗ F) ⊢
      (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 10
        [.int .w64 keyPtr, .int .w64 keyBufPtr, .int .w64 (ab 0 + 256#64),
         .int .w64 nodePtr, .int .w64 (BitVec.ofNat 64 idx)] := by
  have hBlk12 : ∀ (b' : B),
      BTreeMap24x32InsertReach allocOps.allocStep strDeallocOps.deallocStep b0 b' →
      (ptsToU64 (ab 0 + 32#64) .full valPtr ∗
       ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
       ins24Slot16 (ab 0 + 192#64) s192 ∗
       ins24Slot16 (ab 0 + 208#64) s208 ∗
       ptsToU64 keyPtr .full keyCap ∗
       ptsTo valPtr .full newValBs ∗
       ptsTo (nodePtr + BitVec.ofNat 64 (32 * idx)) .full oldValBs ∗
       ptsToUninit sretPtr 32 ∗
       valHeap oldValBs vOld ∗
       valHeap newValBs vNew ∗
       allocOps.pool b' ∗ F) ⊢
        (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 12
          [.int .w64 (ab 0 + 256#64), .int .w64 nodePtr, .int .w64 (BitVec.ofNat 64 idx)] := by
    intro b' hReach
    -- Convert `ins24Slot16` to `ptsToUninit` via `bupd` before entering `blk 12` (starts with load)
    refine Entails.trans (by sep_perm : _ ⊢
      (ins24Slot16 (ab 0 + 192#64) s192 ∗ ins24Slot16 (ab 0 + 208#64) s208) ∗
      (ptsToU64 (ab 0 + 32#64) .full valPtr ∗ ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
       ptsToU64 keyPtr .full keyCap ∗ ptsTo valPtr .full newValBs ∗
       ptsTo (nodePtr + BitVec.ofNat 64 (32 * idx)) .full oldValBs ∗
       ptsToUninit sretPtr 32 ∗ valHeap oldValBs vOld ∗ valHeap newValBs vNew ∗
       allocOps.pool b' ∗ F)) ?_
    refine ins24_wpBlk_bupd_load_left allocOps strDeallocOps memcmpOps plCanon cfg ab post
      12 _ _ _ _ rfl
      (Entails.trans (sepConj_mono (ins24Slot16_to_uninit _ s192) (ins24Slot16_to_uninit _ s208))
        (bupd_sepConj _ _)) ?_
    rw [ptsTo_32_split_v128_v128 hOldValLen, ptsTo_32_split_v128_v128 hNewValLen,
      ptsToUninit_32_split_v128_v128 sretPtr]
    have hValShift : (BitVec.ofNat 64 idx <<< (5#64).toNat) = BitVec.ofNat 64 (32 * idx) := by
      have : idx < 11 := hIdxLt
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 32 * idx < 2 ^ 64), Nat.shiftLeft_eq]
      omega
    have h192 : (ab 0 + 256#64) + 0xffffffffffffffc0#64 = ab 0 + 192#64 := by bv_omega
    have h208 : ((ab 0 + 256#64) + 0xffffffffffffffc0#64) + 16#64 = ab 0 + 208#64 := by bv_omega
    have h208' : (ab 0 + 192#64) + 16#64 = ab 0 + 208#64 := by bv_omega
    prog_steps_block
    rw [← hValShift, ← h192, ← h208]
    prog_steps_block
    rw [hValShift, h192, h208']
    refine Entails.trans ?_
      (ret_wp allocOps strDeallocOps memcmpOps cfg ab post _ (hCont b' hReach))
    simp only [ptsTo_32_split_v128_v128 hOldValLen, ptsTo_32_split_v128_v128 hNewValLen]
    change (ptsToU128 (sretPtr + 16#64) .full (AsmCore.word128OfBytesLE oldValBs 16) ∗
      ptsToU128 sretPtr .full (AsmCore.word128OfBytesLE oldValBs 0) ∗
      ptsToU128 ((nodePtr + BitVec.ofNat 64 (32 * idx)) + 16#64) .full (AsmCore.word128OfBytesLE newValBs 16) ∗
      ptsToU128 (nodePtr + BitVec.ofNat 64 (32 * idx)) .full (AsmCore.word128OfBytesLE newValBs 0) ∗
      ptsToU128 (ab 0 + 208#64) .full (AsmCore.word128OfBytesLE oldValBs 16) ∗
      ptsToU128 (ab 0 + 192#64) .full (AsmCore.word128OfBytesLE oldValBs 0) ∗ _) ⊢ _
    sep_perm
  prog_steps_block
  by_cases hc0 : keyCap = 0#64
  · subst hc0
    simp only [BEq.rfl, ↓reduceIte]
    refine Entails.trans (by sep_perm) (hBlk12 b0 (BTreeMap24x32InsertReach.refl b0))
  · have hcPos : 1 ≤ keyCap.toNat := by
      cases Nat.eq_zero_or_pos keyCap.toNat with
      | inl h0 => exact False.elim (hc0 (BitVec.eq_of_toNat_eq (by simpa using h0)))
      | inr h => exact h
    have hcNeF : (keyCap == 0#64) = false := by simp [hc0]
    simp only [hc0, ↓reduceIte]
    rw [hcNeF]
    simp only [Bool.false_eq_true, ↓reduceIte]
    -- `blk 11`: convert `ptsTo keyBufPtr .full k ∗ ptsToUninit (keyBufPtr + keyLen) (cap - len)`
    -- into `ptsToUninit keyBufPtr cap` via `bupd` before calling `strDealloc`
    have hUninit :
        (ptsTo keyBufPtr .full k ∗
         ptsToUninit (keyBufPtr + keyLen) (keyCap.toNat - keyLen.toNat)) ⊢
        |==> ptsToUninit keyBufPtr keyCap.toNat := by
      have h1 : ptsTo keyBufPtr .full k ⊢ |==> ptsToUninit keyBufPtr keyLen.toNat := by
        rw [hKeyLen]; exact ptsTo_uninit_of_full keyBufPtr k
      refine Entails.trans (sepConj_mono h1 (bupd_intro _)) ?_
      refine Entails.trans (bupd_sepConj _ _) ?_
      refine bupd_mono (Entails.of_eq ?_)
      have hlenEq : keyLen = BitVec.ofNat 64 keyLen.toNat := by
        apply BitVec.eq_of_toNat_eq; simp
      have hsp := ptsToUninit_split keyBufPtr keyLen.toNat (keyCap.toNat - keyLen.toNat) (by omega)
      rw [show keyLen.toNat + (keyCap.toNat - keyLen.toNat) = keyCap.toNat by omega] at hsp
      rw [← hlenEq] at hsp
      exact hsp.symm
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo keyBufPtr .full k ∗
       ptsToUninit (keyBufPtr + keyLen) (keyCap.toNat - keyLen.toNat)) ∗
      (strDeallocOps.block keyBufPtr keyCap.toNat ∗ allocOps.pool b0 ∗
       ptsToU64 (ab 0 + 32#64) .full valPtr ∗ ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
       ins24Slot16 (ab 0 + 192#64) s192 ∗ ins24Slot16 (ab 0 + 208#64) s208 ∗
       ptsToU64 keyPtr .full keyCap ∗ ptsTo valPtr .full newValBs ∗
       ptsTo (nodePtr + BitVec.ofNat 64 (32 * idx)) .full oldValBs ∗
       ptsToUninit sretPtr 32 ∗ valHeap oldValBs vOld ∗ valHeap newValBs vNew ∗ F)) ?_
    refine ins24_wpBlk_bupd_left allocOps strDeallocOps memcmpOps plCanon cfg ab post
      11 _ _ _ _ (by decide) hUninit ?_
    prog_steps_block
    have hCapOfNat : BitVec.ofNat 64 keyCap.toNat = keyCap := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [← hPoolEq]
    refine Entails.trans (by sep_perm)
      (ins24_call_strDealloc allocOps strDeallocOps memcmpOps plCanon cfg ab
        b0 keyBufPtr keyCap.toNat hcPos _ _ _ _ _ (by simp [envGetList, hCapOfNat]) ?_)
    intro b1 hDeStep
    rw [hPoolEq]
    simp only [wpOps, wpTerm, envGetList]
    refine Entails.trans (by sep_perm)
      (hBlk12 b1 (BTreeMap24x32InsertReach.ofDealloc hcPos hDeStep))

/-! ## 4. Node Key Linear Search (`blk 3`–`blk 7`) & Tree Descent (`blk 2`, `blk 8`, `blk 9`) -/

/-- Linear search loop (`blk 3`–`blk 7`) scanning `entries[i .. entries.length)` at `nodePtr`.
    Calls `hFound idx` at `blk 10` if `entries[idx].1 = k`, or `hMiss idx` at `blk 8` if
    `k` belongs at edge `idx ≤ entries.length` with `∀ p ∈ entries.take idx, lexBytesOrder.lt p.1 k`
    and `(idx < entries.length → lexBytesOrder.lt k entries[idx].1)`. -/
theorem node_search_wp {V B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (keyPtr keyBufPtr nodePtr : BitVec 64)
    (height : Nat) (k : List (BitVec 8))
    (keyBs : List (BitVec 8)) (entries : List (List (BitVec 8) × V))
    (keysBs : List (List (BitVec 8))) (F : SepProp)
    (hEntriesLen : entries.length ≤ BTREE_CAPACITY)
    (hKeysLen : keysBs.length = entries.length)
    (hKeysAll : AllLen 24 keysBs)
    (hKeyBufPtr : AsmCore.word64OfBytesLE keyBs 8 = keyBufPtr)
    (hFound : ∀ (idx : Nat) (hidx : idx < entries.length),
      (entries[idx]'hidx).1 = k →
      (ptsTo (nodePtr + 0x168#64) .full keysBs.flatten ∗
       HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) keysBs (entries.map Prod.fst) ∗
       rustStringKeyHeap strDeallocOps.block keyBs k ∗ F) ⊢
        (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 10
          [.int .w64 keyPtr, .int .w64 keyBufPtr, .int .w64 (ab 0 + 256#64),
           .int .w64 nodePtr, .int .w64 (BitVec.ofNat 64 idx)])
    (hMiss : ∀ (idx : Nat) (_hidx : idx ≤ entries.length),
      (∀ p ∈ entries.take idx, lexBytesOrder.lt p.1 k) →
      (∀ (hlt : idx < entries.length), lexBytesOrder.lt k (entries[idx]'hlt).1) →
      (ptsTo (nodePtr + 0x168#64) .full keysBs.flatten ∗
       HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) keysBs (entries.map Prod.fst) ∗
       rustStringKeyHeap strDeallocOps.block keyBs k ∗ F) ⊢
        (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 8
          [.int .w64 keyPtr, .int .w64 keyBufPtr, .int .w64 (ab 0 + 256#64),
           .int .w64 nodePtr, .int .w64 (BitVec.ofNat 64 height),
           .int .w64 (BitVec.ofNat 64 k.length),
           .int .w64 (BitVec.ofNat 64 idx),
           .int .w64 (BitVec.ofNat 64 entries.length)]) :
    ∀ (rem i : Nat), rem = entries.length - i → i ≤ entries.length →
      (∀ p ∈ entries.take i, lexBytesOrder.lt p.1 k) →
      (ptsTo (nodePtr + 0x168#64) .full keysBs.flatten ∗
       HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) keysBs (entries.map Prod.fst) ∗
       rustStringKeyHeap strDeallocOps.block keyBs k ∗ F) ⊢
        (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 3
          [.int .w64 keyPtr,
           .int .w64 (nodePtr + 0x168#64 + BitVec.ofNat 64 (24 * i)),
           .int .w64 keyBufPtr, .int .w64 (ab 0 + 256#64),
           .int .w64 nodePtr, .int .w64 (BitVec.ofNat 64 height),
           .int .w64 (BitVec.ofNat 64 k.length),
           .int .w64 (BitVec.ofNat 64 i - 1#64),
           .int .w64 (BitVec.ofNat 64 entries.length),
           .int .w64 (BitVec.ofNat 64 (24 * rem))] := by
  intro rem
  induction rem with
  | zero =>
    intro i hrem hi hPreLt
    have hiEq : i = entries.length := by omega
    subst hiEq
    prog_steps_block
    prog_steps_block
    exact hMiss entries.length (Nat.le_refl _) hPreLt (fun hlt => False.elim (Nat.lt_irrefl _ hlt))
  | succ rem' ih =>
    intro i hrem hi hPreLt
    have hELen11 : entries.length ≤ 11 := hEntriesLen
    have hiLt : i < entries.length := by omega
    have hremNe : BitVec.ofNat 64 (24 * (rem' + 1)) ≠ 0#64 := by
      have : rem' + 1 ≤ 11 := by omega
      intro h
      have h1 := congrArg BitVec.toNat h
      simp [Nat.mod_eq_of_lt (by omega : 24 * (rem' + 1) < 2 ^ 64)] at h1
    have hremF : (BitVec.ofNat 64 (24 * (rem' + 1)) == 0#64) = false := by simp [hremNe]
    prog_steps_block
    rw [hremF]
    simp only [Bool.false_eq_true, ↓reduceIte]
    -- Focus slot `i` in `keysBs` and `HeapElemsOwn`
    let curK := (entries[i]'hiLt).1
    let curKeyBs := keysBs[i]'(by omega)
    have hCurLen : curKeyBs.length = 24 := hKeysAll curKeyBs (List.getElem_mem (by omega))
    have hKeysSplit := ptsTo_allLen_split_slot (base := nodePtr + 0x168#64)
      hKeysAll (i := i) (by omega) (by rw [hKeysLen]; omega)
    have hHeapSplit := HeapElemsOwn_split_slot
      (elemHeap := rustStringKeyHeap strDeallocOps.block)
      (bss := keysBs) (xs := entries.map Prod.fst)
      (by rw [List.length_map, hKeysLen]) (i := i) (by rw [List.length_map]; exact hiLt)
    have hMapGet : (entries.map Prod.fst)[i]'(by rw [List.length_map]; exact hiLt) = curK := by
      simp [curK]
    rw [hMapGet] at hHeapSplit
    -- Expose `min k.length curK.length` prefix of both `k` and `curK`
    let m := min k.length curK.length
    refine Entails.trans (by
      rw [hKeysSplit, hHeapSplit]
      sep_perm : _ ⊢
      rustStringKeyHeap strDeallocOps.block keyBs k ∗
      rustStringKeyHeap strDeallocOps.block curKeyBs curK ∗
      ptsTo (nodePtr + 0x168#64 + BitVec.ofNat 64 (24 * i)) .full curKeyBs ∗
      ptsTo (nodePtr + 0x168#64) .full (keysBs.take i).flatten ∗
      ptsTo (nodePtr + 0x168#64 + BitVec.ofNat 64 (24 * (i + 1))) .full (keysBs.drop (i + 1)).flatten ∗
      HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) (keysBs.take i) ((entries.map Prod.fst).take i) ∗
      HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) (keysBs.drop (i + 1)) ((entries.map Prod.fst).drop (i + 1)) ∗
      F) ?_
    refine Entails.trans (sepConj_mono
      (rustStringKeyHeap_split_prefix strDeallocOps.block keyBs k m (Nat.min_le_left ..))
      (sepConj_mono
        (rustStringKeyHeap_split_prefix strDeallocOps.block curKeyBs curK m (Nat.min_le_right ..))
        Entails.rfl)) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun kCap => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun kPtr => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun kLen => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun kRest => ?_
    refine Entails.trans (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hkBsEq, hkLenEq, hkLt, hkBnd, hkPack⟩ => ?_
    -- Pull existentials for `curK`
    refine Entails.trans (by sep_perm : _ ⊢
      (∃ₛ (cCap cPtr cLen : BitVec 64) (cRest : SepProp),
        ⌜curKeyBs = AsmCore.leBytes64 cCap ++ AsmCore.leBytes64 cPtr ++ AsmCore.leBytes64 cLen ∧
          cLen = BitVec.ofNat 64 curK.length ∧ curK.length < 2 ^ 63 ∧
          cPtr.toNat + m ≤ 2 ^ 64 ∧
          (ptsTo cPtr .full (curK.take m) ∗ cRest ⊢ rustStringKeyHeap strDeallocOps.block curKeyBs curK)⌝ ∗
        ptsTo cPtr .full (curK.take m) ∗ cRest) ∗
      (ptsTo kPtr .full (k.take m) ∗ kRest ∗
       ptsTo (nodePtr + 0x168#64 + BitVec.ofNat 64 (24 * i)) .full curKeyBs ∗
       ptsTo (nodePtr + 0x168#64) .full (keysBs.take i).flatten ∗
       ptsTo (nodePtr + 0x168#64 + BitVec.ofNat 64 (24 * (i + 1))) .full (keysBs.drop (i + 1)).flatten ∗
       HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) (keysBs.take i) ((entries.map Prod.fst).take i) ∗
       HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) (keysBs.drop (i + 1)) ((entries.map Prod.fst).drop (i + 1)) ∗
       F)) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun cCap => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun cPtr => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun cLen => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun cRest => ?_
    refine Entails.trans (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hcBsEq, hcLenEq, hcLt, hcBnd, hcPack⟩ => ?_
    have hkPtrEq : kPtr = keyBufPtr := by
      have hw : AsmCore.word64OfBytesLE keyBs 8 = kPtr := by
        rw [hkBsEq, List.append_assoc]
        simp [AtomSep.word64OfBytesLE_append_leBytes64_eight,
          AtomSep.word64OfBytesLE_append_leBytes64_zero]
      rw [← hw, hKeyBufPtr]
    subst kPtr
    have hcPtrEq : AsmCore.word64OfBytesLE curKeyBs 8 = cPtr := by
      rw [hcBsEq, List.append_assoc]
      simp [AtomSep.word64OfBytesLE_append_leBytes64_eight,
        AtomSep.word64OfBytesLE_append_leBytes64_zero]
    have hcLenWordEq : AsmCore.word64OfBytesLE curKeyBs 16 = BitVec.ofNat 64 curK.length := by
      rw [hcBsEq, ← hcLenEq]
      have hl1 : (AsmCore.leBytes64 cCap ++ AsmCore.leBytes64 cPtr).length = 16 := by
        simp [AsmCore.leBytes64]
      have hdrop : (AsmCore.leBytes64 cCap ++ AsmCore.leBytes64 cPtr ++ AsmCore.leBytes64 cLen).drop 16 =
          AsmCore.leBytes64 cLen := by
        simp [AsmCore.leBytes64]
      have htake := AtomSep.Pure.leBytes64_word64OfBytesLE
        (xs := AsmCore.leBytes64 cCap ++ AsmCore.leBytes64 cPtr ++ AsmCore.leBytes64 cLen)
        (off := 16) (by simp [AsmCore.leBytes64])
      rw [hdrop, List.take_of_length_le (by simp [AsmCore.leBytes64])] at htake
      have := congrArg (fun bs => AsmCore.word64OfBytesLE bs 0) htake
      simpa [AtomSep.Pure.word64OfBytesLE_leBytes64] using this
    -- Split `curKeyBs` into 3 × u64 so `blk 4` can load `cPtr` at `+8` and `cLen` at `+8+8`
    have hCur16 : (nodePtr + 0x168#64 + BitVec.ofNat 64 (24 * i)) + 16#64 =
        ((nodePtr + 0x168#64 + BitVec.ofNat 64 (24 * i)) + 8#64) + 8#64 := by bv_omega
    rw [ptsTo_24_split_u64_u64_u64 hCurLen, hcPtrEq, hcLenWordEq, hCur16]
    prog_steps_block
    -- Compute `min(kLen, curKLen)` for the `memcmp` call
    have hMinSel :
        (if BitVec.ult (BitVec.ofNat 64 k.length) (BitVec.ofNat 64 curK.length)
         then BitVec.ofNat 64 k.length
         else BitVec.ofNat 64 curK.length) = BitVec.ofNat 64 (k.take m).length := by
      have hml : (k.take m).length = m := by simp [m, Nat.min_le_left]
      rw [hml]
      have hult : BitVec.ult (BitVec.ofNat 64 k.length) (BitVec.ofNat 64 curK.length) =
          decide (k.length < curK.length) := by
        simp [BitVec.ult, Nat.mod_eq_of_lt (by omega : k.length < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : curK.length < 2 ^ 64)]
      rw [hult]
      by_cases hlt : k.length < curK.length
      · simp [hlt, m, Nat.min_eq_left (Nat.le_of_lt hlt)]
      · simp [hlt, m, Nat.min_eq_right (Nat.le_of_not_lt hlt)]
    have hmEqLen : (k.take m).length = (curK.take m).length := by
      simp [m]
    have hmLt : (k.take m).length < 2 ^ 63 := by simp [m]; omega
    have hkBnd' : keyBufPtr.toNat + (k.take m).length ≤ 2 ^ 64 := by
      rw [List.length_take, Nat.min_eq_left (Nat.min_le_left ..)]; exact hkBnd
    have hcBnd' : cPtr.toNat + (k.take m).length ≤ 2 ^ 64 := by
      rw [List.length_take, Nat.min_eq_left (Nat.min_le_left ..)]; exact hcBnd
    refine Entails.trans (by sep_perm)
      (ins24_call_memcmp allocOps strDeallocOps memcmpOps plCanon cfg ab
        keyBufPtr cPtr .full .full (k.take m) (curK.take m) _ _ _ _ _
        (by simp [envGetList, hMinSel]) hmEqLen hmLt hkBnd' hcBnd' ?_)
    intro ret0
    dsimp only
    intro h0 hLt hGt
    -- Re-pack `curKeyBs` and both `rustStringKeyHeap`s before branching
    have hRepack :
        (ptsTo keyBufPtr .full (k.take m) ∗ ptsTo cPtr .full (curK.take m) ∗
         kRest ∗ cRest ∗
         ptsToU64 (nodePtr + 0x168#64 + BitVec.ofNat 64 (24 * i)) .full (AsmCore.word64OfBytesLE curKeyBs 0) ∗
         ptsToU64 ((nodePtr + 0x168#64 + BitVec.ofNat 64 (24 * i)) + 8#64) .full cPtr ∗
         ptsToU64 (((nodePtr + 0x168#64 + BitVec.ofNat 64 (24 * i)) + 8#64) + 8#64) .full (BitVec.ofNat 64 curK.length) ∗
         ptsTo (nodePtr + 0x168#64) .full (keysBs.take i).flatten ∗
         ptsTo (nodePtr + 0x168#64 + BitVec.ofNat 64 (24 * (i + 1))) .full (keysBs.drop (i + 1)).flatten ∗
         HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) (keysBs.take i) ((entries.map Prod.fst).take i) ∗
         HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) (keysBs.drop (i + 1)) ((entries.map Prod.fst).drop (i + 1)) ∗
         F) ⊢
        (ptsTo (nodePtr + 0x168#64) .full keysBs.flatten ∗
         HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) keysBs (entries.map Prod.fst) ∗
         rustStringKeyHeap strDeallocOps.block keyBs k ∗ F) := by
      have hCurRe :
          (ptsToU64 (nodePtr + 0x168#64 + BitVec.ofNat 64 (24 * i)) .full (AsmCore.word64OfBytesLE curKeyBs 0) ∗
           ptsToU64 ((nodePtr + 0x168#64 + BitVec.ofNat 64 (24 * i)) + 8#64) .full cPtr ∗
           ptsToU64 (((nodePtr + 0x168#64 + BitVec.ofNat 64 (24 * i)) + 8#64) + 8#64) .full (BitVec.ofNat 64 curK.length)) =
          ptsTo (nodePtr + 0x168#64 + BitVec.ofNat 64 (24 * i)) .full curKeyBs := by
        rw [ptsTo_24_split_u64_u64_u64 hCurLen, hcPtrEq, hcLenWordEq, hCur16]
      refine Entails.trans (by
        rw [← hCurRe]; sep_perm : _ ⊢
        (ptsTo keyBufPtr .full (k.take m) ∗ kRest) ∗
        (ptsTo cPtr .full (curK.take m) ∗ cRest) ∗
        (ptsTo (nodePtr + 0x168#64) .full (keysBs.take i).flatten ∗
         ptsTo (nodePtr + 0x168#64 + BitVec.ofNat 64 (24 * i)) .full curKeyBs ∗
         ptsTo (nodePtr + 0x168#64 + BitVec.ofNat 64 (24 * (i + 1))) .full (keysBs.drop (i + 1)).flatten) ∗
        HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) (keysBs.take i) ((entries.map Prod.fst).take i) ∗
        HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) (keysBs.drop (i + 1)) ((entries.map Prod.fst).drop (i + 1)) ∗
        F) ?_
      refine Entails.trans (sepConj_mono hkPack (sepConj_mono hcPack Entails.rfl)) ?_
      rw [← hKeysSplit]
      refine Entails.trans (by sep_perm : _ ⊢
        ptsTo (nodePtr + 0x168#64) .full keysBs.flatten ∗
        (HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) (keysBs.take i) ((entries.map Prod.fst).take i) ∗
         rustStringKeyHeap strDeallocOps.block curKeyBs curK ∗
         HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) (keysBs.drop (i + 1)) ((entries.map Prod.fst).drop (i + 1))) ∗
        rustStringKeyHeap strDeallocOps.block keyBs k ∗ F) ?_
      rw [← hHeapSplit]; exact Entails.rfl
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo keyBufPtr .full (k.take m) ∗ ptsTo cPtr .full (curK.take m) ∗
       kRest ∗ cRest ∗
       ptsToU64 (nodePtr + 0x168#64 + BitVec.ofNat 64 (24 * i)) .full (AsmCore.word64OfBytesLE curKeyBs 0) ∗
       ptsToU64 ((nodePtr + 0x168#64 + BitVec.ofNat 64 (24 * i)) + 8#64) .full cPtr ∗
       ptsToU64 (((nodePtr + 0x168#64 + BitVec.ofNat 64 (24 * i)) + 8#64) + 8#64) .full (BitVec.ofNat 64 curK.length) ∗
       ptsTo (nodePtr + 0x168#64) .full (keysBs.take i).flatten ∗
       ptsTo (nodePtr + 0x168#64 + BitVec.ofNat 64 (24 * (i + 1))) .full (keysBs.drop (i + 1)).flatten ∗
       HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) (keysBs.take i) ((entries.map Prod.fst).take i) ∗
       HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) (keysBs.drop (i + 1)) ((entries.map Prod.fst).drop (i + 1)) ∗
       F)) ?_
    refine Entails.trans hRepack ?_
    prog_steps_block
    have hCode := btree_str_cmp_code_v5 k curK ret0 hkLt hcLt h0 hLt hGt
    cases hCmp : lexBytesCmp k curK with
    | gt =>
      have h1 := hCode.1 hCmp
      rw [h1]
      simp only [BEq.rfl, ↓reduceIte]
      have hIdxStep : BitVec.ofNat 64 i = BitVec.ofNat 64 (i + 1) - 1#64 := by bv_omega
      have hCurStep : (nodePtr + 0x168#64 + BitVec.ofNat 64 (24 * i)) + 24#64 =
          nodePtr + 0x168#64 + BitVec.ofNat 64 (24 * (i + 1)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * i + 24 = 24 * (i + 1) by omega]
      have hRemStep : BitVec.ofNat 64 (24 * (rem' + 1)) - 24#64 = BitVec.ofNat 64 (24 * rem') := by
        have : rem' + 1 ≤ 11 := by omega
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : 24 * (rem' + 1) < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 24 * rem' < 2 ^ 64)]
        omega
      rw [hIdxStep, hCurStep, hRemStep]
      have hPreSucc : ∀ p ∈ entries.take (i + 1), lexBytesOrder.lt p.1 k := by
        intro p hp
        rw [List.take_succ_eq_append_getElem hiLt, List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact hPreLt p hp
        · rw [lexBytesOrder_lt_iff]
          exact (lexBytesCmp_antisymm k curK).mp hCmp
      exact ih (i + 1) (by omega) (by omega) hPreSucc
    | eq =>
      have h0' := hCode.2.1 hCmp
      rw [h0']
      simp only [show (0#32 == 1#32) = false by decide, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      prog_steps_block
      have hkEq : curK = k := ((lexBytesCmp_eq_iff k curK).mp hCmp).symm
      exact hFound i hiLt hkEq
    | lt =>
      have hff := hCode.2.2 hCmp
      rw [hff]
      simp only [show (0xff#32 == 1#32) = false by decide, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      exact hMiss i (Nat.le_of_lt hiLt) hPreLt (fun _ => (lexBytesOrder_lt_iff k curK).mpr hCmp)

/-! ## 5. Descent Loop (`blk 2` → `blk 3`..`blk 8` → `blk 9`/`blk 20`) -/

theorem lookupList_mem_of_sorted {K V : Type} (ord : StrictOrder K) :
    ∀ {xs : List (K × V)} {k : K} {v : V},
      IsStrictSorted ord (xs.map Prod.fst) → (k, v) ∈ xs → lookupList ord xs k = some v
  | [], _, _, _, hmem => by simp at hmem
  | (k', v') :: rest, k, v, hsort, hmem => by
    simp only [List.map_cons, IsStrictSorted] at hsort
    cases hsort with
    | cons hall hrestSort =>
      simp only [List.mem_cons, Prod.mk.injEq] at hmem
      simp only [lookupList]
      rcases hmem with ⟨rfl, rfl⟩ | hrest
      · rw [ord.cmp_refl]; simp
      · have hlt : ord.lt k' k := hall k (List.mem_map.mpr ⟨(k, v), hrest, rfl⟩)
        have hgt : ord.cmp k k' = .gt := (ord.gt_iff_lt k k').mpr hlt
        rw [hgt]; simp
        exact lookupList_mem_of_sorted ord hrestSort hrest

end VerifiedLibraries.RustStd.BTreeMap
