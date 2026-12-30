/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortPairDefs
public import VerifiedLibraries.RustStd.Generated.Sort.QuicksortU32U32Decomp
public import VerifiedLibraries.RustStd.Proofs.Sort.QuicksortU32U32Net
import VerifiedLibraries.RustStd.Proofs.Sort.QuicksortU32U32Sort9
import VerifiedLibraries.RustStd.Proofs.Sort.QuicksortU32U32Sort13Init
import VerifiedLibraries.RustStd.Proofs.Sort.QuicksortU32U32Sort13Mid
import VerifiedLibraries.RustStd.Proofs.Sort.QuicksortU32U32Sort13Tail

/-! # `small_sort_network` & Shared Helpers for `quicksort<(u32, u32)>` (ProofLib V5)
Proves the self-contained small-sort path (`blk 1..68`) of
`core::slice::sort::unstable::quicksort::quicksort<(u32, u32)>` in ProofLib V5 `BufReaches`,
assembling the parallel branchless sorting-network leaves (`Sort9`, `Sort13Init`, `Sort13Mid`,
`Sort13Tail`) with `insertion_sort_shift_left` (`blk 46..68`), `onePass_ok`, and
`smallSortHalves_ok` for `QuicksortU32U32.lean`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort.QuicksortU32U32

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Generated.Sort.QuicksortU32U32Decomp

/-- Inner sift loop (`blk 66..68, 64..65, 54..55` → `blk 56`) in `BufReaches`. -/
private theorem siftLeft_ok
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {vBase : BitVec 64} {totalLen baseOff curLen i : Nat} {bsPre bsPost : List (BitVec 8)}
    {orig : List (BitVec 64)} {key : BitVec 64} {sp : List (Option (BitVec 32))}
    {p0 p1 totBv c16 mid midPtr : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    (hlen64 : 8 * curLen < 2 ^ 64)
    (h56 : ∀ xs' m',
      xs'.length = orig.length → List.Perm xs' orig →
      List.Pairwise u32PairLe ((xs'.take (i + 1)).map unpack64) →
      NetInv (ab 0) vBase totalLen baseOff curLen bsPre bsPost xs' sp m' →
      BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 56
        [.int .w64 p0, .int .w64 p1, .int .w64 (sliceBase vBase baseOff), .int .w64 totBv,
         .int .w64 vBase, .int .w64 c16, .int .w64 mid, .int .w64 midPtr,
         .int .w64 (BitVec.ofNat 64 (8 * i)),
         .int .w64 (sliceBase vBase baseOff + BitVec.ofNat 64 (8 * i)),
         .int .w64 (sliceBase vBase baseOff + BitVec.ofNat 64 (8 * curLen))] [] m') :
    ∀ j xs m, 1 ≤ j → InsSiftInv orig xs i j key →
      NetInv (ab 0) vBase totalLen baseOff curLen bsPre bsPost xs sp m →
      BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 66
        [.int .w64 p0, .int .w64 p1, .int .w64 (sliceBase vBase baseOff), .int .w64 totBv,
         .int .w64 vBase, .int .w64 c16, .int .w64 ((key.truncate 32).zeroExtend 64),
         .int .w64 mid, .int .w64 midPtr,
         .int .w64 (BitVec.ofNat 64 (8 * i)),
         .int .w64 (sliceBase vBase baseOff + BitVec.ofNat 64 (8 * i)),
         .int .w64 (sliceBase vBase baseOff + BitVec.ofNat 64 (8 * curLen)),
         .int .w64 (((key >>> 32).truncate 32).zeroExtend 64),
         .int .w64 (sliceBase vBase baseOff + BitVec.ofNat 64 (8 * j)),
         .int .w64 (BitVec.ofNat 64 (8 * (j + 1)))] [] m := by
  let curPtr := sliceBase vBase baseOff
  have h55 : ∀ j xs m, j < curLen → InsSiftInv orig xs i j key →
      (j = 0 ∨ u32PairLe (unpack64 (xs.getD (j - 1) 0#64)) (unpack64 key)) →
      NetInv (ab 0) vBase totalLen baseOff curLen bsPre bsPost xs sp m →
      BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 55
        [.int .w64 p0, .int .w64 p1, .int .w64 curPtr, .int .w64 totBv,
         .int .w64 vBase, .int .w64 c16, .int .w64 ((key.truncate 32).zeroExtend 64),
         .int .w64 mid, .int .w64 midPtr,
         .int .w64 (BitVec.ofNat 64 (8 * i)),
         .int .w64 (curPtr + BitVec.ofNat 64 (8 * i)),
         .int .w64 (curPtr + BitVec.ofNat 64 (8 * curLen)),
         .int .w64 (((key >>> 32).truncate 32).zeroExtend 64),
         .int .w64 (curPtr + BitVec.ofNat 64 (8 * j))] [] m := by
    intro j xs m hjc hs hle hinv
    buf_enter; buf_pure
    refine hinv.store_arr64 (i := j) (v := key) (by rfl) ?_ hjc fun m' hinv' => ?_
    · change Val.int .w64 ((key.truncate 32).zeroExtend 64 ||| (((key >>> 32).truncate 32).zeroExtend 64 <<< 32)) = .int .w64 key
      congr 1; bv_solve
    buf_pure
    have ⟨hl, hp, hso⟩ := insSiftInv_finish hs hle
    exact h56 (xs.set j key) m' hl hp hso hinv'
  intro j; induction j with
  | zero => intro _ _ hj; omega
  | succ j' ih =>
    intro xs m _ hs hinv
    have hxsLen : xs.length = curLen := by obtain ⟨_, _, _, _, _, _, _, hxl, _⟩ := hinv; exact hxl
    have hj1lt : j' + 1 < curLen := by have := hs.2.1; have := hs.2.2.1; omega
    have h65 : u32PairLt (unpack64 key) (unpack64 (xs.getD j' 0#64)) →
        BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 65
          [.int .w64 p0, .int .w64 p1, .int .w64 curPtr, .int .w64 totBv,
           .int .w64 vBase, .int .w64 c16, .int .w64 ((key.truncate 32).zeroExtend 64),
           .int .w64 mid, .int .w64 midPtr,
           .int .w64 (BitVec.ofNat 64 (8 * i)),
           .int .w64 (curPtr + BitVec.ofNat 64 (8 * i)),
           .int .w64 (curPtr + BitVec.ofNat 64 (8 * curLen)),
           .int .w64 (((key >>> 32).truncate 32).zeroExtend 64),
           .int .w64 (curPtr + BitVec.ofNat 64 (8 * (j' + 1))),
           .int .w64 (curPtr + BitVec.ofNat 64 (8 * (j' + 2))),
           .int .w64 (BitVec.ofNat 64 (8 * (j' + 2)))] [] m := by
      intro hlt
      buf_enter; buf_pure
      refine hinv.load_arr64 (i := j') (by exact bv_addr_sub16 curPtr (by omega)) (by omega) rfl ?_
      buf_pure
      refine hinv.store_arr64 (i := j' + 1) (v := xs.getD j' 0#64) (by exact bv_addr_sub8 curPtr (by omega)) rfl hj1lt fun m1 hinv1 => ?_
      buf_pure
      have hsub1 : BitVec.ofNat 64 (8 * (j' + 2)) - 8#64 = BitVec.ofNat 64 (8 * (j' + 1)) := bv_ofNat_8_sub8 (by omega)
      have hsub2 : curPtr + BitVec.ofNat 64 (8 * (j' + 1)) - 8#64 = curPtr + BitVec.ofNat 64 (8 * j') := bv_addr_sub8_sub curPtr (by omega)
      rw [hsub1, hsub2]
      have hcmp : (BitVec.ofNat 64 (8 * (j' + 1)) == 8#64) = decide (j' = 0) := by
        by_cases hjz : j' = 0
        · subst hjz; simp
        · simp only [hjz, decide_false, beq_eq_false_iff_ne]
          intro heq; have := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * (j' + 1) < 2 ^ 64)] at this
          omega
      rw [hcmp]
      have hs' := insSiftInv_step hs (by omega) hlt
      by_cases hjz : j' = 0
      · subst hjz; simp only [decide_true, ↓reduceIte]
        buf_enter; buf_pure
        simpa using h55 0 (xs.set 1 (xs.getD 0 0#64)) m1 (by omega) hs' (Or.inl rfl) hinv1
      · simp only [hjz, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ih (xs.set (j' + 1) (xs.getD j' 0#64)) m1 (by omega) hs' hinv1
    -- Step B66
    buf_enter; buf_pure
    have hadd66 : curPtr + BitVec.ofNat 64 (8 * (j' + 2)) + 18446744073709551600#64 = curPtr + BitVec.ofNat 64 (8 * j') :=
      bv_addr_sub16 curPtr (by omega)
    refine hinv.load_arr32_lo (i := j') hadd66 (by omega) rfl ?_
    buf_pure
    split
    · rename_i heq
      have heq' : key.truncate 32 = (xs.getD j' 0#64).truncate 32 := beq_iff_eq.mp heq
      -- B64: compare hi32
      buf_enter; buf_pure
      refine hinv.load_arr32_hi (i := j') (by exact bv_addr_sub12 curPtr (by omega)) (by omega) rfl ?_
      buf_pure
      rw [BitVec.ule_eq_decide, toNat_zeroExtend_32_64, toNat_zeroExtend_32_64]
      split
      · rename_i hge
        have hle : (((xs.getD j' 0#64) >>> 32).truncate 32).toNat ≤ ((key >>> 32).truncate 32).toNat := by simpa using hge
        exact h55 (j' + 1) xs m hj1lt hs (Or.inr (u32PairLe_of_lo_eq_hi_le heq'.symm hle)) hinv
      · rename_i hlt
        have hlt' : ((key >>> 32).truncate 32).toNat < (((xs.getD j' 0#64) >>> 32).truncate 32).toNat := by
          simp only [decide_eq_true_eq] at hlt; omega
        exact h65 (u32PairLt_of_lo_eq_hi_lt heq' hlt')
    · rename_i hne
      have hne' : key.truncate 32 ≠ (xs.getD j' 0#64).truncate 32 := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hne)
      -- B67: compare lo32 <
      buf_enter; buf_pure
      simp only [BitVec.ult_eq_decide]
      split
      · rename_i hlt
        have hlt' : (key.truncate 32).toNat < ((xs.getD j' 0#64).truncate 32).toNat := by simpa using hlt
        exact h65 (u32PairLt_of_lo_lt hlt')
      · rename_i hge
        have hlt' : ((xs.getD j' 0#64).truncate 32).toNat < (key.truncate 32).toNat := by
          simp only [decide_eq_true_eq] at hge
          have : (key.truncate 32).toNat ≠ ((xs.getD j' 0#64).truncate 32).toNat := fun h => hne' (BitVec.eq_of_toNat_eq h)
          omega
        -- B68 -> B55
        buf_enter; buf_pure
        rw [bv_addr_sub8_sub curPtr (by omega)]
        exact h55 (j' + 1) xs m hj1lt hs (Or.inr (u32PairLe_of_lo_lt hlt')) hinv

/-- Full `insertion_sort_shift_left` (`blk 49, 53..68` → `blk 50`) in `BufReaches`. -/
private theorem insertionSortU32_ok
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {vBase : BitVec 64} {totalLen baseOff curLen presorted : Nat} {bsPre bsPost : List (BitVec 8)}
    {xs0 : List (BitVec 64)} {sp : List (Option (BitVec 32))} {m0 : BufMem}
    {p0 p1 totBv c16 mid midPtr : BitVec 64} {eqFl : Bool}
    {Stop : StepOutcome → BufMem → Prop}
    (hpre1 : 1 ≤ presorted) (hpreLe : presorted ≤ curLen) (hlen64 : 8 * curLen < 2 ^ 64)
    (heqFl : eqFl = decide (presorted = curLen))
    (hsort0 : List.Pairwise u32PairLe ((xs0.take presorted).map unpack64))
    (hinv0 : NetInv (ab 0) vBase totalLen baseOff curLen bsPre bsPost xs0 sp m0)
    (h50 : ∀ xs' m',
      xs'.length = curLen → List.Perm xs' xs0 → List.Pairwise u32PairLe (xs'.map unpack64) →
      NetInv (ab 0) vBase totalLen baseOff curLen bsPre bsPost xs' sp m' →
      BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 50
        [.int .w64 p0, .int .w64 p1, .int .w64 (sliceBase vBase baseOff), .int .w64 totBv,
         .int .w64 vBase, .int .w64 c16, .int .w64 mid, .int .w64 midPtr] [] m') :
    BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 49
      [.int .w64 p0, .int .w64 p1, .int .w64 (sliceBase vBase baseOff), .int .w64 totBv,
       .int .w64 vBase, .int .w64 c16, .int .w64 (BitVec.ofNat 64 curLen), .int .w64 mid,
       .int .w64 midPtr, .int .w64 (BitVec.ofNat 64 presorted), .bool eqFl] [] m0 := by
  let curPtr := sliceBase vBase baseOff
  have hxs0len : xs0.length = curLen := by obtain ⟨_, _, _, _, _, _, _, hxl, _⟩ := hinv0; exact hxl
  buf_enter; buf_pure
  rw [heqFl]
  by_cases hdone : presorted = curLen
  · subst presorted; simp only [decide_true, ↓reduceIte]
    have ht : xs0.take curLen = xs0 := List.take_of_length_le (by omega)
    rw [ht] at hsort0
    exact h50 xs0 m0 hxs0len (List.Perm.refl _) hsort0 hinv0
  · simp only [hdone, decide_false, Bool.false_eq_true, ↓reduceIte]
    -- B53 -> B57
    buf_enter; buf_pure
    rw [bv_ofNat_shl3 (by omega), bv_ofNat_shl3 hlen64]
    suffices hloop : ∀ rem i xs m, rem = curLen - i → 1 ≤ i → i < curLen →
        xs.length = curLen → List.Perm xs xs0 →
        List.Pairwise u32PairLe ((xs.take i).map unpack64) →
        NetInv (ab 0) vBase totalLen baseOff curLen bsPre bsPost xs sp m →
        BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 57
          [.int .w64 p0, .int .w64 p1, .int .w64 curPtr, .int .w64 totBv,
           .int .w64 vBase, .int .w64 c16, .int .w64 mid, .int .w64 midPtr,
           .int .w64 (BitVec.ofNat 64 (8 * i)),
           .int .w64 (curPtr + BitVec.ofNat 64 (8 * i)),
           .int .w64 (curPtr + BitVec.ofNat 64 (8 * curLen))] [] m from
      hloop (curLen - presorted) presorted xs0 m0 rfl hpre1 (by omega) hxs0len (List.Perm.refl _) hsort0 hinv0
    intro rem; induction rem with
    | zero => intro i _ _ hrem _ hi; omega
    | succ rem' ih =>
      intro i xs m hrem hi1 hi hxl hperm hsort hinv
      have h56 : ∀ xs' m',
          xs'.length = xs0.length → List.Perm xs' xs0 →
          List.Pairwise u32PairLe ((xs'.take (i + 1)).map unpack64) →
          NetInv (ab 0) vBase totalLen baseOff curLen bsPre bsPost xs' sp m' →
          BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 56
            [.int .w64 p0, .int .w64 p1, .int .w64 curPtr, .int .w64 totBv,
             .int .w64 vBase, .int .w64 c16, .int .w64 mid, .int .w64 midPtr,
             .int .w64 (BitVec.ofNat 64 (8 * i)),
             .int .w64 (curPtr + BitVec.ofNat 64 (8 * i)),
             .int .w64 (curPtr + BitVec.ofNat 64 (8 * curLen))] [] m' := by
        intro xs' m' hxl' hp' hs' hinv'
        buf_enter; buf_pure
        rw [bv_addr_off_add curPtr (8 * i) 8]
        have h8add : 8 * i + 8 = 8 * (i + 1) := by omega
        have h8addBv : BitVec.ofNat 64 (8 * i) + 8#64 = BitVec.ofNat 64 (8 * (i + 1)) := by
          rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 1
        rw [h8add, h8addBv, bv_eq_of_add_ofNat_eq (by omega) hlen64]
        by_cases hend : i + 1 = curLen
        · have heq : 8 * (i + 1) = 8 * curLen := by omega
          simp only [heq, decide_true, ↓reduceIte]
          have ht : xs'.take (i + 1) = xs' := List.take_of_length_le (by omega)
          rw [ht] at hs'
          exact h50 xs' m' (by omega) hp' hs' hinv'
        · have hne : 8 * (i + 1) ≠ 8 * curLen := by omega
          simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact ih (i + 1) xs' m' (by omega) (by omega) (by omega) (by omega) hp' hs' hinv'
      have h62 : u32PairLt (unpack64 (xs.getD i 0#64)) (unpack64 (xs.getD (i - 1) 0#64)) →
          BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 62
            [.int .w64 p0, .int .w64 p1, .int .w64 curPtr, .int .w64 totBv,
             .int .w64 vBase, .int .w64 c16, .int .w64 (((xs.getD i 0#64).truncate 32).zeroExtend 64),
             .int .w64 mid, .int .w64 midPtr,
             .int .w64 (BitVec.ofNat 64 (8 * i)),
             .int .w64 (curPtr + BitVec.ofNat 64 (8 * i)),
             .int .w64 (curPtr + BitVec.ofNat 64 (8 * curLen)),
             .int .w64 ((((xs.getD i 0#64) >>> 32).truncate 32).zeroExtend 64),
             .int .w64 (curPtr + BitVec.ofNat 64 (8 * (i - 1)))] [] m := by
        intro hlt
        buf_enter; buf_pure
        refine hinv.load_arr64 (i := i - 1) (by exact bv_addr_sub8 curPtr hi1) (by omega) rfl ?_
        buf_pure
        refine hinv.store_arr64 (i := i) (v := xs.getD (i - 1) 0#64) (by rfl) rfl hi fun m1 hinv1 => ?_
        buf_pure
        have hcur0 : curPtr = curPtr + BitVec.ofNat 64 0 := by simp
        have hcmp : (curPtr + BitVec.ofNat 64 (8 * (i - 1)) == curPtr) = decide (i = 1) := by
          conv => lhs; arg 2; rw [hcur0]
          rw [bv_eq_of_add_ofNat_eq (by omega) (by omega)]
          by_cases h1 : i = 1 <;> simp [h1] <;> omega
        rw [hcmp]
        have hs0 := insSiftInv_init (by omega) hperm hi1 (by omega) hsort hlt
        by_cases hi_eq1 : i = 1
        · have hdec : decide (i = 1) = true := decide_eq_true hi_eq1
          simp only [hdec, ↓reduceIte]
          -- B55 writes key at curPtr
          buf_enter; buf_pure
          refine hinv1.store_arr64 (i := 0) (v := xs.getD i 0#64)
            (by change curPtr = sliceBase vBase baseOff + BitVec.ofNat 64 (8 * 0); simp [curPtr]) ?_ (by omega) fun m2 hinv2 => ?_
          · change Val.int .w64 (((xs.getD i 0#64).truncate 32).zeroExtend 64 |||
                ((((xs.getD i 0#64) >>> 32).truncate 32).zeroExtend 64 <<< 32)) = .int .w64 (xs.getD i 0#64)
            congr 1; bv_solve
          buf_pure
          have hs0' : InsSiftInv xs0 (xs.set i (xs.getD (i - 1) 0#64)) i 0 (xs.getD i 0#64) := by
            have heq : InsSiftInv xs0 (xs.set i (xs.getD (i - 1) 0#64)) i (i - 1) (xs.getD i 0#64) =
                InsSiftInv xs0 (xs.set i (xs.getD (i - 1) 0#64)) i 0 (xs.getD i 0#64) := by
              congr 1; omega
            exact heq ▸ hs0
          have ⟨hl, hp, hso⟩ := insSiftInv_finish hs0' (Or.inl rfl)
          exact h56 _ m2 hl hp hso hinv2
        · simp only [hi_eq1, decide_false, Bool.false_eq_true, ↓reduceIte]
          -- B63 -> B66
          buf_enter; buf_pure
          have hsub : i - 1 + 1 = i := by omega
          have := siftLeft_ok (orig := xs0) (i := i) (key := xs.getD i 0#64) hlen64 h56
            (i - 1) (xs.set i (xs.getD (i - 1) 0#64)) m1 (by omega) hs0 hinv1
          rwa [hsub] at this
      -- Step B57
      buf_enter; buf_pure
      refine hinv.load_arr32_lo (i := i) (by rfl) hi rfl ?_
      buf_pure
      refine hinv.load_arr32_lo (i := i - 1) (by exact bv_addr_sub8 curPtr hi1) (by omega) rfl ?_
      buf_pure
      split
      · rename_i hne
        -- B60: lo32 unequal -> compare lo32
        have hne' : (xs.getD i 0#64).truncate 32 ≠ (xs.getD (i - 1) 0#64).truncate 32 := by
          simpa [bne] using hne
        buf_enter; buf_pure
        simp only [BitVec.ule_eq_decide]
        split
        · rename_i hge
          have hlt' : ((xs.getD (i - 1) 0#64).truncate 32).toNat < ((xs.getD i 0#64).truncate 32).toNat := by
            have hle : ((xs.getD (i - 1) 0#64).truncate 32).toNat ≤ ((xs.getD i 0#64).truncate 32).toNat := by simpa using hge
            have : ((xs.getD i 0#64).truncate 32).toNat ≠ ((xs.getD (i - 1) 0#64).truncate 32).toNat :=
              fun h => hne' (BitVec.eq_of_toNat_eq h)
            omega
          exact h56 xs m (by omega) hperm (pairwise_take_succ_of_le hi1 (by omega) hsort (u32PairLe_of_lo_lt hlt')) hinv
        · rename_i hlt
          have hlt' : ((xs.getD i 0#64).truncate 32).toNat < ((xs.getD (i - 1) 0#64).truncate 32).toNat := by
            simp only [decide_eq_true_eq] at hlt; omega
          -- B61: load hi32 of key -> B62
          buf_enter; buf_pure
          have hadd4 : (curPtr + BitVec.ofNat 64 (8 * i)) + 4#64 = curPtr + BitVec.ofNat 64 (8 * i + 4) :=
            bv_addr_off_add curPtr (8 * i) 4
          refine hinv.load_arr32_hi (i := i) hadd4 hi rfl ?_
          buf_pure
          rw [bv_addr_sub8 curPtr hi1]
          exact h62 (u32PairLt_of_lo_lt hlt')
      · rename_i heq
        -- B58: lo32 equal -> compare hi32
        have heq' : (xs.getD i 0#64).truncate 32 = (xs.getD (i - 1) 0#64).truncate 32 := by
          simpa [bne] using heq
        buf_enter; buf_pure
        have hadd4 : (curPtr + BitVec.ofNat 64 (8 * i)) + 4#64 = curPtr + BitVec.ofNat 64 (8 * i + 4) :=
          bv_addr_off_add curPtr (8 * i) 4
        refine hinv.load_arr32_hi (i := i) hadd4 hi rfl ?_
        buf_pure
        refine hinv.load_arr32_hi (i := i - 1) (by exact bv_addr_sub4 curPtr hi1) (by omega) rfl ?_
        buf_pure
        rw [BitVec.ule_eq_decide, toNat_zeroExtend_32_64, toNat_zeroExtend_32_64]
        split
        · rename_i hge
          have hle : (((xs.getD (i - 1) 0#64) >>> 32).truncate 32).toNat ≤ (((xs.getD i 0#64) >>> 32).truncate 32).toNat := by
            simpa using hge
          exact h56 xs m (by omega) hperm
            (pairwise_take_succ_of_le hi1 (by omega) hsort (u32PairLe_of_lo_eq_hi_le heq'.symm hle)) hinv
        · rename_i hlt
          have hlt' : (((xs.getD i 0#64) >>> 32).truncate 32).toNat < (((xs.getD (i - 1) 0#64) >>> 32).truncate 32).toNat := by
            simp only [decide_eq_true_eq] at hlt; omega
          -- B59 -> B62
          buf_enter; buf_pure
          rw [bv_addr_sub8 curPtr hi1]
          exact h62 (u32PairLt_of_lo_eq_hi_lt heq' hlt')


private theorem sort13_ok
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {vBase : BitVec 64} {totalLen baseOff : Nat} {bsPre bsPost : List (BitVec 8)}
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : BitVec 64} {m : BufMem}
    {midPtr mid totBv curLen : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    (hinv : NetInv (ab 0) vBase totalLen baseOff 13 bsPre bsPost
      [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12] (spB2 midPtr vBase mid totBv) m)
    (h46 : ∀ v0 v1 sp' m',
      NetInv (ab 0) vBase totalLen baseOff 13 bsPre bsPost
        (applyNet64 sort13Net [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12]) sp' m' →
      SpB2Ok sp' midPtr vBase mid totBv →
      sp'.getD 44 none = some (curLen.truncate 32) →
      sp'.getD 45 none = some ((curLen >>> 32).truncate 32) →
      BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 46
        [.int .w64 v0, .int .w64 v1, .int .w64 (sliceBase vBase baseOff), .int .w64 totBv,
         .int .w64 vBase, .int .w64 16#64, .int .w64 midPtr, .int .w64 13#64] [] m') :
    BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 4
      [.int .w64 (sliceBase vBase baseOff), .int .w64 16#64, .int .w64 curLen] [] m := by
  refine sort13_part1 hinv fun y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 fl m1 hA hfl hinv1 => ?_
  refine sort13_part2 hfl hinv1 fun z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 h9 h4 h1 h3 h2 h0 m2 hB hh9 hh4 hh1 hh3 hh2 hh0 hinv2 => ?_
  refine sort13_part3 hh9 hh4 hh1 hh3 hh2 hh0 hinv2 fun w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 k6 k1 k0 s12 s18 s22 s24 s15 m3 hC hk6 hk1 hk0 hinv3 => ?_
  refine sort13_part4 hk6 hk1 hk0 hinv3 fun v0 v1 sp' m' hinv4 hsp h44 h45 => ?_
  have hinv' : NetInv (ab 0) vBase totalLen baseOff 13 bsPre bsPost
      (applyNet64 sort13Net [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12]) sp' m' := by
    rw [sort13Net_eq_append, applyNet64_append, applyNet64_append, applyNet64_append, ← hA, ← hB, ← hC]
    exact hinv4
  exact h46 v0 v1 sp' m' hinv' hsp h44 h45

/-! ## Section 6: `onePass_ok` (`B3 → B50`) & Public `smallSortHalves_ok` (`B1 → B124 / B113`) -/

private theorem sliceBase_zero (vBase : BitVec 64) : sliceBase vBase 0 = vBase := by
  simp [sliceBase]

private theorem word64OfBytesLE_drop_eq {bs : List (BitVec 8)} {a b : Nat} :
    Arm64.word64OfBytesLE (bs.drop a) b = Arm64.word64OfBytesLE bs (a + b) := by
  unfold Arm64.word64OfBytesLE Arm64.word32OfBytesLE
  have hg : ∀ d, (bs.drop a).getD (b + d) 0#8 = bs.getD (a + b + d) 0#8 := fun d => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getD_eq_getElem?_getD]; congr 2; omega
  have h0 : (bs.drop a).getD b 0#8 = bs.getD (a + b) 0#8 := by
    have := hg 0; simp only [Nat.add_zero] at this; exact this
  have h4 : (bs.drop a).getD (b + 4) 0#8 = bs.getD (a + b + 4) 0#8 := hg 4
  rw [h0, hg 1, hg 2, hg 3, h4, show b + 4 + 1 = b + 5 by omega, hg 5,
    show b + 4 + 2 = b + 6 by omega, hg 6, show b + 4 + 3 = b + 7 by omega, hg 7]

private theorem word64OfBytesLE_append_left {bs1 bs2 : List (BitVec 8)} {off : Nat}
    (hoff : off + 8 ≤ bs1.length) :
    Arm64.word64OfBytesLE (bs1 ++ bs2) off = Arm64.word64OfBytesLE bs1 off := by
  unfold Arm64.word64OfBytesLE Arm64.word32OfBytesLE
  have hg : ∀ d < 8, (bs1 ++ bs2).getD (off + d) 0#8 = bs1.getD (off + d) 0#8 := fun d hd => by
    have hlt : off + d < bs1.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_append]; omega), Option.getD_some,
      List.getElem_append_left hlt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  have h0 : (bs1 ++ bs2).getD off 0#8 = bs1.getD off 0#8 := by
    have := hg 0 (by omega); simp only [Nat.add_zero] at this; exact this
  have h4 := hg 4 (by omega)
  rw [h0, hg 1 (by omega), hg 2 (by omega), hg 3 (by omega), h4,
    show off + 4 + 1 = off + 5 by omega, hg 5 (by omega),
    show off + 4 + 2 = off + 6 by omega, hg 6 (by omega),
    show off + 4 + 3 = off + 7 by omega, hg 7 (by omega)]

private theorem NetInv.shrink_prefix {ab0 vBase : BitVec 64} {totalLen baseOff curLen k : Nat}
    {bsPre bsPost : List (BitVec 8)} {xs : List (BitVec 64)} {sp : List (Option (BitVec 32))} {m : BufMem}
    (hinv : NetInv ab0 vBase totalLen baseOff curLen bsPre bsPost xs sp m) (hk : k ≤ curLen) :
    ∃ bsMid, NetInv ab0 vBase totalLen baseOff k bsPre (bsMid ++ bsPost) (xs.take k) sp m ∧
      bsMid.length = 8 * (curLen - k) ∧
      (∀ i, i < curLen - k → Arm64.word64OfBytesLE bsMid (8 * i) = xs.getD (k + i) 0#64) := by
  rcases hinv with ⟨scr, bs, rfl, hscrLen, hbsLen, h8len, hRange, hxsLen, hspLen, hspMem, hxs, hpre, hpost⟩
  let bsMid := (bs.drop (8 * (baseOff + k))).take (8 * (curLen - k))
  have hdrop : bs.drop (8 * (baseOff + k)) = bsMid ++ bsPost := by
    have h1 := (List.take_append_drop (8 * (curLen - k)) (bs.drop (8 * (baseOff + k)))).symm
    rw [List.drop_drop, show 8 * (baseOff + k) + 8 * (curLen - k) = 8 * (baseOff + curLen) by omega, hpost] at h1
    exact h1
  refine ⟨bsMid, ⟨scr, bs, rfl, hscrLen, hbsLen, h8len, by omega, by simp [hxsLen]; omega, hspLen, hspMem,
    ?_, hpre, hdrop⟩, by simp [bsMid, hbsLen]; omega, ?_⟩
  · intro i hi
    rw [hxs i (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
  · intro i hi
    have hlenMid : bsMid.length = 8 * (curLen - k) := by simp [bsMid, hbsLen]; omega
    rw [← word64OfBytesLE_append_left (bs2 := bsPost) (by omega), ← hdrop, word64OfBytesLE_drop_eq,
      show 8 * (baseOff + k) + 8 * i = 8 * (baseOff + (k + i)) by omega]
    exact hxs (k + i) (by omega)

private theorem NetInv.unshrink_prefix {ab0 vBase : BitVec 64} {totalLen baseOff curLen k : Nat}
    {bsPre bsMid bsPost : List (BitVec 8)} {xs' xsTail : List (BitVec 64)}
    {sp : List (Option (BitVec 32))} {m : BufMem}
    (hk : k ≤ curLen) (hinv : NetInv ab0 vBase totalLen baseOff k bsPre (bsMid ++ bsPost) xs' sp m)
    (hmidLen : bsMid.length = 8 * (curLen - k)) (htailLen : xsTail.length = curLen - k)
    (hmid : ∀ i, i < curLen - k → Arm64.word64OfBytesLE bsMid (8 * i) = xsTail.getD i 0#64) :
    NetInv ab0 vBase totalLen baseOff curLen bsPre bsPost (xs' ++ xsTail) sp m := by
  rcases hinv with ⟨scr, bs, rfl, hscrLen, hbsLen, h8len, hRange, hxsLen, hspLen, hspMem, hxs, hpre, hpost⟩
  have hRange' : baseOff + curLen ≤ totalLen := by
    have := congrArg List.length hpost
    simp only [List.length_drop, List.length_append, hbsLen, hmidLen] at this
    omega
  refine ⟨scr, bs, rfl, hscrLen, hbsLen, h8len, hRange', by simp [hxsLen, htailLen]; omega, hspLen, hspMem,
    ?_, hpre, ?_⟩
  · intro i hi
    by_cases hik : i < k
    · rw [hxs i hik, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega)]
    · have hj : i - k < curLen - k := by omega
      rw [show 8 * (baseOff + i) = 8 * (baseOff + k) + 8 * (i - k) by omega,
        ← word64OfBytesLE_drop_eq, hpost, word64OfBytesLE_append_left (by omega), hmid (i - k) hj,
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hxsLen]
  · rw [show 8 * (baseOff + curLen) = 8 * (baseOff + k) + bsMid.length by omega,
      ← List.drop_drop, hpost, List.drop_append, Nat.sub_self, List.drop_zero,
      List.drop_of_length_le (Nat.le_refl _), List.nil_append]

private theorem NetInv.retarget_second_half {ab0 vBase : BitVec 64} {totalLen mid : Nat}
    {bsRight : List (BitVec 8)} {xs1 : List (BitVec 64)} {sp : List (Option (BitVec 32))} {m : BufMem}
    (hmid : mid ≤ totalLen)
    (hinv : NetInv ab0 vBase totalLen 0 mid [] bsRight xs1 sp m) :
    ∃ bsLeft xs2,
      bsLeft.length = 8 * mid ∧ decodeU32PairSlice bsLeft = xs1.map unpack64 ∧
      decodeU32PairSlice bsRight = xs2.map unpack64 ∧
      NetInv ab0 vBase totalLen mid (totalLen - mid) bsLeft [] xs2 sp m := by
  have hsub0 := NetInv.decode_sub hinv
  rcases hinv with ⟨scr, bs, rfl, hscrLen, hbsLen, h8len, hRange, hxsLen, hspLen, hspMem, hxs, _, hpost⟩
  let bsLeft := bs.take (8 * mid)
  let xs2 := List.ofFn fun i : Fin (totalLen - mid) => Arm64.word64OfBytesLE bs (8 * (mid + i.val))
  have hlenL : bsLeft.length = 8 * mid := by simp [bsLeft, hbsLen]; omega
  have hdecL : decodeU32PairSlice bsLeft = xs1.map unpack64 := by
    rcases hsub0 with ⟨scr', bs', heq, _, _, _, _, hdec⟩
    injection heq with _ h2; injection h2 with h2; injection h2 with _ _ hbsEq; subst hbsEq
    simpa [bsLeft] using hdec
  have hinv2 : NetInv ab0 vBase totalLen mid (totalLen - mid) bsLeft [] xs2 sp
      [BufCell.init ab0 .full scr, BufCell.init vBase .full bs] := by
    refine ⟨scr, bs, rfl, hscrLen, hbsLen, h8len, by omega, by simp [xs2], hspLen, hspMem, ?_, rfl, ?_⟩
    · intro i hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [xs2]; omega), Option.getD_some,
        List.getElem_ofFn]
    · rw [show mid + (totalLen - mid) = totalLen by omega, List.drop_of_length_le (by omega)]
  have hdecR : decodeU32PairSlice bsRight = xs2.map unpack64 := by
    have hsub := NetInv.decode_sub hinv2
    rcases hsub with ⟨scr', bs', heq, _, hbs'Len, _, _, hdec⟩
    injection heq with _ h2; injection h2 with h2; injection h2 with _ _ hbsEq; subst hbsEq
    have htk : (bs.drop (8 * mid)).take (8 * (totalLen - mid)) = bsRight := by
      rw [List.take_of_length_le (by simp [hbsLen]; omega)]; simpa using hpost
    rwa [htk] at hdec
  exact ⟨bsLeft, xs2, hlenL, hdecL, hdecR, hinv2⟩

private theorem bv_ofNat_shr1 {k : Nat} (hk : k < 2 ^ 64) :
    BitVec.ofNat 64 k >>> (1 : Nat) = BitVec.ofNat 64 (k / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega : k / 2 < 2 ^ 64), Nat.shiftRight_eq_div_pow]

private theorem bv_sub_ofNat_eq {a b : Nat} (hab : b ≤ a) (_ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have h1 : BitVec.ofNat 64 a = BitVec.ofNat 64 (a - b) + BitVec.ofNat 64 b := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [h1]; bv_solve

/-- Single small-sort pass (`blk 3 → blk 50`) for `2 ≤ curLen ≤ 17`, preserving `spB2`. -/
private theorem onePass_ok
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {vBase p0 p1 midPtr mid totBv : BitVec 64} {totalLen baseOff curLen : Nat}
    {bsPre bsPost : List (BitVec 8)} {xs0 : List (BitVec 64)} {m0 : BufMem}
    {Stop : StepOutcome → BufMem → Prop}
    (hlo : 2 ≤ curLen) (hhi : curLen ≤ 17)
    (hinv0 : NetInv (ab 0) vBase totalLen baseOff curLen bsPre bsPost xs0 (spB2 midPtr vBase mid totBv) m0)
    (h50 : ∀ p0' p1' xs' m',
      xs'.length = curLen → List.Perm xs' xs0 → List.Pairwise u32PairLe (xs'.map unpack64) →
      NetInv (ab 0) vBase totalLen baseOff curLen bsPre bsPost xs' (spB2 midPtr vBase mid totBv) m' →
      BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 50
        [.int .w64 p0', .int .w64 p1', .int .w64 (sliceBase vBase baseOff), .int .w64 totBv,
         .int .w64 vBase, .int .w64 16#64, .int .w64 mid, .int .w64 midPtr] [] m') :
    BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 3
      [.int .w64 p0, .int .w64 p1, .int .w64 (sliceBase vBase baseOff), .int .w64 totBv,
       .int .w64 vBase, .int .w64 16#64, .int .w64 (BitVec.ofNat 64 curLen),
       .int .w64 mid, .int .w64 midPtr] [] m0 := by
  have hxs0Len : xs0.length = curLen := by rcases hinv0 with ⟨_, _, _, _, _, _, _, h, _⟩; exact h
  have hcur64 : 8 * curLen < 2 ^ 64 := by omega
  -- Helper for B46 (after sort9 or sort13) -> B49 -> insertionSortU32_ok -> B50
  have h46_to_50 : ∀ (presorted : Nat) (v0 v1 : BitVec 64) (xsPre' : List (BitVec 64))
      (bsMid : List (BitVec 8)) (sp' : List (Option (BitVec 32))) (m' : BufMem),
      1 ≤ presorted → presorted ≤ curLen →
      bsMid.length = 8 * (curLen - presorted) →
      (∀ i, i < curLen - presorted → Arm64.word64OfBytesLE bsMid (8 * i) = (xs0.drop presorted).getD i 0#64) →
      List.Perm xsPre' (xs0.take presorted) →
      List.Pairwise u32PairLe (xsPre'.map unpack64) →
      NetInv (ab 0) vBase totalLen baseOff presorted bsPre (bsMid ++ bsPost) xsPre' sp' m' →
      SpB2Ok sp' midPtr vBase mid totBv →
      sp'.getD 44 none = some ((BitVec.ofNat 64 curLen).truncate 32) →
      sp'.getD 45 none = some (((BitVec.ofNat 64 curLen) >>> 32).truncate 32) →
      BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 46
        [.int .w64 v0, .int .w64 v1, .int .w64 (sliceBase vBase baseOff), .int .w64 totBv,
         .int .w64 vBase, .int .w64 16#64, .int .w64 midPtr, .int .w64 (BitVec.ofNat 64 presorted)] [] m' := by
    intro presorted v0 v1 xsPre' bsMid sp' m' hpre1 hpreLe hmidLen hmid hpermPre hsortPre hinvPre hsp h44 h45
    have hinvFull : NetInv (ab 0) vBase totalLen baseOff curLen bsPre bsPost (xsPre' ++ xs0.drop presorted) sp' m' :=
      hinvPre.unshrink_prefix hpreLe hmidLen (by simp [hxs0Len]) hmid
    have hinvB2 : NetInv (ab 0) vBase totalLen baseOff curLen bsPre bsPost (xsPre' ++ xs0.drop presorted)
        (spB2 midPtr vBase mid totBv) m' :=
      hinvFull.reset_spB2 hsp
    rcases hsp with ⟨_, _, _, _, h6, h7, _, _⟩
    buf_enter; buf_pure
    refine hinvFull.load_sp64_val' (off := 24#64) (v := mid) (by simp [envGet, Val.as64]) (by decide) (by decide)
      h6 h7 ?_
    buf_pure
    refine hinvFull.load_sp64_val' (off := 176#64) (v := BitVec.ofNat 64 curLen) (by simp [envGet, Val.as64])
      (by decide) (by decide) h44 h45 ?_
    buf_pure
    have hlePre : (BitVec.ofNat 64 presorted).ule (BitVec.ofNat 64 curLen) = true := by
      rw [BitVec.ule_eq_decide]
      simp [Nat.mod_eq_of_lt (by omega : presorted < 2 ^ 64), Nat.mod_eq_of_lt (by omega : curLen < 2 ^ 64), hpreLe]
    simp only [hlePre, ↓reduceIte]
    have heqFl : (BitVec.ofNat 64 presorted == BitVec.ofNat 64 curLen) = decide (presorted = curLen) := by
      by_cases he : presorted = curLen
      · subst he; simp
      · rw [beq_eq_false_iff_ne.mpr (by intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : presorted < 2 ^ 64), Nat.mod_eq_of_lt (by omega : curLen < 2 ^ 64)] at this; omega)]
        simp [he]
    have htake : ((xsPre' ++ xs0.drop presorted).take presorted) = xsPre' := by
      have hlen : xsPre'.length = presorted := by rw [hpermPre.length_eq]; simp [hxs0Len]; omega
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hpermFull : List.Perm (xsPre' ++ xs0.drop presorted) xs0 := by
      simpa [List.take_append_drop] using hpermPre.append_right (xs0.drop presorted)
    refine insertionSortU32_ok hpre1 hpreLe hcur64 heqFl (by rw [htake]; exact hsortPre) hinvB2
      fun xs' m'' hlen' hperm' hsort' hinv'' => h50 v0 v1 xs' m'' hlen' (hperm'.trans hpermFull) hsort' hinv''
  -- Enter B3
  buf_enter; buf_pure
  rw [BitVec.ule_eq_decide]
  have hcurToNat : (BitVec.ofNat 64 curLen).toNat = curLen := by simp [Nat.mod_eq_of_lt (by omega : curLen < 2 ^ 64)]
  rw [hcurToNat, show (12#64 : BitVec 64).toNat = 12 from rfl]
  by_cases h13 : 13 ≤ curLen
  · simp only [show ¬ (curLen ≤ 12) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
    -- 13 <= curLen <= 17 -> B4 (sort13) -> B46 -> B49 -> B50
    obtain ⟨bsMid, hinv13, hmidLen, hmid⟩ := hinv0.shrink_prefix (k := 13) (by omega)
    obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, hxs13⟩ :=
      list_eq_13 (l := xs0.take 13) (by simp [hxs0Len]; omega)
    have hinv13' : NetInv (ab 0) vBase totalLen baseOff 13 bsPre (bsMid ++ bsPost)
        [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12] (spB2 midPtr vBase mid totBv) m0 :=
      hxs13 ▸ hinv13
    refine sort13_ok hinv13' fun v0 v1 sp' m' hinv46 hsp h44 h45 => ?_
    obtain ⟨_, hperm13, hsort13⟩ := sort13Net_ok [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12] rfl
    have hmid' : ∀ i, i < curLen - 13 → Arm64.word64OfBytesLE bsMid (8 * i) = (xs0.drop 13).getD i 0#64 := fun i hi => by
      rw [hmid i hi, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
    exact h46_to_50 13 v0 v1 _ bsMid sp' m' (by omega) h13 hmidLen hmid' (by rw [hxs13]; exact hperm13) hsort13 hinv46 hsp h44 h45
  · simp only [show curLen ≤ 12 by omega, decide_true, ↓reduceIte]
    -- B30: check curLen <= 8
    buf_enter; buf_pure
    rw [BitVec.ule_eq_decide, hcurToNat, show (8#64 : BitVec 64).toNat = 8 from rfl]
    by_cases h9 : 9 ≤ curLen
    · simp only [show ¬ (curLen ≤ 8) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- 9 <= curLen <= 12 -> B31 (sort9) -> B46 -> B49 -> B50
      obtain ⟨bsMid, hinv9, hmidLen, hmid⟩ := hinv0.shrink_prefix (k := 9) (by omega)
      obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, hxs9⟩ :=
        list_eq_9 (l := xs0.take 9) (by simp [hxs0Len]; omega)
      have hinv9' : NetInv (ab 0) vBase totalLen baseOff 9 bsPre (bsMid ++ bsPost)
          [x0, x1, x2, x3, x4, x5, x6, x7, x8] (spB2 midPtr vBase mid totBv) m0 :=
        hxs9 ▸ hinv9
      refine sort9_ok hinv9' fun v0 v1 sp' m' hinv46 hsp h44 h45 => ?_
      obtain ⟨_, hperm9, hsort9⟩ := sort9Net_ok [x0, x1, x2, x3, x4, x5, x6, x7, x8] rfl
      have hmid' : ∀ i, i < curLen - 9 → Arm64.word64OfBytesLE bsMid (8 * i) = (xs0.drop 9).getD i 0#64 := fun i hi => by
        rw [hmid i hi, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
      exact h46_to_50 9 v0 v1 _ bsMid sp' m' (by omega) h9 hmidLen hmid' (by rw [hxs9]; exact hperm9) hsort9 hinv46 hsp h44 h45
    · simp only [show curLen ≤ 8 by omega, decide_true, ↓reduceIte]
      -- 2 <= curLen <= 8 -> B48 -> B49 -> insertionSortU32_ok (presorted := 1) -> B50
      buf_enter; buf_pure
      have h1lt : (BitVec.ofNat 64 curLen).ult 1#64 = false := by
        rw [BitVec.ult_eq_decide, hcurToNat]; simp [show ¬ (curLen < 1) by omega]
      simp only [h1lt, Bool.false_eq_true, ↓reduceIte]
      have heq1 : ((1#64 : BitVec 64) == BitVec.ofNat 64 curLen) = decide (1 = curLen) := by
        rw [beq_eq_false_iff_ne.mpr (by intro h; have := congrArg BitVec.toNat h; rw [hcurToNat] at this; simp at this; omega)]
        simp [show 1 ≠ curLen by omega]
      have hsort1 : List.Pairwise u32PairLe ((xs0.take 1).map unpack64) := by
        rcases xs0 with _ | ⟨a, tl⟩
        · simp
        · simp
      refine insertionSortU32_ok (presorted := 1) (Nat.le_refl 1) (by omega) hcur64 heq1 hsort1 hinv0
        fun xs' m' hlen' hperm' hsort' hinv' => h50 p0 p1 xs' m' hlen' hperm' hsort' hinv'

/-- Complete `small_sort` halves (`blk 1` → `blk 124` for `len < 18`, `blk 113` for `18 ≤ len ≤ 32`)
in ProofLib V5 `BufReaches`. -/
public theorem smallSortHalves_ok
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {vBase p0 p1 : BitVec 64} {len : Nat} {scr0 bs0 : List (BitVec 8)}
    {Stop : StepOutcome → BufMem → Prop}
    (hlen32 : len ≤ 32) (hscrLen : scr0.length = 496) (hbsLen : bs0.length = 8 * len)
    (h124 : ∀ rv scr' bs', scr'.length = 496 → bs'.length = 8 * len →
      List.Perm (decodeU32PairSlice bs') (decodeU32PairSlice bs0) →
      List.Pairwise u32PairLe (decodeU32PairSlice bs') →
      BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 124
        [.int .w64 rv] [] [BufCell.init (ab 0) .full scr', BufCell.init vBase .full bs'])
    (h113 : ∀ v0 v1 scr' bs', 18 ≤ len → scr'.length = 496 → bs'.length = 8 * len →
      List.Perm (decodeU32PairSlice bs') (decodeU32PairSlice bs0) →
      List.Pairwise u32PairLe (decodeU32PairSlice (bs'.take (8 * (len / 2)))) →
      List.Pairwise u32PairLe (decodeU32PairSlice (bs'.drop (8 * (len / 2)))) →
      BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 113
        [.int .w64 v0, .int .w64 v1, .int .w64 (BitVec.ofNat 64 len), .int .w64 vBase,
         .int .w64 (BitVec.ofNat 64 (len / 2)), .int .w64 (vBase + BitVec.ofNat 64 (8 * (len / 2)))]
        [] [BufCell.init (ab 0) .full scr', BufCell.init vBase .full bs']) :
    BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 1
      [.int .w64 p0, .int .w64 p1, .int .w64 (BitVec.ofNat 64 len), .int .w64 vBase]
      [] [BufCell.init (ab 0) .full scr0, BufCell.init vBase .full bs0] := by
  -- Step B1: len < 2 -> B124 else B2
  buf_enter; buf_pure
  have hlenToNat : (BitVec.ofNat 64 len).toNat = len := by simp [Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)]
  have hlt2 : (BitVec.ofNat 64 len).ult 2#64 = decide (len < 2) := by
    rw [BitVec.ult_eq_decide, hlenToNat]; rfl
  rw [hlt2]
  by_cases h2 : len < 2
  · simp only [h2, decide_true, ↓reduceIte]
    have hsort0 : List.Pairwise u32PairLe (decodeU32PairSlice bs0) := by
      have hlenD : (decodeU32PairSlice bs0).length = len := by simp [decodeU32PairSlice_length_div, hbsLen]
      rcases h : decodeU32PairSlice bs0 with _ | ⟨a, _ | ⟨b, tl⟩⟩
      · simp
      · simp
      · simp [h] at hlenD; omega
    exact h124 p0 scr0 bs0 hscrLen hbsLen (List.Perm.refl _) hsort0
  · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
    -- Step B2: compute mid, midPtr, curLen, spill spB2
    buf_enter; buf_pure
    simp only [bv_ofNat_shr1 (by omega : len < 2 ^ 64), bv_ofNat_shl3 (by omega : 8 * (len / 2) < 2 ^ 64)]
    have hlt18 : (BitVec.ofNat 64 len).ult 18#64 = decide (len < 18) := by
      rw [BitVec.ult_eq_decide, hlenToNat]; rfl
    simp only [hlt18]
    let mid := len / 2
    let midPtr := vBase + BitVec.ofNat 64 (8 * mid)
    let totBv := BitVec.ofNat 64 len
    let midBv := BitVec.ofNat 64 mid
    by_cases h18 : len < 18
    · -- Single pass: curLen = len (baseOff = 0)
      have hinv0 := NetInv.init (ab0 := ab 0) (vBase := vBase) (totalLen := len) (baseOff := 0) (n := len)
        hscrLen hbsLen (by omega) (by omega)
      simp only [Nat.zero_add, Nat.mul_zero, List.take_zero] at hinv0
      rw [List.drop_of_length_le (by omega : bs0.length ≤ 8 * len)] at hinv0
      have hdec0 : decodeU32PairSlice bs0 =
          (List.ofFn fun i : Fin len => Arm64.word64OfBytesLE bs0 (8 * i.val)).map unpack64 := by
        obtain ⟨_, bs', heq, _, _, _, _, hd⟩ := NetInv.decode_sub hinv0
        injection heq with _ h'; injection h' with h'; injection h' with _ _ hbsEq; subst hbsEq
        simpa [List.take_of_length_le (by omega : bs0.length ≤ 8 * len)] using hd
      refine hinv0.store_sp64' (off := 24#64) (v := midBv) (by net_addr_rfl) (by rfl) (by decide) (by decide) fun m1 hinv1 => ?_
      buf_pure
      refine hinv1.store_sp64' (off := 32#64) (v := totBv) (by net_addr_rfl) (by rfl) (by decide) (by decide) fun m2 hinv2 => ?_
      buf_pure
      refine hinv2.store_sp64' (off := 8#64) (v := midPtr) (by net_addr_rfl) (by rfl) (by decide) (by decide) fun m3 hinv3 => ?_
      buf_pure
      refine hinv3.store_sp64' (off := 16#64) (v := vBase) (by net_addr_rfl) (by rfl) (by decide) (by decide) fun m4 hinv4 => ?_
      buf_pure
      have hinvB2 : NetInv (ab 0) vBase len 0 len [] [] _ (spB2 midPtr vBase midBv totBv) m4 :=
        hinv4.reset_spB2 ⟨by net_eval_sp, by net_eval_sp, by net_eval_sp, by net_eval_sp,
          by net_eval_sp, by net_eval_sp, by net_eval_sp, by net_eval_sp⟩
      simp only [h18, decide_true, ↓reduceIte]
      suffices hpass : BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 3
          [.int .w64 p0, .int .w64 p1, .int .w64 (sliceBase vBase 0), .int .w64 totBv,
           .int .w64 vBase, .int .w64 16#64, .int .w64 (BitVec.ofNat 64 len),
           .int .w64 midBv, .int .w64 midPtr] [] m4 by rwa [sliceBase_zero] at hpass
      refine onePass_ok (by omega) (by omega) hinvB2 fun p0' p1' xs' m' hlen' hperm' hsort' hinv' => ?_
      -- B50: len < 18 -> B124
      buf_enter; buf_pure
      dsimp only [totBv]; simp only [hlt18, h18, decide_true, ↓reduceIte]
      obtain ⟨scr', bs', hm', hscr', hbs', _, _, hdec'⟩ := NetInv.decode_sub hinv'
      rw [hm']
      have hdecEq : decodeU32PairSlice bs' = xs'.map unpack64 := by
        simpa [List.take_of_length_le (by omega : bs'.length ≤ 8 * len)] using hdec'
      exact h124 p0' scr' bs' hscr' hbs' (by rw [hdecEq, hdec0]; exact hperm'.map unpack64)
        (by rw [hdecEq]; exact hsort')
    · -- Two passes: 18 <= len <= 32
      have h18ge : 18 ≤ len := by omega
      have hinv0 := NetInv.init (ab0 := ab 0) (vBase := vBase) (totalLen := len) (baseOff := 0) (n := mid)
        hscrLen hbsLen (by omega) (by omega)
      simp only [Nat.zero_add, Nat.mul_zero, List.take_zero] at hinv0
      have hdec0L : decodeU32PairSlice (bs0.take (8 * mid)) =
          (List.ofFn fun i : Fin mid => Arm64.word64OfBytesLE bs0 (8 * i.val)).map unpack64 := by
        obtain ⟨_, bs', heq, _, _, _, _, hd⟩ := NetInv.decode_sub hinv0
        injection heq with _ h'; injection h' with h'; injection h' with _ _ hbsEq; subst hbsEq
        simpa using hd
      refine hinv0.store_sp64' (off := 24#64) (v := midBv) (by net_addr_rfl) (by rfl) (by decide) (by decide) fun m1 hinv1 => ?_
      buf_pure
      refine hinv1.store_sp64' (off := 32#64) (v := totBv) (by net_addr_rfl) (by rfl) (by decide) (by decide) fun m2 hinv2 => ?_
      buf_pure
      refine hinv2.store_sp64' (off := 8#64) (v := midPtr) (by net_addr_rfl) (by rfl) (by decide) (by decide) fun m3 hinv3 => ?_
      buf_pure
      refine hinv3.store_sp64' (off := 16#64) (v := vBase) (by net_addr_rfl) (by rfl) (by decide) (by decide) fun m4 hinv4 => ?_
      buf_pure
      have hinvB2 : NetInv (ab 0) vBase len 0 mid [] (bs0.drop (8 * mid)) _ (spB2 midPtr vBase midBv totBv) m4 :=
        hinv4.reset_spB2 ⟨by net_eval_sp, by net_eval_sp, by net_eval_sp, by net_eval_sp,
          by net_eval_sp, by net_eval_sp, by net_eval_sp, by net_eval_sp⟩
      simp only [h18, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- Pass 1: left half [0 .. mid)
      suffices hpass1 : BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 3
          [.int .w64 p0, .int .w64 p1, .int .w64 (sliceBase vBase 0), .int .w64 totBv,
           .int .w64 vBase, .int .w64 16#64, .int .w64 (BitVec.ofNat 64 mid),
           .int .w64 midBv, .int .w64 midPtr] [] m4 by rwa [sliceBase_zero] at hpass1
      refine onePass_ok (by omega) (by omega) hinvB2 fun p0' p1' xs1 m5 hlen1 hperm1 hsort1 hinv5 => ?_
      -- B50: len >= 18 -> B51
      buf_enter; buf_pure
      dsimp only [totBv]; simp only [hlt18, h18, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- B51: curPtr == vBase (true!) -> B3 on right half [mid .. len)
      buf_enter; buf_pure
      dsimp only [midBv]
      simp only [sliceBase_zero, beq_self_eq_true,
        bv_sub_ofNat_eq (by omega : mid ≤ len) (by omega : len < 2 ^ 64), ↓reduceIte]
      obtain ⟨bsLeft, xs2Init, hlenL, hdecL, hdecRInit, hinvR0⟩ := hinv5.retarget_second_half (by omega)
      change BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 3
        [.int .w64 p0', .int .w64 p1', .int .w64 (sliceBase vBase mid), .int .w64 totBv,
         .int .w64 vBase, .int .w64 16#64, .int .w64 (BitVec.ofNat 64 (len - mid)),
         .int .w64 midBv, .int .w64 midPtr] [] m5
      -- Pass 2: right half [mid .. len)
      refine onePass_ok (by omega) (by omega) hinvR0 fun p0'' p1'' xs2 m6 hlen2 hperm2 hsort2 hinv6 => ?_
      -- B50: len >= 18 -> B51
      buf_enter; buf_pure
      dsimp only [totBv]; simp only [hlt18, h18, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- B51: midPtr == vBase (false since mid >= 9) -> B52 -> B113
      buf_enter; buf_pure
      have hneMid : (sliceBase vBase mid == vBase) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq; unfold sliceBase at heq
        have h0 : BitVec.ofNat 64 (8 * mid) = 0#64 := by bv_solve
        have := congrArg BitVec.toNat h0
        simp [Nat.mod_eq_of_lt (by omega : 8 * mid < 2 ^ 64)] at this; omega
      simp only [hneMid, Bool.false_eq_true, ↓reduceIte]
      -- B52 -> B113
      buf_enter; buf_pure
      obtain ⟨scr', bs', hm', hscr', hbs', htake', _, hdecR'⟩ := NetInv.decode_sub hinv6
      rw [hm']
      have hdecR : decodeU32PairSlice (bs'.drop (8 * mid)) = xs2.map unpack64 := by
        have htk : (bs'.drop (8 * mid)).take (8 * (len - mid)) = bs'.drop (8 * mid) :=
          List.take_of_length_le (by simp [hbs']; omega)
        rwa [htk] at hdecR'
      have hpermAll : List.Perm (decodeU32PairSlice bs') (decodeU32PairSlice bs0) := by
        have hsp1 : decodeU32PairSlice bs' = decodeU32PairSlice (bs'.take (8 * mid)) ++ decodeU32PairSlice (bs'.drop (8 * mid)) := by
          conv => lhs; rw [← List.take_append_drop (8 * mid) bs']
          exact decodeU32PairSlice_append _ _ (by simp [hbs'])
        have hsp0 : decodeU32PairSlice bs0 = decodeU32PairSlice (bs0.take (8 * mid)) ++ decodeU32PairSlice (bs0.drop (8 * mid)) := by
          conv => lhs; rw [← List.take_append_drop (8 * mid) bs0]
          exact decodeU32PairSlice_append _ _ (by simp [hbsLen])
        rw [hsp1, hsp0, htake', hdecL, hdecR, hdec0L, hdecRInit]
        exact List.Perm.append (hperm1.map unpack64) (hperm2.map unpack64)
      exact h113 p0'' p1'' scr' bs' h18ge hscr' hbs' hpermAll
        (by rw [htake', hdecL]; exact hsort1)
        (by rw [hdecR]; exact hsort2)

end VerifiedLibraries.RustStd.Sort.QuicksortU32U32
