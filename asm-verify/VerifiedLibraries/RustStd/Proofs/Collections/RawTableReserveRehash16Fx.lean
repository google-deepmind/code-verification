/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Collections.RawTableGrowthDefs
public import VerifiedLibraries.RustStd.Proofs.Collections.RawTableGrowthAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableResizePure

import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd.Generated.Collections.RawTableReserveRehash16FxDecomp
import VerifiedLibraries.RustStd.Proofs.Collections.RawTableReserveRehash16FxBase
import VerifiedLibraries.RustStd.Proofs.Collections.RawTableReserveRehash16FxInPlace
import VerifiedLibraries.RustStd.Proofs.Collections.RawTableReserveRehash16FxResize

set_option autoImplicit false

/-!
# Verified `RawTable::reserve_rehash` (`elemSize = 16`, `ctrlAlign = 8`, inlined `FxHash`)

Top-level ProofLib V5 (`MidProg`) dispatch proof, placement transport, and public `AbiCallOk` /
V2 `FnSpecAt` / `SwissTableAt` exports for the canonical 284-instruction (`1136` B)
`hashbrown::raw::RawTableInner::reserve_rehash` template (`rawTableReserveRehash16FxCanonAtom`).
-/

namespace VerifiedLibraries.RustStd.Collections

open Arm64 Arm64.Obj Arm64.Process AsmCore.Process
open AtomSep AtomSep.ABI AtomSep.ABI.V2 AtomSep.ObjLink AtomSep.Pure
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd.Pure.SwissTable
open VerifiedLibraries.RustStd.Collections.ReserveRehash16Fx

/-! ## 1. Entry Dispatch Arithmetic Helpers -/

private theorem evalBinOp_mulhU_w64_eq (a b : BitVec 64) :
    evalBinOp .mulhU .w64 a b =
      ((a.zeroExtend 128 * b.zeroExtend 128) >>> 64).truncate 64 := by
  rw [umulh64_eq]; rfl

private theorem smallCapBuckets_fin15 :
    ∀ n : Fin 15, 1 ≤ n.val →
      let c := BitVec.ofNat 64 n.val
      (if BitVec.ult c 4#64 then 4#64 else (c &&& 8#64) + 8#64) =
        BitVec.ofNat 64 (capacityToBuckets n.val) := by
  decide

private theorem smallCapBuckets_eq {c : BitVec 64} (hpos : 1 ≤ c.toNat) (hlt : c.toNat < 15) :
    (if BitVec.ult c 4#64 then 4#64 else (c &&& 8#64) + 8#64) =
      BitVec.ofNat 64 (capacityToBuckets c.toNat) := by
  have h := smallCapBuckets_fin15 ⟨c.toNat, hlt⟩ hpos
  have hbv : BitVec.ofNat 64 c.toNat = c := by apply BitVec.eq_of_toNat_eq; simp
  simpa [hbv] using h

private theorem pow2_mask_lt_max_fin31 :
    ∀ k : Fin 31, 2 ≤ k.val →
      BitVec.ult 0x0ffffffffffffffe#64 (BitVec.ofNat 64 (2 ^ k.val - 1)) = false ∧
      BitVec.ofNat 64 (2 ^ k.val - 1) + 1#64 = BitVec.ofNat 64 (2 ^ k.val) := by
  decide

private theorem pow2_mask_lt_max {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    BitVec.ult 0x0ffffffffffffffe#64 (BitVec.ofNat 64 (2 ^ k - 1)) = false ∧
    BitVec.ofNat 64 (2 ^ k - 1) + 1#64 = BitVec.ofNat 64 (2 ^ k) :=
  pow2_mask_lt_max_fin31 ⟨k, by omega⟩ hk2

private theorem resolveTarget_zero_eq_targetBase (pl : LinkPlacement) (t : TargetRef) :
    pl.resolveTarget t 0 = pl.targetBase t := by
  simp [LinkPlacement.resolveTarget]

/-! ## 2. Block 2 → Block 30 Capacity-to-Buckets Dispatch & Entry Proof -/

/-- Shared resize capacity-to-buckets computation: Block 2 → ({Block 3} | {Block 27 → 28 → 29}) →
    Block 30 (`resize_entry_wp`). -/
private theorem rawTableReserveRehash16Fx_blk2_to_30_wp
    {B : Type} {onExit : ProcessOutcome → Prop} {pl plCanon : LinkPlacement}
    (allocOps : RawTableAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (tablePtr additional x3Bv : BitVec 64) (h : RawTableHdr)
    (st : SwissTableState (BitVec 64) (BitVec 64)) (b : B)
    (fcNat newK : Nat)
    (hfc_eq : fcNat = fullCapacity st.buckets)
    (hfc_lt : fcNat < 2 ^ 30)
    (hsum_lt : st.items + additional.toNat ≤ 7 * 2 ^ 27)
    (hnewK_2 : 2 ≤ newK) (hnewK_30 : newK ≤ 30)
    (hnewK_grow : st.entries ≠ [] → 3 ≤ newK)
    (hcap_eq : capacityToBuckets (reserveRehashNewCap st additional.toNat) = 2 ^ newK)
    (hnewCap_le : reserveRehashNewCap st additional.toNat ≤ 7 * 2 ^ 27)
    (hfit_new : st.items + additional.toNat ≤ bucketToGrowthLeft (2 ^ newK))
    (htbl_ne : tablePtr ≠ 0#64) (htbl_al : tablePtr.toNat % 8 = 0)
    (htbl_bnd : tablePtr.toNat + 32 ≤ 2 ^ 64)
    (hit_eq : h.items.toNat = st.items)
    (hinv_old : st.Inv fxHash64)
    (hcanAlloc : allocOps.CanAlloc b (tableAllocBytes 16 8 (2 ^ newK)))
    (hcanDealloc : st.entries ≠ [] →
      allocOps.CanDealloc (allocOps.afterAlloc b (tableAllocBytes 16 8 (2 ^ newK)))
        (tableAllocBytes 16 8 st.buckets))
    (hpost :
      let newReq := tableAllocBytes 16 8 (2 ^ newK)
      let b1 := allocOps.afterAlloc b newReq
      let bOut := if st.entries.isEmpty then b1
                  else allocOps.afterDealloc b1 (tableAllocBytes 16 8 st.buckets)
      (∃ₛ st' : SwissTableState (BitVec 64) (BitVec 64),
        ⌜st'.entries ≠ [] ∧ additional.toNat ≤ st'.growthLeft ∧
          st'.entries.countP BucketEntry.isDeleted = 0 ∧ st'.items = st.items ∧
          st'.growthLeft = bucketToGrowthLeft st'.buckets - st.items ∧
          (∀ k : BitVec 64, lookupKey k st'.entries = lookupKey k st.entries) ∧
          (∀ (k v : BitVec 64),
            (∃ i : Nat, st'.entries[i]? = some (.full k v)) ↔
              (∃ i : Nat, st.entries[i]? = some (.full k v)))⌝ ∗
        RawTableAt 16 rrEntryRep fxHash64 allocOps.ValidAlloc allocOps.Block tablePtr st' ∗
        allocOps.Pool bOut) ⊢ post [.int .w64 0xffffffffffffffff#64]) :
    let oldBuckets := if st.entries = [] then 1#64 else BitVec.ofNat 64 st.entries.length
    (rawTableHdrOwn tablePtr .full h ∗
      RawTableBackingAt 16 rrEntryRep fxHash64 allocOps.ValidAlloc allocOps.Block h st.entries ∗
      allocOps.Pool b) ⊢
    (rrCtx onExit allocOps plCanon cfg ab post).wpBlk 2
      [.int .w64 tablePtr, .int .w64 x3Bv,
       .int .w64 (BitVec.ofNat 64 (st.items + additional.toNat)),
       .int .w64 (BitVec.ofNat 64 st.items),
       .int .w64 (BitVec.ofNat 64 fcNat),
       .int .w64 h.bucketMask,
       .int .w64 oldBuckets] := by
  intro oldBuckets
  let newCapNat := reserveRehashNewCap st additional.toNat
  have hnewCap_def : newCapNat = max (st.items + additional.toNat) (fcNat + 1) := by
    dsimp only [newCapNat, reserveRehashNewCap]; rw [hfc_eq]
  have hnewCap_pos : 1 ≤ newCapNat := by rw [hnewCap_def]; omega
  have hfc1_bv : BitVec.ofNat 64 fcNat + 1#64 = BitVec.ofNat 64 (fcNat + 1) := by
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  have hmax_bv :
      (if BitVec.ule (BitVec.ofNat 64 fcNat + 1#64) (BitVec.ofNat 64 (st.items + additional.toNat))
       then BitVec.ofNat 64 (st.items + additional.toNat)
       else BitVec.ofNat 64 fcNat + 1#64) = BitVec.ofNat 64 newCapNat := by
    rw [hfc1_bv, hnewCap_def]
    by_cases hle : fcNat + 1 ≤ st.items + additional.toNat
    · have hule : BitVec.ule (BitVec.ofNat 64 (fcNat + 1))
          (BitVec.ofNat 64 (st.items + additional.toNat)) = true := by
        simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show fcNat + 1 < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show st.items + additional.toNat < 2 ^ 64 by omega)]
        exact hle
      rw [hule]; simp only [↓reduceIte, Nat.max_eq_left hle]
    · have hule : BitVec.ule (BitVec.ofNat 64 (fcNat + 1))
          (BitVec.ofNat 64 (st.items + additional.toNat)) = false := by
        simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show fcNat + 1 < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show st.items + additional.toNat < 2 ^ 64 by omega)]
        exact hle
      rw [hule]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.max_eq_right (by omega : st.items + additional.toNat ≤ fcNat + 1)]
  have hBlk30 := resize_entry_wp (plCanon := plCanon) allocOps cfg ab post tablePtr additional x3Bv
    h st b newK hnewK_2 hnewK_30 hnewK_grow hfit_new htbl_ne htbl_al htbl_bnd hit_eq hinv_old
    hcanAlloc hcanDealloc hpost
  prog_steps_block
  rw [hmax_bv]
  have hnc_toNat : (BitVec.ofNat 64 newCapNat).toNat = newCapNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  by_cases hlt15 : newCapNat < 15
  · have hule15 : BitVec.ule 15#64 (BitVec.ofNat 64 newCapNat) = false := by
      simp only [BitVec.ule, decide_eq_false_iff_not, hnc_toNat]; change ¬ (15 ≤ newCapNat); omega
    rw [hule15]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    rw [smallCapBuckets_eq (by omega) (by omega), hnc_toNat, hcap_eq]
    exact hBlk30
  · have hge15 : 15 ≤ newCapNat := by omega
    have hule15 : BitVec.ule 15#64 (BitVec.ofNat 64 newCapNat) = true := by
      simp only [BitVec.ule, decide_eq_true_eq, hnc_toNat]; change 15 ≤ newCapNat; omega
    rw [hule15]; simp only [↓reduceIte]
    prog_steps
    have hshr61 : BitVec.ofNat 64 newCapNat >>> 61 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, hnc_toNat, Nat.shiftRight_eq_div_pow]
      change newCapNat / 2 ^ 61 = 0; omega
    rw [hshr61]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    prog_steps
    have hMaskEq :
        (18446744073709551615#64 >>>
          ((BitVec.ofNat 64
            (bvClz
              ((evalBinOp .mulhU .w64 (BitVec.ofNat 64 newCapNat <<< 3) 2635249153387078803#64 +
                (BitVec.ofNat 64 newCapNat <<< 3 -
                  evalBinOp .mulhU .w64 (BitVec.ofNat 64 newCapNat <<< 3) 2635249153387078803#64) >>> 1) >>> 2 -
                1#64))).toNat % 64)) =
        BitVec.ofNat 64 (2 ^ newK - 1) := by
      rw [bvClz64_eq_clz64, evalBinOp_mulhU_w64_eq]
      have hm := (hwCapacityToBucketsLarge_mask_eq hge15 hnewCap_le).2
      rw [hcap_eq] at hm
      exact hm
    have ⟨hMaskNotGt, hMaskAdd1⟩ := pow2_mask_lt_max hnewK_2 hnewK_30
    rw [hMaskEq, hMaskNotGt]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    rw [hMaskAdd1]
    exact hBlk30

/-- Full V5 entry proof from Block 0 to Return for `rawTableReserveRehash16Fx_l2`. -/
private theorem rawTableReserveRehash16Fx_entry_wp
    {B : Type} {onExit : ProcessOutcome → Prop} {pl plCanon : LinkPlacement}
    (allocOps : RawTableAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (tablePtr additional dropFn x3Bv : BitVec 64)
    (st : SwissTableState (BitVec 64) (BitVec 64)) (b : B)
    (hbud : ReserveRehashBudgetOk 16 allocOps st additional.toNat b)
    (hpost :
      (rawTableReserveRehashSpec 16 rrEntryRep fxHash64 allocOps tablePtr additional st b).post
        default default ⊢ post [.int .w64 0xffffffffffffffff#64]) :
    (RawTableAt 16 rrEntryRep fxHash64 allocOps.ValidAlloc allocOps.Block tablePtr st ∗
      allocOps.Pool b) ⊢
    (rrCtx onExit allocOps plCanon cfg ab post).wpBlk 0
      [.int .w64 tablePtr, .int .w64 additional, .int .w64 dropFn, .int .w64 x3Bv] := by
  unfold RawTableAt
  ipm enter as [⟨h, [pure hrawp, [hhdr, hback]]⟩, hpool]
  rcases hrawp with ⟨htbl_ne, htbl_al, htbl_bnd, _hgl_eq, hit_eq, hinv_old⟩
  have hadd_pos : 1 ≤ additional.toNat := hbud.1
  have hbud_res := hbud.2
  have hitems_bv : h.items = BitVec.ofNat 64 st.items := by
    apply BitVec.eq_of_toNat_eq
    rw [hit_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsum_lt64 : st.items + additional.toNat < 2 ^ 64 := by
    by_cases hinp : reserveRehashInPlace st additional.toNat
    · rcases hinv_old with ⟨hnil, _, _⟩ | ⟨k0, hk0_2, hk0_30, hlen0, _⟩
      · exact False.elim (hinp.1 hnil)
      · have ⟨_, hb30⟩ := rr_pow2_bounds hk0_2 hk0_30
        have hfc := rr_fullCapacity_le (2 ^ k0)
        have hfit := hinp.2
        change st.items + additional.toNat ≤ fullCapacity st.entries.length / 2 at hfit
        rw [hlen0] at hfit; omega
    · have hrc := (hbud_res hinp).1
      unfold reserveRehashNewCap at hrc; omega
  have hsum_bv : h.items + additional = BitVec.ofNat 64 (st.items + additional.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hit_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum_lt64]
  have hovf_f : evalOvfPred .addU .w64 h.items additional = false := by
    simp only [evalOvfPred, decide_eq_false_iff_not, hit_eq]
    change ¬ (2 ^ 64 ≤ st.items + additional.toNat); omega
  ipm have [hh0, [hh1, [hh2, hh3]]] consuming hhdr by Entails.rfl
  ipm exit
  prog_steps_block
  rw [hovf_f, hsum_bv]; simp only [Bool.false_eq_true, ↓reduceIte]
  -- Block 1: load `tablePtr + 8` (`h.bucketMask`) and dispatch in-place vs resize
  prog_steps_block
  by_cases hempty : st.entries = []
  · -- Empty table: `h.bucketMask = 0`, `st.items = 0`, always resizes.
    have hisE : st.entries.isEmpty = true := by simp [hempty]
    have hnot_inp : ¬ reserveRehashInPlace st additional.toNat := fun h => h.1 hempty
    have ⟨hnewCap_le, hcanAlloc_raw, _⟩ := hbud_res hnot_inp
    have hit0 : st.items = 0 := by
      rcases hinv_old with ⟨_, _, hi0⟩ | ⟨k0, _, _, hlen0, _⟩
      · exact hi0
      · rw [hempty] at hlen0; simp at hlen0; have := Nat.two_pow_pos k0; omega
    have hbuck0 : st.buckets = 0 := by change st.entries.length = 0; rw [hempty]; rfl
    have hfc0 : fullCapacity st.buckets = 0 := by rw [hbuck0]; rfl
    have hnewCap_eq : reserveRehashNewCap st additional.toNat = additional.toNat := by
      unfold reserveRehashNewCap; rw [hit0, hfc0]; omega
    obtain ⟨newK, hnewK_2, hnewK_30, hcap_eq, _, hfit_new, _⟩ :=
      dispatch_resize_arith (items := st.items) (additional := additional.toNat)
        (newCap := reserveRehashNewCap st additional.toNat)
        (by rw [hnewCap_eq]; omega)
        (by unfold reserveRehashNewCap; exact Nat.le_max_left _ _)
        hnewCap_le
    ipm enter as [_, [[[[[hback, hpool], hh0], hh1], hh2], hh3]]
    have hback_unfold :
        RawTableBackingAt 16 rrEntryRep fxHash64 allocOps.ValidAlloc allocOps.Block h st.entries =
          (⌜st.entries = [] ∧ h.bucketMask = 0#64 ∧ h.growthLeft = 0#64 ∧ h.items = 0#64 ∧
              h.ctrl ≠ 0#64 ∧ h.ctrl.toNat % 8 = 0 ∧ h.ctrl.toNat + 8 ≤ 2 ^ 64⌝ ∗
            ptsTo h.ctrl .discarded (List.replicate 8 TAG_EMPTY)) := by
      simp only [RawTableBackingAt, hisE, ↓reduceIte]
    ipm have [pure hbp, hemp_ctrl] consuming hback by Entails.of_eq hback_unfold
    have hmask0 : h.bucketMask = 0#64 := hbp.2.1
    ipm have hback' consuming hemp_ctrl by
      Entails.trans (pure_sepConj_intro_left hbp Entails.rfl) (Entails.of_eq hback_unfold.symm)
    ipm have hhdr' consuming [hh0, hh1, hh2, hh3] by
      (Entails.rfl : (ptsToU64 tablePtr .full h.ctrl ∗
        ptsToU64 (tablePtr + 8#64) .full h.bucketMask ∗
        ptsToU64 (tablePtr + 16#64) .full h.growthLeft ∗
        ptsToU64 (tablePtr + 24#64) .full h.items) ⊢ rawTableHdrOwn tablePtr .full h)
    ipm exit
    rw [hmask0]
    have hule_f :
        BitVec.ule (BitVec.ofNat 64 (st.items + additional.toNat))
          ((if BitVec.ult 0#64 8#64 then 0#64
            else (((0#64 + 1#64) >>> 3) <<< 3) - ((0#64 + 1#64) >>> 3)) >>> 1) = false := by
      have h0 : (if BitVec.ult 0#64 8#64 then 0#64
          else (((0#64 + 1#64) >>> 3) <<< 3) - ((0#64 + 1#64) >>> 3)) >>> 1 = 0#64 := by decide
      rw [h0]
      simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hsum_lt64]
      change ¬ (st.items + additional.toNat ≤ 0); omega
    simp only [hule_f, Bool.false_eq_true, ↓reduceIte]
    have hfc_bv0 : (if BitVec.ult 0#64 8#64 then 0#64
        else (((0#64 + 1#64) >>> 3) <<< 3) - ((0#64 + 1#64) >>> 3)) = BitVec.ofNat 64 0 := by decide
    rw [hfc_bv0, show (0#64 + 1#64 : BitVec 64) = 1#64 by decide]
    have hblk2 := rawTableReserveRehash16Fx_blk2_to_30_wp (plCanon := plCanon)
      allocOps cfg ab post tablePtr additional x3Bv h st b 0 newK
      hfc0.symm (by decide) (by rw [← hnewCap_eq]; omega)
      hnewK_2 hnewK_30 (fun hne => False.elim (hne hempty))
      hcap_eq hnewCap_le hfit_new htbl_ne htbl_al htbl_bnd hit_eq hinv_old
      (by rwa [hcap_eq] at hcanAlloc_raw)
      (fun hne => False.elim (hne hempty))
      (by
        dsimp only []
        have hafter :
            (if st.entries.isEmpty then allocOps.afterAlloc b (tableAllocBytes 16 8 (2 ^ newK))
             else allocOps.afterDealloc (allocOps.afterAlloc b (tableAllocBytes 16 8 (2 ^ newK)))
               (tableAllocBytes 16 8 st.buckets)) =
              reserveRehashAfterPool 16 allocOps st additional.toNat b := by
          unfold reserveRehashAfterPool
          simp only [hisE, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hcap_eq]
        rw [hafter]; exact hpost)
    simp only [hempty, ↓reduceIte] at hblk2
    rw [hmask0, ← hitems_bv] at hblk2
    ipm enter as [_, [[hpool, hback'], hhdr']]
    ipm goal apply by hblk2
    ipm frame [hpool]
    ipm exit
    unfold rawTableHdrOwn
    rw [hempty, hmask0]
    exact Entails.trans (sepConj_elim_right _ _) (by sep_perm)
  · -- Non-empty table: `st.entries.length = 2 ^ k0` (`2 ≤ k0 ≤ 30`), `h.bucketMask = 2^k0 - 1`.
    have hisE : st.entries.isEmpty = false := List.isEmpty_eq_false_iff.mpr hempty
    obtain ⟨k0, hk0_2, hk0_30, hlen0⟩ : ∃ k0, 2 ≤ k0 ∧ k0 ≤ 30 ∧ st.entries.length = 2 ^ k0 := by
      rcases hinv_old with ⟨hnil, _, _⟩ | ⟨k0, hk0_2, hk0_30, hlen0, _⟩
      · exact False.elim (hempty hnil)
      · exact ⟨k0, hk0_2, hk0_30, hlen0⟩
    have ⟨hb4, hb30⟩ := rr_pow2_bounds hk0_2 hk0_30
    have hfc_le : fullCapacity (2 ^ k0) ≤ 2 ^ k0 := rr_fullCapacity_le (2 ^ k0)
    have hback_unfold :
        RawTableBackingAt 16 rrEntryRep fxHash64 allocOps.ValidAlloc allocOps.Block h st.entries =
          (⌜h.bucketMask = BitVec.ofNat 64 (2 ^ k0 - 1) ∧
              allocOps.ValidAlloc (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (tableAllocBytes 16 8 (2 ^ k0)) ∧
              h.ctrl = (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) + BitVec.ofNat 64 (16 * 2 ^ k0)⌝ ∗
            allocOps.Block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (tableAllocBytes 16 8 (2 ^ k0)) ∗
            SwissBucketsBelowAt 16 rrEntryRep h.ctrl st.entries ∗
            ptsTo h.ctrl .full (mirrorCtrlBytes (2 ^ k0) (st.entries.map (BucketEntry.ctrlByte fxHash64)))) := by
      simp only [RawTableBackingAt, hisE, Bool.false_eq_true, ↓reduceIte, hlen0]
    ipm enter as [_, [[[[[hback, hpool], hh0], hh1], hh2], hh3]]
    ipm have [pure hbp, hback_res] consuming hback by Entails.of_eq hback_unfold
    have hmask_eq : h.bucketMask = BitVec.ofNat 64 (2 ^ k0 - 1) := hbp.1
    ipm have hback' consuming hback_res by
      Entails.trans (pure_sepConj_intro_left hbp Entails.rfl) (Entails.of_eq hback_unfold.symm)
    ipm have hhdr' consuming [hh0, hh1, hh2, hh3] by
      (Entails.rfl : (ptsToU64 tablePtr .full h.ctrl ∗
        ptsToU64 (tablePtr + 8#64) .full h.bucketMask ∗
        ptsToU64 (tablePtr + 16#64) .full h.growthLeft ∗
        ptsToU64 (tablePtr + 24#64) .full h.items) ⊢ rawTableHdrOwn tablePtr .full h)
    ipm exit
    have hmask1 : h.bucketMask + 1#64 = BitVec.ofNat 64 (2 ^ k0) := by
      rw [hmask_eq]; exact (hwFullCapacityOfMask_eq hk0_2 hk0_30).1
    have hfc_bv :
        (if BitVec.ult h.bucketMask 8#64 then h.bucketMask
         else (((h.bucketMask + 1#64) >>> 3) <<< 3) - ((h.bucketMask + 1#64) >>> 3)) =
          BitVec.ofNat 64 (fullCapacity (2 ^ k0)) := by
      rw [hmask1, hmask_eq]; exact rr_fullCapacity_hw hk0_2 hk0_30
    have hfch_bv :
        BitVec.ofNat 64 (fullCapacity (2 ^ k0)) >>> 1 =
          BitVec.ofNat 64 (fullCapacity (2 ^ k0) / 2) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
    rw [hfc_bv, hfch_bv]
    by_cases hfit : st.items + additional.toNat ≤ fullCapacity (2 ^ k0) / 2
    · -- In-place rehash branch → Block 4
      have hule_t :
          BitVec.ule (BitVec.ofNat 64 (st.items + additional.toNat))
            (BitVec.ofNat 64 (fullCapacity (2 ^ k0) / 2)) = true := by
        simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hsum_lt64, Nat.mod_eq_of_lt (by omega : fullCapacity (2 ^ k0) / 2 < 2 ^ 64)]
        exact hfit
      simp only [hule_t, ↓reduceIte]
      rw [hmask1, hmask_eq]
      have hafter : b = reserveRehashAfterPool 16 allocOps st additional.toNat b := by
        unfold reserveRehashAfterPool
        have hdec : decide (st.items + additional.toNat ≤ fullCapacity st.buckets / 2) = true := by
          simp only [decide_eq_true_eq]; change st.items + additional.toNat ≤ fullCapacity st.entries.length / 2
          rwa [hlen0]
        simp only [hisE, Bool.not_false, Bool.true_and, hdec, ↓reduceIte]
      have hrip := rehash_in_place_branch_wp (plCanon := plCanon) allocOps cfg ab post
        tablePtr additional h st b k0 hk0_2 hk0_30 hlen0 htbl_ne htbl_al htbl_bnd hit_eq
        hinv_old hfit (by rw [hafter]; exact hpost)
      rw [← hitems_bv] at hrip
      ipm enter as [_, [[hpool, hback'], hhdr']]
      ipm goal apply by hrip
      ipm frame [hback', hpool]
      ipm exit
      unfold rawTableHdrOwn
      rw [hmask_eq]
      exact Entails.trans (sepConj_elim_right _ _) Entails.rfl
    · -- Resize branch → Block 2 → Block 30
      have hule_f :
          BitVec.ule (BitVec.ofNat 64 (st.items + additional.toNat))
            (BitVec.ofNat 64 (fullCapacity (2 ^ k0) / 2)) = false := by
        simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hsum_lt64, Nat.mod_eq_of_lt (by omega : fullCapacity (2 ^ k0) / 2 < 2 ^ 64)]
        exact hfit
      simp only [hule_f, Bool.false_eq_true, ↓reduceIte]
      have hnot_inp : ¬ reserveRehashInPlace st additional.toNat := by
        intro hinp
        have h2 := hinp.2
        change st.items + additional.toNat ≤ fullCapacity st.entries.length / 2 at h2
        rw [hlen0] at h2; exact hfit h2
      have ⟨hnewCap_le, hcanAlloc_raw, hcanDealloc_raw⟩ := hbud_res hnot_inp
      have hnewCap_eq : reserveRehashNewCap st additional.toNat =
          max (st.items + additional.toNat) (fullCapacity (2 ^ k0) + 1) := by
        unfold reserveRehashNewCap; change max _ (fullCapacity st.entries.length + 1) = _; rw [hlen0]
      obtain ⟨newK, hgrow, hnewK_30, hcap_eq', _, hfit_new, _⟩ :=
        dispatch_resize_grow_arith hk0_2 (by rwa [← hnewCap_eq])
      have hcap_eq : capacityToBuckets (reserveRehashNewCap st additional.toNat) = 2 ^ newK := by
        rw [hnewCap_eq]; exact hcap_eq'
      have hblk2 := rawTableReserveRehash16Fx_blk2_to_30_wp (plCanon := plCanon)
        allocOps cfg ab post tablePtr additional x3Bv h st b (fullCapacity (2 ^ k0)) newK
        (by change fullCapacity (2 ^ k0) = fullCapacity st.entries.length; rw [hlen0])
        (by
          have hfc_lt' : fullCapacity (2 ^ k0) < 2 ^ k0 := by
            change bucketToGrowthLeft (2 ^ k0) < 2 ^ k0
            rw [bucketToGrowthLeft_of_buckets hk0_2]
            by_cases h9 : 2 ^ k0 < 9 <;> simp [h9] <;> omega
          omega)
        (by rw [hnewCap_eq] at hnewCap_le; omega)
        (by omega) hnewK_30 (fun _ => by omega)
        hcap_eq hnewCap_le hfit_new htbl_ne htbl_al htbl_bnd hit_eq hinv_old
        (by rwa [hcap_eq] at hcanAlloc_raw)
        (by intro hne; have := hcanDealloc_raw hne; rwa [hcap_eq] at this)
        (by
          dsimp only []
          have hafter :
              (if st.entries.isEmpty then allocOps.afterAlloc b (tableAllocBytes 16 8 (2 ^ newK))
               else allocOps.afterDealloc (allocOps.afterAlloc b (tableAllocBytes 16 8 (2 ^ newK)))
                 (tableAllocBytes 16 8 st.buckets)) =
                reserveRehashAfterPool 16 allocOps st additional.toNat b := by
            unfold reserveRehashAfterPool
            have hdec : decide (st.items + additional.toNat ≤ fullCapacity st.buckets / 2) = false := by
              simp only [decide_eq_false_iff_not]
              change ¬ (st.items + additional.toNat ≤ fullCapacity st.entries.length / 2)
              rwa [hlen0]
            simp only [hisE, Bool.not_false, Bool.true_and, hdec, Bool.false_eq_true, ↓reduceIte, hcap_eq]
          rw [hafter]; exact hpost)
      simp only [hempty, ↓reduceIte, hlen0] at hblk2
      rw [← hitems_bv] at hblk2
      rw [hmask1]
      ipm enter as [_, [[hpool, hback'], hhdr']]
      ipm goal apply by hblk2
      ipm frame [hback', hpool]
      ipm exit
      unfold rawTableHdrOwn
      exact Entails.trans (sepConj_elim_right _ _) Entails.rfl

/-! ## 3. Core `AbiCallOk` Transport via `pullPlacementTarget` -/

private theorem rawTableReserveRehash16Fx_core_ok
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (allocOps : RawTableAllocOps B onExit pl)
    (targets : RawTableReserveRehash16FxTargets) (atom : CodeAtom)
    (hcode : ctx ⊢ CodeAtomLoaded rawTableReserveRehash16FxCanonAtom
      (pullPlacementTarget pl rawTableReserveRehash16FxCanonId atom.id targets.symMap))
    (hven : ctx ⊢ AtomVeneersLoaded rawTableReserveRehash16FxCanonAtom
      (pullPlacementTarget pl rawTableReserveRehash16FxCanonId atom.id targets.symMap))
    (halloc_ctx : ctx ⊢ allocOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hdealloc_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr allocOps.deallocSym)
    (hmemset : AbiCallOk onExit (pl.resolveTarget targets.memset 0) ctx memsetUninitSpec)
    (hmemmove : ∀ dstBs srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.resolveTarget targets.memmove 0) ctx (memmoveSpec .full dstBs srcBs))
    (tablePtr additional : BitVec 64)
    (st : SwissTableState (BitVec 64) (BitVec 64)) (b : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (rawTableReserveRehashSpec 16 rrEntryRep fxHash64 allocOps tablePtr additional st b) := by
  let plCanon := pullPlacementTarget pl rawTableReserveRehash16FxCanonId atom.id targets.symMap
  have hNoAllocAddr : plCanon.symAddr rtSymNoAllocShim = pl.symAddr allocOps.noAllocSym := by
    simp only [plCanon, pullPlacementTarget_symAddr, RawTableReserveRehash16FxTargets.symMap,
      rtSymNoAllocShim, beq_self_eq_true, ↓reduceIte]
    rw [← resolveTarget_zero_eq_targetBase, hno_alloc_tgt]
  have hAllocAddr : plCanon.symAddr rtSymAlloc = pl.symAddr allocOps.allocSym := by
    simp only [plCanon, pullPlacementTarget_symAddr, RawTableReserveRehash16FxTargets.symMap,
      rtSymAlloc, rtSymNoAllocShim,
      show ("__ruststd_rt_alloc" == "__ruststd_rt_no_alloc_shim") = false by decide,
      Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    rw [← resolveTarget_zero_eq_targetBase, halloc_tgt]
  have hDeallocAddr : plCanon.symAddr rtSymDealloc = pl.symAddr allocOps.deallocSym := by
    simp only [plCanon, pullPlacementTarget_symAddr, RawTableReserveRehash16FxTargets.symMap,
      rtSymDealloc, rtSymNoAllocShim, rtSymAlloc, rtSymMemset,
      show ("__ruststd_rt_dealloc" == "__ruststd_rt_no_alloc_shim") = false by decide,
      show ("__ruststd_rt_dealloc" == "__ruststd_rt_alloc") = false by decide,
      show ("__ruststd_rt_dealloc" == "__ruststd_rt_memset") = false by decide,
      Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    rw [← resolveTarget_zero_eq_targetBase, hdealloc_tgt]
  have hMemsetAddr : plCanon.symAddr rtSymMemset = pl.resolveTarget targets.memset 0 := by
    simp only [plCanon, pullPlacementTarget_symAddr, RawTableReserveRehash16FxTargets.symMap,
      rtSymMemset, rtSymNoAllocShim, rtSymAlloc,
      show ("__ruststd_rt_memset" == "__ruststd_rt_no_alloc_shim") = false by decide,
      show ("__ruststd_rt_memset" == "__ruststd_rt_alloc") = false by decide,
      Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    exact (resolveTarget_zero_eq_targetBase pl targets.memset).symm
  have hMemmoveAddr : plCanon.symAddr rtSymMemmove = pl.resolveTarget targets.memmove 0 := by
    simp only [plCanon, pullPlacementTarget_symAddr, RawTableReserveRehash16FxTargets.symMap,
      rtSymMemmove, rtSymNoAllocShim, rtSymAlloc, rtSymMemset, rtSymDealloc,
      show ("__ruststd_rt_memmove" == "__ruststd_rt_no_alloc_shim") = false by decide,
      show ("__ruststd_rt_memmove" == "__ruststd_rt_alloc") = false by decide,
      show ("__ruststd_rt_memmove" == "__ruststd_rt_memset") = false by decide,
      show ("__ruststd_rt_memmove" == "__ruststd_rt_dealloc") = false by decide,
      Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    exact (resolveTarget_zero_eq_targetBase pl targets.memmove).symm
  have hExt := rrExtSound allocOps halloc_ctx hNoAllocAddr hAllocAddr hDeallocAddr
    (by rw [hMemsetAddr]; exact hmemset)
    (fun dstBs srcBs => by rw [hMemmoveAddr]; exact hmemmove dstBs srcBs)
  have hLinked := rrProgLinked allocOps hExt hcode hven
    rfl rfl rfl rfl rfl
  let spec := rawTableReserveRehashSpec 16 rrEntryRep fxHash64 allocOps tablePtr additional st b
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [x0, x1, _, x3] =>
        ⌜x0 = tablePtr ∧ x1 = additional ∧ x3 = 1#64 ∧
          ReserveRehashBudgetOk 16 allocOps st additional.toNat b⌝ ∗
        RawTableAt 16 rrEntryRep fxHash64 allocOps.ValidAlloc allocOps.Block tablePtr st ∗
        allocOps.Pool b
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ => spec.post default default
  have hRes := abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := rrSelfSym) (ccId := 0)
    (nArgs := 4) (nRets := 1) (abiSpec := spec) hLinked
    (by simp [rrExt, ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam,
          ProofLib.Arm64.V4.Arm64EnvCtx.withCall, ProofLib.Arm64.V4.Arm64EnvCtx.empty]; decide)
    (by simp [rrStackOf, rrSelfSym, spec, rawTableReserveRehashSpec])
    preFn postFn
    (fun rb => by
      dsimp only [spec, rawTableReserveRehashSpec, preFn, aapcs64GprVals]
      exact Entails.rfl)
    (fun _ _ => by dsimp only [postFn, spec, rawTableReserveRehashSpec]; exact Entails.rfl)
    (fun xs hLen => by
      match xs, hLen with
      | [x0, x1, x2, x3], _ =>
        dsimp only [preFn, List.map]
        refine Entails.trans (sepConj_elim_right ctx _) ?_
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, _hx3, hbud⟩ => ?_
        rcases hx0 with rfl
        rcases hx1 with rfl
        prog_inline
        intro ab _
        exact rawTableReserveRehash16Fx_entry_wp allocOps { tlsBase := 0#64 } ab
          (fun rets => matchGprList 1 rets (postFn [x0, x1, x2, x3]))
          x0 x1 x2 x3 st b hbud
          (by dsimp only [matchGprList, postFn]; exact Entails.rfl))
  have hSymAddr : (rrExt allocOps plCanon).symAddr rrSelfSym = pl.atomAddr atom.id := by
    simp [rrExt, ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam,
      ProofLib.Arm64.V4.Arm64EnvCtx.withCall, ProofLib.Arm64.V4.Arm64EnvCtx.empty,
      rrSymAddr, rrSelfSym, plCanon]
  rw [hSymAddr] at hRes
  exact hRes

/-! ## 4. Public Exports -/

public section

/-- Standard `(u64, u64)` key-value entry representation (`elemSize = 16`, key at `+0`, value at `+8`). -/
abbrev u64KvEntryRep : BitVec 64 → BitVec 64 → BitVec 64 → SepProp :=
  kvEntryRep 0 8 (fun p k => ptsToU64 p .full k) (fun p v => ptsToU64 p .full v)

/-- Equivalence between `u64KvEntryRep` and contiguous 16-byte `ptsTo` (`leBytes64 k ++ leBytes64 v`). -/
theorem u64KvEntryRep_eq_ptsTo16 (p k v : BitVec 64) :
    u64KvEntryRep p k v = ptsTo p .full (leBytes64 k ++ leBytes64 v) :=
  ReserveRehash16Fx.rrEntryRep_eq_ptsTo16 p k v

/-- `AbiCallOk` verification of any concrete `CodeAtom` matching `rawTableReserveRehash16FxCanonAtom`
    (`elemSize = 16`, `ctrlAlign = 8`, inlined `FxHash`), polymorphic over the allocator bundle
    `allocOps : RawTableAllocOps B onExit pl` and accepting general `AtomVeneersLoaded atom pl`. -/
theorem raw_table_reserve_rehash_16_fx_atom_ok
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (allocOps : RawTableAllocOps B onExit pl)
    (targets : RawTableReserveRehash16FxTargets) (atom : CodeAtom)
    (hmatch : isRawTableReserveRehash16FxAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (halloc_ctx : ctx ⊢ allocOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hdealloc_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr allocOps.deallocSym)
    (hmemset : AbiCallOk onExit (pl.resolveTarget targets.memset 0) ctx memsetUninitSpec)
    (hmemmove : ∀ dstBs srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.resolveTarget targets.memmove 0) ctx (memmoveSpec .full dstBs srcBs))
    (tablePtr additional : BitVec 64)
    (st : SwissTableState (BitVec 64) (BitVec 64)) (b : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (rawTableReserveRehashSpec 16 u64KvEntryRep fxHash64 allocOps tablePtr additional st b) :=
  rawTableReserveRehash16Fx_core_ok allocOps targets atom
    (Entails.trans hcode (codeAtomLoaded_of_isRawTableReserveRehash16FxAtom hmatch))
    (Entails.trans hven (atomVeneersLoaded_of_isRawTableReserveRehash16FxAtom hmatch))
    halloc_ctx hno_alloc_tgt halloc_tgt hdealloc_tgt hmemset hmemmove tablePtr additional st b

/-- Veneer-free convenience variant of `raw_table_reserve_rehash_16_fx_atom_ok` taking per-callsite
    `pl.veneerAt atom.id off = none` hypotheses. -/
theorem raw_table_reserve_rehash_16_fx_atom_ok_no_veneers
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (allocOps : RawTableAllocOps B onExit pl)
    (targets : RawTableReserveRehash16FxTargets) (atom : CodeAtom)
    (hmatch : isRawTableReserveRehash16FxAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (h29c : pl.veneerAt atom.id 0x29c = none)
    (h2a8 : pl.veneerAt atom.id 0x2a8 = none)
    (h2d8 : pl.veneerAt atom.id 0x2d8 = none)
    (h3f4 : pl.veneerAt atom.id 0x3f4 = none)
    (h420 : pl.veneerAt atom.id 0x420 = none)
    (h434 : pl.veneerAt atom.id 0x434 = none)
    (h464 : pl.veneerAt atom.id 0x464 = none)
    (halloc_ctx : ctx ⊢ allocOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hdealloc_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr allocOps.deallocSym)
    (hmemset : AbiCallOk onExit (pl.resolveTarget targets.memset 0) ctx memsetUninitSpec)
    (hmemmove : ∀ dstBs srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.resolveTarget targets.memmove 0) ctx (memmoveSpec .full dstBs srcBs))
    (tablePtr additional : BitVec 64)
    (st : SwissTableState (BitVec 64) (BitVec 64)) (b : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (rawTableReserveRehashSpec 16 u64KvEntryRep fxHash64 allocOps tablePtr additional st b) :=
  rawTableReserveRehash16Fx_core_ok allocOps targets atom
    (Entails.trans hcode (codeAtomLoaded_of_isRawTableReserveRehash16FxAtom hmatch))
    (atomVeneersLoaded_of_rawTableReserveRehash16Fx_no_veneers ctx h29c h2a8 h2d8 h3f4 h420 h434 h464)
    halloc_ctx hno_alloc_tgt halloc_tgt hdealloc_tgt hmemset hmemmove tablePtr additional st b

/-- V2 `FnSpecAt` counterpart of `raw_table_reserve_rehash_16_fx_atom_ok` against
    `rawTableReserveRehashCallSpec`. -/
theorem raw_table_reserve_rehash_16_fx_fnSpecAt
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (allocOps : RawTableAllocOps B onExit pl)
    (targets : RawTableReserveRehash16FxTargets) (atom : CodeAtom)
    (hmatch : isRawTableReserveRehash16FxAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (halloc_ctx : ctx ⊢ allocOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hdealloc_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr allocOps.deallocSym)
    (hmemset : AbiCallOk onExit (pl.resolveTarget targets.memset 0) ctx memsetUninitSpec)
    (hmemmove : ∀ dstBs srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.resolveTarget targets.memmove 0) ctx (memmoveSpec .full dstBs srcBs))
    (tablePtr additional : BitVec 64)
    (st : SwissTableState (BitVec 64) (BitVec 64)) (b : B) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (rawTableReserveRehashCallSpec 16 u64KvEntryRep fxHash64 allocOps tablePtr additional st b) :=
  fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (raw_table_reserve_rehash_16_fx_atom_ok allocOps targets atom hmatch hcode hven
      halloc_ctx hno_alloc_tgt halloc_tgt hdealloc_tgt hmemset hmemmove tablePtr additional st b)

/-- High-level `SwissTableAt` lift of `raw_table_reserve_rehash_16_fx_atom_ok` for non-empty
    tables: consumes `rawTableHdrOwn ∗ SwissTableAt` and returns updated `rawTableHdrOwn ∗ SwissTableAt`
    with zero tombstones, preserved key-value bindings, and `additional.toNat ≤ st'.growthLeft`. -/
theorem raw_table_reserve_rehash_16_fx_swiss_ok
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (allocOps : RawTableAllocOps B onExit pl)
    (targets : RawTableReserveRehash16FxTargets) (atom : CodeAtom)
    (hmatch : isRawTableReserveRehash16FxAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (halloc_ctx : ctx ⊢ allocOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hdealloc_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr allocOps.deallocSym)
    (hmemset : AbiCallOk onExit (pl.resolveTarget targets.memset 0) ctx memsetUninitSpec)
    (hmemmove : ∀ dstBs srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.resolveTarget targets.memmove 0) ctx (memmoveSpec .full dstBs srcBs))
    (tablePtr additional : BitVec 64) (h : RawTableHdr)
    (st : SwissTableState (BitVec 64) (BitVec 64)) (b : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      { stackNeed := 192 + Nat.max allocOps.mallocStackNeed allocOps.freeStackNeed
        pre := fun rb =>
          ⌜rb.x0 = tablePtr ∧ rb.x1 = additional ∧ rb.x3 = 1#64 ∧
            tablePtr ≠ 0#64 ∧ tablePtr.toNat % 8 = 0 ∧ tablePtr.toNat + 32 ≤ 2 ^ 64 ∧
            st.entries ≠ [] ∧ st.Inv fxHash64 ∧
            h.bucketMask = BitVec.ofNat 64 (st.buckets - 1) ∧
            h.growthLeft.toNat = st.growthLeft ∧ h.items.toNat = st.items ∧
            allocOps.ValidAlloc (h.ctrl - BitVec.ofNat 64 (16 * st.buckets))
              (tableAllocBytes 16 8 st.buckets) ∧
            ReserveRehashBudgetOk 16 allocOps st additional.toNat b⌝ ∗
          rawTableHdrOwn tablePtr .full h ∗
          SwissTableAt allocOps.Block 16 8 fxHash64 u64KvEntryRep h.ctrl st ∗
          allocOps.Pool b
        post := fun _ _ =>
          (∃ₛ st' : SwissTableState (BitVec 64) (BitVec 64),
            ∃ₛ h' : RawTableHdr,
              ⌜st'.entries ≠ [] ∧ st'.Inv fxHash64 ∧
                additional.toNat ≤ st'.growthLeft ∧
                st'.entries.countP BucketEntry.isDeleted = 0 ∧ st'.items = st.items ∧
                st'.growthLeft = bucketToGrowthLeft st'.buckets - st.items ∧
                (∀ k : BitVec 64, lookupKey k st'.entries = lookupKey k st.entries) ∧
                (∀ (k v : BitVec 64),
                  (∃ i : Nat, st'.entries[i]? = some (.full k v)) ↔
                    (∃ i : Nat, st.entries[i]? = some (.full k v))) ∧
                tablePtr ≠ 0#64 ∧ tablePtr.toNat % 8 = 0 ∧ tablePtr.toNat + 32 ≤ 2 ^ 64 ∧
                h'.bucketMask = BitVec.ofNat 64 (st'.buckets - 1) ∧
                h'.growthLeft.toNat = st'.growthLeft ∧ h'.items.toNat = st'.items ∧
                allocOps.ValidAlloc (h'.ctrl - BitVec.ofNat 64 (16 * st'.buckets))
                  (tableAllocBytes 16 8 st'.buckets)⌝ ∗
              rawTableHdrOwn tablePtr .full h' ∗
              SwissTableAt allocOps.Block 16 8 fxHash64 u64KvEntryRep h'.ctrl st') ∗
          allocOps.Pool (reserveRehashAfterPool 16 allocOps st additional.toNat b) } := by
  have hcore := raw_table_reserve_rehash_16_fx_atom_ok allocOps targets atom hmatch hcode hven
    halloc_ctx hno_alloc_tgt halloc_tgt hdealloc_tgt hmemset hmemmove tablePtr additional st b
  refine hcore.conseq (by exact Nat.le_refl _) (fun rb => ?_) (fun _ _ => ?_)
  · dsimp only [rawTableReserveRehashSpec]
    ipm enter as [pure hp, [hhdr, [hswiss, hpool]]]
    rcases hp with ⟨hx0, hx1, hx3, ht1, ht2, ht3, hne, hinv, hmask, hgl, hit, hva, hbud⟩
    ipm have hback consuming hswiss by
      swissTableAt_to_rawTableBackingAt 16 u64KvEntryRep fxHash64 allocOps.ValidAlloc
        allocOps.Block h st hne (rr_dvd8_16_mul st.buckets) hmask hva
    ipm goal split
    · exact ⟨hx0, hx1, hx3, hbud⟩
    · ipm frame [hpool]
      unfold RawTableAt
      ipm goal exists h
      ipm goal split
      · exact ⟨ht1, ht2, ht3, hgl, hit, hinv⟩
      · ipm frame [hhdr, hback]
  · dsimp only [rawTableReserveRehashSpec]
    refine sepExists_elim fun st' => ?_
    ipm enter as [pure hp', [hraw', hpool']]
    rcases hp' with ⟨hne', hadd', hdel', hit', hgl', hlk', hkv'⟩
    ipm have ⟨h', [pure hrawp', [hhdr', hback']]⟩ consuming hraw' by Entails.rfl
    rcases hrawp' with ⟨ht1, ht2, ht3, hgl1, hit1, hinv'⟩
    have hisE' : st'.entries.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne'
    have hback_eq :
        RawTableBackingAt 16 u64KvEntryRep fxHash64 allocOps.ValidAlloc allocOps.Block h' st'.entries =
          (⌜h'.bucketMask = BitVec.ofNat 64 (st'.buckets - 1) ∧
              allocOps.ValidAlloc (h'.ctrl - BitVec.ofNat 64 (16 * st'.buckets))
                (tableAllocBytes 16 8 st'.buckets) ∧
              h'.ctrl = (h'.ctrl - BitVec.ofNat 64 (16 * st'.buckets)) +
                BitVec.ofNat 64 (16 * st'.buckets)⌝ ∗
            allocOps.Block (h'.ctrl - BitVec.ofNat 64 (16 * st'.buckets))
              (tableAllocBytes 16 8 st'.buckets) ∗
            SwissBucketsBelowAt 16 u64KvEntryRep h'.ctrl st'.entries ∗
            ptsTo h'.ctrl .full (mirrorCtrlBytes st'.buckets (st'.entries.map (BucketEntry.ctrlByte fxHash64)))) := by
      simp only [RawTableBackingAt, hisE', Bool.false_eq_true, ↓reduceIte, SwissTableState.buckets]
    ipm have [pure hbp', hres'] consuming hback' by Entails.of_eq hback_eq
    ipm have hback'' consuming hres' by
      Entails.trans (pure_sepConj_intro_left hbp' Entails.rfl) (Entails.of_eq hback_eq.symm)
    ipm have hswiss' consuming hback'' by
      rawTableBackingAt_to_swissTableAt 16 u64KvEntryRep fxHash64 allocOps.ValidAlloc allocOps.Block
        h' st' allocOps.validAlloc_basic hinv' hne' (by omega) (rr_dvd8_16_mul st'.buckets)
    ipm frame [hpool']
    ipm goal exists st'
    ipm goal exists h'
    ipm goal split
    · exact ⟨hne', hinv', hadd', hdel', hit', hgl', hlk', hkv', ht1, ht2, ht3, hbp'.1, hgl1, hit1, hbp'.2.1⟩
    · ipm frame [hhdr', hswiss']

end

end VerifiedLibraries.RustStd.Collections
