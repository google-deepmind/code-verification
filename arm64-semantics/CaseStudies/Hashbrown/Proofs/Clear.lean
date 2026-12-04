/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.MapSpecs

/-!
# Machine Verification of `hashbrown_clear` (`CaseStudies.Hashbrown.Proofs.Clear`)

Verifies `hashbrown_clear(&mut map)` against `hbClearSpec`:
- Fast path (`items == 0`): returns immediately without calling `memset`, preserving `entries`
  unchanged (`m = []` since `entries.countP BucketEntry.isFull = 0`).
- Non-empty path (`items ≠ 0`): calls `memset(ctrl, 0xff, bucket_mask + 9)` on the allocated
  control array, recomputes `growth_left = fullCapacity buckets`, resets `(growth_left, items)` to
  `(fullCapacity buckets, 0)`, and forgets all `.full` bucket slots to `ptsToUninit` (`BucketSlotOwn .empty`).
-/

set_option autoImplicit false

@[expose] public section

namespace CaseStudies.Hashbrown

open Arm64 Arm64.Process Carbon Carbon.ObjLink
open VerifiedLibraries VerifiedLibraries.MuslRust
open CaseStudies.Hashbrown.Pure

/-! ## 1. Pure & Spatial Helper Lemmas -/

private theorem refinesAssocMap_nil_of_countP_zero {entries : List BucketEntry}
    (hcnt : entries.countP BucketEntry.isFull = 0) :
    RefinesAssocMap entries [] := by
  refine ⟨List.Pairwise.nil, hcnt, fun k v => ⟨fun h => by simp [assocLookup] at h, ?_⟩⟩
  rintro ⟨idx, hget⟩
  have hmem : BucketEntry.full k v ∈ entries := List.mem_of_getElem? hget
  have hall := List.countP_eq_zero.mp hcnt
  exact absurd rfl (hall _ hmem)

private theorem allocated_of_items_ne_zero {entries : List BucketEntry}
    {growthLeft items : Nat}
    (hinv : SwissTableInv entries growthLeft items)
    (hne : items ≠ 0) :
    ∃ k : Nat, 2 ≤ k ∧ k ≤ 30 ∧ entries.length = 2 ^ k := by
  rcases hinv with ⟨_, _, h0⟩ | ⟨k, hk2, hk30, hlen, _⟩
  · exact absurd h0 hne
  · exact ⟨k, hk2, hk30, hlen⟩

private theorem replicate_append_replicate {α : Type _} :
    ∀ (m n : Nat) (x : α), List.replicate m x ++ List.replicate n x = List.replicate (m + n) x
  | 0, n, _ => by simp
  | m + 1, n, x => by
    rw [List.replicate_succ, List.cons_append, replicate_append_replicate m n x,
      Nat.succ_add, List.replicate_succ]

private theorem mirrorCtrlBytes_length_of_pow2 {k : Nat} {primary : List (BitVec 8)}
    (hk2 : 2 ≤ k) (hlen : primary.length = 2 ^ k) :
    (mirrorCtrlBytes (2 ^ k) primary).length = 2 ^ k + 8 := by
  unfold mirrorCtrlBytes
  split
  · next h4 => simp [h4, hlen]
  · next h4 =>
    have hk3 : 3 ≤ k := by
      match k with
      | 0 | 1 => omega
      | 2 => exact absurd rfl h4
      | _ + 3 => omega
    have h8 : 8 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (by omega : 0 < 2) hk3
      omega
    simp [List.length_append, List.length_take, hlen, Nat.min_eq_left h8]

private theorem replicate_tagEmpty_eq_mirrorCtrlBytes {k : Nat} (hk2 : 2 ≤ k) :
    List.replicate (2 ^ k + 8) TAG_EMPTY =
      mirrorCtrlBytes (2 ^ k) ((List.replicate (2 ^ k) BucketEntry.empty).map BucketEntry.ctrlByte) := by
  have hmap :
      (List.replicate (2 ^ k) BucketEntry.empty).map BucketEntry.ctrlByte =
        List.replicate (2 ^ k) TAG_EMPTY := by
    simp [List.map_replicate, BucketEntry.ctrlByte]
  rw [hmap]
  unfold mirrorCtrlBytes
  split
  · next h4 =>
    rw [h4, replicate_append_replicate, replicate_append_replicate]
  · next h4 =>
    have hk3 : 3 ≤ k := by
      match k with
      | 0 | 1 => omega
      | 2 => exact absurd rfl h4
      | _ + 3 => omega
    have h8 : 8 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (by omega : 0 < 2) hk3
      omega
    rw [List.take_replicate, Nat.min_eq_left h8, replicate_append_replicate]

private theorem filterMap_key_replicate_empty :
    ∀ n : Nat, (List.replicate n BucketEntry.empty).filterMap BucketEntry.key? = []
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ]
    exact filterMap_key_replicate_empty n

private theorem swissTableInv_replicate_empty {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    SwissTableInv (List.replicate (2 ^ k) BucketEntry.empty) (fullCapacity (2 ^ k)) 0 := by
  right
  refine ⟨k, hk2, hk30, List.length_replicate, ?_, ?_, ?_, ?_⟩
  · simp [List.countP_replicate, BucketEntry.isFull]
  · simp [List.countP_replicate, BucketEntry.isDeleted]
  · rw [filterMap_key_replicate_empty]
    exact List.Pairwise.nil
  · intro idx key val hget
    rw [List.getElem?_replicate] at hget
    split at hget <;> simp at hget

private theorem refinesAssocMap_replicate_empty (n : Nat) :
    RefinesAssocMap (List.replicate n BucketEntry.empty) [] := by
  apply refinesAssocMap_nil_of_countP_zero
  simp [List.countP_replicate, BucketEntry.isFull]

private theorem fullCapacity_pow2_lt_u64 {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    fullCapacity (2 ^ k) < 2 ^ 64 := by
  have hlo : 4 ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hk2
    omega
  have hhi : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega : 0 < 2) hk30
  unfold fullCapacity
  split
  · omega
  · split <;> omega

private theorem clear_growthLeft_bv_eq {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    let mask := BitVec.ofNat 64 (2 ^ k - 1)
    let q := (mask + 1#64) >>> 3
    (if BitVec.ult mask 8#64 then mask else (q <<< 3) - q) =
      BitVec.ofNat 64 (fullCapacity (2 ^ k)) := by
  have hlo : 4 ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hk2
    omega
  have hhi : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega : 0 < 2) hk30
  dsimp only
  by_cases hk_le3 : k ≤ 3
  · have hcases : k = 2 ∨ k = 3 := by omega
    rcases hcases with rfl | rfl <;> decide
  · have hk4 : 4 ≤ k := by omega
    have h16 : 16 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (by omega : 0 < 2) hk4
      omega
    have hmask_toNat : (BitVec.ofNat 64 (2 ^ k - 1)).toNat = 2 ^ k - 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hult_false : BitVec.ult (BitVec.ofNat 64 (2 ^ k - 1)) 8#64 = false := by
      simp [BitVec.ult, hmask_toNat]
      omega
    rw [hult_false]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hadd1 : BitVec.ofNat 64 (2 ^ k - 1) + 1#64 = BitVec.ofNat 64 (2 ^ k) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hmask_toNat, BitVec.toNat_ofNat]
      change (2 ^ k - 1 + 1) % 2 ^ 64 = 2 ^ k % 2 ^ 64
      omega
    rw [hadd1]
    have hdiv8_mul : (2 ^ k / 8) * 8 = 2 ^ k := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
      rw [Nat.pow_add]
      change (2 ^ m * 8) / 8 * 8 = 2 ^ m * 8
      rw [Nat.mul_div_cancel _ (by omega)]
    have hq_toNat : ((BitVec.ofNat 64 (2 ^ k)) >>> 3).toNat = 2 ^ k / 8 := by
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact Nat.shiftRight_eq_div_pow (2 ^ k) 3
    have hlsl_toNat : ((((BitVec.ofNat 64 (2 ^ k)) >>> 3) <<< 3)).toNat = (2 ^ k / 8) * 8 := by
      rw [BitVec.toNat_shiftLeft, hq_toNat, Nat.shiftLeft_eq]
      change ((2 ^ k / 8) * 8) % 2 ^ 64 = (2 ^ k / 8) * 8
      exact Nat.mod_eq_of_lt (by omega)
    have hcap_eq : fullCapacity (2 ^ k) = (2 ^ k / 8) * 7 := by
      unfold fullCapacity
      split
      · omega
      · split
        · omega
        · rfl
    rw [hcap_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hlsl_toNat, hq_toNat, BitVec.toNat_ofNat]
    omega

private theorem tableBucketsPrefixOwn_to_empty (ctrl : BitVec 64)
    (entries : List BucketEntry) (buckets : Nat) :
    ∀ n : Nat, n ≤ buckets →
      TableBucketsPrefixOwn ctrl entries n ⊢
        |==> TableBucketsPrefixOwn ctrl (List.replicate buckets BucketEntry.empty) n
  | 0, _ => bupd_intro emp
  | n + 1, hn => by
    unfold TableBucketsPrefixOwn
    have ih := tableBucketsPrefixOwn_to_empty ctrl entries buckets n (by omega)
    have hslot0 := bucketSlotOwn_to_uninit (bucketSlotAddr ctrl n) (entries[n]?.getD .empty)
    have hrep : ((List.replicate buckets BucketEntry.empty)[n]?).getD .empty = .empty := by
      rw [List.getElem?_replicate]
      simp [show n < buckets by omega]
    rw [hrep]
    dsimp only [BucketSlotOwn]
    exact Entails.trans
      (Entails.trans (sepConj_mono_left _ ih) (bupd_frame_r _ _))
      (Entails.trans (bupd_mono (sepConj_mono_right _ hslot0))
        (Entails.trans (bupd_mono (bupd_frame_l _ _)) (Entails.of_eq (bupd_trans _))))

private theorem tableBucketsOwn_to_empty (ctrl : BitVec 64) (entries : List BucketEntry) :
    TableBucketsOwn ctrl entries ⊢
      |==> TableBucketsOwn ctrl (List.replicate entries.length BucketEntry.empty) := by
  unfold TableBucketsOwn
  rw [List.length_replicate]
  exact tableBucketsPrefixOwn_to_empty ctrl entries entries.length entries.length (Nat.le_refl _)

/-! ## 2. Machine Proofs (`hb_clear_atom_ok` & `hb_clear_ok`) -/

/-- Atom-level contract for `hbClearAtom` (`hashbrown_clear`). -/
theorem hb_clear_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (entries : List BucketEntry) (m : CliMap)
    (hven : pl.veneerAt hbClearAtom.id 0x2c = none)
    (hcode : ctx ⊢ CodeAtomLoaded hbClearAtom pl)
    (hmemset : ∀ oldBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memset") ctx (MuslRust.memsetSpec oldBs)) :
    AbiCallOk onExit (pl.atomAddr hbClearAtom.id) ctx (hbClearSpec block mapPtr entries m) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [hbClearSpec]
  unfold U64MapOwn
  have hpure1 :
      (ctx ∗
        regsOwn rb ∗
        StackBelow rb.sp 64 ∗
        (⌜rb.x0 = mapPtr⌝ ∗
          ∃ₛ h : RawMapHdr,
            ⌜mapPtr ≠ 0#64 ∧
              mapPtr.toNat % 8 = 0 ∧
              mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
              SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧
              RefinesAssocMap entries m⌝ ∗
            rawMapHdrOwn mapPtr .full h ∗
            TableBackingOwn block h entries)) =
      (⌜rb.x0 = mapPtr⌝ ∗
        (∃ₛ h : RawMapHdr,
          ⌜mapPtr ≠ 0#64 ∧
            mapPtr.toNat % 8 = 0 ∧
            mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
            SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧
            RefinesAssocMap entries m⌝ ∗
          (ctx ∗
            regsOwn rb ∗
            StackBelow rb.sp 64 ∗
            rawMapHdrOwn mapPtr .full h ∗
            TableBackingOwn block h entries))) := by
    have h1 :
        (ctx ∗
          regsOwn rb ∗
          StackBelow rb.sp 64 ∗
          (⌜rb.x0 = mapPtr⌝ ∗
            ∃ₛ h : RawMapHdr,
              ⌜mapPtr ≠ 0#64 ∧
                mapPtr.toNat % 8 = 0 ∧
                mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
                SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧
                RefinesAssocMap entries m⌝ ∗
              rawMapHdrOwn mapPtr .full h ∗
              TableBackingOwn block h entries)) =
        (⌜rb.x0 = mapPtr⌝ ∗
          ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp 64) ∗
            ∃ₛ h : RawMapHdr,
              ⌜mapPtr ≠ 0#64 ∧
                mapPtr.toNat % 8 = 0 ∧
                mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
                SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧
                RefinesAssocMap entries m⌝ ∗
              rawMapHdrOwn mapPtr .full h ∗
              TableBackingOwn block h entries)) := by ac_rfl
    rw [h1, sepExists_sepConj_right]
    congr 1
    apply sepExists_congr; intro h
    ac_rfl
  rw [hpure1]
  refine Reaches.pure_left fun hx0 => ?_
  refine Reaches.exists_left fun h => ?_
  refine Reaches.pure_left fun ⟨hmap_ne, hmap_al, hmap_bnd, hinv, _href⟩ => ?_
  have hrb : rb = { rb with x0 := mapPtr } := by
    cases rb; simp at hx0; subst hx0; rfl
  have h8_lt : mapPtr.toNat + 8 < 2 ^ 64 := by omega
  have h8_al : (mapPtr + 8#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add]
    have c : (8#64 : BitVec 64).toNat = 8 := rfl
    rw [c, Nat.mod_eq_of_lt h8_lt]; omega
  have h8_bnd : (mapPtr + 8#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]
    have c : (8#64 : BitVec 64).toNat = 8 := rfl
    rw [c, Nat.mod_eq_of_lt h8_lt]; omega
  have h16_lt : mapPtr.toNat + 16 < 2 ^ 64 := by omega
  have h16_al : (mapPtr + 16#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add]
    have c : (16#64 : BitVec 64).toNat = 16 := rfl
    rw [c, Nat.mod_eq_of_lt h16_lt]; omega
  have h16_bnd16 : (mapPtr + 16#64).toNat + 16 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]
    have c : (16#64 : BitVec 64).toNat = 16 := rfl
    rw [c, Nat.mod_eq_of_lt h16_lt]; omega
  have h24_lt : mapPtr.toNat + 24 < 2 ^ 64 := by omega
  have h24_al : (mapPtr + 24#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add]
    have c : (24#64 : BitVec 64).toNat = 24 := rfl
    rw [c, Nat.mod_eq_of_lt h24_lt]; omega
  have h24_bnd : (mapPtr + 24#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]
    have c : (24#64 : BitVec 64).toNat = 24 := rfl
    rw [c, Nat.mod_eq_of_lt h24_lt]; omega
  conv => arg 3; rw [hrb]
  unfold rawMapHdrOwn
  -- Step `0x00: ldr x8, [x0, #0x18]` up to `0x04: cbz x8, 0x5c`
  sym_step
  sym_branch hitems_zero
  · -- Fast path: `h.items == 0#64` (`PC = +0x5c: ret`)
    have hitems0 : h.items = 0#64 := eq_of_beq hitems_zero
    have hcnt0 : entries.countP BucketEntry.isFull = 0 := by
      rcases hinv with ⟨rfl, _, _⟩ | ⟨_, _, _, _, hitems_eq, _⟩
      · rfl
      · rw [hitems0] at hitems_eq; exact hitems_eq.symm
    have href_nil : RefinesAssocMap entries [] := refinesAssocMap_nil_of_countP_zero hcnt0
    refine Reaches.mono_post
      (post' := fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved { rb with x0 := mapPtr } rb'⌝ ∗
            regsOwn rb' ∗
            StackBelow rb.sp 64 ∗
            ptsToU64 mapPtr .full h.ctrl ∗
            ptsToU64 (mapPtr + 8#64) .full h.bucketMask ∗
            ptsToU64 (mapPtr + 16#64) .full h.growthLeft ∗
            ptsToU64 (mapPtr + 24#64) .full h.items ∗
            TableBackingOwn block h entries)
      ?_ ?_
    · intro pc'
      refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
      have hcs : CalleeSavedPreserved { rb with x0 := mapPtr } rb' = CalleeSavedPreserved rb rb' := by
        rw [← hrb]
      rw [hcs]
      have hfold :
          (⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗
            StackBelow rb.sp 64 ∗
            ptsToU64 mapPtr .full h.ctrl ∗
            ptsToU64 (mapPtr + 8#64) .full h.bucketMask ∗
            ptsToU64 (mapPtr + 16#64) .full h.growthLeft ∗
            ptsToU64 (mapPtr + 24#64) .full h.items ∗
            TableBackingOwn block h entries) =
          (⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗
            StackBelow rb.sp 64 ∗
            (rawMapHdrOwn mapPtr .full h ∗ TableBackingOwn block h entries)) := by
        unfold rawMapHdrOwn; ac_rfl
      rw [hfold]
      have hu64 : rawMapHdrOwn mapPtr .full h ∗ TableBackingOwn block h entries ⊢
          ∃ₛ entries' : List BucketEntry,
            ⌜entries'.length = entries.length ∧
              entries'.countP BucketEntry.isDeleted ≤ entries.countP BucketEntry.isDeleted⌝ ∗
            ∃ₛ h' : RawMapHdr,
              ⌜mapPtr ≠ 0#64 ∧
                mapPtr.toNat % 8 = 0 ∧
                mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
                SwissTableInv entries' h'.growthLeft.toNat h'.items.toNat ∧
                RefinesAssocMap entries' []⌝ ∗
              rawMapHdrOwn mapPtr .full h' ∗
              TableBackingOwn block h' entries' := by
        refine Entails.trans ?_
          (sepExists_intro (Φ := fun entries' =>
            ⌜entries'.length = entries.length ∧
              entries'.countP BucketEntry.isDeleted ≤ entries.countP BucketEntry.isDeleted⌝ ∗
            ∃ₛ h' : RawMapHdr,
              ⌜mapPtr ≠ 0#64 ∧
                mapPtr.toNat % 8 = 0 ∧
                mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
                SwissTableInv entries' h'.growthLeft.toNat h'.items.toNat ∧
                RefinesAssocMap entries' []⌝ ∗
              rawMapHdrOwn mapPtr .full h' ∗
              TableBackingOwn block h' entries') entries)
        refine pure_sepConj_intro_left ⟨rfl, Nat.le_refl _⟩ ?_
        refine Entails.trans ?_
          (sepExists_intro (Φ := fun h' =>
            ⌜mapPtr ≠ 0#64 ∧
              mapPtr.toNat % 8 = 0 ∧
              mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
              SwissTableInv entries h'.growthLeft.toNat h'.items.toNat ∧
              RefinesAssocMap entries []⌝ ∗
            rawMapHdrOwn mapPtr .full h' ∗
            TableBackingOwn block h' entries) h)
        exact pure_sepConj_intro_left ⟨hmap_ne, hmap_al, hmap_bnd, hinv, href_nil⟩ Entails.rfl
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hu64))
    · sym_ret
  · -- Non-empty path: `(h.items == 0#64) = false` (`PC = +0x08`)
    have hitems_ne : h.items.toNat ≠ 0 := by
      intro hz
      have hbv0 : h.items = 0#64 := BitVec.eq_of_toNat_eq hz
      rw [hbv0] at hitems_zero
      simp at hitems_zero
    obtain ⟨k, hk2, hk30, hlen_pow2⟩ := allocated_of_items_ne_zero hinv hitems_ne
    have hbuckets_lo : 4 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (by omega : 0 < 2) hk2
      omega
    have hbuckets_hi : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega : 0 < 2) hk30
    have hnonempty : entries.isEmpty = false := by
      cases entries with
      | nil => simp at hlen_pow2; omega
      | cons _ _ => rfl
    conv =>
      arg 3
      unfold TableBackingOwn
      rw [hnonempty]
      simp only [Bool.false_eq_true, ↓reduceIte]
    have hpure_back : ∀ r0 : MachineRegs,
        (ctx ∗
          regsOwn r0 ∗
          ptsToU64 (mapPtr + 24#64) .full h.items ∗
          StackBelow rb.sp 64 ∗
          ptsToU64 mapPtr .full h.ctrl ∗
          ptsToU64 (mapPtr + 8#64) .full h.bucketMask ∗
          ptsToU64 (mapPtr + 16#64) .full h.growthLeft ∗
          (⌜h.bucketMask = BitVec.ofNat 64 (entries.length - 1) ∧
            h.growthLeft = BitVec.ofNat 64 h.growthLeft.toNat ∧
            h.items = BitVec.ofNat 64 h.items.toNat ∧
            h.ctrl - BitVec.ofNat 64 (16 * entries.length) ≠ 0#64 ∧
            (h.ctrl - BitVec.ofNat 64 (16 * entries.length)).toNat % 16 = 0 ∧
            h.ctrl.toNat =
              (h.ctrl - BitVec.ofNat 64 (16 * entries.length)).toNat + 16 * entries.length ∧
            (h.ctrl - BitVec.ofNat 64 (16 * entries.length)).toNat +
              tableAllocBytes entries.length ≤ USER_VA_LIMIT ∧
            (h.ctrl - BitVec.ofNat 64 (16 * entries.length)).toNat +
              tableAllocBytes entries.length ≤ 2 ^ 64⌝ ∗
            block (h.ctrl - BitVec.ofNat 64 (16 * entries.length)) (tableAllocBytes entries.length) ∗
            TableBucketsOwn h.ctrl entries ∗
            ptsTo h.ctrl .full (mirrorCtrlBytes entries.length (entries.map BucketEntry.ctrlByte)))) =
        (⌜h.bucketMask = BitVec.ofNat 64 (entries.length - 1) ∧
          h.growthLeft = BitVec.ofNat 64 h.growthLeft.toNat ∧
          h.items = BitVec.ofNat 64 h.items.toNat ∧
          h.ctrl - BitVec.ofNat 64 (16 * entries.length) ≠ 0#64 ∧
          (h.ctrl - BitVec.ofNat 64 (16 * entries.length)).toNat % 16 = 0 ∧
          h.ctrl.toNat =
            (h.ctrl - BitVec.ofNat 64 (16 * entries.length)).toNat + 16 * entries.length ∧
          (h.ctrl - BitVec.ofNat 64 (16 * entries.length)).toNat +
            tableAllocBytes entries.length ≤ USER_VA_LIMIT ∧
          (h.ctrl - BitVec.ofNat 64 (16 * entries.length)).toNat +
            tableAllocBytes entries.length ≤ 2 ^ 64⌝ ∗
          (ctx ∗
            regsOwn r0 ∗
            StackBelow rb.sp 64 ∗
            ptsToU64 mapPtr .full h.ctrl ∗
            ptsToU64 (mapPtr + 8#64) .full h.bucketMask ∗
            ptsToU64 (mapPtr + 16#64) .full h.growthLeft ∗
            ptsToU64 (mapPtr + 24#64) .full h.items ∗
            block (h.ctrl - BitVec.ofNat 64 (16 * entries.length)) (tableAllocBytes entries.length) ∗
            TableBucketsOwn h.ctrl entries ∗
            ptsTo h.ctrl .full (mirrorCtrlBytes entries.length (entries.map BucketEntry.ctrlByte)))) :=
      fun _ => by ac_rfl
    rw [hpure_back]
    refine Reaches.pure_left fun ⟨hbmask, _hgl_bv, _hit_bv, halloc_ne, halloc_al, hctrl_nat, halloc_uva, halloc_u64⟩ => ?_
    have hmask_ne : (h.bucketMask == 0#64) = false := by
      rw [hbmask, hlen_pow2]
      apply beq_false_of_ne
      intro heq
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
      change 2 ^ k - 1 = 0 at ht
      omega
    have hctrl_bnd : h.ctrl.toNat + (2 ^ k + 8) ≤ 2 ^ 64 := by
      unfold tableAllocBytes at halloc_u64
      rw [hlen_pow2] at hctrl_nat halloc_u64
      omega
    have hmir_len :
        (mirrorCtrlBytes entries.length (entries.map BucketEntry.ctrlByte)).length = 2 ^ k + 8 := by
      rw [hlen_pow2]
      exact mirrorCtrlBytes_length_of_pow2 hk2 (by simp [hlen_pow2])
    have hx2_eq : h.bucketMask + 9#64 = BitVec.ofNat 64 (2 ^ k + 8) := by
      rw [hbmask, hlen_pow2]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      change ((2 ^ k - 1) % 2 ^ 64 + 9) % 2 ^ 64 = (2 ^ k + 8) % 2 ^ 64
      omega
    have hx2_nat : (h.bucketMask + 9#64).toNat = 2 ^ k + 8 := by
      rw [hx2_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    -- Merge `ptsToU64 (mapPtr + 16#64)` and `ptsToU64 (mapPtr + 24#64)` into a 16-byte slice for `stp`
    have h16_add8 : (mapPtr + 16#64) + 8#64 = mapPtr + 24#64 := by
      rw [BitVec.add_assoc]; rfl
    have hlen8 : ∀ v : BitVec 64, (leBytes64 v).length = 8 := fun _ => rfl
    have hmerge16 :
        (ptsToU64 (mapPtr + 16#64) .full h.growthLeft ∗
          ptsToU64 (mapPtr + 24#64) .full h.items) =
        ptsTo (mapPtr + 16#64) .full (leBytes64 h.growthLeft ++ leBytes64 h.items) := by
      unfold ptsToU64
      rw [ptsTo_append (by simp [hlen8]), hlen8]
      change (ptsTo (mapPtr + 16#64) .full (leBytes64 h.growthLeft) ∗
        ptsTo (mapPtr + 24#64) .full (leBytes64 h.items)) = _
      rw [← h16_add8]
    -- Upgrade `TableBucketsOwn h.ctrl entries` to `TableBucketsOwn h.ctrl (List.replicate entries.length .empty)`
    let entries' := List.replicate entries.length BucketEntry.empty
    let newGl := BitVec.ofNat 64 (fullCapacity (2 ^ k))
    let h' : RawMapHdr :=
      { ctrl := h.ctrl, bucketMask := h.bucketMask, growthLeft := newGl, items := 0#64 }
    have hupd_buckets : ∀ r0 : MachineRegs,
        (ctx ∗
          regsOwn r0 ∗
          StackBelow rb.sp 64 ∗
          ptsToU64 mapPtr .full h.ctrl ∗
          ptsToU64 (mapPtr + 8#64) .full h.bucketMask ∗
          ptsToU64 (mapPtr + 16#64) .full h.growthLeft ∗
          ptsToU64 (mapPtr + 24#64) .full h.items ∗
          block (h.ctrl - BitVec.ofNat 64 (16 * entries.length)) (tableAllocBytes entries.length) ∗
          TableBucketsOwn h.ctrl entries ∗
          ptsTo h.ctrl .full (mirrorCtrlBytes entries.length (entries.map BucketEntry.ctrlByte))) ⊢
        |==>
        (ctx ∗
          regsOwn r0 ∗
          StackBelow rb.sp 64 ∗
          ptsToU64 mapPtr .full h.ctrl ∗
          ptsToU64 (mapPtr + 8#64) .full h.bucketMask ∗
          ptsTo (mapPtr + 16#64) .full (leBytes64 h.growthLeft ++ leBytes64 h.items) ∗
          block (h.ctrl - BitVec.ofNat 64 (16 * entries.length)) (tableAllocBytes entries.length) ∗
          TableBucketsOwn h.ctrl entries' ∗
          ptsTo h.ctrl .full (mirrorCtrlBytes entries.length (entries.map BucketEntry.ctrlByte))) := by
      intro r0
      have hassoc1 :
          (ctx ∗
            regsOwn r0 ∗
            StackBelow rb.sp 64 ∗
            ptsToU64 mapPtr .full h.ctrl ∗
            ptsToU64 (mapPtr + 8#64) .full h.bucketMask ∗
            ptsToU64 (mapPtr + 16#64) .full h.growthLeft ∗
            ptsToU64 (mapPtr + 24#64) .full h.items ∗
            block (h.ctrl - BitVec.ofNat 64 (16 * entries.length)) (tableAllocBytes entries.length) ∗
            TableBucketsOwn h.ctrl entries ∗
            ptsTo h.ctrl .full (mirrorCtrlBytes entries.length (entries.map BucketEntry.ctrlByte))) =
          (TableBucketsOwn h.ctrl entries ∗
            (ctx ∗
              regsOwn r0 ∗
              StackBelow rb.sp 64 ∗
              ptsToU64 mapPtr .full h.ctrl ∗
              ptsToU64 (mapPtr + 8#64) .full h.bucketMask ∗
              (ptsToU64 (mapPtr + 16#64) .full h.growthLeft ∗
                ptsToU64 (mapPtr + 24#64) .full h.items) ∗
              block (h.ctrl - BitVec.ofNat 64 (16 * entries.length)) (tableAllocBytes entries.length) ∗
              ptsTo h.ctrl .full (mirrorCtrlBytes entries.length (entries.map BucketEntry.ctrlByte)))) := by
        ac_rfl
      have hassoc2 :
          (TableBucketsOwn h.ctrl entries' ∗
            (ctx ∗
              regsOwn r0 ∗
              StackBelow rb.sp 64 ∗
              ptsToU64 mapPtr .full h.ctrl ∗
              ptsToU64 (mapPtr + 8#64) .full h.bucketMask ∗
              ptsTo (mapPtr + 16#64) .full (leBytes64 h.growthLeft ++ leBytes64 h.items) ∗
              block (h.ctrl - BitVec.ofNat 64 (16 * entries.length)) (tableAllocBytes entries.length) ∗
              ptsTo h.ctrl .full (mirrorCtrlBytes entries.length (entries.map BucketEntry.ctrlByte)))) =
          (ctx ∗
            regsOwn r0 ∗
            StackBelow rb.sp 64 ∗
            ptsToU64 mapPtr .full h.ctrl ∗
            ptsToU64 (mapPtr + 8#64) .full h.bucketMask ∗
            ptsTo (mapPtr + 16#64) .full (leBytes64 h.growthLeft ++ leBytes64 h.items) ∗
            block (h.ctrl - BitVec.ofNat 64 (16 * entries.length)) (tableAllocBytes entries.length) ∗
            TableBucketsOwn h.ctrl entries' ∗
            ptsTo h.ctrl .full (mirrorCtrlBytes entries.length (entries.map BucketEntry.ctrlByte))) := by
        ac_rfl
      rw [hassoc1, hmerge16, ← hassoc2]
      exact Entails.trans
        (sepConj_mono_left _ (tableBucketsOwn_to_empty h.ctrl entries))
        (bupd_frame_r _ _)
    refine Reaches.bupd_left (hupd_buckets _) ?_
    refine Reaches.mono_post
      (post' := fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved { rb with x0 := mapPtr } rb'⌝ ∗
            regsOwn rb' ∗
            StackBelow rb.sp 64 ∗
            ptsToU64 mapPtr .full h.ctrl ∗
            ptsToU64 (mapPtr + 8#64) .full h.bucketMask ∗
            ptsTo (mapPtr + 16#64) .full (leBytes64 newGl ++ leBytes64 0#64) ∗
            block (h.ctrl - BitVec.ofNat 64 (16 * entries.length)) (tableAllocBytes entries.length) ∗
            TableBucketsOwn h.ctrl entries' ∗
            ptsTo h.ctrl .full (List.replicate (2 ^ k + 8) TAG_EMPTY))
      ?_ ?_
    · intro pc'
      refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
      have hcs : CalleeSavedPreserved { rb with x0 := mapPtr } rb' = CalleeSavedPreserved rb rb' := by
        rw [← hrb]
      rw [hcs]
      have hsplit16 :
          ptsTo (mapPtr + 16#64) .full (leBytes64 newGl ++ leBytes64 0#64) =
          (ptsToU64 (mapPtr + 16#64) .full newGl ∗ ptsToU64 (mapPtr + 24#64) .full 0#64) := by
        unfold ptsToU64
        rw [ptsTo_append (by simp [hlen8]), hlen8]
        change (ptsTo (mapPtr + 16#64) .full (leBytes64 newGl) ∗
          ptsTo ((mapPtr + 16#64) + 8#64) .full (leBytes64 0#64)) =
          (ptsTo (mapPtr + 16#64) .full (leBytes64 newGl) ∗
            ptsTo (mapPtr + 24#64) .full (leBytes64 0#64))
        rw [h16_add8]
      rw [hsplit16]
      have hent_len : entries'.length = entries.length := List.length_replicate
      have hent_nonempty : entries'.isEmpty = false := by
        cases hrep : entries' with
        | nil =>
          have h0 : entries'.length = 0 := by rw [hrep]; rfl
          rw [hent_len, hlen_pow2] at h0
          omega
        | cons _ _ => rfl
      have hmir_new :
          List.replicate (2 ^ k + 8) TAG_EMPTY =
            mirrorCtrlBytes entries'.length (entries'.map BucketEntry.ctrlByte) := by
        dsimp only [entries']
        rw [List.length_replicate, hlen_pow2]
        exact replicate_tagEmpty_eq_mirrorCtrlBytes hk2
      have hnewGl_nat : newGl.toNat = fullCapacity (2 ^ k) := by
        dsimp only [newGl]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (fullCapacity_pow2_lt_u64 hk2 hk30)]
      have hinv_new : SwissTableInv entries' h'.growthLeft.toNat h'.items.toNat := by
        dsimp only [entries', h']
        have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
        rw [hlen_pow2, hnewGl_nat, h0]
        exact swissTableInv_replicate_empty hk2 hk30
      have href_new : RefinesAssocMap entries' [] := refinesAssocMap_replicate_empty entries.length
      have hdel_le : entries'.countP BucketEntry.isDeleted ≤ entries.countP BucketEntry.isDeleted := by
        dsimp only [entries']
        simp [List.countP_replicate, BucketEntry.isDeleted]
      have hback_eq :
          (block (h.ctrl - BitVec.ofNat 64 (16 * entries.length)) (tableAllocBytes entries.length) ∗
            TableBucketsOwn h.ctrl entries' ∗
            ptsTo h.ctrl .full (List.replicate (2 ^ k + 8) TAG_EMPTY)) ⊢
          TableBackingOwn block h' entries' := by
        unfold TableBackingOwn
        rw [hent_nonempty]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hent_len, hmir_new, hent_len]
        refine pure_sepConj_intro_left ?_ Entails.rfl
        dsimp only [h']
        refine ⟨hbmask, ?_, rfl, halloc_ne, halloc_al, hctrl_nat, halloc_uva, halloc_u64⟩
        rw [hnewGl_nat]
      have hfold :
          (⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗
            StackBelow rb.sp 64 ∗
            ptsToU64 mapPtr .full h.ctrl ∗
            ptsToU64 (mapPtr + 8#64) .full h.bucketMask ∗
            (ptsToU64 (mapPtr + 16#64) .full newGl ∗ ptsToU64 (mapPtr + 24#64) .full 0#64) ∗
            block (h.ctrl - BitVec.ofNat 64 (16 * entries.length)) (tableAllocBytes entries.length) ∗
            TableBucketsOwn h.ctrl entries' ∗
            ptsTo h.ctrl .full (List.replicate (2 ^ k + 8) TAG_EMPTY)) =
          (⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗
            StackBelow rb.sp 64 ∗
            (rawMapHdrOwn mapPtr .full h' ∗
              (block (h.ctrl - BitVec.ofNat 64 (16 * entries.length)) (tableAllocBytes entries.length) ∗
                TableBucketsOwn h.ctrl entries' ∗
                ptsTo h.ctrl .full (List.replicate (2 ^ k + 8) TAG_EMPTY)))) := by
        unfold rawMapHdrOwn; dsimp only [h']; ac_rfl
      rw [hfold]
      have hu64 :
          (rawMapHdrOwn mapPtr .full h' ∗
            (block (h.ctrl - BitVec.ofNat 64 (16 * entries.length)) (tableAllocBytes entries.length) ∗
              TableBucketsOwn h.ctrl entries' ∗
              ptsTo h.ctrl .full (List.replicate (2 ^ k + 8) TAG_EMPTY))) ⊢
          ∃ₛ e2 : List BucketEntry,
            ⌜e2.length = entries.length ∧
              e2.countP BucketEntry.isDeleted ≤ entries.countP BucketEntry.isDeleted⌝ ∗
            ∃ₛ hdr2 : RawMapHdr,
              ⌜mapPtr ≠ 0#64 ∧
                mapPtr.toNat % 8 = 0 ∧
                mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
                SwissTableInv e2 hdr2.growthLeft.toNat hdr2.items.toNat ∧
                RefinesAssocMap e2 []⌝ ∗
              rawMapHdrOwn mapPtr .full hdr2 ∗
              TableBackingOwn block hdr2 e2 := by
        refine Entails.trans (sepConj_mono_right _ hback_eq) ?_
        refine Entails.trans ?_
          (sepExists_intro (Φ := fun e2 =>
            ⌜e2.length = entries.length ∧
              e2.countP BucketEntry.isDeleted ≤ entries.countP BucketEntry.isDeleted⌝ ∗
            ∃ₛ hdr2 : RawMapHdr,
              ⌜mapPtr ≠ 0#64 ∧
                mapPtr.toNat % 8 = 0 ∧
                mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
                SwissTableInv e2 hdr2.growthLeft.toNat hdr2.items.toNat ∧
                RefinesAssocMap e2 []⌝ ∗
              rawMapHdrOwn mapPtr .full hdr2 ∗
              TableBackingOwn block hdr2 e2) entries')
        refine pure_sepConj_intro_left ⟨hent_len, hdel_le⟩ ?_
        refine Entails.trans ?_
          (sepExists_intro (Φ := fun hdr2 =>
            ⌜mapPtr ≠ 0#64 ∧
              mapPtr.toNat % 8 = 0 ∧
              mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
              SwissTableInv entries' hdr2.growthLeft.toNat hdr2.items.toNat ∧
              RefinesAssocMap entries' []⌝ ∗
            rawMapHdrOwn mapPtr .full hdr2 ∗
            TableBackingOwn block hdr2 entries') h')
        exact pure_sepConj_intro_left ⟨hmap_ne, hmap_al, hmap_bnd, hinv_new, href_new⟩ Entails.rfl
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hu64))
    · -- Symbolic execution of `0x08..0x5c`
      sym_stack_alloc 32
      sym_steps
      sym_call hmemset
      sym_steps
      sym_stack_free
      sym_ret
      have hubfm1 : (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true := rfl
      have hubfm2 : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
      have htag_ff :
          BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 255#64)) = TAG_EMPTY := rfl
      have hdec_lt : ∀ a b : BitVec 64, decide (a < b) = BitVec.ult a b := by
        intro a b
        apply Bool.eq_iff_iff.mpr
        simp [BitVec.lt_def, BitVec.ult]
      rw [hubfm1, hubfm2]
      simp only [↓reduceIte]
      rw [hx2_nat, htag_ff, hdec_lt, hbmask, hlen_pow2, clear_growthLeft_bv_eq hk2 hk30]
      exact Entails.trans (sepConj_elim_right ctx _) (bupd_intro _)

/-- Symbol-level contract for `hashbrown_clear` matching `HashbrownMapOps.clear_ok`. -/
@[fn_spec "hashbrown_clear"]
theorem hb_clear_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (entries : List BucketEntry) (m : CliMap)
    (hpl : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded hbClearAtom pl)
    (hmemset : ∀ oldBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memset") ctx (MuslRust.memsetSpec oldBs)) :
    AbiCallOk onExit (pl.symAddr "hashbrown_clear") ctx (hbClearSpec block mapPtr entries m) := by
  rw [hpl.sym_hb_clear]
  exact hb_clear_atom_ok block mapPtr entries m hpl.ven_hb_clear_memset hcode hmemset

end CaseStudies.Hashbrown

end
