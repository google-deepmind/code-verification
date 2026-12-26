/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.MapSpecs
import ProofLib.Arm64.V5
import CaseStudies.Hashbrown.Generated.ClearDecomp

/-!
# Machine Verification of `hashbrown_clear` (`CaseStudies.Hashbrown.Proofs.Clear`)

Verifies `hashbrown_clear(&mut map)` against `hbClearSpec` via ProofLib V5 (`MidProg`):
- Fast path (`items == 0`): returns immediately without calling `memset`, preserving `entries`
  unchanged (`m = []` since `entries.countP BucketEntry.isFull = 0`).
- Non-empty path (`items ≠ 0`): calls `memset(ctrl, 0xff, bucket_mask + 9)` on the allocated
  control array, recomputes `growth_left = fullCapacity buckets`, resets `(growth_left, items)` to
  `(fullCapacity buckets, 0)`, and forgets all `.full` bucket slots to `ptsToUninit` (`BucketSlotOwn .empty`).
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.Proofs.V2

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries VerifiedLibraries.MuslRust
open CaseStudies.Hashbrown.Pure
open CaseStudies.Hashbrown.Generated.ClearDecomp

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
    have hrep : ((List.replicate buckets BucketEntry.empty)[n]?).getD .empty = .empty := by
      rw [List.getElem?_replicate]
      simp [show n < buckets by omega]
    rw [hrep]
    ipm enter
    ipm update hpref' by tableBucketsPrefixOwn_to_empty ctrl entries buckets n (by omega)
    ipm update hslot' by bucketSlotOwn_to_uninit (bucketSlotAddr ctrl n) (entries[n]?.getD .empty)
    ipm update intro
    dsimp only [BucketSlotOwn]
    ipm frame!

private theorem tableBucketsOwn_to_empty (ctrl : BitVec 64) (entries : List BucketEntry) :
    TableBucketsOwn ctrl entries ⊢
      |==> TableBucketsOwn ctrl (List.replicate entries.length BucketEntry.empty) := by
  unfold TableBucketsOwn
  rw [List.length_replicate]
  exact tableBucketsPrefixOwn_to_empty ctrl entries entries.length entries.length (Nat.le_refl _)

/-! ## 2. V5 Machine Proofs (`hb_clear_atom_ok` & `hb_clear_ok`) -/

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
  have hvenLoaded : ctx ⊢ AtomVeneersLoaded hbClearAtom pl :=
    Entails.trans (affine_elim ctx) <|
      atomVeneersLoaded_of_relocs fun r hr _ => by
        simp only [hbClearAtom, hashbrown_clearAtom, List.mem_singleton] at hr
        subst hr
        exact hven
  let oldBs := mirrorCtrlBytes entries.length (entries.map BucketEntry.ctrlByte)
  let callees : List (Arm64ExtCallee onExit ctx hbClear_ccTable .sysv) :=
    [ Arm64ExtCallee.ofAbiCallOk 0 1 3 1 (pl.symAddr "memset")
        (fun xs => match xs with
          | [dst, _, n] =>
              ⌜oldBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
              ptsTo dst .full oldBs
          | _ => ⌜False⌝)
        (fun xs rs => match xs, rs with
          | [dst, c, n], [ret] =>
              ptsTo dst .full (List.replicate n.toNat (c.truncate 8)) ∗
              ⌜ret = dst⌝
          | _, _ => ⌜False⌝)
        (by intro rb; dsimp only [aapcs64GprVals, MuslRust.memsetSpec]; exact Entails.rfl)
        (by intro rb rb'; dsimp only [aapcs64GprVals, MuslRust.memsetSpec]; exact Entails.rfl)
        (hmemset oldBs) ]
  refine AbiCallOk.elim_post_bupd ?_
  refine abiCallOk_of_midFn_ext (ccTable := hbClear_ccTable) 1 0 1 1 hbClear_l2
    callees
    (hNodup := by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
    (hSelfNotIn := by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
    (hbClear_hints.frameSize + 0)
    (hStack := by dsimp only [hbClear_hints, hbClearSpec]; omega)
    (fun xs => match xs with
      | [x0] => ⌜x0 = mapPtr⌝ ∗ U64MapOwn block mapPtr entries m
      | _ => ⌜False⌝)
    (fun _ _ =>
      |==> (∃ₛ entries' : List BucketEntry,
        ⌜entries'.length = entries.length ∧
          entries'.countP BucketEntry.isDeleted ≤ entries.countP BucketEntry.isDeleted⌝ ∗
        U64MapOwn block mapPtr entries' []))
    (by intro rb; dsimp only [aapcs64GprVals, hbClearSpec]; exact Entails.rfl)
    (by intro rb rb'; dsimp only [aapcs64GprVals, hbClearSpec]; exact Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      hbClear_lowerSoundWith onExit pl ctx envCtx 0 _
        hcode hvenLoaded
        (by
          intro d hd
          simp only [hbClear_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd
          simp [callees, Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, MuslRust.memsetSpec])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          simp only [hbClear_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd
          exact ⟨rfl, rfl, by
            simp [callees, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk]⟩)))
    (fun xs hLen => by
      match xs with
      | [x0] =>
        dsimp only
        refine Entails.trans (sepConj_elim_right ctx _) ?_
        refine pure_sepConj_elim_left fun hx0 => ?_
        subst x0
        dsimp only [U64MapOwn]
        refine sepExists_elim fun h => ?_
        refine pure_sepConj_elim_left fun ⟨hmap_ne, hmap_al, hmap_bnd, hinv, href⟩ => ?_
        dsimp only [rawMapHdrOwn]
        prog_inline; intro ab _
        prog_steps_block
        prog_branch
        · rename_i hzero
          prog_steps_block
          have hit0 : h.items.toNat = 0 := by
            have : h.items = 0#64 := eq_of_beq hzero
            simp [this]
          have hcnt0 : entries.countP BucketEntry.isFull = 0 := by
            rcases hinv with ⟨rfl, _, _⟩ | ⟨_, _, _, _, hcnt, _⟩
            · rfl
            · omega
          dsimp only [matchGprList]
          ipm enter as [hhdr, hback]
          ipm update intro
          ipm goal exists entries
          ipm goal split
          · exact ⟨rfl, Nat.le_refl _⟩
          · ipm goal exists h
            ipm goal split
            · exact ⟨hmap_ne, hmap_al, hmap_bnd, hinv, refinesAssocMap_nil_of_countP_zero hcnt0⟩
            · ipm frame!
        · rename_i hnz
          have hit_ne : h.items.toNat ≠ 0 := by
            intro h0
            have : h.items = 0#64 := BitVec.eq_of_toNat_eq h0
            simp [this] at hnz
          obtain ⟨k, hk2, hk30, hlen_pow2⟩ := allocated_of_items_ne_zero hinv hit_ne
          have hpow_lo : 4 ≤ 2 ^ k := by
            have := Nat.pow_le_pow_right (by omega : 0 < 2) hk2
            omega
          have hpow_hi : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega : 0 < 2) hk30
          have hne_empty : entries.isEmpty = false := by
            cases entries with
            | nil => simp at hlen_pow2; omega
            | cons _ _ => rfl
          dsimp only [TableBackingOwn]
          rw [hne_empty]
          simp only [Bool.false_eq_true, ↓reduceIte]
          ipm enter as [hhdr, [pure hback_pure, hblk, hbuckets, hctrl_bytes]]
          rcases hback_pure with
            ⟨hbmask, _hgl_bv, _hit_bv, halloc_ne, halloc_al, hctrl_nat, halloc_uva, halloc_u64⟩
          ipm exit
          prog_steps_block
          prog_branch_false
          prog_steps_block
          have hctrl_bnd : h.ctrl.toNat + (2 ^ k + 8) ≤ 2 ^ 64 := by
            unfold tableAllocBytes at halloc_u64
            rw [hlen_pow2] at hctrl_nat halloc_u64
            omega
          have hmir_len : oldBs.length = 2 ^ k + 8 := by
            dsimp only [oldBs]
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
          prog_ext_call! => r0
          prog_steps
          let entries' := List.replicate entries.length BucketEntry.empty
          let newGl := BitVec.ofNat 64 (fullCapacity (2 ^ k))
          let h' : RawMapHdr :=
            { ctrl := h.ctrl, bucketMask := h.bucketMask, growthLeft := newGl, items := 0#64 }
          have hnewGl_eq :
              (if h.bucketMask.ult 8#64 = true then h.bucketMask
               else (h.bucketMask + 1#64) >>> 3 <<< 3 - (h.bucketMask + 1#64) >>> 3) = newGl := by
            rw [hbmask, hlen_pow2]
            exact clear_growthLeft_bv_eq hk2 hk30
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
          have htag_ff : BitVec.truncate 8 255#64 = TAG_EMPTY := rfl
          have hctrl_eq :
              List.replicate (h.bucketMask + 9#64).toNat (BitVec.truncate 8 255#64) =
                mirrorCtrlBytes entries'.length (entries'.map BucketEntry.ctrlByte) := by
            rw [hx2_nat, htag_ff]; exact hmir_new
          rw [hnewGl_eq, hctrl_eq]
          dsimp only [matchGprList, ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
          ipm enter
          ipm update hbuckets' by tableBucketsOwn_to_empty h.ctrl entries
          ipm update intro
          ipm goal exists entries'
          ipm goal split
          · refine ⟨hent_len, ?_⟩
            dsimp only [entries']
            simp [List.countP_replicate, BucketEntry.isDeleted]
          · ipm goal exists h'
            dsimp only [U64MapOwn, rawMapHdrOwn, TableBackingOwn, ptsToU64]
            rw [hent_nonempty]
            simp only [Bool.false_eq_true, ↓reduceIte]
            ipm goal split
            · exact ⟨hmap_ne, hmap_al, hmap_bnd, hinv_new, refinesAssocMap_replicate_empty entries.length⟩
            · ipm goal split left [H1111, H11113, H1, H]
              · dsimp only [h']; ipm frame!
              · ipm goal split
                · dsimp only [h']
                  rw [hent_len]
                  exact ⟨hbmask, by rw [hnewGl_nat], rfl, halloc_ne, halloc_al,
                    hctrl_nat, halloc_uva, halloc_u64⟩
                · dsimp only [h']
                  rw [hent_len]
                  ipm frame!)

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

end CaseStudies.Hashbrown.Proofs.V2

end
