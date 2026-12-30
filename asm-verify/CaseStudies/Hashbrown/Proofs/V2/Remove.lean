/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.MapSpecs
import CaseStudies.Hashbrown.Proofs.Pure.ControlGroup
import CaseStudies.Hashbrown.Proofs.Pure.SwissTable
import CaseStudies.Hashbrown.Generated.RemoveDecomp
import ProofLib.Arm64.V5

/-!
# Machine Verification of `hashbrown_remove` (`CaseStudies.Hashbrown.Proofs.V2.Remove`)

Verifies `hashbrown_remove(&mut map, k)` against `hbRemoveSpec` via **ProofLib V5** Tier 0
(`MidProg` + `Arm64RawStep` 8-byte NEON steppers + Tier-0 `ProofLib.Arm64.IPM` bridge) over
`RemoveDecomp.hbRemove_l2` / `hbRemove_lowerSoundWith`:
- Unallocated empty path (`entries = []`, `bucketMask = 0`): probes the static 8-byte `0xff`
  empty control group once, misses all `h2Tag` lanes, sees `TAG_EMPTY` via `cmeq.8b + umaxv.8b`,
  and returns `x0 = 0` without modifying memory.
- Allocated triangular 8-byte NEON probe loop (`hb_remove_outer_loop`, `hb_remove_inner_loop`,
  `hb_remove_blk6`, `hb_remove_blk10`) proved directly on `RemoveDecomp.hbRemove_l2` and lifted to
  `AbiCallOk` via `abiCallOk_of_midFn_ext`:
  - On miss (`TAG_EMPTY` reached): returns `x0 = 0` with `entries' = entries` and
    `cliMapErase k m = m`.
  - On match (`entries[idx]? = some (.full k v)`): inspects the 8-byte control groups after `idx`
    and before `idx` (`tz + lz ≤ 7` → `TAG_EMPTY` + `growthLeft + 1`; `tz + lz ≥ 8` →
    `TAG_DELETED` + `+1` tombstone), writes primary and mirror control bytes, decrements `items`,
    reads `v` into `x1`, disposes the bucket slot to `ptsToUninit` via `|==>`, and returns `x0 = 1`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.Proofs.V2

open CaseStudies.Hashbrown
open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.IPM AtomSep.ABI.V2
open CaseStudies.Hashbrown.Pure CaseStudies.Hashbrown.Generated
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5

/-! ## 1. Pure Probe, BitVec, NEON, & SwissTable Helpers -/

private theorem assocLookup_eq_cliMapLookup (k : BitVec 64) :
    ∀ m : CliMap, assocLookup k m = cliMapLookup k m
  | [] => rfl
  | (_k', _v') :: rest => by
    unfold assocLookup cliMapLookup
    split
    · rfl
    · exact assocLookup_eq_cliMapLookup k rest

private theorem assocErase_eq_cliMapErase (k : BitVec 64) :
    ∀ m : CliMap, assocErase k m = cliMapErase k m
  | [] => rfl
  | (_k', _v') :: rest => by
    unfold assocErase cliMapErase
    split
    · exact assocErase_eq_cliMapErase k rest
    · rw [assocErase_eq_cliMapErase k rest]

private theorem cliMap_nil_of_entries_nil {m : CliMap}
    (href : RefinesAssocMap [] m) : m = [] := by
  have hlen : m.length = 0 := href.2.1.symm
  cases m with
  | nil => rfl
  | cons _ _ => simp at hlen

private theorem cliMapLookup_none_of_probe_empty
    {entries : List BucketEntry} {k growthLeft items step emptyLane : Nat}
    {m : CliMap} (key : BitVec 64)
    (hlen : entries.length = 2 ^ k)
    (hinv : SwissTableInv entries growthLeft items)
    (href : RefinesAssocMap entries m)
    (hempty_lt : emptyLane < 8)
    (hempty : groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) step) emptyLane = TAG_EMPTY)
    (hno_empty : ∀ s l : Nat, s < step → l < 8 →
      groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY)
    (hno_match : ∀ s l : Nat, s ≤ step → l < 8 →
      groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) s) l = h2Tag key →
      ∀ val : BitVec 64,
        entries[(probeGroupPos (fxHash key) (2 ^ k) s + l) % (2 ^ k)]? ≠ some (.full key val)) :
    cliMapLookup key m = none := by
  rw [← assocLookup_eq_cliMapLookup]
  cases hlook : assocLookup key m with
  | none => rfl
  | some val =>
    exfalso
    obtain ⟨idx, hget⟩ := (href.2.2 key val).mp hlook
    rcases hinv with ⟨rfl, _, _⟩ | ⟨_, _, _, _, _, _, _, hprobe⟩
    · simp at hget
    · obtain ⟨s, l, _, hl_lt, hnot_pad, hmod, hprev_ne⟩ := hprobe idx key val hget
      rw [hlen] at hnot_pad hmod hprev_ne
      by_cases hgt : step < s
      · exact hprev_ne step emptyLane hgt hempty_lt hempty
      · have hgl_eq : groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) s) l = h2Tag key := by
          unfold groupLaneByte; rw [hlen]; simp only [hnot_pad, ↓reduceIte, hmod, hget]; rfl
        exact hno_match s l (by omega) hl_lt hgl_eq val (hmod ▸ hget)

private theorem bvClz_go_eq_clz64_loop (bv : BitVec 64) :
    ∀ k : Nat, bvClz.go bv k = Pure.clz64.loop bv k
  | 0 => rfl
  | k' + 1 => by
    unfold bvClz.go Pure.clz64.loop
    split
    · rfl
    · exact bvClz_go_eq_clz64_loop bv k'

private theorem bvClz_eq_clz64 (bv : BitVec 64) : bvClz bv = Pure.clz64 bv :=
  bvClz_go_eq_clz64_loop bv 64

private theorem bvRbit_go_getLsbD (bv : BitVec 64) :
    ∀ (k : Nat) (acc : BitVec 64) (i : Nat), k ≤ 64 → i < 64 →
      (bvRbit.go bv k acc).getLsbD i =
        (acc.getLsbD i || (decide (64 - k ≤ i) && bv.getLsbD (63 - i)))
  | 0, acc, i, _, hi => by
    unfold bvRbit.go
    simp [show ¬(64 ≤ i) by omega]
  | k + 1, acc, i, hk, hi => by
    unfold bvRbit.go
    rw [bvRbit_go_getLsbD bv k _ i (by omega) hi]
    by_cases hbit : bv.getLsbD k = true
    · simp only [hbit, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true,
        Bool.true_and]
      by_cases heq : i = 63 - k
      · subst heq
        have hk_eq : 63 - (63 - k) = k := by omega
        have hnotlt : ¬(63 - k < 63 - k) := Nat.lt_irrefl _
        have hsub : (63 - k) - (63 - k) = 0 := Nat.sub_self _
        simp [hnotlt, hsub, hk_eq, hbit]
      · have hne_low : ((!decide (i < 64 - 1 - k)) && (BitVec.ofNat 64 1).getLsbD (i - (64 - 1 - k))) = false := by
          by_cases hlt : i < 64 - 1 - k
          · simp [hlt]
          · have hnz : i - (64 - 1 - k) ≠ 0 := by omega
            have hlt64 : i - (64 - 1 - k) < 64 := by omega
            have hbit1 : (BitVec.ofNat 64 1).getLsbD (i - (64 - 1 - k)) = false := by
              rw [BitVec.getLsbD_ofNat]
              simp only [hlt64, decide_true, Bool.true_and]
              exact Bool.eq_false_iff.mpr fun h => hnz (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h)
            simp [hlt, hbit1]
        rw [hne_low, Bool.or_false]
        have hiff : (64 - k ≤ i) ↔ (64 - (k + 1) ≤ i) := by omega
        simp [hiff]
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
      by_cases heq : i = 63 - k
      · subst heq
        have hk_eq : 63 - (63 - k) = k := by omega
        have hnotge : ¬(64 - k ≤ 63 - k) := by omega
        have hbitf : bv.getLsbD k = false := Bool.eq_false_iff.mpr hbit
        simp [hnotge, hk_eq, hbitf]
      · have hiff : (64 - k ≤ i) ↔ (64 - (k + 1) ≤ i) := by omega
        simp [hiff]

private theorem bvRbit_eq_rbit64 (bv : BitVec 64) : bvRbit bv = Pure.rbit64 bv := by
  have hrev : Pure.rbit64 bv = bv.reverse := AtomSep.BV.reverseBits_eq_reverse bv
  rw [hrev]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold bvRbit
  rw [bvRbit_go_getLsbD bv 64 (BitVec.ofNat 64 0) i (Nat.le_refl _) hi,
      BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]
  simp [hi]

private theorem umaxv8b_foldl_expandByteMask (m8 : BitVec 8) :
    (List.range 8).foldl (fun cur i =>
      let lane := (((Pure.expandByteMask m8).zeroExtend 128) >>> (i * 8)) &&& 0xff#128
      if BitVec.ult cur lane then lane else cur) 0#128 =
    if m8 == 0#8 then 0#128 else 0xff#128 := by
  have aux : ∀ x : BitVec 8,
      (List.range 8).foldl (fun cur i =>
        let lane := (((Pure.expandByteMask x).zeroExtend 128) >>> (i * 8)) &&& 0xff#128
        if BitVec.ult cur lane then lane else cur) 0#128 =
      if x == 0#8 then 0#128 else 0xff#128 := by decide
  exact aux m8

private theorem dupGpr8b_fxState_eq (key : BitVec 64) :
    mapSimdLanes false 8 0#128 (fun _ => (fxState key >>> 57).zeroExtend 128 &&& 0xff#128) =
      pureMapSimdLanes false 8 0#128 (fun _ => (h2Tag key).zeroExtend 128) := by
  have h : (fxState key >>> 57).zeroExtend 128 &&& 0xff#128 = (h2Tag key).zeroExtend 128 := by
    rw [fxState_ushiftRight_57_eq_zeroExtend]
    have aux : ∀ b : BitVec 8, (b.zeroExtend 64).zeroExtend 128 &&& 0xff#128 = b.zeroExtend 128 := by
      decide
    exact aux (h2Tag key)
  change pureMapSimdLanes false 8 0#128 (fun _ => (fxState key >>> 57).zeroExtend 128 &&& 0xff#128) = _
  rw [h]

private theorem cmeq8b_dup_h2Tag (w : BitVec 64) (key : BitVec 64) :
    zipSimdLanes false 8 (w.zeroExtend 128)
      (pureMapSimdLanes false 8 0#128 (fun _ => (h2Tag key).zeroExtend 128))
      (fun a b => if a == b then 0xff#128 else 0#128) =
    (Pure.expandByteMask (Pure.packMask8 (fun i => Pure.byteLane64 w i == h2Tag key))).zeroExtend 128 :=
  cmeq_dup8b_eq_expandByteMask w (h2Tag key)

private theorem cmeq8b_allOnes (w : BitVec 64) :
    zipSimdLanes false 8 (w.zeroExtend 128) 0xffffffffffffffffffffffffffffffff#128
      (fun a b => if a == b then 0xff#128 else 0#128) =
    (Pure.expandByteMask (Pure.packMask8 (fun i => Pure.byteLane64 w i == TAG_EMPTY))).zeroExtend 128 :=
  cmeq_allOnes8b_eq_expandByteMask w 0xffffffffffffffffffffffffffffffff#128 rfl

private theorem packMask8_congr {p q : Nat → Bool} (h : ∀ i < 8, p i = q i) :
    Pure.packMask8 p = Pure.packMask8 q := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [Pure.packMask8_getLsbD p hi, Pure.packMask8_getLsbD q hi, h i hi]

private theorem and_two_pow_sub_one_eq (x : BitVec 64) {k : Nat} (hk : k ≤ 30) :
    x &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (x.toNat % 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [and_bucketMask_toNat x (by omega), BitVec.toNat_ofNat]
  have hpow : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk
  have hlt : x.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  omega

private theorem bv64_sub_add (a b c : BitVec 64) : a - (b + c) = a - b - c := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      BitVec.neg_add, BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem inner_slot_addr_eq (ctrl : BitVec 64) {idx : Nat} (hidx : idx < 2 ^ 30) :
    (ctrl - ((BitVec.ofNat 64 idx) <<< 4)) + 0xfffffffffffffff0#64 = bucketSlotAddr ctrl idx := by
  have _ := hidx
  unfold bucketSlotAddr
  have h16 : ((BitVec.ofNat 64 idx) <<< 4) + 16#64 = BitVec.ofNat 64 (16 * (idx + 1)) := by
    apply BitVec.eq_of_toNat_eq
    have c16 : (16#64 : BitVec 64).toNat = 16 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, c16, Nat.shiftLeft_eq]
    omega
  rw [show (0xfffffffffffffff0#64 : BitVec 64) = -16#64 from rfl,
      ← BitVec.sub_eq_add_neg, ← bv64_sub_add, h16]

private theorem inner_val_addr_eq (ctrl : BitVec 64) {idx : Nat} (hidx : idx < 2 ^ 30) :
    (ctrl - ((BitVec.ofNat 64 idx) <<< 4)) + 0xfffffffffffffff8#64 =
      bucketSlotAddr ctrl idx + 8#64 := by
  rw [← inner_slot_addr_eq ctrl hidx, BitVec.add_assoc]
  rfl

private theorem ptsTo_slice_u64 (off : Nat) {base : BitVec 64} {bs : List (BitVec 8)}
    (hbnd : off + 8 ≤ bs.length) :
    ptsTo base .full bs ⊢
      ptsTo (base + BitVec.ofNat 64 off) .full (leBytes64 (leWord64 bs off)) ∗
      (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes64 (leWord64 bs off)) -∗
       ptsTo base .full bs) := by
  have heq : (bs.drop off).take 8 = leBytes64 (leWord64 bs off) :=
    (AtomSep.Pure.leBytes64_word64OfBytesLE hbnd).symm
  rw [← heq]
  exact ptsTo_slice_ro off 8 hbnd

private theorem full_of_groupLaneByte_eq_h2Tag {entries : List BucketEntry} {k pos lane : Nat}
    {key : BitVec 64}
    (hlen : entries.length = 2 ^ k)
    (hgl : groupLaneByte entries pos lane = h2Tag key) :
    ∃ k' v' : BitVec 64,
      entries[(pos + lane) % (2 ^ k)]? = some (.full k' v') ∧ h2Tag k' = h2Tag key := by
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hidx_lt : (pos + lane) % (2 ^ k) < entries.length := by rw [hlen]; exact Nat.mod_lt _ hpow_pos
  have hnot_pad : ¬(entries.length = 4 ∧ 4 ≤ pos + lane ∧ pos + lane < 8) := by
    intro hpad
    have : groupLaneByte entries pos lane = TAG_EMPTY := by
      unfold groupLaneByte; simp [hpad]
    exact h2Tag_ne_tagEmpty key (hgl.symm.trans this)
  obtain ⟨e, he⟩ : ∃ e, entries[(pos + lane) % (2 ^ k)]? = some e :=
    ⟨entries[(pos + lane) % (2 ^ k)]'hidx_lt, List.getElem?_eq_getElem hidx_lt⟩
  have hcb : e.ctrlByte = h2Tag key := by
    rw [hlen] at hnot_pad
    unfold groupLaneByte at hgl
    simp only [hlen, hnot_pad, ↓reduceIte, he] at hgl
    exact hgl
  obtain ⟨k', v', rfl, hh2⟩ := isFull_of_ctrlByte_eq_h2Tag hcb
  exact ⟨k', v', he, hh2⟩

private theorem pow2_shape {k : Nat} (hk2 : 2 ≤ k) : 2 ^ k = 4 ∨ 8 ≤ 2 ^ k := by
  by_cases h2 : k = 2
  · exact Or.inl (by subst h2; rfl)
  · exact Or.inr (by have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) (show 3 ≤ k by omega); omega)

private theorem fullCapacity_lt_pow2 {k : Nat} (hk2 : 2 ≤ k) :
    fullCapacity (2 ^ k) < 2 ^ k := by
  have hlo : 4 ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hk2; omega
  unfold fullCapacity
  split
  · omega
  · split
    · omega
    · have hk4 : 4 ≤ k := by
        match k with | 0 | 1 | 2 | 3 => omega | _ + 4 => omega
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
      rw [Nat.pow_add]
      have hm_pos : 0 < 2 ^ m := Nat.two_pow_pos m
      change (2 ^ m * 8) / 8 * 7 < 2 ^ m * 8
      rw [Nat.mul_div_cancel _ (by omega)]
      omega

private theorem probeGroupPos_step_succ (hash : BitVec 64) {k step : Nat}
    (hk : k ≤ 30) (hstep : step < 2 ^ k) :
    (BitVec.ofNat 64 (probeGroupPos hash (2 ^ k) step) + BitVec.ofNat 64 ((step + 1) * 8)) &&&
      BitVec.ofNat 64 (2 ^ k - 1) =
    BitVec.ofNat 64 (probeGroupPos hash (2 ^ k) (step + 1)) := by
  have hpow : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk
  have hlt : probeGroupPos hash (2 ^ k) (step + 1) < 2 ^ k := by
    unfold probeGroupPos; exact Nat.mod_lt _ (Nat.two_pow_pos k)
  rw [Nat.mul_comm (step + 1) 8]
  apply BitVec.eq_of_toNat_eq
  rw [probeGroupPos_succ_bv hash hk hstep, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-! ## 2. Ownership Opening/Closing & Bucket Focusing -/

private abbrev noKeyInGroup (entries : List BucketEntry) (k pos : Nat) (key : BitVec 64) : Prop :=
  ∀ l < 8, groupLaneByte entries pos l = h2Tag key →
    ∀ val, entries[(pos + l) % (2 ^ k)]? ≠ some (.full key val)

private abbrev ctrlBytesOf (k : Nat) (entries : List BucketEntry) : List (BitVec 8) :=
  mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte)

private theorem u64MapOwn_open (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (entries : List BucketEntry) (m : CliMap) :
    U64MapOwn block mapPtr entries m ⊢
      ∃ₛ h : RawMapHdr,
        ⌜mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
          SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧ RefinesAssocMap entries m⌝ ∗
        ptsTo mapPtr .full (leBytes64 h.ctrl) ∗
        ptsTo (mapPtr + 8#64) .full (leBytes64 h.bucketMask) ∗
        ptsTo (mapPtr + 16#64) .full (leBytes64 h.growthLeft) ∗
        ptsTo (mapPtr + 24#64) .full (leBytes64 h.items) ∗
        TableBackingOwn block h entries := by
  unfold U64MapOwn rawMapHdrOwn ptsToU64
  ipm enter
  ipm have exists h, [pure hp, [hc, hb, hg, hi], hBack] from hyp H
  ipm goal exists h
  ipm goal split left []
  · ipm goal pure; exact hp
  · ipm frame

private theorem u64MapOwn_close (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (entries : List BucketEntry) (m : CliMap) (h : RawMapHdr)
    (hp : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
      SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧ RefinesAssocMap entries m) :
    (ptsTo mapPtr .full (leBytes64 h.ctrl) ∗
     ptsTo (mapPtr + 8#64) .full (leBytes64 h.bucketMask) ∗
     ptsTo (mapPtr + 16#64) .full (leBytes64 h.growthLeft) ∗
     ptsTo (mapPtr + 24#64) .full (leBytes64 h.items) ∗
     TableBackingOwn block h entries) ⊢
      U64MapOwn block mapPtr entries m := by
  unfold U64MapOwn rawMapHdrOwn ptsToU64
  ipm enter
  ipm goal exists h
  ipm goal split left []
  · ipm goal pure; exact hp
  · ipm frame

private theorem tableBackingOwn_open_alloc (block : BitVec 64 → Nat → SepProp) (h : RawMapHdr)
    (entries : List BucketEntry) {k : Nat} (hlen : entries.length = 2 ^ k) :
    TableBackingOwn block h entries ⊢
      ⌜h.bucketMask = BitVec.ofNat 64 (2 ^ k - 1) ∧
        h.growthLeft = BitVec.ofNat 64 h.growthLeft.toNat ∧
        h.items = BitVec.ofNat 64 h.items.toNat ∧
        h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k) ≠ 0#64 ∧
        (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat % 16 = 0 ∧
        h.ctrl.toNat = (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat + 16 * 2 ^ k ∧
        (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat + tableAllocBytes (2 ^ k) ≤ USER_VA_LIMIT ∧
        (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat + tableAllocBytes (2 ^ k) ≤ 2 ^ 64⌝ ∗
      block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)) (tableAllocBytes (2 ^ k)) ∗
      TableBucketsOwn h.ctrl entries ∗
      ptsTo h.ctrl .full (ctrlBytesOf k entries) := by
  have hne : entries.isEmpty = false := by
    cases entries with
    | nil => have := Nat.two_pow_pos k; simp at hlen; omega
    | cons _ _ => rfl
  unfold TableBackingOwn
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hlen]
  ipm enter
  ipm have pure hbp from hyp H
  ipm goal split left []
  · ipm goal pure; exact hbp
  · ipm frame

private theorem tableBackingOwn_close_alloc (block : BitVec 64 → Nat → SepProp) (h : RawMapHdr)
    (entries : List BucketEntry) {k : Nat} (hlen : entries.length = 2 ^ k)
    (hbp : h.bucketMask = BitVec.ofNat 64 (2 ^ k - 1) ∧
      h.growthLeft = BitVec.ofNat 64 h.growthLeft.toNat ∧
      h.items = BitVec.ofNat 64 h.items.toNat ∧
      h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k) ≠ 0#64 ∧
      (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat % 16 = 0 ∧
      h.ctrl.toNat = (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat + 16 * 2 ^ k ∧
      (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat + tableAllocBytes (2 ^ k) ≤ USER_VA_LIMIT ∧
      (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat + tableAllocBytes (2 ^ k) ≤ 2 ^ 64) :
    (block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)) (tableAllocBytes (2 ^ k)) ∗
     TableBucketsOwn h.ctrl entries ∗
     ptsTo h.ctrl .full (ctrlBytesOf k entries)) ⊢
      TableBackingOwn block h entries := by
  have hne : entries.isEmpty = false := by
    cases entries with
    | nil => have := Nat.two_pow_pos k; simp at hlen; omega
    | cons _ _ => rfl
  unfold TableBackingOwn
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hlen]
  ipm enter
  ipm goal split left []
  · ipm goal pure; exact hbp
  · ipm frame

private theorem tableBucketsPrefixOwn_focus_kv (ctrl : BitVec 64) (entries : List BucketEntry)
    {idx : Nat} {k' v' : BitVec 64} (hget : entries[idx]? = some (.full k' v')) :
    ∀ n, idx < n →
      TableBucketsPrefixOwn ctrl entries n ⊢
        ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 k') ∗
        ptsTo (bucketSlotAddr ctrl idx + 8#64) .full (leBytes64 v') ∗
        (ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 k') -∗
         ptsTo (bucketSlotAddr ctrl idx + 8#64) .full (leBytes64 v') -∗
         TableBucketsPrefixOwn ctrl entries n)
  | 0, h => by omega
  | n + 1, h => by
    unfold TableBucketsPrefixOwn
    by_cases heq : n = idx
    · subst heq
      simp only [hget, Option.getD_some, BucketSlotOwn]
      have hsplit : ptsTo (bucketSlotAddr ctrl n) .full (leBytes64 k' ++ leBytes64 v') =
          (ptsTo (bucketSlotAddr ctrl n) .full (leBytes64 k') ∗
           ptsTo (bucketSlotAddr ctrl n + 8#64) .full (leBytes64 v')) := by
        rw [ptsTo_append (by simp [leBytes64])]
        rfl
      rw [hsplit]
      ipm enter
      ipm frame
      ipm intro hK, hV
      ipm frame
    · ipm enter
      ipm have [hK, hV, hBack] by tableBucketsPrefixOwn_focus_kv ctrl entries hget n (by omega)
      ipm frame
      ipm intro hK, hV
      ipm have hPre from hyp hBack with [hyp hK, hyp hV]
      ipm frame

private theorem tableBucketsOwn_focus_kv (ctrl : BitVec 64) (entries : List BucketEntry)
    {idx : Nat} {k' v' : BitVec 64} (hget : entries[idx]? = some (.full k' v'))
    (hidx : idx < entries.length) :
    TableBucketsOwn ctrl entries ⊢
      ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 k') ∗
      ptsTo (bucketSlotAddr ctrl idx + 8#64) .full (leBytes64 v') ∗
      (ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 k') -∗
       ptsTo (bucketSlotAddr ctrl idx + 8#64) .full (leBytes64 v') -∗
       TableBucketsOwn ctrl entries) :=
  tableBucketsPrefixOwn_focus_kv ctrl entries hget entries.length hidx

private theorem tableBucketsPrefixOwn_dispose_slot (ctrl : BitVec 64)
    (entries : List BucketEntry) {idx : Nat} (hidx : idx < entries.length)
    {e' : BucketEntry} (he' : e' = .empty ∨ e' = .deleted) :
    ∀ n : Nat,
      TableBucketsPrefixOwn ctrl entries n ⊢
        |==> TableBucketsPrefixOwn ctrl (entries.set idx e') n
  | 0 => bupd_intro emp
  | n + 1 => by
      unfold TableBucketsPrefixOwn
      have ih := tableBucketsPrefixOwn_dispose_slot ctrl entries hidx he' n
      by_cases h : n = idx
      · subst h
        rw [List.getElem?_set_self hidx]
        have hslot : BucketSlotOwn (bucketSlotAddr ctrl n) (entries[n]?.getD .empty) ⊢
            |==> BucketSlotOwn (bucketSlotAddr ctrl n) e' := by
          rcases he' with rfl | rfl <;> exact bucketSlotOwn_to_uninit _ _
        exact Entails.trans (sepConj_mono ih hslot) (bupd_sepConj _ _)
      · rw [List.getElem?_set_ne (Ne.symm h)]
        exact Entails.trans (sepConj_mono ih (bupd_intro _)) (bupd_sepConj _ _)

private theorem tableBucketsOwn_dispose_slot (ctrl : BitVec 64)
    (entries : List BucketEntry) {idx : Nat} (hidx : idx < entries.length)
    {e' : BucketEntry} (he' : e' = .empty ∨ e' = .deleted) :
    TableBucketsOwn ctrl entries ⊢ |==> TableBucketsOwn ctrl (entries.set idx e') := by
  unfold TableBucketsOwn; rw [List.length_set]
  exact tableBucketsPrefixOwn_dispose_slot ctrl entries hidx he' entries.length

/-! ## 3. V5 `MidProg` Commit Path (Block 6 → 7/9 → 10) -/

private abbrev hbWpBlk (prog : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (blk : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased prog ext cfg onExit) .erased ext cfg
    RemoveDecomp.hbRemove_l2 ab post tailPost onExit blk args

private instance instElimBupdWpOpsStoreArm64 (prog : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (w : MemW) (addrVar valVar : VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp) :
    ElimBupd
      (wpOps (progArch arm64V4Arch .erased prog ext cfg onExit) .erased ext cfg ab onExit
        (.store w addrVar valVar :: rest) env k) :=
  instElimBupdWpOpsStore (progArch arm64V4Arch .erased prog ext cfg onExit)
    ext cfg ab onExit w addrVar valVar rest env k

/-- Commit writeback block (`Blk 10`): writes primary & mirror control bytes, reads value `v`,
    decrements `items`, disposes the bucket slot to `ptsToUninit` via `|==>`, and returns `(1, v)`. -/
private theorem hb_remove_blk10 {prog : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {Frame : SepProp}
    (ctrl mapPtr key v itemsBv tag64 : BitVec 64)
    (k idx : Nat) (entries : List BucketEntry) (e' : BucketEntry)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hlen : entries.length = 2 ^ k) (hidx : idx < 2 ^ k)
    (he' : e' = .empty ∨ e' = .deleted)
    (htag8 : tag64.truncate 8 = e'.ctrlByte)
    (hret :
      (ptsTo (mapPtr + 24#64) .full (leBytes64 (itemsBv - 1#64)) ∗
       TableBucketsOwn ctrl (entries.set idx e') ∗
       ptsTo ctrl .full (ctrlBytesOf k (entries.set idx e')) ∗ Frame) ⊢
        post [.int .w64 1#64, .int .w64 v]) :
    (ptsTo (mapPtr + 24#64) .full (leBytes64 itemsBv) ∗
     ptsTo ctrl .full (ctrlBytesOf k entries) ∗
     ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 key) ∗
     ptsTo (bucketSlotAddr ctrl idx + 8#64) .full (leBytes64 v) ∗
     (ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 key) -∗
      ptsTo (bucketSlotAddr ctrl idx + 8#64) .full (leBytes64 v) -∗
      TableBucketsOwn ctrl entries) ∗ Frame) ⊢
      hbWpBlk prog ext cfg ab post tailPost onExit 10
        [.int .w64 mapPtr, .int .w64 ctrl,
         .int .w64 (ctrl + BitVec.ofNat 64 (groupBeforeOffset (2 ^ k) idx)),
         .int .w64 (ctrl - (BitVec.ofNat 64 idx <<< 4)),
         .int .w64 tag64, .int .w64 (BitVec.ofNat 64 idx)] := by
  have hpow : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have hclen : (ctrlBytesOf k entries).length = 2 ^ k + 8 :=
    mirrorCtrlBytes_length (by rw [List.length_map, hlen]) (pow2_shape hk2)
  have hmir_lt : mirrorWriteOffset (2 ^ k) idx < ((ctrlBytesOf k entries).set idx e'.ctrlByte).length := by
    rw [List.length_set, hclen]; exact mirrorWriteOffset_lt hk30
  have hmir_addr :
      (ctrl + BitVec.ofNat 64 (groupBeforeOffset (2 ^ k) idx)) + 8#64 =
        ctrl + BitVec.ofNat 64 (mirrorWriteOffset (2 ^ k) idx) := by
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    have hgb : groupBeforeOffset (2 ^ k) idx < 2 ^ k := groupBeforeOffset_lt hk30
    have c8 : (8#64 : BitVec 64).toNat = 8 := rfl
    simp only [mirrorWriteOffset, BitVec.toNat_add, BitVec.toNat_ofNat, c8]
    omega
  have hval_addr : (ctrl - (BitVec.ofNat 64 idx <<< 4)) + 0xfffffffffffffff8#64 =
      bucketSlotAddr ctrl idx + 8#64 :=
    inner_val_addr_eq ctrl (by omega)
  have hitems_enc : Val.encodeLE MemW.w64 (Val.int W.w64 (itemsBv - 1#64)) = leBytes64 (itemsBv - 1#64) := rfl
  have hctrl_after :
      ((ctrlBytesOf k entries).set idx e'.ctrlByte).set (mirrorWriteOffset (2 ^ k) idx) e'.ctrlByte =
        ctrlBytesOf k (entries.set idx e') := by
    dsimp only [ctrlBytesOf]
    rw [setCtrl_mirrorCtrlBytes e'.ctrlByte hk2 hk30 (by simp [hlen]) hidx, List.map_set]
  ipm enter as [hItems, hCtrl, hK, hV, hBktBack, hFrame]
  ipm have [hB1, hCtrlBack1] consuming hCtrl by ptsTo_byte idx (by rw [hclen]; omega)
  v5_ipm_do prog_steps_block
  rw [htag8]
  ipm have hCtrl from hyp hCtrlBack1 with [val e'.ctrlByte, hyp H]
  rw [hmir_addr]
  ipm have [hB2, hCtrlBack2] consuming hCtrl by ptsTo_byte (mirrorWriteOffset (2 ^ k) idx) hmir_lt
  v5_ipm_do prog_store
  ipm have hCtrl from hyp hCtrlBack2 with [val e'.ctrlByte, hyp H]
  rw [hctrl_after]
  v5_ipm_do prog_pure_n 4
  rw [hval_addr]
  v5_ipm_do prog_load
  v5_ipm_do prog_pure_n 2
  ipm have hBkt from hyp hBktBack with [hyp hK, hyp hV]
  ipm update hBkt' consuming hBkt by
    tableBucketsOwn_dispose_slot ctrl entries (by rw [hlen]; exact hidx) he'
  v5_ipm_do prog_steps_block
  rw [hitems_enc]
  ipm goal apply by hret
  ipm frame

/-- Commit path (`Blk 6 → (Blk 9 | Blk 7) → Blk 10`) once key match at `idx` is confirmed. -/
private theorem hb_remove_blk6 {prog : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {Frame : SepProp}
    (ctrl mapPtr key v glBv itemsBv : BitVec 64)
    (k idx : Nat) (entries : List BucketEntry)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hlen : entries.length = 2 ^ k) (hidx : idx < 2 ^ k)
    (hcommit : ∀ (e' : BucketEntry) (gl' : BitVec 64),
      ((e' = .empty ∧ gl' = glBv + 1#64 ∧
          lowestSetBit8 (removeEmptyMaskAfter entries idx) +
            clz8 (removeEmptyMaskBefore entries idx) ≤ 7) ∨
        (e' = .deleted ∧ gl' = glBv)) →
      (ptsTo (mapPtr + 16#64) .full (leBytes64 gl') ∗
       ptsTo (mapPtr + 24#64) .full (leBytes64 (itemsBv - 1#64)) ∗
       TableBucketsOwn ctrl (entries.set idx e') ∗
       ptsTo ctrl .full (ctrlBytesOf k (entries.set idx e')) ∗ Frame) ⊢
        post [.int .w64 1#64, .int .w64 v]) :
    (ptsTo (mapPtr + 16#64) .full (leBytes64 glBv) ∗
     ptsTo (mapPtr + 24#64) .full (leBytes64 itemsBv) ∗
     ptsTo ctrl .full (ctrlBytesOf k entries) ∗
     ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 key) ∗
     ptsTo (bucketSlotAddr ctrl idx + 8#64) .full (leBytes64 v) ∗
     (ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 key) -∗
      ptsTo (bucketSlotAddr ctrl idx + 8#64) .full (leBytes64 v) -∗
      TableBucketsOwn ctrl entries) ∗ Frame) ⊢
      hbWpBlk prog ext cfg ab post tailPost onExit 6
        [.int .w64 mapPtr, .int .w64 ctrl, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)),
         .int .w64 (ctrl - (BitVec.ofNat 64 idx <<< 4)), .int .w64 (BitVec.ofNat 64 idx)] := by
  have hpow : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have hb_cases : entries.length = 4 ∨ 8 ≤ entries.length := by rw [hlen]; exact pow2_shape hk2
  have hclen : (ctrlBytesOf k entries).length = 2 ^ k + 8 :=
    mirrorCtrlBytes_length (by rw [List.length_map, hlen]) (pow2_shape hk2)
  let gbOff := groupBeforeOffset (2 ^ k) idx
  have hgb_lt : gbOff < 2 ^ k := groupBeforeOffset_lt hk30
  have hgb_bv : (BitVec.ofNat 64 idx - 8#64) &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 gbOff := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl
  have hlane_eq : ∀ p < 2 ^ k, ∀ l < 8,
      Pure.byteLane64 (leWord64 (ctrlBytesOf k entries) p) l = groupLaneByte entries p l := by
    intro p hp l hl
    have h := byteLane64_leWord64_mirrorCtrlBytes hb_cases (by rw [hlen]; exact hp) hl
    rwa [hlen] at h
  have hmask : ∀ p < 2 ^ k,
      Pure.packMask8 (fun i => Pure.byteLane64 (leWord64 (ctrlBytesOf k entries) p) i == TAG_EMPTY) =
        Pure.packMask8 (fun i => groupLaneByte entries p i == TAG_EMPTY) := fun p hp =>
    packMask8_congr fun i hi => by rw [hlane_eq p hp i hi]
  let tz := lowestSetBit8 (removeEmptyMaskAfter entries idx)
  let lz := clz8 (removeEmptyMaskBefore entries idx)
  have htz_le : tz ≤ 8 := lowestSetBit8_le_eight _
  have hlz_le : lz ≤ 8 := clz8_le_eight _
  have htz_eq :
      BitVec.ofNat 64 (bvClz (bvRbit
        (BitVec.truncate 64 (zipSimdLanes false 8 ((leWord64 (ctrlBytesOf k entries) idx).zeroExtend 128)
          0xffffffffffffffffffffffffffffffff#128 (fun a b => if a == b then 0xff#128 else 0#128))))) >>> 3 =
        BitVec.ofNat 64 tz := by
    rw [cmeq8b_allOnes, hmask idx hidx, Pure.truncate64_zeroExtend128, bvRbit_eq_rbit64, bvClz_eq_clz64]
    exact clz64_rbit64_expandByteMask_shr3 _
  have hlz_eq :
      BitVec.ofNat 64 (bvClz
        (BitVec.truncate 64 (zipSimdLanes false 8 ((leWord64 (ctrlBytesOf k entries) gbOff).zeroExtend 128)
          0xffffffffffffffffffffffffffffffff#128 (fun a b => if a == b then 0xff#128 else 0#128)))) >>> 3 =
        BitVec.ofNat 64 lz := by
    rw [cmeq8b_allOnes, hmask gbOff hgb_lt, Pure.truncate64_zeroExtend128, bvClz_eq_clz64,
        clz64_expandByteMask_shr3]
    dsimp only [lz, removeEmptyMaskBefore, gbOff]; rw [hlen]
  have htzlz_bv : BitVec.ofNat 64 tz + BitVec.ofNat 64 lz = BitVec.ofNat 64 (tz + lz) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  ipm enter as [hGl, hItems, hCtrl, hK, hV, hBktBack, hFrame]
  ipm have [hAfter, hCtrlBack1] consuming hCtrl by ptsTo_slice_u64 idx (by rw [hclen]; omega)
  v5_ipm_do prog_steps_block
  ipm have hCtrl from hyp hCtrlBack1 with [hyp hAfter]
  rw [hgb_bv]
  ipm have [hBefore, hCtrlBack2] consuming hCtrl by ptsTo_slice_u64 gbOff (by rw [hclen]; omega)
  v5_ipm_do prog_steps_block
  ipm have hCtrl from hyp hCtrlBack2 with [hyp hBefore]
  rw [htz_eq, hlz_eq, htzlz_bv]
  split
  · rename_i hbr
    have hle7 : tz + lz ≤ 7 := by
      have hle := BitVec.le_def.mp (of_decide_eq_true hbr)
      have c7 : (7#64 : BitVec 64).toNat = 7 := rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), c7] at hle
      exact hle
    -- Blk 9: growthLeft += 1, tag = 0xff (TAG_EMPTY), jump to Blk 10
    v5_ipm_do prog_steps_block
    have hgl_enc : Val.encodeLE MemW.w64 (Val.int W.w64 (glBv + 1#64)) = leBytes64 (glBv + 1#64) := rfl
    rw [hgl_enc]
    ipm goal apply by hb_remove_blk10
      (Frame := ptsTo (mapPtr + 16#64) .full (leBytes64 (glBv + 1#64)) ∗ Frame)
      ctrl mapPtr key v itemsBv 0xff#64
      k idx entries .empty hk2 hk30 hlen hidx (Or.inl rfl) rfl
      (by
        ipm enter as [hItems', hBkt', hCtrl', [hGl', hFrame]]
        ipm goal apply by hcommit .empty (glBv + 1#64) (Or.inl ⟨rfl, rfl, hle7⟩)
        ipm frame)
    ipm frame
  · -- Blk 7: tag = 0x80 (TAG_DELETED), jump to Blk 10
    v5_ipm_do prog_steps_block
    ipm goal apply by hb_remove_blk10
      (Frame := ptsTo (mapPtr + 16#64) .full (leBytes64 glBv) ∗ Frame)
      ctrl mapPtr key v itemsBv 0x80#64
      k idx entries .deleted hk2 hk30 hlen hidx (Or.inr rfl) rfl
      (by
        ipm enter as [hItems', hBkt', hCtrl', [hGl', hFrame]]
        ipm goal apply by hcommit .deleted glBv (Or.inr ⟨rfl, rfl⟩)
        ipm frame)
    ipm frame

/-! ## 4. V5 `MidProg` Inner & Outer NEON Probe Loops (Structural Recursion) -/

private theorem hb_remove_inner_loop {prog : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {Frame : SepProp}
    (ctrl mapPtr key step8 : BitVec 64) (w128 h2v : BitVec 128)
    (k pos : Nat) (entries : List BucketEntry)
    (hk30 : k ≤ 30) (hlen : entries.length = 2 ^ k) (hpos : pos < 2 ^ k)
    (hmatch : ∀ (idx : Nat) (v' : BitVec 64),
      idx < 2 ^ k → entries[idx]? = some (.full key v') →
      (ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 key) ∗
       ptsTo (bucketSlotAddr ctrl idx + 8#64) .full (leBytes64 v') ∗
       (ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 key) -∗
        ptsTo (bucketSlotAddr ctrl idx + 8#64) .full (leBytes64 v') -∗
        TableBucketsOwn ctrl entries) ∗ Frame) ⊢
        hbWpBlk prog ext cfg ab post tailPost onExit 6
          [.int .w64 mapPtr, .int .w64 ctrl, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)),
           .int .w64 (ctrl - (BitVec.ofNat 64 idx <<< 4)), .int .w64 (BitVec.ofNat 64 idx)])
    (hblock4 : noKeyInGroup entries k pos key →
      (TableBucketsOwn ctrl entries ∗ Frame) ⊢
        hbWpBlk prog ext cfg ab post tailPost onExit 4
          [.int .w64 mapPtr, .int .w64 key, .int .w64 ctrl,
           .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)), .int .w64 step8,
           .v128 h2v, .v128 0xffffffffffffffffffffffffffffffff#128,
           .int .w64 (BitVec.ofNat 64 pos), .v128 w128]) :
    ∀ (cnt : Nat) (m8 : BitVec 8),
      m8.toNat ≤ cnt → m8 ≠ 0#8 →
      (∀ l < 8, m8.getLsbD l = true → groupLaneByte entries pos l = h2Tag key) →
      (∀ l < 8, groupLaneByte entries pos l = h2Tag key → m8.getLsbD l = false →
        ∀ val, entries[(pos + l) % (2 ^ k)]? ≠ some (.full key val)) →
      (TableBucketsOwn ctrl entries ∗ Frame) ⊢
        hbWpBlk prog ext cfg ab post tailPost onExit 2
          [.int .w64 mapPtr, .int .w64 key, .int .w64 ctrl,
           .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)), .int .w64 step8,
           .v128 h2v, .v128 0xffffffffffffffffffffffffffffffff#128,
           .int .w64 (BitVec.ofNat 64 pos), .v128 w128,
           .int .w64 (Pure.expandHighBitMask m8)]
  | 0, m8, hcnt, hm8_ne, _, _ =>
      absurd (BitVec.eq_of_toNat_eq (by have : (0#8 : BitVec 8).toNat = 0 := rfl; omega)) hm8_ne
  | cnt + 1, m8, hcnt, hm8_ne, hsub, hchecked => by
    have hspec := lowestSetBit8_spec hm8_ne
    let lane := lowestSetBit8 m8
    have hlane_lt : lane < 8 := hspec.1
    have hlane_set : m8.getLsbD lane = true := hspec.2.1
    obtain ⟨k', v', hget, _⟩ := full_of_groupLaneByte_eq_h2Tag hlen (hsub lane hlane_lt hlane_set)
    have hpow_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
    let idx := (pos + lane) % (2 ^ k)
    have hidx_lt : idx < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have hidx_bv :
        (BitVec.ofNat 64 pos + BitVec.ofNat 64 lane) &&& BitVec.ofNat 64 (2 ^ k - 1) =
          BitVec.ofNat 64 idx := by
      rw [and_two_pow_sub_one_eq _ hk30,
          show (BitVec.ofNat 64 pos + BitVec.ofNat 64 lane).toNat = pos + lane by
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
    have hkey_addr :
        (ctrl - (BitVec.ofNat 64 idx <<< 4)) + 0xfffffffffffffff0#64 = bucketSlotAddr ctrl idx :=
      inner_slot_addr_eq ctrl (by omega : idx < 2 ^ 30)
    ipm enter as [hBkt, hFrame]
    v5_ipm_do prog_steps_block
    rw [bvRbit_eq_rbit64, bvClz_eq_clz64, clz64_rbit64_expandHighBitMask_shr3, hidx_bv, hkey_addr]
    ipm have [hK, hV, hBktBack] consuming hBkt by tableBucketsOwn_focus_kv ctrl entries hget (by omega)
    v5_ipm_do prog_steps_block
    split
    · rename_i hbr
      have heq : key = k' := beq_iff_eq.mp hbr
      subst heq
      ipm goal apply by hmatch idx v' hidx_lt hget
      ipm frame
    · rename_i hbr
      have hne : key ≠ k' := fun h => hbr (beq_iff_eq.mpr h)
      ipm have hBkt from hyp hBktBack with [hyp hK, hyp hV]
      v5_ipm_do prog_steps_block
      let m8' := (m8 - 1#8) &&& m8
      have hclr := clearLowest8_spec hm8_ne
      have hchecked' : ∀ l < 8, groupLaneByte entries pos l = h2Tag key → m8'.getLsbD l = false →
          ∀ val, entries[(pos + l) % (2 ^ k)]? ≠ some (.full key val) := fun l hl hgl' hclr_l val hfull => by
        rw [hclr.2 l hl] at hclr_l
        by_cases hll : l = lane
        · subst hll; rw [hget] at hfull; cases hfull; exact hne rfl
        · have hne_lane : l ≠ lowestSetBit8 m8 := hll
          simp [hne_lane] at hclr_l
          exact hchecked l hl hgl' hclr_l val hfull
      rw [clearLowest_expandHighBitMask m8]
      split
      · rename_i hbr2
        have hne0 : Pure.expandHighBitMask m8' ≠ 0#64 := bne_iff_ne.mp hbr2
        have hm8'_ne : m8' ≠ 0#8 := fun h0 => hne0 ((expandHighBitMask_eq_zero_iff m8').mpr h0)
        have hlt' : m8'.toNat < m8.toNat := hclr.1
        ipm goal apply by hb_remove_inner_loop ctrl mapPtr key step8 w128 h2v k pos entries hk30 hlen hpos
          hmatch hblock4 cnt m8' (by omega) hm8'_ne
          (fun l hl hset => by
            rw [hclr.2 l hl, Bool.and_eq_true] at hset
            exact hsub l hl hset.2)
          hchecked'
        ipm frame
      · rename_i hbr2
        have heq0 : Pure.expandHighBitMask m8' = 0#64 :=
          Classical.byContradiction fun hne0 => hbr2 (bne_iff_ne.mpr hne0)
        have hm8'_zero : m8' = 0#8 := (expandHighBitMask_eq_zero_iff m8').mp heq0
        ipm goal apply by hblock4 fun l hl hgl' => hchecked' l hl hgl' (by rw [hm8'_zero]; simp)
        ipm frame

private theorem hb_remove_outer_loop {prog : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {Frame : SepProp}
    (ctrl mapPtr key glBv itemsBv : BitVec 64) (k : Nat)
    (entries : List BucketEntry) (m : CliMap)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hlen : entries.length = 2 ^ k)
    (hinv : SwissTableInv entries glBv.toNat itemsBv.toNat) (href : RefinesAssocMap entries m)
    (hret0 : cliMapLookup key m = none →
      (ptsTo (mapPtr + 16#64) .full (leBytes64 glBv) ∗
       ptsTo (mapPtr + 24#64) .full (leBytes64 itemsBv) ∗
       TableBucketsOwn ctrl entries ∗
       ptsTo ctrl .full (ctrlBytesOf k entries) ∗ Frame) ⊢
        post [.int .w64 0#64, .int .w64 key])
    (hcommit : ∀ (idx : Nat) (v' : BitVec 64) (e' : BucketEntry) (gl' : BitVec 64),
      idx < 2 ^ k → entries[idx]? = some (.full key v') →
      ((e' = .empty ∧ gl' = glBv + 1#64 ∧
          lowestSetBit8 (removeEmptyMaskAfter entries idx) +
            clz8 (removeEmptyMaskBefore entries idx) ≤ 7) ∨
        (e' = .deleted ∧ gl' = glBv)) →
      (ptsTo (mapPtr + 16#64) .full (leBytes64 gl') ∗
       ptsTo (mapPtr + 24#64) .full (leBytes64 (itemsBv - 1#64)) ∗
       TableBucketsOwn ctrl (entries.set idx e') ∗
       ptsTo ctrl .full (ctrlBytesOf k (entries.set idx e')) ∗ Frame) ⊢
        post [.int .w64 1#64, .int .w64 v']) :
    ∀ (rem step : Nat) (posRaw : BitVec 64),
      step + rem = 2 ^ k →
      (∀ s l : Nat, s < step → l < 8 →
        groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY) →
      (∀ s < step, noKeyInGroup entries k (probeGroupPos (fxHash key) (2 ^ k) s) key) →
      posRaw &&& BitVec.ofNat 64 (2 ^ k - 1) =
        BitVec.ofNat 64 (probeGroupPos (fxHash key) (2 ^ k) step) →
      (ptsTo (mapPtr + 16#64) .full (leBytes64 glBv) ∗
       ptsTo (mapPtr + 24#64) .full (leBytes64 itemsBv) ∗
       TableBucketsOwn ctrl entries ∗
       ptsTo ctrl .full (ctrlBytesOf k entries) ∗ Frame) ⊢
        hbWpBlk prog ext cfg ab post tailPost onExit 1
          [.int .w64 mapPtr, .int .w64 key, .int .w64 ctrl,
           .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)), .int .w64 posRaw,
           .int .w64 (BitVec.ofNat 64 (step * 8)),
           .v128 (pureMapSimdLanes false 8 0#128 fun _ => (h2Tag key).zeroExtend 128),
           .v128 0xffffffffffffffffffffffffffffffff#128]
  | 0, step, _, hrem, hno_empty, _, _ => by
    exfalso
    have hne : entries ≠ [] := fun hnil => by
      have := Nat.two_pow_pos k; rw [hnil] at hlen; simp at hlen; omega
    obtain ⟨s, _, hs_lt, ⟨l, hl, hempty⟩, _⟩ := SwissTableInv_first_empty_group hinv hne (fxHash key)
    rw [hlen] at hs_lt hempty
    exact hno_empty s l (by omega) hl hempty
  | rem + 1, step, posRaw, hrem, hno_empty, hno_match, hpos_mask => by
    let pos := probeGroupPos (fxHash key) (2 ^ k) step
    let w := leWord64 (ctrlBytesOf k entries) pos
    have hpos_lt : pos < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have hb_cases : entries.length = 4 ∨ 8 ≤ entries.length := by rw [hlen]; exact pow2_shape hk2
    have hclen : (ctrlBytesOf k entries).length = 2 ^ k + 8 :=
      mirrorCtrlBytes_length (by rw [List.length_map, hlen]) (pow2_shape hk2)
    have hlane_eq : ∀ l < 8, Pure.byteLane64 w l = groupLaneByte entries pos l := fun l hl => by
      have h := byteLane64_leWord64_mirrorCtrlBytes hb_cases (by rw [hlen]; exact hpos_lt) hl
      rwa [hlen] at h
    let matchMask8 := Pure.packMask8 (fun i => Pure.byteLane64 w i == h2Tag key)
    let emptyMask8 := Pure.packMask8 (fun i => Pure.byteLane64 w i == TAG_EMPTY)
    let h2v := pureMapSimdLanes false 8 0#128 fun _ => (h2Tag key).zeroExtend 128
    let InnerFrame : SepProp :=
      ptsTo (mapPtr + 16#64) .full (leBytes64 glBv) ∗
      ptsTo (mapPtr + 24#64) .full (leBytes64 itemsBv) ∗
      ptsTo ctrl .full (ctrlBytesOf k entries) ∗ Frame
    have hblock4 : noKeyInGroup entries k pos key →
        (TableBucketsOwn ctrl entries ∗ InnerFrame) ⊢
          hbWpBlk prog ext cfg ab post tailPost onExit 4
            [.int .w64 mapPtr, .int .w64 key, .int .w64 ctrl,
             .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)), .int .w64 (BitVec.ofNat 64 (step * 8)),
             .v128 h2v, .v128 0xffffffffffffffffffffffffffffffff#128,
             .int .w64 (BitVec.ofNat 64 pos), .v128 (w.zeroExtend 128)] :=
      fun hno_match_cur => by
        ipm enter as [hBkt, hIF]
        v5_ipm_do prog_steps_block
        rw [cmeq8b_allOnes w, umaxv8b_foldl_expandByteMask emptyMask8]
        by_cases hempty_zero : emptyMask8 = 0#8
        · simp only [hempty_zero, beq_self_eq_true, ↓reduceIte,
            show (BitVec.zeroExtend 64 (BitVec.truncate 32 0#128) &&& 1#64 != 0#64) = false by decide,
            Bool.false_eq_true]
          v5_ipm_do prog_steps_block
          have hno_empty_cur : ∀ l < 8, groupLaneByte entries pos l ≠ TAG_EMPTY := fun l hl heq => by
            have hf0 := (Pure.packMask8_eq_zero_iff _).mp hempty_zero l hl
            rw [hlane_eq l hl, heq] at hf0
            exact absurd hf0 (by decide)
          have hstep8 : BitVec.ofNat 64 (step * 8) + 8#64 = BitVec.ofNat 64 ((step + 1) * 8) :=
            BitVec.eq_of_toNat_eq (by
              have c8 : (8#64 : BitVec 64).toNat = 8 := rfl
              have := Nat.pow_le_pow_right (by omega : 0 < 2) hk30
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat, c8]
              omega)
          rw [hstep8]
          dsimp only [InnerFrame] at *
          ipm have [hGl, hItems, hCtrl, hFrame] from hyp hIF
          ipm goal apply by hb_remove_outer_loop ctrl mapPtr key glBv itemsBv k entries m hk2 hk30 hlen
            hinv href hret0 hcommit rem (step + 1)
            (BitVec.ofNat 64 pos + BitVec.ofNat 64 ((step + 1) * 8)) (by omega)
            (fun s l hs hl =>
              if hlt : s < step then hno_empty s l hlt hl
              else by
                have hse : s = step := by omega
                subst hse
                exact hno_empty_cur l hl)
            (fun s hs =>
              if hlt : s < step then hno_match s hlt
              else by
                have hse : s = step := by omega
                subst hse
                exact hno_match_cur)
            (probeGroupPos_step_succ (fxHash key) hk30 (by omega))
          ipm frame
        · simp only [beq_eq_false_iff_ne.mpr hempty_zero, Bool.false_eq_true, ↓reduceIte,
            show (BitVec.zeroExtend 64 (BitVec.truncate 32 0xff#128) &&& 1#64 != 0#64) = true by decide]
          v5_ipm_do prog_steps_block
          have ⟨emptyLane, hempty_lt, hempty_eq⟩ : ∃ l < 8, groupLaneByte entries pos l = TAG_EMPTY :=
            Classical.byContradiction fun hnone_l => hempty_zero <|
              (Pure.packMask8_eq_zero_iff _).mpr fun l hl => by
                rw [hlane_eq l hl]
                exact beq_eq_false_iff_ne.mpr fun heq => hnone_l ⟨l, hl, heq⟩
          have hnone := cliMapLookup_none_of_probe_empty key hlen hinv href hempty_lt hempty_eq hno_empty
            (fun s l hs hl hgl val =>
              if hlt : s < step then hno_match s hlt l hl hgl val
              else by
                have hse : s = step := by omega
                subst hse
                exact hno_match_cur l hl hgl val)
          dsimp only [InnerFrame] at *
          ipm have [hGl, hItems, hCtrl, hFrame] from hyp hIF
          ipm goal apply by hret0 hnone
          ipm frame
    ipm enter as [hGl, hItems, hBkt, hCtrl, hFrame]
    v5_ipm_do prog_steps_block
    rw [hpos_mask]
    ipm have [hSlice, hCtrlBack] consuming hCtrl by ptsTo_slice_u64 pos (by rw [hclen]; omega)
    v5_ipm_do prog_steps_block
    ipm have hCtrl from hyp hCtrlBack with [hyp hSlice]
    rw [cmeq8b_dup_h2Tag w key, Pure.truncate64_zeroExtend128,
        show (9259542123273814144#64 : BitVec 64) = BITMASK_MASK from rfl,
        expandByteMask_and_bitmask matchMask8]
    split
    · rename_i hbr
      have hzero : Pure.expandHighBitMask matchMask8 = 0#64 := beq_iff_eq.mp hbr
      have hmask_zero : matchMask8 = 0#8 := (expandHighBitMask_eq_zero_iff matchMask8).mp hzero
      ipm goal apply by hblock4 fun l hl hgl => by
        exfalso
        have hf0 := (Pure.packMask8_eq_zero_iff _).mp hmask_zero l hl
        rw [hlane_eq l hl, hgl] at hf0
        simp at hf0
      dsimp only [InnerFrame]
      ipm frame
    · rename_i hbr
      have hnz : Pure.expandHighBitMask matchMask8 ≠ 0#64 := fun h => hbr (beq_iff_eq.mpr h)
      have hmask_ne : matchMask8 ≠ 0#8 := fun h0 => hnz ((expandHighBitMask_eq_zero_iff matchMask8).mpr h0)
      ipm goal apply by hb_remove_inner_loop
        (Frame := InnerFrame)
        ctrl mapPtr key (BitVec.ofNat 64 (step * 8)) (w.zeroExtend 128) h2v
        k pos entries hk30 hlen hpos_lt
        (fun idx v' hidx hget => by
          ipm enter as [hK, hV, hBktBack, hIF]
          dsimp only [InnerFrame] at *
          ipm have [hGl, hItems, hCtrl, hFrame] from hyp hIF
          ipm goal apply by hb_remove_blk6 ctrl mapPtr key v' glBv itemsBv k idx entries hk2 hk30 hlen hidx
            (fun e' gl' hc => hcommit idx v' e' gl' hidx hget hc)
          ipm frame)
        hblock4
        255 matchMask8 (by have := matchMask8.isLt; omega) hmask_ne
        (fun l hl hset => by
          rw [Pure.packMask8_getLsbD _ hl, hlane_eq l hl, beq_iff_eq] at hset
          exact hset)
        (fun l hl hgl hclr => by
          exfalso
          rw [Pure.packMask8_getLsbD _ hl, hlane_eq l hl, hgl] at hclr
          simp at hclr)
      dsimp only [InnerFrame]
      ipm frame

/-! ## 5. Entry Proof & `AtomSep.AbiCallOk` Export -/

private abbrev hbRemovePost (block : BitVec 64 → Nat → SepProp) (mapPtr key : BitVec 64)
    (entries : List BucketEntry) (m : CliMap) : List (BitVec 64) → SepProp
  | [r0, r1] =>
      ∃ₛ entries' : List BucketEntry,
        ⌜entries'.length = entries.length ∧
          entries'.countP BucketEntry.isDeleted ≤
            entries.countP BucketEntry.isDeleted + (if (cliMapLookup key m).isSome then 1 else 0) ∧
          (match cliMapLookup key m with
           | some v => r0 = 1#64 ∧ r1 = v
           | none => r0 = 0#64)⌝ ∗
        U64MapOwn block mapPtr entries' (cliMapErase key m)
  | _ => ⌜False⌝

/-- Atom-level contract for `hbRemoveAtom` (`hashbrown_remove`). -/
theorem hb_remove_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr key : BitVec 64)
    (entries : List BucketEntry) (m : CliMap)
    (hcode : ctx ⊢ CodeAtomLoaded hbRemoveAtom pl) :
    AbiCallOk onExit (pl.atomAddr hbRemoveAtom.id) ctx
      (hbRemoveSpec block mapPtr key entries m) := by
  refine abiCallOk_of_midFn_ext 0 0 2 2 RemoveDecomp.hbRemove_l2
    ([] : List (Arm64ExtCallee onExit ctx RemoveDecomp.hbRemove_ccTable .sysv))
    (RemoveDecomp.hbRemove_hints.frameSize + RemoveDecomp.hbRemove_hints.maxCalleeStack)
    (fun xs =>
      match xs with
      | [a0, a1] => ⌜a0 = mapPtr ∧ a1 = key⌝ ∗ U64MapOwn block mapPtr entries m
      | _ => ⌜False⌝)
    (fun _ rs => hbRemovePost block mapPtr key entries m rs)
    (fun rb => by dsimp only [hbRemoveSpec, aapcs64GprVals, hbRemovePost]; exact Entails.refl _)
    (fun _ rb' => by dsimp only [hbRemoveSpec, aapcs64GprVals, hbRemovePost]; exact Entails.refl _)
    (fun envCtx _ _ _ _ =>
      RemoveDecomp.hbRemove_lowerSoundWith onExit pl ctx envCtx hcode
        (by ipm enter; ipm goal apply by atomVeneersLoaded_of_noRelocs rfl; ipm frame))
    (hStack := by dsimp only [hbRemoveSpec]; decide)
    (hWp := fun xs hLen => by
      match xs with
      | [a0, a1] =>
          prog_inline
          intro ab _
          ipm enter as [hCtx, [pure ha0, pure ha1], hMap]
          subst a0 a1
          ipm have exists h, [pure hp, hc, hb, hg, hi, hBack] consuming hMap by
            u64MapOwn_open block mapPtr entries m
          have hinv : SwissTableInv entries h.growthLeft.toNat h.items.toNat := hp.2.2.2.1
          have href : RefinesAssocMap entries m := hp.2.2.2.2
          v5_ipm_do prog_steps_block
          have hfx : key * 5871781006564002453#64 = fxState key := rfl
          rw [hfx, dupGpr8b_fxState_eq key]
          by_cases hempty : entries = []
          · subst hempty
            have hm_nil : m = [] := cliMap_nil_of_entries_nil href
            subst hm_nil
            ipm ctx unfold [TableBackingOwn]
            simp only [List.isEmpty_nil, ↓reduceIte]
            ipm have [pure hbp, hCtrl] from hyp hBack
            rcases hbp with ⟨_, hbmask0, hgl0, hit0, hctrl_ne, hctrl_al, hctrl_bnd⟩
            rw [hbmask0]
            v5_ipm_do prog_steps_block
            have hword_ff :
                word64OfBytesLE (List.take MemW.w64.bytes (List.drop 0 (List.replicate 8 TAG_EMPTY))) 0 =
                  0xffffffffffffffff#64 := by decide
            have hmask0 : Pure.packMask8 (fun i => Pure.byteLane64 0xffffffffffffffff#64 i == h2Tag key) = 0#8 := by
              rw [Pure.packMask8_eq_zero_iff]
              intro i hi
              have hbyte : Pure.byteLane64 0xffffffffffffffff#64 i = TAG_EMPTY := by
                match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
              rw [hbyte]
              exact beq_eq_false_iff_ne.mpr (h2Tag_ne_tagEmpty key).symm
            rw [hword_ff, cmeq8b_dup_h2Tag 0xffffffffffffffff#64 key, hmask0,
                Pure.truncate64_zeroExtend128]
            simp only [show (Pure.expandByteMask 0#8 &&& 9259542123273814144#64 == 0#64) = true by decide,
                ↓reduceIte]
            v5_ipm_do prog_steps_block
            rw [cmeq8b_allOnes 0xffffffffffffffff#64]
            have hall_ff : Pure.packMask8 (fun i => Pure.byteLane64 0xffffffffffffffff#64 i == TAG_EMPTY) = 0xff#8 := by
              decide
            rw [hall_ff, umaxv8b_foldl_expandByteMask 0xff#8]
            simp only [show (0xff#8 == 0#8) = false by decide, Bool.false_eq_true, ↓reduceIte,
                show (BitVec.zeroExtend 64 (BitVec.truncate 32 0xff#128) &&& 1#64 != 0#64) = true by decide]
            v5_ipm_do prog_steps_block
            dsimp only [matchGprList, hbRemovePost, cliMapLookup, cliMapErase]
            ipm goal exists []
            ipm goal split left []
            · ipm goal pure; exact ⟨rfl, by simp, rfl⟩
            · rw [← hbmask0]
              ipm goal apply by u64MapOwn_close block mapPtr [] [] h hp
              ipm frame
              unfold TableBackingOwn
              simp only [List.isEmpty_nil, ↓reduceIte]
              ipm goal split left []
              · ipm goal pure; exact ⟨trivial, hbmask0, hgl0, hit0, hctrl_ne, hctrl_al, hctrl_bnd⟩
              · ipm have [_, hCtrl'] from hyp H
                ipm frame
          · obtain ⟨k, hk2, hk30, hlen, hitems_cnt, hcap_eq, _, _⟩ :
                ∃ k, 2 ≤ k ∧ k ≤ 30 ∧ entries.length = 2 ^ k ∧
                  h.items.toNat = entries.countP BucketEntry.isFull ∧
                  h.items.toNat + entries.countP BucketEntry.isDeleted + h.growthLeft.toNat =
                    fullCapacity (2 ^ k) ∧
                  (entries.filterMap BucketEntry.key?).Nodup ∧ True := by
              rcases hinv with ⟨hnil, _, _⟩ | ⟨k, hk2, hk30, hlen, hitems, hcap, hnd, _⟩
              · exact absurd hnil hempty
              · exact ⟨k, hk2, hk30, hlen, hitems, hcap, hnd, trivial⟩
            ipm have [pure hbp, hBlk, hBkt, hCtrl] consuming hBack by
              tableBackingOwn_open_alloc block h entries hlen
            rcases hbp with
              ⟨hbmask, hgl_bv, hit_bv, halloc_ne, halloc_al, hctrl_nat, halloc_uva, halloc_u64⟩
            simp only [hbmask]
            let Post : List Val → SepProp := fun rets =>
              matchGprList 2 rets (hbRemovePost block mapPtr key entries m)
            let OuterFrame : SepProp :=
              ptsTo mapPtr .full (leBytes64 h.ctrl) ∗
              ptsTo (mapPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (2 ^ k - 1))) ∗
              block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)) (tableAllocBytes (2 ^ k))
            have hret0 : cliMapLookup key m = none →
                (ptsTo (mapPtr + 16#64) .full (leBytes64 h.growthLeft) ∗
                 ptsTo (mapPtr + 24#64) .full (leBytes64 h.items) ∗
                 TableBucketsOwn h.ctrl entries ∗
                 ptsTo h.ctrl .full (ctrlBytesOf k entries) ∗ OuterFrame) ⊢
                  Post [.int .w64 0#64, .int .w64 key] := fun hnone => by
              have herase : cliMapErase key m = m := by
                rw [← assocErase_eq_cliMapErase]
                rw [← assocLookup_eq_cliMapLookup] at hnone
                exact assocErase_of_lookup_none hnone
              dsimp only [Post, matchGprList, hbRemovePost]
              rw [hnone, herase]
              ipm enter as [hGl, hItems, hBkt, hCtrl, hOF]
              dsimp only [OuterFrame] at *
              ipm have [hc, hb, hBlk] from hyp hOF
              rw [← hbmask]
              ipm goal exists entries
              ipm goal split left []
              · ipm goal pure; exact ⟨rfl, by simp, rfl⟩
              · ipm goal apply by u64MapOwn_close block mapPtr entries m h hp
                ipm frame
                ipm goal apply by tableBackingOwn_close_alloc block h entries hlen
                  ⟨hbmask, hgl_bv, hit_bv, halloc_ne, halloc_al, hctrl_nat, halloc_uva, halloc_u64⟩
                ipm frame
            have hcommit : ∀ (idx : Nat) (v' : BitVec 64) (e' : BucketEntry) (gl' : BitVec 64),
                idx < 2 ^ k → entries[idx]? = some (.full key v') →
                ((e' = .empty ∧ gl' = h.growthLeft + 1#64 ∧
                    lowestSetBit8 (removeEmptyMaskAfter entries idx) +
                      clz8 (removeEmptyMaskBefore entries idx) ≤ 7) ∨
                  (e' = .deleted ∧ gl' = h.growthLeft)) →
                (ptsTo (mapPtr + 16#64) .full (leBytes64 gl') ∗
                 ptsTo (mapPtr + 24#64) .full (leBytes64 (h.items - 1#64)) ∗
                 TableBucketsOwn h.ctrl (entries.set idx e') ∗
                 ptsTo h.ctrl .full (ctrlBytesOf k (entries.set idx e')) ∗ OuterFrame) ⊢
                  Post [.int .w64 1#64, .int .w64 v'] := fun idx v' e' gl' hidx hget hcase => by
              have hlook : cliMapLookup key m = some v' := by
                rw [← assocLookup_eq_cliMapLookup]
                exact (href.2.2 key v').mpr ⟨idx, hget⟩
              have hit_pos : 0 < h.items.toNat := by
                have : 0 < entries.countP BucketEntry.isFull :=
                  List.countP_pos_iff.mpr ⟨.full key v', List.mem_of_getElem? hget, rfl⟩
                omega
              have hitems_sub : (h.items - 1#64).toNat = h.items.toNat - 1 := by
                have c1 : (1#64 : BitVec 64).toNat = 1 := rfl
                rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, c1]; omega), c1]
              have hgl_lt : h.growthLeft.toNat + 1 < 2 ^ 64 := by
                have := fullCapacity_lt_pow2 hk2
                have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) hk30
                omega
              let entries' := entries.set idx e'
              let h' : RawMapHdr := { h with growthLeft := gl', items := h.items - 1#64 }
              have hlen' : entries'.length = 2 ^ k := by rw [List.length_set, hlen]
              have ⟨hdel', hinv', href'⟩ :
                  entries'.countP BucketEntry.isDeleted ≤
                    entries.countP BucketEntry.isDeleted + 1 ∧
                  SwissTableInv entries' h'.growthLeft.toNat h'.items.toNat ∧
                  RefinesAssocMap entries' (cliMapErase key m) := by
                rcases hcase with ⟨rfl, rfl, hle7⟩ | ⟨rfl, rfl⟩
                · have hgl_add : (h.growthLeft + 1#64).toNat = h.growthLeft.toNat + 1 := by
                    have c1 : (1#64 : BitVec 64).toNat = 1 := rfl
                    rw [BitVec.toNat_add, c1, Nat.mod_eq_of_lt hgl_lt]
                  have hpres := SwissTableInv_remove_empty hinv href hget hle7
                  refine ⟨by rw [hpres.2.2.2]; omega, ?_, ?_⟩
                  · dsimp only [entries', h']
                    simpa [hgl_add, hitems_sub] using hpres.1
                  · rw [← assocErase_eq_cliMapErase]
                    exact hpres.2.1
                · have hpres := SwissTableInv_remove_deleted hinv href hget
                  refine ⟨by rw [hpres.2.2.2]; omega, ?_, ?_⟩
                  · dsimp only [entries', h']
                    simpa [hitems_sub] using hpres.1
                  · rw [← assocErase_eq_cliMapErase]
                    exact hpres.2.1
              dsimp only [Post, matchGprList, hbRemovePost]
              rw [hlook]
              ipm enter as [hGl, hItems, hBkt', hCtrl', hOF]
              dsimp only [OuterFrame] at *
              ipm have [hc, hb, hBlk] from hyp hOF
              rw [← hbmask]
              ipm goal exists entries'
              ipm goal split left []
              · ipm goal pure
                exact ⟨by rw [hlen', hlen], by simpa using hdel', ⟨rfl, rfl⟩⟩
              · ipm goal apply by u64MapOwn_close block mapPtr entries' (cliMapErase key m) h'
                  ⟨hp.1, hp.2.1, hp.2.2.1, hinv', href'⟩
                ipm frame
                ipm goal apply by tableBackingOwn_close_alloc block h' entries' hlen'
                  ⟨hbmask, by simp [BitVec.ofNat_toNat], by simp [BitVec.ofNat_toNat],
                    halloc_ne, halloc_al, hctrl_nat, halloc_uva, halloc_u64⟩
                ipm frame
            have hfxHash : fxState key ^^^ fxState key >>> 32 = fxHash key := rfl
            rw [hfxHash]
            ipm goal apply by hb_remove_outer_loop (post := Post) (tailPost := Post) (Frame := OuterFrame)
              h.ctrl mapPtr key h.growthLeft h.items k entries m hk2 hk30 hlen hinv href hret0 hcommit
              (2 ^ k) 0 (fxHash key) (by omega)
              (fun _ _ hs => by omega) (fun _ hs => by omega)
              (by rw [and_two_pow_sub_one_eq _ hk30]; unfold probeGroupPos; rw [Nat.mul_zero, Nat.zero_mul, Nat.add_zero])
            dsimp only [OuterFrame]
            ipm frame)

/-- Symbol-level contract for `hashbrown_remove` matching `HashbrownMapOps.remove_ok`. -/
@[fn_spec "hashbrown_remove"]
theorem hb_remove_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr k : BitVec 64)
    (entries : List BucketEntry) (m : CliMap)
    (hpl : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded hbRemoveAtom pl) :
    AbiCallOk onExit (pl.symAddr "hashbrown_remove") ctx
      (hbRemoveSpec block mapPtr k entries m) := by
  rw [hpl.sym_hb_remove]
  exact hb_remove_atom_ok block mapPtr k entries m hcode

end CaseStudies.Hashbrown.Proofs.V2

end
