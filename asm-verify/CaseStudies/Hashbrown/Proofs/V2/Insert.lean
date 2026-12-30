/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.V2.RehashInPlace
import CaseStudies.Hashbrown.Proofs.Pure.ControlGroup
import CaseStudies.Hashbrown.Proofs.Pure.SwissTable
import CaseStudies.Hashbrown.Generated.InsertDecomp
import ProofLib.Arm64.V5

/-!
# Machine Verification of `hashbrown_insert` (`CaseStudies.Hashbrown.Proofs.Insert`)

Verifies `hashbrown_insert(&mut map, k, v)` (`hbInsertAtom`) against `hbInsertSpec` via
ProofLib V5 (`MidProg`), parameterized by `hreserve : AbiCallOk ... (reserveRehashOneSpec ...)`
so `Insert.lean` compiles independently in parallel with `ReserveRehash.lean`:
- Entry (`Blk 0`) & `growthLeft == 0` slow path (`Blk 16` → `Blk 18`, calling `reserve_rehash`).
- Shared non-empty body (`Blk 1` → `Blk 2`):
  - Triangular 8-byte NEON probe loop (`hb_insert_outer_loop` on `Blk 2`, `hb_insert_inner_loop`
    on `Blk 3..4`, first-special-slot tracker on `Blk 5..7`, and `TAG_EMPTY` check on `Blk 8..11`).
  - Key-hit overwrite (`Blk 12` → `Blk 15` via `Pure.SwissTableInv_insert_overwrite`).
  - Vacant-slot insertion (`Blk 13`, `buckets = 4` padding fallback `Blk 17`, commit `Blk 14` →
    `Blk 15` via `Pure.four_fallback_slot_spec` and `Pure.SwissTableInv_insert_vacant`).
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.Proofs.V2

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.IPM AtomSep.ABI.V2
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.RustStd
open CaseStudies.Hashbrown.Pure CaseStudies.Hashbrown.Generated
open CaseStudies.Hashbrown.Generated.InsertDecomp
open ProofLib.Core.V5 ProofLib.Arm64.V5

/-! ## 1. Pure Refinement, Arithmetic, & SIMD Bridge Helpers -/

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

private theorem assocInsert_eq_cliMapInsert (k v : BitVec 64) (m : CliMap) :
    assocInsert k v m = cliMapInsert k v m := by
  unfold assocInsert cliMapInsert
  rw [assocErase_eq_cliMapErase]

private theorem liveTableCost_of_length_eq {e1 e2 : List BucketEntry} (h : e1.length = e2.length) :
    liveTableCost e1 = liveTableCost e2 := by
  unfold liveTableCost
  cases e1 <;> cases e2 <;> simp_all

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
  cases hlook : cliMapLookup key m with
  | none => rfl
  | some val =>
    exfalso
    have hassoc : assocLookup key m = some val := (assocLookup_eq_cliMapLookup key m).trans hlook
    obtain ⟨idx, hget⟩ := (href.2.2 key val).mp hassoc
    rcases hinv with ⟨rfl, _, _⟩ | ⟨_, _, _, _, _, _, _, hprobe⟩
    · simp at hget
    · obtain ⟨tStep, tLane, _htStep_lt, htLane_lt, hnot_pad, htIdx, htNoEmpty⟩ :=
        hprobe idx key val hget
      rw [hlen] at hnot_pad htIdx htNoEmpty
      by_cases hle : tStep ≤ step
      · have hgl : groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) tStep) tLane =
            h2Tag key := by
          unfold groupLaneByte
          simp only [hlen, hnot_pad, ↓reduceIte, htIdx, hget]
          rfl
        exact hno_match tStep tLane hle htLane_lt hgl val (by rw [htIdx]; exact hget)
      · exact htNoEmpty step emptyLane (by omega) hempty_lt hempty

private theorem sub_add_of_add_eq_zero (a b c d : BitVec 64) (h : c + d = 0#64) :
    (a - b) + d = a - (b + c) := by
  calc
    (a - b) + d = ((a - b) + d + (b + c)) - (b + c) := by rw [BitVec.add_sub_cancel]
    _ = ((a - b) + b + (c + d)) - (b + c) := by
      congr 1
      calc
        (a - b) + d + (b + c) = (a - b) + (d + (b + c)) := by rw [BitVec.add_assoc]
        _ = (a - b) + (b + (c + d)) := by
          congr 1
          rw [BitVec.add_comm d (b + c), BitVec.add_assoc]
        _ = (a - b) + b + (c + d) := by rw [← BitVec.add_assoc]
    _ = a - (b + c) := by rw [BitVec.sub_add_cancel, h, BitVec.add_zero]

private theorem inner_slot_addr_eq (ctrl : BitVec 64) {idx : Nat} (hidx : idx < 2 ^ 30) :
    (ctrl - (BitVec.ofNat 64 idx <<< 4)) + 0xfffffffffffffff0#64 = bucketSlotAddr ctrl idx := by
  have _ := hidx
  unfold bucketSlotAddr
  have h16 : (BitVec.ofNat 64 idx <<< 4) + 16#64 = BitVec.ofNat 64 (16 * (idx + 1)) := by
    apply BitVec.eq_of_toNat_eq
    have c16 : (16#64 : BitVec 64).toNat = 16 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, c16, Nat.shiftLeft_eq]
    omega
  rw [← h16]
  exact sub_add_of_add_eq_zero ctrl _ 16#64 0xfffffffffffffff0#64 rfl

private theorem inner_val_addr_eq (ctrl : BitVec 64) {idx : Nat} (hidx : idx < 2 ^ 30) :
    (ctrl - (BitVec.ofNat 64 idx <<< 4)) + 0xfffffffffffffff8#64 =
      bucketSlotAddr ctrl idx + 8#64 := by
  have h16 := inner_slot_addr_eq ctrl hidx
  calc
    (ctrl - (BitVec.ofNat 64 idx <<< 4)) + 0xfffffffffffffff8#64
      = (ctrl - (BitVec.ofNat 64 idx <<< 4)) + (0xfffffffffffffff0#64 + 8#64) := rfl
    _ = ((ctrl - (BitVec.ofNat 64 idx <<< 4)) + 0xfffffffffffffff0#64) + 8#64 := by
        rw [← BitVec.add_assoc]
    _ = bucketSlotAddr ctrl idx + 8#64 := by rw [h16]

private theorem bv64_add_ofNat_toNat {a b : Nat} (h : a + b < 2 ^ 64) :
    (BitVec.ofNat 64 a + BitVec.ofNat 64 b).toNat = a + b := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem and_two_pow_sub_one_eq (x : BitVec 64) {k : Nat} (hk : k ≤ 30) :
    x &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (x.toNat % 2 ^ k) := by
  have _ := hk
  have hmask : BitVec.ofNat 64 (2 ^ k - 1) = (BitVec.allOnes k).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_allOnes]
  have hand : x &&& (BitVec.allOnes k).setWidth 64 = (x.setWidth k).setWidth 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
    by_cases hlt : i < k <;> simp [hlt, hi]
  rw [hmask, hand]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]

private theorem probeGroupPos_step_succ (hash : BitVec 64) {k step : Nat}
    (hk : k ≤ 30) (hstep : step < 2 ^ k) :
    (BitVec.ofNat 64 ((step + 1) * 8) + BitVec.ofNat 64 (probeGroupPos hash (2 ^ k) step)) &&&
      BitVec.ofNat 64 (2 ^ k - 1) =
    BitVec.ofNat 64 (probeGroupPos hash (2 ^ k) (step + 1)) := by
  have hpow : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk
  have hlt : probeGroupPos hash (2 ^ k) (step + 1) < 2 ^ k := by
    unfold probeGroupPos; exact Nat.mod_lt _ (Nat.two_pow_pos k)
  rw [BitVec.add_comm, Nat.mul_comm (step + 1) 8]
  apply BitVec.eq_of_toNat_eq
  rw [probeGroupPos_succ_bv hash hk hstep, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem full_of_groupLaneByte_eq_h2Tag {entries : List BucketEntry} {k pos lane : Nat}
    {key : BitVec 64}
    (hlen : entries.length = 2 ^ k)
    (hgl : groupLaneByte entries pos lane = h2Tag key) :
    ∃ k' v' : BitVec 64,
      entries[(pos + lane) % (2 ^ k)]? = some (.full k' v') ∧ h2Tag k' = h2Tag key := by
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hidx_lt : (pos + lane) % (2 ^ k) < entries.length := by
    rw [hlen]; exact Nat.mod_lt _ hpow_pos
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

private theorem mirror_ctrl_addr_eq (ctrl : BitVec 64) {k idx : Nat} (hk30 : k ≤ 30) :
    (ctrl + ((BitVec.ofNat 64 idx - 8#64) &&& BitVec.ofNat 64 (2 ^ k - 1))) + 8#64 =
      ctrl + BitVec.ofNat 64 (mirrorWriteOffset (2 ^ k) idx) := by
  have hpow : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have hgb_lt : groupBeforeOffset (2 ^ k) idx < 2 ^ k := groupBeforeOffset_lt hk30
  have hgb : (BitVec.ofNat 64 idx - 8#64) &&& BitVec.ofNat 64 (2 ^ k - 1) =
      BitVec.ofNat 64 (groupBeforeOffset (2 ^ k) idx) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl
  rw [hgb, BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold mirrorWriteOffset
  omega

private theorem mirrorCtrlBytes_getElem_primary_ins {k idx : Nat} {entries : List BucketEntry}
    (hk2 : 2 ≤ k) (hlen : entries.length = 2 ^ k) (hidx : idx < 2 ^ k) :
    (mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte))[idx]'(by
      rw [mirrorCtrlBytes_length (by simp [hlen]) (pow2_shape hk2)]; omega) =
      (entries[idx]'(by omega)).ctrlByte := by
  have hget := mirrorCtrlBytes_getElem_groupLaneByte
    (entries := entries) (pos := idx) (lane := 0)
    (by rw [hlen]; exact pow2_shape hk2) (by omega) (by omega)
  simp only [hlen, Nat.add_zero] at hget
  rw [hget]
  unfold groupLaneByte
  have hnot_pad : ¬(entries.length = 4 ∧ 4 ≤ idx + 0 ∧ idx + 0 < 8) := by omega
  rw [ite_eq_right_iff.mpr (fun h => absurd h hnot_pad)]
  simp only [Nat.add_zero, hlen, Nat.mod_eq_of_lt hidx,
    List.getElem?_eq_getElem (by omega : idx < entries.length)]
  rfl

private theorem word64OfBytesLE_take_drop {bs : List (BitVec 8)} {off : Nat}
    (hbnd : off + 8 ≤ bs.length) :
    Arm64.word64OfBytesLE ((bs.drop off).take 8) 0 = leWord64 bs off := by
  change Arm64.word64OfBytesLE (AtomSep.Pure.readSlice bs off 8) 0 = leWord64 bs off
  rw [show AtomSep.Pure.readSlice bs off 8 = leBytes64 (leWord64 bs off) from
    (AtomSep.Pure.leBytes64_word64OfBytesLE hbnd).symm]
  exact AtomSep.Pure.word64OfBytesLE_leBytes64 (leWord64 bs off)

private theorem zext64_zext128_and_ff (b : BitVec 8) :
    (b.zeroExtend 64).zeroExtend 128 &&& 0xff#128 = b.zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.zeroExtend_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_setWidth]
  by_cases h8 : i < 8
  · have hff : (0xff#128 : BitVec 128).getLsbD i = true := by
      have heq : (0xff#128 : BitVec 128) = (BitVec.allOnes 8).setWidth 128 := rfl
      rw [heq, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]; simp [hi, h8]
    simp [hi, h8, show i < 64 by omega, hff]
  · have hff : (0xff#128 : BitVec 128).getLsbD i = false := by
      have heq : (0xff#128 : BitVec 128) = (BitVec.allOnes 8).setWidth 128 := rfl
      rw [heq, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]; simp [hi, h8]
    rw [BitVec.getLsbD_of_ge b i (by omega)]
    simp [hff]

private theorem umaxv8b_foldl_eq_pure (vn : BitVec 128) :
    (List.range 8).foldl (fun cur i =>
      let lane := (vn >>> (i * 8)) &&& 0xff#128
      if BitVec.ult cur lane then lane else cur) 0#128 =
      Pure.pureUmaxv8b vn := by
  have hfor : ∀ (f : Nat → BitVec 128) (xs : List Nat) (init : BitVec 128),
      xs.foldl (fun cur i => if BitVec.ult cur (f i) then f i else cur) init =
        Id.run (forIn xs init fun i s =>
          if BitVec.ult s (f i) then Pure.pure (ForInStep.yield (f i))
          else Pure.pure (ForInStep.yield s)) := by
    intro f xs; induction xs with
    | nil => intro init; rfl
    | cons x xs ih =>
      intro init
      cases hC : BitVec.ult init (f x) <;>
        simp [hC, ih, Id.run, Pure.pure, bind, Bind.bind]
  have h1 : Pure.pureUmaxv8b vn =
      Id.run (forIn (List.range' 0 8 1) 0#128 fun i cur =>
        let lane := (vn >>> (i * 8)) &&& 0xff#128
        if BitVec.ult cur lane then Pure.pure (ForInStep.yield lane)
        else Pure.pure (ForInStep.yield cur)) := by
    unfold Pure.pureUmaxv8b
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', bind_pure]
    rfl
  rw [h1]
  exact hfor (fun i => (vn >>> (i * 8)) &&& 0xff#128) (List.range 8) 0#128

private theorem cmeq8b_dup8b_eq (w : BitVec 64) (tag : BitVec 8) :
    Arm64.zipSimdLanes false 8 (w.zeroExtend 128)
      (Arm64.mapSimdLanes false 8 0#128 (fun _ => (tag.zeroExtend 64).zeroExtend 128 &&& 0xff#128))
      (fun a b => if a == b then 0xff#128 else 0#128) =
    (Pure.expandByteMask (Pure.packMask8 (fun i => Pure.byteLane64 w i == tag))).zeroExtend 128 := by
  simp only [zext64_zext128_and_ff]
  exact Pure.cmeq_dup8b_eq_expandByteMask w tag

private theorem cmeq8b_allOnes_eq (w : BitVec 64) :
    Arm64.zipSimdLanes false 8 (w.zeroExtend 128) 0xffffffffffffffffffffffffffffffff#128
      (fun a b => if a == b then 0xff#128 else 0#128) =
    (Pure.expandByteMask (Pure.packMask8 (fun i => Pure.byteLane64 w i == TAG_EMPTY))).zeroExtend 128 :=
  Pure.cmeq_allOnes8b_eq_expandByteMask w 0xffffffffffffffffffffffffffffffff#128 rfl

private theorem cmltZero8b_eq (w : BitVec 64) :
    Arm64.mapSimdLanes false 8 (w.zeroExtend 128) (fun a => if a.getLsbD 7 then 0xff#128 else 0#128) =
    (Pure.expandByteMask (Pure.packMask8 (fun i => (Pure.byteLane64 w i).getLsbD 7))).zeroExtend 128 := by
  change Pure.pureCmltZero8b (w.zeroExtend 128) = _
  rw [Pure.pureCmltZero8b_eq_expandByteMask, Pure.truncate64_zeroExtend128]

private theorem umaxv_expandByteMask_tbnz (m8 : BitVec 8) :
    ((((Pure.pureUmaxv8b ((Pure.expandByteMask m8).zeroExtend 128)).truncate 32).zeroExtend 64) &&& 1#64 != 0#64) =
      (m8 != 0#8) := by
  rw [Pure.pureUmaxv8b_expandByteMask]
  cases hm : (m8 == 0#8) with
  | true =>
    have h0 : m8 = 0#8 := eq_of_beq hm
    subst h0; rfl
  | false =>
    have hne : (m8 != 0#8) = true := by simp [bne, hm]
    rw [hne]; rfl

private theorem bvClz_go_eq_clz64_loop (v : BitVec 64) :
    ∀ k : Nat, ProofLib.V4.bvClz.go v k = Pure.clz64.loop v k
  | 0 => rfl
  | k + 1 => by
    unfold ProofLib.V4.bvClz.go Pure.clz64.loop
    split
    · rfl
    · exact bvClz_go_eq_clz64_loop v k

private theorem bvClz_eq_clz64 (v : BitVec 64) :
    ProofLib.V4.bvClz v = Pure.clz64 v :=
  bvClz_go_eq_clz64_loop v 64

private theorem list_take_append_drop_eq_set {α : Type} (xs : List α) {i : Nat}
    (hi : i < xs.length) (x : α) :
    xs.take i ++ [x] ++ xs.drop (i + 1) = xs.set i x := by
  rw [List.set_eq_take_append_cons_drop]; simp [hi, List.append_assoc]

private theorem bvRbit_eq_rbit64 (v : BitVec 64) :
    ProofLib.V4.bvRbit v = Pure.rbit64 v := by
  have hcons : ∀ (x : Nat) (xs : List Nat) (acc acc' : BitVec 64)
      (f : Nat → BitVec 64 → Id (ForInStep (BitVec 64))),
      f x acc = Pure.pure (ForInStep.yield acc') →
      Id.run (forIn (x :: xs) acc f) = Id.run (forIn xs acc' f) := fun _ _ _ _ _ hf => by
    simp only [List.forIn_cons, hf, Id.run, Pure.pure, bind, Bind.bind]
  have hfor : ∀ (s n : Nat) (acc : BitVec 64), s + n ≤ 64 →
      ∀ i < 64,
        (Id.run (forIn (List.range' s n 1) acc fun k a =>
          if v.getLsbD k then Pure.pure (ForInStep.yield (a ||| (BitVec.ofNat 64 1 <<< (63 - k))))
          else Pure.pure (ForInStep.yield a))).getLsbD i =
        (acc.getLsbD i || (decide (s ≤ 63 - i ∧ 63 - i < s + n) && v.getLsbD (63 - i))) := by
    intro s n; induction n generalizing s with
    | zero =>
      intro acc _ i _
      have hno : ¬ (s ≤ 63 - i ∧ 63 - i < s + 0) := by omega
      simp only [List.range'_zero, List.forIn_nil, Id.run, Pure.pure,
        hno, decide_false, Bool.false_and, Bool.or_false]
    | succ n ih =>
      intro acc hsn i hi
      rw [List.range'_succ]
      cases hb : v.getLsbD s with
      | false =>
        rw [hcons s _ acc acc _ (by simp only [hb, Bool.false_eq_true, ↓reduceIte]),
            ih (s + 1) acc (by omega) i hi]
        by_cases hsi : 63 - i = s
        · rw [hsi, hb]
          have h1 : ¬ (s + 1 ≤ s ∧ s < s + 1 + n) := by omega
          simp [h1]
        · have hiff : (s + 1 ≤ 63 - i ∧ 63 - i < s + 1 + n) ↔
              (s ≤ 63 - i ∧ 63 - i < s + (n + 1)) := by omega
          simp [hiff]
      | true =>
        rw [hcons s _ acc (acc ||| (BitVec.ofNat 64 1 <<< (63 - s))) _ (by simp only [hb, ↓reduceIte]),
            ih (s + 1) (acc ||| (BitVec.ofNat 64 1 <<< (63 - s))) (by omega) i hi]
        rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
        have h1bit : ∀ m : Nat, (BitVec.ofNat 64 1).getLsbD m = decide (m = 0) := fun m => by
          cases m with
          | zero => rfl
          | succ d =>
            rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
            have hpow : 1 < 2 ^ (d + 1) := by
              have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) (show 1 ≤ d + 1 by omega); omega
            simp [Nat.div_eq_of_lt hpow]
        rw [h1bit]
        by_cases hsi : 63 - i = s
        · have hge : ¬ i < 63 - s := by omega
          have hz : i - (63 - s) = 0 := by omega
          have hin : s ≤ s ∧ s < s + (n + 1) := by omega
          rw [hz, hsi, hb]
          simp [hi, hge, hin]
        · by_cases hlt : i < 63 - s
          · have hiff : (s + 1 ≤ 63 - i ∧ 63 - i < s + 1 + n) ↔ (s ≤ 63 - i ∧ 63 - i < s + (n + 1)) := by omega
            simp [hi, hlt, hiff]
          · have hnz : i - (63 - s) ≠ 0 := by omega
            have hiff : (s + 1 ≤ 63 - i ∧ 63 - i < s + 1 + n) ↔ (s ≤ 63 - i ∧ 63 - i < s + (n + 1)) := by omega
            simp [hi, hlt, hnz, hiff]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [ProofLib.V4.bvRbit_getLsbD v hi]
  have hr : Pure.rbit64 v =
      Id.run (forIn (List.range' 0 64 1) 0#64 fun k a =>
        if v.getLsbD k then Pure.pure (ForInStep.yield (a ||| (BitVec.ofNat 64 1 <<< (63 - k))))
        else Pure.pure (ForInStep.yield a)) := by
    unfold Pure.rbit64
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', bind_pure]
    rfl
  rw [hr, hfor 0 64 0#64 (by omega) i hi]
  simp [show 0 ≤ 63 - i ∧ 63 - i < 0 + 64 by omega]

private theorem bvClz_bvRbit_expandHighBitMask_shr3 (m8 : BitVec 8) :
    BitVec.ofNat 64 (ProofLib.V4.bvClz (ProofLib.V4.bvRbit (Pure.expandHighBitMask m8))) >>> 3 =
      BitVec.ofNat 64 (Pure.lowestSetBit8 m8) := by
  rw [bvRbit_eq_rbit64, bvClz_eq_clz64, Pure.clz64_rbit64_expandHighBitMask_shr3]

private theorem bvClz_bvRbit_expandByteMask_shr3 (m8 : BitVec 8) :
    BitVec.ofNat 64 (ProofLib.V4.bvClz (ProofLib.V4.bvRbit (Pure.expandByteMask m8))) >>> 3 =
      BitVec.ofNat 64 (Pure.lowestSetBit8 m8) := by
  rw [bvRbit_eq_rbit64, bvClz_eq_clz64, Pure.clz64_rbit64_expandByteMask_shr3]

private theorem packMask8_congr {p q : Nat → Bool} (h : ∀ i < 8, p i = q i) :
    Pure.packMask8 p = Pure.packMask8 q := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [Pure.packMask8_getLsbD p hi, Pure.packMask8_getLsbD q hi, h i hi]

/-! ## 2. Ownership Open/Close, Bucket Focusing, & V5 `MidBlockCtx` Helpers -/

private abbrev noKeyInGroup (entries : List BucketEntry) (k pos : Nat) (key : BitVec 64) : Prop :=
  ∀ l < 8, groupLaneByte entries pos l = h2Tag key →
    ∀ val, entries[(pos + l) % (2 ^ k)]? ≠ some (.full key val)

private abbrev ctrlBytesOf (k : Nat) (entries : List BucketEntry) : List (BitVec 8) :=
  mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte)

private def specialMaskOf (entries : List BucketEntry) (pos : Nat) : BitVec 8 :=
  Pure.packMask8 (fun i => (groupLaneByte entries pos i).getLsbD 7)

private abbrev h2DupVec (key : BitVec 64) : BitVec 128 :=
  Arm64.mapSimdLanes false 8 0#128 (fun _ => ((h2Tag key).zeroExtend 64).zeroExtend 128 &&& 0xff#128)

/-- Candidate-slot invariant tracking `(candFlag, candIdxVal)` across probe groups `0..step-1`. -/
private def InsertCandInv (entries : List BucketEntry) (key : BitVec 64) (k step : Nat)
    (candFlag : BitVec 64) (candIdxVal : ProofLib.V4.Val) : Prop :=
  candFlag = 0#64 ∨
  (candFlag = 1#64 ∧
    ∃ candIdx s₀ l₀ : Nat,
      candIdx < 2 ^ k ∧
      candIdxVal = .int .w64 (BitVec.ofNat 64 candIdx) ∧
      s₀ < step ∧ l₀ < 8 ∧
      (probeGroupPos (fxHash key) (2 ^ k) s₀ + l₀) % (2 ^ k) = candIdx ∧
      (groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) s₀) l₀).getLsbD 7 = true)

private abbrev InsertCtx := MidBlockCtx ProofLib.Arm64.V4.arm64V4Arch .erased

private abbrev wpInsertBlk (c : InsertCtx) (blk : ProofLib.V4.BlockId)
    (args : List ProofLib.V4.Val) : SepProp :=
  ProofLib.V4.wpBlockTerm (progArch ProofLib.Arm64.V4.arm64V4Arch .erased c.prog c.ext c.cfg c.onExit)
    .erased c.ext c.cfg hbInsert_l2 c.ab c.post c.tailPost c.onExit blk args

private theorem u64MapOwn_open (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (entries : List BucketEntry) (m : CliMap) :
    U64MapOwn block mapPtr entries m ⊢
      ∃ₛ h : RawMapHdr,
        ⌜mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
          SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧ RefinesAssocMap entries m⌝ ∗
        ptsToU64 mapPtr .full h.ctrl ∗
        ptsToU64 (mapPtr + 8#64) .full h.bucketMask ∗
        ptsToU64 (mapPtr + 16#64) .full h.growthLeft ∗
        ptsToU64 (mapPtr + 24#64) .full h.items ∗
        TableBackingOwn block h entries := by
  unfold U64MapOwn rawMapHdrOwn
  ipm enter
  ipm have exists h, [pure hp, [hc, hb, hg, hi], hBack] from hyp H
  ipm goal exists h
  ipm goal split left []
  · ipm goal pure; exact hp
  · ipm frame

private theorem rawMapHdrOwn_open (mapPtr : BitVec 64) (h : RawMapHdr) :
    rawMapHdrOwn mapPtr .full h ⊢
      ptsToU64 mapPtr .full h.ctrl ∗
      ptsToU64 (mapPtr + 8#64) .full h.bucketMask ∗
      ptsToU64 (mapPtr + 16#64) .full h.growthLeft ∗
      ptsToU64 (mapPtr + 24#64) .full h.items := by
  unfold rawMapHdrOwn
  ipm enter
  ipm frame

private theorem u64MapOwn_close (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (entries : List BucketEntry) (m : CliMap) (h : RawMapHdr)
    (hp : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
      SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧ RefinesAssocMap entries m) :
    (ptsToU64 mapPtr .full h.ctrl ∗
     ptsToU64 (mapPtr + 8#64) .full h.bucketMask ∗
     ptsToU64 (mapPtr + 16#64) .full h.growthLeft ∗
     ptsToU64 (mapPtr + 24#64) .full h.items ∗
     TableBackingOwn block h entries) ⊢
      U64MapOwn block mapPtr entries m := by
  unfold U64MapOwn rawMapHdrOwn
  ipm enter
  ipm goal exists h
  ipm goal split left []
  · ipm goal pure; exact hp
  · ipm frame

private theorem tableBackingOwn_allocated (block : BitVec 64 → Nat → SepProp) (h : RawMapHdr)
    (entries : List BucketEntry) {k : Nat} (hlen : entries.length = 2 ^ k) :
    TableBackingOwn block h entries ⊢
      ⌜h.bucketMask = BitVec.ofNat 64 (2 ^ k - 1) ∧
        h.growthLeft = BitVec.ofNat 64 h.growthLeft.toNat ∧
        h.items = BitVec.ofNat 64 h.items.toNat ∧
        h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k) ≠ 0#64 ∧
        (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat % 16 = 0 ∧
        h.ctrl.toNat = (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat + 16 * 2 ^ k ∧
        (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat +
          tableAllocBytes (2 ^ k) ≤ USER_VA_LIMIT ∧
        (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat +
          tableAllocBytes (2 ^ k) ≤ 2 ^ 64⌝ ∗
      block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)) (tableAllocBytes (2 ^ k)) ∗
      TableBucketsOwn h.ctrl entries ∗
      ptsTo h.ctrl .full (ctrlBytesOf k entries) := by
  have hne : entries.isEmpty = false := by
    cases entries with
    | nil => have := Nat.two_pow_pos k; simp at hlen; omega
    | cons _ _ => rfl
  unfold TableBackingOwn
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hlen]
  ipm enter as [pure hbp, hBlk, hBkt, hCtrl]
  ipm goal split left []
  · ipm goal pure; exact hbp
  · ipm frame

private theorem tableBackingOwn_close (block : BitVec 64 → Nat → SepProp)
    (h' : RawMapHdr) (entries' : List BucketEntry) {k : Nat}
    (hlen' : entries'.length = 2 ^ k)
    (hbp :
      h'.bucketMask = BitVec.ofNat 64 (2 ^ k - 1) ∧
      h'.growthLeft = BitVec.ofNat 64 h'.growthLeft.toNat ∧
      h'.items = BitVec.ofNat 64 h'.items.toNat ∧
      h'.ctrl - BitVec.ofNat 64 (16 * 2 ^ k) ≠ 0#64 ∧
      (h'.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat % 16 = 0 ∧
      h'.ctrl.toNat = (h'.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat + 16 * 2 ^ k ∧
      (h'.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat + tableAllocBytes (2 ^ k) ≤ USER_VA_LIMIT ∧
      (h'.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat + tableAllocBytes (2 ^ k) ≤ 2 ^ 64) :
    (block (h'.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)) (tableAllocBytes (2 ^ k)) ∗
     TableBucketsOwn h'.ctrl entries' ∗
     ptsTo h'.ctrl .full (ctrlBytesOf k entries')) ⊢
      TableBackingOwn block h' entries' := by
  have hne : entries'.isEmpty = false := by
    cases entries' with
    | nil => have := Nat.two_pow_pos k; simp at hlen'; omega
    | cons _ _ => rfl
  unfold TableBackingOwn
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hlen']
  ipm enter
  ipm goal split left []
  · ipm goal pure; exact hbp
  · ipm frame

private theorem tableBucketsOwn_focus_full (ctrl : BitVec 64) (entries : List BucketEntry)
    {idx : Nat} {k' v' : BitVec 64}
    (hidx : idx < entries.length) (hget : entries[idx]? = some (.full k' v')) :
    TableBucketsOwn ctrl entries ⊢
      ptsToU64 (bucketSlotAddr ctrl idx) .full k' ∗
      ptsToU64 (bucketSlotAddr ctrl idx + 8#64) .full v' ∗
      TableBucketsHole ctrl entries idx entries.length := by
  have hval : entries[idx]'hidx = .full k' v' :=
    Option.some.inj ((List.getElem?_eq_getElem hidx).symm.trans hget)
  have hf := tableBucketsOwn_focus ctrl entries hidx
  rw [hval] at hf
  dsimp only [BucketSlotOwn] at hf
  have hsp : ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 k' ++ leBytes64 v') =
      (ptsToU64 (bucketSlotAddr ctrl idx) .full k' ∗
       ptsToU64 (bucketSlotAddr ctrl idx + 8#64) .full v') := by
    unfold ptsToU64
    rw [ptsTo_append (by simp [leBytes64])]; rfl
  rw [hf, hsp]
  sep_perm

private theorem tableBucketsOwn_unfocus_full (ctrl : BitVec 64) (entries : List BucketEntry)
    {idx : Nat} (k' v' : BitVec 64) (hidx : idx < entries.length) :
    (ptsToU64 (bucketSlotAddr ctrl idx) .full k' ∗
     ptsToU64 (bucketSlotAddr ctrl idx + 8#64) .full v' ∗
     TableBucketsHole ctrl entries idx entries.length) ⊢
      TableBucketsOwn ctrl (entries.set idx (.full k' v')) := by
  have hu := tableBucketsOwn_unfocus ctrl entries hidx (.full k' v')
  dsimp only [BucketSlotOwn] at hu
  have hsp : ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 k' ++ leBytes64 v') =
      (ptsToU64 (bucketSlotAddr ctrl idx) .full k' ∗
       ptsToU64 (bucketSlotAddr ctrl idx + 8#64) .full v') := by
    unfold ptsToU64
    rw [ptsTo_append (by simp [leBytes64])]; rfl
  rw [← hu, hsp]
  sep_perm

private theorem tableBucketsOwn_unfocus_same (ctrl : BitVec 64) (entries : List BucketEntry)
    {idx : Nat} {k' v' : BitVec 64}
    (hidx : idx < entries.length) (hget : entries[idx]? = some (.full k' v')) :
    (ptsToU64 (bucketSlotAddr ctrl idx) .full k' ∗
     ptsToU64 (bucketSlotAddr ctrl idx + 8#64) .full v' ∗
     TableBucketsHole ctrl entries idx entries.length) ⊢
      TableBucketsOwn ctrl entries := by
  have hval : entries[idx]'hidx = .full k' v' :=
    Option.some.inj ((List.getElem?_eq_getElem hidx).symm.trans hget)
  have hset : entries.set idx (.full k' v') = entries := by
    rw [← hval]; exact List.set_getElem_self hidx
  have h := tableBucketsOwn_unfocus_full ctrl entries k' v' hidx
  rwa [hset] at h

private theorem tableBucketsOwn_focus_special (ctrl : BitVec 64) (entries : List BucketEntry)
    {idx : Nat} (hidx : idx < entries.length) (hspec : (entries[idx]'hidx).isSpecial = true) :
    TableBucketsOwn ctrl entries ⊢
      ptsToUninit (bucketSlotAddr ctrl idx) 16 ∗
      TableBucketsHole ctrl entries idx entries.length := by
  have hf := tableBucketsOwn_focus ctrl entries hidx
  have hun : BucketSlotOwn (bucketSlotAddr ctrl idx) (entries[idx]'hidx) =
      ptsToUninit (bucketSlotAddr ctrl idx) 16 := by
    cases he : entries[idx]'hidx with
    | empty => rfl
    | deleted => rfl
    | full _ _ => rw [he] at hspec; exact Bool.noConfusion hspec
  rw [hf, hun]
  exact Entails.rfl

/-! ## 3. Commit Tails (`Blk 14` Vacant Write, `Blk 13` + `Blk 17` Entry) -/

/-- Vacant-slot commit tail (`Blk 14` → `Blk 15` → `ret`): writes primary and mirror `h2Tag` bytes,
    writes `(key, val)` to the vacant bucket slot, updates `(growthLeft, items)`, and returns `0`. -/
private theorem hb_insert_blk14 (c : InsertCtx) {Frame : SepProp}
    (mapPtr ctrl key val h₁_gl h₁_items oldByte64 : BitVec 64)
    (k idx : Nat) (entries₁ : List BucketEntry)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hlen : entries₁.length = 2 ^ k) (hidx : idx < 2 ^ k)
    (hspec : (entries₁[idx]'(by omega)).isSpecial = true)
    (hret : ∀ ret1 : BitVec 64,
      (ptsToU64 (mapPtr + 16#64) .full (h₁_gl - (oldByte64 &&& 1#64)) ∗
       ptsToU64 (mapPtr + 24#64) .full (h₁_items + 1#64) ∗
       TableBucketsOwn ctrl (entries₁.set idx (.full key val)) ∗
       ptsTo ctrl .full (ctrlBytesOf k (entries₁.set idx (.full key val))) ∗ Frame) ⊢
        c.post [.int .w64 0#64, .int .w64 ret1]) :
    (ptsToU64 (mapPtr + 16#64) .full h₁_gl ∗
     ptsToU64 (mapPtr + 24#64) .full h₁_items ∗
     TableBucketsOwn ctrl entries₁ ∗
     ptsTo ctrl .full (ctrlBytesOf k entries₁) ∗ Frame) ⊢
      wpInsertBlk c 14
        [.int .w64 mapPtr, .int .w64 key, .int .w64 val, .int .w64 (BitVec.ofNat 64 idx),
         .int .w64 ((h2Tag key).zeroExtend 64), .int .w64 ctrl,
         .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)), .int .w64 oldByte64] := by
  have hpow : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have hclen : (ctrlBytesOf k entries₁).length = 2 ^ k + 8 :=
    mirrorCtrlBytes_length (by rw [List.length_map, hlen]) (pow2_shape hk2)
  have hmir_addr := mirror_ctrl_addr_eq ctrl (idx := idx) hk30
  have hslot_addr := inner_slot_addr_eq ctrl (show idx < 2 ^ 30 by omega)
  have hctrl_after :
      ((ctrlBytesOf k entries₁).set idx (h2Tag key)).set
        (mirrorWriteOffset (2 ^ k) idx) (h2Tag key) =
        ctrlBytesOf k (entries₁.set idx (.full key val)) := by
    dsimp only [ctrlBytesOf]
    rw [setCtrl_mirrorCtrlBytes (h2Tag key) hk2 hk30 (by simp [hlen]) hidx, List.map_set]
    rfl
  have hmOff_lt : mirrorWriteOffset (2 ^ k) idx < ((ctrlBytesOf k entries₁).set idx (h2Tag key)).length := by
    rw [List.length_set, hclen]; exact mirrorWriteOffset_lt hk30
  ipm enter as [hGl, hItems, hBkt, hCtrl, hFrame]
  ipm have [hSlotUninit, hHole] consuming hBkt by
    tableBucketsOwn_focus_special ctrl entries₁ (by omega) hspec
  ipm exit
  prog_enter
  prog_steps_block
  rw [list_take_append_drop_eq_set _ (by rw [hclen]; omega), hmir_addr]
  prog_steps_block
  rw [list_take_append_drop_eq_set _ hmOff_lt, hctrl_after, hslot_addr]
  prog_steps_block
  prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE]
  refine Entails.trans ?_ (hret key)
  ipm enter as [hItems', hGl', hV', hK', hCtrl', _hemp, hFrame, hHole]
  ipm have hBkt' consuming [hK', hV', hHole] by
    tableBucketsOwn_unfocus_full ctrl entries₁ (idx := idx) key val (by omega)
  ipm frame!

/-- Vacant-slot entry (`Blk 13`, plus `buckets = 4` padding fallback `Blk 17`) dispatching into
    `hb_insert_blk14`. -/
private theorem hb_insert_blk13 (c : InsertCtx) {Frame : SepProp}
    (mapPtr ctrl key val h₁_gl h₁_items : BitVec 64)
    (k candIdx s₀ l₀ : Nat) (entries₁ : List BucketEntry)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hlen : entries₁.length = 2 ^ k)
    (hcand_lt : candIdx < 2 ^ k) (hs₀_lt : s₀ < 2 ^ k) (hl₀_lt : l₀ < 8)
    (hcand_eq : (probeGroupPos (fxHash key) (2 ^ k) s₀ + l₀) % (2 ^ k) = candIdx)
    (hl₀_spec : (groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s₀) l₀).getLsbD 7 = true)
    (hprev_s₀ : ∀ s l : Nat, s < s₀ → l < 8 →
      groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY)
    (hinv : SwissTableInv entries₁ h₁_gl.toNat h₁_items.toNat)
    (hcommit : ∀ (idx : Nat) (hidx : idx < 2 ^ k) (oldByte64 ret1 : BitVec 64),
      (entries₁[idx]'(by omega)).isSpecial = true →
      (oldByte64 &&& 1#64 = if entries₁[idx]'(by omega) = .empty then 1#64 else 0#64) →
      (entries₁.length = 4 ∨
        ∃ step lane : Nat,
          step < entries₁.length ∧ lane < 8 ∧
          (probeGroupPos (fxHash key) entries₁.length step + lane) % entries₁.length = idx ∧
          (∀ s l : Nat, s < step → l < 8 →
            groupLaneByte entries₁ (probeGroupPos (fxHash key) entries₁.length s) l ≠ TAG_EMPTY)) →
      (ptsToU64 (mapPtr + 16#64) .full (h₁_gl - (oldByte64 &&& 1#64)) ∗
       ptsToU64 (mapPtr + 24#64) .full (h₁_items + 1#64) ∗
       TableBucketsOwn ctrl (entries₁.set idx (.full key val)) ∗
       ptsTo ctrl .full (ctrlBytesOf k (entries₁.set idx (.full key val))) ∗ Frame) ⊢
        c.post [.int .w64 0#64, .int .w64 ret1]) :
    (ptsToU64 (mapPtr + 16#64) .full h₁_gl ∗
     ptsToU64 (mapPtr + 24#64) .full h₁_items ∗
     TableBucketsOwn ctrl entries₁ ∗
     ptsTo ctrl .full (ctrlBytesOf k entries₁) ∗ Frame) ⊢
      wpInsertBlk c 13
        [.int .w64 mapPtr, .int .w64 key, .int .w64 val,
         .int .w64 (BitVec.ofNat 64 candIdx), .int .w64 ((h2Tag key).zeroExtend 64),
         .int .w64 ctrl, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1))] := by
  have hclen : (ctrlBytesOf k entries₁).length = 2 ^ k + 8 :=
    mirrorCtrlBytes_length (by rw [List.length_map, hlen]) (pow2_shape hk2)
  have hb_cand : (ctrlBytesOf k entries₁)[candIdx]'(by rw [hclen]; omega) =
      (entries₁[candIdx]'(by omega)).ctrlByte :=
    mirrorCtrlBytes_getElem_primary_ins hk2 hlen hcand_lt
  prog_enter
  prog_steps_block
  split
  · -- `tbz w12, #31`: `(entries₁[candIdx]).isSpecial = false`, forcing `k = 2` fallback (`Blk 17`)
    rename_i hbr
    have hnot_spec : (entries₁[candIdx]'(by omega)).isSpecial = false := by
      have hbit : (((entries₁[candIdx]'(by omega)).ctrlByte.signExtend 32).zeroExtend 64).getLsbD 31 =
          (entries₁[candIdx]'(by omega)).isSpecial := by
        rw [signExtend32_zeroExtend64_getLsbD_31, ctrlByte_getLsbD_7]
      cases h : (entries₁[candIdx]'(by omega)).isSpecial
      · rfl
      · exfalso
        have h31 : (((ctrlBytesOf k entries₁)[candIdx]'(by rw [hclen]; omega)).signExtend 32).zeroExtend 64 &&&
            0x80000000#64 ≠ 0#64 := by
          intro h0
          have hb0 := congrArg (fun x : BitVec 64 => x.getLsbD 31) h0
          rw [hb_cand, BitVec.getLsbD_and, hbit, h] at hb0
          simp at hb0
        exact h31 (eq_of_beq hbr)
    have hk_eq2 : k = 2 := by
      apply Classical.byContradiction
      intro hne2
      have hk3 : 3 ≤ k := by omega
      have hb8 : 8 ≤ entries₁.length := by
        rw [hlen]; exact Nat.pow_le_pow_right (by decide : 0 < 2) hk3
      have hgl := groupLaneByte_of_ge_eight
        (pos := probeGroupPos (fxHash key) (2 ^ k) s₀) (lane := l₀) hb8
      simp only [hlen, hcand_eq] at hgl
      rw [hgl, ctrlByte_getLsbD_7] at hl₀_spec
      rw [hl₀_spec] at hnot_spec
      exact Bool.noConfusion hnot_spec
    have hb4 : entries₁.length = 4 := by rw [hlen, hk_eq2]
    let m8_0 := specialMaskOf entries₁ 0
    let fbIdx := lowestSetBit8 m8_0
    obtain ⟨hlt4, hspec4⟩ := four_fallback_slot_spec hinv hb4
    have hfb_lt : fbIdx < 2 ^ k := by rw [hk_eq2]; exact hlt4
    have hw0 : Arm64.word64OfBytesLE (((ctrlBytesOf k entries₁).drop 0).take ProofLib.V4.MemW.w64.bytes) 0 =
        leWord64 (ctrlBytesOf k entries₁) 0 :=
      word64OfBytesLE_take_drop (by rw [hclen]; omega)
    have hlane0 : ∀ l < 8,
        Pure.byteLane64 (leWord64 (ctrlBytesOf k entries₁) 0) l =
          groupLaneByte entries₁ 0 l := fun l hl => by
      have h := byteLane64_leWord64_mirrorCtrlBytes
        (entries := entries₁) (pos := 0) (by rw [hlen]; exact pow2_shape hk2)
        (by rw [hlen]; exact Nat.two_pow_pos k) hl
      rwa [hlen] at h
    have hfb_bv :
        BitVec.ofNat 64 (ProofLib.V4.bvClz (ProofLib.V4.bvRbit
          ((Arm64.mapSimdLanes false 8 ((leWord64 (ctrlBytesOf k entries₁) 0).zeroExtend 128)
            (fun a => if a.getLsbD 7 then 0xff#128 else 0#128)).truncate 64))) >>> 3 =
          BitVec.ofNat 64 fbIdx := by
      rw [cmltZero8b_eq, Pure.truncate64_zeroExtend128,
          packMask8_congr (q := fun i => (groupLaneByte entries₁ 0 i).getLsbD 7)
            (fun i hi => by rw [hlane0 i hi]),
          bvClz_bvRbit_expandByteMask_shr3]
      rfl
    have hb_fb : (ctrlBytesOf k entries₁)[fbIdx]'(by rw [hclen]; omega) =
        (entries₁[fbIdx]'(by omega)).ctrlByte :=
      mirrorCtrlBytes_getElem_primary_ins hk2 hlen hfb_lt
    prog_steps_block
    rw [hw0, hfb_bv]
    prog_steps_block
    rw [hb_fb]
    have hx12_fb :
        ((entries₁[fbIdx]'(by omega)).ctrlByte).zeroExtend 64 &&& 1#64 =
          if entries₁[fbIdx]'(by omega) = .empty then 1#64 else 0#64 :=
      special_zeroExtend_and_one hspec4
    exact hb_insert_blk14 c mapPtr ctrl key val h₁_gl h₁_items _ k fbIdx entries₁
      hk2 hk30 hlen hfb_lt hspec4
      (fun ret1 => hcommit fbIdx hfb_lt _ ret1 hspec4 hx12_fb (Or.inl hb4))
  · -- Not taken: `(entries₁[candIdx]).isSpecial = true`, jump directly to `Blk 14`
    rename_i hbr
    have hspec_cand : (entries₁[candIdx]'(by omega)).isSpecial = true := by
      have hbit : (((entries₁[candIdx]'(by omega)).ctrlByte.signExtend 32).zeroExtend 64).getLsbD 31 =
          (entries₁[candIdx]'(by omega)).isSpecial := by
        rw [signExtend32_zeroExtend64_getLsbD_31, ctrlByte_getLsbD_7]
      cases h : (entries₁[candIdx]'(by omega)).isSpecial
      · exfalso
        apply hbr
        rw [beq_iff_eq]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [hb_cand, BitVec.getLsbD_and]
        by_cases h31 : i = 31
        · subst h31; rw [hbit, h]; simp
        · have h0 : (0x80000000#64 : BitVec 64).getLsbD i = false := by
            have : (0x80000000#64 : BitVec 64) = 1#64 <<< 31 := rfl
            rw [this, BitVec.getLsbD_shiftLeft]
            by_cases hlt : i < 31
            · simp [hlt]
            · have hne : i - 31 ≠ 0 := by omega
              have h1 : (1#64 : BitVec 64).getLsbD (i - 31) = false := by
                match hm : i - 31 with
                | 0 => exact absurd hm hne
                | d + 1 =>
                  rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
                  have hp : 1 < 2 ^ (d + 1) := by
                    have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) (show 1 ≤ d + 1 by omega); omega
                  simp [Nat.div_eq_of_lt hp]
              simp [hlt, h1]
          simp [h0]
      · rfl
    have hreach_cand :
        entries₁.length = 4 ∨
        ∃ step lane : Nat,
          step < entries₁.length ∧ lane < 8 ∧
          (probeGroupPos (fxHash key) entries₁.length step + lane) % entries₁.length = candIdx ∧
          (∀ s l : Nat, s < step → l < 8 →
            groupLaneByte entries₁ (probeGroupPos (fxHash key) entries₁.length s) l ≠ TAG_EMPTY) := by
      right
      refine ⟨s₀, l₀, by rw [hlen]; exact hs₀_lt, hl₀_lt, ?_, ?_⟩
      · simpa only [hlen] using hcand_eq
      · intro s l hs hl; simpa only [hlen] using hprev_s₀ s l hs hl
    rw [hb_cand]
    exact hb_insert_blk14 c mapPtr ctrl key val h₁_gl h₁_items _ k candIdx entries₁
      hk2 hk30 hlen hcand_lt hspec_cand
      (fun ret1 => hcommit candIdx hcand_lt _ ret1 hspec_cand
        (special_signExtend_and_one hspec_cand) hreach_cand)

/-! ## 4. V5 Inner & Outer NEON Probe Loops (Structural Recursion) -/

/-- Inner key-comparison loop (`Blk 3..4`): iterates set bits of `m8`, overwriting in place via
    `Blk 12 → Blk 15` on key hit or continuing to `hblock5` (`Blk 5`) on miss. -/
private theorem hb_insert_inner_loop (c : InsertCtx) {Frame : SepProp}
    (mapPtr ctrl key val candFlag step8 : BitVec 64) (candIdxVal : ProofLib.V4.Val)
    (w128 : BitVec 128)
    (k pos : Nat) (entries₁ : List BucketEntry) (mapM : CliMap)
    (hk30 : k ≤ 30) (hlen : entries₁.length = 2 ^ k) (hpos : pos < 2 ^ k)
    (href : RefinesAssocMap entries₁ mapM)
    (hret1 : ∀ (idx : Nat) (oldV : BitVec 64),
      idx < 2 ^ k → entries₁[idx]? = some (.full key oldV) →
      cliMapLookup key mapM = some oldV →
      (TableBucketsOwn ctrl (entries₁.set idx (.full key val)) ∗ Frame) ⊢
        c.post [.int .w64 1#64, .int .w64 oldV])
    (hblock5 : noKeyInGroup entries₁ k pos key →
      (TableBucketsOwn ctrl entries₁ ∗ Frame) ⊢
        wpInsertBlk c 5
          [.int .w64 mapPtr, .int .w64 key, .int .w64 val, candIdxVal,
           .int .w64 ((h2Tag key).zeroExtend 64), .int .w64 ctrl,
           .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)), .int .w64 step8,
           .int .w64 candFlag, .v128 (h2DupVec key),
           .v128 0xffffffffffffffffffffffffffffffff#128,
           .int .w64 (BitVec.ofNat 64 pos), .v128 w128]) :
    ∀ (cnt : Nat) (m8 : BitVec 8),
      m8.toNat ≤ cnt → m8 ≠ 0#8 →
      (∀ l < 8, m8.getLsbD l = true → groupLaneByte entries₁ pos l = h2Tag key) →
      (∀ l < 8, groupLaneByte entries₁ pos l = h2Tag key → m8.getLsbD l = false →
        ∀ v', entries₁[(pos + l) % (2 ^ k)]? ≠ some (.full key v')) →
      (TableBucketsOwn ctrl entries₁ ∗ Frame) ⊢
        wpInsertBlk c 3
          [.int .w64 mapPtr, .int .w64 key, .int .w64 val, candIdxVal,
           .int .w64 ((h2Tag key).zeroExtend 64), .int .w64 ctrl,
           .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)), .int .w64 step8,
           .int .w64 candFlag, .v128 (h2DupVec key),
           .v128 0xffffffffffffffffffffffffffffffff#128,
           .int .w64 (BitVec.ofNat 64 pos), .v128 w128,
           .int .w64 (Pure.expandHighBitMask m8)]
  | 0, m8, hcnt, hm8_ne, _, _ =>
      absurd (BitVec.eq_of_toNat_eq (by have : (0#8 : BitVec 8).toNat = 0 := rfl; omega)) hm8_ne
  | cnt + 1, m8, hcnt, hm8_ne, hsub, hchecked => by
    obtain ⟨hlane_lt, hlane_set, _⟩ := Pure.lowestSetBit8_spec hm8_ne
    let lane := Pure.lowestSetBit8 m8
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
    have hkey_addr := inner_slot_addr_eq ctrl (show idx < 2 ^ 30 by omega)
    ipm enter as [hBkt, hFrame]
    ipm have [hK, hV, hHole] consuming hBkt by
      tableBucketsOwn_focus_full ctrl entries₁ (by omega) hget
    ipm exit
    prog_enter
    prog_steps_block
    rw [bvClz_bvRbit_expandHighBitMask_shr3, hidx_bv, hkey_addr]
    prog_steps_block
    split
    · -- Key hit (`Blk 12` → `Blk 15` → `ret`)
      rename_i hbr
      have heq : key = k' := eq_of_beq hbr
      subst heq
      have hlook : cliMapLookup key mapM = some v' := by
        rw [← assocLookup_eq_cliMapLookup]
        exact (href.2.2 key v').mpr ⟨idx, hget⟩
      have _hval_addr := inner_val_addr_eq ctrl (show idx < 2 ^ 30 by omega)
      prog_steps_block
      prog_steps_block
      refine Entails.trans ?_ (hret1 idx v' hidx_lt hget hlook)
      ipm enter as [hV, _hemp, [hFrame, hK], hHole]
      ipm have hBkt' consuming [hK, hV, hHole] by
        tableBucketsOwn_unfocus_full ctrl entries₁ (idx := idx) key val (by omega)
      ipm frame!
    · -- Key miss (`Blk 4`): clear lowest bit and loop (`Blk 3`) or exit (`Blk 5`)
      rename_i hbr
      have hne : key ≠ k' := fun he => hbr (beq_iff_eq.mpr he)
      ipm enter as [_hemp, [[hFrame, hK], hV], hHole]
      ipm have hBkt consuming [hK, hV, hHole] by
        tableBucketsOwn_unfocus_same ctrl entries₁ (by omega) hget
      ipm exit
      let m8' := (m8 - 1#8) &&& m8
      obtain ⟨hlt', hclr_bit⟩ := Pure.clearLowest8_spec hm8_ne
      have hchecked' : ∀ l < 8, groupLaneByte entries₁ pos l = h2Tag key → m8'.getLsbD l = false →
          ∀ v'', entries₁[(pos + l) % (2 ^ k)]? ≠ some (.full key v'') :=
        fun l hl hgl' hclr v'' hfull => by
          rw [hclr_bit l hl] at hclr
          by_cases hll : l = lane
          · subst hll; rw [hget] at hfull; cases hfull; exact hne rfl
          · simp at hclr
            exact hchecked l hl hgl' (hclr hll) v'' hfull
      prog_steps_block
      rw [Pure.clearLowest_expandHighBitMask]
      split
      · -- `m8' ≠ 0`: next set bit (`Blk 3`)
        rename_i hbr2
        have hm8'_ne : m8' ≠ 0#8 := fun h0 => by
          dsimp only [m8'] at h0
          rw [h0] at hbr2; exact absurd hbr2 (by decide)
        refine Entails.trans ?_ (hb_insert_inner_loop c mapPtr ctrl key val candFlag step8 candIdxVal w128
          k pos entries₁ mapM hk30 hlen hpos href hret1 hblock5 cnt m8' (by dsimp only [m8']; omega) hm8'_ne
          (fun l hl hset => by
            rw [hclr_bit l hl, Bool.and_eq_true] at hset
            exact hsub l hl hset.2)
          hchecked')
        ipm enter; ipm frame!
      · -- `m8' == 0`: exhausted (`Blk 5`)
        rename_i hbr2
        have hexp0 : Pure.expandHighBitMask m8' = 0#64 := by
          by_cases h : Pure.expandHighBitMask m8' = 0#64
          · exact h
          · exact absurd (bne_iff_ne.mpr h) hbr2
        have hm8'_zero : m8' = 0#8 := (Pure.expandHighBitMask_eq_zero_iff m8').mp hexp0
        refine Entails.trans ?_ (hblock5 fun l hl hgl' => hchecked' l hl hgl' (by rw [hm8'_zero]; simp))
        ipm enter; ipm frame!

/-- Block 8 (`TAG_EMPTY` check): if the current group contains `TAG_EMPTY`, dispatches to
    `hb_insert_blk13` (`Blk 13`) with `(candIdx, s₀, l₀)`; otherwise advances via `Blk 9 → Blk 11`. -/
private theorem hb_insert_blk8 (c : InsertCtx) {Frame : SepProp}
    (mapPtr ctrl key val h₁_gl h₁_items : BitVec 64)
    (k step candIdx s₀ l₀ : Nat) (entries₁ : List BucketEntry) (mapM : CliMap)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hlen : entries₁.length = 2 ^ k)
    (hstep : step < 2 ^ k)
    (hcand_lt : candIdx < 2 ^ k) (hs₀_le : s₀ ≤ step) (hl₀_lt : l₀ < 8)
    (hcand_eq : (probeGroupPos (fxHash key) (2 ^ k) s₀ + l₀) % (2 ^ k) = candIdx)
    (hl₀_spec : (groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s₀) l₀).getLsbD 7 = true)
    (hinv : SwissTableInv entries₁ h₁_gl.toNat h₁_items.toNat)
    (href : RefinesAssocMap entries₁ mapM)
    (hno_empty : ∀ s l : Nat, s < step → l < 8 →
      groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY)
    (hno_match_prev : ∀ s < step, noKeyInGroup entries₁ k (probeGroupPos (fxHash key) (2 ^ k) s) key)
    (hno_match_cur : noKeyInGroup entries₁ k (probeGroupPos (fxHash key) (2 ^ k) step) key)
    (hcommit : ∀ (idx : Nat) (hidx : idx < 2 ^ k) (oldByte64 ret1 : BitVec 64),
      cliMapLookup key mapM = none →
      (entries₁[idx]'(by omega)).isSpecial = true →
      (oldByte64 &&& 1#64 = if entries₁[idx]'(by omega) = .empty then 1#64 else 0#64) →
      (entries₁.length = 4 ∨
        ∃ s l : Nat,
          s < entries₁.length ∧ l < 8 ∧
          (probeGroupPos (fxHash key) entries₁.length s + l) % entries₁.length = idx ∧
          (∀ s' l' : Nat, s' < s → l' < 8 →
            groupLaneByte entries₁ (probeGroupPos (fxHash key) entries₁.length s') l' ≠ TAG_EMPTY)) →
      (ptsToU64 (mapPtr + 16#64) .full (h₁_gl - (oldByte64 &&& 1#64)) ∗
       ptsToU64 (mapPtr + 24#64) .full (h₁_items + 1#64) ∗
       TableBucketsOwn ctrl (entries₁.set idx (.full key val)) ∗
       ptsTo ctrl .full (ctrlBytesOf k (entries₁.set idx (.full key val))) ∗ Frame) ⊢
        c.post [.int .w64 0#64, .int .w64 ret1])
    (hnext :
      (∀ s l : Nat, s < step + 1 → l < 8 →
        groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY) →
      (∀ s < step + 1, noKeyInGroup entries₁ k (probeGroupPos (fxHash key) (2 ^ k) s) key) →
      (ptsToU64 (mapPtr + 16#64) .full h₁_gl ∗
       ptsToU64 (mapPtr + 24#64) .full h₁_items ∗
       TableBucketsOwn ctrl entries₁ ∗
       ptsTo ctrl .full (ctrlBytesOf k entries₁) ∗ Frame) ⊢
        wpInsertBlk c 2
          [.int .w64 mapPtr, .int .w64 key, .int .w64 val,
           .int .w64 (BitVec.ofNat 64 ((step + 1) * 8) +
             BitVec.ofNat 64 (probeGroupPos (fxHash key) (2 ^ k) step)),
           .int .w64 (BitVec.ofNat 64 candIdx),
           .int .w64 ((h2Tag key).zeroExtend 64), .int .w64 ctrl,
           .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)),
           .int .w64 (BitVec.ofNat 64 ((step + 1) * 8)), .int .w64 1#64,
           .v128 (h2DupVec key), .v128 0xffffffffffffffffffffffffffffffff#128]) :
    let pos := probeGroupPos (fxHash key) (2 ^ k) step
    let w := leWord64 (ctrlBytesOf k entries₁) pos
    (ptsToU64 (mapPtr + 16#64) .full h₁_gl ∗
     ptsToU64 (mapPtr + 24#64) .full h₁_items ∗
     TableBucketsOwn ctrl entries₁ ∗
     ptsTo ctrl .full (ctrlBytesOf k entries₁) ∗ Frame) ⊢
      wpInsertBlk c 8
        [.int .w64 mapPtr, .int .w64 key, .int .w64 val,
         .int .w64 (BitVec.ofNat 64 candIdx), .int .w64 ((h2Tag key).zeroExtend 64),
         .int .w64 ctrl, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)),
         .int .w64 (BitVec.ofNat 64 (step * 8)), .v128 (h2DupVec key),
         .v128 0xffffffffffffffffffffffffffffffff#128,
         .int .w64 (BitVec.ofNat 64 pos), .v128 (w.zeroExtend 128)] := by
  intro pos w
  have hpow_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have hpos_lt : pos < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hlane_eq : ∀ l < 8, Pure.byteLane64 w l = groupLaneByte entries₁ pos l := fun l hl => by
    have h := byteLane64_leWord64_mirrorCtrlBytes
      (entries := entries₁) (pos := pos) (by rw [hlen]; exact pow2_shape hk2) (by omega) hl
    rwa [hlen] at h
  let emptyMask8 := Pure.packMask8 (fun i => Pure.byteLane64 w i == TAG_EMPTY)
  prog_enter
  prog_steps_block
  rw [cmeq8b_allOnes_eq w, umaxv8b_foldl_eq_pure, umaxv_expandByteMask_tbnz]
  split
  · -- `emptyMask8 ≠ 0#8`: empty lane found, dispatch to `Blk 13`
    rename_i hbr
    have hempty_ne : emptyMask8 ≠ 0#8 := bne_iff_ne.mp hbr
    have ⟨emptyLane, hempty_lt, hempty_eq⟩ : ∃ l < 8, groupLaneByte entries₁ pos l = TAG_EMPTY :=
      Classical.byContradiction fun hnone_l => hempty_ne <|
        (Pure.packMask8_eq_zero_iff _).mpr fun l hl => by
          rw [hlane_eq l hl]
          exact beq_eq_false_iff_ne.mpr fun heq => hnone_l ⟨l, hl, heq⟩
    have hmiss : cliMapLookup key mapM = none :=
      cliMapLookup_none_of_probe_empty key hlen hinv href hempty_lt hempty_eq hno_empty
        (fun s l hs hl hgl val' =>
          if hlt : s < step then hno_match_prev s hlt l hl hgl val'
          else by
            have hse : s = step := by omega
            subst hse
            exact hno_match_cur l hl hgl val')
    exact hb_insert_blk13 c mapPtr ctrl key val h₁_gl h₁_items k candIdx s₀ l₀ entries₁
      hk2 hk30 hlen hcand_lt (by omega) hl₀_lt hcand_eq hl₀_spec
      (fun s l hs hl => hno_empty s l (by omega) hl) hinv
      (fun idx hidx oldB ret1 => hcommit idx hidx oldB ret1 hmiss)
  · -- `emptyMask8 == 0#8`: advance `Blk 9 → Blk 11 → Blk 2`
    rename_i hbr
    have hempty_zero : emptyMask8 = 0#8 := by
      by_cases h : emptyMask8 = 0#8
      · exact h
      · exact absurd (bne_iff_ne.mpr h) hbr
    have hno_empty_cur : ∀ l < 8, groupLaneByte entries₁ pos l ≠ TAG_EMPTY := fun l hl heq => by
      have hf0 := (Pure.packMask8_eq_zero_iff _).mp hempty_zero l hl
      rw [hlane_eq l hl, heq] at hf0
      exact absurd hf0 (by decide)
    have hno_empty' : ∀ s l : Nat, s < step + 1 → l < 8 →
        groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY :=
      fun s l hs hl =>
        if hlt : s < step then hno_empty s l hlt hl
        else by
          have hse : s = step := by omega
          subst hse
          exact hno_empty_cur l hl
    have hno_match' : ∀ s < step + 1,
        noKeyInGroup entries₁ k (probeGroupPos (fxHash key) (2 ^ k) s) key := fun s hs =>
      if hlt : s < step then hno_match_prev s hlt
      else by
        have hse : s = step := by omega
        subst hse
        exact hno_match_cur
    prog_steps_block
    prog_steps_block
    have hstep8 : BitVec.ofNat 64 (step * 8) + 8#64 = BitVec.ofNat 64 ((step + 1) * 8) :=
      BitVec.eq_of_toNat_eq (by
        have c8 : (8#64 : BitVec 64).toNat = 8 := rfl
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, c8]; omega)
    rw [hstep8]
    exact hnext hno_empty' hno_match'

/-- Special-slot tracker & empty check after inner key-match loop (`Blk 5..11`). -/
private theorem hb_insert_blk5 (c : InsertCtx) {Frame : SepProp}
    (mapPtr ctrl key val h₁_gl h₁_items candFlag : BitVec 64)
    (candIdxVal : ProofLib.V4.Val)
    (k step : Nat) (entries₁ : List BucketEntry) (mapM : CliMap)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hlen : entries₁.length = 2 ^ k)
    (hstep : step < 2 ^ k)
    (hinv : SwissTableInv entries₁ h₁_gl.toNat h₁_items.toNat)
    (href : RefinesAssocMap entries₁ mapM)
    (hno_empty : ∀ s l : Nat, s < step → l < 8 →
      groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY)
    (hno_match : ∀ s < step, noKeyInGroup entries₁ k (probeGroupPos (fxHash key) (2 ^ k) s) key)
    (hno_match_cur : noKeyInGroup entries₁ k (probeGroupPos (fxHash key) (2 ^ k) step) key)
    (hcand : InsertCandInv entries₁ key k step candFlag candIdxVal)
    (hcommit : ∀ (idx : Nat) (hidx : idx < 2 ^ k) (oldByte64 ret1 : BitVec 64),
      cliMapLookup key mapM = none →
      (entries₁[idx]'(by omega)).isSpecial = true →
      (oldByte64 &&& 1#64 = if entries₁[idx]'(by omega) = .empty then 1#64 else 0#64) →
      (entries₁.length = 4 ∨
        ∃ s l : Nat,
          s < entries₁.length ∧ l < 8 ∧
          (probeGroupPos (fxHash key) entries₁.length s + l) % entries₁.length = idx ∧
          (∀ s' l' : Nat, s' < s → l' < 8 →
            groupLaneByte entries₁ (probeGroupPos (fxHash key) entries₁.length s') l' ≠ TAG_EMPTY)) →
      (ptsToU64 (mapPtr + 16#64) .full (h₁_gl - (oldByte64 &&& 1#64)) ∗
       ptsToU64 (mapPtr + 24#64) .full (h₁_items + 1#64) ∗
       TableBucketsOwn ctrl (entries₁.set idx (.full key val)) ∗
       ptsTo ctrl .full (ctrlBytesOf k (entries₁.set idx (.full key val))) ∗ Frame) ⊢
        c.post [.int .w64 0#64, .int .w64 ret1])
    (hnext : ∀ (cf' : BitVec 64) (ci' : ProofLib.V4.Val),
      (∀ s l : Nat, s < step + 1 → l < 8 →
        groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY) →
      (∀ s < step + 1, noKeyInGroup entries₁ k (probeGroupPos (fxHash key) (2 ^ k) s) key) →
      InsertCandInv entries₁ key k (step + 1) cf' ci' →
      (ptsToU64 (mapPtr + 16#64) .full h₁_gl ∗
       ptsToU64 (mapPtr + 24#64) .full h₁_items ∗
       TableBucketsOwn ctrl entries₁ ∗
       ptsTo ctrl .full (ctrlBytesOf k entries₁) ∗ Frame) ⊢
        wpInsertBlk c 2
          [.int .w64 mapPtr, .int .w64 key, .int .w64 val,
           .int .w64 (BitVec.ofNat 64 ((step + 1) * 8) +
             BitVec.ofNat 64 (probeGroupPos (fxHash key) (2 ^ k) step)),
           ci', .int .w64 ((h2Tag key).zeroExtend 64), .int .w64 ctrl,
           .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)),
           .int .w64 (BitVec.ofNat 64 ((step + 1) * 8)), .int .w64 cf',
           .v128 (h2DupVec key), .v128 0xffffffffffffffffffffffffffffffff#128]) :
    let pos := probeGroupPos (fxHash key) (2 ^ k) step
    let w := leWord64 (ctrlBytesOf k entries₁) pos
    (TableBucketsOwn ctrl entries₁ ∗
      (ptsToU64 (mapPtr + 16#64) .full h₁_gl ∗
       ptsToU64 (mapPtr + 24#64) .full h₁_items ∗
       ptsTo ctrl .full (ctrlBytesOf k entries₁) ∗ Frame)) ⊢
      wpInsertBlk c 5
        [.int .w64 mapPtr, .int .w64 key, .int .w64 val, candIdxVal,
         .int .w64 ((h2Tag key).zeroExtend 64), .int .w64 ctrl,
         .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)), .int .w64 (BitVec.ofNat 64 (step * 8)),
         .int .w64 candFlag, .v128 (h2DupVec key),
         .v128 0xffffffffffffffffffffffffffffffff#128,
         .int .w64 (BitVec.ofNat 64 pos), .v128 (w.zeroExtend 128)] := by
  intro pos w
  have hpow_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have hpos_lt : pos < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hlane_eq : ∀ l < 8, Pure.byteLane64 w l = groupLaneByte entries₁ pos l := fun l hl => by
    have h := byteLane64_leWord64_mirrorCtrlBytes
      (entries := entries₁) (pos := pos) (by rw [hlen]; exact pow2_shape hk2) (by omega) hl
    rwa [hlen] at h
  have hstep8 : BitVec.ofNat 64 (step * 8) + 8#64 = BitVec.ofNat 64 ((step + 1) * 8) :=
    BitVec.eq_of_toNat_eq (by
      have c8 : (8#64 : BitVec 64).toNat = 8 := rfl
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, c8]; omega)
  refine Entails.trans (show
      (TableBucketsOwn ctrl entries₁ ∗
        (ptsToU64 (mapPtr + 16#64) .full h₁_gl ∗
         ptsToU64 (mapPtr + 24#64) .full h₁_items ∗
         ptsTo ctrl .full (ctrlBytesOf k entries₁) ∗ Frame)) ⊢
      (ptsToU64 (mapPtr + 16#64) .full h₁_gl ∗
        ptsToU64 (mapPtr + 24#64) .full h₁_items ∗
        TableBucketsOwn ctrl entries₁ ∗
        ptsTo ctrl .full (ctrlBytesOf k entries₁) ∗ Frame) by sep_perm) ?_
  prog_enter
  prog_steps_block
  split
  · -- `candFlag == 1`: already have special-slot candidate, jump to `Blk 8`
    rename_i hbr
    have hcf1 : candFlag = 1#64 := eq_of_beq hbr
    rcases hcand with hcf0 | ⟨_, candIdx, s₀, l₀, hcand_lt, hcand_bv, hs₀_lt, hl₀_lt, hcand_eq, hl₀_spec⟩
    · rw [hcf0] at hcf1; cases hcf1
    · subst hcand_bv
      exact hb_insert_blk8 c mapPtr ctrl key val h₁_gl h₁_items k step candIdx s₀ l₀
        entries₁ mapM hk2 hk30 hlen hstep hcand_lt (by omega) hl₀_lt hcand_eq hl₀_spec
        hinv href hno_empty hno_match hno_match_cur hcommit
        (fun hne' hnm' => hnext 1#64 (.int .w64 (BitVec.ofNat 64 candIdx)) hne' hnm'
          (Or.inr ⟨rfl, candIdx, s₀, l₀, hcand_lt, rfl, by omega, hl₀_lt, hcand_eq, hl₀_spec⟩))
  · -- `candFlag ≠ 1`: inspect `cmltZero8b` (`Blk 6`)
    rename_i _
    let m8 := specialMaskOf entries₁ pos
    have hcmlt_eq :
        (Arm64.mapSimdLanes false 8 (w.zeroExtend 128)
          (fun a => if a.getLsbD 7 then 0xff#128 else 0#128)).truncate 64 = Pure.expandByteMask m8 := by
      rw [cmltZero8b_eq w, Pure.truncate64_zeroExtend128,
          packMask8_congr (q := fun i => (groupLaneByte entries₁ pos i).getLsbD 7)
            (fun i hi => by rw [hlane_eq i hi])]
      rfl
    prog_steps_block
    rw [hcmlt_eq]
    split
    · -- `expandByteMask m8 == 0`: no special lane (hence no `TAG_EMPTY`), `Blk 10 → Blk 11 → Blk 2`
      rename_i hbr
      have hexp0 : Pure.expandByteMask m8 = 0#64 := eq_of_beq hbr
      have hm8_0 : m8 = 0#8 := (Pure.expandByteMask_eq_zero_iff m8).mp hexp0
      have hno_empty_cur : ∀ l < 8, groupLaneByte entries₁ pos l ≠ TAG_EMPTY :=
        fun l hl hbad => by
          have hf0 := (Pure.packMask8_eq_zero_iff _).mp hm8_0 l hl
          rw [hbad] at hf0; exact absurd hf0 (by decide)
      have hno_empty' : ∀ s l : Nat, s < step + 1 → l < 8 →
          groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY :=
        fun s l hs hl =>
          if hlt : s < step then hno_empty s l hlt hl
          else by
            have hse : s = step := by omega
            subst hse
            exact hno_empty_cur l hl
      have hno_match' : ∀ s < step + 1,
          noKeyInGroup entries₁ k (probeGroupPos (fxHash key) (2 ^ k) s) key := fun s hs =>
        if hlt : s < step then hno_match s hlt
        else by
          have hse : s = step := by omega
          subst hse
          exact hno_match_cur
      prog_steps_block
      prog_steps_block
      rw [hstep8, hexp0]
      exact hnext 0#64 (.int .w64 0#64) hno_empty' hno_match' (Or.inl rfl)
    · -- `expandByteMask m8 ≠ 0`: compute first special slot (`Blk 7`) → `Blk 8`
      rename_i hbr
      have hexp_ne : Pure.expandByteMask m8 ≠ 0#64 := fun h0 => hbr (beq_iff_eq.mpr h0)
      have hm8_ne : m8 ≠ 0#8 := fun h0 => hexp_ne (by rw [h0]; rfl)
      obtain ⟨hl₀_lt, hl₀_bit, _⟩ := lowestSetBit8_spec hm8_ne
      let l₀ := lowestSetBit8 m8
      let candIdx := (pos + l₀) % (2 ^ k)
      have hcand_lt : candIdx < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
      have hl₀_spec : (groupLaneByte entries₁ pos l₀).getLsbD 7 = true :=
        (Pure.packMask8_getLsbD (fun l => (groupLaneByte entries₁ pos l).getLsbD 7) hl₀_lt).symm.trans hl₀_bit
      have hsum_lt : pos + l₀ < 2 ^ 64 :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add (Nat.lt_of_lt_of_le hpos_lt hpow_le) hl₀_lt) (by decide)
      have hcand_bv :
          ((BitVec.ofNat 64 pos +
            (BitVec.ofNat 64 (ProofLib.V4.bvClz (ProofLib.V4.bvRbit (Pure.expandByteMask m8))) >>> 3)) &&&
            BitVec.ofNat 64 (2 ^ k - 1)) = BitVec.ofNat 64 candIdx := by
        rw [bvClz_bvRbit_expandByteMask_shr3, and_two_pow_sub_one_eq _ hk30,
            bv64_add_ofNat_toNat hsum_lt]
      prog_steps_block
      rw [hcand_bv]
      exact hb_insert_blk8 c mapPtr ctrl key val h₁_gl h₁_items k step candIdx step l₀
        entries₁ mapM hk2 hk30 hlen hstep hcand_lt (Nat.le_refl step) hl₀_lt rfl hl₀_spec
        hinv href hno_empty hno_match hno_match_cur hcommit
        (fun hne' hnm' => hnext 1#64 (.int .w64 (BitVec.ofNat 64 candIdx)) hne' hnm'
          (Or.inr ⟨rfl, candIdx, step, l₀, hcand_lt, rfl, by omega, hl₀_lt, rfl, hl₀_spec⟩))

/-- Outer triangular NEON probe loop (`Blk 2`), terminating in at most `2 ^ k` groups via
    `SwissTableInv_first_empty_group`. -/
private theorem hb_insert_outer_loop (c : InsertCtx) {Frame : SepProp}
    (mapPtr ctrl key val h₁_gl h₁_items : BitVec 64)
    (k : Nat) (entries₁ : List BucketEntry) (mapM : CliMap)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hlen : entries₁.length = 2 ^ k)
    (hinv : SwissTableInv entries₁ h₁_gl.toNat h₁_items.toNat)
    (href : RefinesAssocMap entries₁ mapM)
    (hret1 : ∀ (idx : Nat) (oldV : BitVec 64),
      idx < 2 ^ k → entries₁[idx]? = some (.full key oldV) →
      cliMapLookup key mapM = some oldV →
      (ptsToU64 (mapPtr + 16#64) .full h₁_gl ∗
       ptsToU64 (mapPtr + 24#64) .full h₁_items ∗
       TableBucketsOwn ctrl (entries₁.set idx (.full key val)) ∗
       ptsTo ctrl .full (ctrlBytesOf k entries₁) ∗ Frame) ⊢
        c.post [.int .w64 1#64, .int .w64 oldV])
    (hcommit : ∀ (idx : Nat) (hidx : idx < 2 ^ k) (oldByte64 ret1 : BitVec 64),
      cliMapLookup key mapM = none →
      (entries₁[idx]'(by omega)).isSpecial = true →
      (oldByte64 &&& 1#64 = if entries₁[idx]'(by omega) = .empty then 1#64 else 0#64) →
      (entries₁.length = 4 ∨
        ∃ s l : Nat,
          s < entries₁.length ∧ l < 8 ∧
          (probeGroupPos (fxHash key) entries₁.length s + l) % entries₁.length = idx ∧
          (∀ s' l' : Nat, s' < s → l' < 8 →
            groupLaneByte entries₁ (probeGroupPos (fxHash key) entries₁.length s') l' ≠ TAG_EMPTY)) →
      (ptsToU64 (mapPtr + 16#64) .full (h₁_gl - (oldByte64 &&& 1#64)) ∗
       ptsToU64 (mapPtr + 24#64) .full (h₁_items + 1#64) ∗
       TableBucketsOwn ctrl (entries₁.set idx (.full key val)) ∗
       ptsTo ctrl .full (ctrlBytesOf k (entries₁.set idx (.full key val))) ∗ Frame) ⊢
        c.post [.int .w64 0#64, .int .w64 ret1]) :
    ∀ (rem step : Nat) (posRaw candFlag : BitVec 64) (candIdxVal : ProofLib.V4.Val),
      step + rem = 2 ^ k →
      (∀ s l : Nat, s < step → l < 8 →
        groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY) →
      (∀ s < step, noKeyInGroup entries₁ k (probeGroupPos (fxHash key) (2 ^ k) s) key) →
      InsertCandInv entries₁ key k step candFlag candIdxVal →
      posRaw &&& BitVec.ofNat 64 (2 ^ k - 1) =
        BitVec.ofNat 64 (probeGroupPos (fxHash key) (2 ^ k) step) →
      (ptsToU64 (mapPtr + 16#64) .full h₁_gl ∗
       ptsToU64 (mapPtr + 24#64) .full h₁_items ∗
       TableBucketsOwn ctrl entries₁ ∗
       ptsTo ctrl .full (ctrlBytesOf k entries₁) ∗ Frame) ⊢
        wpInsertBlk c 2
          [.int .w64 mapPtr, .int .w64 key, .int .w64 val, .int .w64 posRaw, candIdxVal,
           .int .w64 ((h2Tag key).zeroExtend 64), .int .w64 ctrl,
           .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)),
           .int .w64 (BitVec.ofNat 64 (step * 8)), .int .w64 candFlag,
           .v128 (h2DupVec key), .v128 0xffffffffffffffffffffffffffffffff#128] := by
  intro rem
  induction rem with
  | zero =>
    intro step _ _ _ hrem hno_empty _ _ _
    exfalso
    have hne : entries₁ ≠ [] := by
      intro hnil; rw [hnil] at hlen; simp at hlen
      have := Nat.two_pow_pos k; omega
    obtain ⟨s, _, hs_lt, ⟨l, hl_lt, hem⟩, _⟩ :=
      SwissTableInv_first_empty_group hinv hne (fxHash key)
    rw [hlen] at hs_lt hem
    exact hno_empty s l (by omega) hl_lt hem
  | succ rem ih =>
    intro step posRaw candFlag candIdxVal hrem hno_empty hno_match hcand hpos_mask
    let pos := probeGroupPos (fxHash key) (2 ^ k) step
    let w := leWord64 (ctrlBytesOf k entries₁) pos
    have hpos_lt : pos < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have hclen : (ctrlBytesOf k entries₁).length = 2 ^ k + 8 :=
      mirrorCtrlBytes_length (by rw [List.length_map, hlen]) (pow2_shape hk2)
    have hlane_eq : ∀ l < 8, Pure.byteLane64 w l = groupLaneByte entries₁ pos l := fun l hl => by
      have h := byteLane64_leWord64_mirrorCtrlBytes
        (entries := entries₁) (pos := pos) (by rw [hlen]; exact pow2_shape hk2) (by omega) hl
      rwa [hlen] at h
    let matchMask8 := Pure.packMask8 (fun i => Pure.byteLane64 w i == h2Tag key)
    have hblock5 : noKeyInGroup entries₁ k pos key →
        (TableBucketsOwn ctrl entries₁ ∗
          (ptsToU64 (mapPtr + 16#64) .full h₁_gl ∗
           ptsToU64 (mapPtr + 24#64) .full h₁_items ∗
           ptsTo ctrl .full (ctrlBytesOf k entries₁) ∗ Frame)) ⊢
          wpInsertBlk c 5
            [.int .w64 mapPtr, .int .w64 key, .int .w64 val, candIdxVal,
             .int .w64 ((h2Tag key).zeroExtend 64), .int .w64 ctrl,
             .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)), .int .w64 (BitVec.ofNat 64 (step * 8)),
             .int .w64 candFlag, .v128 (h2DupVec key),
             .v128 0xffffffffffffffffffffffffffffffff#128,
             .int .w64 (BitVec.ofNat 64 pos), .v128 (w.zeroExtend 128)] := fun hno_match_cur =>
      hb_insert_blk5 c mapPtr ctrl key val h₁_gl h₁_items candFlag candIdxVal k step entries₁ mapM
        hk2 hk30 hlen (by omega) hinv href hno_empty hno_match hno_match_cur hcand hcommit
        (fun cf' ci' hne' hnm' hcand' =>
          ih (step + 1) (BitVec.ofNat 64 ((step + 1) * 8) + BitVec.ofNat 64 pos) cf' ci'
            (by omega) hne' hnm' hcand' (probeGroupPos_step_succ (fxHash key) hk30 (by omega)))
    have hw_eq : Arm64.word64OfBytesLE
        (((ctrlBytesOf k entries₁).drop (probeGroupPos (fxHash key) (2 ^ k) step)).take
          ProofLib.V4.MemW.w64.bytes) 0 = w :=
      word64OfBytesLE_take_drop (by rw [hclen]; omega)
    prog_enter
    prog_steps_block
    rw [hpos_mask]
    prog_steps_block
    rw [hw_eq, cmeq8b_dup8b_eq w (h2Tag key), Pure.truncate64_zeroExtend128,
        show Pure.expandByteMask matchMask8 &&& 9259542123273814144#64 =
          Pure.expandHighBitMask matchMask8 from Pure.expandByteMask_and_bitmask matchMask8]
    split
    · -- No h2 tag match in group (`Blk 5`)
      rename_i hbr
      have hzero : Pure.expandHighBitMask matchMask8 = 0#64 := eq_of_beq hbr
      have hmask_zero := (Pure.expandHighBitMask_eq_zero_iff matchMask8).mp hzero
      refine Entails.trans ?_ (hblock5 fun l hl hgl => by
        exfalso
        have hf0 := (Pure.packMask8_eq_zero_iff _).mp hmask_zero l hl
        rw [hlane_eq l hl, hgl] at hf0
        simp at hf0)
      sep_perm
    · -- At least one h2 tag match (`Blk 3`)
      rename_i hbr
      have hnz : Pure.expandHighBitMask matchMask8 ≠ 0#64 := fun h0 => hbr (beq_iff_eq.mpr h0)
      have hmask_ne : matchMask8 ≠ 0#8 := fun h0 => hnz (by rw [h0]; rfl)
      refine Entails.trans ?_ (hb_insert_inner_loop c
        (Frame := ptsToU64 (mapPtr + 16#64) .full h₁_gl ∗
                  ptsToU64 (mapPtr + 24#64) .full h₁_items ∗
                  ptsTo ctrl .full (ctrlBytesOf k entries₁) ∗ Frame)
        mapPtr ctrl key val candFlag (BitVec.ofNat 64 (step * 8)) candIdxVal (w.zeroExtend 128)
        k pos entries₁ mapM hk30 hlen hpos_lt href
        (fun idx oldV hidx_lt hfull hlook =>
          Entails.trans (by sep_perm) (hret1 idx oldV hidx_lt hfull hlook))
        hblock5 255 matchMask8 (by have := matchMask8.isLt; omega) hmask_ne
        (fun l hl hset => by
          rw [Pure.packMask8_getLsbD _ hl, hlane_eq l hl, beq_iff_eq] at hset
          exact hset)
        (fun l hl hgl hclr => by
          exfalso
          rw [Pure.packMask8_getLsbD _ hl, hlane_eq l hl, hgl] at hclr
          simp at hclr))
      sep_perm

/-! ## 5. Shared Non-Empty Body (`Blk 1`) & Top-Level Entry Proofs -/

/-- Shared non-empty body (`Blk 1`): entered from `Blk 0` when `growthLeft > 0` or from `Blk 18`
    after `reserve_rehash`. -/
private theorem hb_insert_blk1 (c : InsertCtx)
    (pool : Nat → Nat → Nat → Bool → SepProp) (block : BitVec 64 → Nat → SepProp)
    (mapPtr key val : BitVec 64) (entries entries₁ : List BucketEntry) (h₁ : RawMapHdr)
    (mapM : CliMap) (netBudget liveUsed : Nat) (sc : Bool)
    (candInitVal : ProofLib.V4.Val)
    (hpost : c.post = fun rets =>
      matchGprList 2 rets fun rs =>
        match rs with
        | [r0, r1] =>
            ∃ₛ entries' : List BucketEntry,
              ⌜entries'.countP BucketEntry.isDeleted ≤ entries.countP BucketEntry.isDeleted ∧
                liveUsed - liveTableCost entries + liveTableCost entries' ≤ netBudget ∧
                (match cliMapLookup key mapM with
                 | some oldV => r0 = 1#64 ∧ r1 = oldV
                 | none => r0 = 0#64)⌝ ∗
              U64MapOwn block mapPtr entries' (cliMapInsert key val mapM) ∗
              pool netBudget (liveUsed - liveTableCost entries + liveTableCost entries')
                (liveTableCount entries') sc
        | _ => ⌜False⌝)
    (hmap_ne : mapPtr ≠ 0#64) (hmap_al : mapPtr.toNat % 8 = 0)
    (hmap_bnd : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hent₁_ne : entries₁ ≠ [])
    (hgrow₁ : 0 < h₁.growthLeft.toNat)
    (hdel₁_le : entries₁.countP BucketEntry.isDeleted ≤ entries.countP BucketEntry.isDeleted)
    (hbud₁ : liveUsed - liveTableCost entries + liveTableCost entries₁ ≤ netBudget)
    (hinv₁ : SwissTableInv entries₁ h₁.growthLeft.toNat h₁.items.toNat)
    (href₁ : RefinesAssocMap entries₁ mapM) :
    (ptsToU64 mapPtr .full h₁.ctrl ∗
     ptsToU64 (mapPtr + 8#64) .full h₁.bucketMask ∗
     ptsToU64 (mapPtr + 16#64) .full h₁.growthLeft ∗
     ptsToU64 (mapPtr + 24#64) .full h₁.items ∗
     TableBackingOwn block h₁ entries₁ ∗
     pool netBudget (liveUsed - liveTableCost entries + liveTableCost entries₁)
       (liveTableCount entries₁) sc) ⊢
      wpInsertBlk c 1
        [.int .w64 mapPtr, .int .w64 key, .int .w64 val,
         .int .w64 (fxHash key), .int .w64 (fxState key), candInitVal] := by
  obtain ⟨k, hk2, hk30, hlen⟩ : ∃ k : Nat, 2 ≤ k ∧ k ≤ 30 ∧ entries₁.length = 2 ^ k := by
    rcases hinv₁ with ⟨hnil, _, _⟩ | ⟨k, hk2, hk30, hlen, _⟩
    · exact absurd hnil hent₁_ne
    · exact ⟨k, hk2, hk30, hlen⟩
  have hitems_ub : h₁.items.toNat < 2 ^ 30 := by
    rcases hinv₁ with ⟨hnil, _⟩ | ⟨k', hk2', hk30', _, hitems_eq, hcap_eq, _⟩
    · exact absurd hnil hent₁_ne
    · have hp : 2 ^ k' ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide : 0 < 2) hk30'
      have hfc := fullCapacity_lt_pow2 hk2'
      omega
  ipm enter as [hCtrlPtr, hMaskPtr, hGl, hItems, hBack, hPool]
  ipm have [pure hbp, hBlk, hBkt, hCtrl] consuming hBack by
    tableBackingOwn_allocated block h₁ entries₁ hlen
  rcases hbp with ⟨hbmask, hgl_bv, hitems_bv, halloc_ne, halloc_al, hctrl_nat, halloc_uva, halloc_u64⟩
  ipm exit
  prog_enter
  prog_steps_block
  rw [hbmask, fxState_ushiftRight_57_eq_zeroExtend]
  let OuterFrame : SepProp :=
    ptsToU64 mapPtr .full h₁.ctrl ∗
    ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 (2 ^ k - 1)) ∗
    block (h₁.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)) (tableAllocBytes (2 ^ k)) ∗
    pool netBudget (liveUsed - liveTableCost entries + liveTableCost entries₁)
      (liveTableCount entries₁) sc
  have hret1 : ∀ (idx : Nat) (oldV : BitVec 64),
      idx < 2 ^ k → entries₁[idx]? = some (.full key oldV) →
      cliMapLookup key mapM = some oldV →
      (ptsToU64 (mapPtr + 16#64) .full h₁.growthLeft ∗
       ptsToU64 (mapPtr + 24#64) .full h₁.items ∗
       TableBucketsOwn h₁.ctrl (entries₁.set idx (.full key val)) ∗
       ptsTo h₁.ctrl .full (ctrlBytesOf k entries₁) ∗ OuterFrame) ⊢
        c.post [.int .w64 1#64, .int .w64 oldV] := fun idx oldV _hidx hfull hlook => by
    obtain ⟨_, hinv', href_ass, hlen', hdel_eq, hctrl_map⟩ :=
      SwissTableInv_insert_overwrite hinv₁ href₁ hfull
    have href' : RefinesAssocMap (entries₁.set idx (.full key val)) (cliMapInsert key val mapM) :=
      assocInsert_eq_cliMapInsert key val mapM ▸ href_ass
    have hcost_eq : liveTableCost (entries₁.set idx (.full key val)) = liveTableCost entries₁ :=
      liveTableCost_of_length_eq hlen'
    have hcnt_eq : liveTableCount (entries₁.set idx (.full key val)) = liveTableCount entries₁ := by
      unfold liveTableCount
      cases entries₁ with
      | nil => exact absurd rfl hent₁_ne
      | cons _ _ => cases idx <;> rfl
    rw [hpost]
    dsimp only [matchGprList, OuterFrame]
    rw [hlook]
    ipm enter as [hGl, hItems, hBkt', hCtrl, [hCtrlPtr, hMaskPtr, hBlk, hPool]]
    ipm goal exists (entries₁.set idx (.full key val))
    ipm goal split left []
    · ipm goal pure
      exact ⟨by omega, by rw [hcost_eq]; exact hbud₁, ⟨rfl, rfl⟩⟩
    · rw [hcost_eq, hcnt_eq]
      ipm goal split right [hPool]
      · rw [show ctrlBytesOf k entries₁ = ctrlBytesOf k (entries₁.set idx (.full key val)) by
              dsimp only [ctrlBytesOf]; rw [hctrl_map]]
        ipm have hBack' consuming [hBlk, hBkt', hCtrl] by
          tableBackingOwn_close block h₁ (entries₁.set idx (.full key val))
            (hlen'.trans hlen)
            ⟨hbmask, hgl_bv, hitems_bv, halloc_ne, halloc_al, hctrl_nat, halloc_uva, halloc_u64⟩
        rw [← hbmask]
        ipm goal apply by u64MapOwn_close block mapPtr (entries₁.set idx (.full key val))
          (cliMapInsert key val mapM) h₁ ⟨hmap_ne, hmap_al, hmap_bnd, hinv', href'⟩
        ipm frame
      · ipm goal exact hPool
  have hcommit : ∀ (idx : Nat) (hidx : idx < 2 ^ k) (oldByte64 ret1 : BitVec 64),
      cliMapLookup key mapM = none →
      (entries₁[idx]'(by omega)).isSpecial = true →
      (oldByte64 &&& 1#64 = if entries₁[idx]'(by omega) = .empty then 1#64 else 0#64) →
      (entries₁.length = 4 ∨
        ∃ s l : Nat,
          s < entries₁.length ∧ l < 8 ∧
          (probeGroupPos (fxHash key) entries₁.length s + l) % entries₁.length = idx ∧
          (∀ s' l' : Nat, s' < s → l' < 8 →
            groupLaneByte entries₁ (probeGroupPos (fxHash key) entries₁.length s') l' ≠ TAG_EMPTY)) →
      (ptsToU64 (mapPtr + 16#64) .full (h₁.growthLeft - (oldByte64 &&& 1#64)) ∗
       ptsToU64 (mapPtr + 24#64) .full (h₁.items + 1#64) ∗
       TableBucketsOwn h₁.ctrl (entries₁.set idx (.full key val)) ∗
       ptsTo h₁.ctrl .full (ctrlBytesOf k (entries₁.set idx (.full key val))) ∗ OuterFrame) ⊢
        c.post [.int .w64 0#64, .int .w64 ret1] := fun idx hidx oldByte64 ret1 hmiss hspec hold_and hreach => by
    have hass_miss : assocLookup key mapM = none :=
      (assocLookup_eq_cliMapLookup key mapM).trans hmiss
    obtain ⟨hinv', href_ass, hlen', hdel_eq, _⟩ :=
      SwissTableInv_insert_vacant hinv₁ href₁ hgrow₁ hass_miss (by omega) hspec hreach
    have href' : RefinesAssocMap (entries₁.set idx (.full key val)) (cliMapInsert key val mapM) :=
      assocInsert_eq_cliMapInsert key val mapM ▸ href_ass
    let gl' := h₁.growthLeft - (oldByte64 &&& 1#64)
    let items' := h₁.items + 1#64
    let h' : RawMapHdr :=
      { ctrl := h₁.ctrl, bucketMask := h₁.bucketMask, growthLeft := gl', items := items' }
    have hgl'_nat : gl'.toNat =
        h₁.growthLeft.toNat - (if entries₁[idx]'(by omega) = .empty then 1 else 0) := by
      dsimp only [gl']
      rw [hold_and]
      by_cases he : entries₁[idx]'(by omega) = .empty
      · simp only [he, ↓reduceIte]
        have hle1 : (1#64 : BitVec 64) ≤ h₁.growthLeft := by
          rw [BitVec.le_def]; change 1 ≤ h₁.growthLeft.toNat; omega
        rw [BitVec.toNat_sub_of_le hle1]; rfl
      · simp [he]
    have hitems'_nat : items'.toNat = h₁.items.toNat + 1 := by
      dsimp only [items']
      rw [BitVec.toNat_add]
      have c1 : (1#64 : BitVec 64).toNat = 1 := rfl
      rw [c1, Nat.mod_eq_of_lt (by omega)]
    have hgl'_bv : gl' = BitVec.ofNat 64 gl'.toNat := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt gl'.isLt]
    have hitems'_bv : items' = BitVec.ofNat 64 items'.toNat := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt items'.isLt]
    have hinv'_bv : SwissTableInv (entries₁.set idx (.full key val)) h'.growthLeft.toNat h'.items.toNat := by
      dsimp only [h']; rw [hgl'_nat, hitems'_nat]; exact hinv'
    have hcost_eq : liveTableCost (entries₁.set idx (.full key val)) = liveTableCost entries₁ :=
      liveTableCost_of_length_eq hlen'
    have hcnt_eq : liveTableCount (entries₁.set idx (.full key val)) = liveTableCount entries₁ := by
      unfold liveTableCount
      cases entries₁ with
      | nil => exact absurd rfl hent₁_ne
      | cons _ _ => cases idx <;> rfl
    rw [hpost]
    dsimp only [matchGprList, OuterFrame]
    rw [hmiss]
    ipm enter as [hGl', hItems', hBkt', hCtrl', [hCtrlPtr, hMaskPtr, hBlk, hPool]]
    ipm goal exists (entries₁.set idx (.full key val))
    ipm goal split left []
    · ipm goal pure
      exact ⟨by omega, by rw [hcost_eq]; exact hbud₁, rfl⟩
    · rw [hcost_eq, hcnt_eq]
      ipm goal split right [hPool]
      · ipm have hBack' consuming [hBlk, hBkt', hCtrl'] by
          tableBackingOwn_close block h' (entries₁.set idx (.full key val))
            (hlen'.trans hlen)
            ⟨hbmask, hgl'_bv, hitems'_bv, halloc_ne, halloc_al, hctrl_nat, halloc_uva, halloc_u64⟩
        rw [← hbmask]
        ipm goal apply by u64MapOwn_close block mapPtr (entries₁.set idx (.full key val))
          (cliMapInsert key val mapM) h' ⟨hmap_ne, hmap_al, hmap_bnd, hinv'_bv, href'⟩
        ipm frame
      · ipm goal exact hPool
  refine Entails.trans ?_ (hb_insert_outer_loop c (Frame := OuterFrame)
    mapPtr h₁.ctrl key val h₁.growthLeft h₁.items k entries₁ mapM
    hk2 hk30 hlen hinv₁ href₁ hret1 hcommit
    (2 ^ k) 0 (fxHash key) 0#64 candInitVal (by omega)
    (fun _ _ hs => by omega) (fun _ hs => by omega) (Or.inl rfl)
    (by rw [and_two_pow_sub_one_eq _ hk30]; unfold probeGroupPos; rw [Nat.mul_zero, Nat.zero_mul, Nat.add_zero]))
  dsimp only [OuterFrame]
  ipm enter
  ipm frame!

/-- Atom-level proof of `hbInsertAtom` (`hashbrown_insert`), parameterized by `hreserve`. -/
theorem hb_insert_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (mapPtr k v : BitVec 64) (entries : List Pure.BucketEntry) (mapM : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool)
    (hpl_app : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded hbInsertAtom pl)
    (hreserve : AbiCallOk onExit (pl.symAddr reserveRehashSym) ctx
      (reserveRehashOneSpec ta.Pool m.Block mapPtr k entries mapM netBudget liveUsed sc
        m.mallocStackNeed m.freeStackNeed)) :
    AbiCallOk onExit (pl.atomAddr hbInsertAtom.id) ctx
      (hbInsertSpec ta.Pool m.Block mapPtr k v entries mapM netBudget liveUsed sc
        m.mallocStackNeed m.freeStackNeed) := by
  have hvenLoaded : ctx ⊢ AtomVeneersLoaded hbInsertAtom pl :=
    Entails.trans (affine_elim ctx) <|
      atomVeneersLoaded_of_relocs fun r hr _ => by
        dsimp only [hbInsertAtom, hashbrown_insertAtom] at hr
        simp only [List.mem_singleton] at hr
        subst hr
        exact hpl_app.ven_hb_insert_rehash
  let mcs := 192 + Nat.max m.mallocStackNeed m.freeStackNeed
  let callees : List (Arm64ExtCallee onExit ctx hbInsert_ccTable .sysv) :=
    [ Arm64ExtCallee.ofAbiCallOk 0 1 4 1 (pl.symAddr reserveRehashSym)
        (fun xs => match xs with
          | [x0, x1, _x2, x3] =>
              ⌜x0 = mapPtr ∧ x1 = 1#64 ∧ x3 = 1#64 ∧
                (entries = [] ∨
                  entries.countP BucketEntry.isFull + entries.countP BucketEntry.isDeleted =
                    fullCapacity entries.length) ∧
                InsertBudgetOk entries k mapM netBudget liveUsed⌝ ∗
              U64MapOwn m.Block mapPtr entries mapM ∗
              ta.Pool netBudget liveUsed (liveTableCount entries) sc
          | _ => ⌜False⌝)
        (fun _ _ =>
          ∃ₛ (entries₁ : List BucketEntry) (h₁ : RawMapHdr),
            ⌜entries₁ ≠ [] ∧
              0 < h₁.growthLeft.toNat ∧
              entries₁.countP BucketEntry.isDeleted = 0 ∧
              liveUsed - liveTableCost entries + liveTableCost entries₁ ≤ netBudget ∧
              mapPtr ≠ 0#64 ∧
              mapPtr.toNat % 8 = 0 ∧
              mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
              SwissTableInv entries₁ h₁.growthLeft.toNat h₁.items.toNat ∧
              RefinesAssocMap entries₁ mapM⌝ ∗
            rawMapHdrOwn mapPtr .full h₁ ∗
            TableBackingOwn m.Block h₁ entries₁ ∗
            ta.Pool netBudget (liveUsed - liveTableCost entries + liveTableCost entries₁)
              (liveTableCount entries₁) sc)
        (by intro rb; dsimp only [aapcs64GprVals, reserveRehashOneSpec]; exact Entails.rfl)
        (by intro rb rb'; dsimp only [aapcs64GprVals, reserveRehashOneSpec]; exact Entails.rfl)
        hreserve ]
  refine abiCallOk_of_midFn_ext (ccTable := hbInsert_ccTable) 1 0 3 2 hbInsert_l2
    callees
    (hNodup := by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
    (hSelfNotIn := by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
    (hbInsert_hints.frameSize + mcs)
    (hStack := by dsimp only [hbInsert_hints, hbInsertSpec, mcs]; omega)
    (fun xs => match xs with
      | [x0, x1, x2] =>
          ⌜x0 = mapPtr ∧ x1 = k ∧ x2 = v ∧ InsertBudgetOk entries k mapM netBudget liveUsed⌝ ∗
          U64MapOwn m.Block mapPtr entries mapM ∗
          ta.Pool netBudget liveUsed (liveTableCount entries) sc
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0, r1] =>
          ∃ₛ entries' : List BucketEntry,
            ⌜entries'.countP BucketEntry.isDeleted ≤ entries.countP BucketEntry.isDeleted ∧
              liveUsed - liveTableCost entries + liveTableCost entries' ≤ netBudget ∧
              (match cliMapLookup k mapM with
               | some oldV => r0 = 1#64 ∧ r1 = oldV
               | none => r0 = 0#64)⌝ ∗
            U64MapOwn m.Block mapPtr entries' (cliMapInsert k v mapM) ∗
            ta.Pool netBudget (liveUsed - liveTableCost entries + liveTableCost entries')
              (liveTableCount entries') sc
      | _ => ⌜False⌝)
    (by intro rb; dsimp only [aapcs64GprVals, hbInsertSpec]; exact Entails.rfl)
    (by intro rb rb'; dsimp only [aapcs64GprVals, hbInsertSpec]; exact Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      hbInsert_lowerSoundWith onExit pl ctx envCtx mcs _
        hcode hvenLoaded
        (by
          intro d hd
          simp only [hbInsert_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd
          simp [callees, Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk,
            reserveRehashOneSpec, mcs])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          simp only [hbInsert_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd
          exact ⟨rfl, rfl, by
            simp [callees, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk,
              reserveRehashSym]⟩)))
    (fun xs hLen => by
      match xs with
      | [x0, x1, x2] =>
        dsimp only
        refine Entails.trans (sepConj_elim_right ctx _) ?_
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hbud⟩ => ?_
        subst x0 x1 x2
        ipm enter as [hMap, hPool]
        ipm have exists h, [pure hmap_pure, hCtrlPtr, hMaskPtr, hGl, hItems, hBack] consuming hMap by
          u64MapOwn_open m.Block mapPtr entries mapM
        rcases hmap_pure with ⟨hmap_ne, hmap_al, hmap_bnd, hinv, href⟩
        ipm exit
        prog_inline; intro ab _
        let ic : InsertCtx :=
          { prog := Arm64ExtCallee.progOf 1 0 hbInsert_l2
              (ProofLib.Arm64.V4.FrameChunksAbLayout hbInsert_hints.frameSize hbInsert_hints.chunks)
            ext := Arm64ExtCallee.envCtxOf 1 (pl.atomAddr hbInsertAtom.id) callees
            cfg := { tlsBase := 0#64 }
            onExit := fun o _ => onExit o
            fn := hbInsert_l2
            ab := ab
            post := fun rets =>
              matchGprList 2 rets fun rs =>
                match rs with
                | [r0, r1] =>
                    ∃ₛ entries' : List BucketEntry,
                      ⌜entries'.countP BucketEntry.isDeleted ≤ entries.countP BucketEntry.isDeleted ∧
                        liveUsed - liveTableCost entries + liveTableCost entries' ≤ netBudget ∧
                        (match cliMapLookup k mapM with
                         | some oldV => r0 = 1#64 ∧ r1 = oldV
                         | none => r0 = 0#64)⌝ ∗
                      U64MapOwn m.Block mapPtr entries' (cliMapInsert k v mapM) ∗
                      ta.Pool netBudget (liveUsed - liveTableCost entries + liveTableCost entries')
                        (liveTableCount entries') sc
                | _ => ⌜False⌝ }
        have hfxState : k * 5871781006564002453#64 = fxState k := rfl
        have hfxHash : k * 5871781006564002453#64 ^^^ (k * 5871781006564002453#64) >>> 32 = fxHash k := rfl
        prog_steps_block
        split
        · -- Slow path (`Blk 16` → `Blk 18` → `Blk 1`): `growthLeft == 0`
          rename_i hgl0_beq
          have hgl0 : h.growthLeft = 0#64 := eq_of_beq hgl0_beq
          have hgl_nat0 : h.growthLeft.toNat = 0 := by rw [hgl0]; rfl
          have hfull_or_nil :
              entries = [] ∨
                entries.countP BucketEntry.isFull + entries.countP BucketEntry.isDeleted =
                  fullCapacity entries.length := by
            rcases hinv with ⟨hnil, _⟩ | ⟨k₀, _, _, hlen₀, hitems₀, hcap₀, _⟩
            · exact Or.inl hnil
            · right; rw [← hlen₀] at hcap₀; omega
          prog_steps_block
          ipm enter as [_hemp, [[[[[hPool, hC], hM], hG], hI], hBack]]
          ipm have hMap consuming [hC, hM, hG, hI, hBack] by
            u64MapOwn_close m.Block mapPtr entries mapM h ⟨hmap_ne, hmap_al, hmap_bnd, hinv, href⟩
          ipm exit
          prog_ext_call! => _r0
          ipm enter as [hPost, _hemp1, _hemp2]
          ipm have exists entries₁, exists h₁, [pure hp₁, hHdr₁, hBack₁, hPool₁] from hyp hPost
          rcases hp₁ with ⟨hent₁_ne, hgrow₁, hdel₁_0, hbud₁, _, _, _, hinv₁, href₁⟩
          ipm have [hC₁, hM₁, hG₁, hI₁] consuming hHdr₁ by rawMapHdrOwn_open mapPtr h₁
          ipm exit
          prog_steps_block
          rw [hfxHash, hfxState]
          refine Entails.trans ?_ (hb_insert_blk1 ic ta.Pool m.Block mapPtr k v entries entries₁ h₁ mapM
            netBudget liveUsed sc _ rfl
            hmap_ne hmap_al hmap_bnd hent₁_ne hgrow₁ (by rw [hdel₁_0]; exact Nat.zero_le _)
            hbud₁ hinv₁ href₁)
          ipm enter
          ipm frame!
        · -- Fast path (`Blk 1`): `growthLeft ≠ 0`
          rename_i hgl_nz
          have hgl_ne0 : h.growthLeft ≠ 0#64 := fun h0 => hgl_nz (beq_iff_eq.mpr h0)
          have hgrow : 0 < h.growthLeft.toNat := by
            by_cases hz : h.growthLeft.toNat = 0
            · exact absurd (BitVec.eq_of_toNat_eq hz) hgl_ne0
            · omega
          have hent_ne : entries ≠ [] := by
            intro hnil; subst hnil
            have ⟨hz, _⟩ := SwissTableInv_of_nil hinv
            omega
          have hcost_cancel : liveUsed - liveTableCost entries + liveTableCost entries = liveUsed :=
            Nat.sub_add_cancel hbud.1
          rw [hfxHash, hfxState]
          refine Entails.trans ?_ (hb_insert_blk1 ic ta.Pool m.Block mapPtr k v entries entries h mapM
            netBudget liveUsed sc _ rfl
            hmap_ne hmap_al hmap_bnd hent_ne hgrow (Nat.le_refl _)
            (by rw [hcost_cancel]; exact hbud.2.1) hinv href)
          rw [hcost_cancel]
          ipm enter
          ipm frame!)

/-- Public symbol-level contract for `hashbrown_insert`, parameterized by `hreserve` so
    `Insert.lean` compiles independently in parallel with `ReserveRehash.lean`. -/
theorem hb_insert_with_reserve_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (mapPtr k v : BitVec 64) (entries : List Pure.BucketEntry) (mapM : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool)
    (hpl_app : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded hbInsertAtom pl)
    (hreserve : AbiCallOk onExit (pl.symAddr reserveRehashSym) ctx
      (reserveRehashOneSpec ta.Pool m.Block mapPtr k entries mapM netBudget liveUsed sc
        m.mallocStackNeed m.freeStackNeed)) :
    AbiCallOk onExit (pl.symAddr "hashbrown_insert") ctx
      (hbInsertSpec ta.Pool m.Block mapPtr k v entries mapM netBudget liveUsed sc
        m.mallocStackNeed m.freeStackNeed) := by
  rw [hpl_app.sym_hb_insert]
  exact hb_insert_atom_ok m ta mapPtr k v entries mapM netBudget liveUsed sc
    hpl_app hcode hreserve

end CaseStudies.Hashbrown.Proofs.V2

end
