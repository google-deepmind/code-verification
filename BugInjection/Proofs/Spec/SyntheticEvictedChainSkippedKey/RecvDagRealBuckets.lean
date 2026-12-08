/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagData -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Common.RflKernel
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealBucketData
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealCert0
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealCert1
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealCert2
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealCert3
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealCert4
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealCert5
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealCert6
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealCert7
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealCert8
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealCert9
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealCert10
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealCert11
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealCert12
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealCert13
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealCert14
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealCert15
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealCert16
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealCert17
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealCert18
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealCert19
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealCert20
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealCert21
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealCert22
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealCert23
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealCert24
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealCert25
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealCert26
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealCert27
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealCert28
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealCert29
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealCert30
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealCert31
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealCert32
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealCert33
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealCert34
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealCert35

/-!
# Real-Primitive Certified Node Validity and Bucket Collision Freedom

Combines the 4 real-primitive node-certificate shards (`RecvDagRealCert0`–`RecvDagRealCert3`) into
`dag_nodes_ok_real`, exports `dagOpReal_eq_dagOp` / `dagBytesReal_eq_dagBytes_of_mem`, and proves
bucket collision freedom (`dag_no_collision_real`) across all 512 hash buckets.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealBuckets

open scoped LibsignalBinary.Proofs.Common.RflKernel

open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagTree (btGet)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagDefs
  (bucketNoCollision bucketNoCollision_sound)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagData
  (dagSize dagOp dagBytes fastBucketIdx rangeAll rangeAll_trans)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealDefs (dagNodeOkReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealData
  (dagBytesReal dagOpReal dagTreeReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealBucketData
  (dagBucketIdsReal dagNodeBktReal)

public section

set_option autoImplicit false

theorem dagOpReal_eq_dagOp {id : Nat} (_hid : id < dagSize) : dagOpReal id = dagOp id := rfl

theorem dag_nodes_ok_real : ∀ id < dagSize, dagNodeOkReal dagOp dagBytesReal id = true := by
  intro id hid
  if h0 : id < 420 then exact RecvDagRealCert0.certRangeOkReal_0 (by omega) h0
  else
    have hhid : id < 6720 := hid
    have hq : (id - 420) / 180 < 35 := by omega
    match hidx : (id - 420) / 180 with
    | 0 => exact RecvDagRealCert1.certRangeOkReal_1 (by omega) (by omega)
    | 1 => exact RecvDagRealCert2.certRangeOkReal_2 (by omega) (by omega)
    | 2 => exact RecvDagRealCert3.certRangeOkReal_3 (by omega) (by omega)
    | 3 => exact RecvDagRealCert4.certRangeOkReal_4 (by omega) (by omega)
    | 4 => exact RecvDagRealCert5.certRangeOkReal_5 (by omega) (by omega)
    | 5 => exact RecvDagRealCert6.certRangeOkReal_6 (by omega) (by omega)
    | 6 => exact RecvDagRealCert7.certRangeOkReal_7 (by omega) (by omega)
    | 7 => exact RecvDagRealCert8.certRangeOkReal_8 (by omega) (by omega)
    | 8 => exact RecvDagRealCert9.certRangeOkReal_9 (by omega) (by omega)
    | 9 => exact RecvDagRealCert10.certRangeOkReal_10 (by omega) (by omega)
    | 10 => exact RecvDagRealCert11.certRangeOkReal_11 (by omega) (by omega)
    | 11 => exact RecvDagRealCert12.certRangeOkReal_12 (by omega) (by omega)
    | 12 => exact RecvDagRealCert13.certRangeOkReal_13 (by omega) (by omega)
    | 13 => exact RecvDagRealCert14.certRangeOkReal_14 (by omega) (by omega)
    | 14 => exact RecvDagRealCert15.certRangeOkReal_15 (by omega) (by omega)
    | 15 => exact RecvDagRealCert16.certRangeOkReal_16 (by omega) (by omega)
    | 16 => exact RecvDagRealCert17.certRangeOkReal_17 (by omega) (by omega)
    | 17 => exact RecvDagRealCert18.certRangeOkReal_18 (by omega) (by omega)
    | 18 => exact RecvDagRealCert19.certRangeOkReal_19 (by omega) (by omega)
    | 19 => exact RecvDagRealCert20.certRangeOkReal_20 (by omega) (by omega)
    | 20 => exact RecvDagRealCert21.certRangeOkReal_21 (by omega) (by omega)
    | 21 => exact RecvDagRealCert22.certRangeOkReal_22 (by omega) (by omega)
    | 22 => exact RecvDagRealCert23.certRangeOkReal_23 (by omega) (by omega)
    | 23 => exact RecvDagRealCert24.certRangeOkReal_24 (by omega) (by omega)
    | 24 => exact RecvDagRealCert25.certRangeOkReal_25 (by omega) (by omega)
    | 25 => exact RecvDagRealCert26.certRangeOkReal_26 (by omega) (by omega)
    | 26 => exact RecvDagRealCert27.certRangeOkReal_27 (by omega) (by omega)
    | 27 => exact RecvDagRealCert28.certRangeOkReal_28 (by omega) (by omega)
    | 28 => exact RecvDagRealCert29.certRangeOkReal_29 (by omega) (by omega)
    | 29 => exact RecvDagRealCert30.certRangeOkReal_30 (by omega) (by omega)
    | 30 => exact RecvDagRealCert31.certRangeOkReal_31 (by omega) (by omega)
    | 31 => exact RecvDagRealCert32.certRangeOkReal_32 (by omega) (by omega)
    | 32 => exact RecvDagRealCert33.certRangeOkReal_33 (by omega) (by omega)
    | 33 => exact RecvDagRealCert34.certRangeOkReal_34 (by omega) (by omega)
    | 34 => exact RecvDagRealCert35.certRangeOkReal_35 (by omega) (by omega)
    | _ + 35 => omega

private def fastElem (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys =>
    match Nat.beq x y with
    | true => true
    | false => fastElem x ys

private theorem fastElem_mem {x : Nat} : ∀ {ys : List Nat}, fastElem x ys = true → x ∈ ys
  | [], h => by contradiction
  | y :: ys, h => by
    unfold fastElem at h
    cases hxy : Nat.beq x y with
    | true => rw [Nat.beq_eq.mp hxy]; exact .head _
    | false => rw [hxy] at h; exact .tail _ (fastElem_mem h)

private def byteAtOr0 (bs : DY.Libsignal.HwBytes) : Nat → Nat
  | 0 => match bs with | b :: _ => b.toFin.val | [] => 0
  | n + 1 => match bs with | _ :: rest => byteAtOr0 rest n | [] => 0

private def pack11 (tag b0 b4 b5 b6 b8 b12 b13 b19 b21 b28 b29 : Nat) : Nat :=
  b4 + 256 * (b5 + 256 * (b6 + 256 * (b8 + 256 * (b12 + 256 *
    (b13 + 256 * (b19 + 256 * (b21 + 256 * (b28 + 256 * (b29 + 256 *
      (b0 + 256 * tag))))))))))

private def fastKey : DY.Libsignal.HwBytes → Nat
  | b0 :: _ :: _ :: _ :: b4 :: b5 :: b6 :: _ ::
    b8 :: _ :: _ :: _ :: b12 :: b13 :: _ :: _ ::
    _ :: _ :: _ :: b19 :: _ :: b21 :: _ :: _ ::
    _ :: _ :: _ :: _ :: b28 :: b29 :: _ :: _ :: rest =>
    let tag := match rest with | [] => 1 | _ :: _ => 2
    pack11 tag b0.toFin.val b4.toFin.val b5.toFin.val b6.toFin.val b8.toFin.val
      b12.toFin.val b13.toFin.val b19.toFin.val b21.toFin.val b28.toFin.val b29.toFin.val
  | bs =>
    pack11 (32 + bs.length) (byteAtOr0 bs 0) (byteAtOr0 bs 4) (byteAtOr0 bs 5)
      (byteAtOr0 bs 6) (byteAtOr0 bs 8) (byteAtOr0 bs 12) (byteAtOr0 bs 13)
      (byteAtOr0 bs 19) (byteAtOr0 bs 21) (byteAtOr0 bs 28) (byteAtOr0 bs 29)

private def fastIdCovered (id : Nat) : Bool :=
  let b := dagNodeBktReal id
  Nat.ble (b + 1) 512 && fastElem id (dagBucketIdsReal b)

private theorem covAll : rangeAll fastIdCovered 0 6720 = true := by rfl_kernel

private theorem id_in_nodeBkt {id : Nat} (hid : id < dagSize) :
    dagNodeBktReal id < 512 ∧ id ∈ dagBucketIdsReal (dagNodeBktReal id) := by
  have h := covAll
  unfold rangeAll at h
  have hk := List.all_eq_true.mp h id (List.mem_range.mpr hid)
  rw [Nat.zero_add] at hk
  obtain ⟨hb, hm⟩ := Bool.and_eq_true_iff.mp hk
  exact ⟨Nat.le_of_ble_eq_true hb, fastElem_mem hm⟩

private def fastNodeMeta (id : Nat) : Bool × Nat :=
  match btGet 13 dagTreeReal id with
  | some (op, bs) => (op.isAI, fastKey bs)
  | none => (false, fastKey [])

private theorem fastNodeMeta_eq (id : Nat) :
    fastNodeMeta id = ((dagOpReal id).isAI, fastKey (dagBytesReal id)) := by
  unfold fastNodeMeta dagOpReal dagBytesReal
  cases btGet 13 dagTreeReal id <;> rfl

private def dagBucketEntries (b : Nat) : List (Nat × Bool × Nat) :=
  (dagBucketIdsReal b).map fun id => (id, (dagOpReal id).isAI, fastKey (dagBytesReal id))

private def fastBucketEntries (b : Nat) : List (Nat × Bool × Nat) :=
  (dagBucketIdsReal b).map fun id =>
    let m := fastNodeMeta id
    (id, m.1, m.2)

private theorem fastBucketEntries_eq (b : Nat) :
    fastBucketEntries b = dagBucketEntries b := by
  unfold fastBucketEntries dagBucketEntries
  congr 1; funext id
  rw [fastNodeMeta_eq]

private def fastBucketNoCollision (entries : List (Nat × Bool × Nat)) : Bool :=
  entries.all fun (id₁, ai₁, k₁) =>
    !ai₁ || entries.all fun (id₂, _, k₂) =>
      !Nat.beq k₁ k₂ || Nat.beq id₁ id₂

private theorem fastBucketNoCollision_eq (entries : List (Nat × Bool × Nat)) :
    fastBucketNoCollision entries = bucketNoCollision entries := by
  unfold fastBucketNoCollision bucketNoCollision
  apply congrArg (List.all entries); funext ⟨id₁, ai₁, k₁⟩
  dsimp only
  apply congrArg (Bool.or (!ai₁)); apply congrArg (List.all entries); funext ⟨id₂, _, k₂⟩
  dsimp only
  have hk0 : Nat.beq k₁ k₂ = decide (k₁ = k₂) := by
    apply Bool.eq_iff_iff.mpr; simp [Nat.beq_eq]
  have hk : (!Nat.beq k₁ k₂) = decide (k₁ ≠ k₂) := by
    rw [hk0]; by_cases h : k₁ = k₂ <;> simp [h]
  have hi : Nat.beq id₁ id₂ = decide (id₁ = id₂) := by
    apply Bool.eq_iff_iff.mpr; simp [Nat.beq_eq]
  rw [hk, hi]

private def fastBktOk (b : Nat) : Bool :=
  let entries := fastBucketEntries b
  (entries.all fun (_, _, k) => Nat.beq (fastBucketIdx k) b) &&
    fastBucketNoCollision entries

private theorem bkt0 : rangeAll fastBktOk 0 128 = true := by rfl_kernel
private theorem bkt1 : rangeAll fastBktOk 128 256 = true := by rfl_kernel
private theorem bkt2 : rangeAll fastBktOk 256 384 = true := by rfl_kernel
private theorem bkt3 : rangeAll fastBktOk 384 512 = true := by rfl_kernel

private theorem bktAll : rangeAll fastBktOk 0 512 = true :=
  rangeAll_trans (rangeAll_trans (rangeAll_trans bkt0 bkt1) bkt2) bkt3

private theorem bucket_ok_of_lt {b : Nat} (hb : b < 512) :
    ((dagBucketEntries b).all fun (_, _, k) => Nat.beq (fastBucketIdx k) b) = true ∧
      bucketNoCollision (dagBucketEntries b) = true := by
  have h := bktAll
  unfold rangeAll at h
  have hk := List.all_eq_true.mp h b (List.mem_range.mpr hb)
  rw [Nat.zero_add] at hk
  unfold fastBktOk at hk
  dsimp only at hk
  rw [fastBucketNoCollision_eq, fastBucketEntries_eq] at hk
  exact Bool.and_eq_true_iff.mp hk

private theorem id_covered_mem {id : Nat} (hid : id < dagSize) :
    id ∈ dagBucketIdsReal (fastBucketIdx (fastKey (dagBytesReal id))) := by
  obtain ⟨hb, hm⟩ := id_in_nodeBkt hid
  have hmem : (id, (dagOpReal id).isAI, fastKey (dagBytesReal id)) ∈
      dagBucketEntries (dagNodeBktReal id) :=
    List.mem_map_of_mem hm
  have hall := (bucket_ok_of_lt hb).1
  have hbeq := List.all_eq_true.mp hall _ hmem
  dsimp only at hbeq
  rwa [Nat.beq_eq.mp hbeq]

private theorem bucket_collision_free {b : Nat} (hb : b < 512) :
    bucketNoCollision (dagBucketEntries b) = true :=
  (bucket_ok_of_lt hb).2

/-- Distinct nodes below `dagSize` cannot share `dagBytesReal` when at least one has `isAI = true`. -/
theorem dag_no_collision_real : ∀ id₁ < dagSize, ∀ id₂ < dagSize,
    ((dagOp id₁).isAI = true ∨ (dagOp id₂).isAI = true) →
    dagBytesReal id₁ = dagBytesReal id₂ → id₁ = id₂ := by
  intro id₁ h₁ id₂ h₂ hai hbs
  have hid₁ := id_covered_mem h₁
  have hid₂ := id_covered_mem h₂
  rw [← hbs] at hid₂
  let f := fun id : Nat => (id, (dagOpReal id).isAI, fastKey (dagBytesReal id))
  have hmem₁ : f id₁ ∈ dagBucketEntries (fastBucketIdx (fastKey (dagBytesReal id₁))) :=
    List.mem_map_of_mem hid₁
  have hmem₂' : f id₂ ∈ dagBucketEntries (fastBucketIdx (fastKey (dagBytesReal id₁))) :=
    List.mem_map_of_mem hid₂
  have hmem₂ : (id₂, (dagOpReal id₂).isAI, fastKey (dagBytesReal id₁)) ∈
      dagBucketEntries (fastBucketIdx (fastKey (dagBytesReal id₁))) := by
    dsimp only [f] at hmem₂'; rwa [← hbs] at hmem₂'
  have hlt : fastBucketIdx (fastKey (dagBytesReal id₁)) < 512 := Nat.mod_lt _ (by decide)
  have hb := bucket_collision_free hlt
  exact bucketNoCollision_sound hb hmem₁ hmem₂ hai

/-- Protocol/send/honestSalt node IDs where `dagBytesReal id = dagBytes id`. -/
@[expose] def unchangedPinIds : List Nat := [
  0, 1, 2, 3, 8, 10, 13, 14, 15, 16, 17, 21, 30, 31, 66, 67, 69, 71, 72, 73, 93, 95,
  100, 101, 102, 103, 104, 105, 106, 107, 109, 111, 112, 113, 114, 115, 116, 117, 118,
  120, 121, 122, 123, 124, 125, 126, 127, 129, 131, 132, 133, 134, 135, 136, 137, 138,
  156, 157, 162, 165, 166, 167, 168, 169, 170, 171, 172, 174, 176, 177, 178, 179, 180, 181, 182, 183,
  249, 250, 255, 258, 259, 260, 261, 262, 263, 264, 265, 267, 269, 270, 271, 272, 273, 274, 275, 276,
  405, 406, 411, 414, 415, 416, 417, 418, 419, 420, 421, 423, 425, 426, 427, 428, 429, 430, 431, 432,
  640, 641, 646, 649, 650, 651, 652, 653, 654, 655, 656, 658, 660, 661, 662, 663, 664, 665, 666, 667,
  970, 971, 976, 979, 980, 981, 982, 983, 984, 985, 986, 988, 990, 991, 992, 993, 994, 995, 996, 997,
  1411, 1412, 1417, 1420, 1421, 1422, 1423, 1424, 1425, 1426, 1427, 1429, 1431, 1432, 1433, 1434, 1435, 1436, 1437, 1438,
  1979, 1980, 1985, 1988, 1989, 1990, 1991, 1992, 1993, 1994, 1995, 1997, 1999, 2000, 2001, 2002, 2003, 2004, 2005, 2006,
  2690, 2691, 2696, 2699, 2700, 2701, 2702, 2703, 2704, 2705, 2706, 2708, 2710, 2711, 2712, 2713, 2714, 2715, 2716, 2717,
  3560, 3561, 3566, 3569, 3570, 3571, 3572, 3573, 3574, 3575, 3576, 3578, 3580, 3581, 3582, 3583, 3584, 3585, 3586, 3587,
  4605, 4606, 4611, 4614, 4615, 4616, 4617, 4618, 4619, 4620, 4621, 4623, 4625, 4626, 4627, 4628, 4629, 4630, 4631, 4632,
  5841
]

theorem dagBytesReal_eq_dagBytes_of_mem {id : Nat} (_h : id ∈ unchangedPinIds) :
    dagBytesReal id = dagBytes id := rfl

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealBuckets
