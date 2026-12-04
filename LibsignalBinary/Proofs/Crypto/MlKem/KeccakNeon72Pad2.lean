/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase -- proof-setup: allow-public-import

/-!
# Case-Split-Free Stack Padding & Descriptor Slice Decomposition (`KeccakNeon72Pad2`)

Provides `ptsTo_keccakSlicePairBytes` and case-split-free stack-padding decomposition lemmas
(`pad_pre_strb`, `pad0_split_last`, `pad0_merge_last`, `blk72_slots`, `blk136_slots`,
`pad1_split72`, `pad1_split136`, `pad1_merge_last8`) shared by `KeccakNeon72`,
`KeccakNeon136_06`, and `KeccakNeon136_1f` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad2

open Arm64 (leBytes64)
open Carbon (Dfrac ptsTo ptsTo_append)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (keccakSlicePairBytes)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase (
  keccakLastBlock keccakLastBlock_length stackPadBlock_eq_keccakLastBlock
)

theorem ptsTo_keccakSlicePairBytes (desc : BitVec 64) (dq : Dfrac)
    (p0 : BitVec 64) (len0 : Nat) (p1 : BitVec 64) (len1 : Nat) :
    ptsTo desc dq (keccakSlicePairBytes p0 len0 p1 len1) =
      (ptsTo desc dq (leBytes64 p0) ∗
        ptsTo (desc + 8#64) dq (leBytes64 (BitVec.ofNat 64 len0)) ∗
        ptsTo (desc + 16#64) dq (leBytes64 p1) ∗
        ptsTo (desc + 24#64) dq (leBytes64 (BitVec.ofNat 64 len1))) := by
  unfold keccakSlicePairBytes
  rw [List.append_assoc, List.append_assoc]
  have h1 : (leBytes64 p0).length +
      (leBytes64 (BitVec.ofNat 64 len0) ++ (leBytes64 p1 ++ leBytes64 (BitVec.ofNat 64 len1))).length ≤ 2 ^ 64 := by
    simp
  have h2 : (leBytes64 (BitVec.ofNat 64 len0)).length +
      (leBytes64 p1 ++ leBytes64 (BitVec.ofNat 64 len1)).length ≤ 2 ^ 64 := by
    simp
  have h3 : (leBytes64 p1).length + (leBytes64 (BitVec.ofNat 64 len1)).length ≤ 2 ^ 64 := by
    simp
  rw [ptsTo_append h1, Carbon.Pure.leBytes64_length,
    ptsTo_append h2, Carbon.Pure.leBytes64_length,
    ptsTo_append h3, Carbon.Pure.leBytes64_length]
  simp only [Carbon.atomAddr_add_off_add]

/-- Pre-`0x80` stack pad buffer (`rem ++ [ds] ++ 0^(rateBytes - 1 - rem.length)`). -/
@[expose] def padPreLast (rateBytes : Nat) (ds : BitVec 8) (rem : List (BitVec 8)) : List (BitVec 8) :=
  rem ++ [ds] ++ List.replicate (rateBytes - 1 - rem.length) 0#8

theorem padPreLast_length {rateBytes : Nat} (ds : BitVec 8) (rem : List (BitVec 8))
    (hlt : rem.length < rateBytes) :
    (padPreLast rateBytes ds rem).length = rateBytes := by
  unfold padPreLast
  simp; omega

theorem pad_pre_strb (pad : BitVec 64) {rateBytes remLen : Nat}
    (hlt : remLen < rateBytes) (hbnd : pad.toNat + rateBytes ≤ 2 ^ 64) :
    ptsTo (pad + BitVec.ofNat 64 remLen) .full (List.replicate (rateBytes - remLen) 0#8) =
      (ptsTo (pad + BitVec.ofNat 64 remLen) .full [0#8] ∗
        ptsTo (pad + BitVec.ofNat 64 (remLen + 1)) .full
          (List.replicate (rateBytes - 1 - remLen) 0#8)) := by
  have hsub : rateBytes - remLen = 1 + (rateBytes - 1 - remLen) := by omega
  rw [hsub, List.replicate_add]
  have hrep1 : List.replicate 1 (0#8) = [0#8] := rfl
  rw [hrep1, ptsTo_append (by simp; omega)]
  simp only [List.length_singleton, Carbon.atomAddr_add_off_add]

theorem pad_after_strb_merge (pad : BitVec 64) {rateBytes : Nat} (ds : BitVec 8)
    (rem : List (BitVec 8)) (_hlt : rem.length < rateBytes)
    (hbnd : pad.toNat + rateBytes ≤ 2 ^ 64) :
    (ptsTo pad .full rem ∗
      ptsTo (pad + BitVec.ofNat 64 rem.length) .full [ds] ∗
      ptsTo (pad + BitVec.ofNat 64 (rem.length + 1)) .full
        (List.replicate (rateBytes - 1 - rem.length) 0#8)) =
    ptsTo pad .full (padPreLast rateBytes ds rem) := by
  have ha : pad + BitVec.ofNat 64 (rem.length + 1) =
      (pad + BitVec.ofNat 64 rem.length) + BitVec.ofNat 64 ([ds] : List (BitVec 8)).length := by
    simp only [List.length_singleton, Carbon.atomAddr_add_off_add]
  rw [ha, ← ptsTo_append (by simp; omega), ← ptsTo_append (by simp; omega)]
  unfold padPreLast
  rw [List.append_assoc]

private theorem list_split_last_of_len {xs : List (BitVec 8)} {n : Nat}
    (hn : 0 < n) (hlen : xs.length = n) :
    xs = xs.take (n - 1) ++ [xs.getD (n - 1) 0#8] := by
  apply List.ext_getElem
  · simp [hlen]; omega
  · intro i hi1 hi2
    by_cases hi : i < n - 1
    · rw [List.getElem_append_left (by simp [hlen]; omega), List.getElem_take]
    · have heq : i = n - 1 := by omega
      subst heq
      rw [List.getElem_append_right (by simp [hlen])]
      simp [hlen, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show n - 1 < xs.length by omega)]

theorem pad0_split_last (pad : BitVec 64) {rateBytes : Nat} (hrate : 0 < rateBytes)
    (ds : BitVec 8) (rem : List (BitVec 8)) (hlt : rem.length < rateBytes)
    (hbnd : pad.toNat + rateBytes ≤ 2 ^ 64) :
    ptsTo pad .full (padPreLast rateBytes ds rem) =
      (ptsTo pad .full ((padPreLast rateBytes ds rem).take (rateBytes - 1)) ∗
        ptsTo (pad + BitVec.ofNat 64 (rateBytes - 1)) .full
          [(padPreLast rateBytes ds rem).getD (rateBytes - 1) 0#8]) := by
  have hlen := padPreLast_length ds rem hlt
  conv => lhs; rw [list_split_last_of_len hrate hlen]
  rw [ptsTo_append (by simp [hlen]; omega)]
  have htake_len : ((padPreLast rateBytes ds rem).take (rateBytes - 1)).length = rateBytes - 1 := by
    simp [hlen]
  rw [htake_len]

theorem padPreLast_or_eq_keccakLastBlock {rateBytes : Nat} (hrate : 0 < rateBytes)
    {ds : BitVec 8} (hds : ds &&& 0x80#8 = 0#8) (msg : List (BitVec 8)) :
    (padPreLast rateBytes ds (msg.drop ((msg.length / rateBytes) * rateBytes))).take (rateBytes - 1) ++
      [(padPreLast rateBytes ds (msg.drop ((msg.length / rateBytes) * rateBytes))).getD (rateBytes - 1) 0#8 ||| 0x80#8] =
    keccakLastBlock rateBytes ds msg := by
  set rem := msg.drop ((msg.length / rateBytes) * rateBytes)
  have hdiv : (msg.length / rateBytes) * rateBytes + msg.length % rateBytes = msg.length := by
    have := Nat.div_add_mod msg.length rateBytes
    rw [Nat.mul_comm] at this
    exact this
  have hrem_len : rem.length = msg.length % rateBytes := by simp [rem]; omega
  have hrem_lt : rem.length < rateBytes := by rw [hrem_len]; exact Nat.mod_lt _ hrate
  have hpre_eq : padPreLast rateBytes ds rem =
      rem ++ [ds] ++ List.replicate (rateBytes - 1 - msg.length % rateBytes) 0#8 := by
    unfold padPreLast; rw [hrem_len]
  rw [← stackPadBlock_eq_keccakLastBlock hrate hds msg]
  change (padPreLast rateBytes ds rem).take (rateBytes - 1) ++
      [(padPreLast rateBytes ds rem).getD (rateBytes - 1) 0#8 ||| 0x80#8] =
    (rem ++ [ds] ++ List.replicate (rateBytes - 1 - msg.length % rateBytes) 0#8).set (rateBytes - 1)
      ((rem ++ [ds] ++ List.replicate (rateBytes - 1 - msg.length % rateBytes) 0#8).getD (rateBytes - 1) 0#8 ||| 0x80#8)
  rw [← hpre_eq]
  have hlen := padPreLast_length ds rem hrem_lt
  apply List.ext_getElem
  · simp [hlen]; omega
  · intro i hi1 hi2
    by_cases hi : i < rateBytes - 1
    · rw [List.getElem_append_left (by simp [hlen]; omega), List.getElem_take,
        List.getElem_set_ne (by omega)]
    · have heq : i = rateBytes - 1 := by simp [hlen] at hi2; omega
      subst heq
      rw [List.getElem_append_right (by simp [hlen]), List.getElem_set_self (by omega)]
      simp [hlen]

theorem pad0_merge_last (pad : BitVec 64) {rateBytes : Nat} (hrate : 0 < rateBytes)
    {ds : BitVec 8} (hds : ds &&& 0x80#8 = 0#8) (msg : List (BitVec 8))
    (hbnd : pad.toNat + rateBytes ≤ 2 ^ 64) :
    (ptsTo pad .full ((padPreLast rateBytes ds (msg.drop ((msg.length / rateBytes) * rateBytes))).take (rateBytes - 1)) ∗
      ptsTo (pad + BitVec.ofNat 64 (rateBytes - 1)) .full
        [(padPreLast rateBytes ds (msg.drop ((msg.length / rateBytes) * rateBytes))).getD (rateBytes - 1) 0#8 ||| 0x80#8]) =
    ptsTo pad .full (keccakLastBlock rateBytes ds msg) := by
  set rem := msg.drop ((msg.length / rateBytes) * rateBytes)
  have hdiv : (msg.length / rateBytes) * rateBytes + msg.length % rateBytes = msg.length := by
    have := Nat.div_add_mod msg.length rateBytes
    rw [Nat.mul_comm] at this
    exact this
  have hrem_lt : rem.length < rateBytes := by
    have : rem.length = msg.length % rateBytes := by simp [rem]; omega
    rw [this]; exact Nat.mod_lt _ hrate
  have hlen := padPreLast_length ds rem hrem_lt
  have htake_len : ((padPreLast rateBytes ds rem).take (rateBytes - 1)).length = rateBytes - 1 := by
    simp [hlen]
  have ha : pad + BitVec.ofNat 64 (rateBytes - 1) =
      pad + BitVec.ofNat 64 ((padPreLast rateBytes ds rem).take (rateBytes - 1)).length := by
    rw [htake_len]
  rw [ha, ← ptsTo_append (by simp [htake_len]; omega)]
  congr 1
  exact padPreLast_or_eq_keccakLastBlock hrate hds msg

private theorem ptsTo_split_at (base : BitVec 64) (xs ys : List (BitVec 8))
    (off : Nat) (hxs : xs.length = off) (hbnd : off + ys.length ≤ 2 ^ 64) :
    ptsTo base .full (xs ++ ys) =
      (ptsTo base .full xs ∗ ptsTo (base + BitVec.ofNat 64 off) .full ys) := by
  rw [ptsTo_append (by omega), hxs]

private theorem readSlice_eq_drop_take (bs : List (BitVec 8)) (off len : Nat)
    (_hle : off + len ≤ bs.length) :
    Carbon.Pure.readSlice bs off len = (bs.drop off).take len := by
  unfold Carbon.Pure.readSlice
  rfl

private theorem take_add_split (xs : List (BitVec 8)) (m n : Nat) :
    xs.take (m + n) = xs.take m ++ (xs.drop m).take n := by
  induction m generalizing xs with
  | zero => simp
  | succ k ih =>
    cases xs with
    | nil => simp
    | cons x tl =>
      rw [Nat.succ_add]
      simp [ih tl]

theorem blk72_slots (pad : BitVec 64) (blk : List (BitVec 8)) (hlen : blk.length = 72) :
    ptsTo pad .full blk =
      (ptsTo pad .full (Carbon.Pure.readSlice blk 0 32) ∗
        ptsTo (pad + 32#64) .full (Carbon.Pure.readSlice blk 32 32) ∗
        ptsTo (pad + 64#64) .full (Carbon.Pure.readSlice blk 64 8)) := by
  rw [readSlice_eq_drop_take blk 0 32 (by omega),
    readSlice_eq_drop_take blk 32 32 (by omega),
    readSlice_eq_drop_take blk 64 8 (by omega)]
  have heq : blk = (blk.drop 0).take 32 ++ ((blk.drop 32).take 32 ++ (blk.drop 64).take 8) := by
    have h64 : (blk.drop 64).take 8 = blk.drop 64 := List.take_of_length_le (by simp [hlen])
    rw [h64]
    have h32 : (blk.drop 32).take 32 ++ blk.drop 64 = blk.drop 32 := by
      rw [show (64 : Nat) = 32 + 32 from rfl, ← List.drop_drop, List.take_append_drop]
    rw [h32, List.drop_zero, List.take_append_drop]
  conv => lhs; rw [heq]
  rw [ptsTo_split_at pad _ _ 32 (by simp [hlen]) (by simp [hlen]),
    ptsTo_split_at (pad + 32#64) _ _ 32 (by simp [hlen]) (by simp [hlen])]
  simp only [Carbon.atomAddr_add_off_add]

theorem blk136_slots (pad : BitVec 64) (blk : List (BitVec 8)) (hlen : blk.length = 136) :
    ptsTo pad .full blk =
      (ptsTo pad .full (Carbon.Pure.readSlice blk 0 32) ∗
        ptsTo (pad + 32#64) .full (Carbon.Pure.readSlice blk 32 32) ∗
        ptsTo (pad + 64#64) .full (Carbon.Pure.readSlice blk 64 32) ∗
        ptsTo (pad + 96#64) .full (Carbon.Pure.readSlice blk 96 32) ∗
        ptsTo (pad + 128#64) .full (Carbon.Pure.readSlice blk 128 8)) := by
  rw [readSlice_eq_drop_take blk 0 32 (by omega),
    readSlice_eq_drop_take blk 32 32 (by omega),
    readSlice_eq_drop_take blk 64 32 (by omega),
    readSlice_eq_drop_take blk 96 32 (by omega),
    readSlice_eq_drop_take blk 128 8 (by omega)]
  have heq : blk = (blk.drop 0).take 32 ++ ((blk.drop 32).take 32 ++
      ((blk.drop 64).take 32 ++ ((blk.drop 96).take 32 ++ (blk.drop 128).take 8))) := by
    have h128 : (blk.drop 128).take 8 = blk.drop 128 := List.take_of_length_le (by simp [hlen])
    rw [h128]
    have h96 : (blk.drop 96).take 32 ++ blk.drop 128 = blk.drop 96 := by
      rw [show (128 : Nat) = 96 + 32 from rfl, ← List.drop_drop, List.take_append_drop]
    have h64 : (blk.drop 64).take 32 ++ blk.drop 96 = blk.drop 64 := by
      rw [show (96 : Nat) = 64 + 32 from rfl, ← List.drop_drop, List.take_append_drop]
    have h32 : (blk.drop 32).take 32 ++ blk.drop 64 = blk.drop 32 := by
      rw [show (64 : Nat) = 32 + 32 from rfl, ← List.drop_drop, List.take_append_drop]
    rw [h96, h64, h32, List.drop_zero, List.take_append_drop]
  conv => lhs; rw [heq]
  rw [ptsTo_split_at pad _ _ 32 (by simp [hlen]) (by simp [hlen]),
    ptsTo_split_at (pad + 32#64) _ _ 32 (by simp [hlen]) (by simp [hlen]),
    ptsTo_split_at ((pad + 32#64) + 32#64) _ _ 32 (by simp [hlen]) (by simp [hlen]),
    ptsTo_split_at (((pad + 32#64) + 32#64) + 32#64) _ _ 32 (by simp [hlen]) (by simp [hlen])]
  simp only [Carbon.atomAddr_add_off_add]

theorem padPreLast_take_eq_lastBlock_take {rateBytes : Nat} (hrate : 0 < rateBytes)
    {ds : BitVec 8} (hds : ds &&& 0x80#8 = 0#8) (msg : List (BitVec 8)) :
    (padPreLast rateBytes ds (msg.drop ((msg.length / rateBytes) * rateBytes))).take (rateBytes - 1) =
      (keccakLastBlock rateBytes ds msg).take (rateBytes - 1) := by
  have hdiv : (msg.length / rateBytes) * rateBytes + msg.length % rateBytes = msg.length := by
    have := Nat.div_add_mod msg.length rateBytes
    rw [Nat.mul_comm] at this
    exact this
  have hrem_lt : (msg.drop ((msg.length / rateBytes) * rateBytes)).length < rateBytes := by
    have : (msg.drop ((msg.length / rateBytes) * rateBytes)).length = msg.length % rateBytes := by
      simp; omega
    rw [this]; exact Nat.mod_lt _ hrate
  have hlen := padPreLast_length ds (msg.drop ((msg.length / rateBytes) * rateBytes)) hrem_lt
  rw [← padPreLast_or_eq_keccakLastBlock hrate hds msg,
    List.take_append_of_le_length (by simp [hlen]), List.take_take, Nat.min_self]

theorem pad1_split72 (pad : BitVec 64) {ds : BitVec 8} (hds : ds &&& 0x80#8 = 0#8)
    (msg : List (BitVec 8)) (hbnd : pad.toNat + 72 ≤ 2 ^ 64) :
    ptsTo pad .full (padPreLast 72 ds (msg.drop ((msg.length / 72) * 72))) =
      (ptsTo pad .full (Carbon.Pure.readSlice (keccakLastBlock 72 ds msg) 0 32) ∗
        ptsTo (pad + 32#64) .full (Carbon.Pure.readSlice (keccakLastBlock 72 ds msg) 32 32) ∗
        ptsTo (pad + 64#64) .full (((keccakLastBlock 72 ds msg).drop 64).take 7) ∗
        ptsTo (pad + 71#64) .full
          [(padPreLast 72 ds (msg.drop ((msg.length / 72) * 72))).getD 71 0#8]) := by
  have hdiv : (msg.length / 72) * 72 + msg.length % 72 = msg.length := by
    have := Nat.div_add_mod msg.length 72; rw [Nat.mul_comm] at this; exact this
  have hrem_lt : (msg.drop ((msg.length / 72) * 72)).length < 72 := by
    have : (msg.drop ((msg.length / 72) * 72)).length = msg.length % 72 := by simp; omega
    rw [this]; exact Nat.mod_lt _ (by decide)
  have hblk_len : (keccakLastBlock 72 ds msg).length = 72 := keccakLastBlock_length 72 ds msg
  rw [pad0_split_last pad (by decide) ds _ hrem_lt hbnd,
    padPreLast_take_eq_lastBlock_take (by decide) hds msg]
  set blk := keccakLastBlock 72 ds msg
  rw [readSlice_eq_drop_take blk 0 32 (by omega), readSlice_eq_drop_take blk 32 32 (by omega)]
  have h71 : blk.take 71 = (blk.drop 0).take 32 ++ ((blk.drop 32).take 32 ++ (blk.drop 64).take 7) := by
    rw [show (71 : Nat) = 32 + 39 from rfl, take_add_split blk 32 39,
      show (39 : Nat) = 32 + 7 from rfl, take_add_split (blk.drop 32) 32 7,
      List.drop_drop, List.drop_zero]
  rw [h71, ptsTo_split_at pad _ _ 32 (by simp [hblk_len]) (by simp [hblk_len]),
    ptsTo_split_at (pad + 32#64) _ _ 32 (by simp [hblk_len]) (by simp [hblk_len])]
  simp only [Carbon.atomAddr_add_off_add, Carbon.sepConj_assoc]

theorem pad1_split136 (pad : BitVec 64) {ds : BitVec 8} (hds : ds &&& 0x80#8 = 0#8)
    (msg : List (BitVec 8)) (hbnd : pad.toNat + 136 ≤ 2 ^ 64) :
    ptsTo pad .full (padPreLast 136 ds (msg.drop ((msg.length / 136) * 136))) =
      (ptsTo pad .full (Carbon.Pure.readSlice (keccakLastBlock 136 ds msg) 0 32) ∗
        ptsTo (pad + 32#64) .full (Carbon.Pure.readSlice (keccakLastBlock 136 ds msg) 32 32) ∗
        ptsTo (pad + 64#64) .full (Carbon.Pure.readSlice (keccakLastBlock 136 ds msg) 64 32) ∗
        ptsTo (pad + 96#64) .full (Carbon.Pure.readSlice (keccakLastBlock 136 ds msg) 96 32) ∗
        ptsTo (pad + 128#64) .full (((keccakLastBlock 136 ds msg).drop 128).take 7) ∗
        ptsTo (pad + 135#64) .full
          [(padPreLast 136 ds (msg.drop ((msg.length / 136) * 136))).getD 135 0#8]) := by
  have hdiv : (msg.length / 136) * 136 + msg.length % 136 = msg.length := by
    have := Nat.div_add_mod msg.length 136; rw [Nat.mul_comm] at this; exact this
  have hrem_lt : (msg.drop ((msg.length / 136) * 136)).length < 136 := by
    have : (msg.drop ((msg.length / 136) * 136)).length = msg.length % 136 := by simp; omega
    rw [this]; exact Nat.mod_lt _ (by decide)
  have hblk_len : (keccakLastBlock 136 ds msg).length = 136 := keccakLastBlock_length 136 ds msg
  rw [pad0_split_last pad (by decide) ds _ hrem_lt hbnd,
    padPreLast_take_eq_lastBlock_take (by decide) hds msg]
  set blk := keccakLastBlock 136 ds msg
  rw [readSlice_eq_drop_take blk 0 32 (by omega),
    readSlice_eq_drop_take blk 32 32 (by omega),
    readSlice_eq_drop_take blk 64 32 (by omega),
    readSlice_eq_drop_take blk 96 32 (by omega)]
  have h135 : blk.take 135 = (blk.drop 0).take 32 ++ ((blk.drop 32).take 32 ++
      ((blk.drop 64).take 32 ++ ((blk.drop 96).take 32 ++ (blk.drop 128).take 7))) := by
    rw [show (135 : Nat) = 32 + 103 from rfl, take_add_split blk 32 103,
      show (103 : Nat) = 32 + 71 from rfl, take_add_split (blk.drop 32) 32 71, List.drop_drop,
      show (71 : Nat) = 32 + 39 from rfl, take_add_split (blk.drop (32 + 32)) 32 39, List.drop_drop,
      show (39 : Nat) = 32 + 7 from rfl, take_add_split (blk.drop (32 + 32 + 32)) 32 7, List.drop_drop,
      List.drop_zero]
  rw [h135,
    ptsTo_split_at pad _ _ 32 (by simp [hblk_len]) (by simp [hblk_len]),
    ptsTo_split_at (pad + 32#64) _ _ 32 (by simp [hblk_len]) (by simp [hblk_len]),
    ptsTo_split_at ((pad + 32#64) + 32#64) _ _ 32 (by simp [hblk_len]) (by simp [hblk_len]),
    ptsTo_split_at (((pad + 32#64) + 32#64) + 32#64) _ _ 32 (by simp [hblk_len]) (by simp [hblk_len])]
  simp only [Carbon.atomAddr_add_off_add, Carbon.sepConj_assoc]

theorem pad1_merge_last8 (pad : BitVec 64) {rateBytes : Nat} (hrate : 8 ≤ rateBytes)
    {ds : BitVec 8} (hds : ds &&& 0x80#8 = 0#8) (msg : List (BitVec 8))
    (_hbnd : pad.toNat + rateBytes ≤ 2 ^ 64) :
    (ptsTo (pad + BitVec.ofNat 64 (rateBytes - 8)) .full
        (((keccakLastBlock rateBytes ds msg).drop (rateBytes - 8)).take 7) ∗
      ptsTo (pad + BitVec.ofNat 64 (rateBytes - 1)) .full
        [(padPreLast rateBytes ds (msg.drop ((msg.length / rateBytes) * rateBytes))).getD (rateBytes - 1) 0#8 ||| 0x80#8]) =
    ptsTo (pad + BitVec.ofNat 64 (rateBytes - 8)) .full
      (Carbon.Pure.readSlice (keccakLastBlock rateBytes ds msg) (rateBytes - 8) 8) := by
  have hblk_len : (keccakLastBlock rateBytes ds msg).length = rateBytes :=
    keccakLastBlock_length rateBytes ds msg
  have h7 : (((keccakLastBlock rateBytes ds msg).drop (rateBytes - 8)).take 7).length = 7 := by
    simp [hblk_len]; omega
  have ha : pad + BitVec.ofNat 64 (rateBytes - 1) =
      (pad + BitVec.ofNat 64 (rateBytes - 8)) +
        BitVec.ofNat 64 (((keccakLastBlock rateBytes ds msg).drop (rateBytes - 8)).take 7).length := by
    rw [h7, Carbon.atomAddr_add_off_add, show (rateBytes - 8) + 7 = rateBytes - 1 by omega]
  rw [ha, ← ptsTo_append (by simp [h7]),
    readSlice_eq_drop_take (keccakLastBlock rateBytes ds msg) (rateBytes - 8) 8 (by omega)]
  congr 1
  have htake8 : ((keccakLastBlock rateBytes ds msg).drop (rateBytes - 8)).take 8 =
      (keccakLastBlock rateBytes ds msg).drop (rateBytes - 8) :=
    List.take_of_length_le (by simp [hblk_len]; omega)
  rw [htake8]
  have hor := padPreLast_or_eq_keccakLastBlock (show 0 < rateBytes by omega) hds msg
  have hdiv : (msg.length / rateBytes) * rateBytes + msg.length % rateBytes = msg.length := by
    have := Nat.div_add_mod msg.length rateBytes; rw [Nat.mul_comm] at this; exact this
  have hrem_lt : (msg.drop ((msg.length / rateBytes) * rateBytes)).length < rateBytes := by
    have : (msg.drop ((msg.length / rateBytes) * rateBytes)).length = msg.length % rateBytes := by
      simp; omega
    rw [this]; exact Nat.mod_lt _ (by omega)
  have hpre_len := padPreLast_length ds (msg.drop ((msg.length / rateBytes) * rateBytes)) hrem_lt
  have hl : ((padPreLast rateBytes ds (msg.drop ((msg.length / rateBytes) * rateBytes))).take (rateBytes - 1)).length =
      rateBytes - 1 := by simp [hpre_len]
  have hlast_byte : (keccakLastBlock rateBytes ds msg).getD (rateBytes - 1) 0#8 =
      (padPreLast rateBytes ds (msg.drop ((msg.length / rateBytes) * rateBytes))).getD (rateBytes - 1) 0#8 ||| 0x80#8 := by
    rw [← hor, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl, Nat.sub_self]
    rfl
  rw [← hlast_byte]
  set blk := keccakLastBlock rateBytes ds msg
  apply List.ext_getElem
  · simp [hblk_len]; omega
  · intro i hi1 hi2
    by_cases hi : i < 7
    · rw [List.getElem_append_left (by simp [hblk_len]; omega), List.getElem_take, List.getElem_drop]
    · have heq : i = 7 := by simp [hblk_len] at hi2; omega
      subst heq
      rw [List.getElem_append_right (by simp [hblk_len])]
      have h7' : ((blk.drop (rateBytes - 8)).take 7).length = 7 := h7
      simp only [h7', Nat.sub_self, List.getElem_singleton, List.getElem_drop,
        List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show rateBytes - 1 < blk.length by omega), Option.getD_some,
        show rateBytes - 8 + 7 = rateBytes - 1 by omega]

end LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad2
