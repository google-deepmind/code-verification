/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5b -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.SpqrV1Sync.Codec.Varint

/-!
# Pooled Fresh-`Vec<u8>` Costs & Canonical Wire Peeling (`Spqr.PoolAlloc4b1`)

Part of [LibsignalBinary](../../../README.md).

Establishes:
1. Fresh-`Vec<u8>` pooled `bytes::merge` cost functions (`bytesFreshPoolPhys`,
   `bytesFreshPoolSlots6400`) and `Vec<Vec<u8>>` `grow_one` schedules (`polyCapAt`,
   `polyGrowStepPhys`, `polyGrowStepSlots6400`) for `≤ 16` slices.
2. Pure canonical-wire peeling lemmas (`decodeVarint_encodeVarint`, `peel_key`,
   `encode*Field_append`, `mergeBytes_encodeVarint`) for deterministic field-by-field stepping.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.PoolAlloc4b1

open VerifiedLibraries.RustStd (rawVecGrowCapGen rawVecMinNonZeroCap)
open CryptoVerification.LibsignalSpqrV1.Proto (
  MIN_TAG WireType checkWireType decodeKey decodeVarint encodeBoolField encodeBytesField
  encodeBytesUncond encodeInt32Field encodeKey encodeMessage encodeOptMessage
  encodeRepeatedBytes encodeRepeatedMessage encodeUint32Field encodeUint64Field
  encodeVarint mergeBytes takeExact
)
open CryptoVerification.SpqrV1Sync.Codec (proto_decodeVarint_encodeVarint)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (poolAllocSlots6400)

/-! ## 1. Pooled `bytes::merge` (`oldCap = 0`) & `Vec<Vec<u8>>` Growth Costs -/

/-- Physical-byte cost on `DeserHeap0` of `prost::encoding::bytes::merge` into a `cap = 0` `Vec<u8>`. -/
@[expose] def bytesFreshPoolPhys (n : Nat) : Nat :=
  if n = 0 then 0 else if n ≤ 126 then 768 else 4 * n + 49152

/-- `1/6400`-slot cost on `DeserHeap0` of `prost::encoding::bytes::merge` into a `cap = 0` `Vec<u8>`. -/
@[expose] def bytesFreshPoolSlots6400 (n : Nat) : Nat :=
  if n = 0 then 0 else if n ≤ 64 then 750 else if n ≤ 126 then 1250 else 51200

theorem rawVecGrowCapGen_u8_zero {n : Nat} (_hn : 1 ≤ n) :
    rawVecGrowCapGen 1 0 n = max 8 n := by
  unfold rawVecGrowCapGen rawVecMinNonZeroCap
  have h0 : Nat.max n 0 = n := Nat.max_zero n
  simp only [↓reduceIte, Nat.mul_zero, h0]
  exact Nat.max_comm n 8

theorem bytesFreshPoolPhys_ge_allocs {n : Nat} (hn : 1 ≤ n) :
    poolAllocPhys n + poolAllocPhys (rawVecGrowCapGen 1 0 n) ≤ bytesFreshPoolPhys n := by
  rw [rawVecGrowCapGen_u8_zero hn]
  unfold bytesFreshPoolPhys poolAllocPhys
  by_cases h126 : n ≤ 126
  · have hm1 : ¬ max 8 n = 0 := by omega
    have hm2 : max 8 n ≤ 126 := by omega
    have hn0 : ¬ n = 0 := by omega
    simp only [hn0, h126, hm1, hm2, ↓reduceIte]
    omega
  · have hm0 : max 8 n = n := by omega
    have hn0 : ¬ n = 0 := by omega
    rw [hm0]
    simp only [hn0, h126, ↓reduceIte]
    omega

theorem bytesFreshPoolSlots6400_ge_allocs {n : Nat} (hn : 1 ≤ n) :
    poolAllocSlots6400 n + poolAllocSlots6400 (rawVecGrowCapGen 1 0 n) ≤
      bytesFreshPoolSlots6400 n := by
  rw [rawVecGrowCapGen_u8_zero hn]
  unfold bytesFreshPoolSlots6400 poolAllocSlots6400
  by_cases h64 : n ≤ 64
  · have hm0 : ¬ max 8 n = 0 := by omega
    have hm64 : max 8 n ≤ 64 := by omega
    have hn0 : ¬ n = 0 := by omega
    simp only [hn0, h64, hm0, hm64, ↓reduceIte]
    omega
  · by_cases h126 : n ≤ 126
    · have hm_eq : max 8 n = n := by omega
      have hn0 : ¬ n = 0 := by omega
      rw [hm_eq]
      by_cases h108 : n ≤ 108 <;> simp only [hn0, h64, h108, h126, ↓reduceIte] <;> omega
    · have hm_eq : max 8 n = n := by omega
      have hn0 : ¬ n = 0 := by omega
      have h108 : ¬ n ≤ 108 := by omega
      rw [hm_eq]
      simp only [hn0, h64, h108, h126, ↓reduceIte]
      omega

theorem bytesFreshPoolPhys_le_linear (n : Nat) :
    bytesFreshPoolPhys n ≤ 4 * n + 49152 := by
  unfold bytesFreshPoolPhys
  split <;> [omega; (split <;> omega)]

theorem bytesFreshPoolSlots6400_le_max (n : Nat) :
    bytesFreshPoolSlots6400 n ≤ 51200 := by
  unfold bytesFreshPoolSlots6400
  split <;> [omega; (split <;> [omega; (split <;> omega)])]

/-- Exact `Vec<Vec<u8>>` capacity after pushing `idx` elements (`idx ≤ 16`) starting from `0`. -/
@[expose] def polyCapAt (idx : Nat) : Nat :=
  if idx = 0 then 0 else if idx ≤ 4 then 4 else if idx ≤ 8 then 8 else 16

/-- Marginal `grow_one` physical-byte cost when pushing at index `idx < 16`. -/
@[expose] def polyGrowStepPhys (idx : Nat) : Nat :=
  if idx = 0 then poolAllocPhys 96
  else if idx = 4 then poolAllocPhys 192
  else if idx = 8 then poolAllocPhys 384
  else 0

/-- Marginal `grow_one` `1/6400`-slot cost when pushing at index `idx < 16`. -/
@[expose] def polyGrowStepSlots6400 (idx : Nat) : Nat :=
  if idx = 0 then poolAllocSlots6400 96
  else if idx = 4 then poolAllocSlots6400 192
  else if idx = 8 then poolAllocSlots6400 384
  else 0

/-- Remaining repeated-`bytes` decode cost from index `idx` on slice tail `vs`. -/
@[expose] def repeatedBytesPoolPhys : Nat → List (List (BitVec 8)) → Nat
  | _, [] => 0
  | idx, v :: vs =>
    polyGrowStepPhys idx + bytesFreshPoolPhys v.length + repeatedBytesPoolPhys (idx + 1) vs

/-- Remaining repeated-`bytes` `1/6400`-slot cost from index `idx` on slice tail `vs`. -/
@[expose] def repeatedBytesPoolSlots6400 : Nat → List (List (BitVec 8)) → Nat
  | _, [] => 0
  | idx, v :: vs =>
    polyGrowStepSlots6400 idx + bytesFreshPoolSlots6400 v.length +
      repeatedBytesPoolSlots6400 (idx + 1) vs

private def remGrowPhys (idx : Nat) : Nat :=
  if idx = 0 then 50688 else if idx ≤ 4 then 50304 else if idx ≤ 8 then 25344 else 0

private def remGrowSlots6400 (idx : Nat) : Nat :=
  if idx = 0 then 51750 else if idx ≤ 4 then 51200 else if idx ≤ 8 then 25600 else 0

private theorem remGrowPhys_step (idx : Nat) :
    polyGrowStepPhys idx + remGrowPhys (idx + 1) ≤ remGrowPhys idx := by
  unfold polyGrowStepPhys remGrowPhys poolAllocPhys
  by_cases h0 : idx = 0
  · subst h0; decide
  · by_cases h4 : idx = 4
    · subst h4; decide
    · by_cases h8 : idx = 8
      · subst h8; decide
      · by_cases hle4 : idx ≤ 4 <;> by_cases hle8 : idx ≤ 8 <;>
          by_cases hle4' : idx + 1 ≤ 4 <;> by_cases hle8' : idx + 1 ≤ 8 <;>
          simp [h0, h4, h8, hle4, hle8, hle4', hle8'] <;> omega

private theorem remGrowSlots6400_step (idx : Nat) :
    polyGrowStepSlots6400 idx + remGrowSlots6400 (idx + 1) ≤ remGrowSlots6400 idx := by
  unfold polyGrowStepSlots6400 remGrowSlots6400 poolAllocSlots6400
  by_cases h0 : idx = 0
  · subst h0; decide
  · by_cases h4 : idx = 4
    · subst h4; decide
    · by_cases h8 : idx = 8
      · subst h8; decide
      · by_cases hle4 : idx ≤ 4 <;> by_cases hle8 : idx ≤ 8 <;>
          by_cases hle4' : idx + 1 ≤ 4 <;> by_cases hle8' : idx + 1 ≤ 8 <;>
          simp [h0, h4, h8, hle4, hle8, hle4', hle8'] <;> omega

private theorem repeatedBytesPool_bounds_aux :
    ∀ (vs : List (List (BitVec 8))) (idx : Nat),
      repeatedBytesPoolPhys idx vs ≤
        remGrowPhys idx + 4 * (vs.map (fun b => b.length + 22)).sum + 49152 * vs.length ∧
      repeatedBytesPoolSlots6400 idx vs ≤
        remGrowSlots6400 idx + 51200 * vs.length
  | [], idx => by simp [repeatedBytesPoolPhys, repeatedBytesPoolSlots6400]
  | v :: vs, idx => by
    obtain ⟨ihP, ihS⟩ := repeatedBytesPool_bounds_aux vs (idx + 1)
    have hgP := remGrowPhys_step idx
    have hgS := remGrowSlots6400_step idx
    have hbP := bytesFreshPoolPhys_le_linear v.length
    have hbS := bytesFreshPoolSlots6400_le_max v.length
    simp only [repeatedBytesPoolPhys, repeatedBytesPoolSlots6400, List.length_cons,
      List.map_cons, List.sum_cons]
    constructor <;> omega

theorem repeatedBytesPoolPhys_zero_le (vs : List (List (BitVec 8))) (_hlen : vs.length ≤ 16) :
    repeatedBytesPoolPhys 0 vs ≤
      (if vs = [] then 0 else 50688) + 4 * (vs.map (fun b => b.length + 22)).sum +
        49152 * vs.length := by
  cases vs with
  | nil => simp [repeatedBytesPoolPhys]
  | cons v tl =>
    have h := (repeatedBytesPool_bounds_aux (v :: tl) 0).1
    simpa [remGrowPhys] using h

theorem repeatedBytesPoolSlots6400_zero_le (vs : List (List (BitVec 8))) (_hlen : vs.length ≤ 16) :
    repeatedBytesPoolSlots6400 0 vs ≤
      (if vs = [] then 0 else 51750) + 51200 * vs.length := by
  cases vs with
  | nil => simp [repeatedBytesPoolSlots6400]
  | cons v tl =>
    have h := (repeatedBytesPool_bounds_aux (v :: tl) 0).2
    simpa [remGrowSlots6400] using h

/-! ## 2. Canonical Wire Peeling Lemmas (`decodeVarint_encodeVarint`, `peel_key`, `encode*`) -/

/-- Round-trip peeling for `Proto.encodeVarint` followed by arbitrary suffix `rest`. -/
theorem decodeVarint_encodeVarint (v : BitVec 64) (rest : List (BitVec 8)) :
    decodeVarint (encodeVarint v ++ rest) = .ok (v, rest) :=
  proto_decodeVarint_encodeVarint v rest

/-- Canonical key varint emitted by `Proto.encodeKey tag wt`. -/
@[expose] def wireKeyVal (tag : BitVec 32) (wt : WireType) : BitVec 64 :=
  ((tag <<< 3) ||| wt.toU32).zeroExtend 64

private theorem bit32_lt8_false {c i : Nat} (hc : c < 2 ^ 3) (hi : i < 32) (h3 : 3 ≤ i) :
    (BitVec.ofNat 32 c).getLsbD i = false := by
  rw [BitVec.getLsbD_ofNat]
  have hlt : c < 2 ^ i := Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide : 0 < 2) h3)
  simp [hi, Nat.testBit_lt_two_pow hlt]

private theorem shl3_and_wt_zero (tag : BitVec 32) (wt : WireType) :
    (tag <<< 3) &&& wt.toU32 = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero, hi,
    decide_true, Bool.true_and, Bool.and_eq_false_imp]
  intro hnot3
  have h3 : 3 ≤ i := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hnot3
    exact Nat.not_lt.mp hnot3.1
  cases wt <;> exact bit32_lt8_false (by decide) hi h3

private theorem wireKeyVal_toNat (tag : BitVec 32) (wt : WireType) (h2 : tag.toNat < 2 ^ 29) :
    (wireKeyVal tag wt).toNat = 8 * tag.toNat + wt.toU32.toNat := by
  have hwt : wt.toU32.toNat < 8 := by cases wt <;> decide
  have hsh : (tag <<< 3).toNat = 8 * tag.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have horr : (tag <<< 3) ||| wt.toU32 = (tag <<< 3) + wt.toU32 :=
    (BitVec.add_eq_or_of_and_eq_zero (tag <<< 3) wt.toU32 (shl3_and_wt_zero tag wt)).symm
  unfold wireKeyVal
  rw [horr]
  change (((tag <<< 3) + wt.toU32).setWidth 64).toNat = 8 * tag.toNat + wt.toU32.toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, hsh]
  omega

private theorem ofU64_wireKeyVal (tag : BitVec 32) (wt : WireType) (h2 : tag.toNat < 2 ^ 29) :
    WireType.ofU64? (wireKeyVal tag wt &&& 7#64) = some wt := by
  have hkv := wireKeyVal_toNat tag wt h2
  have hwt : wt.toU32.toNat < 8 := by cases wt <;> decide
  have hand : (wireKeyVal tag wt &&& 7#64) = wt.toU32.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, hkv]
    change (8 * tag.toNat + wt.toU32.toNat) &&& 7 = (wt.toU32.setWidth 64).toNat
    rw [BitVec.toNat_setWidth]
    have hmod : (8 * tag.toNat + wt.toU32.toNat) % 8 = wt.toU32.toNat := by omega
    rw [Nat.and_two_pow_sub_one_eq_mod _ 3, hmod]
    omega
  rw [hand]
  cases wt <;> rfl

theorem peel_key (tag : BitVec 32) (wt : WireType) (rest : List (BitVec 8))
    (h1 : 1 ≤ tag.toNat) (h2 : tag.toNat < 2 ^ 29) :
    decodeVarint (encodeKey tag wt ++ rest) = .ok (wireKeyVal tag wt, rest) ∧
    decodeKey (encodeKey tag wt ++ rest) = .ok ((tag, wt), rest) := by
  have hdv := decodeVarint_encodeVarint (wireKeyVal tag wt) rest
  have hkv := wireKeyVal_toNat tag wt h2
  have hwt : wt.toU32.toNat < 8 := by cases wt <;> decide
  refine ⟨hdv, ?_⟩
  unfold decodeKey encodeKey
  change (do
    let (v, r) ← decodeVarint (encodeVarint (wireKeyVal tag wt) ++ rest)
    _) = _
  rw [hdv]
  have hnot_gt : ¬ (0xffffffff#64 < wireKeyVal tag wt) := by
    rw [BitVec.lt_def, hkv]; change ¬ (4294967295 < 8 * tag.toNat + wt.toU32.toNat); omega
  have htag_tr : (wireKeyVal tag wt >>> 3).truncate 32 = tag := by
    apply BitVec.eq_of_toNat_eq
    change ((wireKeyVal tag wt >>> 3).setWidth 32).toNat = tag.toNat
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hkv, Nat.shiftRight_eq_div_pow]
    change ((8 * tag.toNat + wt.toU32.toNat) / 8) % 2 ^ 32 = tag.toNat
    omega
  have hnot_min : ¬ (tag < MIN_TAG) := by
    rw [BitVec.lt_def]; change ¬ (tag.toNat < 1); omega
  simp only [Bind.bind, Except.bind, ofU64_wireKeyVal tag wt h2, hnot_gt, ↓reduceIte,
    htag_tr, hnot_min]

private theorem takeExact_append_exact :
    ∀ (v rest : List (BitVec 8)), takeExact v.length (v ++ rest) = .ok (v, rest)
  | [], _ => rfl
  | _ :: xs, rest => by simp [takeExact, takeExact_append_exact xs rest, Bind.bind, Except.bind]

theorem mergeBytes_encodeVarint (v rest : List (BitVec 8)) (hv : v.length < 2 ^ 64) :
    mergeBytes .lengthDelimited
      (encodeVarint (BitVec.ofNat 64 v.length) ++ (v ++ rest)) = .ok (v, rest) := by
  unfold mergeBytes checkWireType
  simp only [Bind.bind, Except.bind]
  rw [decodeVarint_encodeVarint]
  have hlen : (BitVec.ofNat 64 v.length).toNat = v.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hv
  dsimp only
  rw [hlen]
  exact takeExact_append_exact v rest

theorem encodeBoolField_append (tag : BitVec 32) (b : Bool) (rest : List (BitVec 8)) :
    encodeBoolField tag b ++ rest =
      if b then encodeKey tag .varint ++ (encodeVarint 1#64 ++ rest) else rest := by
  cases b
  · simp [encodeBoolField]
  · have h1 : ([1#8] : List (BitVec 8)) = encodeVarint 1#64 := rfl
    simp [encodeBoolField, h1, List.append_assoc]

theorem encodeUint32Field_append (tag v : BitVec 32) (rest : List (BitVec 8)) :
    encodeUint32Field tag v ++ rest =
      if v = 0#32 then rest
      else encodeKey tag .varint ++ (encodeVarint (v.zeroExtend 64) ++ rest) := by
  by_cases hv : v = 0#32 <;> simp [encodeUint32Field, hv, List.append_assoc]

theorem encodeUint64Field_append (tag : BitVec 32) (v : BitVec 64) (rest : List (BitVec 8)) :
    encodeUint64Field tag v ++ rest =
      if v = 0#64 then rest else encodeKey tag .varint ++ (encodeVarint v ++ rest) := by
  by_cases hv : v = 0#64 <;> simp [encodeUint64Field, hv, List.append_assoc]

theorem encodeInt32Field_append (tag v : BitVec 32) (rest : List (BitVec 8)) :
    encodeInt32Field tag v ++ rest =
      if v = 0#32 then rest
      else encodeKey tag .varint ++ (encodeVarint (v.signExtend 64) ++ rest) := by
  by_cases hv : v = 0#32 <;> simp [encodeInt32Field, hv, List.append_assoc]

theorem encodeBytesUncond_append (tag : BitVec 32) (v rest : List (BitVec 8)) :
    encodeBytesUncond tag v ++ rest =
      encodeKey tag .lengthDelimited ++
        (encodeVarint (BitVec.ofNat 64 v.length) ++ (v ++ rest)) := by
  simp [encodeBytesUncond, List.append_assoc]

theorem encodeBytesField_append (tag : BitVec 32) (v rest : List (BitVec 8)) :
    encodeBytesField tag v ++ rest =
      if v = [] then rest
      else encodeKey tag .lengthDelimited ++
        (encodeVarint (BitVec.ofNat 64 v.length) ++ (v ++ rest)) := by
  cases v <;> simp [encodeBytesField, encodeBytesUncond, List.append_assoc]

theorem encodeMessage_append {N : Type} (enc : N → List (BitVec 8)) (tag : BitVec 32)
    (n : N) (rest : List (BitVec 8)) :
    encodeMessage enc tag n ++ rest =
      encodeKey tag .lengthDelimited ++
        (encodeVarint (BitVec.ofNat 64 (enc n).length) ++ (enc n ++ rest)) := by
  unfold encodeMessage
  exact encodeBytesUncond_append tag (enc n) rest

theorem encodeOptMessage_append {N : Type} (enc : N → List (BitVec 8)) (tag : BitVec 32)
    (o : Option N) (rest : List (BitVec 8)) :
    encodeOptMessage enc tag o ++ rest =
      match o with
      | none => rest
      | some n =>
        encodeKey tag .lengthDelimited ++
          (encodeVarint (BitVec.ofNat 64 (enc n).length) ++ (enc n ++ rest)) := by
  cases o <;> simp [encodeOptMessage, encodeMessage_append]

@[simp] theorem encodeRepeatedBytes_nil (tag : BitVec 32) :
    encodeRepeatedBytes tag [] = [] := rfl

theorem encodeRepeatedBytes_cons_append (tag : BitVec 32) (v : List (BitVec 8))
    (vs : List (List (BitVec 8))) (rest : List (BitVec 8)) :
    encodeRepeatedBytes tag (v :: vs) ++ rest =
      encodeKey tag .lengthDelimited ++
        (encodeVarint (BitVec.ofNat 64 v.length) ++
          (v ++ (encodeRepeatedBytes tag vs ++ rest))) := by
  simp [encodeRepeatedBytes, encodeBytesUncond, List.append_assoc]

@[simp] theorem encodeRepeatedMessage_nil {N : Type} (enc : N → List (BitVec 8)) (tag : BitVec 32) :
    encodeRepeatedMessage enc tag [] = [] := rfl

theorem encodeRepeatedMessage_cons_append {N : Type} (enc : N → List (BitVec 8)) (tag : BitVec 32)
    (n : N) (ns : List N) (rest : List (BitVec 8)) :
    encodeRepeatedMessage enc tag (n :: ns) ++ rest =
      encodeKey tag .lengthDelimited ++
        (encodeVarint (BitVec.ofNat 64 (enc n).length) ++
          (enc n ++ (encodeRepeatedMessage enc tag ns ++ rest))) := by
  simp [encodeRepeatedMessage, encodeMessage, List.append_assoc]

end LibsignalBinary.Proofs.Spqr.PoolAlloc4b1
