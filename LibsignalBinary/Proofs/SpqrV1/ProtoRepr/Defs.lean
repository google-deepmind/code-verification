/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.SpqrV1.ProtoRepr.Layout -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalTripleRatchetRepr

/-!
# Pure `encodedLen` Models and Bridge Theorems for Core SPQR V1 Protobuf Structs

Pure `prost` 0.14.4 `encoded_len` models and equivalence bridges to `LibsignalSpqrV1.Proto` for
`ChainParams`, `EpochDirection`, `Epoch`, `Chain`, `Authenticator`, and `VersionNegotiation`.
-/

public section

namespace CryptoVerification.SpqrV1.ProtoRepr

open CryptoVerification.LibsignalTripleRatchetRepr
open CryptoVerification.LibsignalSpqrV1

/-! ## Varint Length Formula (`prost::encoding::encoded_len_varint`) -/

/-- Byte length `1..10` of the LEB128 varint encoding of `v : BitVec 64`, as computed by
    `prost::encoding::encoded_len_varint` (`(((clz(v | 1) ^ 0x3f) * 9 + 73) >> 6)`). -/
@[expose] def varintLen (v : BitVec 64) : Nat :=
  (((v ||| 1#64).clz ^^^ 0x3f#64).toNat * 9 + 73) / 64

/-! ## Pure `encodedLen` Models (`prost` 0.14.4 Proto3 `Message::encoded_len`) -/

@[expose] def u32VarintFieldEncodedLen (v : BitVec 32) : Nat :=
  if v = 0#32 then 0 else 1 + varintLen (v.zeroExtend 64)

@[expose] def u64VarintFieldEncodedLen (v : BitVec 64) : Nat :=
  if v = 0#64 then 0 else 1 + varintLen v

@[expose] def i32VarintFieldEncodedLen (v : BitVec 32) : Nat :=
  if v = 0#32 then 0 else 1 + varintLen (v.signExtend 64)

@[expose] def bytesFieldEncodedLen (bs : List (BitVec 8)) : Nat :=
  if bs.isEmpty then 0 else 1 + varintLen (BitVec.ofNat 64 bs.length) + bs.length

@[expose] def epochDirectionPBEncodedLen (d : EpochDirectionPB) : Nat :=
  u32VarintFieldEncodedLen d.ctr +
    bytesFieldEncodedLen d.next +
    bytesFieldEncodedLen d.prev

@[expose] def optEpochDirectionPBFieldEncodedLen : Option EpochDirectionPB → Nat
  | none => 0
  | some d =>
    let inner := epochDirectionPBEncodedLen d
    1 + varintLen (BitVec.ofNat 64 inner) + inner

@[expose] def chainEpochPBEncodedLen (ep : ChainEpochPB) : Nat :=
  optEpochDirectionPBFieldEncodedLen ep.send +
    optEpochDirectionPBFieldEncodedLen ep.recv

@[expose] def chainEpochPBBodyEncodedLen (ep : ChainEpochPB) : Nat :=
  let inner := chainEpochPBEncodedLen ep
  varintLen (BitVec.ofNat 64 inner) + inner

@[expose] def chainLinksBodiesEncodedLen (links : List ChainEpochPB) : Nat :=
  links.foldl (fun acc ep => acc + chainEpochPBBodyEncodedLen ep) 0

@[expose] def chainLinksFieldEncodedLen (links : List ChainEpochPB) : Nat :=
  chainLinksBodiesEncodedLen links + links.length

@[expose] def chainParamsPBEncodedLen (p : ChainParamsPB) : Nat :=
  u32VarintFieldEncodedLen p.maxJump + u32VarintFieldEncodedLen p.maxOooKeys

@[expose] def optChainParamsPBFieldEncodedLen : Option ChainParamsPB → Nat
  | none => 0
  | some p =>
    let inner := chainParamsPBEncodedLen p
    1 + varintLen (BitVec.ofNat 64 inner) + inner

@[expose] def chainPBEncodedLen (ch : ChainPB) : Nat :=
  i32VarintFieldEncodedLen ch.direction +
    u64VarintFieldEncodedLen ch.currentEpoch +
    chainLinksFieldEncodedLen ch.links +
    bytesFieldEncodedLen ch.nextRoot +
    u64VarintFieldEncodedLen ch.sendEpoch +
    optChainParamsPBFieldEncodedLen ch.params

@[expose] def authenticatorPBEncodedLen (auth : AuthenticatorPB) : Nat :=
  bytesFieldEncodedLen auth.rootKey + bytesFieldEncodedLen auth.macKey

@[expose] def versionNegotiationPBEncodedLen (vn : VersionNegotiationPB) : Nat :=
  bytesFieldEncodedLen vn.authKey +
    i32VarintFieldEncodedLen vn.direction +
    i32VarintFieldEncodedLen vn.minVersion +
    optChainParamsPBFieldEncodedLen vn.chainParams

@[expose] def EpochEncodedLenFits (ep : ChainEpochPB) : Prop :=
  chainEpochPBEncodedLen ep < 2 ^ 64

@[expose] def ChainEncodedLenFits (ch : ChainPB) : Prop :=
  chainPBEncodedLen ch < 2 ^ 64

/-! ## Varint Length & `LibsignalSpqrV1.Proto` Bridge Theorems -/

@[expose] def varintLenBV (v : BitVec 64) : BitVec 64 :=
  if v < 0x80#64 then 1#64
  else if v >>> 7 < 0x80#64 then 2#64
  else if v >>> 14 < 0x80#64 then 3#64
  else if v >>> 21 < 0x80#64 then 4#64
  else if v >>> 28 < 0x80#64 then 5#64
  else if v >>> 35 < 0x80#64 then 6#64
  else if v >>> 42 < 0x80#64 then 7#64
  else if v >>> 49 < 0x80#64 then 8#64
  else if v >>> 56 < 0x80#64 then 9#64
  else 10#64

private theorem or_one_ne_zero (x : BitVec 64) : (x ||| 1#64) ≠ 0#64 := by
  intro h
  have := congrArg (·.getLsbD 0) h
  simp at this

private theorem or_one_div_two (x : BitVec 64) :
    (x ||| 1#64).toNat / 2 = x.toNat / 2 := by
  have h : (x ||| 1#64) >>> 1 = x >>> 1 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i
    simp
  have h1 : ((x ||| 1#64) >>> 1).toNat = (x >>> 1).toNat := congrArg BitVec.toNat h
  simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using h1

private theorem clz_or_one_toNat_le (x : BitVec 64) : (x ||| 1#64).clz.toNat ≤ 63 := by
  have hlt : (x ||| 1#64).clz < 64#64 := BitVec.clz_lt_iff_ne_zero.mpr (or_one_ne_zero x)
  rw [BitVec.lt_def] at hlt
  change (x ||| 1#64).clz.toNat < 64 at hlt
  omega

private theorem clz_or_one_le (x : BitVec 64) : (x ||| 1#64).clz ≤ 63#64 := by
  rw [BitVec.le_def]
  exact clz_or_one_toNat_le x

private theorem shr_lt_128_iff_clz_gt (v : BitVec 64) (s : Nat) (hs : s ≤ 56) :
    (v >>> s < 0x80#64) ↔ BitVec.ofNat 64 (56 - s) < (v ||| 1#64).clz := by
  have hc_le : (v ||| 1#64).clz.toNat ≤ 63 := clz_or_one_toNat_le v
  have hlo : 2 ^ (64 - 1 - (v ||| 1#64).clz.toNat) ≤ (v ||| 1#64).toNat :=
    BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by decide : 0 < 64) (or_one_ne_zero v)
  have hhi : (v ||| 1#64).toNat < 2 ^ (64 - (v ||| 1#64).clz.toNat) :=
    BitVec.toNat_lt_two_pow_sub_clz
  have hdiv := or_one_div_two v
  have hpow_s : 2 ^ (s + 7) = 128 * 2 ^ s := by rw [Nat.pow_add, Nat.mul_comm]
  have hpow_even : 2 ^ (s + 7) = 2 * 2 ^ (s + 6) := by
    rw [show s + 7 = (s + 6) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have h1 : (v >>> s < 0x80#64) ↔ v.toNat < 2 ^ (s + 7) := by
    rw [BitVec.lt_def, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    change v.toNat / 2 ^ s < 128 ↔ v.toNat < 2 ^ (s + 7)
    rw [hpow_s]
    exact Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s)
  have h2 : v.toNat < 2 ^ (s + 7) ↔ (v ||| 1#64).toNat < 2 ^ (s + 7) := by omega
  have h3 : (v ||| 1#64).toNat < 2 ^ (s + 7) ↔ 56 - s < (v ||| 1#64).clz.toNat := by
    constructor
    · intro hlt
      have hpow_lt : 2 ^ (64 - 1 - (v ||| 1#64).clz.toNat) < 2 ^ (s + 7) :=
        Nat.lt_of_le_of_lt hlo hlt
      have hexp : 64 - 1 - (v ||| 1#64).clz.toNat < s + 7 :=
        (Nat.pow_lt_pow_iff_right (by decide)).mp hpow_lt
      omega
    · intro hgt
      have hexp : 64 - (v ||| 1#64).clz.toNat ≤ s + 7 := by omega
      exact Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide) hexp)
  have h4 : 56 - s < (v ||| 1#64).clz.toNat ↔ BitVec.ofNat 64 (56 - s) < (v ||| 1#64).clz := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact h1.trans (h2.trans (h3.trans h4))

theorem hwVarintLen_eq_varintLenBV (v : BitVec 64) :
    ((((v ||| 1#64).clz ^^^ 0x3f#64) + (((v ||| 1#64).clz ^^^ 0x3f#64) <<< 3)) + 0x49#64) >>> 6 =
      varintLenBV v := by
  unfold varintLenBV
  have hv0 : (v < 0x80#64) ↔ (v >>> 0 < 0x80#64) := by simp
  simp only [hv0,
      shr_lt_128_iff_clz_gt v 0 (by decide),
      shr_lt_128_iff_clz_gt v 7 (by decide),
      shr_lt_128_iff_clz_gt v 14 (by decide),
      shr_lt_128_iff_clz_gt v 21 (by decide),
      shr_lt_128_iff_clz_gt v 28 (by decide),
      shr_lt_128_iff_clz_gt v 35 (by decide),
      shr_lt_128_iff_clz_gt v 42 (by decide),
      shr_lt_128_iff_clz_gt v 49 (by decide),
      shr_lt_128_iff_clz_gt v 56 (by decide)]
  have hle : (v ||| 1#64).clz ≤ 63#64 := clz_or_one_le v
  generalize (v ||| 1#64).clz = c at hle ⊢
  have hc : c = (c.truncate 8).zeroExtend 64 := by bv_omega
  have hc8 : c.truncate 8 ≤ 63#8 := by bv_omega
  rw [hc]
  generalize c.truncate 8 = b at hc8 ⊢
  revert b hc8; decide

private theorem ushiftRight_add (w : BitVec 64) (a b : Nat) :
    (w >>> a) >>> b = w >>> (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
    ← Nat.pow_add]

theorem varintLenBV_eq_protoEncodeVarint_length (v : BitVec 64) :
    varintLenBV v = BitVec.ofNat 64 (Proto.encodeVarint v).length := by
  unfold varintLenBV Proto.encodeVarint
  dsimp only [Proto.encodeVarintAux]
  simp only [ushiftRight_add, Nat.reduceAdd]
  by_cases h0 : v < 0x80#64 <;> simp only [h0, ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd]
  by_cases h1 : v >>> 7 < 0x80#64 <;> simp only [h1, ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd]
  by_cases h2 : v >>> 14 < 0x80#64 <;> simp only [h2, ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd]
  by_cases h3 : v >>> 21 < 0x80#64 <;> simp only [h3, ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd]
  by_cases h4 : v >>> 28 < 0x80#64 <;> simp only [h4, ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd]
  by_cases h5 : v >>> 35 < 0x80#64 <;> simp only [h5, ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd]
  by_cases h6 : v >>> 42 < 0x80#64 <;> simp only [h6, ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd]
  by_cases h7 : v >>> 49 < 0x80#64 <;> simp only [h7, ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd]
  by_cases h8 : v >>> 56 < 0x80#64 <;> simp only [h8, ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd]
  have h9 : v >>> 63 < 0x80#64 := by bv_omega
  simp only [h9, ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd]

theorem varintLen_bounds (v : BitVec 64) :
    1 ≤ varintLen v ∧ varintLen v ≤ 10 := by
  unfold varintLen
  have hle : (v ||| 1#64).clz.toNat < 2 ^ 6 := by
    have := clz_or_one_toNat_le v; omega
  have hlt64 : ((v ||| 1#64).clz ^^^ 0x3f#64).toNat < 2 ^ 6 := by
    rw [BitVec.toNat_xor]
    exact Nat.xor_lt_two_pow hle (by decide)
  omega

theorem hwVarintLen_eq_ofNat_varintLen (v : BitVec 64) :
    ((((v ||| 1#64).clz ^^^ 0x3f#64) + (((v ||| 1#64).clz ^^^ 0x3f#64) <<< 3)) + 0x49#64) >>> 6 =
      BitVec.ofNat 64 (varintLen v) := by
  have hbv : ((((v ||| 1#64).clz ^^^ 0x3f#64) + (((v ||| 1#64).clz ^^^ 0x3f#64) <<< 3)) + 0x49#64) >>> 6 =
      (((v ||| 1#64).clz ^^^ 0x3f#64) * 9#64 + 73#64) >>> 6 := by
    have hle : (v ||| 1#64).clz ≤ 63#64 := clz_or_one_le v
    generalize (v ||| 1#64).clz = c at hle ⊢
    have hc : c = (c.truncate 8).zeroExtend 64 := by bv_omega
    have hc8 : c.truncate 8 ≤ 63#8 := by bv_omega
    rw [hc]
    generalize c.truncate 8 = b at hc8 ⊢
    revert b hc8; decide
  apply BitVec.eq_of_toNat_eq
  have h2 : (((((v ||| 1#64).clz ^^^ 0x3f#64) + (((v ||| 1#64).clz ^^^ 0x3f#64) <<< 3)) + 0x49#64) >>> 6).toNat =
      varintLen v := by
    unfold varintLen
    rw [hbv, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hlt : ((v ||| 1#64).clz ^^^ 0x3f#64).toNat < 64 := by
      have hle : (v ||| 1#64).clz.toNat < 2 ^ 6 := by
        have := clz_or_one_toNat_le v; omega
      rw [BitVec.toNat_xor]
      exact Nat.xor_lt_two_pow hle (by decide)
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    have hm1 : ((v ||| 1#64).clz ^^^ 0x3f#64).toNat * 9 % 2 ^ 64 =
        ((v ||| 1#64).clz ^^^ 0x3f#64).toNat * 9 := Nat.mod_eq_of_lt (by omega)
    rw [hm1, Nat.mod_eq_of_lt (by omega)]
  have hb := varintLen_bounds v
  rw [h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem hwVarintLen_bvShift_eq_ofNat_varintLen (v : BitVec 64) :
    ((((v ||| 1#64).clz ^^^ 63#64) + (((v ||| 1#64).clz ^^^ 63#64) <<< 3#64)) + 73#64) >>> 6#64 =
      BitVec.ofNat 64 (varintLen v) :=
  hwVarintLen_eq_ofNat_varintLen v

theorem protoEncodedLenVarint_eq_varintLen (v : BitVec 64) :
    Proto.encodedLenVarint v = varintLen v := by
  unfold Proto.encodedLenVarint
  have h1 := (hwVarintLen_eq_varintLenBV v).symm.trans (hwVarintLen_eq_ofNat_varintLen v)
  rw [varintLenBV_eq_protoEncodeVarint_length] at h1
  have h2 := congrArg BitVec.toNat h1
  have hb := varintLen_bounds v
  have hlen : (Proto.encodeVarint v).length ≤ 11 := by
    unfold Proto.encodeVarint
    let rec aux (n : Nat) (x : BitVec 64) : (Proto.encodeVarintAux n x).length ≤ n + 1 := by
      cases n with
      | zero => simp [Proto.encodeVarintAux]
      | succ n =>
        unfold Proto.encodeVarintAux
        split
        · simp
        · simp only [List.length_cons]
          have := aux n (x >>> 7)
          omega
    exact aux 10 v
  simp only [BitVec.toNat_ofNat] at h2
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
  exact h2

theorem varintLen_zext32_le_five (v : BitVec 32) :
    varintLen (v.zeroExtend 64) ≤ 5 := by
  unfold varintLen
  have hclz : 32#64 ≤ (v.zeroExtend 64 ||| 1#64).clz := by
    have hhi : (v.zeroExtend 64 ||| 1#64).toNat < 2 ^ 32 := by
      rw [BitVec.toNat_or, BitVec.toNat_setWidth_of_le (by decide)]
      exact Nat.or_lt_two_pow v.isLt (by decide)
    have hlo := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by decide : 0 < 64)
      (or_one_ne_zero (v.zeroExtend 64))
    have hlt : 2 ^ (64 - 1 - (v.zeroExtend 64 ||| 1#64).clz.toNat) < 2 ^ 32 :=
      Nat.lt_of_le_of_lt hlo hhi
    have hexp : 64 - 1 - (v.zeroExtend 64 ||| 1#64).clz.toNat < 32 :=
      (Nat.pow_lt_pow_iff_right (by decide)).mp hlt
    rw [BitVec.le_def]
    change 32 ≤ (v.zeroExtend 64 ||| 1#64).clz.toNat
    omega
  have hx : ((v.zeroExtend 64 ||| 1#64).clz ^^^ 0x3f#64) ≤ 31#64 := by
    have hle : (v.zeroExtend 64 ||| 1#64).clz ≤ 63#64 := clz_or_one_le _
    generalize (v.zeroExtend 64 ||| 1#64).clz = c at hclz hle ⊢
    have hc : c = (c.truncate 8).zeroExtend 64 := by bv_omega
    have hc8_lo : 32#8 ≤ c.truncate 8 := by bv_omega
    have hc8_hi : c.truncate 8 ≤ 63#8 := by bv_omega
    rw [hc]
    generalize c.truncate 8 = b at hc8_lo hc8_hi ⊢
    revert b hc8_lo hc8_hi; decide
  have hxt : ((v.zeroExtend 64 ||| 1#64).clz ^^^ 0x3f#64).toNat ≤ 31 := hx
  omega

theorem u32VarintFieldEncodedLen_le_six (v : BitVec 32) :
    u32VarintFieldEncodedLen v ≤ 6 := by
  unfold u32VarintFieldEncodedLen
  split
  · omega
  · have := varintLen_zext32_le_five v
    omega

theorem chainParamsPBEncodedLen_le_twelve (p : ChainParamsPB) :
    chainParamsPBEncodedLen p ≤ 12 := by
  unfold chainParamsPBEncodedLen
  have h1 := u32VarintFieldEncodedLen_le_six p.maxJump
  have h2 := u32VarintFieldEncodedLen_le_six p.maxOooKeys
  omega

theorem varintLen_of_lt_128 {n : Nat} (hn : n < 128) :
    varintLen (BitVec.ofNat 64 n) = 1 := by
  rw [← protoEncodedLenVarint_eq_varintLen]
  unfold Proto.encodedLenVarint Proto.encodeVarint Proto.encodeVarintAux
  have hlt : BitVec.ofNat 64 n < 0x80#64 := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hn
  simp [hlt]

theorem optChainParamsPBFieldEncodedLen_some (p : ChainParamsPB) :
    optChainParamsPBFieldEncodedLen (some p) = 2 + chainParamsPBEncodedLen p := by
  dsimp only [optChainParamsPBFieldEncodedLen]
  have hle := chainParamsPBEncodedLen_le_twelve p
  rw [varintLen_of_lt_128 (by omega)]

/-! ### Exact equivalence with `LibsignalSpqrV1.Proto` `encodedLen` -/

private theorem protoEncodeKey_len_one (tag : BitVec 32) (wt : Proto.WireType)
    (htag : tag ≥ 1#32 ∧ tag ≤ 15#32) :
    (Proto.encodeKey tag wt).length = 1 := by
  have hlt : ((tag <<< 3) ||| wt.toU32).zeroExtend 64 < 0x80#64 := by
    rcases htag with ⟨_, h2⟩
    rw [BitVec.le_def] at h2
    change tag.toNat ≤ 15 at h2
    rw [BitVec.lt_def, BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_or]
    have hsh : (tag <<< 3).toNat < 2 ^ 7 := by
      rw [BitVec.toNat_shiftLeft]; simp only [Nat.shiftLeft_eq]; omega
    have hwt : wt.toU32.toNat < 2 ^ 7 := by cases wt <;> decide
    exact Nat.or_lt_two_pow hsh hwt
  dsimp only [Proto.encodeKey, Proto.encodeVarint, Proto.encodeVarintAux]
  split
  · rfl
  · contradiction

theorem u32VarintFieldEncodedLen_eq_proto (tag : BitVec 32) (v : BitVec 32)
    (htag : tag ≥ 1#32 ∧ tag ≤ 15#32) :
    (Proto.encodeUint32Field tag v).length = u32VarintFieldEncodedLen v := by
  unfold Proto.encodeUint32Field u32VarintFieldEncodedLen
  by_cases hv : v = 0#32
  · simp [hv]
  · have hbeq : (v == 0#32) = false := beq_eq_false_iff_ne.mpr hv
    simp only [hv, hbeq, ↓reduceIte, Bool.false_eq_true, List.length_append,
      protoEncodeKey_len_one tag .varint htag, ← protoEncodedLenVarint_eq_varintLen,
      Proto.encodedLenVarint]

theorem u64VarintFieldEncodedLen_eq_proto (tag : BitVec 32) (v : BitVec 64)
    (htag : tag ≥ 1#32 ∧ tag ≤ 15#32) :
    (Proto.encodeUint64Field tag v).length = u64VarintFieldEncodedLen v := by
  unfold Proto.encodeUint64Field u64VarintFieldEncodedLen
  by_cases hv : v = 0#64
  · simp [hv]
  · have hbeq : (v == 0#64) = false := beq_eq_false_iff_ne.mpr hv
    simp only [hv, hbeq, ↓reduceIte, Bool.false_eq_true, List.length_append,
      protoEncodeKey_len_one tag .varint htag, ← protoEncodedLenVarint_eq_varintLen,
      Proto.encodedLenVarint]

theorem i32VarintFieldEncodedLen_eq_proto (tag : BitVec 32) (v : BitVec 32)
    (htag : tag ≥ 1#32 ∧ tag ≤ 15#32) :
    (Proto.encodeInt32Field tag v).length = i32VarintFieldEncodedLen v := by
  unfold Proto.encodeInt32Field i32VarintFieldEncodedLen
  by_cases hv : v = 0#32
  · simp [hv]
  · have hbeq : (v == 0#32) = false := beq_eq_false_iff_ne.mpr hv
    simp only [hv, hbeq, ↓reduceIte, Bool.false_eq_true, List.length_append,
      protoEncodeKey_len_one tag .varint htag, ← protoEncodedLenVarint_eq_varintLen,
      Proto.encodedLenVarint]

theorem bytesFieldEncodedLen_eq_proto (tag : BitVec 32) (bs : List (BitVec 8))
    (htag : tag ≥ 1#32 ∧ tag ≤ 15#32) :
    (Proto.encodeBytesField tag bs).length = bytesFieldEncodedLen bs := by
  unfold Proto.encodeBytesField Proto.encodeBytesUncond bytesFieldEncodedLen
  cases hbs : bs.isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte, List.length_append,
      protoEncodeKey_len_one tag .lengthDelimited htag, ← protoEncodedLenVarint_eq_varintLen,
      Proto.encodedLenVarint]
  · simp

theorem epochDirectionPBEncodedLen_eq_proto (d : EpochDirectionPB) :
    EpochDirectionPB.encodedLen d = epochDirectionPBEncodedLen d := by
  unfold EpochDirectionPB.encodedLen EpochDirectionPB.encodeRaw epochDirectionPBEncodedLen
  simp only [List.length_append,
    u32VarintFieldEncodedLen_eq_proto 1#32 d.ctr ⟨by decide, by decide⟩,
    bytesFieldEncodedLen_eq_proto 2#32 d.next ⟨by decide, by decide⟩,
    bytesFieldEncodedLen_eq_proto 3#32 d.prev ⟨by decide, by decide⟩]

theorem optEpochDirectionPBFieldEncodedLen_eq_proto (tag : BitVec 32)
    (opt : Option EpochDirectionPB) (htag : tag ≥ 1#32 ∧ tag ≤ 15#32) :
    (Proto.encodeOptMessage EpochDirectionPB.encodeRaw tag opt).length =
      optEpochDirectionPBFieldEncodedLen opt := by
  cases opt with
  | none => rfl
  | some d =>
    unfold Proto.encodeOptMessage Proto.encodeMessage optEpochDirectionPBFieldEncodedLen
    simp only [List.length_append, protoEncodeKey_len_one tag .lengthDelimited htag,
      ← epochDirectionPBEncodedLen_eq_proto, EpochDirectionPB.encodedLen,
      ← protoEncodedLenVarint_eq_varintLen, Proto.encodedLenVarint]

theorem chainEpochPBEncodedLen_eq_proto (ep : ChainEpochPB) :
    ChainEpochPB.encodedLen ep = chainEpochPBEncodedLen ep := by
  unfold ChainEpochPB.encodedLen ChainEpochPB.encodeRaw chainEpochPBEncodedLen
  simp only [List.length_append,
    optEpochDirectionPBFieldEncodedLen_eq_proto 1#32 ep.send ⟨by decide, by decide⟩,
    optEpochDirectionPBFieldEncodedLen_eq_proto 2#32 ep.recv ⟨by decide, by decide⟩]

theorem chainParamsPBEncodedLen_eq_proto (p : ChainParamsPB) :
    ChainParamsPB.encodedLen p = chainParamsPBEncodedLen p := by
  unfold ChainParamsPB.encodedLen ChainParamsPB.encodeRaw chainParamsPBEncodedLen
  simp only [List.length_append,
    u32VarintFieldEncodedLen_eq_proto 1#32 p.maxJump ⟨by decide, by decide⟩,
    u32VarintFieldEncodedLen_eq_proto 2#32 p.maxOooKeys ⟨by decide, by decide⟩]

theorem optChainParamsPBFieldEncodedLen_eq_proto (tag : BitVec 32)
    (opt : Option ChainParamsPB) (htag : tag ≥ 1#32 ∧ tag ≤ 15#32) :
    (Proto.encodeOptMessage ChainParamsPB.encodeRaw tag opt).length =
      optChainParamsPBFieldEncodedLen opt := by
  cases opt with
  | none => rfl
  | some p =>
    unfold Proto.encodeOptMessage Proto.encodeMessage optChainParamsPBFieldEncodedLen
    simp only [List.length_append, protoEncodeKey_len_one tag .lengthDelimited htag,
      ← chainParamsPBEncodedLen_eq_proto, ChainParamsPB.encodedLen,
      ← protoEncodedLenVarint_eq_varintLen, Proto.encodedLenVarint]

private theorem foldl_body_add (init : Nat) (links : List ChainEpochPB) :
    links.foldl (fun acc ep => acc + chainEpochPBBodyEncodedLen ep) init =
      init + links.foldl (fun acc ep => acc + chainEpochPBBodyEncodedLen ep) 0 := by
  induction links generalizing init with
  | nil => simp
  | cons ep rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + chainEpochPBBodyEncodedLen ep), ih (chainEpochPBBodyEncodedLen ep)]
    omega

theorem chainLinksBodiesEncodedLen_cons (ep : ChainEpochPB) (rest : List ChainEpochPB) :
    chainLinksBodiesEncodedLen (ep :: rest) =
      chainEpochPBBodyEncodedLen ep + chainLinksBodiesEncodedLen rest := by
  unfold chainLinksBodiesEncodedLen
  simp only [List.foldl_cons, Nat.zero_add]
  exact foldl_body_add (chainEpochPBBodyEncodedLen ep) rest

theorem chainLinksFieldEncodedLen_eq_proto (tag : BitVec 32) (links : List ChainEpochPB)
    (htag : tag ≥ 1#32 ∧ tag ≤ 15#32) :
    (Proto.encodeRepeatedMessage ChainEpochPB.encodeRaw tag links).length =
      chainLinksFieldEncodedLen links := by
  unfold chainLinksFieldEncodedLen
  induction links with
  | nil => rfl
  | cons ep rest ih =>
    change (Proto.encodeMessage ChainEpochPB.encodeRaw tag ep ++
      Proto.encodeRepeatedMessage ChainEpochPB.encodeRaw tag rest).length =
      chainLinksBodiesEncodedLen (ep :: rest) + (ep :: rest).length
    rw [List.length_append, List.length_cons, chainLinksBodiesEncodedLen_cons, ih]
    unfold Proto.encodeMessage chainEpochPBBodyEncodedLen
    simp only [List.length_append, protoEncodeKey_len_one tag .lengthDelimited htag,
      ← chainEpochPBEncodedLen_eq_proto, ChainEpochPB.encodedLen,
      ← protoEncodedLenVarint_eq_varintLen, Proto.encodedLenVarint]
    omega

theorem chainPBEncodedLen_eq_proto (ch : ChainPB) :
    ChainPB.encodedLen ch = chainPBEncodedLen ch := by
  unfold ChainPB.encodedLen ChainPB.encodeRaw chainPBEncodedLen
  simp only [List.length_append,
    i32VarintFieldEncodedLen_eq_proto 1#32 ch.direction ⟨by decide, by decide⟩,
    u64VarintFieldEncodedLen_eq_proto 2#32 ch.currentEpoch ⟨by decide, by decide⟩,
    chainLinksFieldEncodedLen_eq_proto 3#32 ch.links ⟨by decide, by decide⟩,
    bytesFieldEncodedLen_eq_proto 4#32 ch.nextRoot ⟨by decide, by decide⟩,
    u64VarintFieldEncodedLen_eq_proto 5#32 ch.sendEpoch ⟨by decide, by decide⟩,
    optChainParamsPBFieldEncodedLen_eq_proto 6#32 ch.params ⟨by decide, by decide⟩]

theorem authenticatorPBEncodedLen_eq_proto (auth : AuthenticatorPB) :
    ProtoAuthenticator.encodedLen auth = authenticatorPBEncodedLen auth := by
  unfold ProtoAuthenticator.encodedLen ProtoAuthenticator.encodeRaw authenticatorPBEncodedLen
  simp only [List.length_append,
    bytesFieldEncodedLen_eq_proto 1#32 auth.rootKey ⟨by decide, by decide⟩,
    bytesFieldEncodedLen_eq_proto 2#32 auth.macKey ⟨by decide, by decide⟩]

theorem versionNegotiationPBEncodedLen_eq_proto (vn : VersionNegotiationPB) :
    VersionNegotiationPB.encodedLen vn = versionNegotiationPBEncodedLen vn := by
  unfold VersionNegotiationPB.encodedLen VersionNegotiationPB.encodeRaw versionNegotiationPBEncodedLen
  simp only [List.length_append,
    bytesFieldEncodedLen_eq_proto 1#32 vn.authKey ⟨by decide, by decide⟩,
    i32VarintFieldEncodedLen_eq_proto 2#32 vn.direction ⟨by decide, by decide⟩,
    i32VarintFieldEncodedLen_eq_proto 3#32 vn.minVersion ⟨by decide, by decide⟩,
    optChainParamsPBFieldEncodedLen_eq_proto 4#32 vn.chainParams ⟨by decide, by decide⟩]

end CryptoVerification.SpqrV1.ProtoRepr
