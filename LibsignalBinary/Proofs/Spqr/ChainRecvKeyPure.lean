/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ChainDefs

/-!
# SPQR v1.6.0 `Chain::recv_key` Pure & Spatial Helpers (`LibsignalBinary.Proofs.Spqr.ChainRecvKeyPure`)

Provides the `Chain::recv_key` contract specification (`chainRecvKeySpec`), `umulh` magic-constant
divisions by `36` (`KeyHistory::get` alignment check) and `10` (`KeyHistory::gc` `trimSize * 36`),
`REV32` big-endian `u32` equality and `<` (`bytesLt`) equivalences, 36-byte open-addressed
swap-remove `writeSlice` identity (`swap_remove_writeSlice_eq`), and `ByteVecResultOwn`
Ok/Error packers in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChainRecvKeyPure

open Arm64
open Carbon (
  AbiSpec Dfrac SepProp Entails
  emp ptsTo ptsToU64 ptsToUninit
  sepExists_intro sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left
  ptsTo_append ptsTo_nil ptsToUninit_zero
)
open Carbon.Pure (
  writeSlice leBytes32_word32OfBytesLE word32OfBytesLE_leBytes32 leBytes128_word128OfBytesLE
)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ MMAP_THRESHOLD mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost
)
open CryptoGames.HMAC (ShaState toBEBytes)
open CryptoVerification.LibsignalSpqrV1 (
  Error ChainParamsPB KeyHistory ChainEpoch Chain
  DEFAULT_CHAIN_PARAMS bytesLt spqrHkdfWith
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecOwn ChainOwn spqrErrorTag SpqrErrorBytesMatch SpqrErrorOwn ByteVecResultOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  add_ofNat_bound addr_add_nat_add leBytes32_rev32_64_eq_toBEBytes4
)

/-! ## 1. Cost Model, Validity Predicate, & `chainRecvKeySpec` -/

/-- Upper bound on any `RawVecInner::do_reserve_and_handle` growth capacity inside
`ChainEpochDirection::keyAdvanceLoop` on `link` for target message index `idx`. -/
@[expose] def recvMaxCap (link : ChainEpoch) (idx : BitVec 32) : Nat :=
  Nat.max (2 * (link.recv.prev.data.length + 36 * (idx.toNat - link.recv.ctr.toNat))) 8

/-- Per-iteration physical heap budget for `keyAdvanceLoop` (`next_key_internal` + up to 2 reserves). -/
@[expose] def recvStepPhys (maxCap : Nat) : Nat :=
  mallocPhysCost 35 + 2 * (1081344 + maxCap)

/-- Per-iteration slot heap budget for `keyAdvanceLoop`. -/
@[expose] def recvStepSlots : Nat :=
  mallocSlotsCost 35 + 72

/-- Non-panicking validity condition and `MAX_MALLOC_REQ` reserve bound for `Chain::recv_key`. -/
@[expose] def ChainRecvKeyValid (F : ShaState → List (BitVec 8) → ShaState)
    (ch : Chain) (epoch : BitVec 64) (idx : BitVec 32) : Prop :=
  !(ch.recvKey (spqrHkdfWith F) epoch idx).isPanic ∧
  ∀ epochIndex link, ch.epochIdx epoch = .ok epochIndex → ch.links[epochIndex]? = some link →
    recvMaxCap link idx ≤ MAX_MALLOC_REQ

/-- Non-panic `Except Error (Chain × List (BitVec 8))` projection of `Chain.recvKey`. -/
@[expose] def chainRecvKeyExcept (F : ShaState → List (BitVec 8) → ShaState)
    (ch : Chain) (epoch : BitVec 64) (idx : BitVec 32) :
    Except Error (Chain × List (BitVec 8)) :=
  match ch.recvKey (spqrHkdfWith F) epoch idx with
  | .ok v => .ok v
  | .error (.err e) => .error e
  | .error (.panic _) => .error .stateDecode

/-- Physical heap budget required by `Chain::recv_key`. -/
@[expose] def chainRecvKeyPhysCost (ch : Chain) (epoch : BitVec 64) (idx : BitVec 32) : Nat :=
  if epoch == 0#64 && idx == 0#32 then 0
  else
    match ch.epochIdx epoch with
    | .error _ => 0
    | .ok epochIndex =>
      match ch.links[epochIndex]? with
      | none => 0
      | some link =>
        if idx < link.recv.ctr then mallocPhysCost 32
        else if idx == link.recv.ctr then 0
        else if idx - link.recv.ctr > ch.params.maxJumpOrDefault then 0
        else
          (idx.toNat - link.recv.ctr.toNat) * recvStepPhys (recvMaxCap link idx) +
            mallocPhysCost 35 + mallocPhysCost 32

/-- Slot heap budget required by `Chain::recv_key`. -/
@[expose] def chainRecvKeySlotsCost (ch : Chain) (epoch : BitVec 64) (idx : BitVec 32) : Nat :=
  if epoch == 0#64 && idx == 0#32 then 0
  else
    match ch.epochIdx epoch with
    | .error _ => 0
    | .ok epochIndex =>
      match ch.links[epochIndex]? with
      | none => 0
      | some link =>
        if idx < link.recv.ctr then mallocSlotsCost 32
        else if idx == link.recv.ctr then 0
        else if idx - link.recv.ctr > ch.params.maxJumpOrDefault then 0
        else
          (idx.toNat - link.recv.ctr.toNat) * recvStepSlots +
            mallocSlotsCost 35 + mallocSlotsCost 32

/-- AAPCS64 contract for `chainRecvKeyAtom`
(`Chain::recv_key(sret @ x0, &mut self @ x1, epoch @ x2, idx @ w3)`). -/
@[expose] def chainRecvKeySpec (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (ch : Chain) (epoch : BitVec 64) (idx : BitVec 32)
    (physAvail slotsAvail concatStackNeed hkdfStackNeed allocStackNeed reallocStackNeed
      freeStackNeed : Nat) : AbiSpec where
  stackNeed :=
    304 + concatStackNeed + hkdfStackNeed + allocStackNeed + reallocStackNeed + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧
      rb.x1 = selfPtr ∧
      rb.x2 = epoch ∧
      rb.x3.truncate 32 = idx ∧
      sretPtr.toNat + 0x20 ≤ 2 ^ 64 ∧
      ChainRecvKeyValid F ch epoch idx ∧
      chainRecvKeyPhysCost ch epoch idx ≤ physAvail ∧
      chainRecvKeySlotsCost ch epoch idx ≤ slotsAvail⌝ ∗
    ChainOwn block selfPtr .full ch ∗
    ptsToUninit sretPtr 0x20 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    match chainRecvKeyExcept F ch epoch idx with
    | .ok (ch', outKey) =>
      ChainOwn block selfPtr .full ch' ∗
      ByteVecResultOwn block sretPtr .full (.ok outKey) ∗
      heap (physAvail - chainRecvKeyPhysCost ch epoch idx)
        (slotsAvail - chainRecvKeySlotsCost ch epoch idx)
    | .error err =>
      ChainOwn block selfPtr .full ch ∗
      ByteVecResultOwn block sretPtr .full (.error err) ∗
      heap (physAvail - chainRecvKeyPhysCost ch epoch idx)
        (slotsAvail - chainRecvKeySlotsCost ch epoch idx)

theorem chainRecvKeySpec_frameX16 (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (ch : Chain) (epoch : BitVec 64) (idx : BitVec 32)
    (pa sa cs hs as_ rs fs : Nat) :
    (chainRecvKeySpec F heap block sretPtr selfPtr ch epoch idx pa sa cs hs as_ rs fs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem chainRecvKeySpec_frameX30 (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (ch : Chain) (epoch : BitVec 64) (idx : BitVec 32)
    (pa sa cs hs as_ rs fs : Nat) :
    (chainRecvKeySpec F heap block sretPtr selfPtr ch epoch idx pa sa cs hs as_ rs fs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. Allocator Cost Bounds & Magic-Constant Division Identities -/

theorem mallocPhysCost_le_bound {req B : Nat} (h : req ≤ B) :
    mallocPhysCost req ≤ 1081344 + B := by
  unfold mallocPhysCost Arm64.Process.pageAlignUp Arm64.Obj.pageSize
  split
  · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_add_right _ _)
  · omega

theorem reallocPhysCost_le_bound {req B : Nat} (h : req ≤ B) :
    reallocPhysCost req ≤ 1081344 + B :=
  mallocPhysCost_le_bound h

theorem mallocSlotsCost_le_36 (req : Nat) : mallocSlotsCost req ≤ 36 := by
  unfold mallocSlotsCost; split <;> omega

theorem reallocSlotsCost_le_36 (req : Nat) : reallocSlotsCost req ≤ 36 := by
  unfold reallocSlotsCost mallocSlotsCost; split <;> omega

theorem nat_mul_magic36_div {n : Nat} (hn : n < 2 ^ 63) :
    ((n * 0xe38e38e38e38e38f) / 2 ^ 64) / 32 = n / 36 := by
  rw [Nat.div_div_eq_div_mul]
  have hpow : (2 ^ 64 : Nat) * 32 = 2 ^ 69 := by decide
  rw [hpow]
  let q := n / 36
  let r := n % 36
  have hdiv : 36 * q + r = n := Nat.div_add_mod n 36
  have hr : r < 36 := Nat.mod_lt n (by decide)
  have hM : 36 * 0xe38e38e38e38e38f = 2 ^ 69 + 28 := by decide
  have hexp : n * 0xe38e38e38e38e38f = (28 * q + r * 0xe38e38e38e38e38f) + q * 2 ^ 69 := by
    calc n * 0xe38e38e38e38e38f
        = (36 * q + r) * 0xe38e38e38e38e38f := by rw [hdiv]
      _ = q * (36 * 0xe38e38e38e38e38f) + r * 0xe38e38e38e38e38f := by
          rw [Nat.add_mul, Nat.mul_comm 36 q, Nat.mul_assoc]
      _ = (28 * q + r * 0xe38e38e38e38e38f) + q * 2 ^ 69 := by rw [hM]; omega
  have hrem_lt : 28 * q + r * 0xe38e38e38e38e38f < 2 ^ 69 := by omega
  rw [hexp, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hrem_lt, Nat.zero_add]

theorem bv_div36_mul36_eq {n : Nat} (hn : n < 2 ^ 63) :
    let magic : BitVec 64 := 0xe38e38e38e38e38f#64
    let hi : BitVec 64 := BitVec.ofNat 64 (((BitVec.ofNat 64 n).toNat * magic.toNat) / 2 ^ 64)
    let q : BitVec 64 := hi >>> 5
    ((q + (q <<< 3)) <<< 2) = BitVec.ofNat 64 ((n / 36) * 36) := by
  intro magic hi q
  have hofNat : ∀ k : Nat, k < 2 ^ 64 → (BitVec.ofNat 64 k).toNat = k := fun k hk => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  have hq_eq : q = BitVec.ofNat 64 (n / 36) := by
    apply BitVec.eq_of_toNat_eq; dsimp only [q, hi, magic]
    rw [BitVec.toNat_ushiftRight, hofNat n (by omega), show (0xe38e38e38e38e38f#64 : BitVec 64).toNat = 0xe38e38e38e38e38f from rfl,
      hofNat _ (by omega), Nat.shiftRight_eq_div_pow, show (2 ^ 5 : Nat) = 32 from rfl,
      nat_mul_magic36_div hn, hofNat _ (by omega)]
  rw [hq_eq]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    hofNat (n / 36) (by omega), hofNat ((n / 36) * 36) (by omega)]
  simp only [Nat.shiftLeft_eq]; omega

theorem nat_mul_magic10_div {m : Nat} (hm : m < 11 * 2 ^ 32) :
    (m * 0x199999999999999a) / 2 ^ 64 = m / 10 := by
  let q := m / 10; let r := m % 10
  have hdiv : 10 * q + r = m := Nat.div_add_mod m 10
  have hr : r < 10 := Nat.mod_lt m (by decide)
  have hK : 10 * 0x199999999999999a = 2 ^ 64 + 4 := by decide
  have hexp : m * 0x199999999999999a = (4 * q + r * 0x199999999999999a) + q * 2 ^ 64 := by
    calc m * 0x199999999999999a
        = q * (10 * 0x199999999999999a) + r * 0x199999999999999a := by
          rw [← hdiv, Nat.add_mul, Nat.mul_comm 10 q, Nat.mul_assoc]
      _ = (4 * q + r * 0x199999999999999a) + q * 2 ^ 64 := by rw [hK]; omega
  rw [hexp, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (by omega), Nat.zero_add]

theorem bv_trimSize_mul36_eq (params : ChainParamsPB) :
    let maxOoo := params.maxOooKeysOrDefault
    let prod : BitVec 64 := BitVec.zeroExtend 64 maxOoo * 11#64
    let magic : BitVec 64 := 0x9999999999999999#64 ^^^ 0x8000000000000003#64
    let q : BitVec 64 := BitVec.ofNat 64 ((prod.toNat * magic.toNat) / 2 ^ 64)
    36#64 + q * 36#64 = BitVec.ofNat 64 (params.trimSize * 36) := by
  intro maxOoo prod magic q
  have hlt32 := maxOoo.isLt
  have hprod : prod.toNat = maxOoo.toNat * 11 := by
    dsimp only [prod, BitVec.zeroExtend]
    simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, show (11#64 : BitVec 64).toNat = 11 from rfl]
    omega
  have hq_eq : q = BitVec.ofNat 64 ((maxOoo.toNat * 11) / 10) := by
    dsimp only [q]; rw [hprod, show magic.toNat = 0x199999999999999a by decide, nat_mul_magic10_div (by omega)]
  rw [hq_eq]; dsimp only [ChainParamsPB.trimSize, maxOoo] at *
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem csel_maxJump_eq (params : ChainParamsPB) :
    (if (params.maxJump == 0#32) = true then 0x61a8#32 else params.maxJump) =
      params.maxJumpOrDefault := by
  unfold ChainParamsPB.maxJumpOrDefault DEFAULT_CHAIN_PARAMS
  by_cases h0 : params.maxJump = 0#32
  · simp [h0]
  · have hpos : params.maxJump > 0#32 := by bv_omega
    have hbeq : (params.maxJump == 0#32) = false := beq_false_of_ne h0
    simp [hpos, hbeq]

theorem csel_maxOoo_eq (params : ChainParamsPB) :
    (if (params.maxOooKeys == 0#32) = true then 0x7d0#32 else params.maxOooKeys) =
      params.maxOooKeysOrDefault := by
  unfold ChainParamsPB.maxOooKeysOrDefault DEFAULT_CHAIN_PARAMS
  by_cases h0 : params.maxOooKeys = 0#32
  · simp [h0]
  · have hpos : params.maxOooKeys > 0#32 := by bv_omega
    have hbeq : (params.maxOooKeys == 0#32) = false := beq_false_of_ne h0
    simp [hpos, hbeq]

/-! ## 3. `REV32`, `toBEBytes 4`, & `bytesLt` Equivalences -/

@[expose] def rev32U32 (w : BitVec 32) : BitVec 32 :=
  (rev32_64 (w.zeroExtend 64)).truncate 32

theorem leBytes32_rev32U32 (w : BitVec 32) : leBytes32 (rev32U32 w) = toBEBytes 4 w := by
  have h := leBytes32_rev32_64_eq_toBEBytes4 (w.zeroExtend 64)
  have htr : (w.zeroExtend 64).truncate 32 = w := by simp
  simpa [rev32U32, htr] using h

theorem toBEBytes4_eq_reverse_leBytes32 (w : BitVec 32) :
    toBEBytes 4 w = (leBytes32 w).reverse := by
  dsimp only [toBEBytes, leBytes32]
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, Nat.sub_zero,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]

theorem rev32U32_involutive (w : BitVec 32) : rev32U32 (rev32U32 w) = w := by
  have hb : leBytes32 (rev32U32 (rev32U32 w)) = leBytes32 w := by
    rw [leBytes32_rev32U32, toBEBytes4_eq_reverse_leBytes32,
      leBytes32_rev32U32, toBEBytes4_eq_reverse_leBytes32, List.reverse_reverse]
  have hw := congrArg (fun l => word32OfBytesLE l 0) hb
  simpa only [word32OfBytesLE_leBytes32] using hw

theorem toBEBytes4_rev32U32 (w : BitVec 32) : toBEBytes 4 (rev32U32 w) = leBytes32 w := by
  rw [← leBytes32_rev32U32, rev32U32_involutive]

theorem word32_eq_rev32_iff_take4_eq_be {bs : List (BitVec 8)} {i : Nat} (atIdx : BitVec 32)
    (hi : i + 4 ≤ bs.length) :
    (word32OfBytesLE bs i == rev32U32 atIdx) = ((bs.drop i).take 4 == toBEBytes 4 atIdx) := by
  rw [← leBytes32_word32OfBytesLE hi, ← leBytes32_rev32U32]
  by_cases heq : word32OfBytesLE bs i = rev32U32 atIdx
  · simp [heq]
  · have hne : leBytes32 (word32OfBytesLE bs i) ≠ leBytes32 (rev32U32 atIdx) := by
      intro hb
      have hw := congrArg (fun l => word32OfBytesLE l 0) hb
      rw [word32OfBytesLE_leBytes32, word32OfBytesLE_leBytes32] at hw
      exact heq hw
    simp [beq_false_of_ne heq, beq_false_of_ne hne]

theorem bytesLt_toBEBytes4_eq_lt (a b : BitVec 32) :
    bytesLt (toBEBytes 4 a) (toBEBytes 4 b) = decide (a < b) := by
  have ha := a.isLt; have hb := b.isLt
  have hlt_b : ∀ (x y : BitVec 32) (s : Nat),
      (x.extractLsb' s 8 < y.extractLsb' s 8) ↔ (x.toNat / 2 ^ s) % 256 < (y.toNat / 2 ^ s) % 256 :=
    fun x y s => by
      simp only [BitVec.lt_def, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, show (2 ^ 8 : Nat) = 256 from rfl]
  dsimp only [toBEBytes]
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, Nat.sub_zero, bytesLt,
    hlt_b, BitVec.lt_def]
  repeat' split
  all_goals (try symm; first | (rw [decide_eq_true_iff]; omega) | (rw [decide_eq_false_iff_not]; omega))

theorem rev32_lt_iff_bytesLt_be {bs : List (BitVec 8)} {i : Nat} (horizon : BitVec 32)
    (hi : i + 4 ≤ bs.length) :
    decide (rev32U32 (word32OfBytesLE bs i) < horizon) =
      bytesLt ((bs.drop i).take 4) (toBEBytes 4 horizon) := by
  rw [← bytesLt_toBEBytes4_eq_lt, toBEBytes4_rev32U32, leBytes32_word32OfBytesLE hi]

/-! ## 4. 36-Byte `KeyHistory.remove` `writeSlice` Identity -/

theorem drop_last36_eq_words {bs : List (BitVec 8)} (h36 : 36 ≤ bs.length) :
    let newEnd := bs.length - 36
    (leBytes128 (word128OfBytesLE bs newEnd) ++ leBytes128 (word128OfBytesLE bs (newEnd + 16))) ++
      leBytes32 (word32OfBytesLE bs (newEnd + 32)) =
    bs.drop newEnd := by
  intro newEnd
  rw [leBytes128_word128OfBytesLE (by omega), leBytes128_word128OfBytesLE (by omega),
    leBytes32_word32OfBytesLE (by omega)]
  have hd16 : bs.drop (newEnd + 16) = (bs.drop newEnd).drop 16 := by rw [List.drop_drop]
  have hd32 : bs.drop (newEnd + 32) = ((bs.drop newEnd).drop 16).drop 16 := by
    rw [List.drop_drop, List.drop_drop, show newEnd + 16 + 16 = newEnd + 32 by omega]
  rw [hd16, hd32,
    show (((bs.drop newEnd).drop 16).drop 16).take 4 = ((bs.drop newEnd).drop 16).drop 16 from
      List.take_of_length_le (by simp; omega),
    List.append_assoc, List.take_append_drop, List.take_append_drop]

theorem swap_remove_writeSlice_eq (self : KeyHistory) (i : Nat) (params : ChainParamsPB)
    (hlt : i + 36 < self.data.length) :
    let newEnd := self.data.length - 36
    let patch4 := leBytes32 (word32OfBytesLE self.data (newEnd + 32))
    let patch32 :=
      leBytes128 (word128OfBytesLE self.data newEnd) ++
        leBytes128 (word128OfBytesLE self.data (newEnd + 16))
    let updated := writeSlice (writeSlice self.data (i + 32) patch4) i patch32
    updated.length = self.data.length ∧
      updated.take newEnd = (self.remove i params).data := by
  intro newEnd patch4 patch32 updated
  have hp4 : patch4.length = 4 := by simp [patch4]
  have hp32 : patch32.length = 32 := by simp [patch32]
  have hlen1 : (writeSlice self.data (i + 32) patch4).length = self.data.length :=
    Carbon.Pure.writeSlice_length (by omega)
  have hlen2 : updated.length = self.data.length :=
    (Carbon.Pure.writeSlice_length (by rw [hlen1]; omega)).trans hlen1
  refine ⟨hlen2, ?_⟩
  have hupd_eq :
      updated = self.data.take i ++ (self.data.drop newEnd) ++ self.data.drop (i + 36) := by
    dsimp only [updated, writeSlice]
    have hpre_len : (self.data.take (i + 32)).length = i + 32 :=
      List.length_take_of_le (by omega)
    have htake_i : (self.data.take (i + 32) ++ patch4 ++
        self.data.drop (i + 32 + patch4.length)).take i = self.data.take i := by
      rw [List.append_assoc, List.take_append_of_le_length (by omega),
        List.take_take, Nat.min_eq_left (by omega)]
    have hdrop_i32 : (self.data.take (i + 32) ++ patch4 ++
        self.data.drop (i + 32 + patch4.length)).drop (i + patch32.length) =
        patch4 ++ self.data.drop (i + 36) := by
      rw [hp32, hp4, List.append_assoc, List.drop_append, hpre_len, Nat.sub_self, List.drop_zero,
        List.drop_eq_nil_of_le (by omega), List.nil_append]
    rw [htake_i, hdrop_i32, ← List.append_assoc, List.append_assoc (self.data.take i) patch32 patch4,
      drop_last36_eq_words (by omega)]
  rw [hupd_eq]
  unfold KeyHistory.remove KeyHistory.KEY_SIZE
  simp only [show i + (4 + 32) < self.data.length from hlt, ↓reduceIte]
  have hm_len : (self.data.take i ++ self.data.drop newEnd).length = i + 36 := by
    rw [List.length_append, List.length_take_of_le (by omega), List.length_drop]; omega
  dsimp only [newEnd] at hm_len ⊢
  have htake_eq : ∀ (pref d : List (BitVec 8)) (k m : Nat),
      pref.length = m →
      (pref ++ d.drop m).take k = (pref ++ (d.take k).drop m).take k := by
    intro pref d k m hm
    by_cases hmk : m ≤ k
    · rw [List.drop_take, List.take_append, List.take_append, hm,
        List.take_of_length_le (by rw [hm]; exact hmk), List.take_take, Nat.min_self]
    · rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
  exact htake_eq (self.data.take i ++ self.data.drop (self.data.length - 36))
    self.data (self.data.length - 36) (i + 36) hm_len

/-! ## 5. `ByteVecResultOwn` Packing Lemmas -/

theorem pack_recvKey_ok_empty (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (hsret_bnd : sretPtr.toNat + 0x20 ≤ 2 ^ 64) :
    (ptsTo sretPtr .full (leBytes64 0#64) ∗
      ptsTo (sretPtr + 8#64) .full (leBytes64 0#64) ∗
      ptsTo (sretPtr + 0x10#64) .full (leBytes64 1#64 ++ leBytes64 0#64)) ⊢
    ByteVecResultOwn block sretPtr .full (.ok []) := by
  have hvec_bnd : (sretPtr + 8#64).toNat + 24 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 8) (n2 := 24) (by omega)
  have hsplit : ptsTo (sretPtr + 0x10#64) .full (leBytes64 1#64 ++ leBytes64 0#64) =
      (ptsToU64 (sretPtr + 8#64 + 8#64) .full 1#64 ∗
        ptsToU64 (sretPtr + 8#64 + 16#64) .full 0#64) := by
    rw [show sretPtr + 0x10#64 = sretPtr + 8#64 + 8#64 from (addr_add_nat_add sretPtr 8 8).symm,
      ptsTo_append (by simp),
      show sretPtr + 8#64 + 8#64 + BitVec.ofNat 64 (leBytes64 1#64).length =
        sretPtr + 8#64 + 16#64 from addr_add_nat_add (sretPtr + 8#64) 8 8]
    rfl
  rw [hsplit]
  unfold ByteVecResultOwn SpqrByteVecOwn
  refine Entails.trans ?_ (pure_sepConj_intro_left hsret_bnd Entails.rfl)
  refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ 0))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ 1#64))
  have hphi : (sretPtr + 8#64).toNat + 24 ≤ 2 ^ 64 ∧ ([] : List (BitVec 8)).length ≤ 0 ∧
      (0 : Nat) < 2 ^ 63 ∧ (1#64 : BitVec 64) ≠ 0#64 ∧ (1#64 : BitVec 64).toNat + 0 ≤ 2 ^ 64 :=
    ⟨hvec_bnd, by simp, by decide, by decide, by decide⟩
  refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left hphi Entails.rfl))
  simp only [List.length_nil, ite_true, Carbon.sepConj_emp]
  sep_perm

theorem pack_recvKey_ok_32 (block : BitVec 64 → Nat → SepProp)
    (sretPtr outPtr : BitVec 64) (outKey : List (BitVec 8))
    (hsret_bnd : sretPtr.toNat + 0x20 ≤ 2 ^ 64)
    (hkey_len : outKey.length = 32)
    (hout_ne : outPtr ≠ 0#64) (hout_bnd : outPtr.toNat + 32 ≤ 2 ^ 64) :
    (ptsTo sretPtr .full (leBytes64 0#64) ∗
      ptsTo (sretPtr + 8#64) .full (leBytes64 32#64) ∗
      ptsTo (sretPtr + 0x10#64) .full (leBytes64 outPtr ++ leBytes64 32#64) ∗
      ptsTo outPtr .full outKey ∗
      block outPtr 32) ⊢
    ByteVecResultOwn block sretPtr .full (.ok outKey) := by
  have hvec_bnd : (sretPtr + 8#64).toNat + 24 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 8) (n2 := 24) (by omega)
  have hsplit : ptsTo (sretPtr + 0x10#64) .full (leBytes64 outPtr ++ leBytes64 32#64) =
      (ptsToU64 (sretPtr + 8#64 + 8#64) .full outPtr ∗
        ptsToU64 (sretPtr + 8#64 + 16#64) .full 32#64) := by
    rw [show sretPtr + 0x10#64 = sretPtr + 8#64 + 8#64 from (addr_add_nat_add sretPtr 8 8).symm,
      ptsTo_append (by simp),
      show sretPtr + 8#64 + 8#64 + BitVec.ofNat 64 (leBytes64 outPtr).length =
        sretPtr + 8#64 + 16#64 from addr_add_nat_add (sretPtr + 8#64) 8 8]
    rfl
  rw [hsplit]
  unfold ByteVecResultOwn SpqrByteVecOwn
  refine Entails.trans ?_ (pure_sepConj_intro_left hsret_bnd Entails.rfl)
  refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ 32))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ outPtr))
  have hphi : (sretPtr + 8#64).toNat + 24 ≤ 2 ^ 64 ∧ outKey.length ≤ 32 ∧
      (32 : Nat) < 2 ^ 63 ∧ outPtr ≠ 0#64 ∧ outPtr.toNat + 32 ≤ 2 ^ 64 :=
    ⟨hvec_bnd, by omega, by decide, hout_ne, hout_bnd⟩
  refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left hphi Entails.rfl))
  simp only [hkey_len, show ¬ (32 = 0) by decide, Nat.sub_self, ptsToUninit_zero,
    ite_false, ite_true, Carbon.emp_sepConj]
  sep_perm

private theorem list_extract_mid {α : Type} {a b c : List α} {s e : Nat}
    (ha : a.length = s) (hb : b.length = e - s) :
    (a ++ b ++ c).extract s e = b := by
  rw [List.extract_eq_take_drop, List.append_assoc, List.drop_append, ha, Nat.sub_self,
    List.drop_zero, List.drop_eq_nil_of_le (by omega), List.nil_append,
    List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private theorem pack_recvKey_err_aux (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (err : Error) (tag : BitVec 8)
    (p1 p2 p3 : List (BitVec 8)) (o2 o3 : Nat)
    (hsret_bnd : sretPtr.toNat + 0x20 ≤ 2 ^ 64)
    (ho2 : 9 + p1.length = o2) (ho3 : o2 + p2.length = o3)
    (htot : 1 + p1.length + p2.length + p3.length < 2 ^ 64)
    (hnot_inv : match err with | .invalidParams _ => False | _ => True)
    (hm : SpqrErrorBytesMatch ([tag] ++ p1 ++ p2 ++ p3) err) :
    (ptsTo sretPtr .full (leBytes64 1#64) ∗
      ptsTo (sretPtr + 8#64) .full [tag] ∗
      ptsTo (sretPtr + 9#64) .full p1 ∗
      ptsTo (sretPtr + BitVec.ofNat 64 o2) .full p2 ∗
      ptsTo (sretPtr + BitVec.ofNat 64 o3) .full p3) ⊢
    ByteVecResultOwn block sretPtr .full (.error err) := by
  let bs := ([tag] : List (BitVec 8)) ++ p1 ++ p2 ++ p3
  have hjoin :
      (ptsTo (sretPtr + 8#64) .full [tag] ∗ ptsTo (sretPtr + 9#64) .full p1 ∗
        ptsTo (sretPtr + BitVec.ofNat 64 o2) .full p2 ∗
        ptsTo (sretPtr + BitVec.ofNat 64 o3) .full p3) = ptsTo (sretPtr + 8#64) .full bs := by
    dsimp only [bs]; rw [List.append_assoc, List.append_assoc,
      ptsTo_append (by simp; omega),
      show sretPtr + 8#64 + BitVec.ofNat 64 ([tag] : List (BitVec 8)).length = sretPtr + 9#64 from addr_add_nat_add sretPtr 8 1,
      ptsTo_append (by simp; omega),
      show sretPtr + 9#64 + BitVec.ofNat 64 p1.length = sretPtr + BitVec.ofNat 64 o2 by
        rw [← ho2]; exact addr_add_nat_add sretPtr 9 p1.length,
      ptsTo_append (by simp; omega),
      show sretPtr + BitVec.ofNat 64 o2 + BitVec.ofNat 64 p2.length = sretPtr + BitVec.ofNat 64 o3 by
        rw [← ho3]; exact addr_add_nat_add sretPtr o2 p2.length]
  unfold ByteVecResultOwn
  refine Entails.trans ?_ (pure_sepConj_intro_left hsret_bnd Entails.rfl)
  have herr : ptsTo (sretPtr + 8#64) .full bs ⊢ SpqrErrorOwn (sretPtr + 8#64) .full err := by
    unfold SpqrErrorOwn; apply Entails.trans _ (sepExists_intro _ bs)
    cases err <;> try exact False.elim hnot_inv
    all_goals (
      dsimp only
      refine Entails.trans ?_
        (pure_sepConj_intro_left ⟨add_ofNat_bound (n1 := 8) (n2 := 24) (by omega), hm⟩ Entails.rfl)
      sep_perm)
  rw [← hjoin] at herr
  exact Entails.trans (by sep_perm) (sepConj_mono_right _ herr)

theorem pack_recvKey_err_oor (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (ep : BitVec 64) (pad7 pad8 : List (BitVec 8))
    (hsret_bnd : sretPtr.toNat + 0x20 ≤ 2 ^ 64)
    (hp7 : pad7.length = 7) (hp8 : pad8.length = 8) :
    (ptsTo sretPtr .full (leBytes64 1#64) ∗
      ptsTo (sretPtr + 8#64) .full [4#8] ∗
      ptsTo (sretPtr + 9#64) .full pad7 ∗
      ptsTo (sretPtr + 0x10#64) .full (leBytes64 ep) ∗
      ptsTo (sretPtr + 0x18#64) .full pad8) ⊢
    ByteVecResultOwn block sretPtr .full (.error (.epochOutOfRange ep)) :=
  pack_recvKey_err_aux block sretPtr (.epochOutOfRange ep) 4#8 pad7 (leBytes64 ep) pad8 16 24
    hsret_bnd (by omega) (by simp) (by simp [hp7, hp8]) trivial
    ⟨by simp [hp7, hp8], by simp [spqrErrorTag], list_extract_mid (by simp [hp7]) (by simp)⟩

theorem pack_recvKey_err_jump (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (ctr atIdx : BitVec 32) (pad3 pad12 : List (BitVec 8))
    (hsret_bnd : sretPtr.toNat + 0x20 ≤ 2 ^ 64)
    (hp3 : pad3.length = 3) (hp12 : pad12.length = 12) :
    (ptsTo sretPtr .full (leBytes64 1#64) ∗
      ptsTo (sretPtr + 8#64) .full [9#8] ∗
      ptsTo (sretPtr + 9#64) .full pad3 ∗
      ptsTo (sretPtr + 0x0c#64) .full (leBytes32 ctr ++ leBytes32 atIdx) ∗
      ptsTo (sretPtr + 0x14#64) .full pad12) ⊢
    ByteVecResultOwn block sretPtr .full (.error (.keyJump ctr atIdx)) :=
  pack_recvKey_err_aux block sretPtr (.keyJump ctr atIdx) 9#8 pad3 (leBytes32 ctr ++ leBytes32 atIdx) pad12 12 20
    hsret_bnd (by omega) (by simp) (by simp [hp3, hp12]) trivial
    ⟨by simp [hp3, hp12], by simp [spqrErrorTag],
      by simpa [List.append_assoc] using
        list_extract_mid (a := [9#8] ++ pad3) (b := leBytes32 ctr) (c := leBytes32 atIdx ++ pad12)
          (s := 4) (e := 8) (by simp [hp3]) (by simp),
      by simpa [List.append_assoc] using
        list_extract_mid (a := [9#8] ++ pad3 ++ leBytes32 ctr) (b := leBytes32 atIdx) (c := pad12)
          (s := 8) (e := 12) (by simp [hp3]) (by simp)⟩

theorem pack_recvKey_err_u32 (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (err : Error) (tag : BitVec 8) (atIdx : BitVec 32)
    (pad3 pad16 : List (BitVec 8))
    (hsret_bnd : sretPtr.toNat + 0x20 ≤ 2 ^ 64)
    (herr_case : (err = .keyTrimmed atIdx ∧ tag = 10#8) ∨
      (err = .keyAlreadyRequested atIdx ∧ tag = 11#8))
    (hp3 : pad3.length = 3) (hp16 : pad16.length = 16) :
    (ptsTo sretPtr .full (leBytes64 1#64) ∗
      ptsTo (sretPtr + 8#64) .full [tag] ∗
      ptsTo (sretPtr + 9#64) .full pad3 ∗
      ptsTo (sretPtr + 0x0c#64) .full (leBytes32 atIdx) ∗
      ptsTo (sretPtr + 0x10#64) .full pad16) ⊢
    ByteVecResultOwn block sretPtr .full (.error err) := by
  rcases herr_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact pack_recvKey_err_aux block sretPtr _ _ pad3 (leBytes32 atIdx) pad16 12 16
      hsret_bnd (by omega) (by simp) (by simp [hp3, hp16]) trivial
      ⟨by simp [hp3, hp16], by simp [spqrErrorTag], list_extract_mid (by simp [hp3]) (by simp)⟩

end LibsignalBinary.Proofs.Spqr.ChainRecvKeyPure
