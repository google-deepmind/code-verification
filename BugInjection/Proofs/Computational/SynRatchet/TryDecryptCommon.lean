/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynRatchet.RatchetProtoHelpers -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynRatchet.WhisperRefute -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
import LibsignalBinary.Proofs.Protocol.RatchetKeys1a
import LibsignalBinary.Proofs.Protocol.RatchetKeys1
import LibsignalBinary.Proofs.Protocol.TripleRatchet1
import LibsignalBinary.Proofs.Protocol.TripleRatchet10a
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.LinkBudgets

/-!
# Shared Pure & Layout Helpers for Mutated `try_decrypt_with_state<Coins>` (`SynRatchet.TryDecryptCommon`)

Provides image-free byte-copy lemmas (`local_ik`, `remote_ik`, `clampScalar`, `ChainKeyAt`,
`TripleRatchetOwn`, `ProtoChainOwn`, `VecProtoChainOwn`), pure evaluator unpacking for
`evalTryDecryptBug03` / `evalTryDecryptBug11`, and abstract heap/stack budget splits shared by
`Bug03TryDecrypt` and `Bug11TryDecrypt`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynRatchet.TryDecryptCommon

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac Entails SepProp emp emp_sepConj extract_pers ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64
  ptsToU128 ptsToUninit ptsToUninit_zero ptsTo_append ptsTo_nil ptsTo_va_bound
  pure_sepConj_elim_left pure_sepConj_intro_left sepConj_assoc sepConj_emp sepConj_mono_left
  sepConj_mono_right sepExists_elim sepExists_intro sepExists_mono sepImp_intro sepImp_mp
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.AES256 (aes256Dec)
open CryptoGames.CBC (blockToBytesLE bytesToBlock)
open CryptoGames.HKDF (Salt bytesToKey32)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey KeyPair MessageKeyGenerator MessageKeys MessageType PrivateKey
  PublicKey RatchetState ReceiverChain SenderChain ShaCompress SignalMessage
  SignalProtocolError TripleRatchet aesCbcDecrypt
)
open CryptoGames.RFC7748 (x25519Pubkey)
open CryptoGames.Ratchet (clampScalar whisperRatchetInfo)
open CryptoVerification.LibsignalAesCbc (bytesToKey)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Recv recv recvKeyToSalt? spqrDeps spqrHkdfWith
)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.SignalSession (realCrypto realPqxdhPrims)
open CryptoVerification.SessionModel (ChainsOk)
open CryptoVerification.SessionModel.AdvanceAndFrame (step1)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ChainKeyAt IdentityKeyAt KeyPairAt OptProtoChainKeyOwn OptSenderChainAt OptVecU8Own
  PrivateKeyAt ProtoChainData ProtoChainKeyData ProtoChainOwn ProtoChainSliceOwn
  ProtoMessageKeyData ProtoMessageKeySliceOwn ProtoSessionData PublicKeyAt RatchetStateOwn
  RustBoxSliceOwn RustVecU8Own TripleRatchetOwn VecProtoChainOwn VecProtoMessageKeyOwn
  resultOkNeg2Word vecNoneNicheWord
)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (hkdfExtractRawBytes)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1a (hkdfExpand_length_64)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1 (createChainEval)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (trApplyPhysNeed trApplySlotsNeed trApplyStackNeed)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet (
  CONSUME_MK_POOL_PHYS CONSUME_MK_POOL_SLOTS
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PollReadyVecResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  MessageKeyGenVal MessageKeyGenValOwn decodeIdentityKey serializeProtocolAddresses
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (isSameAccountBool)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (applyTrProto evalMkgGenerateKeys)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  RelocAt ofNat64_toNat pure_eq_emp reloc_optChainKey reloc_pair reloc_ptsTo reloc_vecChain
  reloc_vecU8
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  hs_x25519Pubkey_len reloc_optSenderChain reloc_publicKey
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  evalDhRatchetStep evalTryDecryptWithState mallocPhysCost_le_linear mallocSlotsCost_le_const
  ratchetIsSelfSend
)
open LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 (
  applyTrProto_trSessionAfter_eq tryDecryptPhysCost tryDecryptSlotsCost tryDecryptStackNeed
)
open BugInjection.Proofs.Computational.SynRatchet.RatchetProtoHelpers (
  RatchetStateOwnProto RecvChainsMatchKeys TripleRatchetOwnProto
)
open BugInjection.Proofs.Computational.SynRatchet.WhisperRefute (
  evalDhRatchetStepBug11 evalTryDecryptBug03 evalTryDecryptBug11
  setNthRecvChainPriv synProtocolOps synSpqrRecvGreater synTryHappyDom
)

/-! ## 1. Pure Byte-Copy, Clamping, & Arithmetic Helpers -/

theorem clamp_byte0_eq (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 b &&& 0x00000000fffffff8#64) = b &&& 0xf8#8 := by
  revert b; decide

theorem clamp_byte31_bfxil_eq (b : BitVec 8) :
    BitVec.truncate 8 (evalBitfield .W32 .BFM 64#64 (BitVec.zeroExtend 64 b) 0 5) =
      (b &&& 0x7f#8) ||| 0x40#8 := by
  revert b; decide

theorem clampScalar_bytes_eq (bs : List (BitVec 8)) (h : bs.length = 32) :
    [bs[0]'(by omega) &&& 0xf8#8] ++ (bs.drop 1).take 30 ++
      [(bs[31]'(by omega) &&& 0x7f#8) ||| 0x40#8] =
      (clampScalar ⟨bs, h⟩).toList := by
  have hrhs : (clampScalar ⟨bs, h⟩).toList =
      (bs.set 0 (bs[0]'(by omega) &&& 0xf8#8)).set 31 ((bs[31]'(by omega) &&& 0x7f#8) ||| 0x40#8) := by
    simp [clampScalar, List.Vector.toList, List.Vector.set, List.Vector.get]
  rw [hrhs]
  apply List.ext_getElem
  · simp [h]
  · intro i hi1 hi2
    have hlt32 : i < 32 := by simp [h] at hi2; exact hi2
    rcases bs with _ | ⟨b0, bs1⟩
    · simp at h
    · have hbs1 : bs1.length = 31 := by simp at h; omega
      have hl30 : (bs1.take 30).length = 30 := by simp [List.length_take, hbs1]
      by_cases h0 : i = 0
      · subst h0; simp
      · by_cases h31 : i = 31
        · subst h31; simp [hl30]
        · have hpos : 1 ≤ i := by omega
          cases i with
          | zero => omega
          | succ k =>
            have hk30 : k < 30 := by omega
            have hklt : k < bs1.length := by omega
            have hne30 : k ≠ 30 := by omega
            simp only [List.append_assoc, List.getElem_append, List.length_cons, List.length_nil,
              Nat.not_lt_of_ge hpos, ↓reduceDIte, List.getElem_drop, List.getElem_take,
              List.getElem_set, List.length_take,
              show (31 : Nat) ≠ k + 1 by omega, show (0 : Nat) ≠ k + 1 by omega, ↓reduceIte,
              Nat.add_sub_cancel, Nat.one_add, List.getElem_cons_succ]
            have hcond : k < 30 ∧ k < bs1.length := ⟨hk30, hklt⟩
            simp [hcond]

theorem prevCtr_sub_eq (idx : BitVec 32) :
    idx - (if idx == 0#32 then 0#32 else 1#32) =
      (if idx == 0#32 then 0#32 else idx - 1#32) := by
  by_cases h : idx = 0#32
  · subst h; decide
  · simp [beq_false_of_ne h]

private theorem take_drop_append {α : Type*} (bs : List α) (a b c : Nat)
    (_h : a + b + c ≤ bs.length) :
    (bs.drop a).take b ++ (bs.drop (a + b)).take c = (bs.drop a).take (b + c) := by
  have h1 : (bs.drop a).take b = ((bs.drop a).take (b + c)).take b := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have h2 : (bs.drop (a + b)).take c = ((bs.drop a).take (b + c)).drop b := by
    rw [List.drop_take, List.drop_drop, Nat.add_sub_cancel_left]
  rw [h1, h2, List.take_append_drop]

private theorem singleton_getElem_eq_take_drop {α : Type*} (bs : List α) (i : Nat)
    (hi : i < bs.length) :
    [bs[i]'hi] = (bs.drop i).take 1 := by
  have hlen : (bs.drop i).length = bs.length - i := List.length_drop
  cases h : bs.drop i with
  | nil => rw [h] at hlen; simp at hlen; omega
  | cons x xs =>
    have hx : x = bs[i]'hi := by
      have h0 : (bs.drop i)[0]'(by rw [hlen]; omega) = bs[i]'hi := by simp
      simpa [h] using h0
    simp [hx]

private theorem bitvec_append_toNat {m n : Nat} (a : BitVec m) (b : BitVec n) :
    (a ++ b).toNat = a.toNat * 2 ^ n + b.toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq]
  have hmul_or : ∀ (k x y : Nat), y < 2 ^ k → (x * 2 ^ k ||| y) = x * 2 ^ k + y := by
    intro k
    induction k with
    | zero =>
      intro x y hy
      have : y = 0 := by omega
      subst this; simp
    | succ k ih =>
      intro x y hy
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hy0 : y / 2 < 2 ^ k := by omega
      have h1 := ih x (y / 2) hy0
      have hmul2 : x * 2 ^ (k + 1) = (x * 2 ^ k) * 2 := by
        rw [Nat.pow_succ, ← Nat.mul_assoc]
      have hbit : (x * 2 ^ (k + 1) ||| y) = 2 * (x * 2 ^ k ||| y / 2) + y % 2 := by
        apply Nat.eq_of_testBit_eq; intro j
        cases j with
        | zero =>
          have hm1 : (x * 2 ^ (k + 1)) % 2 = 0 := by rw [hmul2]; omega
          have hm2 : (2 * (x * 2 ^ k ||| y / 2) + y % 2) % 2 = y % 2 := by omega
          rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, hm1, hm2]
          simp
        | succ j' =>
          have hdiv1 : (x * 2 ^ (k + 1)) / 2 = x * 2 ^ k := by rw [hmul2]; omega
          have hdiv2 : (2 * (x * 2 ^ k ||| y / 2) + y % 2) / 2 = (x * 2 ^ k ||| y / 2) := by omega
          rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hdiv1, hdiv2,
            Nat.testBit_or]
      rw [hbit, h1]; omega
  exact hmul_or n a.toNat b.toNat b.isLt

theorem extr8_bytes_eq (b0 b1 b2 b3 b4 b5 b6 b7 b8 : BitVec 8) :
    leBytes64
      ((((BitVec.zeroExtend 64 b8) ++ word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0) >>> 8).truncate 64) =
      [b1, b2, b3, b4, b5, b6, b7, b8] := by
  have hsh :
      (((BitVec.zeroExtend 64 b8) ++ word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0) >>> 8).truncate 64 =
      word64OfBytesLE [b1, b2, b3, b4, b5, b6, b7, b8] 0 := by
    simp only [word64OfBytesLE, word32OfBytesLE, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight, bitvec_append_toNat, Nat.shiftRight_eq_div_pow]
    have h0 := b0.isLt; have h1 := b1.isLt; have h2 := b2.isLt; have h3 := b3.isLt
    have h4 := b4.isLt; have h5 := b5.isLt; have h6 := b6.isLt; have h7 := b7.isLt
    have h8 := b8.isLt
    omega
  rw [hsh]
  exact AtomSep.Pure.leBytes64_word64OfBytesLE (xs := [b1, b2, b3, b4, b5, b6, b7, b8]) (off := 0) (by simp)

theorem copy32_local_ik_bytes (bs : List (BitVec 8)) (h : bs.length = 32) :
    (leBytes32 (word32OfBytesLE bs 0)).take 3 ++
      leBytes32 (word32OfBytesLE bs 3) ++
      leBytes64 (word64OfBytesLE bs 7) ++
      leBytes64 (word64OfBytesLE bs 15) ++
      leBytes64 (word64OfBytesLE bs 23) ++
      [bs[31]'(by omega)] = bs := by
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (off := 0) (by omega),
      AtomSep.Pure.leBytes32_word32OfBytesLE (off := 3) (by omega),
      AtomSep.Pure.leBytes64_word64OfBytesLE (off := 7) (by omega),
      AtomSep.Pure.leBytes64_word64OfBytesLE (off := 15) (by omega),
      AtomSep.Pure.leBytes64_word64OfBytesLE (off := 23) (by omega),
      List.take_take, show min 3 4 = 3 from rfl,
      singleton_getElem_eq_take_drop bs 31 (by omega)]
  have h1 := take_drop_append bs 0 3 4 (by omega)
  have h2 := take_drop_append bs 0 7 8 (by omega)
  have h3 := take_drop_append bs 0 15 8 (by omega)
  have h4 := take_drop_append bs 0 23 8 (by omega)
  have h5 := take_drop_append bs 0 31 1 (by omega)
  simp only [Nat.zero_add, Nat.reduceAdd] at h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5]
  simp [h]

theorem copy32_remote_ik_bytes (bs : List (BitVec 8)) (h : bs.length = 32) :
    let w0 := word32OfBytesLE bs 0
    let h4 := word16OfBytesLE bs 4
    let x8 := word64OfBytesLE bs 6
    let x9 := word64OfBytesLE bs 14
    let b22 := bs[22]'(by omega)
    let x12 := word64OfBytesLE bs 23
    let b31 := bs[31]'(by omega)
    leBytes32 w0 ++ leBytes16 h4 ++ [x8.truncate 8] ++
      ((leBytes64 x8).drop 1 ++ [x9.truncate 8]) ++
      leBytes64 ((((BitVec.zeroExtend 64 b22) ++ x9) >>> 8).truncate 64) ++
      leBytes64 x12 ++ [b31] = bs := by
  dsimp only
  have h8 : leBytes64 (word64OfBytesLE bs 6) = (bs.drop 6).take 8 :=
    AtomSep.Pure.leBytes64_word64OfBytesLE (off := 6) (by omega)
  have h9 : leBytes64 (word64OfBytesLE bs 14) = (bs.drop 14).take 8 :=
    AtomSep.Pure.leBytes64_word64OfBytesLE (off := 14) (by omega)
  have hx8_0 : (word64OfBytesLE bs 6).truncate 8 = bs[6]'(by omega) := by
    have := congrArg (fun l => l[0]?) h8
    simp only [leBytes64, List.getElem?_cons_zero, List.getElem?_take, List.getElem?_drop,
      Nat.zero_lt_succ, ↓reduceIte, Nat.add_zero, List.getElem?_eq_getElem (by omega : 6 < bs.length),
      Option.some.injEq] at this
    exact this
  have hx9_0 : (word64OfBytesLE bs 14).truncate 8 = bs[14]'(by omega) := by
    have := congrArg (fun l => l[0]?) h9
    simp only [leBytes64, List.getElem?_cons_zero, List.getElem?_take, List.getElem?_drop,
      Nat.zero_lt_succ, ↓reduceIte, Nat.add_zero, List.getElem?_eq_getElem (by omega : 14 < bs.length),
      Option.some.injEq] at this
    exact this
  have hslice9 : word64OfBytesLE bs 14 =
      word64OfBytesLE [bs[14]'(by omega), bs[15]'(by omega), bs[16]'(by omega), bs[17]'(by omega),
        bs[18]'(by omega), bs[19]'(by omega), bs[20]'(by omega), bs[21]'(by omega)] 0 := by
    unfold word64OfBytesLE word32OfBytesLE
    simp only [Nat.zero_add, Nat.reduceAdd, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some,
      List.getElem?_eq_getElem (by omega : 14 < bs.length),
      List.getElem?_eq_getElem (by omega : 15 < bs.length),
      List.getElem?_eq_getElem (by omega : 16 < bs.length),
      List.getElem?_eq_getElem (by omega : 17 < bs.length),
      List.getElem?_eq_getElem (by omega : 18 < bs.length),
      List.getElem?_eq_getElem (by omega : 19 < bs.length),
      List.getElem?_eq_getElem (by omega : 20 < bs.length),
      List.getElem?_eq_getElem (by omega : 21 < bs.length)]
  have hextr_eq :
      [bs[15]'(by omega), bs[16]'(by omega), bs[17]'(by omega), bs[18]'(by omega),
       bs[19]'(by omega), bs[20]'(by omega), bs[21]'(by omega), bs[22]'(by omega)] =
      (bs.drop 15).take 8 := by
    apply List.ext_getElem
    · simp [h]
    · intro i hi1 hi2
      simp only [List.length_cons, List.length_nil] at hi1
      interval_cases i <;> simp
  rw [h8, hx8_0, hx9_0, hslice9, extr8_bytes_eq, hextr_eq,
      AtomSep.Pure.leBytes32_word32OfBytesLE (off := 0) (by omega),
      AtomSep.Pure.leBytes16_word16OfBytesLE (off := 4) (by omega),
      AtomSep.Pure.leBytes64_word64OfBytesLE (off := 23) (by omega),
      List.drop_take, List.drop_drop,
      singleton_getElem_eq_take_drop bs 6 (by omega),
      singleton_getElem_eq_take_drop bs 14 (by omega),
      singleton_getElem_eq_take_drop bs 31 (by omega)]
  simp only [Nat.reduceAdd, Nat.reduceSub, ← List.append_assoc]
  have t1 := take_drop_append bs 0 4 2 (by omega)
  have t2 := take_drop_append bs 0 6 1 (by omega)
  have t3 := take_drop_append bs 0 7 7 (by omega)
  have t4 := take_drop_append bs 0 14 1 (by omega)
  have t5 := take_drop_append bs 0 15 8 (by omega)
  have t6 := take_drop_append bs 0 23 8 (by omega)
  have t7 := take_drop_append bs 0 31 1 (by omega)
  simp only [Nat.zero_add, Nat.reduceAdd] at t1 t2 t3 t4 t5 t6 t7
  rw [t1, t2, t3, t4, t5, t6, t7]
  simp [h]

/-! ## 2. Spatial Layout & Relocation Helpers -/

theorem ratchetStateOwn_eq_proto (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (dq : Dfrac) (rs : RatchetState) :
    RatchetStateOwn block ptr dq rs =
      RatchetStateOwnProto block ptr dq rs (rs.receiverChains.map .ofReceiverChain) :=
  rfl

theorem tripleRatchetOwn_eq_proto (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (dq : Dfrac) (tr : TripleRatchet (List (BitVec 8))) :
    TripleRatchetOwn block ptr dq tr =
      TripleRatchetOwnProto block ptr dq tr (tr.ratchet.receiverChains.map .ofReceiverChain) :=
  rfl

theorem chainKeyAt_eq_ptsTo36 (ptr : BitVec 64) (dq : Dfrac) (ck : ChainKey) :
    ChainKeyAt ptr dq ck =
      (⌜ptr.toNat + 36 ≤ 2 ^ 64⌝ ∗ ptsTo ptr dq (keyToBytes32 ck.key ++ leBytes32 ck.index)) := by
  unfold ChainKeyAt
  have hk32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  have hi4 : (leBytes32 ck.index).length = 4 := by simp [leBytes32]
  have happ := ptsTo_append (addr := ptr) (dq := dq)
    (bs1 := keyToBytes32 ck.key) (bs2 := leBytes32 ck.index) (by omega)
  rw [hk32] at happ
  change (⌜ptr.toNat + 36 ≤ 2 ^ 64⌝ ∗
    ptsTo ptr dq (keyToBytes32 ck.key) ∗ ptsTo (ptr + 32#64) dq (leBytes32 ck.index)) = _
  rw [← happ]

theorem split_ptsTo_word32 (p : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = 4 + n) (hbnd : 4 + n ≤ 2 ^ 64 := by decide) :
    ptsTo p dq bs =
      (ptsToU32 p dq (word32OfBytesLE bs 0) ∗ ptsTo (p + 4#64) dq (bs.drop 4)) := by
  have hbs : bs = bs.take 4 ++ bs.drop 4 := (List.take_append_drop 4 bs).symm
  have hw : leBytes32 (word32OfBytesLE bs 0) = bs.take 4 := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero]
  have happ := ptsTo_append (addr := p) (dq := dq) (bs1 := bs.take 4) (bs2 := bs.drop 4)
    (by simp [hlen]; omega)
  unfold ptsToU32; rw [← hbs, show (bs.take 4).length = 4 by simp [hlen], ← hw] at happ
  exact happ

theorem split_ptsTo_word64 (p : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = 8 + n) (hbnd : 8 + n ≤ 2 ^ 64 := by decide) :
    ptsTo p dq bs =
      (ptsToU64 p dq (word64OfBytesLE bs 0) ∗ ptsTo (p + 8#64) dq (bs.drop 8)) := by
  have hbs : bs = bs.take 8 ++ bs.drop 8 := (List.take_append_drop 8 bs).symm
  have hw : leBytes64 (word64OfBytesLE bs 0) = bs.take 8 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero]
  have happ := ptsTo_append (addr := p) (dq := dq) (bs1 := bs.take 8) (bs2 := bs.drop 8)
    (by simp [hlen]; omega)
  unfold ptsToU64; rw [← hbs, show (bs.take 8).length = 8 by simp [hlen], ← hw] at happ
  exact happ

theorem split_ptsTo_word128 (p : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = 16 + n) (hbnd : 16 + n ≤ 2 ^ 64 := by decide) :
    ptsTo p dq bs =
      (ptsToU128 p dq (word128OfBytesLE bs 0) ∗ ptsTo (p + 16#64) dq (bs.drop 16)) := by
  have hbs : bs = bs.take 16 ++ bs.drop 16 := (List.take_append_drop 16 bs).symm
  have hw : leBytes128 (word128OfBytesLE bs 0) = bs.take 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero]
  have happ := ptsTo_append (addr := p) (dq := dq) (bs1 := bs.take 16) (bs2 := bs.drop 16)
    (by simp [hlen]; omega)
  unfold ptsToU128; rw [← hbs, show (bs.take 16).length = 16 by simp [hlen], ← hw] at happ
  exact happ

/-- Splits a 36-byte `ptsTo` into `(16B, 4B, 16B)` words matching LLVM's `ChainKey` copies. -/
theorem split_ptsTo36_16_4_16 (p : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)}
    (h : bs.length = 36) :
    ptsTo p dq bs =
      (ptsToU128 p dq (word128OfBytesLE bs 0) ∗
        ptsToU32 (p + 16#64) dq (word32OfBytesLE (bs.drop 16) 0) ∗
        ptsToU128 (p + 20#64) dq (word128OfBytesLE (bs.drop 20) 0)) := by
  rw [split_ptsTo_word128 p dq (n := 20) h,
      split_ptsTo_word32 (p + 16#64) dq (n := 16) (by simp [h]),
      split_ptsTo_word128 ((p + 16#64) + 4#64) dq (n := 0) (by simp [h]),
      show List.drop 16 (List.drop 4 (List.drop 16 bs)) = [] by simp [h],
      ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

/-- Packs a 32-byte `ptsTo` from `(4B, 8B, 16B, 4B)` (`RootKey` copy pattern in `create_chain`). -/
theorem split_ptsTo32_4_8_16_4 (p : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)}
    (h : bs.length = 32) :
    ptsTo p dq bs =
      (ptsToU32 p dq (word32OfBytesLE bs 0) ∗
        ptsToU64 (p + 4#64) dq (word64OfBytesLE (bs.drop 4) 0) ∗
        ptsToU128 (p + 12#64) dq (word128OfBytesLE (bs.drop 12) 0) ∗
        ptsToU32 (p + 28#64) dq (word32OfBytesLE (bs.drop 28) 0)) := by
  rw [split_ptsTo_word32 p dq (n := 28) h,
      split_ptsTo_word64 (p + 4#64) dq (n := 20) (by simp [h]),
      split_ptsTo_word128 ((p + 4#64) + 8#64) dq (n := 4) (by simp [h]),
      split_ptsTo_word32 (((p + 4#64) + 8#64) + 16#64) dq (n := 0) (by simp [h]),
      show List.drop 4 (List.drop 16 (List.drop 8 (List.drop 4 bs))) = [] by simp [h],
      ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

/-- Splits a 264-byte `ptsTo` into `1 × u64` + `16 × u128` matching `TripleRatchet` stack copies. -/
@[expose] def Words264At (p : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ptsToU64 p .full (word64OfBytesLE bs 0) ∗
  ptsToU128 (p + 8#64) .full (word128OfBytesLE (bs.drop 8) 0) ∗
  ptsToU128 (p + 24#64) .full (word128OfBytesLE (bs.drop 24) 0) ∗
  ptsToU128 (p + 40#64) .full (word128OfBytesLE (bs.drop 40) 0) ∗
  ptsToU128 (p + 56#64) .full (word128OfBytesLE (bs.drop 56) 0) ∗
  ptsToU128 (p + 72#64) .full (word128OfBytesLE (bs.drop 72) 0) ∗
  ptsToU128 (p + 88#64) .full (word128OfBytesLE (bs.drop 88) 0) ∗
  ptsToU128 (p + 104#64) .full (word128OfBytesLE (bs.drop 104) 0) ∗
  ptsToU128 (p + 120#64) .full (word128OfBytesLE (bs.drop 120) 0) ∗
  ptsToU128 (p + 136#64) .full (word128OfBytesLE (bs.drop 136) 0) ∗
  ptsToU128 (p + 152#64) .full (word128OfBytesLE (bs.drop 152) 0) ∗
  ptsToU128 (p + 168#64) .full (word128OfBytesLE (bs.drop 168) 0) ∗
  ptsToU128 (p + 184#64) .full (word128OfBytesLE (bs.drop 184) 0) ∗
  ptsToU128 (p + 200#64) .full (word128OfBytesLE (bs.drop 200) 0) ∗
  ptsToU128 (p + 216#64) .full (word128OfBytesLE (bs.drop 216) 0) ∗
  ptsToU128 (p + 232#64) .full (word128OfBytesLE (bs.drop 232) 0) ∗
  ptsToU128 (p + 248#64) .full (word128OfBytesLE (bs.drop 248) 0)

theorem ptsTo_eq_words264 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 264) :
    ptsTo p .full bs = Words264At p bs := by
  unfold Words264At
  rw [split_ptsTo_word64 p .full (n := 256) h]
  have step : ∀ (q : BitVec 64) (xs : List (BitVec 8)) (k : Nat),
      k ≤ 15 → xs.length = 16 * (k + 1) →
      ptsTo q .full xs =
        (ptsToU128 q .full (word128OfBytesLE xs 0) ∗ ptsTo (q + 16#64) .full (xs.drop 16)) := by
    intro q xs k hk hlen
    exact split_ptsTo_word128 q .full (n := 16 * k) (by omega) (by omega)
  rw [step (p + 8#64) (bs.drop 8) 15 (by omega) (by simp [h])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop, Nat.reduceAdd]
  rw [step (p + 24#64) (bs.drop 24) 14 (by omega) (by simp [h])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop, Nat.reduceAdd]
  rw [step (p + 40#64) (bs.drop 40) 13 (by omega) (by simp [h])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop, Nat.reduceAdd]
  rw [step (p + 56#64) (bs.drop 56) 12 (by omega) (by simp [h])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop, Nat.reduceAdd]
  rw [step (p + 72#64) (bs.drop 72) 11 (by omega) (by simp [h])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop, Nat.reduceAdd]
  rw [step (p + 88#64) (bs.drop 88) 10 (by omega) (by simp [h])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop, Nat.reduceAdd]
  rw [step (p + 104#64) (bs.drop 104) 9 (by omega) (by simp [h])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop, Nat.reduceAdd]
  rw [step (p + 120#64) (bs.drop 120) 8 (by omega) (by simp [h])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop, Nat.reduceAdd]
  rw [step (p + 136#64) (bs.drop 136) 7 (by omega) (by simp [h])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop, Nat.reduceAdd]
  rw [step (p + 152#64) (bs.drop 152) 6 (by omega) (by simp [h])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop, Nat.reduceAdd]
  rw [step (p + 168#64) (bs.drop 168) 5 (by omega) (by simp [h])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop, Nat.reduceAdd]
  rw [step (p + 184#64) (bs.drop 184) 4 (by omega) (by simp [h])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop, Nat.reduceAdd]
  rw [step (p + 200#64) (bs.drop 200) 3 (by omega) (by simp [h])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop, Nat.reduceAdd]
  rw [step (p + 216#64) (bs.drop 216) 2 (by omega) (by simp [h])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop, Nat.reduceAdd]
  rw [step (p + 232#64) (bs.drop 232) 1 (by omega) (by simp [h])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop, Nat.reduceAdd]
  rw [step (p + 248#64) (bs.drop 248) 0 (by omega) (by simp [h])]
  simp only [List.drop_drop, Nat.reduceAdd, show List.drop 264 bs = [] by simp [h],
    ptsTo_nil, sepConj_emp]

/-- Appends one `ProtoChainData` onto `ProtoChainSliceOwn`. -/
theorem protoChainSliceOwn_append_one (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (dq : Dfrac) (chs : List ProtoChainData) (ch : ProtoChainData) :
    (ProtoChainSliceOwn block basePtr dq chs ∗
      ProtoChainOwn block (basePtr + BitVec.ofNat 64 (104 * chs.length)) dq ch) ⊢
      ProtoChainSliceOwn block basePtr dq (chs ++ [ch]) := by
  induction chs generalizing basePtr with
  | nil =>
    simp only [ProtoChainSliceOwn, List.nil_append, List.length_nil, Nat.mul_zero,
      BitVec.add_zero, emp_sepConj, sepConj_emp]
    exact Entails.rfl
  | cons c cs ih =>
    simp only [ProtoChainSliceOwn, List.cons_append, List.length_cons]
    have haddr : basePtr + BitVec.ofNat 64 (104 * (cs.length + 1)) =
        (basePtr + 104#64) + BitVec.ofNat 64 (104 * cs.length) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      bv_omega
    rw [haddr, sepConj_assoc]
    exact sepConj_mono_right _ (ih (basePtr + 104#64))

/-- Packs `VecProtoMessageKeyOwn` for an empty `Vec<MessageKey>` (`cap = 0, ptr = 8, len = 0`). -/
theorem vecProtoMessageKeyOwn_empty (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (hbnd : ptr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 ptr .full 0#64 ∗ ptsToU64 (ptr + 8#64) .full 8#64 ∗
      ptsToU64 (ptr + 16#64) .full 0#64) ⊢
      VecProtoMessageKeyOwn block ptr .full [] := by
  unfold VecProtoMessageKeyOwn
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 8#64)
  rw [pure_eq_emp ⟨hbnd, Nat.le_refl _, by decide, by decide, by decide, by decide, by decide⟩,
      emp_sepConj]
  simp only [↓reduceIte, List.length_nil, sepConj_emp]
  exact Entails.rfl

/-- Packs `RustVecU8Own` for an empty `Vec<u8>` (`cap = 0, ptr = 1, len = 0`). -/
theorem rustVecU8Own_empty (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (hbnd : ptr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 ptr .full 0#64 ∗ ptsToU64 (ptr + 8#64) .full 1#64 ∗
      ptsToU64 (ptr + 16#64) .full 0#64) ⊢
      RustVecU8Own block ptr .full [] := by
  unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 1#64)
  rw [pure_eq_emp ⟨hbnd, Nat.le_refl _, by decide, by decide, by decide⟩, emp_sepConj]
  simp only [↓reduceIte, List.length_nil, sepConj_emp]
  exact Entails.rfl

/-- Packs `RustVecU8Own` for a freshly allocated non-empty `Vec<u8>` (`cap = len = bs.length`). -/
theorem rustVecU8Own_fresh (block : BitVec 64 → Nat → SepProp) (ptr bufPtr : BitVec 64)
    (bs : List (BitVec 8))
    (hbnd : ptr.toNat + 24 ≤ 2 ^ 64) (hlt : bs.length < 2 ^ 63) (hne : bs.length ≠ 0)
    (hbufNe : bufPtr ≠ 0#64) (hbufBnd : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsToU64 ptr .full (BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (ptr + 8#64) .full bufPtr ∗
      ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗ block bufPtr bs.length) ⊢
      RustVecU8Own block ptr .full bs := by
  unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ bs.length)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  rw [pure_eq_emp ⟨hbnd, Nat.le_refl _, hlt, hbufNe, hbufBnd⟩, emp_sepConj]
  simp only [hne, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]
  sep_perm

/-- `RelocAt` instance for `RatchetStateOwnProto` (`176` B). -/
theorem reloc_ratchetStateProto (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (rs : RatchetState) (rcChs : List ProtoChainData) :
    RelocAt (fun p => RatchetStateOwnProto block p dq rs rcChs) dq 176 := by
  intro src dst hdst
  unfold RatchetStateOwnProto
  have h1 := reloc_vecChain block dq rcChs
  have h2 := reloc_optSenderChain dq rs.senderChain
  have h3 : RelocAt (fun p => ptsTo p dq (keyToBytes32 rs.rootKey)) dq 32 := by
    have h := reloc_ptsTo dq (keyToBytes32 rs.rootKey)
    rwa [show (keyToBytes32 rs.rootKey).length = 32 by simp [keyToBytes32]] at h
  have h4 : RelocAt (fun p => ptsToU64 p dq (BitVec.ofNat 64 rs.maxForwardJumps)) dq 8 :=
    reloc_ptsTo dq (leBytes64 (BitVec.ofNat 64 rs.maxForwardJumps))
  have h5 : RelocAt (fun p => ptsToU32 p dq rs.previousCounter) dq 4 :=
    reloc_ptsTo dq (leBytes32 rs.previousCounter)
  have h12 := reloc_pair h1 h2
  have h34 := reloc_pair h3 h4
  have h1234 := reloc_pair h12 h34
  have h12345 := reloc_pair h1234 h5
  refine sepExists_elim fun pad => pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
  have h6 : RelocAt (fun p => ptsTo p dq pad) dq 4 := by
    have h := reloc_ptsTo dq pad; rwa [hpad] at h
  have hall := reloc_pair h12345 h6 src dst hdst
  dsimp only at hall
  simp only [BitVec.add_assoc, Nat.reduceAdd, BitVec.reduceAdd] at hall
  refine Entails.trans (by sep_perm) (Entails.trans hall (sepExists_mono fun raw => ?_))
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
  refine Entails.trans (sepImp_mp _ _) ?_
  refine Entails.trans ?_ (sepExists_intro _ pad)
  rw [pure_eq_emp ⟨hdst, hpad⟩, emp_sepConj]
  sep_perm

/-- `RelocAt` instance for `TripleRatchetOwnProto` (`264` B). -/
theorem reloc_tripleRatchetProto (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (tr : TripleRatchet (List (BitVec 8))) (rcChs : List ProtoChainData) :
    RelocAt (fun p => TripleRatchetOwnProto block p dq tr rcChs) dq 264 := by
  intro src dst hdst
  unfold TripleRatchetOwnProto
  refine pure_sepConj_elim_left fun _ => ?_
  have h1 := reloc_ratchetStateProto block dq tr.ratchet rcChs
  have h2 := reloc_vecU8 block dq tr.pqrState
  have h3 : RelocAt (fun p => IdentityKeyAt p dq tr.localIdentityKey) dq 32 :=
    reloc_publicKey dq tr.localIdentityKey.publicKey
  have h4 : RelocAt (fun p => IdentityKeyAt p dq tr.remoteIdentityKey) dq 32 :=
    reloc_publicKey dq tr.remoteIdentityKey.publicKey
  have hall := reloc_pair (reloc_pair h1 h2) (reloc_pair h3 h4) src dst hdst
  dsimp only at hall
  simp only [BitVec.add_assoc, Nat.reduceAdd, BitVec.reduceAdd] at hall
  refine Entails.trans (by sep_perm) (Entails.trans hall (sepExists_mono fun raw => ?_))
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
  refine Entails.trans (sepImp_mp _ _) ?_
  refine pure_sepConj_intro_left hdst ?_
  sep_perm

/-- `RelocAt` instance for `OptVecU8Own` (`24` B). -/
theorem reloc_optVecU8 (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (opt : Option (List (BitVec 8))) :
    RelocAt (fun p => OptVecU8Own block p dq opt) dq 24 := by
  cases opt with
  | none =>
    intro src dst hdst
    unfold OptVecU8Own
    refine sepExists_elim fun tail => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
    have h1 : RelocAt (fun p => ptsToU64 p dq vecNoneNicheWord) dq 8 :=
      reloc_ptsTo dq (leBytes64 vecNoneNicheWord)
    have h2 : RelocAt (fun p => ptsTo p dq tail) dq 16 := by
      have h := reloc_ptsTo dq tail; rwa [ht] at h
    have hall := reloc_pair h1 h2 src dst hdst
    dsimp only at hall
    refine Entails.trans hall (sepExists_mono fun raw => ?_)
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
    refine Entails.trans (sepImp_mp _ _) ?_
    refine Entails.trans ?_ (sepExists_intro _ tail)
    rw [pure_eq_emp ⟨hdst, ht⟩, emp_sepConj]; exact Entails.rfl
  | some bs =>
    exact reloc_vecU8 block dq bs

/-- Exposes `MessageKeyGenValOwn ... (.seed g)` (`88` B) at `p` as raw bytes with a re-pack wand. -/
theorem expose_mkgSeed_88 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (g : MessageKeyGenerator) :
    MessageKeyGenValOwn block p .full (.seed g) ⊢
      ∃ₛ raw88 : List (BitVec 8),
        ⌜raw88.length = 88 ∧ word32OfBytesLE raw88 0 = 1#32⌝ ∗
        ptsTo p .full raw88 ∗
        (ptsTo p .full raw88 -∗ MessageKeyGenValOwn block p .full (.seed g)) := by
  unfold MessageKeyGenValOwn
  refine sepExists_elim fun pad4 => sepExists_elim fun tail52 =>
    pure_sepConj_elim_left fun ⟨hal, hbnd, hp4, ht52⟩ => ?_
  have h1 : RelocAt (fun q => ptsToU32 q .full 1#32) .full 4 := reloc_ptsTo .full (leBytes32 1#32)
  have h2 : RelocAt (fun q => ptsTo q .full pad4) .full 4 := by
    have h := reloc_ptsTo .full pad4; rwa [hp4] at h
  have h3 := reloc_vecU8 block .full g.seed
  have h4 : RelocAt (fun q => ptsToU32 q .full g.counter) .full 4 := reloc_ptsTo .full (leBytes32 g.counter)
  have h5 : RelocAt (fun q => ptsTo q .full tail52) .full 52 := by
    have h := reloc_ptsTo .full tail52; rwa [ht52] at h
  have hrest := reloc_pair (reloc_pair (reloc_pair h2 h3) h4) h5 (p + 4#64) (p + 4#64) (by bv_omega)
  dsimp only at hrest
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hrest
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_right (ptsToU32 p .full 1#32) hrest) ?_)
  rw [AtomSep.sepExists_sepConj_right]
  refine sepExists_elim fun rest84 => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜rest84.length = 84⌝ ∗ ptsToU32 p .full 1#32 ∗ ptsTo (p + 4#64) .full rest84 ∗ _) ?_
  refine pure_sepConj_elim_left fun h84 => ?_
  let raw88 := leBytes32 1#32 ++ rest84
  have hl88 : raw88.length = 88 := by simp [raw88, h84]
  have hw0 : word32OfBytesLE raw88 0 = 1#32 := by
    dsimp only [raw88]
    have hle : leBytes32 (word32OfBytesLE (leBytes32 1#32 ++ rest84) 0) = leBytes32 1#32 := by
      rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [h84])]; simp [leBytes32]
    have := congrArg (fun l => word32OfBytesLE l 0) hle
    simp
  have happ : (ptsToU32 p .full 1#32 ∗ ptsTo (p + 4#64) .full rest84) = ptsTo p .full raw88 := by
    dsimp only [ptsToU32, raw88]
    have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 1#32) (bs2 := rest84)
      (by simp [h84])
    rw [show (leBytes32 1#32).length = 4 from rfl] at h
    exact h.symm
  refine Entails.trans ?_ (sepExists_intro
    (fun raw88 => ⌜raw88.length = 88 ∧ word32OfBytesLE raw88 0 = 1#32⌝ ∗
      ptsTo p .full raw88 ∗
      (ptsTo p .full raw88 -∗ MessageKeyGenValOwn block p .full (.seed g))) raw88)
  refine pure_sepConj_intro_left ⟨hl88, hw0⟩ ?_
  rw [← sepConj_assoc, happ]
  refine sepConj_mono_right _ (sepImp_intro ?_)
  rw [← happ]
  refine Entails.trans (by sep_perm : _ ⊢ ptsToU32 p .full 1#32 ∗ (ptsTo (p + 4#64) .full rest84 ∗ _)) ?_
  refine Entails.trans (sepConj_mono_right _
    (Entails.trans (by sep_cancel; exact Entails.rfl) (sepImp_mp (ptsTo (p + 4#64) .full rest84) _))) ?_
  refine Entails.trans ?_ (sepExists_intro _ pad4)
  refine Entails.trans ?_ (sepExists_intro _ tail52)
  rw [pure_eq_emp ⟨hal, hbnd, hp4, ht52⟩, emp_sepConj]
  sep_perm

/-- Packs `PollReadyVecResultOwn m.Block sretPtr (some pt)` from `-2` tag, `(cap, outPtr, len)`,
backing buffer + block + uninit tail, and 16-byte trailing bytes. -/
theorem pack_pollReadyVec_some_of_aes (block : BitVec 64 → Nat → SepProp)
    (sretPtr outPtr : BitVec 64) (cap : Nat) (pt tail16 : List (BitVec 8))
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (htail16 : tail16.length = 16)
    (hle : pt.length ≤ cap) (hcap63 : cap < 2 ^ 63) (hcap_ne : cap ≠ 0)
    (hout_ne : outPtr ≠ 0#64) (hout_bnd : outPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 sretPtr .full resultOkNeg2Word ∗
      ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (sretPtr + 16#64) .full outPtr ∗
      ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 pt.length) ∗
      ptsTo (sretPtr + 32#64) .full tail16 ∗
      block outPtr cap ∗ ptsTo outPtr .full pt ∗
      ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (cap - pt.length)) ⊢
      PollReadyVecResultOwn block sretPtr (some pt) := by
  unfold PollReadyVecResultOwn
  dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.ResultNeg2AnyErrOwn, RustVecU8Own]
  refine Entails.trans ?_ (sepExists_intro _ tail16)
  rw [pure_eq_emp ⟨hsret48, htail16⟩, emp_sepConj]
  refine sepConj_mono_right _ ?_
  have hvec : (ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (sretPtr + 16#64) .full outPtr ∗
      ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 pt.length) ∗
      block outPtr cap ∗ ptsTo outPtr .full pt ∗
      ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (cap - pt.length)) ⊢
      RustVecU8Own block (sretPtr + 8#64) .full pt := by
    unfold RustVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ outPtr)
    rw [pure_eq_emp ⟨by bv_omega, hle, hcap63, hout_ne, hout_bnd⟩, emp_sepConj]
    simp only [hcap_ne, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  refine Entails.trans (by sep_perm) (sepConj_mono_left _ hvec)

/-! ## 3. Pure Evaluator Unpacking for `Bug03` & `Bug11` -/

theorem createChainEval_ok_props {F : ShaCompress} {rk : List (BitVec 8)}
    {pk : PublicKey} {sk : PrivateKey} {rk1 : List (BitVec 8)} {ck : ChainKey}
    (h : createChainEval F rk pk sk = .ok (rk1, ck)) :
    rk1.length = 32 ∧ ck.index = 0#32 := by
  unfold createChainEval at h
  dsimp only at h
  split at h
  · nomatch h
  · injection h with hpair
    have hrk := congrArg Prod.fst hpair
    have hck := congrArg Prod.snd hpair
    subst hrk hck
    refine ⟨?_, rfl⟩
    have hexp : (CryptoGames.HKDF.hkdfExpand F
        (hkdfExtractRawBytes F (some rk)
          (CryptoGames.RFC7748.x25519Ref sk.bytes pk.bytes).toList)
        whisperRatchetInfo 64).length = 64 :=
      hkdfExpand_length_64 F _ _
    simp [hexp]

theorem findReceiverChainIndex_none_of_key_none {rs : RatchetState} {ek : PublicKey}
    (h : rs.findReceiverChainKey ek = .ok none) :
    rs.findReceiverChainIndex ek = none := by
  unfold RatchetState.findReceiverChainKey at h
  cases hi : rs.findReceiverChainIndex ek with
  | none => rfl
  | some idx =>
    rw [hi] at h; dsimp only at h
    cases hc : rs.receiverChains[idx]? with
    | none => rw [hc] at h; nomatch h
    | some rc =>
      rw [hc] at h; dsimp only at h
      cases hk : rc.chainKey with
      | none => rw [hk] at h; nomatch h
      | some _ => rw [hk] at h; nomatch h

theorem findReceiverChainIndex_append_self {rs : RatchetState} {ek : PublicKey}
    {ck : ChainKey}
    (hnone : rs.findReceiverChainIndex ek = none) :
    ({ rs with receiverChains := rs.receiverChains ++ [⟨ek, some ck, []⟩] } : RatchetState).findReceiverChainIndex ek =
      some rs.receiverChains.length := by
  unfold RatchetState.findReceiverChainIndex at hnone ⊢
  dsimp only
  have hnot : ∀ rc ∈ rs.receiverChains, (rc.senderRatchetKey == ek) = false := by
    intro rc hrc
    cases hb : (rc.senderRatchetKey == ek)
    · rfl
    · exfalso
      have hsome : (List.findIdx? (fun c : ReceiverChain => c.senderRatchetKey == ek)
          rs.receiverChains).isSome = true := by
        rw [List.findIdx?_isSome, List.any_eq_true]
        exact ⟨rc, hrc, hb⟩
      rw [hnone] at hsome; simp at hsome
  clear hnone
  generalize rs.receiverChains = rcs at hnot ⊢
  induction rcs with
  | nil => simp [List.findIdx?, List.findIdx?.go]
  | cons a t ih =>
    have ha : (a.senderRatchetKey == ek) = false := hnot a List.mem_cons_self
    have ht := ih (fun rc hrc => hnot rc (List.mem_cons_of_mem a hrc))
    rw [List.cons_append, List.findIdx?_cons, ha]
    simp [ht]

theorem consumeMessageKey_zero_jump_eq (F : ShaCompress) (theirEk : PublicKey)
    (ck : ChainKey) (msgType : MessageType) (rs : RatchetState) (ci : Nat)
    (hidx0 : ck.index = 0#32)
    (hfind : rs.findReceiverChainIndex theirEk = some ci)
    (hget : rs.receiverChains[ci]? = some ⟨theirEk, some ck, []⟩) :
    RatchetState.consumeMessageKey F theirEk ck 0#32 msgType rs =
      (.ok (ck.messageKeys F),
        { rs with receiverChains := rs.receiverChains.set ci ⟨theirEk, some (step1 F ck), []⟩ }) := by
  change CryptoGames.LibsignalSession.Mut.exec
      (RatchetState.consumeMessageKey F theirEk ck 0#32 msgType) rs = _
  unfold RatchetState.consumeMessageKey
  rw [hidx0]
  have hnotlt : ¬ ((0#32 : BitVec 32) < 0#32) := by decide
  have hsub0 : ((0#32 : BitVec 32) - 0#32).toNat = 0 := by decide
  have hnotgt : ¬ (rs.maxForwardJumps < 0) := by omega
  have hnext : ck.nextChainKey F = .ok (step1 F ck) := by
    unfold ChainKey.nextChainKey step1
    rw [hidx0]
    simp
  simp only [hnotlt, ↓reduceIte, hsub0, hnotgt, CryptoGames.LibsignalSession.Mut.exec,
    Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run, StateT.run, StateT.bind,
    ExceptT.bindCont, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift,
    ExceptT.lift, Functor.map, StateT.map, get, MonadState.get, getThe, MonadStateOf.get,
    StateT.get, pure, ExceptT.pure, StateT.pure, RatchetState.advanceChain,
    CryptoGames.LibsignalSession.liftE, hnext, RatchetState.setReceiverChainKey,
    hfind, hget, set, MonadStateOf.set, StateT.set]

theorem setNthRecvChainPriv_append_set (rcs : List ReceiverChain) (theirEk : PublicKey)
    (ck0 ck1 : ChainKey) (priv : List (BitVec 8)) :
    let ch0 : ProtoChainData :=
      { senderRatchetKey := theirEk.serialize
        senderRatchetKeyPrivate := priv
        messageKeys := []
        chainKey := some (.ofChainKey ck0) }
    ((rcs.map ProtoChainData.ofReceiverChain ++ [ch0]).set rcs.length
        { ch0 with chainKey := some (.ofChainKey ck1) }) =
      setNthRecvChainPriv rcs.length priv
        (((rcs ++ [(⟨theirEk, some ck0, []⟩ : ReceiverChain)]).set rcs.length
            (⟨theirEk, some ck1, []⟩ : ReceiverChain)).map ProtoChainData.ofReceiverChain) := by
  dsimp only
  let c0 : ProtoChainData :=
    { senderRatchetKey := theirEk.serialize
      senderRatchetKeyPrivate := priv
      messageKeys := []
      chainKey := some (.ofChainKey ck0) }
  let c1 : ProtoChainData :=
    { senderRatchetKey := theirEk.serialize
      senderRatchetKeyPrivate := priv
      messageKeys := []
      chainKey := some (.ofChainKey ck1) }
  have hlhs : (rcs.map ProtoChainData.ofReceiverChain ++ [c0]).set rcs.length c1 =
      rcs.map ProtoChainData.ofReceiverChain ++ [c1] := by
    rw [List.set_append]
    simp [List.length_map]
  have hrhs0 : (rcs ++ [(⟨theirEk, some ck0, []⟩ : ReceiverChain)]).set rcs.length
      (⟨theirEk, some ck1, []⟩ : ReceiverChain) =
      rcs ++ [(⟨theirEk, some ck1, []⟩ : ReceiverChain)] := by
    rw [List.set_append]
    simp
  change (rcs.map ProtoChainData.ofReceiverChain ++ [c0]).set rcs.length c1 = _
  rw [hlhs, hrhs0, List.map_append, List.map_singleton]
  unfold setNthRecvChainPriv
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_mapIdx]
    by_cases hlt : i < rcs.length
    · have hne : i ≠ rcs.length := Nat.ne_of_lt hlt
      simp [hlt, hne]
    · have hi_eq : i = rcs.length := by simp at hi1; omega
      subst hi_eq
      simp [c1, ProtoChainData.ofReceiverChain]

theorem recvChainsMatchKeys_append_one {rcs : List ReceiverChain}
    (theirEk : PublicKey) (ck : ChainKey) (priv : List (BitVec 8)) :
    RecvChainsMatchKeys (rcs ++ [⟨theirEk, some ck, []⟩])
      (rcs.map .ofReceiverChain ++
        [{ senderRatchetKey := theirEk.serialize
           senderRatchetKeyPrivate := priv
           messageKeys := []
           chainKey := some (.ofChainKey ck) }]) := by
  unfold RecvChainsMatchKeys
  induction rcs with
  | nil => exact List.Forall₂.cons rfl List.Forall₂.nil
  | cons c cs ih => exact List.Forall₂.cons rfl ih

/-- Unpacked happy-path execution trace for `evalTryDecryptBug03`. -/
structure Bug03TryTrace (sd sdAfter : ProtoSessionData) (sm : SignalMessage)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape pt : List (BitVec 8)) where
  localIk : IdentityKey
  remoteIk : IdentityKey
  tr : TripleRatchet (List (BitVec 8))
  oldSc : SenderChain
  rk1Bs : List (BitVec 8)
  recvCk : ChainKey
  h32 : (tape.take 32).length = 32
  rk2Bs : List (BitVec 8)
  sendCk : ChainKey
  spqrOut : Recv
  salt : Salt
  hloc : decodeIdentityKey sd.localIdentityPublic = .ok localIk
  hrem_ne : ¬ sd.remoteIdentityPublic.isEmpty
  hrem : decodeIdentityKey sd.remoteIdentityPublic = .ok remoteIk
  hsame : isSameAccountBool localIk recipientName remoteIk senderName = false
  htr : synProtocolOps.trExtract sd false = .ok tr
  hrcs_map : ∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain
  hfind_none : tr.ratchet.findReceiverChainKey sm.senderRatchetKey = .ok none
  hsc : tr.ratchet.senderChain = some oldSc
  hlen_le : tr.ratchet.receiverChains.length ≤ 4
  hmaxj : tr.ratchet.maxForwardJumps ≤ 25000
  hpqr_len : tr.pqrState.length ≤ 300000
  hpqr_val : synProtocolOps.trPqrValid tr.pqrState
  hpqr_gr : synSpqrRecvGreater tr.pqrState sm.pqRatchet
  hctr0 : sm.counter = 0#32
  htape32 : 32 ≤ tape.length
  hc1 : synProtocolOps.createChainEval (keyToBytes32 tr.ratchet.rootKey)
      sm.senderRatchetKey oldSc.ratchetKey.privateKey = .ok (rk1Bs, recvCk)
  hrk1_32 : rk1Bs.length = 32
  hrecv_idx0 : recvCk.index = 0#32
  hc2 : synProtocolOps.createChainEval rk1Bs sm.senderRatchetKey
      ⟨clampScalar ⟨tape.take 32, h32⟩⟩ = .ok (rk2Bs, sendCk)
  hrk2_32 : rk2Bs.length = 32
  hspqr : recv (spqrDeps realCrypto.F realPqxdhPrims.K)
      (spqrHkdfWith realCrypto.F) tr.pqrState sm.pqRatchet = .ok spqrOut
  hsalt : recvKeyToSalt? spqrOut.key = some salt
  hmac :
    let mkg := recvCk.messageKeys realCrypto.F
    let mks := evalMkgGenerateKeys realCrypto.F (.seed mkg) salt
    let serAddrs := serializeProtocolAddresses uuidTryParse
      senderName senderDev32 recipientName recipientDev32
    sm.verifyMacWithAddresses realCrypto.F serAddrs
      tr.remoteIdentityKey tr.localIdentityKey mks.macKey = true
  haes :
    let mkg := recvCk.messageKeys realCrypto.F
    let mks := evalMkgGenerateKeys realCrypto.F (.seed mkg) salt
    aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
      (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext = some pt
  hsd_eq :
    let newPriv : PrivateKey := ⟨clampScalar ⟨tape.take 32, h32⟩⟩
    let newPub : PublicKey := ⟨⟨x25519Pubkey newPriv.bytes.toList, hs_x25519Pubkey_len _⟩⟩
    let prevCtr : BitVec 32 :=
      if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32
    let ch0 : ProtoChainData :=
      { senderRatchetKey := sm.senderRatchetKey.serialize
        senderRatchetKeyPrivate := oldSc.ratchetKey.privateKey.bytes.toList
        messageKeys := []
        chainKey := some (.ofChainKey recvCk) }
    let rcChs1 := tr.ratchet.receiverChains.map .ofReceiverChain ++ [ch0]
    let rcChs2 := rcChs1.set tr.ratchet.receiverChains.length
      { ch0 with chainKey := some (.ofChainKey (step1 realCrypto.F recvCk)) }
    let rs1 : RatchetState :=
      { tr.ratchet with
        rootKey := bytesToKey32 rk2Bs
        senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
        receiverChains := tr.ratchet.receiverChains ++ [⟨sm.senderRatchetKey, some recvCk, []⟩]
        previousCounter := prevCtr }
    let tr' : TripleRatchet (List (BitVec 8)) :=
      { tr with ratchet := rs1, pqrState := spqrOut.state }
    { { applyTrProto tr' (synProtocolOps.trSessionAfter sd) with receiverChains := rcChs2 } with
      pendingPreKey := none, pendingKyberPreKey := none } = sdAfter

theorem serializeProtocolAddresses_trunc8
    (sName : List (BitVec 8)) (sDev32 : BitVec 32) (sDev : BitVec 8)
    (rName : List (BitVec 8)) (rDev32 : BitVec 32) (rDev : BitVec 8)
    (hs : sDev32.truncate 8 = sDev) (hr : rDev32.truncate 8 = rDev) :
    serializeProtocolAddresses uuidTryParse sName sDev32 rName rDev32 =
      serializeProtocolAddresses uuidTryParse sName (sDev.zeroExtend 32) rName (rDev.zeroExtend 32) := by
  unfold serializeProtocolAddresses
  have hs0 : (sDev.zeroExtend 32).truncate 8 = sDev := by bv_omega
  have hr0 : (rDev.zeroExtend 32).truncate 8 = rDev := by bv_omega
  rw [hs, hr, hs0, hr0]

theorem unpack_bug03_try_trace {sd sdAfter : ProtoSessionData} {sm : SignalMessage}
    {senderName : List (BitVec 8)} {senderDev32 : BitVec 32} {senderDev : BitVec 8}
    {recipientName : List (BitVec 8)} {recipientDev32 : BitVec 32} {recipientDev : BitVec 8}
    {tape pt : List (BitVec 8)} {rik : IdentityKey}
    (hsd_tr : senderDev32.truncate 8 = senderDev)
    (hrd_tr : recipientDev32.truncate 8 = recipientDev)
    (hdom : synTryHappyDom sd sm senderName recipientName tape)
    (heval : evalTryDecryptBug03 realCrypto.F realPqxdhPrims.K synProtocolOps
      sd sm senderName senderDev recipientName recipientDev tape = .ok (pt, sdAfter, rik)) :
    Nonempty (Bug03TryTrace sd sdAfter sm senderName senderDev32 recipientName recipientDev32 tape pt) := by
  obtain ⟨hdom_tr, localIk, remoteIk, hloc, hrem, hsame, tr, htr⟩ := hdom
  obtain ⟨hrem_ne, _, hrcs_map, _hch_ok, hmaxj, _hch_step, _, hpqr_len, hpqr_val, hlen_le,
    _hseed, hfind_none, hsc_some, hctr0, htape32, hpqr_gr⟩ := hdom_tr tr htr
  cases hsc : tr.ratchet.senderChain with
  | none => rw [hsc] at hsc_some; simp at hsc_some
  | some oldSc =>
    have hself : ratchetIsSelfSend sd recipientName senderName = false := by
      unfold ratchetIsSelfSend
      rw [hloc, hrem]
      have hrem_ne' : sd.remoteIdentityPublic.isEmpty = false := by
        cases h : sd.remoteIdentityPublic with
        | nil => exact absurd (by simp [h]) hrem_ne
        | cons _ _ => rfl
      simp [hrem_ne', hsame]
    have h32 : (tape.take 32).length = 32 := by simp [List.length_take]; omega
    unfold evalTryDecryptBug03 at heval
    cases hclean : evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synProtocolOps
        sd sm senderName senderDev recipientName recipientDev tape with
    | panic => rw [hclean] at heval; nomatch heval
    | err => rw [hclean] at heval; nomatch heval
    | ok v =>
      rcases v with ⟨pt0, sdClean, rik0⟩
      rw [hclean] at heval; dsimp only at heval
      simp only [hself, htr] at heval
      rw [hfind_none, hsc] at heval
      simp only [hlen_le, ↓reduceIte] at heval
      injection heval with htuple
      have hpt0 : pt0 = pt := congrArg Prod.fst htuple
      have hsd_b03 : { sdClean with
          receiverChains := setNthRecvChainPriv tr.ratchet.receiverChains.length
            oldSc.ratchetKey.privateKey.bytes.toList sdClean.receiverChains } = sdAfter :=
        congrArg (fun x => x.2.1) htuple
      subst hpt0
      unfold evalTryDecryptWithState at hclean
      have hrem_ne' : sd.remoteIdentityPublic.isEmpty = false := by
        cases h : sd.remoteIdentityPublic with
        | nil => exact absurd (by simp [h]) hrem_ne
        | cons _ _ => rfl
      simp only [hloc, hrem, hrem_ne', hsame, Except.map, Bool.false_eq_true, ↓reduceIte, htr] at hclean
      simp only [hfind_none, Except.toOption] at hclean
      unfold evalDhRatchetStep at hclean
      rw [hsc] at hclean; dsimp only at hclean
      cases hc1 : synProtocolOps.createChainEval (keyToBytes32 tr.ratchet.rootKey)
          sm.senderRatchetKey oldSc.ratchetKey.privateKey with
      | error _ => rw [hc1] at hclean; nomatch hclean
      | ok p1 =>
        rcases p1 with ⟨rk1Bs, recvCk⟩
        rw [hc1] at hclean; dsimp only at hclean
        have ⟨hrk1_32, hrecv_idx0⟩ := createChainEval_ok_props (F := realCrypto.F) hc1
        simp only [h32, ↓reduceDIte] at hclean
        cases hc2 : synProtocolOps.createChainEval rk1Bs sm.senderRatchetKey
            ⟨clampScalar ⟨tape.take 32, h32⟩⟩ with
        | error _ => rw [hc2] at hclean; nomatch hclean
        | ok p2 =>
          rcases p2 with ⟨rk2Bs, sendCk⟩
          rw [hc2] at hclean; dsimp only at hclean
          have ⟨hrk2_32, _⟩ := createChainEval_ok_props (F := realCrypto.F) hc2
          have hdrop0 : (tr.ratchet.receiverChains ++
              [(⟨sm.senderRatchetKey, some recvCk, []⟩ : ReceiverChain)]).length - 5 = 0 := by
            simp; omega
          rw [hdrop0, List.drop_zero] at hclean
          let newPriv : PrivateKey := ⟨clampScalar (⟨tape.take 32, h32⟩ : List.Vector (BitVec 8) 32)⟩
          let newPub : PublicKey := ⟨⟨x25519Pubkey newPriv.bytes.toList, hs_x25519Pubkey_len _⟩⟩
          let prevCtr : BitVec 32 :=
            if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32
          let rs1 : RatchetState :=
            { tr.ratchet with
              rootKey := bytesToKey32 rk2Bs
              senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
              receiverChains := tr.ratchet.receiverChains ++ [⟨sm.senderRatchetKey, some recvCk, []⟩]
              previousCounter := prevCtr }
          have hfind1 : rs1.findReceiverChainIndex sm.senderRatchetKey =
              some tr.ratchet.receiverChains.length :=
            findReceiverChainIndex_append_self (findReceiverChainIndex_none_of_key_none hfind_none)
          have hget1 : rs1.receiverChains[tr.ratchet.receiverChains.length]? =
              some ⟨sm.senderRatchetKey, some recvCk, []⟩ := by
            dsimp only [rs1]
            rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
          have hcmk : synProtocolOps.consumeMkEval realCrypto.F sm.senderRatchetKey
              recvCk sm.counter .whisper rs1 =
              (.ok (recvCk.messageKeys realCrypto.F),
                { rs1 with receiverChains :=
                    (rs1.receiverChains.set tr.ratchet.receiverChains.length
                      ⟨sm.senderRatchetKey, some (step1 realCrypto.F recvCk), []⟩) }) := by
            rw [hctr0]
            exact consumeMessageKey_zero_jump_eq realCrypto.F sm.senderRatchetKey recvCk
              .whisper rs1 tr.ratchet.receiverChains.length hrecv_idx0 hfind1 hget1
          have hcmk' := hcmk
          have hevict : synProtocolOps.dhRatchetEvict = true := rfl
          have hcommit : synProtocolOps.commitSpqrState = true := rfl
          have hvm : synProtocolOps.verifyMacEval =
              fun F sm a b c d => sm.verifyMacWithAddresses F a b c d := rfl
          simp only [hevict, hcommit, eq_self, ↓reduceIte, hvm] at hclean
          dsimp only [rs1, newPub, newPriv, prevCtr, synProtocolOps] at hcmk' hclean
          rw [hcmk'] at hclean; dsimp only at hclean
          cases hspqr : recv (spqrDeps realCrypto.F realPqxdhPrims.K)
              (spqrHkdfWith realCrypto.F) tr.pqrState sm.pqRatchet with
          | error e => cases e <;> (rw [hspqr] at hclean; nomatch hclean)
          | ok spqrOut =>
            rw [hspqr] at hclean; dsimp only at hclean
            cases hsalt : recvKeyToSalt? spqrOut.key with
            | none => rw [hsalt] at hclean; nomatch hclean
            | some salt =>
              rw [hsalt] at hclean; dsimp only at hclean
              cases hmac0 : sm.verifyMacWithAddresses realCrypto.F
                  (serializeProtocolAddresses uuidTryParse senderName (senderDev.zeroExtend 32)
                    recipientName (recipientDev.zeroExtend 32))
                  tr.remoteIdentityKey tr.localIdentityKey
                  (evalMkgGenerateKeys realCrypto.F (.seed (recvCk.messageKeys realCrypto.F)) salt).macKey with
              | false => simp only [hmac0, Bool.not_false, ↓reduceIte] at hclean; nomatch hclean
              | true =>
                simp only [hmac0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hclean
                cases haes : aesCbcDecrypt aes256Dec
                    (bytesToKey (keyToBytes32
                      (evalMkgGenerateKeys realCrypto.F (.seed (recvCk.messageKeys realCrypto.F)) salt).cipherKey))
                    (bytesToBlock (blockToBytesLE
                      (evalMkgGenerateKeys realCrypto.F (.seed (recvCk.messageKeys realCrypto.F)) salt).iv))
                    sm.ciphertext with
                | none => rw [haes] at hclean; nomatch hclean
                | some pt1 =>
                  rw [haes] at hclean; dsimp only at hclean
                  injection hclean with hcl_pair
                  have hpt1 : pt1 = pt0 := congrArg Prod.fst hcl_pair
                  have hsd_cl : { applyTrProto
                      { tr with
                        ratchet := { rs1 with receiverChains :=
                          (rs1.receiverChains.set tr.ratchet.receiverChains.length
                            ⟨sm.senderRatchetKey, some (step1 realCrypto.F recvCk), []⟩) }
                        pqrState := spqrOut.state } sd with
                      pendingPreKey := none, pendingKyberPreKey := none } = sdClean :=
                    congrArg (fun x => x.2.1) hcl_pair
                  subst hpt1
                  have hser_eq := serializeProtocolAddresses_trunc8 senderName senderDev32 senderDev
                    recipientName recipientDev32 recipientDev hsd_tr hrd_tr
                  have hsd_final :
                      let ch0 : ProtoChainData :=
                        { senderRatchetKey := sm.senderRatchetKey.serialize
                          senderRatchetKeyPrivate := oldSc.ratchetKey.privateKey.bytes.toList
                          messageKeys := []
                          chainKey := some (.ofChainKey recvCk) }
                      let rcChs1 := tr.ratchet.receiverChains.map .ofReceiverChain ++ [ch0]
                      let rcChs2 := rcChs1.set tr.ratchet.receiverChains.length
                        { ch0 with chainKey := some (.ofChainKey (step1 realCrypto.F recvCk)) }
                      let tr' : TripleRatchet (List (BitVec 8)) :=
                        { tr with ratchet := rs1, pqrState := spqrOut.state }
                      { { applyTrProto tr' (synProtocolOps.trSessionAfter sd) with receiverChains := rcChs2 } with
                        pendingPreKey := none, pendingKyberPreKey := none } = sdAfter := by
                    rw [← hsd_b03, ← hsd_cl]
                    dsimp only [applyTrProto]
                    have hafter : synProtocolOps.trSessionAfter sd = { sd with receiverChains := [] } ∨
                        synProtocolOps.trSessionAfter sd = { sd with receiverChains := [], pqRatchetState := [] } :=
                      LibsignalBinary.Proofs.Protocol.TripleRatchet10a.tr_session_after_eq sd
                    rcases hafter with ha | ha <;> (rw [ha]; dsimp only [rs1]; rw [setNthRecvChainPriv_append_set])
                  exact ⟨⟨localIk, remoteIk, tr, oldSc, rk1Bs, recvCk, h32, rk2Bs, sendCk,
                    spqrOut, salt, hloc, hrem_ne, hrem, hsame, htr, hrcs_map, hfind_none, hsc,
                    hlen_le, hmaxj, hpqr_len, hpqr_val, hpqr_gr, hctr0, htape32, hc1, hrk1_32,
                    hrecv_idx0, hc2, hrk2_32, hspqr, hsalt, by dsimp only; rw [hser_eq]; exact hmac0,
                    haes, hsd_final⟩⟩

/-- Unpacked happy-path execution trace for `evalTryDecryptBug11`. -/
structure Bug11TryTrace (sd sdAfter : ProtoSessionData) (sm : SignalMessage)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (pt : List (BitVec 8)) where
  localIk : IdentityKey
  remoteIk : IdentityKey
  tr : TripleRatchet (List (BitVec 8))
  oldSc : SenderChain
  rk1Bs : List (BitVec 8)
  recvCk : ChainKey
  rs2 : RatchetState
  mkg : MessageKeyGenerator
  spqrOut : Recv
  salt : Salt
  hloc : decodeIdentityKey sd.localIdentityPublic = .ok localIk
  hrem_ne : ¬ sd.remoteIdentityPublic.isEmpty
  hrem : decodeIdentityKey sd.remoteIdentityPublic = .ok remoteIk
  hsame : isSameAccountBool localIk recipientName remoteIk senderName = false
  htr : synProtocolOps.trExtract sd false = .ok tr
  hrcs_map : ∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain
  hfind_none : tr.ratchet.findReceiverChainKey sm.senderRatchetKey = .ok none
  hsc : tr.ratchet.senderChain = some oldSc
  hlen_le : tr.ratchet.receiverChains.length ≤ 4
  hmaxj : tr.ratchet.maxForwardJumps ≤ 25000
  hpqr_len : tr.pqrState.length ≤ 300000
  hpqr_val : synProtocolOps.trPqrValid tr.pqrState
  hpqr_gr : synSpqrRecvGreater tr.pqrState sm.pqRatchet
  hctr0 : sm.counter = 0#32
  hc1 : synProtocolOps.createChainEval (keyToBytes32 tr.ratchet.rootKey)
      sm.senderRatchetKey oldSc.ratchetKey.privateKey = .ok (rk1Bs, recvCk)
  hrk1_32 : rk1Bs.length = 32
  hch_rs1 :
    let rs1 : RatchetState :=
      { tr.ratchet with
        rootKey := bytesToKey32 rk1Bs
        receiverChains := tr.ratchet.receiverChains ++ [⟨sm.senderRatchetKey, some recvCk, []⟩] }
    ChainsOk rs1
  hcmk :
    let rs1 : RatchetState :=
      { tr.ratchet with
        rootKey := bytesToKey32 rk1Bs
        receiverChains := tr.ratchet.receiverChains ++ [⟨sm.senderRatchetKey, some recvCk, []⟩] }
    synProtocolOps.consumeMkEval realCrypto.F sm.senderRatchetKey recvCk sm.counter .whisper rs1 =
      (.ok mkg, rs2)
  hmkg_seed : mkg.seed.length < 2 ^ 61
  hspqr : recv (spqrDeps realCrypto.F realPqxdhPrims.K)
      (spqrHkdfWith realCrypto.F) tr.pqrState sm.pqRatchet = .ok spqrOut
  hsalt : recvKeyToSalt? spqrOut.key = some salt
  hmac :
    let mks := evalMkgGenerateKeys realCrypto.F (.seed mkg) salt
    let serAddrs := serializeProtocolAddresses uuidTryParse
      senderName senderDev32 recipientName recipientDev32
    sm.verifyMacWithAddresses realCrypto.F serAddrs
      tr.remoteIdentityKey tr.localIdentityKey mks.macKey = true
  haes :
    let mks := evalMkgGenerateKeys realCrypto.F (.seed mkg) salt
    aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
      (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext = some pt
  hsd_eq :
    let tr' : TripleRatchet (List (BitVec 8)) :=
      { tr with ratchet := rs2, pqrState := spqrOut.state }
    { applyTrProto tr' (synProtocolOps.trSessionAfter sd) with
      pendingPreKey := none, pendingKyberPreKey := none } = sdAfter

theorem unpack_bug11_try_trace {sd sdAfter : ProtoSessionData} {sm : SignalMessage}
    {senderName : List (BitVec 8)} {senderDev32 : BitVec 32} {senderDev : BitVec 8}
    {recipientName : List (BitVec 8)} {recipientDev32 : BitVec 32} {recipientDev : BitVec 8}
    {tape pt : List (BitVec 8)} {rik : IdentityKey}
    (hsd_tr : senderDev32.truncate 8 = senderDev)
    (hrd_tr : recipientDev32.truncate 8 = recipientDev)
    (hdom : synTryHappyDom sd sm senderName recipientName tape)
    (heval : evalTryDecryptBug11 realCrypto.F realPqxdhPrims.K synProtocolOps
      sd sm senderName senderDev recipientName recipientDev tape = .ok (pt, sdAfter, rik)) :
    Nonempty (Bug11TryTrace sd sdAfter sm senderName senderDev32 recipientName recipientDev32 pt) := by
  obtain ⟨hdom_tr, localIk, remoteIk, hloc, hrem, hsame, tr, htr⟩ := hdom
  obtain ⟨hrem_ne, _, hrcs_map, _hch_ok, hmaxj, _, hch_step11, hpqr_len, hpqr_val, hlen_le,
    hseed, hfind_none, hsc_some, hctr0, _htape32, hpqr_gr⟩ := hdom_tr tr htr
  cases hsc : tr.ratchet.senderChain with
  | none => rw [hsc] at hsc_some; simp at hsc_some
  | some oldSc =>
    have hself : ratchetIsSelfSend sd recipientName senderName = false := by
      unfold ratchetIsSelfSend
      rw [hloc, hrem]
      have hrem_ne' : sd.remoteIdentityPublic.isEmpty = false := by
        cases h : sd.remoteIdentityPublic with
        | nil => exact absurd (by simp [h]) hrem_ne
        | cons _ _ => rfl
      simp [hrem_ne', hsame]
    unfold evalTryDecryptBug11 at heval
    dsimp only at heval
    simp only [hself, htr] at heval
    simp only [hfind_none, Except.toOption] at heval
    unfold evalDhRatchetStepBug11 at heval
    rw [hsc] at heval; dsimp only at heval
    cases hc1 : synProtocolOps.createChainEval (keyToBytes32 tr.ratchet.rootKey)
        sm.senderRatchetKey oldSc.ratchetKey.privateKey with
    | error _ => rw [hc1] at heval; nomatch heval
    | ok p1 =>
      rcases p1 with ⟨rk1Bs, recvCk⟩
      rw [hc1] at heval; dsimp only at heval
      have ⟨hrk1_32, _⟩ := createChainEval_ok_props (F := realCrypto.F) hc1
      have hdrop0 : (tr.ratchet.receiverChains ++
          [(⟨sm.senderRatchetKey, some recvCk, []⟩ : ReceiverChain)]).length - 5 = 0 := by
        simp; omega
      rw [hdrop0, List.drop_zero] at heval
      let rs1 : RatchetState :=
        { tr.ratchet with
          rootKey := bytesToKey32 rk1Bs
          receiverChains := tr.ratchet.receiverChains ++ [⟨sm.senderRatchetKey, some recvCk, []⟩] }
      have hch_rs1 : ChainsOk rs1 := by
        refine hch_step11 rs1 recvCk ?_
        unfold evalDhRatchetStepBug11
        rw [hsc]; dsimp only; rw [hc1]; dsimp only
        rw [hdrop0, List.drop_zero, ← hsc]
      have hseed1 : ∀ rc ∈ rs1.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61 := by
        intro rc hrc g hg
        dsimp only [rs1] at hrc
        rw [List.mem_append] at hrc
        rcases hrc with hrc | hrc
        · exact hseed rc hrc g hg
        · simp at hrc; subst hrc; simp at hg
      rw [← hsc] at heval
      cases hcmk : synProtocolOps.consumeMkEval realCrypto.F sm.senderRatchetKey
          recvCk sm.counter .whisper rs1 with
      | mk mkRes rs2 =>
        have hcmk' := hcmk
        dsimp only [rs1, synProtocolOps] at hcmk' heval
        rw [hcmk'] at heval; dsimp only at heval
        cases mkRes with
        | error e => cases e <;> nomatch heval
        | ok mkg =>
          have hmkg_seed : mkg.seed.length < 2 ^ 61 :=
            synProtocolOps.consumeMk_seed_len_lt realCrypto.F sm.senderRatchetKey
              recvCk sm.counter .whisper hseed1 hcmk
          cases hspqr : recv (spqrDeps realCrypto.F realPqxdhPrims.K)
              (spqrHkdfWith realCrypto.F) tr.pqrState sm.pqRatchet with
          | error e => cases e <;> (rw [hspqr] at heval; nomatch heval)
          | ok spqrOut =>
            rw [hspqr] at heval; dsimp only at heval
            cases hsalt : recvKeyToSalt? spqrOut.key with
            | none => rw [hsalt] at heval; nomatch heval
            | some salt =>
              rw [hsalt] at heval; dsimp only at heval
              cases hmac0 : sm.verifyMacWithAddresses realCrypto.F
                  (serializeProtocolAddresses uuidTryParse senderName (senderDev.zeroExtend 32)
                    recipientName (recipientDev.zeroExtend 32))
                  tr.remoteIdentityKey tr.localIdentityKey
                  (evalMkgGenerateKeys realCrypto.F (.seed mkg) salt).macKey with
              | false => simp only [hmac0, Bool.not_false, ↓reduceIte] at heval; nomatch heval
              | true =>
                simp only [hmac0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
                cases haes : aesCbcDecrypt aes256Dec
                    (bytesToKey (keyToBytes32
                      (evalMkgGenerateKeys realCrypto.F (.seed mkg) salt).cipherKey))
                    (bytesToBlock (blockToBytesLE
                      (evalMkgGenerateKeys realCrypto.F (.seed mkg) salt).iv))
                    sm.ciphertext with
                | none => rw [haes] at heval; nomatch heval
                | some pt1 =>
                  rw [haes] at heval; dsimp only at heval
                  injection heval with htuple
                  have hpt1 : pt1 = pt := congrArg Prod.fst htuple
                  have hsd_cl : { applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state } sd with
                      pendingPreKey := none, pendingKyberPreKey := none } = sdAfter :=
                    congrArg (fun x => x.2.1) htuple
                  subst hpt1
                  have hser_eq := serializeProtocolAddresses_trunc8 senderName senderDev32 senderDev
                    recipientName recipientDev32 recipientDev hsd_tr hrd_tr
                  have hsd_final :
                      let tr' : TripleRatchet (List (BitVec 8)) :=
                        { tr with ratchet := rs2, pqrState := spqrOut.state }
                      { applyTrProto tr' (synProtocolOps.trSessionAfter sd) with
                        pendingPreKey := none, pendingKyberPreKey := none } = sdAfter := by
                    rw [← hsd_cl]
                    have hafter : synProtocolOps.trSessionAfter sd = { sd with receiverChains := [] } ∨
                        synProtocolOps.trSessionAfter sd = { sd with receiverChains := [], pqRatchetState := [] } :=
                      LibsignalBinary.Proofs.Protocol.TripleRatchet10a.tr_session_after_eq sd
                    dsimp only
                    rw [applyTrProto_trSessionAfter_eq (pops := synProtocolOps) _ sd hafter]
                  exact ⟨⟨localIk, remoteIk, tr, oldSc, rk1Bs, recvCk, rs2, mkg, spqrOut, salt,
                    hloc, hrem_ne, hrem, hsame, htr, hrcs_map, hfind_none, hsc, hlen_le, hmaxj,
                    hpqr_len, hpqr_val, hpqr_gr, hctr0, hc1, hrk1_32, hch_rs1, hcmk, hmkg_seed,
                    hspqr, hsalt, by dsimp only; rw [hser_eq]; exact hmac0, haes, hsd_final⟩⟩

/-! ## 4. Abstract Heap & Stack Budget Splits -/

theorem bug03_tryDecrypt_budgets {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ctLen physAvail slotsAvail : Nat)
    (hpa : tryDecryptPhysCost synProtocolOps ctLen ≤ physAvail)
    (hsa : tryDecryptSlotsCost synProtocolOps ctLen ≤ slotsAvail) :
    let rem := tryDecryptStackNeed m synProtocolOps - 1520
    1520 ≤ tryDecryptStackNeed m synProtocolOps ∧
    synProtocolOps.callStack ≤ rem ∧
    32 + m.mallocStackNeed ≤ rem ∧
    48 + m.mallocStackNeed ≤ rem ∧
    m.mallocStackNeed ≤ rem ∧
    m.freeStackNeed ≤ rem ∧
    480 + max 5120 (max m.mallocStackNeed m.freeStackNeed) ≤ rem ∧
    4016 + max 256 (max m.mallocStackNeed (max m.freeStackNeed synProtocolOps.callStack)) ≤ rem ∧
    trApplyStackNeed m ≤ rem ∧
    80 ≤ rem ∧
    trApplyPhysNeed ≤ synProtocolOps.callPhys ∧
    trApplySlotsNeed ≤ synProtocolOps.callSlots ∧
    4 * mallocPhysCost 32 ≤ synProtocolOps.consumeMkPhys ∧
    4 * mallocSlotsCost 32 ≤ synProtocolOps.consumeMkSlots ∧
    7 * synProtocolOps.callPhys + synProtocolOps.spqrRecvPhys +
      2 * mallocPhysCost 33 + 5 * mallocPhysCost 32 + mallocPhysCost ctLen ≤ physAvail ∧
    7 * synProtocolOps.callSlots + synProtocolOps.spqrRecvSlots +
      2 * mallocSlotsCost 33 + 5 * mallocSlotsCost 32 + mallocSlotsCost ctLen ≤ slotsAvail := by
  have hpc32 : mallocPhysCost 32 ≤ 200000 := by decide
  have hsc32 : mallocSlotsCost 32 ≤ 64 := by decide
  have hpc33 : mallocPhysCost 33 ≤ 200000 := by decide
  have hsc33 : mallocSlotsCost 33 ≤ 64 := by decide
  have hcallP : synProtocolOps.callPhys = 5500000 := rfl
  have hcallS : synProtocolOps.callSlots = 896 := rfl
  have hcallSt : synProtocolOps.callStack = 262144 := rfl
  have hcmkP : synProtocolOps.consumeMkPhys = CONSUME_MK_POOL_PHYS := rfl
  have hcmkS : synProtocolOps.consumeMkSlots = CONSUME_MK_POOL_SLOTS := rfl
  dsimp only [tryDecryptPhysCost, tryDecryptSlotsCost, tryDecryptStackNeed,
    trApplyPhysNeed, trApplySlotsNeed, trApplyStackNeed] at hpa hsa ⊢
  rw [hcallP, hcmkP] at hpa ⊢
  rw [hcallS, hcmkS] at hsa ⊢
  rw [hcallSt]
  dsimp only [CONSUME_MK_POOL_PHYS, CONSUME_MK_POOL_SLOTS] at hpa hsa ⊢
  omega

theorem bug11_tryDecrypt_budgets {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ctLen physAvail slotsAvail : Nat)
    (hpa : tryDecryptPhysCost synProtocolOps ctLen ≤ physAvail)
    (hsa : tryDecryptSlotsCost synProtocolOps ctLen ≤ slotsAvail) :
    let rem := tryDecryptStackNeed m synProtocolOps - 1344
    1344 ≤ tryDecryptStackNeed m synProtocolOps ∧
    synProtocolOps.callStack ≤ rem ∧
    32 + m.mallocStackNeed ≤ rem ∧
    48 + m.mallocStackNeed ≤ rem ∧
    m.mallocStackNeed ≤ rem ∧
    m.freeStackNeed ≤ rem ∧
    4016 + max 256 (max m.mallocStackNeed (max m.freeStackNeed synProtocolOps.callStack)) ≤ rem ∧
    6 * synProtocolOps.callPhys + synProtocolOps.consumeMkPhys + synProtocolOps.spqrRecvPhys +
      2 * mallocPhysCost 33 + mallocPhysCost 32 + mallocPhysCost ctLen ≤ physAvail ∧
    6 * synProtocolOps.callSlots + synProtocolOps.consumeMkSlots + synProtocolOps.spqrRecvSlots +
      2 * mallocSlotsCost 33 + mallocSlotsCost 32 + mallocSlotsCost ctLen ≤ slotsAvail := by
  have hcallSt : synProtocolOps.callStack = 262144 := rfl
  dsimp only [tryDecryptPhysCost, tryDecryptSlotsCost, tryDecryptStackNeed] at hpa hsa ⊢
  rw [hcallSt]
  omega

/-! ## 5. Destination-Independent Relocation & Slice-Borrow Helpers -/

/-- Splits a 32-byte `ptsTo` into two 16-byte `ptsToU128` words. -/
theorem ptsTo_split32_2Q (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (h : bs.length = 32) :
    ptsTo p dq bs =
      (ptsToU128 p dq (word128OfBytesLE bs 0) ∗
        ptsToU128 (p + 16#64) dq (word128OfBytesLE bs 16)) := by
  rw [split_ptsTo_word128 p dq (n := 16) h,
      split_ptsTo_word128 (p + 16#64) dq (n := 0) (by simp [h]),
      show (bs.drop 16).drop 16 = [] by simp [h], ptsTo_nil, sepConj_emp]
  have hw : word128OfBytesLE (bs.drop 16) 0 = word128OfBytesLE bs 16 := by
    have h1 := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs.drop 16) (off := 0) (by simp [h])
    have h2 := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 16) (by omega)
    rw [List.drop_zero] at h1
    have h3 : leBytes128 (word128OfBytesLE (bs.drop 16) 0) = leBytes128 (word128OfBytesLE bs 16) :=
      h1.trans h2.symm
    have h4 := congrArg (fun l => word128OfBytesLE l 0) h3
    simpa [AtomSep.Pure.word128OfBytesLE_leBytes128] using h4
  rw [hw]

/-- Exposes `RustBoxSliceOwn` with strict `ctPtr.toNat + bs.length < 2 ^ 64` for AES-CBC decrypt. -/
theorem expose_box_slice_lt (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    RustBoxSliceOwn block hdrPtr dq bs ⊢
      ∃ₛ ctPtr : BitVec 64,
        ⌜bs.length < 2 ^ 63 ∧ ctPtr ≠ 0#64 ∧ ctPtr.toNat + bs.length < 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr dq ctPtr ∗
        ptsToU64 (hdrPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
        ptsTo ctPtr dq bs ∗
        ((ptsToU64 hdrPtr dq ctPtr ∗
          ptsToU64 (hdrPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
          ptsTo ctPtr dq bs) -∗ RustBoxSliceOwn block hdrPtr dq bs) := by
  dsimp only [RustBoxSliceOwn]
  refine sepExists_elim fun ctPtr => pure_sepConj_elim_left fun ⟨h16, h63, hnz, hbnd⟩ => ?_
  have hct0 :
      (if bs.length = 0 then emp
       else ptsTo ctPtr dq bs ∗ (if dq = .full then block ctPtr bs.length else emp)) =
      (ptsTo ctPtr dq bs ∗
        (if bs.length = 0 then emp else if dq = .full then block ctPtr bs.length else emp)) := by
    by_cases h0 : bs.length = 0
    · rw [List.length_eq_zero_iff.mp h0]; simp [ptsTo_nil]
    · simp [h0]
  rw [hct0]
  have hlt : ptsTo ctPtr dq bs ⊢ ⌜ctPtr.toNat + bs.length < 2 ^ 64⌝ ∗ ptsTo ctPtr dq bs := by
    by_cases h0 : bs = []
    · subst h0; exact pure_sepConj_intro_left (by simpa using ctPtr.isLt) Entails.rfl
    · refine Entails.trans (extract_pers (ptsTo_va_bound h0)) (pure_sepConj_elim_left fun hva => ?_)
      have hlim : Arm64.USER_VA_LIMIT < 2 ^ 64 := by decide
      exact pure_sepConj_intro_left (by omega) Entails.rfl
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo ctPtr dq bs ∗ _)
    (Entails.trans (sepConj_mono_left _ hlt)
      (Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
        (pure_sepConj_elim_left fun hstrict => ?_)))
  refine Entails.trans ?_ (sepExists_intro _ ctPtr)
  rw [pure_eq_emp ⟨h63, hnz, hstrict⟩, emp_sepConj]
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToU64 hdrPtr dq ctPtr ∗ ptsToU64 (hdrPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
      ptsTo ctPtr dq bs ∗ _) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  refine Entails.trans ?_ (sepExists_intro _ ctPtr)
  rw [pure_eq_emp ⟨h16, h63, hnz, hbnd⟩, emp_sepConj, hct0]
  sep_perm

/-- Exposes `RustVecU8Own` for a borrowed read-only slice + later deallocation (`fmtBytes`). -/
theorem expose_vecU8_for_borrow (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Own block hdrPtr .full bs ⊢
      ∃ₛ (cap : Nat) (bp : BitVec 64),
        ⌜bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bp ≠ 0#64 ∧ bp.toNat + cap ≤ 2 ^ 64 ∧
          bs.length < 2 ^ 63 ∧ bp.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (hdrPtr + 8#64) .full bp ∗
        ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo bp .full bs ∗
        (if cap = 0 then emp
         else ptsToUninit (bp + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bp cap) := by
  dsimp only [RustVecU8Own]
  refine sepExists_elim fun cap => sepExists_elim fun bp =>
    pure_sepConj_elim_left fun ⟨_, hle, hc63, hne, hbnd⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bp)
  rw [pure_eq_emp ⟨hle, hc63, hne, hbnd, by omega, by omega⟩, emp_sepConj]
  by_cases hc0 : cap = 0
  · subst hc0
    have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hbs0; simp [ptsTo_nil]
    sep_perm
  · simp only [hc0, ↓reduceIte]; sep_perm

/-- Destination-independent relocation (needed for `RawVec<Chain>::grow_one` where `newBuf` is
existential in the callee postcondition). -/
@[expose] def IndepReloc (P : BitVec 64 → SepProp) (n : Nat) : Prop :=
  ∀ src : BitVec 64, P src ⊢ ∃ₛ (bs : List (BitVec 8)) (B : SepProp),
    ⌜bs.length = n ∧ ∀ dst : BitVec 64, dst.toNat + n ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ B ⊢ P dst)⌝ ∗
    ptsTo src .full bs ∗ B

private theorem ireloc_ptsTo (bs : List (BitVec 8)) :
    IndepReloc (fun p => ptsTo p .full bs) bs.length := by
  intro src
  refine Entails.trans ?_ (sepExists_intro _ bs)
  refine Entails.trans ?_ (sepExists_intro _ emp)
  rw [pure_eq_emp ⟨rfl, fun _ _ => by rw [sepConj_emp]; exact Entails.rfl⟩, emp_sepConj, sepConj_emp]
  exact Entails.rfl

private theorem ireloc_congr {n : Nat} {P Q : BitVec 64 → SepProp}
    (heq : ∀ p, P p = Q p) (h : IndepReloc P n) : IndepReloc Q n := by
  intro src; rw [← heq src]
  refine Entails.trans (h src) (sepExists_mono fun bs => sepExists_mono fun B =>
    pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_)
  rw [pure_eq_emp ⟨hl, fun dst hd => heq dst ▸ hr dst hd⟩, emp_sepConj]; exact Entails.rfl

private theorem ireloc_pure {n : Nat} {P : BitVec 64 → SepProp} (h : IndepReloc P n) :
    IndepReloc (fun p => ⌜p.toNat + n ≤ 2 ^ 64⌝ ∗ P p) n := by
  intro src; dsimp only
  refine pure_sepConj_elim_left fun _ => Entails.trans (h src)
    (sepExists_mono fun bs => sepExists_mono fun B => pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_)
  rw [pure_eq_emp ⟨hl, fun dst hd => by rw [pure_eq_emp hd, emp_sepConj]; exact hr dst hd⟩,
      emp_sepConj]
  exact Entails.rfl

private theorem ireloc_frame_r {n : Nat} {P : BitVec 64 → SepProp} (H : SepProp)
    (h : IndepReloc P n) : IndepReloc (fun p => P p ∗ H) n := by
  intro src; dsimp only
  refine Entails.trans (sepConj_mono_left H (h src)) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun B => ?_
  have hp0 : ∀ (φ : Prop) (A B' : SepProp), ((⌜φ⌝ ∗ A ∗ B') ∗ H) = (⌜φ⌝ ∗ A ∗ (B' ∗ H)) := by
    intros; sep_perm
  rw [hp0]; refine pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ bs)
  refine Entails.trans ?_ (sepExists_intro _ (B ∗ H))
  rw [pure_eq_emp ⟨hl, fun dst hd => by rw [← sepConj_assoc]; exact sepConj_mono_left H (hr dst hd)⟩,
      emp_sepConj]
  exact Entails.rfl

private theorem ireloc_exists {α : Sort _} {n : Nat} {F : α → BitVec 64 → SepProp}
    (h : ∀ x, IndepReloc (F x) n) : IndepReloc (fun p => ∃ₛ x, F x p) n := by
  intro src; dsimp only
  refine sepExists_elim fun x => Entails.trans (h x src)
    (sepExists_mono fun bs => sepExists_mono fun B => pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_)
  rw [pure_eq_emp ⟨hl, fun dst hd => Entails.trans (hr dst hd) (sepExists_intro (fun y => F y dst) x)⟩,
      emp_sepConj]
  exact Entails.rfl

private theorem ireloc_pair {n1 n2 : Nat} {P1 P2 : BitVec 64 → SepProp}
    (hsum : n1 + n2 ≤ 2 ^ 64) (h1 : IndepReloc P1 n1) (h2 : IndepReloc P2 n2) :
    IndepReloc (fun p => P1 p ∗ P2 (p + BitVec.ofNat 64 n1)) (n1 + n2) := by
  intro src; dsimp only
  refine Entails.trans (sepConj_mono_left _ (h1 src))
    (Entails.trans (sepConj_mono_right _ (h2 (src + BitVec.ofNat 64 n1))) ?_)
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs1 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun B1 => ?_
  rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun bs2 => ?_
  rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun B2 => ?_
  have hp0 : ∀ (φ1 φ2 : Prop) (S1 S2 : SepProp),
      ((⌜φ1⌝ ∗ ptsTo src .full bs1 ∗ S1) ∗
        (⌜φ2⌝ ∗ ptsTo (src + BitVec.ofNat 64 n1) .full bs2 ∗ S2)) =
      (⌜φ1⌝ ∗ ⌜φ2⌝ ∗ (ptsTo src .full bs1 ∗ ptsTo (src + BitVec.ofNat 64 n1) .full bs2) ∗
        (S1 ∗ S2)) := by intros; sep_perm
  rw [hp0]
  refine pure_sepConj_elim_left fun ⟨hl1, hr1⟩ => pure_sepConj_elim_left fun ⟨hl2, hr2⟩ => ?_
  have hsum_eq : ∀ p : BitVec 64,
      (ptsTo p .full bs1 ∗ ptsTo (p + BitVec.ofNat 64 n1) .full bs2) =
      ptsTo p .full (bs1 ++ bs2) := by
    intro p
    have ha := (ptsTo_append (addr := p) (dq := .full) (bs1 := bs1) (bs2 := bs2) (by omega)).symm
    rwa [hl1] at ha
  have hpost_d : ∀ dst : BitVec 64, dst.toNat + (n1 + n2) ≤ 2 ^ 64 →
      (ptsTo dst .full (bs1 ++ bs2) ∗ (B1 ∗ B2) ⊢ P1 dst ∗ P2 (dst + BitVec.ofNat 64 n1)) := by
    intro dst hd
    have hdst2 : (dst + BitVec.ofNat 64 n1).toNat + n2 ≤ 2 ^ 64 := by
      by_cases hn2 : n2 = 0
      · subst hn2; simp only [Nat.add_zero]; exact Nat.le_of_lt (dst + BitVec.ofNat 64 n1).isLt
      · rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [← hsum_eq dst]
    have hp2 : ((ptsTo dst .full bs1 ∗ ptsTo (dst + BitVec.ofNat 64 n1) .full bs2) ∗ (B1 ∗ B2)) =
        ((ptsTo dst .full bs1 ∗ B1) ∗ (ptsTo (dst + BitVec.ofNat 64 n1) .full bs2 ∗ B2)) := by
      sep_perm
    rw [hp2]
    exact Entails.trans (sepConj_mono_left _ (hr1 dst (by omega)))
      (sepConj_mono_right _ (hr2 _ hdst2))
  refine Entails.trans ?_ (sepExists_intro _ (bs1 ++ bs2))
  refine Entails.trans ?_ (sepExists_intro _ (B1 ∗ B2))
  rw [hsum_eq src, pure_eq_emp ⟨by simp [hl1, hl2], hpost_d⟩, emp_sepConj]; exact Entails.rfl

private theorem ireloc_hdr24 (w0 w1 w2 : BitVec 64) :
    IndepReloc (fun p => ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗
      ptsToU64 (p + 16#64) .full w2) 24 := by
  have hl : ∀ w, (leBytes64 w).length = 8 := fun _ => by simp
  have hp := ireloc_pair (by simp)
    (ireloc_pair (by simp) (ireloc_ptsTo (leBytes64 w0)) (ireloc_ptsTo (leBytes64 w1)))
    (ireloc_ptsTo (leBytes64 w2))
  refine ireloc_congr (fun p => ?_) hp; rw [hl, hl]; exact sepConj_assoc _ _ _

private theorem ireloc_vecU8 (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8)) :
    IndepReloc (fun p => RustVecU8Own block p .full bs) 24 := by
  dsimp only [RustVecU8Own]; refine ireloc_exists fun cap => ireloc_exists fun bp => ?_
  intro src; dsimp only; refine pure_sepConj_elim_left fun ⟨_, hle, hc63, hne, hbnd⟩ => ?_
  let H := if cap = 0 then emp
    else ptsTo bp .full bs ∗
      (if Dfrac.full = Dfrac.full then
        ptsToUninit (bp + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bp cap else emp)
  have h := ireloc_frame_r H
    (ireloc_hdr24 (BitVec.ofNat 64 cap) bp (BitVec.ofNat 64 bs.length)) src
  dsimp only at h
  have ha : (ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) .full bp ∗
      ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ H) =
      ((ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) .full bp ∗
        ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 bs.length)) ∗ H) := by
    simp only [sepConj_assoc]
  rw [ha]
  refine Entails.trans h (sepExists_mono fun raw => sepExists_mono fun B =>
    pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_)
  rw [pure_eq_emp ⟨hl, fun dst hd => by
    rw [pure_eq_emp ⟨hd, hle, hc63, hne, hbnd⟩, emp_sepConj]
    exact Entails.trans (hr dst hd) (by simp only [sepConj_assoc, H]; exact Entails.rfl)⟩,
    emp_sepConj]
  exact Entails.rfl

private theorem ireloc_vecMk (block : BitVec 64 → Nat → SepProp)
    (mks : List ProtoMessageKeyData) :
    IndepReloc (fun p => VecProtoMessageKeyOwn block p .full mks) 24 := by
  dsimp only [VecProtoMessageKeyOwn]; refine ireloc_exists fun cap => ireloc_exists fun bp => ?_
  intro src; dsimp only; refine pure_sepConj_elim_left fun ⟨_, h1, h2, h3, h4, h5, h6⟩ => ?_
  let H := if cap = 0 then emp
    else ProtoMessageKeySliceOwn block bp .full mks ∗
      (if Dfrac.full = Dfrac.full then
        ptsToUninit (bp + BitVec.ofNat 64 (104 * mks.length)) (104 * (cap - mks.length)) ∗
          block bp (104 * cap) else emp)
  have h := ireloc_frame_r H
    (ireloc_hdr24 (BitVec.ofNat 64 cap) bp (BitVec.ofNat 64 mks.length)) src
  dsimp only at h
  have ha : (ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) .full bp ∗
      ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 mks.length) ∗ H) =
      ((ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) .full bp ∗
        ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 mks.length)) ∗ H) := by
    simp only [sepConj_assoc]
  rw [ha]
  refine Entails.trans h (sepExists_mono fun raw => sepExists_mono fun B =>
    pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_)
  rw [pure_eq_emp ⟨hl, fun dst hd => by
    rw [pure_eq_emp ⟨hd, h1, h2, h3, h4, h5, h6⟩, emp_sepConj]
    exact Entails.trans (hr dst hd) (by simp only [sepConj_assoc, H]; exact Entails.rfl)⟩,
    emp_sepConj]
  exact Entails.rfl

private theorem ireloc_optChainKey (block : BitVec 64 → Nat → SepProp)
    (opt : Option ProtoChainKeyData) :
    IndepReloc (fun p => OptProtoChainKeyOwn block p .full opt) 32 := by
  cases opt with
  | none =>
    dsimp only [OptProtoChainKeyOwn]; refine ireloc_exists fun tail => ?_
    intro src; dsimp only; refine pure_sepConj_elim_left fun ⟨_, hlen⟩ => ?_
    have h := ireloc_pair (by simp) (ireloc_ptsTo (leBytes64 vecNoneNicheWord))
      (hlen ▸ ireloc_ptsTo tail : IndepReloc (fun q => ptsTo q .full tail) 24) src
    dsimp only at h
    refine Entails.trans h (sepExists_mono fun raw => sepExists_mono fun B =>
      pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_)
    rw [pure_eq_emp ⟨hl, fun dst hd => by rw [pure_eq_emp ⟨hd, hlen⟩, emp_sepConj]; exact hr dst hd⟩,
        emp_sepConj]
    exact Entails.rfl
  | some ck =>
    dsimp only [OptProtoChainKeyOwn]; refine ireloc_exists fun pad => ?_
    intro src; dsimp only; refine pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
    have h32 := ireloc_pair (by simp) (ireloc_vecU8 block ck.key)
      (ireloc_pair (by simp) (ireloc_ptsTo (leBytes32 ck.index))
        (hpad ▸ ireloc_ptsTo pad : IndepReloc (fun q => ptsTo q .full pad) 4)) src
    dsimp only at h32
    have heq : ∀ p, (RustVecU8Own block p .full ck.key ∗ ptsToU32 (p + 24#64) .full ck.index ∗
        ptsTo (p + 28#64) .full pad) =
        (RustVecU8Own block p .full ck.key ∗ ptsTo (p + 24#64) .full (leBytes32 ck.index) ∗
          ptsTo ((p + 24#64) + 4#64) .full pad) := by
      intro p; rw [show (p + 24#64) + 4#64 = p + 28#64 by bv_omega]; rfl
    rw [heq src]
    refine Entails.trans h32 (sepExists_mono fun raw => sepExists_mono fun B =>
      pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_)
    rw [pure_eq_emp ⟨hl, fun dst hd => by
      rw [pure_eq_emp ⟨hd, hpad⟩, emp_sepConj, heq dst]; exact hr dst hd⟩, emp_sepConj]
    exact Entails.rfl

theorem ireloc_protoChain (block : BitVec 64 → Nat → SepProp) (ch : ProtoChainData) :
    IndepReloc (fun p => ProtoChainOwn block p .full ch) 104 := by
  dsimp only [ProtoChainOwn]
  have h104 := ireloc_pure (ireloc_pair (by decide)
    (ireloc_pair (by decide)
      (ireloc_pair (by decide) (ireloc_vecU8 block ch.senderRatchetKey)
        (ireloc_vecU8 block ch.senderRatchetKeyPrivate))
      (ireloc_vecMk block ch.messageKeys))
    (ireloc_optChainKey block ch.chainKey))
  refine ireloc_congr (fun p => ?_) h104; simp only [Nat.reduceAdd, sepConj_assoc]

theorem ireloc_protoChainSlice (block : BitVec 64 → Nat → SepProp)
    (chs : List ProtoChainData) (hbnd : 104 * chs.length ≤ 2 ^ 64) :
    IndepReloc (fun p => ProtoChainSliceOwn block p .full chs) (104 * chs.length) := by
  induction chs with
  | nil =>
    intro src; dsimp only [ProtoChainSliceOwn, List.length_nil, Nat.mul_zero]
    refine Entails.trans ?_ (sepExists_intro _ [])
    refine Entails.trans ?_ (sepExists_intro _ emp)
    rw [pure_eq_emp ⟨rfl, fun _ _ => by rw [ptsTo_nil, emp_sepConj]; exact Entails.rfl⟩,
        emp_sepConj, ptsTo_nil, emp_sepConj]
    exact Entails.rfl
  | cons ch rest ih =>
    simp only [List.length_cons] at hbnd ⊢
    rw [show 104 * (rest.length + 1) = 104 + 104 * rest.length by omega]
    exact ireloc_pair (by omega) (ireloc_protoChain block ch) (ih (by omega))

end BugInjection.Proofs.Computational.SynRatchet.TryDecryptCommon
