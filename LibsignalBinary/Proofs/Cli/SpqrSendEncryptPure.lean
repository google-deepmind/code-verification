/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.CryptoGames.AEAD.CBCProof.CBCDec
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv

/-!
# Pure Model Bridges, Message Bounds, & Budgets (`Cli.SpqrSendEncryptPure`)

Proves the pure non-panic dichotomy and serialized-message length bound (`≤ 64` B) for
`spqr::send`, the `OutgoingTripleRatchet.encrypt` ↔ `otrEncryptPure` model agreement theorem
(`otrEncryptPure_eq_model`), the heap/stack budget definitions for `otrEncryptCoinsAtom`, and
AES/BitVec arithmetic lemmas for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp MachineRegs CalleeSavedPreserved ptsTo ptsToU64
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.AES256 (aes256Enc)
open CryptoGames.CBC (blockToBytesLE)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (Salt bytesToKey32)
open CryptoGames.Ratchet (chainHmac chainKeySeed)
open CryptoGames.LibsignalSession (
  Crypto ShaCompress Spqr ChainKey SignalProtocolError
  OutgoingTripleRatchet Mut aesCbcEncrypt
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (
  Error Send MessageKey Message V1State spqrPolyApi spqrDeps spqrHkdfWith spqrV1 spqrV1_eq
  encodeVarintLoop encode_varint MAX_VARINT_BYTES_LEN
  messageKeyToSalt? send sendAfterStates sendPanicsPureB sendPanicsB toSpqrModel MlKem
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (
  AesCbcEncResultOwn bytesToKey_eq_bytesToKey32 aesCbcEncrypt_length
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (
  otrEncryptPure CliSpqrSendBudgets
)

/-! ## 1. Pure `spqr::send` Non-Panic Dichotomy, Message Length Bound, & Model Bridge -/

theorem sendPanicsPureB_of_sendPanicsB {F : ShaCompress} {K : MlKem}
    {stateBs padded : List (BitVec 8)}
    (h : sendPanicsB (spqrDeps F K) (spqrHkdfWith F) stateBs padded = false) :
    sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) stateBs padded = false := by
  unfold sendPanicsB at h
  unfold sendPanicsPureB
  cases hs : (send (spqrDeps F K) (spqrHkdfWith F) stateBs padded).1 with
  | ok _ => rfl
  | error e =>
    cases e with
    | err _ => rfl
    | panic _ => rw [hs] at h; cases h

theorem length_encodeVarintLoop_le : ∀ (fuel : Nat) (a : BitVec 64),
    (encodeVarintLoop fuel a).length ≤ fuel
  | 0, _ => Nat.le_refl 0
  | fuel + 1, a => by
    unfold encodeVarintLoop
    dsimp only
    split
    · simp
    · simp only [List.length_cons]
      exact Nat.succ_le_succ (length_encodeVarintLoop_le fuel (a >>> 7))

theorem length_encode_varint_le (a : BitVec 64) (into : List (BitVec 8)) :
    (encode_varint a into).length ≤ into.length + 10 := by
  unfold encode_varint MAX_VARINT_BYTES_LEN
  rw [List.length_append]
  exact Nat.add_le_add_left (length_encodeVarintLoop_le 10 a) into.length

private theorem encode_chunk_len_le (c : spqrPolyApi.Chunk) (into : List (BitVec 8)) :
    (CryptoVerification.LibsignalSpqrV1.encode_chunk c into).length ≤ into.length + 42 := by
  unfold CryptoVerification.LibsignalSpqrV1.encode_chunk
  rw [List.length_append]
  have hc := length_encode_varint_le ((spqrPolyApi.chunkIndex c).zeroExtend 64) into
  have hd : (spqrPolyApi.chunkData c).toList.length = 32 := (spqrPolyApi.chunkData c).2
  omega

theorem length_spqr_msg_serialize_le (msg : Message spqrPolyApi) (index : BitVec 32) :
    (Message.serialize msg index).length ≤ 64 := by
  rcases msg with ⟨ep, payload⟩
  have h1 := length_encode_varint_le ep [1#8]
  have h2 := length_encode_varint_le (index.zeroExtend 64) (encode_varint ep [1#8])
  simp only [List.length_singleton] at h1
  unfold Message.serialize
  cases payload <;> dsimp only
  all_goals
    try (refine Nat.le_trans (encode_chunk_len_le _ _) ?_)
    rw [List.length_append, List.length_singleton]
    omega

private theorem sendAfterStates_ok_msg_len_le {F : ShaCompress} {K : MlKem}
    {statePb : CryptoVerification.LibsignalSpqrV1.PqRatchetStatePB V1State}
    {msg : Message spqrPolyApi} {key : Option CryptoVerification.LibsignalSpqrV1.EpochSecret}
    {st1 : CryptoVerification.LibsignalSpqrV1.States spqrPolyApi (CryptoVerification.LibsignalSpqrV1.spqrAuthApi F)}
    {s : Send}
    (hok : sendAfterStates (spqrDeps F K) (spqrHkdfWith F) statePb msg key st1 = .ok s) :
    s.msg.length ≤ 64 := by
  rcases s with ⟨_, sMsg, _⟩
  dsimp only
  unfold sendAfterStates at hok
  iterate 16 (all_goals
    try dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, spqrDeps] at *
    try split at hok
    try cases hok)
  all_goals exact length_spqr_msg_serialize_le msg _

theorem spqrSend_ok_msg_length_le {F : ShaCompress} {K : MlKem}
    {stateBs padded : List (BitVec 8)} {s : Send}
    (hok : (send (spqrDeps F K) (spqrHkdfWith F) stateBs padded).1 = .ok s) :
    s.msg.length ≤ 64 := by
  unfold send at hok
  cases hdec : CryptoVerification.LibsignalSpqrV1.decodeState (spqrDeps F K) stateBs with
  | error e => simp only [hdec] at hok; cases hok
  | ok statePb =>
    simp only [hdec] at hok
    cases hin : statePb.inner with
    | none =>
      simp only [hin] at hok; cases hok; simp
    | some pb =>
      simp only [hin] at hok
      cases hfpb : (spqrDeps F K).statesFromPb pb with
      | error e => simp only [hfpb] at hok; cases hok
      | ok st0 =>
        simp only [hfpb] at hok
        cases hst : (spqrDeps F K).statesSend st0 padded with
        | mk sendRes tape' =>
          simp only [hst] at hok
          cases sendRes with
          | error e => simp only at hok; cases hok
          | ok triple =>
            rcases triple with ⟨msg, key, st1⟩
            simp only at hok
            exact sendAfterStates_ok_msg_len_le hok

theorem messageKeyToSalt?_of_not_isNone {key : MessageKey}
    (h : (messageKeyToSalt? key).isNone = false) :
    ∃ salt : Salt, messageKeyToSalt? key = some salt ∧ key = salt.map List.Vector.toList := by
  cases key with
  | none => exact ⟨none, rfl, rfl⟩
  | some k =>
    unfold messageKeyToSalt? at h ⊢
    by_cases hk : k.length = 32
    · refine ⟨some ⟨k, hk⟩, ?_, rfl⟩
      simp [hk]
    · simp [hk] at h

theorem spqrSend_dichotomy {F : ShaCompress} {K : MlKem}
    {stateBs padded : List (BitVec 8)}
    (hnp : sendPanicsB (spqrDeps F K) (spqrHkdfWith F) stateBs padded = false) :
    (∃ err : Error,
      (send (spqrDeps F K) (spqrHkdfWith F) stateBs padded).1 = .error (.err err) ∧
      (spqrV1 F K).send stateBs padded = none) ∨
    (∃ (s : Send) (pqrKey : Salt),
      (send (spqrDeps F K) (spqrHkdfWith F) stateBs padded).1 = .ok s ∧
      messageKeyToSalt? s.key = some pqrKey ∧
      s.key = pqrKey.map List.Vector.toList ∧
      (spqrV1 F K).send stateBs padded = some (s.state, pqrKey, s.msg) ∧
      s.msg.length ≤ 64) := by
  unfold sendPanicsB at hnp
  cases hs : (send (spqrDeps F K) (spqrHkdfWith F) stateBs padded).1 with
  | error e =>
    cases e with
    | panic _ => rw [hs] at hnp; cases hnp
    | err err =>
      refine Or.inl ⟨err, rfl, ?_⟩
      rw [spqrV1_eq]; unfold toSpqrModel; dsimp only; rw [hs]
  | ok s =>
    rw [hs] at hnp
    obtain ⟨pqrKey, hsalt, hkey_eq⟩ := messageKeyToSalt?_of_not_isNone hnp
    refine Or.inr ⟨s, pqrKey, rfl, hsalt, hkey_eq, ?_, spqrSend_ok_msg_length_le hs⟩
    rw [spqrV1_eq]; unfold toSpqrModel; dsimp only; rw [hs]; dsimp only; rw [hsalt]

/-- Pure agreement between `otrEncryptPure` and `OutgoingTripleRatchet.encrypt` (`LibsignalSession.lean:569`). -/
theorem otrEncryptPure_eq_model {C : Crypto} {K : MlKem}
    {spqr : Spqr (List (BitVec 8)) (List (BitVec 8))}
    {otr : OutgoingTripleRatchet (List (BitVec 8))}
    {ptext : List (BitVec 8)} {serializedAddrs : Option (List (BitVec 8))}
    {paddedTape : List (BitVec 8)}
    (hE : C.E = aes256Enc := by rfl)
    (hsend : spqr.send = (spqrV1 C.F K).send := by rfl)
    (hpanics : spqr.sendPanics = (spqrV1 C.F K).sendPanics := by rfl)
    (hnp : sendPanicsB (spqrDeps C.F K) (spqrHkdfWith C.F) otr.pqrState paddedTape = false)
    (hidx : otr.senderChainKey.index ≠ BitVec.allOnes 32) :
    Mut.exec (OutgoingTripleRatchet.encrypt C protoSignalCodec spqr ptext serializedAddrs paddedTape) otr =
      match otrEncryptPure C.F K otr ptext serializedAddrs paddedTape with
      | .ok (sm, otr') => (.ok sm, otr')
      | .error err => (.error err, otr) := by
  have hnp_pure : spqr.sendPanics otr.pqrState paddedTape = false := by
    rw [hpanics, spqrV1_eq]
    exact sendPanicsPureB_of_sendPanicsB hnp
  unfold Mut.exec OutgoingTripleRatchet.encrypt otrEncryptPure SpqrSendExtDeps.otrEncryptPureWith
  rw [hsend, hE]
  dsimp only [StateM, Id.run, ExceptT.run, StateT.run, Bind.bind, ExceptT.bind, ExceptT.bindCont,
    StateT.bind, Pure.pure, ExceptT.pure, StateT.pure, MonadState.get, get, getThe,
    MonadStateOf.get, StateT.get, set, StateT.set, throw, throwThe, MonadExceptOf.throw,
    ExceptT.mk, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map, StateT.map,
    CryptoGames.LibsignalSession.liftE]
  rw [hnp_pure]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases hspqr : (spqrV1 C.F K).send otr.pqrState paddedTape with
  | none => rfl
  | some triple =>
    rcases triple with ⟨newPqrState, pqrKey, pqrMsg⟩
    have hck : otr.senderChainKey.nextChainKey C.F =
        .ok ⟨bytesToKey32 (chainHmac C.F otr.senderChainKey.key chainKeySeed),
             otr.senderChainKey.index + 1⟩ := by
      unfold ChainKey.nextChainKey; simp only [hidx, ↓reduceIte]
    dsimp only
    rw [hck]
    rfl

/-! ## 2. Heap/Stack Budgets & BitVec Arithmetic Helpers -/

/-- Maximum of `f k` over all serialized SPQR V1 message lengths `0 ≤ k ≤ 64`. -/
@[expose] def maxOverSpqrMsgLen (f : Nat → Nat) : Nat :=
  (List.range 65).foldr (fun k acc => Nat.max (f k) acc) 0

private theorem le_foldr_max {f : Nat → Nat} : ∀ (l : List Nat) {k : Nat},
    k ∈ l → f k ≤ l.foldr (fun x acc => Nat.max (f x) acc) 0
  | [], _, hmem => by cases hmem
  | _ :: xs, _, hmem => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hmem with rfl | hxs
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_foldr_max xs hxs) (Nat.le_max_right _ _)

theorem le_maxOverSpqrMsgLen (f : Nat → Nat) {k : Nat} (hk : k ≤ 64) :
    f k ≤ maxOverSpqrMsgLen f :=
  le_foldr_max (List.range 65) (List.mem_range.mpr (by omega))

/-- Physical-byte heap budget required by `<OutgoingTripleRatchet>::encrypt::<Coins>`. -/
@[expose] def otrEncryptPhysNeed (B : CliSpqrSendBudgets) (sendPhysNeed ptLen : Nat) : Nat :=
  let outLen := (ptLen / 16 + 1) * 16
  sendPhysNeed + Nat.max B.fmtInnerPhys
    (mallocPhysCost 32 + mallocPhysCost outLen + maxOverSpqrMsgLen (B.signalMsgNewPhys outLen))

/-- Heap-slot budget required by `<OutgoingTripleRatchet>::encrypt::<Coins>`. -/
@[expose] def otrEncryptSlotsNeed (B : CliSpqrSendBudgets) (sendSlotsNeed ptLen : Nat) : Nat :=
  let outLen := (ptLen / 16 + 1) * 16
  sendSlotsNeed + Nat.max B.fmtInnerSlots
    (mallocSlotsCost 32 + mallocSlotsCost outLen + maxOverSpqrMsgLen (B.signalMsgNewSlots outLen))

/-- Downward stack budget required by `<OutgoingTripleRatchet>::encrypt::<Coins>` (`640`-byte frame
plus maximum callee stack). -/
@[expose] def otrEncryptStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (B : CliSpqrSendBudgets) (m : MallocngIface onExit pl) (sendStackNeed : Nat) : Nat :=
  640 + Nat.max sendStackNeed
    (Nat.max B.fmtInnerStack
      (Nat.max B.ckMessageKeysStack
        (Nat.max B.mkgGenerateKeysStack
          (Nat.max (4336 + Nat.max 256 (Nat.max m.mallocStackNeed B.aesInitStack))
            (Nat.max B.signalMsgNewStack
              (Nat.max B.ckNextChainKeyStack m.freeStackNeed))))))

theorem otrEncrypt_outLen_bounds {ptLen : Nat} (hpt : ptLen < 2 ^ 30) :
    let outLen := (ptLen / 16 + 1) * 16
    0 < outLen ∧ outLen < 2 ^ 63 ∧ outLen ≤ MAX_MALLOC_REQ ∧
    ∀ {k : Nat}, k ≤ 64 → outLen + k + 256 ≤ MAX_MALLOC_REQ := by
  dsimp only [MAX_MALLOC_REQ]
  refine ⟨by omega, by omega, by omega, fun hk => by omega⟩

theorem cmn1_niche_eq_zero : (vecNoneNicheWord + 1#64 == 0#64) = true := rfl

theorem cmn1_ne_zero_of_lt_pow63 {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n + 1#64 == 0#64) = false := by
  have hn64 : n < 2 ^ 64 := by omega
  have hadd64 : n + 1 < 2 ^ 64 := by omega
  rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]
  intro heq
  have ht : (BitVec.ofNat 64 n + 1#64).toNat = 0 := by rw [heq]; rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64,
    show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hadd64] at ht
  omega

theorem ofNat64_eq_zero_iff {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 0#64) = true ↔ n = 0 := by
  simp only [beq_iff_eq]
  refine ⟨fun heq => ?_, fun h0 => h0 ▸ rfl⟩
  have ht : (BitVec.ofNat 64 n).toNat = 0 := by rw [heq]; rfl
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at ht

theorem aesCbcEncResultOwn_mk_eq (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (cipherKey : BitVec 256) (iv : BitVec 128) (pt : List (BitVec 8)) :
    AesCbcEncResultOwn block sretPtr (keyToBytes32 cipherKey) (blockToBytesLE iv) pt =
      let ctBytes := aesCbcEncrypt aes256Enc cipherKey iv pt
      let outLen := (pt.length / 16 + 1) * 16
      ∃ₛ outPtr : BitVec 64,
        ⌜outPtr ≠ 0#64⌝ ∗
        ptsToU64 sretPtr .full (BitVec.ofNat 64 outLen) ∗
        ptsToU64 (sretPtr + 8#64) .full outPtr ∗
        ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 outLen) ∗
        block outPtr outLen ∗
        ptsTo outPtr .full ctBytes := by
  unfold AesCbcEncResultOwn
  rw [bytesToKey_eq_bytesToKey32,
    LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv.bytesToKey32_keyToBytes32,
    CryptoGames.CBC.bytesToBlock_blockToBytesLE]

theorem keyToBytes32_len (k : BitVec 256) : (keyToBytes32 k).length = 32 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv.length_keyToBytes32 k

theorem blockToBytesLE_len (b : BitVec 128) : (blockToBytesLE b).length = 16 :=
  LibsignalBinary.Proofs.Crypto.Aes.CbcDefs.length_blockToBytesLE b

theorem ctext_length_eq_outLen (cipherKey : BitVec 256) (iv : BitVec 128) (pt : List (BitVec 8)) :
    (aesCbcEncrypt aes256Enc cipherKey iv pt).length = (pt.length / 16 + 1) * 16 :=
  aesCbcEncrypt_length aes256Enc cipherKey iv pt

/-! ## 3. AdvSIMD Callee-Saved Preservation (`d8..d15`) Across Existential `MachineRegs` Cuts -/

/-- Low 64-bit AdvSIMD callee-saved preservation (`d8..d15` of `v8..v15`). -/
@[expose] def SimdCalleeSavedPreserved (pre post : MachineRegs) : Prop :=
  post.simd.v8.truncate 64  = pre.simd.v8.truncate 64 ∧
  post.simd.v9.truncate 64  = pre.simd.v9.truncate 64 ∧
  post.simd.v10.truncate 64 = pre.simd.v10.truncate 64 ∧
  post.simd.v11.truncate 64 = pre.simd.v11.truncate 64 ∧
  post.simd.v12.truncate 64 = pre.simd.v12.truncate 64 ∧
  post.simd.v13.truncate 64 = pre.simd.v13.truncate 64 ∧
  post.simd.v14.truncate 64 = pre.simd.v14.truncate 64 ∧
  post.simd.v15.truncate 64 = pre.simd.v15.truncate 64

theorem simdCalleeSavedPreserved_refl (rb : MachineRegs) :
    SimdCalleeSavedPreserved rb rb :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem simdCalleeSavedPreserved_trans {a b c : MachineRegs}
    (h1 : SimdCalleeSavedPreserved a b) (h2 : SimdCalleeSavedPreserved b c) :
    SimdCalleeSavedPreserved a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
   h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2⟩

theorem simdCalleeSavedPreserved_step {a b pre post : MachineRegs}
    (h1 : SimdCalleeSavedPreserved a b)
    (hcs : CalleeSavedPreserved pre post)
    (hv8  : pre.simd.v8  = b.simd.v8  := by rfl)
    (hv9  : pre.simd.v9  = b.simd.v9  := by rfl)
    (hv10 : pre.simd.v10 = b.simd.v10 := by rfl)
    (hv11 : pre.simd.v11 = b.simd.v11 := by rfl)
    (hv12 : pre.simd.v12 = b.simd.v12 := by rfl)
    (hv13 : pre.simd.v13 = b.simd.v13 := by rfl)
    (hv14 : pre.simd.v14 = b.simd.v14 := by rfl)
    (hv15 : pre.simd.v15 = b.simd.v15 := by rfl) :
    SimdCalleeSavedPreserved a post := by
  rcases h1 with ⟨d8, d9, d10, d11, d12, d13, d14, d15⟩
  exact ⟨hcs.d8_eq.trans (by rw [hv8]; exact d8),
    hcs.d9_eq.trans (by rw [hv9]; exact d9),
    hcs.d10_eq.trans (by rw [hv10]; exact d10),
    hcs.d11_eq.trans (by rw [hv11]; exact d11),
    hcs.d12_eq.trans (by rw [hv12]; exact d12),
    hcs.d13_eq.trans (by rw [hv13]; exact d13),
    hcs.d14_eq.trans (by rw [hv14]; exact d14),
    hcs.d15_eq.trans (by rw [hv15]; exact d15)⟩

theorem simdCalleeSavedPreserved_finish {a b : MachineRegs} (post : MachineRegs)
    (h1 : SimdCalleeSavedPreserved a b)
    (hv8  : post.simd.v8  = b.simd.v8  := by rfl)
    (hv9  : post.simd.v9  = b.simd.v9  := by rfl)
    (hv10 : post.simd.v10 = b.simd.v10 := by rfl)
    (hv11 : post.simd.v11 = b.simd.v11 := by rfl)
    (hv12 : post.simd.v12 = b.simd.v12 := by rfl)
    (hv13 : post.simd.v13 = b.simd.v13 := by rfl)
    (hv14 : post.simd.v14 = b.simd.v14 := by rfl)
    (hv15 : post.simd.v15 = b.simd.v15 := by rfl) :
    SimdCalleeSavedPreserved a post := by
  rcases h1 with ⟨d8, d9, d10, d11, d12, d13, d14, d15⟩
  exact ⟨by rw [hv8]; exact d8, by rw [hv9]; exact d9, by rw [hv10]; exact d10,
    by rw [hv11]; exact d11, by rw [hv12]; exact d12, by rw [hv13]; exact d13,
    by rw [hv14]; exact d14, by rw [hv15]; exact d15⟩

theorem calleeSavedPreserved_of_simd_only {rb0 rb2 : MachineRegs}
    (h : SimdCalleeSavedPreserved rb0 rb2) :
    CalleeSavedPreserved rb0
      { rb2 with
        x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
        x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
        x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

end LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure
