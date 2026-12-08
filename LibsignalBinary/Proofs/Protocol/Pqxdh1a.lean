/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionBuild1 -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.DH.X25519
public import LibsignalBinary.Specifications.SignalSession.PqDir -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4RefBridge
import LibsignalBinary.Proofs.SpecLemmas.LibsignalE2E.PqxdhModelLink

/-!
# PQXDH Layouts, Pure Evaluators, & HKDF-96 Soundness (`LibsignalBinary.Proofs.Protocol.Pqxdh1a`)

Defines the `aarch64` memory layouts (`OptKeyPairAt`, `HandshakeKeysAt`, `RecipientParamsOwn`,
`SessionStructureResultOwn`, all `rfl`-identical to `Cli.ExtDepsTypes` and
`Cli.ExtDepsProtocolLayout`), pure evaluators (`pqxdhDeriveKeys`, `pqxdhBobPreDecapsOk`,
`pqxdhAcceptEval`, `pqxdhBobEval`), and pure HKDF-SHA256 soundness bridges to
`SignalPqxdh.hkdfDerive96Ref` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.Pqxdh1a

open AtomSep (SepProp Dfrac ptsTo ptsToU8 ptsToU64)
open CryptoGames.HMAC (ShaState toBEBytes sha256Pad chunks64 sha256With hmacWith)
open CryptoGames.HKDF (hkdf hkdfExtract hkdfBlocks hkdfExpand bytesToKey32)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey SignalProtocolError
)
open CryptoVerification.E2E (
  UnreachedPqxdhPrimitives PEParams ofU8 beWord sha256StateOf sha256StateBytes modelPrims
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord PublicKeyAt IdentityKeyAt KeyPairAt IdentityKeyPairAt
  KemKeyPairOwn ChainKeyAt ProtoChainData ProtoSessionData SessionStructureOwn
  SignalProtocolErrorOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (publicKeyIsCanonicalPure)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (protoSessionNew)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (hmacWith_length)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4RefBridge (
  ofU8_toU8 ofU8_length
)
open LibsignalBinary.Generated.Protocol (lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom)

/-! ## 1. Mangled Symbols & `rfl`-Identical Memory Layouts -/

@[expose] def handshakeKeysDeriveSym : String :=
  "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB4_13HandshakeKeys6derive"

@[expose] def pqxdhAcceptSym : String :=
  "_RNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6accept"

@[expose] def initializeBobSessionSym : String :=
  "_RNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_session"

@[expose] def publicKeyIsCanonicalSym : String :=
  "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey12is_canonical"

@[expose] def sessionStateWithSenderChainSym : String :=
  "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState17with_sender_chain"

/-- `65`-byte `Option<curve::KeyPair>` (`rfl`-identical to `Cli.ExtDepsTypes.OptKeyPairAt`). -/
@[expose] def OptKeyPairAt (ptr : BitVec 64) (dq : Dfrac) (opt : Option KeyPair) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail64 : List (BitVec 8),
      ⌜ptr.toNat + 65 ≤ 2 ^ 64 ∧ tail64.length = 64⌝ ∗
      ptsToU8 ptr dq 0#8 ∗
      ptsTo (ptr + 1#64) dq tail64
  | some kp =>
    ⌜ptr.toNat + 65 ≤ 2 ^ 64⌝ ∗
    ptsToU8 ptr dq 1#8 ∗
    KeyPairAt (ptr + 1#64) dq kp

/-- `100 = 0x64`-byte `pqxdh::HandshakeKeys` (`rfl`-identical to
`Cli.ExtDepsTypes.HandshakeKeysAt`: `root_key @ +0x00`, `pqr_key @ +0x20`,
`chain_key @ +0x40..+0x64`). -/
@[expose] def HandshakeKeysAt (ptr : BitVec 64) (dq : Dfrac)
    (rootKey : List (BitVec 8)) (chainKey : ChainKey) (pqrKey : List (BitVec 8)) : SepProp :=
  ⌜ptr.toNat + 100 ≤ 2 ^ 64 ∧ rootKey.length = 32 ∧ pqrKey.length = 32⌝ ∗
  ptsTo ptr dq rootKey ∗
  ptsTo (ptr + 0x20#64) dq pqrKey ∗
  ChainKeyAt (ptr + 0x40#64) dq chainKey

/-- `304 = 0x130`-byte `pqxdh::RecipientParameters<'a>` (`rfl`-identical to
`Cli.ExtDepsTypes.RecipientParamsOwn`). -/
@[expose] def RecipientParamsOwn (block : BitVec 64 → Nat → SepProp)
    (ptr ctBoxPtr : BitVec 64) (dq : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) : SepProp :=
  ∃ₛ pad6 : List (BitVec 8),
    ⌜ptr.toNat + 304 ≤ 2 ^ 64 ∧ pad6.length = 6⌝ ∗
    IdentityKeyPairAt ptr dq ourIk ourIdSk ∗
    KeyPairAt (ptr + 0x40#64) dq ourSpkKp ∗
    IdentityKeyAt (ptr + 0x80#64) dq theirIk ∗
    PublicKeyAt (ptr + 0xa0#64) dq theirEk ∗
    KemKeyPairOwn block (ptr + 0xc0#64) dq kpkPub kpkSec ∗
    ptsToU64 (ptr + 0xe0#64) dq ctBoxPtr ∗
    OptKeyPairAt (ptr + 0xe8#64) dq ourOpkKp ∗
    ptsToU8 (ptr + 0x129#64) dq (if selfSess then 1#8 else 0#8) ∗
    ptsTo (ptr + 0x12a#64) dq pad6

/-- `344 = 0x158`-byte `Result<SessionStructure, SignalProtocolError>` (`rfl`-identical to
`Cli.ExtDepsProtocolLayout.SessionStructureResultOwn`). -/
@[expose] def SessionStructureResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (dq : Dfrac)
    (res : Except SignalProtocolError ProtoSessionData) : SepProp :=
  match res with
  | .ok sd => SessionStructureOwn block sretPtr dq sd
  | .error err =>
    ∃ₛ tail288 : List (BitVec 8),
      ⌜sretPtr.toNat + 344 ≤ 2 ^ 64 ∧ tail288.length = 288⌝ ∗
      ptsToU64 sretPtr dq vecNoneNicheWord ∗
      SignalProtocolErrorOwn block (sretPtr + 8#64) dq err ∗
      ptsTo (sretPtr + 0x38#64) dq tail288

/-! ## 2. Pure Evaluators (`pqxdhDeriveKeys`, `pqxdhBobPreDecapsOk`, `pqxdhAcceptEval`, `pqxdhBobEval`) -/

/-- The 46-byte ASCII HKDF `info` label `"WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024"`. -/
@[expose] def pqxdhInfoBytes : List (BitVec 8) :=
  "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024".toList.map fun c => BitVec.ofNat 8 c.toNat

theorem pqxdhInfoBytes_length : pqxdhInfoBytes.length = 46 := by decide

theorem pqxdhInfoBytes_eq_rodata :
    pqxdhInfoBytes = lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.bytes := by decide

private theorem byteArray_toList_loop_eq (data : Array UInt8) :
    ∀ (i : Nat) (acc : List UInt8), i ≤ data.size →
      ByteArray.toList.loop ⟨data⟩ i acc = acc.reverse ++ data.toList.drop i := by
  intro i
  induction hrem : data.size - i generalizing i with
  | zero =>
    intro acc hi
    have heq : i = data.size := by omega
    subst heq
    rw [ByteArray.toList.loop.eq_1]
    have hns : ¬ (data.size < (⟨data⟩ : ByteArray).size) := by
      change ¬ (data.size < data.size); omega
    simp only [hns, ↓reduceIte]
    rw [List.drop_of_length_le (by simp), List.append_nil]
  | succ _ ih =>
    intro acc hi
    have hlt : i < data.size := by omega
    have hlts : i < (⟨data⟩ : ByteArray).size := hlt
    rw [ByteArray.toList.loop.eq_1]
    simp only [hlts, ↓reduceIte]
    rw [ih (i + 1) (by omega) ((⟨data⟩ : ByteArray).get! i :: acc) (by omega)]
    have hget : (⟨data⟩ : ByteArray).get! i = data.toList[i]'(by simpa using hlt) := by
      change data[i]! = data.toList[i]'(by simpa using hlt)
      simp [getElem!_pos data i hlt]
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, hget,
        ← List.drop_eq_getElem_cons (by simpa using hlt)]

private theorem byteArray_toList_eq_data_toList (bs : ByteArray) :
    bs.toList = bs.data.toList := by
  rcases bs with ⟨data⟩
  rw [ByteArray.toList.eq_1, byteArray_toList_loop_eq data 0 [] (Nat.zero_le _)]
  simp

private theorem toUTF8_eq_flatMap (s : String) :
    s.toUTF8.toList = s.toList.flatMap String.utf8EncodeChar := by
  conv_lhs => rw [← String.ofList_toList (s := s)]
  rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList, List.utf8Encode]
  have h1 : (s.toList.flatMap String.utf8EncodeChar).toByteArray =
      ⟨(s.toList.flatMap String.utf8EncodeChar).toArray⟩ := by
    ext1; exact List.data_toByteArray
  rw [byteArray_toList_eq_data_toList, h1]

theorem pqxdhInfoBytes_eq_ofU8 :
    pqxdhInfoBytes = ofU8 SignalPqxdh.INFO_PQXDH := by
  unfold SignalPqxdh.INFO_PQXDH pqxdhInfoBytes ofU8
  rw [toUTF8_eq_flatMap]
  rfl

/-- Concrete HKDF-SHA256 `HandshakeKeys::derive` (`96` B output split into `(rk, ⟨ck, 0⟩, pqrKey)`). -/
@[expose] def pqxdhDeriveKeys (F : ShaCompress) (secretsBs : List (BitVec 8)) :
    List (BitVec 8) × ChainKey × List (BitVec 8) :=
  let okm := hkdf F none secretsBs pqxdhInfoBytes 96
  (okm.take 32, ⟨bytesToKey32 ((okm.drop 32).take 32), 0#32⟩, (okm.drop 64).take 32)

/-- Pre-decapsulation guard of `<Pqxdh as Handshake>::accept`: `true` iff execution validates
`theirEk` canonicality, all 3 (or 4) X25519 DH legs non-zero, and the `1569`-byte `0x08`-tagged
Kyber1024 ciphertext header, reaching `kyber1024::decapsulate`. -/
@[expose] def pqxdhBobPreDecapsOk
    (_ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) : Bool :=
  publicKeyIsCanonicalPure theirEk &&
  ((x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList !=
    List.replicate 32 0#8) &&
  ((x25519Ref ourIdSk.bytes theirEk.bytes).toList !=
    List.replicate 32 0#8) &&
  ((x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList !=
    List.replicate 32 0#8) &&
  (match ourOpkKp with
   | none => true
   | some opkKp =>
     (x25519Ref opkKp.privateKey.bytes theirEk.bytes).toList != List.replicate 32 0#8) &&
  (ctBs.head? == some 8#8) &&
  (ctBs.length == 1569)

/-- Pure result of `<Pqxdh as Handshake>::accept`. -/
@[expose] def pqxdhAcceptEval (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkSec ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) :
    Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)) :=
  if !publicKeyIsCanonicalPure theirEk then
    .error (.invalidMessage .preKey .decryptionFailed)
  else
    let dh1 := (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList
    if dh1 == List.replicate 32 0#8 then .error .invalidKeyAgreement
    else
      let dh2 := (x25519Ref ourIdSk.bytes theirEk.bytes).toList
      if dh2 == List.replicate 32 0#8 then .error .invalidKeyAgreement
      else
        let dh3 := (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList
        if dh3 == List.replicate 32 0#8 then .error .invalidKeyAgreement
        else
          let dh4Res : Except SignalProtocolError (List (BitVec 8)) :=
            match ourOpkKp with
            | none => .ok []
            | some opkKp =>
              let dh4 := (x25519Ref opkKp.privateKey.bytes theirEk.bytes).toList
              if dh4 == List.replicate 32 0#8 then .error .invalidKeyAgreement
              else .ok dh4
          match dh4Res with
          | .error err => .error err
          | .ok dh4Part =>
            match ctBs with
            | [] => .error .noKeyTypeIdentifier
            | b0 :: ctRest =>
              if b0 != 8#8 then .error (.badKeyType b0)
              else if ctBs.length != 1569 then .error (.badKeyLength ctBs.length)
              else
                let ss := kyberDecaps kpkSec ctRest
                let secrets := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4Part ++ ss
                .ok (pqxdhDeriveKeys F secrets)

/-- Pure result of `ratchet::initialize_bob_session`. -/
@[expose] def pqxdhBobEval (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8))
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (_kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) (ourRatchetKp : KeyPair) :
    Except SignalProtocolError ProtoSessionData :=
  match pqxdhAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp with
  | .error err => .error err
  | .ok (rk, ck, pqrKey) =>
    let sd0 := protoSessionNew 4#8 ourIk theirIk rk theirEk (spqrInitB2A selfSess pqrKey)
    let newSc : ProtoChainData :=
      { senderRatchetKey := ourRatchetKp.publicKey.serialize
        senderRatchetKeyPrivate := ourRatchetKp.privateKey.bytes.toList
        messageKeys := []
        chainKey := some (.ofChainKey ck) }
    .ok { sd0 with senderChain := some newSc }

/-! ## 3. HKDF-96 Output Equations & Soundness Bridge to `SignalPqxdh.hkdfDerive96Ref` -/

theorem hkdfExpand_96_eq (F : ShaCompress) (prk info : List (BitVec 8)) :
    hkdfExpand F prk info 96 =
      hmacWith F prk (info ++ [1#8]) ++
      hmacWith F prk (hmacWith F prk (info ++ [1#8]) ++ info ++ [2#8]) ++
      hmacWith F prk (hmacWith F prk (hmacWith F prk (info ++ [1#8]) ++ info ++ [2#8]) ++
        info ++ [3#8]) := by
  let t1 := hmacWith F prk (info ++ [1#8])
  let t2 := hmacWith F prk (t1 ++ info ++ [2#8])
  let t3 := hmacWith F prk (t2 ++ info ++ [3#8])
  have ht1 : t1.length = 32 := hmacWith_length F _ _
  have ht2 : t2.length = 32 := hmacWith_length F _ _
  have ht3 : t3.length = 32 := hmacWith_length F _ _
  have hb3 : hkdfBlocks F prk info 3 = [t1, t2, t3] := by
    simp [hkdfBlocks, t1, t2, t3, List.append_assoc]
  unfold hkdfExpand
  rw [show (96 + 31) / 32 = 3 by decide, hb3]
  simp only [List.flatten, List.append_eq, List.append_nil]
  have hlen : (t1 ++ (t2 ++ t3)).length = 96 := by
    simp [List.length_append, ht1, ht2, ht3]
  rw [List.take_of_length_le (Nat.le_of_eq hlen), List.append_assoc]

theorem hkdfExpand_96_length (F : ShaCompress) (prk info : List (BitVec 8)) :
    (hkdfExpand F prk info 96).length = 96 := by
  rw [hkdfExpand_96_eq]
  simp only [List.length_append, hmacWith_length]

theorem pqxdhDeriveKeys_lengths (F : ShaCompress) (secretsBs : List (BitVec 8)) :
    (pqxdhDeriveKeys F secretsBs).1.length = 32 ∧
    (pqxdhDeriveKeys F secretsBs).2.1.index = 0#32 ∧
    (pqxdhDeriveKeys F secretsBs).2.2.length = 32 := by
  unfold pqxdhDeriveKeys hkdf
  have h96 := hkdfExpand_96_length F (hkdfExtract F none secretsBs) pqxdhInfoBytes
  refine ⟨?_, rfl, ?_⟩ <;> simp [h96]

theorem ofU8_append (a b : List UInt8) : ofU8 (a ++ b) = ofU8 a ++ ofU8 b :=
  List.map_append

theorem ofU8_replicate (n : Nat) (b : UInt8) :
    ofU8 (List.replicate n b) = List.replicate n b.toBitVec :=
  List.map_replicate

private theorem fitBytesRef_of_len_eq {n : Nat} {bs : List UInt8} (h : bs.length = n) :
    SignalPqxdh.fitBytesRef n bs = bs := by
  subst h; simp [SignalPqxdh.fitBytesRef]

private theorem beWord32_toBEBytes4 (w : BitVec 32) :
    beWord 32 (toBEBytes 4 w) 0 = w := by
  ext i hi
  change (((((0#32 <<< 8 ||| (w.extractLsb' 24 8).zeroExtend 32) <<< 8 |||
    (w.extractLsb' 16 8).zeroExtend 32) <<< 8 |||
    (w.extractLsb' 8 8).zeroExtend 32) <<< 8 |||
    (w.extractLsb' 0 8).zeroExtend 32))[i] = w[i]
  by_cases h8 : i < 8
  · simp [h8, hi, BitVec.getLsbD_eq_getElem]
  · by_cases h16 : i < 16
    · simp [h8, show 8 ≤ i by omega, show i - 8 < 8 by omega,
        show 8 + (i - 8) = i by omega, hi, BitVec.getLsbD_eq_getElem]
    · by_cases h24 : i < 24
      · simp [h8, show 8 ≤ i by omega, show ¬ (i - 8 < 8) by omega,
          show 8 ≤ i - 8 by omega, show i - 8 - 8 < 8 by omega,
          show 16 + (i - 8 - 8) = i by omega, hi, BitVec.getLsbD_eq_getElem]
      · simp [h8, show 8 ≤ i by omega, show ¬ (i - 8 < 8) by omega,
          show 8 ≤ i - 8 by omega, show ¬ (i - 8 - 8 < 8) by omega,
          show 8 ≤ i - 8 - 8 by omega, show i - 8 - 8 - 8 < 8 by omega,
          show 24 + (i - 8 - 8 - 8) = i by omega, hi, BitVec.getLsbD_eq_getElem]

private theorem sha256StateBytes_len : ∀ h : ShaState, (sha256StateBytes h).length = 32
  | ⟨[_, _, _, _, _, _, _, _], _⟩ => rfl

private theorem sha256StateOf_sha256StateBytes : ∀ h : ShaState,
    sha256StateOf (sha256StateBytes h) = h
  | ⟨[w0, w1, w2, w3, w4, w5, w6, w7], _⟩ => by
    apply Subtype.ext; unfold sha256StateOf sha256StateBytes; rw [ofU8_toU8]
    change [beWord 32 (toBEBytes 4 w0) 0, beWord 32 (toBEBytes 4 w1) 0,
      beWord 32 (toBEBytes 4 w2) 0, beWord 32 (toBEBytes 4 w3) 0,
      beWord 32 (toBEBytes 4 w4) 0, beWord 32 (toBEBytes 4 w5) 0,
      beWord 32 (toBEBytes 4 w6) 0, beWord 32 (toBEBytes 4 w7) 0] =
      [w0, w1, w2, w3, w4, w5, w6, w7]
    repeat rw [beWord32_toBEBytes4]

private theorem foldl_sha256Step_eq {P : SignalPqxdh.Primitives} {F : ShaCompress}
    (hsha : ∀ st blk, P.sha256Compress st blk = sha256StateBytes (F (sha256StateOf st) (ofU8 blk)))
    (blks : List (List UInt8)) (h : ShaState) :
    blks.foldl (SignalPqxdh.sha256Step P) (sha256StateBytes h) =
      sha256StateBytes ((blks.map ofU8).foldl F h) := by
  induction blks generalizing h with
  | nil => rfl
  | cons b bs ih =>
    have hstep : SignalPqxdh.sha256Step P (sha256StateBytes h) b =
        sha256StateBytes (F h (ofU8 b)) := by
      unfold SignalPqxdh.sha256Step
      rw [fitBytesRef_of_len_eq (sha256StateBytes_len h), hsha,
        sha256StateOf_sha256StateBytes, fitBytesRef_of_len_eq (sha256StateBytes_len _)]
    simp only [List.foldl_cons, List.map_cons, hstep, ih]

private theorem setWidth8_ushift_ff (w k : BitVec 64) (s : Nat)
    (hk : k.toNat = s) (hs : s + 8 ≤ 64) :
    (w >>> k &&& 0xFF#64).setWidth 8 = w.extractLsb' s 8 := by
  ext i hi
  have hff : (255#8)[i] = true := by revert i hi; decide
  simp [hk, show s + i < 64 by omega, hff]

private theorem ofU8_encodeBitLen64BE (n : Nat) :
    ofU8 (SignalPqxdh.encodeBitLen64BE n) = toBEBytes 8 (BitVec.ofNat 64 (8 * n)) := by
  unfold SignalPqxdh.encodeBitLen64BE
  rcases h : (n.toUInt64 * 8) with ⟨w⟩
  simp only [ofU8, List.map, UInt64.toUInt8]
  change [(w >>> 56#64 &&& 0xFF#64).setWidth 8, (w >>> 48#64 &&& 0xFF#64).setWidth 8,
    (w >>> 40#64 &&& 0xFF#64).setWidth 8, (w >>> 32#64 &&& 0xFF#64).setWidth 8,
    (w >>> 24#64 &&& 0xFF#64).setWidth 8, (w >>> 16#64 &&& 0xFF#64).setWidth 8,
    (w >>> 8#64 &&& 0xFF#64).setWidth 8, (w &&& 0xFF#64).setWidth 8] =
    toBEBytes 8 (BitVec.ofNat 64 (8 * n))
  have hw : w = BitVec.ofNat 64 (8 * n) := by
    have hu := (congrArg UInt64.toBitVec h).symm
    rw [UInt64.toBitVec_mul] at hu
    change w = BitVec.ofNat 64 n * BitVec.ofNat 64 8 at hu
    rw [← BitVec.ofNat_mul, Nat.mul_comm] at hu
    exact hu
  subst hw
  change _ = [_, _, _, _, _, _, _, _]
  rw [setWidth8_ushift_ff _ 56#64 56 rfl (by decide),
      setWidth8_ushift_ff _ 48#64 48 rfl (by decide),
      setWidth8_ushift_ff _ 40#64 40 rfl (by decide),
      setWidth8_ushift_ff _ 32#64 32 rfl (by decide),
      setWidth8_ushift_ff _ 24#64 24 rfl (by decide),
      setWidth8_ushift_ff _ 16#64 16 rfl (by decide),
      setWidth8_ushift_ff _ 8#64 8 rfl (by decide),
      show (BitVec.ofNat 64 (8 * n) &&& 0xFF#64).setWidth 8 =
        (BitVec.ofNat 64 (8 * n) >>> 0#64 &&& 0xFF#64).setWidth 8 by simp,
      setWidth8_ushift_ff _ 0#64 0 rfl (by decide)]
  rfl

private theorem ofU8_sha256Ref {P : SignalPqxdh.Primitives} {F : ShaCompress}
    (hsha : ∀ st blk, P.sha256Compress st blk = sha256StateBytes (F (sha256StateOf st) (ofU8 blk)))
    (msg : List UInt8) :
    ofU8 (SignalPqxdh.sha256Ref P msg) = sha256With F (ofU8 msg) := by
  have hzpad : ∀ n : Nat,
      (if (n + 9) % 64 == 0 then 0 else 64 - (n + 9) % 64) = (119 - n % 64) % 64 := by
    intro n; by_cases h0 : (n + 9) % 64 = 0 <;> simp [h0] <;> omega
  have hpad : ofU8 (SignalPqxdh.sha256Pad msg) = sha256Pad (ofU8 msg) := by
    unfold SignalPqxdh.sha256Pad sha256Pad; dsimp only
    rw [hzpad, ofU8_append, ofU8_append, ofU8_append, ofU8_replicate,
      ofU8_encodeBitLen64BE, ofU8_length]; rfl
  have hchunks : ∀ bs : List UInt8,
      (SignalPqxdh.chunkBlocks 64 bs).map ofU8 = chunks64 (ofU8 bs) := by
    intro bs; unfold SignalPqxdh.chunkBlocks chunks64
    apply List.ext_getElem (by simp [ofU8_length])
    intro i _ _
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
      List.map_drop, List.map_take, ofU8, Nat.mul_comm]
  unfold SignalPqxdh.sha256Ref sha256With; dsimp only
  have hinit : SignalPqxdh.sha256InitState = sha256StateBytes CryptoGames.HMAC.sha256IV := rfl
  have hob : ∀ h : ShaState, ofU8 (sha256StateBytes h) = h.toList.flatMap (toBEBytes 4) :=
    fun _ => ofU8_toU8 _
  rw [hinit, foldl_sha256Step_eq hsha, fitBytesRef_of_len_eq (sha256StateBytes_len _),
    hob, hchunks, hpad]

private theorem ofU8_xorBytes_rep (xs : List UInt8) (b : UInt8) :
    ofU8 (SignalPqxdh.xorBytes xs (List.replicate xs.length b)) =
      (ofU8 xs).map (· ^^^ b.toBitVec) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨x⟩; rcases b with ⟨b⟩
    change (x ^^^ b) :: ofU8 (SignalPqxdh.xorBytes xs (List.replicate xs.length ⟨b⟩)) =
      (x ^^^ b) :: (ofU8 xs).map (· ^^^ b)
    rw [ih]

theorem ofU8_hmacSha256Ref {P : SignalPqxdh.Primitives} {F : ShaCompress}
    (hsha : ∀ st blk, P.sha256Compress st blk = sha256StateBytes (F (sha256StateOf st) (ofU8 blk)))
    (key msg : List UInt8) :
    ofU8 (SignalPqxdh.hmacSha256Ref P key msg) = hmacWith F (ofU8 key) (ofU8 msg) := by
  unfold SignalPqxdh.hmacSha256Ref hmacWith; dsimp only
  let k1 := if key.length > 64 then SignalPqxdh.sha256Ref P key else key
  have hle : k1.length ≤ 64 := by
    dsimp only [k1]; split
    · simp [SignalPqxdh.sha256Ref, SignalPqxdh.fitBytesRef_length]
    · omega
  have hkpad : (SignalPqxdh.fitBytesRef 64 k1).length = 64 :=
    SignalPqxdh.fitBytesRef_length 64 k1
  have hfit : ofU8 (SignalPqxdh.fitBytesRef 64 k1) =
      ofU8 k1 ++ List.replicate (64 - (ofU8 k1).length) 0#8 := by
    unfold SignalPqxdh.fitBytesRef
    rw [List.take_of_length_le hle, ofU8_append, ofU8_replicate, ofU8_length]; rfl
  rw [ofU8_sha256Ref hsha, ofU8_append, ofU8_sha256Ref hsha, ofU8_append,
      show List.replicate 64 (0x5c : UInt8) =
        List.replicate (SignalPqxdh.fitBytesRef 64 k1).length 0x5c by rw [hkpad],
      ofU8_xorBytes_rep,
      show List.replicate 64 (0x36 : UInt8) =
        List.replicate (SignalPqxdh.fitBytesRef 64 k1).length 0x36 by rw [hkpad],
      ofU8_xorBytes_rep, hfit]
  dsimp only [k1]
  split <;> rename_i hk
  · have hk' : 64 < (ofU8 key).length := by rwa [ofU8_length]
    simp only [hk', ↓reduceIte, ofU8_sha256Ref hsha]; rfl
  · have hk' : ¬ (64 < (ofU8 key).length) := by rwa [ofU8_length]
    simp only [hk', ↓reduceIte]; rfl

/-- Soundness of `pqxdhDeriveKeys` against `(modelPrims X W).hkdfDerive96`. -/
theorem pqxdhDeriveKeys_eq_modelPrims (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (secrets : List UInt8) :
    let dk := (modelPrims X W).hkdfDerive96 secrets
    pqxdhDeriveKeys W.C.F (ofU8 secrets) =
      (ofU8 dk.rootKey, ⟨bytesToKey32 (ofU8 dk.chainKey), 0#32⟩, ofU8 dk.pqrKey) := by
  let MP := modelPrims X W
  have hsha : ∀ st blk, MP.sha256Compress st blk =
      sha256StateBytes (W.C.F (sha256StateOf st) (ofU8 blk)) := fun _ _ => rfl
  have hhkdf : MP.hkdfDerive96 secrets = SignalPqxdh.hkdfDerive96Ref MP secrets := rfl
  change pqxdhDeriveKeys W.C.F (ofU8 secrets) =
    (ofU8 (MP.hkdfDerive96 secrets).rootKey,
     ⟨bytesToKey32 (ofU8 (MP.hkdfDerive96 secrets).chainKey), 0#32⟩,
     ofU8 (MP.hkdfDerive96 secrets).pqrKey)
  rw [hhkdf]
  unfold pqxdhDeriveKeys hkdf hkdfExtract SignalPqxdh.hkdfDerive96Ref
    SignalPqxdh.hkdfExpand96Ref SignalPqxdh.hkdfExtractRef
  simp only [Option.map_none, Option.getD_none, show (0 : BitVec 8) = 0#8 from rfl]
  rw [hkdfExpand_96_eq]
  set rawPrk := SignalPqxdh.hmacSha256Ref MP (List.replicate 32 0) secrets
  set prk := hmacWith W.C.F (List.replicate 32 0#8) (ofU8 secrets)
  have hprk : ofU8 rawPrk = prk := by
    dsimp only [rawPrk, prk]; rw [ofU8_hmacSha256Ref hsha, ofU8_replicate]; rfl
  have ht1 : ofU8 (SignalPqxdh.hmacSha256Ref MP rawPrk (SignalPqxdh.INFO_PQXDH ++ [0x01])) =
      hmacWith W.C.F prk (pqxdhInfoBytes ++ [1#8]) := by
    rw [ofU8_hmacSha256Ref hsha, hprk, ofU8_append, pqxdhInfoBytes_eq_ofU8]; rfl
  have ht2 : ofU8 (SignalPqxdh.hmacSha256Ref MP rawPrk
      (SignalPqxdh.hmacSha256Ref MP rawPrk (SignalPqxdh.INFO_PQXDH ++ [0x01]) ++
        SignalPqxdh.INFO_PQXDH ++ [0x02])) =
      hmacWith W.C.F prk (hmacWith W.C.F prk (pqxdhInfoBytes ++ [1#8]) ++
        pqxdhInfoBytes ++ [2#8]) := by
    rw [ofU8_hmacSha256Ref hsha, hprk, ofU8_append, ofU8_append, ht1, pqxdhInfoBytes_eq_ofU8]
    rfl
  have ht3 : ofU8 (SignalPqxdh.hmacSha256Ref MP rawPrk
      (SignalPqxdh.hmacSha256Ref MP rawPrk
        (SignalPqxdh.hmacSha256Ref MP rawPrk (SignalPqxdh.INFO_PQXDH ++ [0x01]) ++
          SignalPqxdh.INFO_PQXDH ++ [0x02]) ++
        SignalPqxdh.INFO_PQXDH ++ [0x03])) =
      hmacWith W.C.F prk (hmacWith W.C.F prk (hmacWith W.C.F prk (pqxdhInfoBytes ++ [1#8]) ++
        pqxdhInfoBytes ++ [2#8]) ++ pqxdhInfoBytes ++ [3#8]) := by
    rw [ofU8_hmacSha256Ref hsha, hprk, ofU8_append, ofU8_append, ht2, pqxdhInfoBytes_eq_ofU8]
    rfl
  set b1 := hmacWith W.C.F prk (pqxdhInfoBytes ++ [1#8])
  set b2 := hmacWith W.C.F prk (b1 ++ pqxdhInfoBytes ++ [2#8])
  set b3 := hmacWith W.C.F prk (b2 ++ pqxdhInfoBytes ++ [3#8])
  have hl1 : b1.length = 32 := hmacWith_length _ _ _
  have hl2 : b2.length = 32 := hmacWith_length _ _ _
  have hl3 : b3.length = 32 := hmacWith_length _ _ _
  rw [ht1, ht2, ht3]
  have htake1 : (b1 ++ b2 ++ b3).take 32 = b1 := by
    rw [List.append_assoc, List.take_left' hl1]
  have hdrop1 : ((b1 ++ b2 ++ b3).drop 32).take 32 = b2 := by
    rw [List.append_assoc, List.drop_left' hl1, List.take_left' hl2]
  have hdrop2 : ((b1 ++ b2 ++ b3).drop 64).take 32 = b3 := by
    have hl12 : (b1 ++ b2).length = 64 := by simp [hl1, hl2]
    rw [List.drop_left' hl12, List.take_of_length_le (Nat.le_of_eq hl3)]
  rw [htake1, hdrop1, hdrop2]

end LibsignalBinary.Proofs.Protocol.Pqxdh1a
