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
public import LibsignalBinary.Proofs.ConsumeMessageKey.ModelDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDrops2 -- proof-setup: allow-public-import

public import LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 -- proof-setup: allow-public-import

/-!
# `try_decrypt_with_state<Coins>` Model, Contract, & Layout Helpers (`Cli.HandshakeTryDecrypt0`)

Shared pure evaluator, `AbiSpec` contract, byte-relocation (`RelocAt`) instances for
`RatchetStateOwn`, `TripleRatchetOwn`, and `SignalProtocolError*Own`, plus error-word helpers for
`libsignal_protocol::session_management::try_decrypt_with_state::<Coins>` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac AbiSpec emp ptsToUninit
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.AES256 (aes256Dec)
open CryptoGames.CBC (blockToBytesLE bytesToBlock)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.RFC7748 (x25519Pubkey)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.LibsignalSession
  (ShaCompress PublicKey PrivateKey ChainKey SenderChain ReceiverChain
   RatchetState TripleRatchet SignalMessage MessageType MessageKeyGenerator
   SignalProtocolError aesCbcDecrypt)
open CryptoVerification.LibsignalAesCbc (bytesToKey)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse serviceIdParse)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrDeps spqrHkdfWith recv recvKeyToSalt?)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  messageTypeByte
  SignalProtocolErrorAnyOwn SignalProtocolErrorOwn
  PublicKeyAt OptSenderChainAt
  TripleRatchetOwn ProtoSessionData SessionStructureOwn
  ProtocolAddressOwn SignalMessageOwn
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PollReadyVecResultOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (serializeProtocolAddresses)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (evalMkgGenerateKeys applyTrProto)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.HrmSpecs (HrmEval)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (RelocAt)
attribute [local irreducible] CliHwStorageInv

/-! ## 1. Pure Evaluator, Costs, & `tryDecryptWithStateSpec` -/

export RatchetTryDecrypt0 (
  evalIsSelfSend tryDecryptPhysCost tryDecryptSlotsCost tryDecryptStackNeed
  TryDecryptWithStateBounded
)
theorem reloc_speAnyOwn (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    RelocAt (fun p => SignalProtocolErrorAnyOwn block p dq) dq 48 :=
  RatchetTryDecrypt0.reloc_speAnyOwn block dq
theorem reloc_publicKey (dq : Dfrac) (pk : PublicKey) :
    RelocAt (fun p => PublicKeyAt p dq pk) dq 32 :=
  RatchetTryDecrypt0.reloc_publicKey dq pk
theorem reloc_optSenderChain (dq : Dfrac) (opt : Option SenderChain) :
    RelocAt (fun p => OptSenderChainAt p dq opt) dq 104 :=
  RatchetTryDecrypt0.reloc_optSenderChain dq opt
theorem reloc_tripleRatchet (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (tr : TripleRatchet (List (BitVec 8))) :
    RelocAt (fun p => TripleRatchetOwn block p dq tr) dq 264 :=
  RatchetTryDecrypt0.reloc_tripleRatchet block dq tr
theorem reloc_speOwn (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (err : SignalProtocolError) :
    RelocAt (fun p => SignalProtocolErrorOwn block p dq err) dq 48 :=
  RatchetTryDecrypt0.reloc_speOwn block dq err
theorem serializeProtocolAddresses_isSome
    {sNm rNm : List (BitVec 8)} (sDv rDv : BitVec 32)
    (hs : (serviceIdParse uuidTryParse sNm).isSome = true)
    (hr : (serviceIdParse uuidTryParse rNm).isSome = true) :
    (serializeProtocolAddresses uuidTryParse sNm sDv rNm rDv).isSome = true :=
  RatchetTryDecrypt0.serializeProtocolAddresses_isSome sDv rDv hs hr
theorem consumeMessageKey_seed_len_lt (F : ShaCompress) (theirEk : PublicKey) (ck : ChainKey)
    (counter : BitVec 32) (msgType : MessageType) {rs rs' : RatchetState} {mkg : MessageKeyGenerator}
    (hseed : ∀ rc ∈ rs.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61)
    (hok : RatchetState.consumeMessageKey F theirEk ck counter msgType rs = (.ok mkg, rs')) :
    mkg.seed.length < 2 ^ 61 :=
  RatchetTryDecrypt0.consumeMessageKey_seed_len_lt F theirEk ck counter msgType hseed hok

theorem hs_x25519Pubkey_len (s : List (BitVec 8)) : (x25519Pubkey s).length = 32 := by
  simp [x25519Pubkey, CryptoGames.RFC7748.x25519, VerifiedLibraries.Common.natToLeBytes]

/-- Pure DH ratchet step inside `try_decrypt_with_state<Coins>` when
`find_receiver_chain_key` returns `Ok(None)`. -/
@[expose] def evalDhRatchetStep
    (pops : CliProtocolModelOps)
    (rs : RatchetState) (theirEk : PublicKey) (tape : List (BitVec 8)) :
    Option (RatchetState × ChainKey) :=
  match rs.senderChain with
  | none => none
  | some oldSc =>
    match pops.createChainEval (keyToBytes32 rs.rootKey) theirEk oldSc.ratchetKey.privateKey with
    | .error _ => none
    | .ok (rk1Bs, recvCk) =>
      if h32 : (tape.take 32).length = 32 then
        let clamped := clampScalar ⟨tape.take 32, h32⟩
        let newPriv : PrivateKey := ⟨clamped⟩
        let newPub : PublicKey := ⟨⟨x25519Pubkey clamped.toList, hs_x25519Pubkey_len clamped.toList⟩⟩
        match pops.createChainEval rk1Bs theirEk newPriv with
        | .error _ => none
        | .ok (rk2Bs, sendCk) =>
          let prevCtr : BitVec 32 :=
            if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32
          let appended := rs.receiverChains ++ [⟨theirEk, some recvCk, []⟩]
          let trimmed := if pops.dhRatchetEvict then appended.drop (appended.length - 5) else appended
          let rs' : RatchetState :=
            { rs with
              rootKey := bytesToKey32 rk2Bs
              senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
              receiverChains := trimmed
              previousCounter := prevCtr }
          some (rs', recvCk)
      else none

theorem dhRatchetStep_seed_len_lt {pops : CliProtocolModelOps}
    {rs rs' : RatchetState} {theirEk : PublicKey} {tape : List (BitVec 8)} {ck : ChainKey}
    (hseed : ∀ rc ∈ rs.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61)
    (hstep : evalDhRatchetStep pops rs theirEk tape = some (rs', ck)) :
    ∀ rc ∈ rs'.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61 := by
  unfold evalDhRatchetStep at hstep
  cases hsc : rs.senderChain
  · simp [hsc] at hstep
  · rename_i oldSc
    rw [hsc] at hstep; dsimp only at hstep
    cases hc1 : pops.createChainEval (keyToBytes32 rs.rootKey) theirEk oldSc.ratchetKey.privateKey
    · simp [hc1] at hstep
    · rename_i p1; rcases p1 with ⟨rk1Bs, recvCk⟩
      rw [hc1] at hstep; dsimp only at hstep
      by_cases h32 : (tape.take 32).length = 32
      · rw [dite_eq_left h32] at hstep
        cases hc2 : pops.createChainEval rk1Bs theirEk ⟨clampScalar ⟨tape.take 32, h32⟩⟩
        · simp [hc2] at hstep
        · rename_i p2; rcases p2 with ⟨rk2Bs, sendCk⟩
          rw [hc2] at hstep; dsimp only at hstep
          injection hstep with hpair
          have hrs' := congrArg Prod.fst hpair
          subst hrs'
          intro rc hrc g hg
          have hmem : rc ∈ rs.receiverChains ++ [⟨theirEk, some recvCk, []⟩] := by
            by_cases hev : pops.dhRatchetEvict
            · simp only [hev, ↓reduceIte] at hrc; exact List.mem_of_mem_drop hrc
            · simp only [hev, Bool.false_eq_true, ↓reduceIte] at hrc; exact hrc
          rw [List.mem_append] at hmem
          rcases hmem with hmem | hmem
          · exact hseed rc hmem g hg
          · simp only [List.mem_singleton] at hmem
            subst hmem; simp at hg
      · rw [dite_eq_right h32] at hstep; nomatch hstep


/-- Pure evaluator for `try_decrypt_with_state<Coins>`, parameterized by `msgType`. -/
@[expose] def evalTryDecryptWithState
    (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (sd : ProtoSessionData) (sm : SignalMessage) (msgType : MessageType)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) :
    HrmEval (List (BitVec 8) × ProtoSessionData) :=
  let selfSession := evalIsSelfSend sd recipientName senderName
  match pops.trExtract sd selfSession with
  | .error _ => .err
  | .ok tr =>
    let chainStepOpt : Option (RatchetState × ChainKey) :=
      match (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption with
      | none => none
      | some (some ck) => some (tr.ratchet, ck)
      | some none => evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape
    match chainStepOpt with
    | none => .err
    | some (rs1, ck) =>
      let (mkRes, rs2) :=
        pops.consumeMkEval F sm.senderRatchetKey ck sm.counter msgType rs1
      match mkRes with
      | .error .panic => .panic
      | .error _ => .err
      | .ok mkg =>
        match recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet with
        | .error (.panic _) => .panic
        | .error (.err _) => .err
        | .ok spqrOut =>
          match recvKeyToSalt? spqrOut.key with
          | none => .panic
          | some salt =>
            let mks := evalMkgGenerateKeys F (.seed mkg) salt
            let serAddrs :=
              serializeProtocolAddresses uuidTryParse
                senderName senderDev32 recipientName recipientDev32
            if !pops.verifyMacEval F sm serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey then
              .err
            else
              match aesCbcDecrypt aes256Dec
                  (bytesToKey (keyToBytes32 mks.cipherKey))
                  (bytesToBlock (blockToBytesLE mks.iv))
                  sm.ciphertext with
              | none => .err
              | some pt =>
                let tr' : TripleRatchet (List (BitVec 8)) :=
                  { tr with
                    ratchet := rs2
                    pqrState := if pops.commitSpqrState then spqrOut.state else tr.pqrState }
                let sd'' : ProtoSessionData :=
                  { applyTrProto tr' (pops.trSessionAfter sd) with
                    pendingPreKey := none
                    pendingKyberPreKey := none }
                .ok (pt, sd'')


@[expose] def tryDecryptWithStateSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := tryDecryptStackNeed m pops
  pre := fun rb =>
    let res := evalTryDecryptWithState F K pops sd sm msgType
      senderName senderDev32 recipientName recipientDev32 tape
    ⌜rb.x0 = sretPtr ∧ rb.x1 = statePtr ∧ rb.x2 = senderPtr ∧ rb.x3 = receiverPtr ∧
      rb.x4 = smPtr ∧ rb.x5.truncate 8 = messageTypeByte msgType ∧ rb.x6 = sessType ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      statePtr ≠ 0#64 ∧ statePtr.toNat % 8 = 0 ∧
      senderPtr ≠ 0#64 ∧ senderPtr.toNat % 8 = 0 ∧
      receiverPtr ≠ 0#64 ∧ receiverPtr.toNat % 8 = 0 ∧
      smPtr ≠ 0#64 ∧ smPtr.toNat % 8 = 0 ∧
      smAddrs = sm.addresses ∧
      TryDecryptWithStateBounded F K pops sd sm senderName recipientName tape ∧
      pops.tryDecryptPred sd sm msgType senderName (senderDev32.truncate 8) recipientName (recipientDev32.truncate 8) tape ∧
      tryDecryptPhysCost pops sm.ciphertext.length ≤ physAvail ∧
      tryDecryptSlotsCost pops sm.ciphertext.length ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗
    SessionStructureOwn m.Block statePtr .full sd ∗
    ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
    ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
    SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
    CoinsState pl dqTape nextPtr tape ∗
    CliHwStorageInv pl ∗
    m.Heap physAvail slotsAvail ∗
    (if res.isPanic then abortPre else emp)
  post := fun _ _ =>
    let res := evalTryDecryptWithState F K pops sd sm msgType
      senderName senderDev32 recipientName recipientDev32 tape
    match res with
    | .panic => ⌜False⌝
    | .err =>
      ∃ₛ (pa sa : Nat) (sdErr : ProtoSessionData) (np' : BitVec 64) (tp' : List (BitVec 8)),
        ⌜physAvail - tryDecryptPhysCost pops sm.ciphertext.length ≤ pa ∧
          slotsAvail - tryDecryptSlotsCost pops sm.ciphertext.length ≤ sa⌝ ∗
        PollReadyVecResultOwn m.Block sretPtr none ∗
        SessionStructureOwn m.Block statePtr .full sdErr ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        CoinsState pl dqTape np' tp' ∗
        CliHwStorageInv pl ∗
        m.Heap pa sa
    | .ok (pt, sd'') =>
      ∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
        ⌜physAvail - tryDecryptPhysCost pops sm.ciphertext.length ≤ pa ∧
          slotsAvail - tryDecryptSlotsCost pops sm.ciphertext.length ≤ sa⌝ ∗
        PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
        SessionStructureOwn m.Block statePtr .full sd'' ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        CoinsState pl dqTape np' tp' ∗
        CliHwStorageInv pl ∗
        m.Heap pa sa

#derive_abi_frames tryDecryptWithStateSpec


end LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
