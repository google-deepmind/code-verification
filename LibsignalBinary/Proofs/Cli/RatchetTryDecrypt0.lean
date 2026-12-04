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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.ConsumeMessageKey.ModelDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetClone0 -- proof-setup: allow-public-import

/-!
# `try_decrypt_with_state<Coins>` Contract & Relocation Helpers (`Cli.RatchetTryDecrypt0`)

Pure evaluator bridge to `RatchetDefs.evalTryDecryptWithState`, `AbiSpec` contract
`tryDecryptWithStateSpec`, `CliAddressOwn ↔ ProtocolAddressOwn` bridge, seed-length preservation,
and byte-relocation (`RelocAt`) instances for `libsignal_cli_ratchet` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp Dfrac Entails AbiSpec emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit Reaches
  emp_sepConj sepConj_mono_right pure_sepConj_elim_left sepExists_intro sepExists_elim
  sepExists_mono sepImp_intro sepImp_mp ptsTo_append
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.AES256 (aes256Dec)
open CryptoGames.CBC (blockToBytesLE bytesToBlock)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey SenderChain ReceiverChain
  RatchetState TripleRatchet SignalMessage MessageType MessageKeyGenerator
  SignalProtocolError aesCbcDecrypt
)
open CryptoVerification.SessionModel (ChainsOk)
open CryptoVerification.LibsignalAesCbc (bytesToKey)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse serviceIdParse)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrDeps spqrHkdfWith recv recvKeyToSalt?)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord vecNoneNicheWord SpeRuntimeVal messageTypeByte
  SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn SignalProtocolErrorOwn
  RustVecU8Own PublicKeyAt PrivateKeyAt IdentityKeyAt KeyPairAt ChainKeyAt OptSenderChainAt
  VecProtoChainOwn RatchetStateOwn TripleRatchetOwn ProtoSessionData SessionStructureOwn
  ProtocolAddressOwn SignalMessageOwn
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn PollReadyVecResultOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  decodeIdentityKey serializeProtocolAddresses
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (isSameAccountBool)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (evalMkgGenerateKeys applyTrProto)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.HrmSpecs (HrmEval)
open LibsignalBinary.Proofs.Cli.RatchetDefs (evalDhRatchetStep evalTryDecryptWithState)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (
  pure_eq_emp RelocAt reloc_congr reloc_ptsTo reloc_pair reloc_pure reloc_exists
  reloc_vecU8 reloc_vecChain reaches_forget_reloc
)
attribute [local irreducible] CliHwStorageInv

/-! ## 1. Pure Evaluator, Bridges, Costs, & `tryDecryptWithStateSpec` -/

/-- Pure `is_self_send` flag computed in `try_decrypt_with_state` (`+0x050..+0x1e8`) and passed in
`w1` to `TripleRatchet::from_session_state`. -/
@[expose] def evalIsSelfSend (sd : ProtoSessionData)
    (recipientName senderName : List (BitVec 8)) : Bool :=
  match decodeIdentityKey sd.localIdentityPublic with
  | .error _ => false
  | .ok localIk =>
    if sd.remoteIdentityPublic.isEmpty then false
    else
      match decodeIdentityKey sd.remoteIdentityPublic with
      | .error _ => false
      | .ok remoteIk => isSameAccountBool localIk recipientName remoteIk senderName

/-- Generalized pure evaluator for `try_decrypt_with_state<Coins>`, parameterized by `msgType` and
32-bit `ProtocolAddress` device words (`senderDev32`, `recipientDev32`). -/
@[expose] def evalTryDecryptWithStateGen
    (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (sd : ProtoSessionData) (sm : SignalMessage) (msgType : MessageType)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) :
    HrmEval (List (BitVec 8) × ProtoSessionData × IdentityKey) :=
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
        RatchetState.consumeMessageKey F sm.senderRatchetKey ck sm.counter msgType rs1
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
            if !sm.verifyMacWithAddresses F serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey then
              .err
            else
              match aesCbcDecrypt aes256Dec
                  (bytesToKey (keyToBytes32 mks.cipherKey))
                  (bytesToBlock (blockToBytesLE mks.iv))
                  sm.ciphertext with
              | none => .err
              | some pt =>
                let tr' : TripleRatchet (List (BitVec 8)) :=
                  { tr with ratchet := rs2, pqrState := spqrOut.state }
                let sd'' : ProtoSessionData :=
                  { applyTrProto tr' sd with
                    pendingPreKey := none
                    pendingKyberPreKey := none }
                .ok (pt, sd'', tr.remoteIdentityKey)

theorem applyTrProto_trSessionAfter_eq {pops : CliProtocolModelOps}
    (tr' : TripleRatchet (List (BitVec 8))) (sd : ProtoSessionData)
    (hafter : pops.trSessionAfter sd = { sd with receiverChains := [] } ∨
      pops.trSessionAfter sd = { sd with receiverChains := [], pqRatchetState := [] }) :
    applyTrProto tr' (pops.trSessionAfter sd) = applyTrProto tr' sd := by
  rcases hafter with h | h <;> rw [h] <;> rfl

theorem evalTryDecryptWithStateGen_whisper_eq
    (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (sd : ProtoSessionData) (sm : SignalMessage)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32) (senderDev : BitVec 8)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32) (recipientDev : BitVec 8)
    (tape : List (BitVec 8))
    (hs : senderDev32.truncate 8 = senderDev)
    (hr : recipientDev32.truncate 8 = recipientDev) :
    evalTryDecryptWithStateGen F K pops sd sm .whisper
      senderName senderDev32 recipientName recipientDev32 tape =
    evalTryDecryptWithState F K pops sd sm
      senderName senderDev recipientName recipientDev tape := by
  have hser :
      serializeProtocolAddresses uuidTryParse senderName senderDev32 recipientName recipientDev32 =
      serializeProtocolAddresses uuidTryParse
        senderName (senderDev.zeroExtend 32) recipientName (recipientDev.zeroExtend 32) := by
    unfold serializeProtocolAddresses
    have hs8 : (senderDev.zeroExtend 32).truncate 8 = senderDev := by bv_omega
    have hr8 : (recipientDev.zeroExtend 32).truncate 8 = recipientDev := by bv_omega
    rw [hs, hr, hs8, hr8]
  unfold evalTryDecryptWithStateGen evalTryDecryptWithState evalIsSelfSend
  rw [hser]
  cases hlik : decodeIdentityKey sd.localIdentityPublic
  · rfl
  · by_cases hemp : sd.remoteIdentityPublic.isEmpty
    · simp only [hemp, ↓reduceIte]; rfl
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      cases hrik : decodeIdentityKey sd.remoteIdentityPublic <;> rfl

theorem evalTryDecryptWithState_ok_trExtract
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sd sd'' : ProtoSessionData} {sm : SignalMessage}
    {sNm : List (BitVec 8)} {sDv : BitVec 8} {rNm : List (BitVec 8)} {rDv : BitVec 8}
    {tape pt : List (BitVec 8)} {remoteIk : IdentityKey}
    (hok : evalTryDecryptWithState F K pops sd sm sNm sDv rNm rDv tape = .ok (pt, sd'', remoteIk)) :
    ∃ tr, pops.trExtract sd (evalIsSelfSend sd rNm sNm) = .ok tr ∧
      tr.remoteIdentityKey = remoteIk ∧
      sd''.remoteIdentityPublic = sd.remoteIdentityPublic := by
  have heq := evalTryDecryptWithStateGen_whisper_eq F K pops sd sm
    sNm (sDv.zeroExtend 32) sDv rNm (rDv.zeroExtend 32) rDv tape (by bv_omega) (by bv_omega)
  rw [← heq] at hok; unfold evalTryDecryptWithStateGen at hok; dsimp only at hok
  cases htr : pops.trExtract sd (evalIsSelfSend sd rNm sNm) with
  | error _ => simp [htr] at hok
  | ok tr =>
    rw [htr] at hok; dsimp only at hok; refine ⟨tr, rfl, ?_⟩
    cases hcs : (match (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption with
      | none => none | some (some ck) => some (tr.ratchet, ck)
      | some none => evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape) with
    | none => simp [hcs] at hok
    | some p =>
      rcases p with ⟨rs1, ck⟩; rw [hcs] at hok; dsimp only at hok
      rcases hmk : RatchetState.consumeMessageKey F sm.senderRatchetKey ck sm.counter .whisper rs1 with ⟨mkRes, rs2⟩
      rw [hmk] at hok; dsimp only at hok
      cases mkRes with
      | error e => cases e <;> simp at hok
      | ok mkg =>
        dsimp only at hok
        cases hrv : recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet with
        | error e => cases e <;> simp [hrv] at hok
        | ok spqrOut =>
          rw [hrv] at hok; dsimp only at hok
          cases hslt : recvKeyToSalt? spqrOut.key with
          | none => simp [hslt] at hok
          | some salt =>
            rw [hslt] at hok; dsimp only at hok
            split at hok
            · nomatch hok
            · cases hdec : aesCbcDecrypt aes256Dec
                  (bytesToKey (keyToBytes32 (evalMkgGenerateKeys F (.seed mkg) salt).cipherKey))
                  (bytesToBlock (blockToBytesLE (evalMkgGenerateKeys F (.seed mkg) salt).iv))
                  sm.ciphertext with
              | none => simp [hdec] at hok
              | some pt' =>
                rw [hdec] at hok; dsimp only at hok
                injection hok with htuple
                rcases Prod.mk.inj htuple with ⟨_, hrest⟩
                rcases Prod.mk.inj hrest with ⟨hsd, hik⟩
                exact ⟨hik, by rw [← hsd]; rfl⟩

@[expose] def tryDecryptPhysCost (pops : CliProtocolModelOps) (ctLen : Nat) : Nat :=
  pops.consumeMkPhys + pops.spqrRecvPhys + 7 * pops.callPhys +
    2 * mallocPhysCost 33 + mallocPhysCost 32 + mallocPhysCost 23 + mallocPhysCost ctLen

@[expose] def tryDecryptSlotsCost (pops : CliProtocolModelOps) (ctLen : Nat) : Nat :=
  pops.consumeMkSlots + pops.spqrRecvSlots + 7 * pops.callSlots +
    2 * mallocSlotsCost 33 + mallocSlotsCost 32 + mallocSlotsCost 23 + mallocSlotsCost ctLen

@[expose] def tryDecryptStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) : Nat :=
  1504 + 4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed

/-- Precondition bounds for `try_decrypt_with_state<Coins>`. -/
@[expose] def TryDecryptWithStateBounded
    (_F : ShaCompress) (_K : MlKem) (pops : CliProtocolModelOps)
    (sd : ProtoSessionData) (sm : SignalMessage)
    (senderName : List (BitVec 8)) (recipientName : List (BitVec 8))
    (tape : List (BitVec 8)) : Prop :=
  sd.localIdentityPublic.length < 2 ^ 63 ∧
  sd.remoteIdentityPublic.length < 2 ^ 63 ∧
  senderName.length < 2 ^ 30 ∧
  (serviceIdParse uuidTryParse senderName).isSome ∧
  (serviceIdParse uuidTryParse recipientName).isSome ∧
  8 ≤ sm.serialized.length ∧
  sm.serialized.length < 2 ^ 58 ∧
  sm.pqRatchet.length ≤ 2097152 ∧
  sm.ciphertext.length ≤ MAX_MALLOC_REQ ∧
  (∀ selfS tr, pops.trExtract sd selfS = .ok tr →
    (∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain) ∧
    ChainsOk tr.ratchet ∧
    (selfS = evalIsSelfSend sd recipientName senderName → tr.ratchet.maxForwardJumps ≤ 25000) ∧
    (∀ rs1 ck, evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape = some (rs1, ck) →
      ChainsOk rs1) ∧
    tr.pqrState.length ≤ 300000 ∧
    pops.trPqrValid tr.pqrState ∧
    tr.ratchet.receiverChains.length ≤ 999 ∧
    (∀ rc ∈ tr.ratchet.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61) ∧
    ((tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none →
      32 ≤ tape.length))

/-- AAPCS64 contract for `try_decrypt_with_state<Coins>` (`RatchetDefs.tryDecryptWithStateAtom`). -/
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
    let res := evalTryDecryptWithStateGen F K pops sd sm msgType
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
    let res := evalTryDecryptWithStateGen F K pops sd sm msgType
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
    | .ok (pt, sd'', _remoteIk) =>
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

@[simp] theorem tryDecryptWithStateSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (sr st sn rc smPtr np : BitVec 64) (d1 d2 d3 d4 : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (smA : Option (List (BitVec 8)))
    (mt : MessageType) (stB : BitVec 64) (sNm : List (BitVec 8)) (sDv : BitVec 32)
    (rNm : List (BitVec 8)) (rDv : BitVec 32) (tp : List (BitVec 8)) (pa sa : Nat) :
    (tryDecryptWithStateSpec m F K pops abortPre sr st sn rc smPtr np d1 d2 d3 d4
      sd sm smA mt stB sNm sDv rNm rDv tp pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem tryDecryptWithStateSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (sr st sn rc smPtr np : BitVec 64) (d1 d2 d3 d4 : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (smA : Option (List (BitVec 8)))
    (mt : MessageType) (stB : BitVec 64) (sNm : List (BitVec 8)) (sDv : BitVec 32)
    (rNm : List (BitVec 8)) (rDv : BitVec 32) (tp : List (BitVec 8)) (pa sa : Nat) :
    (tryDecryptWithStateSpec m F K pops abortPre sr st sn rc smPtr np d1 d2 d3 d4
      sd sm smA mt stB sNm sDv rNm rDv tp pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Views `CliAddressOwn` (`NonZeroU8` at `+24`, `pad7` at `+25..+32`) as `ProtocolAddressOwn`
(`u32` at `+24`, `pad4` at `+28..+32`) with `dev32.truncate 8 = devId` and a restore wand. -/
theorem cliAddressOwn_as_protocolAddr (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (nameBytes : List (BitVec 8)) (devId : BitVec 8) :
    CliAddressOwn block ptr dq nameBytes devId ⊢
      ∃ₛ dev32 : BitVec 32,
        ⌜dev32.truncate 8 = devId⌝ ∗
        ProtocolAddressOwn block ptr dq nameBytes dev32 ∗
        (ProtocolAddressOwn block ptr dq nameBytes dev32 -∗
          CliAddressOwn block ptr dq nameBytes devId) := by
  unfold CliAddressOwn
  refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun ⟨hbnd, hl7⟩ => ?_
  match pad7, hl7 with
  | p1 :: p2 :: p3 :: pad4, hl7 =>
    have hl4 : pad4.length = 4 := by simp only [List.length_cons] at hl7; omega
    let dev32 := word32OfBytesLE [devId, p1, p2, p3] 0
    have hle32 : leBytes32 dev32 = [devId, p1, p2, p3] := by
      simpa using Carbon.Pure.leBytes32_word32OfBytesLE (xs := [devId, p1, p2, p3]) (off := 0) (by simp)
    have htrunc : dev32.truncate 8 = devId := by
      have hhead : some (dev32.truncate 8) = some devId := by
        change (leBytes32 dev32).head? = some devId; rw [hle32]; rfl
      injection hhead
    have h25 : (ptsToU8 (ptr + 24#64) dq devId ∗ ptsTo (ptr + 25#64) dq (p1 :: p2 :: p3 :: pad4)) =
        (ptsToU32 (ptr + 24#64) dq dev32 ∗ ptsTo (ptr + 28#64) dq pad4) := by
      dsimp only [ptsToU8, ptsToU32]; rw [hle32]
      have s1 := ptsTo_append (addr := ptr + 25#64) (dq := dq) (bs1 := [p1, p2, p3]) (bs2 := pad4) (by simp [hl4])
      have s0 := ptsTo_append (addr := ptr + 24#64) (dq := dq) (bs1 := [devId]) (bs2 := [p1, p2, p3]) (by simp)
      rw [show ([p1, p2, p3] : List (BitVec 8)).length = 3 from rfl, show (ptr + 25#64) + 3#64 = ptr + 28#64 by bv_omega] at s1
      rw [show ([devId] : List (BitVec 8)).length = 1 from rfl, show (ptr + 24#64) + 1#64 = ptr + 25#64 by bv_omega] at s0
      change ptsTo (ptr + 25#64) dq (p1 :: p2 :: p3 :: pad4) = _ at s1
      change ptsTo (ptr + 24#64) dq [devId, p1, p2, p3] = _ at s0
      rw [s1, s0]; sep_perm
    refine Entails.trans ?_ (sepExists_intro _ dev32)
    rw [pure_eq_emp htrunc, emp_sepConj]
    have hp_in : (RustVecU8Own block ptr dq nameBytes ∗ ptsToU8 (ptr + 24#64) dq devId ∗
        ptsTo (ptr + 25#64) dq (p1 :: p2 :: p3 :: pad4)) =
      (RustVecU8Own block ptr dq nameBytes ∗
        (ptsToU8 (ptr + 24#64) dq devId ∗ ptsTo (ptr + 25#64) dq (p1 :: p2 :: p3 :: pad4))) := by sep_perm
    rw [hp_in, h25]
    have hpack : (RustVecU8Own block ptr dq nameBytes ∗
        (ptsToU32 (ptr + 24#64) dq dev32 ∗ ptsTo (ptr + 28#64) dq pad4)) ⊢
        ProtocolAddressOwn block ptr dq nameBytes dev32 ∗ emp := by
      rw [Carbon.sepConj_emp]; unfold ProtocolAddressOwn; refine Entails.trans ?_ (sepExists_intro _ pad4)
      rw [pure_eq_emp ⟨hbnd, hl4⟩, emp_sepConj]; sep_perm
    refine Entails.trans hpack (sepConj_mono_right _ (sepImp_intro ?_))
    rw [emp_sepConj]; unfold ProtocolAddressOwn
    refine sepExists_elim fun pad4' => pure_sepConj_elim_left fun ⟨_, hl4'⟩ => ?_
    let tail7 := [p1, p2, p3] ++ pad4'
    have htl7 : tail7.length = 7 := by simp [tail7, hl4']
    have hback : (ptsToU32 (ptr + 24#64) dq dev32 ∗ ptsTo (ptr + 28#64) dq pad4') =
        (ptsToU8 (ptr + 24#64) dq devId ∗ ptsTo (ptr + 25#64) dq tail7) := by
      dsimp only [ptsToU32, ptsToU8, tail7]; rw [hle32]
      have b0 := ptsTo_append (addr := ptr + 24#64) (dq := dq) (bs1 := [devId]) (bs2 := [p1, p2, p3]) (by simp)
      have b1 := ptsTo_append (addr := ptr + 25#64) (dq := dq) (bs1 := [p1, p2, p3]) (bs2 := pad4') (by simp [hl4'])
      rw [show ([devId] : List (BitVec 8)).length = 1 from rfl, show (ptr + 24#64) + 1#64 = ptr + 25#64 by bv_omega] at b0
      rw [show ([p1, p2, p3] : List (BitVec 8)).length = 3 from rfl, show (ptr + 25#64) + 3#64 = ptr + 28#64 by bv_omega] at b1
      change ptsTo (ptr + 24#64) dq [devId, p1, p2, p3] = _ at b0
      rw [b0, b1]; sep_perm
    refine Entails.trans ?_ (sepExists_intro _ tail7)
    rw [pure_eq_emp ⟨hbnd, htl7⟩, emp_sepConj, ← hback]; sep_perm

/-! ## 2. Pure Seed-Length & Address-Serialization Lemmas -/

theorem serializeProtocolAddresses_isSome
    {sNm rNm : List (BitVec 8)} (sDv rDv : BitVec 32)
    (hs : (serviceIdParse uuidTryParse sNm).isSome = true)
    (hr : (serviceIdParse uuidTryParse rNm).isSome = true) :
    (serializeProtocolAddresses uuidTryParse sNm sDv rNm rDv).isSome = true := by
  unfold serializeProtocolAddresses
  cases hs' : serviceIdParse uuidTryParse sNm <;> simp_all
  cases hr' : serviceIdParse uuidTryParse rNm <;> simp_all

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
          have hmem := List.mem_of_mem_drop hrc
          rw [List.mem_append] at hmem
          rcases hmem with hmem | hmem
          · exact hseed rc hmem g hg
          · simp only [List.mem_singleton] at hmem
            subst hmem; simp at hg
      · rw [dite_eq_right h32] at hstep; nomatch hstep

private theorem rt_exec_pure {σ α : Type} (a : α) (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (pure a : CryptoGames.LibsignalSession.Mut σ α) s = (.ok a, s) := rfl

private theorem rt_exec_throw {σ α : Type} (e : SignalProtocolError) (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (throw e : CryptoGames.LibsignalSession.Mut σ α) s = (.error e, s) := rfl

private theorem rt_exec_get {σ : Type} (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (get : CryptoGames.LibsignalSession.Mut σ σ) s = (.ok s, s) := rfl

private theorem rt_exec_set {σ : Type} (s' s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (set s' : CryptoGames.LibsignalSession.Mut σ Unit) s = (.ok (), s') := rfl

private theorem rt_exec_liftE {σ α : Type} (r : Except SignalProtocolError α) (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec
      (CryptoGames.LibsignalSession.liftE r : CryptoGames.LibsignalSession.Mut σ α) s = (r, s) := by
  cases r <;> rfl

private theorem rt_exec_bind {σ α β : Type}
    (m : CryptoGames.LibsignalSession.Mut σ α) (f : α → CryptoGames.LibsignalSession.Mut σ β) (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (m >>= f) s =
      match CryptoGames.LibsignalSession.Mut.exec m s with
      | (.ok a, s') => CryptoGames.LibsignalSession.Mut.exec (f a) s'
      | (.error e, s') => (.error e, s') := by
  unfold CryptoGames.LibsignalSession.Mut.exec
  simp only [Bind.bind, ExceptT.bind, ExceptT.mk]
  unfold ExceptT.run StateT.run StateT.bind ExceptT.bindCont
  rcases m s with ⟨res, s'⟩
  cases res <;> rfl

private theorem takeSkippedKey_seed_len_lt {their : PublicKey} {ctr : BitVec 32}
    {rs : RatchetState} {mkg : MessageKeyGenerator} {rs' : RatchetState}
    (hseed : ∀ rc ∈ rs.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61)
    (hok : CryptoGames.LibsignalSession.Mut.exec (RatchetState.takeSkippedKey their ctr) rs =
      (.ok (some mkg), rs')) :
    mkg.seed.length < 2 ^ 61 := by
  unfold RatchetState.takeSkippedKey at hok
  rw [rt_exec_bind, rt_exec_get] at hok; dsimp only at hok
  cases hci : rs.findReceiverChainIndex their <;> rw [hci] at hok <;> dsimp only at hok
  · rw [rt_exec_pure] at hok; nomatch hok
  · rename_i ci
    cases hch : rs.receiverChains[ci]? <;> rw [hch] at hok <;> dsimp only at hok
    · rw [rt_exec_throw] at hok; nomatch hok
    · rename_i ch
      cases hpos : ch.messageKeys.findIdx? (fun mk => mk.counter == ctr) <;>
        rw [hpos] at hok <;> dsimp only at hok
      · rw [rt_exec_pure] at hok; nomatch hok
      · rename_i pos
        cases hkey : ch.messageKeys[pos]? <;> rw [hkey] at hok <;> dsimp only at hok
        · rw [rt_exec_throw] at hok; nomatch hok
        · rename_i key
          rw [rt_exec_bind, rt_exec_set] at hok; dsimp only at hok
          rw [rt_exec_pure] at hok
          injection hok with h1 _
          injection h1 with h2
          injection h2 with hmkg
          subst hmkg
          exact hseed ch (List.mem_of_getElem? hch) key (List.mem_of_getElem? hkey)

private theorem rt_flatMap_toBEBytes4_length :
    ∀ l : List (BitVec 32), (l.flatMap (CryptoGames.HMAC.toBEBytes 4)).length = 4 * l.length
  | [] => rfl
  | hd :: tl => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      rt_flatMap_toBEBytes4_length tl]
    have h4 : (CryptoGames.HMAC.toBEBytes 4 hd).length = 4 := rfl
    omega

theorem consumeMessageKey_seed_len_lt (F : ShaCompress) (theirEk : PublicKey) (ck : ChainKey)
    (counter : BitVec 32) (msgType : MessageType) {rs rs' : RatchetState} {mkg : MessageKeyGenerator}
    (hseed : ∀ rc ∈ rs.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61)
    (hok : RatchetState.consumeMessageKey F theirEk ck counter msgType rs = (.ok mkg, rs')) :
    mkg.seed.length < 2 ^ 61 := by
  change CryptoGames.LibsignalSession.Mut.exec
    (RatchetState.consumeMessageKey F theirEk ck counter msgType) rs = (.ok mkg, rs') at hok
  unfold RatchetState.consumeMessageKey at hok
  dsimp only at hok
  by_cases hlt : counter < ck.index
  · rw [ite_eq_left hlt, rt_exec_bind] at hok
    cases hts : CryptoGames.LibsignalSession.Mut.exec (RatchetState.takeSkippedKey theirEk counter) rs with
    | mk res st1 =>
      rw [hts] at hok
      cases res with
      | error _ => nomatch hok
      | ok opt =>
        cases opt with
        | none => dsimp only at hok; rw [rt_exec_bind, rt_exec_throw] at hok; nomatch hok
        | some k =>
          dsimp only at hok; rw [rt_exec_pure] at hok
          injection hok with h1 _
          injection h1 with hk
          subst hk
          exact takeSkippedKey_seed_len_lt hseed hts
  · rw [ite_eq_right hlt, rt_exec_bind, rt_exec_get] at hok; dsimp only at hok
    by_cases hj : rs.maxForwardJumps < (counter - ck.index).toNat
    · rw [ite_eq_left hj, rt_exec_bind, rt_exec_throw] at hok; nomatch hok
    · rw [ite_eq_right hj, rt_exec_bind] at hok
      cases hadv : CryptoGames.LibsignalSession.Mut.exec
          (RatchetState.advanceChain F theirEk counter (counter - ck.index).toNat ck) rs with
      | mk ares st1 =>
        rw [hadv] at hok
        cases ares with
        | error _ => nomatch hok
        | ok ck' =>
          dsimp only at hok; rw [rt_exec_bind, rt_exec_liftE] at hok
          cases hnxt : ck'.nextChainKey F with
          | error _ => rw [hnxt] at hok; nomatch hok
          | ok nck =>
            rw [hnxt] at hok; dsimp only at hok; rw [rt_exec_bind] at hok
            cases hset : CryptoGames.LibsignalSession.Mut.exec
                (RatchetState.setReceiverChainKey theirEk nck) st1 with
            | mk sres st2 =>
              rw [hset] at hok
              cases sres with
              | error _ => nomatch hok
              | ok _ =>
                dsimp only at hok; rw [rt_exec_pure] at hok
                injection hok with h1 _
                injection h1 with hk
                subst hk
                have hlen32 : (ck'.messageKeys F).seed.length = 32 := by
                  unfold ChainKey.messageKeys CryptoGames.Ratchet.chainHmac CryptoGames.HMAC.hmacWith
                  dsimp only
                  unfold CryptoGames.HMAC.sha256With
                  rw [rt_flatMap_toBEBytes4_length, List.Vector.toList_length]
                rw [hlen32]; decide

/-! ## 3. Byte-Relocation (`RelocAt`) & Error-Tag Helpers -/

theorem reloc_publicKey (dq : Dfrac) (pk : PublicKey) :
    RelocAt (fun p => PublicKeyAt p dq pk) dq 32 := by
  dsimp only [PublicKeyAt]
  have hr := reloc_ptsTo dq pk.bytes.toList
  rw [pk.bytes.toList_length] at hr
  exact reloc_pure hr

theorem reloc_privateKey (dq : Dfrac) (sk : PrivateKey) :
    RelocAt (fun p => PrivateKeyAt p dq sk) dq 32 := by
  dsimp only [PrivateKeyAt]
  have hr := reloc_ptsTo dq sk.bytes.toList
  rw [sk.bytes.toList_length] at hr
  exact reloc_pure hr

theorem reloc_keyPair (dq : Dfrac) (kp : KeyPair) :
    RelocAt (fun p => KeyPairAt p dq kp) dq 64 :=
  reloc_pure (reloc_pair (reloc_publicKey dq kp.publicKey) (reloc_privateKey dq kp.privateKey))

theorem reloc_chainKey (dq : Dfrac) (ck : ChainKey) :
    RelocAt (fun p => ChainKeyAt p dq ck) dq 36 := by
  have hrk := reloc_ptsTo dq (keyToBytes32 ck.key)
  have hri := reloc_ptsTo dq (leBytes32 ck.index)
  rw [show (keyToBytes32 ck.key).length = 32 by simp [keyToBytes32]] at hrk
  rw [show (leBytes32 ck.index).length = 4 by simp [leBytes32]] at hri
  exact reloc_pure (reloc_pair hrk hri)

theorem reloc_optSenderChain (dq : Dfrac) (opt : Option SenderChain) :
    RelocAt (fun p => OptSenderChainAt p dq opt) dq 104 := by
  cases opt with
  | none =>
    refine reloc_exists fun tail => ?_
    intro src dst hdst; dsimp only
    refine pure_sepConj_elim_left fun ⟨_, hlen⟩ => ?_
    have hr0 := reloc_ptsTo dq (leBytes32 0#32)
    have hrt := reloc_ptsTo dq tail
    rw [show (leBytes32 0#32).length = 4 by simp [leBytes32]] at hr0
    rw [hlen] at hrt
    have h104 := reloc_pair hr0 hrt src dst hdst
    dsimp only at h104
    refine Entails.trans h104 (sepExists_mono fun raw => sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
    rw [pure_eq_emp ⟨hdst, hlen⟩, emp_sepConj]; exact sepImp_mp _ _
  | some sc =>
    have hr1 := reloc_ptsTo dq (leBytes32 1#32)
    rw [show (leBytes32 1#32).length = 4 by simp [leBytes32]] at hr1
    have h104 := reloc_pure (reloc_pair hr1 (reloc_pair (reloc_keyPair dq sc.ratchetKey) (reloc_chainKey dq sc.chainKey)))
    refine reloc_congr (fun p => ?_) h104
    dsimp only [OptSenderChainAt, ptsToU32]
    have ha : (p + 4#64) + 64#64 = p + 0x44#64 := by bv_omega
    simp only [Nat.reduceAdd, ha]

theorem reloc_ratchetState (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (rs : RatchetState) :
    RelocAt (fun p => RatchetStateOwn block p dq rs) dq 176 := by
  refine reloc_exists fun pad => ?_
  intro src dst hdst; dsimp only
  refine pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
  have hrk := reloc_ptsTo dq (keyToBytes32 rs.rootKey)
  have hrm := reloc_ptsTo dq (leBytes64 (BitVec.ofNat 64 rs.maxForwardJumps))
  have hrp := reloc_ptsTo dq (leBytes32 rs.previousCounter)
  have hrt := reloc_ptsTo dq pad
  rw [show (keyToBytes32 rs.rootKey).length = 32 by simp [keyToBytes32]] at hrk
  rw [show (leBytes64 (BitVec.ofNat 64 rs.maxForwardJumps)).length = 8 by simp [leBytes64]] at hrm
  rw [show (leBytes32 rs.previousCounter).length = 4 by simp [leBytes32]] at hrp
  rw [hpad] at hrt
  have h176 := reloc_pair (reloc_vecChain block dq (rs.receiverChains.map .ofReceiverChain))
    (reloc_pair (reloc_optSenderChain dq rs.senderChain)
      (reloc_pair hrk (reloc_pair hrm (reloc_pair hrp hrt)))) src dst hdst
  dsimp only at h176
  have heq : ∀ p,
      (VecProtoChainOwn block p dq (rs.receiverChains.map .ofReceiverChain) ∗
        (OptSenderChainAt (p + 24#64) dq rs.senderChain ∗
          (ptsTo ((p + 24#64) + 104#64) dq (keyToBytes32 rs.rootKey) ∗
            (ptsTo (((p + 24#64) + 104#64) + 32#64) dq (leBytes64 (BitVec.ofNat 64 rs.maxForwardJumps)) ∗
              (ptsTo ((((p + 24#64) + 104#64) + 32#64) + 8#64) dq (leBytes32 rs.previousCounter) ∗
                ptsTo (((((p + 24#64) + 104#64) + 32#64) + 8#64) + 4#64) dq pad))))) =
      (VecProtoChainOwn block p dq (rs.receiverChains.map .ofReceiverChain) ∗
        OptSenderChainAt (p + 0x18#64) dq rs.senderChain ∗
        ptsTo (p + 0x80#64) dq (keyToBytes32 rs.rootKey) ∗
        ptsToU64 (p + 0xa0#64) dq (BitVec.ofNat 64 rs.maxForwardJumps) ∗
        ptsToU32 (p + 0xa8#64) dq rs.previousCounter ∗
        ptsTo (p + 0xac#64) dq pad) := by
    intro p; dsimp only [ptsToU64, ptsToU32]
    have h24 : p + 24#64 = p + 0x18#64 := rfl
    have h128 : (p + 24#64) + 104#64 = p + 0x80#64 := by bv_omega
    have h160 : ((p + 24#64) + 104#64) + 32#64 = p + 0xa0#64 := by bv_omega
    have h168 : (((p + 24#64) + 104#64) + 32#64) + 8#64 = p + 0xa8#64 := by bv_omega
    have h172 : ((((p + 24#64) + 104#64) + 32#64) + 8#64) + 4#64 = p + 0xac#64 := by bv_omega
    rw [h172, h168, h160, h128, h24]
  rw [← heq src]
  refine Entails.trans h176 (sepExists_mono fun raw => sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  rw [pure_eq_emp ⟨hdst, hpad⟩, emp_sepConj, ← heq dst]; exact sepImp_mp _ _

theorem reloc_tripleRatchet (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (tr : TripleRatchet (List (BitVec 8))) :
    RelocAt (fun p => TripleRatchetOwn block p dq tr) dq 264 := by
  have h264 := reloc_pure (reloc_pair (reloc_ratchetState block dq tr.ratchet)
    (reloc_pair (reloc_vecU8 block dq tr.pqrState)
      (reloc_pair (reloc_publicKey dq tr.localIdentityKey.publicKey)
        (reloc_publicKey dq tr.remoteIdentityKey.publicKey))))
  refine reloc_congr (fun p => ?_) h264
  dsimp only [TripleRatchetOwn, IdentityKeyAt]
  have h200 : (p + 0xb0#64) + 24#64 = p + 0xc8#64 := by bv_omega
  have h232 : (p + 0xc8#64) + 32#64 = p + 0xe8#64 := by bv_omega
  simp only [Nat.reduceAdd, h200, h232]

theorem reloc_speValOwn (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (rv : SpeRuntimeVal) :
    RelocAt (fun p => SignalProtocolErrorValOwn block p dq rv) dq 48 := by
  cases rv with
  | copy tag pl40 =>
    intro src dst hdst; dsimp only [SignalProtocolErrorValOwn]
    refine pure_sepConj_elim_left fun ⟨_, htag, hlen⟩ => ?_
    let w := speTagBaseWord + BitVec.ofNat 64 tag
    have hrw := reloc_ptsTo dq (leBytes64 w)
    have hrp := reloc_ptsTo dq pl40
    rw [show (leBytes64 w).length = 8 by simp [leBytes64]] at hrw
    rw [hlen] at hrp
    have h48 := reloc_pair hrw hrp src dst hdst; dsimp only at h48
    refine Entails.trans h48 (sepExists_mono fun raw => sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
    rw [pure_eq_emp ⟨hdst, htag, hlen⟩, emp_sepConj]; exact sepImp_mp _ _
  | withString tag strBs tail16 =>
    intro src dst hdst; dsimp only [SignalProtocolErrorValOwn]
    refine pure_sepConj_elim_left fun ⟨_, htag, hlen⟩ => ?_
    let w := speTagBaseWord + BitVec.ofNat 64 tag
    have hrw := reloc_ptsTo dq (leBytes64 w)
    have hrt := reloc_ptsTo dq tail16
    rw [show (leBytes64 w).length = 8 by simp [leBytes64]] at hrw
    rw [hlen] at hrt
    have h48 := reloc_pair hrw (reloc_pair (reloc_vecU8 block dq strBs) hrt) src dst hdst
    dsimp only at h48
    have heq : ∀ p,
        (ptsTo p dq (leBytes64 w) ∗ (RustVecU8Own block (p + 8#64) dq strBs ∗
          ptsTo ((p + 8#64) + 24#64) dq tail16)) =
        (ptsToU64 p dq w ∗ RustVecU8Own block (p + 8#64) dq strBs ∗ ptsTo (p + 32#64) dq tail16) := by
      intro p; dsimp only [ptsToU64]
      have ha : (p + 8#64) + 24#64 = p + 32#64 := by bv_omega
      rw [ha]
    rw [← heq src]
    refine Entails.trans h48 (sepExists_mono fun raw => sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
    rw [pure_eq_emp ⟨hdst, htag, hlen⟩, emp_sepConj, ← heq dst]; exact sepImp_mp _ _
  | sessionNotFound opt tail =>
    cases opt with
    | none =>
      intro src dst hdst; dsimp only [SignalProtocolErrorValOwn]
      refine pure_sepConj_elim_left fun ⟨_, hlen⟩ => ?_
      have hrw := reloc_ptsTo dq (leBytes64 vecNoneNicheWord)
      have hrt := reloc_ptsTo dq tail
      rw [show (leBytes64 vecNoneNicheWord).length = 8 by simp [leBytes64]] at hrw
      rw [hlen] at hrt
      have h48 := reloc_pair hrw hrt src dst hdst; dsimp only at h48
      refine Entails.trans h48 (sepExists_mono fun raw => sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
      rw [pure_eq_emp ⟨hdst, hlen⟩, emp_sepConj]; exact sepImp_mp _ _
    | some nameBs =>
      intro src dst hdst; dsimp only [SignalProtocolErrorValOwn]
      refine pure_sepConj_elim_left fun ⟨_, hlen⟩ => ?_
      have hrt := reloc_ptsTo dq tail
      rw [hlen] at hrt
      have h48 := reloc_pair (reloc_vecU8 block dq nameBs) hrt src dst hdst; dsimp only at h48
      refine Entails.trans h48 (sepExists_mono fun raw => sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
      rw [pure_eq_emp ⟨hdst, hlen⟩, emp_sepConj]; exact sepImp_mp _ _

theorem reloc_speAnyOwn (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    RelocAt (fun p => SignalProtocolErrorAnyOwn block p dq) dq 48 :=
  reloc_exists (reloc_speValOwn block dq)

theorem reloc_speOwn (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (err : SignalProtocolError) :
    RelocAt (fun p => SignalProtocolErrorOwn block p dq err) dq 48 := by
  refine reloc_exists fun rv => ?_
  intro src dst hdst; dsimp only
  refine pure_sepConj_elim_left fun hm => ?_
  refine Entails.trans (reloc_speValOwn block dq rv src dst hdst)
    (sepExists_mono fun raw => sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  rw [pure_eq_emp hm, emp_sepConj]; exact sepImp_mp _ _

theorem reaches_forget_speOwn {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {ptr : BitVec 64} {err : SignalProtocolError}
    {P Rest : SepProp} {post : BitVec 64 → SepProp}
    (hbnd : ptr.toNat + 48 ≤ 2 ^ 64)
    (hperm : P ⊢ SignalProtocolErrorOwn block ptr .full err ∗ Rest)
    (hk : Reaches onExit pc (ptsToUninit ptr 48 ∗ Rest) post) :
    Reaches onExit pc P post :=
  reaches_forget_reloc (reloc_speOwn block .full err) ptr hbnd hperm hk

end LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0
