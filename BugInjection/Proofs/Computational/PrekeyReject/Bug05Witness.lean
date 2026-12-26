/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.PrekeyReject.BaseFixture
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.Pqxdh1a
import LibsignalBinary.Proofs.Cli.MainBridge3
import LibsignalBinary.Proofs.Cli.MainBridge5
import LibsignalBinary.Proofs.Cli.MainBridge8

/-!
# Image-Free Computational Witness for `Natural/Bug05` (`natural-05-kem-ciphertext-prefix-slice`)

Defines the mutated Bob PQXDH precondition/evaluator (`bug05BobPreDecapsOk`,
`bug05BobPre`, `bug05BobEval`) reflecting `kem::Ciphertext::deserialize`'s
prefix-slice bug (`value.len() < ct_len + 1` and `&value[1..=ct_len]`), together
with a concrete 1,570-byte `kyber_ciphertext` frame (`bug05Body`, trailing `0x42`):
- Clause 6 (`PksmRejectedAt prekeyStB bug05Body`): `pksmParse bug05Body = some bug05Pm`
  with `pkToE? bug05Pm = none` (1,570 B ≠ 1,569 B) and `prekeyStB.session = none`,
  so clean `libsignal-cli` must exit `1`.
- Mutant `Natural/Bug05`: slices `take 1569` = canonical `kyberKey`, initializes
  the identical Bob session `prekeyBobSd`, decrypts `prekeySm`, and exits `0`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.PrekeyReject.Bug05Witness

open Arm64 (FS_SAFE_MAX_FILESIZE FsEntry FsPath FsTree)
open Arm64.Process (bytesOfString initFsState)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  IdentityKey KeyPair PrivateKey PublicKey SignalProtocolError currentVersion
  versionByte
)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalTripleRatchetRepr (serviceIdParse uuidTryParse)
open CryptoVerification.E2E (
  acceptInput djbKey encodeRecordUnderExtras keyPairOf kyberKey modelPrims
  wirePrekey
)
open CryptoVerification.SignalSession (
  Cmd PksmRejectedAt cliProcessInputs filesOf partyAddress pkToE? pkVecTag?
  pksmParse pqRecvInputs realCrypto realPEParams realPqxdhPrims stdinCapBytes
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  pqxdhAcceptEval pqxdhBobEval pqxdhBobPreDecapsOk
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor addrOfParty pqInputsFor pqRecvInputsFor_partyAddress
  pqxdhPartyInSpecDomainFor_partyAddress_iff validAddressPair_partyAddress
  validCliAddress_partyAddress
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (isSameAccountBool kemKeyPairOpt)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (curveKeyPairDecode)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  baseKeysSuffixBytes evalLoadSession evalMarkKyberUsed evalPeerIdentity
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (addressTextBytes decimalBytes)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmModelOps)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  SessionTargetReady handshakeDecPrekeyDom handshakeDecPrekeyEval
  handshakeProcessPrekeyEval
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (evalTryDecryptWithState)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps cliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (cliProtocolOpsWith)
open LibsignalBinary.Proofs.Cli.LinkPureLaws (cliProtocolFullLawsFor_holds)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  isSameAccountBool_validPair serviceIdParse_validCliName
  validCliAddress_of_pair
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  dirValidRead_pqInputsFor spkFileBounded_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  commit_prekey_recv_fsView_for evalLoadSession_pqInputsFor
  evalMarkKyberUsed_pqInputsFor ext_dirValidRead_nil ext_spkFileBounded_nil
  pksmParse_bounds storesEval_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecEval cliExecPre cliExec_valid_of_run cmdEffInput cmdIsSend cmdToCallVal
  cmdWithinStdinCap sessionTargetReady_of_bobInit_for
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cliRunDom cliRunEval)
open BugInjection.Proofs.Computational.SynOpk.RecvRefute (dummyUnreachedPrims)
open BugInjection.Proofs.Computational.SynOpk.PromotedFixture (
  klrPub klrSec meB spkPriv
)
open BugInjection.Proofs.Computational.SynOpk.Ops (
  aesCbcEncrypt_len_1 mkSynOpkHops spqrRecvGtDom synOpkProtocolOps
)
open BugInjection.Proofs.Computational.SynOpk.Bug04Witness (
  bug04BasePub bug04KlrRec bug04KlrSec_terminates bug04Pt
)
open BugInjection.Proofs.Computational.PrekeyReject.BaseFixture (
  curveKeyPairDecode_spkPriv kemKeyPairOpt_klr prekeyBobSd prekeyBodyWith
  prekeyCt prekeyDk prekeyGB' prekeyGB0 prekeyKSec prekeyMsg prekeyMsgHdr
  prekeyPmWith prekeyPqr0 prekeySd'' prekeySm prekeySm_serialized_len_le
  prekeyStB prekeyStB_in_domain prekeyXB' prekey_acceptKeys_eq
  prekey_evalTryDecrypt_ok prekey_markKyberUsed_eq prekey_sessEnc_and_bounded
  prekeyBodyWith_stdin_cap pksmParse_prekeyBodyWith
)

/-! ## 1. Mutated Bob PQXDH Operations for `Natural/Bug05` -/

/-- Pre-decapsulation guard for `Natural/Bug05`: matches the prefix-slice check
`ctBs.length ≥ 1569` and validates the 1,569-byte prefix. -/
@[expose] def bug05BobPreDecapsOk
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) : Bool :=
  pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk (ctBs.take 1569) ourOpkKp &&
  decide (1569 ≤ ctBs.length)

/-- Narrow happy-path domain for `Natural/Bug05`'s mutated `initialize_bob_session`
(`ctBs.length = 1570`, `ourOpkKp = none`, valid 1,569-byte prefix). -/
@[expose] def bug05BobPre
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) : Prop :=
  ctBs.length = 1570 ∧
  ourOpkKp = none ∧
  pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk (ctBs.take 1569) none = true

/-- Pure mutated `initialize_bob_session` evaluator for `Natural/Bug05`:
slices `ctBs.take 1569` before delegating to clean `cliProtocolOps.bobEval`. -/
@[expose] noncomputable def bug05BobEval
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) (ourRatchetKp : KeyPair) :
    Except SignalProtocolError ProtoSessionData :=
  cliProtocolOps.bobEval ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec
    (ctBs.take 1569) ourOpkKp selfSess ourRatchetKp

/-- `CliProtocolModelOps` for `Natural/Bug05`. -/
@[expose] noncomputable def bug05Pops : CliProtocolModelOps :=
  { cliProtocolOpsWith False True spqrRecvGtDom
      (bobPre := bug05BobPre) (bobEval := bug05BobEval) with
    bobPreDecapsOk := bug05BobPreDecapsOk }

private theorem bug05Pops_promoteMatch :
    bug05Pops.promoteMatch = cliProtocolOps.promoteMatch := rfl

private theorem bug05Pops_promoteMatchingBounded :
    bug05Pops.promoteMatchingBounded = cliProtocolOps.promoteMatchingBounded := rfl

private theorem bug05Pops_promotePrev :
    bug05Pops.promotePrev = cliProtocolOps.promotePrev := rfl

private theorem bug05Pops_bobEval :
    bug05Pops.bobEval = bug05BobEval := rfl

private theorem bug05Pops_tryDecryptPred :
    bug05Pops.tryDecryptPred = cliProtocolOps.tryDecryptPred := rfl

private theorem bug05Pops_allowSetSessionState :
    bug05Pops.allowSetSessionState = cliProtocolOps.allowSetSessionState := rfl

private theorem bug05Pops_trExtract :
    bug05Pops.trExtract = cliProtocolOps.trExtract := rfl

private theorem bug05Pops_trPqrValid :
    bug05Pops.trPqrValid = cliProtocolOps.trPqrValid := rfl

private theorem bug05Pops_consumeMkDom :
    bug05Pops.consumeMkDom = cliProtocolOps.consumeMkDom := rfl

private theorem bug05Pops_allowSignalMsgVerifyMac :
    bug05Pops.allowSignalMsgVerifyMac = cliProtocolOps.allowSignalMsgVerifyMac := rfl

private theorem bug05Pops_allowAllocFormat :
    bug05Pops.allowAllocFormat = cliProtocolOps.allowAllocFormat := rfl

private theorem bug05Pops_allowConsumeMk :
    bug05Pops.allowConsumeMk = cliProtocolOps.allowConsumeMk := rfl

private theorem bug05Pops_spqrRecvTerminates :
    bug05Pops.spqrRecvTerminates = spqrRecvGtDom := rfl

private theorem bug05Pops_createChainEval :
    bug05Pops.createChainEval = cliProtocolOps.createChainEval := rfl

private theorem bug05Pops_dhRatchetEvict :
    bug05Pops.dhRatchetEvict = cliProtocolOps.dhRatchetEvict := rfl

private theorem bug05Pops_evalDhRatchetStep
    (rs : CryptoGames.LibsignalSession.RatchetState) (ek : PublicKey) (tape : List (BitVec 8)) :
    LibsignalBinary.Proofs.Cli.RatchetDefs.evalDhRatchetStep bug05Pops rs ek tape =
      LibsignalBinary.Proofs.Cli.RatchetDefs.evalDhRatchetStep cliProtocolOps rs ek tape := by
  unfold LibsignalBinary.Proofs.Cli.RatchetDefs.evalDhRatchetStep
  rw [bug05Pops_createChainEval, bug05Pops_dhRatchetEvict]

private theorem evalTryDecryptWithState_bug05Pops
    (F : CryptoGames.LibsignalSession.ShaCompress) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (sd : ProtoSessionData) (sm : CryptoGames.LibsignalSession.SignalMessage)
    (msgType : CryptoGames.LibsignalSession.MessageType)
    (rName : List (BitVec 8)) (rDev32 : BitVec 32)
    (lName : List (BitVec 8)) (lDev32 : BitVec 32) (tape : List (BitVec 8)) :
    evalTryDecryptWithState F K bug05Pops sd sm msgType rName rDev32 lName lDev32 tape =
      evalTryDecryptWithState F K synOpkProtocolOps sd sm msgType rName rDev32 lName lDev32 tape :=
  rfl

private theorem evalTryDecryptWithState_bug05Pops_cli
    (F : CryptoGames.LibsignalSession.ShaCompress) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (sd : ProtoSessionData) (sm : CryptoGames.LibsignalSession.SignalMessage)
    (msgType : CryptoGames.LibsignalSession.MessageType)
    (rName : List (BitVec 8)) (rDev32 : BitVec 32)
    (lName : List (BitVec 8)) (lDev32 : BitVec 32) (tape : List (BitVec 8)) :
    evalTryDecryptWithState F K bug05Pops sd sm msgType rName rDev32 lName lDev32 tape =
      evalTryDecryptWithState F K cliProtocolOps sd sm msgType rName rDev32 lName lDev32 tape :=
  (evalTryDecryptWithState_bug05Pops F K sd sm msgType rName rDev32 lName lDev32 tape).trans
    (BugInjection.Proofs.Computational.SynOpk.Ops.evalTryDecryptWithState_synOpk
      F K sd sm msgType rName rDev32 lName lDev32 tape)

/-- Whole-CLI HRM model operations for `Natural/Bug05`. -/
@[expose] noncomputable def bug05Hops : CliHrmModelOps :=
  mkSynOpkHops
    (handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K bug05Pops cliStoresSpqrOps)
    (handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K bug05Pops cliStoresSpqrOps)

/-! ## 2. Concrete 1,570-Byte Kyber Ciphertext Witness & Clause-6 Rejection -/

/-- `1,570`-byte `kyber_ciphertext` (`0x08 ‖ 0x00^1568 ‖ 0x42`). -/
@[expose] def bug05CtBs : List (BitVec 8) :=
  kyberKey (List.Vector.replicate 1568 0#8) ++ [0x42#8]

theorem bug05CtBs_length : bug05CtBs.length = 1570 := by
  simp [bug05CtBs, kyberKey]

theorem bug05CtBs_take_1569 :
    bug05CtBs.take 1569 = kyberKey (List.Vector.replicate 1568 0#8) := by
  unfold bug05CtBs
  have hlen : (kyberKey (List.Vector.replicate 1568 0#8)).length = 1569 := by
    simp [kyberKey]
  rw [List.take_left' hlen]

/-- Malformed v4 `PreKeySignalMessage` body carrying `bug05CtBs` (1,570 B). -/
@[expose] noncomputable def bug05Body : List (BitVec 8) :=
  prekeyBodyWith (versionByte currentVersion) bug05CtBs

/-- Parsed `PreKeySignalMessage` for `bug05Body`. -/
@[expose] noncomputable def bug05Pm : PreKeySignalMessage :=
  prekeyPmWith (versionByte currentVersion) bug05CtBs

theorem bug05Body_parse : pksmParse bug05Body = some bug05Pm :=
  pksmParse_prekeyBodyWith (versionByte currentVersion) bug05CtBs (by decide)
    (by rw [bug05CtBs_length]; decide)

theorem bug05Body_stdin_cap : (wirePrekey :: bug05Body).length ≤ stdinCapBytes :=
  prekeyBodyWith_stdin_cap (versionByte currentVersion) bug05CtBs
    (by rw [bug05CtBs_length]; decide)

/-- `bug05Body` is rejected under Clause 6 at `prekeyStB` (`pkToE? bug05Pm = none`
because `bug05CtBs` has `1,569` payload bytes after `0x08`, not `1,568`). -/
theorem bug05_pksm_rejected : PksmRejectedAt prekeyStB bug05Body := by
  refine Or.inr ⟨bug05Pm, bug05Body_parse, ?_, fun x g h => by simp [prekeyStB] at h⟩
  unfold pkToE? bug05Pm prekeyPmWith pkVecTag? bug05CtBs kyberKey
  have hv4 : versionByte currentVersion >>> 4 = 4#8 := by decide
  rw [hv4]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, List.cons_append]
  simp

/-! ## 3. Pure Execution & Refutation Witness (`cliExecPre` ∧ exit `0 ≠ 1`) -/

private theorem pqxdhBobPreDecapsOk_of_bobEval_ok
    {ourIk : IdentityKey} {ourIdSk : PrivateKey} {ourSpkKp : KeyPair}
    {theirIk : IdentityKey} {theirEk : PublicKey}
    {kpkPub kpkSec ctBs : List (BitVec 8)} {selfSess : Bool} {rKp : KeyPair}
    {sd : ProtoSessionData}
    (h : cliProtocolOps.bobEval ourIk ourIdSk ourSpkKp theirIk theirEk
      kpkPub kpkSec ctBs none selfSess rKp = .ok sd) :
    pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs none = true := by
  dsimp only [cliProtocolOps, pqxdhBobEval] at h
  rcases hacc : pqxdhAcceptEval realCrypto.F CryptoGames.MLKEM.kyber1024Decaps
      ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs none with err | ⟨rk, ck, pqr⟩
  · rw [hacc] at h; cases h
  · unfold pqxdhAcceptEval at hacc
    unfold pqxdhBobPreDecapsOk
    dsimp only at hacc ⊢
    simp only [bne] at hacc ⊢
    generalize LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.publicKeyIsCanonicalPure theirEk = c at hacc ⊢
    cases c; · simp at hacc
    generalize ((CryptoGames.RFC7748.x25519Ref ourSpkKp.privateKey.bytes
      theirIk.publicKey.bytes).toList == List.replicate 32 0#8) = d1 at hacc ⊢
    cases d1; swap; · simp at hacc
    generalize ((CryptoGames.RFC7748.x25519Ref ourIdSk.bytes
      theirEk.bytes).toList == List.replicate 32 0#8) = d2 at hacc ⊢
    cases d2; swap; · simp at hacc
    generalize ((CryptoGames.RFC7748.x25519Ref ourSpkKp.privateKey.bytes
      theirEk.bytes).toList == List.replicate 32 0#8) = d3 at hacc ⊢
    cases d3; swap; · simp at hacc
    rcases ctBs with _ | ⟨b0, ctRest⟩
    · simp at hacc
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hacc
    rw [show ((b0 :: ctRest).head? == some 8#8) = (b0 == 8#8) from rfl]
    cases hb : (b0 == 8#8)
    · simp [hb] at hacc
    cases hl : ((b0 :: ctRest).length == 1569)
    · rw [List.length_cons] at hl; simp [hb, hl] at hacc
    rfl

private theorem sessionTargetReady_to_bug05Pops
    {sd : ProtoSessionData} {pm1 pm2 : PreKeySignalMessage}
    {rName lName tape : List (BitVec 8)} {rDev lDev : BitVec 8}
    (h1 : SessionTargetReady realCrypto.F realPqxdhPrims.K cliProtocolOps
      sd pm1 rName rDev lName lDev tape)
    (hmsg : pm2.message = pm1.message)
    (hterm : ∀ selfS tr, cliProtocolOps.trExtract sd selfS = .ok tr →
      spqrRecvGtDom tr.pqrState pm2.message.pqRatchet) :
    SessionTargetReady realCrypto.F realPqxdhPrims.K bug05Pops
      sd pm2 rName rDev lName lDev tape := by
  rcases h1 with ⟨hc, hr, hp, hs, htd, hpred, hset, hrc, hpost⟩
  refine ⟨hc, hr, hp, hs, ?_,
    by rw [bug05Pops_tryDecryptPred, hmsg]; exact hpred,
    by rw [bug05Pops_allowSetSessionState]; exact hset,
    by rw [bug05Pops_trExtract]; exact hrc,
    fun pt sd'' hev => by
      rw [evalTryDecryptWithState_bug05Pops_cli, hmsg] at hev
      exact hpost pt sd'' hev⟩
  rcases htd with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, htr⟩
  refine ⟨a1, a2, a3, a4, a5, hmsg ▸ a6, hmsg ▸ a7, hmsg ▸ a8, hmsg ▸ a9, fun selfS tr htr_eq => ?_⟩
  rw [bug05Pops_trExtract] at htr_eq
  rcases htr selfS tr htr_eq with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, _, b11, b12, b13, b14, b15⟩
  refine ⟨b1, b2, b3,
    by rw [bug05Pops_evalDhRatchetStep, hmsg]; exact b4,
    b5,
    by rw [bug05Pops_trPqrValid]; exact b6,
    b7, b8, hmsg ▸ b9,
    Or.inr (by rw [bug05Pops_spqrRecvTerminates]; exact hterm selfS tr htr_eq),
    by rw [bug05Pops_allowSignalMsgVerifyMac]; exact b11,
    by rw [bug05Pops_allowAllocFormat]; exact b12,
    by rw [bug05Pops_allowConsumeMk]; exact b13,
    by rw [bug05Pops_consumeMkDom, hmsg]; exact b14,
    by rw [bug05Pops_evalDhRatchetStep, bug05Pops_consumeMkDom, hmsg]; exact b15⟩

/-- Main image-free refutation witness for `Natural/Bug05`:
`cliExecPre` holds for `bug05Hops` on `prekeyStB` receiving `wirePrekey :: bug05Body`,
and `cliExecEval` exits `0` (refuting Clause 6's required exit `1`). -/
theorem bug05_recv_exec_and_ne :
    let inp := pqRecvInputs realPEParams prekeyStB (wirePrekey :: bug05Body) 0#256
    let fs0 := initFsState (cliProcessInputs inp)
    let cmd := Cmd.recv (partyAddress prekeyStB.party.other)
    cliExecPre (cliRunDom bug05Hops) (cliRunEval bug05Hops) cmd fs0.tree
      (keyToBytes32 0#256) (wirePrekey :: bug05Body) ∧
    cliExecEval (cliRunEval bug05Hops) cmd fs0 (keyToBytes32 0#256)
      (wirePrekey :: bug05Body) ≠ .exited 1 [] (filesOf inp.files) := by
  intro inp fs0 cmd
  have hpair := validAddressPair_partyAddress
  have hdom : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A)
      (partyAddress .B) prekeyStB :=
    (pqxdhPartyInSpecDomainFor_partyAddress_iff).mpr prekeyStB_in_domain
  have hlaws := cliProtocolFullLawsFor_holds
  have hcap : (wirePrekey :: bug05Body).length ≤ stdinCapBytes := bug05Body_stdin_cap
  have hfs0_tree_eq : fs0.tree = (initFsState (cliProcessInputs
      (pqInputsFor realPEParams (partyAddress .A) (partyAddress .B) prekeyStB cmd []
        (keyToBytes32 0#256) (wirePrekey :: bug05Body)))).tree := by
    dsimp only [fs0, inp, cmd]
    rw [← pqRecvInputsFor_partyAddress]
    rfl
  have hfs0_eq : fs0.entries = (initFsState (cliProcessInputs
      (pqInputsFor realPEParams (partyAddress .A) (partyAddress .B) prekeyStB cmd []
        (keyToBytes32 0#256) (wirePrekey :: bug05Body)))).entries :=
    congrArg FsTree.entries hfs0_tree_eq
  set rName := bytesOfString (partyAddress .A).name
  set rDev := BitVec.ofNat 8 (partyAddress .A).device
  set lName := bytesOfString (partyAddress .B).name
  set lDev := BitVec.ofNat 8 (partyAddress .B).device
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := prekeyStB) (cmd := cmd)
    (extra := []) (coins := keyToBytes32 0#256) (stdin := wirePrekey :: bug05Body)
    hpair nofun nofun
  have hspk_b := spkFileBounded_pqInputsFor hpair hdom (cmd := cmd) (extra := [])
    (coins := keyToBytes32 0#256) (stdin := wirePrekey :: bug05Body) nofun nofun
  have hstores := storesEval_pqInputsFor hpair hdom (cmd := cmd) (extra := [])
    (coins := keyToBytes32 0#256) (stdin := wirePrekey :: bug05Body) nofun nofun
  have hload := evalLoadSession_pqInputsFor hlaws hpair hdom (cmd := cmd) (extra := [])
    (coins := keyToBytes32 0#256) (stdin := wirePrekey :: bug05Body) nofun nofun
  have hres_own : LibsignalBinary.Proofs.Cli.MainRunDefs.resolveOwnAddress?
      fs0.entries [] = some (lName, lDev) := by rw [hfs0_eq]; exact hstores.1
  have hload' : evalLoadSession cliStoresSpqrOps.sessDec fs0.entries [] rName rDev =
      some none := by rw [hfs0_eq]; exact hload
  have hpeer' : evalPeerIdentity fs0.entries [] rName = some none := by
    rw [hfs0_eq]; exact hstores.2.2.2.1
  have hacc_inp : acceptInput realPEParams meB prekeyKSec prekeyMsg =
      acceptInput realPEParams meB prekeyKSec prekeyMsgHdr := rfl
  have hacc_pre : SignalPqxdh.Model.acceptKeys (modelPrims dummyUnreachedPrims realPEParams)
      (acceptInput realPEParams meB prekeyKSec prekeyMsg) = some prekeyDk := by
    rw [hacc_inp]; exact prekey_acceptKeys_eq
  have hbob_law := hlaws.bobEval_typed_eq dummyUnreachedPrims .B meB prekeyKSec prekeyMsg
    rfl rfl (by intro _ _ _ h; cases h) rfl
  rw [hacc_pre] at hbob_law
  dsimp only at hbob_law
  obtain ⟨bobSd0, hbob_ev, hbob_sd_eq⟩ := hbob_law
  have hsame : isSameAccountBool ⟨(keyPairOf realCrypto meB.idPriv).publicKey⟩ lName
      bug05Pm.identityKey rName = false := by
    have h1 := isSameAccountBool_validPair hpair .B
      ⟨(keyPairOf realCrypto meB.idPriv).publicKey⟩ ⟨⟨prekeyMsg.idPub⟩⟩
    exact h1
  have hbob_ev_bug05 : bug05BobEval ⟨(keyPairOf realCrypto meB.idPriv).publicKey⟩
      (keyPairOf realCrypto meB.idPriv).privateKey (keyPairOf realCrypto spkPriv)
      bug05Pm.identityKey bug05Pm.baseKey klrPub.toList klrSec.toList bug05CtBs
      none false (keyPairOf realCrypto spkPriv) = .ok bobSd0 := by
    unfold bug05BobEval
    rw [bug05CtBs_take_1569]
    exact hbob_ev
  have hbob_pre_ok : bug05BobPre ⟨(keyPairOf realCrypto meB.idPriv).publicKey⟩
      (keyPairOf realCrypto meB.idPriv).privateKey (keyPairOf realCrypto spkPriv)
      bug05Pm.identityKey bug05Pm.baseKey bug05CtBs none := by
    refine ⟨bug05CtBs_length, rfl, ?_⟩
    rw [bug05CtBs_take_1569]
    exact pqxdhBobPreDecapsOk_of_bobEval_ok hbob_ev
  have hbob_sd_eq' : ({ bobSd0 with
      remoteRegistrationId := bug05Pm.registrationId
      localRegistrationId := meB.regId } : ProtoSessionData) = prekeyBobSd := hbob_sd_eq
  have hproc_res : handshakeProcessPrekeyEval bug05Pops fs0.entries bug05Pm rName lName
      [] [] [] [] [] [] none = some ([], prekeyBobSd, some (1#32, 1#32), none) := by
    unfold handshakeProcessPrekeyEval
    rw [hpeer']; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hpm_eq : bug05Pops.promoteMatch [] none bug05Pm.messageVersion.toNat
        bug05Pm.baseKey.serialize = some (false, [], none) := by
      rw [bug05Pops_promoteMatch]; exact hlaws.promoteMatch_none _ _
    rw [hpm_eq]; dsimp only
    have hv4 : bug05Pm.messageVersion = 4#8 := by decide
    have hne3 : ¬ (bug05Pm.messageVersion == 3#8) = true := by rw [hv4]; decide
    simp only [hne3, Bool.false_eq_true, ↓reduceIte]
    have hspk_eq : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetSignedPreKey
        fs0.entries [] bug05Pm.signedPreKeyId =
        some ⟨1#32, djbKey (keyPairOf realCrypto spkPriv).publicKey.bytes,
          spkPriv.toList, (List.Vector.replicate 64 0#8).toList, 0#64⟩ := by
      rw [hfs0_eq]; exact hstores.2.2.2.2.1 1#32
    rw [hspk_eq]; dsimp only
    rw [curveKeyPairDecode_spkPriv]; dsimp only
    change (match LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetKyberPreKey
        fs0.entries [] [] 1#32 with | none => none | some kpkRec => _) = _
    have hkpk_eq : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetKyberPreKey
        fs0.entries [] [] 1#32 =
        some ⟨1#32, kyberKey klrPub, 0x08#8 :: klrSec.toList,
          (List.Vector.replicate 64 0#8).toList, 0#64⟩ := by
      rw [hfs0_eq]; exact hstores.2.2.2.2.2.2 1#32
    rw [hkpk_eq]; dsimp only
    rw [kemKeyPairOpt_klr]; dsimp only
    have hid_eq : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetIdentityKeyPair
        fs0.entries [] =
        some (⟨(keyPairOf realCrypto meB.idPriv).publicKey⟩,
          (keyPairOf realCrypto meB.idPriv).privateKey) := by
      rw [hfs0_eq]; exact hstores.2.1
    rw [hid_eq]; dsimp only
    have hnopk : bug05Pm.preKeyId = none := rfl
    rw [hnopk]; dsimp only
    rw [hsame, bug05Pops_bobEval]
    rw [hbob_ev_bug05]; dsimp only
    have hreg_eq : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetLocalRegId
        fs0.entries [] = some meB.regId := by
      rw [hfs0_eq]; exact hstores.2.2.1
    rw [hreg_eq]; dsimp only
    rw [hbob_sd_eq', bug05Pops_promotePrev, hlaws.promotePrev_nil_none]
    rfl
  have hcanon_cap : (wirePrekey :: prekeyMsg.bytes).length ≤ stdinCapBytes :=
    prekeyBodyWith_stdin_cap (versionByte currentVersion)
      (kyberKey (List.Vector.replicate 1568 0#8))
      (by simp [kyberKey])
  have hcanon_parse : pksmParse prekeyMsg.bytes =
      some (prekeyPmWith (versionByte currentVersion)
        (kyberKey (List.Vector.replicate 1568 0#8))) :=
    pksmParse_prekeyBodyWith (versionByte currentVersion)
      (kyberKey (List.Vector.replicate 1568 0#8)) (by decide)
      (by simp [kyberKey])
  have hstr_cli := (sessionTargetReady_of_bobInit_for hlaws hpair (st := prekeyStB)
    (k := prekeyKSec) (m := prekeyMsg) (dk := prekeyDk) (body := prekeyMsg.bytes)
    (rc := 0#256) hcanon_cap hcanon_parse).1
  have hstr : SessionTargetReady realCrypto.F realPqxdhPrims.K bug05Pops
      prekeyBobSd bug05Pm rName rDev lName lDev (keyToBytes32 0#256) :=
    sessionTargetReady_to_bug05Pops hstr_cli rfl fun selfS tr htr => by
      obtain ⟨_, hpqr, _, _⟩ := hlaws.trExtract_ok prekeyXB' prekeyGB0 selfS tr htr
      exact ⟨⟨.b2a, prekeyPqr0, by rw [hpqr]; rfl⟩, rfl⟩
  have htd_eval : evalTryDecryptWithState realCrypto.F realPqxdhPrims.K bug05Pops
      prekeyBobSd bug05Pm.message .preKey rName (rDev.zeroExtend 32) lName
      (lDev.zeroExtend 32) (keyToBytes32 0#256) = .ok (bug04Pt, prekeySd'') := by
    rw [evalTryDecryptWithState_bug05Pops]
    exact prekey_evalTryDecrypt_ok
  have hmk_eval := evalMarkKyberUsed_pqInputsFor hpair hdom (cmd := cmd) (extra := [])
    (coins := keyToBytes32 0#256) (stdin := wirePrekey :: bug05Body) nofun nofun
    prekeyMsg rfl
  rw [prekey_markKyberUsed_eq] at hmk_eval
  obtain ⟨hmk_ok, hmk_ch⟩ := hmk_eval
  rcases hmk_ch with ⟨_, hkot_abs, _⟩ |
      ⟨hnot_ot, klr', seen', hlr_eq, hcap_seen, hnot_mem, hmk_ch2⟩
  · simp [prekeyStB] at hkot_abs
  have hmk_res : evalMarkKyberUsed fs0.entries [] [] 1#32 1#32 bug05Pm.baseKey =
      (true, [], [(decimalBytes 1 ++ baseKeysSuffixBytes,
        CryptoVerification.SignalSession.baseKeysBytes
          (seen' ++ [(1#32, bug04BasePub.bytes)]))]) := by
    rw [hfs0_eq]
    change evalMarkKyberUsed _ [] [] prekeyMsg.kpkId prekeyMsg.spkId ⟨prekeyMsg.baseKey⟩ = _
    rcases hres_eq : evalMarkKyberUsed
        (initFsState (cliProcessInputs (pqInputsFor realPEParams (partyAddress .A)
          (partyAddress .B) prekeyStB cmd [] (keyToBytes32 0#256)
          (wirePrekey :: bug05Body)))).entries
        [] [] prekeyMsg.kpkId prekeyMsg.spkId ⟨prekeyMsg.baseKey⟩ with ⟨ok, ot, lr⟩
    rw [hres_eq] at hmk_ok hmk_ch2
    dsimp only at hmk_ok hmk_ch2
    subst hmk_ok
    rcases Prod.mk.inj hmk_ch2 with ⟨rfl, rfl⟩
    rfl
  obtain ⟨hrec_enc, hser_bnd, hrec_len⟩ := prekey_sessEnc_and_bounded
  obtain ⟨_, _, _, h9, hmsg_lt, hct_lt, hpq_lt, hkp_lt⟩ := pksmParse_bounds bug05Body_parse
  have hdom_pk : handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K bug05Pops
      cliStoresSpqrOps fs0.tree bug05Pm rName rDev lName lDev
      [] [] [] [] [] [] [] (keyToBytes32 0#256) := by
    have hp_len (Q : CryptoGames.Party) :
        (bytesOfString (addrOfParty (partyAddress .A) (partyAddress .B) Q).name).length ≤ 8180 := by
      cases Q <;> decide
    have hser_le_cap : bug05Pm.serialized.length ≤ stdinCapBytes := by
      change bug05Body.length ≤ stdinCapBytes
      have := hcap; rw [List.length_cons] at this; omega
    have hcap_val : stdinCapBytes = 1048576 := rfl
    have hmax_req : 1048576 + 4096 ≤ MAX_MALLOC_REQ := by decide
    have hsm_le : bug05Pm.message.serialized.length ≤ 528 := prekeySm_serialized_len_le
    have hct_16 : bug05Pm.message.ciphertext.length = 16 := by
      change prekeyCt.length = 16; unfold prekeyCt bug04Pt
      exact aesCbcEncrypt_len_1 realCrypto.E _ _ 0x42#8
    have hpq_3 : bug05Pm.message.pqRatchet.length = 3 := rfl
    refine ⟨hp_len .A, hp_len .B,
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .A),
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .B),
      by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      fun kp hkp => by
        have hkp' : kp = ⟨1#32, bug05CtBs⟩ := Option.some.inj hkp.symm
        subst hkp'
        dsimp only
        have hl := bug05CtBs_length
        have hmr : 1570 ≤ MAX_MALLOC_REQ := by decide
        exact ⟨by omega, by omega⟩,
      by rw [hfs0_tree_eq]; exact ext_dirValidRead_nil _ _ _ ▸
        hdvr.2.2.2.2.1 (partyAddress .A) (validCliAddress_of_pair hpair .A) [] nofun,
      by rw [hfs0_tree_eq]; exact ext_dirValidRead_nil _ _ _ ▸
        hdvr.2.2.2.1 (partyAddress .A) (validCliAddress_of_pair hpair .A) [] nofun,
      by rw [hfs0_tree_eq]; exact ext_dirValidRead_nil _ _ _ ▸ hdvr.2.1 [] nofun,
      by rw [hfs0_tree_eq]; exact ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.1 [] nofun,
      by rw [hfs0_tree_eq]; exact ext_dirValidRead_nil _ _ _ ▸
        hdvr.2.2.2.2.2.1 bug05Pm.signedPreKeyId [] nofun,
      by rw [show fs0.tree.entries = fs0.entries from rfl, hfs0_eq]; exact (ext_spkFileBounded_nil _ _ _).mpr (hspk_b.1 bug05Pm.signedPreKeyId),
      fun _ h => by simp [bug05Pm, prekeyPmWith] at h,
      fun kp hkp => by
        have hkp' : kp = ⟨1#32, bug05CtBs⟩ := Option.some.inj hkp.symm
        subst hkp'
        exact ⟨by rw [hfs0_tree_eq]; exact ext_dirValidRead_nil _ _ _ ▸
            hdvr.2.2.2.2.2.2.2.1 1#32 [] nofun,
          by rw [show fs0.tree.entries = fs0.entries from rfl, hfs0_eq]; exact (ext_spkFileBounded_nil _ _ _).mpr (hspk_b.2.1 1#32 [] nofun),
          by rw [hfs0_tree_eq]; exact ext_dirValidRead_nil _ _ _ ▸
            hdvr.2.2.2.2.2.2.2.2.1 1#32 [] nofun,
          by rw [show fs0.tree.entries = fs0.entries from rfl, hfs0_eq]; exact (ext_spkFileBounded_nil _ _ _).mpr (hspk_b.2.2 1#32 [] rfl),
          by rw [hfs0_tree_eq]; exact ext_dirValidRead_nil _ _ _ ▸
            hdvr.2.2.2.2.2.2.2.2.2 1#32 [] nofun⟩,
      by decide, by decide, by decide, by decide, by decide,
      fun bs hbs hne => by
        rw [show fs0.tree.entries = fs0.entries from rfl, hfs0_eq] at hbs
        have hnil : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirGetOpt
            (initFsState (cliProcessInputs (pqInputsFor realPEParams (partyAddress .A)
              (partyAddress .B) prekeyStB cmd [] (keyToBytes32 0#256)
              (wirePrekey :: bug05Body)))).entries
            LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.sessionsDirBytes []
            (addressTextBytes rName rDev) = some [] :=
          (LibsignalBinary.Proofs.Cli.MainBridge3.dirGetOpt_pqInputsFor
            hpair hdom (cmd := cmd) (extra := []) (coins := keyToBytes32 0#256)
            (stdin := wirePrekey :: bug05Body) nofun nofun).2.2.2.2.1
        exact False.elim (hne (Option.some.inj (hnil.symm.trans hbs)).symm),
      fun _ _ h => by rw [show fs0.tree.entries = fs0.entries from rfl, hload'] at h; simp at h,
      fun curr hcurr => by
        rcases hcurr with ⟨_, rfl⟩ | ⟨_, h⟩
        · refine ⟨by rw [bug05Pops_promoteMatchingBounded]; exact hlaws.promoteMatchingBounded_nil none hlaws.archiveCurrBounded_none,
            fun matched prev' curr' hm => by
              have hpm_eq : bug05Pops.promoteMatch [] none bug05Pm.messageVersion.toNat
                  bug05Pm.baseKey.serialize = some (false, [], none) := by
                rw [bug05Pops_promoteMatch]; exact hlaws.promoteMatch_none _ _
              rw [hpm_eq, Option.some.injEq] at hm
              rcases Prod.mk.inj hm with ⟨rfl, h2⟩
              rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
              exact ⟨rfl, fun h => False.elim (Bool.noConfusion h), fun _ =>
                ⟨hlaws.archiveCurrBounded_none,
                  by rw [bug05Pops_promotePrev, hlaws.promotePrev_nil_none]; decide,
                  fun _ hb => by rw [bug05Pops_promotePrev, hlaws.promotePrev_nil_none] at hb; cases hb⟩⟩,
            fun prevFinal sd kyberUsedOpt opkUsedOpt hpr => by
              rw [show fs0.tree.entries = fs0.entries from rfl, hproc_res, Option.some.injEq] at hpr
              rcases Prod.mk.inj hpr with ⟨rfl, h2⟩
              rcases Prod.mk.inj h2 with ⟨rfl, _⟩
              exact ⟨hstr, fun pt sd'' htd => by
                rw [htd_eval, LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.ok.injEq] at htd
                rcases Prod.mk.inj htd with ⟨_, rfl⟩
                exact hser_bnd, Or.inl rfl⟩⟩
        · rw [show fs0.tree.entries = fs0.entries from rfl, hload'] at h; simp at h,
      Or.inr fun kp kpkRec kpkPub kpkSec hkp hkrec hkem => by
        have hkp' : kp = ⟨1#32, bug05CtBs⟩ := Option.some.inj hkp.symm
        subst hkp'
        have hkpk_eq : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetKyberPreKey
            fs0.entries [] [] 1#32 =
            some ⟨1#32, kyberKey klrPub, 0x08#8 :: klrSec.toList,
              (List.Vector.replicate 64 0#8).toList, 0#64⟩ := by
          rw [hfs0_eq]; exact hstores.2.2.2.2.2.2 1#32
        rw [show fs0.tree.entries = fs0.entries from rfl, hkpk_eq, Option.some.injEq] at hkrec
        subst hkrec
        rw [kemKeyPairOpt_klr, Option.some.injEq] at hkem
        rcases Prod.mk.inj hkem with ⟨_, rfl⟩
        exact bug04KlrSec_terminates,
      fun ourIk ourIdSk ourSpkKp kp kpkRec kpkPub kpkSec ourOpkKp hid hspk hkp hkrec hkem hopk => by
        have hkp' : kp = ⟨1#32, bug05CtBs⟩ := Option.some.inj hkp.symm
        subst hkp'
        have hid_eq : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetIdentityKeyPair
            fs0.entries [] =
            some (⟨(keyPairOf realCrypto meB.idPriv).publicKey⟩,
              (keyPairOf realCrypto meB.idPriv).privateKey) := by
          rw [hfs0_eq]; exact hstores.2.1
        rw [show fs0.tree.entries = fs0.entries from rfl, hid_eq, Option.some.injEq] at hid
        rcases Prod.mk.inj hid with ⟨rfl, rfl⟩
        rcases hspk with ⟨spkRec, hspk_get, hspk_dec⟩
        have hspk_eq : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetSignedPreKey
            fs0.entries [] bug05Pm.signedPreKeyId =
            some ⟨1#32, djbKey (keyPairOf realCrypto spkPriv).publicKey.bytes,
              spkPriv.toList, (List.Vector.replicate 64 0#8).toList, 0#64⟩ := by
          rw [hfs0_eq]; exact hstores.2.2.2.2.1 1#32
        rw [show fs0.tree.entries = fs0.entries from rfl, hspk_eq, Option.some.injEq] at hspk_get
        subst hspk_get
        rw [curveKeyPairDecode_spkPriv, Except.ok.injEq] at hspk_dec
        subst hspk_dec
        rcases hopk with ⟨_, rfl⟩ | ⟨_, _, _, h, _, _, _⟩
        · exact hbob_pre_ok
        · cases h⟩
  have hev_pk : handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K bug05Pops
      cliStoresSpqrOps fs0.entries bug05Pm rName rDev lName lDev
      [] [] [] [] [] [] [] (keyToBytes32 0#256) =
      .ok (bug04Pt, [], [(rName, bug05Pm.identityKey.publicKey.serialize)], [],
        [(decimalBytes 1 ++ baseKeysSuffixBytes,
          CryptoVerification.SignalSession.baseKeysBytes
            (seen' ++ [(1#32, bug04BasePub.bytes)]))],
        [],
        [(addressTextBytes rName rDev,
          encodeRecordUnderExtras (fun _ => prekeyXB') prekeyGB')]) := by
    unfold handshakeDecPrekeyEval
    rw [hload']; dsimp only
    rw [hproc_res]; dsimp only
    rw [htd_eval]; dsimp only
    rw [hmk_res]; simp only [↓reduceIte]
    rw [hrec_enc]
    rfl
  set stB1 := { prekeyStB with
    kyberLastResort := [(1#32, bug04KlrRec, [(1#32, bug04BasePub.bytes)])] }
  have hcom_bug := commit_prekey_recv_fsView_for (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := prekeyStB) (st1 := stB1)
    (coins := keyToBytes32 0#256) (stdin := wirePrekey :: bug05Body)
    (m := prekeyMsg) (cOt := [])
    (cLr := [(decimalBytes 1 ++ baseKeysSuffixBytes,
      CryptoVerification.SignalSession.baseKeysBytes
        (seen' ++ [(1#32, bug04BasePub.bytes)]))])
    (idA := bug05Pm.identityKey) (x' := prekeyXB') (g' := prekeyGB')
    (serBs := encodeRecordUnderExtras (fun _ => prekeyXB') prekeyGB')
    hpair hdom prekey_markKyberUsed_eq
    (Or.inr ⟨hnot_ot, klr', seen', hlr_eq, hcap_seen, hnot_mem, rfl⟩)
    nofun (by unfold FS_SAFE_MAX_FILESIZE; omega)
  have hrun_dom : cliRunDom bug05Hops fs0.tree (cmdToCallVal cmd rName rDev) {}
      (cmdEffInput cmd (wirePrekey :: bug05Body)) (keyToBytes32 0#256) := by
    dsimp only [cliRunDom, cmdToCallVal, cmdEffInput, cmd, wirePrekey, bug05Hops,
      mkSynOpkHops]
    rw [show fs0.tree.entries = fs0.entries from rfl, hres_own]
    refine ⟨by rw [hfs0_tree_eq]; exact hdvr.1 [] nofun, fun pm' hpm' => ?_⟩
    rw [bug05Body_parse] at hpm'; injection hpm' with hEq; subst hEq; exact hdom_pk
  have hrun_ev : cliRunEval bug05Hops fs0.entries (cmdToCallVal cmd rName rDev) {}
      (cmdEffInput cmd (wirePrekey :: bug05Body)) (keyToBytes32 0#256) =
      .ok ({ identityOwn := [],
             identityPeers := [(rName, bug05Pm.identityKey.publicKey.serialize)],
             signed := [], kyberOneTime := [],
             kyberLastResort := [(decimalBytes 1 ++ baseKeysSuffixBytes,
               CryptoVerification.SignalSession.baseKeysBytes
                 (seen' ++ [(1#32, bug04BasePub.bytes)]))],
             oneTime := [],
             sessions := [(addressTextBytes rName rDev,
               encodeRecordUnderExtras (fun _ => prekeyXB') prekeyGB')],
             pubDir := [] }, bug04Pt) := by
    dsimp only [cliRunEval, cmdToCallVal, cmdEffInput, cmd, wirePrekey, bug05Hops,
      mkSynOpkHops]
    rw [hres_own]; dsimp only
    change (match pksmParse bug05Body with | none => _ | some pm => _) = _
    rw [bug05Body_parse]; dsimp only; rw [hev_pk]
  have hfile_cap : FILE_CAP = 2097152 := rfl
  have hstdin_cap : LibsignalBinary.Proofs.Cli.IoDefs.STDIN_CAP = stdinCapBytes := rfl
  obtain ⟨hpre, hev⟩ := cliExec_valid_of_run
    (rd := cliRunDom bug05Hops) (re := cliRunEval bug05Hops)
    cmd (partyAddress .A) fs0 (keyToBytes32 0#256) (wirePrekey :: bug05Body)
    (validCliAddress_of_pair hpair .A) rfl
    (by simp [keyToBytes32, hfile_cap])
    (by dsimp only [cmdWithinStdinCap, cmd]; rw [hstdin_cap]; exact decide_eq_true hcap)
    (by simp [cmd, cmdIsSend])
    hrun_dom
    (fun st' out hok => by
      rw [hrun_ev] at hok; injection hok with hp'
      rcases Prod.mk.inj hp' with ⟨rfl, _⟩
      rw [hfs0_tree_eq]; exact hcom_bug.1)
  refine ⟨hpre, ?_⟩
  rw [hev, hrun_ev]
  intro h; cases h

end BugInjection.Proofs.Computational.PrekeyReject.Bug05Witness
