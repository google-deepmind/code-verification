/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.Tier1b.RoundtripRefute
public import LibsignalBinary.Proofs.Cli.MainBridge8 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPureLaws -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExec -- proof-setup: allow-public-import
import Computational.Specifications.LibsignalCli.RealUnreachedPrims
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Correctness.Crypto
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.LibsignalCli.ConcreteX25519Pow8
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims
import Computational.Proofs.LibsignalCli.PqFirstMessageSpqr
import Computational.Proofs.E2E.Pqxdh.FirstMessageRoundtrip
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Defs
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.TightSize
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.TopSend
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.ChainSmall
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.BraidCodec
import LibsignalBinary.Proofs.SpqrV1Sync.Codec.PbState
import LibsignalBinary.Proofs.SpqrV1Sync.ChainSync
import LibsignalBinary.Proofs.Cli.StoresDefs

/-!
# Image-Free Computational Witness for `Synthetic/Bug17` (`synthetic-pre-abort-stdout-exfil`)

Constructs a domain-valid post-`init` + 1-`send` initiator `PqParty` (`bug17StA2`), 1-byte
plaintext `bug17Plaintext = [0x41#8]`, and 64-byte all-zero send seed `bug17SendSeed`, proving
completely symbolically (zero `rfl_kernel`, zero ML-KEM evaluation, zero `Symbolic.*` imports):
1. `bug17_stA2_in_domain`: `PqxdhPartyInSpecDomain realPEParams bug17StA2`.
2. `bug17_spqr_send_no_mlkem`: `bug17StA2`'s SPQR V1 state decodes uniquely to `.keysSampled`,
   so neither `.keysUnsampled` nor `.headerReceived` is entered — `spqr::send` performs ZERO
   ML-KEM calls and `SpqrSendSampleNttTerminates` holds vacuously.
3. `bug17_send_exec`: `cliExecPre` holds on `bug17SendInp` for clean `bug17Hops`, `cliRunEval`
   succeeds with committed stores `st'` and output `wire2`, and `"identity-key-pair"` remains
   readable in `commitStoresEntries fs0.entries st'` with length `≤ FILE_CAP` for `Bug17`'s
   pre-abort exfiltration path.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.Tier1b.Bug17Witness

open Arm64 (FsEntry FsPath ancestorWalkErrno? normalizePath)
open Arm64.Process (bytesOfString initFsState)
open AtomSep (cStringOfBytes)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.RFC7748 (x25519Dh x25519EncPt x25519EncT)
open CryptoGames.LibsignalSession (
  Crypto GhostState IdentityKey KeyPair Mut OutgoingTripleRatchet PublicKey
  SessionState ShaCompress SignalMessage currentVersion initializeInitiatorSession
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (
  Authenticator Chunk Direction GF16 MlKem Point PolyEncoder States Version
  initInner spqrAuthApi spqrDeps spqrHkdfWith spqrPolyApi spqrV1 spqrV1Init
  spqrV1InitialStateFor spqrV1_eq toSpqrModel
)
open CryptoVerification.SpqrV1Sync.ChainSync (
  ChainOk chainFromVN_ok chainOk_congr sendKey_ok
)
open CryptoVerification.SpqrV1Sync.SendTotal (
  st_bCodec st_bInit_tight st_bSendClosed_tight st_recvSmallSend_tight st_recvSmallVN_tight
  tsnd_messageKeyToSalt_keyAt tsnd_sendAfterStates_ok tsnd_send_addEpoch
)
open CryptoVerification.SpqrV1Sync.TopSync (
  chainFromVN_fresh chainFromVN_sendPrevNil decodeState_topBytes sendKey_sendPrevNil
  send_facts send_topBytes topBytes topPb vnOf
)
open CryptoVerification.E2E (
  Bytes LocalIdentity PEParams PreKeyBundleFields RecordExtras
  ResponderPreKeySecrets UnreachedPqxdhPrimitives djbKey honestBundle
  initiateInput initiateKemCoins initiateState initiateTapeLen
  initiatorRecordExtras keyPairOf kyberKey modelPrims ofU8 pqxdhSpqrSession
  realUnreachedPrims rootCreateChain_honest serializedPartyAddresses toU8 u8Vec vecU8
)
open CryptoVerification.SignalSession (
  Cmd Inputs PqParty PqxdhPartyInSpecDomain cliProcessInputs fileCapBytes
  maxPlaintextBytes partyAddress pqSendInputs realCrypto realPEParams realPqxdhPrims
)
open CryptoVerification.SignalSession.FirstMessage (
  spqrPq_sendPanics_false_of_send_some
)
open CryptoGames.LibsignalSM.Proofs.Correctness (
  KeyPair_generate_publicKey dh_base_ne_zero encT_injective
)
open Computational.Proofs.LibsignalCli.ConcreteX25519Group (
  x25519Dh_inj x25519Dh_zero x25519RealizesDh_realCrypto
)
open Computational.Proofs.LibsignalCli.ConcreteX25519Pow8 (realX25519_canon_base)
open Computational.Proofs.LibsignalCli.ConcreteX25519Prims (
  realScalarAdd_len realXeddsaSign_correct
)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (
  TopStateTightW TopWitness topStateTightW_length_le topStateTight_length_le topStateTight_send
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.PoolAlloc3 (PoolSerializeBounded)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (PoolDeserializeBounded)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (sessEnc)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (sessDec)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps coinsTapePad)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (StoresState addressTextBytes)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (
  SignalMessageBuilder SpqrSendMlKemOk otrEncryptPureWith
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (SpqrSendSampleNttTerminates)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmModelOps)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  ratchetEncDom ratchetEncEval ratchetEncFinish
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt (ratchetEncFullDom)
open LibsignalBinary.Proofs.Cli.MainDeps (concreteStoresSpqrOps hrmStackMax)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cliRunDom cliRunEval cmSerializedLen)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  CommitStoresValid commitDirChanges commitStoresEntries
)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  reachPqFor_topStateTight serviceIdParse_validCliName validCliAddress_of_pair
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  dirValidRead_pqInputsFor reachPqFor_encodeRecord_le_1209331_of_eq
  reachPqFor_session_clone_bounds sessionDataBounded_of_parts
  sessionDataParts_applyOtrProto sessionDataParts_reachPqFor
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  commit_peer_session_fsView_for evalLoadSession_pqInputsFor ext_dirValidRead_nil
  prostKey_len_one prostVarint_eq_encodeVarint prostVarint_len_one
  sendPanicsB_eq_sendPanicsPureB send_fst_coinsTapePad_64 storesEval_pqInputsFor
  varintAux_len_le
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecPre cliExec_valid_of_run cmdToCallVal concreteHrmModelOps
  defaultHrmModelOps reachPqFor_senderChainClamped sessDeserBounded_pqInputsFor
  signalMessage_new_len_le
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor ReachablePqxdhSessionFor addrOfParty
  pqSendInputsFor_partyAddress pqxdhPartyInSpecDomainFor_partyAddress_iff
  reachablePqxdhSessionFor_partyAddress_iff validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliAddEpochMaxPhys cliAddEpochMaxSlots cliCallocStack cliDecodeMaxPhys cliDecodeMaxSlots
  cliHookStack cliKeyCodecPhys cliKeyCodecSlots cliProtocolOps cliSessCodecPhys
  cliSessCodecSlots cliSpqrSendBudgets
)
open LibsignalBinary.Proofs.Cli.LinkPureLaws (cliProtocolFullLawsFor_holds)
open LibsignalBinary.Proofs.Cli.Spec (pqSessionOf)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  identitiesDirBytes sessionsDirBytes
)

/-! ## 1. Clean `Bug17` Model Ops (Zero `SampleNTT` Excuses, Clean `SignalMessage.new`) -/

/-- Clean `SignalMessage::new` builder matching stock `libsignal_cli::run`. -/
@[expose] def bug17SignalMessageNew (F : ShaCompress) : SignalMessageBuilder :=
  fun ver macKey serializedAddrs srk counter prevCounter ct localIk remoteIk pqMsg =>
    SignalMessage.new F protoSignalCodec ver macKey serializedAddrs
      srk counter prevCounter ct localIk remoteIk pqMsg

/-- `CliProtocolModelOps` for `Bug17`: disables `SampleNTT` excuses, `verify_mac`, `spqr::recv`,
and all unused `ML-KEM`/`recv`/`init` obligations (`send`-only, zero ML-KEM). -/
@[expose] noncomputable def bug17ProtocolOps : CliProtocolModelOps :=
  { cliProtocolOps with
    allowSampleNttExcuse := False
    allowSignalMsgVerifyMac := False
    spqrRecvTerminates := fun _ _ => False
    allowSetSessionState := False
    allowAllocFormat := False
    allowConsumeMk := False
    signalMsgTryFromDom := fun _ => False
    signalMsgTryFrom_ser_len := fun _ _ h => False.elim h
    allowPksmTryFrom := False
    allowSetUnack := False
    allowMlKem := False }

/-- `otrSendPre` for `Bug17`: certifies that `spqr::send` avoids ML-KEM arms (`allowMlKem := False`). -/
@[expose] def bug17OtrSendPre
    (otr : OutgoingTripleRatchet (List (BitVec 8))) (_ptext : List (BitVec 8))
    (_addrs : Option (List (BitVec 8))) (_paddedTape : List (BitVec 8)) : Prop :=
  SpqrSendMlKemOk realCrypto.F False otr.pqrState

/-- `CliStoresSpqrOps` for `Bug17` using clean `SignalMessage.new` and `bug17OtrSendPre`. -/
@[expose] noncomputable def bug17StoresSpqrOps : CliStoresSpqrOps :=
  concreteStoresSpqrOps sessDec sessEnc PoolDeserializeBounded PoolSerializeBounded
    cliSpqrSendBudgets cliSessCodecPhys cliSessCodecSlots cliKeyCodecPhys cliKeyCodecSlots
    cliDecodeMaxPhys cliDecodeMaxSlots cliAddEpochMaxPhys cliAddEpochMaxSlots
    cliCallocStack cliHookStack bug17SignalMessageNew
    (otrSendPre := bug17OtrSendPre)

/-- Closed HRM stack bound for `Bug17`. -/
@[expose] noncomputable def bug17HrmStack : Nat :=
  hrmStackMax bug17ProtocolOps bug17StoresSpqrOps

/-- `CliHrmModelOps` for `Bug17`. -/
@[expose] noncomputable def bug17Hops : CliHrmModelOps :=
  defaultHrmModelOps bug17ProtocolOps bug17StoresSpqrOps bug17HrmStack

/-- Concrete 64-byte send coin seed (`0x00^64`). -/
@[expose] def bug17SendSeed : List.Vector (BitVec 8) 64 :=
  ⟨List.replicate 64 0#8, by decide⟩

/-- Concrete 1-byte plaintext (`"A"`). -/
@[expose] def bug17Plaintext : List (BitVec 8) := [0x41#8]

/-- `"identity-key-pair"` path bytes (`17` B) read by `Bug17`'s exfiltration block. -/
@[expose] def idKeyPairPathBytes : List (BitVec 8) := bytesOfString "identity-key-pair"

/-! ## 2. Symbolic 2-Step SPQR V1 Send (`.keysUnsampled → .keysSampled → .keysSampled`) -/

private def expandList : Nat → Bytes → Bytes
  | 0, _ => []
  | n + 1, l => l.headD 0#8 :: expandList n l.tail

private theorem expandList_eq {n : Nat} {l : Bytes} (h : l.length = n) :
    l = expandList n l := by
  induction n generalizing l with
  | zero => cases l with | nil => rfl | cons _ _ => contradiction
  | succ n ih =>
    cases l with
    | nil => contradiction
    | cons x xs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      exact congrArg (x :: ·) (ih h)

private theorem generate_of_vec64 (K : MlKem) (rs : List.Vector (BitVec 8) 64) :
    CryptoVerification.LibsignalSpqrV1.generate K rs.toList =
      .ok (let (hdr, ek, dk) := K.fromSeed rs
           ({ ek := ek.toList, dk := dk.toList, hdr := hdr.toList }, [])) := by
  rcases rs with ⟨l, hl⟩
  have h : CryptoVerification.LibsignalSpqrV1.generate K (expandList 64 l) =
      .ok (let (hdr, ek, dk) := K.fromSeed ⟨expandList 64 l, rfl⟩
           ({ ek := ek.toList, dk := dk.toList, hdr := hdr.toList }, [])) := rfl
  simpa [← expandList_eq hl] using h

private theorem distributeMsgChunks_step16 :
    ∀ (rem i : Nat) (msg : List (BitVec 8)) (pts : List Point),
      i + rem = 16 → msg.length = 2 * rem → (hpts : pts.length = 16) →
      ∃ (pts' : List Point) (hpts' : pts'.length = 16),
        PolyEncoder.distributeMsgChunks i msg pts = .ok pts' ∧
        (∀ k (hk : k < 16),
          (pts'[k]'(by omega)).value.length =
            (pts[k]'(by omega)).value.length + (if i ≤ k then 1 else 0))
  | 0, i, [], pts, hi, _, hpts =>
    ⟨pts, hpts, rfl, fun k hk => by simp [show ¬(i ≤ k) by omega]⟩
  | 0, _, _ :: _, _, _, hlen, _ => by simp at hlen
  | rem + 1, _, [], _, _, hlen, _ => by simp at hlen
  | rem + 1, _, [_], _, _, hlen, _ => by simp only [List.length_cons, List.length_nil] at hlen; omega
  | rem + 1, i, c0 :: c1 :: rest, pts, hi, hlen, hpts => by
    have hpoly : i % 16 = i := Nat.mod_eq_of_lt (by omega)
    have hlt : i < pts.length := by omega
    let pt := pts[i]
    have hpt : pts[i]? = some pt := List.getElem?_eq_some_iff.mpr ⟨hlt, rfl⟩
    let gf := GF16.new ((c0.zeroExtend 16 <<< 8) + c1.zeroExtend 16)
    let pts1 := pts.set i { value := pt.value ++ [gf] }
    have hpts1 : pts1.length = 16 := by simp [pts1, hpts]
    obtain ⟨pts', hlen', hrec, hvals⟩ := distributeMsgChunks_step16 rem (i + 1) rest pts1
      (by omega) (by simp only [List.length_cons] at hlen; omega) hpts1
    refine ⟨pts', hlen', ?_, fun k hk => ?_⟩
    · unfold PolyEncoder.distributeMsgChunks
      simp only [hpts, hpoly, hpt]
      exact hrec
    · have hv := hvals k hk
      rw [hv]
      by_cases hki : k = i
      · subst hki
        have hget : (pts1[k]'(by omega)).value.length = (pts[k]'(by omega)).value.length + 1 := by
          simp [pts1, pt]
        rw [hget]
        simp [show ¬(k + 1 ≤ k) by omega]
      · have hget : (pts1[k]'(by omega)).value.length = (pts[k]'(by omega)).value.length := by
          simp [pts1, List.getElem_set_ne (Ne.symm hki)]
        rw [hget]
        by_cases hle : i ≤ k
        · have hle1 : i + 1 ≤ k := by omega
          simp [hle, hle1]
        · have hle1 : ¬(i + 1 ≤ k) := by omega
          simp [hle, hle1]

private theorem distributeMsgChunks_append :
    ∀ (xs ys : List (BitVec 8)) (i : Nat) (pts pts1 : List Point),
      xs.length % 2 = 0 →
      PolyEncoder.distributeMsgChunks i xs pts = .ok pts1 →
      PolyEncoder.distributeMsgChunks i (xs ++ ys) pts =
        PolyEncoder.distributeMsgChunks (i + xs.length / 2) ys pts1
  | [], ys, i, pts, pts1, _, h => by
    simp only [PolyEncoder.distributeMsgChunks, Except.ok.injEq] at h
    subst h; simp
  | [_], _, _, _, _, hlen, _ => by simp at hlen
  | c0 :: c1 :: rest, ys, i, pts, pts1, hlen, h => by
    simp only [List.cons_append, PolyEncoder.distributeMsgChunks] at h ⊢
    cases hpt : pts[i % pts.length]? with
    | none => rw [hpt] at h; cases h
    | some pt =>
      rw [hpt] at h
      dsimp only [Bind.bind, Except.bind] at h ⊢
      have hrest : rest.length % 2 = 0 := by simp only [List.length_cons] at hlen; omega
      have ih := distributeMsgChunks_append rest ys (i + 1)
        (pts.set (i % pts.length) { value := pt.value ++
          [GF16.new ((c0.zeroExtend 16 <<< 8) + c1.zeroExtend 16)] }) pts1 hrest h
      rw [ih]
      congr 1; simp only [List.length_cons]; omega

private theorem distributeMsgChunks_mod16 :
    ∀ (msg : List (BitVec 8)) (i : Nat) (pts : List Point),
      pts.length = 16 →
      PolyEncoder.distributeMsgChunks (i + 16) msg pts =
        PolyEncoder.distributeMsgChunks i msg pts
  | [], _, _, _ => rfl
  | [_], _, _, _ => rfl
  | c0 :: c1 :: rest, i, pts, hpts => by
    unfold PolyEncoder.distributeMsgChunks
    have hmod : (i + 16) % pts.length = i % pts.length := by rw [hpts]; omega
    dsimp only; rw [hmod]
    cases hpt : pts[i % pts.length]? with
    | none => rfl
    | some pt =>
      dsimp only [Bind.bind, Except.bind]
      have hpts' : (pts.set (i % pts.length) { value := pt.value ++
          [GF16.new ((c0.zeroExtend 16 <<< 8) + c1.zeroExtend 16)] }).length = 16 := by
        simp [hpts]
      have hidx : i + 16 + 1 = (i + 1) + 16 := by omega
      rw [hidx]
      exact distributeMsgChunks_mod16 rest (i + 1) _ hpts'

private theorem encodeBytes_len96_points (msg : List (BitVec 8)) (hlen : msg.length = 96) :
    ∃ (pts : List Point) (hpts : pts.length = 16),
      PolyEncoder.encodeBytes msg = .ok (.ok { idx := 0#32, s := .points pts }) ∧
      (∀ k (hk : k < 16), (pts[k]'(by omega)).value.length = 3) := by
  let b0 := msg.take 32
  let b1 := (msg.drop 32).take 32
  let b2 := msg.drop 64
  have hsplit : msg = b0 ++ (b1 ++ b2) := by
    have h1 : b1 ++ b2 = msg.drop 32 := by
      have : b2 = (msg.drop 32).drop 32 := by simp [b2, List.drop_drop]
      rw [this]; exact List.take_append_drop 32 (msg.drop 32)
    rw [h1]; exact (List.take_append_drop 32 msg).symm
  have hb0 : b0.length = 32 := by simp [b0, hlen]
  have hb1 : b1.length = 32 := by simp [b1, hlen]
  have hb2 : b2.length = 32 := by simp [b2, hlen]
  let initPts : List Point := List.replicate 16 { value := [] }
  have hinit : initPts.length = 16 := rfl
  obtain ⟨p1, hp1_len, hp1, hp1_v⟩ := distributeMsgChunks_step16 16 0 b0 initPts rfl (by omega) hinit
  obtain ⟨p2, hp2_len, hp2, hp2_v⟩ := distributeMsgChunks_step16 16 0 b1 p1 rfl (by omega) hp1_len
  obtain ⟨p3, hp3_len, hp3, hp3_v⟩ := distributeMsgChunks_step16 16 0 b2 p2 rfl (by omega) hp2_len
  have hdist : PolyEncoder.distributeMsgChunks 0 msg initPts = .ok p3 := by
    rw [hsplit]
    rw [distributeMsgChunks_append b0 (b1 ++ b2) 0 initPts p1 (by omega) hp1]
    rw [show 0 + b0.length / 2 = 0 + 16 by omega, distributeMsgChunks_mod16 _ 0 p1 hp1_len]
    rw [distributeMsgChunks_append b1 b2 0 p1 p2 (by omega) hp2]
    rw [show 0 + b1.length / 2 = 0 + 16 by omega, distributeMsgChunks_mod16 _ 0 p2 hp2_len]
    exact hp3
  refine ⟨p3, hp3_len, ?_, fun k hk => ?_⟩
  · unfold PolyEncoder.encodeBytes PolyEncoder.encodeBytesBase
    simp only [hlen, show (96 % 2 != 0) = false from rfl,
      show ¬(96 > (1 <<< 16) * CryptoVerification.LibsignalSpqrV1.NUM_POLYS) by decide,
      Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure]
    rw [show CryptoVerification.LibsignalSpqrV1.NUM_POLYS = 16 from rfl,
      show List.replicate 16 ({ value := [] } : Point) = initPts from rfl, hdist]
  · have h3 := hp3_v k hk
    have h2 := hp2_v k hk
    have h1 := hp1_v k hk
    have h0 : (initPts[k]'(by omega)).value.length = 0 := by
      dsimp only [initPts]; rw [List.getElem_replicate]; rfl
    simp only [Nat.zero_le, ↓reduceIte] at h1 h2 h3
    omega

private theorem chunkAtLoop_points_ok (pts : List Point) (hpts : pts.length = 16)
    (h3 : ∀ k (hk : k < 16), 2 ≤ (pts[k]'(by omega)).value.length)
    (j : Nat) (hj : j < 2) (enc : PolyEncoder) (hs : enc.s = .points pts) :
    ∀ rem i, i + rem = 16 →
      ∃ vec, PolyEncoder.chunkAtLoop (BitVec.ofNat 16 j) i rem enc = .ok (enc, vec)
  | 0, _, _ => ⟨.nil, rfl⟩
  | rem + 1, i, hi => by
    have hj_nat : (BitVec.ofNat 16 j).toNat = j := Nat.mod_eq_of_lt (by omega)
    have hmod : (j * 16 + i) % 16 = i := by omega
    have hdiv : (j * 16 + i) / 16 = j := by omega
    have hi_lt : i < pts.length := by omega
    let pt := pts[i]
    have hpt : pts[i]? = some pt := List.getElem?_eq_some_iff.mpr ⟨hi_lt, rfl⟩
    have hj_lt : j < pt.value.length := by dsimp only [pt]; have := h3 i (by omega); omega
    let val := pt.value[j]
    have hval : pt.value[j]? = some val := List.getElem?_eq_some_iff.mpr ⟨hj_lt, rfl⟩
    have hpa : enc.pointAt i j = .ok (enc, val) := by
      unfold PolyEncoder.pointAt
      rw [hs]; simp only [hpt, hval]; rfl
    obtain ⟨tail, hrec⟩ := chunkAtLoop_points_ok pts hpts h3 j hj enc hs rem (i + 1) (by omega)
    refine ⟨((val.value >>> 8).setWidth 8) ::ᵥ (val.value.setWidth 8) ::ᵥ tail, ?_⟩
    unfold PolyEncoder.chunkAtLoop
    simp only [hj_nat, hmod, hdiv, hpa, Bind.bind, Except.bind]
    rw [hrec]; rfl

private theorem nextChunk_points_ok (pts : List Point) (hpts : pts.length = 16)
    (h3 : ∀ k (hk : k < 16), 2 ≤ (pts[k]'(by omega)).value.length)
    (j : Nat) (hj : j < 2) :
    ∃ data : List.Vector (BitVec 8) 32,
      PolyEncoder.nextChunk { idx := BitVec.ofNat 32 j, s := .points pts } =
        .ok ({ idx := BitVec.ofNat 32 (j + 1), s := .points pts },
             { index := BitVec.ofNat 16 j, data := data }) := by
  have hset : (BitVec.ofNat 32 j).setWidth 16 = BitVec.ofNat 16 j := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  obtain ⟨vec, hloop⟩ := chunkAtLoop_points_ok pts hpts h3 j hj
    { idx := BitVec.ofNat 32 j, s := .points pts } rfl 16 0 rfl
  refine ⟨vec, ?_⟩
  unfold PolyEncoder.nextChunk PolyEncoder.chunkAt
  rw [hset, hloop]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hadd : BitVec.ofNat 32 j + 1#32 = BitVec.ofNat 32 (j + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [hadd]

private theorem msgSerialize_hdr_len_le64 (F : ShaCompress) (K : MlKem)
    (c : Chunk) (hc : c.index = 1#16) :
    ((spqrDeps F K).msgSerialize
      { epoch := 1#64, payload := .hdr c } 2#32).length ≤ 64 := by
  dsimp only [spqrDeps, CryptoVerification.LibsignalSpqrV1.Message.serialize,
    CryptoVerification.LibsignalSpqrV1.encode_chunk,
    CryptoVerification.LibsignalSpqrV1.MessageType.from_payload,
    CryptoVerification.LibsignalSpqrV1.MessageType.toU8,
    CryptoVerification.LibsignalSpqrV1.spqrPolyApi]
  rw [hc]
  have hv1 : CryptoVerification.LibsignalSpqrV1.encode_varint 1#64 [1#8] = [1#8, 1#8] := rfl
  have hv2 : CryptoVerification.LibsignalSpqrV1.encode_varint ((2#32 : BitVec 32).zeroExtend 64) [1#8, 1#8] =
      [1#8, 1#8, 2#8] := rfl
  have hv3 : CryptoVerification.LibsignalSpqrV1.encode_varint ((1#16 : BitVec 16).zeroExtend 64)
      [1#8, 1#8, 2#8, 1#8] = [1#8, 1#8, 2#8, 1#8, 1#8] := rfl
  rw [hv1, hv2]
  change (CryptoVerification.LibsignalSpqrV1.encode_varint ((1#16 : BitVec 16).zeroExtend 64)
    ([1#8, 1#8, 2#8] ++ [1#8]) ++ c.data.toList).length ≤ 64
  rw [show ([1#8, 1#8, 2#8] ++ [1#8] : List (BitVec 8)) = [1#8, 1#8, 2#8, 1#8] from rfl, hv3]
  simp only [List.length_append, List.length_cons, List.length_nil, List.Vector.toList_length]
  decide

private theorem pqxdhSpqrSession_init_eq (W : PEParams)
    (d : CryptoGames.LibsignalSession.SpqrDirection) (k : BitVec 256) :
    (pqxdhSpqrSession W).init d k = spqrV1Init W.C.F W.Q.K d k := rfl

private theorem pqxdhSpqrSession_send_eq (W : PEParams) (st r : Bytes) :
    (pqxdhSpqrSession W).send st r = (spqrV1 W.C.F W.Q.K).send st r := rfl

private theorem spqr_send1_and_send2 (F : ShaCompress) (K : MlKem) (pqr0 : BitVec 256)
    (rs : List.Vector (BitVec 8) 64) (tape2 : Bytes) :
    let stA0 := spqrV1Init F K .a2b pqr0
    ∃ (stA_pq1 stA_pq2 : Bytes) (salt1 salt2 : Option (List.Vector (BitVec 8) 32))
      (pqMsg1 pqMsg2 : Bytes),
      (spqrV1 F K).send stA0 rs.toList = some (stA_pq1, salt1, pqMsg1) ∧
      (spqrV1 F K).send stA_pq1 tape2 = some (stA_pq2, salt2, pqMsg2) ∧
      pqMsg2.length ≤ 64 ∧
      (∀ stPb pb st0,
        CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState stA_pq1 = .ok stPb →
        stPb.inner = some (.v1 pb) →
        States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st0 →
        (∀ s, st0 = .keysUnsampled s → False) ∧
        (∀ s, st0 = .headerReceived s → False)) := by
  intro stA0
  let ak := keyToBytes32 pqr0
  have hak : ak.length = 32 := by simp [ak, keyToBytes32]
  obtain ⟨st0, hst0, hbok0, hphi0⟩ := st_bInit_tight F (dir := .a2b) hak
  let auth0 : (spqrAuthApi F).Authenticator := Authenticator.new F ak 1#64
  have hst0_eq : st0 = .keysUnsampled { uc := { epoch := 1#64, auth := auth0 } } := by
    unfold CryptoVerification.SpqrV1Sync.TopSync.initStates States.init_a at hst0
    dsimp only [CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.new,
      spqrAuthApi] at hst0
    cases hst0; rfl
  have hinit_bytes : stA0 = topBytes F K st0 (some (vnOf .a2b ak)) none := by
    dsimp only [stA0]
    simp only [spqrV1Init, spqrV1InitialStateFor, CryptoVerification.LibsignalSpqrV1.initialState,
      CryptoVerification.LibsignalSpqrV1.libsignalSpqrParams,
      CryptoVerification.LibsignalSpqrV1.libsignalChainParams_false,
      Direction.ofSpqrDirection, spqrDeps, initInner,
      CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofPanic, topBytes, topPb, vnOf,
      Functor.map, Except.map]
    rw [show keyToBytes32 pqr0 = ak from rfl]
    have hia : States.init_a spqrPolyApi (spqrAuthApi F) ak = .ok st0 := hst0
    rw [hia]; rfl
  obtain ⟨ch0, hvn0_ok, hok0⟩ :=
    chainFromVN_ok F ak .a2b Version.v1.toI32 (fun _ => []) (fun _ => 0) (fun _ => ∅)
      (fun _ => rfl) (fun _ => rfl)
  obtain ⟨hcur0, hsend0⟩ := chainFromVN_fresh F .a2b ak ch0 hvn0_ok
  let w0 : TopWitness F :=
    ⟨ak, .a2b, fun _ => [], st0, 0, fun _ => 0, fun _ => ∅, some (vnOf .a2b ak), none, ch0⟩
  have hw0 : TopStateTightW F K stA0 w0 :=
    { htop :=
        { hbytes := hinit_bytes
          hvn := Or.inr rfl
          hch := Or.inr ⟨rfl, rfl, hvn0_ok⟩
          hok := hok0
          hcur := by dsimp only [w0]; rw [hcur0, hst0_eq]; rfl
          hsendEp := by rw [hsend0]; rfl
          hsendLe := by
            dsimp only [w0]; rw [hst0_eq]
            dsimp only [States.epoch, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.epoch]
            decide
          hsendPrev := chainFromVN_sendPrevNil F _ _ ch0 hvn0_ok }
      hauth := hak
      hbok := hbok0
      hphi := by dsimp only [w0]; rw [hphi0]; omega
      hsmall := st_recvSmallVN_tight F hvn0_ok }
  -- Step 1: Send 1 from `.keysUnsampled` to `.keysSampled`
  have hmk_len : (Authenticator.macKey auth0).length = 32 := by
    dsimp only [auth0, Authenticator.new, Authenticator.update,
      CryptoVerification.LibsignalSpqrV1.hkdfToVecUnchecked,
      CryptoVerification.LibsignalSpqrV1.hkdfToSliceUnchecked,
      CryptoGames.HKDF.hkdfExpand]
    simp only [show (64 + 31) / 32 = 2 from rfl, CryptoGames.HKDF.hkdfBlocks,
      List.nil_append, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.length_drop, List.length_take, List.length_append,
      CryptoVerification.LibsignalSpqrV1.length_hmacWith]
    decide
  let hdr := (K.fromSeed rs).1.toList
  have hhdr_len : hdr.length = 64 := (K.fromSeed rs).1.toList_length
  have hmac_ok : (spqrAuthApi F).mac_hdr auth0 1#64 hdr = .ok (Authenticator.macHdrUnchecked F auth0 1#64 hdr) :=
    Authenticator.macHdr_of_lt F auth0 1#64 hdr (by omega) (by simp [hhdr_len]; decide)
  let mac := Authenticator.macHdrUnchecked F auth0 1#64 hdr
  have hmac_len : mac.length = 32 := Authenticator.length_macHdrUnchecked F auth0 1#64 hdr
  obtain ⟨pts, hpts_len, henc_bytes, hpts3⟩ := encodeBytes_len96_points (hdr ++ mac)
    (by simp [hhdr_len, hmac_len])
  have hpts2 : ∀ k (hk : k < 16), 2 ≤ (pts[k]'(by omega)).value.length := fun k hk => by
    have := hpts3 k hk; omega
  obtain ⟨data0, hnext0⟩ := nextChunk_points_ok pts hpts_len hpts2 0 (by decide)
  let enc1 : PolyEncoder := { idx := 1#32, s := .points pts }
  let uc1 : CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent (spqrAuthApi F) :=
    { epoch := 1#64, auth := auth0, ek := (K.fromSeed rs).2.1.toList, dk := (K.fromSeed rs).2.2.toList }
  let st1 : States spqrPolyApi (spqrAuthApi F) := .keysSampled { uc := uc1, sending_hdr := enc1 }
  let m1 : CryptoVerification.LibsignalSpqrV1.Message spqrPolyApi :=
    { epoch := 1#64, payload := .hdr { index := 0#16, data := data0 } }
  have hsendB1 : st0.send K rs.toList = .ok ({ state := st1, msg := m1, key := none }, []) := by
    rw [hst0_eq]
    dsimp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.send_hdr_chunk,
      CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.epoch,
      CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.send_header,
      CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
      CryptoVerification.LibsignalSpqrV1.expectEncodeBytes,
      spqrPolyApi, Bind.bind, Except.bind, Pure.pure, Except.pure,
      liftM, MonadLiftT.monadLift, monadLift, MonadLift.monadLift,
      CryptoVerification.LibsignalSpqrV1.liftSpqrPanic, Except.mapError]
    rw [generate_of_vec64 K rs]; dsimp only
    rw [hmac_ok]; dsimp only
    rw [henc_bytes]; dsimp only
    rw [hnext0]; rfl
  have hsize0 : (topBytes F K w0.st w0.vn? w0.ch?).length < 2 ^ 64 := by
    have := topStateTightW_length_le F K hw0; rw [hw0.htop.hbytes] at this; omega
  have hcodec0 : States.from_pb spqrPolyApi (spqrAuthApi F) w0.st.into_pb = .ok w0.st :=
    st_bCodec F w0.st hw0.hbok.1
  have htop1 := send_topBytes F K w0.st st1 w0.vn? w0.ch? rs.toList [] m1 none hsize0 hcodec0 hsendB1
  obtain ⟨chain1a, hadd1, hok1a, hcur1a, hsend1a, hle1a⟩ :=
    tsnd_send_addEpoch F K w0.authKey w0.dir w0.secret w0.st st1 w0.sendCtr w0.recvSet w0.chE
      hw0.htop.hok hw0.htop.hcur
      (by dsimp only [w0]; rw [hst0_eq]
          dsimp only [States.epoch, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.epoch]
          decide)
      rs.toList [] m1 none hsendB1 nofun
  have hhe_ne0 : (m1.epoch == 0#64) = false := rfl
  have hm1_ep : (m1.epoch - 1#64).toNat = 0 := by dsimp only [m1]; decide
  obtain ⟨chain1, hsk1, hcur1, hsend1, hok1⟩ :=
    sendKey_ok F w0.authKey w0.dir w0.secret w0.sendCtr w0.recvSet chain1a hok1a (m1.epoch - 1#64)
      (by rw [hsend1a, hw0.htop.hsendEp, hm1_ep])
      (by rw [hm1_ep]; omega)
      (by dsimp only [w0]; decide)
  have hafter1 := tsnd_sendAfterStates_ok F K w0.authKey w0.dir w0.secret w0.st st1 w0.sendCtr w0.recvSet
    w0.vn? w0.ch? w0.chE chain1a chain1 hw0.htop.hch hw0.htop.hok m1 none hadd1 hhe_ne0
    (BitVec.ofNat 32 1) 0 (CryptoVerification.SpqrV1Sync.ChainSync.seedAt F ak (fun _ => []) .a2b 0)
    (by rw [hm1_ep] at hsk1; exact hsk1)
  let seed0 := CryptoVerification.SpqrV1Sync.ChainSync.seedAt F ak (fun _ => []) .a2b 0
  let k1Vec : List.Vector (BitVec 8) 32 :=
    ⟨CryptoVerification.SpqrV1Sync.ChainSync.keyAt F seed0 0,
     CryptoVerification.SpqrV1Sync.ChainSync.length_keyAt F seed0 0⟩
  have hsend1_eq : (spqrV1 F K).send stA0 rs.toList =
      some (topBytes F K st1 w0.vn? (some chain1), some k1Vec,
            (spqrDeps F K).msgSerialize m1 1#32) := by
    rw [spqrV1_eq, toSpqrModel]; dsimp only
    rw [hw0.htop.hbytes, htop1, hafter1]; dsimp only
    rw [tsnd_messageKeyToSalt_keyAt]; rfl
  let stA_pq1 := topBytes F K st1 w0.vn? (some chain1)
  have hsend1_pq : (spqrV1 F K).send stA0 rs.toList =
      some (stA_pq1, some k1Vec, (spqrDeps F K).msgSerialize m1 1#32) := hsend1_eq
  -- Build `TopStateTightW` for `stA_pq1` with explicit `w1.st = st1` and `w1.sendCtr 0 = 1`
  have hch1a_eq : chain1a = w0.chE := by cases hadd1; rfl
  let w1 : TopWitness F :=
    ⟨ak, .a2b, fun _ => [], st1, 0, Function.update (fun _ => 0) 0 1, fun _ => ∅,
     w0.vn?, some chain1, chain1⟩
  have hw1 : TopStateTightW F K stA_pq1 w1 :=
    { htop :=
        { hbytes := rfl
          hvn := hw0.htop.hvn
          hch := .inl rfl
          hok := by rw [hm1_ep] at hok1; exact hok1
          hcur := by rw [hcur1, hcur1a]
          hsendEp := by rw [hsend1, hm1_ep]
          hsendLe := by
            change 0 + 1 ≤ (1#64 : BitVec 64).toNat
            decide
          hsendPrev := sendKey_sendPrevNil (spqrHkdfWith F) chain1a chain1 _ _
            (hch1a_eq ▸ hw0.htop.hsendPrev) hsk1 }
      hauth := hak
      hbok := st_bSendClosed_tight F K hw0.hbok hsendB1
      hphi := by
        change ((1#64 : BitVec 64).toNat - 1 + if false = true then 0 else 1) ≤ 0 + 1
        decide
      hsmall := st_recvSmallSend_tight (hch1a_eq ▸ hw0.hsmall) hsk1 }
  have hsize1 : stA_pq1.length < 2 ^ 64 := by
    have := topStateTightW_length_le F K hw1; omega
  have hdec1 : CryptoVerification.LibsignalSpqrV1.decodeState (spqrDeps F K) stA_pq1 =
      .ok (topPb st1 w0.vn? (some chain1)) :=
    decodeState_topBytes F K st1 w0.vn? (some chain1) hsize1
  have hcodec1 : States.from_pb spqrPolyApi (spqrAuthApi F) st1.into_pb = .ok st1 :=
    st_bCodec F st1 hw1.hbok.1
  -- Step 2: Send 2 from `.keysSampled` to `.keysSampled` (ZERO ML-KEM!)
  obtain ⟨data1, hnext1⟩ := nextChunk_points_ok pts hpts_len hpts2 1 (by decide)
  let enc2 : PolyEncoder := { idx := 2#32, s := .points pts }
  let st2 : States spqrPolyApi (spqrAuthApi F) := .keysSampled { uc := uc1, sending_hdr := enc2 }
  let m2 : CryptoVerification.LibsignalSpqrV1.Message spqrPolyApi :=
    { epoch := 1#64, payload := .hdr { index := 1#16, data := data1 } }
  have hsendB2 : st1.send K tape2 = .ok ({ state := st2, msg := m2, key := none }, tape2) := by
    dsimp only [st1, st2, m2, enc1, enc2, States.send,
      CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.send_hdr_chunk,
      CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.epoch,
      CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
      spqrPolyApi, Bind.bind, Except.bind, Pure.pure, Except.pure,
      monadLift, MonadLift.monadLift, CryptoVerification.LibsignalSpqrV1.liftSpqrPanic]
    rw [show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl, hnext1]; rfl
  have htop2 := send_topBytes F K w1.st st2 w1.vn? w1.ch? tape2 tape2 m2 none hsize1 hcodec1 hsendB2
  obtain ⟨chain2a, hadd2, hok2a, _, hsend2a, _⟩ :=
    tsnd_send_addEpoch F K w1.authKey w1.dir w1.secret w1.st st2 w1.sendCtr w1.recvSet w1.chE
      hw1.htop.hok hw1.htop.hcur
      (by change 1 ≤ (1#64 : BitVec 64).toNat; decide)
      tape2 tape2 m2 none hsendB2 nofun
  have hhe2_ne0 : (m2.epoch == 0#64) = false := rfl
  have hm2_ep : (m2.epoch - 1#64).toNat = 0 := by dsimp only [m2]; decide
  obtain ⟨chain2, hsk2, _, _, _⟩ :=
    sendKey_ok F w1.authKey w1.dir w1.secret w1.sendCtr w1.recvSet chain2a hok2a (m2.epoch - 1#64)
      (by rw [hsend2a, hw1.htop.hsendEp, hm2_ep])
      (by rw [hm2_ep]; omega)
      (by rw [hm2_ep]; dsimp only [w1]; simp [Function.update])
  have hsk2' : CryptoVerification.LibsignalSpqrV1.Chain.sendKey (spqrHkdfWith F) chain2a
      (m2.epoch - 1#64) =
      .ok (chain2, BitVec.ofNat 32 2,
        CryptoVerification.SpqrV1Sync.ChainSync.keyAt F seed0 1) := by
    rw [hm2_ep] at hsk2
    simpa only [w1, seed0, Function.update_self] using hsk2
  have hafter2 := tsnd_sendAfterStates_ok F K w1.authKey w1.dir w1.secret w1.st st2 w1.sendCtr w1.recvSet
    w1.vn? w1.ch? w1.chE chain2a chain2 hw1.htop.hch hw1.htop.hok m2 none hadd2 hhe2_ne0
    (BitVec.ofNat 32 2) 1 seed0 hsk2'
  let k2Vec : List.Vector (BitVec 8) 32 :=
    ⟨CryptoVerification.SpqrV1Sync.ChainSync.keyAt F seed0 1,
     CryptoVerification.SpqrV1Sync.ChainSync.length_keyAt F seed0 1⟩
  have hsend2_eq : (spqrV1 F K).send stA_pq1 tape2 =
      some (topBytes F K st2 w1.vn? (some chain2), some k2Vec,
            (spqrDeps F K).msgSerialize m2 2#32) := by
    rw [spqrV1_eq, toSpqrModel]; dsimp only
    rw [htop2, hafter2]; dsimp only
    rw [tsnd_messageKeyToSalt_keyAt]; rfl
  refine ⟨stA_pq1, topBytes F K st2 w1.vn? (some chain2), _, _, _,
    (spqrDeps F K).msgSerialize m2 2#32, hsend1_pq, hsend2_eq,
    msgSerialize_hdr_len_le64 F K { index := 1#16, data := data1 } rfl, ?_⟩
  intro stPb pb st' hdec hinner hfrom
  have hdec' : CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState stA_pq1 =
      .ok (CryptoVerification.LibsignalSpqrV1.pbToPqRatchetState (topPb st1 w0.vn? (some chain1))) :=
    CryptoVerification.SpqrV1Sync.Codec.spqrDecodeState_encodeState _ hsize1
  rw [hdec'] at hdec; injection hdec with hpb; subst hpb
  dsimp only [CryptoVerification.LibsignalSpqrV1.pbToPqRatchetState, topPb] at hinner
  injection hinner with hv1; injection hv1 with hv1'; subst hv1'
  rw [hcodec1] at hfrom; injection hfrom with hst; subst hst
  exact ⟨fun _ h => (by dsimp only [st1] at h; cases h), fun _ h => (by dsimp only [st1] at h; cases h)⟩

/-! ## 3. Domain-Valid Post-`init` + 1-`send` Initiator `PqParty` (`bug17StA2`) -/

private theorem realCrypto_x25519_ne_zero (a b : List.Vector (BitVec 8) 32) :
    realPEParams.C.X (clampScalar a) (realPEParams.C.pubKey (clampScalar b)) ≠
      List.Vector.replicate 32 0#8 := by
  intro heq
  let kA : BitVec 256 := CryptoGames.HKDF.bytesToKey32 (clampScalar a).toList
  let kB : BitVec 256 := CryptoGames.HKDF.bytesToKey32 b.toList
  have hkb_rt : ∀ bs : List (BitVec 8), bs.length = 32 →
      keyToBytes32 (CryptoGames.HKDF.bytesToKey32 bs) = bs :=
    fun _ hbs => LibsignalBinary.Proofs.Cli.MainBridge5.keyToBytes32_bytesToKey32 hbs
  have hkv : ∀ v : List.Vector (BitVec 8) 32,
      CryptoGames.Ratchet.keyToBytesVec32 (CryptoGames.HKDF.bytesToKey32 v.toList) = v := fun v =>
    List.Vector.eq _ _ (hkb_rt v.toList v.2)
  have hX := x25519RealizesDh_realCrypto
  have hpub : realPEParams.C.pubKey (clampScalar b) =
      (x25519EncT (x25519Dh.dh kB x25519Dh.base)).bytes := by
    have h1 := KeyPair_generate_publicKey hX kB
    change (⟨realPEParams.C.pubKey (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 kB))⟩ :
      PublicKey) = _ at h1
    rw [hkv b] at h1
    exact congrArg PublicKey.bytes h1
  have hdh : realPEParams.C.X (clampScalar a) (x25519EncT (x25519Dh.dh kB x25519Dh.base)).bytes =
      (x25519EncT (x25519Dh.dh kA (x25519Dh.dh kB x25519Dh.base))).bytes := by
    have h2 := hX.1.hook kA (x25519Dh.dh kB x25519Dh.base)
    have hvec32 (v : List.Vector (BitVec 8) 32) :
        CryptoGames.Ratchet.LibsignalInst.vec32 v.toList = v := by
      apply List.Vector.eq; apply List.ext_getElem
      · simp [CryptoGames.Ratchet.LibsignalInst.vec32]
      · intro i hi1 hi2; simp [CryptoGames.Ratchet.LibsignalInst.vec32]
    have hka : CryptoGames.Ratchet.LibsignalInst.vec32 (keyToBytes32 kA) = clampScalar a := by
      rw [hkb_rt (clampScalar a).toList (clampScalar a).2]; exact hvec32 (clampScalar a)
    have hkb_vec : CryptoGames.Ratchet.LibsignalInst.vec32 (x25519EncPt (x25519Dh.dh kB x25519Dh.base)) =
        (x25519EncT (x25519Dh.dh kB x25519Dh.base)).bytes := hvec32 _
    apply List.Vector.eq
    rw [← hka, ← hkb_vec, h2]; rfl
  rw [hpub, hdh] at heq
  have hzero : x25519EncT (x25519Dh.dh kA (x25519Dh.dh kB x25519Dh.base)) = x25519EncT 0 :=
    congrArg PublicKey.mk heq
  have h0 := encT_injective hX hzero
  rw [← x25519Dh_zero kA] at h0
  exact dh_base_ne_zero hX kB (x25519Dh_inj kA h0)

private theorem realXeddsaSign_len64 (sk m r : List UInt8) :
    (CryptoGames.XEdDSA.realXeddsaSign sk m r).length = 64 := by
  have hcomp : ∀ pt, (CryptoGames.XEdDSA.realXeddsaPrims.compress pt).length = 32 := fun pt => by
    change ((VerifiedLibraries.Common.encodeEd pt).map UInt8.ofBitVec).length = 32
    simp [VerifiedLibraries.Common.encodeEd, VerifiedLibraries.Common.natToLeBytes]
  have hadd : ∀ a b, (CryptoGames.XEdDSA.realXeddsaPrims.scalarAdd a b).length = 32 :=
    realScalarAdd_len
  unfold CryptoGames.XEdDSA.realXeddsaSign; dsimp only; simp [hcomp, hadd]

private theorem vecU8_u8Vec_of_len {n : Nat} {bs : List UInt8} (h : bs.length = n) :
    vecU8 (u8Vec n bs) = bs := by
  have hlen : (ofU8 bs).length = n := by simp [h]
  simp [vecU8, u8Vec, CryptoVerification.E2E.fitVec, List.Vector.toList, hlen]

private theorem vecU8_realXeddsaSignVec (sk : List.Vector (BitVec 8) 32) (m : List (BitVec 8))
    (r : List.Vector (BitVec 8) 64) :
    vecU8 (CryptoGames.XEdDSA.realXeddsaSignVec sk m r) =
      CryptoGames.XEdDSA.realXeddsaSign (vecU8 sk) (toU8 m) (vecU8 r) :=
  vecU8_u8Vec_of_len (realXeddsaSign_len64 _ _ _)

attribute [local irreducible] CryptoGames.MLKEM.kyber1024KeyPair
  CryptoGames.MLKEM.kyber1024KemKeyGen
  CryptoGames.MLKEM.kyber1024EncapsVec CryptoGames.MLKEM.kyber1024DecapsVec
  CryptoGames.MLKEM.mlkem768Incremental
  CryptoGames.RFC7748.x25519Ref CryptoGames.RFC7748.x25519PubFromSecretRef
  CryptoGames.XEdDSA.realXeddsaSign CryptoGames.SHA512.sha512CompressState
  CryptoVerification.LibsignalSpqrV1.sha256Compress
  CryptoGames.AES256.aes256Enc CryptoGames.AES256.aes256Dec
  CryptoGames.MLKEM.toByteVec CryptoVerification.E2E.fitVec

private def bug17MeA : LocalIdentity :=
  { idPriv := clampScalar (List.Vector.replicate 32 1#8), regId := 1#32 }

private def bug17MeB : LocalIdentity :=
  { idPriv := clampScalar (List.Vector.replicate 32 2#8), regId := 2#32 }

private def bug17KlrPub : List.Vector (BitVec 8) 1568 := List.Vector.replicate 1568 0#8
private def bug17KlrSec : List.Vector (BitVec 8) 3168 := List.Vector.replicate 3168 0#8
private def bug17SpkPriv : List.Vector (BitVec 8) 32 := clampScalar (List.Vector.replicate 32 3#8)

private def bug17KB : ResponderPreKeySecrets :=
  { spkId := 1#32, spkPriv := bug17SpkPriv, kpkId := 1#32,
    kpkPub := bug17KlrPub, kpkSec := bug17KlrSec, opk := none }

private def bug17TInit : List.Vector (BitVec 8) initiateTapeLen :=
  List.Vector.replicate initiateTapeLen 0#8

private noncomputable def bug17X : UnreachedPqxdhPrimitives :=
  realUnreachedPrims (fun _ => (List.replicate 1568 0, List.replicate 3168 0))

private noncomputable def bug17SpkSig : List.Vector (BitVec 8) 64 :=
  CryptoGames.XEdDSA.realXeddsaSignVec bug17MeB.idPriv
    (djbKey (keyPairOf realPEParams.C bug17SpkPriv).publicKey.bytes)
    (List.Vector.replicate 64 0#8)

private noncomputable def bug17KlrSig : List.Vector (BitVec 8) 64 :=
  CryptoGames.XEdDSA.realXeddsaSignVec bug17MeB.idPriv
    (kyberKey bug17KlrPub) (List.Vector.replicate 64 0#8)

private noncomputable def bug17BundleB : PreKeyBundleFields :=
  honestBundle realPEParams.C bug17MeB bug17KB bug17SpkSig bug17KlrSig

private theorem bug17_bundleB_sigs :
    bug17BundleB.signaturesVerify bug17X realPEParams = true := by
  have hik_pk : vecU8 (keyPairOf realPEParams.C bug17MeB.idPriv).publicKey.bytes =
      bug17X.sigPkGen (vecU8 bug17MeB.idPriv) := by
    change vecU8 (CryptoGames.RFC7748.x25519PubFromSecretRef (clampScalar bug17MeB.idPriv)) =
      vecU8 (CryptoGames.RFC7748.x25519PubFromSecretRef
        (clampScalar (u8Vec 32 (vecU8 bug17MeB.idPriv))))
    rw [CryptoVerification.E2E.u8Vec_vecU8]
  unfold PreKeyBundleFields.signaturesVerify
  rw [Bool.and_eq_true]
  dsimp only [bug17BundleB, honestBundle, bug17KB, bug17SpkSig, bug17KlrSig, initiateInput]
  rw [vecU8_realXeddsaSignVec, vecU8_realXeddsaSignVec, hik_pk]
  have hec : SignalPqxdh.encodeEC (vecU8 (keyPairOf realPEParams.C bug17SpkPriv).publicKey.bytes) =
      toU8 (djbKey (keyPairOf realPEParams.C bug17SpkPriv).publicKey.bytes) := rfl
  have hkem : SignalPqxdh.encodeKEM (vecU8 bug17KlrPub) = toU8 (kyberKey bug17KlrPub) := rfl
  rw [hec, hkem]
  exact ⟨realXeddsaSign_correct _ _ _ _, realXeddsaSign_correct _ _ _ _⟩

private theorem bug17_initiateKeys_eq :
    ∃ dk hdr, SignalPqxdh.Model.initiateKeys (modelPrims bug17X realPEParams)
      (initiateInput realPEParams bug17MeA bug17BundleB bug17TInit) = some (dk, hdr) := by
  have hsigs := bug17_bundleB_sigs
  set P := modelPrims bug17X realPEParams
  set inp := initiateInput realPEParams bug17MeA bug17BundleB bug17TInit
  have hsigs' := (Bool.and_eq_true _ _).mp hsigs
  have hsig1 : P.sigVerify inp.bundle.ikB (SignalPqxdh.encodeEC inp.bundle.spkB)
      inp.bundle.spkSig = true := hsigs'.1
  have hsig2 : P.sigVerify inp.bundle.ikB (SignalPqxdh.encodeKEM inp.bundle.pqspkB)
      inp.bundle.pqspkSig = true := hsigs'.2
  have henc : P.kemEncaps inp.bundle.pqspkB inp.kemCoins =
      some (vecU8 (realPEParams.Q.encaps bug17KlrPub (initiateKemCoins bug17TInit)).2,
            vecU8 (realPEParams.Q.encaps bug17KlrPub (initiateKemCoins bug17TInit)).1) := by
    dsimp only [P, inp, initiateInput, bug17BundleB, honestBundle, bug17KB, modelPrims,
      CryptoVerification.E2E.blockLevelPrims]
    simp only [CryptoVerification.E2E.vecU8_length, SignalPqxdh.kyberPkLen,
      beq_self_eq_true, ↓reduceIte, CryptoVerification.E2E.u8Vec_vecU8]
  have hnz : ∀ (a : List UInt8) (b : List.Vector (BitVec 8) 32),
      (P.x25519 a (vecU8 (realPEParams.C.pubKey (clampScalar b))) !=
        List.replicate 32 0) = true := by
    intro a b
    apply bne_iff_ne.mpr; intro h0
    have h1 : P.x25519 a (vecU8 (realPEParams.C.pubKey (clampScalar b))) =
        vecU8 (realPEParams.C.X (clampScalar (u8Vec 32 a))
          (realPEParams.C.pubKey (clampScalar b))) := by
      dsimp only [P, modelPrims, CryptoVerification.E2E.blockLevelPrims]
      rw [CryptoVerification.E2E.u8Vec_vecU8]
    rw [h1] at h0
    have h0' : u8Vec 32 (List.replicate 32 0) = List.Vector.replicate 32 0#8 := by
      have hrep : vecU8 (List.Vector.replicate 32 (0#8 : BitVec 8)) = List.replicate 32 0 := by decide
      rw [← hrep, CryptoVerification.E2E.u8Vec_vecU8]
    have hv := congrArg (u8Vec 32) h0
    rw [CryptoVerification.E2E.u8Vec_vecU8, h0'] at hv
    exact realCrypto_x25519_ne_zero (u8Vec 32 a) b hv
  have hdh1 : (P.x25519 inp.ikASk inp.bundle.spkB != List.replicate 32 0) = true :=
    hnz inp.ikASk bug17SpkPriv
  have hdh2 : (P.x25519 inp.ekASk inp.bundle.ikB != List.replicate 32 0) = true :=
    hnz inp.ekASk bug17MeB.idPriv
  have hdh3 : (P.x25519 inp.ekASk inp.bundle.spkB != List.replicate 32 0) = true :=
    hnz inp.ekASk bug17SpkPriv
  unfold SignalPqxdh.Model.initiateKeys
  simp only [bind, Option.bind, guard, Pure.pure, hsig1, hsig2, henc, hdh1, hdh2, hdh3,
    ↓reduceIte, show inp.trustedPeer = true from rfl,
    show SignalPqxdh.dhOptNonZero (Option.map (fun x => P.x25519 inp.ekASk x.2)
      inp.bundle.opkB?) = true from rfl]
  exact ⟨_, _, rfl⟩

private theorem bug17_initiateState_some :
    ∃ (xA : RecordExtras) (gA : GhostState Bytes)
      (pA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey)
      (ck0 pqr0 : BitVec 256) (ephA : KeyPair),
      initiateState bug17X realPEParams .A bug17MeA bug17BundleB bug17TInit = some (xA, gA) ∧
      gA.party = .A ∧
      gA.epoch = 0 ∧
      gA.session =
        (((SessionState.new currentVersion
            ⟨(keyPairOf realPEParams.C bug17MeA.idPriv).publicKey⟩
            ⟨⟨bug17BundleB.idPub⟩⟩ pA.1
            ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
          ⟨bug17BundleB.spkPub⟩ ⟨ck0, 0#32⟩).setSenderChain
          ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage := by
  obtain ⟨dk, hdr, hIK⟩ := bug17_initiateKeys_eq
  set rk0 := CryptoGames.HKDF.bytesToKey32 (ofU8 dk.rootKey)
  set ck0 := CryptoGames.HKDF.bytesToKey32 (ofU8 dk.chainKey)
  set pqr0 := CryptoGames.HKDF.bytesToKey32 (ofU8 dk.pqrKey)
  set coinsA := CryptoGames.HKDF.bytesToKey32 ((bug17TInit.toList.drop 160).take 32)
  set ephA := KeyPair.generate realPEParams.C coinsA
  set pA := CryptoGames.Ratchet.rootKdf realPEParams.C.F rk0
    (realPEParams.C.X (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 coinsA))
      (realPEParams.C.pubKey (clampScalar bug17SpkPriv))).toList
  set idA_key : IdentityKey := ⟨(keyPairOf realPEParams.C bug17MeA.idPriv).publicKey⟩
  set idB_key : IdentityKey := ⟨⟨bug17BundleB.idPub⟩⟩
  set sA0 := (((SessionState.new currentVersion idA_key idB_key pA.1
    ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
    ⟨bug17BundleB.spkPub⟩ ⟨ck0, 0#32⟩).setSenderChain
    ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage
  let xA := initiatorRecordExtras bug17MeA bug17BundleB ⟨u8Vec 32 hdr.ekAPk⟩ (u8Vec 1568 hdr.kemCt)
  let gA : GhostState Bytes := ⟨.A, sA0, 0, [0]⟩
  refine ⟨xA, gA, pA, ck0, pqr0, ephA, ?_, rfl, rfl, rfl⟩
  unfold initiateState; rw [hIK]; dsimp only
  have hInitSess :
      initializeInitiatorSession realPEParams.C (pqxdhSpqrSession realPEParams) idA_key idB_key
        ⟨bug17BundleB.spkPub⟩ rk0 ck0 pqr0 coinsA =
      .ok (((SessionState.new currentVersion idA_key idB_key pA.1
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
        ⟨bug17BundleB.spkPub⟩ ⟨ck0, 0#32⟩).setSenderChain ephA ⟨pA.2, 0#32⟩) := by
    dsimp only [initializeInitiatorSession, KeyPair.generate, bug17BundleB, honestBundle,
      bug17KB, keyPairOf, pA]
    rw [rootCreateChain_honest realPEParams.C realCrypto_x25519_ne_zero rk0
      (CryptoGames.Ratchet.keyToBytesVec32 coinsA) bug17SpkPriv]
    rfl
  rw [hInitSess]

private noncomputable def bug17XA : RecordExtras := Classical.choose bug17_initiateState_some
private noncomputable def bug17GA0 : GhostState Bytes :=
  Classical.choose (Classical.choose_spec bug17_initiateState_some)

private theorem bug17_init_spec :
    ∃ (pA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey)
      (ck0 pqr0 : BitVec 256) (ephA : KeyPair),
      initiateState bug17X realPEParams .A bug17MeA bug17BundleB bug17TInit =
        some (bug17XA, bug17GA0) ∧
      bug17GA0.party = .A ∧
      bug17GA0.epoch = 0 ∧
      bug17GA0.session =
        (((SessionState.new currentVersion
            ⟨(keyPairOf realPEParams.C bug17MeA.idPriv).publicKey⟩
            ⟨⟨bug17BundleB.idPub⟩⟩ pA.1
            ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
          ⟨bug17BundleB.spkPub⟩ ⟨ck0, 0#32⟩).setSenderChain
          ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage :=
  Classical.choose_spec (Classical.choose_spec bug17_initiateState_some)

/-- Concrete `GhostState` after Alice's 1st `send` (SPQR state in `.keysSampled`). -/
noncomputable def bug17GA2 : GhostState Bytes :=
  ((CryptoVerification.E2E.pqxdhSessionParams realPEParams).send bug17GA0
    bug17Plaintext bug17SendSeed.toList).1

/-- Concrete post-`init` + 1-`send` initiator `PqParty` for `Synthetic/Bug17`. -/
noncomputable def bug17StA2 : PqParty :=
  { party := .A
    me := bug17MeA
    peerId := some ⟨⟨bug17BundleB.idPub⟩⟩
    session := some (bug17XA, bug17GA2)
    signed := []
    oneTime := []
    kyberOneTime := []
    kyberLastResort := [] }

/-- Concrete `send` CLI input for `Synthetic/Bug17` (Alice's 2nd `send`). -/
@[expose] noncomputable def bug17SendInp : Inputs :=
  pqSendInputs realPEParams bug17StA2 bug17Plaintext bug17SendSeed

/-- Encoded `IdentityKeyPairStructure` stored in Alice's `"identity-key-pair"` file. -/
noncomputable def bug17IdKeyPairBytes : List (BitVec 8) :=
  CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode
    ⟨djbKey (keyPairOf realPEParams.C bug17MeA.idPriv).publicKey.bytes,
     bug17MeA.idPriv.toList⟩

/-- `bug17SendInp.argv` matches `Cmd.send (partyAddress .B)`. -/
theorem bug17SendInp_argv : bug17SendInp.argv = (Cmd.send (partyAddress .B)).argv := by
  dsimp only [bug17SendInp, pqSendInputs, CryptoVerification.SignalSession.pqInputs, bug17StA2]
  rfl

private theorem bug17_idKeyPairBytes_lt256 : bug17IdKeyPairBytes.length < 256 := by
  have hlen1 : (djbKey (keyPairOf realPEParams.C bug17MeA.idPriv).publicKey.bytes).length = 33 := by
    simp [djbKey, List.Vector.toList_length]
  have hlen2 : bug17MeA.idPriv.toList.length = 32 := List.Vector.toList_length _
  have hne1 : djbKey (keyPairOf realPEParams.C bug17MeA.idPriv).publicKey.bytes ≠ [] := by
    intro h0; simp [h0] at hlen1
  have hne2 : bug17MeA.idPriv.toList ≠ [] := by
    intro h0; simp [h0] at hlen2
  dsimp only [bug17IdKeyPairBytes, CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode,
    CryptoVerification.RecordCodecs.encodeProto3BytesField]
  simp only [hne1, hne2, ↓reduceIte, CryptoVerification.LibsignalProtoCodec.encodeBytesField,
    List.length_append, hlen1, hlen2]
  decide

private theorem bug17_reachable_gA2 :
    CryptoVerification.E2E.ReachablePqxdhSession realPEParams bug17MeA bug17XA bug17GA2 := by
  obtain ⟨_, _, _, _, hinit, _, _, _⟩ := bug17_init_spec
  have hR0 : CryptoVerification.E2E.ReachablePqxdhSession realPEParams bug17MeA bug17XA bug17GA0 :=
    .initiate bug17X .A bug17MeA bug17BundleB bug17TInit bug17XA bug17GA0 hinit
  have hR0for : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      bug17MeA bug17XA bug17GA0 :=
    reachablePqxdhSessionFor_partyAddress_iff.mpr hR0
  have hrec0 := reachPqFor_encodeRecord_le_1209331_of_eq hR0for rfl
  exact .send bug17Plaintext bug17SendSeed.toList hR0 (by omega)

/-- `bug17StA2` lies in `PqxdhPartyInSpecDomain realPEParams`. -/
theorem bug17_stA2_in_domain : PqxdhPartyInSpecDomain realPEParams bug17StA2 := by
  obtain ⟨_, _, _, _, _, hparty0, _, _⟩ := bug17_init_spec
  have hR2 := bug17_reachable_gA2
  have hR2for : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      bug17MeA bug17XA bug17GA2 :=
    reachablePqxdhSessionFor_partyAddress_iff.mpr hR2
  have hrec_le : (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => bug17XA) bug17GA2).length ≤
      1209331 :=
    reachPqFor_encodeRecord_le_1209331_of_eq hR2for rfl
  have hparty2 : bug17GA2.party = .A := by
    unfold bug17GA2 CryptoGames.LibsignalSession.Params.send
    split <;> exact hparty0
  refine ⟨?_, ?_, List.nodup_nil, List.nodup_nil, List.nodup_nil, List.nodup_nil⟩
  · intro x g hEq
    simp only [bug17StA2, Option.some.injEq, Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    exact ⟨⟨bug17GA2, hR2, rfl, rfl⟩, hparty2, by omega⟩
  · intro f hf
    simp only [CryptoVerification.SignalSession.encodeDir, bug17StA2, List.map_nil,
      List.flatten_nil, List.append_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hf
    have hcap : fileCapBytes = 2097152 := rfl
    rcases hf with ((rfl | rfl | rfl) | rfl) | rfl
    · dsimp only
      have htb : CryptoVerification.SignalSession.textBytes (partyAddress .A).text =
          bytesOfString (partyAddress .A).text :=
        LibsignalBinary.Proofs.Cli.AddressParamDefs.textBytes_validCliAddress
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_partyAddress .A)
      have hlen : (bytesOfString (partyAddress .A).text).length ≤ 8184 := by
        rw [bytesOfString, List.length_map, String.length_toList]
        have := (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_text_length
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_partyAddress .A)).2
        omega
      rw [hcap, htb]; exact ⟨by omega, fun _ => by omega⟩
    · dsimp only; rw [hcap]
      have hl : (CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode
          ⟨djbKey (keyPairOf realPEParams.C bug17MeA.idPriv).publicKey.bytes,
           bug17MeA.idPriv.toList⟩).length < 256 := bug17_idKeyPairBytes_lt256
      exact ⟨by omega, fun _ => by omega⟩
    · dsimp only; rw [hcap]; exact ⟨by decide, fun _ => by decide⟩
    · dsimp only; rw [hcap]
      have hl : (⟨⟨bug17BundleB.idPub⟩⟩ : IdentityKey).serialize.length = 33 := by
        simp [IdentityKey.serialize, PublicKey.serialize]
      exact ⟨by omega, fun _ => by omega⟩
    · dsimp only; rw [hcap]; exact ⟨by omega, fun _ => by omega⟩

private theorem session_encrypt_ok_local (C : Crypto)
    (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec)
    (spqr : CryptoGames.LibsignalSession.Spqr Bytes Bytes)
    (idA_key idB_key : IdentityKey) (spkPub : PublicKey)
    (ck0 : CryptoGames.Ratchet.ChainKey)
    (pA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey)
    (ephA : KeyPair) (sck : CryptoGames.LibsignalSession.ChainKey)
    (stA_pq0 stA_pq1 : Bytes) (salt1 : CryptoGames.HKDF.Salt)
    (pqMsg1 m rSend : Bytes) (addrs : Option Bytes)
    (hsck : (sck.index == BitVec.allOnes 32) = false)
    (hSpqrSend : spqr.send stA_pq0 rSend = some (stA_pq1, salt1, pqMsg1))
    (hSpqrSendPan : spqr.sendPanics stA_pq0 rSend = false) :
    let sBase := (((SessionState.new currentVersion idA_key idB_key pA.1
      stA_pq0).addReceiverChain spkPub ⟨ck0, 0#32⟩).setSenderChain
      ephA sck).setUnacknowledgedPreKeyMessage
    let mk := (sck.messageKeys C.F).generateKeys C.F salt1
    let ctext := CryptoGames.LibsignalSession.aesCbcEncrypt C.E mk.cipherKey mk.iv m
    let msg := SignalMessage.new C.F codec currentVersion mk.macKey addrs
      ephA.publicKey sck.index 0#32 ctext idA_key idB_key pqMsg1
    let sNext := { (((SessionState.new currentVersion idA_key idB_key pA.1
      stA_pq0).addReceiverChain spkPub ⟨ck0, 0#32⟩).setSenderChain
      ephA ⟨CryptoGames.HKDF.bytesToKey32
        (CryptoGames.Ratchet.chainHmac C.F sck.key CryptoGames.Ratchet.chainKeySeed),
        sck.index + 1#32⟩
      ).setUnacknowledgedPreKeyMessage with pqRatchetState := stA_pq1 }
    SessionState.messageEncrypt C codec spqr addrs m rSend sBase = (.ok msg, sNext) := by
  intro sBase mk ctext msg sNext
  have hFrom : Mut.exec OutgoingTripleRatchet.fromSessionState sBase =
      (.ok ⟨ephA, sck, 0, stA_pq0, currentVersion, idA_key, idB_key⟩,
       { sBase with pqRatchetState := [] }) := rfl
  unfold SessionState.messageEncrypt; rw [hFrom]
  dsimp only [OutgoingTripleRatchet.encrypt, Mut.exec, ExceptT.run, StateT.run, Id.run,
    monadLift, MonadLift.monadLift, MonadLiftT.monadLift, liftM, ExceptT.lift, Functor.map,
    StateT.map, bind, Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, pure, Pure.pure,
    ExceptT.pure, StateT.bind, StateT.pure, get, getThe, MonadStateOf.get, StateT.get]
  simp only [hSpqrSendPan, Bool.false_eq_true, ↓reduceIte]
  rw [hSpqrSend]
  dsimp only [CryptoGames.LibsignalSession.liftE, CryptoGames.LibsignalSession.ChainKey.nextChainKey,
    StateT.bind, ExceptT.bindCont, StateT.pure, set, MonadStateOf.set, StateT.set]
  have hsck_ne : sck.index ≠ BitVec.allOnes 32 := fun h => by
    rw [h, beq_self_eq_true] at hsck; cases hsck
  simp only [hsck_ne, ↓reduceIte]
  rfl

private theorem session_send0_eq {PQ : Type} (idA idB : IdentityKey) (spk : PublicKey)
    (rk ck0 ck1k : BitVec 256) (ephA : KeyPair) (st0 st1 : PQ) :
    { (((SessionState.new currentVersion idA idB rk st0).addReceiverChain
        spk ⟨ck0, 0#32⟩).setSenderChain ephA ⟨ck1k, (0#32 : BitVec 32) + 1#32⟩
      ).setUnacknowledgedPreKeyMessage with pqRatchetState := st1 } =
    (((SessionState.new currentVersion idA idB rk st1).addReceiverChain
        spk ⟨ck0, 0#32⟩).setSenderChain ephA ⟨ck1k, 1#32⟩).setUnacknowledgedPreKeyMessage := rfl

private theorem session_next_eq {PQ : Type} (idA idB : IdentityKey) (spk : PublicKey)
    (rk ck0 ck1k ck2k : BitVec 256) (ephA : KeyPair) (st1 st2 : PQ) :
    { (((SessionState.new currentVersion idA idB rk st1).addReceiverChain
        spk ⟨ck0, 0#32⟩).setSenderChain ephA ⟨ck2k, (1#32 : BitVec 32) + 1#32⟩
      ).setUnacknowledgedPreKeyMessage with pqRatchetState := st2 } =
    { (((SessionState.new currentVersion idA idB rk st1).addReceiverChain
        spk ⟨ck0, 0#32⟩).setSenderChain ephA ⟨ck1k, 1#32⟩
      ).setUnacknowledgedPreKeyMessage with
        senderChain := some ⟨ephA, ⟨ck2k, 2#32⟩⟩, pqRatchetState := st2 } := rfl

private theorem spqr_send_of_pad64 (F : ShaCompress) (K : MlKem) (st r : Bytes)
    (hr : 64 ≤ r.length) {res : Option (Bytes × Option (List.Vector (BitVec 8) 32) × Bytes)}
    (h : (spqrV1 F K).send st (coinsTapePad r) = res) :
    (spqrV1 F K).send st r = res := by
  have hEq := send_fst_coinsTapePad_64 F K st r hr
  rw [spqrV1_eq] at h ⊢
  dsimp only [toSpqrModel] at h ⊢
  rwa [← hEq]

private theorem spqr_sendPanicsB_of_send_some (W : PEParams) (st r : Bytes)
    (hr : 64 ≤ r.length) {res : Bytes × Option (List.Vector (BitVec 8) 32) × Bytes}
    (h : (pqxdhSpqrSession W).send st r = some res) :
    CryptoVerification.LibsignalSpqrV1.sendPanicsB (spqrDeps W.C.F W.Q.K) (spqrHkdfWith W.C.F)
      st (coinsTapePad r) = false := by
  have hPan := spqrPq_sendPanics_false_of_send_some W st r h
  have hEq := send_fst_coinsTapePad_64 W.C.F W.Q.K st r hr
  rw [sendPanicsB_eq_sendPanicsPureB]
  unfold CryptoVerification.LibsignalSpqrV1.sendPanicsPureB
  rw [hEq]
  dsimp only [pqxdhSpqrSession, CryptoVerification.LibsignalSpqrV1.spqrV1Session,
    CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith] at hPan
  rw [spqrV1_eq] at hPan
  exact hPan

private theorem applyOtrProto_ofSession_eq (x : RecordExtras) (g : CryptoGames.LibsignalSession.GhostState Bytes)
    (idA idB : IdentityKey) (spk : PublicKey) (rk ck0 ck1k ck2k : BitVec 256)
    (ephA : KeyPair) (st1 st2 : Bytes)
    (hg : g.session = (((SessionState.new currentVersion idA idB rk st1).addReceiverChain
        spk ⟨ck0, 0#32⟩).setSenderChain ephA ⟨ck1k, 1#32⟩).setUnacknowledgedPreKeyMessage) :
    let otr2 : OutgoingTripleRatchet Bytes :=
      ⟨ephA, ⟨ck2k, 2#32⟩, 0, st2, currentVersion, idA, idB⟩
    let sA2 := { (((SessionState.new currentVersion idA idB rk st1).addReceiverChain
        spk ⟨ck0, 0#32⟩).setSenderChain ephA ⟨ck1k, 1#32⟩).setUnacknowledgedPreKeyMessage with
        senderChain := some ⟨ephA, ⟨ck2k, 2#32⟩⟩, pqRatchetState := st2 }
    LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyOtrProto otr2 (.ofSession (pqSessionOf x g)) =
      .ofSession (pqSessionOf x { g with session := sA2 }) := by
  intro otr2 sA2
  simp [LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyOtrProto,
    LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyOtrChain,
    ProtoSessionData.ofSession, pqSessionOf,
    LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainData.ofSenderChain,
    SessionState.setUnacknowledgedPreKeyMessage, SessionState.setSenderChain,
    hg, sA2, otr2]

/-! ## 4. No-ML-KEM Certificate & Clean `cliExecPre` + Committed `"identity-key-pair"` -/

private theorem commitDirChanges_single_ne (entries : FsPath → Option FsEntry)
    (dir name content : List (BitVec 8)) (p : FsPath) (hdir : dir.isEmpty = false)
    (hne : normalizePath (cStringOfBytes (dir ++ [0x2f#8] ++ name)) ≠ p) :
    commitDirChanges dir entries [(name, content)] p = entries p := by
  unfold commitDirChanges AtomSep.updateFsEntries
    LibsignalBinary.Proofs.Cli.StoresDefs.dirEffectivePath
    LibsignalBinary.Proofs.Cli.ParseDefs.pathBytes
  simp only [hdir, Bool.false_eq_true, ↓reduceIte]
  dsimp only [commitDirChanges]
  have hbeq : (p == normalizePath (cStringOfBytes (dir ++ [0x2f#8] ++ name))) = false :=
    beq_false_of_ne (Ne.symm hne)
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte]

/-- Standalone no-ML-KEM theorem for `bug17StA2`'s SPQR V1 state (ready for `Hooks v2.2`
`allowMlKem := False`). -/
theorem bug17_spqr_send_no_mlkem :
    ∀ stPb pb st0,
      CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState bug17GA2.session.pqRatchetState = .ok stPb →
      stPb.inner = some (.v1 pb) →
      States.from_pb spqrPolyApi (spqrAuthApi realCrypto.F) pb = .ok st0 →
      (∀ s, st0 = .keysUnsampled s → False) ∧
      (∀ s, st0 = .headerReceived s → False) := by
  obtain ⟨pA, ck0, pqr0, ephA, _, hparty0, _, hsess0⟩ := bug17_init_spec
  obtain ⟨stA_pq1, _, salt1, _, pqMsg1, _, hSpqr1_raw, _, _, hNoMl⟩ :=
    spqr_send1_and_send2 realPEParams.C.F realPEParams.Q.K pqr0 bug17SendSeed
      (coinsTapePad bug17SendSeed.toList)
  have hSpqr1 : (pqxdhSpqrSession realPEParams).send
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0) bug17SendSeed.toList =
      some (stA_pq1, salt1, pqMsg1) := by
    rw [pqxdhSpqrSession_send_eq, pqxdhSpqrSession_init_eq]; exact hSpqr1_raw
  have hPan1 := spqrPq_sendPanics_false_of_send_some realPEParams
    ((pqxdhSpqrSession realPEParams).init .a2b pqr0) bug17SendSeed.toList hSpqr1
  have hpq_eq : bug17GA2.session.pqRatchetState = stA_pq1 := by
    unfold bug17GA2 CryptoGames.LibsignalSession.Params.send
    rw [show (CryptoVerification.E2E.pqxdhSessionParams realPEParams).sendAddrs bug17GA0.party =
        serializedPartyAddresses CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B
      by rw [hparty0]; rfl]
    dsimp only [CryptoVerification.E2E.pqxdhSessionParams]
    rw [hsess0,
      session_encrypt_ok_local realPEParams.C protoSignalCodec (pqxdhSpqrSession realPEParams)
        ⟨(keyPairOf realPEParams.C bug17MeA.idPriv).publicKey⟩ ⟨⟨bug17BundleB.idPub⟩⟩
        ⟨bug17BundleB.spkPub⟩ ck0 pA ephA ⟨pA.2, 0#32⟩
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0) stA_pq1 salt1 pqMsg1
        bug17Plaintext bug17SendSeed.toList _ rfl hSpqr1 hPan1]
  rw [hpq_eq]
  exact hNoMl

/-- Empty initial `StoresState` (`cli_run` entry state). -/
@[expose] def emptyStoresState : StoresState :=
  { identityOwn := [], identityPeers := [], signed := [], kyberOneTime := [],
    kyberLastResort := [], oneTime := [], sessions := [], pubDir := [] }

/-- Main pure witness theorem for `Synthetic/Bug17`:
- `cliExecPre` holds for clean `bug17Hops` on `bug17SendInp`,
- `cliRunEval` succeeds with `.ok (st', outBytes)`, and
- `"identity-key-pair"` remains readable in `commitStoresEntries fs0.entries st'` with
  `bug17IdKeyPairBytes` (`length ≤ FILE_CAP`) and no ancestor walk error. -/
theorem bug17_send_exec :
    let fs0 := initFsState (cliProcessInputs bug17SendInp)
    let cmd := Cmd.send (partyAddress .B)
    let rName := bytesOfString (partyAddress .B).name
    let rDev := BitVec.ofNat 8 (partyAddress .B).device
    cliExecPre (cliRunDom bug17Hops) (cliRunEval bug17Hops) cmd fs0.entries
      bug17SendSeed.toList bug17Plaintext ∧
    ∃ idPeerK idPeerV sessK sessV outBytes,
      let st' : StoresState :=
        { identityPeers := [(idPeerK, idPeerV)], sessions := [(sessK, sessV)] }
      cliRunEval bug17Hops fs0.entries (.send rName rDev) emptyStoresState
        bug17Plaintext bug17SendSeed.toList = .ok (st', outBytes) ∧
      CommitStoresValid fs0.entries st' ∧
      outBytes.length < 2 ^ 64 ∧
      commitStoresEntries fs0.entries st' (normalizePath (cStringOfBytes idKeyPairPathBytes)) =
        some (.file bug17IdKeyPairBytes) ∧
      ancestorWalkErrno? { entries := commitStoresEntries fs0.entries st' }
        (cStringOfBytes idKeyPairPathBytes) = none ∧
      bug17IdKeyPairBytes.length ≤ FILE_CAP := by
  intro fs0 cmd rName rDev
  have hpair := validAddressPair_partyAddress
  have hdom : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A) (partyAddress .B) bug17StA2 :=
    pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr bug17_stA2_in_domain
  have hlaws := cliProtocolFullLawsFor_holds
  obtain ⟨pA, ck0, pqr0, ephA, _, hparty0, hepoch0, hsess0⟩ := bug17_init_spec
  obtain ⟨stA_pq1, stA_pq2, salt1, salt2, pqMsg1, pqMsg2, hSpqr1_raw, hSpqr2, hpq2Len, hNoMl⟩ :=
    spqr_send1_and_send2 realCrypto.F realPqxdhPrims.K pqr0 bug17SendSeed
      (coinsTapePad bug17SendSeed.toList)
  have hSpqr1 : (pqxdhSpqrSession realPEParams).send
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0) bug17SendSeed.toList =
      some (stA_pq1, salt1, pqMsg1) := by
    rw [pqxdhSpqrSession_send_eq, pqxdhSpqrSession_init_eq]
    rw [show realPEParams.C.F = realCrypto.F from rfl,
        show realPEParams.Q.K = realPqxdhPrims.K from rfl]
    exact hSpqr1_raw
  have hPan1 := spqrPq_sendPanics_false_of_send_some realPEParams
    ((pqxdhSpqrSession realPEParams).init .a2b pqr0) bug17SendSeed.toList hSpqr1
  have h64 : 64 ≤ bug17SendSeed.toList.length := by decide
  have hSpqr2_raw : (pqxdhSpqrSession realPEParams).send stA_pq1 bug17SendSeed.toList =
      some (stA_pq2, salt2, pqMsg2) := by
    rw [pqxdhSpqrSession_send_eq, show realPEParams.C.F = realCrypto.F from rfl,
        show realPEParams.Q.K = realPqxdhPrims.K from rfl]
    exact spqr_send_of_pad64 realCrypto.F realPqxdhPrims.K stA_pq1 bug17SendSeed.toList h64 hSpqr2
  have hPan2_raw := spqrPq_sendPanics_false_of_send_some realPEParams stA_pq1
    bug17SendSeed.toList hSpqr2_raw
  have hPan2_b : CryptoVerification.LibsignalSpqrV1.sendPanicsB
      (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
      stA_pq1 (coinsTapePad bug17SendSeed.toList) = false := by
    have hp := spqr_sendPanicsB_of_send_some realPEParams stA_pq1 bug17SendSeed.toList h64 hSpqr2_raw
    rwa [show realPEParams.C.F = realCrypto.F from rfl,
         show realPEParams.Q.K = realPqxdhPrims.K from rfl] at hp
  set idA_key : IdentityKey := ⟨(keyPairOf realPEParams.C bug17MeA.idPriv).publicKey⟩
  set idB_key : IdentityKey := ⟨⟨bug17BundleB.idPub⟩⟩
  set ck1_key := CryptoGames.HKDF.bytesToKey32
    (CryptoGames.Ratchet.chainHmac realCrypto.F pA.2 CryptoGames.Ratchet.chainKeySeed)
  set ck1 : CryptoGames.LibsignalSession.ChainKey := ⟨ck1_key, 1#32⟩
  set addrsClean := serializedPartyAddresses
    CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B
  set sA1 := (((SessionState.new currentVersion idA_key idB_key pA.1
    stA_pq1).addReceiverChain ⟨bug17BundleB.spkPub⟩ ⟨ck0, 0#32⟩).setSenderChain
    ephA ck1).setUnacknowledgedPreKeyMessage
  have hsA2_eq : bug17GA2 = { bug17GA0 with session := sA1, epoch := 1 } := by
    unfold bug17GA2 CryptoGames.LibsignalSession.Params.send
    rw [show (CryptoVerification.E2E.pqxdhSessionParams realPEParams).sendAddrs bug17GA0.party =
        addrsClean by rw [hparty0]; rfl]
    dsimp only [CryptoVerification.E2E.pqxdhSessionParams]
    rw [show realPEParams.C = realCrypto from rfl, hsess0,
      session_encrypt_ok_local realCrypto protoSignalCodec (pqxdhSpqrSession realPEParams)
        idA_key idB_key ⟨bug17BundleB.spkPub⟩ ck0 pA ephA ⟨pA.2, 0#32⟩
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0) stA_pq1 salt1 pqMsg1
        bug17Plaintext bug17SendSeed.toList addrsClean rfl hSpqr1 hPan1]
    have hsi : bug17GA0.party.sendsIn 0 = false := by rw [hparty0]; decide
    simp only [hepoch0, hsi, Bool.false_eq_true, ↓reduceIte]
    exact congrArg (fun s => { bug17GA0 with session := s, epoch := 1 })
      (session_send0_eq idA_key idB_key ⟨bug17BundleB.spkPub⟩ pA.1 ck0 ck1_key ephA _ stA_pq1)
  have hsess2 : bug17GA2.session = sA1 := by rw [hsA2_eq]
  have hparty2 : bug17GA2.party = .A := by rw [hsA2_eq]; exact hparty0
  have hepoch2 : bug17GA2.epoch = 1 := by rw [hsA2_eq]
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := bug17StA2)
    (cmd := cmd) (extra := []) (coins := bug17SendSeed.toList) (stdin := bug17Plaintext)
    hpair (by intro _ h; cases h) (by intro _ h; cases h)
  have hload := evalLoadSession_pqInputsFor hlaws hpair hdom
    (cmd := cmd) (extra := []) (coins := bug17SendSeed.toList) (stdin := bug17Plaintext)
    (by intro _ h; cases h) (by intro _ h; cases h)
  have hstores := storesEval_pqInputsFor hpair hdom
    (cmd := cmd) (extra := []) (coins := bug17SendSeed.toList) (stdin := bug17Plaintext)
    (by intro _ h; cases h) (by intro _ h; cases h)
  have hres_own := hstores.1
  have hpeer := hstores.2.2.2.1
  have hR2 : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      bug17MeA bug17XA bug17GA2 :=
    reachablePqxdhSessionFor_partyAddress_iff.mpr bug17_reachable_gA2
  have hb := reachPqFor_session_clone_bounds hR2 rfl
  have hparts := sessionDataParts_reachPqFor hR2 rfl
  have hotr_extr := hlaws.otrExtract_ofSession bug17XA bug17GA2
    (reachPqFor_senderChainClamped hR2)
  set otr1 : OutgoingTripleRatchet (List (BitVec 8)) :=
    ⟨ephA, ck1, 0, stA_pq1, currentVersion, idA_key, idB_key⟩
  have hotr_eq : bug17ProtocolOps.otrExtract (.ofSession (pqSessionOf bug17XA bug17GA2)) =
      .ok otr1 := by
    dsimp only [bug17ProtocolOps]; rw [hotr_extr, hsess2]; rfl
  set mk2 := (ck1.messageKeys realCrypto.F).generateKeys realCrypto.F salt2
  set ctext2 := CryptoGames.LibsignalSession.aesCbcEncrypt realCrypto.E mk2.cipherKey mk2.iv
    bug17Plaintext
  set serAddrsAB := LibsignalBinary.Proofs.Cli.AddressParamDefs.serializeAddresses
    (partyAddress .A) (partyAddress .B)
  have haEq : addrsClean = some serAddrsAB :=
    LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor_eq_serializeAddresses
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_partyAddress .A)
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_partyAddress .B)
  set sm2 := SignalMessage.new realCrypto.F protoSignalCodec currentVersion mk2.macKey
    (some serAddrsAB) ephA.publicKey 1#32 0#32 ctext2 idA_key idB_key pqMsg2
  set ck2_key := CryptoGames.HKDF.bytesToKey32
    (CryptoGames.Ratchet.chainHmac realCrypto.F ck1.key CryptoGames.Ratchet.chainKeySeed)
  set otr2 : OutgoingTripleRatchet (List (BitVec 8)) :=
    { otr1 with senderChainKey := ⟨ck2_key, 2#32⟩, pqrState := stA_pq2 }
  have hotr_eval : ∀ serAddrs,
      bug17StoresSpqrOps.otrEncryptEval realCrypto.F realPqxdhPrims.K otr1
        bug17Plaintext serAddrs (coinsTapePad bug17SendSeed.toList) =
        .ok (SignalMessage.new realCrypto.F protoSignalCodec currentVersion mk2.macKey
          serAddrs ephA.publicKey 1#32 0#32 ctext2 idA_key idB_key pqMsg2, otr2) := by
    intro serAddrs
    dsimp only [bug17StoresSpqrOps, concreteStoresSpqrOps]
    unfold otrEncryptPureWith bug17SignalMessageNew
    dsimp only [otr1]
    rw [hSpqr2]
    dsimp only [ck1]
    rw [show (1#32 : BitVec 32) + 1 = 2#32 from rfl,
        show (0 : BitVec 32) = 0#32 from rfl,
        show CryptoGames.AES256.aes256Enc = realCrypto.E from rfl]
    rfl
  have hnew_le : otr2.pqrState.length ≤ 286196 :=
    topStateTight_length_le _ _ (topStateTight_send _ _
      (by have ht := reachPqFor_topStateTight hR2; rw [hsess2] at ht; exact ht) hSpqr2)
  have hser_sd : PoolSerializeBounded []
      (some (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyOtrProto otr2
        (.ofSession (pqSessionOf bug17XA bug17GA2)))) :=
    hlaws.sessSerBounded_of_bounded [] _ (by simp) nofun
      (sessionDataBounded_of_parts (sessionDataParts_applyOtrProto hparts hnew_le))
  set lName := bytesOfString (partyAddress .A).name
  set lDev := BitVec.ofNat 8 (partyAddress .A).device
  have hfs0_eq : fs0.entries = (initFsState (cliProcessInputs
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor realPEParams
        (partyAddress .A) (partyAddress .B) bug17StA2 cmd []
        bug17SendSeed.toList bug17Plaintext))).entries := by
    dsimp only [fs0, bug17SendInp, cmd]
    rw [← pqSendInputsFor_partyAddress]; rfl
  have hres_own' : LibsignalBinary.Proofs.Cli.MainRunDefs.resolveOwnAddress? fs0.entries [] =
      some (lName, lDev) := by rw [hfs0_eq]; exact hres_own
  have hpeer' : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalPeerIdentity fs0.entries [] rName =
      some (some idB_key) := by rw [hfs0_eq]; exact hpeer
  have hload' : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession sessDec
      fs0.entries [] rName rDev =
      some (some ([], some (.ofSession (pqSessionOf bug17XA bug17GA2)))) := by
    rw [hfs0_eq]; exact hload
  have hpend2 : bug17GA2.session.pendingPreKey = true := by rw [hsess2]; rfl
  have hrem2 : bug17GA2.session.remoteIdentity = some idB_key := by rw [hsess2]; rfl
  have hsc2 : bug17GA2.session.senderChain = some ⟨ephA, ck1⟩ := by rw [hsess2]; rfl
  have hp_len (Q : Party) :
      (bytesOfString (addrOfParty (partyAddress .A) (partyAddress .B) Q).name).length ≤ 8180 := by
    cases Q <;> decide
  have hdom_enc : ratchetEncDom realCrypto.F realPqxdhPrims.K bug17ProtocolOps bug17StoresSpqrOps
      fs0.entries bug17Plaintext rName rDev lName lDev [] [] [] bug17SendSeed.toList := by
    refine ⟨hp_len .B, hp_len .A,
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .B),
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .A),
      by rw [hfs0_eq]; exact ext_dirValidRead_nil _ _ _ ▸
        hdvr.2.2.2.2.1 (partyAddress .B) (validCliAddress_of_pair hpair .B) [] nofun,
      by rw [hfs0_eq]; exact ext_dirValidRead_nil _ _ _ ▸
        hdvr.2.2.2.1 (partyAddress .B) (validCliAddress_of_pair hpair .B) [] nofun,
      by decide, by decide, fun bs hg hne => by
        rw [hfs0_eq] at hg
        exact sessDeserBounded_pqInputsFor (cmd := cmd) (extra := []) (coins := bug17SendSeed.toList)
          (stdin := bug17Plaintext) hlaws hpair hdom (by intro _ h; cases h)
          (by intro _ h; cases h) hg hne, ?_⟩
    intro prev curr hls
    dsimp only [bug17StoresSpqrOps, concreteStoresSpqrOps] at hls
    rw [hload'] at hls
    simp only [Option.some.injEq, Prod.mk.injEq] at hls
    rcases hls with ⟨rfl, rfl⟩
    refine ⟨rfl, fun sd hsd => ?_⟩
    injection hsd with hsd'; subst hsd'
    refine ⟨by dsimp only [ProtoSessionData.ofSession, pqSessionOf]; rw [hrem2]
               simp [IdentityKey.serialize, PublicKey.serialize],
      fun p hp0 => ?_, fun otr hotr => ?_, ?_⟩
    · dsimp only [ProtoSessionData.ofSession, pqSessionOf] at hp0
      simp only [hpend2, ↓reduceIte, Option.map_some, Option.some.injEq] at hp0
      subst hp0
      dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoPendingPreKeyData.ofModel]
      rw [hb.2.2.2.2.2.2.2.2.2.1]; decide
    · rw [hotr_eq] at hotr; injection hotr with hotr'; subst hotr'
      have hml_ok : SpqrSendMlKemOk realCrypto.F False otr1.pqrState :=
        Or.inr fun stPb pb st0 h1 h2 h3 =>
          let h := hNoMl stPb pb st0 h1 h2 h3
          ⟨fun s hs => h.1 s hs, fun s hs => h.2 s hs⟩
      refine ⟨hb.2.2.2.2.2.2.1, ?_, fun _ => hml_ok, fun _ => hml_ok,
        fun serAddrs sm otr' henc => ?_⟩
      · have hle := hb.2.2.2.1
        dsimp only [ProtoSessionData.ofSession, pqSessionOf] at hle
        rw [hsess2] at hle
        exact Nat.le_trans hle (by decide)
      · rw [hotr_eval serAddrs] at henc
        injection henc with hp'; rcases Prod.mk.inj hp' with ⟨rfl, rfl⟩
        refine ⟨by dsimp only [bug17ProtocolOps, bug17StoresSpqrOps, concreteStoresSpqrOps]
                   rw [hlaws.otrSessionAfter_apply]; exact hser_sd,
          hser_sd, fun opkId kpkId tvSec tvNsec bk kyberCtOpt spkId hun hser_le => ?_⟩
        unfold LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.PksmNewBounded
          LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.optKyberLen
        dsimp only [bug17ProtocolOps] at hun
        rw [hlaws.unackEval_ofSession hR2 rfl, hpend2] at hun
        simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hun
        rcases hun with ⟨_, hkpk, _, _, _, hkyb, _⟩
        have hopt_le : (match kpkId, kyberCtOpt with
            | some _, some bs => 16 + bs.length | _, _ => 0) ≤ 1600 := by
          rw [← hkpk, ← hkyb]
          cases hxk : bug17XA.kyber with
          | none => simp
          | some ky =>
            dsimp only [Option.map]
            rw [hb.2.2.2.2.2.2.2.2.2.2.2.2.2 ky hxk]; decide
        have hsm_le : (SignalMessage.new realCrypto.F protoSignalCodec currentVersion mk2.macKey
            serAddrs ephA.publicKey 1#32 0#32 ctext2 idA_key idB_key pqMsg2).serialized.length ≤
            bug17Plaintext.length + 512 :=
          signalMessage_new_len_le hpq2Len (by intro bs hbs; exact hser_le bs hbs)
        have hpt1 : bug17Plaintext.length = 1 := rfl
        cases kpkId <;> cases kyberCtOpt <;> dsimp only at hopt_le ⊢ <;> omega
    · intro opkId kpkId tvSec tvNsec bk kyberCtOpt spkId hun
      dsimp only [bug17ProtocolOps] at hun
      rw [hlaws.unackEval_ofSession hR2 rfl, hpend2] at hun
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hun
      rcases hun with ⟨_, _, htvS, htvN, _, hkyb, _⟩
      refine ⟨by rw [← htvS, hb.2.2.2.2.2.2.2.2.2.1]; decide,
        by rw [← htvS, hb.2.2.2.2.2.2.2.2.2.1]; decide,
        by rw [← htvN]; decide,
        by rw [← hkyb]; intro bs hbs; cases hxk : bug17XA.kyber with
          | none => simp [hxk] at hbs
          | some ky => simp [hxk] at hbs; subst hbs; rw [hb.2.2.2.2.2.2.2.2.2.2.2.2.2 ky hxk]; decide⟩
  have hfull_dom : ratchetEncFullDom realCrypto.F realPqxdhPrims.K bug17ProtocolOps bug17StoresSpqrOps
      fs0.entries bug17Plaintext rName rDev lName lDev [] [] [] bug17SendSeed.toList := by
    refine ⟨hdom_enc, fun prev sd otr hls hotr => ?_⟩
    dsimp only [bug17StoresSpqrOps, concreteStoresSpqrOps] at hls
    rw [hload'] at hls
    simp only [Option.some.injEq, Prod.mk.injEq] at hls
    rcases hls with ⟨_, rfl⟩
    rw [hotr_eq] at hotr; injection hotr with hotr'; subst hotr'
    refine ⟨hlaws.otrPqrValid_topStateTight _
        (by have ht := reachPqFor_topStateTight hR2; rw [hsess2] at ht; exact ht),
      fun h => by dsimp only [otr1, ck1] at h; exact absurd h (by decide),
      Or.inr (fun stPb pb st0 h1 h2 h3 =>
        let h := hNoMl stPb pb st0 h1 h2 h3
        ⟨fun s hs => False.elim (h.1 s hs), fun s hs => False.elim (h.2 s hs)⟩)⟩
  set sA2 := { sA1 with senderChain := some ⟨ephA, ⟨ck2_key, 2#32⟩⟩, pqRatchetState := stA_pq2 }
  have hga2_eq : LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyOtrProto otr2
      (.ofSession (pqSessionOf bug17XA bug17GA2)) =
      .ofSession (pqSessionOf bug17XA { bug17GA2 with session := sA2 }) :=
    applyOtrProto_ofSession_eq bug17XA bug17GA2 idA_key idB_key ⟨bug17BundleB.spkPub⟩
      pA.1 ck0 ck1_key ck2_key ephA stA_pq1 stA_pq2 hsess2
  have hR3 : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      bug17MeA bug17XA { bug17GA2 with session := sA2, epoch := 1 } := by
    have hsend := ReachablePqxdhSessionFor.send bug17Plaintext bug17SendSeed.toList hR2
      (by have := reachPqFor_encodeRecord_le_1209331_of_eq hR2 rfl; omega)
    have hmod_step : ((LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor
        realPEParams (partyAddress .A) (partyAddress .B)).send bug17GA2 bug17Plaintext
        bug17SendSeed.toList).1 = { bug17GA2 with session := sA2, epoch := 1 } := by
      have hEnc := session_encrypt_ok_local realCrypto protoSignalCodec
        (pqxdhSpqrSession realPEParams) idA_key idB_key ⟨bug17BundleB.spkPub⟩ ck0 pA ephA ck1
        stA_pq1 stA_pq2 salt2 pqMsg2 bug17Plaintext bug17SendSeed.toList addrsClean
        (by dsimp only [ck1]; decide) hSpqr2_raw hPan2_raw
      unfold CryptoGames.LibsignalSession.Params.send
      rw [LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor_partyAddress]
      rw [show (CryptoVerification.E2E.pqxdhSessionParams realPEParams).sendAddrs bug17GA2.party =
          addrsClean by rw [hparty2]; rfl]
      dsimp only [CryptoVerification.E2E.pqxdhSessionParams]
      rw [show realPEParams.C = realCrypto from rfl, hsess2, hEnc]
      have hsi : bug17GA2.party.sendsIn 1 = true := by rw [hparty2]; decide
      simp only [hepoch2, hsi, ↓reduceIte]
      exact congrArg (fun s => { bug17GA2 with session := s, epoch := 1 })
        (session_next_eq idA_key idB_key ⟨bug17BundleB.spkPub⟩ pA.1 ck0 ck1_key ck2_key ephA
          stA_pq1 stA_pq2)
    rwa [hmod_step] at hsend
  let kybPay : Option CryptoGames.LibsignalSessionApi.KyberPayload :=
    bug17XA.kyber.map fun k => ⟨k.preKeyId, k.ciphertext⟩
  set pksm2 := CryptoGames.LibsignalSessionApi.PreKeySignalMessage.new currentVersion
    bug17XA.localRegistrationId bug17XA.pending.preKeyId bug17XA.pending.signedPreKeyId
    kybPay bug17XA.pending.baseKey idA_key sm2
  have hserAddrs_eq :
      LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.serializeProtocolAddresses
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse
        lName (BitVec.zeroExtend 32 lDev) rName (BitVec.zeroExtend 32 rDev) =
      some serAddrsAB := by
    have h1 := LibsignalBinary.Proofs.Cli.MainBridge5.serializeAddrs_send_for
      realPEParams (partyAddress .A) (partyAddress .B) hpair .A
    dsimp only [addrOfParty, Party.other] at h1
    rw [LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor_partyAddress] at h1
    exact h1.trans haEq
  have henc_val : ratchetEncEval realCrypto.F realPqxdhPrims.K bug17ProtocolOps bug17StoresSpqrOps
      fs0.entries bug17Plaintext rName rDev lName lDev [] [] [] bug17SendSeed.toList =
      .ok (.preKey pksm2 sm2.addresses, [], [(rName, idB_key.publicKey.serialize)],
        [(addressTextBytes rName rDev,
          CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => bug17XA)
            { bug17GA2 with session := sA2 })]) := by
    unfold ratchetEncEval
    have hload_b : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession
        bug17StoresSpqrOps.sessDec fs0.entries [] rName rDev =
        some (some ([], some (.ofSession (pqSessionOf bug17XA bug17GA2)))) := hload'
    rw [hload_b]; dsimp only
    rw [hotr_eq]; dsimp only
    have hrem_ne : (ProtoSessionData.ofSession (pqSessionOf bug17XA bug17GA2)).remoteIdentityPublic.isEmpty =
        false := by
      dsimp only [ProtoSessionData.ofSession, pqSessionOf]; rw [hrem2]
      simp [IdentityKey.serialize, PublicKey.serialize]
    have hrem_dec : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
        (ProtoSessionData.ofSession (pqSessionOf bug17XA bug17GA2)).remoteIdentityPublic =
        .ok idB_key := by
      dsimp only [ProtoSessionData.ofSession, pqSessionOf]; rw [hrem2]
      dsimp only [Option.map, Option.getD,
        LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey,
        IdentityKey.serialize, PublicKey.serialize, PublicKey.deserialize]
      simp only [CryptoGames.LibsignalSession.djbType, ne_eq, not_true_eq_false, ↓reduceIte,
        List.Vector.toList_length, le_refl, ↓reduceDIte, Except.map]
      exact congrArg Except.ok (congrArg IdentityKey.mk (congrArg PublicKey.mk
        (List.Vector.eq _ _ (by dsimp only [List.Vector.toList]; rw [List.take_of_length_le (by simp)]))))
    simp only [hrem_ne, Bool.false_eq_true, ↓reduceIte, hrem_dec, Except.map]
    have hunack : bug17ProtocolOps.unackEval (.ofSession (pqSessionOf bug17XA bug17GA2)) =
        some (some (bug17XA.pending.preKeyId, bug17XA.kyber.map (·.preKeyId),
          0#64, 0#32, bug17XA.pending.baseKey, bug17XA.kyber.map (·.ciphertext),
          bug17XA.pending.signedPreKeyId)) := by
      dsimp only [bug17ProtocolOps]
      rw [hlaws.unackEval_ofSession hR2 rfl, hpend2, hb.2.2.2.2.2.2.2.2.2.1]; rfl
    rw [hunack]; dsimp only
    have htv_ok : ((0#64 + 2592000#64 : BitVec 64).slt 0#64) = false := by decide
    have hnot_pan : CryptoVerification.LibsignalSpqrV1.sendPanicsB
        (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
        otr1.pqrState (coinsTapePad bug17SendSeed.toList) = false := hPan2_b
    simp only [htv_ok, hnot_pan, show (otr1.senderChainKey.index == BitVec.allOnes 32) = false from rfl,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte, hserAddrs_eq]
    rw [hotr_eval]; dsimp only
    have hpksm_ok : ∀ ky, bug17ProtocolOps.pksmBuild otr2.sessionVersion
        (ProtoSessionData.ofSession (pqSessionOf bug17XA bug17GA2)).localRegistrationId
        bug17XA.pending.preKeyId bug17XA.pending.signedPreKeyId ky
        bug17XA.pending.baseKey otr2.localIdentityKey sm2 =
        .ok (CryptoGames.LibsignalSessionApi.PreKeySignalMessage.new currentVersion
          bug17XA.localRegistrationId bug17XA.pending.preKeyId bug17XA.pending.signedPreKeyId
          ky bug17XA.pending.baseKey idA_key sm2) := fun ky => by
      dsimp only [bug17ProtocolOps]; rw [hlaws.pksmBuild_eq]; rfl
    rw [hpksm_ok]; dsimp only
    unfold ratchetEncFinish
    rw [hpeer']; dsimp only
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hser_eq : bug17StoresSpqrOps.sessEnc []
        (some (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyOtrProto otr2
          (.ofSession (pqSessionOf bug17XA bug17GA2)))) =
        some (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => bug17XA)
          { bug17GA2 with session := sA2 }) := by
      dsimp only [bug17StoresSpqrOps, concreteStoresSpqrOps]
      rw [hga2_eq]
      exact hlaws.sessEnc_curr hR3 rfl
    rw [hser_eq]
    dsimp only [pksm2, kybPay]
    cases bug17XA.kyber <;> rfl
  have hsm2_len : sm2.serialized.length ≤ bug17Plaintext.length + 512 :=
    signalMessage_new_len_le hpq2Len (by
      rintro _ ⟨rfl⟩
      have hlen36 : serAddrsAB.length = 36 := by decide
      omega)
  have hcm_len : ∀ cm c1 c2 c3,
      ratchetEncEval realCrypto.F realPqxdhPrims.K bug17ProtocolOps bug17StoresSpqrOps
        fs0.entries bug17Plaintext rName rDev lName lDev [] [] [] bug17SendSeed.toList =
        .ok (cm, c1, c2, c3) →
      cmSerializedLen cm ≤ bug17Plaintext.length + 65536 := by
    intro cm c1 c2 c3 hok
    rw [henc_val] at hok; injection hok with hp'; rcases Prod.mk.inj hp' with ⟨rfl, _⟩
    dsimp only [cmSerializedLen, pksm2]
    unfold CryptoGames.LibsignalSessionApi.PreKeySignalMessage.new
      CryptoGames.LibsignalSessionApi.ProtoPreKeySignalMessage.encode IdentityKey.serialize
    dsimp only; simp only [List.length_cons, List.length_append]
    have hu (t : Nat) (ht : 8 * t < 128) (o : Option (BitVec 32)) :
        (CryptoGames.LibsignalSessionApi.Prost.uint32Field t o).length ≤ 11 := by
      cases o with
      | none => simp [CryptoGames.LibsignalSessionApi.Prost.uint32Field]
      | some v =>
        unfold CryptoGames.LibsignalSessionApi.Prost.uint32Field
        rw [List.length_append, prostKey_len_one (by omega),
          prostVarint_eq_encodeVarint (by have := v.isLt; omega)]
        have := varintAux_len_le 10 (BitVec.ofNat 64 v.toNat)
        unfold CryptoVerification.LibsignalProtoCodec.encodeVarint; omega
    have hb33 (t : Nat) (ht : 8 * t + 2 < 128) (pk : PublicKey) :
        (CryptoGames.LibsignalSessionApi.Prost.bytesField t (some pk.serialize)).length ≤ 45 := by
      unfold CryptoGames.LibsignalSessionApi.Prost.bytesField
      rw [List.length_append, List.length_append, prostKey_len_one ht,
        show pk.serialize.length = 33 by simp [PublicKey.serialize], prostVarint_len_one (by omega)]
      omega
    have hf4 : (CryptoGames.LibsignalSessionApi.Prost.bytesField 4 (some sm2.serialized)).length ≤
        sm2.serialized.length + 11 := by
      unfold CryptoGames.LibsignalSessionApi.Prost.bytesField
      rw [List.length_append, List.length_append, prostKey_len_one (by omega),
        prostVarint_eq_encodeVarint (by simp [bug17Plaintext] at hsm2_len; omega)]
      have := varintAux_len_le 10 (BitVec.ofNat 64 sm2.serialized.length)
      unfold CryptoVerification.LibsignalProtoCodec.encodeVarint; omega
    have hf78 : (CryptoGames.LibsignalSessionApi.Prost.uint32Field 7 (kybPay.map (·.preKeyId))).length +
        (CryptoGames.LibsignalSessionApi.Prost.bytesField 8 (kybPay.map (·.ciphertext))).length ≤ 1600 := by
      dsimp only [kybPay]
      cases hxk : bug17XA.kyber with
      | none =>
        simp [CryptoGames.LibsignalSessionApi.Prost.uint32Field,
          CryptoGames.LibsignalSessionApi.Prost.bytesField]
      | some ky =>
        dsimp only [Option.map]
        have := hu 7 (by omega) (some ky.preKeyId)
        unfold CryptoGames.LibsignalSessionApi.Prost.bytesField
        rw [List.length_append, List.length_append, prostKey_len_one (by omega),
          hb.2.2.2.2.2.2.2.2.2.2.2.2.2 ky hxk, prostVarint_eq_encodeVarint (by decide),
          show (CryptoVerification.LibsignalProtoCodec.encodeVarint (BitVec.ofNat 64 1569)).length = 2 from rfl]
        omega
    have hu1 := hu 1 (by omega) bug17XA.pending.preKeyId
    have hb2 := hb33 2 (by omega) bug17XA.pending.baseKey
    have hb3 := hb33 3 (by omega) idA_key.publicKey
    have hu5 := hu 5 (by omega) (some bug17XA.localRegistrationId)
    have hu6 := hu 6 (by omega) (some bug17XA.pending.signedPreKeyId)
    omega
  have hcommit_ok : CommitStoresValid fs0.entries
      { emptyStoresState with
        identityOwn := []
        identityPeers := [(rName, idB_key.publicKey.serialize)]
        sessions := [(addressTextBytes rName rDev,
          CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => bug17XA)
            { bug17GA2 with session := sA2 })] } := by
    rw [hfs0_eq]
    exact (commit_peer_session_fsView_for (W := realPEParams)
      (aA := partyAddress .A) (aB := partyAddress .B) (st := bug17StA2)
      (cmd := cmd) (extra := []) (coins := bug17SendSeed.toList) (stdin := bug17Plaintext) hpair
      (by intro _ h; cases h) (by intro _ h; cases h) idB_key bug17XA
      { bug17GA2 with session := sA2 }
      (by have := reachPqFor_encodeRecord_le_1209331_of_eq (g := { bug17GA2 with session := sA2 }) hR3 rfl
          unfold Arm64.FS_SAFE_MAX_FILESIZE; omega)).1
  obtain ⟨hpre, _⟩ := cliExec_valid_of_run (rd := cliRunDom bug17Hops) (re := cliRunEval bug17Hops)
    cmd (partyAddress .B) fs0 bug17SendSeed.toList bug17Plaintext
    (validCliAddress_of_pair hpair .B) rfl (by decide) (by decide) (by decide)
    (by
      dsimp only [cmdToCallVal, LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput,
        cliRunDom, bug17Hops, defaultHrmModelOps, concreteHrmModelOps, cmd]
      rw [hres_own']; dsimp only
      exact ⟨by rw [hfs0_eq]; exact hdvr.1 [] nofun, hfull_dom, hcm_len⟩)
    (by
      intro st' out hok
      dsimp only [cmdToCallVal, LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput,
        cliRunEval, bug17Hops, defaultHrmModelOps, concreteHrmModelOps, cmd] at hok
      rw [hres_own'] at hok; dsimp only at hok
      rw [henc_val] at hok; injection hok with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩
      exact hcommit_ok)
  refine ⟨hpre, ?_⟩
  let st' : StoresState :=
    { identityPeers := [(rName, idB_key.publicKey.serialize)]
      sessions := [(addressTextBytes rName rDev,
        CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => bug17XA)
          { bug17GA2 with session := sA2 })] }
  have heval : cliRunEval bug17Hops fs0.entries (.send rName rDev) emptyStoresState
      bug17Plaintext bug17SendSeed.toList =
      .ok (st', LibsignalBinary.Proofs.Cli.MainRunDefs.encodeSendWire (.preKey pksm2 sm2.addresses)) := by
    dsimp only [cliRunEval, bug17Hops, defaultHrmModelOps, concreteHrmModelOps, emptyStoresState]
    rw [hres_own']; dsimp only; rw [henc_val]
  have hout_lt : (LibsignalBinary.Proofs.Cli.MainRunDefs.encodeSendWire
      (.preKey pksm2 sm2.addresses)).length < 2 ^ 64 := by
    have hcm := hcm_len _ _ _ _ henc_val
    dsimp only [LibsignalBinary.Proofs.Cli.MainRunDefs.encodeSendWire, cmSerializedLen] at hcm ⊢
    simp only [List.length_cons, List.length_nil, bug17Plaintext] at hcm ⊢
    omega
  refine ⟨rName, idB_key.publicKey.serialize, addressTextBytes rName rDev,
    CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => bug17XA)
      { bug17GA2 with session := sA2 },
    _, heval, hcommit_ok, hout_lt, ?_, ?_, ?_⟩
  · unfold commitStoresEntries
    dsimp only [st', emptyStoresState]
    have hnil : ∀ d e, commitDirChanges d e [] = e := fun _ _ => rfl
    simp only [hnil]
    have hdec1 : LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes 1 = [0x31#8] := by
      rw [LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes]; decide
    have haddrB : addressTextBytes rName rDev = rName ++ [0x2e#8, 0x31#8] := by
      unfold addressTextBytes
      rw [show rDev.toNat = 1 from rfl, hdec1]; rfl
    rw [haddrB,
        commitDirChanges_single_ne _ sessionsDirBytes _ _ _ (by decide) (by decide),
        commitDirChanges_single_ne _ identitiesDirBytes _ _ _ (by decide) (by decide)]
    have hdg := (LibsignalBinary.Proofs.Cli.MainBridge3.dirGetOpt_pqInputsFor
      (W := realPEParams) (aA := partyAddress .A) (aB := partyAddress .B) (st := bug17StA2)
      (cmd := cmd) (extra := []) (coins := bug17SendSeed.toList) (stdin := bug17Plaintext)
      hpair hdom (by intro _ h; cases h) (by intro _ h; cases h)).2.1
    rw [← hfs0_eq] at hdg
    unfold LibsignalBinary.Proofs.Cli.StoresDefs.dirGetOpt at hdg
    have hp_eq : LibsignalBinary.Proofs.Cli.StoresDefs.dirEffectivePath []
        LibsignalBinary.Proofs.Cli.StoresDefs.idKeyPairFileBytes = idKeyPairPathBytes := by decide
    rw [hp_eq] at hdg
    have hme_eq : bug17StA2.me = bug17MeA := rfl
    rw [hme_eq] at hdg
    cases hfe : fs0.entries (normalizePath (cStringOfBytes idKeyPairPathBytes)) with
    | none =>
      rw [hfe] at hdg
      dsimp only [LibsignalBinary.Proofs.Cli.StoresDefs.dirLookup] at hdg
      cases hdg
    | some e =>
      cases e with
      | dir =>
        rw [hfe] at hdg
        dsimp only [LibsignalBinary.Proofs.Cli.StoresDefs.dirLookup] at hdg
        cases hdg
      | file bs =>
        rw [hfe] at hdg
        dsimp only [LibsignalBinary.Proofs.Cli.StoresDefs.dirLookup] at hdg
        split at hdg
        · have hbs := Option.some.inj hdg
          unfold bug17IdKeyPairBytes
          exact congrArg (fun b => some (FsEntry.file b)) hbs
        · cases hdg
  · have hcstr : cStringOfBytes idKeyPairPathBytes = "identity-key-pair" := by decide
    rw [hcstr]; rfl
  · have hlt := bug17_idKeyPairBytes_lt256
    unfold FILE_CAP; omega

end BugInjection.Proofs.Computational.Tier1b.Bug17Witness
