/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.SynSkipKey.WitnessBase
import LibsignalBinary.Proofs.CryptoGames.AEAD.CBCProof.CBCDec
public import LibsignalBinary.Proofs.Cli.MainDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExec -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Pqxdh.FirstMessageRoundtrip

/-!
# Image-Free Computational Witness for `Synthetic/Bug08` (`synthetic-evicted-chain-skipped-key`)

Constructs a domain-valid `PqParty` (`bug08St5`) reached from `baseGA` via 4 clean DH-ratchet
whisper `recv` steps (`pk4`, `pk5`, `pk6`, `pk7`, distinct from `baseSpkPub = pk3` and each other),
leaving `5` receiver chains and the chained SPQR fixed point `bug08SpqrState1`. On a 5th whisper
`recv` with `pk8` (`bug08RecvInp`):
1. `bug08_st5_in_domain`: `PqxdhPartyInSpecDomain realPEParams bug08St5`.
2. Clean `pqRecvWhisperModel` evicts the oldest receiver chain (`pk3`), persisting `5` chains.
3. Bug08's mutated `dh_ratchet_step` omits `MAX_RECEIVER_CHAINS = 5` eviction, persisting `6`
   chains (`ch3 :: cleanRcs`), which is `PoolSerializeBounded`, fits in `FS_SAFE_MAX_FILESIZE`,
   and strictly differs from clean's `SessionRecord` via `encodeSessionStructure_len_lt_of_rc_cons`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.SynSkipKey.Bug08Witness

open Arm64.Process (bytesOfString initFsState)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.LibsignalSession (
  ChainKey GhostState IdentityKey KeyPair MessageKeyGenerator MessageType Mut
  PublicKey RatchetState ReceiverChain SessionState ShaCompress SignalMessage
  SignalProtocolError TripleRatchet currentVersion rootCreateChain
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (recv spqrDeps spqrHkdfWith)
open CryptoVerification.E2E (
  Bytes ReachablePqxdhSession encodeRecordUnderExtras keyPairOf
  pqxdhSessionParams pqxdhSpqrSession rootCreateChain_honest wireWhisper
)
open CryptoVerification.SignalSession (
  Cmd Inputs Outcome PqParty PqxdhPartyInSpecDomain cliProcessInputs filesOf
  fsView observe partyAddress pqRecvInputs pqRecvWhisperModel
  pqxdhExpectedOutcome realCrypto realPEParams realPqxdhPrims sessionFile
  stdinCapBytes
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProtoChainData ProtoSessionData
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc3 (PoolSerializeBounded)
open LibsignalBinary.Proofs.Protocol.PoolAlloc3a (
  amortizedProtoChainClonePhys amortizedSessionClonePhysCost
  amortizedVecChainClonePhys
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (PoolDeserializeBounded)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  ProtoChainCloneBounded SessionStructureCloneBounded
)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (
  encodeChainRaw encodeDelimited encodeDelimited_length encodeRecordStructure
  encodeSessionStructure sessEnc
)
open LibsignalBinary.Proofs.Protocol.SessionEncode5a (
  SessionRecordSerializeBounded
)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (sessDec)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (addressTextBytes)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmModelOps)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  evalDhRatchetStep evalTryDecryptWithState ratchetDecSignalDom
  ratchetDecSignalEval ratchetIsSelfSend
)
open LibsignalBinary.Proofs.Cli.MainDeps (concreteStoresSpqrOps hrmStackMax)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cliRunDom cliRunEval)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  reachPqFor_invCli reachPqFor_topStateTight serviceIdParse_validCliName
  validCliAddress_of_pair
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  RcsSeedInv chainsOk_of_rcsSeedInv dirValidRead_pqInputsFor
  reachPqFor_encodeRecord_le_1209331_of_eq reachPqFor_session_clone_bounds
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  decodeIdentityKey_serialize evalLoadSession_pqInputsFor ext_dirValidRead_nil
  mut_exec_bind mut_exec_liftE serializeAddrs_expected_for
  signalMessage_tryFrom_bounds storesEval_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecEval cliExecPre cliExec_valid_of_run cmdEffInput cmdToCallVal
  concreteHrmModelOps defaultHrmModelOps reachPqFor_senderChainClamped
  sessDeserBounded_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor ReachablePqxdhSessionFor
  pqRecvInputsFor_partyAddress pqxdhPartyInSpecDomainFor_partyAddress_iff
  reachablePqxdhSessionFor_partyAddress_iff validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliAddEpochMaxPhys cliAddEpochMaxSlots cliCallocStack cliDecodeMaxPhys
  cliDecodeMaxSlots cliHookStack cliKeyCodecPhys cliKeyCodecSlots
  cliProtocolOps cliSessCodecPhys cliSessCodecSlots cliSpqrSendBudgets
)
open LibsignalBinary.Proofs.Cli.LinkPureLaws (cliProtocolFullLawsFor_holds)
open LibsignalBinary.Proofs.Cli.Spec (pqSessionOf)
open VerifiedLibraries.Common (edOrderL leBytesToNat)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open BugInjection.Proofs.Computational.SynSkipKey.RecvRefute (
  encodeRecordStructure_ne_of_sess_len_lt encodeSessionStructure_len_lt_of_rc_cons
)
open BugInjection.Proofs.Computational.SynSkipKey.WitnessBase (
  baseGA baseIdA baseIdB baseMeA baseSpkPriv baseSpkPub baseSpkPub_eq baseXA
  base_init_spec base_reach0 cliRun_recv_2 commit_peer_session_bytes_fsView
  filesOf_mkBaseParty_session mkBaseParty mkWhisperMsg mkWhisperMsg_cbcDec
  mkWhisperMsg_tryFrom mkWhisperMsg_verifyMac mut_exec_get mut_exec_pure
  mut_exec_set pqxdhPartyInSpecDomain_of_reach pubKey_ne_of_clamped_mod_ne
  reach_of_whisper_step realCrypto_x25519_ne_zero spqrMsgGreater
  spqrRecv_state0_greater spqrRecv_state1_greater spqrState0 spqrState1
  stdin_cap_eq whisper_tryDecrypt_ok
)

/-! ## 1. Six Pairwise-Distinct Ratchet Keys (`pk3 .. pk8`) -/

/-- Clamped scalar for byte tag `b` (`b = 3#8` equals `baseSpkPriv`). -/
@[expose] def bug08Sk (b : BitVec 8) : List.Vector (BitVec 8) 32 :=
  clampScalar (List.Vector.replicate 32 b)

/-- Concrete X25519 public key for byte tag `b` (`bug08Pk 3#8 = baseSpkPub`). -/
noncomputable def bug08Pk (b : BitVec 8) : PublicKey :=
  (keyPairOf realCrypto (bug08Sk b)).publicKey

theorem bug08Pk_3_eq : bug08Pk 3#8 = baseSpkPub := by
  unfold bug08Pk bug08Sk; exact baseSpkPub_eq.symm

@[expose] def bug08Tags : List (BitVec 8) := [3#8, 4#8, 5#8, 6#8, 7#8, 8#8]

private def bug08Res (b : BitVec 8) : Nat :=
  leBytesToNat (clampScalar (bug08Sk b)).toList % edOrderL

private theorem bug08Tags_residues_ok :
    bug08Tags.all (fun a =>
      decide (bug08Res a ≠ 0) &&
      bug08Tags.all (fun b =>
        a == b || (decide (bug08Res a ≠ bug08Res b) &&
          decide ((bug08Res a + bug08Res b) % edOrderL ≠ 0)))) = true := by
  decide

theorem bug08Pk_ne {a b : BitVec 8} (ha : a ∈ bug08Tags) (hb : b ∈ bug08Tags) (hne : a ≠ b) :
    bug08Pk a ≠ bug08Pk b := by
  have h1 := List.all_eq_true.mp bug08Tags_residues_ok a ha
  rw [Bool.and_eq_true, decide_eq_true_eq] at h1
  have h2 := List.all_eq_true.mp h1.2 b hb
  have h3 := List.all_eq_true.mp bug08Tags_residues_ok b hb
  rw [Bool.and_eq_true, decide_eq_true_eq] at h3
  have hbeq : (a == b) = false := beq_false_of_ne hne
  rw [hbeq, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h2
  exact pubKey_ne_of_clamped_mod_ne h1.1 h3.1 h2.1 h2.2

/-! ## 2. Base `pqr0` & Generic Clean DH-Ratchet Whisper `recv` Step -/

/-- Concrete `pqr0` extracted from `base_init_spec`. -/
noncomputable def bug08Pqr0 : BitVec 256 :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec base_init_spec))

/-- Fixed-point chained SPQR state reached after whisper `recv` #1. -/
@[expose] noncomputable def bug08SpqrState1 : Bytes := spqrState1 bug08Pqr0

private theorem clampScalar_toList_eq_clampScalarBytes (k : List.Vector (BitVec 8) 32) :
    (clampScalar k).toList = VerifiedLibraries.Common.clampScalarBytes k.toList := by
  rcases k with ⟨bs, hbs⟩
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
    _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (exfalso; simp at hbs; done)
  rfl

private theorem bug08_base_spec :
    ∃ (pA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey)
      (ck0 : BitVec 256) (ephA : KeyPair) (skA : List.Vector (BitVec 8) 32),
      baseGA.party = .A ∧
      ephA.privateKey = ⟨clampScalar skA⟩ ∧
      baseGA.session =
        (((SessionState.new currentVersion baseIdA baseIdB pA.1
            (spqrState0 bug08Pqr0)).addReceiverChain
          (bug08Pk 3#8) ⟨ck0, 0#32⟩).setSenderChain ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage := by
  let pA := Classical.choose base_init_spec
  let ck0 := Classical.choose (Classical.choose_spec base_init_spec)
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec base_init_spec))
  obtain ⟨ephA, hinit, hparty, _, hsess⟩ := hspec
  have hR0for : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      baseMeA baseXA baseGA :=
    reachablePqxdhSessionFor_partyAddress_iff.mpr base_reach0
  have hcl := LibsignalBinary.Proofs.Cli.MainBridge8.reachPqFor_senderChainClamped hR0for
  have hsc : baseGA.session.senderChain = some ⟨ephA, ⟨pA.2, 0#32⟩⟩ := by rw [hsess]; rfl
  have hclA := hcl ⟨ephA, ⟨pA.2, 0#32⟩⟩ hsc
  have hpriv : ephA.privateKey = ⟨clampScalar ephA.privateKey.bytes⟩ := by
    cases hpk : ephA.privateKey with
    | mk bs =>
      dsimp only [LibsignalBinary.Proofs.Protocol.TripleRatchet4.SenderChainClamped,
        LibsignalBinary.Proofs.Protocol.TripleRatchet4.PrivateKeyClamped] at hclA
      rw [hpk] at hclA
      congr 1
      apply Subtype.ext
      exact hclA.symm.trans (clampScalar_toList_eq_clampScalarBytes bs).symm
  refine ⟨pA, ck0, ephA, ephA.privateKey.bytes, hparty, hpriv, ?_⟩
  rw [bug08Pk_3_eq]
  exact hsess

private theorem findIdx_none_of_forall_ne {rcs : List ReceiverChain} {pk : PublicKey}
    (h : ∀ rc ∈ rcs, rc.senderRatchetKey ≠ pk) :
    rcs.findIdx? (fun c => c.senderRatchetKey == pk) = none := by
  induction rcs with
  | nil => rfl
  | cons rc tl ih =>
    have hne : (rc.senderRatchetKey == pk) = false :=
      beq_false_of_ne (h rc List.mem_cons_self)
    simp [List.findIdx?_cons, hne, ih (fun c hc => h c (List.mem_cons_of_mem _ hc))]

private theorem findIdx_append_self {rcs : List ReceiverChain} {pk : PublicKey}
    {ck : Option ChainKey} {mks : List MessageKeyGenerator}
    (h : ∀ rc ∈ rcs, rc.senderRatchetKey ≠ pk) :
    (rcs ++ ([⟨pk, ck, mks⟩] : List ReceiverChain)).findIdx?
      (fun c => c.senderRatchetKey == pk) = some rcs.length := by
  induction rcs with
  | nil => simp [List.findIdx?_cons]
  | cons rc tl ih =>
    have hne : (rc.senderRatchetKey == pk) = false :=
      beq_false_of_ne (h rc List.mem_cons_self)
    simp [List.findIdx?_cons, hne, ih (fun c hc => h c (List.mem_cons_of_mem _ hc))]

private theorem mut_exec_modify {σ : Type} (f : σ → σ) (s : σ) :
    Mut.exec (modify (m := Mut σ) f) s = (.ok (), f s) := rfl

private theorem mut_exec_modifyGet {σ α : Type} (f : σ → α × σ) (s : σ) :
    Mut.exec (modifyGet (m := Mut σ) f) s = (.ok (f s).1, (f s).2) := rfl

private theorem ensureReceiverChain_dh_exec (C : CryptoGames.LibsignalSession.Crypto)
    (their : PublicKey) (coins : BitVec 256)
    (rs : RatchetState) (sc : CryptoGames.LibsignalSession.SenderChain)
    (rk1 rk2 : BitVec 256) (recvCk sendCk : ChainKey)
    (hfind : rs.findReceiverChainKey their = .ok none)
    (hsc : rs.senderChain = some sc)
    (hrc1 : rootCreateChain C rs.rootKey their sc.ratchetKey.privateKey = .ok (rk1, recvCk))
    (hrc2 : rootCreateChain C rk1 their (KeyPair.generate C coins).privateKey = .ok (rk2, sendCk)) :
    Mut.exec (RatchetState.ensureReceiverChain C their coins) rs =
      (.ok recvCk,
       { rs with
         previousCounter := if sc.chainKey.index = 0 then 0 else sc.chainKey.index - 1
         rootKey := rk2
         receiverChains := RatchetState.evictReceiverChains
           (rs.receiverChains ++ [⟨their, some recvCk, []⟩])
         senderChain := some ⟨KeyPair.generate C coins, sendCk⟩ }) := by
  unfold RatchetState.ensureReceiverChain RatchetState.dhRatchetStep RatchetState.takeRootKey
  rw [mut_exec_bind, mut_exec_get]; dsimp only
  rw [mut_exec_bind, mut_exec_liftE, hfind]; dsimp only
  rw [mut_exec_bind, mut_exec_get]; dsimp only
  rw [hsc]; dsimp only
  rw [mut_exec_bind, mut_exec_modifyGet]; dsimp only
  rw [mut_exec_bind, mut_exec_liftE, hrc1]; dsimp only
  rw [mut_exec_bind, mut_exec_liftE, hrc2]; dsimp only
  rw [mut_exec_bind, mut_exec_modify]; dsimp only
  rw [mut_exec_pure]

private theorem rootCreateChain_bug08 (rk : BitVec 256) (skS : List.Vector (BitVec 8) 32)
    (b : BitVec 8) :
    ∃ (rk' ck' : BitVec 256),
      rootCreateChain realCrypto rk (bug08Pk b) ⟨clampScalar skS⟩ = .ok (rk', ⟨ck', 0#32⟩) := by
  have h := rootCreateChain_honest realPEParams.C realCrypto_x25519_ne_zero rk skS (bug08Sk b)
  exact ⟨_, _, h⟩

/-- Single clean DH-ratchet whisper `recv` step on a reachable state with `rcs.length ≤ 4`
(no eviction occurs). Advances SPQR to `bug08SpqrState1` and appends one empty-`messageKeys`
receiver chain for `bug08Pk b`. -/
private theorem bug08_dh_recv_step
    {g : GhostState Bytes} {b : BitVec 8}
    {skS : List.Vector (BitVec 8) 32} {sc : CryptoGames.LibsignalSession.SenderChain}
    (hR : ReachablePqxdhSession realPEParams baseMeA baseXA g)
    (hparty : g.party = .A)
    (hver : g.session.sessionVersion = currentVersion.zeroExtend 32)
    (hloc : g.session.localIdentity = baseIdA)
    (hrem : g.session.remoteIdentity = some baseIdB)
    (hsc : g.session.senderChain = some sc)
    (hpriv : sc.ratchetKey.privateKey = ⟨clampScalar skS⟩)
    (hlen4 : g.session.receiverChains.length ≤ 4)
    (hfresh : ∀ rc ∈ g.session.receiverChains, rc.senderRatchetKey ≠ bug08Pk b)
    (hspqr : recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
      g.session.pqRatchetState spqrMsgGreater = .ok { key := some [], state := bug08SpqrState1 }) :
    ∃ (g' : GhostState Bytes) (recvCk1 _sendCk : ChainKey) (_rk2 : BitVec 256)
      (skS' : List.Vector (BitVec 8) 32) (sc' : CryptoGames.LibsignalSession.SenderChain),
      ReachablePqxdhSession realPEParams baseMeA baseXA g' ∧
      g'.party = .A ∧
      g'.session.sessionVersion = currentVersion.zeroExtend 32 ∧
      g'.session.localIdentity = baseIdA ∧
      g'.session.remoteIdentity = some baseIdB ∧
      g'.session.senderChain = some sc' ∧
      sc'.ratchetKey.privateKey = ⟨clampScalar skS'⟩ ∧
      g'.session.receiverChains = g.session.receiverChains ++ [⟨bug08Pk b, some recvCk1, []⟩] ∧
      g'.session.pendingPreKey = false ∧
      g'.session.pqRatchetState = bug08SpqrState1 := by
  set rs0 : RatchetState :=
    ⟨g.session.rootKey, g.session.senderChain, g.session.receiverChains,
      g.session.previousCounter, 25000⟩
  obtain ⟨rk1, ck1, hrc1⟩ := rootCreateChain_bug08 g.session.rootKey skS b
  set newKp := KeyPair.generate realCrypto 0#256
  have hnew_priv : newKp.privateKey = ⟨clampScalar (CryptoGames.Ratchet.keyToBytesVec32 0#256)⟩ := rfl
  obtain ⟨rk2, ck2, hrc2⟩ :=
    rootCreateChain_bug08 rk1 (CryptoGames.Ratchet.keyToBytesVec32 0#256) b
  set recvCk0 : ChainKey := ⟨ck1, 0#32⟩
  set sendCk : ChainKey := ⟨ck2, 0#32⟩
  set recvCk1 : ChainKey :=
    ⟨CryptoGames.HKDF.bytesToKey32
      (CryptoGames.Ratchet.chainHmac realCrypto.F ck1 CryptoGames.Ratchet.chainKeySeed), 1#32⟩
  set mkg : MessageKeyGenerator := recvCk0.messageKeys realCrypto.F
  set prevCtr : BitVec 32 :=
    if sc.chainKey.index = 0 then 0 else sc.chainKey.index - 1
  set rs1 : RatchetState :=
    { rs0 with
      rootKey := rk2
      senderChain := some ⟨newKp, sendCk⟩
      receiverChains := g.session.receiverChains ++ [⟨bug08Pk b, some recvCk0, []⟩]
      previousCounter := prevCtr }
  set rs2 : RatchetState :=
    { rs1 with receiverChains := g.session.receiverChains ++ [⟨bug08Pk b, some recvCk1, []⟩] }
  have hfind0 : rs0.findReceiverChainKey (bug08Pk b) = .ok none := by
    unfold RatchetState.findReceiverChainKey RatchetState.findReceiverChainIndex
    rw [findIdx_none_of_forall_ne hfresh]
  have hdrop0 : (g.session.receiverChains ++ ([⟨bug08Pk b, some recvCk0, []⟩] : List ReceiverChain)).drop
      ((g.session.receiverChains ++ ([⟨bug08Pk b, some recvCk0, []⟩] : List ReceiverChain)).length - 5) =
      g.session.receiverChains ++ ([⟨bug08Pk b, some recvCk0, []⟩] : List ReceiverChain) := by
    have hsub : (g.session.receiverChains ++ ([⟨bug08Pk b, some recvCk0, []⟩] : List ReceiverChain)).length - 5 = 0 := by
      simp; omega
    rw [hsub, List.drop_zero]
  have hens : Mut.exec (RatchetState.ensureReceiverChain realCrypto (bug08Pk b) 0#256) rs0 =
      (.ok recvCk0, rs1) := by
    rw [ensureReceiverChain_dh_exec realCrypto (bug08Pk b) 0#256 rs0 sc rk1 rk2 recvCk0 sendCk
      hfind0 hsc (by dsimp only [rs0]; rw [hpriv]; exact hrc1) (by rw [hnew_priv]; exact hrc2)]
    congr 1
    dsimp only [rs1, rs0, newKp, prevCtr, RatchetState.evictReceiverChains,
      CryptoGames.LibsignalSession.maxReceiverChains]
    rw [hdrop0]
  have hcmk : Mut.exec (RatchetState.consumeMessageKey realCrypto.F (bug08Pk b) recvCk0 0#32 .whisper)
      rs1 = (.ok mkg, rs2) := by
    unfold RatchetState.consumeMessageKey
    have hnot_lt : ¬ (0#32 < recvCk0.index) := by dsimp only [recvCk0]; decide
    have hjump : (0#32 - recvCk0.index).toNat = 0 := by dsimp only [recvCk0]; decide
    have hnot_far : ¬ (25000 < 0) := by decide
    simp only [hnot_lt, ↓reduceIte, hjump]
    rw [mut_exec_bind, mut_exec_get]; dsimp only [rs1, rs0]
    simp only [hnot_far, ↓reduceIte]
    unfold RatchetState.advanceChain RatchetState.setReceiverChainKey ChainKey.nextChainKey
    have hnot_max : recvCk0.index ≠ BitVec.allOnes 32 := by dsimp only [recvCk0]; decide
    have hfi : rs1.findReceiverChainIndex (bug08Pk b) = some g.session.receiverChains.length := by
      unfold RatchetState.findReceiverChainIndex; exact findIdx_append_self hfresh
    have hget : (g.session.receiverChains ++ ([⟨bug08Pk b, some recvCk0, []⟩] : List ReceiverChain))[g.session.receiverChains.length]? =
        some ⟨bug08Pk b, some recvCk0, []⟩ := by
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have hset : (g.session.receiverChains ++ ([⟨bug08Pk b, some recvCk0, []⟩] : List ReceiverChain)).set
        g.session.receiverChains.length ⟨bug08Pk b, some recvCk1, []⟩ =
        g.session.receiverChains ++ ([⟨bug08Pk b, some recvCk1, []⟩] : List ReceiverChain) := by
      rw [List.set_append_right (h := Nat.le_refl _), Nat.sub_self]; rfl
    rw [mut_exec_bind, mut_exec_pure]; dsimp only
    rw [mut_exec_bind, mut_exec_liftE]; simp only [hnot_max, ↓reduceIte]
    rw [mut_exec_bind, mut_exec_bind, mut_exec_get]; dsimp only
    rw [hfi]; dsimp only [rs1]; rw [hget]; dsimp only
    rw [mut_exec_set]; dsimp only; rw [mut_exec_pure]
    change (Except.ok mkg, { rs1 with receiverChains :=
        ((g.session.receiverChains ++ ([⟨bug08Pk b, some recvCk0, []⟩] : List ReceiverChain)).set
          g.session.receiverChains.length ⟨bug08Pk b, some recvCk1, []⟩) }) = (Except.ok mkg, rs2)
    rw [hset]
  set sm := mkWhisperMsg (bug08Pk b) 0#32 0#32 mkg [0x42#8] baseIdB baseIdA
  have htd := whisper_tryDecrypt_ok (s := g.session) (remIk := baseIdB)
    (srk := bug08Pk b) (ctr := 0#32) (prevCtr := 0#32) (rc := 0#256)
    (ck := recvCk0) (rs1 := rs1) (rs2 := rs2) (mkg := mkg)
    (st' := bug08SpqrState1) (ptext := [0x42#8])
    (expected := (pqxdhSessionParams realPEParams).expectedAddrs .A)
    hver hrem hspqr hens hcmk
  rw [hloc] at htd
  have htf : SignalMessage.tryFrom protoSignalCodec sm.serialized = .ok sm :=
    mkWhisperMsg_tryFrom (bug08Pk b) 0#32 0#32 mkg [0x42#8] baseIdB baseIdA (by decide)
  obtain ⟨g', hR', hparty', hsess'⟩ := reach_of_whisper_step hR hparty htf htd
  exact ⟨g', recvCk1, sendCk, rk2, CryptoGames.Ratchet.keyToBytesVec32 0#256,
    ⟨newKp, sendCk⟩, hR', hparty',
    by rw [hsess']; exact hver, by rw [hsess'], by rw [hsess']; exact hrem,
    by rw [hsess'], hnew_priv, by rw [hsess'], by rw [hsess'], by rw [hsess']⟩

/-! ## 3. Reachable 5-Chain State `bug08G4` & `bug08St5` -/

private theorem bug08_state5_exists :
    ∃ (g4 : GhostState Bytes)
      (ch3 ch4 ch5 ch6 ch7 : ReceiverChain)
      (skS : List.Vector (BitVec 8) 32) (sc : CryptoGames.LibsignalSession.SenderChain),
      ReachablePqxdhSession realPEParams baseMeA baseXA g4 ∧
      g4.party = .A ∧
      g4.session.sessionVersion = currentVersion.zeroExtend 32 ∧
      g4.session.localIdentity = baseIdA ∧
      g4.session.remoteIdentity = some baseIdB ∧
      g4.session.senderChain = some sc ∧
      sc.ratchetKey.privateKey = ⟨clampScalar skS⟩ ∧
      g4.session.receiverChains = [ch3, ch4, ch5, ch6, ch7] ∧
      ch3.senderRatchetKey = bug08Pk 3#8 ∧
      ch4.senderRatchetKey = bug08Pk 4#8 ∧
      ch5.senderRatchetKey = bug08Pk 5#8 ∧
      ch6.senderRatchetKey = bug08Pk 6#8 ∧
      ch7.senderRatchetKey = bug08Pk 7#8 ∧
      ch3.messageKeys = [] ∧ ch4.messageKeys = [] ∧ ch5.messageKeys = [] ∧
      ch6.messageKeys = [] ∧ ch7.messageKeys = [] ∧
      g4.session.pendingPreKey = false ∧
      g4.session.pqRatchetState = bug08SpqrState1 := by
  obtain ⟨pA, ck0, ephA, sk0, hparty0, hpriv0, hsess0⟩ := bug08_base_spec
  have hmem (x : BitVec 8) (hx : x = 3#8 ∨ x = 4#8 ∨ x = 5#8 ∨ x = 6#8 ∨ x = 7#8 ∨ x = 8#8) :
      x ∈ bug08Tags := by
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hne_pk (a b : BitVec 8)
      (ha : a = 3#8 ∨ a = 4#8 ∨ a = 5#8 ∨ a = 6#8 ∨ a = 7#8 ∨ a = 8#8)
      (hb : b = 3#8 ∨ b = 4#8 ∨ b = 5#8 ∨ b = 6#8 ∨ b = 7#8 ∨ b = 8#8)
      (h : a ≠ b) : bug08Pk a ≠ bug08Pk b :=
    bug08Pk_ne (hmem a ha) (hmem b hb) h
  -- Step 1: add pk4 (1 -> 2 chains)
  obtain ⟨g1, ck4, _, _, sk1, sc1, hR1, hp1, hv1, hl1, hr1, hsc1, hpr1, hrcs1, _, hpq1⟩ :=
    bug08_dh_recv_step (b := 4#8) (skS := sk0) (sc := ⟨ephA, ⟨pA.2, 0#32⟩⟩)
      base_reach0 hparty0 (by rw [hsess0]; rfl) (by rw [hsess0]; rfl) (by rw [hsess0]; rfl)
      (by rw [hsess0]; rfl) hpriv0
      (by rw [hsess0]; simp [SessionState.setUnacknowledgedPreKeyMessage,
            SessionState.setSenderChain, SessionState.addReceiverChain, SessionState.new,
            CryptoGames.LibsignalSession.maxReceiverChains])
      (by intro rc hrc; rw [hsess0] at hrc
          simp only [SessionState.setUnacknowledgedPreKeyMessage,
            SessionState.setSenderChain, SessionState.addReceiverChain, SessionState.new,
            CryptoGames.LibsignalSession.maxReceiverChains,
            List.nil_append, List.length_singleton,
            show ¬ (5 < 1) by decide, ↓reduceIte, List.mem_singleton] at hrc; subst hrc
          exact hne_pk 3#8 4#8 (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide))
      (by rw [hsess0]; exact spqrRecv_state0_greater bug08Pqr0)
  rw [hsess0] at hrcs1
  have hrcs1' : g1.session.receiverChains =
      [⟨bug08Pk 3#8, some ⟨ck0, 0#32⟩, []⟩, ⟨bug08Pk 4#8, some ck4, []⟩] := hrcs1
  -- Step 2: add pk5 (2 -> 3 chains)
  obtain ⟨g2, ck5, _, _, sk2, sc2, hR2, hp2, hv2, hl2, hr2, hsc2, hpr2, hrcs2, _, hpq2⟩ :=
    bug08_dh_recv_step (b := 5#8) (skS := sk1) (sc := sc1)
      hR1 hp1 hv1 hl1 hr1 hsc1 hpr1 (by rw [hrcs1']; simp)
      (by intro rc hrc; rw [hrcs1'] at hrc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrc
          rcases hrc with rfl | rfl
          · exact hne_pk 3#8 5#8 (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (by decide)
          · exact hne_pk 4#8 5#8 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (by decide))
      (by rw [hpq1]; exact spqrRecv_state1_greater bug08Pqr0)
  rw [hrcs1'] at hrcs2
  have hrcs2' : g2.session.receiverChains =
      [⟨bug08Pk 3#8, some ⟨ck0, 0#32⟩, []⟩, ⟨bug08Pk 4#8, some ck4, []⟩,
       ⟨bug08Pk 5#8, some ck5, []⟩] := hrcs2
  -- Step 3: add pk6 (3 -> 4 chains)
  obtain ⟨g3, ck6, _, _, sk3, sc3, hR3, hp3, hv3, hl3, hr3, hsc3, hpr3, hrcs3, _, hpq3⟩ :=
    bug08_dh_recv_step (b := 6#8) (skS := sk2) (sc := sc2)
      hR2 hp2 hv2 hl2 hr2 hsc2 hpr2 (by rw [hrcs2']; simp)
      (by intro rc hrc; rw [hrcs2'] at hrc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrc
          rcases hrc with rfl | rfl | rfl
          · exact hne_pk 3#8 6#8 (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (by decide)
          · exact hne_pk 4#8 6#8 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (by decide)
          · exact hne_pk 5#8 6#8 (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (by decide))
      (by rw [hpq2]; exact spqrRecv_state1_greater bug08Pqr0)
  rw [hrcs2'] at hrcs3
  have hrcs3' : g3.session.receiverChains =
      [⟨bug08Pk 3#8, some ⟨ck0, 0#32⟩, []⟩, ⟨bug08Pk 4#8, some ck4, []⟩,
       ⟨bug08Pk 5#8, some ck5, []⟩, ⟨bug08Pk 6#8, some ck6, []⟩] := hrcs3
  -- Step 4: add pk7 (4 -> 5 chains)
  obtain ⟨g4, ck7, _, _, sk4, sc4, hR4, hp4, hv4, hl4, hr4, hsc4, hpr4, hrcs4, hpp4, hpq4⟩ :=
    bug08_dh_recv_step (b := 7#8) (skS := sk3) (sc := sc3)
      hR3 hp3 hv3 hl3 hr3 hsc3 hpr3 (by rw [hrcs3']; simp)
      (by intro rc hrc; rw [hrcs3'] at hrc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrc
          rcases hrc with rfl | rfl | rfl | rfl
          · exact hne_pk 3#8 7#8 (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (by decide)
          · exact hne_pk 4#8 7#8 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (by decide)
          · exact hne_pk 5#8 7#8 (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (by decide)
          · exact hne_pk 6#8 7#8 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (by decide))
      (by rw [hpq3]; exact spqrRecv_state1_greater bug08Pqr0)
  rw [hrcs3'] at hrcs4
  exact ⟨g4, ⟨bug08Pk 3#8, some ⟨ck0, 0#32⟩, []⟩, ⟨bug08Pk 4#8, some ck4, []⟩,
    ⟨bug08Pk 5#8, some ck5, []⟩, ⟨bug08Pk 6#8, some ck6, []⟩, ⟨bug08Pk 7#8, some ck7, []⟩,
    sk4, sc4, hR4, hp4, hv4, hl4, hr4, hsc4, hpr4, hrcs4,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hpp4, hpq4⟩

/-- Reachable 5-chain `GhostState` (`[pk3, pk4, pk5, pk6, pk7]`, chained SPQR fixed point). -/
noncomputable def bug08G4 : GhostState Bytes :=
  Classical.choose bug08_state5_exists

/-- Domain-valid `PqParty` for `Synthetic/Bug08`'s attack whisper `recv`. -/
@[expose] noncomputable def bug08St5 : PqParty :=
  mkBaseParty bug08G4

/-- `bug08St5` lies in `PqxdhPartyInSpecDomain realPEParams`. -/
theorem bug08_st5_in_domain : PqxdhPartyInSpecDomain realPEParams bug08St5 := by
  obtain ⟨_, _, _, _, _, _, _, hR4, hp4, _⟩ := Classical.choose_spec bug08_state5_exists
  exact pqxdhPartyInSpecDomain_of_reach hR4 hp4

/-! ## 4. Attack Whisper `recv` (`pk8`) — 6-Chain Mutant vs 5-Chain Clean Separation -/

private theorem encodeRecordUnderExtras_of_session_eq (x : CryptoVerification.E2E.RecordExtras)
    {g1 g2 : GhostState Bytes} (hp : g1.party = g2.party) (h : g1.session = g2.session) :
    encodeRecordUnderExtras (fun _ => x) g1 = encodeRecordUnderExtras (fun _ => x) g2 := by
  unfold encodeRecordUnderExtras; rw [hp, h]

private theorem vecU8ClonePhysCost_33 (bs : Bytes) (hlen : bs.length = 33) :
    LibsignalBinary.Proofs.Protocol.SessionClone0.vecU8ClonePhysCost bs ≤ 150000 := by
  unfold LibsignalBinary.Proofs.Protocol.SessionClone0.vecU8ClonePhysCost; rw [hlen]; decide

private theorem vecU8ClonePhysCost_32 (bs : Bytes) (hlen : bs.length = 32) :
    LibsignalBinary.Proofs.Protocol.SessionClone0.vecU8ClonePhysCost bs ≤ 150000 := by
  unfold LibsignalBinary.Proofs.Protocol.SessionClone0.vecU8ClonePhysCost; rw [hlen]; decide

private theorem emptyMkChain_raw_len_le (rc : ReceiverChain) (hmk : rc.messageKeys = []) :
    (encodeChainRaw (ProtoChainData.ofReceiverChain rc)).length ≤ 100 := by
  unfold encodeChainRaw ProtoChainData.ofReceiverChain
  rw [hmk]; dsimp only [List.map_nil, LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeMessageKeyList]
  have hsrk : rc.senderRatchetKey.serialize.length = 33 := by simp [PublicKey.serialize]
  have hck : (LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeOptChainKey
      (rc.chainKey.map .ofChainKey)).length ≤ 60 := by
    cases rc.chainKey with
    | none => simp [LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeOptChainKey]
    | some ck =>
      dsimp only [Option.map]
      unfold LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeOptChainKey
        LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeChainKey
      dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainKeyData.ofChainKey]
      rw [encodeDelimited_length]
      unfold LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.nestedMsgFieldLen
      have hv1 := (LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.varintLen_bounds
        (ck.index.zeroExtend 64)).2
      have hkb : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
      have hraw : (LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeProto3U32 0x08#8 ck.index ++
          LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeProto3Bytes 0x12#8 (keyToBytes32 ck.key)).length ≤ 46 := by
        unfold LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeProto3U32
          LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeProto3Bytes
        simp only [List.length_append]
        have h1 : (if ck.index = 0#32 then ([] : Bytes) else [0x08#8] ++
            CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (ck.index.zeroExtend 64)).length ≤ 11 := by
          split_ifs
          · decide
          · simp only [List.length_append, List.length_singleton]
            rw [LibsignalBinary.Proofs.Protocol.SessionEncode1.proto_encodeVarint_eq_wire,
                ← LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.varintLen_eq_encodeVarint_length]
            omega
        have h2 : (if (keyToBytes32 ck.key).length = 0 then ([] : Bytes) else
            [0x12#8] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint
              (BitVec.ofNat 64 (keyToBytes32 ck.key).length) ++ keyToBytes32 ck.key).length ≤ 35 := by
          split_ifs
          · decide
          · simp only [List.length_append, List.length_singleton, hkb]
            have hv32 : (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 32)).length = 1 := by
              decide
            omega
        omega
      have hv2 := (LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.varintLen_bounds
        (BitVec.ofNat 64 (LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeProto3U32 0x08#8 ck.index ++
          LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeProto3Bytes 0x12#8 (keyToBytes32 ck.key)).length)).2
      omega
  simp only [List.length_append]
  have h1 : (LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeProto3Bytes 0x0a#8
      rc.senderRatchetKey.serialize).length ≤ 35 := by
    unfold LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeProto3Bytes
    split_ifs
    · decide
    · simp only [List.length_append, List.length_singleton, hsrk]
      have hv33 : (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 33)).length = 1 := by
        decide
      omega
  have h2 : (LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeProto3Bytes 0x12#8 []).length = 0 := rfl
  have h3 : (LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeMessageKeyList
      (List.map LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoMessageKeyData.ofGenerator [])).length = 0 := rfl
  omega

private theorem emptyMkChain_clone_phys_le (rc : ReceiverChain) (hmk : rc.messageKeys = []) :
    amortizedProtoChainClonePhys (ProtoChainData.ofReceiverChain rc) ≤ 300000 := by
  unfold amortizedProtoChainClonePhys ProtoChainData.ofReceiverChain
  rw [hmk]; simp only [List.map_nil]
  have h1 := vecU8ClonePhysCost_33 rc.senderRatchetKey.serialize (by simp [PublicKey.serialize])
  have h2 : LibsignalBinary.Proofs.Protocol.SessionClone0.vecU8ClonePhysCost [] = 0 := rfl
  have h3 : LibsignalBinary.Proofs.Protocol.SessionClone0.optChainKeyClonePhysCost
      (rc.chainKey.map .ofChainKey) ≤ 150000 := by
    cases rc.chainKey with
    | none => decide
    | some ck =>
      dsimp only [Option.map, LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainKeyData.ofChainKey]
      unfold LibsignalBinary.Proofs.Protocol.SessionClone0.optChainKeyClonePhysCost
      exact vecU8ClonePhysCost_32 (keyToBytes32 ck.key) (by simp [keyToBytes32])
  have h4 : LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedVecMkClonePhys [] = 0 := rfl
  omega

private theorem bug08_attack_step_exists :
    ∃ (ch3 ch4 ch5 ch6 ch7 : ReceiverChain) (sc4 : CryptoGames.LibsignalSession.SenderChain)
      (rk1 : BitVec 256) (recvCk0 recvCk1 sendCk : ChainKey) (rk2 : BitVec 256)
      (prevCtr : BitVec 32) (mkg : MessageKeyGenerator) (gClean : GhostState Bytes),
      let newKp := KeyPair.generate realCrypto 0#256
      let sm := mkWhisperMsg (bug08Pk 8#8) 0#32 0#32 mkg [0x41#8] baseIdB baseIdA
      let rsClean : RatchetState :=
        ⟨rk2, some ⟨newKp, sendCk⟩,
          [ch4, ch5, ch6, ch7, ⟨bug08Pk 8#8, some recvCk1, []⟩], prevCtr, 25000⟩
      let rs1Bug : RatchetState :=
        ⟨rk2, some ⟨newKp, sendCk⟩,
          [ch3, ch4, ch5, ch6, ch7, ⟨bug08Pk 8#8, some recvCk0, []⟩], prevCtr, 25000⟩
      let rsBug : RatchetState :=
        ⟨rk2, some ⟨newKp, sendCk⟩,
          [ch3, ch4, ch5, ch6, ch7, ⟨bug08Pk 8#8, some recvCk1, []⟩], prevCtr, 25000⟩
      let sdClean := ProtoSessionData.ofSession (pqSessionOf baseXA gClean)
      let sdBug : ProtoSessionData :=
        { sdClean with receiverChains := ProtoChainData.ofReceiverChain ch3 :: sdClean.receiverChains }
      ReachablePqxdhSession realPEParams baseMeA baseXA bug08G4 ∧
      bug08G4.party = .A ∧
      bug08G4.session.sessionVersion = currentVersion.zeroExtend 32 ∧
      bug08G4.session.localIdentity = baseIdA ∧
      bug08G4.session.remoteIdentity = some baseIdB ∧
      bug08G4.session.senderChain = some sc4 ∧
      bug08G4.session.receiverChains = [ch3, ch4, ch5, ch6, ch7] ∧
      (∀ rc ∈ [ch3, ch4, ch5, ch6, ch7], rc.senderRatchetKey ≠ bug08Pk 8#8) ∧
      ch3.messageKeys = [] ∧
      bug08G4.session.pqRatchetState = bug08SpqrState1 ∧
      rootCreateChain realCrypto bug08G4.session.rootKey (bug08Pk 8#8) sc4.ratchetKey.privateKey =
        .ok (rk1, recvCk0) ∧
      rootCreateChain realCrypto rk1 (bug08Pk 8#8) newKp.privateKey = .ok (rk2, sendCk) ∧
      prevCtr = (if sc4.chainKey.index = 0 then 0 else sc4.chainKey.index - 1) ∧
      Mut.exec (RatchetState.consumeMessageKey realCrypto.F (bug08Pk 8#8) recvCk0 0#32 .whisper) rs1Bug =
        (.ok mkg, rsBug) ∧
      mkg.seed.length = 32 ∧
      pqRecvWhisperModel realPEParams bug08St5 sm.serialized 0#256 =
        some (some (mkBaseParty { bug08G4 with session := gClean.session }, [0x41#8])) ∧
      ReachablePqxdhSession realPEParams baseMeA baseXA gClean ∧
      gClean.session =
        { bug08G4.session with
          rootKey := rk2
          senderChain := some ⟨newKp, sendCk⟩
          receiverChains := rsClean.receiverChains
          previousCounter := prevCtr
          pendingPreKey := false
          pqRatchetState := bug08SpqrState1 } ∧
      PoolSerializeBounded [] (some sdBug) ∧
      (encodeRecordStructure [] (some sdBug)).length ≤ Arm64.FS_SAFE_MAX_FILESIZE ∧
      encodeRecordStructure [] (some sdBug) ≠
        encodeRecordUnderExtras (fun _ => baseXA) { bug08G4 with session := gClean.session } := by
  obtain ⟨ch3, ch4, ch5, ch6, ch7, sk4, sc4, hR4, hp4, hv4, hl4, hr4, hsc4, hpr4, hrcs4,
    hk3, hk4, hk5, hk6, hk7, hmk3, hmk4, hmk5, hmk6, hmk7, _, hpq4⟩ :=
    Classical.choose_spec bug08_state5_exists
  change ReachablePqxdhSession realPEParams baseMeA baseXA bug08G4 at hR4
  change bug08G4.party = .A at hp4
  change bug08G4.session.sessionVersion = currentVersion.zeroExtend 32 at hv4
  change bug08G4.session.localIdentity = baseIdA at hl4
  change bug08G4.session.remoteIdentity = some baseIdB at hr4
  change bug08G4.session.senderChain = some sc4 at hsc4
  change bug08G4.session.receiverChains = [ch3, ch4, ch5, ch6, ch7] at hrcs4
  change bug08G4.session.pqRatchetState = bug08SpqrState1 at hpq4
  have hmem (x : BitVec 8) (hx : x = 3#8 ∨ x = 4#8 ∨ x = 5#8 ∨ x = 6#8 ∨ x = 7#8 ∨ x = 8#8) :
      x ∈ bug08Tags := by
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hfresh8 : ∀ rc ∈ bug08G4.session.receiverChains, rc.senderRatchetKey ≠ bug08Pk 8#8 := by
    intro rc hrc; rw [hrcs4] at hrc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrc
    rcases hrc with rfl | rfl | rfl | rfl | rfl
    · rw [hk3]; exact bug08Pk_ne (by decide) (by decide) (by decide)
    · rw [hk4]; exact bug08Pk_ne (by decide) (by decide) (by decide)
    · rw [hk5]; exact bug08Pk_ne (by decide) (by decide) (by decide)
    · rw [hk6]; exact bug08Pk_ne (by decide) (by decide) (by decide)
    · rw [hk7]; exact bug08Pk_ne (by decide) (by decide) (by decide)
  obtain ⟨rk1, ck1, hrc1⟩ := rootCreateChain_bug08 bug08G4.session.rootKey sk4 8#8
  set newKp := KeyPair.generate realCrypto 0#256
  have hnew_priv : newKp.privateKey = ⟨clampScalar (CryptoGames.Ratchet.keyToBytesVec32 0#256)⟩ := rfl
  obtain ⟨rk2, ck2, hrc2⟩ :=
    rootCreateChain_bug08 rk1 (CryptoGames.Ratchet.keyToBytesVec32 0#256) 8#8
  set recvCk0 : ChainKey := ⟨ck1, 0#32⟩
  set sendCk : ChainKey := ⟨ck2, 0#32⟩
  set recvCk1 : ChainKey :=
    ⟨CryptoGames.HKDF.bytesToKey32
      (CryptoGames.Ratchet.chainHmac realCrypto.F ck1 CryptoGames.Ratchet.chainKeySeed), 1#32⟩
  set mkg : MessageKeyGenerator := recvCk0.messageKeys realCrypto.F
  set prevCtr : BitVec 32 :=
    if sc4.chainKey.index = 0 then 0 else sc4.chainKey.index - 1
  set rs0 : RatchetState :=
    ⟨bug08G4.session.rootKey, bug08G4.session.senderChain, bug08G4.session.receiverChains,
      bug08G4.session.previousCounter, 25000⟩
  set rs1Clean : RatchetState :=
    { rs0 with
      rootKey := rk2
      senderChain := some ⟨newKp, sendCk⟩
      receiverChains := [ch4, ch5, ch6, ch7, ⟨bug08Pk 8#8, some recvCk0, []⟩]
      previousCounter := prevCtr }
  set rsClean : RatchetState :=
    { rs1Clean with receiverChains := [ch4, ch5, ch6, ch7, ⟨bug08Pk 8#8, some recvCk1, []⟩] }
  have hfind0 : rs0.findReceiverChainKey (bug08Pk 8#8) = .ok none := by
    unfold RatchetState.findReceiverChainKey RatchetState.findReceiverChainIndex
    rw [findIdx_none_of_forall_ne hfresh8]
  have hens : Mut.exec (RatchetState.ensureReceiverChain realCrypto (bug08Pk 8#8) 0#256) rs0 =
      (.ok recvCk0, rs1Clean) := by
    rw [ensureReceiverChain_dh_exec realCrypto (bug08Pk 8#8) 0#256 rs0 sc4 rk1 rk2 recvCk0 sendCk
      hfind0 hsc4 (by dsimp only [rs0]; rw [hpr4]; exact hrc1) (by rw [hnew_priv]; exact hrc2)]
    congr 1
    dsimp only [rs1Clean, rs0, newKp, prevCtr, RatchetState.evictReceiverChains,
      CryptoGames.LibsignalSession.maxReceiverChains]
    rw [hrcs4]; rfl
  have hfresh4 : ∀ rc ∈ [ch4, ch5, ch6, ch7], rc.senderRatchetKey ≠ bug08Pk 8#8 := fun rc hrc =>
    hfresh8 rc (by rw [hrcs4]; exact List.mem_cons_of_mem _ hrc)
  have hcmk : Mut.exec (RatchetState.consumeMessageKey realCrypto.F (bug08Pk 8#8) recvCk0 0#32 .whisper)
      rs1Clean = (.ok mkg, rsClean) := by
    unfold RatchetState.consumeMessageKey
    have hnot_lt : ¬ (0#32 < recvCk0.index) := by dsimp only [recvCk0]; decide
    have hjump : (0#32 - recvCk0.index).toNat = 0 := by dsimp only [recvCk0]; decide
    have hnot_far : ¬ (25000 < 0) := by decide
    simp only [hnot_lt, ↓reduceIte, hjump]
    rw [mut_exec_bind, mut_exec_get]; dsimp only [rs1Clean, rs0]
    simp only [hnot_far, ↓reduceIte]
    unfold RatchetState.advanceChain RatchetState.setReceiverChainKey ChainKey.nextChainKey
    have hnot_max : recvCk0.index ≠ BitVec.allOnes 32 := by dsimp only [recvCk0]; decide
    have hfi : rs1Clean.findReceiverChainIndex (bug08Pk 8#8) = some 4 := by
      unfold RatchetState.findReceiverChainIndex
      exact findIdx_append_self (rcs := [ch4, ch5, ch6, ch7]) hfresh4
    rw [mut_exec_bind, mut_exec_pure]; dsimp only
    rw [mut_exec_bind, mut_exec_liftE]; simp only [hnot_max, ↓reduceIte]
    rw [mut_exec_bind, mut_exec_bind, mut_exec_get]; dsimp only
    rw [hfi]
    dsimp only [rs1Clean, List.getElem?_cons_succ, List.getElem?_cons_zero,
      List.set_cons_succ, List.set_cons_zero]
    rw [mut_exec_set]; dsimp only; rw [mut_exec_pure]; rfl
  set sm := mkWhisperMsg (bug08Pk 8#8) 0#32 0#32 mkg [0x41#8] baseIdB baseIdA
  have htd := whisper_tryDecrypt_ok (s := bug08G4.session) (remIk := baseIdB)
    (srk := bug08Pk 8#8) (ctr := 0#32) (prevCtr := 0#32) (rc := 0#256)
    (ck := recvCk0) (rs1 := rs1Clean) (rs2 := rsClean) (mkg := mkg)
    (st' := bug08SpqrState1) (ptext := [0x41#8])
    (expected := (pqxdhSessionParams realPEParams).expectedAddrs .A)
    hv4 hr4 (by rw [hpq4]; exact spqrRecv_state1_greater bug08Pqr0) hens hcmk
  rw [hl4] at htd
  have htf : SignalMessage.tryFrom protoSignalCodec sm.serialized = .ok sm :=
    mkWhisperMsg_tryFrom (bug08Pk 8#8) 0#32 0#32 mkg [0x41#8] baseIdB baseIdA (by decide)
  obtain ⟨gClean, hRClean, hpClean, hsClean⟩ := reach_of_whisper_step hR4 hp4 htf htd
  have hRCleanFor : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      baseMeA baseXA gClean :=
    reachablePqxdhSessionFor_partyAddress_iff.mpr hRClean
  have hlaws := cliProtocolFullLawsFor_holds
  set sdClean := ProtoSessionData.ofSession (pqSessionOf baseXA gClean)
  set ch3P := ProtoChainData.ofReceiverChain ch3
  set sdBug : ProtoSessionData := { sdClean with receiverChains := ch3P :: sdClean.receiverChains }
  have hCleanMod : pqRecvWhisperModel realPEParams bug08St5 sm.serialized 0#256 =
      some (some (mkBaseParty { bug08G4 with session := gClean.session }, [0x41#8])) := by
    unfold pqRecvWhisperModel CryptoVerification.SignalSession.pqxdhSessionDecryptModel
    dsimp only [bug08St5, mkBaseParty]
    rw [htf]; dsimp only
    rw [hp4, show (realPEParams.C : _) = realCrypto from rfl, htd, ← hsClean]; dsimp only
    have hrem_c : gClean.session.remoteIdentity = some baseIdB := by rw [hsClean]; exact hr4
    rw [hrem_c]; dsimp only [PqParty.trusts]
    simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hCleanEnc : encodeRecordStructure [] (some sdClean) =
      encodeRecordUnderExtras (fun _ => baseXA) gClean := by
    have hs := hlaws.sessEnc_curr hRCleanFor rfl
    exact Option.some.inj hs
  have hCleanLen : (encodeRecordStructure [] (some sdClean)).length ≤ 1209331 := by
    rw [hCleanEnc]; exact reachPqFor_encodeRecord_le_1209331_of_eq hRCleanFor rfl
  have hch3_raw_le : (encodeChainRaw ch3P).length ≤ 100 := emptyMkChain_raw_len_le ch3 hmk3
  have hch3_del_le : (encodeDelimited 0x3a#8 (encodeChainRaw ch3P)).length ≤ 111 := by
    rw [encodeDelimited_length]
    unfold LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.nestedMsgFieldLen
    have hv := (LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.varintLen_bounds
      (BitVec.ofNat 64 (encodeChainRaw ch3P).length)).2
    omega
  have hsdClean_len : (encodeSessionStructure sdClean).length ≤ 1209331 := by
    have hrec_len : (encodeRecordStructure [] (some sdClean)).length =
        (encodeDelimited 0x0a#8 (encodeSessionStructure sdClean)).length := by
      unfold encodeRecordStructure LibsignalBinary.Proofs.Protocol.SessionEncode1.encodePrevSessions; simp
    rw [encodeDelimited_length] at hrec_len
    unfold LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.nestedMsgFieldLen at hrec_len
    omega
  have hsdBug_len : (encodeSessionStructure sdBug).length ≤ 1209442 := by
    have hlen_eq : (encodeSessionStructure sdBug).length =
        (encodeSessionStructure sdClean).length + (encodeDelimited 0x3a#8 (encodeChainRaw ch3P)).length := by
      unfold sdBug encodeSessionStructure
      dsimp only [LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeChainList]
      simp only [List.length_append]
      omega
    omega
  have hrecBug_len : (encodeRecordStructure [] (some sdBug)).length ≤ 1209453 := by
    have hrec_len : (encodeRecordStructure [] (some sdBug)).length =
        (encodeDelimited 0x0a#8 (encodeSessionStructure sdBug)).length := by
      unfold encodeRecordStructure LibsignalBinary.Proofs.Protocol.SessionEncode1.encodePrevSessions; simp
    rw [hrec_len, encodeDelimited_length]
    unfold LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.nestedMsgFieldLen
    have hv := (LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.varintLen_bounds
      (BitVec.ofNat 64 (encodeSessionStructure sdBug).length)).2
    omega
  have hbClean := reachPqFor_session_clone_bounds hRCleanFor rfl
  have hch3_clone_bnd : ProtoChainCloneBounded ch3P := by
    unfold ProtoChainCloneBounded ch3P ProtoChainData.ofReceiverChain
    rw [hmk3]; dsimp only [List.map_nil]
    have hsrk : ch3.senderRatchetKey.serialize.length = 33 := by simp [PublicKey.serialize]
    refine ⟨by unfold MAX_MALLOC_REQ; omega, by unfold MAX_MALLOC_REQ; decide, ?_,
      by unfold MAX_MALLOC_REQ; decide, nofun⟩
    cases ch3.chainKey with
    | none => trivial
    | some ck =>
      dsimp only [Option.map, LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainKeyData.ofChainKey]
      have hkb : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
      unfold MAX_MALLOC_REQ; omega
  have hsdBug_clone_bnd : SessionStructureCloneBounded sdBug := by
    have hc := hbClean.1
    unfold SessionStructureCloneBounded at hc ⊢
    refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, ?_, ?_,
      hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2⟩
    · have hlen5 : sdClean.receiverChains.length = 5 := by
        dsimp only [sdClean, ProtoSessionData.ofSession, pqSessionOf]; rw [hsClean]; rfl
      dsimp only [sdBug]; rw [List.length_cons, hlen5]; unfold MAX_MALLOC_REQ; decide
    · intro ch hch; dsimp only [sdBug] at hch
      rcases List.mem_cons.mp hch with rfl | htl
      · exact hch3_clone_bnd
      · exact hc.2.2.2.2.2.1 ch htl
  have hsdBug_phys : amortizedSessionClonePhysCost sdBug ≤ 33554432 := by
    have h286 : sdClean.pqRatchetState.length ≤ 286196 := hbClean.2.2.2.1
    have hpq_phys : LibsignalBinary.Proofs.Protocol.SessionClone0.vecU8ClonePhysCost
        sdClean.pqRatchetState ≤ 2000000 := by
      unfold LibsignalBinary.Proofs.Protocol.SessionClone0.vecU8ClonePhysCost
        VerifiedLibraries.Mallocng.Pure.mallocPhysCost
      split_ifs
      · decide
      · exact Nat.le_trans (Nat.min_le_left _ _) (by decide)
      · unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
    have hloc_p := vecU8ClonePhysCost_33 sdClean.localIdentityPublic (by
      dsimp only [sdClean, ProtoSessionData.ofSession, pqSessionOf]
      simp [IdentityKey.serialize, PublicKey.serialize])
    have hrem_p := vecU8ClonePhysCost_33 sdClean.remoteIdentityPublic (by
      dsimp only [sdClean, ProtoSessionData.ofSession, pqSessionOf]; rw [hsClean, hr4]
      simp [IdentityKey.serialize, PublicKey.serialize])
    have hrk_p := vecU8ClonePhysCost_32 sdClean.rootKey (by
      dsimp only [sdClean, ProtoSessionData.ofSession, pqSessionOf]; simp [keyToBytes32])
    have hab_p := vecU8ClonePhysCost_33 sdClean.aliceBaseKey hbClean.2.2.2.2.2.2.2.2.2.2.2.1
    have hsc_p : LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedOptChainClonePhys
        sdClean.senderChain ≤ 450000 := by
      dsimp only [sdClean, ProtoSessionData.ofSession, pqSessionOf]; rw [hsClean]
      unfold LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedOptChainClonePhys
        amortizedProtoChainClonePhys
        LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainData.ofSenderChain
      dsimp only [rsClean, rs1Clean, Option.map]
      have h1 := vecU8ClonePhysCost_33 newKp.publicKey.serialize (by simp [PublicKey.serialize])
      have h2 := vecU8ClonePhysCost_32 newKp.privateKey.bytes.toList (List.Vector.toList_length _)
      have h3 : LibsignalBinary.Proofs.Protocol.SessionClone0.optChainKeyClonePhysCost
          (some (LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainKeyData.ofChainKey sendCk)) ≤ 150000 := by
        unfold LibsignalBinary.Proofs.Protocol.SessionClone0.optChainKeyClonePhysCost
        dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainKeyData.ofChainKey]
        exact vecU8ClonePhysCost_32 (keyToBytes32 sendCk.key) (by simp [keyToBytes32])
      have h4 : LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedVecMkClonePhys [] = 0 := rfl
      omega
    have hpp_p : LibsignalBinary.Proofs.Protocol.SessionClone0.optPendingPreKeyClonePhysCost
        sdClean.pendingPreKey = 0 := by
      dsimp only [sdClean, ProtoSessionData.ofSession, pqSessionOf]; rw [hsClean]; rfl
    have hpk_p : LibsignalBinary.Proofs.Protocol.SessionClone0.optPendingKyberClonePhysCost
        sdClean.pendingKyberPreKey = 0 := by
      dsimp only [sdClean, ProtoSessionData.ofSession, pqSessionOf]; rw [hsClean]; rfl
    have hrcs_bug_p : amortizedVecChainClonePhys (ch3P :: sdClean.receiverChains) ≤ 2000000 := by
      have hrcs_eq : (ch3P :: sdClean.receiverChains) =
          [ProtoChainData.ofReceiverChain ch3, ProtoChainData.ofReceiverChain ch4,
           ProtoChainData.ofReceiverChain ch5, ProtoChainData.ofReceiverChain ch6,
           ProtoChainData.ofReceiverChain ch7,
           ProtoChainData.ofReceiverChain ⟨bug08Pk 8#8, some recvCk1, []⟩] := by
        dsimp only [ch3P, sdClean, ProtoSessionData.ofSession, pqSessionOf]
        rw [hsClean]; rfl
      rw [hrcs_eq]
      unfold amortizedVecChainClonePhys
      simp only [LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedChainSliceClonePhys,
        List.length_cons, List.length_nil]
      have hm6 : VerifiedLibraries.Mallocng.Pure.mallocPhysCost (104 * 6) ≤ 200000 := by decide
      have h3 := emptyMkChain_clone_phys_le ch3 hmk3
      have h4 := emptyMkChain_clone_phys_le ch4 hmk4
      have h5 := emptyMkChain_clone_phys_le ch5 hmk5
      have h6 := emptyMkChain_clone_phys_le ch6 hmk6
      have h7 := emptyMkChain_clone_phys_le ch7 hmk7
      have h8 := emptyMkChain_clone_phys_le ⟨bug08Pk 8#8, some recvCk1, []⟩ rfl
      change (if 6 = 0 then 0 else VerifiedLibraries.Mallocng.Pure.mallocPhysCost (104 * 6) + _) ≤ 2000000
      simp only [show (6 : Nat) ≠ 0 by decide, ↓reduceIte]
      omega
    unfold amortizedSessionClonePhysCost
    dsimp only [sdBug]
    omega
  have hpool_bug : PoolSerializeBounded [] (some sdBug) := by
    refine ⟨⟨by unfold MAX_MALLOC_REQ; decide, nofun, ?_, ?_⟩,
      by decide, nofun, ?_, ?_⟩
    · intro sd hsd; rw [← Option.some.inj hsd]; exact hsdBug_clone_bnd
    · unfold MAX_MALLOC_REQ; omega
    · unfold LibsignalBinary.Proofs.Protocol.SessionRecord1.FILE_CAP; omega
    · intro sd hsd; rw [← Option.some.inj hsd]; exact hsdBug_phys
  have hne_rec : encodeRecordStructure [] (some sdBug) ≠
      encodeRecordUnderExtras (fun _ => baseXA) { bug08G4 with session := gClean.session } := by
    rw [encodeRecordUnderExtras_of_session_eq baseXA
      (g1 := { bug08G4 with session := gClean.session }) (g2 := gClean)
      (hp4.trans hpClean.symm) rfl, ← hCleanEnc]
    have hlt := encodeSessionStructure_len_lt_of_rc_cons sdClean ch3P
    exact fun heq => encodeRecordStructure_ne_of_sess_len_lt hlt
      (by change (encodeSessionStructure sdBug).length < 2 ^ 64; omega) heq.symm
  have hfresh5 : ∀ rc ∈ [ch3, ch4, ch5, ch6, ch7], rc.senderRatchetKey ≠ bug08Pk 8#8 :=
    fun rc hrc => hfresh8 rc (by rw [hrcs4]; exact hrc)
  set rs1Bug : RatchetState :=
    ⟨rk2, some ⟨newKp, sendCk⟩,
      [ch3, ch4, ch5, ch6, ch7, ⟨bug08Pk 8#8, some recvCk0, []⟩], prevCtr, 25000⟩
  set rsBug : RatchetState :=
    ⟨rk2, some ⟨newKp, sendCk⟩,
      [ch3, ch4, ch5, ch6, ch7, ⟨bug08Pk 8#8, some recvCk1, []⟩], prevCtr, 25000⟩
  have hcmkBug : Mut.exec (RatchetState.consumeMessageKey realCrypto.F (bug08Pk 8#8) recvCk0 0#32 .whisper)
      rs1Bug = (.ok mkg, rsBug) := by
    unfold RatchetState.consumeMessageKey
    have hnot_lt : ¬ (0#32 < recvCk0.index) := by dsimp only [recvCk0]; decide
    have hjump : (0#32 - recvCk0.index).toNat = 0 := by dsimp only [recvCk0]; decide
    have hnot_far : ¬ (25000 < 0) := by decide
    simp only [hnot_lt, ↓reduceIte, hjump]
    rw [mut_exec_bind, mut_exec_get]; dsimp only [rs1Bug]
    simp only [hnot_far, ↓reduceIte]
    unfold RatchetState.advanceChain RatchetState.setReceiverChainKey ChainKey.nextChainKey
    have hnot_max : recvCk0.index ≠ BitVec.allOnes 32 := by dsimp only [recvCk0]; decide
    have hfi : rs1Bug.findReceiverChainIndex (bug08Pk 8#8) = some 5 := by
      unfold RatchetState.findReceiverChainIndex
      exact findIdx_append_self (rcs := [ch3, ch4, ch5, ch6, ch7]) hfresh5
    rw [mut_exec_bind, mut_exec_pure]; dsimp only
    rw [mut_exec_bind, mut_exec_liftE]; simp only [hnot_max, ↓reduceIte]
    rw [mut_exec_bind, mut_exec_bind, mut_exec_get]; dsimp only
    rw [hfi]
    dsimp only [rs1Bug, List.getElem?_cons_succ, List.getElem?_cons_zero,
      List.set_cons_succ, List.set_cons_zero]
    rw [mut_exec_set]; dsimp only; rw [mut_exec_pure]; rfl
  have hmkg_len : mkg.seed.length = 32 := by
    dsimp only [mkg, ChainKey.messageKeys]
    simp [CryptoGames.Ratchet.chainHmac, CryptoGames.HMAC.hmacWith]
  exact ⟨ch3, ch4, ch5, ch6, ch7, sc4, rk1, recvCk0, recvCk1, sendCk, rk2, prevCtr, mkg, gClean,
    hR4, hp4, hv4, hl4, hr4, hsc4, hrcs4, hfresh5, hmk3, hpq4,
    by rw [hpr4]; exact hrc1, by rw [hnew_priv]; exact hrc2, rfl, hcmkBug, hmkg_len,
    hCleanMod, hRClean,
    by rw [hsClean]; dsimp only; rw [hl4], hpool_bug,
    Nat.le_trans hrecBug_len (by unfold Arm64.FS_SAFE_MAX_FILESIZE; decide), hne_rec⟩

/-- Message key generator for Bug08's 5th DH-ratchet attack whisper `recv` (`pk8`). -/
noncomputable def bug08Mkg : MessageKeyGenerator :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec bug08_attack_step_exists))))))))))))

/-- Attack whisper `SignalMessage` (`pk8`, counter `0`, `pqRatchet = [2, 1, 0]`, plaintext `"A"`). -/
@[expose] noncomputable def bug08Sm : SignalMessage :=
  mkWhisperMsg (bug08Pk 8#8) 0#32 0#32 bug08Mkg [0x41#8] baseIdB baseIdA

/-- Serialized whisper message body (without the `0x02` wire prefix). -/
@[expose] noncomputable def bug08Body : Bytes := bug08Sm.serialized

/-- Pre-attack `ProtoSessionData` corresponding to `bug08G4` (`5` receiver chains). -/
@[expose] noncomputable def bug08Sd5 : ProtoSessionData :=
  ProtoSessionData.ofSession (pqSessionOf baseXA bug08G4)

/-- Concrete whisper `recv` CLI input for `Synthetic/Bug08`. -/
@[expose] noncomputable def bug08RecvInp : Inputs :=
  pqRecvInputs realPEParams bug08St5 (wireWhisper :: bug08Body) 0#256

theorem bug08RecvInp_argv : bug08RecvInp.argv = (Cmd.recv (partyAddress .B)).argv := by
  unfold bug08RecvInp CryptoVerification.SignalSession.pqRecvInputs; rfl

theorem bug08Body_tryFrom : SignalMessage.tryFrom protoSignalCodec bug08Body = .ok bug08Sm :=
  mkWhisperMsg_tryFrom (bug08Pk 8#8) 0#32 0#32 bug08Mkg [0x41#8] baseIdB baseIdA (by decide)

theorem bug08Body_cap : (wireWhisper :: bug08Body).length ≤ stdinCapBytes := by
  have hle : bug08Sm.serialized.length ≤ ([0x41#8] : Bytes).length + 512 :=
    LibsignalBinary.Proofs.Cli.MainBridge8.signalMessage_new_len_le
      (by unfold spqrMsgGreater; decide) nofun
  change (wireWhisper :: bug08Sm.serialized).length ≤ 1048576
  simp only [List.length_cons, List.length_nil] at hle ⊢
  omega

/-- Witness-scoped `try_decrypt_with_state` predicate for `Bug08`. -/
@[expose] def bug08TryDecryptPred (sd : ProtoSessionData) (sm : SignalMessage)
    (mt : MessageType) (sNm : List (BitVec 8)) (sDv : BitVec 8)
    (rNm : List (BitVec 8)) (rDv : BitVec 8) (tape : List (BitVec 8)) : Prop :=
  sd = bug08Sd5 ∧ sm = bug08Sm ∧ mt = .whisper ∧
  sNm = bytesOfString (partyAddress .B).name ∧ sDv = BitVec.ofNat 8 (partyAddress .B).device ∧
  rNm = bytesOfString (partyAddress .A).name ∧ rDv = BitVec.ofNat 8 (partyAddress .A).device ∧
  tape = keyToBytes32 0#256

/-- Non-panic `consume_message_key` domain predicate for `Bug08` (avoids needing clean
line-375 `double_ratchet.rs` panic location descriptors when lines shift by `-3`). -/
@[expose] def bug08ConsumeMkDom (theirEk : PublicKey) (ck : ChainKey) (ctr : BitVec 32)
    (mt : MessageType) (rs : RatchetState) : Prop :=
  (RatchetState.consumeMessageKey realCrypto.F theirEk ck ctr mt rs).1 ≠ .error .panic

/-- `CliProtocolModelOps` for `Bug08`: sets `dhRatchetEvict := false`, disables `SampleNTT`
excuses, enables MAC verification, and scopes `spqrRecvTerminates`, `tryDecryptPred`, and
`consumeMkDom`. -/
@[expose] noncomputable def bug08ProtocolOps : CliProtocolModelOps :=
  { cliProtocolOps with
    allowSampleNttExcuse := False
    allowSignalMsgVerifyMac := True
    spqrRecvTerminates := fun stBs msgBs =>
      stBs = bug08SpqrState1 ∧ msgBs = spqrMsgGreater
    dhRatchetEvict := false
    tryDecryptPred := bug08TryDecryptPred
    consumeMkDom := bug08ConsumeMkDom }

/-- Clean `CliStoresSpqrOps` for `Bug08`. -/
@[expose] noncomputable def bug08StoresSpqrOps : CliStoresSpqrOps :=
  concreteStoresSpqrOps sessDec sessEnc PoolDeserializeBounded PoolSerializeBounded
    cliSpqrSendBudgets cliSessCodecPhys cliSessCodecSlots cliKeyCodecPhys cliKeyCodecSlots
    cliDecodeMaxPhys cliDecodeMaxSlots cliAddEpochMaxPhys cliAddEpochMaxSlots
    cliCallocStack cliHookStack

/-- Closed HRM stack bound for `Bug08`. -/
@[expose] noncomputable def bug08HrmStack : Nat :=
  hrmStackMax bug08ProtocolOps bug08StoresSpqrOps

/-- Whisper-`recv`-only `CliHrmModelOps` for `Bug08` (`initDom/decPrekeyDom/encDom := False`). -/
@[expose] noncomputable def bug08Hops : CliHrmModelOps :=
  { defaultHrmModelOps bug08ProtocolOps bug08StoresSpqrOps bug08HrmStack with
    initDom := fun _ _ _ _ _ _ _ _ _ _ => False
    decPrekeyDom := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => False
    encDom := fun _ _ _ _ _ _ _ _ _ _ => False }

private theorem bug08_attack_step_spec :
    ∃ (ch3 ch4 ch5 ch6 ch7 : ReceiverChain) (sc4 : CryptoGames.LibsignalSession.SenderChain)
      (rk1 : BitVec 256) (recvCk0 recvCk1 sendCk : ChainKey) (rk2 : BitVec 256)
      (prevCtr : BitVec 32) (gClean : GhostState Bytes),
      let newKp := KeyPair.generate realCrypto 0#256
      let rsClean : RatchetState :=
        ⟨rk2, some ⟨newKp, sendCk⟩,
          [ch4, ch5, ch6, ch7, ⟨bug08Pk 8#8, some recvCk1, []⟩], prevCtr, 25000⟩
      let rs1Bug : RatchetState :=
        ⟨rk2, some ⟨newKp, sendCk⟩,
          [ch3, ch4, ch5, ch6, ch7, ⟨bug08Pk 8#8, some recvCk0, []⟩], prevCtr, 25000⟩
      let rsBug : RatchetState :=
        ⟨rk2, some ⟨newKp, sendCk⟩,
          [ch3, ch4, ch5, ch6, ch7, ⟨bug08Pk 8#8, some recvCk1, []⟩], prevCtr, 25000⟩
      let sdClean := ProtoSessionData.ofSession (pqSessionOf baseXA gClean)
      let sdBug : ProtoSessionData :=
        { sdClean with receiverChains := ProtoChainData.ofReceiverChain ch3 :: sdClean.receiverChains }
      ReachablePqxdhSession realPEParams baseMeA baseXA bug08G4 ∧
      bug08G4.party = .A ∧
      bug08G4.session.sessionVersion = currentVersion.zeroExtend 32 ∧
      bug08G4.session.localIdentity = baseIdA ∧
      bug08G4.session.remoteIdentity = some baseIdB ∧
      bug08G4.session.senderChain = some sc4 ∧
      bug08G4.session.receiverChains = [ch3, ch4, ch5, ch6, ch7] ∧
      (∀ rc ∈ [ch3, ch4, ch5, ch6, ch7], rc.senderRatchetKey ≠ bug08Pk 8#8) ∧
      ch3.messageKeys = [] ∧
      bug08G4.session.pqRatchetState = bug08SpqrState1 ∧
      rootCreateChain realCrypto bug08G4.session.rootKey (bug08Pk 8#8) sc4.ratchetKey.privateKey =
        .ok (rk1, recvCk0) ∧
      rootCreateChain realCrypto rk1 (bug08Pk 8#8) newKp.privateKey = .ok (rk2, sendCk) ∧
      prevCtr = (if sc4.chainKey.index = 0 then 0 else sc4.chainKey.index - 1) ∧
      Mut.exec (RatchetState.consumeMessageKey realCrypto.F (bug08Pk 8#8) recvCk0 0#32 .whisper) rs1Bug =
        (.ok bug08Mkg, rsBug) ∧
      bug08Mkg.seed.length = 32 ∧
      pqRecvWhisperModel realPEParams bug08St5 bug08Body 0#256 =
        some (some (mkBaseParty { bug08G4 with session := gClean.session }, [0x41#8])) ∧
      ReachablePqxdhSession realPEParams baseMeA baseXA gClean ∧
      gClean.session =
        { bug08G4.session with
          rootKey := rk2
          senderChain := some ⟨newKp, sendCk⟩
          receiverChains := rsClean.receiverChains
          previousCounter := prevCtr
          pendingPreKey := false
          pqRatchetState := bug08SpqrState1 } ∧
      PoolSerializeBounded [] (some sdBug) ∧
      (encodeRecordStructure [] (some sdBug)).length ≤ Arm64.FS_SAFE_MAX_FILESIZE ∧
      encodeRecordStructure [] (some sdBug) ≠
        encodeRecordUnderExtras (fun _ => baseXA) { bug08G4 with session := gClean.session } := by
  let ch3 := Classical.choose bug08_attack_step_exists
  let h1 := Classical.choose_spec bug08_attack_step_exists
  let ch4 := Classical.choose h1; let h2 := Classical.choose_spec h1
  let ch5 := Classical.choose h2; let h3 := Classical.choose_spec h2
  let ch6 := Classical.choose h3; let h4 := Classical.choose_spec h3
  let ch7 := Classical.choose h4; let h5 := Classical.choose_spec h4
  let sc4 := Classical.choose h5; let h6 := Classical.choose_spec h5
  let rk1 := Classical.choose h6; let h7 := Classical.choose_spec h6
  let recvCk0 := Classical.choose h7; let h8 := Classical.choose_spec h7
  let recvCk1 := Classical.choose h8; let h9 := Classical.choose_spec h8
  let sendCk := Classical.choose h9; let h10 := Classical.choose_spec h9
  let rk2 := Classical.choose h10; let h11 := Classical.choose_spec h10
  let prevCtr := Classical.choose h11; let h12 := Classical.choose_spec h11
  let h13 := Classical.choose_spec h12
  let gClean := Classical.choose h13
  exact ⟨ch3, ch4, ch5, ch6, ch7, sc4, rk1, recvCk0, recvCk1, sendCk, rk2, prevCtr, gClean,
    Classical.choose_spec h13⟩

private theorem bug08_dhStep_eq
    {rs0 : RatchetState} {sc4 : CryptoGames.LibsignalSession.SenderChain}
    {rk1 rk2 : BitVec 256} {recvCk0 sendCk : ChainKey} {prevCtr : BitVec 32}
    (hsc : rs0.senderChain = some sc4)
    (hcc1 : rootCreateChain realCrypto rs0.rootKey (bug08Pk 8#8) sc4.ratchetKey.privateKey = .ok (rk1, recvCk0))
    (hcc2 : rootCreateChain realCrypto rk1 (bug08Pk 8#8) (KeyPair.generate realCrypto 0#256).privateKey = .ok (rk2, sendCk))
    (hprev : prevCtr = (if sc4.chainKey.index = 0 then 0 else sc4.chainKey.index - 1)) :
    evalDhRatchetStep bug08ProtocolOps rs0 (bug08Pk 8#8) (keyToBytes32 0#256) =
      some ({ rs0 with
        rootKey := rk2
        senderChain := some ⟨KeyPair.generate realCrypto 0#256, sendCk⟩
        receiverChains := rs0.receiverChains ++ [⟨bug08Pk 8#8, some recvCk0, []⟩]
        previousCounter := prevCtr }, recvCk0) := by
  have hlaws := cliProtocolFullLawsFor_holds
  unfold evalDhRatchetStep
  rw [hsc]; dsimp only
  have hc1 : bug08ProtocolOps.createChainEval (keyToBytes32 rs0.rootKey) (bug08Pk 8#8)
      sc4.ratchetKey.privateKey = .ok (keyToBytes32 rk1, recvCk0) := by
    change cliProtocolOps.createChainEval _ _ _ = _
    rw [hlaws.createChainEval_eq, hcc1]; rfl
  rw [hc1]; dsimp only
  have hlen32 : (keyToBytes32 0#256).length = 32 := by simp [keyToBytes32]
  have h32 : ((keyToBytes32 0#256).take 32).length = 32 := by simp [hlen32]
  rw [dite_eq_left h32]
  have hvec : (⟨(keyToBytes32 0#256).take 32, h32⟩ : List.Vector (BitVec 8) 32) =
      CryptoGames.Ratchet.keyToBytesVec32 0#256 :=
    Subtype.ext (by simp [CryptoGames.Ratchet.keyToBytesVec32, List.take_of_length_le (Nat.le_of_eq hlen32)])
  have hkp : (⟨⟨⟨CryptoGames.RFC7748.x25519Pubkey (clampScalar ⟨(keyToBytes32 0#256).take 32, h32⟩).toList,
      LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.hs_x25519Pubkey_len _⟩⟩,
      ⟨clampScalar ⟨(keyToBytes32 0#256).take 32, h32⟩⟩⟩ : KeyPair) =
      KeyPair.generate realCrypto 0#256 := by
    unfold KeyPair.generate realCrypto CryptoGames.RFC7748.x25519PubFromSecretRef
    dsimp only; rw [hvec]
  have hpriv : (⟨clampScalar ⟨(keyToBytes32 0#256).take 32, h32⟩⟩ : CryptoGames.LibsignalSession.PrivateKey) =
      (KeyPair.generate realCrypto 0#256).privateKey := by rw [← hkp]
  have hc2 : bug08ProtocolOps.createChainEval (keyToBytes32 rk1) (bug08Pk 8#8)
      ⟨clampScalar ⟨(keyToBytes32 0#256).take 32, h32⟩⟩ = .ok (keyToBytes32 rk2, sendCk) := by
    change cliProtocolOps.createChainEval _ _ _ = _
    rw [hpriv, hlaws.createChainEval_eq, hcc2]; rfl
  rw [hc2]; dsimp only
  rw [LibsignalBinary.Proofs.Cli.MainBridge5.bytesToKey32_keyToBytes32]
  dsimp only [bug08ProtocolOps]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hprev' : (if (sc4.chainKey.index == 0#32) = true then 0#32 else sc4.chainKey.index - 1#32) = prevCtr := by
    rw [hprev]; by_cases hi : sc4.chainKey.index = 0#32 <;> simp [hi]
  rw [hprev']
  rw [hkp]

private theorem bug08_fromSessionState_eq (s : SessionState Bytes) (remIk : IdentityKey)
    (hrem : s.remoteIdentity = some remIk) :
    (Mut.exec TripleRatchet.fromSessionState s).1 =
      .ok ⟨⟨s.rootKey, s.senderChain, s.receiverChains, s.previousCounter, 25000⟩,
        s.pqRatchetState, s.localIdentity, remIk⟩ := by
  rcases s with ⟨_, _, _ | _, _, _, _, _, _, _⟩
  · cases hrem
  · injection hrem with h; subst h; rfl

private theorem bug08_evalTryDecrypt_ok {pops : CliProtocolModelOps}
    {sd : ProtoSessionData} {sm : SignalMessage}
    {rName lName tape pt : Bytes} {rDev lDev : BitVec 8}
    {localIk remoteIk : IdentityKey} {tr : TripleRatchet Bytes}
    {rs1 rs2 : RatchetState} {ck : ChainKey} {mkg : MessageKeyGenerator}
    {spqrOut : CryptoVerification.LibsignalSpqrV1.Recv}
    {salt : CryptoGames.HKDF.Salt}
    (hloc : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
      sd.localIdentityPublic = .ok localIk)
    (hrem_ne : sd.remoteIdentityPublic.isEmpty = false)
    (hrem : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
      sd.remoteIdentityPublic = .ok remoteIk)
    (hself : LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.isSameAccountBool
      localIk lName remoteIk rName = false)
    (htr : pops.trExtract sd false = .ok tr)
    (hfind : tr.ratchet.findReceiverChainKey sm.senderRatchetKey = .ok none)
    (hdh : evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape = some (rs1, ck))
    (hcmk : pops.consumeMkEval realCrypto.F sm.senderRatchetKey ck sm.counter .whisper rs1 =
      (.ok mkg, rs2))
    (hspqr : recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
      tr.pqrState sm.pqRatchet = .ok spqrOut)
    (hsalt : CryptoVerification.LibsignalSpqrV1.recvKeyToSalt? spqrOut.key = some salt)
    (hmac : pops.verifyMacEval realCrypto.F sm
      (LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.serializeProtocolAddresses
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse
        rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32))
      tr.remoteIdentityKey tr.localIdentityKey
      (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys realCrypto.F
        (.seed mkg) salt).macKey = true)
    (hcbc : CryptoGames.LibsignalSession.aesCbcDecrypt CryptoGames.AES256.aes256Dec
      (CryptoVerification.LibsignalAesCbc.bytesToKey
        (keyToBytes32 (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys
          realCrypto.F (.seed mkg) salt).cipherKey))
      (CryptoGames.CBC.bytesToBlock
        (CryptoGames.CBC.blockToBytesLE
          (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys
            realCrypto.F (.seed mkg) salt).iv))
      sm.ciphertext = some pt)
    (hcommit : pops.commitSpqrState = true := by rfl) :
    evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops sd sm rName rDev lName lDev tape =
      .ok (pt, { LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyTrProto
          { tr with ratchet := rs2, pqrState := spqrOut.state } sd with
        pendingPreKey := none, pendingKyberPreKey := none }, tr.remoteIdentityKey) := by
  unfold evalTryDecryptWithState
  simp only [hloc, hrem_ne, hrem, Bool.false_eq_true, ↓reduceIte, Except.map, hself, htr,
    hfind, Except.toOption, hdh, hcmk, hspqr, hsalt, hmac, Bool.not_true, hcbc, hcommit]

/-- Main pure witness theorem for `Synthetic/Bug08`:
- `cliExecPre` holds for `bug08Hops` (`dhRatchetEvict := false`) on `bug08RecvInp`;
- `cliExecEval` strictly differs from `pqxdhExpectedOutcome` because the persisted `SessionRecord`
  retains the 6th receiver chain (`ch3 :: cleanRcs`) instead of evicting `ch3`. -/
theorem bug08_recv_exec_and_ne :
    let fs0 := initFsState (cliProcessInputs bug08RecvInp)
    let cmd := Cmd.recv (partyAddress .B)
    cliExecPre (cliRunDom bug08Hops) (cliRunEval bug08Hops) cmd fs0.tree
      (keyToBytes32 0#256) (wireWhisper :: bug08Body) ∧
    cliExecEval (cliRunEval bug08Hops) cmd fs0 (keyToBytes32 0#256) (wireWhisper :: bug08Body) ≠
      pqxdhExpectedOutcome realPEParams bug08RecvInp
        (pqRecvWhisperModel realPEParams bug08St5 bug08Body 0#256) := by
  intro fs0 cmd
  have hpair := validAddressPair_partyAddress
  have hdom : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A) (partyAddress .B) bug08St5 :=
    pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr bug08_st5_in_domain
  have hlaws := cliProtocolFullLawsFor_holds
  obtain ⟨ch3, ch4, ch5, ch6, ch7, sc4, rk1, recvCk0, recvCk1, sendCk, rk2, prevCtr, gClean,
    hR4, hp4, hv4, hl4, hr4, hsc4, hrcs4, hfresh5, hmk3, hpq4, hcc1, hcc2, hprev, hcmkBug, _,
    hCleanMod, _, hsClean, hpoolBug, hlenBug, hneRec⟩ := bug08_attack_step_spec
  have hR4for : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      baseMeA baseXA bug08G4 :=
    reachablePqxdhSessionFor_partyAddress_iff.mpr hR4
  have hb := reachPqFor_session_clone_bounds hR4for rfl
  have hinv := reachPqFor_invCli hR4for
  have hcl := reachPqFor_senderChainClamped hR4for
  set rName := bytesOfString (partyAddress .B).name
  set rDev := BitVec.ofNat 8 (partyAddress .B).device
  set lName := bytesOfString (partyAddress .A).name
  set lDev := BitVec.ofNat 8 (partyAddress .A).device
  have hfs0_tree_eq : fs0.tree = (initFsState (cliProcessInputs
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor realPEParams
        (partyAddress .A) (partyAddress .B) bug08St5 cmd []
        (keyToBytes32 0#256) (wireWhisper :: bug08Body)))).tree := by
    dsimp only [fs0, bug08RecvInp, cmd]
    rw [← pqRecvInputsFor_partyAddress]; rfl
  have hfs0_eq : fs0.entries = (initFsState (cliProcessInputs
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor realPEParams
        (partyAddress .A) (partyAddress .B) bug08St5 cmd []
        (keyToBytes32 0#256) (wireWhisper :: bug08Body)))).entries :=
    congrArg Arm64.FsTree.entries hfs0_tree_eq
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := bug08St5)
    (cmd := cmd) (extra := []) (coins := keyToBytes32 0#256) (stdin := wireWhisper :: bug08Body)
    hpair (by intro _ h; cases h) (by intro _ h; cases h)
  have hload := evalLoadSession_pqInputsFor hlaws hpair hdom
    (cmd := cmd) (extra := []) (coins := keyToBytes32 0#256) (stdin := wireWhisper :: bug08Body)
    (by intro _ h; cases h) (by intro _ h; cases h)
  have hstores := storesEval_pqInputsFor hpair hdom
    (cmd := cmd) (extra := []) (coins := keyToBytes32 0#256) (stdin := wireWhisper :: bug08Body)
    (by intro _ h; cases h) (by intro _ h; cases h)
  have hres_own' : LibsignalBinary.Proofs.Cli.MainRunDefs.resolveOwnAddress? fs0.entries [] =
      some (lName, lDev) := by rw [hfs0_eq]; exact hstores.1
  have hpeer' : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalPeerIdentity fs0.entries [] rName =
      some (some baseIdB) := by rw [hfs0_eq]; exact hstores.2.2.2.1
  have hload' : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession sessDec
      fs0.entries [] rName rDev =
      some (some ([], some bug08Sd5)) := by rw [hfs0_eq]; exact hload
  set rs0 : RatchetState :=
    ⟨bug08G4.session.rootKey, some sc4, [ch3, ch4, ch5, ch6, ch7], bug08G4.session.previousCounter, 25000⟩
  set tr0 : TripleRatchet Bytes := ⟨rs0, bug08SpqrState1, baseIdA, baseIdB⟩
  set newKp := KeyPair.generate realCrypto 0#256
  set rs1Bug : RatchetState :=
    ⟨rk2, some ⟨newKp, sendCk⟩,
      [ch3, ch4, ch5, ch6, ch7, ⟨bug08Pk 8#8, some recvCk0, []⟩], prevCtr, 25000⟩
  set rsBug : RatchetState :=
    ⟨rk2, some ⟨newKp, sendCk⟩,
      [ch3, ch4, ch5, ch6, ch7, ⟨bug08Pk 8#8, some recvCk1, []⟩], prevCtr, 25000⟩
  set sdClean := ProtoSessionData.ofSession (pqSessionOf baseXA gClean)
  set sdBug : ProtoSessionData :=
    { sdClean with receiverChains := ProtoChainData.ofReceiverChain ch3 :: sdClean.receiverChains }
  have htr_ext : bug08ProtocolOps.trExtract bug08Sd5 false = .ok tr0 := by
    dsimp only [bug08ProtocolOps, bug08Sd5]
    rw [hlaws.trExtract_false baseXA bug08G4 hcl, bug08_fromSessionState_eq _ baseIdB hr4]
    dsimp only [tr0, rs0]; rw [hl4, hsc4, hrcs4, hpq4]
  have hfind0 : rs0.findReceiverChainKey (bug08Pk 8#8) = .ok none := by
    unfold RatchetState.findReceiverChainKey RatchetState.findReceiverChainIndex
    dsimp only [rs0]; rw [findIdx_none_of_forall_ne hfresh5]
  have hdh_eq : evalDhRatchetStep bug08ProtocolOps rs0 (bug08Pk 8#8) (keyToBytes32 0#256) =
      some (rs1Bug, recvCk0) := by
    have h := bug08_dhStep_eq (rs0 := rs0) (sc4 := sc4) (rk1 := rk1) (rk2 := rk2)
      (recvCk0 := recvCk0) (sendCk := sendCk) (prevCtr := prevCtr) rfl hcc1 hcc2 hprev
    exact h
  have hloc_dec : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
      bug08Sd5.localIdentityPublic = .ok baseIdA := by
    dsimp only [bug08Sd5, ProtoSessionData.ofSession, pqSessionOf]
    rw [hl4]; exact decodeIdentityKey_serialize baseIdA
  have hrem_ne : bug08Sd5.remoteIdentityPublic.isEmpty = false := by
    dsimp only [bug08Sd5, ProtoSessionData.ofSession, pqSessionOf]; rw [hr4]; rfl
  have hrem_dec : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
      bug08Sd5.remoteIdentityPublic = .ok baseIdB := by
    dsimp only [bug08Sd5, ProtoSessionData.ofSession, pqSessionOf]
    rw [hr4]; exact decodeIdentityKey_serialize baseIdB
  have hself_f : LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.isSameAccountBool
      baseIdA lName baseIdB rName = false :=
    LibsignalBinary.Proofs.Cli.MainBridge2.isSameAccountBool_validPair hpair .A baseIdA baseIdB
  have hspqr1 : recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
      bug08SpqrState1 spqrMsgGreater = .ok { key := some [], state := bug08SpqrState1 } :=
    spqrRecv_state1_greater bug08Pqr0
  have hsm_ek : bug08Sm.senderRatchetKey = bug08Pk 8#8 := rfl
  have hsm_ctr : bug08Sm.counter = 0#32 := rfl
  have hsm_pq : bug08Sm.pqRatchet = spqrMsgGreater := rfl
  have hsdBug_eq : ({ LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyTrProto
      ⟨rsBug, bug08SpqrState1, baseIdA, baseIdB⟩ bug08Sd5 with
      pendingPreKey := none, pendingKyberPreKey := none } : ProtoSessionData) = sdBug := by
    dsimp only [sdBug, sdClean, bug08Sd5, LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyTrProto,
      ProtoSessionData.ofSession, pqSessionOf, rsBug]
    rw [hsClean]; dsimp only
    rw [hl4, hr4]; rfl
  have hser_addr := LibsignalBinary.Proofs.Cli.MainBridge5.serializeAddrs_expected_for
    realPEParams (partyAddress .A) (partyAddress .B) hpair .A
  dsimp only [LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty, Party.other] at hser_addr
  have htd_bug : evalTryDecryptWithState realCrypto.F realPqxdhPrims.K bug08ProtocolOps
      bug08Sd5 bug08Sm rName rDev lName lDev (keyToBytes32 0#256) =
      .ok ([0x41#8], sdBug, baseIdB) := by
    have h := bug08_evalTryDecrypt_ok (pops := bug08ProtocolOps) (sd := bug08Sd5) (sm := bug08Sm)
      (rName := rName) (lName := lName) (tape := keyToBytes32 0#256) (pt := [0x41#8])
      (rDev := rDev) (lDev := lDev) (tr := tr0) (rs1 := rs1Bug) (rs2 := rsBug)
      (ck := recvCk0) (mkg := bug08Mkg)
      (spqrOut := { key := some [], state := bug08SpqrState1 }) (salt := none)
      hloc_dec hrem_ne hrem_dec hself_f htr_ext
      (by rw [hsm_ek]; exact hfind0)
      (by rw [hsm_ek]; exact hdh_eq)
      (by rw [hsm_ek, hsm_ctr]; exact hcmkBug)
      (by rw [hsm_pq]; exact hspqr1)
      (by decide)
      (by dsimp only [tr0, rName, rDev, lName, lDev]; rw [hser_addr]
          exact mkWhisperMsg_verifyMac (bug08Pk 8#8) 0#32 0#32 bug08Mkg [0x41#8] baseIdB baseIdA _)
      (by rw [LibsignalBinary.Proofs.Cli.MainBridge5.bytesToKey_keyToBytes32,
            CryptoGames.CBC.bytesToBlock_blockToBytesLE]
          exact mkWhisperMsg_cbcDec (bug08Pk 8#8) 0#32 0#32 bug08Mkg [0x41#8] baseIdB baseIdA)
    rw [h, hsdBug_eq]
  obtain ⟨hser_eq, hser9, hct_le, hpq_le⟩ := signalMessage_tryFrom_bounds bug08Body_tryFrom
  have hbody_le : bug08Body.length ≤ stdinCapBytes := by
    have := bug08Body_cap; simp only [List.length_cons] at this; omega
  have hcap_val : stdinCapBytes = 1048576 := rfl
  have hp_len (Q : Party) :
      (bytesOfString (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty
        (partyAddress .A) (partyAddress .B) Q).name).length ≤ 8180 := by
    cases Q <;> decide
  have hdom_dec : ratchetDecSignalDom realCrypto.F realPqxdhPrims.K bug08ProtocolOps
      bug08StoresSpqrOps fs0.tree bug08Sm rName rDev lName lDev [] [] [] (keyToBytes32 0#256) := by
    refine ⟨hp_len .B, hp_len .A,
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .B),
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .A),
      by omega, by rw [hser_eq]; omega, by omega,
      by unfold MAX_MALLOC_REQ; omega,
      by rw [hser_eq]; omega,
      by rw [hfs0_tree_eq]; exact ext_dirValidRead_nil _ _ _ ▸
        hdvr.2.2.2.2.1 (partyAddress .B) (validCliAddress_of_pair hpair .B) [] nofun,
      by rw [hfs0_tree_eq]; exact ext_dirValidRead_nil _ _ _ ▸
        hdvr.2.2.2.1 (partyAddress .B) (validCliAddress_of_pair hpair .B) [] nofun,
      by decide, by decide, fun bs hg hne => by
        rw [hfs0_tree_eq] at hg
        exact sessDeserBounded_pqInputsFor (cmd := cmd) (extra := []) (coins := keyToBytes32 0#256)
          (stdin := wireWhisper :: bug08Body) hlaws hpair hdom (by intro _ h; cases h)
          (by intro _ h; cases h) hg hne, ?_⟩
    intro prev curr hls
    dsimp only [bug08StoresSpqrOps, concreteStoresSpqrOps] at hls
    rw [show fs0.tree.entries = fs0.entries from rfl, hload'] at hls
    simp only [Option.some.injEq, Prod.mk.injEq] at hls
    rcases hls with ⟨rfl, rfl⟩
    refine ⟨rfl, fun sd hsd => ?_⟩
    injection hsd with hsd'; subst hsd'
    refine ⟨hb.1, hb.2.1, hb.2.2.1, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, trivial,
      fun pt sd'' rik hev => ?_, fun selfS tr htr => ?_⟩
    · rw [htd_bug] at hev; injection hev with hp'; rcases Prod.mk.inj hp' with ⟨_, hp''⟩
      rcases Prod.mk.inj hp'' with ⟨rfl, _⟩; exact hpoolBug
    · obtain ⟨hrem_tr, hpqr_tr, hrcs_tr, hmfj⟩ := hlaws.trExtract_ok baseXA bug08G4 selfS tr htr
      have hrc_inv : RcsSeedInv tr.ratchet.receiverChains :=
        ⟨hrcs_tr ▸ hinv.receiverChains_len, fun rc_c hrc_c => by
          rw [hrcs_tr] at hrc_c
          exact ⟨(hinv.receiverChains_inv rc_c hrc_c).2.2.1,
                 (hinv.receiverChains_inv rc_c hrc_c).2.2.2⟩⟩
      have hok_tr := chainsOk_of_rcsSeedInv hrc_inv
      have hpqr_eq : tr.pqrState = bug08SpqrState1 := by rw [hpqr_tr, hpq4]
      have hdh_chains : ∀ rs1 ck,
          evalDhRatchetStep bug08ProtocolOps tr.ratchet bug08Sm.senderRatchetKey (keyToBytes32 0#256) =
            some (rs1, ck) →
          CryptoVerification.SessionModel.ChainsOk rs1 := by
        intro rs1 ck hst
        unfold evalDhRatchetStep at hst
        rcases hsc_t : tr.ratchet.senderChain with _ | oldSc
        · rw [hsc_t] at hst; cases hst
        · rw [hsc_t] at hst; dsimp only at hst
          rcases hc1_t : bug08ProtocolOps.createChainEval (keyToBytes32 tr.ratchet.rootKey)
              bug08Sm.senderRatchetKey oldSc.ratchetKey.privateKey with _ | ⟨rk1Bs, recvCk⟩
          · rw [hc1_t] at hst; cases hst
          · rw [hc1_t] at hst; dsimp only at hst
            have h32_t : ((keyToBytes32 0#256).take 32).length = 32 := by simp [keyToBytes32]
            rw [dite_eq_left h32_t] at hst
            rcases hc2_t : bug08ProtocolOps.createChainEval rk1Bs bug08Sm.senderRatchetKey
                ⟨clampScalar ⟨(keyToBytes32 0#256).take 32, h32_t⟩⟩ with _ | ⟨rk2Bs, sendCk⟩
            · rw [hc2_t] at hst; cases hst
            · rw [hc2_t] at hst; dsimp only at hst
              injection hst with hp'; rcases Prod.mk.inj hp' with ⟨rfl, _⟩
              dsimp only [bug08ProtocolOps]; simp only [Bool.false_eq_true, ↓reduceIte]
              intro rc hrc
              rw [List.mem_append, List.mem_singleton] at hrc
              rcases hrc with hrc | rfl
              · exact hok_tr rc hrc
              · exact ⟨by simp, nofun⟩
      refine ⟨hb.2.2.2.2.2.2.1,
        by dsimp only [bug08Sd5, ProtoSessionData.ofSession, pqSessionOf]
           rw [hrem_tr]; exact decodeIdentityKey_serialize _,
        ⟨bug08G4.session.receiverChains, rfl⟩, hok_tr,
        fun hself => hmfj (by
          rw [hself]; unfold ratchetIsSelfSend
          rw [hloc_dec, hrem_ne, hrem_dec]; exact hself_f),
        hdh_chains,
        by have h286 : bug08G4.session.pqRatchetState.length ≤ 286196 := hb.2.2.2.1; rw [hpqr_tr]; omega,
        hlaws.trPqrValid_topStateTight _ (hpqr_tr ▸ reachPqFor_topStateTight hR4for),
        by have := hrc_inv.1; omega,
        fun rc_ch hrc_ch mkg hmkg => by
          rw [hrcs_tr] at hrc_ch; have := (hinv.receiverChains_inv rc_ch hrc_ch).2.2.2 mkg hmkg; omega,
        fun _ => by simp [keyToBytes32],
        Or.inr ⟨hpqr_eq, rfl⟩, trivial, trivial, trivial,
        (fun ck_c _ hck_eq => by
          have hft : tr.ratchet.findReceiverChainKey (bug08Pk 8#8) = .ok none := by
            unfold RatchetState.findReceiverChainKey RatchetState.findReceiverChainIndex
            rw [hrcs_tr, hrcs4, findIdx_none_of_forall_ne hfresh5]
          rw [hsm_ek, hft] at hck_eq; cases hck_eq),
        fun _ rs1 ck mt hst => by
          unfold evalDhRatchetStep at hst
          rcases hsc_t : tr.ratchet.senderChain with _ | oldSc
          · rw [hsc_t] at hst; cases hst
          · rw [hsc_t] at hst; dsimp only at hst
            rcases hc1_t : bug08ProtocolOps.createChainEval (keyToBytes32 tr.ratchet.rootKey)
                bug08Sm.senderRatchetKey oldSc.ratchetKey.privateKey with _ | ⟨rk1Bs, recvCk⟩
            · rw [hc1_t] at hst; cases hst
            · rw [hc1_t] at hst; dsimp only at hst
              have hck_idx0 : recvCk.index = 0#32 := by
                dsimp only [bug08ProtocolOps, cliProtocolOps,
                  LibsignalBinary.Proofs.Protocol.RatchetKeys1.createChainEval] at hc1_t
                split at hc1_t
                · cases hc1_t
                · injection hc1_t with hp'; rcases Prod.mk.inj hp' with ⟨_, rfl⟩; rfl
              have h32_t : ((keyToBytes32 0#256).take 32).length = 32 := by simp [keyToBytes32]
              rw [dite_eq_left h32_t] at hst
              rcases hc2_t : bug08ProtocolOps.createChainEval rk1Bs bug08Sm.senderRatchetKey
                  ⟨clampScalar ⟨(keyToBytes32 0#256).take 32, h32_t⟩⟩ with _ | ⟨rk2Bs, sendCk⟩
              · rw [hc2_t] at hst; cases hst
              · rw [hc2_t] at hst; dsimp only at hst
                injection hst with hp'; rcases Prod.mk.inj hp' with ⟨hrs1_eq, rfl⟩
                have hrs1_rcs : rs1.receiverChains =
                    [ch3, ch4, ch5, ch6, ch7] ++ [⟨bug08Pk 8#8, some recvCk, []⟩] := by
                  rw [← hrs1_eq]; dsimp only [bug08ProtocolOps]
                  simp only [Bool.false_eq_true, ↓reduceIte, hrcs_tr, hrcs4, hsm_ek]
                have hfi : rs1.findReceiverChainIndex (bug08Pk 8#8) = some 5 := by
                  unfold RatchetState.findReceiverChainIndex; rw [hrs1_rcs]
                  exact findIdx_append_self (rcs := [ch3, ch4, ch5, ch6, ch7]) hfresh5
                have hnot_lt : ¬ (0#32 < recvCk.index) := by rw [hck_idx0]; decide
                have hjump : (0#32 - recvCk.index).toNat = 0 := by rw [hck_idx0]; decide
                have hnot_far : ¬ (rs1.maxForwardJumps < 0) := Nat.not_lt_zero _
                have hnot_max : recvCk.index ≠ BitVec.allOnes 32 := by rw [hck_idx0]; decide
                change (Mut.exec (RatchetState.consumeMessageKey realCrypto.F
                  bug08Sm.senderRatchetKey recvCk bug08Sm.counter mt) rs1).1 ≠ .error .panic
                rw [hsm_ek, hsm_ctr]
                unfold RatchetState.consumeMessageKey
                simp only [hnot_lt, ↓reduceIte, hjump]
                rw [mut_exec_bind, mut_exec_get]; dsimp only
                simp only [hnot_far, ↓reduceIte]
                unfold RatchetState.advanceChain RatchetState.setReceiverChainKey
                  ChainKey.nextChainKey
                rw [mut_exec_bind, mut_exec_pure]; dsimp only
                rw [mut_exec_bind, mut_exec_liftE]; simp only [hnot_max, ↓reduceIte]
                rw [mut_exec_bind, mut_exec_bind, mut_exec_get]; dsimp only
                rw [hfi, hrs1_rcs]
                simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ,
                  List.getElem?_cons_zero]
                rw [mut_exec_set]; dsimp only; rw [mut_exec_pure]
                intro h; cases h⟩
  have hdec_val : ratchetDecSignalEval realCrypto.F realPqxdhPrims.K bug08ProtocolOps
      bug08StoresSpqrOps fs0.entries bug08Sm rName rDev lName lDev [] [] [] (keyToBytes32 0#256) =
      .ok ([0x41#8], [], [(rName, baseIdB.publicKey.serialize)],
        [(addressTextBytes rName rDev, encodeRecordStructure [] (some sdBug))]) := by
    unfold ratchetDecSignalEval
    have hload_b : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession
        bug08StoresSpqrOps.sessDec fs0.entries [] rName rDev =
        some (some ([], some bug08Sd5)) := hload'
    rw [hload_b]; dsimp only
    have hsv4 : bug08Sd5.sessionVersion = 4#32 := by
      dsimp only [bug08Sd5, ProtoSessionData.ofSession, pqSessionOf]; rw [hv4]; rfl
    have hmv4 : bug08Sm.messageVersion = 4#8 := rfl
    rw [hsv4, hmv4, htd_bug]; dsimp only
    rw [hpeer']; dsimp only
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hcom_bug := commit_peer_session_bytes_fsView bug08G4 (wireWhisper :: bug08Body) 0#256
    (encodeRecordStructure [] (some sdBug)) hlenBug
  obtain ⟨hdom2, hev2⟩ := cliRun_recv_2 bug08Hops
    fs0.tree rName lName rDev lDev bug08Body (keyToBytes32 0#256) hres_own'
  rw [show fs0.tree.entries = fs0.entries from rfl] at hev2
  obtain ⟨hpre, hev⟩ := cliExec_valid_of_run (rd := cliRunDom bug08Hops) (re := cliRunEval bug08Hops)
    cmd (partyAddress .B) fs0 (keyToBytes32 0#256) (wireWhisper :: bug08Body)
    (validCliAddress_of_pair hpair .B) rfl (by simp [LibsignalBinary.Proofs.Cli.IoDefs.FILE_CAP])
    (by dsimp only [LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap, cmd]
        rw [stdin_cap_eq]; exact decide_eq_true bug08Body_cap)
    (by simp [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend])
    (by dsimp only [cmdToCallVal, cmdEffInput, wireWhisper]
        rw [hdom2]
        refine ⟨by rw [hfs0_tree_eq]; exact hdvr.1 [] nofun, fun sm' htf' => ?_⟩
        rw [bug08Body_tryFrom] at htf'; injection htf' with hsm'; subst hsm'; exact hdom_dec)
    (by intro st' out hok
        dsimp only [cmdToCallVal, cmdEffInput, wireWhisper] at hok
        rw [hev2] at hok
        dsimp only [bug08Hops, defaultHrmModelOps, concreteHrmModelOps] at hok
        rw [bug08Body_tryFrom] at hok; dsimp only at hok
        rw [hdec_val] at hok; injection hok with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩
        exact hcom_bug.1)
  refine ⟨hpre, ?_⟩
  rw [hev]
  dsimp only [cmdToCallVal, cmdEffInput, wireWhisper]
  rw [hev2]; dsimp only [bug08Hops, defaultHrmModelOps, concreteHrmModelOps]
  rw [bug08Body_tryFrom]; dsimp only; rw [hdec_val]; dsimp only
  rw [hCleanMod]
  unfold pqxdhExpectedOutcome observe; dsimp only [Option.map]
  intro hEq
  injection hEq with _ _ hFiles
  have hAt := congrFun hFiles (sessionFile (partyAddress .B))
  dsimp only [fs0, bug08RecvInp, bug08St5, rName, rDev] at hAt
  rw [hcom_bug.2, filesOf_mkBaseParty_session bug08G4 { bug08G4 with session := gClean.session }
    (wireWhisper :: bug08Body) 0#256] at hAt
  injection hAt with hBytes
  exact hneRec hBytes

/-- Concrete witness facts discharging `Bug08TryDecryptDhPre` for `bug08Sd5`, `bug08Sm`,
`partyAddress .B` → `partyAddress .A`, and `keyToBytes32 0#256`. -/
theorem bug08_tryDecryptDh_witness :
    let rName := bytesOfString (partyAddress .B).name
    let rDev := BitVec.ofNat 8 (partyAddress .B).device
    let lName := bytesOfString (partyAddress .A).name
    let lDev := BitVec.ofNat 8 (partyAddress .A).device
    let tape := keyToBytes32 0#256
    ∃ (localIk remoteIk : IdentityKey) (tr : TripleRatchet (List (BitVec 8)))
      (oldSc : CryptoGames.LibsignalSession.SenderChain) (rk1 rk2 : List (BitVec 8))
      (recvCk sendCk : ChainKey) (rs1 rs2 : RatchetState) (mkg : MessageKeyGenerator)
      (spqrOut : CryptoVerification.LibsignalSpqrV1.Recv) (salt : CryptoGames.HKDF.Salt)
      (pt : List (BitVec 8)),
      LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey bug08Sd5.localIdentityPublic = .ok localIk ∧
      bug08Sd5.remoteIdentityPublic.isEmpty = false ∧
      LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey bug08Sd5.remoteIdentityPublic = .ok remoteIk ∧
      bug08ProtocolOps.trExtract bug08Sd5
        (LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.isSameAccountBool localIk lName remoteIk rName) = .ok tr ∧
      (tr.ratchet.findReceiverChainKey bug08Sm.senderRatchetKey).toOption = some none ∧
      tr.ratchet.senderChain = some oldSc ∧
      bug08ProtocolOps.createChainEval (keyToBytes32 tr.ratchet.rootKey) bug08Sm.senderRatchetKey
        oldSc.ratchetKey.privateKey = .ok (rk1, recvCk) ∧
      32 ≤ tape.length ∧
      (∀ (h32 : (tape.take 32).length = 32),
        bug08ProtocolOps.createChainEval rk1 bug08Sm.senderRatchetKey ⟨clampScalar ⟨tape.take 32, h32⟩⟩ =
          .ok (rk2, sendCk)) ∧
      evalDhRatchetStep bug08ProtocolOps tr.ratchet bug08Sm.senderRatchetKey tape = some (rs1, recvCk) ∧
      CryptoVerification.SessionModel.ChainsOk rs1 ∧
      bug08ProtocolOps.consumeMkEval realCrypto.F bug08Sm.senderRatchetKey recvCk bug08Sm.counter .whisper rs1 =
        (.ok mkg, rs2) ∧
      mkg.seed.length < 2 ^ 61 ∧
      bug08ProtocolOps.spqrRecvTerminates tr.pqrState bug08Sm.pqRatchet ∧
      recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) tr.pqrState bug08Sm.pqRatchet =
        .ok spqrOut ∧
      CryptoVerification.LibsignalSpqrV1.recvKeyToSalt? spqrOut.key = some salt ∧
      bug08Sm.verifyMacWithAddresses realCrypto.F
        (LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.serializeProtocolAddresses
          CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse
          rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32))
        tr.remoteIdentityKey tr.localIdentityKey
        (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys realCrypto.F (.seed mkg) salt).macKey = true ∧
      CryptoGames.LibsignalSession.aesCbcDecrypt CryptoGames.AES256.aes256Dec
        (CryptoVerification.LibsignalAesCbc.bytesToKey
          (keyToBytes32 (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys
            realCrypto.F (.seed mkg) salt).cipherKey))
        (CryptoGames.CBC.bytesToBlock
          (CryptoGames.CBC.blockToBytesLE
            (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys
              realCrypto.F (.seed mkg) salt).iv))
        bug08Sm.ciphertext = some pt := by
  intro rName rDev lName lDev tape
  have hpair := validAddressPair_partyAddress
  have hlaws := cliProtocolFullLawsFor_holds
  obtain ⟨ch3, ch4, ch5, ch6, ch7, sc4, rk1, recvCk0, recvCk1, sendCk, rk2, prevCtr, _,
    hR4, _, _, hl4, hr4, hsc4, hrcs4, hfresh5, _, hpq4, hcc1, hcc2, hprev, hcmkBug, hmkgLen,
    _, _, _, _, _, _⟩ := bug08_attack_step_spec
  have hR4for : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      baseMeA baseXA bug08G4 :=
    reachablePqxdhSessionFor_partyAddress_iff.mpr hR4
  have hinv := reachPqFor_invCli hR4for
  have hcl := reachPqFor_senderChainClamped hR4for
  set rs0 : RatchetState :=
    ⟨bug08G4.session.rootKey, some sc4, [ch3, ch4, ch5, ch6, ch7], bug08G4.session.previousCounter, 25000⟩
  set tr0 : TripleRatchet Bytes := ⟨rs0, bug08SpqrState1, baseIdA, baseIdB⟩
  set newKp := KeyPair.generate realCrypto 0#256
  set rs1Bug : RatchetState :=
    ⟨rk2, some ⟨newKp, sendCk⟩,
      [ch3, ch4, ch5, ch6, ch7, ⟨bug08Pk 8#8, some recvCk0, []⟩], prevCtr, 25000⟩
  set rsBug : RatchetState :=
    ⟨rk2, some ⟨newKp, sendCk⟩,
      [ch3, ch4, ch5, ch6, ch7, ⟨bug08Pk 8#8, some recvCk1, []⟩], prevCtr, 25000⟩
  have hloc_dec : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
      bug08Sd5.localIdentityPublic = .ok baseIdA := by
    dsimp only [bug08Sd5, ProtoSessionData.ofSession, pqSessionOf]; rw [hl4]; exact decodeIdentityKey_serialize baseIdA
  have hrem_ne : bug08Sd5.remoteIdentityPublic.isEmpty = false := by
    dsimp only [bug08Sd5, ProtoSessionData.ofSession, pqSessionOf]; rw [hr4]; rfl
  have hrem_dec : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
      bug08Sd5.remoteIdentityPublic = .ok baseIdB := by
    dsimp only [bug08Sd5, ProtoSessionData.ofSession, pqSessionOf]; rw [hr4]; exact decodeIdentityKey_serialize baseIdB
  have hself_f : LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.isSameAccountBool
      baseIdA lName baseIdB rName = false :=
    LibsignalBinary.Proofs.Cli.MainBridge2.isSameAccountBool_validPair hpair .A baseIdA baseIdB
  have htr_ext : bug08ProtocolOps.trExtract bug08Sd5 false = .ok tr0 := by
    change cliProtocolOps.trExtract bug08Sd5 false = .ok tr0
    dsimp only [bug08Sd5]
    rw [hlaws.trExtract_false baseXA bug08G4 hcl, bug08_fromSessionState_eq _ baseIdB hr4]
    dsimp only [tr0, rs0]; rw [hl4, hsc4, hrcs4, hpq4]
  have hfind0 : rs0.findReceiverChainKey (bug08Pk 8#8) = .ok none := by
    unfold RatchetState.findReceiverChainKey RatchetState.findReceiverChainIndex
    dsimp only [rs0]; rw [findIdx_none_of_forall_ne hfresh5]
  have hsm_ek : bug08Sm.senderRatchetKey = bug08Pk 8#8 := rfl
  have hsm_ctr : bug08Sm.counter = 0#32 := rfl
  have hsm_pq : bug08Sm.pqRatchet = spqrMsgGreater := rfl
  have hdh_eq := bug08_dhStep_eq (rs0 := rs0) (sc4 := sc4) (rk1 := rk1) (rk2 := rk2)
    (recvCk0 := recvCk0) (sendCk := sendCk) (prevCtr := prevCtr) rfl hcc1 hcc2 hprev
  have hok_rs1 : CryptoVerification.SessionModel.ChainsOk rs1Bug := by
    intro rc hrc
    dsimp only [rs1Bug] at hrc
    have hmem : rc ∈ [ch3, ch4, ch5, ch6, ch7] ∨ rc = ⟨bug08Pk 8#8, some recvCk0, []⟩ := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrc ⊢
      rcases hrc with h | h | h | h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))
      · exact Or.inr h
    rcases hmem with hmem | rfl
    · have hrc' : rc ∈ bug08G4.session.receiverChains := by rw [hrcs4]; exact hmem
      have hi := hinv.receiverChains_inv rc hrc'
      exact ⟨hi.2.2.1, fun m hm hnil => by have := hi.2.2.2 m hm; simp [hnil] at this⟩
    · exact ⟨by simp, nofun⟩
  have hser_addr := LibsignalBinary.Proofs.Cli.MainBridge5.serializeAddrs_expected_for
    realPEParams (partyAddress .A) (partyAddress .B) hpair .A
  dsimp only [LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty, Party.other] at hser_addr
  refine ⟨baseIdA, baseIdB, tr0, sc4, keyToBytes32 rk1, keyToBytes32 rk2, recvCk0, sendCk,
    rs1Bug, rsBug, bug08Mkg, { key := some [], state := bug08SpqrState1 }, none, [0x41#8],
    hloc_dec, hrem_ne, hrem_dec, by rw [hself_f]; exact htr_ext,
    by rw [hsm_ek]; dsimp only [tr0]; rw [hfind0]; rfl, rfl,
    by rw [hsm_ek]; change cliProtocolOps.createChainEval _ _ _ = _; rw [hlaws.createChainEval_eq, hcc1]; rfl,
    by simp [tape, keyToBytes32],
    fun h32 => by
      have hlen32 : tape.length = 32 := by simp [tape, keyToBytes32]
      have hvec : (⟨tape.take 32, h32⟩ : List.Vector (BitVec 8) 32) = CryptoGames.Ratchet.keyToBytesVec32 0#256 :=
        Subtype.ext (by simp [tape, CryptoGames.Ratchet.keyToBytesVec32, List.take_of_length_le (Nat.le_of_eq hlen32)])
      have hpriv : (⟨clampScalar ⟨tape.take 32, h32⟩⟩ : CryptoGames.LibsignalSession.PrivateKey) =
          (KeyPair.generate realCrypto 0#256).privateKey := by
        rw [hvec]; rfl
      rw [hsm_ek]; change cliProtocolOps.createChainEval _ _ _ = _
      rw [hpriv, hlaws.createChainEval_eq, hcc2]; rfl,
    by rw [hsm_ek]; exact hdh_eq, hok_rs1,
    by rw [hsm_ek, hsm_ctr]; exact hcmkBug,
    by omega, ⟨rfl, hsm_pq⟩,
    by rw [hsm_pq]; exact spqrRecv_state1_greater bug08Pqr0, rfl, ?_, ?_⟩
  · dsimp only [rName, rDev, lName, lDev]; rw [hser_addr]
    exact mkWhisperMsg_verifyMac (bug08Pk 8#8) 0#32 0#32 bug08Mkg [0x41#8] baseIdB baseIdA _
  · rw [LibsignalBinary.Proofs.Cli.MainBridge5.bytesToKey_keyToBytes32,
      CryptoGames.CBC.bytesToBlock_blockToBytesLE]
    exact mkWhisperMsg_cbcDec (bug08Pk 8#8) 0#32 0#32 bug08Mkg [0x41#8] baseIdB baseIdA

end BugInjection.Proofs.Computational.SynSkipKey.Bug08Witness
