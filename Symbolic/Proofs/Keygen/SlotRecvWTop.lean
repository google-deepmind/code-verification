/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Keygen.SlotEnv -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap
import Symbolic.Proofs.Keygen.SlotRecvProm
import Symbolic.Proofs.Keygen.SlotRecvW
import Symbolic.Proofs.Swarm.CREF.Cli.DirBridgeAux
import Symbolic.Proofs.Swarm.CREF.Cli.HooksBridge
import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridge
import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridgeAux
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.OooRpkPure

/-!
# Shared Direct-`ExplainsKeygen` Whisper `recv` Slot (`SlotRecvWTop`)

Proves the top-level whisper `recv` slot contract (`recv_whisper_step_explained`) matching
`MilestoneN0.CliKeygenSlotContracts.recvWhisper` for arbitrary `0 ≤ nA, nB ≤ 100` and arbitrary
`ValidAddressPair ks.aliceAddr ks.bobAddr`.

Dispatches `PostBootCliCorrectFor.recvWhisper` against `pqRecvWhisperModelFor`: over-cap,
missing-session, parse-error, non-panic decrypt-error, missing-remote, and untrusted-key branches
close via `SlotRecvProm.scrubDir_after_recv_reject` and `SlotEnv.stepInvKg_rejected_run`; `.panic`
is ruled out by `OutcomeDirReadEquiv`; the exit-0 accept branch preserves `PartyInvFor`,
`PqDirInvFor`, `PqxdhPartyInSpecDomainFor`, `COooAll`, `BobRecordKyberNoneKg`, `bobActiveBk`,
`SendsFitKg`, `sentMatch`, and `SteadyRecordCanonKg`, then invokes
`SlotRecvW.try_extend_signalMsg_witness_kg` and `SlotRecvW.stepInvAtKg_of_signalMsg_decrypt_kg`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Keygen.SlotRecvWTop

open Arm64.Process (initFsState)
open CryptoGames.LibsignalSession (
  GhostState IdentityKey MessageType SessionState SignalMessage
)
open CryptoGames.LibsignalSessionApi (Session)
open CryptoGames.MLKEM (kyber1024KeyPair)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.E2E (
  PEParams RecordExtras encodeRecordUnderExtras pqxdhSpqrSession wireWhisper
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession (
  Address DirReadEquiv FsReadEquiv Inputs InputsFsValid Outcome OutcomeDirReadEquiv
  PqParty baseKeysFile cliProcessInputs fileCapBytes filesOf isPublicPath partyDirs
  realPEParams sessionFile stdinCapBytes
)
open DY (Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (parsePreKeyWire)
open DY.Libsignal.Composed.Refinement.Cli (
  DirectorySnapshot ValidCliAddress addrOfPair peerOfPair
)
open DY.Libsignal.Composed.Refinement.Keygen (
  BobCallAllowedKg CliCallKg CliEventKg CliTurnKg ExplainsKeygen ExternContractsHoldKeygen
  FilesBoundedKg InputsForKg KeygenBoot KeygenSetup KeygenSetupWF NextEventCollidesKeygen
  PqFromHonestKg PreKeyNoMatchKg RealPrimsMatchKg ValidCallKeygen activeBobBaseKeyKg
  nextBobBaseKeyKg realOpaqueSem runEventOfKg runInputKg scrubDir
)
open DY.Libsignal.PQXDH.Refinement (wirePrekeyTag)
open DY.Libsignal.Rust (RecordRec recordBytes)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor ReachablePqxdhSessionFor ValidAddressPair addrOfParty encodeDirFor
  pqRecvInputsFor pqRecvWhisperModelFor pqxdhExpectedOutcomeFor pqxdhSessionDecryptModelFor
  pqxdhSessionParamsFor
)
open Symbolic.Proofs.Keygen.PqPartyInvN (
  coinsOfParty encodeDirForAddrs normalizePath_sessionFile_of_valid
  partyPublicMatches_of_agree_public partyTagOf validCliAddress_of_peerOfPair
)
open Symbolic.Proofs.Keygen.SlotEnv (
  BobRecordKyberNoneKg PartyInvFor PostBootCliCorrectFor PqBobInvFor PqDirInvFor SendsFitKg
  SteadyRecordCanonKg StepInvKg activeBobBaseKeyKg_snoc_run dir_sessionPathOfPair_of_partyInvFor
  inputsFsValid_of_inputsForKg records_of_partyInvFor sendsFitKg_snoc_run_nonSend sentBodiesKg
  sentBodiesKg_append stepInvKg_rejected_run
)
open Symbolic.Proofs.Keygen.SlotRecvProm (
  after_bobOff_of_not_preKeyNoMatchKg fsReadEquiv_pqRecvInputsFor_of_inputsForKg
  identityKey_eq_of_trusts_peerId keyToBytes32_bytesToKey32_of_len reachPqFor_promote_prom
  recordRec_props_of_encodeRecord_pendingFalse scrubDir_after_promote_accept
  scrubDir_after_recv_reject tryDecryptFromRecord_ok_msgType_prom
  tryDecryptFromRecord_pendingPreKey_false wfPqFor_of_partyInvFor_bounded
)
open Symbolic.Swarm.CREF (COooAll SpqrOooBounded)
open Symbolic.Swarm.CREF.Cli (
  ModelHookBridge encodeRecordX_eq_encodeRecord_pqSession interpOfParams
  modelHookBridge_interpOfParams normalizePath_dir_nat_suf pqSession pqSession_aliceBaseKey
  pqSession_pendingKyberPreKey pqSession_pendingPreKey pqSession_pendingKyberPreKey_of_false
  pqSession_pendingPreKey_of_false pureBinCanonSession_of_deserializeScopeP_Q_any pureSpqrOf
  reachPqInvPure_of_wfPqFor recordBytes_sessionToRecordRecPending_of_encodeRecord_lt
  recordScopeP_of_encodeRecordX_length sessionToRecordRecPending
  sessionToRecordRecPending_eq_sessionToRecordRec tryDecryptFromRecord_eq_tryDecryptFromRecordW_of_bridge
)
open Symbolic.Swarm.CREF.TR.Pure (
  PureRecordRepr slots_DeserializeScopeP_Q slots_NonEmptyV1Q slots_RecordCanonical_Q
  slots_RecordInScopeP slots_RecordScopeP slots_SessionScopeP
)

/-! ## 1. Whisper `recv` Model Dispatch and Post-Accept Invariants -/

private theorem wireWhisper_eq_wireWhisperTag : wireWhisper = wireWhisperTag := rfl

private theorem not_preKeyNoMatchKg_of_whisper {ks : KeygenSetup} {t : CliTurnKg} {c : CliCallKg}
    {body : HwBytes} (hstdin : c.stdin = wireWhisperTag :: body) :
    ¬ PreKeyNoMatchKg ks t c := by
  rintro ⟨_, _, hnw, _⟩
  exact hnw (by simp [hstdin])

private theorem addrOfParty_eq_pair_w {ks : KeygenSetup} {p : Participant} {st : PqParty}
    (hparty : st.party = partyTagOf ks p) :
    addrOfParty ks.aliceAddr ks.bobAddr st.party = addrOfPair ks.alice ks.aliceAddr ks.bobAddr p ∧
    addrOfParty ks.aliceAddr ks.bobAddr st.party.other =
      peerOfPair ks.alice ks.aliceAddr ks.bobAddr p := by
  by_cases hpa : p = ks.alice <;>
    simp [hparty, partyTagOf, addrOfParty, addrOfPair, peerOfPair, hpa]

private theorem parsePreKeyWire_whisper_none (body : HwBytes) :
    parsePreKeyWire (wireWhisperTag :: body) = none := by
  unfold parsePreKeyWire
  have hne : wireWhisperTag ≠ wirePrekeyTag := by decide
  simp [hne]

private theorem activeBobBaseKeyKg_snoc_whisper {ks : KeygenSetup} {evs : List CliEventKg}
    {c : CliCallKg} {peer : Address} {body out : HwBytes}
    (hcmd : c.cmd = .recv peer) (hstdin : c.stdin = wireWhisperTag :: body) :
    activeBobBaseKeyKg ks (evs ++ [.run (runEventOfKg c (some (0, out)))]) =
      activeBobBaseKeyKg ks evs := by
  rw [activeBobBaseKeyKg_snoc_run]
  unfold nextBobBaseKeyKg
  have hin : runInputKg c = wireWhisperTag :: body := by
    simp [runInputKg, hcmd, hstdin]
  simp only [runEventOfKg, hcmd, hin, parsePreKeyWire_whisper_none]
  split <;> rfl

private theorem reachablePqxdhSessionWithAddrs_of_for_w {W : PEParams} {aA aB : Address}
    {me : CryptoVerification.E2E.LocalIdentity} {x : RecordExtras} {g : GhostState HwBytes}
    (h : ReachablePqxdhSessionFor W aA aB me x g) :
    LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap.ReachablePqxdhSessionWithAddrs W
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse aA aB)
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse aB aA) me x g := by
  induction h with
  | initiate X P me b t x g hi => exact .initiate X P me b t x g hi
  | recvPrekey X P me k m rc x g pt hr => exact .recvPrekey X P me k m rc x g pt hr
  | send m r _ hlen ih => exact .send m r ih hlen
  | recv _ hlen hrec ih => exact .recv ih hlen hrec

private theorem validCliAddress_text_len_le_fileCapBytes_w {a : Address}
    (ha : ValidCliAddress a) :
    (CryptoVerification.SignalSession.textBytes a.text).length ≤ fileCapBytes := by
  have ha' : LibsignalBinary.Proofs.Cli.AddressParamDefs.ValidCliAddress a := ⟨ha.1, ha.2.1, ha.2.2⟩
  rw [LibsignalBinary.Proofs.Cli.AddressParamDefs.textBytes_validCliAddress ha']
  have hlen : (Arm64.Process.bytesOfString a.text).length = a.text.length := by
    simp [Arm64.Process.bytesOfString, String.length_toList]
  have hle := (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_text_length ha').2
  unfold fileCapBytes
  omega

private theorem reachPqFor_whisper_w {W : PEParams} {aA aB : Address} {st : PqParty}
    {x : RecordExtras} {g : GhostState HwBytes}
    {body : HwBytes} {parsed : SignalMessage} {rc : BitVec 256}
    {pt : HwBytes} {s' : SessionState HwBytes}
    (hwf : PqxdhPartyInSpecDomainFor W aA aB st) (hsess : st.session = some (x, g))
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok parsed)
    (hdec : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
      ((pqxdhSessionParamsFor W aA aB).expectedAddrs g.party) parsed .whisper rc g.session =
      (.ok pt, s')) :
    ∃ g₁ : GhostState HwBytes,
      ReachablePqxdhSessionFor W aA aB st.me x g₁ ∧ g₁.party = g.party ∧ g₁.session = s' :=
  reachPqFor_promote_prom hwf hsess htry
    (tryDecryptFromRecord_ok_msgType_prom W.C (pqxdhSpqrSession W)
      ((pqxdhSessionParamsFor W aA aB).expectedAddrs g.party) parsed .whisper .preKey rc
      g.session s' pt hdec)

private theorem wfPqFor_of_whisper_decrypt {W : PEParams} {aA aB : Address}
    (hv : ValidAddressPair aA aB) {st : PqParty} {x : RecordExtras} {g : GhostState HwBytes}
    {body : HwBytes} {parsed : SignalMessage} {rc : BitVec 256}
    {pt : HwBytes} {s' : SessionState HwBytes}
    (hwf : PqxdhPartyInSpecDomainFor W aA aB st) (hsess : st.session = some (x, g))
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok parsed)
    (hdec : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
      ((pqxdhSessionParamsFor W aA aB).expectedAddrs g.party) parsed .whisper rc g.session =
      (.ok pt, s')) :
    PqxdhPartyInSpecDomainFor W aA aB { st with session := some (x, { g with session := s' }) } := by
  let st' : PqParty := { st with session := some (x, { g with session := s' }) }
  obtain ⟨g₁, hR₁, hp₁, hs₁⟩ := reachPqFor_whisper_w hwf hsess htry hdec
  have hgp : g.party = st.party := (hwf.1 x g hsess).2.1
  have hmy_valid : ValidCliAddress (addrOfParty aA aB st'.party) := by
    cases st.party
    · exact ⟨hv.1.1, hv.1.2.1, hv.1.2.2⟩
    · exact ⟨hv.2.1.1, hv.2.1.2.1, hv.2.1.2.2⟩
  have hpeer_valid : ValidCliAddress (addrOfParty aA aB st.party.other) := by
    cases st.party
    · exact ⟨hv.2.1.1, hv.2.1.2.1, hv.2.1.2.2⟩
    · exact ⟨hv.1.1, hv.1.2.1, hv.1.2.2⟩
  have hcap' :=
    LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap.encodeDirWithAddrs_nonBaseKeys_length_le_fileCapBytes_of_textLen
      W (addrOfParty aA aB st'.party) (addrOfParty aA aB st'.party.other)
      (validCliAddress_text_len_le_fileCapBytes_w hmy_valid)
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse aA aB)
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse aB aA) st'
      (fun x₁ g₁' hs₁' => by
        simp only [st', Option.some.injEq, Prod.mk.injEq] at hs₁'
        rcases hs₁' with ⟨rfl, rfl⟩
        exact ⟨g₁, reachablePqxdhSessionWithAddrs_of_for_w hR₁, hs₁⟩)
  have hfiles' : ∀ f ∈ encodeDirFor W aA aB st',
      f.2.length < 2 ^ 31 ∧ ((∀ idx, f.1 ≠ baseKeysFile idx) → f.2.length ≤ fileCapBytes) := by
    intro f hf
    have hnbk_le : (∀ idx, f.1 ≠ baseKeysFile idx) → f.2.length ≤ fileCapBytes := hcap' f hf
    refine ⟨?_, hnbk_le⟩
    by_cases hbk : ∀ idx, f.1 ≠ baseKeysFile idx
    · have hle := hnbk_le hbk
      unfold fileCapBytes at hle
      omega
    · have hmem_st : f ∈ encodeDirFor W aA aB st := by
        unfold encodeDirFor at hf ⊢
        simp only [st', hsess, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          or_assoc] at hf ⊢
        rcases hf with rfl | rfl | rfl | h | h | h | h | h | h
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · rw [h] at hbk
          exfalso
          apply hbk
          intro idx heq
          have hnp1 := normalizePath_sessionFile_of_valid hpeer_valid
          have hnp2 : Arm64.normalizePath (baseKeysFile idx) =
              ["last-resort-kyber-pre-keys", toString idx.toNat ++ ".base-keys"] := by
            simpa [baseKeysFile] using normalizePath_dir_nat_suf
              (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") idx.toNat
              (by decide) (by decide) (by decide) (by decide)
          have hcon := congrArg Arm64.normalizePath heq
          rw [hnp1, hnp2] at hcon
          simp at hcon
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
      exact (hwf.2.1 f hmem_st).1
  refine ⟨fun x₁ g₁' hs₁' => ?_, hfiles', hwf.2.2⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hs₁'
  rcases hs₁' with ⟨rfl, rfl⟩
  have hmem_s : (sessionFile (addrOfParty aA aB st'.party.other),
      encodeRecordUnderExtras (fun _ => x) { g with session := s' }) ∈ encodeDirFor W aA aB st' := by
    unfold encodeDirFor
    simp [st']
  exact ⟨⟨g₁, hR₁, hp₁, hs₁⟩, hgp, (hfiles' _ hmem_s).1⟩

private theorem recordScopeP_of_wfPqFor_w {W : PEParams} {aA aB : Address} {st : PqParty}
    {x : RecordExtras} {g : GhostState HwBytes}
    (hwf : PqxdhPartyInSpecDomainFor W aA aB st) (hsess : st.session = some (x, g)) :
    slots_RecordScopeP slots_NonEmptyV1Q ⟨some (pqSession x g)⟩ :=
  recordScopeP_of_encodeRecordX_length x g
    (by have := (reachPqInvPure_of_wfPqFor hwf hsess).2.2; omega)

private theorem recordInScopeP_of_wfPqFor_w {W : PEParams} {aA aB : Address} {st : PqParty}
    {x : RecordExtras} {g : GhostState HwBytes}
    (hwf : PqxdhPartyInSpecDomainFor W aA aB st) (hsess : st.session = some (x, g)) :
    slots_RecordInScopeP ⟨some (pqSession x g)⟩ := by
  obtain ⟨⟨_, hseeds, hrcLe, _, _, _, _, _, _, _, hkyb⟩, _, _⟩ :=
    reachPqInvPure_of_wfPqFor hwf hsess
  intro s hs; injection hs with hs'; subst hs'
  refine ⟨hseeds, by dsimp [pqSession]; unfold CryptoGames.LibsignalSession.maxReceiverChains at hrcLe; omega,
    fun k hk => ?_⟩
  simp only [pqSession_pendingKyberPreKey] at hk
  split at hk
  · have := hkyb k hk; omega
  · cases hk

private theorem recordCanonical_Q_of_wfPqFor_w {W : PEParams} {aA aB : Address} {st : PqParty}
    {x : RecordExtras} {g : GhostState HwBytes}
    (hwf : PqxdhPartyInSpecDomainFor W aA aB st) (hsess : st.session = some (x, g)) :
    slots_RecordCanonical_Q slots_NonEmptyV1Q
      (encodeRecordUnderExtras (fun _ => x) g) (pqSession x g) := by
  obtain ⟨⟨_, _, hrcLe, _, _, hrep, _, hts, _, habk, hkyb⟩, _, _⟩ :=
    reachPqInvPure_of_wfPqFor hwf hsess
  let sx := pqSession x g
  have hrecRepr : PureRecordRepr ⟨some sx⟩ := by
    intro s hs; injection hs with hs'; subst hs'
    refine ⟨hrep.1, hrep.2, ?_, by simp only [sx, pqSession_aliceBaseKey]; omega⟩
    dsimp [CryptoGames.LibsignalSessionApi.Session.Wf, sx, pqSession]
    cases g.session.pendingPreKey <;> rfl
  have hsessScopeP : slots_SessionScopeP sx := by
    refine ⟨hrcLe, fun p hp => ?_, fun k hk => ?_,
      Or.inr (by simpa only [sx, pqSession_aliceBaseKey] using habk)⟩
    · simp only [sx, pqSession_pendingPreKey] at hp
      split at hp
      · injection hp with hp'; subst hp'; exact hts
      · cases hp
    · simp only [sx, pqSession_pendingKyberPreKey] at hk
      split at hk
      · exact hkyb k hk
      · cases hk
  have hdeser : slots_DeserializeScopeP_Q slots_NonEmptyV1Q ⟨some sx⟩ :=
    ⟨⟨recordInScopeP_of_wfPqFor_w hwf hsess, recordScopeP_of_wfPqFor_w hwf hsess, hrecRepr⟩,
      sx, rfl, hsessScopeP⟩
  exact ⟨encodeRecordX_eq_encodeRecord_pqSession x g, hdeser,
    pureBinCanonSession_of_deserializeScopeP_Q_any hdeser⟩

private theorem spqrOooBounded_of_tryDecrypt_realPEParams {interp : ExternInterpretation}
    (hmatch : RealPrimsMatchKg interp)
    {expected : Option HwBytes} {parsed : SignalMessage} {msgType : MessageType}
    {rc : BitVec 256} {st st' : SessionState HwBytes} {pt : HwBytes}
    (hdec : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
      expected parsed msgType rc st = (.ok pt, st'))
    (hooo : SpqrOooBounded st.pqRatchetState)
    (hlen : st.pqRatchetState.length < 2 ^ 32) :
    SpqrOooBounded st'.pqRatchetState := by
  let i' := interpOfParams interp realPEParams
  have hbr : ModelHookBridge i' realPEParams := modelHookBridge_interpOfParams hmatch
  have hdecW : Proofs.libsignal.SR.SessionState.tryDecryptFromRecordW
      (Proofs.libsignal.Hooks2.cryptoOf' i') (Proofs.libsignal.SR.interpW i') (pureSpqrOf i')
      expected parsed msgType rc st = (.ok pt, st') := by
    rwa [← tryDecryptFromRecord_eq_tryDecryptFromRecordW_of_bridge hbr]
  unfold Proofs.libsignal.SR.SessionState.tryDecryptFromRecordW at hdecW
  split at hdecW
  · cases hdecW
  · rcases hst : CryptoGames.LibsignalSession.Mut.exec
        (Proofs.libsignal.SR.SessionState.tryDecryptWithStateW
          (Proofs.libsignal.Hooks2.cryptoOf' i') (Proofs.libsignal.SR.interpW i')
          (pureSpqrOf i') expected parsed msgType rc) st with ⟨r, upd⟩
    rw [hst] at hdecW
    cases r with
    | error _ => cases hdecW
    | ok ptext =>
      injection hdecW with _ hupd
      subst hupd
      exact (Symbolic.Swarm.CREF.CliPure.RpkCli.spqrOooBounded_tryDecryptWithStateW_pureSpqrOf
        (Proofs.libsignal.Hooks2.cryptoOf' i') (Proofs.libsignal.SR.interpW i') i'
        expected parsed msgType rc st upd ptext hst hooo hlen).1

private structure WhisperAcceptBundle {Rel : Inputs → Option Outcome → Prop}
    (interp : ExternInterpretation) (ks : KeygenSetup) (kb : KeygenBoot Rel ks)
    (t : CliTurnKg) (evs : List CliEventKg) (accepted : List HwBytes)
    (c : CliCallKg) (body : HwBytes)
    (code : Nat) (out : HwBytes) (files : DirectorySnapshot)
    (st : PqParty) (x : RecordExtras) (g_s : GhostState HwBytes)
    (s' : SessionState HwBytes) (parsed : SignalMessage) : Prop where
  code_zero : code = 0
  hcoins : c.coins.length = 32
  hbo : BobCallAllowedKg ks t c
  hnot_nm : ¬ PreKeyNoMatchKg ks t c
  hHon : PqFromHonestKg t.sent body
  hTryFrom : SignalMessage.tryFrom protoSignalCodec body = .ok parsed
  hdec : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
      ((pqxdhSessionParamsFor realPEParams ks.aliceAddr ks.bobAddr).expectedAddrs g_s.party)
      parsed .whisper (CryptoGames.HKDF.bytesToKey32 c.coins) g_s.session = (.ok out, s')
  hP_bob : c.party = ks.bob → PartyInvFor interp realPEParams ks accepted ks.bob st (t.dirs ks.bob)
  hdeq_bob : c.party = ks.bob →
      DirReadEquiv (scrubDir files)
        (filesOf (encodeDirForAddrs realPEParams
          (addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
          (peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
          { st with peerId := st.peerId, session := some (x, { g_s with session := s' }) }))
  hrec_old : t.records ks c.party =
      some (recordBytes (sessionToRecordRecPending (pqSession x g_s)))
  hrec_new : (t.after ks c 0 out files).records ks c.party =
      some (recordBytes (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec
        { pqSession x g_s with state := s', pendingPreKey := none, pendingKyberPreKey := none }))
  hrec_other : ∀ q, q ≠ c.party → (t.after ks c 0 out files).records ks q = t.records ks q
  hsteady_new :
      (recordBytes (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec
        { pqSession x g_s with state := s', pendingPreKey := none, pendingKyberPreKey := none })).length <
        2 ^ 32 - 2 ^ 20 →
      SteadyRecordCanonKg
        (recordBytes (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec
          { pqSession x g_s with state := s', pendingPreKey := none, pendingKyberPreKey := none }))
  dirInv' : PqDirInvFor interp realPEParams ks (t.after ks c 0 out files) accepted
  oooAll' : COooAll ((t.after ks c 0 out files).records ks)
  bobKyberNone' : BobRecordKyberNoneKg ks (t.after ks c 0 out files)
  bobActiveBk' :
      ((t.after ks c 0 out files).records ks ks.bob = none →
        activeBobBaseKeyKg ks (evs ++ [.run (runEventOfKg c (some (0, out)))]) = none) ∧
      (∀ rr : RecordRec,
        (t.after ks c 0 out files).records ks ks.bob = some (recordBytes rr) →
        activeBobBaseKeyKg ks (evs ++ [.run (runEventOfKg c (some (0, out)))]) =
          some rr.current.aliceBaseKey)
  sendsFit' : SendsFitKg (evs ++ [.run (runEventOfKg c (some (0, out)))])
  sentMatch' : (t.after ks c 0 out files).sent =
      sentBodiesKg (evs ++ [.run (runEventOfKg c (some (0, out)))])

private theorem whisper_model_dispatch {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    (hmatch : RealPrimsMatchKg interp)
    (hwf : KeygenSetupWF ks)
    (hpost : PostBootCliCorrectFor Rel)
    {t : CliTurnKg} {evs : List CliEventKg} {accepted : List HwBytes}
    (hinv : StepInvKg interp ks kb t evs accepted)
    {c : CliCallKg} {peer : Address} {body : HwBytes} {i : Inputs}
    {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
    (hvc : ValidCallKeygen ks kb.rawDirB t c)
    (hcmd : c.cmd = .recv peer)
    (hstdin : c.stdin = wireWhisperTag :: body)
    (hin : InputsForKg c (t.dirs c.party) i)
    (hrun : Rel i (some (.exited code out files))) :
    StepInvKg interp ks kb (t.after ks c code out files)
      (evs ++ [.run (runEventOfKg c (some (code, out)))]) accepted ∨
    ∃ (st : PqParty) (x : RecordExtras) (g_s : GhostState HwBytes)
      (s' : SessionState HwBytes) (parsed : SignalMessage),
      WhisperAcceptBundle interp ks kb t evs accepted c body code out files st x g_s s' parsed := by
  obtain ⟨hcoins_raw, hstdin_bnd, hbnd, hbo, hvc_body⟩ := hvc
  rw [hcmd] at hcoins_raw hvc_body
  have hcoins : c.coins.length = 32 := hcoins_raw
  have hlen_body : body.length < 2 ^ 32 := by
    unfold DY.Libsignal.Composed.Refinement.Keygen.StdinBoundedKg at hstdin_bnd
    rw [hcmd] at hstdin_bnd
    exact hstdin_bnd.1 body hstdin
  obtain ⟨hparty, hpeer_eq, hbundle, hvc_case⟩ := hvc_body
  have hi_dirs : i.dirs = partyDirs := by
    rw [hin.2.1, hcmd]; simp
  have hi_valid : InputsFsValid i :=
    inputsFsValid_of_inputsForKg hin (fun _ _ h => by rw [hcmd] at h; cases h)
  have hcaller_ex : ∃ st : PqParty,
      PartyInvFor interp realPEParams ks accepted c.party st (t.dirs c.party) := by
    rcases hparty with hca | hcb
    · rw [hca]; exact hinv.dirInv.1
    · have hboF : t.bobOff = false := by
        cases hb : t.bobOff
        · rfl
        · exact absurd hcb (hbo hb)
      obtain ⟨stB, hB⟩ := hinv.dirInv.2.1
      rw [hboF] at hB
      unfold PqBobInvFor at hB
      simp only [Bool.false_eq_true, ↓reduceIte] at hB
      exact ⟨stB, hcb ▸ hB⟩
  obtain ⟨st, hP⟩ := hcaller_ex
  obtain ⟨hmy_eq, hpr_eq⟩ := addrOfParty_eq_pair_w hP.party_eq
  have hpeer_valid : ValidCliAddress (addrOfParty ks.aliceAddr ks.bobAddr st.party.other) := by
    rw [hpr_eq]; exact validCliAddress_of_peerOfPair hwf c.party
  have hwf_st : PqxdhPartyInSpecDomainFor realPEParams ks.aliceAddr ks.bobAddr st :=
    wfPqFor_of_partyInvFor_bounded hwf hP hbnd
  have hdeq_d : DirReadEquiv (t.dirs c.party)
      (filesOf (encodeDirForAddrs realPEParams
        (addrOfParty ks.aliceAddr ks.bobAddr st.party)
        (addrOfParty ks.aliceAddr ks.bobAddr st.party.other) st)) := by
    rw [hmy_eq, hpr_eq]; exact hP.dir_read_equiv
  have hklr_ex : ∃ (k : CryptoVerification.SignalSession.PqKyberKey)
      (seen : List (BitVec 32 × List.Vector (BitVec 8) 32)),
      st.kyberLastResort = [(1#32, k, seen)] := by
    have hklr := hP.kyberLastResort_inv
    rcases coinsOfParty ks c.party with ⟨coinsP, nP⟩
    obtain ⟨seen, hklr_eq, _⟩ := hklr
    exact ⟨_, seen, hklr_eq⟩
  obtain ⟨k_lr, seen_lr, hklr⟩ := hklr_ex
  let rc : BitVec 256 := CryptoGames.HKDF.bytesToKey32 c.coins
  have hrc_eq : CryptoGames.HMAC.keyToBytes32 rc = c.coins :=
    keyToBytes32_bytesToKey32_of_len hcoins
  have hfs : FsReadEquiv
      (initFsState (cliProcessInputs
        (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr st (wireWhisper :: body) rc)))
      (initFsState (cliProcessInputs i)) :=
    (fsReadEquiv_pqRecvInputsFor_of_inputsForKg realPEParams ks.aliceAddr ks.bobAddr
      hpeer_valid hklr hdeq_d hin hi_dirs hbundle hrc_eq).2
  have hargv : i.argv = (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr st
      (wireWhisper :: body) rc).argv := by
    rw [hin.1, hcmd, hpeer_eq, ← hpr_eq]; rfl
  have hstdin_eq : i.stdin = (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr st
      (wireWhisper :: body) rc).stdin := by
    rw [hin.2.2.1, hstdin, wireWhisper_eq_wireWhisperTag]; rfl
  have hvalid_pair : ValidAddressPair ks.aliceAddr ks.bobAddr :=
    ⟨⟨hwf.2.1.1.1, hwf.2.1.1.2.1, hwf.2.1.1.2.2⟩,
     ⟨hwf.2.1.2.1.1, hwf.2.1.2.1.2.1, hwf.2.1.2.1.2.2⟩, hwf.2.1.2.2⟩
  have hodeq := hpost.recvWhisper ks.aliceAddr ks.bobAddr hvalid_pair st body rc i code out files
    hwf_st hlen_body hi_valid hargv hstdin_eq hfs hrun
  by_cases hover : (wireWhisper :: body).length > stdinCapBytes
  · left
    simp only [hover, ↓reduceIte] at hodeq
    obtain ⟨hcode, _, hdeq_rej, hpub_rej⟩ :=
      scrubDir_after_recv_reject realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hklr hdeq_d
        hin hbundle hrc_eq hodeq
    exact stepInvKg_rejected_run hwf (by omega) hparty hbo hdeq_rej hpub_rej hinv
  · simp only [hover, ↓reduceIte] at hodeq
    unfold pqRecvWhisperModelFor at hodeq
    cases hsess : st.session with
    | none =>
      left
      rw [hsess] at hodeq
      simp only [pqxdhExpectedOutcomeFor, Option.map_some, Option.map_none,
        CryptoVerification.SignalSession.observe] at hodeq
      obtain ⟨hcode, _, hdeq_rej, hpub_rej⟩ :=
        scrubDir_after_recv_reject realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hklr hdeq_d
          hin hbundle hrc_eq hodeq
      exact stepInvKg_rejected_run hwf (by omega) hparty hbo hdeq_rej hpub_rej hinv
    | some xg =>
      rcases xg with ⟨x, g_s⟩
      rw [hsess] at hodeq
      dsimp only at hodeq
      cases hTryFrom : SignalMessage.tryFrom protoSignalCodec body with
      | error e =>
        left
        rw [hTryFrom] at hodeq
        simp only [pqxdhExpectedOutcomeFor, Option.map_some, Option.map_none,
          CryptoVerification.SignalSession.observe] at hodeq
        obtain ⟨hcode, _, hdeq_rej, hpub_rej⟩ :=
          scrubDir_after_recv_reject realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hklr hdeq_d
            hin hbundle hrc_eq hodeq
        exact stepInvKg_rejected_run hwf (by omega) hparty hbo hdeq_rej hpub_rej hinv
      | ok parsed =>
        rw [hTryFrom] at hodeq
        dsimp only at hodeq
        unfold pqxdhSessionDecryptModelFor at hodeq
        cases hdec : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
            ((pqxdhSessionParamsFor realPEParams ks.aliceAddr ks.bobAddr).expectedAddrs g_s.party)
            parsed .whisper rc g_s.session with
        | mk res s' =>
          rw [hdec] at hodeq
          cases res with
          | error e =>
            cases e with
            | panic =>
              simp only [pqxdhExpectedOutcomeFor, Option.map_none,
                CryptoVerification.SignalSession.observe, OutcomeDirReadEquiv] at hodeq
            | _ =>
              left
              simp only [pqxdhExpectedOutcomeFor, Option.map_some, Option.map_none,
                CryptoVerification.SignalSession.observe] at hodeq
              obtain ⟨hcode, _, hdeq_rej, hpub_rej⟩ :=
                scrubDir_after_recv_reject realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hklr
                  hdeq_d hin hbundle hrc_eq hodeq
              exact stepInvKg_rejected_run hwf (by omega) hparty hbo hdeq_rej hpub_rej hinv
          | ok pt =>
            dsimp only at hodeq
            cases hrem : s'.remoteIdentity with
            | none =>
              left
              rw [hrem] at hodeq
              simp only [pqxdhExpectedOutcomeFor, Option.map_some, Option.map_none,
                CryptoVerification.SignalSession.observe] at hodeq
              obtain ⟨hcode, _, hdeq_rej, hpub_rej⟩ :=
                scrubDir_after_recv_reject realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hklr
                  hdeq_d hin hbundle hrc_eq hodeq
              exact stepInvKg_rejected_run hwf (by omega) hparty hbo hdeq_rej hpub_rej hinv
            | some k =>
              rw [hrem] at hodeq
              dsimp only at hodeq
              by_cases htrust : st.trusts k = true
              · right
                simp only [htrust, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hodeq
                let g' : GhostState HwBytes := { g_s with session := s' }
                let st' : PqParty := { st with session := some (x, g') }
                have hpeer_eq_st : st.peerId = some k := by
                  have hp := hP.peerId_eq
                  have hid := identityKey_eq_of_trusts_peerId hp htrust
                  rw [hid, hp]
                have hst'_eq :
                    ({ st with peerId := some k, session := some (x, { g_s with session := s' }) } :
                      PqParty) = st' := by
                  dsimp only [st', g']
                  cases st; dsimp only at hpeer_eq_st ⊢; rw [hpeer_eq_st]
                have hodeq' :
                    OutcomeDirReadEquiv
                      (filesOf (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr st
                        (wireWhisper :: body) rc).files)
                      (filesOf i.files)
                      (.exited 0 pt
                        (filesOf ((pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr st
                          (wireWhisper :: body) rc).files ++
                          encodeDirFor realPEParams ks.aliceAddr ks.bobAddr st')))
                      (.exited code out files) := by
                  rw [hst'_eq] at hodeq
                  simpa only [pqxdhExpectedOutcomeFor, Option.map_some,
                    CryptoVerification.SignalSession.observe] using hodeq
                obtain ⟨hcode0, hout_pt, hdeq_scrub, hpub_scrub⟩ :=
                  scrubDir_after_promote_accept realPEParams ks.aliceAddr ks.bobAddr hpeer_valid
                    hsess hklr hin hbundle hrc_eq hodeq'
                subst hcode0
                subst hout_pt
                have hdeq_pair : DirReadEquiv (scrubDir files)
                    (filesOf (encodeDirForAddrs realPEParams
                      (addrOfPair ks.alice ks.aliceAddr ks.bobAddr c.party)
                      (peerOfPair ks.alice ks.aliceAddr ks.bobAddr c.party) st')) := by
                  simpa only [st', hmy_eq, hpr_eq] using hdeq_scrub
                have hpub_pair :
                    let (coins, n) := coinsOfParty ks c.party
                    DY.Libsignal.Composed.Refinement.Keygen.PartyPublicMatches interp
                      (realOpaqueSem interp) coins n (scrubDir files) := by
                  rcases hc : coinsOfParty ks c.party with ⟨coins, n⟩
                  have hpm := hP.public_matches
                  rw [hc] at hpm
                  exact (partyPublicMatches_of_agree_public hpub_scrub).mpr hpm
                have hreach_new :
                    (∃ g₁, ReachablePqxdhSessionFor realPEParams ks.aliceAddr ks.bobAddr st.me x g₁ ∧
                      g₁.party = g_s.party ∧ g₁.session = s') ∧
                    g_s.party = st.party :=
                  ⟨reachPqFor_whisper_w hwf_st hsess hTryFrom hdec, (hP.session_reach x g_s hsess).2⟩
                have hP' : PartyInvFor interp realPEParams ks accepted c.party st' (scrubDir files) :=
                  { party_eq := hP.party_eq
                    me_eq := hP.me_eq
                    peerId_eq := hP.peerId_eq
                    signed_eq := hP.signed_eq
                    oneTime_len := hP.oneTime_len
                    oneTime_entries := hP.oneTime_entries
                    kyberOneTime_len := hP.kyberOneTime_len
                    kyberOneTime_entries := hP.kyberOneTime_entries
                    kyberLastResort_inv := hP.kyberLastResort_inv
                    session_reach := fun x' g₁' hs' => by
                      injection hs' with hpair
                      injection hpair with hx' hg'
                      subst hx'; subst hg'
                      exact hreach_new
                    dir_read_equiv := hdeq_pair
                    public_matches := hpub_pair }
                have hnot_nm : ¬ PreKeyNoMatchKg ks t c := not_preKeyNoMatchKg_of_whisper hstdin
                have hbo_after : (t.after ks c 0 out files).bobOff = t.bobOff :=
                  after_bobOff_of_not_preKeyNoMatchKg hnot_nm 0 out files
                have hP'_after : PartyInvFor interp realPEParams ks accepted c.party st'
                    ((t.after ks c 0 out files).dirs c.party) := by
                  simpa [CliTurnKg.after] using hP'
                have hdirInv' : PqDirInvFor interp realPEParams ks (t.after ks c 0 out files) accepted := by
                  obtain ⟨hA_inv, hB_inv, hother_inv⟩ := hinv.dirInv
                  rcases hparty with hca | hcb
                  · refine ⟨⟨st', hca ▸ hP'_after⟩, ?_, fun q hqa hqb => by
                      simp [CliTurnKg.after, hca, hqa, hother_inv q hqa hqb]⟩
                    obtain ⟨stB, hB⟩ := hB_inv
                    refine ⟨stB, ?_⟩
                    rw [hbo_after]
                    have hdb : (t.after ks c 0 out files).dirs ks.bob = t.dirs ks.bob := by
                      simp [CliTurnKg.after, hca, hwf.1.symm]
                    rw [hdb]; exact hB
                  · have hboF : t.bobOff = false := by
                      cases hb : t.bobOff
                      · rfl
                      · exact absurd hcb (hbo hb)
                    refine ⟨?_, ⟨st', by rw [hbo_after, hboF]; simpa [PqBobInvFor] using hcb ▸ hP'_after⟩,
                      fun q hqa hqb => by simp [CliTurnKg.after, hcb, hqb, hother_inv q hqa hqb]⟩
                    obtain ⟨stA, hA⟩ := hA_inv
                    exact ⟨stA, by simpa [CliTurnKg.after, hcb, hwf.1] using hA⟩
                have hwf_st' : PqxdhPartyInSpecDomainFor realPEParams ks.aliceAddr ks.bobAddr st' :=
                  wfPqFor_of_whisper_decrypt hvalid_pair hwf_st hsess hTryFrom hdec
                let rec₀ : HwBytes := encodeRecordUnderExtras (fun _ => x) g_s
                let rec₁ : HwBytes := encodeRecordUnderExtras (fun _ => x) g'
                have hrec₀_raw : t.records ks c.party = some rec₀ := by
                  rw [records_of_partyInvFor hwf hP, hsess]; rfl
                have hrec₁_raw : (t.after ks c 0 out files).records ks c.party = some rec₁ := by
                  rw [records_of_partyInvFor hwf hP'_after]; rfl
                have hrec_other : ∀ q, q ≠ c.party →
                    (t.after ks c 0 out files).records ks q = t.records ks q := by
                  intro q hq
                  unfold CliTurnKg.records CliTurnKg.after
                  simp [hq]
                have hHon : PqFromHonestKg t.sent body := by
                  rcases hvc_case with ⟨_, body', hwh, hhon⟩ | ⟨hcb, hnw_or_none, _⟩
                  · rw [hstdin] at hwh
                    injection hwh with _ hbe
                    subst hbe
                    exact hhon
                  · rcases hnw_or_none with hnw | hnone
                    · exact absurd (by simp [hstdin]) hnw
                    · rw [← hcb, hrec₀_raw] at hnone
                      cases hnone
                have hlen₀_31 : rec₀.length < 2 ^ 31 :=
                  (reachPqInvPure_of_wfPqFor hwf_st hsess).2.2
                have hlen₁_31 : rec₁.length < 2 ^ 31 :=
                  (reachPqInvPure_of_wfPqFor hwf_st' rfl).2.2
                have hrec₀_rb : rec₀ = recordBytes (sessionToRecordRecPending (pqSession x g_s)) := by
                  have henc := encodeRecordX_eq_encodeRecord_pqSession x g_s
                  have hlt63 : (CryptoVerification.E2E.Record.encodeRecord ⟨some (pqSession x g_s)⟩).length < 2 ^ 63 := by
                    rw [← henc]; dsimp only [rec₀] at hlen₀_31; omega
                  rw [show rec₀ = encodeRecordUnderExtras (fun _ => x) g_s from rfl, henc,
                    recordBytes_sessionToRecordRecPending_of_encodeRecord_lt _ hlt63]
                have hppk_false : s'.pendingPreKey = false :=
                  tryDecryptFromRecord_pendingPreKey_false _ _ _ _ _ _ _ _ _ hdec
                let s_new : Session HwBytes :=
                  { pqSession x g_s with state := s', pendingPreKey := none, pendingKyberPreKey := none }
                have hs_new_eq : pqSession x g' = s_new := by
                  simp [pqSession, s_new, g', hppk_false]
                have hrec₁_rb : rec₁ =
                    recordBytes (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec s_new) := by
                  have henc := encodeRecordX_eq_encodeRecord_pqSession x g'
                  have hlt63 : (CryptoVerification.E2E.Record.encodeRecord ⟨some (pqSession x g')⟩).length < 2 ^ 63 := by
                    rw [← henc]; dsimp only [rec₁] at hlen₁_31; omega
                  have hrb := recordBytes_sessionToRecordRecPending_of_encodeRecord_lt (pqSession x g') hlt63
                  rw [show rec₁ = encodeRecordUnderExtras (fun _ => x) g' from rfl, henc, ← hrb,
                    hs_new_eq, sessionToRecordRecPending_eq_sessionToRecordRec s_new rfl rfl]
                have hrec_old : t.records ks c.party =
                    some (recordBytes (sessionToRecordRecPending (pqSession x g_s))) := by
                  rwa [← hrec₀_rb]
                have hrec_new : (t.after ks c 0 out files).records ks c.party =
                    some (recordBytes (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec s_new)) := by
                  rwa [← hrec₁_rb]
                have hooo₀ : SpqrOooBounded g_s.session.pqRatchetState := by
                  have h0 := hinv.oooAll c.party rec₀ hrec₀_raw
                  rw [hrec₀_rb, Symbolic.Swarm.CREF.CliPure.RpkCli.pqStateOf_recordBytes] at h0
                  simpa only [sessionToRecordRecPending, Swarm.Phase0WholeFunctionBridge.sessionToSessionRec,
                    pqSession] using h0
                have hpq₀_lt : g_s.session.pqRatchetState.length < 2 ^ 32 :=
                  (recordScopeP_of_wfPqFor_w hwf_st hsess) _ rfl
                have hooo₁ : SpqrOooBounded s'.pqRatchetState :=
                  spqrOooBounded_of_tryDecrypt_realPEParams hmatch hdec hooo₀ hpq₀_lt
                have hoooAll' : COooAll ((t.after ks c 0 out files).records ks) := by
                  intro q rec hq
                  by_cases hqc : q = c.party
                  · subst hqc
                    rw [hrec_new] at hq
                    injection hq with hq'; subst hq'
                    rw [Symbolic.Swarm.CREF.CliPure.RpkCli.pqStateOf_recordBytes]
                    simpa only [Swarm.Phase0WholeFunctionBridge.sessionToRecordRec,
                      Swarm.Phase0WholeFunctionBridge.sessionToSessionRec, s_new] using hooo₁
                  · rw [hrec_other q hqc] at hq
                    exact hinv.oooAll q rec hq
                have hsteady_new :
                    (recordBytes (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec s_new)).length <
                      2 ^ 32 - 2 ^ 20 →
                    SteadyRecordCanonKg
                      (recordBytes (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec s_new)) := by
                  intro hlt32
                  rw [← hrec₁_rb] at hlt32 ⊢
                  refine ⟨s_new, ?_, ?_, ?_, ?_, by omega, rfl, hlt32, hooo₁⟩
                  · rw [← hs_new_eq]; exact recordCanonical_Q_of_wfPqFor_w hwf_st' rfl
                  · rw [← hs_new_eq]; exact recordInScopeP_of_wfPqFor_w hwf_st' rfl
                  · rw [← hs_new_eq]; exact recordScopeP_of_wfPqFor_w hwf_st' rfl
                  · simp [s_new, hrem]
                have hbobKyberNone' : BobRecordKyberNoneKg ks (t.after ks c 0 out files) := by
                  intro rr hrr
                  by_cases hcb : c.party = ks.bob
                  · rw [← hcb, hrec₁_raw] at hrr
                    injection hrr with hrb
                    exact (recordRec_props_of_encodeRecord_pendingFalse hppk_false
                      (by omega : rec₁.length < 2 ^ 63) hrb.symm).2.1
                  · rw [hrec_other ks.bob (Ne.symm hcb)] at hrr
                    exact hinv.bobKyberNone rr hrr
                have hbobActiveBk' :
                    ((t.after ks c 0 out files).records ks ks.bob = none →
                      activeBobBaseKeyKg ks (evs ++ [.run (runEventOfKg c (some (0, out)))]) = none) ∧
                    (∀ rr : RecordRec,
                      (t.after ks c 0 out files).records ks ks.bob = some (recordBytes rr) →
                      activeBobBaseKeyKg ks (evs ++ [.run (runEventOfKg c (some (0, out)))]) =
                        some rr.current.aliceBaseKey) := by
                  rw [activeBobBaseKeyKg_snoc_whisper hcmd hstdin]
                  by_cases hcb : c.party = ks.bob
                  · constructor
                    · intro hnone; rw [← hcb, hrec₁_raw] at hnone; cases hnone
                    · intro rr hrr
                      rw [← hcb, hrec₁_raw] at hrr
                      injection hrr with hrb
                      have habk := (recordRec_props_of_encodeRecord_pendingFalse hppk_false
                        (by omega : rec₁.length < 2 ^ 63) hrb.symm).1
                      have h0 := hinv.bobActiveBk.2 (sessionToRecordRecPending (pqSession x g_s))
                        (hcb ▸ hrec_old)
                      rw [h0, habk]; rfl
                  · rw [hrec_other ks.bob (Ne.symm hcb)]
                    exact hinv.bobActiveBk
                have hsendsFit' : SendsFitKg (evs ++ [.run (runEventOfKg c (some (0, out)))]) :=
                  sendsFitKg_snoc_run_nonSend (fun p h => by simp [runEventOfKg, hcmd] at h) hinv.sendsFit
                have hsentMatch' : (t.after ks c 0 out files).sent =
                    sentBodiesKg (evs ++ [.run (runEventOfKg c (some (0, out)))]) := by
                  rw [sentBodiesKg_append, ← hinv.sentMatch]
                  simp [CliTurnKg.after, sentBodiesKg, runEventOfKg, hcmd]
                have hdeq_bob : c.party = ks.bob →
                    DirReadEquiv (scrubDir files)
                      (filesOf (encodeDirForAddrs realPEParams
                        (addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
                        (peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
                        { st with peerId := st.peerId, session := some (x, g') })) := by
                  intro hcb
                  have hst_pid : ({ st with peerId := st.peerId, session := some (x, g') } : PqParty) = st' := by
                    cases st; rfl
                  rw [hst_pid, ← hcb]
                  exact hdeq_pair
                exact ⟨st, x, g_s, s', parsed,
                  { code_zero := rfl
                    hcoins := hcoins
                    hbo := hbo
                    hnot_nm := hnot_nm
                    hHon := hHon
                    hTryFrom := hTryFrom
                    hdec := hdec
                    hP_bob := fun hcb => hcb ▸ hP
                    hdeq_bob := hdeq_bob
                    hrec_old := hrec_old
                    hrec_new := hrec_new
                    hrec_other := hrec_other
                    hsteady_new := hsteady_new
                    dirInv' := hdirInv'
                    oooAll' := hoooAll'
                    bobKyberNone' := hbobKyberNone'
                    bobActiveBk' := hbobActiveBk'
                    sendsFit' := hsendsFit'
                    sentMatch' := hsentMatch' }⟩
              · left
                have htf : st.trusts k = false := Bool.eq_false_iff.mpr htrust
                simp only [htf, Bool.not_false, ↓reduceIte, pqxdhExpectedOutcomeFor,
                  Option.map_some, Option.map_none, CryptoVerification.SignalSession.observe] at hodeq
                obtain ⟨hcode, _, hdeq_rej, hpub_rej⟩ :=
                  scrubDir_after_recv_reject realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hklr
                    hdeq_d hin hbundle hrc_eq hodeq
                exact stepInvKg_rejected_run hwf (by omega) hparty hbo hdeq_rej hpub_rej hinv

/-! ## 2. Top-Level Whisper `recv` Slot (`recv_whisper_step_explained`) -/

/-- Shared direct-`ExplainsKeygen` whisper `recv` slot (`SlotRecvWTop`), matching
`MilestoneN0.CliKeygenSlotContracts.recvWhisper` for arbitrary `0 ≤ nA, nB ≤ 100` and arbitrary
`ValidAddressPair ks.aliceAddr ks.bobAddr`. -/
theorem recv_whisper_step_explained
    {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    (hext : ExternContractsHoldKeygen interp)
    (hmatch : RealPrimsMatchKg interp)
    (hwf : KeygenSetupWF ks)
    (hpost : PostBootCliCorrectFor Rel)
    {t : CliTurnKg} {evs : List CliEventKg} {accepted : List HwBytes}
    (hinv : StepInvKg interp ks kb t evs accepted)
    {c : CliCallKg} {peer : Address} {body : HwBytes} {i : Inputs}
    {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
    (hvc : ValidCallKeygen ks kb.rawDirB t c)
    (hcmd : c.cmd = .recv peer)
    (hstdin : c.stdin = wireWhisperTag :: body)
    (hin : InputsForKg c (t.dirs c.party) i)
    (hrun : Rel i (some (.exited code out files))) :
    StepInvKg interp ks kb (t.after ks c code out files)
      (evs ++ [.run (runEventOfKg c (some (code, out)))]) accepted ∨
    ∃ g ss vis,
      ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs ∧
      NextEventCollidesKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs
        (runEventOfKg c (some (code, out))) := by
  rcases whisper_model_dispatch hmatch hwf hpost hinv hvc hcmd hstdin hin hrun with
    hrej | ⟨st, x, g_s, s', parsed, b⟩
  · exact Or.inl hrej
  · have hcode0 := b.code_zero
    subst hcode0
    have hwrap : Symbolic.Proofs.Keygen.SlotRecvW.SignalMsgWrapSpecKg interp ks evs
        (runEventOfKg c (some (0, out))) body false :=
      Or.inl ⟨rfl, by simp [runEventOfKg, runInputKg, hcmd, hstdin]⟩
    rcases Symbolic.Proofs.Keygen.SlotRecvW.try_extend_signalMsg_witness_kg
        hmatch hext.1 hinv hcmd rfl b.hcoins hwrap b.hHon b.hrec_old b.hTryFrom b.hdec with
      hwit | hcol
    · exact Or.inl
        { dirInv := b.dirInv'
          oooAll := b.oooAll'
          bobKyberNone := b.bobKyberNone'
          bobActiveBk := b.bobActiveBk'
          sendsFit := b.sendsFit'
          sentMatch := b.sentMatch'
          witness := hwit
          clean := fun g ss vis hE hnrc =>
            Symbolic.Proofs.Keygen.SlotRecvW.stepInvAtKg_of_signalMsg_decrypt_kg
              hmatch hext.1 hwf hinv hcmd b.hcoins b.hbo b.hnot_nm b.hP_bob b.hdeq_bob
              hwrap b.hrec_old b.hrec_new b.hrec_other b.hsteady_new rfl b.hTryFrom
              b.hdec hE hnrc }
    · exact Or.inr hcol

end Symbolic.Proofs.Keygen.SlotRecvWTop
