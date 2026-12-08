/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Keygen.SlotEnv -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap
import Symbolic.Proofs.DyWP.FsBootEnv
import Symbolic.Proofs.DyWP.StepWP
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
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Keygen.SlotRecvWTop

open CryptoGames.LibsignalSession (GhostState MessageType SessionState SignalMessage)
open CryptoGames.LibsignalSessionApi (Session)
open CryptoGames.MLKEM (kyber1024KeyPair)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.E2E (PEParams RecordExtras encodeRecordUnderExtras pqxdhSpqrSession wireWhisper)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession (
  Address DirReadEquiv Inputs Outcome OutcomeDirReadEquiv PqParty baseKeysFile fileCapBytes filesOf
  partyDirs realPEParams sessionFile stdinCapBytes
)
open DY (Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (parsePreKeyWire)
open DY.Libsignal.Composed.Refinement.Cli (DirectorySnapshot ValidCliAddress addrOfPair peerOfPair)
open DY.Libsignal.Composed.Refinement.Keygen (
  BobCallAllowedKg CliCallKg CliEventKg CliTurnKg ExplainsKeygen ExternContractsHoldKeygen
  InputsForKg KeygenBoot KeygenSetup KeygenSetupWF NextEventCollidesKeygen PqFromHonestKg
  PreKeyNoMatchKg RealPrimsMatchKg ValidCallKeygen activeBobBaseKeyKg nextBobBaseKeyKg realOpaqueSem
  runEventOfKg runInputKg scrubDir
)
open DY.Libsignal.PQXDH.Refinement (wirePrekeyTag)
open DY.Libsignal.Rust (RecordRec recordBytes)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor ValidAddressPair addrOfParty encodeDirFor pqRecvInputsFor
  pqRecvWhisperModelFor pqxdhExpectedOutcomeFor pqxdhSessionDecryptModelFor pqxdhSessionParamsFor
)
open Symbolic.Proofs.Keygen.PqPartyInvN (encodeDirForAddrs normalizePath_sessionFile_of_valid)
open Symbolic.Proofs.Keygen.SlotEnv (
  BobRecordKyberNoneKg PartyInvFor PostBootCliCorrectFor PqDirInvFor SendsFitKg SteadyRecordCanonKg
  StepInvKg activeBobBaseKeyKg_snoc_run inputsFsValid_of_inputsForKg records_of_partyInvFor
  sendsFitKg_snoc_run_nonSend sentBodiesKg sentBodiesKg_append stepInvKg_rejected_run
)
open Symbolic.Proofs.Keygen.SlotRecvProm (
  after_bobOff_of_not_preKeyNoMatchKg fsReadEquiv_pqRecvInputsFor_of_inputsForKg
  identityKey_eq_of_trusts_peerId keyToBytes32_bytesToKey32_of_len
  recordRec_props_of_encodeRecord_pendingFalse scrubDir_after_promote_accept
  scrubDir_after_recv_reject tryDecryptFromRecord_pendingPreKey_false
)
open Symbolic.Swarm.CREF (COooAll SpqrOooBounded)
open Symbolic.Swarm.CREF.Cli (
  encodeRecordX_eq_encodeRecord_pqSession interpOfParams modelHookBridge_interpOfParams
  normalizePath_dir_nat_suf pqSession pqSession_aliceBaseKey pqSession_pendingKyberPreKey
  pqSession_pendingPreKey pureBinCanonSession_of_deserializeScopeP_Q_any pureSpqrOf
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
    {body : HwBytes} (hstdin : c.stdin = wireWhisperTag :: body) : ¬ PreKeyNoMatchKg ks t c :=
  fun ⟨_, _, hnw, _⟩ => hnw (by simp [hstdin])

private theorem activeBobBaseKeyKg_snoc_whisper {ks : KeygenSetup} {evs : List CliEventKg}
    {c : CliCallKg} {peer : Address} {body out : HwBytes}
    (hcmd : c.cmd = .recv peer) (hstdin : c.stdin = wireWhisperTag :: body) :
    activeBobBaseKeyKg ks (evs ++ [.run (runEventOfKg c (some (0, out)))]) = activeBobBaseKeyKg ks evs := by
  rw [activeBobBaseKeyKg_snoc_run]; unfold nextBobBaseKeyKg
  have hpw : parsePreKeyWire (wireWhisperTag :: body) = none := by unfold parsePreKeyWire; simp [show wireWhisperTag ≠ wirePrekeyTag by decide]
  simp only [runEventOfKg, hcmd, show runInputKg c = wireWhisperTag :: body by simp [runInputKg, hcmd, hstdin], hpw]; split <;> rfl

private theorem wfPqFor_of_whisper_decrypt {aA aB : Address} (hv : ValidAddressPair aA aB)
    {st : PqParty} {x : RecordExtras} {g : GhostState HwBytes}
    {body : HwBytes} {parsed : SignalMessage} {rc : BitVec 256} {pt : HwBytes} {s' : SessionState HwBytes}
    (hwf : PqxdhPartyInSpecDomainFor realPEParams aA aB st) (hsess : st.session = some (x, g))
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok parsed)
    (hdec : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
      ((pqxdhSessionParamsFor realPEParams aA aB).expectedAddrs g.party) parsed .whisper rc g.session = (.ok pt, s')) :
    PqxdhPartyInSpecDomainFor realPEParams aA aB { st with session := some (x, { g with session := s' }) } := by
  let st' : PqParty := { st with session := some (x, { g with session := s' }) }
  obtain ⟨⟨g₁, hR₁, hp₁, hs₁⟩, hgp⟩ := Symbolic.Proofs.DyWP.StepWP.reachablePqxdhSessionFor_of_recv hwf hsess htry hdec
  have hmy_valid : ValidCliAddress (addrOfParty aA aB st'.party) := by cases st.party <;> [exact ⟨hv.1.1, hv.1.2.1, hv.1.2.2⟩; exact ⟨hv.2.1.1, hv.2.1.2.1, hv.2.1.2.2⟩]
  have hpeer_valid : ValidCliAddress (addrOfParty aA aB st.party.other) := by cases st.party <;> [exact ⟨hv.2.1.1, hv.2.1.2.1, hv.2.1.2.2⟩; exact ⟨hv.1.1, hv.1.2.1, hv.1.2.2⟩]
  have hcap' := LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap.encodeDirWithAddrs_nonBaseKeys_length_le_fileCapBytes_of_textLen
    realPEParams (addrOfParty aA aB st'.party) (addrOfParty aA aB st'.party.other)
    (Symbolic.Proofs.DyWP.FsBootEnv.textBytes_validCliAddress_le_fileCap hmy_valid)
    (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse aA aB)
    (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse aB aA) st'
    (fun _ _ hs₁' => by rcases Prod.mk.inj (Option.some.inj hs₁') with ⟨rfl, rfl⟩; exact ⟨g₁, Symbolic.Proofs.DyWP.FsBootEnv.reachablePqxdhSessionWithAddrs_of_for hR₁, hs₁⟩)
  have hfiles' : ∀ f ∈ encodeDirFor realPEParams aA aB st', f.2.length < 2 ^ 31 ∧ ((∀ idx, f.1 ≠ baseKeysFile idx) → f.2.length ≤ fileCapBytes) := fun f hf => by
    refine ⟨?_, hcap' f hf⟩
    by_cases hbk : ∀ idx, f.1 ≠ baseKeysFile idx
    · have hle := hcap' f hf hbk; unfold fileCapBytes at hle; omega
    · refine (hwf.2.1 f ?_).1
      unfold encodeDirFor at hf ⊢; simp only [st', hsess, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hf ⊢
      rcases hf with rfl | rfl | rfl | h | h | h | h | h | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exfalso; apply hbk; intro idx heq; rw [h] at heq
        have hcon := congrArg Arm64.normalizePath heq
        rw [normalizePath_sessionFile_of_valid hpeer_valid,
          show Arm64.normalizePath (baseKeysFile idx) = ["last-resort-kyber-pre-keys", toString idx.toNat ++ ".base-keys"] by
            simpa [baseKeysFile] using normalizePath_dir_nat_suf (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") idx.toNat (by decide) (by decide) (by decide) (by decide)] at hcon
        simp at hcon
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
  refine ⟨fun _ _ hs₁' => ?_, hfiles', hwf.2.2⟩
  rcases Prod.mk.inj (Option.some.inj hs₁') with ⟨rfl, rfl⟩
  exact ⟨⟨g₁, hR₁, hp₁, hs₁⟩, hgp, (hfiles' (sessionFile (addrOfParty aA aB st.party.other),
    encodeRecordUnderExtras (fun _ => x) { g with session := s' }) (by unfold encodeDirFor; simp [st'])).1⟩

private theorem recordCanon_triple_of_wfPqFor_w {W : PEParams} {aA aB : Address} {st : PqParty}
    {x : RecordExtras} {g : GhostState HwBytes}
    (hwf : PqxdhPartyInSpecDomainFor W aA aB st) (hsess : st.session = some (x, g)) :
    slots_RecordScopeP slots_NonEmptyV1Q ⟨some (pqSession x g)⟩ ∧
    slots_RecordInScopeP ⟨some (pqSession x g)⟩ ∧
    slots_RecordCanonical_Q slots_NonEmptyV1Q (encodeRecordUnderExtras (fun _ => x) g) (pqSession x g) := by
  obtain ⟨⟨_, hseeds, hrcLe, _, _, hrep, _, hts, _, habk, hkyb⟩, _, hlen31⟩ := reachPqInvPure_of_wfPqFor hwf hsess
  let sx := pqSession x g
  have hscope : slots_RecordScopeP slots_NonEmptyV1Q ⟨some sx⟩ := recordScopeP_of_encodeRecordX_length x g (by omega)
  have hin : slots_RecordInScopeP ⟨some sx⟩ := fun s hs => by
    cases Option.some.inj hs
    refine ⟨hseeds, by dsimp [sx, pqSession]; unfold CryptoGames.LibsignalSession.maxReceiverChains at hrcLe; omega, fun k hk => ?_⟩
    simp only [sx, pqSession_pendingKyberPreKey] at hk
    split at hk
    · have := hkyb k hk; omega
    · cases hk
  have hrecRepr : PureRecordRepr ⟨some sx⟩ := fun s hs => by
    cases Option.some.inj hs
    exact ⟨hrep.1, hrep.2, by dsimp [CryptoGames.LibsignalSessionApi.Session.Wf, sx, pqSession]; cases g.session.pendingPreKey <;> rfl,
      by simp only [sx, pqSession_aliceBaseKey]; omega⟩
  have hsessScopeP : slots_SessionScopeP sx :=
    ⟨hrcLe,
      (fun p hp => by
        simp only [sx, pqSession_pendingPreKey] at hp
        split at hp
        · cases Option.some.inj hp; exact hts
        · cases hp),
      (fun k hk => by
        simp only [sx, pqSession_pendingKyberPreKey] at hk
        split at hk
        · exact hkyb k hk
        · cases hk),
      Or.inr (by simpa only [sx, pqSession_aliceBaseKey] using habk)⟩
  have hdeser : slots_DeserializeScopeP_Q slots_NonEmptyV1Q ⟨some sx⟩ := ⟨⟨hin, hscope, hrecRepr⟩, sx, rfl, hsessScopeP⟩
  exact ⟨hscope, hin, encodeRecordX_eq_encodeRecord_pqSession x g, hdeser, pureBinCanonSession_of_deserializeScopeP_Q_any hdeser⟩

private theorem spqrOooBounded_of_tryDecrypt_realPEParams {interp : ExternInterpretation}
    (hmatch : RealPrimsMatchKg interp) {expected : Option HwBytes} {parsed : SignalMessage}
    {msgType : MessageType} {rc : BitVec 256} {st st' : SessionState HwBytes} {pt : HwBytes}
    (hdec : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams) expected parsed msgType rc st = (.ok pt, st'))
    (hooo : SpqrOooBounded st.pqRatchetState) (hlen : st.pqRatchetState.length < 2 ^ 32) :
    SpqrOooBounded st'.pqRatchetState := by
  let i' := interpOfParams interp realPEParams
  have hdecW : Proofs.libsignal.SR.SessionState.tryDecryptFromRecordW (Proofs.libsignal.Hooks2.cryptoOf' i') (Proofs.libsignal.SR.interpW i') (pureSpqrOf i') expected parsed msgType rc st = (.ok pt, st') := by
    rwa [← tryDecryptFromRecord_eq_tryDecryptFromRecordW_of_bridge (Symbolic.Proofs.Keygen.SlotRecvW.realPEParams_modelHookBridge hmatch)]
  unfold Proofs.libsignal.SR.SessionState.tryDecryptFromRecordW at hdecW; split at hdecW
  · cases hdecW
  · rcases hst : CryptoGames.LibsignalSession.Mut.exec (Proofs.libsignal.SR.SessionState.tryDecryptWithStateW (Proofs.libsignal.Hooks2.cryptoOf' i') (Proofs.libsignal.SR.interpW i') (pureSpqrOf i') expected parsed msgType rc) st with ⟨r, upd⟩
    rw [hst] at hdecW; cases r with
    | error _ => cases hdecW
    | ok ptext => cases (Prod.mk.inj hdecW).2; exact (Symbolic.Swarm.CREF.CliPure.RpkCli.spqrOooBounded_tryDecryptWithStateW_pureSpqrOf (Proofs.libsignal.Hooks2.cryptoOf' i') (Proofs.libsignal.SR.interpW i') i' expected parsed msgType rc st st' ptext hst hooo hlen).1

private structure WhisperAcceptBundle {Rel : Inputs → Option Outcome → Prop}
    (interp : ExternInterpretation) (ks : KeygenSetup) (kb : KeygenBoot Rel ks)
    (t : CliTurnKg) (evs : List CliEventKg) (accepted : List HwBytes)
    (c : CliCallKg) (body : HwBytes) (code : Nat) (out : HwBytes) (files : DirectorySnapshot)
    (st : PqParty) (x : RecordExtras) (g_s : GhostState HwBytes) (s' : SessionState HwBytes) (parsed : SignalMessage) : Prop where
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
      DirReadEquiv (scrubDir files) (filesOf (encodeDirForAddrs realPEParams
        (addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) (peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
        { st with peerId := st.peerId, session := some (x, { g_s with session := s' }) }))
  hrec_old : t.records ks c.party = some (recordBytes (sessionToRecordRecPending (pqSession x g_s)))
  hrec_new : (t.after ks c 0 out files).records ks c.party =
      some (recordBytes (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec
        { pqSession x g_s with state := s', pendingPreKey := none, pendingKyberPreKey := none }))
  hrec_other : ∀ q, q ≠ c.party → (t.after ks c 0 out files).records ks q = t.records ks q
  hsteady_new :
      (recordBytes (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec
        { pqSession x g_s with state := s', pendingPreKey := none, pendingKyberPreKey := none })).length < 2 ^ 32 - 2 ^ 20 →
      SteadyRecordCanonKg (recordBytes (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec
        { pqSession x g_s with state := s', pendingPreKey := none, pendingKyberPreKey := none }))
  dirInv' : PqDirInvFor interp realPEParams ks (t.after ks c 0 out files) accepted
  oooAll' : COooAll ((t.after ks c 0 out files).records ks)
  bobKyberNone' : BobRecordKyberNoneKg ks (t.after ks c 0 out files)
  bobActiveBk' :
      ((t.after ks c 0 out files).records ks ks.bob = none → activeBobBaseKeyKg ks (evs ++ [.run (runEventOfKg c (some (0, out)))]) = none) ∧
      (∀ rr : RecordRec, (t.after ks c 0 out files).records ks ks.bob = some (recordBytes rr) →
        activeBobBaseKeyKg ks (evs ++ [.run (runEventOfKg c (some (0, out)))]) = some rr.current.aliceBaseKey)
  sendsFit' : SendsFitKg (evs ++ [.run (runEventOfKg c (some (0, out)))])
  sentMatch' : (t.after ks c 0 out files).sent = sentBodiesKg (evs ++ [.run (runEventOfKg c (some (0, out)))])

private theorem whisper_model_dispatch {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    (hmatch : RealPrimsMatchKg interp) (hwf : KeygenSetupWF ks) (hpost : PostBootCliCorrectFor Rel)
    {t : CliTurnKg} {evs : List CliEventKg} {accepted : List HwBytes}
    (hinv : StepInvKg interp ks kb t evs accepted)
    {c : CliCallKg} {peer : Address} {body : HwBytes} {i : Inputs} {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
    (hvc : ValidCallKeygen ks kb.rawDirB t c) (hcmd : c.cmd = .recv peer)
    (hstdin : c.stdin = wireWhisperTag :: body) (hin : InputsForKg c (t.dirs c.party) i)
    (hrun : Rel i (some (.exited code out files))) :
    StepInvKg interp ks kb (t.after ks c code out files) (evs ++ [.run (runEventOfKg c (some (code, out)))]) accepted ∨
    ∃ (st : PqParty) (x : RecordExtras) (g_s : GhostState HwBytes) (s' : SessionState HwBytes) (parsed : SignalMessage),
      WhisperAcceptBundle interp ks kb t evs accepted c body code out files st x g_s s' parsed := by
  obtain ⟨hcoins_raw, hstdin_bnd, hbnd, hbo, hvc_body⟩ := hvc
  rw [hcmd] at hcoins_raw hvc_body
  have hcoins : c.coins.length = 32 := hcoins_raw
  have hlen_body : body.length < 2 ^ 32 := by unfold DY.Libsignal.Composed.Refinement.Keygen.StdinBoundedKg at hstdin_bnd; rw [hcmd] at hstdin_bnd; exact hstdin_bnd.1 body hstdin
  obtain ⟨hparty, hpeer_eq, hbundle, hvc_case⟩ := hvc_body
  obtain ⟨st, hP, hmy_eq, hpr_eq, hpeer_valid, hwf_st, ⟨_, _, hklr⟩, hdeq_d⟩ :=
    Symbolic.Proofs.DyWP.StepWP.caller_ctx_of_pqDirInvFor hwf hinv.dirInv hbnd hbo hparty
  let rc : BitVec 256 := CryptoGames.HKDF.bytesToKey32 c.coins
  have hrc_eq : CryptoGames.HMAC.keyToBytes32 rc = c.coins := keyToBytes32_bytesToKey32_of_len hcoins
  have hfs := (fsReadEquiv_pqRecvInputsFor_of_inputsForKg realPEParams ks.aliceAddr ks.bobAddr (stdin := wireWhisper :: body) hpeer_valid hklr hdeq_d hin (by rw [hin.2.1, hcmd]; simp) hbundle hrc_eq).2
  have hodeq := hpost.recvWhisper ks.aliceAddr ks.bobAddr hwf.2.1 st body rc i code out files hwf_st hlen_body
    (inputsFsValid_of_inputsForKg hin (fun _ _ h => by rw [hcmd] at h; cases h))
    (by rw [hin.1, hcmd, hpeer_eq, ← hpr_eq]; rfl) (by rw [hin.2.2.1, hstdin, wireWhisper_eq_wireWhisperTag]; rfl) hfs hrun
  have hrej : ∀ {c₁ : Nat}, c₁ ≠ 0 →
      OutcomeDirReadEquiv (filesOf (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr st (wireWhisper :: body) rc).files) (filesOf i.files)
        (.exited c₁ [] (filesOf (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr st (wireWhisper :: body) rc).files)) (.exited code out files) →
      StepInvKg interp ks kb (t.after ks c code out files) (evs ++ [.run (runEventOfKg c (some (code, out)))]) accepted := fun hc₁ ho => by
    obtain ⟨hcode, _, hdeq_rej, hpub_rej⟩ := scrubDir_after_recv_reject realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hklr hdeq_d hin hbundle hrc_eq ho
    exact stepInvKg_rejected_run hwf (hcode ▸ hc₁) hparty hbo hdeq_rej hpub_rej hinv
  by_cases hover : (wireWhisper :: body).length > stdinCapBytes
  · simp only [hover, ↓reduceIte] at hodeq; exact Or.inl (hrej (by omega) hodeq)
  · simp only [hover, ↓reduceIte] at hodeq; unfold pqRecvWhisperModelFor at hodeq
    cases hsess : st.session with
    | none => rw [hsess] at hodeq; exact Or.inl (hrej (by omega) hodeq)
    | some xg =>
      rcases xg with ⟨x, g_s⟩; rw [hsess] at hodeq; dsimp only at hodeq
      cases hTryFrom : SignalMessage.tryFrom protoSignalCodec body with
      | error _ => rw [hTryFrom] at hodeq; exact Or.inl (hrej (by omega) hodeq)
      | ok parsed =>
        rw [hTryFrom] at hodeq; dsimp only at hodeq; unfold pqxdhSessionDecryptModelFor at hodeq
        cases hdec : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
            ((pqxdhSessionParamsFor realPEParams ks.aliceAddr ks.bobAddr).expectedAddrs g_s.party) parsed .whisper rc g_s.session with
        | mk res s' =>
          rw [hdec] at hodeq; cases res with
          | error e => cases e with | panic => exact False.elim hodeq | _ => exact Or.inl (hrej (by omega) hodeq)
          | ok pt =>
            dsimp only at hodeq
            cases hrem : s'.remoteIdentity with
            | none => rw [hrem] at hodeq; exact Or.inl (hrej (by omega) hodeq)
            | some k =>
              rw [hrem] at hodeq; dsimp only at hodeq
              by_cases htrust : st.trusts k = true
              · right; simp only [htrust, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hodeq
                let g' : GhostState HwBytes := { g_s with session := s' }
                let st' : PqParty := { st with session := some (x, g') }
                have hst'_eq : ({ st with peerId := some k, session := some (x, g') } : PqParty) = st' := by
                  have hpe : st.peerId = some k := by rw [identityKey_eq_of_trusts_peerId hP.peerId_eq htrust, hP.peerId_eq]
                  cases st; dsimp only [st'] at hpe ⊢; rw [hpe]
                rw [hst'_eq] at hodeq
                obtain ⟨hcode0, hout_pt, hdeq_scrub, hpub_scrub⟩ := scrubDir_after_promote_accept realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hsess hklr hin hbundle hrc_eq hodeq
                subst hcode0; subst hout_pt
                have hdeq_pair : DirReadEquiv (scrubDir files) (filesOf (encodeDirForAddrs realPEParams (addrOfPair ks.alice ks.aliceAddr ks.bobAddr c.party) (peerOfPair ks.alice ks.aliceAddr ks.bobAddr c.party) st')) := by
                  simpa only [st', hmy_eq, hpr_eq] using hdeq_scrub
                have hreach_recv := Symbolic.Proofs.DyWP.StepWP.reachablePqxdhSessionFor_of_recv hwf_st hsess hTryFrom hdec
                have hP' : PartyInvFor interp realPEParams ks accepted c.party st' (scrubDir files) :=
                  hst'_eq ▸ Symbolic.Proofs.DyWP.FsBootEnv.partyInvFor_update_session (g' := g') hP htrust
                    hreach_recv (hst'_eq.symm ▸ hdeq_pair) hpub_scrub
                have hnot_nm : ¬ PreKeyNoMatchKg ks t c := not_preKeyNoMatchKg_of_whisper hstdin
                have hbo_after : (t.after ks c 0 out files).bobOff = t.bobOff := after_bobOff_of_not_preKeyNoMatchKg hnot_nm 0 out files
                have hdirInv' : PqDirInvFor interp realPEParams ks (t.after ks c 0 out files) accepted :=
                  Symbolic.Proofs.DyWP.StepWP.pqDirInvFor_update_party hwf hinv.dirInv hbo hparty hbo_after hP' (fun _ => rfl)
                have hwf_st' := wfPqFor_of_whisper_decrypt hwf.2.1 hwf_st hsess hTryFrom hdec
                let rec₀ : HwBytes := encodeRecordUnderExtras (fun _ => x) g_s
                let rec₁ : HwBytes := encodeRecordUnderExtras (fun _ => x) g'
                have hrec₀_raw : t.records ks c.party = some rec₀ := by rw [records_of_partyInvFor hwf hP, hsess]; rfl
                have hrec₁_raw : (t.after ks c 0 out files).records ks c.party = some rec₁ := by
                  rw [records_of_partyInvFor hwf (by simpa [CliTurnKg.after] using hP')]; rfl
                have hrec_other : ∀ q, q ≠ c.party → (t.after ks c 0 out files).records ks q = t.records ks q := fun q hq => by simp [CliTurnKg.records, CliTurnKg.after, hq]
                have hHon : PqFromHonestKg t.sent body := by
                  rcases hvc_case with ⟨_, _, hwh, hhon⟩ | ⟨hcb, hnw | hnone, _⟩
                  · rw [hstdin] at hwh; cases (List.cons.inj hwh).2; exact hhon
                  · exact absurd (by simp [hstdin]) hnw
                  · rw [← hcb, hrec₀_raw] at hnone; cases hnone
                have hlen₀_31 : rec₀.length < 2 ^ 31 := (reachPqInvPure_of_wfPqFor hwf_st hsess).2.2
                have hlen₁_31 : rec₁.length < 2 ^ 31 := (reachPqInvPure_of_wfPqFor hwf_st' rfl).2.2
                have hrec₀_rb : rec₀ = recordBytes (sessionToRecordRecPending (pqSession x g_s)) := by
                  have henc := encodeRecordX_eq_encodeRecord_pqSession x g_s
                  rw [show rec₀ = encodeRecordUnderExtras (fun _ => x) g_s from rfl, henc, recordBytes_sessionToRecordRecPending_of_encodeRecord_lt _ (by rw [← henc]; dsimp only [rec₀] at hlen₀_31; omega)]
                have hppk_false : s'.pendingPreKey = false := tryDecryptFromRecord_pendingPreKey_false _ _ _ _ _ _ _ _ _ hdec
                let s_new : Session HwBytes := { pqSession x g_s with state := s', pendingPreKey := none, pendingKyberPreKey := none }
                have hs_new_eq : pqSession x g' = s_new := by simp [pqSession, s_new, g', hppk_false]
                have hrec₁_rb : rec₁ = recordBytes (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec s_new) := by
                  have henc := encodeRecordX_eq_encodeRecord_pqSession x g'
                  rw [show rec₁ = encodeRecordUnderExtras (fun _ => x) g' from rfl, henc,
                    ← recordBytes_sessionToRecordRecPending_of_encodeRecord_lt (pqSession x g') (by rw [← henc]; dsimp only [rec₁] at hlen₁_31; omega),
                    hs_new_eq, sessionToRecordRecPending_eq_sessionToRecordRec s_new rfl rfl]
                have hrec_old : t.records ks c.party = some (recordBytes (sessionToRecordRecPending (pqSession x g_s))) := by rwa [← hrec₀_rb]
                have hrec_new : (t.after ks c 0 out files).records ks c.party = some (recordBytes (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec s_new)) := by rwa [← hrec₁_rb]
                obtain ⟨hscope', hin', hcan'⟩ := recordCanon_triple_of_wfPqFor_w hwf_st' rfl
                have hooo₀ : SpqrOooBounded g_s.session.pqRatchetState := by
                  have h0 := hinv.oooAll c.party rec₀ hrec₀_raw; rw [hrec₀_rb, Symbolic.Swarm.CREF.CliPure.RpkCli.pqStateOf_recordBytes] at h0
                  simpa only [sessionToRecordRecPending, Swarm.Phase0WholeFunctionBridge.sessionToSessionRec, pqSession] using h0
                have hooo₁ : SpqrOooBounded s'.pqRatchetState :=
                  spqrOooBounded_of_tryDecrypt_realPEParams hmatch hdec hooo₀ ((recordCanon_triple_of_wfPqFor_w hwf_st hsess).1 _ rfl)
                refine ⟨st, x, g_s, s', parsed,
                  { code_zero := rfl, hcoins := hcoins, hbo := hbo, hnot_nm := hnot_nm, hHon := hHon, hTryFrom := hTryFrom, hdec := hdec
                    hP_bob := fun hcb => hcb ▸ hP
                    hdeq_bob := fun hcb => by have hst_pid : ({ st with peerId := st.peerId, session := some (x, g') } : PqParty) = st' := by cases st; rfl
                                              rw [hst_pid, ← hcb]; exact hdeq_pair
                    hrec_old := hrec_old, hrec_new := hrec_new, hrec_other := hrec_other
                    hsteady_new := fun hlt32 => by rw [← hrec₁_rb] at hlt32 ⊢; exact ⟨s_new, hs_new_eq ▸ hcan', hs_new_eq ▸ hin', hs_new_eq ▸ hscope', by simp [s_new, hrem], by omega, rfl, hlt32, hooo₁⟩
                    dirInv' := hdirInv'
                    oooAll' := fun q rec hq => by
                      by_cases hqc : q = c.party
                      · subst hqc; rw [hrec_new] at hq; cases Option.some.inj hq; rw [Symbolic.Swarm.CREF.CliPure.RpkCli.pqStateOf_recordBytes]
                        simpa only [Swarm.Phase0WholeFunctionBridge.sessionToRecordRec, Swarm.Phase0WholeFunctionBridge.sessionToSessionRec, s_new] using hooo₁
                      · exact hinv.oooAll q rec (by rwa [hrec_other q hqc] at hq)
                    bobKyberNone' := fun rr hrr => by
                      by_cases hcb : c.party = ks.bob
                      · rw [← hcb, hrec₁_raw] at hrr; exact (recordRec_props_of_encodeRecord_pendingFalse hppk_false (by omega : rec₁.length < 2 ^ 63) (Option.some.inj hrr).symm).2.1
                      · exact hinv.bobKyberNone rr (by rwa [hrec_other ks.bob (Ne.symm hcb)] at hrr)
                    bobActiveBk' := by
                      rw [activeBobBaseKeyKg_snoc_whisper hcmd hstdin]
                      by_cases hcb : c.party = ks.bob
                      · exact ⟨fun hnone => (by rw [← hcb, hrec₁_raw] at hnone; cases hnone), fun rr hrr => by
                          rw [← hcb, hrec₁_raw] at hrr
                          rw [hinv.bobActiveBk.2 (sessionToRecordRecPending (pqSession x g_s)) (hcb ▸ hrec_old),
                            (recordRec_props_of_encodeRecord_pendingFalse hppk_false (by omega : rec₁.length < 2 ^ 63) (Option.some.inj hrr).symm).1]; rfl⟩
                      · rw [hrec_other ks.bob (Ne.symm hcb)]; exact hinv.bobActiveBk
                    sendsFit' := sendsFitKg_snoc_run_nonSend (fun _ h => by simp [runEventOfKg, hcmd] at h) hinv.sendsFit
                    sentMatch' := by rw [sentBodiesKg_append, ← hinv.sentMatch]; simp [CliTurnKg.after, sentBodiesKg, runEventOfKg, hcmd] }⟩
              · simp only [Bool.eq_false_iff.mpr htrust, Bool.not_false, ↓reduceIte] at hodeq; exact Or.inl (hrej (by omega) hodeq)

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
  · have hcode0 := b.code_zero; subst hcode0
    have hwrap : Symbolic.Proofs.Keygen.SlotRecvW.SignalMsgWrapSpecKg interp ks evs
        (runEventOfKg c (some (0, out))) body false :=
      Or.inl ⟨rfl, by simp [runEventOfKg, runInputKg, hcmd, hstdin]⟩
    rcases Symbolic.Proofs.Keygen.SlotRecvW.try_extend_signalMsg_witness_kg
        hmatch hext.1 hinv hcmd rfl b.hcoins hwrap b.hHon b.hrec_old b.hTryFrom b.hdec with
      hwit | hcol
    · exact Or.inl
        { dirInv := b.dirInv', oooAll := b.oooAll', bobKyberNone := b.bobKyberNone'
          bobActiveBk := b.bobActiveBk', sendsFit := b.sendsFit', sentMatch := b.sentMatch', witness := hwit
          clean := fun g ss vis hE hnrc =>
            Symbolic.Proofs.Keygen.SlotRecvW.stepInvAtKg_of_signalMsg_decrypt_kg
              hmatch hext.1 hwf hinv hcmd b.hcoins b.hbo b.hnot_nm b.hP_bob b.hdeq_bob
              hwrap b.hrec_old b.hrec_new b.hrec_other b.hsteady_new rfl b.hTryFrom b.hdec hE hnrc }
    · exact Or.inr hcol

end Symbolic.Proofs.Keygen.SlotRecvWTop
