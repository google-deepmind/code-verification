/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.AddressParamDefs -- proof-setup: allow-public-import
public import Symbolic.Specifications.Refinement.ElfBinding
public import Symbolic.Proofs.Keygen.PqPartyInvN -- proof-setup: allow-public-import
public import Symbolic.Proofs.Keygen.SlotEnv -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.Composed.Cli.Model -- proof-setup: allow-public-import
import LibsignalBinary.Specifications.SignalSession.CliProcess
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.Monad
import DY.Actions.Network
import DY.Actions.PersistentGlobalState
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import Symbolic.Proofs.Keygen.RecvPrekeyN
import Symbolic.Proofs.DyWP.FsBootEnv
import Symbolic.Proofs.DyWP.GhostFrame
import Symbolic.Proofs.DyWP.TraceWP
import Symbolic.Proofs.DyWP.StepWP
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewTieBundle
import Symbolic.Proofs.Keygen.SemFix
import Symbolic.Proofs.Refinement.Composed.Cli.ParD3PureGates
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.COMPOSED.CompSchedule
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyStart
import Symbolic.Proofs.Swarm.CREF.Cli.DirBridgeAux
import Symbolic.Proofs.Swarm.CREF.Cli.DirInvBridge
import Symbolic.Proofs.Swarm.CREF.Cli.HooksBridge
import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridge
import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridgeAux
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptRecRelPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.CHistStepPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.OooRpkPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepRatchetDHaPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvFreshLinkSincePure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SessionPrimsPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SkippedFreshPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SkippedKeyNoNewPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SkippedKeyRunInvPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SlotsZ6FramePure
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewContract
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewDecrypt
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewInv
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewModel
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewParams
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewTie
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewTieCrypto
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewWire
import Symbolic.Proofs.Swarm.CREF.Grow.PqInit
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptBinPure
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptBobHistPure
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptRecCanonPure
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptRecRelInvPure
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptRecRelT1Pure
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptRecRelT1PureA
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptRecSizePure
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptRelPureA
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptTie
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptTieNormPure
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.BobStartRun
import Symbolic.Proofs.Swarm.CREF.RoleSnapshots
import Symbolic.Proofs.Swarm.CREF.Stage1Kyber
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import Symbolic.Proofs.Swarm.CREF.TR.RecordBytesInj
import Symbolic.Proofs.Swarm.CREF.TR.RecvDec
import Symbolic.Proofs.Swarm.CREF.Xpl.StepsMix
import Symbolic.Proofs.Swarm.TRREF.GrowthRecord.DRBound
import Symbolic.Proofs.Swarm.TRREF.GrowthRecvPure.BranchesBPure
import Symbolic.Proofs.Swarm.UA.PendingPreKey
import LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap

/-!
# Shared Direct-`ExplainsKeygen` Bob Non-Whisper Pre-Key `recv` Slot (`SlotRecvNo`)

Proves the Slot 5 non-whisper Bob pre-key `recv` preservation wrapper
(`recv_prekey_no_step_explained`) over `SlotEnv` + `RecvPrekeyN` for arbitrary
`0 ≤ nA, nB ≤ 100` and arbitrary `ValidAddressPair ks.aliceAddr ks.bobAddr`:

1. Address-parametric `DirReadEquiv` / `FsReadEquiv` / `OutcomeDirReadEquiv` / `scrubDir`
   bridges between `encodeDirFor`, `encodeDirForAddrs`, `pqRecvInputsFor`, and `InputsForKg`,
   plus `PreKeyNoMatchKg` extraction from `¬ PqFieldsMatch`.
2. Post-accept record invariants (`COoo`, `BobRecordKyberNoneKg`, `SteadyRecordCanonKg`,
   archived no-match `RecordRec` coupling) via `syntheticSetupKg`.
3. Trace-level `BobStartOk` preservation of all `StepInvAtKg` components (`RoleSnapshotsKg`,
   `TRNsBoundKg`, `BobRecordBaseKeyInSessionKg`, `CHistKg`, `TrRecordStateInvKg`, `PreKeyTrackKg`).
4. Full Slot-5 assembly (`recv_prekey_no_step_explained`) covering `recvOther`,
   `recvOverStdinCap`, `recvPrekeyReject`, `recvPrekeyUntyped`, `recvPrekeyParsed`, and
   `recvPrekeyParsedNoMatch`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Keygen.SlotRecvNo

open scoped DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open Arm64.Process (ProcessInputs initFsState)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (GhostState IdentityKey SessionState SignalMessage)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.E2E (
  PEParams PreKeyMessageFields RecordExtras UnreachedPqxdhPrimitives djbKey
  encodeRecordUnderExtras pqxdhSpqrSession wirePrekey wireWhisper
)
open CryptoVerification.E2E.Record (lenField)
open CryptoVerification.SignalSession (
  Address DirReadEquiv FsReadEquiv Inputs InputsFsValid Outcome OutcomeDirReadEquiv PqKyberKey
  PqParty PqSessionMatches addressFile baseKeysBytes baseKeysFile bundleDir cliProcessInputs
  coinsFile filesOf identityFile identityKeyPairFile isBaseKeysPath isPublicPath kyberRecordBytes
  lastResortKyberPreKeyFile observe oneTimeKyberPreKeyFile oneTimePreKeyFile partyDirs realPEParams
  registrationIdFile sessionFile signedPreKeyFile stdioPaths stdinCapBytes
)
open DY (ExecTrace Participant Trace Traceful)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed (reachability)
open DY.Libsignal.Composed.Refinement (
  Ghost OpaqueSymbolSemantics PreKeyFields Step ecKey gamma parsePreKey parsePreKeyWire
  randTerm sessionBaseKeys
)
open DY.Libsignal.Composed.Refinement.Cli (
  DirectorySnapshot PqFieldsMatch ValidCliAddress addrOfPair noMatchRecordBytes peerOfPair
  preKeyOfBody? sessionPathOfPair
)
open DY.Libsignal.Composed.Refinement.Cli.ParD3 (
  pqFieldsMatch_iff_pqSessionMatches preKeyOfBody?_some_inv
)
open DY.Libsignal.Composed.Refinement.Keygen (
  CliCallKg CliEventKg CliTurnKg ExplainsKeygen FilesVisibleKg InputsForKg KeygenBoot
  KeygenSetup KeygenSetupWF PreKeyNoMatchKg ValidCallKeygen realOpaqueSem runEventOfKg
  samePath scrubDir
)
open DY.Libsignal.PQXDH.Refinement (wirePrekeyTag)
open DY.Libsignal.Rust (EligibleForSessionPromotion RecordRec recordBytes)
open DY.Libsignal.TripleRatchet (TREvent TRState isCurrentSnapshot)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  NoMatchSessionFilePureFor OutcomeMatchesModelExceptPathFor PqxdhPartyInSpecDomainFor
  ValidAddressPair addrOfParty encodeDirFor pqInputsFor pqRecvInputsFor pqRecvPrekeyModelFor
  pqxdhExpectedOutcomeFor
)
open Symbolic.Proofs.Keygen.PqPartyInvN (
  dirReadEquiv_refl dirReadEquiv_symm dirReadEquiv_trans encodeDirForAddrs
  encodeDirForAddrs_norm_nodup isPublicPath_false_of_head_ne normalizePath_identityFile_of_valid
  normalizePath_sessionFile_of_valid not_isBaseKeysPath_of_head_ne validCliAddress_of_peerOfPair
)
open Symbolic.Swarm.CREF.Cli (
  RegularFileList baseKeysFile_norm_ne_lr cliTextBytes_eq_signalTextBytes
  encodeRecordX_eq_encodeRecord_pqSession filesOf_append_of_regular
  filesOf_eq_none_of_forall_ne filesOf_eq_optFold filesOf_eq_some_of_mem_nodup
  head_norm_dir_nat_suf mem_of_filesOf_eq_some normalizePath_dir_nat_suf pqSession
  recordBytes_sessionToRecordRecPending_of_encodeRecord_lt regularFile_root regularFile_two
  sessionToRecordRecPending topFileDirs
)
open Symbolic.Swarm.CREF.TR (normPending normPendingS recordBytes_injective)

open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession.Mut (exec)
open CryptoGames.MLKEM (kyber1024KeyPair toByteVec)
open CryptoVerification.E2E (keyPairOf ofU8 preKeyStoreEventsBytes)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession (markKyberUsed preKeysNamedBy realCrypto removeOpk)
open DY.Libsignal.Composed.Refinement (VisEntry exposures kyberDecapsBytes kyberKey pubBytes
  receivedPlaintext rngEntry secretBytes)
open DY.Libsignal.Composed.Refinement.Keygen (BundlePreKeyIdsKg ExternContractsHoldKeygen
  RealPrimsMatchKg activeBobBaseKeyKg allKeygenKemSeeds availableStatesKeygen bobDoneLrBaseKeysKg
  bobDonePqPksKg bobOpkTerm? bobPqskTerm? keygenIkSec keygenKyberSeed? keygenLrKyberSeed keygenOpkSec
  keygenOtKyberSeed keygenSpkSec runTraceN setupTraceN)
open DY.Libsignal.HwEvents (StateAndMessage)
open DY.Libsignal.PQXDH (BobKeyHandles PQXDHEvent PreKeyMsgHandles errToOption getKey opkUsedB pqxdhIkm)
open DY.Libsignal.PQXDH.Refinement (kyberDecapsSymbol kyberEncapsSymbol)
open DY.Libsignal.Refinement (sha256CompressFunction x25519PublicKeySymbol)
open DY.Libsignal.TripleRatchet (SessionInfo chainKeyAt findRecvChain setRecvChain)
open DY.Libsignal.TripleRatchet.Refinement (clamp)
open DY.PersistentLocalState (getLocalState)
open DY.PersistentLocalState.LocalState (participant)
open DY.ProtocolEvent (logEvent logEvent_eq_1)
open DY.ReachabilityConfig (make)
open DY.TraceEntryHas (proj)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (pqxdhSessionParamsFor)
open Swarm.Phase0WholeFunctionBridge (sessionToRecordRec sessionToSessionRec)
open Symbolic.Proofs.Keygen.PqPartyInvN (coinsOfParty_bob expectedKyberKey)
open Symbolic.Proofs.Keygen.SlotEnv (PartyInvFor PqBobInvFor RecordEntryInvKg RoleSnapshotsKg
  SteadyRecordCanonKg StepInvAtKg StepInvKg dir_sessionPathOfPair_of_partyInvFor gamma_randTerm_pos
  ghost_sigma_of_setup_rnd runSteps_append)
open Symbolic.Swarm.COMPOSED.CompTermAlgebra (kemPk_inj)
open Symbolic.Swarm.COMPOSED.CompTrace (Preserves TREvE TRStEntry at?_append_cases getLocalState_tr_fst
  proj_inj_eq run_bind_snd)
open Symbolic.Swarm.COMPOSED.CompTrace.Preserves (failure guardP)
open Symbolic.Swarm.CREF (BobStartOk SpqrOooBounded bobInitSt bobOut bobRatchetedChain bobRatchetedSt
  bobStartPreSkipTr bobStartTr pqStateOf rpkBH_trStateStoredAt_bobStartTr rpkR_finalSt
  rpkT_getMessageSentAt_of_at?)
open Symbolic.Swarm.CREF.Cli (interpOfParams)
open Symbolic.Swarm.CREF.Cli.Slots (rpkNew_preKeyFieldsOf)
open Symbolic.Swarm.CREF.CliPure (AcceptSt0ModelInvs bobNewSession pureSpqrEmptyAsNone rpkSpkPub)
open Symbolic.Swarm.CREF.CliPure.AcceptD (AcceptTieD)
open Symbolic.Swarm.CREF.CliPure.RpkCli (pqStateOf_recordBytes)
open Symbolic.Swarm.CREF.CliPure.RpkDHa (rpkSessionNorm)
open Symbolic.Swarm.CREF.Stage1Kyber (errToOption_kemDecap_eq_some_iff)
open Symbolic.Swarm.CREF.TR (StateRel at?_append_of_lt dhAgreeBytes ekBytes gamma_agree
  gamma_serializedIk length_hmacWith serializedKey sessionOf)
open Symbolic.Swarm.CREF.TR.RecvDec (logSkippedKeysTr)
open Symbolic.Swarm.SHARED.HookAuth (hmacFnOf mlkemOf)
open Symbolic.Swarm.SHARED.SpqrBytes (spqrInitOf)

/-! ## 1. Address-Parametric `DirReadEquiv`, `FsReadEquiv`, `OutcomeDirReadEquiv`, and `scrubDir` Bridges -/

private theorem scrubDir_after_recv_reject_rn (W : PEParams) (aA aB : Address)
    {st : PqParty} {d files : DirectorySnapshot} {c : CliCallKg} {i : Inputs}
    {stdin : HwBytes} {rc : BitVec 256} {c₁ code : Nat} {out : HwBytes}
    {k : PqKyberKey} {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other)) (hklr : st.kyberLastResort = [(1#32, k, seen)])
    (hdeq_d : DirReadEquiv d (filesOf (encodeDirForAddrs W (addrOfParty aA aB st.party)
        (addrOfParty aA aB st.party.other) st)))
    (hin : InputsForKg c d i) (hbundle : c.bundle = []) (_hcoins : keyToBytes32 rc = c.coins)
    (hodeq : OutcomeDirReadEquiv (filesOf (pqRecvInputsFor W aA aB st stdin rc).files) (filesOf i.files)
      (.exited c₁ [] (filesOf (pqRecvInputsFor W aA aB st stdin rc).files))
      (.exited code out files)) :
    code = c₁ ∧ out = [] ∧
    DirReadEquiv (scrubDir files) d ∧
    ∀ path, isPublicPath path = true → scrubDir files path = d path := by
  have h := Symbolic.Proofs.DyWP.FsBootEnv.scrubDir_after_reject W aA aB
    (st := st) (cmd := .recv (addrOfParty aA aB st.party.other)) (refExtra := [])
    (coins := keyToBytes32 rc) (stdin := stdin) (c₁ := c₁) (code := code) (out := out)
    hpeer hklr hdeq_d hin (fun _ hf => by cases hf) (fun _ hf => by cases hf)
    (by rw [hbundle]; exact fun _ hf => by cases hf) (by rw [hbundle]; exact fun _ hf => by cases hf)
    hodeq
  exact ⟨h.1, hodeq.2.1.symm, h.2.1, h.2.2⟩

private theorem scrubDir_after_recv_accept_rn (W : PEParams) (aA aB : Address)
    {st st' : PqParty} {d files : DirectorySnapshot} {c : CliCallKg} {i : Inputs}
    {stdin out₁ out : HwBytes} {rc : BitVec 256} {code : Nat}
    {k : PqKyberKey} {seen' : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other)) (hparty : st'.party = st.party)
    (hklr' : st'.kyberLastResort = [(1#32, k, seen')]) (hpaths : ∀ f ∈ encodeDirFor W aA aB st,
      ∃ g ∈ encodeDirFor W aA aB st', Arm64.normalizePath f.1 = Arm64.normalizePath g.1)
    (hin : InputsForKg c d i) (hbundle : c.bundle = []) (_hcoins : keyToBytes32 rc = c.coins)
    (hodeq : OutcomeDirReadEquiv (filesOf (pqRecvInputsFor W aA aB st stdin rc).files) (filesOf i.files)
      (.exited 0 out₁ (filesOf ((pqRecvInputsFor W aA aB st stdin rc).files ++ encodeDirFor W aA aB st')))
      (.exited code out files)) :
    code = 0 ∧ out = out₁ ∧
    DirReadEquiv (scrubDir files) (filesOf (encodeDirForAddrs W (addrOfParty aA aB st'.party)
        (addrOfParty aA aB st'.party.other) st')) ∧
    ∀ path, isPublicPath path = true → scrubDir files path = d path :=
  Symbolic.Proofs.DyWP.FsBootEnv.scrubDir_after_ok W aA aB
    (st := st) (st' := st') (cmd := .recv (addrOfParty aA aB st.party.other)) (refExtra := [])
    (coins := keyToBytes32 rc) (stdin := stdin) (expOut := out₁) (code := code) (out := out)
    hpeer hparty hklr' hpaths hin (fun _ hf => by cases hf) (fun _ hf => by cases hf)
    (by rw [hbundle]; exact fun _ hf => by cases hf) (by rw [hbundle]; exact fun _ hf => by cases hf)
    hodeq

private theorem scrubDir_after_recv_accept_nomatch_rn (W : PEParams) (aA aB : Address)
    {X : UnreachedPqxdhPrimitives} {st st' : PqParty} {x x' : RecordExtras}
    {g_s g' : GhostState HwBytes} {m : PreKeyMessageFields} {d files : DirectorySnapshot} {c : CliCallKg} {i : Inputs}
    {body out₁ out : HwBytes} {rc : BitVec 256} {code : Nat} {o₁ : Outcome}
    {k : PqKyberKey} {seen' : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other)) (hparty : st'.party = st.party)
    (hsess' : st'.session = some (x', g')) (hklr' : st'.kyberLastResort = [(1#32, k, seen')])
    (_hnd' : (st'.signed.map Prod.fst).Nodup ∧ (st'.oneTime.map Prod.fst).Nodup ∧
      (st'.kyberOneTime.map Prod.fst).Nodup ∧ (st'.kyberLastResort.map Prod.fst).Nodup)
    (hpaths : ∀ f ∈ encodeDirFor W aA aB st,
      ∃ g ∈ encodeDirFor W aA aB st', Arm64.normalizePath f.1 = Arm64.normalizePath g.1)
    (hmodel : pqRecvPrekeyModelFor X W aA aB { st with session := none } m rc = some (some (st', out₁)))
    (hagree : OutcomeMatchesModelExceptPathFor W aA aB
      (pqRecvInputsFor W aA aB st (wirePrekey :: body) rc) (sessionFile (addrOfParty aA aB st.party.other))
      (pqRecvPrekeyModelFor X W aA aB { st with session := none } m rc) o₁)
    (hnm_file : NoMatchSessionFilePureFor X W aA aB st x g_s m rc o₁)
    (hin : InputsForKg c d i) (hbundle : c.bundle = []) (_hcoins : keyToBytes32 rc = c.coins)
    (hodeq : OutcomeDirReadEquiv
      (filesOf (pqRecvInputsFor W aA aB st (wirePrekey :: body) rc).files) (filesOf i.files)
      o₁ (.exited code out files)) :
    let sessPath := sessionFile (addrOfParty aA aB st.party.other)
    code = 0 ∧ out = out₁ ∧
    scrubDir files sessPath = some (noMatchRecordBytes x g_s x' g') ∧
    ∃ d₀ : DirectorySnapshot, (∀ q, samePath q sessPath = false → scrubDir files q = d₀ q) ∧ DirReadEquiv d₀
        (filesOf (encodeDirForAddrs W (addrOfParty aA aB st'.party) (addrOfParty aA aB st'.party.other) st')) ∧
      ∀ path, isPublicPath path = true → d₀ path = d path := by
  intro sessPath
  have hagree' : Outcome.AgreeExcept sessPath o₁
      (.exited 0 out₁ (filesOf ((pqRecvInputsFor W aA aB st (wirePrekey :: body) rc).files ++
        encodeDirFor W aA aB st'))) := by
    unfold OutcomeMatchesModelExceptPathFor at hagree
    rw [hmodel] at hagree
    simpa [pqxdhExpectedOutcomeFor, Option.map, observe, sessPath] using hagree
  obtain ⟨hcode, hout, d₀, hsame, hdeq, hpub⟩ :=
    Symbolic.Proofs.DyWP.FsBootEnv.scrubDir_after_nomatch_ok W aA aB
      hpeer hparty hklr' hpaths hin hbundle hagree' hodeq
  have hscrub_sess : scrubDir files sessPath = some (noMatchRecordBytes x g_s x' g') := by
    cases ho₁ : o₁ with
    | aborted => rw [ho₁] at hagree'; cases hagree'
    | exited c₁ o₁_out fs₁ =>
      rw [ho₁] at hodeq
      have hsh : (Arm64.normalizePath sessPath).head? = some "sessions" := by
        change (Arm64.normalizePath (sessionFile (addrOfParty aA aB st.party.other))).head? = _
        rw [normalizePath_sessionFile_of_valid hpeer]; rfl
      have hsc : samePath sessPath coinsFile = false := by
        unfold samePath; rw [show Arm64.normalizePath coinsFile = ["coins"] by decide]
        cases h : Arm64.normalizePath sessPath with
        | nil => rw [h] at hsh; cases hsh
        | cons x _ => rw [h] at hsh; injection hsh with hx; subst hx; rfl
      have hsb : ((Arm64.normalizePath sessPath).head? == some bundleDir) = false := by
        rw [hsh]; rfl
      unfold scrubDir; simp only [hsc, hsb, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      rw [← hodeq.2.2.1.1 sessPath (isPublicPath_false_of_head_ne hsh (by decide))
            (not_isBaseKeysPath_of_head_ne hsh (by decide)),
          hnm_file st' out₁ x' g' hmodel hsess' c₁ o₁_out fs₁ ho₁]; rfl
  exact ⟨hcode, hout, hscrub_sess, d₀, hsame, hdeq, hpub⟩

private abbrev not_preKeyNoMatchKg_of_records_none :=
  @Symbolic.Proofs.DyWP.FsBootEnv.not_preKeyNoMatchKg_of_records_none

private abbrev toByteVec_toList_of_len_rn := @Symbolic.Proofs.Keygen.RecvPrekeyN.toByteVec_toList_of_len
private noncomputable abbrev syntheticSetupKg_rn := @Symbolic.Proofs.Keygen.RecvPrekeyN.syntheticSetupKg
private abbrev syntheticSetupKg_rn_secretBytes := @Symbolic.Proofs.Keygen.RecvPrekeyN.syntheticSetupKg_secretBytes
private abbrev syntheticSetupKg_rn_kyberDecapsBytes := @Symbolic.Proofs.Keygen.RecvPrekeyN.syntheticSetupKg_kyberDecapsBytes
private abbrev keygenIkSec_length_rn := @Symbolic.Proofs.Keygen.RecvPrekeyN.keygenIkSec_length
private abbrev keygenSpkSec_length_rn := @Symbolic.Proofs.Keygen.RecvPrekeyN.keygenSpkSec_length

/-- Local copy of `SlotEnv.SteadyRecordCanonKg` (`PureTRRecordCanon` without `ProtocolSetup` arg). -/
private def SteadyRecordCanon_rn (bs : HwBytes) : Prop :=
  ∃ sess : CryptoGames.LibsignalSessionApi.Session (List (BitVec 8)),
    Symbolic.Swarm.CREF.TR.Pure.slots_RecordCanonical_Q Symbolic.Swarm.CREF.TR.Pure.slots_NonEmptyV1Q bs sess ∧
    Symbolic.Swarm.CREF.TR.Pure.slots_RecordInScopeP ⟨some sess⟩ ∧
    Symbolic.Swarm.CREF.TR.Pure.slots_RecordScopeP Symbolic.Swarm.CREF.TR.Pure.slots_NonEmptyV1Q ⟨some sess⟩ ∧
    sess.state.remoteIdentity.isSome ∧ bs.length < 2 ^ 62 ∧ sess.pendingPreKey = none ∧
    bs.length < 2 ^ 32 - 2 ^ 20 ∧ SpqrOooBounded sess.state.pqRatchetState

private theorem bob_accept_record_bundle_for_rn {interp : ExternInterpretation} {X : UnreachedPqxdhPrimitives}
    (hcontracts : ExternContractsHoldKeygen interp) (hmatch : RealPrimsMatchKg interp)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {stB : PqParty} {m : PreKeyMessageFields} {k : CryptoVerification.E2E.ResponderPreKeySecrets}
    {x' : RecordExtras} {g' : GhostState HwBytes} {coins pt kseed : HwBytes} {opkSec? : Option HwBytes}
    (hwfB : PqxdhPartyInSpecDomainFor realPEParams ks.aliceAddr ks.bobAddr stB) (hpartyB : stB.party = .B)
    (hme : stB.me = ⟨toByteVec 32 (keygenIkSec ks.coinsB), DY.Libsignal.Composed.Refinement.Keygen.keygenRegId ks.coinsB⟩)
    (hid_pub : m.idPub.toList = pubBytes interp (keygenIkSec ks.coinsA))
    (hspk_priv : k.spkPriv = toByteVec 32 (keygenSpkSec ks.coinsB))
    (hk_kpkSec : k.kpkSec = toByteVec 3168 (kyber1024KeyPair kseed).2)
    (hopk : (m.opkId = none ∧ k.opk = none ∧ opkSec? = none) ∨
      (∃ oidx, oidx < ks.nB ∧ m.opkId = some (BitVec.ofNat 32 (oidx + 1)) ∧
        k.opk = some (BitVec.ofNat 32 (oidx + 1), toByteVec 32 (keygenOpkSec ks.coinsB oidx)) ∧
        opkSec? = some (keygenOpkSec ks.coinsB oidx)))
    (hcoins : coins.length = 32)
    (hdec : LibsignalBinary.Proofs.Cli.AddressParamDefs.recvPrekeyStateFor X realPEParams ks.aliceAddr ks.bobAddr .B stB.me k m (bytesToKey32 coins) = some (some (x', g', pt))) :
    let interp' := interpOfParams interp realPEParams
    let r := syntheticSetupKg_rn ks kseed opkSec?
    let b_new := encodeRecordUnderExtras (fun _ => x') g'
    ∃ (inner : SignalMessage) (dk : SignalPqxdh.DRKey) (st' : SessionState HwBytes),
      let pf := rpkNew_preKeyFieldsOf m inner
      let smN : StateAndMessage := ⟨b_new, preKeyStoreEventsBytes m ++ pt⟩
      SignalMessage.tryFrom protoSignalCodec m.inner = .ok inner ∧
      m.spkId = k.spkId ∧ m.kpkId = k.kpkId ∧
      SignalPqxdh.Model.acceptKeys (CryptoVerification.E2E.modelPrims X realPEParams) (CryptoVerification.E2E.acceptInput realPEParams stB.me k m) = some dk ∧
      SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
        ((pqxdhSessionParamsFor realPEParams ks.aliceAddr ks.bobAddr).expectedAddrs .B)
        inner .preKey (bytesToKey32 coins)
        (CryptoGames.LibsignalSession.initializeRecipientSession (pqxdhSpqrSession realPEParams)
          ⟨(keyPairOf realPEParams.C stB.me.idPriv).publicKey⟩ ⟨⟨m.idPub⟩⟩
          (keyPairOf realPEParams.C k.spkPriv)
          (bytesToKey32 (ofU8 dk.rootKey))
          (bytesToKey32 (ofU8 dk.chainKey))
          (bytesToKey32 (ofU8 dk.pqrKey))) = (.ok pt, st') ∧
      x' = CryptoVerification.E2E.responderRecordExtras stB.me m ∧ g' = ⟨.B, st', 1, [1]⟩ ∧
      LibsignalBinary.Proofs.Cli.AddressParamDefs.ReachablePqxdhSessionFor realPEParams ks.aliceAddr ks.bobAddr stB.me x' g' ∧
      b_new.length < 2 ^ 31 ∧ Symbolic.Swarm.CREF.CliPure.RpkAcceptBin pf smN ∧
      AcceptTieD interp' r pf coins pt smN ∧
      SpqrOooBounded (pqStateOf b_new) ∧
      (∀ rr : RecordRec, b_new = recordBytes rr → rr.current.aliceBaseKey = djbKey m.baseKey ∧ rr.current.pendingKyberPreKey = none) ∧
      (b_new.length < 2 ^ 32 - 2 ^ 20 → SteadyRecordCanon_rn b_new) ∧
      pf.inner.senderRatchetKey.bytes.toList.length = 32 ∧
      DY.X25519.isLowOrderKey (pf.inner.senderRatchetKey.bytes.toList.map BitVec.toNat) = false := by
  intro interp' r b_new
  obtain ⟨inner, dk, st', htf, hspk_k, hkpk_k, hacc, hdec_rec, hx', hg', hrpq⟩ :=
    Symbolic.Swarm.CREF.Cli.Slots.recvPrekeyStateFor_some_some_inv hdec
  let pf := rpkNew_preKeyFieldsOf m inner
  let smN : StateAndMessage := ⟨b_new, preKeyStoreEventsBytes m ++ pt⟩
  have hExt' := Symbolic.Swarm.CREF.Cli.externContractsHoldCli_interpOfParams realPEParams hcontracts
  have hbase_take : pf.baseKey.take 33 = djbKey m.baseKey := Symbolic.Swarm.CREF.Cli.Slots.preKeyFieldsOf_baseKey_take_33 m inner
  obtain ⟨_, _, hsk2_len, hpqr_len, hpq_init, hinv0, hsc0, _, hdecW, hdec_empty⟩ :=
    Symbolic.Proofs.Keygen.RecvPrekeyN.rpkKg_acceptSt0_and_decrypt hcontracts hmatch hwf (q := pf) rfl rfl rfl hbase_take htf hid_pub
      (congrArg CryptoVerification.E2E.LocalIdentity.idPriv hme) hspk_priv hk_kpkSec hopk hacc hdec_rec
  let st0 := CryptoGames.LibsignalSession.initializeRecipientSession (pqxdhSpqrSession realPEParams)
    ⟨(keyPairOf realPEParams.C stB.me.idPriv).publicKey⟩ ⟨⟨m.idPub⟩⟩
    (keyPairOf realPEParams.C k.spkPriv) (bytesToKey32 (ofU8 dk.rootKey)) (bytesToKey32 (ofU8 dk.chainKey))
    (bytesToKey32 (ofU8 dk.pqrKey))
  obtain ⟨_, _, _, _, _, _, hpq_st0⟩ := Symbolic.Swarm.CREF.Cli.Slots.initializeRecipientSession_fields (pqxdhSpqrSession realPEParams)
    ⟨(keyPairOf realPEParams.C stB.me.idPriv).publicKey⟩ ⟨⟨m.idPub⟩⟩
    (keyPairOf realPEParams.C k.spkPriv) (bytesToKey32 (ofU8 dk.rootKey)) (bytesToKey32 (ofU8 dk.chainKey))
    (bytesToKey32 (ofU8 dk.pqrKey))
  obtain ⟨hppk, hcl', _⟩ := Symbolic.Swarm.CREF.Cli.Slots.bobSaltSeed_keys_of_st0Invs hExt' hsk2_len hinv0 hdecW
  obtain ⟨hooo_init, hlen_init⟩ := Symbolic.Swarm.CREF.Cli.Slots.spqrInitOf_b2a_ooo_and_len_le interp' hpqr_len
  dsimp only [interp'] at hlen_init
  have hst0_pq_len : st0.pqRatchetState.length ≤ 1208 := by
    change st0.pqRatchetState = _ at hpq_st0; rw [hpq_st0, hpq_init]; exact hlen_init
  dsimp only [st0] at hst0_pq_len
  have hpq_grow := (Symbolic.Swarm.CREF.CliPure.RpkCli.spqrOooBounded_tryDecryptWithStateW_pureSpqrOf _ _ interp' _ _ _ _ _ _ _
    hdecW (by change st0.pqRatchetState = _ at hpq_st0; rw [hpq_st0, hpq_init]; exact hooo_init)
    (by omega)).2
  have hppk_g' : g'.session.pendingPreKey = false := by rw [hg']; exact hppk
  have hrec_lt31 : b_new.length < 2 ^ 31 :=
    Symbolic.Swarm.CREF.Cli.Slots.encodeRecordX_lt_2_31_of_pqRatchetState_le_for hrpq hppk_g' (by rw [hg']; dsimp only; omega)
  obtain ⟨hscopeP, hbin, _, henc_eq, _⟩ := Symbolic.Swarm.CREF.Cli.Slots.rpkNew_record_facts_of_wfPqFor
    (Symbolic.Swarm.CREF.Cli.Slots.wfPqFor_minSessionParty hwfB hrpq (by rw [hg', hpartyB]) hrec_lt31) rfl hppk_g'
  have hpq_eq : pqSession x' g' = bobNewSession st' (pf.baseKey.take 33) m.regId r.regIdB := by
    have h1 := Symbolic.Swarm.CREF.Cli.pqSession_pendingPreKey_of_false x' g' hppk_g'
    have h2 := Symbolic.Swarm.CREF.Cli.pqSession_pendingKyberPreKey_of_false x' g' hppk_g'
    have h3 : (pqSession x' g').state = st' := by rw [hg']; rfl
    have h4 : (pqSession x' g').aliceBaseKey = pf.baseKey.take 33 := by rw [Symbolic.Swarm.CREF.Cli.pqSession_aliceBaseKey, hx', hbase_take]; rfl
    have h5 : (pqSession x' g').remoteRegistrationId = m.regId := by rw [hx']; rfl
    have h6 : (pqSession x' g').localRegistrationId = r.regIdB := by rw [hx', hme]; rfl
    unfold bobNewSession; cases hpq : pqSession x' g'
    rw [hpq] at h1 h2 h3 h4 h5 h6; dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; rfl
  rw [hpq_eq] at hscopeP hbin henc_eq
  have hdec_empty' : exec (Proofs.libsignal.SR.SessionState.tryDecryptWithStateW
      (Proofs.libsignal.Hooks2.cryptoOf' interp') (Proofs.libsignal.SR.interpW interp')
      (pureSpqrEmptyAsNone (sha256CompressFunction interp') (mlkemOf interp') (hmacFnOf interp'))
      ((pqxdhSessionParamsFor realPEParams ks.aliceAddr ks.bobAddr).expectedAddrs .B)
      pf.inner .preKey (Symbolic.Swarm.CREF.CliPure.RpkCli.pureCoinsOf coins)) st0 = (.ok pt, st') := by
    rw [Symbolic.Swarm.CREF.Cli.Slots.coinsOf_eq_bytesToKey32 hcoins]; exact hdec_empty
  have hTie : AcceptTieD interp' r pf coins pt smN := ⟨st0, st', _, ⟨rfl, m.regId, hscopeP, hbin, henc_eq⟩, hinv0, hsc0, hdec_empty'⟩
  have hooo_st' := Symbolic.Swarm.CREF.CliPure.AcceptD.spqrOoo_of_acceptDecrypt hExt'.1 hinv0 hdec_empty'
  have halice_len : (pf.baseKey.take 33).length = 33 := by rw [hbase_take]; simp [djbKey]
  obtain ⟨hrk_len, hrk_low⟩ := Symbolic.Swarm.CREF.CliPure.rpkBH_senderRatchetKey_len_notLow hExt'.1 hTie
  refine ⟨inner, dk, st', htf, hspk_k, hkpk_k, hacc, hdec_rec, hx', hg', hrpq, hrec_lt31,
    ⟨⟨st', m.regId, r.regIdB, hscopeP, hbin, hcl', henc_eq⟩, Symbolic.Swarm.CREF.Cli.Slots.eventsBytes_append_getElem?_zero m pt,
      by change ((preKeyStoreEventsBytes m ++ pt).drop 9).take 33 = pf.baseKey.take 33; rw [Symbolic.Swarm.CREF.Cli.Slots.eventsBytes_append_slice_9_33, hbase_take]⟩,
    hTie, by dsimp only [b_new]; rw [Symbolic.Swarm.CREF.CliPure.rpkT1_recordBytes_of_binSessionInv hbin henc_eq, pqStateOf_recordBytes]; exact hooo_st',
    fun rr hrr => by
      obtain ⟨rr₀, hrb₀, _, hcur₀, _, hkyb₀⟩ := Symbolic.Swarm.CREF.CliPure.recvPrekey_accept_record hscopeP hbin halice_len hcl' henc_eq
      have hcur := congrArg RecordRec.current (recordBytes_injective (hrr.symm.trans hrb₀))
      refine ⟨by have h1 : rr.current.aliceBaseKey = rr₀.current.aliceBaseKey := by simpa [normPending, normPendingS] using congrArg DY.Libsignal.Rust.SessionRec.aliceBaseKey hcur
                 rw [h1, hcur₀]; exact hbase_take,
              by have h1 := congrArg DY.Libsignal.Rust.SessionRec.pendingKyberPreKey hcur; simp only [normPending, normPendingS, hkyb₀] at h1
                 cases hk : rr.current.pendingKyberPreKey with | none => rfl | some _ => rw [hk] at h1; simp at h1⟩,
    fun hlt => by
      obtain ⟨hcl'', hrem_eq⟩ := Symbolic.Swarm.CREF.CliPure.e5_senderClamp_of_decrypt (fun sc hsc => by rw [hsc0 sc hsc]; exact Symbolic.Swarm.CREF.CliPure.e5l_clamp_fix _ hsk2_len) hdec_empty'
      obtain ⟨_, _, _, _, _, _, _, hrem0, _⟩ := hinv0
      have hc := Symbolic.Swarm.CREF.CliPure.recvPrekey_accept_canon r ks.bob hscopeP hbin (hrem_eq.trans hrem0) halice_len hcl'' hooo_st' (henc_eq ▸ hlt)
      rwa [← henc_eq] at hc,
    hrk_len, hrk_low⟩

private theorem archived_nomatch_record_facts_rn
    {x_old x' : RecordExtras} {g_old g' : GhostState HwBytes} {bk : HwBytes}
    (hlen_old : (encodeRecordUnderExtras (fun _ => x_old) g_old).length < 2 ^ 31)
    (hlen_new : (encodeRecordUnderExtras (fun _ => x') g').length < 2 ^ 31)
    (hooo_new : SpqrOooBounded (pqStateOf (encodeRecordUnderExtras (fun _ => x') g')))
    (hrr_new : ∀ rr : RecordRec, encodeRecordUnderExtras (fun _ => x') g' = recordBytes rr → rr.current.aliceBaseKey = bk ∧ rr.current.pendingKyberPreKey = none) :
    let b_arch := noMatchRecordBytes x_old g_old x' g'
    SpqrOooBounded (pqStateOf b_arch) ∧
    (∀ rr : RecordRec, b_arch = recordBytes rr → rr.current.aliceBaseKey = bk ∧ rr.current.pendingKyberPreKey = none) ∧
    ∃ rr_arch : RecordRec, b_arch = recordBytes rr_arch ∧ rr_arch.previous ≠ [] ∧
      recordBytes { rr_arch with previous := [] } = encodeRecordUnderExtras (fun _ => x') g' := by
  intro b_arch; have hlt63 : (encodeRecordUnderExtras (fun _ => x') g').length < 2 ^ 63 := by omega
  have henc' := encodeRecordX_eq_encodeRecord_pqSession x' g'
  have hrb' : encodeRecordUnderExtras (fun _ => x') g' = recordBytes (sessionToRecordRecPending (pqSession x' g')) :=
    henc'.trans (recordBytes_sessionToRecordRecPending_of_encodeRecord_lt (pqSession x' g') (by rwa [← henc'])).symm
  let rr_arch : RecordRec := { sessionToRecordRecPending (pqSession x' g') with previous := [CryptoVerification.E2E.encStateUnderExtras x_old { g_old.session with pendingPreKey := false }] }
  have harch_eq : b_arch = recordBytes rr_arch := DY.Libsignal.Composed.Refinement.Cli.ParD3.noMatchRecordBytes_eq_recordBytes hlen_old hlt63
  refine ⟨by rw [harch_eq, pqStateOf_recordBytes]; rw [hrb', pqStateOf_recordBytes] at hooo_new; exact hooo_new,
    fun rr hrr => by
      have hcur := congrArg RecordRec.current (recordBytes_injective (hrr.symm.trans harch_eq))
      have h0 := hrr_new (sessionToRecordRecPending (pqSession x' g')) hrb'
      refine ⟨(by simpa [normPending, normPendingS, rr_arch] using congrArg DY.Libsignal.Rust.SessionRec.aliceBaseKey hcur : rr.current.aliceBaseKey = (sessionToRecordRecPending (pqSession x' g')).current.aliceBaseKey).trans h0.1,
              by have h1 := congrArg DY.Libsignal.Rust.SessionRec.pendingKyberPreKey hcur; simp only [normPending, normPendingS, rr_arch, h0.2] at h1
                 cases hk : rr.current.pendingKyberPreKey with | none => rfl | some _ => rw [hk] at h1; simp at h1⟩,
    rr_arch, harch_eq, by simp [rr_arch], hrb'.symm⟩

/-! ## 3. Trace-Level `BobStartOk` Preservation (`0 ≤ nA, nB ≤ 100`) -/

private theorem stateRel_interpOfParams_iff_rn (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (st : TRState) (rec : RecordRec) :
    StateRel (interpOfParams interp realPEParams) S g st rec ↔
    StateRel interp S g st rec := by
  have hpub : ∀ xs, interpOfParams interp realPEParams x25519PublicKeySymbol xs =
      interp x25519PublicKeySymbol xs := fun xs =>
    Symbolic.Swarm.CREF.Cli.interpOfParams_other interp realPEParams x25519PublicKeySymbol xs (by
        unfold Symbolic.Swarm.CREF.Cli.isSpqrOrHmacSymbol; decide)
  have hgam : gamma (interpOfParams interp realPEParams) S g = gamma interp S g :=
    congrFun (congrFun (Symbolic.Swarm.CREF.Cli.gamma_interpOfParams interp realPEParams) S) g
  have hsess : sessionOf (interpOfParams interp realPEParams) (gamma (interpOfParams interp realPEParams) S g) st =
      sessionOf interp (gamma interp S g) st := by
    unfold sessionOf
    simp only [hgam, hpub]
  unfold StateRel
  rw [hsess]

private theorem step_next_eq_rn {c : DY.ReachabilityConfig} [i : DY.ReachabilityConfig.HasStep c reachability]
    (s : Step) (x : c.Input) (h : s.toInput = DY.Libsignal.Composed.Refinement.stepIn c x) (tr : ExecTrace) :
    s.next tr = ((c.step x).2.run tr).2.val := by
  unfold Step.next; rw [h]; exact Symbolic.Proofs.Keygen.SlotEnv.stepIn_next c x tr

private theorem step_bobStart_next_eq_move_rn (b a : Participant) (kh : BobKeyHandles)
    (regA : Nat) (mh : PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32) (tr : ExecTrace) :
    (Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).next tr =
      (DY.Libsignal.Composed.Refinement.Move.bobStart b a kh regA mh pqIdx spqrMsgIdx 0).next tr := by
  rw [step_next_eq_rn (c := DY.Libsignal.Composed.bobStart.reachability) _ (b, a, kh, regA, mh, pqIdx, spqrMsgIdx) rfl]
  dsimp only [DY.Libsignal.Composed.bobStart.reachability, make]
  unfold DY.Libsignal.Composed.Refinement.Move.next DY.Libsignal.Composed.Refinement.Move.act
  rw [run_bind_snd]
  cases ((DY.Libsignal.Composed.bobStart b a kh regA mh pqIdx spqrMsgIdx).run tr).1 <;> simp [DY.Traceful.run_pure]

private theorem exposures_kind_leak_rn {tr tr' : ExecTrace} {v : VisEntry}
    (hv : v ∈ exposures tr tr') : v.kind = .leak := by
  unfold exposures at hv
  rcases List.mem_append.mp hv with h1 | h2
  · obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp h1; unfold DY.Libsignal.Composed.Refinement.pqExposureAt at hj; dsimp only at hj
    cases he : tr'.getEventAt PQXDHEvent j with
    | none => rw [he] at hj; cases hj | some ev => rw [he] at hj; cases ev <;> simp at hj <;> (subst hj; rfl)
  · obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp h2; unfold DY.Libsignal.Composed.Refinement.trExposureAt at hj; dsimp only at hj
    cases he : tr'.getEventAt TREvent j with
    | none => rw [he] at hj; cases hj | some ev => rw [he] at hj; cases ev <;> simp at hj <;> (subst hj; rfl)

private theorem step_bobStart_ok_rn {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {b a : Participant}
    {kh : BobKeyHandles} {regA : Nat} {mh : PreKeyMsgHandles}
    {pqIdx : Nat} {spqrMsgIdx : UInt32} {ev : DY.Libsignal.HwEvents.RunEvent} {vis : List VisEntry}
    {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes} {peer : Address} {out : HwBytes}
    (hcmd : ev.cmd = .recv peer) (hexit : ev.exit = some (0, out))
    (hrm : DY.Libsignal.Composed.Refinement.Keygen.RunMatchesKeygen interp kemKeyGen ks S g tr
      (.bobStart b a kh regA mh pqIdx spqrMsgIdx) ev vis initIds bobBk) :
    Nonempty (BobStartOk tr b a kh regA mh pqIdx spqrMsgIdx) := by
  obtain ⟨_, _, _, _, hok, _, hvis, _, _, _, hvis_split, _, _, houts, _, _⟩ := hrm
  unfold DY.Libsignal.Composed.Refinement.Keygen.OutputsMatchKeygen at houts; rw [hexit, hcmd] at houts
  obtain ⟨v_acc, rfl, hv_kind, _⟩ := houts
  have hv_mem : v_acc ∈ vis := by rw [hvis_split]; exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))
  rw [hvis] at hv_mem; unfold DY.Libsignal.Composed.Refinement.stepView at hv_mem; simp only [hok, ↓reduceIte] at hv_mem
  rcases List.mem_append.mp hv_mem with hbob | hexp
  · unfold DY.Libsignal.Composed.Refinement.bobVis at hbob
    rcases List.mem_cons.mp hbob with heq | hrest
    · rw [heq] at hv_kind; cases hv_kind
    · rcases List.mem_append.mp hrest with hrng | hacc
      · obtain ⟨_, _, hr⟩ := List.mem_map.mp hrng; rw [← hr] at hv_kind; cases hv_kind
      · cases hpt : receivedPlaintext tr ((Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).next tr) with
        | none => rw [hpt] at hacc; simp at hacc
        | some _ => rw [step_bobStart_next_eq_move_rn] at hpt; exact Symbolic.Swarm.CREF.rpkT_bobStart_inv hpt
  · have := exposures_kind_leak_rn hexp; rw [this] at hv_kind; cases hv_kind

private theorem bobStart_vis_extract_rn {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {b a : Participant}
    {kh : BobKeyHandles} {regA : Nat} {mh : PreKeyMsgHandles}
    {pqIdx : Nat} {spqrMsgIdx : UInt32} {ev : DY.Libsignal.HwEvents.RunEvent} {vis : List VisEntry}
    {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes} {peer : Address} {out : HwBytes}
    (hcmd : ev.cmd = .recv peer) (hexit : ev.exit = some (0, out))
    (hrm : DY.Libsignal.Composed.Refinement.Keygen.RunMatchesKeygen interp kemKeyGen ks S g tr
      (.bobStart b a kh regA mh pqIdx spqrMsgIdx) ev vis initIds bobBk)
    (w : BobStartOk tr b a kh regA mh pqIdx spqrMsgIdx) :
    (Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).next tr =
      bobStartTr tr b a w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m ∧
    DY.Libsignal.Composed.Refinement.Keygen.PreKeyRecvOpkMatchesKeygen interp ks S g ev.input ([w.ek, w.ct, w.raw] ++ (w.opk.map DY.DiffieHellman.dhPk).toList) ∧
    (⟨w.ek, w.ct, w.raw⟩ : DY.Libsignal.Composed.Refinement.Keygen.PreKeyRepKg) ∈ DY.Libsignal.Composed.Refinement.Keygen.preKeyRepresentationsOnKeygen interp ks S g tr ev.input ∧
    (ev.coins.length = 32 → (∀ v ∈ vis, v.kind = .rng → ∀ ts n, n ≠ 0 → randTerm ts n ∈ v.terms → (g.σ ts n).length = n) →
      g.σ tr.length 32 = ev.coins ∧ gamma interp S g (randTerm tr.length 32) = ev.coins) ∧
    DY.Libsignal.Composed.Refinement.Keygen.PathFaithfulAtKg interp ks S g tr bobBk (.bobStart b a kh regA mh pqIdx spqrMsgIdx) ev.input := by
  have hnext : (Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).next tr =
      bobStartTr tr b a w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m := by
    rw [step_bobStart_next_eq_move_rn, w.next_eq 0]
  obtain ⟨_, _, _, _, hok, _, hvis, inp, drs, outs, hvis_split, hinp_match, hdrs, houts, hread, hpath⟩ := hrm
  have hexp_nil : exposures tr ((Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).next tr) = [] := by
    rw [step_bobStart_next_eq_move_rn]; exact Symbolic.Swarm.CREF.exposures_nil_of_not_leakKind rfl (by rintro ⟨⟩)
  have hrec : DY.Libsignal.Composed.Refinement.received tr [mh.ek, mh.ct, mh.msg] = [w.ek, w.ct, w.raw] := by
    simp only [DY.Libsignal.Composed.Refinement.received, List.filterMap_cons, List.filterMap_nil,
      rpkT_getMessageSentAt_of_at? w.hek, rpkT_getMessageSentAt_of_at? w.hct,
      rpkT_getMessageSentAt_of_at? w.hmsg]
  have hnr := Symbolic.Swarm.CREF.CliPure.rpkT1_newRandoms_bobStartTr tr b a w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m
  rw [← hnext] at hnr
  have hvis_eq : vis = ⟨.recv, [w.ek, w.ct, w.raw] ++ (w.opk.map DY.DiffieHellman.dhPk).toList, .preKeyRecv, none⟩ ::
      (rngEntry (randTerm tr.length 32) ::
        ((receivedPlaintext tr ((Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).next tr)).map fun m =>
          (⟨.accept, [m], .single, DY.Libsignal.Composed.Refinement.eventIdx DY.Libsignal.Composed.Refinement.isBobDone tr
            ((Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).next tr)⟩ : VisEntry)).toList) := by
    rw [hvis]; unfold DY.Libsignal.Composed.Refinement.stepView DY.Libsignal.Composed.Refinement.bobVis
    simp only [hok, ↓reduceIte, hexp_nil, List.append_nil, hrec, Symbolic.Swarm.CREF.bobOpkPk_eq tr b kh w.opk w.hopk,
      hnr, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  rw [hvis_eq] at hvis_split; injection hvis_split with hinp_eq htail_eq; subst hinp_eq
  refine ⟨hnext, hinp_match.2, hread, fun hcoins_len hwf_rng => ?_, hpath⟩
  unfold DY.Libsignal.Composed.Refinement.Keygen.OutputsMatchKeygen at houts; rw [hexit, hcmd] at houts
  obtain ⟨v_acc, rfl, hv_acc_kind, _⟩ := houts
  cases hpt : receivedPlaintext tr ((Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).next tr) with
  | none =>
    rw [hpt] at htail_eq; simp only [Option.map_none, Option.toList_none] at htail_eq
    cases drs with
    | nil => simp only [List.nil_append] at htail_eq; injection htail_eq with hv_eq; rw [← hv_eq] at hv_acc_kind; cases hv_acc_kind
    | cons _ _ => simp only [List.cons_append] at htail_eq; injection htail_eq with _ hnil; exact absurd hnil.symm (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
  | some pt =>
    rw [hpt] at htail_eq; simp only [Option.map_some, Option.toList_some] at htail_eq
    have hdrs_eq : drs = [rngEntry (randTerm tr.length 32)] := by
      cases drs with
      | nil => simp only [List.nil_append] at htail_eq; injection htail_eq with hv_eq; rw [← hv_eq] at hv_acc_kind; cases hv_acc_kind
      | cons d0 ds =>
        simp only [List.cons_append] at htail_eq; injection htail_eq with hd0 hds
        cases ds with
        | nil => exact congrArg (· :: []) hd0.symm
        | cons _ _ => simp only [List.cons_append] at hds; injection hds with _ hnil; exact absurd hnil.symm (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    subst hdrs_eq; obtain ⟨pieces, _, hpref, hF⟩ := hdrs
    cases pieces with
    | nil => cases hF
    | cons p0 ps =>
      cases hF with
      | cons hmatch_p hF_nil =>
        cases hF_nil
        have hp0_eq : gamma interp S g (randTerm tr.length 32) = p0 := by simpa [rngEntry] using hmatch_p.2
        have hσ_eq : g.σ tr.length 32 = p0 := by unfold randTerm at hp0_eq; rwa [Symbolic.Swarm.CREF.TR.gamma_rand] at hp0_eq
        have hlen_p0 : p0.length = 32 := by rw [← hσ_eq]; exact hwf_rng (rngEntry (randTerm tr.length 32)) (by rw [hvis_eq]; simp) rfl tr.length 32 (by decide) (List.mem_singleton_self _)
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hpref
        have hp0_coins : p0 = ev.coins := hpref.eq_of_length (hlen_p0.trans hcoins_len.symm)
        exact ⟨hσ_eq.trans hp0_coins, hp0_eq.trans hp0_coins⟩

private abbrev PqStEntryRn :=
  DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState)
private abbrev PqEvEntryRn := DY.ProtocolEvent.ExecEntryT PQXDHEvent

/-- Provenance invariant on `runTraceN ks ss`: Bob's only `.identity` key is `randTerm 5 32`,
Bob's only `.signedPrekey` key is `randTerm 10 32`, and Alice's only registered identity key is
`dhPk (randTerm 0 32)`. -/
private def BobKeyProvKg (a b : Participant) (tr : ExecTrace) : Prop :=
  (∀ i sk, (tr.at? i : Option PqStEntryRn) =
      some (Symbolic.Swarm.CREF.TR.StE b { kind := .identity, sk }) → sk = randTerm 5 32) ∧
  (∀ i sk, (tr.at? i : Option PqStEntryRn) =
      some (Symbolic.Swarm.CREF.TR.StE b { kind := .signedPrekey, sk }) → sk = randTerm 10 32) ∧
  (∀ i ik vk hon, (tr.at? i : Option PqEvEntryRn) =
      some (Symbolic.Swarm.CREF.TR.EvE (.IdentityRegistered a ik vk hon)) →
      ik = DY.DiffieHellman.dhPk (randTerm 0 32))

private theorem bobKeyProvKg_append_rn {E : Type} [DY.ExecTraceTypes.Has E]
    {a b : Participant} {tr : ExecTrace} {x : E} (h : BobKeyProvKg a b tr)
    (h1 : ∀ sk, (proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) : Option PqStEntryRn) =
      some (Symbolic.Swarm.CREF.TR.StE b { kind := .identity, sk }) → sk = randTerm 5 32)
    (h2 : ∀ sk, (proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) : Option PqStEntryRn) =
      some (Symbolic.Swarm.CREF.TR.StE b { kind := .signedPrekey, sk }) → sk = randTerm 10 32)
    (h3 : ∀ ik vk hon, (proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) : Option PqEvEntryRn) =
      some (Symbolic.Swarm.CREF.TR.EvE (.IdentityRegistered a ik vk hon)) →
      ik = DY.DiffieHellman.dhPk (randTerm 0 32)) :
    BobKeyProvKg a b (tr.append x) := by
  refine ⟨fun i sk hi => ?_, fun i sk hi => ?_, fun i ik vk hon hi => ?_⟩
  · rcases at?_append_cases hi with ⟨_, hi'⟩ | ⟨_, hp⟩
    · exact h.1 i sk hi'
    · exact h1 sk hp
  · rcases at?_append_cases hi with ⟨_, hi'⟩ | ⟨_, hp⟩
    · exact h.2.1 i sk hi'
    · exact h2 sk hp
  · rcases at?_append_cases hi with ⟨_, hi'⟩ | ⟨_, hp⟩
    · exact h.2.2 i ik vk hon hi'
    · exact h3 ik vk hon hp

private theorem bobKeyProvKg_append_other_rn {E : Type} [DY.ExecTraceTypes.Has E]
    {a b : Participant} {tr : ExecTrace} {x : E}
    (hst : (proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) : Option PqStEntryRn) = none)
    (hev : (proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) : Option PqEvEntryRn) = none)
    (h : BobKeyProvKg a b tr) : BobKeyProvKg a b (tr.append x) :=
  bobKeyProvKg_append_rn h (fun _ hp => by rw [hst] at hp; cases hp)
    (fun _ hp => by rw [hst] at hp; cases hp) (fun _ _ _ hp => by rw [hev] at hp; cases hp)

private theorem preserves_bobKeyProv_genRand_rn (a b : Participant) (n : Nat) :
    Preserves (BobKeyProvKg a b) (DY.Random.genRand n) := fun _ h => by
  simp only [DY.Random.genRand_eq_1, DY.Traceful.run_bind, DY.appendEntry_eq_1,
    DY.Traceful.run_mk, DY.Traceful.run_pure]
  exact bobKeyProvKg_append_other_rn rfl rfl h

private theorem preserves_bobKeyProv_sendMessage_rn (a b : Participant) (m : DY.Bytes) :
    Preserves (BobKeyProvKg a b) (DY.Network.sendMessage m) := fun _ h => by
  simp only [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]
  exact bobKeyProvKg_append_other_rn rfl rfl h

private theorem preserves_bobKeyProv_storeTR_rn (a b p : Participant) (st : TRState) : Preserves (BobKeyProvKg a b)
      (DY.PersistentLocalState.storeLocalState p st) := fun _ h => by
  simp only [DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]
  exact bobKeyProvKg_append_other_rn rfl rfl h

private theorem preserves_bobKeyProv_logTR_rn (a b : Participant) (ev : TREvent) : Preserves (BobKeyProvKg a b)
      (logEvent ev) := fun _ h => by
  simp only [logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure]
  exact bobKeyProvKg_append_other_rn rfl rfl h

private theorem preserves_bobKeyProv_logC_rn (a b : Participant) (ev : DY.Libsignal.Composed.ComposedEvent) :
    Preserves (BobKeyProvKg a b) (logEvent ev) := fun _ h => by
  simp only [logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure]
  exact bobKeyProvKg_append_other_rn rfl rfl h

private theorem preserves_bobKeyProv_logPQ_rn (a b : Participant) (ev : PQXDHEvent)
    (hnot : ∀ ik vk hon, ev ≠ .IdentityRegistered a ik vk hon) :
    Preserves (BobKeyProvKg a b) (logEvent ev) := fun _ h => by
  simp only [logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure]
  exact bobKeyProvKg_append_rn h (fun _ hp => by cases hp) (fun _ hp => by cases hp)
    (fun ik vk hon hp => by
      rw [proj_inj_eq] at hp
      injection hp with h1; injection h1 with heq
      exact False.elim (hnot ik vk hon heq))

private theorem preserves_bobKeyProv_storePQ_rn (a b p : Participant) (st : DY.Libsignal.PQXDH.PQXDHState)
    (hnot1 : p = b → st.kind ≠ .identity) (hnot2 : p = b → st.kind ≠ .signedPrekey) :
    Preserves (BobKeyProvKg a b) (DY.PersistentLocalState.storeLocalState p st) := fun _ h => by
  simp only [DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]
  refine bobKeyProvKg_append_rn h (fun sk hp => ?_) (fun sk hp => ?_) (fun _ _ _ hp => by cases hp)
  · rw [proj_inj_eq] at hp
    injection hp with h1; injection h1 with h2
    have hpb : p = b := congrArg participant h2
    have hst : st = { kind := .identity, sk } := congrArg DY.PersistentLocalState.LocalState.state h2
    exact False.elim (hnot1 hpb (by rw [hst]))
  · rw [proj_inj_eq] at hp
    injection hp with h1; injection h1 with h2
    have hpb : p = b := congrArg participant h2
    have hst : st = { kind := .signedPrekey, sk } := congrArg DY.PersistentLocalState.LocalState.state h2
    exact False.elim (hnot2 hpb (by rw [hst]))

private theorem preserves_bobKeyProv_getKey_rn (a b p : Participant) (i : Nat) (k : DY.Libsignal.PQXDH.KeyKind) :
    Preserves (BobKeyProvKg a b) (getKey p i k) := by
  unfold getKey
  exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
    (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.getLocalState_pq p i) fun _ =>
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (guardP _) fun _ =>
      Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _

private theorem preserves_bobKeyProv_lookupIdentity_rn (a b p : Participant) (i : Nat) : Preserves (BobKeyProvKg a b)
      (DY.Libsignal.PQXDH.lookupIdentity p i) := by
  unfold DY.Libsignal.PQXDH.lookupIdentity
  refine Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
    (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.getEntry i) fun e => ?_
  cases e.ev with
  | IdentityRegistered _ _ _ _ =>
    exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (guardP _) fun _ =>
      Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _
  | _ => exact failure

private theorem preserves_bobKeyProv_logSkippedKeys_rn (a b : Participant)
    (s : SessionInfo) (pk : DY.Bytes) (rIdx src : Nat) :
    ∀ (k : Nat) (ck : DY.Bytes) (n : UInt32), Preserves (BobKeyProvKg a b)
        (DY.Libsignal.TripleRatchet.logSkippedKeys s pk rIdx src ck n k)
  | 0, _, _ => Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _
  | k + 1, _, _ =>
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_logTR_rn a b _) fun _ =>
      preserves_bobKeyProv_logSkippedKeys_rn a b s pk rIdx src k _ _

private theorem preserves_bobKeyProv_logMessageKeyAndStore_rn (a b p : Participant)
    (s : SessionInfo) (role : DY.Libsignal.TripleRatchet.KeyDir)
    (seed pqSalt : DY.Bytes) (n : UInt32) (rIdx childIdx : Nat) (st : TRState) :
    Preserves (BobKeyProvKg a b)
      (DY.Libsignal.TripleRatchet.logMessageKeyAndStore p s role seed pqSalt n rIdx childIdx st) :=
  Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_logTR_rn a b _) fun _ =>
    preserves_bobKeyProv_storeTR_rn a b p st

private theorem preserves_bobKeyProv_ensureReceiverChain_rn (a b : Participant) (st : TRState) (pk : DY.Bytes) :
    Preserves (BobKeyProvKg a b) (DY.Libsignal.TripleRatchet.ensureReceiverChain st pk) := by
  unfold DY.Libsignal.TripleRatchet.ensureReceiverChain
  cases findRecvChain st.recv pk with
  | some _ => exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _
  | none =>
    unfold DY.Libsignal.TripleRatchet.dhRatchetStep
    cases DY.Libsignal.TripleRatchet.recvHalfStep st.toDRState pk with
    | none => exact failure
    | some p =>
      rcases p with ⟨rk1, c⟩
      dsimp only
      exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
          (preserves_bobKeyProv_genRand_rn a b 32) fun _ =>
          Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _) fun _ =>
        Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _

private theorem preserves_bobKeyProv_genOneTimePrekey_rn (a b p : Participant) : Preserves (BobKeyProvKg a b)
      (DY.Libsignal.PQXDH.genOneTimePrekey p) := by
  unfold DY.Libsignal.PQXDH.genOneTimePrekey
  exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_genRand_rn a b 32) fun _ =>
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
      (preserves_bobKeyProv_logPQ_rn a b _ fun _ _ _ h => by cases h) fun _ =>
      Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
        (preserves_bobKeyProv_storePQ_rn a b p _ (fun _ h => by cases h) (fun _ h => by cases h)) fun _ =>
        Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_sendMessage_rn a b _) fun _ =>
          Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _

private theorem preserves_bobKeyProv_genPQPrekey_rn (a b p : Participant) (hId : Nat) : Preserves (BobKeyProvKg a b)
      (DY.Libsignal.PQXDH.genPQPrekey p hId) := by
  unfold DY.Libsignal.PQXDH.genPQPrekey
  exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_getKey_rn a b p hId .identity) fun _ =>
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_genRand_rn a b 64) fun _ =>
      Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_genRand_rn a b 64) fun _ =>
        Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
          (preserves_bobKeyProv_logPQ_rn a b _ fun _ _ _ h => by cases h) fun _ =>
          Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
            (preserves_bobKeyProv_storePQ_rn a b p _ (fun _ h => by cases h) (fun _ h => by cases h)) fun _ =>
            Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_sendMessage_rn a b _) fun _ =>
              Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_sendMessage_rn a b _) fun _ =>
                Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _

private theorem preserves_bobKeyProv_genPrekeyPairs_rn (a b p : Participant) (hId : Nat) :
    ∀ n, Preserves (BobKeyProvKg a b) (DY.Libsignal.Composed.Refinement.Keygen.genPrekeyPairs p hId n)
  | 0 => Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure ()
  | n + 1 =>
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_genPrekeyPairs_rn a b p hId n) fun _ =>
      Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_genOneTimePrekey_rn a b p) fun _ =>
        Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_genPQPrekey_rn a b p hId) fun _ =>
          Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure ()

private theorem bobKeyProvKg_setupTraceN_rn {ks : KeygenSetup} (hne : ks.alice ≠ ks.bob) :
    BobKeyProvKg ks.alice ks.bob (setupTraceN ks) := by
  have hnil : BobKeyProvKg ks.alice ks.bob DY.Trace.nil :=
    ⟨fun _ _ hi => by simp [DY.Trace.at?, DY.Trace.length_eq_1] at hi,
     fun _ _ hi => by simp [DY.Trace.at?, DY.Trace.length_eq_1] at hi,
     fun _ _ _ _ hi => by simp [DY.Trace.at?, DY.Trace.length_eq_1] at hi⟩
  have htr1 : BobKeyProvKg ks.alice ks.bob (Symbolic.Swarm.CREF.TR.setupTr1 ks.alice) := by
    unfold Symbolic.Swarm.CREF.TR.setupTr1
    refine bobKeyProvKg_append_rn (bobKeyProvKg_append_other_rn rfl rfl (bobKeyProvKg_append_other_rn rfl rfl
      (bobKeyProvKg_append_rn (bobKeyProvKg_append_other_rn rfl rfl hnil) (fun _ hp => nomatch hp) (fun _ hp => nomatch hp)
        fun _ _ _ hp => by rw [proj_inj_eq] at hp; injection hp with h1; injection h1 with h2; injection h2 with _ hik; exact hik.symm)))
      (fun _ hp => by rw [proj_inj_eq] at hp; injection hp with h1; injection h1 with h2; exact absurd (congrArg participant h2) hne)
      (fun _ hp => by rw [proj_inj_eq] at hp; injection hp with h1; injection h1 with h2; exact absurd (congrArg participant h2) hne)
      (fun _ _ _ hp => nomatch hp)
  have htr2 : BobKeyProvKg ks.alice ks.bob (Symbolic.Swarm.CREF.TR.setupTr2 ks.alice ks.bob) := by
    unfold Symbolic.Swarm.CREF.TR.setupTr2
    refine bobKeyProvKg_append_rn (bobKeyProvKg_append_other_rn rfl rfl (bobKeyProvKg_append_other_rn rfl rfl
      (bobKeyProvKg_append_rn (bobKeyProvKg_append_other_rn rfl rfl htr1) (fun _ hp => nomatch hp) (fun _ hp => nomatch hp)
        fun _ _ _ hp => by rw [proj_inj_eq] at hp; injection hp with h1; injection h1 with h2; injection h2 with hba; exact absurd hba.symm hne)))
      (fun _ hp => by rw [proj_inj_eq] at hp; injection hp with h1; injection h1 with h2; have hst := congrArg DY.PersistentLocalState.LocalState.state h2; injection hst with _ hsk; exact hsk.symm)
      (fun _ hp => by rw [proj_inj_eq] at hp; injection hp with h1; injection h1 with h2; have hst := congrArg DY.PersistentLocalState.LocalState.state h2; cases hst)
      (fun _ _ _ hp => nomatch hp)
  have htr3 : BobKeyProvKg ks.alice ks.bob (Symbolic.Swarm.CREF.TR.setupTr3 ks.alice ks.bob) := by
    unfold Symbolic.Swarm.CREF.TR.setupTr3
    refine bobKeyProvKg_append_other_rn rfl rfl (bobKeyProvKg_append_other_rn rfl rfl
      (bobKeyProvKg_append_rn (bobKeyProvKg_append_rn (bobKeyProvKg_append_other_rn rfl rfl (bobKeyProvKg_append_other_rn rfl rfl htr2))
        (fun _ hp => nomatch hp) (fun _ hp => nomatch hp) (fun _ _ _ hp => by rw [proj_inj_eq] at hp; cases hp))
        (fun _ hp => by rw [proj_inj_eq] at hp; injection hp with h1; injection h1 with h2; have hst := congrArg DY.PersistentLocalState.LocalState.state h2; cases hst)
        (fun _ hp => by rw [proj_inj_eq] at hp; injection hp with h1; injection h1 with h2; have hst := congrArg DY.PersistentLocalState.LocalState.state h2; injection hst with _ hsk; exact hsk.symm)
        (fun _ _ _ hp => nomatch hp)))
  have hspkA : ∀ hA, Preserves (BobKeyProvKg ks.alice ks.bob) (DY.Libsignal.PQXDH.genSignedPrekey ks.alice hA) := fun hA => by
    unfold DY.Libsignal.PQXDH.genSignedPrekey
    exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_getKey_rn ks.alice ks.bob ks.alice hA .identity) fun _ =>
      Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_genRand_rn ks.alice ks.bob 32) fun _ =>
      Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_genRand_rn ks.alice ks.bob 64) fun _ =>
      Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_logPQ_rn ks.alice ks.bob _ fun _ _ _ h => nomatch h) fun _ =>
      Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_storePQ_rn ks.alice ks.bob ks.alice _ (fun h => absurd h hne) (fun h => absurd h hne)) fun _ =>
      Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_sendMessage_rn ks.alice ks.bob _) fun _ =>
      Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_sendMessage_rn ks.alice ks.bob _) fun _ =>
      Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _
  have h1 := Symbolic.Swarm.CREF.TR.runs_registerIdentity_a ks.alice
  have h2 := Symbolic.Swarm.CREF.TR.runs_registerIdentity_b hne
  have h3 := Symbolic.Swarm.CREF.TR.runs_genSignedPrekey ks.alice ks.bob
  unfold setupTraceN DY.Libsignal.Composed.Refinement.Keygen.setupActN
  rw [run_bind_snd, h1.1, h1.2]; dsimp only
  rw [run_bind_snd, h2.1, h2.2]; dsimp only
  rw [run_bind_snd, h3.1, h3.2]; dsimp only
  exact (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_genPQPrekey_rn ks.alice ks.bob ks.bob 9) fun _ =>
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_genPrekeyPairs_rn ks.alice ks.bob ks.bob 9 ks.nB) fun _ =>
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (hspkA 4) fun _ =>
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_genPQPrekey_rn ks.alice ks.bob ks.alice 4) fun _ =>
    preserves_bobKeyProv_genPrekeyPairs_rn ks.alice ks.bob ks.alice 4 ks.nA) _ htr3

local macro "bobkp_tac" : tactic => `(tactic| repeat (first
  | with_reducible apply Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
  | with_reducible apply preserves_bobKeyProv_genRand_rn
  | with_reducible apply preserves_bobKeyProv_sendMessage_rn
  | with_reducible apply preserves_bobKeyProv_storeTR_rn
  | with_reducible apply preserves_bobKeyProv_ensureReceiverChain_rn
  | with_reducible apply preserves_bobKeyProv_logSkippedKeys_rn
  | with_reducible apply preserves_bobKeyProv_logMessageKeyAndStore_rn
  | (apply preserves_bobKeyProv_logPQ_rn; intro _ _ _ h; cases h)
  | with_reducible apply preserves_bobKeyProv_logC_rn
  | with_reducible apply preserves_bobKeyProv_logTR_rn
  | with_reducible apply preserves_bobKeyProv_getKey_rn
  | with_reducible apply preserves_bobKeyProv_lookupIdentity_rn
  | with_reducible apply Symbolic.Swarm.COMPOSED.CompTrace.Preserves.getLocalState_tr
  | with_reducible apply Symbolic.Swarm.COMPOSED.CompTrace.Preserves.getLocalState_pq
  | with_reducible apply Symbolic.Swarm.COMPOSED.CompTrace.Preserves.receiveMessage
  | with_reducible apply Symbolic.Swarm.COMPOSED.CompTrace.Preserves.receiveSignalMsg
  | with_reducible apply Symbolic.Swarm.COMPOSED.CompTrace.Preserves.verifyMacAndDecrypt
  | with_reducible apply Symbolic.Swarm.COMPOSED.CompTrace.Preserves.guardP
  | with_reducible apply Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure
  | with_reducible apply Symbolic.Swarm.COMPOSED.CompTrace.Preserves.failure
  | with_reducible apply Symbolic.Swarm.COMPOSED.CompTrace.Preserves.traceLength
  | with_reducible apply Symbolic.Swarm.COMPOSED.CompTrace.Preserves.guardTrace
  | with_reducible apply Symbolic.Swarm.COMPOSED.CompTrace.Preserves.requireTracePredicate
  | with_reducible apply Symbolic.Swarm.COMPOSED.CompTrace.Preserves.getEntry
  | with_reducible apply Symbolic.Swarm.COMPOSED.CompTrace.Preserves.monadLiftErr
  | split | with_reducible intro))

private theorem bobKeyProvKg_step_rn {a b : Participant} {tr : ExecTrace} {s : Step}
    (hns : s.cls ≠ .setup) (hnc : ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    (h : BobKeyProvKg a b tr) : BobKeyProvKg a b (s.next tr) := by
  have hgo : ∀ (r : DY.ReachabilityConfig) (x : r.Input),
      Preserves (BobKeyProvKg a b) (r.step x).2 → BobKeyProvKg a b ((r.step x).2.run tr).2.val := fun _ _ hp => hp tr h
  cases s with
  | network msg => rw [step_next_eq_rn (c := DY.Network.reachability) _ msg rfl]; exact preserves_bobKeyProv_sendMessage_rn a b msg tr h
  | registerIdentity _ | genSignedPrekey _ _ | genPQPrekey _ _ | genOneTimePrekey _ => exact absurd rfl hns
  | registerCorruptIdentity p skIdx => exact absurd rfl (hnc p skIdx)
  | aliceStart a' b' idS regB bh => rw [step_next_eq_rn (c := DY.Libsignal.Composed.aliceStart.reachability) _ (a', b', idS, regB, bh) rfl]; apply hgo; dsimp only [DY.Libsignal.Composed.aliceStart.reachability, make]; unfold DY.Libsignal.Composed.aliceStart DY.Libsignal.PQXDH.aliceHandshake; bobkp_tac
  | bobStart b' a' kh regA mh pqIdx spqrMsgIdx => rw [step_next_eq_rn (c := DY.Libsignal.Composed.bobStart.reachability) _ (b', a', kh, regA, mh, pqIdx, spqrMsgIdx) rfl]; apply hgo; dsimp only [DY.Libsignal.Composed.bobStart.reachability, make]; unfold DY.Libsignal.Composed.bobStart DY.Libsignal.PQXDH.bobHandshake DY.Libsignal.TripleRatchet.decryptInMemory DY.Libsignal.TripleRatchet.PendingDecrypt.logRatchet DY.Libsignal.TripleRatchet.PendingDecrypt.commit; bobkp_tac
  | messageEncrypt me stH coinsLen pqIdx => rw [step_next_eq_rn (c := DY.Libsignal.TripleRatchet.messageEncrypt.reachability) _ (me, stH, coinsLen, pqIdx) rfl]; apply hgo; dsimp only [DY.Libsignal.TripleRatchet.messageEncrypt.reachability, make]; unfold DY.Libsignal.TripleRatchet.messageEncrypt; bobkp_tac
  | messageEncryptAbort me stH => rw [step_next_eq_rn (c := DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability) _ (me, stH) rfl]; apply hgo; dsimp only [DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability, make]; unfold DY.Libsignal.TripleRatchet.messageEncryptAbort; bobkp_tac
  | messageDecrypt me stH msgIdx pqIdx spqrMsgIdx => rw [step_next_eq_rn (c := DY.Libsignal.TripleRatchet.messageDecrypt.reachability) _ (me, stH, msgIdx, pqIdx, spqrMsgIdx) rfl]; apply hgo; dsimp only [DY.Libsignal.TripleRatchet.messageDecrypt.reachability, make]; unfold DY.Libsignal.TripleRatchet.messageDecrypt DY.Libsignal.TripleRatchet.decryptInMemory DY.Libsignal.TripleRatchet.PendingDecrypt.logRatchet DY.Libsignal.TripleRatchet.PendingDecrypt.commit; bobkp_tac
  | messageDecryptSkipped me stH msgIdx skIdx pqIdx spqrMsgIdx => rw [step_next_eq_rn (c := DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability) _ (me, stH, msgIdx, skIdx, pqIdx, spqrMsgIdx) rfl]; apply hgo; dsimp only [DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability, make]; unfold DY.Libsignal.TripleRatchet.messageDecryptSkipped; bobkp_tac
  | exposeKey me stH k => rw [step_next_eq_rn (c := DY.Libsignal.TripleRatchet.exposeKey.reachability) _ (me, stH, k) rfl]; apply hgo; dsimp only [DY.Libsignal.TripleRatchet.exposeKey.reachability, make]; unfold DY.Libsignal.TripleRatchet.exposeKey; bobkp_tac
  | exposeSpqr me stH => rw [step_next_eq_rn (c := DY.Libsignal.TripleRatchet.exposeSpqr.reachability) _ (me, stH) rfl]; apply hgo; dsimp only [DY.Libsignal.TripleRatchet.exposeSpqr.reachability, make]; unfold DY.Libsignal.TripleRatchet.exposeSpqr; bobkp_tac
  | exposeSkipped skIdx => rw [step_next_eq_rn (c := DY.Libsignal.TripleRatchet.exposeSkipped.reachability) _ skIdx rfl]; apply hgo; dsimp only [DY.Libsignal.TripleRatchet.exposeSkipped.reachability, make]; unfold DY.Libsignal.TripleRatchet.exposeSkipped; bobkp_tac
  | compromiseIK p stH => rw [step_next_eq_rn (c := DY.Libsignal.PQXDH.compromiseIK.reachability) _ (p, stH) rfl]; apply hgo; dsimp only [DY.Libsignal.PQXDH.compromiseIK.reachability, make]; unfold DY.Libsignal.PQXDH.compromiseIK; bobkp_tac
  | compromiseSPK b' stH => rw [step_next_eq_rn (c := DY.Libsignal.PQXDH.compromiseSPK.reachability) _ (b', stH) rfl]; apply hgo; dsimp only [DY.Libsignal.PQXDH.compromiseSPK.reachability, make]; unfold DY.Libsignal.PQXDH.compromiseSPK; bobkp_tac
  | compromisePQSPK b' stH => rw [step_next_eq_rn (c := DY.Libsignal.PQXDH.compromisePQSPK.reachability) _ (b', stH) rfl]; apply hgo; dsimp only [DY.Libsignal.PQXDH.compromisePQSPK.reachability, make]; unfold DY.Libsignal.PQXDH.compromisePQSPK; bobkp_tac
  | compromiseOPK b' stH => rw [step_next_eq_rn (c := DY.Libsignal.PQXDH.compromiseOPK.reachability) _ (b', stH) rfl]; apply hgo; dsimp only [DY.Libsignal.PQXDH.compromiseOPK.reachability, make]; unfold DY.Libsignal.PQXDH.compromiseOPK; bobkp_tac
  | breakDH => rw [step_next_eq_rn (c := DY.Libsignal.PQXDH.breakDH.reachability) _ () rfl]; exact preserves_bobKeyProv_logPQ_rn a b .BrokenDH (fun _ _ _ h => nomatch h) tr h
  | breakKEM => rw [step_next_eq_rn (c := DY.Libsignal.PQXDH.breakKEM.reachability) _ () rfl]; exact preserves_bobKeyProv_logPQ_rn a b .BrokenKEM (fun _ _ _ h => nomatch h) tr h
  | invertDH pkIdx => rw [step_next_eq_rn (c := DY.Libsignal.PQXDH.invertDH.reachability) _ pkIdx rfl]; apply hgo; dsimp only [DY.Libsignal.PQXDH.invertDH.reachability, make]; unfold DY.Libsignal.PQXDH.invertDH; bobkp_tac
  | invertKEM pkIdx => rw [step_next_eq_rn (c := DY.Libsignal.PQXDH.invertKEM.reachability) _ pkIdx rfl]; apply hgo; dsimp only [DY.Libsignal.PQXDH.invertKEM.reachability, make]; unfold DY.Libsignal.PQXDH.invertKEM; bobkp_tac

private theorem bobKeyProvKg_runSteps_rn {a b : Participant} : ∀ (ss : List Step) {tr : ExecTrace},
      (∀ s ∈ ss, s.cls ≠ .setup ∧ ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx) →
      BobKeyProvKg a b tr →
      BobKeyProvKg a b (DY.Libsignal.Composed.Refinement.runSteps ss tr)
  | [], _, _, h => h
  | s :: ss, _, hss, h =>
    bobKeyProvKg_runSteps_rn ss (fun s' hs' => hss s' (List.mem_cons_of_mem _ hs'))
      (bobKeyProvKg_step_rn (hss s (List.mem_cons_self ..)).1 (hss s (List.mem_cons_self ..)).2 h)

private theorem matchesEventsAtKeygen_no_setup_corrupt_rn
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} :
    ∀ {initIds bobBk tr ss evs vis},
      DY.Libsignal.Composed.Refinement.Keygen.MatchesEventsAtKeygen interp kemKeyGen ks S g
        initIds bobBk tr ss evs vis →
      ∀ s ∈ ss, s.cls ≠ .setup ∧ ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx
  | _, _, _, _, _, _, .nil hinv, s, hs =>
    ⟨by rw [hinv s hs]; decide, fun p i heq => by have := hinv s hs; rw [heq] at this; cases this⟩
  | _, _, _, _, _, _, .clear hrest, s, hs => matchesEventsAtKeygen_no_setup_corrupt_rn hrest s hs
  | _, _, _, _, _, _, .run0 hpre _ hrest, s, hs => by
    rcases List.mem_append.mp hs with h1 | h2
    · exact ⟨by rw [hpre s h1]; decide, fun p i heq => by have := hpre s h1; rw [heq] at this; cases this⟩
    · exact matchesEventsAtKeygen_no_setup_corrupt_rn hrest s h2
  | _, _, _, _, _, _, .run1 hpre hrm hrest, s, hs => by
    rcases List.mem_append.mp hs with h1 | h2
    · exact ⟨by rw [hpre s h1]; decide, fun p i heq => by have := hpre s h1; rw [heq] at this; cases this⟩
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact ⟨by rw [hrm.1]; decide, fun _ _ heq => by have := hrm.1; rw [heq] at this; cases this⟩
      · exact matchesEventsAtKeygen_no_setup_corrupt_rn hrest s h3
  | _, _, _, _, _, _, .env (ev := ev) hpre hem hrest, s, hs => by
    rcases List.mem_append.mp hs with h1 | h2
    · exact ⟨by rw [hpre s h1]; decide, fun p i heq => by have := hpre s h1; rw [heq] at this; cases this⟩
    · rcases List.mem_cons.mp h2 with rfl | h3
      · cases ev with
        | leak _ _ =>
          exact ⟨by rw [hem.1]; decide, fun _ _ heq => by have := hem.2.1; rw [heq] at this; cases this⟩
        | breakDH => exact ⟨by rw [hem.1]; decide, fun _ _ heq => by rw [hem.1] at heq; cases heq⟩
        | breakKEM => exact ⟨by rw [hem.1]; decide, fun _ _ heq => by rw [hem.1] at heq; cases heq⟩
        | invertDH _ _ =>
          obtain ⟨_, rfl, _⟩ := hem; exact ⟨by simp [Step.cls], fun _ _ h => by cases h⟩
        | invertKEM _ _ =>
          obtain ⟨_, rfl, _⟩ := hem; exact ⟨by simp [Step.cls], fun _ _ h => by cases h⟩
        | registerCorrupt _ _ => exact False.elim hem
      · exact matchesEventsAtKeygen_no_setup_corrupt_rn hrest s h3

private theorem getKey_of_at?_rn {tr : ExecTrace} {p : Participant} {i : Nat}
    {k : DY.Libsignal.PQXDH.KeyKind} {sk : DY.Bytes}
    (h : tr.at? i = some (Symbolic.Swarm.CREF.TR.StE p { kind := k, sk })) :
    ((getKey p i k).run tr).1 = some sk := by
  unfold getKey
  simp only [DY.PersistentLocalState.getLocalState_eq_1, DY.PersistentGlobalState.getGlobalState_eq_1,
    DY.getEntry_eq_1, DY.Traceful.run_bind, DY.Traceful.run_mk, h,
    Symbolic.Swarm.CREF.TR.StE, ↓reduceIte, _root_.guard, DY.Traceful.run_pure]

private theorem bobStartOk_key_prov_rn {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {bobBk : Option HwBytes}
    {kh : BobKeyHandles} {regA : Nat} {mh : PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    {b_in : HwBytes} {p : PreKeyFields} (hprov : BobKeyProvKg ks.alice ks.bob tr)
    (w : BobStartOk tr ks.bob ks.alice kh regA mh pqIdx spqrMsgIdx) (hp : parsePreKeyWire b_in = some p)
    (hopk_match : DY.Libsignal.Composed.Refinement.Keygen.PreKeyRecvOpkMatchesKeygen interp ks S g
      b_in ([w.ek, w.ct, w.raw] ++ (w.opk.map DY.DiffieHellman.dhPk).toList))
    (hpath : DY.Libsignal.Composed.Refinement.Keygen.PathFaithfulAtKg interp ks S g tr bobBk
      (.bobStart ks.bob ks.alice kh regA mh pqIdx spqrMsgIdx) b_in) :
    w.ikB = randTerm 5 32 ∧
    w.spk = randTerm 10 32 ∧
    w.ikAPk = DY.DiffieHellman.dhPk (randTerm 0 32) ∧
    (∀ kid pqskTerm, p.kyberPreKeyId = some kid → bobPqskTerm? ks kid = some pqskTerm → w.pqsk = pqskTerm) ∧
    (p.preKeyId = none → w.opk = none) ∧
    (∀ id opkTerm, p.preKeyId = some id → bobOpkTerm? ks id = some opkTerm → w.opk = some opkTerm) := by
  have hpf := hpath p hp
  refine ⟨hprov.1 kh.ik w.ikB w.hik, hprov.2.1 kh.spk w.spk w.hspk,
    hprov.2.2 regA w.ikAPk w.vkA w.honest w.hreg, ?_, ?_, ?_⟩
  · intro kid pqskTerm hkid hpqT
    have hgk := hpf.2.2.1 kid pqskTerm hkid hpqT
    rw [getKey_of_at?_rn w.hpq] at hgk
    exact Option.some.inj hgk
  · intro hnone
    cases hopk : w.opk with
    | none => rfl
    | some o =>
      rw [hopk] at hopk_match
      obtain ⟨_, p', id, hp', hid, _⟩ := hopk_match
      rw [hp] at hp'; cases Option.some.inj hp'
      rw [hnone] at hid; cases hid
  · intro id opkTerm hid hopkT
    obtain ⟨h, hkh, hgk⟩ := hpf.2.2.2 id opkTerm hid hopkT
    have hst := w.hopk
    unfold Symbolic.Swarm.CREF.StOpt at hst
    rw [hkh] at hst
    cases hopk : w.opk with
    | none => rw [hopk] at hst; exact False.elim hst
    | some o =>
      rw [hopk] at hst
      rw [getKey_of_at?_rn hst] at hgk
      exact congrArg some (Option.some.inj hgk)

private theorem mem_bobDoneLrBaseKeysKg_of_eventLoggedAt_rn {tr : ExecTrace}
    {b' a' : Participant} {ikB ikA spkSk pqpk : DY.Bytes} {opk : Option DY.Bytes}
    {ek ct : DY.Bytes} {keys : DY.Libsignal.PQXDH.HandshakeKeys} {doneIdx : Nat} (hev : tr.EventLoggedAt
      (DY.Libsignal.PQXDH.PQXDHEvent.BobDone b' a' ikB ikA spkSk pqpk opk ek ct keys) doneIdx)
    (hpq : pqpk = DY.PQKem.kemPk (randTerm 16 64)) :
    ek ∈ bobDoneLrBaseKeysKg tr := by
  have hlt : doneIdx < tr.length := DY.Trace.EventLoggedAt_implies_i_le_length _ _ _ hev
  unfold bobDoneLrBaseKeysKg
  refine List.mem_filterMap.mpr ⟨doneIdx, List.mem_range.mpr hlt, ?_⟩
  simp only [DY.Trace.EventLoggedAt_eq_1] at hev
  have hget : tr.getEventAt PQXDHEvent doneIdx = some (.BobDone b' a' ikB ikA spkSk pqpk opk ek ct keys) := by
    simp only [DY.Trace.getEventAt_eq_1, hev]
  simp only [hget, hpq, ↓reduceIte]

private theorem mem_bobDonePqPksKg_of_eventLoggedAt_rn {tr : ExecTrace}
    {b' a' : Participant} {ikB ikA spkSk pqpk : DY.Bytes} {opk : Option DY.Bytes}
    {ek ct : DY.Bytes} {keys : DY.Libsignal.PQXDH.HandshakeKeys} {doneIdx : Nat} (hev : tr.EventLoggedAt
      (DY.Libsignal.PQXDH.PQXDHEvent.BobDone b' a' ikB ikA spkSk pqpk opk ek ct keys) doneIdx) :
    pqpk ∈ bobDonePqPksKg tr := by
  have hlt : doneIdx < tr.length := DY.Trace.EventLoggedAt_implies_i_le_length _ _ _ hev
  unfold bobDonePqPksKg
  refine List.mem_filterMap.mpr ⟨doneIdx, List.mem_range.mpr hlt, ?_⟩
  simp only [DY.Trace.EventLoggedAt_eq_1] at hev
  have hget : tr.getEventAt PQXDHEvent doneIdx = some (.BobDone b' a' ikB ikA spkSk pqpk opk ek ct keys) := by
    simp only [DY.Trace.getEventAt_eq_1, hev]
  rw [hget]

/-- Universal multi-key pre-start skipped-key freshness across all `1 + ks.nB` Kyber pre-keys
(`kpkId = 1` last-resort via `bobDoneLrBaseKeysKg`, and `kpkId ∈ 2..=ks.nB+1` one-time via
`bobDonePqPksKg`). -/
private theorem rpk_skipped_fresh_kg_rn {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {kh : BobKeyHandles} {regA : Nat}
    {mh : PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32} {p : PreKeyFields} {kid : BitVec 32}
    (hreach : tr.Reachable reachability) (w : BobStartOk tr ks.bob ks.alice kh regA mh pqIdx spqrMsgIdx)
    (hfresh : DY.Libsignal.Composed.Refinement.Keygen.FreshKyberPreKeyOnKg interp ks S g tr p)
    (hγ_ek : p.baseKey.take 33 = ecKey (gamma interp S g w.ek)) (hkid : p.kyberPreKeyId = some kid)
    (hpq_eq : bobPqskTerm? ks kid = some w.pqsk) :
    ∀ j < w.msg.counter.toNat, DY.Libsignal.TripleRatchet.receiverKeyUsedB tr ((rpkR_finalSt w).sessionInfo ks.bob)
        (DY.Libsignal.TripleRatchet.kdfCk (chainKeyAt
          (bobRatchetedChain w.out.keys w.msg.ratchetKey w.out.spkSk).chainKey j)).2
        (UInt32.ofNat j) 2 = false := by
  intro j _
  apply Symbolic.Swarm.CREF.CliPure.TR.receiverKeyUsedB_false_of_no_messageKey_tr
  intro pqSalt n rIdx pIdx i hev
  obtain ⟨_, _, doneIdx, ikm, dh₁, ck₀, hs, hroot, hseed⟩ :=
    (Symbolic.Swarm.COMPOSED.CompRatchet.compScheduleInv_reachable hreach).eventOK _ ⟨i, hev⟩
  obtain ⟨ikm_w, e_w, he_w_def, hikm_w_def, _, hroot_w⟩ := Symbolic.Swarm.CREF.CliPure.rpkSF_bobRatchetedChain_root w
  have hck_eq : chainKeyAt (bobRatchetedChain w.out.keys w.msg.ratchetKey w.out.spkSk).chainKey j =
      chainKeyAt ck₀ n.toNat :=
    Symbolic.Swarm.COMPOSED.CompTermAlgebra.kdfCk_snd_inj hseed
  have hck₀_eq : ck₀ = (bobRatchetedChain w.out.keys w.msg.ratchetKey w.out.spkSk).chainKey :=
    (Symbolic.Swarm.COMPOSED.CompRatchet.chainKeyAt_root_inj hroot_w.isChainRoot hroot.isChainRoot hck_eq).1.symm
  subst hck₀_eq
  have hikm_eq : ikm = ikm_w := (hroot.eq_iff hroot_w).2.1
  have hs_resp : ((rpkR_finalSt w).sessionInfo ks.bob).initiator = false := rfl
  obtain ⟨_, _, hrole⟩ := hs
  simp only [hs_resp, Bool.false_eq_true, ↓reduceIte] at hrole
  obtain ⟨b', a', t_spk, ikB', ikA', spkSk', pqsk', opk', ek', ct', dh4', e',
    _, _, hne_ik_spk, hevB, _, _, hikm', _⟩ := hrole
  obtain ⟨sB, sS, sQ, oB, eB, _, _, _, _, _, h_pqpk, _, _, hcan', hdecB, hkeysB, -⟩ :=
    (Symbolic.Swarm.COMPOSED.CompInv.spqrInv_of_reachable tr hreach).bobDone _ _ _ _ _ _ _ _ _ _ doneIdx hevB
  have hikm_B_eq : ikm = pqxdhIkm (DY.Libsignal.PQXDH.agree ikA' sS)
        (DY.Libsignal.PQXDH.agree ek' sB) (DY.Libsignal.PQXDH.agree ek' sS)
        (oB.map (DY.Libsignal.PQXDH.agree ek' ·)) eB :=
    Symbolic.Swarm.COMPOSED.CompTermAlgebra.pqxdhKdf_rk_inj (congrArg DY.Libsignal.PQXDH.HandshakeKeys.rk hkeysB)
  have h_eB_eq : eB = e_w := by
    have hI := Symbolic.Swarm.COMPOSED.CompTermAlgebra.pqxdhIkm_inj
      (hdecB ▸ Symbolic.Swarm.COMPOSED.CompTermAlgebra.view_concat_bobKemShare sQ ct')
      (he_w_def ▸ Symbolic.Swarm.COMPOSED.CompTermAlgebra.view_concat_bobKemShare w.pqsk w.ct)
      (hikm_B_eq.symm.trans (hikm_eq.trans hikm_w_def))
    exact hI.2.2.2.2
  have hpqpk_eq : DY.PQKem.kemPk pqsk' = DY.PQKem.kemPk w.pqsk := by
    rw [h_pqpk]
    rw [hdecB, he_w_def] at h_eB_eq
    rcases hd1 : errToOption (DY.PQKem.kemDecap sQ ct') with _ | ss1 <;>
    rcases hd2 : errToOption (DY.PQKem.kemDecap w.pqsk w.ct) with _ | ss2 <;>
      rw [hd1, hd2] at h_eB_eq
    · simp only [Option.getD_none] at h_eB_eq
      exact congrArg DY.PQKem.kemPk (Symbolic.Swarm.COMPOSED.CompTermAlgebra.kemRejKey_inj.mp h_eB_eq).1
    · simp only [Option.getD_none, Option.getD_some] at h_eB_eq
      obtain ⟨e2, _, rfl⟩ := errToOption_kemDecap_eq_some_iff.mp hd2
      exact False.elim (Symbolic.Swarm.COMPOSED.CompTermAlgebra.kemRejKey_ne_kemEncap_snd _ _ _ _ h_eB_eq)
    · simp only [Option.getD_none, Option.getD_some] at h_eB_eq
      obtain ⟨e1, _, rfl⟩ := errToOption_kemDecap_eq_some_iff.mp hd1
      exact False.elim (Symbolic.Swarm.COMPOSED.CompTermAlgebra.kemRejKey_ne_kemEncap_snd _ _ _ _ h_eB_eq.symm)
    · simp only [Option.getD_some] at h_eB_eq
      obtain ⟨e1, _, rfl⟩ := errToOption_kemDecap_eq_some_iff.mp hd1
      obtain ⟨e2, _, rfl⟩ := errToOption_kemDecap_eq_some_iff.mp hd2
      exact (Symbolic.Swarm.COMPOSED.CompTermAlgebra.kemEncap_snd_inj h_eB_eq).1
  unfold DY.Libsignal.Composed.Refinement.Keygen.FreshKyberPreKeyOnKg at hfresh
  rw [hkid] at hfresh
  by_cases h1 : kid = 1#32
  · simp only [h1, ↓reduceIte] at hfresh
    have hw_lr : w.pqsk = randTerm 16 64 := by
      unfold bobPqskTerm? at hpq_eq
      simp only [h1, ↓reduceIte, Option.some.injEq] at hpq_eq
      exact hpq_eq.symm
    have hikm_eq' : pqxdhIkm (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key ikA') spkSk')
          (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key ek') ikB')
          (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key ek') spkSk') dh4' e' =
        pqxdhIkm (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key w.ikAPk) w.spk)
          (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key w.ek) w.ikB)
          (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key w.ek) w.spk)
          (w.opk.map (DY.Libsignal.PQXDH.agree w.ek ·)) e_w := by
      simpa only [DY.Libsignal.PQXDH.agree] using hikm'.symm.trans (hikm_eq.trans hikm_w_def)
    have hparts := Symbolic.Swarm.COMPOSED.CompTermAlgebra.pqxdhIkm_inj_parts hikm_eq'
    have hdh2_eq := hparts.2.1
    have hdh3_eq := hparts.2.2.1
    have hspk_eq : spkSk' = w.spk := Classical.byContradiction fun hne_spk => by
      obtain ⟨hek₁, hek₂⟩ := Symbolic.Swarm.COMPOSED.CompTermAlgebra.dh_eq_of_sk_ne hne_spk hdh3_eq
      rw [hek₁, hek₂] at hdh2_eq
      rcases Symbolic.Swarm.COMPOSED.CompTermAlgebra.dh_eq_dh_dhPk_cases hdh2_eq with ⟨h1', _⟩ | ⟨_, h2'⟩
      · exact hne_spk (Symbolic.Swarm.COMPOSED.CompTermAlgebra.dhPk_inj h1').symm
      · exact hne_ik_spk h2'
    subst hspk_eq
    have hx_eq : DY.X25519.normalizeX25519Key ek' = DY.X25519.normalizeX25519Key w.ek :=
      Symbolic.Swarm.COMPOSED.CompRatchet.dh_right_inj hdh3_eq
    have hek_eq : ek' = w.ek := by
      rw [← Symbolic.Swarm.COMPOSED.CompTermAlgebra.x25519Key_of_isCanonicalKey hcan',
          ← Symbolic.Swarm.COMPOSED.CompTermAlgebra.x25519Key_of_isCanonicalKey w.hcan, hx_eq]
    subst hek_eq
    exact hfresh w.ek (mem_bobDoneLrBaseKeysKg_of_eventLoggedAt_rn hevB (hpqpk_eq.trans (congrArg _ hw_lr))) hγ_ek
  · simp only [h1, ↓reduceIte, hpq_eq] at hfresh
    exact hfresh (hpqpk_eq ▸ mem_bobDonePqPksKg_of_eventLoggedAt_rn hevB)

/-- Multi-key KEM shared-secret concretization under `GhostAndSemMatchKeygenSetup` and
`¬ KyberMismatchOnKeygen` (valid for all `1 + ks.nB` Bob Kyber pre-keys). -/
private theorem gamma_bobKemShare_kg_rn {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {p : PreKeyFields}
    {x : DY.Libsignal.Composed.Refinement.Keygen.PreKeyRepKg}
    {kid : BitVec 32} {pqskTerm : DY.Bytes} {seed ct_wire : HwBytes}
    (hsetup : DY.Libsignal.Composed.Refinement.Keygen.GhostAndSemMatchKeygenSetup interp kyber1024KeyPair ks S g)
    (hnkm : ¬ DY.Libsignal.Composed.Refinement.Keygen.KyberMismatchOnKeygen interp kyber1024KeyPair ks S g p x)
    (hkid : p.kyberPreKeyId = some kid) (hpqT : bobPqskTerm? ks kid = some pqskTerm)
    (hseed : keygenKyberSeed? ks.coinsB ks.nB kid = some seed) (hseed_mem : seed ∈ allKeygenKemSeeds ks)
    (hγ_pq : gamma interp S g pqskTerm = seed) (hct_p : p.kyberCiphertext = some (kyberKey ct_wire))
    (hct_len : ct_wire.length = 1568) (hct_x : gamma interp S g x.ct = ct_wire) :
    gamma interp S g ((errToOption (DY.PQKem.kemDecap pqskTerm x.ct)).getD (DY.PQKem.kemRejKey pqskTerm x.ct)) =
    (interp kyberDecapsSymbol [(kyber1024KeyPair seed).2, ct_wire]).getD [] := by
  have hpk_gamma : gamma interp S g (DY.PQKem.kemPk pqskTerm) = (kyber1024KeyPair seed).1 := by
    rw [Symbolic.Proofs.Keygen.SlotEnv.gamma_kemPk_kg, hγ_pq]
    exact (hsetup.2 seed hseed_mem).1
  cases hdec : errToOption (DY.PQKem.kemDecap pqskTerm x.ct) with
  | none =>
    dsimp only [Option.getD]
    rw [Symbolic.Proofs.Keygen.SemFix.gamma_kemRejKey_seed64, hγ_pq, hct_x]
    exact (hsetup.2 seed hseed_mem).2 ct_wire hct_len
  | some ss =>
    dsimp only [Option.getD]
    obtain ⟨eTerm, hct_eq, hss_eq⟩ := errToOption_kemDecap_eq_some_iff.mp hdec
    have hct_gamma : (if (gamma interp S g eTerm).length = 32 then
          ((interp kyberEncapsSymbol [(kyber1024KeyPair seed).1, gamma interp S g eTerm]).getD []).take 1568
         else []) = ct_wire := by
      rw [← hct_x, hct_eq, Symbolic.Swarm.CREF.Stage1Kyber.gamma_kemEncap_fst, hpk_gamma]
    have hss_gamma : gamma interp S g ss = if (gamma interp S g eTerm).length = 32 then
          ((interp kyberEncapsSymbol [(kyber1024KeyPair seed).1, gamma interp S g eTerm]).getD []).drop 1568
        else [] := by
      rw [hss_eq, Symbolic.Swarm.CREF.Stage1Kyber.gamma_kemEncap_snd, hpk_gamma]
    have he_len : (gamma interp S g eTerm).length = 32 := by
      by_cases h32 : (gamma interp S g eTerm).length = 32
      · exact h32
      · simp only [h32, ↓reduceIte] at hct_gamma
        rw [← hct_gamma] at hct_len
        simp at hct_len
    simp only [he_len, ↓reduceIte] at hct_gamma hss_gamma
    cases henc : interp kyberEncapsSymbol [(kyber1024KeyPair seed).1, gamma interp S g eTerm] with
    | none =>
      rw [henc] at hct_gamma
      simp only [Option.getD_none, List.take_nil] at hct_gamma
      rw [← hct_gamma] at hct_len; simp at hct_len
    | some out =>
      rw [henc, Option.getD_some] at hct_gamma hss_gamma
      have hdec_eq : interp kyberDecapsSymbol [(kyber1024KeyPair seed).2, ct_wire] = some (out.drop 1568) := by
        by_contra hne
        exact hnkm ⟨kid, pqskTerm, seed, eTerm, ct_wire, out.drop 1568, hkid, hpqT, hseed,
          hct_eq, he_len, hct_p, by rw [henc]; simp [hct_gamma], hne⟩
      rw [hdec_eq]
      dsimp only
      exact hss_gamma

private theorem stateRel_of_fields_kg_rn {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {st : TRState}
    {s : CryptoGames.LibsignalSessionApi.Session (List (BitVec 8))}
    {st0 : SessionState HwBytes} {sc : CryptoGames.LibsignalSession.SenderChain} (hs : s.state = st0)
    (hver : st0.sessionVersion = 4#32) (hpn : st.pn = 0) (hns : st.ns = 0) (hrecv : st.recv = [])
    (hpc : st0.previousCounter = 0) (hrc : st0.receiverChains = []) (hsc : st0.senderChain = some sc)
    (hck_idx : sc.chainKey.index = 0#32) (hloc : st0.localIdentity.serialize =
      serializedKey ((gamma interp S g st.myIk).drop 1))
    (hrem : (st0.remoteIdentity.map IdentityKey.serialize).getD [] =
      serializedKey ((gamma interp S g st.peerIk).drop 1))
    (hrk : keyToBytes32 st0.rootKey = gamma interp S g st.rk) (hpub : sc.ratchetKey.publicKey.serialize =
      serializedKey ((interp x25519PublicKeySymbol [clamp (gamma interp S g st.dhs)]).getD []))
    (hpriv : sc.ratchetKey.privateKey.bytes.toList = clamp (gamma interp S g st.dhs))
    (hck : keyToBytes32 sc.chainKey.key = gamma interp S g st.cks)
    (hpq : st0.pqRatchetState = gamma interp S g st.spqr) :
    StateRel interp S g st (sessionToRecordRec s) := by
  refine ⟨rfl, ?_⟩
  unfold sessionToRecordRec Symbolic.Swarm.CREF.TR.eraseSkipped Symbolic.Swarm.CREF.TR.eraseUnmodelled sessionOf
    sessionToSessionRec
    Swarm.Phase0WholeFunctionBridge.senderChainToChainRec
  rw [hs, hver, hpn, hns, hrecv, hpc, hrc, hsc, hloc, hrem, hrk, hpq]
  dsimp only [Option.map_some, List.map_nil]
  rw [hpub, hpriv, hck_idx, hck]
  rfl

/-- Multi-key, zero-`ProtocolSetupWF` initial `StateRel` on `bobInitSt` for `r = syntheticSetupKg_rn`. -/
private theorem rpkT1_rel0_kg_rn {interp' : ExternInterpretation}
    (hEq : DY.Libsignal.Refinement.ExternCryptoLawsHold interp')
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {kseed : HwBytes} {opkSec? : Option HwBytes}
    {S : OpaqueSymbolSemantics} (hInit : S.init = spqrInitOf interp')
    {g : Ghost} {tr : ExecTrace} {kh : BobKeyHandles} {regA : Nat}
    {mh : PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (w : BobStartOk tr ks.bob ks.alice kh regA mh pqIdx spqrMsgIdx) {p : PreKeyFields} {ct_wire : HwBytes}
    (hikB_eq : w.ikB = randTerm 5 32) (hspk_eq : w.spk = randTerm 10 32) (hikA_eq : w.ikAPk = DY.DiffieHellman.dhPk (randTerm 0 32))
    (hγ_ikA : gamma interp' S g (randTerm 0 32) = keygenIkSec ks.coinsA)
    (hγ_ikB : gamma interp' S g (randTerm 5 32) = keygenIkSec ks.coinsB)
    (hγ_spk : gamma interp' S g (randTerm 10 32) = keygenSpkSec ks.coinsB)
    (hspk_len : (keygenSpkSec ks.coinsB).length = 32) (hγ_ek : gamma interp' S g w.ek = ekBytes p)
    (hγ_opk : Option.map (gamma interp' S g) (w.opk.map (DY.Libsignal.PQXDH.agree w.ek ·)) =
      p.preKeyId.map (fun _ => dhAgreeBytes interp' (secretBytes (syntheticSetupKg_rn ks kseed opkSec?) 6) (ekBytes p)))
    (hγ_kem : gamma interp' S g ((errToOption (DY.PQKem.kemDecap w.pqsk w.ct)).getD (DY.PQKem.kemRejKey w.pqsk w.ct)) =
      (kyberDecapsBytes interp' (syntheticSetupKg_rn ks kseed opkSec?) ct_wire).getD [])
    (hct_p : p.kyberCiphertext = some (kyberKey ct_wire))
    (s : CryptoGames.LibsignalSessionApi.Session (List (BitVec 8)))
    (hinv : AcceptSt0ModelInvs interp' (syntheticSetupKg_rn ks kseed opkSec?) p s.state) :
    StateRel interp' S g (bobInitSt ks.alice w.out.ikB w.out.ikA w.out.keys w.out.spkSk w.msg.ratchetKey)
      (sessionToRecordRec (rpkSessionNorm (rpkSpkPub interp' (syntheticSetupKg_rn ks kseed opkSec?)) s)) := by
  let r := syntheticSetupKg_rn ks kseed opkSec?
  let sN := rpkSessionNorm (rpkSpkPub interp' r) s
  obtain ⟨ct_wire', hst0_ver, hst0_rc, hct_eq, _, _, _, hik_eq, hloc_eq, hst0_rk, ⟨pubKp, hst0_sc⟩, hst0_pq⟩ :=
    Symbolic.Swarm.CREF.CliPure.rpkN_acceptSt0ModelInvs_norm (rpkSpkPub interp' r) hinv
  have : ct_wire' = ct_wire := by rw [hct_p] at hct_eq; exact (List.cons.inj (Option.some.inj hct_eq)).2.symm
  subst this
  have hsec := syntheticSetupKg_rn_secretBytes ks hwf kseed opkSec?
  have hkeys_eq : w.keys = DY.Libsignal.PQXDH.pqxdhKdf (pqxdhIkm
      (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
      (DY.Libsignal.PQXDH.agree w.ek (randTerm 5 32)) (DY.Libsignal.PQXDH.agree w.ek (randTerm 10 32))
      (w.opk.map (DY.Libsignal.PQXDH.agree w.ek ·)) ((errToOption (DY.PQKem.kemDecap w.pqsk w.ct)).getD (DY.PQKem.kemRejKey w.pqsk w.ct))) := by
    have hag := w.hagree; unfold DY.Libsignal.PQXDH.bobAgreement at hag; simp only [Pure.pure, Option.some.injEq] at hag
    rw [hikB_eq, hspk_eq, hikA_eq] at hag; exact hag.symm
  have hγ_ikAPk : gamma interp' S g (DY.DiffieHellman.dhPk (randTerm 0 32)) = pubBytes interp' (secretBytes r 0) := by
    rw [Symbolic.Proofs.Keygen.SlotEnv.gamma_dhPk_kg, hγ_ikA, hsec.1]
  have hikm_gamma : gamma interp' S g (pqxdhIkm (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
        (DY.Libsignal.PQXDH.agree w.ek (randTerm 5 32)) (DY.Libsignal.PQXDH.agree w.ek (randTerm 10 32))
        (w.opk.map (DY.Libsignal.PQXDH.agree w.ek ·)) ((errToOption (DY.PQKem.kemDecap w.pqsk w.ct)).getD (DY.PQKem.kemRejKey w.pqsk w.ct))) =
      Symbolic.Swarm.CREF.TR.pqxdhIkmBytes (dhAgreeBytes interp' (secretBytes r 2) (pubBytes interp' (secretBytes r 0)))
        (dhAgreeBytes interp' (secretBytes r 1) (ekBytes p))
        (dhAgreeBytes interp' (secretBytes r 2) (ekBytes p))
        (p.preKeyId.map fun _ => dhAgreeBytes interp' (secretBytes r 6) (ekBytes p))
        ((kyberDecapsBytes interp' r ct_wire').getD []) := by
    rw [Symbolic.Swarm.CREF.TR.gamma_pqxdhIkm, hγ_opk, gamma_agree interp' hEq,
      gamma_agree interp' hEq, gamma_agree interp' hEq,
      hγ_ikAPk, hγ_ikB, hγ_spk, ← hsec.2.1, ← hsec.2.2.1, hγ_ek, hγ_kem]; rfl
  obtain ⟨hrk_gamma, hck_gamma, hpqr_gamma⟩ := by
    have hk := Symbolic.Swarm.CREF.TR.gamma_pqxdhKdf interp' S g (pqxdhIkm
      (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
      (DY.Libsignal.PQXDH.agree w.ek (randTerm 5 32)) (DY.Libsignal.PQXDH.agree w.ek (randTerm 10 32))
      (w.opk.map (DY.Libsignal.PQXDH.agree w.ek ·)) ((errToOption (DY.PQKem.kemDecap w.pqsk w.ct)).getD (DY.PQKem.kemRejKey w.pqsk w.ct)))
    rw [← hkeys_eq, hikm_gamma] at hk; exact hk
  rw [← hck_gamma] at hst0_sc
  have hofFn_toList : ∀ (l : HwBytes), l.length = 32 → (List.Vector.ofFn (n := 32) (fun i => l.getD i.val 0#8)).toList = l := fun l hl =>
    List.ext_getElem (by simp [hl]) fun n _ h2 => by
      simp only [List.Vector.toList_ofFn, List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  have hid_ser_ofFn : ∀ b : HwBytes, (pubBytes interp' b).length = 32 →
      (IdentityKey.mk ⟨List.Vector.ofFn (fun i : Fin 32 => (pubBytes interp' b).getD i.val 0#8)⟩).serialize =
      serializedKey ((ecKey (pubBytes interp' b)).drop 1) := fun b hb => by
    unfold IdentityKey.serialize CryptoGames.LibsignalSession.PublicKey.serialize serializedKey ecKey; rw [hofFn_toList _ hb]; rfl
  have hpub_ser : pubKp.serialize = serializedKey ((interp' x25519PublicKeySymbol [clamp (gamma interp' S g w.out.spkSk)]).getD []) := by
    have hpk_eq : pubKp = rpkSpkPub interp' r := by
      have hsc_def : sN.state.senderChain = s.state.senderChain.map (fun sc => { sc with ratchetKey := { sc.ratchetKey with publicKey := rpkSpkPub interp' r } }) := rfl
      rw [hst0_sc] at hsc_def; cases hs0 : s.state.senderChain with
      | none => rw [hs0] at hsc_def; cases hsc_def
      | some sc0 => rw [hs0, Option.map_some] at hsc_def; exact congrArg (fun sc => sc.ratchetKey.publicKey) (Option.some.inj hsc_def)
    rw [hpk_eq, Symbolic.Swarm.CREF.CliPure.rpkSpkPub_serialize hEq r]
    show _ = serializedKey ((interp' x25519PublicKeySymbol [clamp (gamma interp' S g w.spk)]).getD [])
    rw [hspk_eq, hγ_spk, hsec.2.2.1]
  exact stateRel_of_fields_kg_rn (s := sN) (st0 := sN.state) rfl hst0_ver rfl rfl rfl rfl hst0_rc hst0_sc rfl
    (by dsimp only [bobInitSt, Symbolic.Swarm.CREF.BobStartOk.out, bobOut]
        rw [hloc_eq, hikB_eq, gamma_serializedIk, Symbolic.Proofs.Keygen.SlotEnv.gamma_dhPk_kg, hγ_ikB, ← hsec.2.1]
        exact hid_ser_ofFn _ (hEq.x25519_public_key_length _))
    (by dsimp only [bobInitSt, Symbolic.Swarm.CREF.BobStartOk.out, bobOut]
        rw [hik_eq, Option.map_some, Option.getD_some, hikA_eq, gamma_serializedIk, hγ_ikAPk]
        exact hid_ser_ofFn _ (hEq.x25519_public_key_length _))
    (by rw [hst0_rk, ← hrk_gamma, Proofs.libsignal.RngG.CliPure.DecCrypto.keyToBytes32_bytesToKey32_of_length_eq_32 _ (by rw [hrk_gamma]; exact length_hmacWith _ _ _)]; rfl)
    hpub_ser
    (by rw [hofFn_toList _ (by unfold clamp; simp [hsec.2.2.1, hspk_len])]
        show clamp (secretBytes r 2) = clamp (gamma interp' S g w.spk)
        rw [hspk_eq, hγ_spk, hsec.2.2.1])
    (Proofs.libsignal.RngG.CliPure.DecCrypto.keyToBytes32_bytesToKey32_of_length_eq_32 _ (by rw [hck_gamma]; exact length_hmacWith _ _ _))
    (by dsimp only [bobInitSt, Symbolic.Swarm.CREF.BobStartOk.out, bobOut]
        rw [hst0_pq, ← hpqr_gamma, Symbolic.Swarm.CREF.CliPure.gamma_spqrInit_aux, Symbolic.Swarm.CREF.CliPure.gamma_spqrParams_b2a_aux, hInit])

private theorem rpkT1_core_tr_rn {interp' : ExternInterpretation}
    {r : DY.Libsignal.Composed.Refinement.ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hEq : DY.Libsignal.Refinement.ExternCryptoLawsHold interp')
    {p : PreKeyFields} {d pt : HwBytes} {sm : StateAndMessage} (hD : AcceptTieD interp' r p d pt sm)
    {tr : ExecTrace} {a : Participant} {kh : BobKeyHandles} {regA : Nat}
    {mh : PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (w : BobStartOk tr r.bob a kh regA mh pqIdx spqrMsgIdx) (hreach : tr.Reachable reachability)
    (hrel0 : ∀ s : CryptoGames.LibsignalSessionApi.Session (List (BitVec 8)), AcceptSt0ModelInvs interp' r p s.state →
      StateRel interp' S g (bobInitSt a w.out.ikB w.out.ikA w.out.keys w.out.spkSk w.msg.ratchetKey)
        (sessionToRecordRec (rpkSessionNorm (rpkSpkPub interp' r) s)))
    (hRkLen : (gamma interp' S g w.keys.rk).length = 32) (hDhsLen : (gamma interp' S g w.spk).length = 32)
    (hTheir : p.inner.senderRatchetKey = ⟨DY.Libsignal.TripleRatchet.Refinement.vec32 (gamma interp' S g w.msg.ratchetKey)⟩)
    (hPkLen : (gamma interp' S g w.msg.ratchetKey).length = 32) (hRng : g.σ tr.length 32 = d) (hdLen : d.length = 32)
    (hCtr : UInt32.ofBitVec p.inner.counter = w.msg.counter)
    (hSpqr : ∀ (st0 : SessionState HwBytes) (newPqr : HwBytes) (key : CryptoGames.HKDF.Salt), AcceptSt0ModelInvs interp' r p st0 →
      (pureSpqrEmptyAsNone (sha256CompressFunction interp')
        (mlkemOf interp') (hmacFnOf interp')).recv st0.pqRatchetState p.inner.pqRatchet = Except.ok (newPqr, key) →
      gamma interp' S g w.spqr' = newPqr)
    (hfresh : ∀ j < w.msg.counter.toNat, DY.Libsignal.TripleRatchet.receiverKeyUsedB tr ((rpkR_finalSt w).sessionInfo r.bob)
      (DY.Libsignal.TripleRatchet.kdfCk (chainKeyAt (bobRatchetedChain w.out.keys w.msg.ratchetKey w.out.spkSk).chainKey j)).2 (UInt32.ofNat j) 2 = false) :
    Symbolic.Swarm.CREF.RpkRecRel interp' S g (bobStartTr tr r.bob a w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m) r.bob (rpkR_finalSt w) sm.state := by
  obtain ⟨st0, st', _, ⟨_, f248, _, hbin, hsm⟩, hinv, _, hdec⟩ := hD
  have hrc0 : st0.receiverChains = [] := by obtain ⟨_, _, h, -⟩ := hinv; exact h
  obtain ⟨_, tr_out, _, hTr, hSt2⟩ := Proofs.libsignal.RngG.R3.tryDecryptWithStateW_ok_inv hdec
  obtain ⟨_, _, r2, _, newPqrState, pqrKey, hEnsure, hConsume, hspqr, hMac, _, hTrOut⟩ := Proofs.libsignal.RngG.R3.tripleRatchet_decryptW_ok_inv hTr
  have hst' : st' = { st0 with rootKey := r2.rootKey, previousCounter := r2.previousCounter, senderChain := r2.senderChain, receiverChains := r2.receiverChains, pqRatchetState := newPqrState, pendingPreKey := false } := by rw [hSt2, hTrOut]
  have ⟨ck, ck_adv, ck_next, r1, r_adv, hFind, hDh, hNotLt, hJump, hAdv, hNext, hSet⟩ :
      ∃ ck ck_adv ck_next r1 r_adv, (Proofs.libsignal.RngG.R3.ratchetStateOf st0).findReceiverChainKey p.inner.senderRatchetKey = .ok none ∧
        exec (CryptoGames.LibsignalSession.RatchetState.dhRatchetStep (Proofs.libsignal.Hooks2.cryptoOf' interp') p.inner.senderRatchetKey (Symbolic.Swarm.CREF.CliPure.RpkCli.pureCoinsOf d)) (Proofs.libsignal.RngG.R3.ratchetStateOf st0) = (.ok ck, r1) ∧
        ¬ (p.inner.counter < ck.index) ∧ (p.inner.counter - ck.index).toNat ≤ CryptoGames.LibsignalSession.maxForwardJumps ∧
        exec (CryptoGames.LibsignalSession.RatchetState.advanceChain (sha256CompressFunction interp') p.inner.senderRatchetKey p.inner.counter (p.inner.counter - ck.index).toNat ck) r1 = (.ok ck_adv, r_adv) ∧
        ck_adv.nextChainKey (sha256CompressFunction interp') = .ok ck_next ∧
        exec (CryptoGames.LibsignalSession.RatchetState.setReceiverChainKey p.inner.senderRatchetKey ck_next) r_adv = (.ok (), r2) := by
    cases Proofs.libsignal.RngG.R3.decryptOkBranch_of_ensure_consume hEnsure hConsume hMac with
    | skipped _ hFind _ _ _ => obtain ⟨_, _, _, hrc', _, _⟩ := Proofs.libsignal.RngG.CliPure.R3.findReceiverChainKey_ok_some _ _ _ hFind; have hm := List.mem_of_getElem? hrc'; rw [hrc0] at hm; cases hm
    | existing _ _ _ _ hFind _ _ _ _ _ _ _ => obtain ⟨_, _, _, hrc', _, _⟩ := Proofs.libsignal.RngG.CliPure.R3.findReceiverChainKey_ok_some _ _ _ hFind; have hm := List.mem_of_getElem? hrc'; rw [hrc0] at hm; cases hm
    | ratchet ck ck_adv ck_next r1 r_adv hFind hDh hNotLt hJump hAdv hNext hSet _ _ =>
      obtain ⟨_, _, _, _, _, _, _, hr1_eq⟩ := Proofs.libsignal.RngG.R3.dhRatchetStep_ok_inv hDh
      exact ⟨ck, ck_adv, ck_next, r1, r_adv, hFind, hDh, hNotLt, by rw [hr1_eq] at hJump; omega, hAdv, hNext, hSet⟩
  let s0 : CryptoGames.LibsignalSessionApi.Session (List (BitVec 8)) :=
    { state := st0, pendingPreKey := none, pendingKyberPreKey := none, aliceBaseKey := p.baseKey.take 33, remoteRegistrationId := f248, localRegistrationId := r.regIdB }
  have h := Symbolic.Swarm.CREF.CliPure.RpkDHa.rpkD_stateRel_and_consumeMessageKey_of_dhRatchetStep interp' S g hEq
    (s := s0) (P := rpkSpkPub interp' r) (hrel := hrel0 s0 hinv) (hRkLen := hRkLen) (hDhsLen := hDhsLen)
    (hCkLens := by intro c hc; simp [bobInitSt] at hc) (hTheir := hTheir) (hPkLen := hPkLen) (hRng := hRng) (hRngLen := hdLen)
    (hspqr' := hSpqr st0 newPqrState pqrKey hinv hspqr) (hFindNone := hFind) (hStep := hDh) (hNotLt := hNotLt) (hJump := hJump) (hAdv := hAdv) (hNext := hNext) (hSet := hSet)
  rw [Symbolic.Swarm.CREF.CliPure.rpkT1_trDh_bobInitSt] at h; dsimp only at h
  obtain ⟨-, mks', seed, c', hcons, -, -, -, -, -, -, -, hRel, hRcMem, hMks'⟩ := h
  rw [hCtr] at hcons; have hc2 := Prod.mk.inj (Option.some.inj (hcons.symm.trans w.hcons)); obtain ⟨rfl, rfl⟩ := hc2
  let s1 := bobNewSession st' (p.baseKey.take 33) f248 r.regIdB
  have hs1_eq : s1 = { s0 with state := { s0.state with rootKey := r2.rootKey, previousCounter := r2.previousCounter, senderChain := r2.senderChain, receiverChains := r2.receiverChains, pqRatchetState := newPqrState, pendingPreKey := false }, pendingPreKey := none, pendingKyberPreKey := none } := by
    dsimp only [s1, bobNewSession, s0]; rw [hst']
  refine ⟨sessionToRecordRec s1, Symbolic.Swarm.CREF.CliPure.rpkT1_recordBytes_of_binSessionInv hbin hsm, by rw [hs1_eq]; exact hRel, fun c hc k hk => ?_,
    Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.nodup_and_lt_of_dhRatchetStep_tr (s := s0) (s' := s1) hFind hDh hNotLt hAdv hNext hSet
      (congrArg (fun x => x.state.receiverChains) hs1_eq) (by refine ⟨?_, ?_, ?_⟩ <;> simp [s0, hrc0, sessionToRecordRec, sessionToSessionRec])⟩
  obtain ⟨rc, hrc, rfl⟩ := List.mem_map.1 hc
  have hrc_eq : rc = ⟨p.inner.senderRatchetKey, some ck_next, mks'⟩ := by
    rw [hs1_eq] at hrc
    rcases hRcMem rc hrc with h0 | h1
    · have : rc ∈ st0.receiverChains := h0; rw [hrc0] at this; simp at this
    · exact h1
  subst hrc_eq; obtain ⟨mk, hmk, rfl⟩ := List.mem_map.1 hk; obtain ⟨j, hj, -, hctr, -, hseed, -⟩ := hMks' mk hmk
  have hidx0 : (bobRatchetedChain w.out.keys w.msg.ratchetKey w.out.spkSk).index = 0 := rfl
  have hj' : j < w.msg.counter.toNat := by rw [hCtr, hidx0] at hj; simpa using hj
  have hctr_j : UInt32.ofBitVec mk.counter = UInt32.ofNat j := by rw [hctr, hidx0]; simp
  obtain ⟨hlog, hsk, hrk⟩ := Symbolic.Swarm.CREF.CliPure.rpkRR_skipped_T3 tr hreach r.bob a w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m hj' (hfresh j hj')
  refine ⟨w.msg.ratchetKey, 2, (bobStartPreSkipTr tr r.bob a w.out w.msg w.key).length + w.msg.counter.toNat + 2,
    (bobStartPreSkipTr tr r.bob a w.out w.msg w.key).length + j,
    (DY.Libsignal.TripleRatchet.kdfCk (chainKeyAt (bobRatchetedChain w.out.keys w.msg.ratchetKey w.out.spkSk).chainKey j)).2,
    by rw [hctr_j]; exact hlog, by rw [hsk]; rfl,
    by rw [hctr_j]
       change (!DY.Libsignal.TripleRatchet.receiverKeyUsedB _ ((bobRatchetedSt a w.out.ikB w.out.ikA w.out.keys w.out.spkSk w.msg.ratchetKey (randTerm tr.length 32)).sessionInfo r.bob) _ _ _) = true
       rw [hrk]; rfl, hseed.symm,
    by show p.inner.senderRatchetKey.serialize = _; rw [hTheir]; unfold CryptoGames.LibsignalSession.PublicKey.serialize serializedKey; congr 1; exact Proofs.libsignal.RngG.CliPure.DecCrypto.vec32_toList_of_length_eq_32 _ hPkLen,
    by dsimp only [rpkR_finalSt, bobRatchetedSt, bobRatchetedChain, setRecvChain, findRecvChain, List.map]
       by_cases h : (w.msg.ratchetKey == w.c'.ratchetKey) = true
       · have heq := (beq_iff_eq.mp h).symm; simp [heq]
       · simp [h]⟩

private theorem trKeyShape_rpkR_finalSt_rn {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {b a : Participant} {kh : BobKeyHandles} {regA : Nat}
    {mh : PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32} (w : BobStartOk tr b a kh regA mh pqIdx spqrMsgIdx)
    (hdhs : (gamma interp S g (randTerm tr.length 32)).length = 32) :
    Symbolic.Swarm.CREF.TR.TRKeyShape interp S g (rpkR_finalSt w) := by
  refine ⟨hdhs, ?_, ?_, ?_⟩
  · dsimp only [rpkR_finalSt, bobRatchetedSt]
    unfold DY.Libsignal.TripleRatchet.createChain DY.X25519.agree
      DY.Libsignal.TripleRatchet.kdfRk DY.Libsignal.TripleRatchet.hkdfBlock1
      DY.Libsignal.TripleRatchet.hkdfBlock2
    dsimp only; rw [Symbolic.Swarm.CREF.TR.gamma_hmac]; exact length_hmacWith _ _ _
  · dsimp only [rpkR_finalSt, bobRatchetedSt]
    rw [gamma_serializedIk]; rfl
  · dsimp only [rpkR_finalSt, bobRatchetedSt]
    rw [gamma_serializedIk]; rfl

private theorem rpkR_final_current_tr_rn {tr : ExecTrace} {b a : Participant} {kh : BobKeyHandles} {regA : Nat}
    {mh : PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32} (w : BobStartOk tr b a kh regA mh pqIdx spqrMsgIdx) :
    let tr' := bobStartTr tr b a w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m
    ∃ stateIdx, ((getLocalState b stateIdx : Traceful TRState).run tr').1 = some (rpkR_finalSt w) ∧
      isCurrentSnapshot tr' stateIdx = true := by
  intro tr'
  obtain ⟨tr₀, htr⟩ := Symbolic.Swarm.CREF.rpkR_bobStartTr_last w
  refine ⟨tr₀.length, ?_, ?_⟩
  · rw [show tr' = tr₀.append (Symbolic.Swarm.COMPOSED.CompTrace.TRStE b (rpkR_finalSt w)) from htr]
    exact Symbolic.Swarm.CREF.TR.RecvDec.getLocalState_append_stEntry_at_length tr₀ b (rpkR_finalSt w)
  · rw [show tr' = tr₀.append (Symbolic.Swarm.COMPOSED.CompTrace.TRStE b (rpkR_finalSt w)) from htr]
    exact Symbolic.Swarm.CREF.TR.RecvDec.isCurrentSnapshot_append_stEntry_at_length tr₀ b (rpkR_finalSt w)

private theorem bobStartTr_roleSnapshots_rn {ks : KeygenSetup} (hne : ks.alice ≠ ks.bob)
    {tr : ExecTrace} {a : Participant} {kh : BobKeyHandles} {regA : Nat}
    {mh : PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (w : BobStartOk tr ks.bob a kh regA mh pqIdx spqrMsgIdx) (hrole : RoleSnapshotsKg ks tr) :
    RoleSnapshotsKg ks (bobStartTr tr ks.bob a w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m) := by
  intro p st i hat
  rcases rpkBH_trStateStoredAt_bobStartTr w hat with ⟨_, hat0⟩ | ⟨_, rfl, rfl⟩
  · exact hrole p st i hat0
  · exact (decide_eq_false (Ne.symm hne)).symm

private theorem bobStartTr_nsBound_rn {tr : ExecTrace} {b a : Participant} {kh : BobKeyHandles} {regA : Nat}
    {mh : PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32} {sent : List HwBytes}
    (w : BobStartOk tr b a kh regA mh pqIdx spqrMsgIdx) (hns : Symbolic.Proofs.Keygen.SlotEnv.TRNsBoundKg tr sent) :
    Symbolic.Proofs.Keygen.SlotEnv.TRNsBoundKg (bobStartTr tr b a w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m)
      sent := by
  intro p stateIdx st hget
  rw [getLocalState_tr_fst] at hget
  rcases hat : ((bobStartTr tr b a w.out w.msg w.c' w.spqr' w.key w.seed
      w.pqSalt w.m).at? stateIdx : Option TRStEntry) with _ | ⟨⟨q, st'⟩⟩
  · rw [hat] at hget; cases hget
  · rw [hat] at hget; dsimp only at hget
    split_ifs at hget with hqp
    · injection hget with hst_eq; subst hqp hst_eq
      rcases rpkBH_trStateStoredAt_bobStartTr w hat with ⟨_, hat0⟩ | ⟨_, _, rfl⟩
      · exact hns q stateIdx st' (by
          rw [getLocalState_tr_fst, hat0]; simp)
      · exact Nat.zero_le _

private theorem bobStartTr_frame_rn {tr : ExecTrace} {b a : Participant} {kh : BobKeyHandles} {regA : Nat}
    {mh : PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32} (w : BobStartOk tr b a kh regA mh pqIdx spqrMsgIdx) :
    Symbolic.Swarm.CREF.CliPure.b2Frame b tr
      (bobStartTr tr b a w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m) := by
  have h1 := Symbolic.Swarm.CREF.CliPure.b2_next_bobStart (m := DY.Libsignal.Composed.Refinement.Move.bobStart b a kh regA mh pqIdx spqrMsgIdx 0)
    (Symbolic.Swarm.CREF.CliPure.b2FrameFx b tr) rfl (Symbolic.Swarm.CREF.CliPure.b2Frame_refl b tr)
  rwa [w.next_eq 0] at h1

private theorem bobStartTr_recordEntryInv_other_rn {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {b a p : Participant} {kh : BobKeyHandles} {regA : Nat}
    {mh : PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32} {bs : HwBytes} (hp : p ≠ b)
    (w : BobStartOk tr b a kh regA mh pqIdx spqrMsgIdx) (hrec : RecordEntryInvKg interp S g tr p bs) :
    RecordEntryInvKg interp S g (bobStartTr tr b a w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m) p bs := by
  have hf := bobStartTr_frame_rn w
  obtain ⟨rec, st, stateIdx, hb, hget, hcur, hrel, hsk, hks, hnd⟩ := hrec
  refine ⟨rec, st, stateIdx, hb, Symbolic.Swarm.CREF.CliPure.b2Frame_getLocalState hf hget,
    Symbolic.Swarm.CREF.CliPure.b2Frame_isCurrentSnapshot hf hp hget hcur, hrel, ?_, hks, hnd⟩
  intro c hc k hk
  obtain ⟨pk, rIdx, srcIdx, skIdx, seed, hlog, hsu, hru, hgam, hsrk, hfind⟩ := hsk c hc k hk
  exact ⟨pk, rIdx, srcIdx, skIdx, seed, Symbolic.Swarm.CREF.CliPure.b2Frame_eventLoggedAt hf hlog,
    Symbolic.Swarm.CREF.CliPure.b2Frame_skippedKeyUsedB hf hsu,
    Symbolic.Swarm.CREF.CliPure.b2Frame_receiverKeyUsedB hf hp hru, hgam, hsrk, hfind⟩

private theorem bobStartTr_recordCanon_alice_rn {interp : ExternInterpretation} {ks : KeygenSetup}
    (hne : ks.alice ≠ ks.bob) {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace}
    {kh : BobKeyHandles} {regA : Nat} {mh : PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    {initIds : Option BundlePreKeyIdsKg} {bs : HwBytes} (hreach : tr.Reachable reachability)
    (w : BobStartOk tr ks.bob ks.alice kh regA mh pqIdx spqrMsgIdx)
    (hcan : Symbolic.Proofs.Keygen.SlotEnv.RecordCanonOrPendingKg interp ks S g tr initIds ks.alice bs) :
    Symbolic.Proofs.Keygen.SlotEnv.RecordCanonOrPendingKg interp ks S g
      (bobStartTr tr ks.bob ks.alice w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m)
      initIds ks.alice bs := by
  let tr' := bobStartTr tr ks.bob ks.alice w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m
  have hf := bobStartTr_frame_rn w
  have hv := Symbolic.Proofs.Swarm.UA.PendingPreKey.handshakeSessionValid_reachable hreach
  rcases hcan with ⟨hsteady, hnone⟩ | ⟨_, hpend⟩ | harch
  · left
    refine ⟨hsteady, fun st stateIdx hget hcur => ?_⟩
    rw [getLocalState_tr_fst] at hget
    rcases hat : (tr'.at? stateIdx : Option TRStEntry) with _ | ⟨⟨q, st'⟩⟩
    · rw [hat] at hget; cases hget
    · rw [hat] at hget; dsimp only at hget
      split_ifs at hget with hqa
      · injection hget with hst_eq; subst hqa hst_eq
        rcases rpkBH_trStateStoredAt_bobStartTr w hat with ⟨hlt, hat0⟩ | ⟨_, hab, _⟩
        · have hget0 : ((getLocalState ks.alice stateIdx : Traceful TRState).run tr).1 = some st' := by
            rw [getLocalState_tr_fst, hat0]; simp
          have hcur0 : isCurrentSnapshot tr stateIdx = true := by
            simp only [DY.Libsignal.TripleRatchet.isCurrentSnapshot_eq_at?] at hcur ⊢
            rw [hat0]; rw [hat] at hcur; dsimp only at hcur ⊢
            rw [List.all_eq_true] at hcur ⊢
            intro j hj
            rw [List.mem_range'_1] at hj
            have hj' : j ∈ List.range' (stateIdx + 1) (tr'.length - (stateIdx + 1)) := by
              rw [List.mem_range'_1]
              have hlen := DY.Trace.length_le tr tr' hf.1
              omega
            have hc := hcur j hj'
            rwa [Symbolic.Swarm.CREF.CliPure.b2_at?_lt hf.1 (by omega : j < tr.length)] at hc
          have hppk0 := hnone st' stateIdx hget0 hcur0
          have hnoHs : Symbolic.Proofs.Swarm.UA.PendingPreKey.NoNewHsFrom ks.alice tr.length tr' := by
            have hstep := Symbolic.Proofs.Swarm.UA.PendingPreKey.noNewHs_step (alice := ks.alice)
              (n₀ := tr.length) (tr := tr)
              (s := Step.bobStart ks.bob ks.alice kh regA mh pqIdx spqrMsgIdx)
              ⟨(fun _ _ _ _ h => by cases h),
               (fun _ _ _ _ _ _ h => by injection h with hba; exact hne hba.symm)⟩
              ⟨Nat.le_refl _, fun _ h1 h2 _ _ _ => by omega⟩
            have hnext : (Step.bobStart ks.bob ks.alice kh regA mh pqIdx spqrMsgIdx).next tr = tr' := by
              rw [step_bobStart_next_eq_move_rn, w.next_eq 0]
            rwa [hnext] at hstep
          rw [Symbolic.Proofs.Swarm.UA.PendingPreKey.pendingPreKey_eq_ppkOf hat,
            Symbolic.Proofs.Swarm.UA.PendingPreKey.sessionHasDecrypted_of_le hf.1 (Nat.le_of_lt hlt),
            Symbolic.Proofs.Swarm.UA.PendingPreKey.ppkOf_eq_of_noHs hv hf.1 hnoHs rfl,
            ← Symbolic.Proofs.Swarm.UA.PendingPreKey.pendingPreKey_eq_ppkOf hat0]
          exact hppk0
        · exact False.elim (hne hab)
  · right; left
    obtain ⟨sess, sc, remote, items, kpk, st, stateIdx, ekIdx, ctIdx, ek, ct,
      h1, h2, h3, hget, hcur, hinit, hpeer, hek, hct, hppk, rest⟩ := hpend
    exact ⟨rfl, sess, sc, remote, items, kpk, st, stateIdx, ekIdx, ctIdx, ek, ct,
      h1, h2, h3, Symbolic.Swarm.CREF.CliPure.b2Frame_getLocalState hf hget,
      Symbolic.Swarm.CREF.CliPure.b2Frame_isCurrentSnapshot hf hne hget hcur,
      hinit, hpeer, Symbolic.Swarm.CREF.CliPure.b2Frame_getMessageSentAt hf hek,
      Symbolic.Swarm.CREF.CliPure.b2Frame_getMessageSentAt hf hct,
      Symbolic.Proofs.Swarm.UA.PendingPreKey.pendingPreKey_mono hv hf.1 hppk, rest⟩
  · right; right; exact harch

private theorem bobStartTr_pendingPreKey_bob_none_rn {ks : KeygenSetup} (hne : ks.alice ≠ ks.bob)
    {tr : ExecTrace} {kh : BobKeyHandles} {regA : Nat} {mh : PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (w : BobStartOk tr ks.bob ks.alice kh regA mh pqIdx spqrMsgIdx)
    (hreach' : (bobStartTr tr ks.bob ks.alice w.out w.msg w.c' w.spqr'
      w.key w.seed w.pqSalt w.m).Reachable reachability)
    (hrole' : RoleSnapshotsKg ks (bobStartTr tr ks.bob ks.alice w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m)) :
    let tr' := bobStartTr tr ks.bob ks.alice w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m
    ∀ st stateIdx, ((getLocalState ks.bob stateIdx : Traceful TRState).run tr').1 = some st →
      isCurrentSnapshot tr' stateIdx = true →
      DY.Libsignal.Composed.Refinement.pendingPreKey tr' stateIdx = none := by
  intro tr' st stateIdx hget _
  rw [getLocalState_tr_fst] at hget
  rcases hat : (tr'.at? stateIdx : Option TRStEntry) with _ | ⟨⟨q, st'⟩⟩
  · rw [hat] at hget; cases hget
  · rw [hat] at hget; dsimp only at hget
    split_ifs at hget with hqb
    · injection hget with hst_eq; subst hqb hst_eq
      have hinit : st'.initiator = false := by
        rw [hrole' ks.bob st' stateIdx hat]; exact decide_eq_false (Ne.symm hne)
      exact Symbolic.Proofs.Swarm.UA.PendingPreKey.pendingPreKey_eq_none_of_initiator_false
        (Symbolic.Proofs.Swarm.UA.PendingPreKey.handshakeSessionValid_reachable hreach') hat hinit

private abbrev skippedKeySrcLt_runTraceN_rn := @Symbolic.Proofs.DyWP.TraceWP.skippedKeySrcLt_runTraceN

private theorem bobStartTr_availableStates_rn {ks : KeygenSetup} {tr : ExecTrace} {b a : Participant}
    {kh : BobKeyHandles} {regA : Nat} {mh : PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (hle : setupTraceN ks ≤ tr) (w : BobStartOk tr b a kh regA mh pqIdx spqrMsgIdx) :
    ∀ st ∈ availableStatesKeygen ks (bobStartTr tr b a w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m),
      st ∈ availableStatesKeygen ks tr ∨
      st = rpkR_finalSt w := by
  intro st hst
  unfold availableStatesKeygen DY.Libsignal.Composed.Refinement.Keygen.storedStatesN at hst
  obtain ⟨ls, hls, rfl⟩ := List.mem_map.mp hst
  obtain ⟨i, hi_mem, hi_map⟩ := List.mem_filterMap.mp hls
  unfold DY.ExecTrace.getLocalStateAt at hi_map
  rw [Option.map_eq_some_iff] at hi_map
  obtain ⟨⟨⟨p', st'⟩⟩, hat, rfl⟩ := hi_map
  rcases rpkBH_trStateStoredAt_bobStartTr w hat with ⟨hlt, hat0⟩ | ⟨_, _, rfl⟩
  · left
    unfold availableStatesKeygen DY.Libsignal.Composed.Refinement.Keygen.storedStatesN
    refine List.mem_map.mpr ⟨⟨p', st'⟩, List.mem_filterMap.mpr ⟨i, ?_, ?_⟩, rfl⟩
    · unfold DY.Libsignal.Composed.Refinement.newIndices at hi_mem ⊢
      rw [List.mem_range'_1] at hi_mem ⊢
      have hlen_le := DY.Trace.length_le _ _ hle
      omega
    · unfold DY.ExecTrace.getLocalStateAt; rw [hat0]; rfl
  · exact Or.inr rfl

private theorem bobStartTr_cHist_rn {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {b a : Participant} {kh : BobKeyHandles} {regA : Nat}
    {mh : PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32} (hle : setupTraceN ks ≤ tr)
    (hsrc : Symbolic.Swarm.CREF.CliPure.TR.SkippedKeySrcLt tr) (w : BobStartOk tr b a kh regA mh pqIdx spqrMsgIdx)
    (hch : Symbolic.Proofs.Keygen.SlotEnv.CHistKg interp ks S g tr)
    (hlen : (gamma interp S g w.msg.ratchetKey).length = 32)
    (hlow : DY.X25519.isLowOrderKey ((gamma interp S g w.msg.ratchetKey).map BitVec.toNat) = false) :
    Symbolic.Proofs.Keygen.SlotEnv.CHistKg interp ks S g
      (bobStartTr tr b a w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m) := by
  have hav := bobStartTr_availableStates_rn hle w
  have hrecv_st : ∀ c ∈ (rpkR_finalSt w).recv, (gamma interp S g c.ratchetKey).length = 32 ∧
      DY.X25519.isLowOrderKey ((gamma interp S g c.ratchetKey).map BitVec.toNat) = false := by
    intro c hc
    have hrk : w.c'.ratchetKey = w.msg.ratchetKey :=
      Symbolic.Swarm.CREF.CliPure.TR.RecRecvRkOkStart.consumeMessageKey_ratchetKey
        (bobRatchetedChain w.out.keys w.msg.ratchetKey w.out.spkSk)
        w.c' w.msg.counter w.seed w.hcons
    dsimp only [rpkR_finalSt, bobRatchetedSt, setRecvChain, bobRatchetedChain, List.map] at hc
    simp only [hrk, beq_self_eq_true, ↓reduceIte, List.mem_singleton] at hc
    subst hc
    rw [hrk]
    exact ⟨hlen, hlow⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro st hst c hc
    rcases hav st hst with h0 | rfl
    · exact hch.1 st h0 c hc
    · exact (hrecv_st c hc).1
  · intro st hst c hc
    rcases hav st hst with h0 | rfl
    · exact hch.2.1 st h0 c hc
    · exact (hrecv_st c hc).2
  · intro s' pk' n' seed' rIdx' src' i' p₀ st₀ c₀ hlog hst₀ hrc c_m hc_m
    let c := bobRatchetedChain w.out.keys w.msg.ratchetKey w.out.spkSk
    let st_r := bobRatchetedSt a w.out.ikB w.out.ikA w.out.keys w.out.spkSk w.msg.ratchetKey (randTerm tr.length 32)
    let tr_hs := bobStartPreSkipTr tr b a w.out w.msg w.key
    let skipped := w.msg.counter.toNat - c.index.toNat
    let childIdx := tr_hs.length + skipped + 2
    let tr1 := logSkippedKeysTr (st_r.sessionInfo b) w.msg.ratchetKey c.rIdx childIdx c.chainKey c.index skipped tr_hs
    have hlog_tr1 : tr1.EventLoggedAt (TREvent.SkippedKeyStored s' pk' n' seed' rIdx' src') i' := by
      rw [DY.Trace.EventLoggedAt_eq_1]
      have hlog' := (DY.Trace.EventLoggedAt_eq_1 _ _ _).mp hlog
      unfold bobStartTr at hlog'
      dsimp only at hlog'
      rw [(Symbolic.Swarm.CREF.TR.RecvDec.logSkippedKeys_run _ _ _ _ _ _ _ _).2] at hlog'
      rw [Symbolic.Swarm.CREF.TR.RecvDec.at?_append_non_entry _ _ rfl] at hlog'
      rcases Nat.lt_or_ge i' (tr1.length + 1) with hlt1 | hge1
      · rw [at?_append_of_lt _ _ (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)] at hlog'
        rcases Nat.lt_or_ge i' tr1.length with hlt0 | hge0
        · rw [at?_append_of_lt _ _ hlt0] at hlog'
          exact hlog'
        · have heq0 : i' = tr1.length := by omega
          subst heq0; rw [DY.Trace.at?_append] at hlog'; nomatch hlog'
      · rcases Nat.eq_or_lt_of_le hge1 with heq1 | hgt1
        · have hlen_rcv : tr1.length + 1 = (tr1.append (TREvE
                (.Received b st_r.peer w.msg.ratchetKey w.msg.counter w.m))).length := by
            simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
          rw [← heq1, hlen_rcv, DY.Trace.at?_append] at hlog'; nomatch hlog'
        · rw [Symbolic.Swarm.CREF.TR.RecvDec.at?_eq_none_of_le _ (by
            dsimp only [tr1, childIdx, skipped, tr_hs, st_r, c] at hgt1
            simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)] at hlog'
          nomatch hlog'
    rcases Nat.lt_or_ge i' tr_hs.length with hi_lt | hi_ge
    · have hlog_hs : tr_hs.EventLoggedAt (TREvent.SkippedKeyStored s' pk' n' seed' rIdx' src') i' := by
        rw [DY.Trace.EventLoggedAt_eq_1]
        have hlog_tr1' := (DY.Trace.EventLoggedAt_eq_1 _ _ _).mp hlog_tr1
        rwa [Symbolic.Swarm.CREF.TR.RecvDec.at?_trEntry_logSkippedKeysTr_lt _ _ _ _ _ _ _ _ hi_lt] at hlog_tr1'
      have hlog0 := Symbolic.Swarm.CREF.CliPure.rpkBH_eventLoggedAt_skippedKeyStored_preSkip
        tr b a w.out w.msg w.key s' pk' n' seed' rIdx' src' i' hlog_hs
      have hsrc_lt : src' < tr.length := hsrc s' pk' n' seed' rIdx' src' i' hlog0
      rcases rpkBH_trStateStoredAt_bobStartTr w hst₀ with ⟨_, hst_tr⟩ | ⟨hsrc_eq, _, _⟩
      · exact hch.2.2.1 s' pk' n' seed' rIdx' src' i' p₀ st₀ c₀ hlog0 hst_tr hrc c_m hc_m
      · have hle_hs := Symbolic.Swarm.CREF.bksS_length_preSkip tr b a w.out w.msg w.key
        omega
    · have hlog_tr1' := (DY.Trace.EventLoggedAt_eq_1 _ _ _).mp hlog_tr1
      have hi_lt1 : i' < tr1.length := Symbolic.Proofs.Keygen.SlotEnv.lt_length_of_at?_some hlog_tr1'
      have htr1_len : tr1.length = tr_hs.length + skipped :=
        Symbolic.Swarm.CREF.TR.RecvDec.logSkippedKeysTr_length _ _ _ _ _ _ _ _
      have hj_lt : i' - tr_hs.length < skipped := by omega
      have hi_eq : i' = tr_hs.length + (i' - tr_hs.length) := by omega
      have hat_add := Symbolic.Swarm.CREF.TR.RecvDec.at?_trEntry_logSkippedKeysTr_add
        (st_r.sessionInfo b) w.msg.ratchetKey c.rIdx childIdx c.chainKey c.index skipped tr_hs hj_lt
      rw [hi_eq, hat_add] at hlog_tr1'
      injection hlog_tr1' with hE; injection hE with hE'
      injection hE' with _ hpk_eq _ _ _ hsrc_eq
      subst hpk_eq hsrc_eq
      rcases rpkBH_trStateStoredAt_bobStartTr w hst₀ with ⟨hsrc_lt, _⟩ | ⟨_, _, rfl⟩
      · have hle_hs := Symbolic.Swarm.CREF.bksS_length_preSkip tr b a w.out w.msg w.key
        dsimp only [childIdx, tr_hs] at hsrc_lt; omega
      · have hrk : w.c'.ratchetKey = w.msg.ratchetKey :=
          Symbolic.Swarm.CREF.CliPure.TR.RecRecvRkOkStart.consumeMessageKey_ratchetKey c w.c'
            w.msg.counter w.seed w.hcons
        have hfind : findRecvChain (rpkR_finalSt w).recv w.msg.ratchetKey = some w.c' := by
          dsimp only [rpkR_finalSt, bobRatchetedSt, setRecvChain, findRecvChain, List.map, bobRatchetedChain]
          simp [hrk]
        have hrc_false : DY.Libsignal.TripleRatchet.recvChainFor
            (rpkR_finalSt w).toDRState w.msg.ratchetKey = some (w.c', false) :=
          Symbolic.Swarm.CREF.CliPure.TR.recvChainFor_eq_some_false_of_findRecvChain_some hfind
        rw [hrc_false] at hrc; nomatch hrc
  · intro st hst
    rcases hav st hst with h0 | rfl
    · exact hch.2.2.2 st h0
    · dsimp only [rpkR_finalSt, bobRatchetedSt, setRecvChain, bobRatchetedChain, List.map]
      simp

private theorem bobDone_append_pq_gen_rn {E : Type} [DY.ExecTraceTypes.Has E] (tr : ExecTrace) (x : E) :
    let optEv : Option PQXDHEvent := Option.map (·.ev) (proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) : Option PqEvEntryRn)
    bobDoneLrBaseKeysKg (tr.append x) = bobDoneLrBaseKeysKg tr ++
        (match optEv with | some (.BobDone _ _ _ _ _ pqpk _ ek _ _) => if pqpk = DY.PQKem.kemPk (randTerm 16 64) then [ek] else [] | _ => []) ∧
    bobDonePqPksKg (tr.append x) = bobDonePqPksKg tr ++
        (match optEv with | some (.BobDone _ _ _ _ _ pqpk _ _ _ _) => [pqpk] | _ => []) ∧
    ∀ p opk, opkUsedB (tr.append x) p opk =
      (opkUsedB tr p opk || match optEv with | some (.OPKUsed q opk') => decide (q = p ∧ opk' = opk) | _ => false) := by
  intro optEv
  have hlen : (tr.append x).length = tr.length + 1 := by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  have hlt : ∀ i < tr.length, (tr.append x).getEventAt PQXDHEvent i = tr.getEventAt PQXDHEvent i := fun i hi => by
    simp only [DY.Trace.getEventAt_eq_1]; rw [at?_append_of_lt tr x hi]
  have hself : (tr.append x).getEventAt PQXDHEvent tr.length = optEv := by
    simp only [DY.Trace.getEventAt_eq_1]
    rw [Symbolic.Swarm.CREF.TR.at?_append_eq_of_proj tr x rfl _ rfl]
    cases h : (proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) : Option PqEvEntryRn) <;> simp [optEv, h]
  refine ⟨by unfold bobDoneLrBaseKeysKg
             rw [hlen, List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, hself]
             congr 1
             · exact List.filterMap_congr fun i hi => by rw [hlt i (List.mem_range.mp hi)]
             · cases optEv with | none => rfl | some ev => cases ev <;> simp; split_ifs <;> rfl,
          by unfold bobDonePqPksKg
             rw [hlen, List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, hself]
             congr 1
             · exact List.filterMap_congr fun i hi => by rw [hlt i (List.mem_range.mp hi)]
             · cases optEv with | none => rfl | some ev => cases ev <;> simp,
          fun p opk => by
            unfold opkUsedB DY.Libsignal.TripleRatchet.anyEventOnTrace
            rw [hlen, List.range_succ, List.any_append, List.any_cons, List.any_nil, Bool.or_false, hself]
            congr 1
            · exact Bool.eq_iff_iff.mpr (by simp only [List.any_eq_true, List.mem_range]; constructor <;> rintro ⟨i, hi, h⟩ <;> exact ⟨i, hi, by simpa only [hlt i hi] using h⟩)
            · cases optEv with | none => rfl | some ev => cases ev <;> rfl⟩

private theorem bobDone_opkUsed_logSkippedKeysTr_rn (s : SessionInfo) (pk : DY.Bytes) (rIdx src : Nat) :
    ∀ (k : Nat) (ck : DY.Bytes) (n : UInt32) (tr : ExecTrace),
      bobDoneLrBaseKeysKg (logSkippedKeysTr s pk rIdx src ck n k tr) = bobDoneLrBaseKeysKg tr ∧
      bobDonePqPksKg (logSkippedKeysTr s pk rIdx src ck n k tr) = bobDonePqPksKg tr ∧
      ∀ p opk, opkUsedB (logSkippedKeysTr s pk rIdx src ck n k tr) p opk = opkUsedB tr p opk
  | 0, _, _, _ => ⟨rfl, rfl, fun _ _ => rfl⟩
  | k + 1, ck, n, tr => by
    unfold logSkippedKeysTr
    have hstep := bobDone_append_pq_gen_rn tr (TREvE (.SkippedKeyStored s pk n (DY.Libsignal.TripleRatchet.kdfCk ck).2 rIdx src))
    have hproj : (proj (DY.TraceEntryHas.inj (TREvE (.SkippedKeyStored s pk n (DY.Libsignal.TripleRatchet.kdfCk ck).2 rIdx src)) : ExecTrace.Entry) : Option PqEvEntryRn) = none := rfl
    rw [hproj] at hstep
    have ih := bobDone_opkUsed_logSkippedKeysTr_rn s pk rIdx src k (DY.Libsignal.TripleRatchet.kdfCk ck).1 (n + 1)
      (tr.append (TREvE (.SkippedKeyStored s pk n (DY.Libsignal.TripleRatchet.kdfCk ck).2 rIdx src)))
    exact ⟨ih.1.trans (by simpa using hstep.1), ih.2.1.trans (by simpa using hstep.2.1), fun p opk => (ih.2.2 p opk).trans (by simpa using hstep.2.2 p opk)⟩

private theorem bobStartTr_bobDone_and_opkUsed_rn (tr : ExecTrace) (b a : Participant)
    (o : DY.Libsignal.PQXDH.BobHandshakeOut) (msg : DY.Libsignal.TripleRatchet.TRSignalMsg)
    (c' : DY.Libsignal.TripleRatchet.RecvChain) (spqr' key seed pqSalt m : DY.Bytes) :
    let tr' := bobStartTr tr b a o msg c' spqr' key seed pqSalt m
    bobDoneLrBaseKeysKg tr' =
      bobDoneLrBaseKeysKg tr ++ (if o.pqpk = DY.PQKem.kemPk (randTerm 16 64) then [o.ek] else []) ∧
    bobDonePqPksKg tr' = bobDonePqPksKg tr ++ [o.pqpk] ∧
    ∀ p opk, opkUsedB tr' p opk =
      (opkUsedB tr p opk || match o.opk with | some opkPk => decide (b = p ∧ opkPk = opk) | none => false) := by
  intro tr'
  have h1 := fun {E : Type} [DY.ExecTraceTypes.Has E] (t : ExecTrace) (x : E) (h : (proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) : Option PqEvEntryRn) = none) =>
    by have g := bobDone_append_pq_gen_rn t x; rw [h] at g; simpa using g
  have h2 := fun (t : ExecTrace) (ev : PQXDHEvent) =>
    by have g := bobDone_append_pq_gen_rn t (Symbolic.Swarm.CREF.TR.EvE ev); rw [proj_inj_eq] at g; simpa only [Option.map_some] using g
  refine ⟨?_, ?_, fun p opk => ?_⟩ <;> (
    dsimp only [tr']; unfold bobStartTr; dsimp only
    rw [(Symbolic.Swarm.CREF.TR.RecvDec.logSkippedKeys_run _ _ _ _ _ _ _ _).2])
  · rw [(h1 _ _ rfl).1, (h1 _ _ rfl).1, (h1 _ _ rfl).1, (bobDone_opkUsed_logSkippedKeysTr_rn ..).1]
    unfold bobStartPreSkipTr; dsimp only
    rw [(h1 _ _ rfl).1, (h1 _ _ rfl).1, (h1 _ _ rfl).1, (h2 _ _).1]
    cases o.opk with | none => rw [(h1 _ _ rfl).1, (h1 _ _ rfl).1] | some _ => rw [(h2 _ _).1, List.append_nil, (h1 _ _ rfl).1, (h1 _ _ rfl).1]
  · rw [(h1 _ _ rfl).2.1, (h1 _ _ rfl).2.1, (h1 _ _ rfl).2.1, (bobDone_opkUsed_logSkippedKeysTr_rn ..).2.1]
    unfold bobStartPreSkipTr; dsimp only
    rw [(h1 _ _ rfl).2.1, (h1 _ _ rfl).2.1, (h1 _ _ rfl).2.1, (h2 _ _).2.1]
    cases o.opk with | none => rw [(h1 _ _ rfl).2.1, (h1 _ _ rfl).2.1] | some _ => rw [(h2 _ _).2.1, List.append_nil, (h1 _ _ rfl).2.1, (h1 _ _ rfl).2.1]
  · rw [(h1 _ _ rfl).2.2, (h1 _ _ rfl).2.2, (h1 _ _ rfl).2.2, (bobDone_opkUsed_logSkippedKeysTr_rn ..).2.2]
    unfold bobStartPreSkipTr; dsimp only
    rw [(h1 _ _ rfl).2.2, (h1 _ _ rfl).2.2, (h1 _ _ rfl).2.2, (h2 _ _).2.2, Bool.or_false]
    cases o.opk with | none => rw [(h1 _ _ rfl).2.2, (h1 _ _ rfl).2.2, Bool.or_false] | some _ => rw [(h2 _ _).2.2, (h1 _ _ rfl).2.2, (h1 _ _ rfl).2.2]

/-! ## 4. Slot 5 Assembly (`recv_prekey_no_step_explained`) -/

private abbrev wfPqFor_of_partyInvFor_bounded_rn := @Symbolic.Proofs.DyWP.FsBootEnv.wfPqFor_of_partyInvFor_cap

private theorem bobKeyStoreInvN_of_partyInvFor_rn {interp : ExternInterpretation}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {stB : PqParty} {d : DirectorySnapshot}
    (h : PartyInvFor interp realPEParams ks accepted ks.bob stB d) :
    Symbolic.Proofs.Keygen.RecvPrekeyN.BobKeyStoreInvN interp ks accepted stB where
  me_eq := by have h1 := h.me_eq; rwa [coinsOfParty_bob hwf.1] at h1
  peerId_eq := by have h1 := h.peerId_eq; rwa [Symbolic.Proofs.Keygen.PqPartyInvN.peerIkSecOf_bob hwf.1] at h1
  signed_eq := by have h1 := h.signed_eq; rwa [coinsOfParty_bob hwf.1] at h1
  oneTime_len := by have h1 := h.oneTime_len; rwa [coinsOfParty_bob hwf.1] at h1
  oneTime_entries := by have h1 := h.oneTime_entries; rwa [coinsOfParty_bob hwf.1] at h1
  kyberOneTime_len := by have h1 := h.kyberOneTime_len; rwa [coinsOfParty_bob hwf.1] at h1
  kyberOneTime_entries := by have h1 := h.kyberOneTime_entries; rwa [coinsOfParty_bob hwf.1] at h1
  kyberLastResort_inv := by
    have h1 := h.kyberLastResort_inv
    rw [coinsOfParty_bob hwf.1] at h1
    rcases h1 with ⟨seen, hlr, hspk, hacc⟩
    exact ⟨seen, hlr, hspk, hacc rfl⟩

private theorem bobRecvStepInvN_of_stepInvKg_rn {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {t : CliTurnKg} {evs : List CliEventKg} {accepted : List HwBytes} {stB : PqParty}
    (hinv : StepInvKg interp ks kb t evs accepted) (hboF : t.bobOff = false)
    (hB : PartyInvFor interp realPEParams ks accepted ks.bob stB (t.dirs ks.bob)) :
    Symbolic.Proofs.Keygen.RecvPrekeyN.BobRecvStepInvN interp ks kb (realOpaqueSem interp) stB accepted evs where
  lr_baseKeys_in_accepted := fun g' ss' vis' hex' hnrc' ek hek =>
    ((hinv.clean g' ss' vis' hex' hnrc').pkTrack.lr_baseKeys_iff _).mpr ⟨ek, hek, rfl⟩
  ot_kyber_fresh_of_unused := fun g' ss' vis' hex' hnrc' kidx hkidx hsome =>
    (hinv.clean g' ss' vis' hex' hnrc').pkTrack.ot_kyber_fresh_of_unused stB
      (by simpa [PqBobInvFor, hboF] using hB) kidx hkidx hsome
  opk_unused_of_present := fun g' ss' vis' hex' hnrc' oidx hoidx hsome =>
    (hinv.clean g' ss' vis' hex' hnrc').pkTrack.bob_opk_unused_of_present stB
      (by simpa [PqBobInvFor, hboF] using hB) oidx hoidx hsome

private theorem not_activeBobBaseKeyMatchesKg_rn {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {kb : KeygenBoot Rel ks} {t : CliTurnKg} {evs : List CliEventKg} {accepted : List HwBytes}
    {c : CliCallKg} {stB : PqParty} (hinv : StepInvKg interp ks kb t evs accepted)
    (hB : PartyInvFor interp realPEParams ks accepted ks.bob stB (t.dirs ks.bob))
    (hbnd : DY.Libsignal.Composed.Refinement.Keygen.FilesBoundedKg (t.dirs ks.bob))
    (hnomatch : ∀ (stB' : PqParty) (x : RecordExtras) (g_s : GhostState HwBytes) (body : HwBytes) (q : PreKeyFields),
      PartyInvFor interp realPEParams ks accepted ks.bob stB' (t.dirs ks.bob) →
      stB'.session = some (x, g_s) →
      c.stdin = wirePrekeyTag :: body →
      parsePreKey body = some q →
      ¬ PqFieldsMatch x g_s q) :
    ∀ p, parsePreKeyWire c.stdin = some p → ¬ DY.Libsignal.Composed.Refinement.Keygen.ActiveBobBaseKeyMatchesKg
          (activeBobBaseKeyKg ks evs) p := by
  intro p hp hact
  cases hst : c.stdin with
  | nil => rw [hst] at hp; cases hp
  | cons tag body =>
    rw [hst] at hp
    unfold parsePreKeyWire at hp
    dsimp only at hp
    split_ifs at hp with htag
    subst htag
    cases hsess : stB.session with
    | none =>
      have hrec := Symbolic.Proofs.Keygen.SlotEnv.records_of_partyInvFor hwf hB
      rw [hsess] at hrec
      have hnone := hinv.bobActiveBk.1 hrec
      rw [hnone] at hact; cases hact.1
    | some xg =>
      rcases xg with ⟨x, g_s⟩
      have hrec := Symbolic.Proofs.Keygen.SlotEnv.records_of_partyInvFor hwf hB
      rw [hsess] at hrec
      have hdir_sess := dir_sessionPathOfPair_of_partyInvFor hwf hB
      rw [hsess] at hdir_sess
      have hlen31 : (encodeRecordUnderExtras (fun _ => x) g_s).length < 2 ^ 31 := hbnd _ _ hdir_sess
      let sx := Symbolic.Swarm.CREF.Cli.pqSession x g_s
      let rr : RecordRec := Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending sx
      have henc := Symbolic.Swarm.CREF.Cli.encodeRecordX_eq_encodeRecord_pqSession x g_s
      have hlt63 : (CryptoVerification.E2E.Record.encodeRecord ⟨some sx⟩).length < 2 ^ 63 := by
        rw [← henc]; omega
      have hrb : recordBytes rr = encodeRecordUnderExtras (fun _ => x) g_s := by
        rw [henc]
        exact Symbolic.Swarm.CREF.Cli.recordBytes_sessionToRecordRecPending_of_encodeRecord_lt sx hlt63
      have hact_eq := hinv.bobActiveBk.2 rr (by simpa only [Option.map_some, hrb] using hrec)
      have habk_rr : rr.current.aliceBaseKey = x.aliceBaseKey := rfl
      rw [habk_rr] at hact_eq
      have hbk_eq : x.aliceBaseKey = p.baseKey.take 33 := Option.some.inj (hact_eq.symm.trans hact.1)
      have hwfB := wfPqFor_of_partyInvFor_bounded_rn hwf hB hbnd
      have hsver : g_s.session.sessionVersion = 4#32 :=
        Symbolic.Swarm.CREF.Cli.pqSession_sessionVersion_of_wfPqFor hwfB hsess
      exact hnomatch stB x g_s body p hB hsess hst hp ⟨hbk_eq, by rw [hsver, hact.2]; rfl⟩

private theorem mem_of_lookup_eq_some_rn {α : Type} {l : List (BitVec 32 × α)} {id : BitVec 32}
    {val : α} (hlk : List.lookup id l = some val) : (id, val) ∈ l := by
  induction l with
  | nil => cases hlk
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.lookup] at hlk
    cases h : id == k
    · simp only [h] at hlk; exact List.mem_cons_of_mem _ (ih hlk)
    · simp only [h, Option.some.injEq] at hlk; subst hlk; rw [beq_iff_eq.mp h]; exact List.mem_cons_self

private theorem expectedKyberKey_sec_rn (ik seed nonce : HwBytes) : (expectedKyberKey ik seed nonce).sec =
      toByteVec 3168 (kyber1024KeyPair seed).2 := by
  unfold expectedKyberKey
  cases kyber1024KeyPair seed
  rfl

private theorem bob_accept_key_terms_rn {interp : ExternInterpretation} {ks : KeygenSetup}
    (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {stB st1 : PqParty}
    {m : PreKeyMessageFields} {k : CryptoVerification.E2E.ResponderPreKeySecrets}
    (hB : Symbolic.Proofs.Keygen.RecvPrekeyN.BobKeyStoreInvN interp ks accepted stB)
    (hk : preKeysNamedBy stB m = some k) (_hmk : markKyberUsed stB m = some st1) :
    ∃ (kseed : HwBytes) (pqskTerm : DY.Bytes) (opkSec? : Option HwBytes) (opkTerm? : Option DY.Bytes),
      m.spkId = 1#32 ∧ k.spkPriv = toByteVec 32 (keygenSpkSec ks.coinsB) ∧
      bobPqskTerm? ks m.kpkId = some pqskTerm ∧
      keygenKyberSeed? ks.coinsB ks.nB m.kpkId = some kseed ∧
      kseed ∈ allKeygenKemSeeds ks ∧
      k.kpkSec = toByteVec 3168 (kyber1024KeyPair kseed).2 ∧
      ((m.kpkId = 1#32 ∧ pqskTerm = randTerm 16 64 ∧ kseed = keygenLrKyberSeed ks.coinsB) ∨
       (∃ kidx, kidx < ks.nB ∧ m.kpkId = BitVec.ofNat 32 (kidx + 2) ∧ pqskTerm = randTerm (26 + 10 * kidx) 64 ∧
        kseed = keygenOtKyberSeed ks.coinsB kidx)) ∧
      ((m.opkId = none ∧ k.opk = none ∧ opkSec? = none ∧ opkTerm? = none) ∨
       (∃ oidx, oidx < ks.nB ∧ m.opkId = some (BitVec.ofNat 32 (oidx + 1)) ∧
        bobOpkTerm? ks (BitVec.ofNat 32 (oidx + 1)) = some (randTerm (22 + 10 * oidx) 32) ∧
        k.opk = some (BitVec.ofNat 32 (oidx + 1), toByteVec 32 (keygenOpkSec ks.coinsB oidx)) ∧
        opkSec? = some (keygenOpkSec ks.coinsB oidx) ∧
        opkTerm? = some (randTerm (22 + 10 * oidx) 32))) := by
  have hnB_lt : ks.nB ≤ 100 := hwf.2.2.2.1; obtain ⟨seen₀, hklr, _, _⟩ := hB.kyberLastResort_inv
  unfold preKeysNamedBy at hk; rw [hB.signed_eq] at hk; simp only [List.lookup] at hk
  cases hsp : m.spkId == 1#32
  · simp [hsp] at hk
  have hsp_eq : m.spkId = 1#32 := eq_of_beq hsp; simp only [hsp] at hk
  split at hk
  · cases hk
  · rename_i ky hkpk
    have hfinish : k.spkPriv = toByteVec 32 (keygenSpkSec ks.coinsB) ∧ k.kpkSec = ky.sec ∧ ∃ opkSec? opkTerm?,
          (m.opkId = none ∧ k.opk = none ∧ opkSec? = none ∧ opkTerm? = none) ∨
          (∃ oidx, oidx < ks.nB ∧ m.opkId = some (BitVec.ofNat 32 (oidx + 1)) ∧
            bobOpkTerm? ks (BitVec.ofNat 32 (oidx + 1)) = some (randTerm (22 + 10 * oidx) 32) ∧
            k.opk = some (BitVec.ofNat 32 (oidx + 1), toByteVec 32 (keygenOpkSec ks.coinsB oidx)) ∧
            opkSec? = some (keygenOpkSec ks.coinsB oidx) ∧
            opkTerm? = some (randTerm (22 + 10 * oidx) 32)) := by
      cases hmop : m.opkId with
      | none => rw [hmop] at hk; simp only [Option.map_some, Option.some.injEq] at hk; rw [← hk]; exact ⟨rfl, rfl, none, none, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
      | some j =>
        rw [hmop] at hk; dsimp only at hk
        cases hlo : List.lookup j stB.oneTime with
        | none => rw [hlo] at hk; cases hk
        | some oo => cases oo with
          | none => rw [hlo] at hk; cases hk
          | some sk =>
            rw [hlo] at hk; simp only [Option.map_some, Option.some.injEq] at hk
            obtain ⟨oidx, hoidx_len, hoidx_eq⟩ := List.getElem_of_mem (mem_of_lookup_eq_some_rn hlo)
            have hoidx : oidx < ks.nB := hB.oneTime_len ▸ hoidx_len
            have hget : stB.oneTime[oidx]? = some (j, some sk) := by rw [List.getElem?_eq_getElem hoidx_len, hoidx_eq]
            rcases hB.oneTime_entries oidx hoidx with hsome | hnone
            · rw [hget] at hsome; obtain ⟨rfl, hsk⟩ := Prod.mk.inj (Option.some.inj hsome); cases Option.some.inj hsk
              have htn : (BitVec.ofNat 32 (oidx + 1)).toNat = oidx + 1 := by rw [BitVec.toNat_ofNat]; omega
              exact ⟨by rw [← hk], by rw [← hk], some _, some (randTerm (22 + 10 * oidx) 32), Or.inr ⟨oidx, hoidx, rfl,
                by unfold bobOpkTerm?; simp [htn, show 1 ≤ oidx + 1 by omega, show oidx + 1 ≤ ks.nB by omega],
                by rw [← hk], rfl, rfl⟩⟩
            · rw [hget] at hnone; cases (Prod.mk.inj (Option.some.inj hnone)).2
    obtain ⟨hspk_priv, hksec_ky, opkSec?, opkTerm?, hopk_res⟩ := hfinish
    have hklk : (m.kpkId = 1#32 ∧ ky.sec = toByteVec 3168 (kyber1024KeyPair (keygenLrKyberSeed ks.coinsB)).2) ∨
        (∃ kidx, kidx < ks.nB ∧ m.kpkId = BitVec.ofNat 32 (kidx + 2) ∧ ky.sec = toByteVec 3168 (kyber1024KeyPair (keygenOtKyberSeed ks.coinsB kidx)).2) := by
      have hlr_case : (List.lookup m.kpkId stB.kyberLastResort).map Prod.fst = some ky →
          m.kpkId = 1#32 ∧ ky.sec = toByteVec 3168 (kyber1024KeyPair (keygenLrKyberSeed ks.coinsB)).2 := fun hl => by
        rw [hklr] at hl; simp only [List.lookup] at hl
        cases h1 : m.kpkId == 1#32
        · simp [h1] at hl
        simp only [h1, Option.map_some, Option.some.injEq] at hl; subst hl; exact ⟨eq_of_beq h1, expectedKyberKey_sec_rn _ _ _⟩
      cases hlk : List.lookup m.kpkId stB.kyberOneTime with
      | none => rw [hlk] at hkpk; exact Or.inl (hlr_case hkpk)
      | some opt => cases opt with
        | none => rw [hlk] at hkpk; exact Or.inl (hlr_case hkpk)
        | some ky' =>
          rw [hlk] at hkpk; cases Option.some.inj hkpk
          obtain ⟨kidx, hkidx_len, hkidx_eq⟩ := List.getElem_of_mem (mem_of_lookup_eq_some_rn hlk)
          have hkidx : kidx < ks.nB := hB.kyberOneTime_len ▸ hkidx_len
          have hget : stB.kyberOneTime[kidx]? = some (m.kpkId, some ky) := by rw [List.getElem?_eq_getElem hkidx_len, hkidx_eq]
          rcases hB.kyberOneTime_entries kidx hkidx with hsome | hnone
          · rw [hget] at hsome; obtain ⟨hkid, hky⟩ := Prod.mk.inj (Option.some.inj hsome)
            exact Or.inr ⟨kidx, hkidx, hkid, by rw [Option.some.inj hky]; exact expectedKyberKey_sec_rn _ _ _⟩
          · rw [hget] at hnone; cases (Prod.mk.inj (Option.some.inj hnone)).2
    rcases hklk with ⟨hk1, hks⟩ | ⟨kidx, hkidx, hk_id, hks⟩
    · exact ⟨_, randTerm 16 64, opkSec?, opkTerm?, hsp_eq, hspk_priv,
        by simp [bobPqskTerm?, hk1], by simp [keygenKyberSeed?, hk1],
        List.mem_append_right _ List.mem_cons_self, hksec_ky.trans hks, Or.inl ⟨hk1, rfl, rfl⟩, hopk_res⟩
    · have htn : (BitVec.ofNat 32 (kidx + 2)).toNat = kidx + 2 := by rw [BitVec.toNat_ofNat]; omega
      have hne1 : BitVec.ofNat 32 (kidx + 2) ≠ 1#32 := fun heq => by have := congrArg BitVec.toNat heq; rw [htn] at this; simp at this
      exact ⟨_, randTerm (26 + 10 * kidx) 64, opkSec?, opkTerm?, hsp_eq, hspk_priv,
        by unfold bobPqskTerm?; rw [hk_id]; simp [hne1, htn, show 2 ≤ kidx + 2 by omega, show kidx + 2 ≤ ks.nB + 1 by omega],
        by unfold keygenKyberSeed?; rw [hk_id]; simp [hne1, htn, show 2 ≤ kidx + 2 by omega, show kidx + 2 ≤ ks.nB + 1 by omega],
        List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨kidx, List.mem_range.mpr hkidx, rfl⟩)),
        hksec_ky.trans hks, Or.inr ⟨kidx, hkidx, hk_id, rfl, rfl⟩, hopk_res⟩

private theorem markKyberUsed_removeOpk_props_rn {interp : ExternInterpretation}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes}
    {stB st1 : PqParty} {m : PreKeyMessageFields}
    {x' : RecordExtras} {g' : GhostState HwBytes} {d d₀ : DirectorySnapshot}
    (hB : PartyInvFor interp realPEParams ks accepted ks.bob stB d) (hspk : m.spkId = 1#32)
    (htrust : stB.trusts ⟨⟨m.idPub⟩⟩ = true) (hmk : markKyberUsed stB m = some st1)
    (hreach' : LibsignalBinary.Proofs.Cli.AddressParamDefs.ReachablePqxdhSessionFor realPEParams
      ks.aliceAddr ks.bobAddr stB.me x' g')
    (hg'_party : g'.party = .B) :
    let st' : PqParty := { removeOpk st1 m with
      peerId := some ⟨⟨m.idPub⟩⟩, session := some (x', g') }
    let accepted' : List HwBytes := if m.kpkId = 1#32 then accepted ++ [djbKey m.baseKey] else accepted
    st'.party = stB.party ∧
    (∃ seen', st'.kyberLastResort = [(1#32, expectedKyberKey (keygenIkSec ks.coinsB) (keygenLrKyberSeed ks.coinsB)
      (DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberNonce ks.coinsB), seen')]) ∧
    ((st'.signed.map Prod.fst).Nodup ∧ (st'.oneTime.map Prod.fst).Nodup ∧
      (st'.kyberOneTime.map Prod.fst).Nodup ∧ (st'.kyberLastResort.map Prod.fst).Nodup) ∧
    (∀ f ∈ LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor realPEParams ks.aliceAddr ks.bobAddr stB,
      ∃ g ∈ LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor realPEParams ks.aliceAddr ks.bobAddr st',
        Arm64.normalizePath f.1 = Arm64.normalizePath g.1) ∧
    (∀ kidx, kidx < ks.nB → (∃ ky, st'.kyberOneTime[kidx]? = some (BitVec.ofNat 32 (kidx + 2), some ky)) →
      (∃ ky₀, stB.kyberOneTime[kidx]? = some (BitVec.ofNat 32 (kidx + 2), some ky₀)) ∧
        BitVec.ofNat 32 (kidx + 2) ≠ m.kpkId) ∧
    (∀ oidx, oidx < ks.nB → (∃ sk, st'.oneTime[oidx]? = some (BitVec.ofNat 32 (oidx + 1), some sk)) →
      (∃ sk₀, stB.oneTime[oidx]? = some (BitVec.ofNat 32 (oidx + 1), some sk₀)) ∧
        m.opkId ≠ some (BitVec.ofNat 32 (oidx + 1))) ∧
    (DirReadEquiv d₀ (filesOf (encodeDirForAddrs realPEParams (addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
          (peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) st')) →
      (∀ path, isPublicPath path = true → d₀ path = d path) →
      PartyInvFor interp realPEParams ks accepted' ks.bob st' d₀) := by
  have hpartyB : stB.party = .B := by
    rw [hB.party_eq, Symbolic.Proofs.Keygen.PqPartyInvN.partyTagOf_bob hwf.1]
  have h := Symbolic.Proofs.DyWP.StepWP.markKyberUsed_removeOpk_partyInvFor
    hwf hB hspk htrust hmk hreach' (hg'_party.trans hpartyB.symm)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2 d₀⟩

private theorem bob_key_presence_transfer_rn {interp : ExternInterpretation} {ks : KeygenSetup}
    (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {bo : Bool} {st' stX : PqParty} {d : DirectorySnapshot}
    (h' : PqBobInvFor interp realPEParams ks accepted bo st' d)
    (hX : PqBobInvFor interp realPEParams ks accepted bo stX d) :
    (∀ kidx < ks.nB, (∃ ky, stX.kyberOneTime[kidx]? = some (BitVec.ofNat 32 (kidx + 2), some ky)) → ∃ ky', st'.kyberOneTime[kidx]? = some (BitVec.ofNat 32 (kidx + 2), some ky')) ∧
    (∀ oidx < ks.nB, (∃ sk, stX.oneTime[oidx]? = some (BitVec.ofNat 32 (oidx + 1), some sk)) → ∃ sk', st'.oneTime[oidx]? = some (BitVec.ofNat 32 (oidx + 1), some sk')) :=
  ⟨fun _ hkidx h => (Symbolic.Proofs.Keygen.SlotEnv.bob_ot_kyber_present_iff_nonempty hwf hkidx h').mpr
      ((Symbolic.Proofs.Keygen.SlotEnv.bob_ot_kyber_present_iff_nonempty hwf hkidx hX).mp h),
   fun _ hoidx h => (Symbolic.Proofs.Keygen.SlotEnv.bob_opk_present_iff_nonempty hwf hoidx h').mpr
      ((Symbolic.Proofs.Keygen.SlotEnv.bob_opk_present_iff_nonempty hwf hoidx hX).mp h)⟩

private theorem realOpaqueSem_spqr_interpOfParams_rn {interp : ExternInterpretation}
    (hmatch : RealPrimsMatchKg interp) :
    let interp' := interpOfParams interp realPEParams
    (realOpaqueSem interp).init = spqrInitOf interp' ∧
    (realOpaqueSem interp).recvState = Symbolic.Swarm.SHARED.SpqrBytes.spqrRecvStateOf interp' := by
  intro interp'
  have hF : sha256CompressFunction interp' = realCrypto.F := by
    rw [Symbolic.Swarm.CREF.Cli.sha256CompressFunction_interpOfParams]
    exact hmatch.1.symm
  have hK : mlkemOf interp' = CryptoVerification.SignalSession.realPqxdhPrims.K :=
    Symbolic.Swarm.CREF.Cli.mlkemOf_interpOfParams interp realPEParams
  have hH : hmacFnOf interp' = Symbolic.Swarm.SHARED.HookAuth.hmacFnOfSha realCrypto.F :=
    Symbolic.Swarm.CREF.Cli.hmacFnOf_interpOfParams interp realPEParams
  constructor
  · funext k p
    unfold realOpaqueSem DY.Libsignal.Composed.Refinement.Keygen.realSpqrInitKg
      spqrInitOf Symbolic.Swarm.SHARED.SpqrBytes.spqrInitB
    rw [hF, hK, hH, Symbolic.Swarm.SHARED.HookAuth.spqrDepsWithMac_hmacFnOfSha]
    rfl
  · funext st msg
    unfold realOpaqueSem DY.Libsignal.Composed.Refinement.Keygen.realSpqrRecvStateKg
      Symbolic.Swarm.SHARED.SpqrBytes.spqrRecvStateOf Symbolic.Swarm.SHARED.SpqrBytes.spqrRecvStateB
      Symbolic.Swarm.SHARED.SpqrBytes.spqrRecvB Symbolic.Swarm.SHARED.HookAuth.spqrV1RecvWithMac
    rw [CryptoVerification.LibsignalSpqrV1.spqrV1Recv_eq, hF, hK, hH,
      Symbolic.Swarm.SHARED.HookAuth.spqrDepsWithMac_hmacFnOfSha]
    dsimp only
    cases (CryptoVerification.LibsignalSpqrV1.toSpqrRecvModel
      (CryptoVerification.LibsignalSpqrV1.spqrDeps realCrypto.F CryptoVerification.SignalSession.realPqxdhPrims.K)
      (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith realCrypto.F)).recv
      st msg <;> rfl

private abbrev matchesEventsAtKeygen_append_invisible_rn :=
  @Symbolic.Proofs.DyWP.GhostFrame.matchesEventsAtKeygen_append_invisible
private theorem runSteps_reachable_rn (ss : List Step) {tr : ExecTrace}
    (htr : tr.Reachable reachability) (hwf : DY.Libsignal.Composed.Refinement.StepsWF ss tr) :
    (DY.Libsignal.Composed.Refinement.runSteps ss tr).Reachable reachability :=
  Symbolic.Proofs.DyWP.TraceWP.runSteps_reachable ss htr hwf

private theorem reachable_prefix_of_modelRunWFN_rn {ks : KeygenSetup} {ss₁ ss₂ : List Step}
    (h : DY.Libsignal.Composed.Refinement.Keygen.ModelRunWFN ks (ss₁ ++ ss₂)) :
    (runTraceN ks ss₁).Reachable reachability :=
  runSteps_reachable_rn ss₁ h.2.1 ((Symbolic.Proofs.Keygen.SlotEnv.stepsWF_append_iff ss₁ ss₂ _).mp h.2.2.1).1

private theorem recordEntryInvKg_with_previous_rn {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {p : Participant}
    {b_new b_arch : HwBytes} {prev : List HwBytes}
    (hb : b_arch = b_new ++ prev.flatMap (DY.Libsignal.Rust.msgField 2))
    (hrec : RecordEntryInvKg interp S g tr p b_new) :
    RecordEntryInvKg interp S g tr p b_arch := by
  obtain ⟨rec, st, stateIdx, hb_new, hget, hcur, hrel, hsk, hks, hnd⟩ := hrec
  have hprev_nil : rec.previous = [] := hrel.1
  have hb_arch_rr : ∃ rr : RecordRec, b_arch = recordBytes rr ∧ rec = { current := rr.current, previous := [] } := by
    rcases hb_new with rfl | ⟨rr0, rfl, hrec_eq⟩
    · refine ⟨{ current := rec.current, previous := prev }, ?_, by cases rec; simp_all⟩
      rw [hb]; unfold recordBytes; simp [hprev_nil]
    · refine ⟨{ current := rr0.current, previous := rr0.previous ++ prev }, ?_, by simpa using hrec_eq⟩
      rw [hb]; unfold recordBytes; rw [List.flatMap_append, List.append_assoc]
  exact ⟨rec, st, stateIdx, Or.inr hb_arch_rr, hget, hcur, hrel, hsk, hks, hnd⟩

/-- Per-explanation `StepInvAtKg` preservation across an exit-0 non-promote Bob pre-key `recv`
(covering both fresh `stB.session = none` and archived no-match `stB.session = some (x_old, g_old)`). -/
private theorem stepInvAtKg_after_bob_accept_rn {Rel : Inputs → Option Outcome → Prop} {interp : ExternInterpretation}
    (hcontracts : ExternContractsHoldKeygen interp) (hmatch : RealPrimsMatchKg interp)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {kb : KeygenBoot Rel ks}
    {t : CliTurnKg} {evs : List CliEventKg} {accepted accepted' : List HwBytes}
    {c : CliCallKg} {peer : Address} {out body : HwBytes} {files : DirectorySnapshot}
    {stB st' : PqParty} {m : PreKeyMessageFields} {q : PreKeyFields}
    {inner : SignalMessage} {x' : RecordExtras} {g' : GhostState HwBytes}
    {kseed : HwBytes} {pqskTerm : DY.Bytes} {opkSec? : Option HwBytes} {opkTerm? : Option DY.Bytes}
    (hinv : StepInvKg interp ks kb t evs accepted)
    (hbob : c.party = ks.bob) (hcmd : c.cmd = .recv peer) (hstdin : c.stdin = wirePrekeyTag :: body) (hcoins : c.coins.length = 32)
    (hq : parsePreKey body = some q) (hm : preKeyOfBody? body = some m)
    (htf : SignalMessage.tryFrom protoSignalCodec m.inner = .ok inner)
    (hnotActive : ∀ p, parsePreKeyWire c.stdin = some p →
      ¬ DY.Libsignal.Composed.Refinement.Keygen.ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg ks evs) p)
    (hboF : t.bobOff = false) (hB : PartyInvFor interp realPEParams ks accepted ks.bob stB (t.dirs ks.bob))
    (hB' : PqBobInvFor interp realPEParams ks accepted' (t.after ks c 0 out files).bobOff st' ((t.after ks c 0 out files).dirs ks.bob))
    (hacc'_eq : accepted' = if m.kpkId = 1#32 then accepted ++ [djbKey m.baseKey] else accepted)
    (hkot_pres : ∀ kidx < ks.nB, (∃ ky, st'.kyberOneTime[kidx]? = some (BitVec.ofNat 32 (kidx + 2), some ky)) → (∃ ky₀, stB.kyberOneTime[kidx]? = some (BitVec.ofNat 32 (kidx + 2), some ky₀)) ∧ BitVec.ofNat 32 (kidx + 2) ≠ m.kpkId)
    (hot_pres : ∀ oidx < ks.nB, (∃ sk, st'.oneTime[oidx]? = some (BitVec.ofNat 32 (oidx + 1), some sk)) → (∃ sk₀, stB.oneTime[oidx]? = some (BitVec.ofNat 32 (oidx + 1), some sk₀)) ∧ m.opkId ≠ some (BitVec.ofNat 32 (oidx + 1)))
    (hpqT : bobPqskTerm? ks m.kpkId = some pqskTerm)
    (hseed_eq : keygenKyberSeed? ks.coinsB ks.nB m.kpkId = some kseed) (hseed_mem : kseed ∈ allKeygenKemSeeds ks)
    (hky_cases : (m.kpkId = 1#32 ∧ pqskTerm = randTerm 16 64 ∧ kseed = keygenLrKyberSeed ks.coinsB) ∨
       (∃ kidx, kidx < ks.nB ∧ m.kpkId = BitVec.ofNat 32 (kidx + 2) ∧ pqskTerm = randTerm (26 + 10 * kidx) 64 ∧ kseed = keygenOtKyberSeed ks.coinsB kidx))
    (hopk_cases : (m.opkId = none ∧ opkSec? = none ∧ opkTerm? = none) ∨
       (∃ oidx, oidx < ks.nB ∧ m.opkId = some (BitVec.ofNat 32 (oidx + 1)) ∧
        bobOpkTerm? ks (BitVec.ofNat 32 (oidx + 1)) = some (randTerm (22 + 10 * oidx) 32) ∧
        opkSec? = some (keygenOpkSec ks.coinsB oidx) ∧ opkTerm? = some (randTerm (22 + 10 * oidx) 32)))
    (hTie : AcceptTieD (interpOfParams interp realPEParams)
      (syntheticSetupKg_rn ks kseed opkSec?) (rpkNew_preKeyFieldsOf m inner) c.coins out
      ⟨encodeRecordUnderExtras (fun _ => x') g', preKeyStoreEventsBytes m ++ out⟩)
    (hrk_len : (rpkNew_preKeyFieldsOf m inner).inner.senderRatchetKey.bytes.toList.length = 32)
    (hrk_low : DY.X25519.isLowOrderKey ((rpkNew_preKeyFieldsOf m inner).inner.senderRatchetKey.bytes.toList.map BitVec.toNat) = false)
    (hrecB_case : ((t.after ks c 0 out files).records ks ks.bob = some (encodeRecordUnderExtras (fun _ => x') g') ∧
        ((encodeRecordUnderExtras (fun _ => x') g').length < 2 ^ 32 - 2 ^ 20 → SteadyRecordCanonKg (encodeRecordUnderExtras (fun _ => x') g'))) ∨
      (∃ (x_old : RecordExtras) (g_old : GhostState HwBytes) (rr_arch : RecordRec),
        (t.after ks c 0 out files).records ks ks.bob = some (noMatchRecordBytes x_old g_old x' g') ∧
        noMatchRecordBytes x_old g_old x' g' = recordBytes rr_arch ∧ rr_arch.previous ≠ [] ∧
        recordBytes { rr_arch with previous := [] } = encodeRecordUnderExtras (fun _ => x') g' ∧
        ((encodeRecordUnderExtras (fun _ => x') g').length < 2 ^ 32 - 2 ^ 20 → SteadyRecordCanonKg (encodeRecordUnderExtras (fun _ => x') g'))))
    (hrrB_bk : ∀ rr : RecordRec, (t.after ks c 0 out files).records ks ks.bob = some (recordBytes rr) → rr.current.aliceBaseKey = djbKey m.baseKey)
    (hrec_other : ∀ p, p ≠ ks.bob → (t.after ks c 0 out files).records ks p = t.records ks p)
    {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hE : ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis (evs ++ [.run (runEventOfKg c (some (0, out)))]))
    (hnrc : ¬ DY.Libsignal.Composed.Refinement.Keygen.ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g ss (evs ++ [.run (runEventOfKg c (some (0, out)))])) :
    StepInvAtKg interp ks (realOpaqueSem interp) g ss (t.after ks c 0 out files) (evs ++ [.run (runEventOfKg c (some (0, out)))]) accepted' := by
  let ev := runEventOfKg c (some (0, out)); let t' := t.after ks c 0 out files; let S := realOpaqueSem interp
  let interp' := interpOfParams interp realPEParams
  let r := syntheticSetupKg_rn ks kseed opkSec?; let pf := rpkNew_preKeyFieldsOf m inner
  let b_new := encodeRecordUnderExtras (fun _ => x') g'
  have hev_party : ev.party = ks.bob := hbob; have hev_cmd : ev.cmd = .recv peer := hcmd; have hev_exit : ev.exit = some (0, out) := rfl
  have hev_in : ev.input = wirePrekeyTag :: body := by simp [ev, runEventOfKg, DY.Libsignal.Composed.Refinement.Keygen.runInputKg, hcmd, hstdin]
  have hparse_wire : parsePreKeyWire ev.input = some q := by rw [hev_in]; unfold parsePreKeyWire; simpa using hq
  have hparse_stdin : parsePreKeyWire c.stdin = some q := by rw [hstdin]; unfold parsePreKeyWire; simpa using hq
  obtain ⟨q', hq', _, hminner, hq_opk, _, hq_kpk, hq_kct, hq_bk, _, hq_try⟩ := preKeyOfBody?_some_inv hm
  cases Option.some.inj (hq.symm.trans hq')
  have hinner_eq : q.inner = inner := by rw [htf] at hq_try; exact (Except.ok.inj hq_try).symm
  have hsent_eq : t'.sent = t.sent := by simp [t', CliTurnKg.after, hcmd]
  have hinitIds_eq : Symbolic.Proofs.Keygen.SlotEnv.finalInitIdsKg (evs ++ [.run ev]) = Symbolic.Proofs.Keygen.SlotEnv.finalInitIdsKg evs := by
    rw [Symbolic.Proofs.Keygen.SlotEnv.finalInitIdsKg_snoc_run, Symbolic.Proofs.Keygen.SlotEnv.nextBundleIdsOfEventKg_of_exit0 _ hev_exit]
    simp [DY.Libsignal.Composed.Refinement.Keygen.nextBundleIdsKg, hev_cmd]
  obtain ⟨ss₁, pre, s, tail, vis₁, vis₂, hss_eq, hvis_eq, hE₁, hnrc₁, hpre, htail, hrm⟩ :=
    Symbolic.Proofs.Keygen.SlotEnv.matchesEventsKeygen_snoc_run1_split hev_exit hE hnrc
  have hi_pre : StepInvAtKg interp ks S g (ss₁ ++ pre) t evs accepted :=
    Symbolic.Proofs.Keygen.SlotEnv.stepInvAtKg_of_appendsOnlyEnv
      (by unfold runTraceN; rw [runSteps_append]; exact Symbolic.Proofs.Keygen.SlotEnv.appendsOnlyEnv_of_all_invisible pre _ hpre)
      rfl (hinv.clean g ss₁ vis₁ hE₁ hnrc₁)
  have hfits := hrm.2.2.1; rw [hev_cmd] at hfits
  cases hs_eq : s with
  | messageDecrypt _ _ _ _ _ | messageDecryptSkipped _ _ _ _ _ _ =>
    rw [hs_eq] at hrm
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpath⟩ := hrm
    exact False.elim (hnotActive q hparse_stdin (hpath q hparse_wire).1)
  | bobStart b a kh regA mh pqIdx spqrMsgIdx =>
    rw [hs_eq] at hrm
    have hb_eq : b = ks.bob := Option.some.inj (hev_party ▸ hrm.2.1); have ha_eq : a = ks.alice := hrm.2.2.2.1; subst hb_eq ha_eq
    let tr := runTraceN ks (ss₁ ++ pre)
    have hreach : tr.Reachable reachability := reachable_prefix_of_modelRunWFN_rn (ss₂ := s :: tail) (by simpa [hss_eq, List.append_assoc, hs_eq] using hE.2.2.2.1)
    have hreach' : (runTraceN ks ((ss₁ ++ pre) ++ [s])).Reachable reachability :=
      reachable_prefix_of_modelRunWFN_rn (ss₂ := tail) (by simpa [hss_eq, List.append_assoc, hs_eq] using hE.2.2.2.1)
    obtain ⟨w⟩ := step_bobStart_ok_rn hev_cmd hev_exit hrm
    obtain ⟨hnext, hopk_match, hrep, hrng_fn, hpath⟩ := bobStart_vis_extract_rn hev_cmd hev_exit hrm w
    let tr' := bobStartTr tr ks.bob ks.alice w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m
    have htr'_eq : runTraceN ks ((ss₁ ++ pre) ++ [s]) = tr' := by
      unfold runTraceN; rw [runSteps_append, hs_eq]; exact hnext
    have hreach_tr' : tr'.Reachable reachability := htr'_eq ▸ hreach'
    have hrng_eq : g.σ tr.length 32 = c.coins ∧ gamma interp S g (randTerm tr.length 32) = c.coins :=
      hrng_fn hcoins fun v hv hrng ts n hn hmem => hE.2.2.1.1 v (by rw [hvis_eq]; exact List.mem_append_right _ hv) hrng ts n hn hmem
    have hprov : BobKeyProvKg ks.alice ks.bob tr :=
      bobKeyProvKg_runSteps_rn (ss₁ ++ pre) (matchesEventsAtKeygen_no_setup_corrupt_rn (matchesEventsAtKeygen_append_invisible_rn hpre hE₁.2.2.2.2)) (bobKeyProvKg_setupTraceN_rn hwf.1)
    obtain ⟨hikB_eq, hspk_eq, hikA_eq, hpq_fn, hopk_none_fn, hopk_some_fn⟩ := bobStartOk_key_prov_rn hprov w hparse_wire hopk_match hpath
    have hpqsk_eq : w.pqsk = pqskTerm := hpq_fn m.kpkId pqskTerm hq_kpk hpqT
    have hnkm_pf : ¬ DY.Libsignal.Composed.Refinement.Keygen.KyberMismatchOnKeygen interp kyber1024KeyPair ks S g pf ⟨w.ek, w.ct, w.raw⟩ := by
      rintro ⟨kid, pqT, sd, eT, ctW, ssW, h1, h2, h3, h4, h5, h6, h7, h8⟩
      exact hnrc ⟨evs, ev, [], ss₁ ++ pre, tail, .bobStart ks.bob ks.alice kh regA mh pqIdx spqrMsgIdx, vis₁, out, rfl,
        by simpa [List.append_assoc, hs_eq] using hss_eq, ⟨peer, hev_cmd⟩, hev_exit,
        matchesEventsAtKeygen_append_invisible_rn hpre hE₁.2.2.2.2,
        ⟨q, w.ek, w.ct, w.raw, hparse_wire, rpkT_getMessageSentAt_of_at? w.hek,
         rpkT_getMessageSentAt_of_at? w.hct, rpkT_getMessageSentAt_of_at? w.hmsg,
         ⟨kid, pqT, sd, eT, ctW, ssW, by rw [hq_kpk]; exact h1, h2, h3, h4, h5, by rw [hq_kct]; exact h6, h7, h8⟩⟩⟩
    have hlay := Symbolic.Proofs.Keygen.SlotEnv.setupTraceN_full_layout ks hwf
    have hγ_ikA : gamma interp S g (randTerm 0 32) = keygenIkSec ks.coinsA := by
      rw [gamma_randTerm_pos _ _ _ 0 32 (by omega), ghost_sigma_of_setup_rnd hE hlay.rnd_ikA]; rfl
    have hγ_ikB : gamma interp S g (randTerm 5 32) = keygenIkSec ks.coinsB := by
      rw [gamma_randTerm_pos _ _ _ 5 32 (by omega), ghost_sigma_of_setup_rnd hE hlay.rnd_ikB]; rfl
    have hγ_spk : gamma interp S g (randTerm 10 32) = keygenSpkSec ks.coinsB := by
      rw [gamma_randTerm_pos _ _ _ 10 32 (by omega), ghost_sigma_of_setup_rnd hE hlay.rnd_spkB]; rfl
    have hγ_pq : gamma interp S g pqskTerm = kseed := by
      rcases hky_cases with ⟨_, rfl, rfl⟩ | ⟨kidx, hkidx, _, rfl, rfl⟩
      · rw [gamma_randTerm_pos _ _ _ 16 64 (by omega), ghost_sigma_of_setup_rnd hE hlay.rnd_lrB]; rfl
      · rw [gamma_randTerm_pos _ _ _ (26 + 10 * kidx) 64 (by omega), ghost_sigma_of_setup_rnd hE (hlay.bob_pairs kidx hkidx).2.2.2.1]
        unfold DY.Libsignal.Composed.Refinement.Keygen.KeygenSetup.fresh; dsimp only
        repeat first | rw [ite_eq_right_iff.mpr fun h => by omega] | rw [ite_eq_left_iff.mpr fun h => by omega]
        congr 1; omega
    obtain ⟨_, _, _, ⟨q₁, hq₁_w, hbk₁, hct₁, _, _⟩, q₂, hq₂_w, ⟨msg', hparse', hwire_g, hmac_g, hspqr_mac, hct_g, hrk_g, hpqr_g, hcnt_g, hver_g⟩⟩ := hrep
    rw [hparse_wire] at hq₁_w hq₂_w; cases Option.some.inj hq₁_w; cases Option.some.inj hq₂_w; rw [w.hparse] at hparse'; cases Option.some.inj hparse'
    have hγ_ek_ec : djbKey m.baseKey = ecKey (gamma interp S g w.ek) := hq_bk.symm.trans hbk₁
    have hγ_ek : gamma interp S g w.ek = ekBytes pf := by
      unfold djbKey ecKey at hγ_ek_ec; rw [Symbolic.Swarm.CREF.Cli.Slots.ekBytes_preKeyFieldsOf]; exact (List.cons.inj hγ_ek_ec).2.symm
    have hγ_ct : gamma interp S g w.ct = m.kyberCt.toList := by
      rw [hq_kct] at hct₁; have h1 := Option.some.inj hct₁; unfold kyberKey at h1; exact (List.cons.inj h1).2.symm
    have hγ_eq : ∀ t, gamma interp' S g t = gamma interp S g t := fun t => congrFun (congrFun (congrFun (Symbolic.Swarm.CREF.Cli.gamma_interpOfParams interp realPEParams) S) g) t
    have hExt' := Symbolic.Swarm.CREF.Cli.externContractsHoldCli_interpOfParams realPEParams hcontracts
    obtain ⟨hInit', hRecvState'⟩ := realOpaqueSem_spqr_interpOfParams_rn hmatch
    have hγ_kem : gamma interp' S g ((errToOption (DY.PQKem.kemDecap w.pqsk w.ct)).getD (DY.PQKem.kemRejKey w.pqsk w.ct)) =
        (kyberDecapsBytes interp' r m.kyberCt.toList).getD [] := by
      rw [hγ_eq, hpqsk_eq, gamma_bobKemShare_kg_rn hE.2.1 hnkm_pf rfl hpqT hseed_eq hseed_mem hγ_pq rfl (by simp) hγ_ct,
        syntheticSetupKg_rn_kyberDecapsBytes]
      dsimp only [interp']
      rw [Symbolic.Swarm.CREF.Cli.interpOfParams_other interp realPEParams kyberDecapsSymbol _ (by decide)]
    have hsec_r := syntheticSetupKg_rn_secretBytes ks hwf kseed opkSec?
    have hγ_opk : Option.map (gamma interp' S g) (w.opk.map (DY.Libsignal.PQXDH.agree w.ek ·)) =
        pf.preKeyId.map (fun _ => dhAgreeBytes interp' (secretBytes r 6) (ekBytes pf)) := by
      rcases hopk_cases with ⟨hop_none, rfl, rfl⟩ | ⟨oidx, hoidx, hop_some, hopT, rfl, rfl⟩
      · simp [pf, rpkNew_preKeyFieldsOf, hop_none, hopk_none_fn (hq_opk.trans hop_none)]
      · have hγ_o : gamma interp' S g (randTerm (22 + 10 * oidx) 32) = keygenOpkSec ks.coinsB oidx := by
          rw [hγ_eq, gamma_randTerm_pos _ _ _ (22 + 10 * oidx) 32 (by omega), ghost_sigma_of_setup_rnd hE (hlay.bob_pairs oidx hoidx).1]
          unfold DY.Libsignal.Composed.Refinement.Keygen.KeygenSetup.fresh; dsimp only
          repeat first | rw [ite_eq_right_iff.mpr fun h => by omega] | rw [ite_eq_left_iff.mpr fun h => by omega]
          congr 1; omega
        simp only [pf, rpkNew_preKeyFieldsOf, hop_some, hopk_some_fn (BitVec.ofNat 32 (oidx + 1)) (randTerm (22 + 10 * oidx) 32) (hq_opk.trans hop_some) hopT, Option.map_some, Option.some.injEq]
        rw [gamma_agree interp' hExt'.1, hγ_o, hγ_eq, hγ_ek, hsec_r.2.2.2 _ rfl]; rfl
    have hrel0 : ∀ s0 : CryptoGames.LibsignalSessionApi.Session (List (BitVec 8)), AcceptSt0ModelInvs interp' r pf s0.state →
        StateRel interp' S g (bobInitSt ks.alice w.out.ikB w.out.ikA w.out.keys w.out.spkSk w.msg.ratchetKey)
          (sessionToRecordRec (rpkSessionNorm (rpkSpkPub interp' r) s0)) := fun s0 hs0 =>
      rpkT1_rel0_kg_rn hExt'.1 hwf hInit' w hikB_eq hspk_eq hikA_eq (hγ_eq _ |>.trans hγ_ikA) (hγ_eq _ |>.trans hγ_ikB)
        (hγ_eq _ |>.trans hγ_spk) (keygenSpkSec_length_rn hwf.2.2.2.2.2) (hγ_eq _ |>.trans hγ_ek) hγ_opk hγ_kem rfl s0 hs0
    have hPk_eq : gamma interp' S g w.msg.ratchetKey = pf.inner.senderRatchetKey.bytes.toList := by rw [hγ_eq, hrk_g, hinner_eq]; rfl
    have hPkLen : (gamma interp' S g w.msg.ratchetKey).length = 32 := hPk_eq ▸ hrk_len
    have hTheir : pf.inner.senderRatchetKey = ⟨DY.Libsignal.TripleRatchet.Refinement.vec32 (gamma interp' S g w.msg.ratchetKey)⟩ := by
      rw [hPk_eq]; cases pf.inner.senderRatchetKey with | mk v => congr 1; apply Subtype.ext; change v.toList = (v.toList ++ List.replicate 32 0#8).take 32; rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    have hCtr : UInt32.ofBitVec pf.inner.counter = w.msg.counter := by
      rw [← UInt32.ofBitVec_toBitVec w.msg.counter]; congr 1; apply BitVec.eq_of_toNat_eq
      change pf.inner.counter.toNat = w.msg.counter.toNat; rw [show pf.inner.counter = q.inner.counter by simp [pf, rpkNew_preKeyFieldsOf, hinner_eq]]; exact hcnt_g.symm
    have hSpqr : ∀ (st0 : SessionState HwBytes) newPqr key, AcceptSt0ModelInvs interp' r pf st0 →
        (pureSpqrEmptyAsNone (sha256CompressFunction interp')
          (mlkemOf interp') (hmacFnOf interp')).recv st0.pqRatchetState pf.inner.pqRatchet = Except.ok (newPqr, key) →
        gamma interp' S g w.spqr' = newPqr := fun st0 newPqr key hst0 hrecv => by
      let s_tmp : CryptoGames.LibsignalSessionApi.Session (List (BitVec 8)) :=
        { state := st0, pendingPreKey := none, pendingKyberPreKey := none, aliceBaseKey := pf.baseKey.take 33, remoteRegistrationId := 0#32, localRegistrationId := r.regIdB }
      have hpq0 : st0.pqRatchetState = gamma interp' S g (DY.Spqr.spqrInit w.keys.pqr DY.Libsignal.TripleRatchet.spqrB2A) := by
        simpa [sessionOf, bobInitSt, Symbolic.Swarm.CREF.BobStartOk.out, bobOut,
          Symbolic.Swarm.CREF.TR.eraseSkipped, Symbolic.Swarm.CREF.TR.eraseUnmodelled, sessionToRecordRec,
          sessionToSessionRec, rpkSessionNorm, s_tmp] using congrArg (·.pqRatchetState) (hrel0 s_tmp hst0).2
      exact Symbolic.Swarm.CREF.CliPure.rpkT1_spqr_of_faithfulInner hRecvState' w
        ⟨w.msg, w.hparse, (hγ_eq _).trans (by rw [hwire_g, show pf.message = q.message from hminner]), (hγ_eq _).trans (by rw [hmac_g, show pf.message = q.message from hminner]), hspqr_mac,
         (hγ_eq _).trans (by rw [hct_g, hinner_eq]; rfl), hPk_eq, by rw [hγ_eq, hpqr_g, hinner_eq]; rfl,
         hcnt_g.trans (by rw [hinner_eq]; rfl), hver_g.trans (by rw [hinner_eq]; rfl)⟩ st0 newPqr key hpq0 hrecv
    obtain ⟨rec_new, hb_new_eq, hrel_new', hsk_new', hnd_new'⟩ :=
      rpkT1_core_tr_rn hExt'.1 hTie w hreach hrel0 (Symbolic.Swarm.CREF.CliPure.rpkT1_rkLen w)
        (by rw [hγ_eq, hspk_eq, hγ_spk]; exact keygenSpkSec_length_rn hwf.2.2.2.2.2) hTheir hPkLen hrng_eq.1 hcoins hCtr hSpqr
        (rpk_skipped_fresh_kg_rn hreach w (hpath q hparse_wire).2.1 hbk₁ hq_kpk (hpqsk_eq ▸ hpqT))
    obtain ⟨bobIdx, hbob_get, hbob_cur⟩ := rpkR_final_current_tr_rn w
    have hrec_bob_new : RecordEntryInvKg interp S g tr' ks.bob b_new :=
      ⟨rec_new, rpkR_finalSt w, bobIdx, Or.inl hb_new_eq, hbob_get, hbob_cur,
       (stateRel_interpOfParams_iff_rn interp S g _ _).mp hrel_new',
       fun ch hch kv hkv => let ⟨pk, rIdx, srcIdx, skIdx, seed, h1, h2, h3, h4, h5, h6⟩ := hsk_new' ch hch kv hkv
         ⟨pk, rIdx, srcIdx, skIdx, seed, h1, h2, h3, (hγ_eq _).symm.trans h4, by rw [← hγ_eq]; exact h5, h6⟩,
       trKeyShape_rpkR_finalSt_rn w (by rw [hrng_eq.2]; exact hcoins), hnd_new'⟩
    have hrole_tr' : RoleSnapshotsKg ks tr' := bobStartTr_roleSnapshots_rn hwf.1 w hi_pre.roles
    have hi_step : StepInvAtKg interp ks S g ((ss₁ ++ pre) ++ [s]) t' (evs ++ [.run ev]) accepted' :=
      { recInv := fun p b hb => by
          rw [htr'_eq]; by_cases hpb : p = ks.bob
          · subst hpb; refine ⟨Or.inr rfl, ?_⟩
            rcases hrecB_case with ⟨hrec_eq, _⟩ | ⟨x_old, g_old, rr_arch, hrec_eq, harch_eq, _, hstrip, _⟩
            · rw [hrec_eq] at hb; cases Option.some.inj hb; exact hrec_bob_new
            · rw [hrec_eq] at hb; cases Option.some.inj hb
              exact recordEntryInvKg_with_previous_rn (prev := rr_arch.previous) (by rw [harch_eq]; dsimp only [b_new]; rw [← hstrip]; unfold recordBytes; simp) hrec_bob_new
          · rw [hrec_other p hpb] at hb; obtain ⟨hp_ab, hri⟩ := hi_pre.recInv p b hb; exact ⟨hp_ab, bobStartTr_recordEntryInv_other_rn hpb w hri⟩
        recCanon := fun p b hb => by
          rw [htr'_eq, hinitIds_eq]; by_cases hpb : p = ks.bob
          · subst hpb
            rcases hrecB_case with ⟨hrec_eq, hcan_new⟩ | ⟨_, _, rr_arch, hrec_eq, harch_eq, hprev_ne, hstrip, hcan_new⟩
            · rw [hrec_eq] at hb; cases Option.some.inj hb; exact Or.inl ⟨hcan_new, bobStartTr_pendingPreKey_bob_none_rn hwf.1 w hreach_tr' hrole_tr'⟩
            · rw [hrec_eq] at hb; cases Option.some.inj hb; exact Or.inr (Or.inr ⟨rr_arch, harch_eq, hprev_ne, by rw [hstrip]; exact hcan_new⟩)
          · rw [hrec_other p hpb] at hb
            have hpa : p = ks.alice := (hi_pre.recInv p b hb).1.resolve_right hpb; subst hpa
            exact bobStartTr_recordCanon_alice_rn hwf.1 hreach w (hi_pre.recCanon ks.alice b hb)
        pkTrack := by
          rw [htr'_eq]
          obtain ⟨hbd_lr, hbd_pq, hopk_tr'⟩ := bobStartTr_bobDone_and_opkUsed_rn tr ks.bob ks.alice w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m
          have hrt_inj : ∀ {t1 t2 s1 s2 : Nat}, randTerm t1 s1 = randTerm t2 s2 → t1 = t2 := fun h => by
            have hv := congrArg (fun b : DY.Bytes => b.view? DY.Random.Random) h
            simp only [randTerm, DY.BytesView.view_pack, Option.some.injEq, DY.Random.Random.mk.injEq] at hv; exact hv.1
          have hpqpk_out : w.out.pqpk = DY.PQKem.kemPk pqskTerm := by dsimp only [Symbolic.Swarm.CREF.BobStartOk.out, bobOut]; rw [hpqsk_eq]
          exact
            { lr_baseKeys_iff := fun bk => by
                rw [hacc'_eq, hbd_lr, hpqpk_out]
                rcases hky_cases with ⟨hk1, rfl, _⟩ | ⟨kidx, hkidx, hk_id, rfl, _⟩
                · simp only [hk1, ↓reduceIte, List.mem_append, List.mem_singleton]
                  exact ⟨fun h => h.elim (fun hm => let ⟨ek, hek, heq⟩ := (hi_pre.pkTrack.lr_baseKeys_iff bk).mp hm; ⟨ek, Or.inl hek, heq⟩) (fun h => ⟨w.ek, Or.inr rfl, h ▸ hγ_ek_ec⟩),
                    fun ⟨ek, hek, heq⟩ => hek.elim (fun h0 => Or.inl ((hi_pre.pkTrack.lr_baseKeys_iff bk).mpr ⟨ek, h0, heq⟩)) (fun h => Or.inr (heq.trans (h ▸ hγ_ek_ec.symm)))⟩
                · have hne1 : m.kpkId ≠ 1#32 := by have := hwf.2.2.2.1; rw [hk_id]; intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
                  have hne_pk : DY.PQKem.kemPk (randTerm (26 + 10 * kidx) 64) ≠ DY.PQKem.kemPk (randTerm 16 64) := fun h => by have := hrt_inj (kemPk_inj h); omega
                  simp only [hne1, hne_pk, ↓reduceIte, List.append_nil]; exact hi_pre.pkTrack.lr_baseKeys_iff bk
              ot_kyber_fresh_of_unused := fun stX hX kidx hkidx hsome => by
                obtain ⟨hsome0, hne_kid⟩ := hkot_pres kidx hkidx ((bob_key_presence_transfer_rn hwf hB' hX).1 kidx hkidx hsome)
                rw [hbd_pq, hpqpk_out, List.mem_append, List.mem_singleton]
                rintro (h0 | h1)
                · exact hi_pre.pkTrack.ot_kyber_fresh_of_unused stB (by simpa [PqBobInvFor, hboF] using hB) kidx hkidx hsome0 h0
                · rcases hky_cases with ⟨_, rfl, _⟩ | ⟨kidx', _, hk_id, rfl, _⟩
                  · have := hrt_inj (kemPk_inj h1); omega
                  · have hts := hrt_inj (kemPk_inj h1)
                    have hk_eq : kidx = kidx' := by omega
                    subst hk_eq; exact hne_kid hk_id.symm
              bob_opk_unused_of_present := fun stX hX oidx hoidx hsome => by
                obtain ⟨hsome0, hne_oid⟩ := hot_pres oidx hoidx ((bob_key_presence_transfer_rn hwf hB' hX).2 oidx hoidx hsome)
                rw [hopk_tr', hi_pre.pkTrack.bob_opk_unused_of_present stB (by simpa [PqBobInvFor, hboF] using hB) oidx hoidx hsome0, Bool.false_or]
                dsimp only [Symbolic.Swarm.CREF.BobStartOk.out, bobOut]
                rcases hopk_cases with ⟨hop_none, _, _⟩ | ⟨oidx', _, hop_some, hopT, _, _⟩
                · rw [hopk_none_fn (hq_opk.trans hop_none)]; rfl
                · rw [hopk_some_fn (BitVec.ofNat 32 (oidx' + 1)) (randTerm (22 + 10 * oidx') 32) (hq_opk.trans hop_some) hopT]
                  simp only [Option.map_some, decide_eq_false_iff_not, not_and]; intro _ heq
                  have hts := hrt_inj (Symbolic.Swarm.COMPOSED.CompTermAlgebra.dhPk_inj heq)
                  have ho_eq : oidx' = oidx := by omega
                  subst ho_eq; exact hne_oid hop_some
              alice_opk_unused := fun opk => by rw [hopk_tr', hi_pre.pkTrack.alice_opk_unused opk, Bool.false_or]; cases w.out.opk <;> simp [hwf.1.symm] }
        bobBaseKey := fun rr hrr stateIdx st hget hcur => by
          rw [htr'_eq] at hget hcur ⊢; rw [(hrrB_bk rr hrr).trans hγ_ek_ec]
          exact Symbolic.Swarm.CREF.bksS_bobStartTr w (fun i st₀ hat => by rw [hrole_tr' ks.bob st₀ i hat]; exact decide_eq_false hwf.1.symm) stateIdx st hget hcur
        nsBound := by rw [htr'_eq, hsent_eq]; exact bobStartTr_nsBound_rn w hi_pre.nsBound
        chist := by rw [htr'_eq]; exact bobStartTr_cHist_rn (Symbolic.Proofs.Keygen.SlotEnv.runSteps_le _ _) (skippedKeySrcLt_runTraceN_rn ks _) w hi_pre.chist (by rw [← hγ_eq]; exact hPkLen) (by rw [← hγ_eq, hPk_eq]; exact hrk_low)
        roles := by rw [htr'_eq]; exact hrole_tr' }
    rw [show ss = ((ss₁ ++ pre) ++ [s]) ++ tail by simpa [List.append_assoc, hs_eq] using hss_eq]
    exact Symbolic.Proofs.Keygen.SlotEnv.stepInvAtKg_of_appendsOnlyEnv
      (by unfold runTraceN; rw [runSteps_append ((ss₁ ++ pre) ++ [s]) tail]; exact Symbolic.Proofs.Keygen.SlotEnv.appendsOnlyEnv_of_all_invisible tail _ htail)
      rfl hi_step
  | _ => rw [hs_eq] at hfits; exact False.elim hfits

private abbrev partyInvFor_alice_accepted_rn := @Symbolic.Proofs.DyWP.StepWP.partyInvFor_alice_accepted_mono

private theorem markKyberUsed_with_session_none_rn {st st1' : PqParty} {m : PreKeyMessageFields}
    (h : markKyberUsed { st with session := none } m = some st1') :
    ∃ st1, markKyberUsed st m = some st1 ∧ st1' = { st1 with session := none } := by
  unfold markKyberUsed at h ⊢; dsimp only at h ⊢
  cases hlk : List.lookup m.kpkId st.kyberOneTime with
  | some ko => cases ko with
    | some _ => simp only [hlk, Option.some.injEq] at h ⊢; exact ⟨_, rfl, h.symm⟩
    | none => simp only [hlk] at h ⊢; cases hlr : List.lookup m.kpkId st.kyberLastResort with | none => simp [hlr] at h | some _ => simp only [hlr] at h ⊢; split_ifs at h ⊢; exact ⟨_, rfl, (Option.some.inj h).symm⟩
  | none => simp only [hlk] at h ⊢; cases hlr : List.lookup m.kpkId st.kyberLastResort with | none => simp [hlr] at h | some _ => simp only [hlr] at h ⊢; split_ifs at h ⊢; exact ⟨_, rfl, (Option.some.inj h).symm⟩

/-- Slot 5 (`CliKeygenSlotContracts.recvPrekeyNoMatch`): preserves `StepInvKg` across every
non-whisper Bob `recv` call whose pre-key message does not match Bob's existing session (all 4
non-whisper reject arms, fresh `stB.session = none` pre-key accept/reject, and archived no-match
`stB.session = some (x, g)` pre-key accept/reject), or exhibits `NextEventCollidesKeygen`. -/
theorem recv_prekey_no_step_explained {Rel : Inputs → Option Outcome → Prop} {interp : ExternInterpretation}
    (hcontracts : ExternContractsHoldKeygen interp) (hmatch : RealPrimsMatchKg interp)
    (hpost : Symbolic.Proofs.Keygen.SlotEnv.PostBootCliCorrectFor Rel)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {kb : KeygenBoot Rel ks}
    {t : CliTurnKg} {evs : List CliEventKg} {accepted : List HwBytes}
    {c : CliCallKg} {peer : Address} {i : Inputs} {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
    (hinv : StepInvKg interp ks kb t evs accepted)
    (hvc : ValidCallKeygen ks kb.rawDirB t c) (hbob : c.party = ks.bob) (hcmd : c.cmd = .recv peer)
    (hnw : c.stdin.head? ≠ some wireWhisperTag)
    (hnomatch : ∀ (stB : PqParty) (x : RecordExtras) (g_s : GhostState HwBytes) (body : HwBytes) (q : PreKeyFields),
      PartyInvFor interp realPEParams ks accepted ks.bob stB (t.dirs ks.bob) →
      stB.session = some (x, g_s) → c.stdin = wirePrekeyTag :: body → parsePreKey body = some q → ¬ PqFieldsMatch x g_s q)
    (hin : InputsForKg c (t.dirs c.party) i) (hrun : Rel i (some (.exited code out files))) :
    (∃ accepted', StepInvKg interp ks kb (t.after ks c code out files)
      (evs ++ [.run (runEventOfKg c (some (code, out)))]) accepted') ∨
    ∃ g ss vis, ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs ∧
      DY.Libsignal.Composed.Refinement.Keygen.NextEventCollidesKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs (runEventOfKg c (some (code, out))) := by
  have hbo := hvc.2.2.2.1; have hboF : t.bobOff = false := by cases h : t.bobOff with | false => rfl | true => exact absurd hbob (hbo h)
  obtain ⟨stB, hB_bob⟩ := hinv.dirInv.2.1
  have hB : PartyInvFor interp realPEParams ks accepted ks.bob stB (t.dirs ks.bob) := by
    simpa [PqBobInvFor, hboF] using hB_bob
  have hpartyB : stB.party = .B := by rw [hB.party_eq, Symbolic.Proofs.Keygen.PqPartyInvN.partyTagOf_bob hwf.1]
  have hbnd : DY.Libsignal.Composed.Refinement.Keygen.FilesBoundedKg (t.dirs ks.bob) := hbob ▸ hvc.2.2.1
  have hcoins : c.coins.length = 32 := by have h1 := hvc.1; rw [hcmd] at h1; exact h1
  have hvc_recv := hvc.2.2.2.2; rw [hcmd] at hvc_recv
  have hpeer_eq : peer = ks.aliceAddr := by rw [hvc_recv.2.1, hbob]; unfold peerOfPair; simp [hwf.1.symm]
  have hbundle : c.bundle = [] := hvc_recv.2.2.1
  have hpeer_valid : ValidCliAddress (addrOfParty ks.aliceAddr ks.bobAddr stB.party.other) := by rw [hpartyB]; exact hwf.2.1.1
  have hwfB : PqxdhPartyInSpecDomainFor realPEParams ks.aliceAddr ks.bobAddr stB := wfPqFor_of_partyInvFor_bounded_rn hwf hB hbnd
  have hinB : InputsForKg c (t.dirs ks.bob) i := hbob ▸ hin
  let rc : BitVec 256 := bytesToKey32 c.coins
  have hrc_eq : keyToBytes32 rc = c.coins := Symbolic.Swarm.CREF.Cli.keyToBytes32_bytesToKey32 hcoins
  obtain ⟨seen₀, hklr₀, _, _⟩ := by have h1 := hB.kyberLastResort_inv; rwa [coinsOfParty_bob hwf.1] at h1
  have hdeq_B : DirReadEquiv (t.dirs ks.bob) (filesOf (encodeDirForAddrs realPEParams (addrOfParty ks.aliceAddr ks.bobAddr stB.party) (addrOfParty ks.aliceAddr ks.bobAddr stB.party.other) stB)) := by
    have h1 := hB.dir_read_equiv
    rwa [show addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob = addrOfParty ks.aliceAddr ks.bobAddr stB.party by unfold addrOfPair; rw [hpartyB]; simp [hwf.1.symm, addrOfParty],
         show peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob = addrOfParty ks.aliceAddr ks.bobAddr stB.party.other by unfold peerOfPair; rw [hpartyB]; simp [hwf.1.symm, addrOfParty, Party.other]] at h1
  obtain ⟨hin_valid, hargv, hstdin_i, hfs⟩ :=
    Symbolic.Proofs.DyWP.FsBootEnv.isFsTwin_pqInputsFor_of_inputsForKg realPEParams ks.aliceAddr ks.bobAddr (st := stB)
      (cmd := .recv (addrOfParty ks.aliceAddr ks.bobAddr stB.party.other)) (refExtra := []) (coins := keyToBytes32 rc) (stdin := c.stdin)
      hpeer_valid hklr₀ hdeq_B hinB (by rw [hcmd, hpeer_eq, hpartyB]; rfl) (fun _ _ h => by rw [hcmd] at h; cases h)
      rfl hrc_eq.symm (fun _ h => nomatch h) (fun _ h _ _ => nomatch h) (by rw [hbundle]; exact fun _ h => nomatch h) (by rw [hbundle])
      (fun _ => filesOf_eq_none_of_forall_ne (fun _ h => by cases h) (fun _ h _ => by cases h))
  have hsb := hvc.2.1; unfold DY.Libsignal.Composed.Refinement.Keygen.StdinBoundedKg at hsb; rw [hcmd] at hsb
  have hstdin_lt : c.stdin.length < 2 ^ 32 := hsb.2.1 hnw
  let Goal : Prop :=
    (∃ accepted', StepInvKg interp ks kb (t.after ks c code out files)
      (evs ++ [.run (runEventOfKg c (some (code, out)))]) accepted') ∨
    ∃ g ss vis, ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs ∧
      DY.Libsignal.Composed.Refinement.Keygen.NextEventCollidesKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs (runEventOfKg c (some (code, out)))
  have hreject_done : ∀ {c₁ : Nat}, c₁ ≠ 0 →
      OutcomeDirReadEquiv (filesOf (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr stB c.stdin rc).files) (filesOf i.files)
        (.exited c₁ [] (filesOf (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr stB c.stdin rc).files)) (.exited code out files) → Goal := fun hc₁ hodeq => by
    obtain ⟨hcode_eq, _, hdeq_out, hpub_out⟩ := scrubDir_after_recv_reject_rn realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hklr₀ hdeq_B hinB hbundle hrc_eq hodeq
    exact Or.inl ⟨accepted, Symbolic.Proofs.Keygen.SlotEnv.stepInvKg_rejected_run hwf (hcode_eq ▸ hc₁) (Or.inr hbob) hbo (hbob.symm ▸ hdeq_out) (hbob.symm ▸ hpub_out) hinv⟩
  by_cases hnpk : c.stdin.head? ≠ some wirePrekey
  · have hodeq := hpost.recvOther ks.aliceAddr ks.bobAddr hwf.2.1 stB c.stdin rc i code out files hwfB hstdin_lt hnw hnpk hin_valid hargv hstdin_i hfs hrun
    split_ifs at hodeq <;> exact hreject_done (by omega) hodeq
  · push Not at hnpk; cases hst_cons : c.stdin with
    | nil => rw [hst_cons] at hnpk; cases hnpk
    | cons hd body =>
      rw [hst_cons] at hnpk; have hhd : hd = wirePrekeyTag := Option.some.inj hnpk; subst hhd
      have hbody_lt : body.length < 2 ^ 32 := by rw [hst_cons] at hstdin_lt; simp at hstdin_lt; omega
      by_cases hcap : (wirePrekeyTag :: body).length > stdinCapBytes
      · exact hreject_done (by omega) (hst_cons.symm ▸ hpost.recvOverStdinCap ks.aliceAddr ks.bobAddr hwf.2.1 stB body rc i code out files hwfB (hst_cons ▸ hstdin_lt) hcap hin_valid (hst_cons ▸ hargv) (hst_cons ▸ hstdin_i) (hst_cons ▸ hfs) hrun)
      · have hcap_le : (wirePrekey :: body).length ≤ stdinCapBytes := Nat.not_lt.mp hcap
        cases hparse : parsePreKey body with
        | none => exact hreject_done (by omega) (hst_cons.symm ▸ hpost.recvPrekeyReject ks.aliceAddr ks.bobAddr hwf.2.1 stB body rc i code out files hwfB hbody_lt hcap_le hparse hin_valid (hst_cons ▸ hargv) (hst_cons ▸ hstdin_i) (hst_cons ▸ hfs) hrun)
        | some q =>
          cases hpm : preKeyOfBody? body with
          | none => exact hreject_done (by omega) (hst_cons.symm ▸ hpost.recvPrekeyUntyped ks.aliceAddr ks.bobAddr hwf.2.1 stB body q rc i code out files hwfB hbody_lt hcap_le hparse hpm (fun x g hs => hnomatch stB x g body q hB hs hst_cons hparse) hin_valid (hst_cons ▸ hargv) (hst_cons ▸ hstdin_i) (hst_cons ▸ hfs) hrun)
          | some m =>
            let X := Symbolic.Swarm.CREF.Cli.Xof interp realPEParams
            obtain ⟨q', hq', hv4, hminner, hq_opk, hq_spk, hq_kpk, hq_kct, hq_bk, hq_ik, hq_try⟩ := preKeyOfBody?_some_inv hpm
            cases Option.some.inj (hparse.symm.trans hq')
            have hparse_wire : parsePreKeyWire c.stdin = some q := by rw [hst_cons]; unfold parsePreKeyWire; simpa using hparse
            have hmlt : m.inner.length + 2048 < 2 ^ 32 := by rw [hminner]; exact hsb.2.2.1 q hparse_wire
            have hmod_cases : ∀ (o₁ : Outcome),
                OutcomeMatchesModelExceptPathFor realPEParams ks.aliceAddr ks.bobAddr (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr stB (wirePrekey :: body) rc)
                  (sessionFile (addrOfParty ks.aliceAddr ks.bobAddr stB.party.other)) (pqRecvPrekeyModelFor X realPEParams ks.aliceAddr ks.bobAddr { stB with session := none } m rc) o₁ →
                OutcomeDirReadEquiv (filesOf (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr stB (wirePrekey :: body) rc).files) (filesOf i.files) o₁ (.exited code out files) →
                ((stB.session = none ∧ o₁ = pqxdhExpectedOutcomeFor realPEParams ks.aliceAddr ks.bobAddr (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr stB (wirePrekey :: body) rc)
                    (pqRecvPrekeyModelFor X realPEParams ks.aliceAddr ks.bobAddr { stB with session := none } m rc)) ∨
                  (∃ x_old g_old, stB.session = some (x_old, g_old) ∧ ¬ PqSessionMatches x_old g_old m ∧ PreKeyNoMatchKg ks t c ∧
                    (encodeRecordUnderExtras (fun _ => x_old) g_old).length < 2 ^ 31 ∧
                    NoMatchSessionFilePureFor X realPEParams ks.aliceAddr ks.bobAddr stB x_old g_old m rc o₁)) → Goal := by
              intro o₁ hagree hodeq hsess_case
              cases hmod : pqRecvPrekeyModelFor X realPEParams ks.aliceAddr ks.bobAddr { stB with session := none } m rc with
              | none => unfold OutcomeMatchesModelExceptPathFor at hagree; rw [hmod] at hagree; dsimp only [pqxdhExpectedOutcomeFor, Option.map, observe] at hagree; rw [hagree] at hodeq; cases hodeq
              | some opt => cases opt with
                | none => unfold OutcomeMatchesModelExceptPathFor at hagree; rw [hmod] at hagree; dsimp only [pqxdhExpectedOutcomeFor, Option.map, observe] at hagree; rw [hagree] at hodeq; exact hreject_done (by omega) (hst_cons.symm ▸ hodeq)
                | some res =>
                  rcases res with ⟨st_out, pt⟩
                  have hmod_u := hmod; unfold pqRecvPrekeyModelFor at hmod_u; dsimp only at hmod_u
                  cases htf : SignalMessage.tryFrom protoSignalCodec m.inner with
                  | error _ => rw [htf] at hmod_u; cases hmod_u
                  | ok inner =>
                    rw [htf] at hmod_u; change (if !stB.trusts ⟨⟨m.idPub⟩⟩ then some none else _) = _ at hmod_u
                    cases htrust : stB.trusts ⟨⟨m.idPub⟩⟩ with
                    | false => simp [htrust] at hmod_u
                    | true =>
                      simp only [htrust, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmod_u
                      have hpk_none : preKeysNamedBy { stB with session := none } m = preKeysNamedBy stB m := rfl
                      rw [hpk_none] at hmod_u
                      cases hk : preKeysNamedBy stB m with
                      | none => simp [hk] at hmod_u
                      | some k =>
                        simp only [hk] at hmod_u
                        cases hdec : LibsignalBinary.Proofs.Cli.AddressParamDefs.recvPrekeyStateFor X realPEParams ks.aliceAddr ks.bobAddr stB.party stB.me k m rc with
                        | none => rw [hdec] at hmod_u; cases hmod_u
                        | some dec_opt =>
                          rw [hdec] at hmod_u; cases dec_opt with
                          | none => cases hmod_u
                          | some triple =>
                            rcases triple with ⟨x', g', pt'⟩; dsimp only at hmod_u
                            cases hmk0 : markKyberUsed { stB with session := none } m with
                            | none => rw [hmk0] at hmod_u; cases hmod_u
                            | some st1_none =>
                              rw [hmk0] at hmod_u; injection hmod_u with h1; injection h1 with h2; injection h2 with hst_out_eq hpt_eq; subst pt'
                              obtain ⟨st1, hmk, hst1_eq⟩ := markKyberUsed_with_session_none_rn hmk0
                              have hst_out_canonical : st_out = { removeOpk st1 m with peerId := some ⟨⟨m.idPub⟩⟩, session := some (x', g') } := by
                                rw [← hst_out_eq, hst1_eq]; unfold removeOpk; cases m.opkId <;> rfl
                              obtain ⟨kseed, pqskTerm, opkSec?, opkTerm?, hspk_id, hspk_priv, hpqT, hseed_eq, hseed_mem, hksec, hky_cases, hopk_cases⟩ :=
                                bob_accept_key_terms_rn hwf (bobKeyStoreInvN_of_partyInvFor_rn hwf hB) hk hmk
                              have hmeB : stB.me = ⟨toByteVec 32 (keygenIkSec ks.coinsB), DY.Libsignal.Composed.Refinement.Keygen.keygenRegId ks.coinsB⟩ := by
                                have h1 := hB.me_eq; rwa [coinsOfParty_bob hwf.1] at h1
                              have hid_pub : m.idPub.toList = pubBytes interp (keygenIkSec ks.coinsA) := by
                                have hp := hB.peerId_eq; unfold CryptoVerification.SignalSession.PqParty.trusts at htrust; rw [hp] at htrust
                                have hid_eq := of_decide_eq_true htrust
                                rw [show Symbolic.Proofs.Keygen.PqPartyInvN.peerIkSecOf ks ks.bob = keygenIkSec ks.coinsA by unfold Symbolic.Proofs.Keygen.PqPartyInvN.peerIkSecOf; simp [hwf.1.symm]] at hid_eq
                                have hbytes := congrArg (fun id : IdentityKey => id.publicKey.bytes) hid_eq.symm
                                dsimp only at hbytes; rw [hbytes]
                                exact toByteVec_toList_of_len_rn (Symbolic.Swarm.CREF.Cli.pubBytes_length_of_modelAgree (P := realPEParams) hmatch (keygenIkSec_length_rn hwf.2.2.2.2.1))
                              obtain ⟨inner', dk, st_dec, htf', hspk_k, hkpk_k, hacc_k, hdec_rec, hx', hg', hrpq, hlen_bnew, _, hTie, hooo_new, hrr_new, hcan_new, hrk_len, hrk_low⟩ :=
                                bob_accept_record_bundle_for_rn hcontracts hmatch hwf hwfB hpartyB hmeB hid_pub hspk_priv hksec
                                  (hopk_cases.elim (fun ⟨h1, h2, h3, _⟩ => Or.inl ⟨h1, h2, h3⟩) (fun ⟨oidx, hoidx, h1, _, h2, h3, _⟩ => Or.inr ⟨oidx, hoidx, h1, h2, h3⟩))
                                  hcoins (hpartyB ▸ hdec)
                              have hinner'_eq : inner' = inner := Except.ok.inj (htf'.symm.trans htf); subst inner'
                              have hg'_party : g'.party = .B := by rw [hg']
                              have hq_inner_eq : q.inner = inner := by rw [htf] at hq_try; exact (Except.ok.inj hq_try).symm
                              let accepted' : List HwBytes := if m.kpkId = 1#32 then accepted ++ [djbKey m.baseKey] else accepted
                              have hprops_raw := fun d₀ => markKyberUsed_removeOpk_props_rn (d₀ := d₀) hwf hB hspk_id htrust hmk hrpq hg'_party
                              obtain ⟨hparty_st', ⟨seen', hklr_st'⟩, hnd_st', hpaths_st', hkot_pres, hot_pres, _⟩ := hprops_raw (scrubDir files)
                              have hdir_pair_of : ∀ {d₀ : DirectorySnapshot}, DirReadEquiv d₀ (filesOf (encodeDirForAddrs realPEParams (addrOfParty ks.aliceAddr ks.bobAddr st_out.party) (addrOfParty ks.aliceAddr ks.bobAddr st_out.party.other) st_out)) →
                                  DirReadEquiv d₀ (filesOf (encodeDirForAddrs realPEParams (addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) (peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) st_out)) := fun hde => by
                                rwa [show addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob = addrOfParty ks.aliceAddr ks.bobAddr st_out.party by unfold addrOfPair; rw [hst_out_canonical, hparty_st', hpartyB]; simp [hwf.1.symm, addrOfParty],
                                     show peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob = addrOfParty ks.aliceAddr ks.bobAddr st_out.party.other by unfold peerOfPair; rw [hst_out_canonical, hparty_st', hpartyB]; simp [hwf.1.symm, addrOfParty, Party.other]]
                              have hbranch_out : code = 0 ∧ out = pt ∧
                                  PqBobInvFor interp realPEParams ks accepted' (t.after ks c 0 out files).bobOff st_out ((t.after ks c 0 out files).dirs ks.bob) ∧
                                  SpqrOooBounded (pqStateOf (((t.after ks c 0 out files).records ks ks.bob).getD [])) ∧
                                  (∃ bB, (t.after ks c 0 out files).records ks ks.bob = some bB) ∧
                                  (((t.after ks c 0 out files).records ks ks.bob = some (encodeRecordUnderExtras (fun _ => x') g') ∧ ((encodeRecordUnderExtras (fun _ => x') g').length < 2 ^ 32 - 2 ^ 20 → SteadyRecordCanonKg (encodeRecordUnderExtras (fun _ => x') g'))) ∨
                                   (∃ (x_old : RecordExtras) (g_old : GhostState HwBytes) (rr_arch : RecordRec), (t.after ks c 0 out files).records ks ks.bob = some (noMatchRecordBytes x_old g_old x' g') ∧ noMatchRecordBytes x_old g_old x' g' = recordBytes rr_arch ∧ rr_arch.previous ≠ [] ∧
                                     recordBytes { rr_arch with previous := [] } = encodeRecordUnderExtras (fun _ => x') g' ∧ ((encodeRecordUnderExtras (fun _ => x') g').length < 2 ^ 32 - 2 ^ 20 → SteadyRecordCanonKg (encodeRecordUnderExtras (fun _ => x') g')))) ∧
                                  (∀ rr : RecordRec, (t.after ks c 0 out files).records ks ks.bob = some (recordBytes rr) → rr.current.aliceBaseKey = djbKey m.baseKey ∧ rr.current.pendingKyberPreKey = none) := by
                                rcases hsess_case with ⟨hsess_none, ho₁_eq⟩ | ⟨x_old, g_old, hsess_some, _, hnm_kg, hlen_old, hnm_file⟩
                                · rw [ho₁_eq, hmod] at hodeq; dsimp only [pqxdhExpectedOutcomeFor, Option.map, observe] at hodeq
                                  obtain ⟨hcode0, hout_pt, hdeq_acc, hpub_acc⟩ := scrubDir_after_recv_accept_rn realPEParams ks.aliceAddr ks.bobAddr hpeer_valid (hst_out_canonical ▸ hparty_st') (hst_out_canonical ▸ hklr_st') (hst_out_canonical ▸ hpaths_st') hinB hbundle hrc_eq hodeq
                                  have hB_acc : PartyInvFor interp realPEParams ks accepted' ks.bob st_out (scrubDir files) := by
                                    rw [hst_out_canonical]; exact (hprops_raw (scrubDir files)).2.2.2.2.2.2 (hst_out_canonical ▸ hdir_pair_of hdeq_acc) hpub_acc
                                  have hnot_nm := not_preKeyNoMatchKg_of_records_none (c := c) (by have h1 := dir_sessionPathOfPair_of_partyInvFor hwf hB; rw [hsess_none] at h1; unfold CliTurnKg.records; rw [h1]; rfl)
                                  have hrec_new_eq : (t.after ks c 0 out files).records ks ks.bob = some (encodeRecordUnderExtras (fun _ => x') g') := by
                                    have h1 := dir_sessionPathOfPair_of_partyInvFor hwf hB_acc
                                    rw [show st_out.session = some (x', g') by rw [hst_out_canonical]] at h1
                                    unfold CliTurnKg.records; simp only [CliTurnKg.after, hbob, ↓reduceIte, h1, Option.map_some, Symbolic.Swarm.CREF.Cli.encodeRecordX_ne_nil x' g']
                                  exact ⟨hcode0, hout_pt, by unfold PqBobInvFor; rw [show (t.after ks c 0 out files).bobOff = false by simp [CliTurnKg.after, hboF, hnot_nm]]; simpa [CliTurnKg.after, hbob] using hB_acc,
                                    by rw [hrec_new_eq]; exact hooo_new, ⟨_, hrec_new_eq⟩, Or.inl ⟨hrec_new_eq, hcan_new⟩, fun rr hrr => by rw [hrec_new_eq] at hrr; exact hrr_new rr (Option.some.inj hrr)⟩
                                · obtain ⟨hcode0, hout_pt, hscrub_sess, d₀, hsame_d₀, hdeq_d₀, hpub_d₀⟩ :=
                                    scrubDir_after_recv_accept_nomatch_rn realPEParams ks.aliceAddr ks.bobAddr hpeer_valid (hst_out_canonical ▸ hparty_st') (by rw [hst_out_canonical])
                                      (hst_out_canonical ▸ hklr_st') (hst_out_canonical ▸ hnd_st') (hst_out_canonical ▸ hpaths_st') hmod hagree hnm_file hinB hbundle hrc_eq hodeq
                                  have hB_d₀ : PartyInvFor interp realPEParams ks accepted' ks.bob st_out d₀ := by
                                    rw [hst_out_canonical]; exact (hprops_raw d₀).2.2.2.2.2.2 (hst_out_canonical ▸ hdir_pair_of hdeq_d₀) hpub_d₀
                                  have hsp_eq : sessionFile (addrOfParty ks.aliceAddr ks.bobAddr stB.party.other) = sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob := by
                                    unfold sessionPathOfPair peerOfPair; rw [hpartyB]; simp [hwf.1.symm, addrOfParty, Party.other]
                                  have hrec_arch_eq : (t.after ks c 0 out files).records ks ks.bob = some (noMatchRecordBytes x_old g_old x' g') := by
                                    unfold CliTurnKg.records; simp only [CliTurnKg.after, hbob, ↓reduceIte, ← hsp_eq, hscrub_sess, DY.Libsignal.Composed.Refinement.Cli.ParD3.noMatchRecordBytes_ne_nil x_old g_old x' g']
                                  obtain ⟨hooo_arch, hrr_arch, rr_arch, harch_eq, hprev_ne, hstrip⟩ := archived_nomatch_record_facts_rn hlen_old hlen_bnew hooo_new hrr_new
                                  exact ⟨hcode0, hout_pt, by unfold PqBobInvFor; rw [show (t.after ks c 0 out files).bobOff = true by simp [CliTurnKg.after, hnm_kg]]; simp only [↓reduceIte, CliTurnKg.after, hbob]; exact ⟨d₀, hB_d₀, fun q hq => hsame_d₀ q (by rwa [hsp_eq])⟩,
                                    by rw [hrec_arch_eq]; exact hooo_arch, ⟨_, hrec_arch_eq⟩, Or.inr ⟨x_old, g_old, rr_arch, hrec_arch_eq, harch_eq, hprev_ne, hstrip, hcan_new⟩, fun rr hrr => by rw [hrec_arch_eq] at hrr; exact hrr_arch rr (Option.some.inj hrr)⟩
                              obtain ⟨hcode0, hout_pt, hB', hoooB, ⟨_, hrecB_some⟩, hrecB_case, hrrB⟩ := hbranch_out; subst hcode0
                              have hrecvContract : Symbolic.Proofs.Keygen.RecvPrekeyN.BobPrekeyRecvContract stB c 0 out :=
                                { exit_zero_model := fun _ => ⟨body, q, m, k, dk, st1, (pqxdhSessionParamsFor realPEParams ks.aliceAddr ks.bobAddr).expectedAddrs .B,
                                    st_dec, X, hst_cons, hparse, hv4, hminner, hq_opk, hq_spk, hq_kpk, hq_kct, hq_bk, hq_ik, hq_inner_eq.symm ▸ htf, htrust, hk, hspk_k, hkpk_k, hacc_k, by rw [hq_inner_eq, hout_pt]; exact hdec_rec, hmk⟩ }
                              obtain ⟨g_w, ss_w, vis_w, hE_w, hnrc_w⟩ := hinv.witness
                              have hnotActive := not_activeBobBaseKeyMatchesKg_rn hwf hinv hB hbnd hnomatch
                              rcases Symbolic.Proofs.Keygen.RecvPrekeyN.recv_prekey_n_explained interp hcontracts hmatch ks hwf kb accepted stB
                                  (bobKeyStoreInvN_of_partyInvFor_rn hwf hB) evs g_w ss_w vis_w hE_w hnrc_w
                                  (bobRecvStepInvN_of_stepInvKg_rn hinv hboF hB) c 0 out hbob ⟨peer, hcmd⟩ (fun _ => hcoins) hnotActive hrecvContract with hwit' | hcol
                              · have hrec_other : ∀ p, p ≠ ks.bob → (t.after ks c 0 out files).records ks p = t.records ks p := fun p hp => by simp [CliTurnKg.records, CliTurnKg.after, hbob, hp]
                                refine Or.inl ⟨accepted',
                                  { dirInv := ⟨let ⟨stA, hA⟩ := hinv.dirInv.1; ⟨stA, by rw [show (t.after ks c 0 out files).dirs ks.alice = t.dirs ks.alice by simp [CliTurnKg.after, hbob, hwf.1]]; exact partyInvFor_alice_accepted_rn hwf hA⟩,
                                      ⟨st_out, hB'⟩, fun p hpa hpb => by simp only [CliTurnKg.after, hbob, hpb, ↓reduceIte]; exact hinv.dirInv.2.2 p hpa hpb⟩
                                    oooAll := fun p rec hr => if hpb : p = ks.bob then by subst hpb; simpa [hr] using hoooB else hinv.oooAll p rec (by rwa [hrec_other p hpb] at hr)
                                    bobKyberNone := fun rr hrr => (hrrB rr hrr).2
                                    bobActiveBk := by
                                      have hact_new : activeBobBaseKeyKg ks (evs ++ [.run (runEventOfKg c (some (0, out)))]) = some (djbKey m.baseKey) := by
                                        rw [Symbolic.Proofs.Keygen.SlotEnv.activeBobBaseKeyKg_snoc_run]; unfold DY.Libsignal.Composed.Refinement.Keygen.nextBobBaseKeyKg
                                        simp only [runEventOfKg, DY.Libsignal.Composed.Refinement.Keygen.runInputKg, hcmd, hbob, ↓reduceIte]; rw [hparse_wire]; dsimp only; rw [hq_bk]
                                      rw [hact_new]; exact ⟨fun hnone => (by rw [hrecB_some] at hnone; cases hnone), fun rr hrr => congrArg some (hrrB rr hrr).1.symm⟩
                                    sendsFit := Symbolic.Proofs.Keygen.SlotEnv.sendsFitKg_snoc_run_nonSend (fun _ h => by simp only [runEventOfKg, hcmd] at h; cases h) hinv.sendsFit
                                    sentMatch := by rw [Symbolic.Proofs.Keygen.SlotEnv.sentBodiesKg_append]; simp [Symbolic.Proofs.Keygen.SlotEnv.sentBodiesKg, runEventOfKg, hcmd, CliTurnKg.after, hinv.sentMatch]
                                    witness := hwit'
                                    clean := fun g ss vis hE hnrc => stepInvAtKg_after_bob_accept_rn hcontracts hmatch hwf hinv hbob hcmd hst_cons hcoins hparse hpm htf hnotActive hboF hB
                                      (hst_out_canonical ▸ hB') rfl hkot_pres hot_pres hpqT hseed_eq hseed_mem hky_cases
                                      (hopk_cases.elim (fun ⟨h1, _, h3, h4⟩ => Or.inl ⟨h1, h3, h4⟩) (fun ⟨oidx, hoidx, h1, h4, _, h5, h6⟩ => Or.inr ⟨oidx, hoidx, h1, h4, h5, h6⟩))
                                      (hout_pt.symm ▸ hTie) hrk_len hrk_low hrecB_case (fun rr hrr => (hrrB rr hrr).1) hrec_other hE hnrc }⟩
                              · exact Or.inr ⟨g_w, ss_w, vis_w, hE_w, hcol⟩
            cases hsessB : stB.session with
            | none =>
              have hstB_none : { stB with session := none } = stB := by cases stB; dsimp only at hsessB; subst hsessB; rfl
              have hodeq := hpost.recvPrekeyParsed ks.aliceAddr ks.bobAddr hwf.2.1 X stB body m rc i code out files hwfB hbody_lt hcap_le hpm hmlt (fun _ _ hs => by rw [hsessB] at hs; cases hs) hin_valid (hst_cons ▸ hargv) (hst_cons ▸ hstdin_i) (hst_cons ▸ hfs) hrun
              rw [← congrArg (fun s => pqRecvPrekeyModelFor X realPEParams ks.aliceAddr ks.bobAddr s m rc) hstB_none] at hodeq
              refine hmod_cases _ ?_ hodeq (Or.inl ⟨hsessB, rfl⟩)
              unfold OutcomeMatchesModelExceptPathFor; cases pqRecvPrekeyModelFor X realPEParams ks.aliceAddr ks.bobAddr { stB with session := none } m rc with
              | none => rfl | some opt => cases opt with | none => rfl | some _ => exact ⟨rfl, rfl, fun _ _ => rfl⟩
            | some pair =>
              rcases pair with ⟨x_old, g_old⟩
              have hdir_old : t.dirs ks.bob (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) = some (encodeRecordUnderExtras (fun _ => x_old) g_old) := by
                have h1 := dir_sessionPathOfPair_of_partyInvFor hwf hB; rw [hsessB] at h1; simpa only [Option.map_some] using h1
              have hrec_old : t.records ks ks.bob = some (encodeRecordUnderExtras (fun _ => x_old) g_old) := by
                unfold CliTurnKg.records; simp only [hdir_old, Symbolic.Swarm.CREF.Cli.encodeRecordX_ne_nil x_old g_old, ↓reduceIte]
              have hlen_old : (encodeRecordUnderExtras (fun _ => x_old) g_old).length < 2 ^ 31 := (Symbolic.Swarm.CREF.Cli.reachPqInvPure_of_wfPqFor hwfB hsessB).2.2
              have hnm_sess : ¬ PqSessionMatches x_old g_old m := fun hsm => hnomatch stB x_old g_old body q hB hsessB hst_cons hparse ((pqFieldsMatch_iff_pqSessionMatches x_old g_old hparse hpm).mpr hsm)
              have hnm_kg : PreKeyNoMatchKg ks t c := ⟨hbob, ⟨peer, hcmd⟩, hnw, _, hrec_old, hst_cons ▸ Symbolic.Proofs.DyWP.FsBootEnv.not_eligible_of_not_pqFieldsMatch hwfB hsessB hparse hpm hnm_sess⟩
              obtain ⟨o₁, hagree, hnm_file, hodeq⟩ := hpost.recvPrekeyParsedNoMatch ks.aliceAddr ks.bobAddr hwf.2.1 X stB x_old g_old body m rc i code out files hwfB hsessB hbody_lt hcap_le hpm hmlt hnm_sess hin_valid (hst_cons ▸ hargv) (hst_cons ▸ hstdin_i) (hst_cons ▸ hfs) hrun
              exact hmod_cases o₁ hagree hodeq (Or.inr ⟨x_old, g_old, hsessB, hnm_sess, hnm_kg, hlen_old, hnm_file⟩)

end Symbolic.Proofs.Keygen.SlotRecvNo
