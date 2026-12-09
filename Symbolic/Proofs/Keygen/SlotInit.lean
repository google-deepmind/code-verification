/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Keygen.SlotEnv -- proof-setup: allow-public-import
import DY.ALaCarte.Basic
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DY.Bytes.Basic
import DY.EquationalTheory.DiffieHellman
import DY.Trace.BaseAttackerKnowledge
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.Monad
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import LibsignalBinary.Proofs.Cli.MainBridge2
import LibsignalBinary.Proofs.SpecLemmas.SignalSession.KeygenBundleEquiv
import LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap
import Symbolic.Proofs.Hooks2.BridgeXPure
import Symbolic.Proofs.Keygen.SemFix
import Symbolic.Proofs.Refinement.Composed.Cli.ParD7PureGates
import Symbolic.Proofs.SpecLemmas.ProofHubsPure
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.OpkSent
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.COMPOSED.CompRatchet
import Symbolic.Proofs.Swarm.CREF.CBadG2.MacGuess
import Symbolic.Proofs.Swarm.CREF.CBadG2.Stamps
import Symbolic.Proofs.Swarm.CREF.CBadG2.StampsReach
import Symbolic.Proofs.Swarm.CREF.Cli.DirBridgeAux
import Symbolic.Proofs.Swarm.CREF.Cli.DirInvBridge
import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridge
import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridgeAux
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.DecCryptoAPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SkippedKeyNoNewPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SkippedKeyRunInvPure
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.InitiateCrypto
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.InitiateDefs
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.InitiateRecord
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.InitiateRecordAux
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.InitiateShaHmac
import Symbolic.Proofs.Swarm.CREF.Initiate.EntryPure
import Symbolic.Proofs.Swarm.CREF.Initiate.EntryPureA
import Symbolic.Proofs.Swarm.CREF.Initiate.InitOk35Pure
import Symbolic.Proofs.Swarm.CREF.Initiate.InitRej
import Symbolic.Proofs.Swarm.CREF.Initiate.PostBridgePure
import Symbolic.Proofs.Swarm.CREF.Initiate.PostTrace
import Symbolic.Proofs.Swarm.CREF.ModelBridge
import Symbolic.Proofs.Swarm.CREF.OooPure
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigma
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaHead
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaReach
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import Symbolic.Proofs.Swarm.SHARED.SpqrBytesDefs
import Symbolic.Proofs.Swarm.SHARED.SpqrBytesOblig
import Symbolic.Proofs.Swarm.SharedLowHelpers
import Symbolic.Proofs.Swarm.SharedTactics
import Symbolic.Proofs.Swarm.UA.PendingPreKey
import Symbolic.Specifications.Model.EquationalTheory.Kem
import Symbolic.Specifications.Model.EquationalTheory.X25519
import Symbolic.Proofs.DyWP.TraceWP
import Symbolic.Proofs.DyWP.FsBootEnv
import Symbolic.Proofs.DyWP.GhostFrame
import Symbolic.Proofs.DyWP.StepWP

/-!
# Shared Direct-`ExplainsKeygen` `init` Slot (`SlotInit`)

Proves `stepInvKg_alice_init`, preserving `SlotEnv.StepInvKg` across both exit-0 accepted and
exit-≠0 rejected directory-opaque `init <peer> bundle` invocations for arbitrary `0 ≤ nA, nB ≤ 100`
and arbitrary `ValidAddressPair ks.aliceAddr ks.bobAddr`:

1. `InputsForKg` + `DirReadEquiv` → `InputsFsValid` + `FsReadEquiv`, `PartyInvFor` projections, and
   `PartyInvFor` preservation under `pqInitModelFor` and `scrubDir`.
2. Directory-opaque `bundleFromPublic kb.rawDirB kpkChoice opkChoice` ↔ `PreKeyBundleFields` and
   setup-trace `BundleHandles` selection (`1 + nB` Kyber pre-keys, `0..nB` OPKs).
3. Closed `realOpaqueSem` `initiateKeys` / `initiateState` bridge establishing `AliceInitPendingKg`,
   `RecordEntryInvKg`, and `COooAll`.
4. Multi-key `SetupIniN` identity-handle pinning (`idStateIdx = 4`, `regIdxB = 6`), `Step.aliceStart`
   trace/view characterization, `DrawsMatchKeygen` coin pinning, and `StepInvAtKg` preservation.
5. `initGhostKg` witness extension with `GammaAgreeLt` prefix invariance for `MatchesEventsKeygen`
   and `¬ ReadCollisionKeygen`.
6. Top-level `stepInvKg_alice_init` dispatching exit-0 accepted and exit-≠0 rejected runs.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Keygen.SlotInit

open scoped DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open Arm64 (FsEntry FsPath FsState)
open Arm64.Process (ProcessInputs initFsState)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  ChainKey GhostState IdentityKey KeyPair PrivateKey PublicKey RootKey SenderChain SessionState
  rootCreateChain
)
open CryptoGames.LibsignalSessionApi (PendingKyberPreKey PendingPreKey Session)
open CryptoGames.MLKEM (kyber1024KeyPair toByteVec)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.XEdDSA (realXeddsaSignVec)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.E2E (
  PEParams PreKeyBundleFields RecordExtras UnreachedPqxdhPrimitives djbKey encodeRecordUnderExtras
  initiateInput initiateKemCoins initiateState initiateTapeLen initiatorRecordExtras keyPairOf
  modelPrims ofU8 pqxdhSpqrSession toU8 u8Vec vecU8
)
open CryptoVerification.SignalSession (
  Address DirReadEquiv FsReadEquiv Inputs InputsFsValid Outcome OutcomeDirReadEquiv PqParty
  baseKeysFile bundleDir cliProcessInputs coinsFile encodeDir encodePublicDir fileCapBytes filesOf
  fsView identityFile isBaseKeysPath isPublicPath keygenTapeLen lastResortKyberPreKeyFile
  oneTimeKyberPreKeyFile oneTimePreKeyFile partyAddress partyDirs pqInitModel pqKeygenModel
  publicBundleOf realCrypto realPEParams realPqxdhPrims sessionFile signedPreKeyFile stdioPaths
)
open DY (ExecTrace ExecTraceTypes Participant Trace TraceEntryHas Traceful)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed (ComposedEvent aliceStart reachability)
open DY.Libsignal.Composed.Refinement (
  Ghost OpaqueSymbolSemantics PreKeyFields Step StepsWF VisByteLayout VisEntry aliceDraws aliceVis
  clamp concretizeAll concretizeSpqrInit ecKey exposures gamma gamma' kyberCoinEntries kyberKey
  lastSent litOf newIndices newRandoms parsePreKeyWire pubBytes randTerm received rngEntry runSteps
  sessionBaseKeys spqrFuns stepIn stepView vec32
)
open DY.Libsignal.Composed.Refinement.Cli (
  DirectorySnapshot addrOfPair emptyDir peerOfPair sessionPathOfPair
)
open DY.Libsignal.Composed.Refinement.Keygen (
  BundlePreKeyIdsKg BundleSignedKeysMatchKg BytesMatchEntryKeygen CliCallKg CliEventKg CliTurnKg
  DrawsMatchKeygen EnvMatchesKeygen ExplainsKeygen ExternContractsHoldKeygen FilesBoundedKg
  FilesVisibleKg FitsCmdKg GhostAndSemMatchKeygenSetup GhostWFKeygen InputsForKg KeygenBoot
  KeygenSetup KeygenSetupWF MatchesEventsAtKeygen MatchesEventsKeygen MatchesSetupPeerKg
  ModelRunWFN OutputsMatchKeygen PartyPublicMatches PathFaithfulAtKg PreKeyBundleLayoutMatchesKg
  PreKeyNoMatchKg ReadCollisionKeygen ReadsFaithfullyKeygen RealPrimsMatchKg RunMatchesKeygen
  RunRejectedKg StepReadsCollisionOnKeygen ValidBundleChoice ValidCallKeygen
  activeBobBaseKeyKg availableStatesKeygen bobDoneBaseKeysKg bobDoneLrBaseKeysKg bobDonePqPksKg
  bundleFromPublic bundlePreKeyIdsKg honestKeysOfKg honestSaltsOfKeygen inputKindKg keygenIkSec
  keygenLrKyberNonce keygenLrKyberSeed keygenOpkSec keygenOtKyberNonce keygenOtKyberSeed
  keygenRegId keygenSpkNonce keygenSpkSec nextBobBaseKeyKg nextBundleIdsKg
  preKeyRepresentationsOnKeygen realKemPk
  realOpaqueSem realXeddsaSignSym recvRepresentationsOnKg runEventOfKg runInputKg runTraceN
  runWrappedKg samePath scrubDir sentBodyKg setupRandomsAtN setupTraceN whisperTrialsKeygen
)
open DY.Libsignal.HwEvents (EnvEvent RunEvent)
open DY.Libsignal.PQXDH (AliceHandshakeOut BundleHandles PQXDHEvent PQXDHState opkUsedB)
open DY.Libsignal.Refinement (ExternCryptoLawsHold sha256CompressFunction)
open DY.Libsignal.Rust (ChainRec RecordRec recordBytes)
open DY.Libsignal.TripleRatchet (TREvent TRState isCurrentSnapshot parseTrSignalMsg x25519LowOrder)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor ReachablePqxdhSessionFor ValidAddressPair ValidCliAddress addrOfParty
  encodeDirFor encodeDirFor_partyAddress pqInitInputsFor pqInitModelFor pqxdhExpectedOutcomeFor
  textBytes_validCliAddress validCliAddress_text_length
)
open LibsignalBinary.Proofs.SpecLemmas.SignalSession.KeygenBundleEquiv (
  keygen_public_bundle_eq_publicBundleOf
)
open Symbolic.Proofs.Keygen.BootBridge (KeygenRunMatchesModel)
open Symbolic.Proofs.Keygen.PqPartyInvN (
  PartyInvN coinsOfParty dirReadEquiv_refl dirReadEquiv_symm dirReadEquiv_trans encodeDirForAddrs
  encodeDirForAddrs_norm_nodup expectedKyberKey isPublicPath_false_of_head_ne
  n_le_100_of_coinsOfParty normalizePath_identityFile_of_valid normalizePath_sessionFile_of_valid
  not_isBaseKeysPath_of_head_ne partyInvN_keys_nodup
  partyPublicMatches_of_agree_public partyTagOf peerIkSecOf peerId_eq_of_trusts_partyInvN
  scrubDir_of_isPublicPath validCliAddress_of_peerOfPair wfPq_of_partyInvN
)
open Symbolic.Proofs.Keygen.SemFix (realOpaqueSem_ready)
open Symbolic.Proofs.Keygen.SlotEnv (
  AliceInitPendingKg AppendsOnlyEnv BobRecordBaseKeyInSessionKg BobRecordKyberNoneKg CHistKg
  PartyInvFor PostBootCliCorrectFor PqBobInvFor PqDirInvFor PreKeyTrackKg RecordCanonOrPendingKg
  RecordEntryInvKg RoleSnapshotsKg SetupTraceNLayout StepInvAtKg StepInvKg TRNsBoundKg
  TrRecordStateInvKg activeBobBaseKeyKg_snoc_run appendsOnlyEnv_of_all_invisible finalInitIdsKg
  finalInitIdsKg_snoc_run gamma_dhPk_kg gamma_kemPk_kg gamma_randTerm_pos ghost_sigma_of_setup_rnd
  matchesEventsAtKeygen_append_split matchesEventsAtKeygen_nil_inv matchesEventsAtKeygen_snoc_run1
  matchesEventsKeygen_snoc_run1_split modelRunWFN_append_noLoad modelRunWFN_reachable
  nextBundleIdsOfEventKg_of_exit0 partyInvFor_of_partyInvN_session_none sendsFitKg_snoc_run_nonSend
  sentBodiesKg setupTraceN_full_layout stepInvAtKg_of_appendsOnlyEnv stepInvKg_rejected_run
)
open Symbolic.Swarm.CREF (
  COooAll SpqrOooBounded aliceInitiatedSessionV1 aliceInitiatedStateV1 entropyBytes pqStateOf
)
open Symbolic.Swarm.CREF.Cli (
  RegularFileList encodeRecordX_eq_encodeRecord_pqSession encodeRecordX_ne_nil
  filesOf_eq_some_of_mem_nodup normalizePath_dir_nat_suf normalizePath_two pqSession
  pqSession_aliceBaseKey pqSession_pendingKyberPreKey pqSession_pendingPreKey
  pureBinCanonSession_of_deserializeScopeP_Q_any reachPq_invFor recordScopeP_of_encodeRecordX_length
  regularFileList_bundle_files regularFile_root regularFile_two sessionToRecordRecPending
)
open Symbolic.Swarm.CREF.Cli.Slots (
  bundleBlob_publicBundleOf bundleBlob_publicBundleOf_length
  clampScalar_toList_eq_composedClamp
  crypto_eq_cryptoOf'_of_modelAgree encodeRecordX_initiateState_lt_2pow31
  entropyBytes_initiateDrawsOfCoins initiateDrawsOfCoins initiateDrawsOfCoins_getD_0
  initiateDrawsOfCoins_getD_33 initiateDrawsOfCoins_length initiateDrawsOfCoins_lengths
  initiateDrawsOfCoins_nonempty initiateDrawsOfCoins_flatten
  keyPairOf_vec32_priv_pub keyPair_generate_bytesToKey32_eq_keyPairOf ofU8_append ofU8_f_x25519_eq
  ofU8_hkdfDerive96_modelPrims ofU8_toU8 ofU8_vecU8 u8Vec_toList_of_len u8Vec_vecU8
)
open Symbolic.Swarm.CREF.TR (
  EvE NetE RndE Runs StE StateRel TRKeyShape
)
open Symbolic.Swarm.CREF.TR.Pure (
  PureRecordRepr slots_DeserializeScopeP_Q slots_NonEmptyV1Q slots_RecordCanonical_Q
  slots_RecordInScopeP slots_RecordScopeP slots_SessionScopeP
)

open CryptoGames.HKDF (bytesToKey32 hkdfExtract)
open CryptoGames.HMAC (hmacWith)
open CryptoGames.Ratchet (rootKdf rootSalt whisperRatchetInfo)
open DY.Libsignal.Composed.Refinement (decodeLe32)
open DY.Libsignal.Composed.Refinement.Cli (bundleBlob)
open DY.Libsignal.Composed.Refinement.Keygen (genPrekeyPairs keygenCoinsLen)
open DY.Libsignal.PQXDH (aliceHandshake encodeEC encodeKEM serializedIk)
open DY.Libsignal.PQXDH.Refinement.BundleBlob (hasOpkByte)
open DY.Libsignal.TripleRatchet (getStoredLocalStateAt? spqrA2B)
open DY.PersistentGlobalState (storeGlobalState_eq_1)
open DY.PersistentLocalState (storeLocalState_eq_1)
open DY.ProtocolEvent (logEvent logEvent_eq_1)
open DY.ReachabilityConfig (make)
open SignalPqxdh.Model (initiateKeys)
open Swarm.Phase0WholeFunctionBridge (receiverChainToChainRec sessionToSessionRec)
open Symbolic.Proofs.Keygen.SlotEnv (TrStE at?_some_of_le lt_length_of_at?_some stepIn_next)
open Symbolic.Swarm.COMPOSED.CompTrace (NetMsgAt Preserves aliceOut proj_inj_eq)
open Symbolic.Swarm.COMPOSED.CompTrace.Preserves (failure guardP)
open Symbolic.Swarm.CREF (NetOpt aliceStartState aliceStartTrOfOut getMessageSentAt_of_netMsgAt ini_NetE
  ini_gamma_sign)
open Symbolic.Swarm.CREF.TR (at?_append_of_lt gamma_agree gamma_serializedIk serializedKey)
open Symbolic.Swarm.CREF.TR.FreshSigma (at?_eq_some_of_getLocalState_some updateFreshAt)

/-! ## 1. Shared `DyWP` Bridges (`FsBootEnv`, `TraceWP`, `GhostFrame`) -/

private def dummyUnreachedPrimsKg : UnreachedPqxdhPrimitives where
  sigPkGen _ := []
  sigSign _ _ _ := []
  scalarMul _ _ := []
  scalarAdd _ _ := []
  kemKeyGen _ := ([], [])
  pow8 _ := []
  isValidDhTriple _ _ _ := false

private abbrev GammaAgreeLt := Symbolic.Proofs.DyWP.GhostFrame.GammaAgreeLt
private abbrev gammaAgreeLt_gamma := @Symbolic.Proofs.DyWP.GhostFrame.gammaAgreeLt_gamma
private abbrev partyInvFor_records_eq := @Symbolic.Proofs.DyWP.FsBootEnv.partyInvFor_records_eq
private abbrev partyInvFor_of_pqInitModel := @Symbolic.Proofs.DyWP.FsBootEnv.partyInvFor_of_pqInitModel
private abbrev regularFileList_bundleFromPublic d k o := (Symbolic.Proofs.DyWP.FsBootEnv.regularFileList_bundleFromPublic d k o).1
private abbrev skippedKeySrcLt_runTraceN := @Symbolic.Proofs.DyWP.TraceWP.skippedKeySrcLt_runTraceN
private abbrev stepsWF_append_kg := @Symbolic.Proofs.Keygen.SlotEnv.stepsWF_append_iff
private abbrev runSteps_reachable_kg := @Symbolic.Proofs.DyWP.TraceWP.runSteps_reachable
private abbrev visStampsLt_of_matchesEventsAtKeygen := @Symbolic.Proofs.DyWP.GhostFrame.visStampsLt_of_matchesEventsAtKeygen
private abbrev lt_of_stampsLt_randTerm := @Symbolic.Proofs.DyWP.GhostFrame.lt_of_stampsLt_randTerm
private abbrev matchesEventsAtKeygen_congr_of_stampsLt := @Symbolic.Proofs.DyWP.GhostFrame.matchesEventsAtKeygen_congr_of_stampsLt
private abbrev readCollisionKeygen_congr_of_gammaAgree := @Symbolic.Proofs.DyWP.GhostFrame.readCollisionKeygen_congr_of_gammaAgree
private abbrev matchesEventsAtKeygen_append_invisible := @Symbolic.Proofs.DyWP.GhostFrame.matchesEventsAtKeygen_append_invisible

private theorem regularFileList_publicBundleOf (b : PreKeyBundleFields) :
    RegularFileList ((publicBundleOf b).files bundleDir) ∧
    (∀ f ∈ (publicBundleOf b).files bundleDir, (Arm64.normalizePath f.1).head? = some bundleDir) ∧
    (∀ f ∈ (publicBundleOf b).files bundleDir,
      ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
        pref ∈ (partyDirs ++ [bundleDir]).map Arm64.normalizePath) := by
  have hflat := LibsignalBinary.Proofs.Cli.MainBridge2.bundleFilesFlat_publicBundle b
  obtain ⟨hreg, hpref, _⟩ := Symbolic.Proofs.DyWP.FsBootEnv.regularFileList_of_bundleFilesFlat hflat
  exact ⟨hreg, fun f hf => by obtain ⟨⟨_, hnp⟩, _⟩ := hflat f hf; rw [hnp]; rfl, hpref⟩

private theorem not_readCollisionKeygen_snoc_aliceStart {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g' : Ghost} {ss : List Step} {evs : List CliEventKg} {vis : List VisEntry}
    {a b : Participant} {idS regB : Nat} {bh : BundleHandles} {ev : RunEvent}
    (hm : MatchesEventsKeygen interp kemKeyGen ks S g' (setupTraceN ks) ss evs vis)
    (hnrc : ¬ ReadCollisionKeygen interp kemKeyGen ks S g' ss evs) :
    ¬ ReadCollisionKeygen interp kemKeyGen ks S g' (ss ++ [.aliceStart a b idS regB bh]) (evs ++ [.run ev]) := by
  simpa using Symbolic.Proofs.DyWP.GhostFrame.not_readCollisionKeygen_snoc_run1
    (pre := []) (m := .aliceStart a b idS regB bh)
    hm hnrc (fun _ h => nomatch h) (by intro h; cases h) (fun h => h)

/-! ## 2. Directory-Opaque Multi-Key Bundle Bridge (`bundleFromPublic` → `PreKeyBundleFields`) -/

private theorem extractLsb'_append_eq_init_kg {W : Nat} (b : BitVec W) (s₂ s₁ n₂ n₁ : Nat)
    (h : s₂ = s₁ + n₁) : b.extractLsb' s₂ n₂ ++ b.extractLsb' s₁ n₁ = b.extractLsb' s₁ (n₂ + n₁) := by
  subst h; ext i hi; simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  split <;> [rfl; (congr 1; omega)]

private theorem decodeLe32_comp_le32_kg (v : BitVec 32) :
    decodeLe32 (DY.Libsignal.Composed.Refinement.le32 v) = v := by
  rw [Symbolic.Swarm.CREF.Cli.Slots.comp_le32_eq_toLEBytes4]
  simp only [CryptoVerification.LibsignalAesCbc.toLEBytes, List.ofFn_succ, List.ofFn_zero,
    Fin.val_zero, Fin.val_succ, decodeLe32,
    DY.Libsignal.PQXDH.Refinement.bundleU32, Option.getD_some]
  rw [extractLsb'_append_eq_init_kg v 24 16 8 8 rfl, extractLsb'_append_eq_init_kg v 16 8 16 8 rfl,
    extractLsb'_append_eq_init_kg v 8 0 24 8 rfl]
  ext i hi; simp

private theorem le32_inj_kg {a b : BitVec 32}
    (h : DY.Libsignal.Composed.Refinement.le32 a = DY.Libsignal.Composed.Refinement.le32 b) :
    a = b := by
  have h1 := congrArg decodeLe32 h
  simpa [decodeLe32_comp_le32_kg] using h1

private theorem list_append_inj_of_len {α : Type} {a₁ a₂ b₁ b₂ : List α}
    (h : a₁ ++ b₁ = a₂ ++ b₂) (hlen : a₁.length = a₂.length) :
    a₁ = a₂ ∧ b₁ = b₂ :=
  List.append_inj h hlen

/-- Exact byte-level field extraction from `bundleFromPublic kb.rawDirB kpkChoice opkChoice`
matching Bob's `PartyPublicMatches` and setup-trace keys for arbitrary `0 ≤ ks.nB ≤ 100`. -/
private theorem split_le32_key_sig_kg {id1 id2 : BitVec 32} {k1 k2 s1 s2 : HwBytes}
    (h : DY.Libsignal.Composed.Refinement.le32 id1 ++ k1 ++ s1 =
         CryptoVerification.SignalSession.le32 id2 ++ k2 ++ s2)
    (hk : k1.length = k2.length) :
    id2 = id1 ∧ k2 = k1 ∧ s2 = s1 := by
  rw [List.append_assoc, List.append_assoc] at h
  have h4 : (DY.Libsignal.Composed.Refinement.le32 id1).length = (CryptoVerification.SignalSession.le32 id2).length := by
    simp [DY.Libsignal.Composed.Refinement.le32, CryptoVerification.SignalSession.le32]
  obtain ⟨h1, h23⟩ := list_append_inj_of_len h h4
  obtain ⟨h2, h3⟩ := list_append_inj_of_len h23 hk
  exact ⟨le32_inj_kg h1.symm, h2.symm, h3.symm⟩

private theorem keygenBoot_bundleFromPublic_fields {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    (hmod : KeygenRunMatchesModel Rel) (hcontracts : ExternContractsHoldKeygen interp)
    (hmatch : RealPrimsMatchKg interp) (hwf : KeygenSetupWF ks) (kpkChoice : Sum Unit Nat) (opkChoice : Option Nat)
    (hchoice : ValidBundleChoice ks.nB kpkChoice opkChoice) :
    ∃ b : PreKeyBundleFields, filesOf (bundleFromPublic kb.rawDirB kpkChoice opkChoice) =
        filesOf ((publicBundleOf b).files bundleDir) ∧
      b.idPub.toList = pubBytes interp (keygenIkSec ks.coinsB) ∧
      b.regId = keygenRegId ks.coinsB ∧ b.spkId = 1#32 ∧
      b.spkPub.toList = pubBytes interp (keygenSpkSec ks.coinsB) ∧
      b.spkSig.toList = (realOpaqueSem interp).sign (keygenIkSec ks.coinsB)
        (keygenSpkNonce ks.coinsB) (ecKey (pubBytes interp (keygenSpkSec ks.coinsB))) ∧
      (match (generalizing := false) kpkChoice with
       | .inl () =>
         b.kpkId = 1#32 ∧
         b.kpkPub.toList = (realOpaqueSem interp).kemPk (keygenLrKyberSeed ks.coinsB) ∧
         b.kpkSig.toList = (realOpaqueSem interp).sign (keygenIkSec ks.coinsB)
           (keygenLrKyberNonce ks.coinsB) (kyberKey ((realOpaqueSem interp).kemPk (keygenLrKyberSeed ks.coinsB)))
       | .inr kid =>
         2 ≤ kid ∧ kid ≤ ks.nB + 1 ∧ b.kpkId = BitVec.ofNat 32 kid ∧
         b.kpkPub.toList = (realOpaqueSem interp).kemPk (keygenOtKyberSeed ks.coinsB (kid - 2)) ∧
         b.kpkSig.toList = (realOpaqueSem interp).sign (keygenIkSec ks.coinsB)
           (keygenOtKyberNonce ks.coinsB (kid - 2))
           (kyberKey ((realOpaqueSem interp).kemPk (keygenOtKyberSeed ks.coinsB (kid - 2))))) ∧
      (match (generalizing := false) opkChoice with
       | none => b.opk = none
       | some oid => 1 ≤ oid ∧ oid ≤ ks.nB ∧ ∃ okVec : List.Vector (BitVec 8) 32,
           b.opk = some (BitVec.ofNat 32 oid, okVec) ∧ okVec.toList = pubBytes interp (keygenOpkSec ks.coinsB (oid - 1))) := by
  obtain ⟨b, hb_eq⟩ := Symbolic.Proofs.Keygen.BootBridge.keygenBoot_bundleFromPublic_eq
    hmod ks hwf kb kpkChoice opkChoice hchoice
  obtain ⟨hpub_id, hpub_reg, hpub_spk, hpub_lr, hpub_ot⟩ :=
    (Symbolic.Proofs.Keygen.BootBridge.keygenBoot_publicMatches hmod interp hcontracts hmatch ks hwf kb).2
  have hreg_lhs := regularFileList_bundleFromPublic kb.rawDirB kpkChoice opkChoice
  have hreg_rhs : RegularFileList ((publicBundleOf b).files "bundle") := regularFileList_bundle_files (publicBundleOf b)
  have hpt := fun p => congrFun hb_eq p
  have hn1 : Arm64.normalizePath (bundleDir ++ "/identity-key") = ["bundle", "identity-key"] := by decide
  have hn2 : Arm64.normalizePath (bundleDir ++ "/registration-id") = ["bundle", "registration-id"] := by decide
  have hn3 : Arm64.normalizePath (bundleDir ++ "/signed-pre-key") = ["bundle", "signed-pre-key"] := by decide
  have hn4 : Arm64.normalizePath (bundleDir ++ "/kyber-pre-key") = ["bundle", "kyber-pre-key"] := by decide
  have hn5 : Arm64.normalizePath (bundleDir ++ "/one-time-pre-key") = ["bundle", "one-time-pre-key"] := by decide
  have hn1' : Arm64.normalizePath "bundle/identity-key" = ["bundle", "identity-key"] := by decide
  have hn2' : Arm64.normalizePath "bundle/registration-id" = ["bundle", "registration-id"] := by decide
  have hn3' : Arm64.normalizePath "bundle/signed-pre-key" = ["bundle", "signed-pre-key"] := by decide
  have hn4' : Arm64.normalizePath "bundle/kyber-pre-key" = ["bundle", "kyber-pre-key"] := by decide
  have hn5' : Arm64.normalizePath "bundle/one-time-pre-key" = ["bundle", "one-time-pre-key"] := by decide
  have hlookup :
      filesOf (bundleFromPublic kb.rawDirB kpkChoice opkChoice) "bundle/identity-key" = some ((kb.rawDirB "public/identity-key").getD []) ∧
      filesOf (bundleFromPublic kb.rawDirB kpkChoice opkChoice) "bundle/registration-id" = some ((kb.rawDirB "public/registration-id").getD []) ∧
      filesOf (bundleFromPublic kb.rawDirB kpkChoice opkChoice) "bundle/signed-pre-key" = some ((kb.rawDirB "public/signed-pre-keys/1").getD []) ∧
      filesOf (bundleFromPublic kb.rawDirB kpkChoice opkChoice) "bundle/kyber-pre-key" =
        some ((kb.rawDirB (match kpkChoice with | .inl () => "public/last-resort-kyber-pre-keys/1" | .inr id => "public/one-time-kyber-pre-keys/" ++ toString id)).getD []) ∧
      filesOf (bundleFromPublic kb.rawDirB kpkChoice opkChoice) "bundle/one-time-pre-key" =
        (match opkChoice with | none => none | some id => some ((kb.rawDirB ("public/one-time-pre-keys/" ++ toString id)).getD [])) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [Symbolic.Swarm.CREF.Cli.filesOf_eq_optFold hreg_lhs]
    · cases opkChoice <;> simp [bundleFromPublic, hn1, hn2, hn3, hn4, hn5, hn1']
    · cases opkChoice <;> simp [bundleFromPublic, hn1, hn2, hn3, hn4, hn5, hn2']
    · cases opkChoice <;> simp [bundleFromPublic, hn1, hn2, hn3, hn4, hn5, hn3']
    · cases kpkChoice <;> cases opkChoice <;> simp [bundleFromPublic, hn1, hn2, hn3, hn4, hn5, hn4']
    · cases opkChoice <;> simp [bundleFromPublic, hn1, hn2, hn3, hn4, hn5, hn5']
  have hrhs :
      filesOf ((publicBundleOf b).files "bundle") "bundle/identity-key" = some (djbKey b.idPub) ∧
      filesOf ((publicBundleOf b).files "bundle") "bundle/registration-id" = some (CryptoVerification.SignalSession.le32 b.regId) ∧
      filesOf ((publicBundleOf b).files "bundle") "bundle/signed-pre-key" = some (CryptoVerification.SignalSession.le32 b.spkId ++ djbKey b.spkPub ++ b.spkSig.toList) ∧
      filesOf ((publicBundleOf b).files "bundle") "bundle/kyber-pre-key" = some (CryptoVerification.SignalSession.le32 b.kpkId ++ CryptoVerification.E2E.kyberKey b.kpkPub ++ b.kpkSig.toList) ∧
      filesOf ((publicBundleOf b).files "bundle") "bundle/one-time-pre-key" = b.opk.map (fun (oid, ok) => CryptoVerification.SignalSession.le32 oid ++ djbKey ok) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [Symbolic.Swarm.CREF.Cli.filesOf_eq_optFold hreg_rhs] <;> cases hopk : b.opk <;>
      simp [publicBundleOf, CryptoVerification.SignalSession.PublicBundle.files, hopk, hn1', hn2', hn3', hn4', hn5']
  have hid_eq : b.idPub.toList = pubBytes interp (keygenIkSec ks.coinsB) := by
    have h := hpt "bundle/identity-key"; rw [hlookup.1, hrhs.1, hpub_id, Option.getD_some, Option.some.injEq] at h
    exact (List.cons.inj h).2.symm
  have hreg_eq : b.regId = keygenRegId ks.coinsB := by
    have h := hpt "bundle/registration-id"; rw [hlookup.2.1, hrhs.2.1, hpub_reg, Option.getD_some, Option.some.injEq] at h
    exact le32_inj_kg h.symm
  have hspk_eq := hpt "bundle/signed-pre-key"
  rw [hlookup.2.2.1, hrhs.2.2.1, hpub_spk, Option.getD_some, Option.some.injEq] at hspk_eq
  have hspk_all := split_le32_key_sig_kg hspk_eq
    (by simp [ecKey, djbKey, pubBytes, hcontracts.1.x25519_public_key_length])
  refine ⟨b, hb_eq, hid_eq, hreg_eq, hspk_all.1, (List.cons.inj hspk_all.2.1).2, hspk_all.2.2, ?_, ?_⟩
  · cases kpkChoice with
    | inl u =>
      cases u
      have h := hpt "bundle/kyber-pre-key"; rw [hlookup.2.2.2.1, hrhs.2.2.2.1, hpub_lr, Option.getD_some, Option.some.injEq] at h
      have hk := split_le32_key_sig_kg h (by simp [kyberKey, CryptoVerification.E2E.kyberKey, realOpaqueSem, realKemPk, kyber1024KeyPair])
      exact ⟨hk.1, (List.cons.inj hk.2.1).2, hk.2.2⟩
    | inr kid =>
      obtain ⟨hk1, hk2⟩ := hchoice.1
      have hpub_k := (hpub_ot (kid - 2) (by omega)).2; rw [show kid - 2 + 2 = kid by omega] at hpub_k
      have h := hpt "bundle/kyber-pre-key"; rw [hlookup.2.2.2.1, hrhs.2.2.2.1, hpub_k, Option.getD_some, Option.some.injEq] at h
      have hk := split_le32_key_sig_kg h (by simp [kyberKey, CryptoVerification.E2E.kyberKey, realOpaqueSem, realKemPk, kyber1024KeyPair])
      exact ⟨hk1, hk2, hk.1, (List.cons.inj hk.2.1).2, hk.2.2⟩
  · cases opkChoice with
    | none =>
      have h := hpt "bundle/one-time-pre-key"; rw [hlookup.2.2.2.2, hrhs.2.2.2.2] at h
      cases hb_opk : b.opk with | none => rfl | some _ => rw [hb_opk] at h; cases h
    | some oid =>
      obtain ⟨ho1, ho2⟩ := hchoice.2
      have hpub_o := (hpub_ot (oid - 1) (by omega)).1; rw [show oid - 1 + 1 = oid by omega] at hpub_o
      have h := hpt "bundle/one-time-pre-key"; rw [hlookup.2.2.2.2, hrhs.2.2.2.2] at h; dsimp only at h
      rw [hpub_o, Option.getD_some] at h
      cases hb_opk : b.opk with
      | none => rw [hb_opk] at h; cases h
      | some okp =>
        rcases okp with ⟨bid, okVec⟩; rw [hb_opk] at h; simp only [Option.map_some, Option.some.injEq] at h
        obtain ⟨h1, h2⟩ := list_append_inj_of_len h (by simp [DY.Libsignal.Composed.Refinement.le32, CryptoVerification.SignalSession.le32])
        rw [le32_inj_kg h1.symm]; exact ⟨ho1, ho2, okVec, rfl, (List.cons.inj h2).2.symm⟩

private theorem runInputKg_of_bundle_eq {c : CliCallKg} {peer : Address} {dir : String} {b : PreKeyBundleFields}
    (hcmd : c.cmd = .init peer dir) (hb_eq : filesOf c.bundle = filesOf ((publicBundleOf b).files bundleDir)) :
    runInputKg c = bundleBlob (publicBundleOf b) := by
  unfold runInputKg
  rw [hcmd, hb_eq, DY.Libsignal.Composed.Refinement.Cli.parseBundleFiles_publicBundleOf b]
  rfl

/-- Setup-trace `BundleHandles` selecting Bob's SPK (14/15), LR-Kyber (20/21) or OT-Kyber
(`30 + 10 * (kid - 2)` / `31 + 10 * (kid - 2)`), and optional OPK (`25 + 10 * (oid - 1)`). -/
private def initBundleHandlesKg (kpkChoice : Sum Unit Nat) (opkChoice : Option Nat) : BundleHandles where
  spk := 14
  spkSig := 15
  pqpk := match kpkChoice with | .inl () => 20 | .inr kid => 30 + 10 * (kid - 2)
  pqpkSig := match kpkChoice with | .inl () => 21 | .inr kid => 31 + 10 * (kid - 2)
  opk := opkChoice.map fun oid => 25 + 10 * (oid - 1)

private theorem slice_mid_kg (a b c : HwBytes) {pos len : Nat} (hp : a.length = pos) (hl : b.length = len) :
    DY.Libsignal.Composed.Refinement.slice (a ++ (b ++ c)) pos len = b := by
  unfold DY.Libsignal.Composed.Refinement.slice
  subst hp; subst hl
  rw [List.drop_left, List.take_left]

private theorem bundleBlob_publicBundleOf_layout_kg (bE : PreKeyBundleFields) :
    let opkBlock := match bE.opk with
      | none => List.replicate 38 0#8
      | some (oid, ok) => [1#8] ++ DY.Libsignal.Composed.Refinement.le32 oid ++ djbKey ok
    opkBlock.length = 38 ∧
    bundleBlob (publicBundleOf bE) = DY.Libsignal.Composed.Refinement.le32 bE.regId ++ opkBlock ++
        DY.Libsignal.Composed.Refinement.le32 bE.spkId ++ djbKey bE.spkPub ++ bE.spkSig.toList ++
        DY.Libsignal.Composed.Refinement.le32 bE.kpkId ++ CryptoVerification.E2E.kyberKey bE.kpkPub ++
        bE.kpkSig.toList ++ djbKey bE.idPub := by
  intro opkBlock
  cases hopk : bE.opk with
  | none =>
    refine ⟨by simp [opkBlock, hopk], ?_⟩
    unfold bundleBlob publicBundleOf
    simp [opkBlock, hopk, List.append_assoc]
  | some ik =>
    rcases ik with ⟨oid, ok⟩
    refine ⟨by simp [opkBlock, hopk, DY.Libsignal.Composed.Refinement.le32, CryptoVerification.SignalSession.le32, djbKey], ?_⟩
    unfold bundleBlob publicBundleOf
    simp [opkBlock, hopk, List.cons_append, List.append_assoc]

private theorem bundlePreKeyIdsKg_bundleBlob_publicBundleOf (bE : PreKeyBundleFields) :
    bundlePreKeyIdsKg (bundleBlob (publicBundleOf bE)) = (bE.opk.map Prod.fst, bE.spkId, bE.kpkId) := by
  have hl4 : ∀ v : BitVec 32, (DY.Libsignal.Composed.Refinement.le32 v).length = 4 := fun v => by
    simp [DY.Libsignal.Composed.Refinement.le32, CryptoVerification.SignalSession.le32]
  have hld : ∀ v : List.Vector (BitVec 8) 32, (djbKey v).length = 33 := fun v => by simp [djbKey]
  have hls : ∀ v : List.Vector (BitVec 8) 64, v.toList.length = 64 := fun v => v.2
  let opkBlock := match bE.opk with
    | none => List.replicate 38 0#8
    | some (oid, ok) => [1#8] ++ DY.Libsignal.Composed.Refinement.le32 oid ++ djbKey ok
  obtain ⟨hopk_len, hblob⟩ := bundleBlob_publicBundleOf_layout_kg bE
  change opkBlock.length = 38 at hopk_len
  change bundleBlob (publicBundleOf bE) = DY.Libsignal.Composed.Refinement.le32 bE.regId ++ opkBlock ++
      DY.Libsignal.Composed.Refinement.le32 bE.spkId ++ djbKey bE.spkPub ++ bE.spkSig.toList ++
      DY.Libsignal.Composed.Refinement.le32 bE.kpkId ++ CryptoVerification.E2E.kyberKey bE.kpkPub ++
      bE.kpkSig.toList ++ djbKey bE.idPub at hblob
  unfold bundlePreKeyIdsKg
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · unfold DY.Libsignal.PQXDH.Refinement.BundleBlob.opkId hasOpkByte
    cases hopk : bE.opk with
    | none =>
      have h4 : (bundleBlob (publicBundleOf bE))[4]? = some 0#8 := by
        rw [hblob]; simp only [opkBlock, hopk, List.append_assoc]
        rw [List.getElem?_append_right (by rw [hl4])]; simp [hl4]
      rw [h4]; rfl
    | some ik =>
      rcases ik with ⟨oid, ok⟩
      have h4 : (bundleBlob (publicBundleOf bE))[4]? = some 1#8 := by
        rw [hblob]; simp only [opkBlock, hopk, List.append_assoc]
        rw [List.getElem?_append_right (by rw [hl4])]; simp [hl4]
      rw [h4, show (some (1#8 : BitVec 8) == some 1#8) = true by decide]; simp only [↓reduceIte]
      rw [show bundleBlob (publicBundleOf bE) = (DY.Libsignal.Composed.Refinement.le32 bE.regId ++ [1#8]) ++
              (DY.Libsignal.Composed.Refinement.le32 oid ++ (djbKey ok ++
                DY.Libsignal.Composed.Refinement.le32 bE.spkId ++ djbKey bE.spkPub ++ bE.spkSig.toList ++
                DY.Libsignal.Composed.Refinement.le32 bE.kpkId ++ CryptoVerification.E2E.kyberKey bE.kpkPub ++
                bE.kpkSig.toList ++ djbKey bE.idPub)) by rw [hblob]; simp [opkBlock, hopk, List.append_assoc],
          slice_mid_kg _ _ _ (by simp [hl4]) (hl4 _), decodeLe32_comp_le32_kg]; rfl
  · unfold DY.Libsignal.PQXDH.Refinement.BundleBlob.spkId
    rw [show bundleBlob (publicBundleOf bE) = (DY.Libsignal.Composed.Refinement.le32 bE.regId ++ opkBlock) ++
            (DY.Libsignal.Composed.Refinement.le32 bE.spkId ++
              (djbKey bE.spkPub ++ bE.spkSig.toList ++ DY.Libsignal.Composed.Refinement.le32 bE.kpkId ++
                CryptoVerification.E2E.kyberKey bE.kpkPub ++ bE.kpkSig.toList ++ djbKey bE.idPub)) by
          rw [hblob]; simp [List.append_assoc],
        slice_mid_kg _ _ _ (by simp [hl4, hopk_len]) (hl4 _), decodeLe32_comp_le32_kg]
  · unfold DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkId
    rw [show bundleBlob (publicBundleOf bE) = (DY.Libsignal.Composed.Refinement.le32 bE.regId ++ opkBlock ++
            DY.Libsignal.Composed.Refinement.le32 bE.spkId ++ djbKey bE.spkPub ++ bE.spkSig.toList) ++
            (DY.Libsignal.Composed.Refinement.le32 bE.kpkId ++
              (CryptoVerification.E2E.kyberKey bE.kpkPub ++ bE.kpkSig.toList ++ djbKey bE.idPub)) by
          rw [hblob]; simp [List.append_assoc],
        slice_mid_kg _ _ _ (by simp [hl4, hopk_len, hld, hls]) (hl4 _), decodeLe32_comp_le32_kg]

private theorem bundleBlob_publicBundleOf_slices (bE : PreKeyBundleFields) :
    let bundle := bundleBlob (publicBundleOf bE)
    DY.Libsignal.PQXDH.Refinement.BundleBlob.spkPub bundle = djbKey bE.spkPub ∧
    DY.Libsignal.PQXDH.Refinement.BundleBlob.spkSig bundle = bE.spkSig.toList ∧
    DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkPub bundle = CryptoVerification.E2E.kyberKey bE.kpkPub ∧
    DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkSig bundle = bE.kpkSig.toList ∧
    (match bE.opk with
     | none => hasOpkByte bundle = some 0#8
     | some (_, ok) =>
       hasOpkByte bundle = some 1#8 ∧
       DY.Libsignal.PQXDH.Refinement.BundleBlob.opkPub bundle = djbKey ok) := by
  intro bundle
  have hl4 : ∀ v : BitVec 32, (DY.Libsignal.Composed.Refinement.le32 v).length = 4 := fun v => by
    simp [DY.Libsignal.Composed.Refinement.le32, CryptoVerification.SignalSession.le32]
  have hld : ∀ v : List.Vector (BitVec 8) 32, (djbKey v).length = 33 := fun v => by simp [djbKey]
  have hls : ∀ v : List.Vector (BitVec 8) 64, v.toList.length = 64 := fun v => v.2
  have hlk : ∀ v : List.Vector (BitVec 8) 1568, (CryptoVerification.E2E.kyberKey v).length = 1569 := fun v => by
    simp [CryptoVerification.E2E.kyberKey]
  let opkBlock := match bE.opk with
    | none => List.replicate 38 0#8
    | some (oid, ok) => [1#8] ++ DY.Libsignal.Composed.Refinement.le32 oid ++ djbKey ok
  obtain ⟨hopk_len, hblob⟩ := bundleBlob_publicBundleOf_layout_kg bE
  change opkBlock.length = 38 at hopk_len
  change bundle = DY.Libsignal.Composed.Refinement.le32 bE.regId ++ opkBlock ++
      DY.Libsignal.Composed.Refinement.le32 bE.spkId ++ djbKey bE.spkPub ++ bE.spkSig.toList ++
      DY.Libsignal.Composed.Refinement.le32 bE.kpkId ++ CryptoVerification.E2E.kyberKey bE.kpkPub ++
      bE.kpkSig.toList ++ djbKey bE.idPub at hblob
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold DY.Libsignal.PQXDH.Refinement.BundleBlob.spkPub
    rw [show bundle = (DY.Libsignal.Composed.Refinement.le32 bE.regId ++ opkBlock ++ DY.Libsignal.Composed.Refinement.le32 bE.spkId) ++
          (djbKey bE.spkPub ++ (bE.spkSig.toList ++ DY.Libsignal.Composed.Refinement.le32 bE.kpkId ++
            CryptoVerification.E2E.kyberKey bE.kpkPub ++ bE.kpkSig.toList ++ djbKey bE.idPub)) by rw [hblob]; simp [List.append_assoc],
        slice_mid_kg _ _ _ (by simp [hl4, hopk_len]) (hld _)]
  · unfold DY.Libsignal.PQXDH.Refinement.BundleBlob.spkSig
    rw [show bundle = (DY.Libsignal.Composed.Refinement.le32 bE.regId ++ opkBlock ++ DY.Libsignal.Composed.Refinement.le32 bE.spkId ++ djbKey bE.spkPub) ++
          (bE.spkSig.toList ++ (DY.Libsignal.Composed.Refinement.le32 bE.kpkId ++
            CryptoVerification.E2E.kyberKey bE.kpkPub ++ bE.kpkSig.toList ++ djbKey bE.idPub)) by rw [hblob]; simp [List.append_assoc],
        slice_mid_kg _ _ _ (by simp [hl4, hopk_len, hld]) (hls _)]
  · unfold DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkPub
    rw [show bundle = (DY.Libsignal.Composed.Refinement.le32 bE.regId ++ opkBlock ++ DY.Libsignal.Composed.Refinement.le32 bE.spkId ++
          djbKey bE.spkPub ++ bE.spkSig.toList ++ DY.Libsignal.Composed.Refinement.le32 bE.kpkId) ++
          (CryptoVerification.E2E.kyberKey bE.kpkPub ++ (bE.kpkSig.toList ++ djbKey bE.idPub)) by rw [hblob]; simp [List.append_assoc],
        slice_mid_kg _ _ _ (by simp [hl4, hopk_len, hld, hls]) (hlk _)]
  · unfold DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkSig
    rw [show bundle = (DY.Libsignal.Composed.Refinement.le32 bE.regId ++ opkBlock ++ DY.Libsignal.Composed.Refinement.le32 bE.spkId ++
          djbKey bE.spkPub ++ bE.spkSig.toList ++ DY.Libsignal.Composed.Refinement.le32 bE.kpkId ++
          CryptoVerification.E2E.kyberKey bE.kpkPub) ++ (bE.kpkSig.toList ++ djbKey bE.idPub) by rw [hblob]; simp [List.append_assoc],
        slice_mid_kg _ _ _ (by simp [hl4, hopk_len, hld, hls, hlk]) (hls _)]
  · cases hopk : bE.opk with
    | none =>
      unfold hasOpkByte
      rw [hblob]; simp only [opkBlock, hopk, List.append_assoc]; rw [List.getElem?_append_right (by rw [hl4])]; simp [hl4]
    | some ik =>
      rcases ik with ⟨oid, ok⟩
      refine ⟨by unfold hasOpkByte; rw [hblob]; simp only [opkBlock, hopk, List.append_assoc]; rw [List.getElem?_append_right (by rw [hl4])]; simp [hl4], ?_⟩
      unfold DY.Libsignal.PQXDH.Refinement.BundleBlob.opkPub
      rw [show bundle = (DY.Libsignal.Composed.Refinement.le32 bE.regId ++ [1#8] ++ DY.Libsignal.Composed.Refinement.le32 oid) ++
            (djbKey ok ++ (DY.Libsignal.Composed.Refinement.le32 bE.spkId ++ djbKey bE.spkPub ++ bE.spkSig.toList ++
              DY.Libsignal.Composed.Refinement.le32 bE.kpkId ++ CryptoVerification.E2E.kyberKey bE.kpkPub ++
              bE.kpkSig.toList ++ djbKey bE.idPub)) by rw [hblob]; simp [opkBlock, hopk, List.append_assoc],
          slice_mid_kg _ _ _ (by simp [hl4]) (hld _)]

/-! ## 3. Closed `realOpaqueSem` `initiateKeys` & `initiateState` Bridge -/

private theorem option_guard_eq_some_kg {p : Prop} [Decidable p] {u : Unit} :
    (_root_.guard p : Option Unit) = some u ↔ p := by
  cases u; by_cases hp : p <;> simp [_root_.guard, pure, hp]

private theorem ofU8_modelPrims_x25519_kg {interp : ExternInterpretation}
    (hmatch : RealPrimsMatchKg interp) (X : UnreachedPqxdhPrimitives)
    {sk pk : SignalPqxdh.Bytes} (hsk : sk.length = 32) (hpk : pk.length = 32) :
    ofU8 ((modelPrims X realPEParams).x25519 sk pk) =
      (interp DY.Libsignal.Refinement.x25519AgreementSymbol [clamp (ofU8 sk), ofU8 pk]).getD [] := by
  change ofU8 (vecU8 (realPEParams.C.X (clampScalar (u8Vec 32 sk)) (u8Vec 32 pk))) = _
  rw [ofU8_vecU8]
  have hcl : (clampScalar (u8Vec 32 sk)).toList = clamp (ofU8 sk) := by
    rw [clampScalar_toList_eq_composedClamp, u8Vec_toList_of_len hsk]
  have hpkl : (u8Vec 32 pk).toList = ofU8 pk := u8Vec_toList_of_len hpk
  have hag := hmatch.2.2.2.1 (clampScalar (u8Vec 32 sk)) (u8Vec 32 pk)
  rw [hcl, hpkl] at hag
  rw [hag, Option.getD_some]; rfl

private theorem spqrPq_init_a2b_eq_realOpaqueSem {interp : ExternInterpretation}
    {pqr0 : HwBytes} (hpqr : pqr0.length = 32) :
    (pqxdhSpqrSession realPEParams).init .a2b (bytesToKey32 pqr0) = (realOpaqueSem interp).init pqr0 [0#8] := by
  unfold pqxdhSpqrSession CryptoVerification.LibsignalSpqrV1.spqrV1Session
    CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith
    CryptoVerification.LibsignalSpqrV1.spqrV1Init
    CryptoVerification.LibsignalSpqrV1.spqrV1InitialStateFor
    CryptoVerification.LibsignalSpqrV1.libsignalSpqrParams
    realOpaqueSem DY.Libsignal.Composed.Refinement.Keygen.realSpqrInitKg
    DY.Libsignal.Composed.Refinement.Keygen.spqrDirOfParamsKg?
  dsimp only
  rw [Proofs.libsignal.RngG.CliPure.DecCrypto.keyToBytes32_bytesToKey32_of_length_eq_32 pqr0 hpqr]
  rfl

private theorem realOpaqueSem_init_a2b_eq_spqrInitOf {interp : ExternInterpretation}
    (hmatch : RealPrimsMatchKg interp) (pqr0 : HwBytes) :
    (realOpaqueSem interp).init pqr0 [0#8] = Symbolic.Swarm.SHARED.SpqrBytes.spqrInitOf interp pqr0 [0#8] := by
  have hF : CryptoVerification.SignalSession.realCrypto.F = sha256CompressFunction interp := hmatch.1
  unfold realOpaqueSem DY.Libsignal.Composed.Refinement.Keygen.realSpqrInitKg
    Symbolic.Swarm.SHARED.SpqrBytes.spqrInitOf Symbolic.Swarm.SHARED.SpqrBytes.spqrInitB
  dsimp only
  rw [hF]
  rfl

private theorem rootCreateChain_eq_gamma_createChain_kg
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hEq : ExternCryptoLawsHold interp) (hmatch : RealPrimsMatchKg interp) {rkTerm spkTerm dhsTerm : DY.Bytes}
    {rkBytes : HwBytes} {theirRatchetKey : PublicKey}
    {ephACoins : List.Vector (BitVec 8) 32} {rk1 : RootKey} {ck1 : ChainKey}
    (hrk : rkBytes = gamma interp S g rkTerm) (hrk_len : rkBytes.length = 32)
    (htheir : theirRatchetKey.bytes.toList = gamma interp S g spkTerm)
    (heph : (clampScalar ephACoins).toList = clamp (gamma interp S g dhsTerm))
    (hcc : rootCreateChain realPEParams.C (bytesToKey32 rkBytes)
      theirRatchetKey ⟨clampScalar ephACoins⟩ = .ok (rk1, ck1)) :
    ck1.index = 0#32 ∧
    keyToBytes32 rk1 = gamma interp S g (DY.Libsignal.TripleRatchet.createChain rkTerm spkTerm dhsTerm).1 ∧
    keyToBytes32 ck1.key = gamma interp S g (DY.Libsignal.TripleRatchet.createChain rkTerm spkTerm dhsTerm).2 := by
  unfold rootCreateChain CryptoGames.Ratchet.createChain at hcc
  dsimp only at hcc
  split_ifs at hcc
  dsimp only at hcc
  injection hcc with hpair
  injection hpair with hrk1_eq hck1_eq
  subst hrk1_eq hck1_eq
  let F := sha256CompressFunction interp
  have hF_eq : realPEParams.C.F = F := hmatch.1
  let dhBytes := (realPEParams.C.X (clampScalar (clampScalar ephACoins)) theirRatchetKey.bytes).toList
  obtain ⟨_, htake1, htake2⟩ :=
    Proofs.libsignal.RngG.CliPure.DecCrypto.hkdf_64_whisperRatchet F (rootSalt (bytesToKey32 rkBytes)) dhBytes
  have hdh_eq : dhBytes = Symbolic.Swarm.CREF.TR.dhAgreeBytes interp
        (gamma interp S g dhsTerm) (gamma interp S g spkTerm) := by
    dsimp only [dhBytes, Symbolic.Swarm.CREF.TR.dhAgreeBytes]
    have hag := hmatch.2.2.2.1 (clampScalar ephACoins) theirRatchetKey.bytes
    rw [heph, htheir] at hag
    rw [hag, Option.getD_some, Proofs.libsignal.RngG.CliPure.DecCrypto.clampScalar_idem]
    rfl
  have hprk_eq : hkdfExtract F (rootSalt (bytesToKey32 rkBytes)) dhBytes = hmacWith F rkBytes dhBytes := by
    dsimp only [hkdfExtract, rootSalt, Option.getD]
    change hmacWith F (keyToBytes32 (bytesToKey32 rkBytes)) dhBytes = _
    rw [Proofs.libsignal.RngG.CliPure.DecCrypto.keyToBytes32_bytesToKey32_of_length_eq_32 rkBytes hrk_len]
  have hwr : whisperRatchetInfo = Symbolic.Swarm.CREF.TR.whisperRatchetBytes := by
    unfold whisperRatchetInfo Symbolic.Swarm.CREF.TR.whisperRatchetBytes
    rw [String.toUTF8_eq_toByteArray, ← String.ofList_toList (s := "WhisperRatchet"),
        String.toByteArray_ofList]
    decide
  refine ⟨rfl, ?_, ?_⟩
  · have hrk_bytes : keyToBytes32 (rootKdf F (bytesToKey32 rkBytes) dhBytes).1 = hmacWith F (hkdfExtract F
              (rootSalt (bytesToKey32 rkBytes)) dhBytes)
            ([] ++ whisperRatchetInfo ++ [1#8]) := by
      dsimp only [rootKdf]
      rw [htake1, Proofs.libsignal.RngG.CliPure.DecCrypto.keyToBytes32_bytesToKey32_of_length_eq_32
        _ (CryptoVerification.LibsignalSpqrV1.length_hmacWith F _ _)]
    change keyToBytes32 (rootKdf realPEParams.C.F (bytesToKey32 rkBytes) dhBytes).1 = _
    rw [hF_eq, hrk_bytes, hprk_eq, hdh_eq, List.nil_append, hwr,
        Symbolic.Swarm.CREF.CliPure.IniPure.gamma_tr_createChain_fst interp hEq S g, ← hrk]
    rfl
  · have hck_bytes : keyToBytes32 (rootKdf F (bytesToKey32 rkBytes) dhBytes).2 = hmacWith F (hkdfExtract F
              (rootSalt (bytesToKey32 rkBytes)) dhBytes)
            (hmacWith F (hkdfExtract F (rootSalt (bytesToKey32 rkBytes)) dhBytes)
              ([] ++ whisperRatchetInfo ++ [1#8]) ++
              whisperRatchetInfo ++ [2#8]) := by
      dsimp only [rootKdf]
      rw [htake2, Proofs.libsignal.RngG.CliPure.DecCrypto.keyToBytes32_bytesToKey32_of_length_eq_32
        _ (CryptoVerification.LibsignalSpqrV1.length_hmacWith F _ _)]
    change keyToBytes32 (rootKdf realPEParams.C.F (bytesToKey32 rkBytes) dhBytes).2 = _
    rw [hF_eq, hck_bytes, hprk_eq, hdh_eq, List.nil_append, List.append_assoc, hwr,
        Symbolic.Swarm.CREF.TR.gamma_createChain_snd interp hEq S g, ← hrk]
    rfl

private theorem canonical_and_ooo_of_initiateState {interp : ExternInterpretation} {ks : KeygenSetup}
    {X : UnreachedPqxdhPrimitives} {stA : PqParty} {b : PreKeyBundleFields}
    {tVec : List.Vector (BitVec 8) initiateTapeLen} {x : RecordExtras} {gSess : GhostState HwBytes}
    (hmatch : RealPrimsMatchKg interp)
    (hinit : initiateState X realPEParams stA.party stA.me b tVec = some (x, gSess)) :
    let recState := encodeRecordUnderExtras (fun _ => x) gSess
    let sess := pqSession x gSess
    slots_RecordCanonical_Q slots_NonEmptyV1Q recState sess ∧
    slots_RecordInScopeP ⟨some sess⟩ ∧
    slots_RecordScopeP slots_NonEmptyV1Q ⟨some sess⟩ ∧
    recState = recordBytes (sessionToRecordRecPending sess) ∧
    SpqrOooBounded (pqStateOf recState) := by
  intro recState sess
  have hreach := ReachablePqxdhSessionFor.initiate (aA := ks.aliceAddr) (aB := ks.bobAddr)
    X stA.party stA.me b tVec x gSess hinit
  have hlen31 : (encodeRecordUnderExtras (fun _ => x) gSess).length < 2 ^ 31 :=
    encodeRecordX_initiateState_lt_2pow31 hinit
  obtain ⟨hver, hseeds, hrcLe, hloc, hrem, hrep, hreg, hts, hbk, habk, hkyb⟩ := reachPq_invFor hreach
  have hscope : slots_RecordScopeP slots_NonEmptyV1Q ⟨some sess⟩ :=
    recordScopeP_of_encodeRecordX_length x gSess (by omega)
  have hinScope : slots_RecordInScopeP ⟨some sess⟩ := by
    intro s hs; injection hs with hs'; subst hs'
    refine ⟨hseeds, by dsimp [sess, pqSession]; unfold CryptoGames.LibsignalSession.maxReceiverChains at hrcLe; omega,
      fun k hk => ?_⟩
    simp only [sess, pqSession_pendingKyberPreKey] at hk
    split at hk
    · have := hkyb k hk; omega
    · cases hk
  have hdeser : slots_DeserializeScopeP_Q slots_NonEmptyV1Q ⟨some sess⟩ := by
    have hrecRepr : PureRecordRepr ⟨some sess⟩ := by
      intro s hs; injection hs with hs'; subst hs'
      refine ⟨hrep.1, hrep.2, ?_, by simp only [sess, pqSession_aliceBaseKey]; omega⟩
      dsimp [Session.Wf, sess, pqSession]; cases gSess.session.pendingPreKey <;> rfl
    have hsessScopeP : slots_SessionScopeP sess := by
      refine ⟨hrcLe, fun p hp => ?_, fun k hk => ?_, Or.inr (by simpa only [sess, pqSession_aliceBaseKey] using habk)⟩
      · simp only [sess, pqSession_pendingPreKey] at hp
        split at hp
        · injection hp with hp'; subst hp'; exact hts
        · cases hp
      · simp only [sess, pqSession_pendingKyberPreKey] at hk
        split at hk
        · exact hkyb k hk
        · cases hk
    exact ⟨⟨hinScope, hscope, hrecRepr⟩, sess, rfl, hsessScopeP⟩
  have henc := encodeRecordX_eq_encodeRecord_pqSession x gSess
  have hcanon : slots_RecordCanonical_Q slots_NonEmptyV1Q recState sess :=
    ⟨henc, hdeser, pureBinCanonSession_of_deserializeScopeP_Q_any hdeser⟩
  have hlen63 : (CryptoVerification.E2E.Record.encodeRecord ⟨some sess⟩).length < 2 ^ 63 := by
    rw [← henc]; omega
  have hrecBytes : recState = recordBytes (sessionToRecordRecPending sess) := by
    dsimp only [recState]
    rw [henc, Symbolic.Swarm.CREF.Cli.recordBytes_sessionToRecordRecPending_of_encodeRecord_lt sess hlen63]
  have hooo : SpqrOooBounded (pqStateOf recState) := by
    rw [Symbolic.Swarm.CREF.CliPure.IniPure.pqStateOf_of_pureRecordCanonical_Q hcanon]
    unfold initiateState at hinit
    rcases hik : initiateKeys (modelPrims X realPEParams)
        (initiateInput realPEParams stA.me b tVec) with _ | ⟨dk, hdr⟩
    · simp [hik] at hinit
    · rw [hik] at hinit; dsimp only at hinit
      unfold CryptoGames.LibsignalSession.initializeInitiatorSession at hinit
      dsimp only [bind, Except.bind, pure, Except.pure] at hinit
      rcases hrc : rootCreateChain realPEParams.C (bytesToKey32 (ofU8 dk.rootKey)) ⟨b.spkPub⟩
          (KeyPair.generate realPEParams.C (bytesToKey32 ((tVec.toList.drop 160).take 32))).privateKey with
        _ | ⟨rk1, ck1⟩
      · simp [hrc] at hinit
      · rw [hrc] at hinit
        simp only [Option.some.injEq, Prod.mk.injEq] at hinit
        rcases hinit with ⟨rfl, rfl⟩
        have hpqr_len : (ofU8 dk.pqrKey).length = 32 := by
          unfold initiateKeys at hik
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, option_guard_eq_some_kg] at hik
          obtain ⟨⟨⟩, _, ⟨⟩, _, ⟨⟩, _, ⟨⟨ss, kemCt⟩, _, ⟨⟩, _, ⟨⟩, _, ⟨⟩, _, ⟨⟩, _, hdr_eq⟩⟩ := hik
          injection hdr_eq with hdr_pair
          injection hdr_pair with hdk_eq _
          rw [← hdk_eq]
          exact (ofU8_hkdfDerive96_modelPrims X realPEParams _).2.2.2
        change SpqrOooBounded ((pqxdhSpqrSession realPEParams).init .a2b (bytesToKey32 (ofU8 dk.pqrKey)))
        rw [spqrPq_init_a2b_eq_realOpaqueSem (interp := interp) hpqr_len, realOpaqueSem_init_a2b_eq_spqrInitOf hmatch]
        exact (Symbolic.Swarm.CREF.spqrOooBounded_spqrInitOf_a2b interp (ofU8 dk.pqrKey) (by omega)).1
  exact ⟨hcanon, hinScope, hscope, hrecBytes, hooo⟩

private theorem aliceStart_stateRel_pending_kg {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {b_party : Participant} {o : AliceHandshakeOut} (ourIdentity theirIdentity : IdentityKey)
    (theirRatchetKey baseKey : PublicKey) (rk1 : RootKey) (ck0 : BitVec 256)
    (sendingKeyPair : KeyPair) (ck1 : ChainKey) (opkId? : Option (BitVec 32))
    (spkId kyberPreKeyId remoteRegId localRegId : BitVec 32) (kemCtSer pqBytes : HwBytes)
    (hourId : ourIdentity.serialize = gamma interp S g (serializedIk o.ikA))
    (htheirId : theirIdentity.serialize = gamma interp S g (serializedIk o.ikB)) (hrk1 : keyToBytes32 rk1 =
      gamma interp S g (DY.Libsignal.TripleRatchet.createChain o.keys.rk o.spk (randTerm (tr.length + 2) 32)).1)
    (hsendPub : sendingKeyPair.publicKey.bytes.toList =
      gamma interp S g (DY.DiffieHellman.dhPk (randTerm (tr.length + 2) 32)))
    (hsendPriv : sendingKeyPair.privateKey.bytes.toList = clamp (gamma interp S g (randTerm (tr.length + 2) 32)))
    (hckIdx : ck1.index = 0#32) (hckKey : keyToBytes32 ck1.key =
      gamma interp S g (DY.Libsignal.TripleRatchet.createChain o.keys.rk o.spk (randTerm (tr.length + 2) 32)).2)
    (htheirRatchet : theirRatchetKey.serialize = serializedKey (gamma interp S g o.spk))
    (hck0 : keyToBytes32 ck0 = gamma interp S g o.keys.ck)
    (hpq : pqBytes = gamma interp S g (DY.Spqr.spqrInit o.keys.pqr spqrA2B)) :
    let sess := aliceInitiatedSessionV1
      ourIdentity theirIdentity theirRatchetKey baseKey rk1 ck0 sendingKeyPair ck1 opkId?
      spkId kyberPreKeyId remoteRegId localRegId kemCtSer pqBytes
    StateRel interp S g (aliceStartState tr b_party o) (sessionToRecordRecPending sess) := by
  intro sess
  let dhsA := randTerm (tr.length + 2) 32
  refine ⟨rfl, ?_⟩
  unfold sessionToRecordRecPending Symbolic.Swarm.CREF.TR.eraseSkipped
    Symbolic.Swarm.CREF.TR.eraseUnmodelled Symbolic.Swarm.CREF.TR.sessionOf
    sessionToSessionRec
    Swarm.Phase0WholeFunctionBridge.senderChainToChainRec
    receiverChainToChainRec
    sess aliceInitiatedSessionV1 aliceInitiatedStateV1 aliceStartState
  simp only [Option.map_some, Option.getD_some, List.map_cons, List.map_nil]
  have hpub_ser : sendingKeyPair.publicKey.serialize = serializedKey
        ((interp DY.Libsignal.Refinement.x25519PublicKeySymbol [clamp (gamma interp S g dhsA)]).getD []) := by
    change 0x05#8 :: sendingKeyPair.publicKey.bytes.toList = _
    rw [hsendPub, gamma_dhPk_kg]
    rfl
  rw [hourId, htheirId, gamma_serializedIk, gamma_serializedIk, Symbolic.Swarm.CREF.serializedKey_drop1_ecKey,
      Symbolic.Swarm.CREF.serializedKey_drop1_ecKey,
      hrk1, hpub_ser, hsendPriv, hckIdx, hckKey, htheirRatchet, hck0, hpq]
  rfl

/-- Master post-initiation bridge directly from `initiateState` to `AliceInitPendingKg` and
`RecordEntryInvKg` for closed `realOpaqueSem interp`, arbitrary `0 ≤ nA, nB ≤ 100`, arbitrary
`ValidAddressPair`, and ANY clean explanation `(g, tr_pre)` whose `gamma` agrees with `b` and
`tVec`. -/
private theorem initiateState_ok_aliceInitPendingKg
    {interp : ExternInterpretation} {ks : KeygenSetup} {accepted : List HwBytes}
    {stA : PqParty} {dA : DirectorySnapshot} {X : UnreachedPqxdhPrimitives} {b : PreKeyBundleFields}
    {tVec : List.Vector (BitVec 8) initiateTapeLen} {x : RecordExtras} {gSess : GhostState HwBytes}
    {g : Ghost} {tr_pre : ExecTrace} {spk pqpk : DY.Bytes} {opk : Option DY.Bytes} (hwf : KeygenSetupWF ks)
    (hcontracts : ExternContractsHoldKeygen interp) (hmatch : RealPrimsMatchKg interp)
    (hreach : tr_pre.Reachable reachability) (hA : PartyInvFor interp realPEParams ks accepted ks.alice stA dA)
    (hid_b : b.idPub.toList = pubBytes interp (keygenIkSec ks.coinsB))
    (hinit : initiateState X realPEParams stA.party stA.me b tVec = some (x, gSess))
    (hγ_ikA : gamma interp (realOpaqueSem interp) g (randTerm 0 32) = keygenIkSec ks.coinsA)
    (hγ_ikB : gamma interp (realOpaqueSem interp) g (DY.DiffieHellman.dhPk (randTerm 5 32)) =
      pubBytes interp (keygenIkSec ks.coinsB))
    (hγ_spk : gamma interp (realOpaqueSem interp) g spk = b.spkPub.toList)
    (hγ_pqpk : gamma interp (realOpaqueSem interp) g pqpk = b.kpkPub.toList)
    (hγ_opk : opk.map (gamma interp (realOpaqueSem interp) g) = b.opk.map (fun p => p.2.toList))
    (hγ_ek : gamma interp (realOpaqueSem interp) g (randTerm tr_pre.length 32) = tVec.toList.take 32)
    (hγ_e : gamma interp (realOpaqueSem interp) g (randTerm (tr_pre.length + 1) 32) = (initiateKemCoins tVec).toList)
    (hγ_dhs : gamma interp (realOpaqueSem interp) g (randTerm (tr_pre.length + 2) 32) =
      (tVec.toList.drop 160).take 32) :
    let o := aliceOut tr_pre (randTerm 0 32) (DY.DiffieHellman.dhPk (randTerm 5 32)) spk pqpk opk
    let tr' := aliceStartTrOfOut tr_pre ks.alice ks.bob o
    let recState := encodeRecordUnderExtras (fun _ => x) gSess
    AliceInitPendingKg interp ks (realOpaqueSem interp) g tr'
      (some (bundlePreKeyIdsKg (bundleBlob (publicBundleOf b))))
      recState ∧
    RecordEntryInvKg interp (realOpaqueSem interp) g tr' ks.alice recState := by
  intro o tr' recState
  let S := realOpaqueSem interp
  have hEq : ExternCryptoLawsHold interp := hcontracts.1
  obtain ⟨hcanon, hinScope, hscope, hrecBytes, _⟩ := canonical_and_ooo_of_initiateState (ks := ks) hmatch hinit
  have hme_A : stA.me = ⟨CryptoGames.MLKEM.toByteVec 32 (keygenIkSec ks.coinsA), keygenRegId ks.coinsA⟩ := by
    have hme := hA.me_eq
    dsimp only [coinsOfParty] at hme
    simp only [↓reduceIte] at hme
    exact hme
  have hikA_len : (keygenIkSec ks.coinsA).length = 32 := by
    unfold keygenIkSec clamp DY.Libsignal.Refinement.slice
    have hc := hwf.2.2.2.2.1
    unfold keygenCoinsLen at hc
    simp only [List.drop_zero, List.length_take, hc, show 32 ≤ 452 + 352 * ks.nA by omega,
      Nat.min_eq_left, ↓reduceIte, List.length_mapIdx]
  have hvec_ikA : (CryptoGames.MLKEM.toByteVec 32 (keygenIkSec ks.coinsA)).toList = keygenIkSec ks.coinsA := by
    apply List.ext_getElem
    · simp [CryptoGames.MLKEM.toByteVec, hikA_len]
    · intro i hi1 hi2
      simp only [CryptoGames.MLKEM.toByteVec, List.Vector.toList_mk, List.getElem_map,
        List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
  have ht_len : tVec.toList.length = 192 := tVec.toList_length
  unfold initiateState at hinit
  rcases hik : initiateKeys (modelPrims X realPEParams) (initiateInput realPEParams stA.me b tVec) with _ | ⟨dk, hdr⟩
  · simp [hik] at hinit
  · rw [hik] at hinit; dsimp only at hinit
    unfold CryptoGames.LibsignalSession.initializeInitiatorSession at hinit
    dsimp only [bind, Except.bind, pure, Except.pure] at hinit
    rcases hrc : rootCreateChain realPEParams.C (bytesToKey32 (ofU8 dk.rootKey)) ⟨b.spkPub⟩
        (KeyPair.generate realPEParams.C (bytesToKey32 ((tVec.toList.drop 160).take 32))).privateKey with
      _ | ⟨rk1, ck1⟩
    · simp [hrc] at hinit
    · rw [hrc] at hinit
      simp only [Option.some.injEq, Prod.mk.injEq] at hinit
      rcases hinit with ⟨hx_eq, hg_eq⟩
      -- Unpack `initiateKeys`
      have hik' := hik
      unfold initiateKeys at hik'
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, option_guard_eq_some_kg] at hik'
      obtain ⟨⟨⟩, _, ⟨⟩, _, ⟨⟩, _, ⟨⟨ss, kemCt⟩, hkem, ⟨⟩, _, ⟨⟩, _, ⟨⟩, _, ⟨⟩, _, hdr_eq⟩⟩ := hik'
      injection hdr_eq with hdr_pair
      injection hdr_pair with hdk_eq hhdr_eq
      let M := modelPrims X realPEParams
      let inp := initiateInput realPEParams stA.me b tVec
      have hkem' : M.kemEncaps inp.bundle.pqspkB inp.kemCoins = some (ss, kemCt) := hkem
      have hpkLen : ((vecU8 b.kpkPub).length == SignalPqxdh.kyberPkLen) = true := by
        simp [vecU8, toU8, SignalPqxdh.kyberPkLen]
      dsimp only [M, modelPrims, CryptoVerification.E2E.blockLevelPrims, inp, initiateInput] at hkem'
      simp only [hpkLen, ↓reduceIte] at hkem'
      change (let (ct, ss') :=
          realPEParams.Q.encaps (u8Vec 1568 (vecU8 b.kpkPub)) (u8Vec 32 (vecU8 (initiateKemCoins tVec)))
        some (vecU8 ss', vecU8 ct)) = some (ss, kemCt) at hkem'
      rw [u8Vec_vecU8, u8Vec_vecU8] at hkem'
      let res := realPEParams.Q.encaps b.kpkPub (initiateKemCoins tVec)
      change some (vecU8 res.2, vecU8 res.1) = some (ss, kemCt) at hkem'
      injection hkem' with hss_ct
      injection hss_ct with hss_eq hct_eq
      have henc_ag := hmatch.2.2.2.2.2.1 b.kpkPub (initiateKemCoins tVec)
      have hent_len : (initiateKemCoins tVec).toList.length = 32 := List.Vector.toList_length _
      have hmkRand : ∀ ts n, Symbolic.Swarm.COMPOSED.CompTrace.mkRand ts n = randTerm ts n := fun _ _ => rfl
      have hct_eq_γ : (u8Vec 1568 hdr.kemCt).toList = gamma interp S g o.ct := by
        rw [← hhdr_eq]; dsimp only
        rw [← hct_eq, u8Vec_vecU8]
        dsimp only [o, aliceOut, DY.Libsignal.PQXDH.aliceAgreement]
        rw [Symbolic.Swarm.CREF.TR.gamma_kemEncap_fst, hmkRand, hγ_pqpk, hγ_e]
        simp only [hent_len, ↓reduceIte]
        rw [henc_ag, Option.getD_some, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
        rfl
      have hss_eq_γ : ofU8 ss = gamma interp S g (DY.PQKem.kemEncap pqpk (randTerm (tr_pre.length + 1) 32)).2 := by
        rw [← hss_eq, ofU8_vecU8, Symbolic.Swarm.CREF.TR.gamma_kemEncap_snd, hγ_pqpk, hγ_e]
        simp only [hent_len, ↓reduceIte]
        rw [henc_ag, Option.getD_some, List.drop_left' (by simp)]
        rfl
      have hek_eq_γ : (u8Vec 32 hdr.ekAPk).toList = gamma interp S g o.ek := by
        rw [← hhdr_eq]; dsimp only
        change (u8Vec 32 (vecU8 (realPEParams.C.pubKey
          (clampScalar (u8Vec 32 (toU8 (tVec.toList.take 32))))))).toList = _
        rw [u8Vec_vecU8]
        have hu8_ek : (u8Vec 32 (toU8 (tVec.toList.take 32))).toList = tVec.toList.take 32 := by
          rw [u8Vec_toList_of_len (by simp [ht_len]), ofU8_toU8]
        have hcl_ek : (clampScalar (u8Vec 32 (toU8 (tVec.toList.take 32)))).toList = clamp (tVec.toList.take 32) := by
          rw [clampScalar_toList_eq_composedClamp, hu8_ek]
        have hpub := hmatch.2.2.2.2.1 (clampScalar (u8Vec 32 (toU8 (tVec.toList.take 32))))
        rw [hcl_ek] at hpub
        dsimp only [o, aliceOut]
        rw [hmkRand, gamma_dhPk_kg, hγ_ek]; unfold pubBytes; rw [hpub, Option.getD_some]; rfl
      have hdh1 : ofU8 (M.x25519 inp.ikASk inp.bundle.spkB) =
          gamma interp S g (DY.Libsignal.PQXDH.agree spk (randTerm 0 32)) := by
        have hcl_ikA : clamp (keygenIkSec ks.coinsA) = keygenIkSec ks.coinsA := by
          have hs_len : (DY.Libsignal.Refinement.slice ks.coinsA 0 32).length = 32 := by
            unfold DY.Libsignal.Refinement.slice
            have hc := hwf.2.2.2.2.1
            unfold keygenCoinsLen at hc
            simp [hc]; omega
          have hv : (CryptoGames.MLKEM.toByteVec 32 (DY.Libsignal.Refinement.slice ks.coinsA 0 32)).toList =
              DY.Libsignal.Refinement.slice ks.coinsA 0 32 := by
            apply List.ext_getElem
            · simp [CryptoGames.MLKEM.toByteVec, hs_len]
            · intro i hi1 hi2
              simp only [CryptoGames.MLKEM.toByteVec, List.Vector.toList_mk, List.getElem_map,
                List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
          unfold keygenIkSec
          rw [← hv, ← clampScalar_toList_eq_composedClamp, ← clampScalar_toList_eq_composedClamp,
              Proofs.libsignal.RngG.CliPure.DecCrypto.clampScalar_idem]
        dsimp only [inp, initiateInput]
        rw [hme_A, ofU8_modelPrims_x25519_kg hmatch X (by simp [vecU8]) (by simp [vecU8]),
            ofU8_vecU8, ofU8_vecU8, gamma_agree interp hEq, hγ_ikA, hγ_spk]
        unfold keyPairOf
        dsimp only
        rw [clampScalar_toList_eq_composedClamp, hvec_ikA, hcl_ikA, hcl_ikA]
      have hdh2 : ofU8 (M.x25519 inp.ekASk inp.bundle.ikB) =
          gamma interp S g (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 5 32))
            (randTerm tr_pre.length 32)) := by
        dsimp only [inp, initiateInput]
        rw [ofU8_modelPrims_x25519_kg hmatch X (by simp [ht_len]) (by simp [vecU8]),
            ofU8_toU8, ofU8_vecU8, gamma_agree interp hEq, hγ_ek, hγ_ikB, hid_b]
      have hdh3 : ofU8 (M.x25519 inp.ekASk inp.bundle.spkB) =
          gamma interp S g (DY.Libsignal.PQXDH.agree spk (randTerm tr_pre.length 32)) := by
        dsimp only [inp, initiateInput]
        rw [ofU8_modelPrims_x25519_kg hmatch X (by simp [ht_len]) (by simp [vecU8]),
            ofU8_toU8, ofU8_vecU8, gamma_agree interp hEq, hγ_ek, hγ_spk]
      have hsec_eq : ofU8 (SignalPqxdh.buildSecrets (M.x25519 inp.ikASk inp.bundle.spkB)
          (M.x25519 inp.ekASk inp.bundle.ikB)
          (M.x25519 inp.ekASk inp.bundle.spkB)
          (inp.bundle.opkB?.map fun (_, opkPk) => M.x25519 inp.ekASk opkPk) ss) =
          gamma interp S g (DY.Libsignal.PQXDH.pqxdhIkm (DY.Libsignal.PQXDH.agree spk (randTerm 0 32))
            (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 5 32)) (randTerm tr_pre.length 32))
            (DY.Libsignal.PQXDH.agree spk (randTerm tr_pre.length 32))
            (opk.map (DY.Libsignal.PQXDH.agree · (randTerm tr_pre.length 32)))
            (DY.PQKem.kemEncap pqpk (randTerm (tr_pre.length + 1) 32)).2) := by
        rw [Symbolic.Swarm.CREF.TR.gamma_pqxdhIkm, ← hdh1, ← hdh2, ← hdh3, ← hss_eq_γ]
        cases hopk_b : b.opk with
        | none =>
          rw [hopk_b] at hγ_opk
          cases opk with
          | none =>
            unfold SignalPqxdh.buildSecrets Symbolic.Swarm.CREF.TR.pqxdhIkmBytes
            simp [inp, initiateInput, hopk_b, ofU8_append, ofU8_f_x25519_eq, List.append_assoc]
          | some _ => simp at hγ_opk
        | some ik =>
          rcases ik with ⟨oid, okVec⟩
          rw [hopk_b] at hγ_opk
          cases opk with
          | none => simp at hγ_opk
          | some opkT =>
            simp only [Option.map_some, Option.some.injEq] at hγ_opk
            have hdh4 : ofU8 (M.x25519 (toU8 (tVec.toList.take 32)) (vecU8 okVec)) =
                gamma interp S g (DY.X25519.agree opkT (randTerm tr_pre.length 32)) := by
              rw [ofU8_modelPrims_x25519_kg hmatch X (by simp [ht_len]) (by simp [vecU8]),
                  ofU8_toU8, ofU8_vecU8, gamma_agree interp hEq, hγ_ek, hγ_opk]
            unfold SignalPqxdh.buildSecrets Symbolic.Swarm.CREF.TR.pqxdhIkmBytes
            simp [inp, initiateInput, hopk_b, ofU8_append, ofU8_f_x25519_eq, hdh4, List.append_assoc]
      obtain ⟨hkdf_eq, hrk_l, hck_l, hpqr_l⟩ := ofU8_hkdfDerive96_modelPrims X realPEParams _
      rw [hdk_eq] at hkdf_eq hrk_l hck_l hpqr_l
      have hF_eq : realPEParams.C.F = sha256CompressFunction interp := hmatch.1
      rw [hsec_eq, hF_eq] at hkdf_eq
      have hγ_kdf := Symbolic.Swarm.CREF.TR.gamma_pqxdhKdf interp S g (DY.Libsignal.PQXDH.pqxdhIkm
          (DY.Libsignal.PQXDH.agree spk (randTerm 0 32))
          (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 5 32)) (randTerm tr_pre.length 32))
          (DY.Libsignal.PQXDH.agree spk (randTerm tr_pre.length 32))
          (opk.map (DY.Libsignal.PQXDH.agree · (randTerm tr_pre.length 32)))
          (DY.PQKem.kemEncap pqpk (randTerm (tr_pre.length + 1) 32)).2)
      have hrk_bytes : ofU8 dk.rootKey = gamma interp S g o.keys.rk := (congrArg Prod.fst hkdf_eq).trans hγ_kdf.1.symm
      have hck_bytes : ofU8 dk.chainKey = gamma interp S g o.keys.ck :=
        (congrArg (fun p => p.2.1) hkdf_eq).trans hγ_kdf.2.1.symm
      have hpqr_bytes : ofU8 dk.pqrKey = gamma interp S g o.keys.pqr :=
        (congrArg (fun p => p.2.2) hkdf_eq).trans hγ_kdf.2.2.symm
      have hdhs_len : ((tVec.toList.drop 160).take 32).length = 32 := by simp [ht_len]
      have hkp33_eq : KeyPair.generate realPEParams.C (bytesToKey32 ((tVec.toList.drop 160).take 32)) =
          keyPairOf realPEParams.C (vec32 ((tVec.toList.drop 160).take 32)) :=
        keyPair_generate_bytesToKey32_eq_keyPairOf realPEParams.C hdhs_len
      have hsend_priv : (keyPairOf realPEParams.C (vec32 ((tVec.toList.drop 160).take 32))).privateKey.bytes.toList =
          clamp ((tVec.toList.drop 160).take 32) := by
        unfold keyPairOf; dsimp only
        rw [clampScalar_toList_eq_composedClamp, Proofs.libsignal.Hooks2.vec32_toList_of_length_32' _ hdhs_len]
      have hsend_pub : (keyPairOf realPEParams.C (vec32 ((tVec.toList.drop 160).take 32))).publicKey.bytes.toList =
          pubBytes interp ((tVec.toList.drop 160).take 32) := by
        have hpub := hmatch.2.2.2.2.1 (clampScalar (vec32 ((tVec.toList.drop 160).take 32)))
        have hcl : (clampScalar (vec32 ((tVec.toList.drop 160).take 32))).toList =
            clamp ((tVec.toList.drop 160).take 32) := by
          rw [clampScalar_toList_eq_composedClamp, Proofs.libsignal.Hooks2.vec32_toList_of_length_32' _ hdhs_len]
        rw [hcl] at hpub
        unfold keyPairOf pubBytes; dsimp only
        rw [hpub, Option.getD_some]; rfl
      have heph_cl : (clampScalar (vec32 ((tVec.toList.drop 160).take 32))).toList =
          clamp (gamma interp S g (randTerm (tr_pre.length + 2) 32)) := by
        rw [clampScalar_toList_eq_composedClamp,
            Proofs.libsignal.Hooks2.vec32_toList_of_length_32' _ hdhs_len, hγ_dhs]
      rw [hkp33_eq] at hrc
      obtain ⟨hck1_idx, hrk1_γ, hck1_γ⟩ :=
        rootCreateChain_eq_gamma_createChain_kg hEq hmatch hrk_bytes hrk_l hγ_spk.symm heph_cl hrc
      have hpqBytes_eq : (pqxdhSpqrSession realPEParams).init .a2b (bytesToKey32 (ofU8 dk.pqrKey)) =
          gamma interp S g (DY.Spqr.spqrInit o.keys.pqr spqrA2B) := by
        rw [spqrPq_init_a2b_eq_realOpaqueSem (interp := interp) hpqr_l,
            Symbolic.Swarm.CREF.gamma_spqrInit, hpqr_bytes,
            Symbolic.Swarm.CREF.TR.gamma_spqrParams_a2b]
      have hkyb_ser : CryptoVerification.E2E.kyberKey (u8Vec 1568 hdr.kemCt) = kyberKey (gamma interp S g o.ct) := by
        unfold CryptoVerification.E2E.kyberKey kyberKey; rw [hct_eq_γ]
      have hour_ser : (⟨(keyPairOf realPEParams.C stA.me.idPriv).publicKey⟩ : IdentityKey).serialize =
          gamma interp S g (serializedIk o.ikA) := by
        rw [hme_A]
        have hpub := hmatch.2.2.2.2.1 (clampScalar (CryptoGames.MLKEM.toByteVec 32 (keygenIkSec ks.coinsA)))
        have hcl : (clampScalar (CryptoGames.MLKEM.toByteVec 32 (keygenIkSec ks.coinsA))).toList =
            clamp (keygenIkSec ks.coinsA) := by
          rw [clampScalar_toList_eq_composedClamp, hvec_ikA]
        rw [hcl] at hpub
        dsimp only [o, aliceOut]
        rw [gamma_serializedIk, gamma_dhPk_kg, hγ_ikA]
        unfold IdentityKey.serialize PublicKey.serialize keyPairOf ecKey pubBytes
        dsimp only
        rw [hpub, Option.getD_some]; rfl
      have htheir_ser : (⟨⟨b.idPub⟩⟩ : IdentityKey).serialize = gamma interp S g (serializedIk o.ikB) := by
        dsimp only [o, aliceOut]
        rw [gamma_serializedIk, hγ_ikB]
        unfold IdentityKey.serialize PublicKey.serialize ecKey
        rw [hid_b]; rfl
      have hbase_ser : (⟨u8Vec 32 hdr.ekAPk⟩ : PublicKey).serialize = ecKey (gamma interp S g o.ek) := by
        unfold PublicKey.serialize ecKey; rw [hek_eq_γ]; rfl
      have hspk_ser : (⟨b.spkPub⟩ : PublicKey).serialize = serializedKey (gamma interp S g o.spk) := by
        unfold PublicKey.serialize serializedKey ecKey
        dsimp only [o, aliceOut]; rw [hγ_spk]; rfl
      have hck0_γ : keyToBytes32 (bytesToKey32 (ofU8 dk.chainKey)) = gamma interp S g o.keys.ck := by
        rw [Proofs.libsignal.RngG.CliPure.DecCrypto.keyToBytes32_bytesToKey32_of_length_eq_32 _ hck_l, hck_bytes]
      have hsend_pub_γ : (keyPairOf realPEParams.C (vec32 ((tVec.toList.drop 160).take 32))).publicKey.bytes.toList =
          gamma interp S g (DY.DiffieHellman.dhPk (randTerm (tr_pre.length + 2) 32)) := by
        rw [hsend_pub, gamma_dhPk_kg, hγ_dhs]
      have hsend_priv_γ : (keyPairOf realPEParams.C (vec32 ((tVec.toList.drop 160).take 32))).privateKey.bytes.toList =
          clamp (gamma interp S g (randTerm (tr_pre.length + 2) 32)) := by
        rw [hsend_priv, hγ_dhs]
      have hsess_eq : pqSession x gSess = aliceInitiatedSessionV1
            ⟨(keyPairOf realPEParams.C stA.me.idPriv).publicKey⟩ ⟨⟨b.idPub⟩⟩ ⟨b.spkPub⟩
            ⟨u8Vec 32 hdr.ekAPk⟩ rk1 (bytesToKey32 (ofU8 dk.chainKey))
            (keyPairOf realPEParams.C (vec32 ((tVec.toList.drop 160).take 32))) ck1
            (b.opk.map Prod.fst) b.spkId b.kpkId b.regId (keygenRegId ks.coinsA)
            (kyberKey (gamma interp S g o.ct))
            (gamma interp S g (DY.Spqr.spqrInit o.keys.pqr spqrA2B)) := by
        subst hx_eq hg_eq
        rw [hkp33_eq, hpqBytes_eq]
        have hregA : stA.me.regId = keygenRegId ks.coinsA := by rw [hme_A]
        unfold pqSession aliceInitiatedSessionV1 aliceInitiatedStateV1 initiatorRecordExtras
        simp [SessionState.new, SessionState.addReceiverChain, SessionState.setSenderChain,
          SessionState.setUnacknowledgedPreKeyMessage, CryptoGames.LibsignalSession.currentVersion,
          CryptoGames.LibsignalSession.maxReceiverChains, hregA, hkyb_ser]
      have hstRel : StateRel interp S g (aliceStartState tr_pre ks.bob o)
          (sessionToRecordRecPending (pqSession x gSess)) := by
        rw [hsess_eq]
        exact aliceStart_stateRel_pending_kg
          ⟨(keyPairOf realPEParams.C stA.me.idPriv).publicKey⟩ ⟨⟨b.idPub⟩⟩ ⟨b.spkPub⟩
          ⟨u8Vec 32 hdr.ekAPk⟩ rk1 (bytesToKey32 (ofU8 dk.chainKey))
          (keyPairOf realPEParams.C (vec32 ((tVec.toList.drop 160).take 32))) ck1
          (b.opk.map Prod.fst) b.spkId b.kpkId b.regId (keygenRegId ks.coinsA)
          (kyberKey (gamma interp S g o.ct))
          (gamma interp S g (DY.Spqr.spqrInit o.keys.pqr spqrA2B))
          hour_ser htheir_ser hrk1_γ hsend_pub_γ hsend_priv_γ hck1_idx hck1_γ hspk_ser hck0_γ rfl
      have hks_tr : TRKeyShape interp S g (aliceStartState tr_pre ks.bob o) := by
        have hcc := Symbolic.Swarm.CREF.length_gamma_createChain interp S g o.keys.rk o.spk
          (randTerm (tr_pre.length + 2) 32)
        refine ⟨?_, hcc.2, ?_, ?_⟩
        · dsimp only [aliceStartState]; rw [hγ_dhs, hdhs_len]
        · dsimp only [aliceStartState]; rw [gamma_serializedIk]; rfl
        · dsimp only [aliceStartState]; rw [gamma_serializedIk]; rfl
      have hmk_nil : ∀ c ∈ (sessionToRecordRecPending (pqSession x gSess)).current.receiverChains,
          c.messageKeys = [] := by
        intro c hc
        rw [hsess_eq] at hc
        dsimp only [sessionToRecordRecPending, aliceInitiatedSessionV1, aliceInitiatedStateV1, sessionToSessionRec,
          receiverChainToChainRec] at hc
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hc
        subst hc; rfl
      have hrc_nd : ((sessionToRecordRecPending (pqSession x gSess)).current.receiverChains.map
          ChainRec.senderRatchetKey).Nodup := by
        rw [hsess_eq]
        dsimp only [sessionToRecordRecPending, aliceInitiatedSessionV1, aliceInitiatedStateV1, sessionToSessionRec,
          receiverChainToChainRec]
        simp
      have hgetSt := Symbolic.Swarm.CREF.getLocalState_aliceStartTrOfOut tr_pre ks.alice ks.bob o
      have hcurSt := Symbolic.Swarm.CREF.isCurrentSnapshot_aliceStartTrOfOut tr_pre ks.alice ks.bob o
      have hgetEk := Symbolic.Swarm.CREF.getMessageSentAt_ek_aliceStartTrOfOut tr_pre ks.alice ks.bob o
      have hgetCt := Symbolic.Swarm.CREF.getMessageSentAt_ct_aliceStartTrOfOut tr_pre ks.alice ks.bob o
      have hppk : DY.Libsignal.Composed.Refinement.pendingPreKey tr' (tr_pre.length + 8) = some (o.ek, o.ct) :=
        Symbolic.Proofs.Swarm.UA.PendingPreKey.pendingPreKey_iniAliceStartTr
          (Symbolic.Proofs.Swarm.UA.PendingPreKey.handshakeSessionValid_reachable hreach)
          ks.alice ks.bob o
      have hpending : AliceInitPendingKg interp ks S g tr' (some (bundlePreKeyIdsKg (bundleBlob (publicBundleOf b))))
          recState := by
        refine ⟨pqSession x gSess, ⟨keyPairOf realPEParams.C (vec32 ((tVec.toList.drop 160).take 32)), ck1⟩,
          ⟨⟨b.idPub⟩⟩,
          { preKeyId := b.opk.map Prod.fst, signedPreKeyId := b.spkId,
            baseKey := ⟨u8Vec 32 hdr.ekAPk⟩, timestamp := 0#64 },
          { preKeyId := b.kpkId, ciphertext := kyberKey (gamma interp S g o.ct) },
          aliceStartState tr_pre ks.bob o,
          tr_pre.length + 8, tr_pre.length + 3, tr_pre.length + 4, o.ek, o.ct,
          hcanon, hinScope, hscope, hgetSt, hcurSt, rfl, rfl, hgetEk, hgetCt, hppk, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ⟨sessionToRecordRecPending (pqSession x gSess), hrecBytes, hstRel, hks_tr, hmk_nil, hrc_nd⟩⟩
        · rw [bundlePreKeyIdsKg_bundleBlob_publicBundleOf]
        · rw [hsess_eq]; rfl
        · rw [hsess_eq]; rfl
        · rw [hsess_eq]; rfl
        · rw [hsess_eq]; exact hour_ser
        · rw [hsess_eq]; rfl
        · exact htheir_ser
        · rw [hsess_eq]; rfl
        · exact hsend_pub_γ
        · exact hck1_γ
        · exact hck1_idx
        · rw [hsess_eq]; rfl
        · rfl
        · exact hbase_ser
        · rw [hsess_eq]; rfl
        · rfl
        · rw [hsess_eq]; rfl
      have hrecInv : RecordEntryInvKg interp S g tr' ks.alice recState :=
        ⟨sessionToRecordRecPending (pqSession x gSess), aliceStartState tr_pre ks.bob o, tr_pre.length + 8,
          Or.inl hrecBytes, hgetSt, hcurSt, hstRel,
          (fun c hc k hk => by rw [hmk_nil c hc] at hk; cases hk),
          hks_tr, hrc_nd,
          (fun c hc => by rw [hmk_nil c hc]; simp),
          (fun c hc k hk => by rw [hmk_nil c hc] at hk; cases hk)⟩
      exact ⟨hpending, hrecInv⟩

/-! ## 4. Multi-Key `SetupIniN` Pinning, `Step.aliceStart` Mechanics, & `StepInvAtKg` Preservation -/

private abbrev PQStEntryKg :=
  DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState PQXDHState)
private abbrev PQEvEntryKg := DY.ProtocolEvent.ExecEntryT PQXDHEvent

private theorem at?_append_self_kg {E₁ E₂ : Type} [ExecTraceTypes.Has E₁] [ExecTraceTypes.Has E₂]
    (tr : ExecTrace) (e : E₂) :
    ((tr.append e).at? tr.length : Option E₁) = TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) := by
  have hlt : tr.length < (Trace.snoc tr (TraceEntryHas.inj e : ExecTrace.Entry)).length := by
    simp [DY.Trace.length_eq_2]
  simp only [DY.Trace.at?, DY.Trace.append_eq_1, hlt, ↓reduceDIte, DY.Trace.at_eq_2]

private theorem at?_eq_of_lt_length_kg {E : Type} [ExecTraceTypes.Has E]
    {t t' : ExecTrace} (hle : t ≤ t') {i : Nat} (hi : i < t.length) :
    (t'.at? i : Option E) = (t.at? i : Option E) := by
  have hi' : i < t'.length := Nat.lt_of_lt_of_le hi (DY.Trace.length_le _ _ hle)
  simp [DY.Trace.at?, hi, hi', (DY.Trace.at_le _ _ i hi hle).symm]

private def SetupIniN (a b : Participant) (tr : ExecTrace) : Prop :=
  (∀ i st, (tr.at? i : Option PQStEntryKg) = some ⟨⟨a, st⟩⟩ → st.kind = .identity → i = 4) ∧
  (∀ i pk vk hh, (tr.at? i : Option PQEvEntryKg) = some (EvE (.IdentityRegistered b pk vk hh)) → i = 6)

private theorem setupIniN_append {E : Type} [ExecTraceTypes.Has E] {a b : Participant}
    {tr : ExecTrace} {e : E} (h : SetupIniN a b tr)
    (hst : ∀ st, (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option PQStEntryKg) = some ⟨⟨a, st⟩⟩ → st.kind = .identity → tr.length = 4)
    (hev : ∀ pk vk hh, (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option PQEvEntryKg) = some (EvE (.IdentityRegistered b pk vk hh)) → tr.length = 6) :
    SetupIniN a b (tr.append e) := by
  have hlen : (tr.append e).length = tr.length + 1 := by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  refine ⟨fun i st hat hk => ?_, fun i pk vk hh hat => ?_⟩
  · by_cases hlt : i < tr.length
    · rw [at?_append_of_lt tr e hlt] at hat; exact h.1 i st hat hk
    · have := lt_length_of_at?_some hat
      have hieq : i = tr.length := by omega
      subst hieq; rw [at?_append_self_kg] at hat; exact hst st hat hk
  · by_cases hlt : i < tr.length
    · rw [at?_append_of_lt tr e hlt] at hat; exact h.2 i pk vk hh hat
    · have := lt_length_of_at?_some hat
      have hieq : i = tr.length := by omega
      subst hieq; rw [at?_append_self_kg] at hat; exact hev pk vk hh hat

private theorem setupIniN_append_none {E : Type} [ExecTraceTypes.Has E] {a b : Participant}
    {tr : ExecTrace} {e : E} (h : SetupIniN a b tr)
    (hp1 : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option PQStEntryKg) = none)
    (hp2 : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option PQEvEntryKg) = none) :
    SetupIniN a b (tr.append e) :=
  setupIniN_append h (fun _ hst _ => by rw [hp1] at hst; cases hst) (fun _ _ _ hev => by rw [hp2] at hev; cases hev)

private theorem setupIniN_append_pqSt {a b : Participant} {tr : ExecTrace} {e : PQStEntryKg}
    (h : SetupIniN a b tr) (hst : ∀ st, e = ⟨⟨a, st⟩⟩ → st.kind = .identity → tr.length = 4) :
    SetupIniN a b (tr.append e) :=
  setupIniN_append h (fun st h1 hk => by rw [proj_inj_eq] at h1; exact hst st (Option.some.inj h1) hk)
    (fun _ _ _ hev => by rw [show (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option PQEvEntryKg) = none from rfl] at hev; cases hev)

private theorem setupIniN_append_pqEv {a b : Participant} {tr : ExecTrace} {e : PQEvEntryKg}
    (h : SetupIniN a b tr) (hev : ∀ pk vk hh, e = EvE (.IdentityRegistered b pk vk hh) → tr.length = 6) :
    SetupIniN a b (tr.append e) :=
  setupIniN_append h (fun _ hst _ => by rw [show (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option PQStEntryKg) = none from rfl] at hst; cases hst)
    (fun pk vk hh h1 => by rw [proj_inj_eq] at h1; exact hev pk vk hh (Option.some.inj h1))

private theorem x25519LowOrder_dhPk_kg (sk : DY.Bytes) : x25519LowOrder (DY.DiffieHellman.dhPk sk) = false := by
  have hv1 : (DY.DiffieHellman.dhPk sk).view? DY.X25519.Variant.SubF = none :=
    DY.BytesView.view?_pack_eq_none DY.X25519.Variant.SubF ({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes)
  have hv2 : (DY.DiffieHellman.dhPk sk).view? DY.Literal.Literal.SubF = none :=
    DY.BytesView.view?_pack_eq_none DY.Literal.Literal.SubF ({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes)
  unfold x25519LowOrder DY.X25519.normalizeX25519Key; rw [hv1]
  dsimp only [DY.Literal.bytesToLiteral, DY.Literal.CanMkLiteral.bytesToLiteral]; rw [hv2]

private theorem preserves_setupIniN_genRand (a b : Participant) (n : Nat) :
    Preserves (SetupIniN a b) (DY.Random.genRand n) := fun _ h => by
  simp only [DY.Random.genRand_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure]; exact setupIniN_append_none h rfl rfl

private theorem preserves_setupIniN_sendMessage (a b : Participant) (m : DY.Bytes) :
    Preserves (SetupIniN a b) (DY.Network.sendMessage m) := fun _ h => by
  simp only [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]; exact setupIniN_append_none h rfl rfl

private theorem preserves_setupIniN_storeTR (a b p : Participant) (st : TRState) :
    Preserves (SetupIniN a b) (DY.PersistentLocalState.storeLocalState p st) := fun _ h => by
  simp only [storeLocalState_eq_1, storeGlobalState_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]
  exact setupIniN_append_none h rfl rfl

private theorem preserves_setupIniN_storePQ (a b p : Participant) (st : PQXDHState) (hnot : st.kind ≠ .identity) :
    Preserves (SetupIniN a b) (DY.PersistentLocalState.storeLocalState p st) := fun _ h => by
  simp only [storeLocalState_eq_1, storeGlobalState_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]
  exact setupIniN_append_pqSt h (fun _ hst hk => by injection hst with h1; injection h1 with _ hst'; subst hst'; exact absurd hk hnot)

private theorem preserves_setupIniN_logTR (a b : Participant) (ev : TREvent) :
    Preserves (SetupIniN a b) (logEvent ev) := fun _ h => by
  simp only [logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure]; exact setupIniN_append_none h rfl rfl

private theorem preserves_setupIniN_logC (a b : Participant) (ev : ComposedEvent) :
    Preserves (SetupIniN a b) (logEvent ev) := fun _ h => by
  simp only [logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure]; exact setupIniN_append_none h rfl rfl

private theorem preserves_setupIniN_logPQ (a b : Participant) (ev : PQXDHEvent)
    (hnot : ∀ pk vk hh, ev ≠ .IdentityRegistered b pk vk hh) :
    Preserves (SetupIniN a b) (logEvent ev) := fun _ h => by
  simp only [logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure]
  exact setupIniN_append_pqEv h (fun pk vk hh hev => by injection hev with h1; exact absurd h1 (hnot pk vk hh))

private theorem preserves_setupIniN_getKey (a b p : Participant) (i : Nat) (k : DY.Libsignal.PQXDH.KeyKind) :
    Preserves (SetupIniN a b) (DY.Libsignal.PQXDH.getKey p i k) :=
  Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.getLocalState_pq p i) fun _ =>
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (guardP _) fun _ =>
      Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _

private theorem preserves_setupIniN_lookupIdentity (a b p : Participant) (i : Nat) :
    Preserves (SetupIniN a b) (DY.Libsignal.PQXDH.lookupIdentity p i) := by
  unfold DY.Libsignal.PQXDH.lookupIdentity
  refine Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.getEntry i) fun e => ?_
  cases e.ev with
  | IdentityRegistered _ _ _ _ => exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (guardP _) fun _ => Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _
  | _ => exact failure

private theorem preserves_setupIniN_logSkippedKeys (a b : Participant)
    (s : DY.Libsignal.TripleRatchet.SessionInfo) (pk : DY.Bytes) (rIdx src : Nat) :
    ∀ (k : Nat) (ck : DY.Bytes) (n : UInt32),
      Preserves (SetupIniN a b) (DY.Libsignal.TripleRatchet.logSkippedKeys s pk rIdx src ck n k)
  | 0, _, _ => Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _
  | k + 1, _, _ => Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_setupIniN_logTR a b _) fun _ =>
      preserves_setupIniN_logSkippedKeys a b s pk rIdx src k _ _

private theorem preserves_setupIniN_logMessageKeyAndStore (a b p : Participant)
    (s : DY.Libsignal.TripleRatchet.SessionInfo) (role : DY.Libsignal.TripleRatchet.KeyDir)
    (seed pqSalt : DY.Bytes) (n : UInt32) (rIdx childIdx : Nat) (st : TRState) :
    Preserves (SetupIniN a b)
      (DY.Libsignal.TripleRatchet.logMessageKeyAndStore p s role seed pqSalt n rIdx childIdx st) :=
  Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_setupIniN_logTR a b _) fun _ => preserves_setupIniN_storeTR a b p st

private theorem preserves_setupIniN_ensureReceiverChain (a b : Participant) (st : TRState) (pk : DY.Bytes) :
    Preserves (SetupIniN a b) (DY.Libsignal.TripleRatchet.ensureReceiverChain st pk) := by
  unfold DY.Libsignal.TripleRatchet.ensureReceiverChain
  cases DY.Libsignal.TripleRatchet.findRecvChain st.recv pk with
  | some _ => exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _
  | none =>
    refine Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind ?_ fun _ => Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _
    unfold DY.Libsignal.TripleRatchet.dhRatchetStep
    cases DY.Libsignal.TripleRatchet.recvHalfStep st.toDRState pk with
    | none => exact failure
    | some _ => exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_setupIniN_genRand a b 32) fun _ => Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _

local macro "setupIni_tac" : tactic => `(tactic| repeat (first
  | with_reducible apply Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
  | with_reducible apply preserves_setupIniN_genRand
  | with_reducible apply preserves_setupIniN_sendMessage
  | with_reducible apply preserves_setupIniN_storeTR
  | (apply preserves_setupIniN_storePQ; intro h; cases h)
  | with_reducible apply preserves_setupIniN_ensureReceiverChain
  | with_reducible apply preserves_setupIniN_logSkippedKeys
  | with_reducible apply preserves_setupIniN_logMessageKeyAndStore
  | (apply preserves_setupIniN_logPQ; intro _ _ _ h; cases h)
  | with_reducible apply preserves_setupIniN_logC
  | with_reducible apply preserves_setupIniN_logTR
  | with_reducible apply preserves_setupIniN_getKey
  | with_reducible apply preserves_setupIniN_lookupIdentity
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

private theorem preserves_setupIniN_genSignedPrekey (a b p : Participant) (i : Nat) :
    Preserves (SetupIniN a b) (DY.Libsignal.PQXDH.genSignedPrekey p i) := by
  unfold DY.Libsignal.PQXDH.genSignedPrekey; setupIni_tac

private theorem preserves_setupIniN_genPQPrekey (a b p : Participant) (i : Nat) :
    Preserves (SetupIniN a b) (DY.Libsignal.PQXDH.genPQPrekey p i) := by
  unfold DY.Libsignal.PQXDH.genPQPrekey; setupIni_tac

private theorem preserves_setupIniN_genPrekeyPairs (a b p : Participant) (i : Nat) :
    ∀ n : Nat, Preserves (SetupIniN a b) (genPrekeyPairs p i n)
  | 0 => Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _
  | n + 1 =>
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_setupIniN_genPrekeyPairs a b p i n) fun _ =>
      Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (by unfold DY.Libsignal.PQXDH.genOneTimePrekey; setupIni_tac) fun _ =>
        Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_setupIniN_genPQPrekey a b p i) fun _ =>
          Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _

private theorem setupIniN_setupTraceN (ks : KeygenSetup) (hwf : KeygenSetupWF ks) :
    SetupIniN ks.alice ks.bob (setupTraceN ks) := by
  have hne : ks.alice ≠ ks.bob := hwf.1
  have htr2 : SetupIniN ks.alice ks.bob (Symbolic.Swarm.CREF.TR.setupTr2 ks.alice ks.bob) := by
    have hnil : SetupIniN ks.alice ks.bob Trace.nil :=
      ⟨fun _ _ h _ => by simp [Trace.at?, DY.Trace.length_eq_1] at h,
       fun _ _ _ _ h => by simp [Trace.at?, DY.Trace.length_eq_1] at h⟩
    have htr1 : SetupIniN ks.alice ks.bob (Symbolic.Swarm.CREF.TR.setupTr1 ks.alice) :=
      setupIniN_append_pqSt (setupIniN_append_none (setupIniN_append_none
        (setupIniN_append_pqEv (setupIniN_append_none hnil rfl rfl) fun _ _ _ h => by injection h with h1; injection h1 with h2; exact absurd h2 hne)
        rfl rfl) rfl rfl) fun _ _ _ => by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2, DY.Trace.length_eq_1]
    exact setupIniN_append_pqSt (setupIniN_append_none (setupIniN_append_none
      (setupIniN_append_pqEv (setupIniN_append_none htr1 rfl rfl) fun _ _ _ _ => by simp [Symbolic.Swarm.CREF.TR.setupTr1, DY.Trace.append_eq_1, DY.Trace.length_eq_2, DY.Trace.length_eq_1])
      rfl rfl) rfl rfl) fun _ h _ => by injection h with h1; injection h1 with h2; exact absurd h2 hne.symm
  have hbind : ∀ {α β : Type} (x : Traceful α) (f : α → Traceful β) {t0 t1 : ExecTrace} {v : α},
      Runs x t0 v t1 → ((x >>= f).run t0).2.val = ((f v).run t1).2.val := by
    intro α β x f t0 t1 v hr; rw [DY.Traceful.run_bind]; rcases hrun : x.run t0 with ⟨o, ⟨t', _⟩⟩
    have h1 := hr.1; have h2 := hr.2; rw [hrun] at h1 h2; dsimp only at h1 h2; subst h1; subst h2; rfl
  have hsetup : setupTraceN ks = ((do
      let _ ← DY.Libsignal.PQXDH.genSignedPrekey ks.bob 9; let _ ← DY.Libsignal.PQXDH.genPQPrekey ks.bob 9
      genPrekeyPairs ks.bob 9 ks.nB
      let _ ← DY.Libsignal.PQXDH.genSignedPrekey ks.alice 4; let _ ← DY.Libsignal.PQXDH.genPQPrekey ks.alice 4
      genPrekeyPairs ks.alice 4 ks.nA).run (Symbolic.Swarm.CREF.TR.setupTr2 ks.alice ks.bob)).2.val := by
    unfold setupTraceN DY.Libsignal.Composed.Refinement.Keygen.setupActN
    rw [hbind _ _ (Symbolic.Swarm.CREF.TR.runs_registerIdentity_a ks.alice), hbind _ _ (Symbolic.Swarm.CREF.TR.runs_registerIdentity_b hne)]
  rw [hsetup]
  exact (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_setupIniN_genSignedPrekey ks.alice ks.bob ks.bob 9) fun _ =>
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_setupIniN_genPQPrekey ks.alice ks.bob ks.bob 9) fun _ =>
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_setupIniN_genPrekeyPairs ks.alice ks.bob ks.bob 9 ks.nB) fun _ =>
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_setupIniN_genSignedPrekey ks.alice ks.bob ks.alice 4) fun _ =>
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_setupIniN_genPQPrekey ks.alice ks.bob ks.alice 4) fun _ =>
    preserves_setupIniN_genPrekeyPairs ks.alice ks.bob ks.alice 4 ks.nA) _ htr2

private theorem setupIniN_step_nonSetup {a b : Participant} {tr : ExecTrace} (s : Step)
    (hns : s.cls = .invisible ∨ s.cls = .party ∨ (s.cls = .env ∧ ∀ p idx, s ≠ .registerCorruptIdentity p idx))
    (hs : SetupIniN a b tr) : SetupIniN a b (s.next tr) := by
  have hgo : ∀ (r : DY.ReachabilityConfig) (x : r.Input), Preserves (SetupIniN a b) (r.step x).2 →
      SetupIniN a b ((r.step x).2.run tr).2.val := fun _ _ hp => hp tr hs
  cases s with
  | network msg => unfold Step.next Step.toInput; rw [stepIn_next DY.Network.reachability msg tr]; exact preserves_setupIniN_sendMessage a b msg tr hs
  | aliceStart a' b' idS regB bh => unfold Step.next Step.toInput; rw [stepIn_next DY.Libsignal.Composed.aliceStart.reachability (a', b', idS, regB, bh) tr]; apply hgo; dsimp only [DY.Libsignal.Composed.aliceStart.reachability, make]; sym_zeta_simp [DY.Libsignal.Composed.aliceStart_eq_inline]; unfold aliceHandshake; setupIni_tac
  | bobStart b' a' kh regA mh pq sp => unfold Step.next Step.toInput; rw [stepIn_next DY.Libsignal.Composed.bobStart.reachability (b', a', kh, regA, mh, pq, sp) tr]; apply hgo; dsimp only [DY.Libsignal.Composed.bobStart.reachability, make]; sym_zeta_simp [DY.Libsignal.Composed.bobStart_eq_inline]; unfold DY.Libsignal.PQXDH.bobHandshake; setupIni_tac
  | messageEncrypt me si cl pq => unfold Step.next Step.toInput; rw [stepIn_next DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, si, cl, pq) tr]; apply hgo; dsimp only [DY.Libsignal.TripleRatchet.messageEncrypt.reachability, make]; unfold DY.Libsignal.TripleRatchet.messageEncrypt; setupIni_tac
  | messageEncryptAbort me si => unfold Step.next Step.toInput; rw [stepIn_next DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability (me, si) tr]; apply hgo; dsimp only [DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability, make]; unfold DY.Libsignal.TripleRatchet.messageEncryptAbort; setupIni_tac
  | messageDecrypt me si mi pq sp => unfold Step.next Step.toInput; rw [stepIn_next DY.Libsignal.TripleRatchet.messageDecrypt.reachability (me, si, mi, pq, sp) tr]; apply hgo; dsimp only [DY.Libsignal.TripleRatchet.messageDecrypt.reachability, make]; sym_zeta_simp [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline]; setupIni_tac
  | messageDecryptSkipped me si mi sk pq sp => unfold Step.next Step.toInput; rw [stepIn_next DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability (me, si, mi, sk, pq, sp) tr]; apply hgo; dsimp only [DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability, make]; unfold DY.Libsignal.TripleRatchet.messageDecryptSkipped; setupIni_tac
  | exposeKey me si k => unfold Step.next Step.toInput; rw [stepIn_next DY.Libsignal.TripleRatchet.exposeKey.reachability (me, si, k) tr]; apply hgo; dsimp only [DY.Libsignal.TripleRatchet.exposeKey.reachability, make]; unfold DY.Libsignal.TripleRatchet.exposeKey; setupIni_tac
  | exposeSpqr me si => unfold Step.next Step.toInput; rw [stepIn_next DY.Libsignal.TripleRatchet.exposeSpqr.reachability (me, si) tr]; apply hgo; dsimp only [DY.Libsignal.TripleRatchet.exposeSpqr.reachability, make]; unfold DY.Libsignal.TripleRatchet.exposeSpqr; setupIni_tac
  | exposeSkipped sk => unfold Step.next Step.toInput; rw [stepIn_next DY.Libsignal.TripleRatchet.exposeSkipped.reachability sk tr]; apply hgo; dsimp only [DY.Libsignal.TripleRatchet.exposeSkipped.reachability, make]; unfold DY.Libsignal.TripleRatchet.exposeSkipped; setupIni_tac
  | compromiseIK p si => unfold Step.next Step.toInput; rw [stepIn_next DY.Libsignal.PQXDH.compromiseIK.reachability (p, si) tr]; apply hgo; dsimp only [DY.Libsignal.PQXDH.compromiseIK.reachability, make]; unfold DY.Libsignal.PQXDH.compromiseIK; setupIni_tac
  | compromiseSPK b' si => unfold Step.next Step.toInput; rw [stepIn_next DY.Libsignal.PQXDH.compromiseSPK.reachability (b', si) tr]; apply hgo; dsimp only [DY.Libsignal.PQXDH.compromiseSPK.reachability, make]; unfold DY.Libsignal.PQXDH.compromiseSPK; setupIni_tac
  | compromisePQSPK b' si => unfold Step.next Step.toInput; rw [stepIn_next DY.Libsignal.PQXDH.compromisePQSPK.reachability (b', si) tr]; apply hgo; dsimp only [DY.Libsignal.PQXDH.compromisePQSPK.reachability, make]; unfold DY.Libsignal.PQXDH.compromisePQSPK; setupIni_tac
  | compromiseOPK b' si => unfold Step.next Step.toInput; rw [stepIn_next DY.Libsignal.PQXDH.compromiseOPK.reachability (b', si) tr]; apply hgo; dsimp only [DY.Libsignal.PQXDH.compromiseOPK.reachability, make]; unfold DY.Libsignal.PQXDH.compromiseOPK; setupIni_tac
  | breakDH => unfold Step.next Step.toInput; rw [stepIn_next DY.Libsignal.PQXDH.breakDH.reachability () tr]; exact preserves_setupIniN_logPQ a b .BrokenDH (fun _ _ _ h => nomatch h) tr hs
  | breakKEM => unfold Step.next Step.toInput; rw [stepIn_next DY.Libsignal.PQXDH.breakKEM.reachability () tr]; exact preserves_setupIniN_logPQ a b .BrokenKEM (fun _ _ _ h => nomatch h) tr hs
  | invertDH pkIdx => unfold Step.next Step.toInput; rw [stepIn_next DY.Libsignal.PQXDH.invertDH.reachability pkIdx tr]; apply hgo; dsimp only [DY.Libsignal.PQXDH.invertDH.reachability, make]; unfold DY.Libsignal.PQXDH.invertDH; setupIni_tac
  | invertKEM pkIdx => unfold Step.next Step.toInput; rw [stepIn_next DY.Libsignal.PQXDH.invertKEM.reachability pkIdx tr]; apply hgo; dsimp only [DY.Libsignal.PQXDH.invertKEM.reachability, make]; unfold DY.Libsignal.PQXDH.invertKEM; setupIni_tac
  | registerCorruptIdentity p idx => rcases hns with h | h | ⟨_, hne⟩; { cases h }; { cases h }; exact absurd rfl (hne p idx)
  | registerIdentity _ | genSignedPrekey _ _ | genPQPrekey _ _ | genOneTimePrekey _ => rcases hns with h | h | ⟨h, _⟩ <;> cases h

private abbrev runSteps_append_kg := @Symbolic.Proofs.Keygen.SlotEnv.runSteps_append
private abbrev runSteps_le_kg := @Symbolic.Proofs.Keygen.SlotEnv.runSteps_le

private theorem setupIniN_runSteps_invisible {a b : Participant} :
    ∀ (pre : List Step) {tr : ExecTrace}, (∀ x ∈ pre, x.cls = .invisible) → SetupIniN a b tr → SetupIniN a b (runSteps pre tr)
  | [], _, _, h => h
  | x :: pre, _, hinv, h => setupIniN_runSteps_invisible pre (fun y hy => hinv y (List.mem_cons_of_mem _ hy))
      (setupIniN_step_nonSetup x (Or.inl (hinv x (List.mem_cons_self ..))) h)

private theorem at?_append_eq_of_proj_kg {E F : Type} [ExecTraceTypes.Has E] [ExecTraceTypes.Has F]
    (tr : ExecTrace) (x : E) {k : Nat} (hk : k = tr.length)
    (hproj : (TraceEntryHas.proj (TraceEntryHas.inj x : ExecTrace.Entry) : Option F) = none) :
    (tr.append x |>.at? k : Option F) = none := by
  subst hk; rw [at?_append_self_kg]; exact hproj

private theorem isCurrentSnapshot_of_le_kg {tr tr' : ExecTrace} (hle : tr ≤ tr') {stateIdx : Nat}
    (hlt : stateIdx < tr.length) (hcur : isCurrentSnapshot tr' stateIdx = true) :
    isCurrentSnapshot tr stateIdx = true := by
  have hat_eq : ∀ j, j < tr.length → getStoredLocalStateAt? TRState tr' j =
      getStoredLocalStateAt? TRState tr j := fun j hj => by
    unfold getStoredLocalStateAt?; rw [at?_eq_of_lt_length_kg (E := TrStE) hle hj]
  unfold isCurrentSnapshot at hcur ⊢; rw [hat_eq stateIdx hlt] at hcur
  cases hst : getStoredLocalStateAt? TRState tr stateIdx with
  | none => rw [hst] at hcur; cases hcur
  | some st =>
    rw [hst] at hcur; rw [List.all_eq_true] at hcur ⊢; intro j hj; rw [List.mem_range'_1] at hj
    have h := hcur j (by rw [List.mem_range'_1]; have := DY.Trace.length_le _ _ hle; omega)
    rwa [hat_eq j (by omega)] at h

private theorem setupIniN_of_matchesEventsAtKeygen {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} :
    ∀ {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes} {tr : ExecTrace} {ss : List Step}
      {evs : List CliEventKg} {vis : List VisEntry},
      SetupIniN ks.alice ks.bob tr →
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis →
      SetupIniN ks.alice ks.bob (runSteps ss tr)
  | _, _, _, _, _, _, h, .nil hinv => setupIniN_runSteps_invisible _ hinv h
  | _, _, _, _, _, _, h, .run1 hpre hrm hrest => by
    rw [runSteps_append_kg, runSteps]
    exact setupIniN_of_matchesEventsAtKeygen (setupIniN_step_nonSetup _ (Or.inr (Or.inl hrm.1)) (setupIniN_runSteps_invisible _ hpre h)) hrest
  | _, _, _, _, _, _, h, .run0 hpre _ hrest => by
    rw [runSteps_append_kg]; exact setupIniN_of_matchesEventsAtKeygen (setupIniN_runSteps_invisible _ hpre h) hrest
  | _, _, _, _, _, _, h, .env (ev := ev) hpre hem hrest => by
    rw [runSteps_append_kg, runSteps]
    have hns : ∀ s' tr' v', EnvMatchesKeygen interp kemKeyGen ks S g tr' s' ev v' →
        s'.cls = .env ∧ ∀ p idx, s' ≠ .registerCorruptIdentity p idx := fun s' _ _ hm => by
      cases ev with
      | leak _ _ => exact ⟨hm.1, fun _ _ h' => by rw [h'] at hm; exact hm.2.1⟩
      | breakDH | breakKEM => exact ⟨by rw [hm.1]; rfl, fun _ _ h' => by rw [hm.1] at h'; cases h'⟩
      | invertDH _ _ | invertKEM _ _ => obtain ⟨_, rfl, _⟩ := hm; exact ⟨rfl, fun _ _ h' => by cases h'⟩
      | registerCorrupt _ _ => cases hm
    exact setupIniN_of_matchesEventsAtKeygen (setupIniN_step_nonSetup _ (Or.inr (Or.inr (hns _ _ _ hem))) (setupIniN_runSteps_invisible _ hpre h)) hrest
  | _, _, _, _, _, _, h, .clear hrest => setupIniN_of_matchesEventsAtKeygen h hrest

/-! ### `Step.aliceStart` trace evaluation, `ok`, and `stepView` -/

private theorem step_aliceStart_next_eq_move (a b : Participant) (idS regB : Nat)
    (bh : BundleHandles) (tr : ExecTrace) :
    (Step.aliceStart a b idS regB bh).next tr =
      (DY.Libsignal.Composed.Refinement.Move.aliceStart a b idS regB bh 35).next tr := by
  unfold Step.next Step.toInput DY.Libsignal.Composed.Refinement.Move.next DY.Libsignal.Composed.Refinement.Move.act
  dsimp only
  rw [stepIn_next DY.Libsignal.Composed.aliceStart.reachability (a, b, idS, regB, bh) tr, DY.Traceful.run_bind]
  dsimp only [DY.Libsignal.Composed.aliceStart.reachability, make]
  cases h : ((DY.Libsignal.Composed.aliceStart a b idS regB bh).run tr).1 <;>
    simp [DY.Traceful.run_pure]

private theorem step_aliceStart_ok_inv {tr : ExecTrace} {a b : Participant} {idS regB : Nat} {bh : BundleHandles}
    (hok : (Step.aliceStart a b idS regB bh).ok tr = true) :
    ∃ (ikA ikB vkB spk spkSig pqpk pqpkSig : DY.Bytes) (opk : Option DY.Bytes) (honest : Bool),
      Symbolic.Swarm.COMPOSED.CompTrace.PQXDHStoredAt tr a { kind := .identity, sk := ikA } idS ∧
      tr.EventLoggedAt (PQXDHEvent.IdentityRegistered b ikB vkB honest) regB ∧
      NetMsgAt spk bh.spk tr ∧
      NetMsgAt spkSig bh.spkSig tr ∧
      NetMsgAt pqpk bh.pqpk tr ∧
      NetMsgAt pqpkSig bh.pqpkSig tr ∧
      ((bh.opk = none ∧ opk = none) ∨ (∃ idx u, bh.opk = some idx ∧ opk = some u ∧ NetMsgAt u idx tr)) ∧
      (Step.aliceStart a b idS regB bh).next tr = aliceStartTrOfOut tr a b (aliceOut tr ikA ikB spk pqpk opk) := by
  have hok' : ((DY.Libsignal.Composed.aliceStart a b idS regB bh).run tr).1.isSome = true := by
    unfold Step.ok Step.toInput at hok; dsimp only at hok
    rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_ok DY.Libsignal.Composed.aliceStart.reachability
      (a, b, idS, regB, bh) tr] at hok
    exact hok
  have hlen_ge : tr.length + 4 ≤ ((Step.aliceStart a b idS regB bh).next tr).length := by
    rw [step_aliceStart_next_eq_move, Symbolic.Swarm.CREF.b5_aliceStart_next]
    sym_zeta_simp [DY.Libsignal.Composed.aliceStart_eq_inline] at hok' ⊢
    rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_fst] at hok'
    rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd]
    rcases h1 : ((aliceHandshake a b idS regB bh).run tr).1 with _ | o
    · simp [h1] at hok'
    · have hle : tr.length ≤ ((aliceHandshake a b idS regB bh).run tr).2.val.length :=
        DY.Trace.length_le _ _ ((aliceHandshake a b idS regB bh).run tr).2.property
      dsimp only
      simp only [DY.Libsignal.TripleRatchet.traceLength, DY.Random.genRand_eq_1,
        DY.Network.sendMessage_eq_1, logEvent_eq_1,
        storeLocalState_eq_1, storeGlobalState_eq_1,
        DY.appendEntry_eq_1, DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure,
        DY.Trace.append_eq_1, DY.Trace.length_eq_2, Nat.add_assoc]
      omega
  have hcases := Symbolic.Swarm.CREF.aliceStart_next_cases a b idS regB bh 35 tr
  rw [← step_aliceStart_next_eq_move] at hcases
  rcases hcases with h_id | h_rnd |
    ⟨ikA, ikB, vkB, spk, spkSig, pqpk, pqpkSig, opk, honest, hstA, hregB, hspk, hspkSig, hpq, hpqSig, hopk, hnext⟩
  · rw [h_id] at hlen_ge; omega
  · rw [h_rnd] at hlen_ge
    simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2] at hlen_ge
    omega
  · exact ⟨ikA, ikB, vkB, spk, spkSig, pqpk, pqpkSig, opk, honest,
      hstA, hregB, hspk, hspkSig, hpq, hpqSig, hopk, hnext⟩

private theorem step_aliceStart_ok_and_next_of_runs {tr : ExecTrace} {a b : Participant}
    {idH regB : Nat} {bh : BundleHandles}
    {ikA ikBPk vkB spkPk spkSig pqPk pqSig : DY.Bytes} {opk : Option DY.Bytes} {honest : Bool}
    (hid : tr.at? idH = some (Symbolic.Swarm.CREF.ini_StE a { kind := .identity, sk := ikA }))
    (hreg : tr.at? regB = some (Symbolic.Swarm.CREF.ini_EvE (.IdentityRegistered b ikBPk vkB honest)))
    (hspk : tr.at? bh.spk = some (ini_NetE spkPk)) (hspkSig : tr.at? bh.spkSig = some (ini_NetE spkSig))
    (hpq : tr.at? bh.pqpk = some (ini_NetE pqPk)) (hpqSig : tr.at? bh.pqpkSig = some (ini_NetE pqSig))
    (hv1 : DY.Signature.verify vkB (encodeEC spkPk) spkSig = true)
    (hv2 : DY.Signature.verify vkB (encodeKEM pqPk) pqSig = true) (hopk : NetOpt tr bh.opk opk)
    (hlow : x25519LowOrder spkPk = false) (hlowO : (opk.all fun o => !x25519LowOrder o) = true) :
    let o := aliceOut tr ikA ikBPk spkPk pqPk opk
    (Step.aliceStart a b idH regB bh).ok tr = true ∧
    (Step.aliceStart a b idH regB bh).next tr = aliceStartTrOfOut tr a b o := by
  intro o
  have hruns := Symbolic.Swarm.CREF.Runs.aliceStart hid hreg hspk hspkSig hpq hpqSig hv1 hv2 hopk hlow hlowO
  have hok : (Step.aliceStart a b idH regB bh).ok tr = true := by
    unfold Step.ok Step.toInput; dsimp only
    rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_ok DY.Libsignal.Composed.aliceStart.reachability
      (a, b, idH, regB, bh) tr]
    dsimp only [DY.Libsignal.Composed.aliceStart.reachability, make]
    rw [hruns.1]; rfl
  refine ⟨hok, ?_⟩
  obtain ⟨ikA', ikB', vkB', spk', spkSig', pqpk', pqpkSig', opk', honest',
    hstA', hregB', hspk', _, hpq', _, hopk', hnext⟩ := step_aliceStart_ok_inv hok
  have hikA : ikA' = ikA := by
    unfold Symbolic.Swarm.COMPOSED.CompTrace.PQXDHStoredAt at hstA'
    rw [hid] at hstA'
    cases hstA'; rfl
  have hikB : ikB' = ikBPk := by
    simp only [DY.Trace.EventLoggedAt_eq_1] at hregB'
    rw [hreg] at hregB'
    cases hregB'; rfl
  have hspk_eq : spk' = spkPk := by
    unfold NetMsgAt at hspk'
    rw [hspk] at hspk'
    cases hspk'; rfl
  have hpq_eq : pqpk' = pqPk := by
    unfold NetMsgAt at hpq'
    rw [hpq] at hpq'
    cases hpq'; rfl
  have hopk_eq : opk' = opk := by
    rcases hopk' with ⟨hbn, hon⟩ | ⟨idx, u, hbs, hos, hnet⟩
    · cases opk with
      | none => exact hon
      | some _ => rw [hbn] at hopk; cases hopk
    · cases opk with
      | none => rw [hbs] at hopk; cases hopk
      | some w =>
        rw [hbs] at hopk
        unfold NetMsgAt at hnet
        dsimp only [NetOpt] at hopk
        rw [hopk] at hnet
        cases hnet; exact hos
  subst hikA; subst hikB; subst hspk_eq; subst hpq_eq; subst hopk_eq
  exact hnext

private theorem stepView_aliceStart_of_next {tr : ExecTrace} {a b : Participant}
    {idS regB : Nat} {bh : BundleHandles} {o : AliceHandshakeOut} {wrapped : Bool}
    (hok : (Step.aliceStart a b idS regB bh).ok tr = true) (hnext : (Step.aliceStart a b idS regB bh).next tr =
      aliceStartTrOfOut tr a b o) :
    stepView (Step.aliceStart a b idS regB bh) tr wrapped =
      ⟨.recv, received tr ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList), .bundle, none⟩ ::
        (rngEntry (randTerm tr.length 32) :: kyberCoinEntries (randTerm (tr.length + 1) 32) ++
          [{ rngEntry (randTerm (tr.length + 2) 32) with anchor := some (tr.length + 5) }]) := by
  unfold stepView
  rw [hok, hnext]
  simp only [↓reduceIte, Symbolic.Swarm.CREF.exposures_aliceStartTrOfOut, List.append_nil]
  unfold aliceVis
  rw [Symbolic.Swarm.CREF.newRandoms_aliceStartTrOfOut, Symbolic.Swarm.CREF.eventIdx_isAliceDone_aliceStartTrOfOut]
  rfl

/-! ### Deterministic `DrawsMatchKeygen` + `GhostWFKeygen` coin pinning for `aliceStart` -/

private theorem aliceStart_draws_pin {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ts : Nat} {tVec : List.Vector (BitVec 8) initiateTapeLen} (hdraws : DrawsMatchKeygen interp kemKeyGen ks S g
      (rngEntry (randTerm ts 32) :: kyberCoinEntries (randTerm (ts + 1) 32) ++
        [{ rngEntry (randTerm (ts + 2) 32) with anchor := some (ts + 5) }])
      tVec.toList)
    (hlen0 : (g.σ ts 32).length = 32) (hlen2 : (g.σ (ts + 2) 32).length = 32) :
    gamma interp S g (randTerm ts 32) = tVec.toList.take 32 ∧
    gamma interp S g (randTerm (ts + 1) 32) = (initiateKemCoins tVec).toList ∧
    gamma interp S g (randTerm (ts + 2) 32) = (tVec.toList.drop 160).take 32 := by
  obtain ⟨pieces, _, hpref, hF⟩ := hdraws
  have hlen_drs : (rngEntry (randTerm ts 32) :: kyberCoinEntries (randTerm (ts + 1) 32) ++
      [{ rngEntry (randTerm (ts + 2) 32) with anchor := some (ts + 5) }]).length = 34 := by
    simp [kyberCoinEntries]
  have hlen_p : pieces.length = 34 := hF.length_eq.trans hlen_drs
  have hget : ∀ i (hi : i < 34), BytesMatchEntryKeygen interp kemKeyGen ks S g .rng pieces[i]
        (rngEntry (randTerm ts 32) :: kyberCoinEntries (randTerm (ts + 1) 32) ++
          [{ rngEntry (randTerm (ts + 2) 32) with anchor := some (ts + 5) }])[i] := by
    intro i hi
    exact (List.forall₂_iff_get.mp hF).2 i (by omega) (by omega)
  have hp0 : pieces[0] = gamma interp S g (randTerm ts 32) := by
    have h0 := (hget 0 (by omega)).2
    simp only [List.cons_append, List.getElem_cons_zero, rngEntry, List.map_cons, List.map_nil,
      List.cons.injEq, and_true] at h0
    exact h0.symm
  have hp0_len : pieces[0].length = 32 := by
    rw [hp0, gamma_randTerm_pos _ _ _ ts 32 (by decide), hlen0]
  have hp_mid : ∀ j (hj : j < 32), pieces[j + 1].length = 4 ∧ (gamma interp S g (randTerm (ts + 1) 32)).length = 32 ∧
      pieces[j + 1].head? = (gamma interp S g (randTerm (ts + 1) 32))[j]? := by
    intro j hj
    have hmj := (hget (j + 1) (by omega)).2
    simp only [List.cons_append, List.getElem_cons_succ] at hmj
    rw [List.getElem_append_left (by simp [kyberCoinEntries]; omega)] at hmj
    simp only [kyberCoinEntries, List.getElem_map, List.getElem_range] at hmj
    obtain ⟨hl4, t, ht, htlen, hhd⟩ := hmj
    have ht_eq : t = randTerm (ts + 1) 32 := (List.cons.inj ht).1.symm
    subst ht_eq
    exact ⟨hl4, htlen, hhd⟩
  have hp33 : pieces[33] = gamma interp S g (randTerm (ts + 2) 32) := by
    have h33 := (hget 33 (by omega)).2
    simp only [List.cons_append, List.getElem_cons_succ] at h33
    rw [List.getElem_append_right (by simp [kyberCoinEntries])] at h33
    simp only [kyberCoinEntries, List.length_map, List.length_range, Nat.sub_self,
      List.getElem_cons_zero, rngEntry, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h33
    exact h33.symm
  have hp33_len : pieces[33].length = 32 := by
    rw [hp33, gamma_randTerm_pos _ _ _ (ts + 2) 32 (by decide), hlen2]
  have hsplit : pieces = [pieces[0]] ++ (pieces.drop 1).take 32 ++ [pieces[33]] := by
    apply List.ext_getElem
    · simp [hlen_p]
    · intro i hi1 hi2
      rcases i with _ | j
      · simp
      · by_cases hj : j < 32
        · simp [List.getElem_append_left, hj, hlen_p]
        · have hj32 : j = 32 := by omega
          subst hj32
          simp [List.getElem_append_right, hlen_p]
  have hsum : ∀ (k : Nat) (hk : k ≤ 32), ((pieces.drop 1).take k).flatten.length = 4 * k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hlt : k < (pieces.drop 1).length := by simp [hlen_p]; omega
      rw [List.take_succ_eq_append_getElem hlt, List.flatten_append, List.flatten_singleton,
          List.length_append, ih (by omega), List.getElem_drop]
      have h4 : pieces[1 + k].length = 4 := by
        simpa [Nat.add_comm] using (hp_mid k (by omega)).1
      omega
  have hflat_len : pieces.flatten.length = 192 := by
    conv => lhs; rw [hsplit]
    simp only [List.flatten_append, List.flatten_singleton, List.length_append, hp0_len,
      hsum 32 (Nat.le_refl 32), hp33_len]
  have hflat_eq : pieces.flatten = tVec.toList := by
    obtain ⟨suf, hsuf⟩ := hpref
    have hsuf_nil : suf = [] := by
      have hl := congrArg List.length hsuf
      rw [List.length_append, hflat_len, tVec.toList_length] at hl
      exact List.eq_nil_of_length_eq_zero (by unfold initiateTapeLen at hl; omega)
    subst hsuf_nil; simpa using hsuf
  have hsplit_flat : tVec.toList = pieces[0] ++ ((pieces.drop 1).take 32).flatten ++ pieces[33] := by
    rw [← hflat_eq]
    conv => lhs; rw [hsplit]
    simp
  have hmid_len : ((pieces.drop 1).take 32).flatten.length = 128 := by
    have h := congrArg List.length hsplit_flat
    rw [tVec.toList_length, List.length_append, List.length_append, hp0_len, hp33_len] at h
    unfold initiateTapeLen at h; omega
  have h0_eq : pieces[0] = tVec.toList.take 32 := by
    rw [hsplit_flat, List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have h33_eq : pieces[33] = (tVec.toList.drop 160).take 32 := by
    rw [hsplit_flat, List.append_assoc, List.drop_append, hp0_len, List.drop_eq_nil_of_le (by omega), List.nil_append,
      show 160 - 32 = 128 from rfl, List.drop_append, hmid_len,
      List.drop_eq_nil_of_le (by omega), List.nil_append,
      Nat.sub_self, List.drop_zero, List.take_of_length_le (by omega)]
  have he_eq : gamma interp S g (randTerm (ts + 1) 32) = (initiateKemCoins tVec).toList := by
    have hlen_e := (hp_mid 0 (by decide)).2.1
    apply List.ext_getElem?
    intro j
    by_cases hj : j < 32
    · rw [← (hp_mid j hj).2.2, List.head?_eq_getElem?]
      have hmid_slice : ∀ k (hk : k < 32), ((pieces.drop 1).take 32).flatten[4 * k]? = pieces[k + 1][0]? := by
        intro k hk
        have hsp : (pieces.drop 1).take 32 =
            (pieces.drop 1).take k ++ [pieces[k + 1]] ++ ((pieces.drop 1).drop (k + 1)).take (31 - k) := by
          apply List.ext_getElem?
          intro idx
          have htk_len : ((pieces.drop 1).take k).length = k := by simp [hlen_p]; omega
          rw [List.append_assoc, List.singleton_append]
          by_cases h1 : idx < k
          · rw [List.getElem?_append_left (by omega)]
            simp only [List.getElem?_take, h1, ↓reduceIte, show idx < 32 by omega]
          · rw [List.getElem?_append_right (by omega), htk_len]
            by_cases h2 : idx = k
            · subst h2
              simp only [Nat.sub_self, List.getElem?_cons_zero, List.getElem?_take,
                show idx < 32 by omega, ↓reduceIte, List.getElem?_drop, Nat.add_comm 1 idx]
              rw [List.getElem?_eq_getElem (by omega)]
            · have hsub : idx - k = (idx - k - 1) + 1 := by omega
              rw [hsub, List.getElem?_cons_succ]
              by_cases h3 : idx < 32
              · simp only [List.getElem?_take, h3, show idx - k - 1 < 31 - k by omega, ↓reduceIte,
                  List.getElem?_drop]
                congr 1; omega
              · simp only [List.getElem?_take, h3, show ¬(idx - k - 1 < 31 - k) by omega, ↓reduceIte]
        rw [hsp, List.append_assoc, List.singleton_append, List.flatten_append, List.flatten_cons,
            List.getElem?_append_right (by rw [hsum k (by omega)]), hsum k (by omega),
            Nat.sub_self, List.getElem?_append_left (by have := (hp_mid k hk).1; omega)]
      have ht_idx : tVec.toList[32 + 4 * j]? = ((pieces.drop 1).take 32).flatten[4 * j]? := by
        rw [hsplit_flat, List.append_assoc, List.getElem?_append_right (by omega), hp0_len,
            Nat.add_sub_cancel_left, List.getElem?_append_left (by omega)]
      rw [← hmid_slice j hj, ← ht_idx]
      have hlt_t : 32 + 4 * j < tVec.toList.length := by rw [tVec.toList_length]; unfold initiateTapeLen; omega
      rw [List.getElem?_eq_getElem hlt_t]
      unfold initiateKemCoins
      simp only [List.Vector.toList_ofFn, List.getElem?_ofFn, hj, ↓reduceDIte, Option.some.injEq]
      exact (List.Vector.get_eq_get_toList tVec ⟨32 + 4 * j, by unfold initiateTapeLen; omega⟩).symm
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [List.Vector.toList_length]; omega)]
  exact ⟨hp0.symm.trans h0_eq, he_eq, hp33.symm.trans h33_eq⟩

/-! ### `StepInvAtKg` preservation across a single `Step.aliceStart` -/

private theorem trRecordStateInvKg_bob_of_aliceStart
    {interp : ExternInterpretation} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {tr : ExecTrace} {o : AliceHandshakeOut} {b_rec : HwBytes}
    (hNe : ks.alice ≠ ks.bob) (hB : RecordEntryInvKg interp S g tr ks.bob b_rec) :
    RecordEntryInvKg interp S g (aliceStartTrOfOut tr ks.alice ks.bob o) ks.bob b_rec := by
  have hfr := Symbolic.Swarm.CREF.CliPure.IniPure.b2Frame_aliceStartTrOfOut tr ks.alice ks.bob o
  obtain ⟨rec, st, stateIdx, hrb, hget, hcur, hsr, hsk, hks, hnd1, hnd2, hlt⟩ := hB
  refine ⟨rec, st, stateIdx, hrb, Symbolic.Swarm.CREF.CliPure.IniPure.b2Frame_getLocalState hfr hget,
    Symbolic.Swarm.CREF.CliPure.IniPure.b2Frame_isCurrentSnapshot hfr hNe.symm hget hcur, hsr,
    fun c hc k hk => by
      obtain ⟨pk, rIdx, src, i_ev, seed, hev, hnotSk, hnotRc, hseed, hpk, hfind⟩ := hsk c hc k hk
      exact ⟨pk, rIdx, src, i_ev, seed, Symbolic.Swarm.CREF.CliPure.IniPure.b2Frame_eventLoggedAt hfr hev,
        Symbolic.Swarm.CREF.CliPure.IniPure.b2Frame_skippedKeyUsedB hfr hnotSk,
        Symbolic.Swarm.CREF.CliPure.IniPure.b2Frame_receiverKeyUsedB hfr hNe.symm hnotRc, hseed, hpk, hfind⟩,
    hks, hnd1, hnd2, hlt⟩

private theorem pqEv_summary_aliceStartTrOfOut (tr : ExecTrace) (a b : Participant)
    (o : AliceHandshakeOut) (p : Participant) (pk : DY.Bytes) :
    bobDoneLrBaseKeysKg (aliceStartTrOfOut tr a b o) = bobDoneLrBaseKeysKg tr ∧
    bobDonePqPksKg (aliceStartTrOfOut tr a b o) = bobDonePqPksKg tr ∧
    opkUsedB (aliceStartTrOfOut tr a b o) p pk = opkUsedB tr p pk := by
  have happ : ∀ {E : Type} [ExecTraceTypes.Has E] (t : ExecTrace) (x : E),
      (∀ ev : PQEvEntryKg, (TraceEntryHas.proj (TraceEntryHas.inj x : ExecTrace.Entry) : Option PQEvEntryKg) = some ev →
        (∀ b' a' ikB ikA spk pqpk opk ek ct keys, ev.ev ≠ .BobDone b' a' ikB ikA spk pqpk opk ek ct keys) ∧
        (∀ p' pk', ev.ev ≠ .OPKUsed p' pk')) →
      bobDoneLrBaseKeysKg (t.append x) = bobDoneLrBaseKeysKg t ∧
      bobDonePqPksKg (t.append x) = bobDonePqPksKg t ∧
      opkUsedB (t.append x) p pk = opkUsedB t p pk := by
    intro E _ t x hx
    have hlen : (t.append x).length = t.length + 1 := by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    have hlt_eq : ∀ j, j < t.length → (t.append x).getEventAt PQXDHEvent j = t.getEventAt PQXDHEvent j := fun j hj => by
      simp only [DY.Trace.getEventAt_eq_1, at?_append_of_lt t x hj]
    have hlast : (t.append x).getEventAt PQXDHEvent t.length = none ∨
        ∃ ev, (t.append x).getEventAt PQXDHEvent t.length = some ev ∧
          (∀ b' a' ikB ikA spk pqpk opk ek ct keys, ev ≠ .BobDone b' a' ikB ikA spk pqpk opk ek ct keys) ∧
          (∀ p' pk', ev ≠ .OPKUsed p' pk') := by
      simp only [DY.Trace.getEventAt_eq_1, at?_append_self_kg]
      cases hp : (TraceEntryHas.proj (TraceEntryHas.inj x : ExecTrace.Entry) : Option PQEvEntryKg) with
      | none => exact Or.inl rfl
      | some e => exact Or.inr ⟨e.ev, rfl, (hx e hp).1, (hx e hp).2⟩
    have hfm : ∀ {β : Type} (f : Option PQXDHEvent → Option β), f none = none →
        (∀ ev, (∀ b' a' ikB ikA spk pqpk opk ek ct keys, ev ≠ .BobDone b' a' ikB ikA spk pqpk opk ek ct keys) → f (some ev) = none) →
        (List.range (t.append x).length).filterMap (fun i => f ((t.append x).getEventAt PQXDHEvent i)) =
          (List.range t.length).filterMap (fun i => f (t.getEventAt PQXDHEvent i)) := by
      intro β f hfn hfe
      rw [hlen, List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
      rcases hlast with h0 | ⟨ev, h0, hne, _⟩
      · rw [h0, hfn]; simp only [List.append_nil]; exact List.filterMap_congr fun j hj => by rw [hlt_eq j (List.mem_range.mp hj)]
      · rw [h0, hfe ev hne]; simp only [List.append_nil]; exact List.filterMap_congr fun j hj => by rw [hlt_eq j (List.mem_range.mp hj)]
    refine ⟨by unfold bobDoneLrBaseKeysKg
               exact hfm (fun | some (.BobDone _ _ _ _ _ pqpk _ ek _ _) => if pqpk = DY.PQKem.kemPk (randTerm 16 64) then some ek else none | _ => none)
                 rfl (fun ev hne => by cases ev with | BobDone b' a' ikB ikA spk pqpk opk ek ct keys => exact absurd rfl (hne b' a' ikB ikA spk pqpk opk ek ct keys) | _ => rfl),
            by unfold bobDonePqPksKg
               exact hfm (fun | some (.BobDone _ _ _ _ _ pqpk _ _ _ _) => some pqpk | _ => none)
                 rfl (fun ev hne => by cases ev with | BobDone b' a' ikB ikA spk pqpk opk ek ct keys => exact absurd rfl (hne b' a' ikB ikA spk pqpk opk ek ct keys) | _ => rfl), ?_⟩
    unfold opkUsedB DY.Libsignal.PQXDH.anyEventOnTrace
    rw [hlen, List.range_succ, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
    dsimp only
    rcases hlast with h0 | ⟨ev, h0, _, hne⟩
    · rw [h0, Bool.or_false]
      exact Bool.eq_iff_iff.mpr (by simp only [List.any_eq_true, List.mem_range]; constructor <;> rintro ⟨j, hj, h⟩ <;> exact ⟨j, hj, by simpa only [hlt_eq j hj] using h⟩)
    · rw [h0]; cases ev with
      | OPKUsed b' pk' => exact absurd rfl (hne b' pk')
      | _ => rw [Bool.or_false]; exact Bool.eq_iff_iff.mpr (by simp only [List.any_eq_true, List.mem_range]; constructor <;> rintro ⟨j, hj, h⟩ <;> exact ⟨j, hj, by simpa only [hlt_eq j hj] using h⟩)
  have hnone : ∀ {E : Type} [ExecTraceTypes.Has E] (t : ExecTrace) (x : E),
      (TraceEntryHas.proj (TraceEntryHas.inj x : ExecTrace.Entry) : Option PQEvEntryKg) = none →
      bobDoneLrBaseKeysKg (t.append x) = bobDoneLrBaseKeysKg t ∧
      bobDonePqPksKg (t.append x) = bobDonePqPksKg t ∧ opkUsedB (t.append x) p pk = opkUsedB t p pk :=
    fun t x hp => happ t x (fun _ h => by rw [hp] at h; cases h)
  have had : ∀ t, bobDoneLrBaseKeysKg (t.append (EvE (.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys))) = bobDoneLrBaseKeysKg t ∧
      bobDonePqPksKg (t.append (EvE (.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys))) = bobDonePqPksKg t ∧
      opkUsedB (t.append (EvE (.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys))) p pk = opkUsedB t p pk :=
    fun t => happ t _ fun _ h => by
      rw [proj_inj_eq] at h; injection h with h'; subst h'
      exact ⟨(fun _ _ _ _ _ _ _ _ _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  unfold aliceStartTrOfOut; dsimp only
  refine ⟨by rw [(hnone _ _ rfl).1, (hnone _ _ rfl).1, (hnone _ _ rfl).1, (had _).1, (hnone _ _ rfl).1, (hnone _ _ rfl).1, (hnone _ _ rfl).1, (hnone _ _ rfl).1, (hnone _ _ rfl).1],
          by rw [(hnone _ _ rfl).2.1, (hnone _ _ rfl).2.1, (hnone _ _ rfl).2.1, (had _).2.1, (hnone _ _ rfl).2.1, (hnone _ _ rfl).2.1, (hnone _ _ rfl).2.1, (hnone _ _ rfl).2.1, (hnone _ _ rfl).2.1],
          by rw [(hnone _ _ rfl).2.2, (hnone _ _ rfl).2.2, (hnone _ _ rfl).2.2, (had _).2.2, (hnone _ _ rfl).2.2, (hnone _ _ rfl).2.2, (hnone _ _ rfl).2.2, (hnone _ _ rfl).2.2, (hnone _ _ rfl).2.2]⟩

private theorem sessionBaseKeys_mono_of_le {tr tr' : ExecTrace} (hle : tr ≤ tr')
    {stateIdx : Nat} {ls : DY.PersistentLocalState.LocalState TRState}
    (hls : (tr.at? stateIdx : Option TrStE) = some ⟨ls⟩) {ek : DY.Bytes} (hek : ek ∈ sessionBaseKeys tr stateIdx) :
    ek ∈ sessionBaseKeys tr' stateIdx := by
  unfold sessionBaseKeys DY.ExecTrace.getLocalStateAt DY.Libsignal.Composed.Refinement.sessionHandshakeEvents at hek ⊢
  rw [hls] at hek; rw [at?_some_of_le hle hls]; simp only [Option.map_some] at hek ⊢
  obtain ⟨ev, hev_mem, hfind⟩ := List.mem_filterMap.mp hek
  obtain ⟨idx, hidx_r, hget⟩ := List.mem_filterMap.mp hev_mem
  have hidx_lt : idx < tr.length := List.mem_range.mp hidx_r
  refine List.mem_filterMap.mpr ⟨ev, List.mem_filterMap.mpr ⟨idx, List.mem_range.mpr (Nat.lt_of_lt_of_le hidx_lt (DY.Trace.length_le _ _ hle)), ?_⟩, hfind⟩
  have hce : tr'.getEventAt ComposedEvent idx = tr.getEventAt ComposedEvent idx := by
    simp only [DY.Trace.getEventAt_eq_1]; rw [at?_eq_of_lt_length_kg (E := DY.ProtocolEvent.ExecEntryT ComposedEvent) hle hidx_lt]
  rw [hce]; cases h1 : tr.getEventAt ComposedEvent idx with
  | none => rw [h1] at hget; cases hget
  | some cev =>
    rw [h1] at hget
    cases cev with
    | HandshakeSession s d =>
      dsimp only at hget ⊢; split at hget
      · rename_i hs_eq; simp only [hs_eq, ↓reduceIte]
        have hpq : tr'.getEventAt PQXDHEvent d = tr.getEventAt PQXDHEvent d := by
          simp only [DY.Trace.getEventAt_eq_1] at hget ⊢
          cases hatd : (tr.at? d : Option PQEvEntryKg) with
          | none => rw [hatd] at hget; cases hget
          | some _ => rw [at?_some_of_le hle hatd]
        rw [hpq]; exact hget
      · cases hget

private theorem stepInvAtKg_snoc_aliceStart {interp : ExternInterpretation} {ks : KeygenSetup} {t t' : CliTurnKg}
    {evs : List CliEventKg} {accepted : List HwBytes}
    {g : Ghost} {ss_pre : List Step} {idS regB : Nat} {bh : BundleHandles}
    {ev : RunEvent} {peer : Address} {dir : String} {stA : PqParty} {dA : DirectorySnapshot}
    {X : UnreachedPqxdhPrimitives} {b : PreKeyBundleFields} {tVec : List.Vector (BitVec 8) initiateTapeLen}
    {x : RecordExtras} {gSess : GhostState HwBytes} {spk pqpk : DY.Bytes} {opk : Option DY.Bytes}
    (hwf : KeygenSetupWF ks) (hcontracts : ExternContractsHoldKeygen interp) (hmatch : RealPrimsMatchKg interp)
    (hreach : (runTraceN ks ss_pre).Reachable reachability)
    (hA : PartyInvFor interp realPEParams ks accepted ks.alice stA dA)
    (hid_b : b.idPub.toList = pubBytes interp (keygenIkSec ks.coinsB))
    (hspk_b : b.spkPub.toList = pubBytes interp (keygenSpkSec ks.coinsB))
    (hinit : initiateState X realPEParams stA.party stA.me b tVec = some (x, gSess))
    (hcmd : ev.cmd = .init peer dir) (hexit : ev.exit = some (0, []))
    (hinp : ev.input = bundleBlob (publicBundleOf b))
    (hrec_A : t'.records ks ks.alice = some (encodeRecordUnderExtras (fun _ => x) gSess))
    (hrec_other : ∀ p, p ≠ ks.alice → t'.records ks p = t.records ks p)
    (hdir_bob : t'.dirs ks.bob = t.dirs ks.bob) (hbobOff : t'.bobOff = t.bobOff) (hsent : t'.sent = t.sent)
    (hnext : (Step.aliceStart ks.alice ks.bob idS regB bh).next (runTraceN ks ss_pre) =
      aliceStartTrOfOut (runTraceN ks ss_pre) ks.alice ks.bob (aliceOut (runTraceN ks ss_pre) (randTerm 0 32)
          (DY.DiffieHellman.dhPk (randTerm 5 32)) spk pqpk opk))
    (hγ_ikA : gamma interp (realOpaqueSem interp) g (randTerm 0 32) = keygenIkSec ks.coinsA)
    (hγ_ikB : gamma interp (realOpaqueSem interp) g (DY.DiffieHellman.dhPk (randTerm 5 32)) = pubBytes interp (keygenIkSec ks.coinsB))
    (hγ_spk : gamma interp (realOpaqueSem interp) g spk = b.spkPub.toList)
    (hγ_pqpk : gamma interp (realOpaqueSem interp) g pqpk = b.kpkPub.toList)
    (hγ_opk : opk.map (gamma interp (realOpaqueSem interp) g) = b.opk.map (fun p => p.2.toList))
    (hγ_ek : gamma interp (realOpaqueSem interp) g (randTerm (runTraceN ks ss_pre).length 32) = tVec.toList.take 32)
    (hγ_e : gamma interp (realOpaqueSem interp) g (randTerm ((runTraceN ks ss_pre).length + 1) 32) = (initiateKemCoins tVec).toList)
    (hγ_dhs : gamma interp (realOpaqueSem interp) g (randTerm ((runTraceN ks ss_pre).length + 2) 32) = (tVec.toList.drop 160).take 32)
    (hi : StepInvAtKg interp ks (realOpaqueSem interp) g ss_pre t evs accepted) :
    StepInvAtKg interp ks (realOpaqueSem interp) g
      (ss_pre ++ [.aliceStart ks.alice ks.bob idS regB bh]) t' (evs ++ [.run ev]) accepted := by
  let tr := runTraceN ks ss_pre
  let o := aliceOut tr (randTerm 0 32) (DY.DiffieHellman.dhPk (randTerm 5 32)) spk pqpk opk
  let tr' := aliceStartTrOfOut tr ks.alice ks.bob o
  have htr'_eq : runTraceN ks (ss_pre ++ [.aliceStart ks.alice ks.bob idS regB bh]) = tr' := by
    unfold runTraceN; rw [runSteps_append_kg, runSteps, runSteps]; exact hnext
  have hle_tr : tr ≤ tr' := by rw [← htr'_eq]; unfold runTraceN; rw [runSteps_append_kg]; exact runSteps_le_kg _ _
  have hids : finalInitIdsKg (evs ++ [.run ev]) = some (bundlePreKeyIdsKg (bundleBlob (publicBundleOf b))) := by
    rw [finalInitIdsKg_snoc_run, nextBundleIdsOfEventKg_of_exit0 _ hexit]; unfold nextBundleIdsKg; rw [hcmd, hinp]
  obtain ⟨hpending, hrecInv_A⟩ := initiateState_ok_aliceInitPendingKg hwf hcontracts hmatch hreach hA hid_b hinit
    hγ_ikA hγ_ikB hγ_spk hγ_pqpk hγ_opk hγ_ek hγ_e hγ_dhs
  have hreach' : tr'.Reachable reachability := by
    rw [show tr' = (Step.aliceStart ks.alice ks.bob idS regB bh).next tr from hnext.symm]
    exact Trace.Reachable.Step (Step.aliceStart ks.alice ks.bob idS regB bh).toInput
      (Symbolic.Proofs.Keygen.SlotEnv.stepIn_preCond_of DY.Libsignal.Composed.aliceStart.reachability (ks.alice, ks.bob, idS, regB, bh) tr trivial) hreach
  have h8 : (tr'.at? (tr.length + 8) : Option TrStE) = some ⟨⟨ks.alice, aliceStartState tr ks.bob o⟩⟩ :=
    at?_eq_some_of_getLocalState_some (Symbolic.Swarm.CREF.getLocalState_aliceStartTrOfOut tr ks.alice ks.bob o)
  have hnone_lt8 : ∀ k, tr.length ≤ k → k < tr.length + 8 → (tr'.at? k : Option TrStE) = none := by
    intro k hk1 hk2
    have hlen_eq : ∀ {E : Type} [ExecTraceTypes.Has E] (t : ExecTrace) (x : E), (t.append x).length = t.length + 1 :=
      fun _ _ => by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    have hpeel : ∀ {E : Type} [ExecTraceTypes.Has E] (t : ExecTrace) (x : E) {j : Nat}, j < t.length →
        ((t.append x).at? j : Option TrStE) = (t.at? j : Option TrStE) :=
      fun t x _ hj => at?_append_of_lt t x hj
    unfold tr' aliceStartTrOfOut; dsimp only
    rw [hpeel _ _ (by simp [hlen_eq]; omega)]
    rcases (show k = tr.length ∨ k = tr.length + 1 ∨ k = tr.length + 2 ∨ k = tr.length + 3 ∨
        k = tr.length + 4 ∨ k = tr.length + 5 ∨ k = tr.length + 6 ∨ k = tr.length + 7 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · repeat (rw [hpeel _ _ (by simp only [hlen_eq]; omega)])
        exact at?_append_eq_of_proj_kg _ _ (by simp [hlen_eq]) rfl
  have hlen_tr' : tr'.length = tr.length + 9 := Symbolic.Swarm.CREF.length_aliceStartTrOfOut tr ks.alice ks.bob o
  have hroles' : RoleSnapshotsKg ks tr' := fun p st idx hat => by
    by_cases hlt : idx < tr.length
    · rw [at?_eq_of_lt_length_kg (E := TrStE) hle_tr hlt] at hat; exact hi.roles p st idx hat
    · have := lt_length_of_at?_some hat
      by_cases h8_eq : idx = tr.length + 8
      · subst h8_eq; rw [h8] at hat; injection hat with h1; injection h1 with h2; cases h2; simp [aliceStartState]
      · rw [hnone_lt8 idx (by omega) (by omega)] at hat; cases hat
  have hle0_tr : setupTraceN ks ≤ tr := runSteps_le_kg ss_pre (setupTraceN ks)
  have hrec_eq_tr' : ∀ st : TRState, st ∈ availableStatesKeygen ks tr' →
      st ∈ availableStatesKeygen ks tr ∨ st = aliceStartState tr ks.bob o := fun st hst => by
    unfold availableStatesKeygen DY.Libsignal.Composed.Refinement.Keygen.storedStatesN DY.ExecTrace.getLocalStateAt at hst ⊢
    obtain ⟨ls, hls, rfl⟩ := List.mem_map.mp hst; obtain ⟨idx, hidx_r, hget⟩ := List.mem_filterMap.mp hls
    unfold newIndices at hidx_r; rw [List.mem_range'_1] at hidx_r
    have hle' := DY.Trace.length_le _ _ (DY.Trace.le_trans _ _ _ hle0_tr hle_tr)
    by_cases hlt : idx < tr.length
    · left; refine List.mem_map.mpr ⟨ls, List.mem_filterMap.mpr ⟨idx, ?_, ?_⟩, rfl⟩
      · unfold newIndices; rw [List.mem_range'_1]; have := DY.Trace.length_le _ _ hle0_tr; exact ⟨hidx_r.1, by omega⟩
      · rwa [at?_eq_of_lt_length_kg (E := TrStE) hle_tr hlt] at hget
    · right
      by_cases h8_eq : idx = tr.length + 8
      · subst h8_eq; rw [h8] at hget; simp at hget; rw [← hget]
      · rw [hnone_lt8 idx (by omega) (by omega)] at hget; cases hget
  refine
    { recInv := fun p rec_b hp => by
        rw [htr'_eq]
        by_cases hpa : p = ks.alice
        · subst hpa; rw [hrec_A, Option.some.injEq] at hp; subst hp; exact ⟨Or.inl rfl, hrecInv_A⟩
        · rw [hrec_other p hpa] at hp; obtain ⟨hpab, hinv_p⟩ := hi.recInv p rec_b hp
          have hpb := hpab.resolve_left hpa; subst hpb; exact ⟨Or.inr rfl, trRecordStateInvKg_bob_of_aliceStart hwf.1 hinv_p⟩
      recCanon := fun p rec_b hp => by
        rw [htr'_eq, hids]
        by_cases hpa : p = ks.alice
        · subst hpa; rw [hrec_A, Option.some.injEq] at hp; subst hp; exact Or.inr (Or.inl ⟨rfl, hpending⟩)
        · rw [hrec_other p hpa] at hp
          rcases hi.recCanon p rec_b hp with h1 | ⟨hpa', _⟩ | h3
          · refine Or.inl ⟨h1.1, fun st stateIdx hget _ => ?_⟩
            have hat' := at?_eq_some_of_getLocalState_some hget
            exact Symbolic.Proofs.Swarm.UA.PendingPreKey.pendingPreKey_eq_none_of_initiator_false
              (Symbolic.Proofs.Swarm.UA.PendingPreKey.handshakeSessionValid_reachable hreach') hat' (by simpa [hpa] using hroles' p st stateIdx hat')
          · exact absurd hpa' hpa
          · exact Or.inr (Or.inr h3)
      pkTrack := by
        rw [htr'_eq]
        exact
          { lr_baseKeys_iff := fun bk => by rw [(pqEv_summary_aliceStartTrOfOut tr ks.alice ks.bob o ks.bob (randTerm 0 32)).1]; exact hi.pkTrack.lr_baseKeys_iff bk
            ot_kyber_fresh_of_unused := fun stB hB' kidx hk hmem => by
              rw [(pqEv_summary_aliceStartTrOfOut tr ks.alice ks.bob o ks.bob (randTerm 0 32)).2.1]
              rw [hbobOff, hdir_bob] at hB'; exact hi.pkTrack.ot_kyber_fresh_of_unused stB hB' kidx hk hmem
            bob_opk_unused_of_present := fun stB hB' oidx ho hmem => by
              rw [(pqEv_summary_aliceStartTrOfOut tr ks.alice ks.bob o ..).2.2]
              rw [hbobOff, hdir_bob] at hB'; exact hi.pkTrack.bob_opk_unused_of_present stB hB' oidx ho hmem
            alice_opk_unused := fun opk' => by rw [(pqEv_summary_aliceStartTrOfOut tr ks.alice ks.bob o ..).2.2]; exact hi.pkTrack.alice_opk_unused opk' }
      bobBaseKey := fun rr hrr stateIdx st hget hcur => by
        rw [htr'_eq] at hget hcur ⊢; rw [hrec_other ks.bob hwf.1.symm] at hrr
        have hat' := at?_eq_some_of_getLocalState_some hget
        have hlt_idx : stateIdx < tr.length := by
          by_contra hge; have := lt_length_of_at?_some hat'
          by_cases h8_eq : stateIdx = tr.length + 8
          · subst h8_eq; rw [h8] at hat'; injection hat' with h1; injection h1 with h2; injection h2 with hpa _; exact hwf.1 hpa
          · rw [hnone_lt8 stateIdx (by omega) (by omega)] at hat'; cases hat'
        have hat₀ : (tr.at? stateIdx : Option TrStE) = some ⟨⟨ks.bob, st⟩⟩ := by
          rwa [← at?_eq_of_lt_length_kg (E := TrStE) hle_tr hlt_idx]
        obtain ⟨ek, hek, hbk⟩ := hi.bobBaseKey rr hrr stateIdx st
          (by rw [Symbolic.Swarm.COMPOSED.CompTrace.getLocalState_tr_fst, hat₀]; simp) (isCurrentSnapshot_of_le_kg hle_tr hlt_idx hcur)
        exact ⟨ek, sessionBaseKeys_mono_of_le hle_tr hat₀ hek, hbk⟩
      nsBound := by rw [htr'_eq, hsent]; exact Symbolic.Swarm.CREF.CliPure.IniPure.b2NsInv_aliceStartTrOfOut ks.alice ks.bob o hi.nsBound
      chist := by
        rw [htr'_eq]; obtain ⟨hlens, hlow, hbf, hhist⟩ := hi.chist
        have hspk_len_32 : (gamma interp (realOpaqueSem interp) g spk).length = 32 := by rw [hγ_spk, hspk_b]; exact hcontracts.1.x25519_public_key_length _
        have hspk_not_low : DY.X25519.isLowOrderKey ((gamma interp (realOpaqueSem interp) g spk).map BitVec.toNat) = false := by
          rw [hγ_spk, hspk_b]
          have h32 : (keygenSpkSec ks.coinsB).length = 32 := by
            unfold keygenSpkSec clamp DY.Libsignal.Refinement.slice
            have hc := hwf.2.2.2.2.2; unfold keygenCoinsLen at hc
            have : ((ks.coinsB.drop 36).take 32).length = 32 := by simp [hc]; omega
            simp [this]
          exact hcontracts.1.x25519_public_key_not_low_order _ (by unfold clamp; simp [h32])
        refine ⟨fun st hst c hc => ?_, fun st hst c hc => ?_, ?_, fun st hst => ?_⟩
        · rcases hrec_eq_tr' st hst with h0 | rfl
          · exact hlens st h0 c hc
          · dsimp only [aliceStartState, o, aliceOut] at hc; rw [List.mem_singleton.mp hc]; exact hspk_len_32
        · rcases hrec_eq_tr' st hst with h0 | rfl
          · exact hlow st h0 c hc
          · dsimp only [aliceStartState, o, aliceOut] at hc; rw [List.mem_singleton.mp hc]; exact hspk_not_low
        · intro s_info pk n seed rIdx src i_ev p₀ st₀ c₀ hev hsrc hrc c hc
          have hev_lt : i_ev < tr.length := by
            by_contra hge
            have hlt' := lt_length_of_at?_some ((DY.Trace.EventLoggedAt_eq_1 ..).mp hev)
            rcases Symbolic.Swarm.CREF.getEventAt_tr_aliceStartTrOfOut tr ks.alice ks.bob o with ⟨hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8⟩
            have hev_get : (aliceStartTrOfOut tr ks.alice ks.bob o).getEventAt TREvent i_ev = some (TREvent.SkippedKeyStored s_info pk n seed rIdx src) := by
              rw [DY.Trace.getEventAt_eq_1, (DY.Trace.EventLoggedAt_eq_1 ..).mp hev]
            rcases (show i_ev = tr.length ∨ i_ev = tr.length + 1 ∨ i_ev = tr.length + 2 ∨ i_ev = tr.length + 3 ∨
                i_ev = tr.length + 4 ∨ i_ev = tr.length + 5 ∨ i_ev = tr.length + 6 ∨ i_ev = tr.length + 7 ∨ i_ev = tr.length + 8 by omega)
              with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
          have hev₀ : tr.EventLoggedAt (TREvent.SkippedKeyStored s_info pk n seed rIdx src) i_ev := by
            simp only [DY.Trace.EventLoggedAt_eq_1] at hev ⊢
            rwa [← at?_eq_of_lt_length_kg (E := DY.ProtocolEvent.ExecEntryT TREvent) hle_tr hev_lt]
          have hsrc_lt := skippedKeySrcLt_runTraceN ks ss_pre s_info pk n seed rIdx src i_ev hev₀
          exact hbf s_info pk n seed rIdx src i_ev p₀ st₀ c₀ hev₀
            (by rwa [← at?_eq_of_lt_length_kg (E := TrStE) hle_tr hsrc_lt]) hrc c hc
        · rcases hrec_eq_tr' st hst with h0 | rfl
          · exact hhist st h0
          · exact List.nodup_singleton _
      roles := by rw [htr'_eq]; exact hroles' }

/-! ## 5. `initGhostKg`, `GammaAgreeLt` Prefix Invariance, and Witness Extension -/

private def initGhostKg (g : Ghost) (ts : Nat) (tVec : List.Vector (BitVec 8) initiateTapeLen) :
    Ghost :=
  { g with
    σ := updateFreshAt (updateFreshAt (updateFreshAt g.σ ts 32 (tVec.toList.take 32))
        (ts + 1) 32 (initiateKemCoins tVec).toList)
      (ts + 2) 32 ((tVec.toList.drop 160).take 32) }

private theorem gamma_initGhostKg_0 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ts : Nat) (tVec : List.Vector (BitVec 8) initiateTapeLen) :
    gamma interp S (initGhostKg g ts tVec) (randTerm ts 32) = tVec.toList.take 32 := by
  rw [gamma_randTerm_pos _ _ _ ts 32 (by decide)]
  simp [initGhostKg, updateFreshAt]

private theorem gamma_initGhostKg_1 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ts : Nat) (tVec : List.Vector (BitVec 8) initiateTapeLen) :
    gamma interp S (initGhostKg g ts tVec) (randTerm (ts + 1) 32) = (initiateKemCoins tVec).toList := by
  rw [gamma_randTerm_pos _ _ _ (ts + 1) 32 (by decide)]
  simp [initGhostKg, updateFreshAt]

private theorem gamma_initGhostKg_2 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ts : Nat) (tVec : List.Vector (BitVec 8) initiateTapeLen) :
    gamma interp S (initGhostKg g ts tVec) (randTerm (ts + 2) 32) = (tVec.toList.drop 160).take 32 := by
  rw [gamma_randTerm_pos _ _ _ (ts + 2) 32 (by decide)]
  simp [initGhostKg, updateFreshAt]

private theorem gammaAgreeLt_initGhostKg (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ts : Nat) (tVec : List.Vector (BitVec 8) initiateTapeLen) :
    GammaAgreeLt interp S g (initGhostKg g ts tVec) ts :=
  Symbolic.Proofs.DyWP.GhostFrame.gammaAgreeLt_of_addr_sigma interp S rfl fun i hi => by
    funext n
    unfold initGhostKg updateFreshAt
    simp [show i ≠ ts by omega, show i ≠ ts + 1 by omega, show i ≠ ts + 2 by omega]

private theorem gammaAgreeLt_initGhostKg_rev (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ts : Nat) (tVec : List.Vector (BitVec 8) initiateTapeLen) :
    GammaAgreeLt interp S (initGhostKg g ts tVec) g ts :=
  Symbolic.Proofs.DyWP.GhostFrame.gammaAgreeLt_rev_of_addr_sigma interp S rfl fun i hi => by
    funext n
    unfold initGhostKg updateFreshAt
    simp [show i ≠ ts by omega, show i ≠ ts + 1 by omega, show i ≠ ts + 2 by omega]

/-! ### `GhostAndSemMatchKeygenSetup`, `GhostWFKeygen`, `RunMatchesKeygen`, and `ExplainsKeygen` Extension -/

private theorem setupRandomsAtN_fst_lt {ks : KeygenSetup} {p : Nat × Nat}
    (hp : p ∈ setupRandomsAtN ks) : p.1 < (setupTraceN ks).length := by
  unfold setupRandomsAtN newIndices at hp
  obtain ⟨i, hi, hfm⟩ := List.mem_filterMap.mp hp
  simp only [Option.map_eq_some_iff] at hfm
  obtain ⟨e, _, hpair⟩ := hfm
  subst hpair
  obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp hi
  simp only [DY.Trace.length_eq_1, Nat.zero_add, Nat.sub_zero, Nat.one_mul] at hj ⊢
  exact hj

private theorem ghostAndSemMatchKeygenSetup_initGhostKg {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts : Nat} {tVec : List.Vector (BitVec 8) initiateTapeLen}
    (h : GhostAndSemMatchKeygenSetup interp kemKeyGen ks S g) (hts : (setupTraceN ks).length ≤ ts) :
    GhostAndSemMatchKeygenSetup interp kemKeyGen ks S (initGhostKg g ts tVec) := by
  refine ⟨fun p hp => ?_, h.2⟩
  have hlt := Nat.lt_of_lt_of_le (setupRandomsAtN_fst_lt hp) hts
  have hne0 : p.1 ≠ ts := by omega
  have hne1 : p.1 ≠ ts + 1 := by omega
  have hne2 : p.1 ≠ ts + 2 := by omega
  simpa [initGhostKg, updateFreshAt, hne0, hne1, hne2] using h.1 p hp

private theorem randTerm_inj_kg {t₁ n₁ t₂ n₂ : Nat} (h : randTerm t₁ n₁ = randTerm t₂ n₂) : t₁ = t₂ ∧ n₁ = n₂ := by
  unfold randTerm at h
  have hv := congrArg (fun b => b.view? DY.Random.Random) h
  rw [DY.BytesView.view_pack, DY.BytesView.view_pack] at hv
  injection hv with hv'
  exact ⟨congrArg DY.Random.Random.timestamp hv', congrArg DY.Random.Random.size hv'⟩

private theorem ghostWFKeygen_initGhostKg {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {vis : List VisEntry}
    {ts : Nat} {tVec : List.Vector (BitVec 8) initiateTapeLen} {recvTerms : List DY.Bytes}
    (hg : GhostWFKeygen ks g vis) (hvis : ∀ v ∈ vis, Symbolic.Swarm.CREF.TR.FreshSigma.VisStampsLt interp S g ts v) :
    let v_new : List VisEntry :=
      ⟨.recv, recvTerms, .bundle, none⟩ :: (rngEntry (randTerm ts 32) :: kyberCoinEntries (randTerm (ts + 1) 32) ++
          [{ rngEntry (randTerm (ts + 2) 32) with anchor := some (ts + 5) }])
    GhostWFKeygen ks (initGhostKg g ts tVec) (vis ++ v_new) := by
  intro v_new
  have ht_len : tVec.toList.length = 192 := tVec.toList_length
  refine ⟨?_, hg.2.1, ?_⟩
  · intro v hv hvk i n hn hmem
    rcases List.mem_append.mp hv with hv_old | hv_new
    · have hlt := lt_of_stampsLt_randTerm hn ((hvis v hv_old).1 _ hmem)
      have hne0 : i ≠ ts := by omega
      have hne1 : i ≠ ts + 1 := by omega
      have hne2 : i ≠ ts + 2 := by omega
      simpa [initGhostKg, updateFreshAt, hne0, hne1, hne2] using hg.1 v hv_old hvk i n hn hmem
    · dsimp only [v_new] at hv_new
      rcases List.mem_cons.mp hv_new with rfl | hv_tail
      · cases hvk
      · rcases List.mem_append.mp hv_tail with hv_head_mid | hv_last
        · rcases List.mem_cons.mp hv_head_mid with rfl | hv_mid
          · simp only [rngEntry, List.mem_singleton] at hmem
            rcases randTerm_inj_kg hmem with ⟨rfl, rfl⟩
            simp [initGhostKg, updateFreshAt, ht_len]
          · unfold kyberCoinEntries at hv_mid
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv_mid
            simp only [List.mem_singleton] at hmem
            rcases randTerm_inj_kg hmem with ⟨rfl, rfl⟩
            simp [initGhostKg, updateFreshAt, List.Vector.toList_length]
        · rcases List.mem_singleton.mp hv_last with rfl
          simp only [rngEntry, List.mem_singleton] at hmem
          rcases randTerm_inj_kg hmem with ⟨rfl, rfl⟩
          simp [initGhostKg, updateFreshAt, ht_len]
  · intro v hv hvk
    rcases List.mem_append.mp hv with hv_old | hv_new
    · exact hg.2.2 v hv_old hvk
    · dsimp only [v_new] at hv_new
      rcases List.mem_cons.mp hv_new with rfl | hv_tail
      · cases hvk
      · rcases List.mem_append.mp hv_tail with hv_head_mid | hv_last
        · rcases List.mem_cons.mp hv_head_mid with rfl | hv_mid
          · cases hvk
          · unfold kyberCoinEntries at hv_mid
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv_mid
            cases hvk
        · rcases List.mem_singleton.mp hv_last with rfl
          cases hvk

private theorem ks_fresh_bob_bundle (ks : KeygenSetup) :
    ks.fresh 0 32 = keygenIkSec ks.coinsA ∧ ks.fresh 5 32 = keygenIkSec ks.coinsB ∧
    ks.fresh 10 32 = keygenSpkSec ks.coinsB ∧ ks.fresh 11 64 = keygenSpkNonce ks.coinsB ∧
    ks.fresh 16 64 = keygenLrKyberSeed ks.coinsB ∧ ks.fresh 17 64 = keygenLrKyberNonce ks.coinsB ∧
    (∀ idx, idx < ks.nB → ks.fresh (22 + 10 * idx) 32 = keygenOpkSec ks.coinsB idx ∧
      ks.fresh (26 + 10 * idx) 64 = keygenOtKyberSeed ks.coinsB idx ∧
      ks.fresh (27 + 10 * idx) 64 = keygenOtKyberNonce ks.coinsB idx) :=
  ⟨by simp [KeygenSetup.fresh], by simp [KeygenSetup.fresh], by simp [KeygenSetup.fresh],
   by simp [KeygenSetup.fresh], by simp [KeygenSetup.fresh], by simp [KeygenSetup.fresh],
   fun idx hidx => ⟨by unfold KeygenSetup.fresh; simp [show 22 + 10 * idx < 22 + 10 * ks.nB by omega, show 22 + 10 * idx ≠ 5 by omega, show 22 + 10 * idx ≠ 10 by omega, show 22 + 10 * idx ≠ 11 by omega, show 22 + 10 * idx ≠ 16 by omega, show 22 + 10 * idx ≠ 17 by omega],
     by unfold KeygenSetup.fresh; simp [show 26 + 10 * idx < 22 + 10 * ks.nB by omega, show (26 + 10 * idx - 22) / 10 = idx by omega, show (26 + 10 * idx - 22) % 10 = 4 by omega, show 26 + 10 * idx ≠ 5 by omega, show 26 + 10 * idx ≠ 10 by omega, show 26 + 10 * idx ≠ 11 by omega, show 26 + 10 * idx ≠ 16 by omega, show 26 + 10 * idx ≠ 17 by omega],
     by unfold KeygenSetup.fresh; simp [show 27 + 10 * idx < 22 + 10 * ks.nB by omega, show (27 + 10 * idx - 22) / 10 = idx by omega, show (27 + 10 * idx - 22) % 10 = 5 by omega, show 27 + 10 * idx ≠ 5 by omega, show 27 + 10 * idx ≠ 10 by omega, show 27 + 10 * idx ≠ 11 by omega, show 27 + 10 * idx ≠ 16 by omega, show 27 + 10 * idx ≠ 17 by omega]⟩⟩

private theorem drawsMatchKeygen_aliceStart_initGhostKg {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts : Nat} (tVec : List.Vector (BitVec 8) initiateTapeLen) :
    DrawsMatchKeygen interp kemKeyGen ks S (initGhostKg g ts tVec)
      (rngEntry (randTerm ts 32) :: kyberCoinEntries (randTerm (ts + 1) 32) ++
        [{ rngEntry (randTerm (ts + 2) 32) with anchor := some (ts + 5) }])
      tVec.toList := by
  have ht_len : tVec.toList.length = 192 := tVec.toList_length
  refine ⟨initiateDrawsOfCoins tVec.toList, initiateDrawsOfCoins_nonempty ht_len,
    by rw [initiateDrawsOfCoins_flatten ht_len], ?_⟩
  unfold initiateDrawsOfCoins
  rw [List.append_assoc]
  simp only [List.cons_append]
  have hfa : ∀ {α β : Type} {R : α → β → Prop} {l₁ l₂ : List α} {r₁ r₂ : List β},
      List.Forall₂ R l₁ r₁ → List.Forall₂ R l₂ r₂ → List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
    intro α β R l₁ l₂ r₁ r₂ h1 h2
    induction h1 with
    | nil => exact h2
    | cons hab _ ih => exact List.Forall₂.cons hab ih
  change List.Forall₂ _ (tVec.toList.take 32 ::
      (((List.range 32).map fun j => (tVec.toList.drop (32 + 4 * j)).take 4) ++ [(tVec.toList.drop 160).take 32]))
    (rngEntry (randTerm ts 32) :: (kyberCoinEntries (randTerm (ts + 1) 32) ++
        [{ rngEntry (randTerm (ts + 2) 32) with anchor := some (ts + 5) }]))
  refine List.Forall₂.cons ?_ (hfa ?_ (List.Forall₂.cons ?_ List.Forall₂.nil))
  · refine ⟨rfl, ?_⟩
    simp only [rngEntry, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    exact gamma_initGhostKg_0 interp S g ts tVec
  · unfold kyberCoinEntries
    rw [List.forall₂_iff_get]
    refine ⟨by simp, fun j hj1 hj2 => ?_⟩
    simp only [List.length_map, List.length_range] at hj1
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    refine ⟨rfl, ?_, randTerm (ts + 1) 32, rfl, ?_, ?_⟩
    · simp only [List.length_take, List.length_drop, ht_len]; omega
    · rw [gamma_initGhostKg_1]; exact List.Vector.toList_length _
    · rw [gamma_initGhostKg_1]
      have hidx : 32 + 4 * j < tVec.toList.length := by omega
      rw [List.head?_eq_getElem?, List.getElem?_take_of_lt (by omega), List.getElem?_drop,
        Nat.add_zero, List.getElem?_eq_getElem hidx]
      unfold initiateKemCoins
      simp only [List.Vector.toList_ofFn, List.getElem?_ofFn, hj1, ↓reduceDIte]
      exact congrArg some (List.Vector.get_eq_get_toList tVec ⟨32 + 4 * j, by unfold initiateTapeLen; omega⟩).symm
  · refine ⟨rfl, ?_⟩
    simp only [rngEntry, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    exact gamma_initGhostKg_2 interp S g ts tVec

private theorem step_aliceStart_ok_and_next_of_choice {ks : KeygenSetup} {tr : ExecTrace}
    (hwf : KeygenSetupWF ks) (hle : setupTraceN ks ≤ tr) {kpkChoice : Sum Unit Nat} {opkChoice : Option Nat}
    (hchoice : ValidBundleChoice ks.nB kpkChoice opkChoice) :
    let bh := initBundleHandlesKg kpkChoice opkChoice
    let pqpk := match (generalizing := false) kpkChoice with
      | .inl () => DY.PQKem.kemPk (randTerm 16 64)
      | .inr kid => DY.PQKem.kemPk (randTerm (26 + 10 * (kid - 2)) 64)
    let pqpkSig := match (generalizing := false) kpkChoice with
      | .inl () => DY.Signature.sign (randTerm 5 32) (randTerm 17 64) (encodeKEM (DY.PQKem.kemPk (randTerm 16 64)))
      | .inr kid => DY.Signature.sign (randTerm 5 32) (randTerm (27 + 10 * (kid - 2)) 64)
          (encodeKEM (DY.PQKem.kemPk (randTerm (26 + 10 * (kid - 2)) 64)))
    let opk : Option DY.Bytes := opkChoice.map fun oid =>
      DY.DiffieHellman.dhPk (randTerm (22 + 10 * (oid - 1)) 32)
    let o := aliceOut tr (randTerm 0 32)
      (DY.DiffieHellman.dhPk (randTerm 5 32)) (DY.DiffieHellman.dhPk (randTerm 10 32)) pqpk opk
    (Step.aliceStart ks.alice ks.bob 4 6 bh).ok tr = true ∧
    (Step.aliceStart ks.alice ks.bob 4 6 bh).next tr = aliceStartTrOfOut tr ks.alice ks.bob o ∧
    received tr ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList) = [DY.DiffieHellman.dhPk (randTerm 10 32),
       DY.Signature.sign (randTerm 5 32) (randTerm 11 64) (encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32))),
       pqpk, pqpkSig] ++ opk.toList := by
  intro bh pqpk pqpkSig opk o
  have hlay := setupTraceN_full_layout ks hwf
  have hid := at?_some_of_le hle hlay.st_ikA
  have hreg := at?_some_of_le hle hlay.ev_ikB
  have hspk := at?_some_of_le hle hlay.net_spkB
  have hspkSig := at?_some_of_le hle hlay.sig_spkB
  have hpq_both : (tr.at? bh.pqpk : Option DY.Network.ExecEntryT) = some (ini_NetE pqpk) ∧
      (tr.at? bh.pqpkSig : Option DY.Network.ExecEntryT) = some (ini_NetE pqpkSig) ∧
      DY.Signature.verify (DY.Signature.vk (randTerm 5 32)) (encodeKEM pqpk) pqpkSig = true := by
    cases kpkChoice with
    | inl u =>
      cases u
      exact ⟨at?_some_of_le hle hlay.net_lrB, at?_some_of_le hle hlay.sig_lrB, DY.Signature.verify_sign _ _ _⟩
    | inr kid =>
      have hidx : kid - 2 < ks.nB := by obtain ⟨h1, h2⟩ := hchoice.1; omega
      have hbp := hlay.bob_pairs (kid - 2) hidx
      exact ⟨at?_some_of_le hle hbp.2.2.2.2.2.2.1, at?_some_of_le hle hbp.2.2.2.2.2.2.2,
        DY.Signature.verify_sign _ _ _⟩
  have hopk_both : NetOpt tr bh.opk opk ∧ (opk.all fun u => !x25519LowOrder u) = true ∧
      received tr bh.opk.toList = opk.toList := by
    cases opkChoice with
    | none =>
      exact ⟨trivial, rfl, rfl⟩
    | some oid =>
      have hidx : oid - 1 < ks.nB := by obtain ⟨h1, h2⟩ := hchoice.2; omega
      have hbp := hlay.bob_pairs (oid - 1) hidx
      have hnet := at?_some_of_le hle hbp.2.2.1
      refine ⟨hnet, ?_, ?_⟩
      · simp only [opk, Option.map_some, Option.all_some, x25519LowOrder_dhPk_kg]; rfl
      · unfold received
        simp only [bh, initBundleHandlesKg, opk, Option.map_some, Option.toList_some,
          List.filterMap_cons, List.filterMap_nil, DY.Trace.getMessageSentAt_eq_1]
        rw [hnet]
  have hok_next := step_aliceStart_ok_and_next_of_runs hid hreg hspk hspkSig
    hpq_both.1 hpq_both.2.1 (DY.Signature.verify_sign _ _ _) hpq_both.2.2
    hopk_both.1 (x25519LowOrder_dhPk_kg _) hopk_both.2.1
  refine ⟨hok_next.1, hok_next.2, ?_⟩
  unfold received at hopk_both ⊢
  rw [List.filterMap_append, hopk_both.2.2]
  simp only [List.filterMap_cons, List.filterMap_nil, DY.Trace.getMessageSentAt_eq_1]
  have hspk' : (tr.at? bh.spk : Option DY.Network.ExecEntryT) =
      some (ini_NetE (DY.DiffieHellman.dhPk (randTerm 10 32))) := hspk
  have hspkSig' : (tr.at? bh.spkSig : Option DY.Network.ExecEntryT) =
      some (ini_NetE (DY.Signature.sign (randTerm 5 32) (randTerm 11 64)
        (encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32))))) := hspkSig
  rw [hspk', hspkSig', hpq_both.1, hpq_both.2.1]

private theorem explainsKeygen_snoc_aliceStart {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs : List CliEventKg}
    {c : CliCallKg} {peer : Address} {dir : String} {kpkChoice : Sum Unit Nat} {opkChoice : Option Nat}
    {b : PreKeyBundleFields} {tVec : List.Vector (BitVec 8) initiateTapeLen} (hwf : KeygenSetupWF ks)
    (hchoice : ValidBundleChoice ks.nB kpkChoice opkChoice) (hc_party : c.party = ks.alice)
    (hcmd : c.cmd = .init peer dir) (hcoins : c.coins = tVec.toList)
    (hb_eq : filesOf c.bundle = filesOf ((publicBundleOf b).files bundleDir))
    (hspk_b : b.spkPub.toList = pubBytes interp (keygenSpkSec ks.coinsB))
    (hspkSig_b : b.spkSig.toList = (realOpaqueSem interp).sign (keygenIkSec ks.coinsB)
      (keygenSpkNonce ks.coinsB) (ecKey (pubBytes interp (keygenSpkSec ks.coinsB))))
    (hkpk_b : match (generalizing := false) kpkChoice with
      | .inl () =>
        b.kpkPub.toList = (realOpaqueSem interp).kemPk (keygenLrKyberSeed ks.coinsB) ∧
        b.kpkSig.toList = (realOpaqueSem interp).sign (keygenIkSec ks.coinsB) (keygenLrKyberNonce ks.coinsB)
          (kyberKey ((realOpaqueSem interp).kemPk (keygenLrKyberSeed ks.coinsB)))
      | .inr kid =>
        2 ≤ kid ∧ kid ≤ ks.nB + 1 ∧
        b.kpkPub.toList = (realOpaqueSem interp).kemPk (keygenOtKyberSeed ks.coinsB (kid - 2)) ∧
        b.kpkSig.toList = (realOpaqueSem interp).sign (keygenIkSec ks.coinsB) (keygenOtKyberNonce ks.coinsB (kid - 2))
          (kyberKey ((realOpaqueSem interp).kemPk (keygenOtKyberSeed ks.coinsB (kid - 2)))))
    (hopk_b : match (generalizing := false) opkChoice with
      | none => b.opk = none
      | some oid => 1 ≤ oid ∧ oid ≤ ks.nB ∧
        ∃ okVec, b.opk = some (BitVec.ofNat 32 oid, okVec) ∧
          okVec.toList = pubBytes interp (keygenOpkSec ks.coinsB (oid - 1)))
    (hE : ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs)
    (hnrc : ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g ss evs) :
    let tr := runTraceN ks ss
    let bh := initBundleHandlesKg kpkChoice opkChoice
    let s := Step.aliceStart ks.alice ks.bob 4 6 bh
    let g' := initGhostKg g tr.length tVec
    let ev := runEventOfKg c (some (0, []))
    let v_new := stepView s tr (runWrappedKg ev)
    ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g'
      (ss ++ [s]) (vis ++ v_new) (evs ++ [.run ev]) ∧
    ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g' (ss ++ [s]) (evs ++ [.run ev]) := by
  intro tr bh s g' ev v_new
  have hle_setup : setupTraceN ks ≤ tr := runSteps_le_kg ss (setupTraceN ks)
  have hlen_setup : (setupTraceN ks).length ≤ tr.length := DY.Trace.length_le _ _ hle_setup
  have hreach : tr.Reachable reachability := modelRunWFN_reachable hE.2.2.2.1
  have htr_lt : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp (realOpaqueSem interp) g tr.length tr :=
    Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_of_reachable interp (realOpaqueSem interp) g
      tr.length hreach (Nat.le_refl _)
  have hvis_lt : ∀ v ∈ vis,
      Symbolic.Swarm.CREF.TR.FreshSigma.VisStampsLt interp (realOpaqueSem interp) g tr.length v :=
    visStampsLt_of_matchesEventsAtKeygen (Nat.le_refl _) htr_lt hE.2.2.2.1.2.1
      hE.2.2.2.1.2.2.1 (Trace.le_refl _) hE.2.2.2.2
  have hga := gammaAgreeLt_initGhostKg interp (realOpaqueSem interp) g tr.length tVec
  have hga_rev := gammaAgreeLt_initGhostKg_rev interp (realOpaqueSem interp) g tr.length tVec
  have hgs' : GhostAndSemMatchKeygenSetup interp kyber1024KeyPair ks (realOpaqueSem interp) g' :=
    ghostAndSemMatchKeygenSetup_initGhostKg hE.2.1 hlen_setup
  obtain ⟨hs_ok, hs_next, hrecv_eq⟩ := step_aliceStart_ok_and_next_of_choice hwf hle_setup hchoice
  have hv_new_eq : v_new =
      ⟨.recv, received tr ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList), .bundle, none⟩ ::
        (rngEntry (randTerm tr.length 32) :: kyberCoinEntries (randTerm (tr.length + 1) 32) ++
          [{ rngEntry (randTerm (tr.length + 2) 32) with anchor := some (tr.length + 5) }]) :=
    stepView_aliceStart_of_next hs_ok hs_next
  have hgwf' : GhostWFKeygen ks g' (vis ++ v_new) := by
    rw [hv_new_eq]
    exact ghostWFKeygen_initGhostKg hE.2.2.1 hvis_lt
  have hmw' : ModelRunWFN ks (ss ++ [s]) := by
    refine modelRunWFN_append_noLoad hE.2.2.2.1 ?_ (fun x hx => by
      rcases List.mem_singleton.mp hx with rfl; rfl)
    refine ⟨?_, trivial, trivial⟩
    · exact Symbolic.Proofs.Keygen.SlotEnv.stepIn_preCond_of
        DY.Libsignal.Composed.aliceStart.reachability (ks.alice, ks.bob, 4, 6, bh) tr trivial
  have hlay := setupTraceN_full_layout ks hwf
  have hfresh := ks_fresh_bob_bundle ks
  have hσ_setup : ∀ idx sz, (setupTraceN ks).at? idx = some (Symbolic.Proofs.Keygen.SlotEnv.RndEntry sz) →
      g'.σ idx sz = ks.fresh idx sz := fun idx sz hat =>
    hgs'.1 (idx, sz) (Symbolic.Proofs.Keygen.SlotEnv.mem_setupRandomsAtN_of_at? hat)
  have hγ_5 : gamma interp (realOpaqueSem interp) g' (randTerm 5 32) = keygenIkSec ks.coinsB := by
    rw [gamma_randTerm_pos _ _ _ 5 32 (by decide), hσ_setup 5 32 hlay.rnd_ikB, hfresh.2.1]
  have hγ_10 : gamma interp (realOpaqueSem interp) g' (randTerm 10 32) = keygenSpkSec ks.coinsB := by
    rw [gamma_randTerm_pos _ _ _ 10 32 (by decide), hσ_setup 10 32 hlay.rnd_spkB, hfresh.2.2.1]
  have hγ_11 : gamma interp (realOpaqueSem interp) g' (randTerm 11 64) = keygenSpkNonce ks.coinsB := by
    rw [gamma_randTerm_pos _ _ _ 11 64 (by decide), hσ_setup 11 64 hlay.rnd_spkNB, hfresh.2.2.2.1]
  have hγ_spk : gamma interp (realOpaqueSem interp) g' (DY.DiffieHellman.dhPk (randTerm 10 32)) =
      b.spkPub.toList := by
    rw [gamma_dhPk_kg, hγ_10, hspk_b]
  have hγ_spkSig : gamma interp (realOpaqueSem interp) g' (DY.Signature.sign (randTerm 5 32) (randTerm 11 64)
        (encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32)))) =
      b.spkSig.toList := by
    rw [ini_gamma_sign, Symbolic.Swarm.CREF.ini_gamma_encodeEC, hγ_5, hγ_11, hγ_spk, hspk_b, hspkSig_b]; rfl
  have hγ_pq : gamma interp (realOpaqueSem interp) g' (match (generalizing := false) kpkChoice with
         | .inl () => DY.PQKem.kemPk (randTerm 16 64)
         | .inr kid => DY.PQKem.kemPk (randTerm (26 + 10 * (kid - 2)) 64)) = b.kpkPub.toList ∧
      gamma interp (realOpaqueSem interp) g' (match (generalizing := false) kpkChoice with
         | .inl () => DY.Signature.sign (randTerm 5 32) (randTerm 17 64) (encodeKEM (DY.PQKem.kemPk (randTerm 16 64)))
         | .inr kid => DY.Signature.sign (randTerm 5 32) (randTerm (27 + 10 * (kid - 2)) 64)
             (encodeKEM (DY.PQKem.kemPk (randTerm (26 + 10 * (kid - 2)) 64)))) =
        b.kpkSig.toList := by
    cases kpkChoice with
    | inl u =>
      cases u
      have h16 : gamma interp (realOpaqueSem interp) g' (randTerm 16 64) = keygenLrKyberSeed ks.coinsB := by
        rw [gamma_randTerm_pos _ _ _ 16 64 (by decide), hσ_setup 16 64 hlay.rnd_lrB, hfresh.2.2.2.2.1]
      have h17 : gamma interp (realOpaqueSem interp) g' (randTerm 17 64) = keygenLrKyberNonce ks.coinsB := by
        rw [gamma_randTerm_pos _ _ _ 17 64 (by decide), hσ_setup 17 64 hlay.rnd_lrNB, hfresh.2.2.2.2.2.1]
      refine ⟨by rw [gamma_kemPk_kg, h16, hkpk_b.1], ?_⟩
      rw [ini_gamma_sign, Symbolic.Swarm.CREF.ini_gamma_encodeKEM, gamma_kemPk_kg, hγ_5, h17, h16, hkpk_b.2]; rfl
    | inr kid =>
      obtain ⟨hk1, hk2, hkp, hks⟩ := hkpk_b
      have hidx : kid - 2 < ks.nB := by omega
      have hbp := hlay.bob_pairs (kid - 2) hidx
      have hfr := hfresh.2.2.2.2.2.2 (kid - 2) hidx
      have h26 : gamma interp (realOpaqueSem interp) g' (randTerm (26 + 10 * (kid - 2)) 64) =
          keygenOtKyberSeed ks.coinsB (kid - 2) := by
        rw [gamma_randTerm_pos _ _ _ _ 64 (by decide), hσ_setup _ 64 hbp.2.2.2.1, hfr.2.1]
      have h27 : gamma interp (realOpaqueSem interp) g' (randTerm (27 + 10 * (kid - 2)) 64) =
          keygenOtKyberNonce ks.coinsB (kid - 2) := by
        rw [gamma_randTerm_pos _ _ _ _ 64 (by decide), hσ_setup _ 64 hbp.2.2.2.2.1, hfr.2.2]
      refine ⟨by rw [gamma_kemPk_kg, h26, hkp], ?_⟩
      rw [ini_gamma_sign, Symbolic.Swarm.CREF.ini_gamma_encodeKEM, gamma_kemPk_kg, hγ_5, h27, h26, hks]; rfl
  have hev_inp : ev.input = bundleBlob (publicBundleOf b) := runInputKg_of_bundle_eq hcmd hb_eq
  have hrm : RunMatchesKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g' tr s ev v_new
      (finalInitIdsKg evs) (activeBobBaseKeyKg ks evs) := by
    refine ⟨rfl, by simp [s, ev, runEventOfKg, Step.party?, hc_party],
      by simp [s, ev, runEventOfKg, FitsCmdKg, hcmd], rfl, hs_ok, ⟨[], rfl⟩, rfl,
      ⟨.recv, received tr ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList), .bundle, none⟩,
      (rngEntry (randTerm tr.length 32) :: kyberCoinEntries (randTerm (tr.length + 1) 32) ++
        [{ rngEntry (randTerm (tr.length + 2) 32) with anchor := some (tr.length + 5) }]),
      [], by rw [hv_new_eq, List.append_nil], ?_, ?_, ?_, trivial, fun _ _ => trivial⟩
    · refine ⟨by simp [inputKindKg, ev, runEventOfKg, hcmd], ?_⟩
      dsimp only
      rw [hev_inp, hrecv_eq]
      obtain ⟨hsp_sl, hss_sl, hkp_sl, hks_sl, hopk_sl⟩ := bundleBlob_publicBundleOf_slices b
      have hlen_bl := bundleBlob_publicBundleOf_length b
      have hcore : BundleSignedKeysMatchKg interp (realOpaqueSem interp) g' (bundleBlob (publicBundleOf b))
          (DY.DiffieHellman.dhPk (randTerm 10 32))
          (DY.Signature.sign (randTerm 5 32) (randTerm 11 64) (encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32))))
          (match (generalizing := false) kpkChoice with
           | .inl () => DY.PQKem.kemPk (randTerm 16 64)
           | .inr kid => DY.PQKem.kemPk (randTerm (26 + 10 * (kid - 2)) 64))
          (match (generalizing := false) kpkChoice with
           | .inl () => DY.Signature.sign (randTerm 5 32) (randTerm 17 64)
               (encodeKEM (DY.PQKem.kemPk (randTerm 16 64)))
           | .inr kid => DY.Signature.sign (randTerm 5 32) (randTerm (27 + 10 * (kid - 2)) 64)
               (encodeKEM (DY.PQKem.kemPk (randTerm (26 + 10 * (kid - 2)) 64)))) := by
        refine ⟨hlen_bl, ?_, ?_, ?_, ?_⟩
        · rw [hsp_sl, hγ_spk]; rfl
        · rw [hss_sl, hγ_spkSig]
        · rw [hkp_sl, hγ_pq.1]; rfl
        · rw [hks_sl, hγ_pq.2]
      cases opkChoice with
      | none =>
        rw [hopk_b] at hopk_sl
        exact ⟨hcore, hopk_sl⟩
      | some oid =>
        obtain ⟨ho1, ho2, okVec, hopk_eq, hok_list⟩ := hopk_b
        rw [hopk_eq] at hopk_sl
        have hidx : oid - 1 < ks.nB := by omega
        have hbp := hlay.bob_pairs (oid - 1) hidx
        have hfr := hfresh.2.2.2.2.2.2 (oid - 1) hidx
        have hγ_opk : gamma interp (realOpaqueSem interp) g'
            (DY.DiffieHellman.dhPk (randTerm (22 + 10 * (oid - 1)) 32)) = okVec.toList := by
          rw [gamma_dhPk_kg, gamma_randTerm_pos _ _ _ _ 32 (by decide), hσ_setup _ 32 hbp.1, hfr.1, hok_list]
        refine ⟨hcore, hopk_sl.1, ?_⟩
        rw [hopk_sl.2, hγ_opk]; rfl
    · have hev_coins : ev.coins = tVec.toList := hcoins
      rw [hev_coins]
      exact drawsMatchKeygen_aliceStart_initGhostKg tVec
    · unfold OutputsMatchKeygen
      simp [ev, runEventOfKg, hcmd]
  have hm_pre' : MatchesEventsKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g'
      (setupTraceN ks) ss evs vis :=
    matchesEventsAtKeygen_congr_of_stampsLt hga htr_lt hvis_lt hE.2.2.2.2
  have hm' : MatchesEventsKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g'
      (setupTraceN ks) (ss ++ [s]) (evs ++ [.run ev]) (vis ++ v_new) := by
    have hsnoc := matchesEventsAtKeygen_snoc_run1 (pre := []) (fun _ hx => nomatch hx) hm_pre' hrm
    simpa only [List.nil_append] using hsnoc
  have hnrc_pre' : ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g' ss evs :=
    readCollisionKeygen_congr_of_gammaAgree hga hga_rev hE.2.2.2.1 (Nat.le_refl _) htr_lt hnrc
  exact ⟨⟨hE.1, hgs', hgwf', hmw', hm'⟩, not_readCollisionKeygen_snoc_aliceStart hm_pre' hnrc_pre'⟩

/-! ## 6. Top-Level `init` Slot Preservation Theorem (`stepInvKg_alice_init`) -/

private theorem sentBodiesKg_snoc_init (evs : List CliEventKg) {ev : RunEvent}
    {peer : Address} {dir : String} (hcmd : ev.cmd = .init peer dir) :
    sentBodiesKg (evs ++ [.run ev]) = sentBodiesKg evs := by
  rw [Symbolic.Proofs.Keygen.SlotEnv.sentBodiesKg_append]
  cases hex : ev.exit with
  | none => simp [sentBodiesKg, hex]
  | some p =>
    rcases p with ⟨code, out⟩
    cases code <;> simp [sentBodiesKg, hex, hcmd]

/-- Preserves `SlotEnv.StepInvKg` across any guarded post-boot `init <peer> bundle` CLI call
(both exit-0 accepted and exit-≠0 rejected) for arbitrary `0 ≤ nA, nB ≤ 100` and arbitrary
`ValidAddressPair ks.aliceAddr ks.bobAddr`. -/
theorem stepInvKg_alice_init {Rel : Inputs → Option Outcome → Prop} {interp : ExternInterpretation}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {t : CliTurnKg} {evs : List CliEventKg} {accepted : List HwBytes}
    {c : CliCallKg} {peer : Address} {dir : String}
    {i : Inputs} {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
    (hwf : KeygenSetupWF ks) (hcontracts : ExternContractsHoldKeygen interp)
    (hmatch : RealPrimsMatchKg interp) (hmod : KeygenRunMatchesModel Rel)
    (hpost : PostBootCliCorrectFor Rel) (hinv : StepInvKg interp ks kb t evs accepted)
    (hvc : ValidCallKeygen ks kb.rawDirB t c) (hcmd : c.cmd = .init peer dir)
    (hin : InputsForKg c (t.dirs c.party) i) (hrun : Rel i (some (.exited code out files))) :
    StepInvKg interp ks kb (t.after ks c code out files)
      (evs ++ [.run (runEventOfKg c (some (code, out)))]) accepted := by
  obtain ⟨hcoins_len, _, hfiles_bnd, hbo, hvc_cmd⟩ := hvc
  rw [hcmd] at hcoins_len hvc_cmd
  obtain ⟨hc_party, hpeer_eq, hdir_eq, hstdin_eq, hrec_none, kpkChoice, opkChoice, hchoice, hbundle_eq⟩ := hvc_cmd
  obtain ⟨stA, hA⟩ := hinv.dirInv.1
  have hstA_party : stA.party = .A := by simpa [partyTagOf] using hA.party_eq
  have hstA_none : stA.session = none := by
    have hrec := partyInvFor_records_eq hwf hA; rw [hrec_none] at hrec
    cases hs : stA.session with | none => rfl | some _ => rw [hs] at hrec; cases hrec
  obtain ⟨k_lrA, seen_lrA, hklr_eq⟩ : ∃ k seen, stA.kyberLastResort = [(1#32, k, seen)] := by
    have hklr := hA.kyberLastResort_inv; simp only [coinsOfParty, ↓reduceIte] at hklr
    obtain ⟨seen, hklr_eq, _, _⟩ := hklr; exact ⟨_, seen, hklr_eq⟩
  obtain ⟨b, hb_eq, hid_b, hreg_b, hspkId_b, hspk_b, hspkSig_b, hkpk_b, hopk_b⟩ :=
    keygenBoot_bundleFromPublic_fields (kb := kb) hmod hcontracts hmatch hwf kpkChoice opkChoice hchoice
  have hc_bundle_eq : filesOf c.bundle = filesOf ((publicBundleOf b).files bundleDir) := by rw [hbundle_eq, hb_eq]
  obtain ⟨hreg_bfp, hhead_bfp, hbk_bfp⟩ := Symbolic.Proofs.DyWP.FsBootEnv.regularFileList_bundleFromPublic kb.rawDirB kpkChoice opkChoice
  have hreg_bundle : RegularFileList c.bundle := hbundle_eq ▸ hreg_bfp
  have hhead_bundle : ∀ f ∈ c.bundle, (Arm64.normalizePath f.1).head? = some bundleDir := fun f hf => by
    rw [hbundle_eq] at hf; obtain ⟨_, hnm⟩ := hhead_bfp f hf; rw [hnm]; rfl
  obtain ⟨hreg_pb, hhead_pb, hpref_pb⟩ := regularFileList_publicBundleOf b
  let tVec : List.Vector (BitVec 8) initiateTapeLen := ⟨c.coins, hcoins_len⟩
  have hwf_stA := Symbolic.Proofs.DyWP.FsBootEnv.wfPqFor_of_partyInvFor_cap hwf hA (hc_party ▸ hfiles_bnd)
  have hdeq_A : DirReadEquiv (t.dirs ks.alice) (filesOf (encodeDirForAddrs realPEParams ks.aliceAddr ks.bobAddr stA)) := by
    simpa [addrOfPair, peerOfPair] using hA.dir_read_equiv
  have hcmd_A : c.cmd = .init (addrOfParty ks.aliceAddr ks.bobAddr stA.party.other) bundleDir := by
    rw [hcmd, hpeer_eq, hdir_eq]; simp [hstA_party, Party.other, addrOfParty, peerOfPair]
  have hpeer_v : ValidCliAddress (addrOfParty ks.aliceAddr ks.bobAddr stA.party.other) := by
    simp [hstA_party, Party.other, addrOfParty]; exact hwf.2.1.2.1
  have hfs_twin := Symbolic.Proofs.DyWP.FsBootEnv.dirReadEquiv_and_isFsTwin_pqInputsFor_of_inputsForKg
    realPEParams ks.aliceAddr ks.bobAddr (st := stA) (cmd := .init (addrOfParty ks.aliceAddr ks.bobAddr stA.party.other) bundleDir)
    (refExtra := (publicBundleOf b).files bundleDir) (coins := tVec.toList) (stdin := [])
    hpeer_v hklr_eq (by simpa [hstA_party, Party.other, addrOfParty] using hdeq_A) (hc_party ▸ hin) hcmd_A
    (fun _ _ h => by rw [hcmd_A] at h; injection h with _ hd; exact hd.symm)
    hstdin_eq rfl hreg_pb (fun f hf pref hp => hpref_pb f hf pref hp) hreg_bundle hc_bundle_eq
    (fun id => by rw [← hc_bundle_eq, hbundle_eq]; exact hbk_bfp id)
  have hodre := hpost.init ks.aliceAddr ks.bobAddr hwf.2.1 dummyUnreachedPrimsKg stA b tVec
    i code out files hwf_stA hstA_none hfs_twin.2.1 hfs_twin.2.2.1 hfs_twin.2.2.2.1 hfs_twin.2.2.2.2 hrun
  cases hmod_res : pqInitModelFor dummyUnreachedPrimsKg realPEParams stA b tVec with
  | none => rw [hmod_res] at hodre; exact False.elim hodre
  | some res =>
    cases res with
    | none =>
      rw [hmod_res] at hodre; simp only [pqxdhExpectedOutcomeFor, CryptoVerification.SignalSession.observe, pqInitInputsFor] at hodre
      obtain ⟨_, hdeq_rej', hpub_rej'⟩ := Symbolic.Proofs.DyWP.FsBootEnv.scrubDir_after_reject
        realPEParams ks.aliceAddr ks.bobAddr (st := stA) (cmd := .init (addrOfParty ks.aliceAddr ks.bobAddr stA.party.other) bundleDir)
        (refExtra := (publicBundleOf b).files bundleDir) (coins := tVec.toList) (stdin := []) (c₁ := 1)
        hpeer_v hklr_eq (by simpa [hstA_party, Party.other, addrOfParty] using hdeq_A) (hc_party ▸ hin)
        hreg_pb hhead_pb hreg_bundle hhead_bundle hodre
      exact stepInvKg_rejected_run hwf (by have := hodre.1; omega) (Or.inl hc_party) hbo (hc_party ▸ hdeq_rej') (hc_party ▸ hpub_rej') hinv
    | some stOut =>
      rcases stOut with ⟨stA', out'⟩; rw [hmod_res] at hodre; unfold pqxdhExpectedOutcomeFor at hodre
      have hcode0 : code = 0 := hodre.1.symm; subst hcode0
      have hinit_extract : ∃ x gSess, initiateState dummyUnreachedPrimsKg realPEParams stA.party stA.me b tVec = some (x, gSess) ∧
          stA' = { stA with peerId := some ⟨⟨b.idPub⟩⟩, session := some (x, gSess) } ∧ out' = [] := by
        unfold pqInitModelFor pqInitModel at hmod_res
        cases ht : stA.trusts ⟨⟨b.idPub⟩⟩
        · simp [ht] at hmod_res
        · simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmod_res
          cases hi : initiateState dummyUnreachedPrimsKg realPEParams stA.party stA.me b tVec with
          | none => rw [hi] at hmod_res; cases hmod_res
          | some xg => rcases xg with ⟨x, gSess⟩; rw [hi] at hmod_res; rcases Option.some.inj (Option.some.inj hmod_res) with ⟨rfl, rfl⟩; exact ⟨x, gSess, rfl, rfl, rfl⟩
      obtain ⟨x, gSess, hinit, hstA'_eq, hout'_nil⟩ := hinit_extract
      have hout0 : out = [] := hodre.2.1.symm.trans hout'_nil; subst hout0
      have hstA'_party : stA'.party = .A := by rw [hstA'_eq]; exact hstA_party
      have hscrub := Symbolic.Proofs.DyWP.FsBootEnv.scrubDir_after_ok realPEParams ks.aliceAddr ks.bobAddr
        (st := stA) (st' := stA') (cmd := .init (addrOfParty ks.aliceAddr ks.bobAddr stA.party.other) bundleDir)
        (refExtra := (publicBundleOf b).files bundleDir) (coins := tVec.toList) (stdin := []) (expOut := []) (code := 0) (out := [])
        hpeer_v (by rw [hstA'_party, hstA_party]) (by rw [hstA'_eq]; exact hklr_eq)
        (Symbolic.Proofs.DyWP.FsBootEnv.same_paths_of_session_update realPEParams ks.aliceAddr ks.bobAddr stA stA'
          (by rw [hstA'_party, hstA_party])
          (by rw [hstA'_eq]; dsimp only
              have ht : stA.trusts ⟨⟨b.idPub⟩⟩ = true := by unfold pqInitModelFor pqInitModel at hmod_res; cases h : stA.trusts ⟨⟨b.idPub⟩⟩ <;> simp [h] at hmod_res ⊢
              rw [hA.peerId_eq, Symbolic.Proofs.DyWP.FsBootEnv.peerId_eq_of_trusts hA.peerId_eq ht])
          (Or.inl hstA_none) (by rw [hstA'_eq]) (by rw [hstA'_eq]) (by rw [hstA'_eq]) (by rw [hstA'_eq]))
        (hc_party ▸ hin) hreg_pb hhead_pb hreg_bundle hhead_bundle
        (by simpa [hout'_nil, CryptoVerification.SignalSession.observe, pqInitInputsFor] using hodre)
      have hA' : PartyInvFor interp realPEParams ks accepted ks.alice stA' (scrubDir files) :=
        (partyInvFor_of_pqInitModel hA hmod_res (by simpa [addrOfPair, peerOfPair, hstA'_party, Party.other, addrOfParty] using hscrub.2.2.1) hscrub.2.2.2).2
      let t' := t.after ks c 0 [] files; let ev := runEventOfKg c (some (0, []))
      have ht'_dirs_A : t'.dirs ks.alice = scrubDir files := by simp [t', CliTurnKg.after, hc_party]
      have ht'_dirs_other : ∀ p, p ≠ ks.alice → t'.dirs p = t.dirs p := fun p hpa => by simp [t', CliTurnKg.after, hc_party, hpa]
      have ht'_dirs_B := ht'_dirs_other ks.bob hwf.1.symm
      have ht'_bobOff : t'.bobOff = t.bobOff := by
        have hnp : ¬ PreKeyNoMatchKg ks t c := fun h => by rcases h.2.1 with ⟨_, hr⟩; rw [hcmd] at hr; cases hr
        simp [t', CliTurnKg.after, hnp]
      have ht'_sent : t'.sent = t.sent := by simp [t', CliTurnKg.after, hcmd]
      have hA'_t' : PartyInvFor interp realPEParams ks accepted ks.alice stA' (t'.dirs ks.alice) := by rwa [ht'_dirs_A]
      have hrec_A' : t'.records ks ks.alice = some (encodeRecordUnderExtras (fun _ => x) gSess) := by
        rw [partyInvFor_records_eq hwf hA'_t', hstA'_eq]; rfl
      have hrec_other : ∀ p, p ≠ ks.alice → t'.records ks p = t.records ks p := fun p hpa => by unfold CliTurnKg.records; rw [ht'_dirs_other p hpa]
      have hdirInv' : PqDirInvFor interp realPEParams ks t' accepted :=
        ⟨⟨stA', hA'_t'⟩, by rw [ht'_bobOff, ht'_dirs_B]; exact hinv.dirInv.2.1, fun p hpa hpb => by rw [ht'_dirs_other p hpa]; exact hinv.dirInv.2.2 p hpa hpb⟩
      have hcanon_ooo := canonical_and_ooo_of_initiateState (ks := ks) hmatch hinit
      have hooo' : COooAll (t'.records ks) := fun p rec hr => by
        by_cases hpa : p = ks.alice
        · subst hpa; rw [hrec_A', Option.some.injEq] at hr; subst hr; exact hcanon_ooo.2.2.2.2
        · rw [hrec_other p hpa] at hr; exact hinv.oooAll p rec hr
      have hbobActiveBk' : (t'.records ks ks.bob = none → activeBobBaseKeyKg ks (evs ++ [.run ev]) = none) ∧
          (∀ rr : RecordRec, t'.records ks ks.bob = some (recordBytes rr) → activeBobBaseKeyKg ks (evs ++ [.run ev]) = some rr.current.aliceBaseKey) := by
        rw [hrec_other ks.bob hwf.1.symm, activeBobBaseKeyKg_snoc_run]; simp only [nextBobBaseKeyKg, ev, runEventOfKg, hcmd]; exact hinv.bobActiveBk
      have hev_cmd : ev.cmd = .init peer dir := by simp [ev, runEventOfKg, hcmd]
      have hkpk_b' : match (generalizing := false) kpkChoice with
          | .inl () => b.kpkPub.toList = (realOpaqueSem interp).kemPk (keygenLrKyberSeed ks.coinsB) ∧
              b.kpkSig.toList = (realOpaqueSem interp).sign (keygenIkSec ks.coinsB) (keygenLrKyberNonce ks.coinsB) (kyberKey ((realOpaqueSem interp).kemPk (keygenLrKyberSeed ks.coinsB)))
          | .inr kid => 2 ≤ kid ∧ kid ≤ ks.nB + 1 ∧ b.kpkPub.toList = (realOpaqueSem interp).kemPk (keygenOtKyberSeed ks.coinsB (kid - 2)) ∧
              b.kpkSig.toList = (realOpaqueSem interp).sign (keygenIkSec ks.coinsB) (keygenOtKyberNonce ks.coinsB (kid - 2)) (kyberKey ((realOpaqueSem interp).kemPk (keygenOtKyberSeed ks.coinsB (kid - 2)))) := by
        cases kpkChoice with | inl u => cases u; exact ⟨hkpk_b.2.1, hkpk_b.2.2⟩ | inr _ => exact ⟨hkpk_b.1, hkpk_b.2.1, hkpk_b.2.2.2.1, hkpk_b.2.2.2.2⟩
      refine ⟨hdirInv', hooo', fun rr hr => hinv.bobKyberNone rr (by rwa [hrec_other ks.bob hwf.1.symm] at hr), hbobActiveBk',
        sendsFitKg_snoc_run_nonSend (fun _ h => by rw [hev_cmd] at h; cases h) hinv.sendsFit,
        by rw [ht'_sent, sentBodiesKg_snoc_init evs hev_cmd]; exact hinv.sentMatch,
        by obtain ⟨g, ss, vis, hE, hnrc⟩ := hinv.witness
           exact ⟨_, _, _, explainsKeygen_snoc_aliceStart (tVec := tVec) hwf hchoice hc_party hcmd rfl hc_bundle_eq hspk_b hspkSig_b hkpk_b' hopk_b hE hnrc⟩, ?_⟩
      intro g ss vis hE hnrc
      obtain ⟨ss₁, pre, s, tail, vis₁, vis₂, rfl, rfl, hE₁, hnrc₁, hpre, htail, hrm⟩ :=
        matchesEventsKeygen_snoc_run1_split (ev := ev) (out := []) rfl hE hnrc
      have hi_pre := stepInvAtKg_of_appendsOnlyEnv
        (by unfold runTraceN; rw [runSteps_append_kg]; exact appendsOnlyEnv_of_all_invisible pre _ hpre)
        rfl (hinv.clean g ss₁ vis₁ hE₁ hnrc₁)
      have hfits : FitsCmdKg s (.init peer dir) := by simpa [ev, runEventOfKg, hcmd] using hrm.2.2.1
      cases s with
      | aliceStart a b' idS regB bh =>
        have ha_eq : a = ks.alice := by have hp := hrm.2.1; simp only [Step.party?, ev, runEventOfKg, hc_party, Option.some.injEq] at hp; exact hp
        have hb'_eq : b' = ks.bob := hrm.2.2.2.1; subst ha_eq; subst hb'_eq
        let tr_pre := runTraceN ks (ss₁ ++ pre)
        have hs_ok := hrm.2.2.2.2.1
        obtain ⟨ikA, ikB, vkB, spk, spkSig, pqpk, pqpkSig, opk, honest,
            hstA_tr, hregB_tr, hspk_tr, hspkSig_tr, hpq_tr, hpqSig_tr, hopk_tr, hnext_tr⟩ := step_aliceStart_ok_inv hs_ok
        have hiniN := setupIniN_of_matchesEventsAtKeygen (setupIniN_setupTraceN ks hwf) (matchesEventsAtKeygen_append_invisible hpre hE₁.2.2.2.2)
        have hlay := setupTraceN_full_layout ks hwf; have hle_pre : setupTraceN ks ≤ tr_pre := runSteps_le_kg (ss₁ ++ pre) (setupTraceN ks)
        have hid4 : idS = 4 := hiniN.1 idS { kind := .identity, sk := ikA } hstA_tr rfl; subst hid4
        have hikA_eq : ikA = randTerm 0 32 := by
          have hcmp := hstA_tr.symm.trans (at?_some_of_le hle_pre hlay.st_ikA)
          injection hcmp with h1; injection h1 with h2; cases h2; rfl
        have hreg6 : regB = 6 := hiniN.2 regB ikB vkB honest ((DY.Trace.EventLoggedAt_eq_1 ..).mp hregB_tr); subst hreg6
        have hikB_eq : ikB = DY.DiffieHellman.dhPk (randTerm 5 32) := by
          have hcmp := ((DY.Trace.EventLoggedAt_eq_1 ..).mp hregB_tr).symm.trans (at?_some_of_le hle_pre hlay.ev_ikB)
          injection hcmp with h1; injection h1 with h2; cases h2; rfl
        subst hikA_eq; subst hikB_eq
        have hreach_pre : tr_pre.Reachable reachability :=
          runSteps_reachable_kg (ss₁ ++ pre) hE.2.2.2.1.2.1 ((stepsWF_append_kg (ss₁ ++ pre) _ _).mp (by simpa [List.append_assoc] using hE.2.2.2.1.2.2.1)).1
        have hfresh := ks_fresh_bob_bundle ks
        have hγ_ikA : gamma interp (realOpaqueSem interp) g (randTerm 0 32) = keygenIkSec ks.coinsA := by
          rw [gamma_randTerm_pos _ _ _ 0 32 (by decide), ghost_sigma_of_setup_rnd hE hlay.rnd_ikA, hfresh.1]
        have hγ_ikB : gamma interp (realOpaqueSem interp) g (DY.DiffieHellman.dhPk (randTerm 5 32)) = pubBytes interp (keygenIkSec ks.coinsB) := by
          rw [gamma_dhPk_kg, gamma_randTerm_pos _ _ _ 5 32 (by decide), ghost_sigma_of_setup_rnd hE hlay.rnd_ikB, hfresh.2.1]
        have hvis₂_eq := hrm.2.2.2.2.2.2.1.trans (stepView_aliceStart_of_next hs_ok hnext_tr)
        obtain ⟨inp, drs, outs, hvis_split, hinp_m, hdrs_m, houts_m, _, _⟩ := hrm.2.2.2.2.2.2.2
        have houts_nil : outs = [] := by unfold OutputsMatchKeygen at houts_m; simpa [ev, runEventOfKg, hcmd] using houts_m
        subst houts_nil; rw [List.append_nil, hvis₂_eq] at hvis_split
        rcases List.cons.inj hvis_split with ⟨rfl, rfl⟩
        have hrecv_list : received (runTraceN ks (ss₁ ++ pre)) ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList) = [spk, spkSig, pqpk, pqpkSig] ++ opk.toList := by
          unfold received; rw [List.filterMap_append]
          have h1 : ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig].filterMap (runTraceN ks (ss₁ ++ pre)).getMessageSentAt) = [spk, spkSig, pqpk, pqpkSig] := by
            simp [getMessageSentAt_of_netMsgAt hspk_tr, getMessageSentAt_of_netMsgAt hspkSig_tr,
                  getMessageSentAt_of_netMsgAt hpq_tr, getMessageSentAt_of_netMsgAt hpqSig_tr]
          have h2 : (bh.opk.toList.filterMap (runTraceN ks (ss₁ ++ pre)).getMessageSentAt) = opk.toList := by
            rcases hopk_tr with ⟨hbh_n, hopk_n⟩ | ⟨_, _, hbh_s, hopk_s, hnet_u⟩
            · rw [hbh_n, hopk_n]; rfl
            · rw [hbh_s, hopk_s]; simp [getMessageSentAt_of_netMsgAt hnet_u]
          rw [h1, h2]
        have hev_inp : ev.input = bundleBlob (publicBundleOf b) := runInputKg_of_bundle_eq hcmd hc_bundle_eq
        have hbundle_m : PreKeyBundleLayoutMatchesKg interp (realOpaqueSem interp) g (bundleBlob (publicBundleOf b)) ([spk, spkSig, pqpk, pqpkSig] ++ opk.toList) := by
          have hm := hinp_m.2; dsimp only at hm; rwa [hev_inp, hrecv_list] at hm
        obtain ⟨hsp_sl, _, hkp_sl, _, hopk_sl⟩ := bundleBlob_publicBundleOf_slices b
        have hγ_bundle : gamma interp (realOpaqueSem interp) g spk = b.spkPub.toList ∧
            gamma interp (realOpaqueSem interp) g pqpk = b.kpkPub.toList ∧
            opk.map (gamma interp (realOpaqueSem interp) g) = b.opk.map (fun p => p.2.toList) := by
          cases hopk_eq : opk with
          | none =>
            rw [hopk_eq] at hbundle_m; simp only [Option.toList_none, List.append_nil] at hbundle_m
            obtain ⟨⟨_, hspk_m, _, hpq_m, _⟩, hhas0⟩ := hbundle_m
            refine ⟨by rw [hsp_sl] at hspk_m; exact (List.cons.inj hspk_m).2.symm, by rw [hkp_sl] at hpq_m; exact (List.cons.inj hpq_m).2.symm, ?_⟩
            cases hb_o : b.opk with | none => rfl | some _ => rw [hb_o] at hopk_sl; rw [hopk_sl.1] at hhas0; cases hhas0
          | some u =>
            rw [hopk_eq] at hbundle_m; simp only [Option.toList_some] at hbundle_m
            obtain ⟨⟨_, hspk_m, _, hpq_m, _⟩, hhas1, hopk_m⟩ := hbundle_m
            refine ⟨by rw [hsp_sl] at hspk_m; exact (List.cons.inj hspk_m).2.symm, by rw [hkp_sl] at hpq_m; exact (List.cons.inj hpq_m).2.symm, ?_⟩
            cases hb_o : b.opk with
            | none => rw [hb_o] at hopk_sl; rw [hopk_sl] at hhas1; cases hhas1
            | some ik => rcases ik with ⟨_, ok⟩; rw [hb_o] at hopk_sl; rw [hopk_sl.2] at hopk_m; simp only [Option.map_some, Option.some.injEq]; exact (List.cons.inj hopk_m).2.symm
        have hdraws_pin := aliceStart_draws_pin (tVec := tVec)
          (by dsimp only [tr_pre]; change DrawsMatchKeygen _ _ _ _ _ _ c.coins; simpa [ev, runEventOfKg] using hdrs_m)
          (hE.2.2.1.1 (rngEntry (randTerm tr_pre.length 32))
            (List.mem_append_right _ (by rw [hvis₂_eq]; simp [tr_pre])) rfl tr_pre.length 32 (by decide) (by simp [rngEntry]))
          (hE.2.2.1.1 { rngEntry (randTerm (tr_pre.length + 2) 32) with anchor := some (tr_pre.length + 5) }
            (List.mem_append_right _ (by rw [hvis₂_eq]; simp [tr_pre])) rfl (tr_pre.length + 2) 32 (by decide) (by simp [rngEntry]))
        have hi_mid := stepInvAtKg_snoc_aliceStart (evs := evs) (ev := ev) (t := t) (t' := t')
          (ss_pre := ss₁ ++ pre) (idS := 4) (regB := 6) (bh := bh) (stA := stA) (dA := t.dirs ks.alice)
          (X := dummyUnreachedPrimsKg) (b := b) (tVec := tVec) (x := x) (gSess := gSess) (spk := spk) (pqpk := pqpk) (opk := opk)
          hwf hcontracts hmatch hreach_pre hA hid_b hspk_b hinit hev_cmd rfl hev_inp hrec_A' hrec_other ht'_dirs_B ht'_bobOff
          ht'_sent hnext_tr hγ_ikA hγ_ikB hγ_bundle.1 hγ_bundle.2.1 hγ_bundle.2.2 hdraws_pin.1 hdraws_pin.2.1 hdraws_pin.2.2 hi_pre
        have happ_tail : AppendsOnlyEnv (runTraceN ks ((ss₁ ++ pre) ++ [Step.aliceStart ks.alice ks.bob 4 6 bh]))
            (runTraceN ks (ss₁ ++ pre ++ Step.aliceStart ks.alice ks.bob 4 6 bh :: tail)) := by
          rw [show ss₁ ++ pre ++ Step.aliceStart ks.alice ks.bob 4 6 bh :: tail = ((ss₁ ++ pre) ++ [Step.aliceStart ks.alice ks.bob 4 6 bh]) ++ tail by simp [List.append_assoc]]
          conv_rhs => unfold runTraceN; rw [runSteps_append_kg]
          exact appendsOnlyEnv_of_all_invisible tail _ htail
        exact stepInvAtKg_of_appendsOnlyEnv happ_tail rfl hi_mid
      | _ => exact False.elim hfits

end Symbolic.Proofs.Keygen.SlotInit
