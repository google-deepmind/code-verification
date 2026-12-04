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

/-! ## 1. `FsReadEquiv`, `InputsFsValid`, `PartyInvFor`, and `scrubDir` Bridges -/

private def dummyUnreachedPrimsKg : UnreachedPqxdhPrimitives where
  sigPkGen _ := []
  sigSign _ _ _ := []
  scalarMul _ _ := []
  scalarAdd _ _ := []
  kemKeyGen _ := ([], [])
  pow8 _ := []
  isValidDhTriple _ _ _ := false

private theorem inputsFsValid_of_inputsForKg {c : CliCallKg} {d : DirectorySnapshot} {i : Inputs}
    (hcmd : ∃ peer dir, c.cmd = .init peer dir ∧ dir = bundleDir)
    (hin : InputsForKg c d i) : InputsFsValid i := by
  obtain ⟨peer, dir, hcmd_eq, rfl⟩ := hcmd
  refine ⟨?_, ?_⟩
  · rw [hin.2.1, hcmd_eq]; dsimp only; decide
  · rw [List.any_eq_false]
    intro f hf
    obtain ⟨_, _, hls, hdd, hsz⟩ := hin.2.2.2.2 f hf
    simp [hls, hdd, hsz]

/-! ### `initFsState` entry characterization (`files` vs `dirs` + max-depth lemma) -/

private theorem foldl_setEntry_dir_entries (fs : FsState) (ps : List FsPath) (q : FsPath) :
    (ps.foldl (fun acc pref => acc.setEntry pref (some .dir)) fs).entries q =
      if q ∈ ps then some .dir else fs.entries q := by
  induction ps generalizing fs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih]
    by_cases hmem : q ∈ ps
    · simp [hmem]
    · simp only [hmem, or_false, ↓reduceIte, FsState.setEntry]
      by_cases hqp : q = p <;> simp [hqp]

private theorem withDirs_entries (dirs : List String) (q : FsPath) :
    (dirs.foldl (fun fs d => (FsPath.nonEmptyPrefixes (Arm64.normalizePath d)).foldl
        (fun acc pref => acc.setEntry pref (some .dir)) fs) ({} : FsState)).entries q =
      if q.isEmpty then some .dir
      else if ∃ d ∈ dirs, q ∈ FsPath.nonEmptyPrefixes (Arm64.normalizePath d) then some .dir
      else none := by
  have hgen : ∀ (ds : List String) (fs : FsState),
      (ds.foldl (fun fs d => (FsPath.nonEmptyPrefixes (Arm64.normalizePath d)).foldl
          (fun acc pref => acc.setEntry pref (some .dir)) fs) fs).entries q =
        if ∃ d ∈ ds, q ∈ FsPath.nonEmptyPrefixes (Arm64.normalizePath d) then some .dir
        else fs.entries q := by
    intro ds
    induction ds with
    | nil => intro fs; simp
    | cons d ds ih =>
      intro fs
      simp only [List.foldl_cons]
      rw [ih, foldl_setEntry_dir_entries]
      by_cases hrest : ∃ d' ∈ ds, q ∈ FsPath.nonEmptyPrefixes (Arm64.normalizePath d')
      · have h1 : ∃ d' ∈ d :: ds, q ∈ FsPath.nonEmptyPrefixes (Arm64.normalizePath d') := by
          obtain ⟨d', hd', hq⟩ := hrest; exact ⟨d', List.mem_cons_of_mem _ hd', hq⟩
        simp only [hrest, h1, ↓reduceIte]
      · by_cases hd : q ∈ FsPath.nonEmptyPrefixes (Arm64.normalizePath d)
        · have h1 : ∃ d' ∈ d :: ds, q ∈ FsPath.nonEmptyPrefixes (Arm64.normalizePath d') :=
            ⟨d, List.mem_cons_self .., hd⟩
          simp only [hrest, hd, h1, ↓reduceIte]
        · have h1 : ¬ ∃ d' ∈ d :: ds, q ∈ FsPath.nonEmptyPrefixes (Arm64.normalizePath d') := by
            rintro ⟨d', hd', hq⟩
            rcases List.mem_cons.mp hd' with rfl | hd'
            · exact hd hq
            · exact hrest ⟨d', hd', hq⟩
          simp only [hrest, hd, h1, ↓reduceIte]
  rw [hgen dirs ({} : FsState)]
  by_cases hemp : q.isEmpty
  · have hq : q = [] := by cases q <;> simp_all
    subst hq
    simp only [List.isEmpty_nil, ↓reduceIte]
    split_ifs <;> rfl
  · simp [hemp]

private def stepFileFs (fs : FsState) (f : String × HwBytes) : FsState :=
  let withAnc := ((FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast).foldl
    (fun acc pref => acc.setEntry pref (some .dir)) fs
  withAnc.setFile f.1 (some (.file f.2))

private theorem setEntry_entries_kg (fs : FsState) (p : FsPath) (v : Option FsEntry) (q : FsPath) :
    (fs.setEntry p v).entries q = if q = p then v else fs.entries q := by
  unfold FsState.setEntry
  by_cases h : q = p <;> simp [h]

private theorem stepFileFs_entries (fs : FsState) (f : String × HwBytes) (q : FsPath) :
    (stepFileFs fs f).entries q =
      if q = Arm64.normalizePath f.1 then some (.file f.2)
      else if q ∈ (FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast then some .dir
      else fs.entries q := by
  unfold stepFileFs FsState.setFile
  rw [setEntry_entries_kg, foldl_setEntry_dir_entries]

private theorem initFsState_entries_eq (inp : ProcessInputs) (q : FsPath) :
    (initFsState inp).entries q =
      (inp.files.foldl stepFileFs
        (inp.dirs.foldl (fun fs d => (FsPath.nonEmptyPrefixes (Arm64.normalizePath d)).foldl
          (fun acc pref => acc.setEntry pref (some .dir)) fs) ({} : FsState))).entries q := by
  rfl

private theorem foldl_stepFileFs_file_iff (files : List (String × HwBytes)) (fs₁ fs₂ : FsState)
    (hfs : ∀ q bs, fs₁.entries q = some (.file bs) ↔ fs₂.entries q = some (.file bs))
    (q : FsPath) (bs : HwBytes) :
    (files.foldl stepFileFs fs₁).entries q = some (.file bs) ↔
      (files.foldl stepFileFs fs₂).entries q = some (.file bs) := by
  induction files generalizing fs₁ fs₂ with
  | nil => exact hfs q bs
  | cons f fs ih =>
    simp only [List.foldl_cons]
    apply ih
    intro q' bs'
    rw [stepFileFs_entries, stepFileFs_entries]
    by_cases hq : q' = Arm64.normalizePath f.1
    · simp [hq]
    · simp only [hq, ↓reduceIte]
      by_cases hmem : q' ∈ (FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast
      · simp [hmem]
      · simp [hmem, hfs]

private theorem initFsState_file_iff_filesOf (inp : ProcessInputs) {p : String}
    (hns : Arm64.normalizePath p ∉ stdioPaths.map Arm64.normalizePath) (bs : HwBytes) :
    (initFsState inp).files p = some (.file bs) ↔ filesOf inp.files p = some bs := by
  unfold FsState.files FsState.getEntry filesOf fsView
  simp only [hns, ↓reduceIte, FsState.files, FsState.getEntry]
  by_cases hemp : (Arm64.normalizePath p).isEmpty
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    have hiff := foldl_stepFileFs_file_iff inp.files
      (inp.dirs.foldl (fun fs d => (FsPath.nonEmptyPrefixes (Arm64.normalizePath d)).foldl
        (fun acc pref => acc.setEntry pref (some .dir)) fs) ({} : FsState))
      (({} : FsState))
      (fun q bs' => by
        rw [withDirs_entries]
        split_ifs <;> simp)
      (Arm64.normalizePath p) bs
    rw [initFsState_entries_eq, initFsState_entries_eq]
    dsimp only [List.foldl_nil] at hiff ⊢
    constructor
    · intro h; rw [hiff.mp h]
    · intro h
      cases hget : (inp.files.foldl stepFileFs ({} : FsState)).entries (Arm64.normalizePath p) with
      | none => rw [hget] at h; cases h
      | some e =>
        cases e with
        | dir => rw [hget] at h; cases h
        | file bs' =>
          rw [hget] at h; injection h with hbs; subst hbs
          exact hiff.mpr hget

private theorem foldl_stepFileFs_nonNone_iff (files : List (String × HwBytes)) (fs : FsState)
    (q : FsPath) :
    (files.foldl stepFileFs fs).entries q ≠ none ↔
      fs.entries q ≠ none ∨
      (∃ f ∈ files, q = Arm64.normalizePath f.1 ∨
        q ∈ (FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast) := by
  induction files generalizing fs with
  | nil => simp
  | cons f fs ih =>
    simp only [List.foldl_cons]
    rw [ih]
    have hstep : (stepFileFs fs f).entries q ≠ none ↔
        fs.entries q ≠ none ∨ q = Arm64.normalizePath f.1 ∨
          q ∈ (FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast := by
      rw [stepFileFs_entries]
      by_cases hq : q = Arm64.normalizePath f.1
      · simp [hq]
      · simp only [hq, ↓reduceIte, false_or]
        by_cases hmem : q ∈ (FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast
        · simp [hmem]
        · simp [hmem]
    rw [hstep]
    constructor
    · rintro ((hfs | hq | hmem) | ⟨g, hg, hgm⟩)
      · exact Or.inl hfs
      · exact Or.inr ⟨f, List.mem_cons_self .., Or.inl hq⟩
      · exact Or.inr ⟨f, List.mem_cons_self .., Or.inr hmem⟩
      · exact Or.inr ⟨g, List.mem_cons_of_mem _ hg, hgm⟩
    · rintro (hfs | ⟨g, hg, hgm⟩)
      · exact Or.inl (Or.inl hfs)
      · rcases List.mem_cons.mp hg with rfl | hg
        · rcases hgm with hq | hmem
          · exact Or.inl (Or.inr (Or.inl hq))
          · exact Or.inl (Or.inr (Or.inr hmem))
        · exact Or.inr ⟨g, hg, hgm⟩

private theorem foldl_stepFileFs_dir_implies (files : List (String × HwBytes)) (fs : FsState)
    (q : FsPath)
    (hdir : (files.foldl stepFileFs fs).entries q = some .dir) :
    fs.entries q = some .dir ∨
      ∃ f ∈ files, q ∈ (FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast := by
  induction files generalizing fs with
  | nil => exact Or.inl hdir
  | cons f fs ih =>
    simp only [List.foldl_cons] at hdir
    rcases ih (stepFileFs fs f) hdir with hstep | ⟨g, hg, hgm⟩
    · rw [stepFileFs_entries] at hstep
      by_cases hq : q = Arm64.normalizePath f.1
      · simp [hq] at hstep
      · simp only [hq, ↓reduceIte] at hstep
        by_cases hmem : q ∈ (FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast
        · exact Or.inr ⟨f, List.mem_cons_self .., hmem⟩
        · simp only [hmem, ↓reduceIte] at hstep
          exact Or.inl hstep
    · exact Or.inr ⟨g, List.mem_cons_of_mem _ hg, hgm⟩

private theorem initFsState_dir_iff (inp : ProcessInputs) {q : FsPath} (hne : q ≠ []) :
    (initFsState inp).entries q = some .dir ↔
      (∀ bs, (initFsState inp).entries q ≠ some (.file bs)) ∧
      ((∃ d ∈ inp.dirs, q ∈ FsPath.nonEmptyPrefixes (Arm64.normalizePath d)) ∨
       (∃ f ∈ inp.files, q ∈ (FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast)) := by
  have hemp : q.isEmpty = false := by cases q with | nil => exact absurd rfl hne | cons _ _ => rfl
  constructor
  · intro hdir
    refine ⟨(fun bs h => by rw [hdir] at h; cases h), ?_⟩
    rw [initFsState_entries_eq] at hdir
    rcases foldl_stepFileFs_dir_implies inp.files _ q hdir with hd | hf
    · rw [withDirs_entries] at hd
      simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hd
      split_ifs at hd with h
      exact Or.inl h
    · exact Or.inr hf
  · rintro ⟨hnofile, hdir_or_anc⟩
    have hnn : (initFsState inp).entries q ≠ none := by
      rw [initFsState_entries_eq, foldl_stepFileFs_nonNone_iff]
      rcases hdir_or_anc with hd | ⟨f, hf, hmem⟩
      · left
        rw [withDirs_entries]
        simp [hemp, hd]
      · exact Or.inr ⟨f, hf, Or.inr hmem⟩
    cases hget : (initFsState inp).entries q with
    | none => exact absurd hget hnn
    | some e =>
      cases e with
      | dir => rfl
      | file bs => exact absurd hget (hnofile bs)

private theorem mem_nonEmptyPrefixes_iff : ∀ (p q : FsPath),
    q ∈ FsPath.nonEmptyPrefixes p ↔ q ≠ [] ∧ q <+: p
  | [], q => by
    simp only [FsPath.nonEmptyPrefixes, List.not_mem_nil, false_iff, not_and]
    intro hne hp
    exact hne (List.prefix_nil.mp hp)
  | s :: rest, q => by
    simp only [FsPath.nonEmptyPrefixes, List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | ⟨q', hq', rfl⟩)
      · exact ⟨by simp, ⟨rest, rfl⟩⟩
      · obtain ⟨_, hp'⟩ := (mem_nonEmptyPrefixes_iff rest q').mp hq'
        exact ⟨by simp, List.cons_prefix_cons.mpr ⟨rfl, hp'⟩⟩
    · rintro ⟨hne, hp⟩
      cases q with
      | nil => exact absurd rfl hne
      | cons a tl =>
        obtain ⟨rfl, htl⟩ := List.cons_prefix_cons.mp hp
        cases tl with
        | nil => exact Or.inl rfl
        | cons b tl' =>
          exact Or.inr ⟨b :: tl', (mem_nonEmptyPrefixes_iff rest (b :: tl')).mpr ⟨by simp, htl⟩, rfl⟩

private theorem nonEmptyPrefixes_length : ∀ (p : FsPath),
    (FsPath.nonEmptyPrefixes p).length = p.length
  | [] => rfl
  | _ :: rest => by simp [FsPath.nonEmptyPrefixes, nonEmptyPrefixes_length rest]

private theorem nonEmptyPrefixes_getLast : ∀ (p : FsPath) (hp : FsPath.nonEmptyPrefixes p ≠ []),
    (FsPath.nonEmptyPrefixes p).getLast hp = p
  | [], hp => absurd rfl hp
  | [s], _ => rfl
  | s :: a :: rest, _ => by
    have hne : FsPath.nonEmptyPrefixes (a :: rest) ≠ [] := by simp [FsPath.nonEmptyPrefixes]
    have hne_map : (FsPath.nonEmptyPrefixes (a :: rest)).map (s :: ·) ≠ [] := by simp [hne]
    have heq : FsPath.nonEmptyPrefixes (s :: a :: rest) =
        [s] :: (FsPath.nonEmptyPrefixes (a :: rest)).map (s :: ·) := rfl
    have hgl : ([s] :: (FsPath.nonEmptyPrefixes (a :: rest)).map (s :: ·)).getLast (by simp) =
        s :: a :: rest := by
      rw [List.getLast_cons hne_map, List.getLast_map, nonEmptyPrefixes_getLast (a :: rest) hne]
    simpa only [heq] using hgl

private theorem nonEmptyPrefixes_nodup : ∀ (p : FsPath), (FsPath.nonEmptyPrefixes p).Nodup
  | [] => List.nodup_nil
  | s :: rest => by
    simp only [FsPath.nonEmptyPrefixes, List.nodup_cons]
    refine ⟨?_, (nonEmptyPrefixes_nodup rest).map (fun _ _ h => (List.cons.inj h).2)⟩
    intro hmem
    obtain ⟨q', hq', heq⟩ := List.mem_map.mp hmem
    have hq_ne := ((mem_nonEmptyPrefixes_iff rest q').mp hq').1
    injection heq with _ hnil
    exact hq_ne hnil

private theorem mem_dropLast_nonEmptyPrefixes_iff (p q : FsPath) :
    q ∈ (FsPath.nonEmptyPrefixes p).dropLast ↔ q ≠ [] ∧ q <+: p ∧ q.length < p.length := by
  by_cases hne : FsPath.nonEmptyPrefixes p = []
  · have hp : p = [] := by
      cases p with
      | nil => rfl
      | cons _ _ => simp [FsPath.nonEmptyPrefixes] at hne
    subst hp; simp [FsPath.nonEmptyPrefixes]
  · have hsplit : FsPath.nonEmptyPrefixes p =
        (FsPath.nonEmptyPrefixes p).dropLast ++ [(FsPath.nonEmptyPrefixes p).getLast hne] :=
      (List.dropLast_append_getLast hne).symm
    have hnd := nonEmptyPrefixes_nodup p
    rw [nonEmptyPrefixes_getLast p hne] at hsplit
    rw [hsplit, List.nodup_append] at hnd
    constructor
    · intro hm
      have hm_all : q ∈ FsPath.nonEmptyPrefixes p := by rw [hsplit]; exact List.mem_append_left _ hm
      obtain ⟨hq_ne, hpref⟩ := (mem_nonEmptyPrefixes_iff p q).mp hm_all
      have hq_neq : q ≠ p := fun h => hnd.2.2 q hm p (by simp) h
      have hle : q.length ≤ p.length := List.IsPrefix.length_le hpref
      have hlt : q.length < p.length := by
        rcases Nat.lt_or_eq_of_le hle with h | h
        · exact h
        · obtain ⟨suf, hsuf⟩ := hpref
          have hs0 : suf = [] := by
            have := congrArg List.length hsuf; simp only [List.length_append] at this
            exact List.eq_nil_of_length_eq_zero (by omega)
          subst hs0; simp at hsuf; exact absurd hsuf hq_neq
      exact ⟨hq_ne, hpref, hlt⟩
    · rintro ⟨hq_ne, hpref, hlt⟩
      have hm_all : q ∈ FsPath.nonEmptyPrefixes p := (mem_nonEmptyPrefixes_iff p q).mpr ⟨hq_ne, hpref⟩
      rw [hsplit, List.mem_append, List.mem_singleton] at hm_all
      rcases hm_all with hm | rfl
      · exact hm
      · omega

private theorem foldl_stepFileFs_file_stays (files : List (String × HwBytes)) (fs : FsState)
    {q : FsPath} {bs : HwBytes} (hcur : fs.entries q = some (.file bs))
    (hno : ∀ f ∈ files, q ∉ (FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast) :
    ∃ bs', (files.foldl stepFileFs fs).entries q = some (.file bs') := by
  induction files generalizing fs bs with
  | nil => exact ⟨bs, hcur⟩
  | cons f files ih =>
    simp only [List.foldl_cons]
    have hnot_f : q ∉ (FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast :=
      hno f (List.mem_cons_self ..)
    have hstep : ∃ bs₁, (stepFileFs fs f).entries q = some (.file bs₁) := by
      rw [stepFileFs_entries]
      by_cases hq : q = Arm64.normalizePath f.1
      · exact ⟨f.2, by simp [hq]⟩
      · simp only [hq, hnot_f, ↓reduceIte]
        exact ⟨bs, hcur⟩
    obtain ⟨bs₁, hbs₁⟩ := hstep
    exact ih (stepFileFs fs f) hbs₁ (fun g hg => hno g (List.mem_cons_of_mem _ hg))

private theorem foldl_stepFileFs_mem_stays_file (files : List (String × HwBytes)) (fs : FsState)
    {f : String × HwBytes} (hf : f ∈ files)
    (hno : ∀ g ∈ files,
      Arm64.normalizePath f.1 ∉ (FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast) :
    ∃ bs', (files.foldl stepFileFs fs).entries (Arm64.normalizePath f.1) = some (.file bs') := by
  induction files generalizing fs with
  | nil => cases hf
  | cons a tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hf with rfl | htl
    · have ha : (stepFileFs fs f).entries (Arm64.normalizePath f.1) = some (.file f.2) := by
        rw [stepFileFs_entries]; simp
      exact foldl_stepFileFs_file_stays tl (stepFileFs fs f) ha
        (fun g hg => hno g (List.mem_cons_of_mem _ hg))
    · exact ih (stepFileFs fs a) htl (fun g hg => hno g (List.mem_cons_of_mem _ hg))

private theorem list_exists_max_by {α : Type} (key : α → Nat) :
    ∀ {l : List α}, l ≠ [] → ∃ x ∈ l, ∀ y ∈ l, key y ≤ key x
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, fun y hy => by rw [List.mem_singleton.mp hy]⟩
  | a :: b :: tl, _ => by
    obtain ⟨m, hm, hmax⟩ := list_exists_max_by key (l := b :: tl) (by simp)
    by_cases hle : key m ≤ key a
    · refine ⟨a, List.mem_cons_self .., fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Nat.le_refl _
      · exact Nat.le_trans (hmax y hy) hle
    · refine ⟨m, List.mem_cons_of_mem _ hm, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · exact hmax y hy

private theorem exists_deepest_file_under (inp : ProcessInputs) {q : FsPath}
    (hex : ∃ f ∈ inp.files, q ∈ (FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast) :
    ∃ f ∈ inp.files, ∃ bs,
      q ≠ [] ∧ q <+: Arm64.normalizePath f.1 ∧ q.length < (Arm64.normalizePath f.1).length ∧
      (initFsState inp).entries (Arm64.normalizePath f.1) = some (.file bs) := by
  let S := inp.files.filter fun f =>
    decide (q ∈ (FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast)
  have hS_ne : S ≠ [] := by
    obtain ⟨f, hf, hm⟩ := hex
    intro hnil
    have hmem : f ∈ S := List.mem_filter.mpr ⟨hf, decide_eq_true hm⟩
    rw [hnil] at hmem; cases hmem
  obtain ⟨fm, hfm_S, hfm_max⟩ := list_exists_max_by (fun f : String × HwBytes => (Arm64.normalizePath f.1).length) hS_ne
  obtain ⟨hfm_in, hfm_dec⟩ := List.mem_filter.mp hfm_S
  have hfm_dl := of_decide_eq_true hfm_dec
  obtain ⟨hq_ne, hq_pref, hq_lt⟩ := (mem_dropLast_nonEmptyPrefixes_iff _ _).mp hfm_dl
  have hno_deeper : ∀ g ∈ inp.files,
      Arm64.normalizePath fm.1 ∉ (FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast := by
    intro g hg hdl
    obtain ⟨_, hpref_g, hlt_g⟩ := (mem_dropLast_nonEmptyPrefixes_iff _ _).mp hdl
    have hg_dl : q ∈ (FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast :=
      (mem_dropLast_nonEmptyPrefixes_iff _ _).mpr ⟨hq_ne, hq_pref.trans hpref_g, Nat.lt_trans hq_lt hlt_g⟩
    have hg_S : g ∈ S := List.mem_filter.mpr ⟨hg, decide_eq_true hg_dl⟩
    have hle := hfm_max g hg_S
    omega
  obtain ⟨bs, hbs⟩ := foldl_stepFileFs_mem_stays_file inp.files _ hfm_in hno_deeper
  exact ⟨fm, hfm_in, bs, hq_ne, hq_pref, hq_lt, hbs⟩

private theorem head?_eq_of_nonEmpty_prefix {a b : FsPath} (ha : a ≠ []) (hp : a <+: b) :
    a.head? = b.head? := by
  obtain ⟨suf, rfl⟩ := hp
  cases a with
  | nil => exact absurd rfl ha
  | cons x tl => rfl

private theorem isPublicPath_eq_of_nonEmpty_prefix {p₁ p₂ : String}
    (hne : Arm64.normalizePath p₁ ≠ []) (hp : Arm64.normalizePath p₁ <+: Arm64.normalizePath p₂) :
    isPublicPath p₁ = isPublicPath p₂ := by
  unfold isPublicPath
  obtain ⟨suf, hsuf⟩ := hp
  cases h1 : Arm64.normalizePath p₁ with
  | nil => exact absurd h1 hne
  | cons x tl =>
    rw [h1] at hsuf
    rw [← hsuf, List.cons_append]
    by_cases hx : x = "public"
    · subst hx; rfl
    · simp [hx]

private theorem normalizePath_baseKeysFile (i : BitVec 32) :
    Arm64.normalizePath (baseKeysFile i) =
      ["last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys"] := by
  unfold baseKeysFile
  exact normalizePath_dir_nat_suf (d := "last-resort-kyber-pre-keys") (suf := ".base-keys")
    i.toNat (by decide) (by decide) (by decide) (by decide)

private theorem normalizePath_dir_nat_kg {d : String} (n : Nat)
    (hd_sl : '/' ∉ d.toList) (hd_emp : d.isEmpty = false) (hd_dot : (d != ".") = true) :
    Arm64.normalizePath (d ++ "/" ++ toString n) = [d, toString n] := by
  have h := normalizePath_dir_nat_suf (d := d) (suf := "") n hd_sl hd_emp hd_dot (by decide)
  simpa using h

private theorem normalizePath_stdioPaths :
    stdioPaths.map Arm64.normalizePath = [["<stdin>"], ["<stdout>"], ["<stderr>"]] := by decide

private theorem not_mem_stdio_of_len_ge_2 {p : String} (h : 2 ≤ (Arm64.normalizePath p).length) :
    Arm64.normalizePath p ∉ stdioPaths.map Arm64.normalizePath := by
  rw [normalizePath_stdioPaths]
  intro hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm | hm | hm <;> (rw [hm] at h; simp at h)

private theorem not_mem_stdioPaths_of_norm {p : String}
    (h : Arm64.normalizePath p ∉ stdioPaths.map Arm64.normalizePath) : p ∉ stdioPaths :=
  fun hp => h (List.mem_map_of_mem hp)

private theorem regularFileList_encodeDirFor (W : PEParams) (aA aB : Address)
    (hA : ValidCliAddress aA) (hB : ValidCliAddress aB) (st : PqParty) :
    RegularFileList (encodeDirFor W aA aB st) := by
  have hpeer : ValidCliAddress (addrOfParty aA aB st.party.other) := by
    cases st.party with
    | A => exact hB
    | B => exact hA
  intro f hf
  unfold encodeDirFor at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatten, or_assoc] at hf
  rcases hf with rfl | rfl | rfl | hf | hf | hf | hf | hf | hf
  · exact regularFile_root (by decide) (by decide) (by decide) (by decide) _ (List.mem_singleton.mpr rfl)
  · exact regularFile_root (by decide) (by decide) (by decide) (by decide) _ (List.mem_singleton.mpr rfl)
  · exact regularFile_root (by decide) (by decide) (by decide) (by decide) _ (List.mem_singleton.mpr rfl)
  · cases hpid : st.peerId <;> simp [hpid] at hf
    subst hf
    exact regularFile_two (normalizePath_identityFile_of_valid hpeer) (by decide) _
      (List.mem_singleton.mpr rfl)
  · cases hs : st.session <;> simp [hs] at hf
    subst hf
    exact regularFile_two (normalizePath_sessionFile_of_valid hpeer) (by decide) _
      (List.mem_singleton.mpr rfl)
  · obtain ⟨⟨i, _⟩, _, rfl⟩ := hf
    exact regularFile_two
      (normalizePath_dir_nat_kg (d := "signed-pre-keys") i.toNat (by decide) (by decide) (by decide))
      (by decide) _ (List.mem_singleton.mpr rfl)
  · obtain ⟨⟨i, _⟩, _, rfl⟩ := hf
    exact regularFile_two
      (normalizePath_dir_nat_kg (d := "one-time-pre-keys") i.toNat (by decide) (by decide) (by decide))
      (by decide) _ (List.mem_singleton.mpr rfl)
  · obtain ⟨⟨i, _⟩, _, rfl⟩ := hf
    exact regularFile_two
      (normalizePath_dir_nat_kg (d := "one-time-kyber-pre-keys") i.toNat (by decide) (by decide) (by decide))
      (by decide) _ (List.mem_singleton.mpr rfl)
  · obtain ⟨l, ⟨⟨i, _, _⟩, _, rfl⟩, hl⟩ := hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact regularFile_two
        (normalizePath_dir_nat_kg (d := "last-resort-kyber-pre-keys") i.toNat
          (by decide) (by decide) (by decide))
        (by decide) _ (List.mem_singleton.mpr rfl)
    · exact regularFile_two (normalizePath_baseKeysFile i) (by decide) _ (List.mem_singleton.mpr rfl)

private theorem regularFileList_encodeDirForAddrs_kg (W : PEParams) (myAddr : Address)
    {peerAddr : Address} (hpeer : ValidCliAddress peerAddr) (st : PqParty) :
    RegularFileList (encodeDirForAddrs W myAddr peerAddr st) := by
  intro f hf
  unfold encodeDirForAddrs at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatten, or_assoc] at hf
  rcases hf with rfl | rfl | rfl | hf | hf | hf | hf | hf | hf
  · exact regularFile_root (by decide) (by decide) (by decide) (by decide) _ (List.mem_singleton.mpr rfl)
  · exact regularFile_root (by decide) (by decide) (by decide) (by decide) _ (List.mem_singleton.mpr rfl)
  · exact regularFile_root (by decide) (by decide) (by decide) (by decide) _ (List.mem_singleton.mpr rfl)
  · cases hpid : st.peerId <;> simp [hpid] at hf
    subst hf
    exact regularFile_two (normalizePath_identityFile_of_valid hpeer) (by decide) _
      (List.mem_singleton.mpr rfl)
  · cases hs : st.session <;> simp [hs] at hf
    subst hf
    exact regularFile_two (normalizePath_sessionFile_of_valid hpeer) (by decide) _
      (List.mem_singleton.mpr rfl)
  · obtain ⟨⟨i, _⟩, _, rfl⟩ := hf
    exact regularFile_two
      (normalizePath_dir_nat_kg (d := "signed-pre-keys") i.toNat (by decide) (by decide) (by decide))
      (by decide) _ (List.mem_singleton.mpr rfl)
  · obtain ⟨⟨i, _⟩, _, rfl⟩ := hf
    exact regularFile_two
      (normalizePath_dir_nat_kg (d := "one-time-pre-keys") i.toNat (by decide) (by decide) (by decide))
      (by decide) _ (List.mem_singleton.mpr rfl)
  · obtain ⟨⟨i, _⟩, _, rfl⟩ := hf
    exact regularFile_two
      (normalizePath_dir_nat_kg (d := "one-time-kyber-pre-keys") i.toNat (by decide) (by decide) (by decide))
      (by decide) _ (List.mem_singleton.mpr rfl)
  · obtain ⟨l, ⟨⟨i, _, seen⟩, _, rfl⟩, hl⟩ := hf
    cases List.mem_cons.mp hl with
    | inl h =>
      subst h
      exact regularFile_two
        (normalizePath_dir_nat_kg (d := "last-resort-kyber-pre-keys") i.toNat
          (by decide) (by decide) (by decide))
        (by decide) _ (List.mem_singleton.mpr rfl)
    | inr h =>
      cases hse : seen.isEmpty <;> simp [hse] at h
      subst h
      exact regularFile_two (normalizePath_baseKeysFile i) (by decide) _ (List.mem_singleton.mpr rfl)

private theorem regularFileList_bundleFromPublic (d : DirectorySnapshot)
    (kpkChoice : Sum Unit Nat) (opkChoice : Option Nat) :
    RegularFileList (bundleFromPublic d kpkChoice opkChoice) := by
  intro f hf
  unfold bundleFromPublic at hf
  cases opkChoice with
  | none =>
    simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact regularFile_two (show Arm64.normalizePath (bundleDir ++ "/identity-key") = ["bundle", "identity-key"] by decide)
        (by decide) _ (List.mem_singleton.mpr rfl)
    · exact regularFile_two (show Arm64.normalizePath (bundleDir ++ "/registration-id") = ["bundle", "registration-id"] by decide)
        (by decide) _ (List.mem_singleton.mpr rfl)
    · exact regularFile_two (show Arm64.normalizePath (bundleDir ++ "/signed-pre-key") = ["bundle", "signed-pre-key"] by decide)
        (by decide) _ (List.mem_singleton.mpr rfl)
    · exact regularFile_two (show Arm64.normalizePath (bundleDir ++ "/kyber-pre-key") = ["bundle", "kyber-pre-key"] by decide)
        (by decide) _ (List.mem_singleton.mpr rfl)
  | some _ =>
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with (rfl | rfl | rfl | rfl) | rfl
    · exact regularFile_two (show Arm64.normalizePath (bundleDir ++ "/identity-key") = ["bundle", "identity-key"] by decide)
        (by decide) _ (List.mem_singleton.mpr rfl)
    · exact regularFile_two (show Arm64.normalizePath (bundleDir ++ "/registration-id") = ["bundle", "registration-id"] by decide)
        (by decide) _ (List.mem_singleton.mpr rfl)
    · exact regularFile_two (show Arm64.normalizePath (bundleDir ++ "/signed-pre-key") = ["bundle", "signed-pre-key"] by decide)
        (by decide) _ (List.mem_singleton.mpr rfl)
    · exact regularFile_two (show Arm64.normalizePath (bundleDir ++ "/kyber-pre-key") = ["bundle", "kyber-pre-key"] by decide)
        (by decide) _ (List.mem_singleton.mpr rfl)
    · exact regularFile_two (show Arm64.normalizePath (bundleDir ++ "/one-time-pre-key") = ["bundle", "one-time-pre-key"] by decide)
        (by decide) _ (List.mem_singleton.mpr rfl)

private theorem baseKeysFile_norm_ne_lastResort (i j : BitVec 32) :
    Arm64.normalizePath (baseKeysFile i) ≠ Arm64.normalizePath (lastResortKyberPreKeyFile j) := by
  rw [normalizePath_baseKeysFile]
  have h2 : Arm64.normalizePath (lastResortKyberPreKeyFile j) =
      ["last-resort-kyber-pre-keys", toString j.toNat] := by
    unfold lastResortKyberPreKeyFile
    exact normalizePath_dir_nat_kg (d := "last-resort-kyber-pre-keys") j.toNat
      (by decide) (by decide) (by decide)
  rw [h2]
  intro h
  have hs := (List.cons.inj (List.cons.inj h).2).1
  have hdot : '.' ∈ (toString i.toNat ++ ".base-keys").toList := by simp [String.toList_append]
  rw [hs] at hdot
  exact (Symbolic.Swarm.CREF.Cli.toString_nat_seg j.toNat).2.1 hdot

private theorem dirReadEquiv_encodeDirFor_encodeDirForAddrs (W : PEParams) (aA aB : Address)
    (hA : ValidCliAddress aA) (hB : ValidCliAddress aB) {st : PqParty}
    (hpA : st.party = .A)
    {k : CryptoVerification.SignalSession.PqKyberKey}
    {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hklr : st.kyberLastResort = [(1#32, k, seen)]) :
    DirReadEquiv (filesOf (encodeDirFor W aA aB st))
      (filesOf (encodeDirForAddrs W aA aB st)) := by
  have hreg1 := regularFileList_encodeDirFor W aA aB hA hB st
  have hreg2 := regularFileList_encodeDirForAddrs_kg W aA hB st
  cases hseen : seen with
  | cons a tl =>
    have heq : encodeDirFor W aA aB st = encodeDirForAddrs W aA aB st := by
      unfold encodeDirFor encodeDirForAddrs
      rw [hpA, hklr, hseen]
      rfl
    rw [heq]; exact dirReadEquiv_refl _
  | nil =>
    have hprefix : encodeDirFor W aA aB st =
        encodeDirForAddrs W aA aB st ++ [(baseKeysFile 1#32, [])] := by
      unfold encodeDirFor encodeDirForAddrs
      rw [hpA, hklr, hseen]
      dsimp only [addrOfParty, Party.other, CryptoVerification.SignalSession.baseKeysBytes]
      simp only [List.append_assoc, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.isEmpty_nil, ↓reduceIte]
      rfl
    have hreg_bk : RegularFileList [(baseKeysFile 1#32, ([] : HwBytes))] :=
      regularFile_two (normalizePath_baseKeysFile 1#32) (by decide)
    refine ⟨fun p _ hnbk => ?_, fun idx => ?_⟩
    · rw [hprefix, Symbolic.Swarm.CREF.Cli.filesOf_append_of_regular hreg2 hreg_bk]
      have hnone : filesOf [(baseKeysFile 1#32, ([] : HwBytes))] p = none := by
        apply Symbolic.Swarm.CREF.Cli.filesOf_eq_none_of_forall_ne hreg_bk
        intro f hf heq; rw [List.mem_singleton.mp hf] at heq; dsimp only at heq
        exact hnbk ⟨1#32, heq⟩
      rw [hnone]; rfl
    · rw [hprefix, Symbolic.Swarm.CREF.Cli.filesOf_append_of_regular hreg2 hreg_bk]
      have hnone2 : filesOf (encodeDirForAddrs W aA aB st) (baseKeysFile idx) = none := by
        apply Symbolic.Swarm.CREF.Cli.filesOf_eq_none_of_forall_ne hreg2
        intro f hf heq
        have hhd : (Arm64.normalizePath (baseKeysFile idx)).head? = some "last-resort-kyber-pre-keys" := by
          rw [normalizePath_baseKeysFile]; rfl
        unfold encodeDirForAddrs at hf
        rw [hklr, hseen] at hf
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
          List.mem_flatten, or_assoc] at hf
        rcases hf with rfl | rfl | rfl | hf | hf | hf | hf | hf | ⟨l, ⟨a, ha, rfl⟩, hl⟩
        · rw [heq] at hhd; dsimp only at hhd; exact absurd hhd (by decide)
        · rw [heq] at hhd; dsimp only at hhd; exact absurd hhd (by decide)
        · rw [heq] at hhd; dsimp only at hhd; exact absurd hhd (by decide)
        · cases hpid : st.peerId <;> simp [hpid] at hf
          subst hf; rw [normalizePath_identityFile_of_valid hB] at heq; rw [heq] at hhd; simp at hhd
        · cases hs : st.session <;> simp [hs] at hf
          subst hf; rw [normalizePath_sessionFile_of_valid hB] at heq; rw [heq] at hhd; simp at hhd
        · obtain ⟨⟨i, _⟩, _, rfl⟩ := hf
          have hsp : Arm64.normalizePath (signedPreKeyFile i) = ["signed-pre-keys", toString i.toNat] := by
            unfold signedPreKeyFile
            exact normalizePath_dir_nat_kg (d := "signed-pre-keys") i.toNat
              (by decide) (by decide) (by decide)
          rw [hsp] at heq; rw [heq] at hhd; simp at hhd
        · obtain ⟨⟨i, _⟩, _, rfl⟩ := hf
          have hop : Arm64.normalizePath (oneTimePreKeyFile i) = ["one-time-pre-keys", toString i.toNat] := by
            unfold oneTimePreKeyFile
            exact normalizePath_dir_nat_kg (d := "one-time-pre-keys") i.toNat
              (by decide) (by decide) (by decide)
          rw [hop] at heq; rw [heq] at hhd; simp at hhd
        · obtain ⟨⟨i, _⟩, _, rfl⟩ := hf
          have hkot : Arm64.normalizePath (oneTimeKyberPreKeyFile i) =
              ["one-time-kyber-pre-keys", toString i.toNat] := by
            unfold oneTimeKyberPreKeyFile
            exact normalizePath_dir_nat_kg (d := "one-time-kyber-pre-keys") i.toNat
              (by decide) (by decide) (by decide)
          rw [hkot] at heq; rw [heq] at hhd; simp at hhd
        · subst ha
          simp only [List.isEmpty_nil, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hl
          subst hl; dsimp only at heq
          exact baseKeysFile_norm_ne_lastResort idx 1#32 heq
      rw [hnone2]
      by_cases h1 : Arm64.normalizePath (baseKeysFile idx) = Arm64.normalizePath (baseKeysFile 1#32)
      · have hsome : filesOf [(baseKeysFile 1#32, ([] : HwBytes))] (baseKeysFile idx) = some [] := by
          rw [Symbolic.Swarm.CREF.Cli.filesOf_eq_optFold hreg_bk]
          simp [h1]
        rw [hsome]; rfl
      · have hnone1 : filesOf [(baseKeysFile 1#32, ([] : HwBytes))] (baseKeysFile idx) = none := by
          rw [Symbolic.Swarm.CREF.Cli.filesOf_eq_optFold hreg_bk]
          simp [h1]
        rw [hnone1]; rfl

private theorem dirReadEquiv_filesOf_init_inputs {ks : KeygenSetup} {stA : PqParty}
    {d : DirectorySnapshot} {b : PreKeyBundleFields} {c : CliCallKg} {i : Inputs}
    {tVec : List.Vector (BitVec 8) initiateTapeLen}
    (hwf : KeygenSetupWF ks)
    (hparty : stA.party = .A)
    {k : CryptoVerification.SignalSession.PqKyberKey}
    {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hklr : stA.kyberLastResort = [(1#32, k, seen)])
    (hdeq : DirReadEquiv d (filesOf (encodeDirForAddrs realPEParams ks.aliceAddr ks.bobAddr stA)))
    (hreg_b : RegularFileList c.bundle)
    (hb_eq : filesOf c.bundle = filesOf ((publicBundleOf b).files bundleDir))
    (hcoins_eq : c.coins = tVec.toList)
    (hin_files : ∀ p, p ∉ stdioPaths → filesOf i.files p = (filesOf c.extra p).or (d p)) :
    let i₁ := pqInitInputsFor realPEParams ks.aliceAddr ks.bobAddr stA b tVec
    DirReadEquiv (filesOf i₁.files) (filesOf i.files) := by
  intro i₁
  have hreg_enc := regularFileList_encodeDirFor realPEParams ks.aliceAddr ks.bobAddr
    hwf.2.1.1 hwf.2.1.2.1 stA
  have hreg_pub : RegularFileList ((publicBundleOf b).files bundleDir) :=
    regularFileList_bundle_files (publicBundleOf b)
  have hreg_c : RegularFileList [(coinsFile, c.coins)] :=
    regularFile_root (by decide) (by decide) (by decide) (by decide)
  have hextra_eq : ∀ p, filesOf c.extra p =
      filesOf (((publicBundleOf b).files bundleDir) ++ [(coinsFile, tVec.toList)]) p := by
    intro p
    unfold CliCallKg.extra
    rw [Symbolic.Swarm.CREF.Cli.filesOf_append_of_regular hreg_b hreg_c,
        Symbolic.Swarm.CREF.Cli.filesOf_append_of_regular hreg_pub (hcoins_eq ▸ hreg_c),
        hb_eq, hcoins_eq]
  have hi1_eq : ∀ p, filesOf i₁.files p =
      (filesOf (((publicBundleOf b).files bundleDir) ++ [(coinsFile, tVec.toList)]) p).or
        (filesOf (encodeDirFor realPEParams ks.aliceAddr ks.bobAddr stA) p) := by
    intro p
    dsimp only [i₁, pqInitInputsFor, LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor]
    rw [List.append_assoc,
        Symbolic.Swarm.CREF.Cli.filesOf_append_of_regular hreg_enc (hreg_pub.append (hcoins_eq ▸ hreg_c))]
  have hdeq_enc : DirReadEquiv (filesOf (encodeDirFor realPEParams ks.aliceAddr ks.bobAddr stA)) d :=
    dirReadEquiv_trans
      (dirReadEquiv_encodeDirFor_encodeDirForAddrs realPEParams ks.aliceAddr ks.bobAddr
        hwf.2.1.1 hwf.2.1.2.1 hparty hklr)
      (dirReadEquiv_symm hdeq)
  refine ⟨fun p hpub hnbk => ?_, fun idx => ?_⟩
  · by_cases hstd : Arm64.normalizePath p ∈ stdioPaths.map Arm64.normalizePath
    · simp [filesOf, fsView, hstd]
    · rw [hi1_eq p, hin_files p (not_mem_stdioPaths_of_norm hstd), hextra_eq p,
          hdeq_enc.1 p hpub hnbk]
  · have hns : Arm64.normalizePath (baseKeysFile idx) ∉ stdioPaths.map Arm64.normalizePath :=
      not_mem_stdio_of_len_ge_2 (by rw [normalizePath_baseKeysFile]; simp)
    have hextra_none :
        filesOf (((publicBundleOf b).files bundleDir) ++ [(coinsFile, tVec.toList)])
          (baseKeysFile idx) = none := by
      apply Symbolic.Swarm.CREF.Cli.filesOf_eq_none_of_forall_ne (hreg_pub.append (hcoins_eq ▸ hreg_c))
      intro f hf heq
      rw [normalizePath_baseKeysFile] at heq
      rcases List.mem_append.mp hf with hfb | hfc
      · have hhd : (Arm64.normalizePath f.1).head? = some bundleDir := by
          unfold publicBundleOf CryptoVerification.SignalSession.PublicBundle.files at hfb
          cases hb_opk : b.opk <;>
            simp [hb_opk] at hfb <;>
            rcases hfb with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
        rw [← heq] at hhd; simp [bundleDir] at hhd
      · rcases List.mem_singleton.mp hfc with rfl
        dsimp only at heq
        rw [show Arm64.normalizePath coinsFile = ["coins"] by decide] at heq
        simp at heq
    rw [hi1_eq, hin_files _ (not_mem_stdioPaths_of_norm hns), hextra_eq, hextra_none]
    simp only [Option.none_or]
    exact hdeq_enc.2 idx

private theorem regularFileList_init_model_files {ks : KeygenSetup} {stA : PqParty}
    {b : PreKeyBundleFields} {tVec : List.Vector (BitVec 8) initiateTapeLen}
    (hwf : KeygenSetupWF ks) :
    RegularFileList (pqInitInputsFor realPEParams ks.aliceAddr ks.bobAddr stA b tVec).files := by
  dsimp only [pqInitInputsFor, LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor]
  have h1 := regularFileList_encodeDirFor realPEParams ks.aliceAddr ks.bobAddr
    hwf.2.1.1 hwf.2.1.2.1 stA
  have h2 := regularFileList_bundle_files (publicBundleOf b)
  have h3 : RegularFileList [(coinsFile, tVec.toList)] :=
    regularFile_root (by decide) (by decide) (by decide) (by decide)
  exact (h1.append h2).append h3

private theorem regularFileList_len_le_2 {files : List (String × HwBytes)}
    (hreg : RegularFileList files) {f : String × HwBytes} (hf : f ∈ files) :
    (Arm64.normalizePath f.1).length ≤ 2 := by
  by_contra hgt
  have h2 : (Arm64.normalizePath f.1).take 2 ∈
      (FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast :=
    (mem_dropLast_nonEmptyPrefixes_iff _ _).mpr
      ⟨fun h => by have := congrArg List.length h; rw [List.length_take, List.length_nil] at this; omega,
        List.take_prefix 2 _, by simp; omega⟩
  obtain ⟨d, _, hd_eq⟩ := (hreg f hf).2.2.2 _ h2
  have hlen := congrArg List.length hd_eq
  simp only [List.length_take, List.length_singleton] at hlen
  omega

private theorem regularFileList_not_stdio {files : List (String × HwBytes)}
    (hreg : RegularFileList files) {f : String × HwBytes} (hf : f ∈ files) :
    Arm64.normalizePath f.1 ∉ stdioPaths.map Arm64.normalizePath :=
  (hreg f hf).2.1

private theorem fsReadEquiv_of_dirReadEquiv_init {ks : KeygenSetup} {stA : PqParty}
    {b : PreKeyBundleFields} {tVec : List.Vector (BitVec 8) initiateTapeLen} {i : Inputs}
    (hwf : KeygenSetupWF ks)
    (hdirs : i.dirs = partyDirs ++ [bundleDir])
    (hvis : FilesVisibleKg i.files)
    (hdeq : DirReadEquiv
      (filesOf (pqInitInputsFor realPEParams ks.aliceAddr ks.bobAddr stA b tVec).files)
      (filesOf i.files)) :
    FsReadEquiv
      (initFsState (cliProcessInputs (pqInitInputsFor realPEParams ks.aliceAddr ks.bobAddr stA b tVec)))
      (initFsState (cliProcessInputs i)) := by
  let i₁ := pqInitInputsFor realPEParams ks.aliceAddr ks.bobAddr stA b tVec
  let inp₁ := cliProcessInputs i₁
  let inp₂ := cliProcessInputs i
  have hreg₁ : RegularFileList i₁.files := regularFileList_init_model_files hwf
  have hdirs_eq : inp₁.dirs = inp₂.dirs := by
    change i₁.dirs = i.dirs
    rw [hdirs]
    rfl
  have hlen₁_le_2 : ∀ f ∈ inp₁.files, (Arm64.normalizePath f.1).length ≤ 2 :=
    fun f hf => regularFileList_len_le_2 hreg₁ hf
  have hno_std₁ : ∀ f ∈ inp₁.files, Arm64.normalizePath f.1 ∉ stdioPaths.map Arm64.normalizePath :=
    fun f hf => regularFileList_not_stdio hreg₁ hf
  have hno_std₂ : ∀ f ∈ inp₂.files, Arm64.normalizePath f.1 ∉ stdioPaths.map Arm64.normalizePath :=
    fun f hf => (hvis f hf).2.1
  have hno_std_head₁ : ∀ f ∈ inp₁.files,
      Arm64.normalizePath f.1 ∉ stdioPaths.map Arm64.normalizePath ∧
      ∀ s ∈ stdioPaths.map Arm64.normalizePath, ¬ (s <+: Arm64.normalizePath f.1) := by
    intro f hf
    refine ⟨hno_std₁ f hf, fun s hs hpref => ?_⟩
    rw [normalizePath_stdioPaths] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    have hlen_s : s.length = 1 := by rcases hs with rfl | rfl | rfl <;> rfl
    by_cases heq_len : (Arm64.normalizePath f.1).length = 1
    · obtain ⟨suf, hsuf⟩ := hpref
      have hs0 : suf = [] := List.eq_nil_of_length_eq_zero (by have := congrArg List.length hsuf; simp at this; omega)
      subst hs0; simp at hsuf
      exact hno_std₁ f hf (by rw [← hsuf, normalizePath_stdioPaths]; simp [hs])
    · have hne_f : Arm64.normalizePath f.1 ≠ [] := (hreg₁ f hf).1
      have hgt1 : 1 < (Arm64.normalizePath f.1).length := by
        have hpos : 0 < (Arm64.normalizePath f.1).length := List.length_pos_of_ne_nil hne_f
        omega
      have hdl : s ∈ (FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast :=
        (mem_dropLast_nonEmptyPrefixes_iff _ _).mpr ⟨by rcases hs with rfl | rfl | rfl <;> simp, hpref, by omega⟩
      obtain ⟨d, hd, hsd⟩ := (hreg₁ f hf).2.2.2 s hdl
      rcases hs with rfl | rfl | rfl <;> (injection hsd with hds; subst hds; exact absurd hd (by decide))
  -- Core helper: if `q` is a strict prefix of some file in `inp₂.files`, then either `q` is in
  -- `inp₁.dirs`, or `q` is a strict prefix of some file in `inp₁.files` (when `isPublicPath = false`).
  have hanc_2_to_1 : ∀ (p : String), isPublicPath p = false →
      (∃ f ∈ inp₂.files, Arm64.normalizePath p ∈ (FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast) →
      (∃ d ∈ inp₁.dirs, Arm64.normalizePath p ∈ FsPath.nonEmptyPrefixes (Arm64.normalizePath d)) ∨
      (∃ f ∈ inp₁.files, Arm64.normalizePath p ∈ (FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast) := by
    intro p hpub hex
    obtain ⟨fm, hfm_in, bs, hne_p, hpref, hlt, hfile₂⟩ := exists_deepest_file_under inp₂ hex
    have hns_fm : Arm64.normalizePath fm.1 ∉ stdioPaths.map Arm64.normalizePath := hno_std₂ fm hfm_in
    have hpub_fm : isPublicPath fm.1 = false := by
      rw [← isPublicPath_eq_of_nonEmpty_prefix hne_p hpref]; exact hpub
    have hfile₂' : (initFsState inp₂).files fm.1 = some (.file bs) := by
      unfold FsState.files FsState.getEntry
      have hne_fm : (Arm64.normalizePath fm.1).isEmpty = false := by
        cases h : Arm64.normalizePath fm.1 with
        | nil => rw [h] at hlt; simp at hlt
        | cons _ _ => rfl
      simp [hne_fm, hfile₂]
    have hfo₂ : filesOf i.files fm.1 = some bs :=
      (initFsState_file_iff_filesOf inp₂ hns_fm bs).mp hfile₂'
    by_cases hbk_fm : isBaseKeysPath fm.1
    · obtain ⟨idx, hidx⟩ := hbk_fm
      rw [normalizePath_baseKeysFile] at hidx
      rw [hidx] at hpref hlt
      have hplen1 : (Arm64.normalizePath p).length = 1 := by
        cases hnp : Arm64.normalizePath p with
        | nil => exact absurd hnp hne_p
        | cons a tl =>
          rw [hnp] at hlt; simp only [List.length_cons, List.length_nil] at hlt
          have : tl = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst this; rfl
      obtain ⟨suf, hsuf⟩ := hpref
      cases hnp : Arm64.normalizePath p with
      | nil => exact absurd hnp hne_p
      | cons a tl =>
        rw [hnp] at hplen1 hsuf
        have htl : tl = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hplen1; omega)
        subst htl
        injection hsuf with ha _
        subst ha
        left
        refine ⟨"last-resort-kyber-pre-keys", ?_, ?_⟩
        · change "last-resort-kyber-pre-keys" ∈ partyDirs ++ [bundleDir]; decide
        · decide
    · have hfo₁ : filesOf i₁.files fm.1 = some bs := by
        rw [hdeq.1 fm.1 hpub_fm hbk_fm, hfo₂]
      obtain ⟨f₁, hf₁_in, hf₁_norm, _⟩ := Symbolic.Swarm.CREF.Cli.mem_of_filesOf_eq_some hreg₁ hfo₁
      right
      refine ⟨f₁, hf₁_in, (mem_dropLast_nonEmptyPrefixes_iff _ _).mpr ?_⟩
      rw [hf₁_norm]
      exact ⟨hne_p, hpref, hlt⟩
  -- Symmetric helper: strict prefix of some file in `inp₁.files` → dir or strict prefix in `inp₂.files`.
  have hanc_1_to_2 : ∀ (p : String), isPublicPath p = false →
      (∃ f ∈ inp₁.files, Arm64.normalizePath p ∈ (FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast) →
      (∃ d ∈ inp₂.dirs, Arm64.normalizePath p ∈ FsPath.nonEmptyPrefixes (Arm64.normalizePath d)) ∨
      (∃ f ∈ inp₂.files, Arm64.normalizePath p ∈ (FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast) := by
    intro p hpub hex
    obtain ⟨fm, hfm_in, bs, hne_p, hpref, hlt, hfile₁⟩ := exists_deepest_file_under inp₁ hex
    have hns_fm : Arm64.normalizePath fm.1 ∉ stdioPaths.map Arm64.normalizePath := hno_std₁ fm hfm_in
    have hpub_fm : isPublicPath fm.1 = false := by
      rw [← isPublicPath_eq_of_nonEmpty_prefix hne_p hpref]; exact hpub
    have hfile₁' : (initFsState inp₁).files fm.1 = some (.file bs) := by
      unfold FsState.files FsState.getEntry
      have hne_fm : (Arm64.normalizePath fm.1).isEmpty = false := by
        cases h : Arm64.normalizePath fm.1 with
        | nil => rw [h] at hlt; simp at hlt
        | cons _ _ => rfl
      simp [hne_fm, hfile₁]
    have hfo₁ : filesOf i₁.files fm.1 = some bs :=
      (initFsState_file_iff_filesOf inp₁ hns_fm bs).mp hfile₁'
    by_cases hbk_fm : isBaseKeysPath fm.1
    · obtain ⟨idx, hidx⟩ := hbk_fm
      rw [normalizePath_baseKeysFile] at hidx
      rw [hidx] at hpref hlt
      cases hnp : Arm64.normalizePath p with
      | nil => exact absurd hnp hne_p
      | cons a tl =>
        rw [hnp] at hpref hlt
        have htl : tl = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons, List.length_nil] at hlt; omega)
        subst htl
        obtain ⟨suf, hsuf⟩ := hpref
        injection hsuf with ha _
        subst ha
        left
        refine ⟨"last-resort-kyber-pre-keys", ?_, ?_⟩
        · rw [← hdirs_eq]; change "last-resort-kyber-pre-keys" ∈ partyDirs ++ [bundleDir]; decide
        · decide
    · have hfo₂ : filesOf i.files fm.1 = some bs := by
        rw [← hdeq.1 fm.1 hpub_fm hbk_fm, hfo₁]
      have hfile₂' : (initFsState inp₂).files fm.1 = some (.file bs) :=
        (initFsState_file_iff_filesOf inp₂ hns_fm bs).mpr hfo₂
      have hne_fm : (Arm64.normalizePath fm.1).isEmpty = false := by
        cases h : Arm64.normalizePath fm.1 with
        | nil => rw [h] at hlt; simp at hlt
        | cons _ _ => rfl
      have hent₂ : (initFsState inp₂).entries (Arm64.normalizePath fm.1) = some (.file bs) := by
        unfold FsState.files FsState.getEntry at hfile₂'
        simpa [hne_fm] using hfile₂'
      have hnn₂ : (initFsState inp₂).entries (Arm64.normalizePath fm.1) ≠ none := by
        rw [hent₂]; simp
      -- Must come from some entry in `inp₂.files` with the same normalized path!
      have hmem₂ : ∃ f₂ ∈ inp₂.files, Arm64.normalizePath f₂.1 = Arm64.normalizePath fm.1 := by
        have hfind : ∀ (fs : FsState) (l : List (String × HwBytes)),
            (l.foldl stepFileFs fs).entries (Arm64.normalizePath fm.1) = some (.file bs) →
            fs.entries (Arm64.normalizePath fm.1) = some (.file bs) ∨
              ∃ f₂ ∈ l, Arm64.normalizePath f₂.1 = Arm64.normalizePath fm.1 := by
          intro fs l
          induction l generalizing fs with
          | nil => intro h; exact Or.inl h
          | cons f l ih =>
            intro h; simp only [List.foldl_cons] at h
            rcases ih (stepFileFs fs f) h with hs | ⟨g, hg, hgn⟩
            · rw [stepFileFs_entries] at hs
              by_cases hq : Arm64.normalizePath fm.1 = Arm64.normalizePath f.1
              · exact Or.inr ⟨f, List.mem_cons_self .., hq.symm⟩
              · simp only [hq, ↓reduceIte] at hs
                by_cases hm : Arm64.normalizePath fm.1 ∈
                    (FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast
                · simp only [hm, ↓reduceIte] at hs; cases hs
                · simp only [hm, ↓reduceIte] at hs; exact Or.inl hs
            · exact Or.inr ⟨g, List.mem_cons_of_mem _ hg, hgn⟩
        rw [initFsState_entries_eq] at hent₂
        rcases hfind _ inp₂.files hent₂ with hwd | hfound
        · rw [withDirs_entries] at hwd; split_ifs at hwd <;> cases hwd
        · exact hfound
      obtain ⟨f₂, hf₂_in, hf₂_norm⟩ := hmem₂
      right
      refine ⟨f₂, hf₂_in, (mem_dropLast_nonEmptyPrefixes_iff _ _).mpr ?_⟩
      rw [hf₂_norm]
      exact ⟨hne_p, hpref, hlt⟩
  constructor
  · -- Part 1: `isPublicPath p = false → ¬ isBaseKeysPath p → files₁ p = files₂ p`
    intro p hpub hnbk
    by_cases hemp : Arm64.normalizePath p = []
    · simp [FsState.files, FsState.getEntry, hemp]
    · have hemp_b : (Arm64.normalizePath p).isEmpty = false := by
        cases h : Arm64.normalizePath p with
        | nil => exact absurd h hemp
        | cons _ _ => rfl
      by_cases hstd : Arm64.normalizePath p ∈ stdioPaths.map Arm64.normalizePath
      · -- Neither `inp₁` nor `inp₂` has any entry at a stdio path!
        have hnone_of : ∀ (inp : ProcessInputs),
            (∀ d ∈ inp.dirs, Arm64.normalizePath p ∉ FsPath.nonEmptyPrefixes (Arm64.normalizePath d)) →
            (∀ f ∈ inp.files, Arm64.normalizePath p ≠ Arm64.normalizePath f.1) →
            (∀ f ∈ inp.files, Arm64.normalizePath p ∉ (FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast) →
            (initFsState inp).files p = none := by
          intro inp hnd hnf hna
          unfold FsState.files FsState.getEntry
          simp only [hemp_b, Bool.false_eq_true, ↓reduceIte]
          by_contra hne
          change (initFsState inp).entries (Arm64.normalizePath p) ≠ none at hne
          rw [initFsState_entries_eq, foldl_stepFileFs_nonNone_iff] at hne
          rcases hne with hwd | ⟨f, hf, hfeq | hfa⟩
          · rw [withDirs_entries] at hwd
            simp only [hemp_b, Bool.false_eq_true, ↓reduceIte] at hwd
            split_ifs at hwd with hd
            · obtain ⟨d, hd_in, hdm⟩ := hd; exact hnd d hd_in hdm
            · exact hwd rfl
          · exact hnf f hf hfeq
          · exact hna f hf hfa
        have hnd₁ : ∀ d ∈ inp₁.dirs, Arm64.normalizePath p ∉ FsPath.nonEmptyPrefixes (Arm64.normalizePath d) := by
          intro d hd hm
          change d ∈ partyDirs ++ [bundleDir] at hd
          rw [normalizePath_stdioPaths] at hstd
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hstd
          have hhd_p : (Arm64.normalizePath p).head? = some "<stdin>" ∨
              (Arm64.normalizePath p).head? = some "<stdout>" ∨
              (Arm64.normalizePath p).head? = some "<stderr>" := by
            rcases hstd with h | h | h <;> simp [h]
          have hpref := ((mem_nonEmptyPrefixes_iff _ _).mp hm).2
          have hhd_d := head?_eq_of_nonEmpty_prefix hemp hpref
          simp only [partyDirs, bundleDir, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, or_assoc] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (rw [hhd_d] at hhd_p; rcases hhd_p with h | h | h <;> exact absurd h (by decide))
        have hna₁ : ∀ f ∈ inp₁.files,
            Arm64.normalizePath p ∉ (FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast := by
          intro f hf hm
          exact (hno_std_head₁ f hf).2 _ hstd ((mem_dropLast_nonEmptyPrefixes_iff _ _).mp hm).2.1
        have hna₂ : ∀ f ∈ inp₂.files,
            Arm64.normalizePath p ∉ (FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast := by
          intro f hf hm
          rcases hanc_2_to_1 p hpub ⟨f, hf, hm⟩ with ⟨d, hd, hdm⟩ | ⟨f₁, hf₁, hfm⟩
          · exact hnd₁ d hd hdm
          · exact hna₁ f₁ hf₁ hfm
        rw [hnone_of inp₁ hnd₁ (fun f hf h => hno_std₁ f hf (h ▸ hstd)) hna₁,
            hnone_of inp₂ (hdirs_eq ▸ hnd₁) (fun f hf h => hno_std₂ f hf (h ▸ hstd)) hna₂]
      · -- Non-empty, non-stdio, non-public, non-baseKeys path `p`.
        have hfile_iff : ∀ bs,
            (initFsState inp₁).files p = some (.file bs) ↔
            (initFsState inp₂).files p = some (.file bs) := by
          intro bs
          rw [initFsState_file_iff_filesOf inp₁ hstd bs,
              initFsState_file_iff_filesOf inp₂ hstd bs]
          change filesOf i₁.files p = some bs ↔ filesOf i.files p = some bs
          rw [hdeq.1 p hpub hnbk]
        have hdir_iff :
            (initFsState inp₁).files p = some .dir ↔
            (initFsState inp₂).files p = some .dir := by
          unfold FsState.files FsState.getEntry
          simp only [hemp_b, Bool.false_eq_true, ↓reduceIte]
          rw [initFsState_dir_iff inp₁ hemp, initFsState_dir_iff inp₂ hemp]
          have hnofile_iff :
              (∀ bs, (initFsState inp₁).entries (Arm64.normalizePath p) ≠ some (.file bs)) ↔
              (∀ bs, (initFsState inp₂).entries (Arm64.normalizePath p) ≠ some (.file bs)) := by
            constructor <;> intro h bs h'
            · have hf2 : (initFsState inp₂).files p = some (.file bs) := by
                unfold FsState.files FsState.getEntry; simp [hemp_b, h']
              have hf1 := (hfile_iff bs).mpr hf2
              unfold FsState.files FsState.getEntry at hf1; simp only [hemp_b, Bool.false_eq_true, ↓reduceIte] at hf1
              exact h bs hf1
            · have hf1 : (initFsState inp₁).files p = some (.file bs) := by
                unfold FsState.files FsState.getEntry; simp [hemp_b, h']
              have hf2 := (hfile_iff bs).mp hf1
              unfold FsState.files FsState.getEntry at hf2; simp only [hemp_b, Bool.false_eq_true, ↓reduceIte] at hf2
              exact h bs hf2
          constructor
          · rintro ⟨hnf, hd | ha⟩
            · exact ⟨hnofile_iff.mp hnf, Or.inl (hdirs_eq ▸ hd)⟩
            · exact ⟨hnofile_iff.mp hnf, hanc_1_to_2 p hpub ha⟩
          · rintro ⟨hnf, hd | ha⟩
            · exact ⟨hnofile_iff.mpr hnf, Or.inl (hdirs_eq.symm ▸ hd)⟩
            · exact ⟨hnofile_iff.mpr hnf, hanc_2_to_1 p hpub ha⟩
        cases h1 : (initFsState inp₁).files p with
        | none =>
          cases h2 : (initFsState inp₂).files p with
          | none => rfl
          | some e =>
            cases e with
            | dir => exact absurd (hdir_iff.mpr h2) (by rw [h1]; simp)
            | file bs => exact absurd ((hfile_iff bs).mpr h2) (by rw [h1]; simp)
        | some e =>
          cases e with
          | dir => exact (hdir_iff.mp h1).symm
          | file bs => exact ((hfile_iff bs).mp h1).symm
  · -- Part 2: `baseKeysFile idx`
    intro idx
    have hnorm := normalizePath_baseKeysFile idx
    have hne : Arm64.normalizePath (baseKeysFile idx) ≠ [] := by rw [hnorm]; simp
    have hemp_b : (Arm64.normalizePath (baseKeysFile idx)).isEmpty = false := by rw [hnorm]; rfl
    have hns : Arm64.normalizePath (baseKeysFile idx) ∉ stdioPaths.map Arm64.normalizePath :=
      not_mem_stdio_of_len_ge_2 (by rw [hnorm]; simp)
    have hpub : isPublicPath (baseKeysFile idx) = false := by
      unfold isPublicPath; rw [hnorm]; rfl
    have hnd₁ : ∀ d ∈ inp₁.dirs,
        Arm64.normalizePath (baseKeysFile idx) ∉ FsPath.nonEmptyPrefixes (Arm64.normalizePath d) := by
      intro d hd hm
      have hpref := ((mem_nonEmptyPrefixes_iff _ _).mp hm).2
      have hhd_d := head?_eq_of_nonEmpty_prefix hne hpref
      rw [hnorm] at hhd_d
      simp only [List.head?_cons] at hhd_d
      change d ∈ partyDirs ++ [bundleDir] at hd
      simp only [partyDirs, bundleDir, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, or_assoc] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact absurd hhd_d (by decide)
        | (have hle := List.IsPrefix.length_le hpref; rw [hnorm] at hle;
           simp [show Arm64.normalizePath "last-resort-kyber-pre-keys" =
             ["last-resort-kyber-pre-keys"] by decide] at hle)
    have hna₁ : ∀ f ∈ inp₁.files,
        Arm64.normalizePath (baseKeysFile idx) ∉
          (FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast := by
      intro f hf hm
      have hlt := ((mem_dropLast_nonEmptyPrefixes_iff _ _).mp hm).2.2
      have hle := hlen₁_le_2 f hf
      rw [hnorm] at hlt; simp at hlt; omega
    have hnot_dir₁ : (initFsState inp₁).files (baseKeysFile idx) ≠ some .dir := by
      intro hdir
      unfold FsState.files FsState.getEntry at hdir
      simp only [hemp_b, Bool.false_eq_true, ↓reduceIte] at hdir
      rcases ((initFsState_dir_iff inp₁ hne).mp hdir).2 with ⟨d, hd, hdm⟩ | ⟨f, hf, hfm⟩
      · exact hnd₁ d hd hdm
      · exact hna₁ f hf hfm
    have hnot_dir₂ : (initFsState inp₂).files (baseKeysFile idx) ≠ some .dir := by
      intro hdir
      unfold FsState.files FsState.getEntry at hdir
      simp only [hemp_b, Bool.false_eq_true, ↓reduceIte] at hdir
      rcases ((initFsState_dir_iff inp₂ hne).mp hdir).2 with ⟨d, hd, hdm⟩ | ⟨f, hf, hfm⟩
      · exact hnd₁ d (hdirs_eq.symm ▸ hd) hdm
      · rcases hanc_2_to_1 (baseKeysFile idx) hpub ⟨f, hf, hfm⟩ with ⟨d, hd, hdm⟩ | ⟨f₁, hf₁, hfm₁⟩
        · exact hnd₁ d hd hdm
        · exact hna₁ f₁ hf₁ hfm₁
    have hgetd := hdeq.2 idx
    cases h1 : (initFsState inp₁).files (baseKeysFile idx) with
    | none =>
      have hf1_none : filesOf i₁.files (baseKeysFile idx) = none := by
        cases hfo : filesOf i₁.files (baseKeysFile idx) with
        | none => rfl
        | some bs =>
          have := (initFsState_file_iff_filesOf inp₁ hns bs).mpr hfo
          rw [h1] at this; cases this
      rw [hf1_none, Option.getD_none] at hgetd
      cases h2 : (initFsState inp₂).files (baseKeysFile idx) with
      | none => exact Or.inl rfl
      | some e =>
        cases e with
        | dir => exact absurd h2 hnot_dir₂
        | file bs =>
          have hfo2 := (initFsState_file_iff_filesOf inp₂ hns bs).mp h2
          change filesOf i.files (baseKeysFile idx) = some bs at hfo2
          rw [hfo2, Option.getD_some] at hgetd
          subst hgetd
          exact Or.inr ⟨Or.inl rfl, Or.inr rfl⟩
    | some e₁ =>
      cases e₁ with
      | dir => exact absurd h1 hnot_dir₁
      | file bs₁ =>
        have hfo1 := (initFsState_file_iff_filesOf inp₁ hns bs₁).mp h1
        change filesOf i₁.files (baseKeysFile idx) = some bs₁ at hfo1
        rw [hfo1, Option.getD_some] at hgetd
        cases h2 : (initFsState inp₂).files (baseKeysFile idx) with
        | none =>
          have hf2_none : filesOf i.files (baseKeysFile idx) = none := by
            cases hfo : filesOf i.files (baseKeysFile idx) with
            | none => rfl
            | some bs =>
              have := (initFsState_file_iff_filesOf inp₂ hns bs).mpr hfo
              rw [h2] at this; cases this
          rw [hf2_none, Option.getD_none] at hgetd
          subst hgetd
          exact Or.inr ⟨Or.inr rfl, Or.inl rfl⟩
        | some e₂ =>
          cases e₂ with
          | dir => exact absurd h2 hnot_dir₂
          | file bs₂ =>
            have hfo2 := (initFsState_file_iff_filesOf inp₂ hns bs₂).mp h2
            change filesOf i.files (baseKeysFile idx) = some bs₂ at hfo2
            rw [hfo2, Option.getD_some] at hgetd
            subst hgetd
            exact Or.inl rfl

/-! ### `PartyInvFor` projections, `PqxdhPartyInSpecDomainFor`, and `scrubDir` preservation -/

private theorem indexed_keys_nodup_local {α : Type} {l : List (BitVec 32 × α)} {n offset : Nat}
    (hlen : l.length = n) (hn : n + offset < 2 ^ 32)
    (hget : ∀ idx, idx < n → ∃ v, l[idx]? = some (BitVec.ofNat 32 (idx + offset), v)) :
    (l.map Prod.fst).Nodup := by
  have hmap : l.map Prod.fst = (List.range n).map (fun idx => BitVec.ofNat 32 (idx + offset)) := by
    apply List.ext_getElem?
    intro idx
    by_cases hlt : idx < n
    · obtain ⟨v, hv⟩ := hget idx hlt
      simp [List.getElem?_map, hv, List.getElem?_range hlt]
    · rw [List.getElem?_map, List.getElem?_map,
          List.getElem?_eq_none (by omega : l.length ≤ idx),
          List.getElem?_eq_none (by simp; omega)]
      rfl
  rw [hmap]
  refine List.nodup_range.map_on fun a ha b hb heq => ?_
  rw [List.mem_range] at ha hb
  have hnat := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at hnat
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  omega

private theorem partyInvFor_keys_nodup {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {p : Participant}
    {st : PqParty} {d : DirectorySnapshot} (h : PartyInvFor interp P ks accepted p st d) :
    (st.signed.map Prod.fst).Nodup ∧ (st.oneTime.map Prod.fst).Nodup ∧
      (st.kyberOneTime.map Prod.fst).Nodup ∧ (st.kyberLastResort.map Prod.fst).Nodup := by
  have hn_le : (coinsOfParty ks p).2 ≤ 100 := n_le_100_of_coinsOfParty hwf p
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hc : coinsOfParty ks p with ⟨coins, n⟩
    have hsig := h.signed_eq; rw [hc] at hsig; rw [hsig]; simp
  · rcases hc : coinsOfParty ks p with ⟨coins, n⟩
    have hlen := h.oneTime_len; rw [hc] at hlen
    have hent := h.oneTime_entries; rw [hc] at hent
    rw [hc] at hn_le
    exact indexed_keys_nodup_local (offset := 1) hlen (by omega) fun idx hidx => by
      rcases hent idx hidx with h1 | h2
      · exact ⟨_, h1⟩
      · exact ⟨_, h2⟩
  · rcases hc : coinsOfParty ks p with ⟨coins, n⟩
    have hlen := h.kyberOneTime_len; rw [hc] at hlen
    have hent := h.kyberOneTime_entries; rw [hc] at hent
    rw [hc] at hn_le
    exact indexed_keys_nodup_local (offset := 2) hlen (by omega) fun idx hidx => by
      rcases hent idx hidx with h1 | h2
      · exact ⟨_, h1⟩
      · exact ⟨_, h2⟩
  · rcases hc : coinsOfParty ks p with ⟨coins, n⟩
    have hklr := h.kyberLastResort_inv; rw [hc] at hklr
    obtain ⟨seen, hklr_eq, _, _⟩ := hklr
    rw [hklr_eq]; simp

private theorem partyInvFor_records_eq {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {t : CliTurnKg}
    {p : Participant} {st : PqParty} (h : PartyInvFor interp P ks accepted p st (t.dirs p)) :
    t.records ks p = st.session.map fun (x, g) => encodeRecordUnderExtras (fun _ => x) g := by
  have hpeer := validCliAddress_of_peerOfPair hwf p
  let myAddr := addrOfPair ks.alice ks.aliceAddr ks.bobAddr p
  obtain ⟨hsig, hot, hkot, hklr⟩ := partyInvFor_keys_nodup hwf h
  have hnd := encodeDirForAddrs_norm_nodup P myAddr hpeer st hsig hot hkot hklr
  have hreg := regularFileList_encodeDirForAddrs_kg P myAddr hpeer st
  have hsh : (Arm64.normalizePath (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr p)).head? =
      some "sessions" := by
    unfold sessionPathOfPair; rw [normalizePath_sessionFile_of_valid hpeer]; rfl
  have hdir_eq : t.dirs p (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr p) =
      filesOf (encodeDirForAddrs P myAddr (peerOfPair ks.alice ks.aliceAddr ks.bobAddr p) st)
        (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr p) :=
    h.dir_read_equiv.1 _ (isPublicPath_false_of_head_ne hsh (by decide))
      (not_isBaseKeysPath_of_head_ne hsh (by decide))
  unfold CliTurnKg.records
  rw [hdir_eq]
  cases hsess : st.session with
  | some xg =>
    rcases xg with ⟨x, g⟩
    have hmem_s : (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr p,
        encodeRecordUnderExtras (fun _ => x) g) ∈
        encodeDirForAddrs P myAddr (peerOfPair ks.alice ks.aliceAddr ks.bobAddr p) st := by
      unfold encodeDirForAddrs sessionPathOfPair; simp [hsess]
    have hlook := filesOf_eq_some_of_mem_nodup hreg hnd hmem_s rfl
    rw [hlook]
    simp [encodeRecordX_ne_nil x g]
  | none =>
    have hnone : filesOf (encodeDirForAddrs P myAddr (peerOfPair ks.alice ks.aliceAddr ks.bobAddr p) st)
        (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr p) = none := by
      apply Symbolic.Swarm.CREF.Cli.filesOf_eq_none_of_forall_ne hreg
      intro f hf heq
      have hne_sess : (Arm64.normalizePath f.1).head? ≠ some "sessions" := by
        unfold encodeDirForAddrs at hf
        simp only [hsess, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
          List.mem_flatten, or_assoc] at hf
        rcases hf with rfl | rfl | rfl | hf | hf | hf | hf | hf
        · dsimp only; decide
        · dsimp only; decide
        · dsimp only; decide
        · cases hpid : st.peerId <;> simp [hpid] at hf
          subst hf; rw [normalizePath_identityFile_of_valid hpeer]; simp
        · obtain ⟨⟨i, _⟩, _, rfl⟩ := hf
          have h1 : Arm64.normalizePath (signedPreKeyFile i) = ["signed-pre-keys", toString i.toNat] := by
            unfold signedPreKeyFile
            exact normalizePath_dir_nat_kg (d := "signed-pre-keys") i.toNat
              (by decide) (by decide) (by decide)
          rw [h1]; simp
        · obtain ⟨⟨i, _⟩, _, rfl⟩ := hf
          have h1 : Arm64.normalizePath (oneTimePreKeyFile i) = ["one-time-pre-keys", toString i.toNat] := by
            unfold oneTimePreKeyFile
            exact normalizePath_dir_nat_kg (d := "one-time-pre-keys") i.toNat
              (by decide) (by decide) (by decide)
          rw [h1]; simp
        · obtain ⟨⟨i, _⟩, _, rfl⟩ := hf
          have h1 : Arm64.normalizePath (oneTimeKyberPreKeyFile i) =
              ["one-time-kyber-pre-keys", toString i.toNat] := by
            unfold oneTimeKyberPreKeyFile
            exact normalizePath_dir_nat_kg (d := "one-time-kyber-pre-keys") i.toNat
              (by decide) (by decide) (by decide)
          rw [h1]; simp
        · obtain ⟨l, ⟨⟨i, _, seen⟩, _, rfl⟩, hl⟩ := hf
          cases List.mem_cons.mp hl with
          | inl h =>
            subst h
            have h1 : Arm64.normalizePath (lastResortKyberPreKeyFile i) =
                ["last-resort-kyber-pre-keys", toString i.toNat] := by
              unfold lastResortKyberPreKeyFile
              exact normalizePath_dir_nat_kg (d := "last-resort-kyber-pre-keys") i.toNat
                (by decide) (by decide) (by decide)
            rw [h1]; simp
          | inr h =>
            cases hse : seen.isEmpty <;> simp [hse] at h
            subst h; rw [normalizePath_baseKeysFile]; simp
      exact hne_sess (by rw [← heq, hsh])
    rw [hnone]; rfl

private theorem partyInvFor_to_partyInvN_of_session_none {interp : ExternInterpretation}
    {P : PEParams} {ks : KeygenSetup} {accepted : List HwBytes} {p : Participant}
    {st : PqParty} {d : DirectorySnapshot}
    (h : PartyInvFor interp P ks accepted p st d) (hs : st.session = none) :
    PartyInvN interp P ks accepted p st d where
  party_eq := h.party_eq
  me_eq := h.me_eq
  peerId_eq := h.peerId_eq
  signed_eq := h.signed_eq
  oneTime_len := h.oneTime_len
  oneTime_entries := h.oneTime_entries
  kyberOneTime_len := h.kyberOneTime_len
  kyberOneTime_entries := h.kyberOneTime_entries
  kyberLastResort_inv := h.kyberLastResort_inv
  session_reach := fun _ _ hsome => by rw [hs] at hsome; cases hsome
  dir_read_equiv := h.dir_read_equiv
  public_matches := h.public_matches

private theorem partyInvFor_wfPqFor_of_session_none {interp : ExternInterpretation}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes}
    {stA : PqParty} {d : DirectorySnapshot}
    (hA : PartyInvFor interp realPEParams ks accepted ks.alice stA d)
    (hsess : stA.session = none)
    (hfb : FilesBoundedKg d) :
    PqxdhPartyInSpecDomainFor realPEParams ks.aliceAddr ks.bobAddr stA := by
  have hAN := partyInvFor_to_partyInvN_of_session_none hA hsess
  have hwf_fixed := wfPq_of_partyInvN hwf hAN hfb
  have hpA : stA.party = .A := by simpa [partyTagOf] using hA.party_eq
  refine ⟨(fun _ _ hs => by rw [hsess] at hs; cases hs), ?_,
    hwf_fixed.2.2.1, hwf_fixed.2.2.2.1, hwf_fixed.2.2.2.2.1, hwf_fixed.2.2.2.2.2⟩
  intro f hf
  unfold encodeDirFor at hf
  rw [hpA, hsess] at hf
  simp only [addrOfParty, Party.other, List.append_nil, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_assoc] at hf
  rcases hf with rfl | rfl | rfl | hf_pid | hf_rest
  · -- `addressFile`: `textBytes ks.aliceAddr.text` has length ≤ 40
    have hlen_txt : (CryptoVerification.SignalSession.textBytes ks.aliceAddr.text).length ≤ 40 := by
      rw [textBytes_validCliAddress hwf.2.1.1]
      unfold Arm64.Process.bytesOfString
      simp only [List.length_map, String.length_toList]
      exact (validCliAddress_text_length hwf.2.1.1).2
    exact ⟨by dsimp only; omega, fun _ => by dsimp only; unfold fileCapBytes; omega⟩
  · -- `identityKeyPairFile` (identical in `encodeDir`)
    exact hwf_fixed.2.1 _ (by unfold encodeDir; simp)
  · -- `registrationIdFile` (identical in `encodeDir`)
    exact hwf_fixed.2.1 _ (by unfold encodeDir; simp)
  · -- `identityFile ks.bobAddr.name` (same 33-byte payload as in `encodeDir`)
    cases hpid : stA.peerId with
    | none => rw [hpid] at hf_pid; cases hf_pid
    | some k =>
      rw [hpid] at hf_pid
      rcases List.mem_singleton.mp hf_pid with rfl
      have hk_len : k.serialize.length = 33 := by
        simp [IdentityKey.serialize, PublicKey.serialize]
      exact ⟨by dsimp only; omega, fun _ => by dsimp only; unfold fileCapBytes; omega⟩
  · -- All pre-key store files are byte-for-byte identical in `encodeDir`!
    have hmem_fixed : f ∈ encodeDir realPEParams stA := by
      unfold encodeDir
      rw [hsess]
      simp only [List.append_nil, List.mem_append, or_assoc]
      exact Or.inr (Or.inr hf_rest)
    exact hwf_fixed.2.1 f hmem_fixed

private theorem partyInvFor_update_session {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} {accepted : List HwBytes} {p : Participant}
    {st : PqParty} {d d' : DirectorySnapshot} {k : IdentityKey} {x : RecordExtras}
    {g' : GhostState HwBytes}
    (hinv : PartyInvFor interp P ks accepted p st d)
    (ht : st.trusts k = true)
    (hreach : (∃ g₀, ReachablePqxdhSessionFor P ks.aliceAddr ks.bobAddr st.me x g₀ ∧
        g₀.party = g'.party ∧ g₀.session = g'.session) ∧ g'.party = st.party)
    (hdeq : DirReadEquiv d' (filesOf (encodeDirForAddrs P
      (addrOfPair ks.alice ks.aliceAddr ks.bobAddr p)
      (peerOfPair ks.alice ks.aliceAddr ks.bobAddr p)
      { st with peerId := some k, session := some (x, g') })))
    (hpub : ∀ q, isPublicPath q = true → d' q = d q) :
    PartyInvFor interp P ks accepted p { st with peerId := some k, session := some (x, g') } d' := by
  have hpeer : some k = st.peerId := by
    unfold PqParty.trusts at ht
    rw [hinv.peerId_eq] at ht
    simp only [decide_eq_true_eq] at ht
    rw [hinv.peerId_eq, ht]
  refine ⟨hinv.party_eq, hinv.me_eq, hpeer.trans hinv.peerId_eq, hinv.signed_eq, hinv.oneTime_len,
    hinv.oneTime_entries, hinv.kyberOneTime_len, hinv.kyberOneTime_entries, hinv.kyberLastResort_inv,
    ?_, hdeq, ?_⟩
  · intro x₁ g₁ hs₁; rcases Prod.mk.inj (Option.some.inj hs₁) with ⟨rfl, rfl⟩; exact hreach
  · rcases hc : coinsOfParty ks p with ⟨coins, n⟩
    have hpm := hinv.public_matches; rw [hc] at hpm
    exact (partyPublicMatches_of_agree_public hpub).mpr hpm

private theorem initiateState_party_kg {X : UnreachedPqxdhPrimitives} {P : PEParams} {pty : Party}
    {me : CryptoVerification.E2E.LocalIdentity} {b : PreKeyBundleFields}
    {t : List.Vector (BitVec 8) initiateTapeLen} {x : RecordExtras} {g : GhostState HwBytes}
    (h : initiateState X P pty me b t = some (x, g)) : g.party = pty := by
  unfold initiateState at h
  split at h <;> [cases h; (dsimp only at h; split at h <;> [cases h;
    (rcases Option.some.inj h with ⟨_, rfl⟩; rfl)])]

private theorem partyInvFor_of_pqInitModel {interp : ExternInterpretation}
    {ks : KeygenSetup} {accepted : List HwBytes} {p : Participant}
    {st st' : PqParty} {d d' : DirectorySnapshot} {X : UnreachedPqxdhPrimitives}
    {b : PreKeyBundleFields} {tape : List.Vector (BitVec 8) initiateTapeLen} {out : HwBytes}
    (hinv : PartyInvFor interp realPEParams ks accepted p st d)
    (hmod : pqInitModelFor X realPEParams st b tape = some (some (st', out)))
    (hdeq : DirReadEquiv d' (filesOf (encodeDirForAddrs realPEParams
      (addrOfPair ks.alice ks.aliceAddr ks.bobAddr p)
      (peerOfPair ks.alice ks.aliceAddr ks.bobAddr p) st')))
    (hpub : ∀ q, isPublicPath q = true → d' q = d q) :
    out = [] ∧ PartyInvFor interp realPEParams ks accepted p st' d' := by
  unfold pqInitModelFor pqInitModel at hmod
  cases ht : st.trusts ⟨⟨b.idPub⟩⟩
  · simp [ht] at hmod
  · simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmod
    cases hi : initiateState X realPEParams st.party st.me b tape with
    | none => rw [hi] at hmod; cases hmod
    | some xg =>
      rcases xg with ⟨x, g⟩; rw [hi] at hmod
      rcases Option.some.inj (Option.some.inj hmod) with ⟨rfl, rfl⟩
      exact ⟨rfl, partyInvFor_update_session hinv ht
        ⟨⟨g, ReachablePqxdhSessionFor.initiate X st.party st.me b tape x g hi, rfl, rfl⟩,
          initiateState_party_kg hi⟩ hdeq hpub⟩

private theorem filesOf_encodeDirFor_none_imp_prev {W : PEParams} {aA aB : Address}
    (hA : ValidCliAddress aA) (hB : ValidCliAddress aB)
    {st st' : PqParty} {pid : IdentityKey} {xg : RecordExtras × GhostState HwBytes}
    (hst' : st' = { st with peerId := some pid, session := some xg })
    {p : String}
    (hnone : filesOf (encodeDirFor W aA aB st') p = none) :
    filesOf (encodeDirFor W aA aB st) p = none := by
  have hreg := regularFileList_encodeDirFor W aA aB hA hB st
  have hreg' := regularFileList_encodeDirFor W aA aB hA hB st'
  apply Symbolic.Swarm.CREF.Cli.filesOf_eq_none_of_forall_ne hreg
  intro f hf heq
  -- Every normalized path in `encodeDirFor W aA aB st` also occurs in `encodeDirFor W aA aB st'`.
  have hex : ∃ f' ∈ encodeDirFor W aA aB st', Arm64.normalizePath f'.1 = Arm64.normalizePath f.1 := by
    unfold encodeDirFor at hf ⊢
    simp only [hst', List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_flatten, or_assoc] at hf ⊢
    rcases hf with rfl | rfl | rfl | hf | hf | hf | hf | hf | hf
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · cases hpid : st.peerId <;> simp [hpid] at hf
      subst hf
      exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
    · cases hs : st.session <;> simp [hs] at hf
      subst hf
      exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩
    · exact ⟨f, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf))))), rfl⟩
    · exact ⟨f, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf)))))), rfl⟩
    · exact ⟨f, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf))))))), rfl⟩
    · exact ⟨f, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hf))))))), rfl⟩
  obtain ⟨f', hf', hne'⟩ := hex
  have hmem : filesOf (encodeDirFor W aA aB st') p ≠ none := by
    rw [Symbolic.Swarm.CREF.Cli.filesOf_eq_optFold hreg']
    have hstay : ∀ (m : List (String × HwBytes)) (v : HwBytes),
        m.foldl (fun acc x => if Arm64.normalizePath p == Arm64.normalizePath x.1 then some x.2 else acc) (some v) ≠ none := by
      intro m
      induction m with
      | nil => intro v; simp
      | cons b bs ihb =>
        intro v; simp only [List.foldl_cons]
        split_ifs
        · exact ihb b.2
        · exact ihb v
    have hfold : ∀ (l : List (String × HwBytes)) (acc : Option HwBytes),
        (∃ x ∈ l, Arm64.normalizePath p = Arm64.normalizePath x.1) →
        l.foldl (fun acc x => if Arm64.normalizePath p == Arm64.normalizePath x.1 then some x.2 else acc) acc ≠ none := by
      intro l
      induction l with
      | nil => intro _ ⟨_, hm, _⟩; cases hm
      | cons a tl ih =>
        intro acc ⟨x, hx, hxn⟩
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hx with rfl | htl
        · have hbeq : (Arm64.normalizePath p == Arm64.normalizePath x.1) = true := beq_iff_eq.mpr hxn
          rw [hbeq]; simp only [↓reduceIte]
          exact hstay tl x.2
        · exact ih _ ⟨x, htl, hxn⟩
    exact hfold _ none ⟨f', hf', heq.trans hne'.symm⟩
  exact hmem hnone

private theorem scrubDir_dirReadEquiv_of_encodeDirFor {ks : KeygenSetup} {stA stA' : PqParty}
    {b : PreKeyBundleFields} {tVec : List.Vector (BitVec 8) initiateTapeLen}
    {pid : IdentityKey} {xg : RecordExtras × GhostState HwBytes}
    {files : DirectorySnapshot}
    (hwf : KeygenSetupWF ks) (hpA : stA'.party = .A)
    {k : CryptoVerification.SignalSession.PqKyberKey}
    {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hklr : stA'.kyberLastResort = [(1#32, k, seen)])
    (hstA' : stA' = { stA with peerId := some pid, session := some xg })
    (hdeq : DirReadEquiv
      (filesOf ((pqInitInputsFor realPEParams ks.aliceAddr ks.bobAddr stA b tVec).files ++
        encodeDirFor realPEParams ks.aliceAddr ks.bobAddr stA'))
      files) :
    DirReadEquiv (scrubDir files)
      (filesOf (encodeDirForAddrs realPEParams ks.aliceAddr ks.bobAddr stA')) := by
  have henc := dirReadEquiv_encodeDirFor_encodeDirForAddrs realPEParams ks.aliceAddr ks.bobAddr
    hwf.2.1.1 hwf.2.1.2.1 hpA hklr
  have hreg := regularFileList_encodeDirForAddrs_kg realPEParams ks.aliceAddr hwf.2.1.2.1 stA'
  have hreg_stA := regularFileList_encodeDirFor realPEParams ks.aliceAddr ks.bobAddr
    hwf.2.1.1 hwf.2.1.2.1 stA
  have hreg_stA' := regularFileList_encodeDirFor realPEParams ks.aliceAddr ks.bobAddr
    hwf.2.1.1 hwf.2.1.2.1 stA'
  have hreg_pub := regularFileList_bundle_files (publicBundleOf b)
  have hreg_c : RegularFileList [(coinsFile, tVec.toList)] :=
    regularFile_root (by decide) (by decide) (by decide) (by decide)
  have hobs_eq : ∀ p, samePath p coinsFile = false →
      (Arm64.normalizePath p).head? ≠ some bundleDir →
      filesOf ((pqInitInputsFor realPEParams ks.aliceAddr ks.bobAddr stA b tVec).files ++
        encodeDirFor realPEParams ks.aliceAddr ks.bobAddr stA') p =
      filesOf (encodeDirFor realPEParams ks.aliceAddr ks.bobAddr stA') p := by
    intro p hnc hnb
    have hsplit : (pqInitInputsFor realPEParams ks.aliceAddr ks.bobAddr stA b tVec).files ++
        encodeDirFor realPEParams ks.aliceAddr ks.bobAddr stA' =
        (encodeDirFor realPEParams ks.aliceAddr ks.bobAddr stA ++
          ((publicBundleOf b).files bundleDir ++ [(coinsFile, tVec.toList)])) ++
        encodeDirFor realPEParams ks.aliceAddr ks.bobAddr stA' := by
      simp [pqInitInputsFor, LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor, List.append_assoc]
    rw [hsplit,
      Symbolic.Swarm.CREF.Cli.filesOf_append_of_regular (hreg_stA.append (hreg_pub.append hreg_c)) hreg_stA',
      Symbolic.Swarm.CREF.Cli.filesOf_append_of_regular hreg_stA (hreg_pub.append hreg_c)]
    have hextra_none : filesOf (((publicBundleOf b).files bundleDir) ++ [(coinsFile, tVec.toList)]) p = none := by
      apply Symbolic.Swarm.CREF.Cli.filesOf_eq_none_of_forall_ne (hreg_pub.append hreg_c)
      intro f hf heq
      rcases List.mem_append.mp hf with h1 | h2
      · have hhd : (Arm64.normalizePath f.1).head? = some bundleDir := by
          unfold publicBundleOf CryptoVerification.SignalSession.PublicBundle.files at h1
          cases hb_opk : b.opk <;>
            simp [hb_opk] at h1 <;>
            rcases h1 with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
        exact hnb (by rw [heq]; exact hhd)
      · rcases List.mem_singleton.mp h2 with rfl
        have hsp : samePath p coinsFile = true := by
          unfold samePath; rw [heq]; simp
        rw [hnc] at hsp; cases hsp
    rw [hextra_none, Option.none_or]
    cases hc : filesOf (encodeDirFor realPEParams ks.aliceAddr ks.bobAddr stA') p with
    | some v => rfl
    | none =>
      rw [Option.none_or]
      exact filesOf_encodeDirFor_none_imp_prev hwf.2.1.1 hwf.2.1.2.1 hstA' hc
  have hscrub_enc : ∀ p, samePath p coinsFile = true ∨ (Arm64.normalizePath p).head? = some bundleDir →
      filesOf (encodeDirForAddrs realPEParams ks.aliceAddr ks.bobAddr stA') p = none := by
    intro p hsc
    apply Symbolic.Swarm.CREF.Cli.filesOf_eq_none_of_forall_ne hreg
    intro f hf heq
    have hnot_cb : Arm64.normalizePath f.1 ≠ ["coins"] ∧
        (Arm64.normalizePath f.1).head? ≠ some bundleDir := by
      unfold encodeDirForAddrs at hf
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
        List.mem_flatten, or_assoc] at hf
      rcases hf with rfl | rfl | rfl | hf | hf | hf | hf | hf | hf
      · exact ⟨by dsimp only; decide, by dsimp only; decide⟩
      · exact ⟨by dsimp only; decide, by dsimp only; decide⟩
      · exact ⟨by dsimp only; decide, by dsimp only; decide⟩
      · cases hpid : stA'.peerId <;> simp [hpid] at hf
        subst hf; rw [normalizePath_identityFile_of_valid hwf.2.1.2.1]; exact ⟨by simp, by simp [bundleDir]⟩
      · cases hs : stA'.session <;> simp [hs] at hf
        subst hf; rw [normalizePath_sessionFile_of_valid hwf.2.1.2.1]; exact ⟨by simp, by simp [bundleDir]⟩
      · obtain ⟨⟨i, _⟩, _, rfl⟩ := hf
        have h1 : Arm64.normalizePath (signedPreKeyFile i) = ["signed-pre-keys", toString i.toNat] := by
          unfold signedPreKeyFile
          exact normalizePath_dir_nat_kg (d := "signed-pre-keys") i.toNat
            (by decide) (by decide) (by decide)
        rw [h1]; exact ⟨by simp, by simp [bundleDir]⟩
      · obtain ⟨⟨i, _⟩, _, rfl⟩ := hf
        have h1 : Arm64.normalizePath (oneTimePreKeyFile i) = ["one-time-pre-keys", toString i.toNat] := by
          unfold oneTimePreKeyFile
          exact normalizePath_dir_nat_kg (d := "one-time-pre-keys") i.toNat
            (by decide) (by decide) (by decide)
        rw [h1]; exact ⟨by simp, by simp [bundleDir]⟩
      · obtain ⟨⟨i, _⟩, _, rfl⟩ := hf
        have h1 : Arm64.normalizePath (oneTimeKyberPreKeyFile i) =
            ["one-time-kyber-pre-keys", toString i.toNat] := by
          unfold oneTimeKyberPreKeyFile
          exact normalizePath_dir_nat_kg (d := "one-time-kyber-pre-keys") i.toNat
            (by decide) (by decide) (by decide)
        rw [h1]; exact ⟨by simp, by simp [bundleDir]⟩
      · obtain ⟨l, ⟨⟨i, _, _⟩, _, rfl⟩, hl⟩ := hf
        rcases List.mem_cons.mp hl with rfl | hl'
        · have h1 : Arm64.normalizePath (lastResortKyberPreKeyFile i) =
              ["last-resort-kyber-pre-keys", toString i.toNat] := by
            unfold lastResortKyberPreKeyFile
            exact normalizePath_dir_nat_kg (d := "last-resort-kyber-pre-keys") i.toNat
              (by decide) (by decide) (by decide)
          rw [h1]; exact ⟨by simp, by simp [bundleDir]⟩
        · split at hl'
          · cases hl'
          · rcases List.mem_singleton.mp hl' with rfl
            rw [normalizePath_baseKeysFile]; exact ⟨by simp, by simp [bundleDir]⟩
    rcases hsc with hcoins | hbun
    · unfold samePath at hcoins
      have hc_eq : Arm64.normalizePath p = ["coins"] := by
        simpa [show Arm64.normalizePath coinsFile = ["coins"] by decide] using beq_iff_eq.mp hcoins
      exact hnot_cb.1 (heq.symm.trans hc_eq)
    · exact hnot_cb.2 (by rw [← heq]; exact hbun)
  refine ⟨fun p hpub hnbk => ?_, fun idx => ?_⟩
  · unfold scrubDir
    by_cases hsc : (samePath p coinsFile || ((Arm64.normalizePath p).head? == some bundleDir)) = true
    · simp only [hsc, ↓reduceIte]
      have hdisj : samePath p coinsFile = true ∨ (Arm64.normalizePath p).head? = some bundleDir := by
        rcases Bool.or_eq_true_iff.mp hsc with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (beq_iff_eq.mp h2)
      exact (hscrub_enc p hdisj).symm
    · simp only [Bool.not_eq_true] at hsc
      simp only [hsc, Bool.false_eq_true, ↓reduceIte]
      have hnc : samePath p coinsFile = false := by
        cases h1 : samePath p coinsFile
        · rfl
        · have htr : (samePath p coinsFile || ((Arm64.normalizePath p).head? == some bundleDir)) = true := by
            simp [h1]
          rw [hsc] at htr; cases htr
      have hnb : (Arm64.normalizePath p).head? ≠ some bundleDir := by
        intro h2
        have htr : (samePath p coinsFile || ((Arm64.normalizePath p).head? == some bundleDir)) = true := by
          simp [h2]
        rw [hsc] at htr; cases htr
      rw [← hdeq.1 p hpub hnbk, hobs_eq p hnc hnb, henc.1 p hpub hnbk]
  · have hnc : samePath (baseKeysFile idx) coinsFile = false := by
      unfold samePath
      rw [normalizePath_baseKeysFile, show Arm64.normalizePath coinsFile = ["coins"] by decide]
      simp
    have hnb : (Arm64.normalizePath (baseKeysFile idx)).head? ≠ some bundleDir := by
      rw [normalizePath_baseKeysFile]; simp [bundleDir]
    have hsc_bk : (samePath (baseKeysFile idx) coinsFile ||
        ((Arm64.normalizePath (baseKeysFile idx)).head? == some bundleDir)) = false := by
      unfold samePath
      rw [normalizePath_baseKeysFile, show Arm64.normalizePath coinsFile = ["coins"] by decide]
      simp [bundleDir]
    unfold scrubDir
    rw [hsc_bk]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← hdeq.2 idx, hobs_eq _ hnc hnb, henc.2 idx]

private theorem scrubDir_dirReadEquiv_after_reject {ks : KeygenSetup}
    {d files : DirectorySnapshot} {stA : PqParty}
    {b : PreKeyBundleFields} {tVec : List.Vector (BitVec 8) initiateTapeLen}
    (hwf : KeygenSetupWF ks) (hpA : stA.party = .A)
    {k : CryptoVerification.SignalSession.PqKyberKey}
    {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hklr : stA.kyberLastResort = [(1#32, k, seen)])
    (hdeq_d : DirReadEquiv d (filesOf (encodeDirForAddrs realPEParams ks.aliceAddr ks.bobAddr stA)))
    (hdeq_out : DirReadEquiv
      (filesOf (pqInitInputsFor realPEParams ks.aliceAddr ks.bobAddr stA b tVec).files) files) :
    DirReadEquiv (scrubDir files) d := by
  have hreg_enc := regularFileList_encodeDirFor realPEParams ks.aliceAddr ks.bobAddr
    hwf.2.1.1 hwf.2.1.2.1 stA
  have hreg_pub := regularFileList_bundle_files (publicBundleOf b)
  have hreg_c : RegularFileList [(coinsFile, tVec.toList)] :=
    regularFile_root (by decide) (by decide) (by decide) (by decide)
  have hextra_none : ∀ p, samePath p coinsFile = false →
      (Arm64.normalizePath p).head? ≠ some bundleDir →
      filesOf (((publicBundleOf b).files bundleDir) ++ [(coinsFile, tVec.toList)]) p = none := by
    intro p hnc hnb
    apply Symbolic.Swarm.CREF.Cli.filesOf_eq_none_of_forall_ne (hreg_pub.append hreg_c)
    intro f hf heq
    rcases List.mem_append.mp hf with hfb | hfc
    · have hhd : (Arm64.normalizePath f.1).head? = some bundleDir := by
        unfold publicBundleOf CryptoVerification.SignalSession.PublicBundle.files at hfb
        cases hb_opk : b.opk <;>
          simp [hb_opk] at hfb <;>
          rcases hfb with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
      exact hnb (by rw [heq]; exact hhd)
    · rw [List.mem_singleton.mp hfc] at heq
      have hc : samePath p coinsFile = true := by
        unfold samePath; rw [heq]; simp
      rw [hc] at hnc; cases hnc
  have hscrub_mod : DirReadEquiv (scrubDir files)
      (filesOf (encodeDirForAddrs realPEParams ks.aliceAddr ks.bobAddr stA)) := by
    have henc := dirReadEquiv_encodeDirFor_encodeDirForAddrs realPEParams ks.aliceAddr ks.bobAddr
      hwf.2.1.1 hwf.2.1.2.1 hpA hklr
    have hdeq_scrub_in : DirReadEquiv (filesOf (encodeDirFor realPEParams ks.aliceAddr ks.bobAddr stA))
        (scrubDir files) := by
      refine ⟨fun p hpub hnbk => ?_, fun idx => ?_⟩
      · unfold scrubDir
        by_cases hsc : (samePath p coinsFile || ((Arm64.normalizePath p).head? == some bundleDir)) = true
        · simp only [hsc, ↓reduceIte]
          apply Symbolic.Swarm.CREF.Cli.filesOf_eq_none_of_forall_ne hreg_enc
          intro f hf heq
          have hnot_cb : Arm64.normalizePath f.1 ≠ ["coins"] ∧
              (Arm64.normalizePath f.1).head? ≠ some bundleDir := by
            unfold encodeDirFor at hf
            rw [hpA] at hf
            simp only [addrOfParty, Party.other, List.mem_append, List.mem_cons, List.not_mem_nil,
              or_false, List.mem_map, List.mem_flatten, or_assoc] at hf
            rcases hf with rfl | rfl | rfl | hf | hf | hf | hf | hf | hf
            · exact ⟨by dsimp only; decide, by dsimp only; decide⟩
            · exact ⟨by dsimp only; decide, by dsimp only; decide⟩
            · exact ⟨by dsimp only; decide, by dsimp only; decide⟩
            · cases hpid : stA.peerId <;> simp [hpid] at hf
              subst hf; rw [normalizePath_identityFile_of_valid hwf.2.1.2.1]; exact ⟨by simp, by simp [bundleDir]⟩
            · cases hs : stA.session <;> simp [hs] at hf
              subst hf; rw [normalizePath_sessionFile_of_valid hwf.2.1.2.1]; exact ⟨by simp, by simp [bundleDir]⟩
            · obtain ⟨⟨i, _⟩, _, rfl⟩ := hf
              have h1 : Arm64.normalizePath (signedPreKeyFile i) = ["signed-pre-keys", toString i.toNat] := by
                unfold signedPreKeyFile
                exact normalizePath_dir_nat_kg (d := "signed-pre-keys") i.toNat
                  (by decide) (by decide) (by decide)
              rw [h1]; exact ⟨by simp, by simp [bundleDir]⟩
            · obtain ⟨⟨i, _⟩, _, rfl⟩ := hf
              have h1 : Arm64.normalizePath (oneTimePreKeyFile i) = ["one-time-pre-keys", toString i.toNat] := by
                unfold oneTimePreKeyFile
                exact normalizePath_dir_nat_kg (d := "one-time-pre-keys") i.toNat
                  (by decide) (by decide) (by decide)
              rw [h1]; exact ⟨by simp, by simp [bundleDir]⟩
            · obtain ⟨⟨i, _⟩, _, rfl⟩ := hf
              have h1 : Arm64.normalizePath (oneTimeKyberPreKeyFile i) =
                  ["one-time-kyber-pre-keys", toString i.toNat] := by
                unfold oneTimeKyberPreKeyFile
                exact normalizePath_dir_nat_kg (d := "one-time-kyber-pre-keys") i.toNat
                  (by decide) (by decide) (by decide)
              rw [h1]; exact ⟨by simp, by simp [bundleDir]⟩
            · obtain ⟨l, ⟨⟨i, _, _⟩, _, rfl⟩, hl⟩ := hf
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl
              · have h1 : Arm64.normalizePath (lastResortKyberPreKeyFile i) =
                    ["last-resort-kyber-pre-keys", toString i.toNat] := by
                  unfold lastResortKyberPreKeyFile
                  exact normalizePath_dir_nat_kg (d := "last-resort-kyber-pre-keys") i.toNat
                    (by decide) (by decide) (by decide)
                rw [h1]; exact ⟨by simp, by simp [bundleDir]⟩
              · rw [normalizePath_baseKeysFile]; exact ⟨by simp, by simp [bundleDir]⟩
          rcases Bool.or_eq_true_iff.mp hsc with h1 | h2
          · unfold samePath at h1
            have hc_eq : Arm64.normalizePath p = ["coins"] := by
              simpa [show Arm64.normalizePath coinsFile = ["coins"] by decide] using beq_iff_eq.mp h1
            exact hnot_cb.1 (heq.symm.trans hc_eq)
          · exact hnot_cb.2 (by rw [← heq]; exact beq_iff_eq.mp h2)
        · simp only [Bool.not_eq_true] at hsc
          simp only [hsc, Bool.false_eq_true, ↓reduceIte]
          rw [← hdeq_out.1 p hpub hnbk]
          dsimp only [pqInitInputsFor, LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor]
          rw [List.append_assoc,
              Symbolic.Swarm.CREF.Cli.filesOf_append_of_regular hreg_enc (hreg_pub.append hreg_c)]
          have hnc : samePath p coinsFile = false := by
            cases h1 : samePath p coinsFile <;> simp_all
          have hnb : (Arm64.normalizePath p).head? ≠ some bundleDir := by
            intro h2
            have htr : (samePath p coinsFile || ((Arm64.normalizePath p).head? == some bundleDir)) = true := by
              simp [h2]
            rw [hsc] at htr; cases htr
          rw [hextra_none p hnc hnb]; rfl
      · have hsc_bk : (samePath (baseKeysFile idx) coinsFile ||
            ((Arm64.normalizePath (baseKeysFile idx)).head? == some bundleDir)) = false := by
          unfold samePath
          rw [normalizePath_baseKeysFile, show Arm64.normalizePath coinsFile = ["coins"] by decide]
          simp [bundleDir]
        unfold scrubDir; rw [hsc_bk]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← hdeq_out.2 idx]
        dsimp only [pqInitInputsFor, LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor]
        rw [List.append_assoc,
            Symbolic.Swarm.CREF.Cli.filesOf_append_of_regular hreg_enc (hreg_pub.append hreg_c)]
        have hnc : samePath (baseKeysFile idx) coinsFile = false := by
          unfold samePath
          rw [normalizePath_baseKeysFile, show Arm64.normalizePath coinsFile = ["coins"] by decide]
          simp
        have hnb : (Arm64.normalizePath (baseKeysFile idx)).head? ≠ some bundleDir := by
          rw [normalizePath_baseKeysFile]; simp [bundleDir]
        rw [hextra_none (baseKeysFile idx) hnc hnb]; rfl
    exact dirReadEquiv_trans (dirReadEquiv_symm hdeq_scrub_in) henc
  exact dirReadEquiv_trans hscrub_mod (dirReadEquiv_symm hdeq_d)

private theorem scrubDir_public_eq_after_init {c : CliCallKg} {d files : DirectorySnapshot}
    {i : Inputs}
    (hreg_b : RegularFileList c.bundle)
    (hbundle_pub_none : ∀ p, isPublicPath p = true → filesOf c.bundle p = none)
    (hin_files : ∀ p, p ∉ stdioPaths → filesOf i.files p = (filesOf c.extra p).or (d p))
    (hpub_out : ∀ p, isPublicPath p = true → files p = filesOf i.files p) :
    ∀ p, isPublicPath p = true → scrubDir files p = d p := by
  intro p hp
  rw [scrubDir_of_isPublicPath files hp, hpub_out p hp]
  have hns : p ∉ stdioPaths := fun hstd => by
    have h1 : Arm64.normalizePath p ∈ stdioPaths.map Arm64.normalizePath := List.mem_map_of_mem hstd
    rw [normalizePath_stdioPaths] at h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    unfold isPublicPath at hp
    rcases h1 with h | h | h <;> (rw [h] at hp; cases hp)
  rw [hin_files p hns]
  have hreg_c : RegularFileList [(coinsFile, c.coins)] :=
    regularFile_root (by decide) (by decide) (by decide) (by decide)
  have hc_none : filesOf [(coinsFile, c.coins)] p = none := by
    apply Symbolic.Swarm.CREF.Cli.filesOf_eq_none_of_forall_ne hreg_c
    intro f hf heq; rw [List.mem_singleton.mp hf] at heq; dsimp only at heq
    unfold isPublicPath at hp
    rw [heq] at hp; exact absurd hp (by decide)
  unfold CliCallKg.extra
  rw [Symbolic.Swarm.CREF.Cli.filesOf_append_of_regular hreg_b hreg_c, hc_none,
      hbundle_pub_none p hp]
  rfl

/-! ## 2. Directory-Opaque Multi-Key Bundle Bridge (`bundleFromPublic` → `PreKeyBundleFields`) -/

private theorem bundleFromPublic_public_none (d : DirectorySnapshot)
    (kpkChoice : Sum Unit Nat) (opkChoice : Option Nat) (p : String) (hp : isPublicPath p = true) :
    filesOf (bundleFromPublic d kpkChoice opkChoice) p = none := by
  apply Symbolic.Swarm.CREF.Cli.filesOf_eq_none_of_forall_ne
    (regularFileList_bundleFromPublic d kpkChoice opkChoice)
  intro f hf heq
  have hhd : (Arm64.normalizePath f.1).head? = some bundleDir := by
    unfold bundleFromPublic at hf
    cases opkChoice with
    | none =>
      simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> (dsimp only; decide)
    | some _ =>
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with (rfl | rfl | rfl | rfl) | rfl <;> (dsimp only; decide)
  unfold isPublicPath at hp
  rw [heq] at hp
  cases hnf : Arm64.normalizePath f.1 with
  | nil => rw [hnf] at hhd; cases hhd
  | cons hd tl =>
    rw [hnf] at hhd hp
    injection hhd with hhd'; subst hhd'
    cases hp

private theorem extractLsb'_append_eq_init_kg {W : Nat} (b : BitVec W) (s₂ s₁ n₂ n₁ : Nat)
    (h : s₂ = s₁ + n₁) : b.extractLsb' s₂ n₂ ++ b.extractLsb' s₁ n₁ = b.extractLsb' s₁ (n₂ + n₁) := by
  subst h; ext i hi; simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  split <;> [rfl; (congr 1; omega)]

private theorem decodeLe32_comp_le32_kg (v : BitVec 32) :
    DY.Libsignal.Composed.Refinement.decodeLe32 (DY.Libsignal.Composed.Refinement.le32 v) = v := by
  rw [Symbolic.Swarm.CREF.Cli.Slots.comp_le32_eq_toLEBytes4]
  simp only [CryptoVerification.LibsignalAesCbc.toLEBytes, List.ofFn_succ, List.ofFn_zero,
    Fin.val_zero, Fin.val_succ, DY.Libsignal.Composed.Refinement.decodeLe32,
    DY.Libsignal.PQXDH.Refinement.bundleU32, Option.getD_some]
  rw [extractLsb'_append_eq_init_kg v 24 16 8 8 rfl, extractLsb'_append_eq_init_kg v 16 8 16 8 rfl,
    extractLsb'_append_eq_init_kg v 8 0 24 8 rfl]
  ext i hi; simp

private theorem le32_inj_kg {a b : BitVec 32}
    (h : DY.Libsignal.Composed.Refinement.le32 a = DY.Libsignal.Composed.Refinement.le32 b) :
    a = b := by
  have h1 := congrArg DY.Libsignal.Composed.Refinement.decodeLe32 h
  simpa [decodeLe32_comp_le32_kg] using h1

private theorem list_append_inj_of_len {α : Type} {a₁ a₂ b₁ b₂ : List α}
    (h : a₁ ++ b₁ = a₂ ++ b₂) (hlen : a₁.length = a₂.length) :
    a₁ = a₂ ∧ b₁ = b₂ :=
  List.append_inj h hlen

/-- Exact byte-level field extraction from `bundleFromPublic kb.rawDirB kpkChoice opkChoice`
matching Bob's `PartyPublicMatches` and setup-trace keys for arbitrary `0 ≤ ks.nB ≤ 100`. -/
private theorem keygenBoot_bundleFromPublic_fields
    {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    (hmod : KeygenRunMatchesModel Rel)
    (hcontracts : ExternContractsHoldKeygen interp)
    (hmatch : RealPrimsMatchKg interp)
    (hwf : KeygenSetupWF ks)
    (kpkChoice : Sum Unit Nat) (opkChoice : Option Nat)
    (hchoice : ValidBundleChoice ks.nB kpkChoice opkChoice) :
    ∃ b : PreKeyBundleFields,
      filesOf (bundleFromPublic kb.rawDirB kpkChoice opkChoice) =
        filesOf ((publicBundleOf b).files bundleDir) ∧
      b.idPub.toList = pubBytes interp (keygenIkSec ks.coinsB) ∧
      b.regId = keygenRegId ks.coinsB ∧
      b.spkId = 1#32 ∧
      b.spkPub.toList = pubBytes interp (keygenSpkSec ks.coinsB) ∧
      b.spkSig.toList = (realOpaqueSem interp).sign (keygenIkSec ks.coinsB)
        (keygenSpkNonce ks.coinsB) (ecKey (pubBytes interp (keygenSpkSec ks.coinsB))) ∧
      (match (generalizing := false) kpkChoice with
       | .inl () =>
         b.kpkId = 1#32 ∧
         b.kpkPub.toList = (realOpaqueSem interp).kemPk (keygenLrKyberSeed ks.coinsB) ∧
         b.kpkSig.toList = (realOpaqueSem interp).sign (keygenIkSec ks.coinsB)
           (keygenLrKyberNonce ks.coinsB)
           (kyberKey ((realOpaqueSem interp).kemPk (keygenLrKyberSeed ks.coinsB)))
       | .inr kid =>
         2 ≤ kid ∧ kid ≤ ks.nB + 1 ∧
         b.kpkId = BitVec.ofNat 32 kid ∧
         b.kpkPub.toList = (realOpaqueSem interp).kemPk (keygenOtKyberSeed ks.coinsB (kid - 2)) ∧
         b.kpkSig.toList = (realOpaqueSem interp).sign (keygenIkSec ks.coinsB)
           (keygenOtKyberNonce ks.coinsB (kid - 2))
           (kyberKey ((realOpaqueSem interp).kemPk (keygenOtKyberSeed ks.coinsB (kid - 2))))) ∧
      (match (generalizing := false) opkChoice with
       | none => b.opk = none
       | some oid =>
         1 ≤ oid ∧ oid ≤ ks.nB ∧
         ∃ okVec : List.Vector (BitVec 8) 32,
           b.opk = some (BitVec.ofNat 32 oid, okVec) ∧
           okVec.toList = pubBytes interp (keygenOpkSec ks.coinsB (oid - 1))) := by
  obtain ⟨b, hb_eq⟩ := Symbolic.Proofs.Keygen.BootBridge.keygenBoot_bundleFromPublic_eq
    hmod ks hwf kb kpkChoice opkChoice hchoice
  have hpubB : PartyPublicMatches interp (realOpaqueSem interp) ks.coinsB ks.nB kb.rawDirB :=
    (Symbolic.Proofs.Keygen.BootBridge.keygenBoot_publicMatches hmod interp hcontracts hmatch ks hwf kb).2
  have hreg_lhs := regularFileList_bundleFromPublic kb.rawDirB kpkChoice opkChoice
  have hreg_rhs := regularFileList_bundle_files (publicBundleOf b)
  have hpt : ∀ p, filesOf (bundleFromPublic kb.rawDirB kpkChoice opkChoice) p =
      filesOf ((publicBundleOf b).files bundleDir) p := fun p => congrFun hb_eq p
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
  have hlhs_id : filesOf (bundleFromPublic kb.rawDirB kpkChoice opkChoice) "bundle/identity-key" =
      some ((kb.rawDirB "public/identity-key").getD []) := by
    rw [Symbolic.Swarm.CREF.Cli.filesOf_eq_optFold hreg_lhs]
    cases opkChoice with
    | none => simp [bundleFromPublic, hn1, hn2, hn3, hn4, hn1']
    | some _ => simp [bundleFromPublic, hn1, hn2, hn3, hn4, hn5, hn1']
  have hlhs_reg : filesOf (bundleFromPublic kb.rawDirB kpkChoice opkChoice) "bundle/registration-id" =
      some ((kb.rawDirB "public/registration-id").getD []) := by
    rw [Symbolic.Swarm.CREF.Cli.filesOf_eq_optFold hreg_lhs]
    cases opkChoice with
    | none => simp [bundleFromPublic, hn1, hn2, hn3, hn4, hn2']
    | some _ => simp [bundleFromPublic, hn1, hn2, hn3, hn4, hn5, hn2']
  have hlhs_spk : filesOf (bundleFromPublic kb.rawDirB kpkChoice opkChoice) "bundle/signed-pre-key" =
      some ((kb.rawDirB "public/signed-pre-keys/1").getD []) := by
    rw [Symbolic.Swarm.CREF.Cli.filesOf_eq_optFold hreg_lhs]
    cases opkChoice with
    | none => simp [bundleFromPublic, hn1, hn2, hn3, hn4, hn3']
    | some _ => simp [bundleFromPublic, hn1, hn2, hn3, hn4, hn5, hn3']
  have hlhs_kpk : filesOf (bundleFromPublic kb.rawDirB kpkChoice opkChoice) "bundle/kyber-pre-key" =
      some ((kb.rawDirB (match kpkChoice with
        | .inl () => "public/last-resort-kyber-pre-keys/1"
        | .inr id => "public/one-time-kyber-pre-keys/" ++ toString id)).getD []) := by
    rw [Symbolic.Swarm.CREF.Cli.filesOf_eq_optFold hreg_lhs]
    cases kpkChoice with
    | inl u =>
      cases u
      cases opkChoice with
      | none => simp [bundleFromPublic, hn1, hn2, hn3, hn4, hn4']
      | some _ => simp [bundleFromPublic, hn1, hn2, hn3, hn4, hn5, hn4']
    | inr id =>
      cases opkChoice with
      | none => simp [bundleFromPublic, hn1, hn2, hn3, hn4, hn4']
      | some _ => simp [bundleFromPublic, hn1, hn2, hn3, hn4, hn5, hn4']
  have hlhs_opk : filesOf (bundleFromPublic kb.rawDirB kpkChoice opkChoice) "bundle/one-time-pre-key" =
      match opkChoice with
      | none => none
      | some id => some ((kb.rawDirB ("public/one-time-pre-keys/" ++ toString id)).getD []) := by
    rw [Symbolic.Swarm.CREF.Cli.filesOf_eq_optFold hreg_lhs]
    cases opkChoice with
    | none => simp [bundleFromPublic, hn1, hn2, hn3, hn4, hn5']
    | some _ => simp [bundleFromPublic, hn1, hn2, hn3, hn4, hn5, hn5']
  have hrhs_id : filesOf ((publicBundleOf b).files bundleDir) "bundle/identity-key" =
      some (djbKey b.idPub) := by
    rw [Symbolic.Swarm.CREF.Cli.filesOf_eq_optFold hreg_rhs]
    cases hopk : b.opk with
    | none => simp [publicBundleOf, CryptoVerification.SignalSession.PublicBundle.files, hopk, hn1, hn2, hn3, hn4, hn1']
    | some _ => simp [publicBundleOf, CryptoVerification.SignalSession.PublicBundle.files, hopk, hn1, hn2, hn3, hn4, hn5, hn1']
  have hrhs_reg : filesOf ((publicBundleOf b).files bundleDir) "bundle/registration-id" =
      some (CryptoVerification.SignalSession.le32 b.regId) := by
    rw [Symbolic.Swarm.CREF.Cli.filesOf_eq_optFold hreg_rhs]
    cases hopk : b.opk with
    | none => simp [publicBundleOf, CryptoVerification.SignalSession.PublicBundle.files, hopk, hn1, hn2, hn3, hn4, hn2']
    | some _ => simp [publicBundleOf, CryptoVerification.SignalSession.PublicBundle.files, hopk, hn1, hn2, hn3, hn4, hn5, hn2']
  have hrhs_spk : filesOf ((publicBundleOf b).files bundleDir) "bundle/signed-pre-key" =
      some (CryptoVerification.SignalSession.le32 b.spkId ++ djbKey b.spkPub ++ b.spkSig.toList) := by
    rw [Symbolic.Swarm.CREF.Cli.filesOf_eq_optFold hreg_rhs]
    cases hopk : b.opk with
    | none => simp [publicBundleOf, CryptoVerification.SignalSession.PublicBundle.files, hopk, hn1, hn2, hn3, hn4, hn3']
    | some _ => simp [publicBundleOf, CryptoVerification.SignalSession.PublicBundle.files, hopk, hn1, hn2, hn3, hn4, hn5, hn3']
  have hrhs_kpk : filesOf ((publicBundleOf b).files bundleDir) "bundle/kyber-pre-key" =
      some (CryptoVerification.SignalSession.le32 b.kpkId ++
        CryptoVerification.E2E.kyberKey b.kpkPub ++ b.kpkSig.toList) := by
    rw [Symbolic.Swarm.CREF.Cli.filesOf_eq_optFold hreg_rhs]
    cases hopk : b.opk with
    | none => simp [publicBundleOf, CryptoVerification.SignalSession.PublicBundle.files, hopk, hn1, hn2, hn3, hn4, hn4']
    | some _ => simp [publicBundleOf, CryptoVerification.SignalSession.PublicBundle.files, hopk, hn1, hn2, hn3, hn4, hn5, hn4']
  have hrhs_opk : filesOf ((publicBundleOf b).files bundleDir) "bundle/one-time-pre-key" =
      b.opk.map (fun (oid, ok) => CryptoVerification.SignalSession.le32 oid ++ djbKey ok) := by
    rw [Symbolic.Swarm.CREF.Cli.filesOf_eq_optFold hreg_rhs]
    cases hopk : b.opk with
    | none => simp [publicBundleOf, CryptoVerification.SignalSession.PublicBundle.files, hopk, hn1, hn2, hn3, hn4, hn5']
    | some _ => simp [publicBundleOf, CryptoVerification.SignalSession.PublicBundle.files, hopk, hn1, hn2, hn3, hn4, hn5, hn5']
  obtain ⟨hpub_id, hpub_reg, hpub_spk, hpub_lr, hpub_ot⟩ := hpubB
  have hid_eq : b.idPub.toList = pubBytes interp (keygenIkSec ks.coinsB) := by
    have h := hpt "bundle/identity-key"
    rw [hlhs_id, hrhs_id, hpub_id, Option.getD_some, Option.some.injEq] at h
    exact (List.cons.inj h).2.symm
  have hreg_eq : b.regId = keygenRegId ks.coinsB := by
    have h := hpt "bundle/registration-id"
    rw [hlhs_reg, hrhs_reg, hpub_reg, Option.getD_some, Option.some.injEq] at h
    exact le32_inj_kg h.symm
  have hspk_all : b.spkId = 1#32 ∧ b.spkPub.toList = pubBytes interp (keygenSpkSec ks.coinsB) ∧
      b.spkSig.toList = (realOpaqueSem interp).sign (keygenIkSec ks.coinsB)
        (keygenSpkNonce ks.coinsB) (ecKey (pubBytes interp (keygenSpkSec ks.coinsB))) := by
    have h := hpt "bundle/signed-pre-key"
    rw [hlhs_spk, hrhs_spk, hpub_spk, Option.getD_some, Option.some.injEq] at h
    have hlen_l4 : (DY.Libsignal.Composed.Refinement.le32 1#32).length =
        (CryptoVerification.SignalSession.le32 b.spkId).length := by
      simp [DY.Libsignal.Composed.Refinement.le32, CryptoVerification.SignalSession.le32]
    have hlen_pk : (ecKey (pubBytes interp (keygenSpkSec ks.coinsB))).length =
        (djbKey b.spkPub).length := by
      simp [ecKey, djbKey, pubBytes, hcontracts.1.x25519_public_key_length]
    rw [List.append_assoc, List.append_assoc] at h
    obtain ⟨h1, h23⟩ := list_append_inj_of_len h hlen_l4
    obtain ⟨h2, h3⟩ := list_append_inj_of_len h23 hlen_pk
    exact ⟨le32_inj_kg h1.symm, (List.cons.inj h2).2.symm, h3.symm⟩
  refine ⟨b, hb_eq, hid_eq, hreg_eq, hspk_all.1, hspk_all.2.1, hspk_all.2.2, ?_, ?_⟩
  · cases kpkChoice with
    | inl u =>
      cases u
      have h := hpt "bundle/kyber-pre-key"
      rw [hlhs_kpk, hrhs_kpk, hpub_lr, Option.getD_some, Option.some.injEq] at h
      have hlen_l4 : (DY.Libsignal.Composed.Refinement.le32 1#32).length =
          (CryptoVerification.SignalSession.le32 b.kpkId).length := by
        simp [DY.Libsignal.Composed.Refinement.le32, CryptoVerification.SignalSession.le32]
      have hlen_pk : (kyberKey ((realOpaqueSem interp).kemPk (keygenLrKyberSeed ks.coinsB))).length =
          (CryptoVerification.E2E.kyberKey b.kpkPub).length := by
        simp [kyberKey, CryptoVerification.E2E.kyberKey, realOpaqueSem, realKemPk, kyber1024KeyPair]
      rw [List.append_assoc, List.append_assoc] at h
      obtain ⟨h1, h23⟩ := list_append_inj_of_len h hlen_l4
      obtain ⟨h2, h3⟩ := list_append_inj_of_len h23 hlen_pk
      exact ⟨le32_inj_kg h1.symm, (List.cons.inj h2).2.symm, h3.symm⟩
    | inr kid =>
      obtain ⟨hk1, hk2⟩ := hchoice.1
      have hidx : kid - 2 < ks.nB := by omega
      have hstr : kid - 2 + 2 = kid := by omega
      have hpub_k := (hpub_ot (kid - 2) hidx).2
      rw [hstr] at hpub_k
      have h := hpt "bundle/kyber-pre-key"
      rw [hlhs_kpk, hrhs_kpk, hpub_k, Option.getD_some, Option.some.injEq] at h
      have hlen_l4 : (DY.Libsignal.Composed.Refinement.le32 (BitVec.ofNat 32 kid)).length =
          (CryptoVerification.SignalSession.le32 b.kpkId).length := by
        simp [DY.Libsignal.Composed.Refinement.le32, CryptoVerification.SignalSession.le32]
      have hlen_pk : (kyberKey ((realOpaqueSem interp).kemPk (keygenOtKyberSeed ks.coinsB (kid - 2)))).length =
          (CryptoVerification.E2E.kyberKey b.kpkPub).length := by
        simp [kyberKey, CryptoVerification.E2E.kyberKey, realOpaqueSem, realKemPk, kyber1024KeyPair]
      rw [List.append_assoc, List.append_assoc] at h
      obtain ⟨h1, h23⟩ := list_append_inj_of_len h hlen_l4
      obtain ⟨h2, h3⟩ := list_append_inj_of_len h23 hlen_pk
      exact ⟨hk1, hk2, le32_inj_kg h1.symm, (List.cons.inj h2).2.symm, h3.symm⟩
  · cases opkChoice with
    | none =>
      have h := hpt "bundle/one-time-pre-key"
      rw [hlhs_opk, hrhs_opk] at h
      cases hb_opk : b.opk with
      | none => rfl
      | some _ => rw [hb_opk] at h; cases h
    | some oid =>
      obtain ⟨ho1, ho2⟩ := hchoice.2
      have hidx : oid - 1 < ks.nB := by omega
      have hstr : oid - 1 + 1 = oid := by omega
      have hpub_o := (hpub_ot (oid - 1) hidx).1
      rw [hstr] at hpub_o
      have h := hpt "bundle/one-time-pre-key"
      rw [hlhs_opk, hrhs_opk] at h; dsimp only at h
      rw [hpub_o, Option.getD_some] at h
      cases hb_opk : b.opk with
      | none => rw [hb_opk] at h; cases h
      | some okp =>
        rcases okp with ⟨bid, okVec⟩
        rw [hb_opk] at h
        simp only [Option.map_some, Option.some.injEq] at h
        have hlen_l4 : (DY.Libsignal.Composed.Refinement.le32 (BitVec.ofNat 32 oid)).length =
            (CryptoVerification.SignalSession.le32 bid).length := by
          simp [DY.Libsignal.Composed.Refinement.le32, CryptoVerification.SignalSession.le32]
        obtain ⟨h1, h2⟩ := list_append_inj_of_len h hlen_l4
        have hbid : bid = BitVec.ofNat 32 oid := le32_inj_kg h1.symm
        subst hbid
        exact ⟨ho1, ho2, okVec, rfl, (List.cons.inj h2).2.symm⟩

private theorem runInputKg_of_bundle_eq {c : CliCallKg} {peer : Address} {dir : String}
    {b : PreKeyBundleFields}
    (hcmd : c.cmd = .init peer dir)
    (hb_eq : filesOf c.bundle = filesOf ((publicBundleOf b).files bundleDir)) :
    runInputKg c = DY.Libsignal.Composed.Refinement.Cli.bundleBlob (publicBundleOf b) := by
  unfold runInputKg
  rw [hcmd, hb_eq,
      DY.Libsignal.Composed.Refinement.Cli.parseBundleFiles_publicBundleOf b]
  rfl

/-- Setup-trace `BundleHandles` selecting Bob's SPK (14/15), LR-Kyber (20/21) or OT-Kyber
(`30 + 10 * (kid - 2)` / `31 + 10 * (kid - 2)`), and optional OPK (`25 + 10 * (oid - 1)`). -/
private def initBundleHandlesKg (kpkChoice : Sum Unit Nat) (opkChoice : Option Nat) :
    BundleHandles where
  spk := 14
  spkSig := 15
  pqpk := match kpkChoice with | .inl () => 20 | .inr kid => 30 + 10 * (kid - 2)
  pqpkSig := match kpkChoice with | .inl () => 21 | .inr kid => 31 + 10 * (kid - 2)
  opk := opkChoice.map fun oid => 25 + 10 * (oid - 1)

private theorem slice_mid_kg (a b c : HwBytes) {pos len : Nat}
    (hp : a.length = pos) (hl : b.length = len) :
    DY.Libsignal.Composed.Refinement.slice (a ++ (b ++ c)) pos len = b := by
  unfold DY.Libsignal.Composed.Refinement.slice
  subst hp; subst hl
  rw [List.drop_left, List.take_left]

private theorem bundlePreKeyIdsKg_bundleBlob_publicBundleOf (bE : PreKeyBundleFields) :
    bundlePreKeyIdsKg (DY.Libsignal.Composed.Refinement.Cli.bundleBlob (publicBundleOf bE)) =
      (bE.opk.map Prod.fst, bE.spkId, bE.kpkId) := by
  have hlen_le32 : ∀ v : BitVec 32, (DY.Libsignal.Composed.Refinement.le32 v).length = 4 := by
    intro v; simp [DY.Libsignal.Composed.Refinement.le32, CryptoVerification.SignalSession.le32]
  have hlen_djb : ∀ v : List.Vector (BitVec 8) 32, (djbKey v).length = 33 := by
    intro v; simp [djbKey]
  have hlen_sig : ∀ v : List.Vector (BitVec 8) 64, v.toList.length = 64 := fun v => v.2
  cases hopk : bE.opk with
  | none =>
    have hblob : DY.Libsignal.Composed.Refinement.Cli.bundleBlob (publicBundleOf bE) =
        DY.Libsignal.Composed.Refinement.le32 bE.regId ++ (List.replicate 38 0#8 ++
          (DY.Libsignal.Composed.Refinement.le32 bE.spkId ++
            (djbKey bE.spkPub ++ (bE.spkSig.toList ++
              (DY.Libsignal.Composed.Refinement.le32 bE.kpkId ++
                (CryptoVerification.E2E.kyberKey bE.kpkPub ++
                  (bE.kpkSig.toList ++ djbKey bE.idPub))))))) := by
      unfold DY.Libsignal.Composed.Refinement.Cli.bundleBlob publicBundleOf
      rw [hopk]; simp [List.append_assoc]
    unfold bundlePreKeyIdsKg
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · unfold DY.Libsignal.PQXDH.Refinement.BundleBlob.opkId
        DY.Libsignal.PQXDH.Refinement.BundleBlob.hasOpkByte
      have h4 : (DY.Libsignal.Composed.Refinement.Cli.bundleBlob (publicBundleOf bE))[4]? = some 0#8 := by
        rw [hblob, List.getElem?_append_right (by rw [hlen_le32])]; simp [hlen_le32]
      rw [h4]; rfl
    · unfold DY.Libsignal.PQXDH.Refinement.BundleBlob.spkId
      rw [show DY.Libsignal.Composed.Refinement.Cli.bundleBlob (publicBundleOf bE) =
          (DY.Libsignal.Composed.Refinement.le32 bE.regId ++ List.replicate 38 0#8) ++
            (DY.Libsignal.Composed.Refinement.le32 bE.spkId ++
              (djbKey bE.spkPub ++ (bE.spkSig.toList ++
                (DY.Libsignal.Composed.Refinement.le32 bE.kpkId ++
                  (CryptoVerification.E2E.kyberKey bE.kpkPub ++
                    (bE.kpkSig.toList ++ djbKey bE.idPub)))))) by
          rw [hblob]; simp [List.append_assoc],
        slice_mid_kg _ _ _ (by simp [hlen_le32]) (hlen_le32 _), decodeLe32_comp_le32_kg]
    · unfold DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkId
      rw [show DY.Libsignal.Composed.Refinement.Cli.bundleBlob (publicBundleOf bE) =
          (DY.Libsignal.Composed.Refinement.le32 bE.regId ++ List.replicate 38 0#8 ++
            DY.Libsignal.Composed.Refinement.le32 bE.spkId ++ djbKey bE.spkPub ++ bE.spkSig.toList) ++
            (DY.Libsignal.Composed.Refinement.le32 bE.kpkId ++
              (CryptoVerification.E2E.kyberKey bE.kpkPub ++
                (bE.kpkSig.toList ++ djbKey bE.idPub))) by
          rw [hblob]; simp [List.append_assoc],
        slice_mid_kg _ _ _ (by simp [hlen_le32, hlen_djb, hlen_sig]) (hlen_le32 _), decodeLe32_comp_le32_kg]
  | some ik =>
    rcases ik with ⟨oid, okey⟩
    have hblob : DY.Libsignal.Composed.Refinement.Cli.bundleBlob (publicBundleOf bE) =
        DY.Libsignal.Composed.Refinement.le32 bE.regId ++ ([1#8] ++
          (DY.Libsignal.Composed.Refinement.le32 oid ++ (djbKey okey ++
            (DY.Libsignal.Composed.Refinement.le32 bE.spkId ++
              (djbKey bE.spkPub ++ (bE.spkSig.toList ++
                (DY.Libsignal.Composed.Refinement.le32 bE.kpkId ++
                  (CryptoVerification.E2E.kyberKey bE.kpkPub ++
                    (bE.kpkSig.toList ++ djbKey bE.idPub))))))))) := by
      unfold DY.Libsignal.Composed.Refinement.Cli.bundleBlob publicBundleOf
      rw [hopk]; simp [List.cons_append, List.append_assoc]
    unfold bundlePreKeyIdsKg
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · unfold DY.Libsignal.PQXDH.Refinement.BundleBlob.opkId
        DY.Libsignal.PQXDH.Refinement.BundleBlob.hasOpkByte
      have h4 : (DY.Libsignal.Composed.Refinement.Cli.bundleBlob (publicBundleOf bE))[4]? = some 1#8 := by
        rw [hblob, List.getElem?_append_right (by rw [hlen_le32])]; simp [hlen_le32]
      have hbeq : (some (1#8 : BitVec 8) == some 1#8) = true := by decide
      simp only [h4, hbeq, ↓reduceIte]
      rw [show DY.Libsignal.Composed.Refinement.Cli.bundleBlob (publicBundleOf bE) =
          (DY.Libsignal.Composed.Refinement.le32 bE.regId ++ [1#8]) ++
            (DY.Libsignal.Composed.Refinement.le32 oid ++ (djbKey okey ++
              (DY.Libsignal.Composed.Refinement.le32 bE.spkId ++
                (djbKey bE.spkPub ++ (bE.spkSig.toList ++
                  (DY.Libsignal.Composed.Refinement.le32 bE.kpkId ++
                    (CryptoVerification.E2E.kyberKey bE.kpkPub ++
                      (bE.kpkSig.toList ++ djbKey bE.idPub)))))))) by
          rw [hblob]; simp [List.append_assoc],
        slice_mid_kg _ _ _ (by simp [hlen_le32]) (hlen_le32 _), decodeLe32_comp_le32_kg]
      rfl
    · unfold DY.Libsignal.PQXDH.Refinement.BundleBlob.spkId
      rw [show DY.Libsignal.Composed.Refinement.Cli.bundleBlob (publicBundleOf bE) =
          (DY.Libsignal.Composed.Refinement.le32 bE.regId ++ [1#8] ++
            DY.Libsignal.Composed.Refinement.le32 oid ++ djbKey okey) ++
            (DY.Libsignal.Composed.Refinement.le32 bE.spkId ++
              (djbKey bE.spkPub ++ (bE.spkSig.toList ++
                (DY.Libsignal.Composed.Refinement.le32 bE.kpkId ++
                  (CryptoVerification.E2E.kyberKey bE.kpkPub ++
                    (bE.kpkSig.toList ++ djbKey bE.idPub)))))) by
          rw [hblob]; simp [List.append_assoc],
        slice_mid_kg _ _ _ (by simp [hlen_le32, hlen_djb]) (hlen_le32 _), decodeLe32_comp_le32_kg]
    · unfold DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkId
      rw [show DY.Libsignal.Composed.Refinement.Cli.bundleBlob (publicBundleOf bE) =
          (DY.Libsignal.Composed.Refinement.le32 bE.regId ++ [1#8] ++
            DY.Libsignal.Composed.Refinement.le32 oid ++ djbKey okey ++
            DY.Libsignal.Composed.Refinement.le32 bE.spkId ++ djbKey bE.spkPub ++ bE.spkSig.toList) ++
            (DY.Libsignal.Composed.Refinement.le32 bE.kpkId ++
              (CryptoVerification.E2E.kyberKey bE.kpkPub ++
                (bE.kpkSig.toList ++ djbKey bE.idPub))) by
          rw [hblob]; simp [List.append_assoc],
        slice_mid_kg _ _ _ (by simp [hlen_le32, hlen_djb, hlen_sig]) (hlen_le32 _), decodeLe32_comp_le32_kg]

private theorem bundleBlob_publicBundleOf_slices (bE : PreKeyBundleFields) :
    let bundle := DY.Libsignal.Composed.Refinement.Cli.bundleBlob (publicBundleOf bE)
    DY.Libsignal.PQXDH.Refinement.BundleBlob.spkPub bundle = djbKey bE.spkPub ∧
    DY.Libsignal.PQXDH.Refinement.BundleBlob.spkSig bundle = bE.spkSig.toList ∧
    DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkPub bundle =
      CryptoVerification.E2E.kyberKey bE.kpkPub ∧
    DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkSig bundle = bE.kpkSig.toList ∧
    (match bE.opk with
     | none => DY.Libsignal.PQXDH.Refinement.BundleBlob.hasOpkByte bundle = some 0#8
     | some (_, ok) =>
       DY.Libsignal.PQXDH.Refinement.BundleBlob.hasOpkByte bundle = some 1#8 ∧
       DY.Libsignal.PQXDH.Refinement.BundleBlob.opkPub bundle = djbKey ok) := by
  intro bundle
  have hlen_le32 : ∀ v : BitVec 32, (DY.Libsignal.Composed.Refinement.le32 v).length = 4 := by
    intro v; simp [DY.Libsignal.Composed.Refinement.le32, CryptoVerification.SignalSession.le32]
  have hlen_djb : ∀ v : List.Vector (BitVec 8) 32, (djbKey v).length = 33 := by
    intro v; simp [djbKey]
  have hlen_sig : ∀ v : List.Vector (BitVec 8) 64, v.toList.length = 64 := fun v => v.2
  have hlen_kyb : ∀ v : List.Vector (BitVec 8) 1568, (CryptoVerification.E2E.kyberKey v).length = 1569 := by
    intro v; simp [CryptoVerification.E2E.kyberKey]
  cases hopk : bE.opk with
  | none =>
    have hblob : bundle =
        DY.Libsignal.Composed.Refinement.le32 bE.regId ++ (List.replicate 38 0#8 ++
          (DY.Libsignal.Composed.Refinement.le32 bE.spkId ++
            (djbKey bE.spkPub ++ (bE.spkSig.toList ++
              (DY.Libsignal.Composed.Refinement.le32 bE.kpkId ++
                (CryptoVerification.E2E.kyberKey bE.kpkPub ++
                  (bE.kpkSig.toList ++ djbKey bE.idPub))))))) := by
      unfold bundle DY.Libsignal.Composed.Refinement.Cli.bundleBlob publicBundleOf
      rw [hopk]; simp [List.append_assoc]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold DY.Libsignal.PQXDH.Refinement.BundleBlob.spkPub
      rw [show bundle = (DY.Libsignal.Composed.Refinement.le32 bE.regId ++ List.replicate 38 0#8 ++
          DY.Libsignal.Composed.Refinement.le32 bE.spkId) ++ (djbKey bE.spkPub ++
            (bE.spkSig.toList ++ DY.Libsignal.Composed.Refinement.le32 bE.kpkId ++
              CryptoVerification.E2E.kyberKey bE.kpkPub ++ bE.kpkSig.toList ++ djbKey bE.idPub)) by
          rw [hblob]; simp [List.append_assoc],
        slice_mid_kg _ _ _ (by simp [hlen_le32]) (hlen_djb _)]
    · unfold DY.Libsignal.PQXDH.Refinement.BundleBlob.spkSig
      rw [show bundle = (DY.Libsignal.Composed.Refinement.le32 bE.regId ++ List.replicate 38 0#8 ++
          DY.Libsignal.Composed.Refinement.le32 bE.spkId ++ djbKey bE.spkPub) ++ (bE.spkSig.toList ++
            (DY.Libsignal.Composed.Refinement.le32 bE.kpkId ++
              CryptoVerification.E2E.kyberKey bE.kpkPub ++ bE.kpkSig.toList ++ djbKey bE.idPub)) by
          rw [hblob]; simp [List.append_assoc],
        slice_mid_kg _ _ _ (by simp [hlen_le32, hlen_djb]) (hlen_sig _)]
    · unfold DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkPub
      rw [show bundle = (DY.Libsignal.Composed.Refinement.le32 bE.regId ++ List.replicate 38 0#8 ++
          DY.Libsignal.Composed.Refinement.le32 bE.spkId ++ djbKey bE.spkPub ++ bE.spkSig.toList ++
          DY.Libsignal.Composed.Refinement.le32 bE.kpkId) ++ (CryptoVerification.E2E.kyberKey bE.kpkPub ++
            (bE.kpkSig.toList ++ djbKey bE.idPub)) by
          rw [hblob]; simp [List.append_assoc],
        slice_mid_kg _ _ _ (by simp [hlen_le32, hlen_djb, hlen_sig]) (hlen_kyb _)]
    · unfold DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkSig
      rw [show bundle = (DY.Libsignal.Composed.Refinement.le32 bE.regId ++ List.replicate 38 0#8 ++
          DY.Libsignal.Composed.Refinement.le32 bE.spkId ++ djbKey bE.spkPub ++ bE.spkSig.toList ++
          DY.Libsignal.Composed.Refinement.le32 bE.kpkId ++ CryptoVerification.E2E.kyberKey bE.kpkPub) ++
          (bE.kpkSig.toList ++ djbKey bE.idPub) by
          rw [hblob]; simp [List.append_assoc],
        slice_mid_kg _ _ _ (by simp [hlen_le32, hlen_djb, hlen_sig, hlen_kyb]) (hlen_sig _)]
    · unfold DY.Libsignal.PQXDH.Refinement.BundleBlob.hasOpkByte
      rw [hblob, List.getElem?_append_right (by rw [hlen_le32])]; simp [hlen_le32]
  | some ik =>
    rcases ik with ⟨oid, ok⟩
    have hblob : bundle =
        DY.Libsignal.Composed.Refinement.le32 bE.regId ++ ([1#8] ++
          (DY.Libsignal.Composed.Refinement.le32 oid ++ (djbKey ok ++
            (DY.Libsignal.Composed.Refinement.le32 bE.spkId ++
              (djbKey bE.spkPub ++ (bE.spkSig.toList ++
                (DY.Libsignal.Composed.Refinement.le32 bE.kpkId ++
                  (CryptoVerification.E2E.kyberKey bE.kpkPub ++
                    (bE.kpkSig.toList ++ djbKey bE.idPub))))))))) := by
      unfold bundle DY.Libsignal.Composed.Refinement.Cli.bundleBlob publicBundleOf
      rw [hopk]; simp [List.cons_append, List.append_assoc]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold DY.Libsignal.PQXDH.Refinement.BundleBlob.spkPub
      rw [show bundle = (DY.Libsignal.Composed.Refinement.le32 bE.regId ++ [1#8] ++
          DY.Libsignal.Composed.Refinement.le32 oid ++ djbKey ok ++
          DY.Libsignal.Composed.Refinement.le32 bE.spkId) ++ (djbKey bE.spkPub ++
            (bE.spkSig.toList ++ DY.Libsignal.Composed.Refinement.le32 bE.kpkId ++
              CryptoVerification.E2E.kyberKey bE.kpkPub ++ bE.kpkSig.toList ++ djbKey bE.idPub)) by
          rw [hblob]; simp [List.append_assoc],
        slice_mid_kg _ _ _ (by simp [hlen_le32, hlen_djb]) (hlen_djb _)]
    · unfold DY.Libsignal.PQXDH.Refinement.BundleBlob.spkSig
      rw [show bundle = (DY.Libsignal.Composed.Refinement.le32 bE.regId ++ [1#8] ++
          DY.Libsignal.Composed.Refinement.le32 oid ++ djbKey ok ++
          DY.Libsignal.Composed.Refinement.le32 bE.spkId ++ djbKey bE.spkPub) ++ (bE.spkSig.toList ++
            (DY.Libsignal.Composed.Refinement.le32 bE.kpkId ++
              CryptoVerification.E2E.kyberKey bE.kpkPub ++ bE.kpkSig.toList ++ djbKey bE.idPub)) by
          rw [hblob]; simp [List.append_assoc],
        slice_mid_kg _ _ _ (by simp [hlen_le32, hlen_djb]) (hlen_sig _)]
    · unfold DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkPub
      rw [show bundle = (DY.Libsignal.Composed.Refinement.le32 bE.regId ++ [1#8] ++
          DY.Libsignal.Composed.Refinement.le32 oid ++ djbKey ok ++
          DY.Libsignal.Composed.Refinement.le32 bE.spkId ++ djbKey bE.spkPub ++ bE.spkSig.toList ++
          DY.Libsignal.Composed.Refinement.le32 bE.kpkId) ++ (CryptoVerification.E2E.kyberKey bE.kpkPub ++
            (bE.kpkSig.toList ++ djbKey bE.idPub)) by
          rw [hblob]; simp [List.append_assoc],
        slice_mid_kg _ _ _ (by simp [hlen_le32, hlen_djb, hlen_sig]) (hlen_kyb _)]
    · unfold DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkSig
      rw [show bundle = (DY.Libsignal.Composed.Refinement.le32 bE.regId ++ [1#8] ++
          DY.Libsignal.Composed.Refinement.le32 oid ++ djbKey ok ++
          DY.Libsignal.Composed.Refinement.le32 bE.spkId ++ djbKey bE.spkPub ++ bE.spkSig.toList ++
          DY.Libsignal.Composed.Refinement.le32 bE.kpkId ++ CryptoVerification.E2E.kyberKey bE.kpkPub) ++
          (bE.kpkSig.toList ++ djbKey bE.idPub) by
          rw [hblob]; simp [List.append_assoc],
        slice_mid_kg _ _ _ (by simp [hlen_le32, hlen_djb, hlen_sig, hlen_kyb]) (hlen_sig _)]
    · unfold DY.Libsignal.PQXDH.Refinement.BundleBlob.hasOpkByte
      rw [hblob, List.getElem?_append_right (by rw [hlen_le32])]; simp [hlen_le32]
    · unfold DY.Libsignal.PQXDH.Refinement.BundleBlob.opkPub
      rw [show bundle = (DY.Libsignal.Composed.Refinement.le32 bE.regId ++ [1#8] ++
          DY.Libsignal.Composed.Refinement.le32 oid) ++ (djbKey ok ++
            (DY.Libsignal.Composed.Refinement.le32 bE.spkId ++ djbKey bE.spkPub ++ bE.spkSig.toList ++
              DY.Libsignal.Composed.Refinement.le32 bE.kpkId ++
              CryptoVerification.E2E.kyberKey bE.kpkPub ++ bE.kpkSig.toList ++ djbKey bE.idPub)) by
          rw [hblob]; simp [List.append_assoc],
        slice_mid_kg _ _ _ (by simp [hlen_le32]) (hlen_djb _)]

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
    (pqxdhSpqrSession realPEParams).init .a2b (CryptoGames.HKDF.bytesToKey32 pqr0) =
      (realOpaqueSem interp).init pqr0 [0#8] := by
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
    (realOpaqueSem interp).init pqr0 [0#8] =
      Symbolic.Swarm.SHARED.SpqrBytes.spqrInitOf interp pqr0 [0#8] := by
  have hF : CryptoVerification.SignalSession.realCrypto.F = sha256CompressFunction interp := hmatch.1
  unfold realOpaqueSem DY.Libsignal.Composed.Refinement.Keygen.realSpqrInitKg
    Symbolic.Swarm.SHARED.SpqrBytes.spqrInitOf Symbolic.Swarm.SHARED.SpqrBytes.spqrInitB
  dsimp only
  rw [hF]
  rfl

private theorem rootCreateChain_eq_gamma_createChain_kg
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hEq : ExternCryptoLawsHold interp) (hmatch : RealPrimsMatchKg interp)
    {rkTerm spkTerm dhsTerm : DY.Bytes}
    {rkBytes : HwBytes} {theirRatchetKey : PublicKey}
    {ephACoins : List.Vector (BitVec 8) 32} {rk1 : RootKey} {ck1 : ChainKey}
    (hrk : rkBytes = gamma interp S g rkTerm) (hrk_len : rkBytes.length = 32)
    (htheir : theirRatchetKey.bytes.toList = gamma interp S g spkTerm)
    (heph : (clampScalar ephACoins).toList = clamp (gamma interp S g dhsTerm))
    (hcc : rootCreateChain realPEParams.C (CryptoGames.HKDF.bytesToKey32 rkBytes)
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
    Proofs.libsignal.RngG.CliPure.DecCrypto.hkdf_64_whisperRatchet F
      (CryptoGames.Ratchet.rootSalt (CryptoGames.HKDF.bytesToKey32 rkBytes)) dhBytes
  have hdh_eq : dhBytes =
      Symbolic.Swarm.CREF.TR.dhAgreeBytes interp
        (gamma interp S g dhsTerm) (gamma interp S g spkTerm) := by
    dsimp only [dhBytes, Symbolic.Swarm.CREF.TR.dhAgreeBytes]
    have hag := hmatch.2.2.2.1 (clampScalar ephACoins) theirRatchetKey.bytes
    rw [heph, htheir] at hag
    rw [hag, Option.getD_some, Proofs.libsignal.RngG.CliPure.DecCrypto.clampScalar_idem]
    rfl
  have hprk_eq : CryptoGames.HKDF.hkdfExtract F
      (CryptoGames.Ratchet.rootSalt (CryptoGames.HKDF.bytesToKey32 rkBytes)) dhBytes =
      CryptoGames.HMAC.hmacWith F rkBytes dhBytes := by
    dsimp only [CryptoGames.HKDF.hkdfExtract, CryptoGames.Ratchet.rootSalt, Option.getD]
    change CryptoGames.HMAC.hmacWith F (keyToBytes32 (CryptoGames.HKDF.bytesToKey32 rkBytes)) dhBytes = _
    rw [Proofs.libsignal.RngG.CliPure.DecCrypto.keyToBytes32_bytesToKey32_of_length_eq_32 rkBytes hrk_len]
  have hwr : CryptoGames.Ratchet.whisperRatchetInfo =
      Symbolic.Swarm.CREF.TR.whisperRatchetBytes := by
    unfold CryptoGames.Ratchet.whisperRatchetInfo Symbolic.Swarm.CREF.TR.whisperRatchetBytes
    rw [String.toUTF8_eq_toByteArray, ← String.ofList_toList (s := "WhisperRatchet"),
        String.toByteArray_ofList]
    decide
  refine ⟨rfl, ?_, ?_⟩
  · have hrk_bytes :
        keyToBytes32 (CryptoGames.Ratchet.rootKdf F (CryptoGames.HKDF.bytesToKey32 rkBytes) dhBytes).1 =
          CryptoGames.HMAC.hmacWith F
            (CryptoGames.HKDF.hkdfExtract F
              (CryptoGames.Ratchet.rootSalt (CryptoGames.HKDF.bytesToKey32 rkBytes)) dhBytes)
            ([] ++ CryptoGames.Ratchet.whisperRatchetInfo ++ [1#8]) := by
      dsimp only [CryptoGames.Ratchet.rootKdf]
      rw [htake1, Proofs.libsignal.RngG.CliPure.DecCrypto.keyToBytes32_bytesToKey32_of_length_eq_32
        _ (CryptoVerification.LibsignalSpqrV1.length_hmacWith F _ _)]
    change keyToBytes32 (CryptoGames.Ratchet.rootKdf realPEParams.C.F (CryptoGames.HKDF.bytesToKey32 rkBytes) dhBytes).1 = _
    rw [hF_eq, hrk_bytes, hprk_eq, hdh_eq, List.nil_append, hwr,
        Symbolic.Swarm.CREF.CliPure.IniPure.gamma_tr_createChain_fst interp hEq S g, ← hrk]
    rfl
  · have hck_bytes :
        keyToBytes32 (CryptoGames.Ratchet.rootKdf F (CryptoGames.HKDF.bytesToKey32 rkBytes) dhBytes).2 =
          CryptoGames.HMAC.hmacWith F
            (CryptoGames.HKDF.hkdfExtract F
              (CryptoGames.Ratchet.rootSalt (CryptoGames.HKDF.bytesToKey32 rkBytes)) dhBytes)
            (CryptoGames.HMAC.hmacWith F
              (CryptoGames.HKDF.hkdfExtract F
                (CryptoGames.Ratchet.rootSalt (CryptoGames.HKDF.bytesToKey32 rkBytes)) dhBytes)
              ([] ++ CryptoGames.Ratchet.whisperRatchetInfo ++ [1#8]) ++
              CryptoGames.Ratchet.whisperRatchetInfo ++ [2#8]) := by
      dsimp only [CryptoGames.Ratchet.rootKdf]
      rw [htake2, Proofs.libsignal.RngG.CliPure.DecCrypto.keyToBytes32_bytesToKey32_of_length_eq_32
        _ (CryptoVerification.LibsignalSpqrV1.length_hmacWith F _ _)]
    change keyToBytes32 (CryptoGames.Ratchet.rootKdf realPEParams.C.F (CryptoGames.HKDF.bytesToKey32 rkBytes) dhBytes).2 = _
    rw [hF_eq, hck_bytes, hprk_eq, hdh_eq, List.nil_append, List.append_assoc, hwr,
        Symbolic.Swarm.CREF.TR.gamma_createChain_snd interp hEq S g, ← hrk]
    rfl

private theorem canonical_and_ooo_of_initiateState
    {interp : ExternInterpretation} {ks : KeygenSetup}
    {X : UnreachedPqxdhPrimitives} {stA : PqParty} {b : PreKeyBundleFields}
    {tVec : List.Vector (BitVec 8) initiateTapeLen}
    {x : RecordExtras} {gSess : GhostState HwBytes}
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
  obtain ⟨hver, hseeds, hrcLe, hloc, hrem, hrep, hreg, hts, hbk, habk, hkyb⟩ :=
    reachPq_invFor hreach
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
      refine ⟨hrcLe, fun p hp => ?_, fun k hk => ?_,
        Or.inr (by simpa only [sess, pqSession_aliceBaseKey] using habk)⟩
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
    rcases hik : SignalPqxdh.Model.initiateKeys (modelPrims X realPEParams)
        (initiateInput realPEParams stA.me b tVec) with _ | ⟨dk, hdr⟩
    · simp [hik] at hinit
    · rw [hik] at hinit; dsimp only at hinit
      unfold CryptoGames.LibsignalSession.initializeInitiatorSession at hinit
      dsimp only [bind, Except.bind, pure, Except.pure] at hinit
      rcases hrc : rootCreateChain realPEParams.C (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.rootKey))
          ⟨b.spkPub⟩
          (KeyPair.generate realPEParams.C
            (CryptoGames.HKDF.bytesToKey32 ((tVec.toList.drop 160).take 32))).privateKey with
        _ | ⟨rk1, ck1⟩
      · simp [hrc] at hinit
      · rw [hrc] at hinit
        simp only [Option.some.injEq, Prod.mk.injEq] at hinit
        rcases hinit with ⟨rfl, rfl⟩
        have hpqr_len : (ofU8 dk.pqrKey).length = 32 := by
          unfold SignalPqxdh.Model.initiateKeys at hik
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, option_guard_eq_some_kg] at hik
          obtain ⟨⟨⟩, _, ⟨⟩, _, ⟨⟩, _, ⟨⟨ss, kemCt⟩, _, ⟨⟩, _, ⟨⟩, _, ⟨⟩, _, ⟨⟩, _, hdr_eq⟩⟩ := hik
          injection hdr_eq with hdr_pair
          injection hdr_pair with hdk_eq _
          rw [← hdk_eq]
          exact (ofU8_hkdfDerive96_modelPrims X realPEParams _).2.2.2
        change SpqrOooBounded ((pqxdhSpqrSession realPEParams).init .a2b
          (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.pqrKey)))
        rw [spqrPq_init_a2b_eq_realOpaqueSem (interp := interp) hpqr_len,
            realOpaqueSem_init_a2b_eq_spqrInitOf hmatch]
        exact (Symbolic.Swarm.CREF.spqrOooBounded_spqrInitOf_a2b interp (ofU8 dk.pqrKey) (by omega)).1
  exact ⟨hcanon, hinScope, hscope, hrecBytes, hooo⟩

private theorem aliceStart_stateRel_pending_kg
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {b_party : Participant} {o : AliceHandshakeOut}
    (ourIdentity theirIdentity : IdentityKey)
    (theirRatchetKey baseKey : PublicKey) (rk1 : RootKey) (ck0 : BitVec 256)
    (sendingKeyPair : KeyPair) (ck1 : ChainKey) (opkId? : Option (BitVec 32))
    (spkId kyberPreKeyId remoteRegId localRegId : BitVec 32)
    (kemCtSer pqBytes : HwBytes)
    (hourId : ourIdentity.serialize = gamma interp S g (DY.Libsignal.PQXDH.serializedIk o.ikA))
    (htheirId : theirIdentity.serialize = gamma interp S g (DY.Libsignal.PQXDH.serializedIk o.ikB))
    (hrk1 : keyToBytes32 rk1 =
      gamma interp S g (DY.Libsignal.TripleRatchet.createChain o.keys.rk o.spk (randTerm (tr.length + 2) 32)).1)
    (hsendPub : sendingKeyPair.publicKey.bytes.toList =
      gamma interp S g (DY.DiffieHellman.dhPk (randTerm (tr.length + 2) 32)))
    (hsendPriv : sendingKeyPair.privateKey.bytes.toList =
      clamp (gamma interp S g (randTerm (tr.length + 2) 32)))
    (hckIdx : ck1.index = 0#32)
    (hckKey : keyToBytes32 ck1.key =
      gamma interp S g (DY.Libsignal.TripleRatchet.createChain o.keys.rk o.spk (randTerm (tr.length + 2) 32)).2)
    (htheirRatchet : theirRatchetKey.serialize =
      Symbolic.Swarm.CREF.TR.serializedKey (gamma interp S g o.spk))
    (hck0 : keyToBytes32 ck0 = gamma interp S g o.keys.ck)
    (hpq : pqBytes = gamma interp S g (DY.Spqr.spqrInit o.keys.pqr DY.Libsignal.TripleRatchet.spqrA2B)) :
    let sess := aliceInitiatedSessionV1
      ourIdentity theirIdentity theirRatchetKey baseKey rk1 ck0 sendingKeyPair ck1 opkId?
      spkId kyberPreKeyId remoteRegId localRegId kemCtSer pqBytes
    StateRel interp S g (Symbolic.Swarm.CREF.aliceStartState tr b_party o)
      (sessionToRecordRecPending sess) := by
  intro sess
  let dhsA := randTerm (tr.length + 2) 32
  refine ⟨rfl, ?_⟩
  unfold sessionToRecordRecPending Symbolic.Swarm.CREF.TR.eraseSkipped
    Symbolic.Swarm.CREF.TR.eraseUnmodelled Symbolic.Swarm.CREF.TR.sessionOf
    Swarm.Phase0WholeFunctionBridge.sessionToSessionRec
    Swarm.Phase0WholeFunctionBridge.senderChainToChainRec
    Swarm.Phase0WholeFunctionBridge.receiverChainToChainRec
    sess aliceInitiatedSessionV1 aliceInitiatedStateV1 Symbolic.Swarm.CREF.aliceStartState
  simp only [Option.map_some, Option.getD_some, List.map_cons, List.map_nil]
  have hpub_ser : sendingKeyPair.publicKey.serialize =
      Symbolic.Swarm.CREF.TR.serializedKey
        ((interp DY.Libsignal.Refinement.x25519PublicKeySymbol
          [clamp (gamma interp S g dhsA)]).getD []) := by
    change 0x05#8 :: sendingKeyPair.publicKey.bytes.toList = _
    rw [hsendPub, gamma_dhPk_kg]
    rfl
  rw [hourId, htheirId, Symbolic.Swarm.CREF.TR.gamma_serializedIk,
      Symbolic.Swarm.CREF.TR.gamma_serializedIk,
      Symbolic.Swarm.CREF.serializedKey_drop1_ecKey,
      Symbolic.Swarm.CREF.serializedKey_drop1_ecKey,
      hrk1, hpub_ser, hsendPriv, hckIdx, hckKey, htheirRatchet, hck0, hpq]
  rfl

/-- Master post-initiation bridge directly from `initiateState` to `AliceInitPendingKg` and
`RecordEntryInvKg` for closed `realOpaqueSem interp`, arbitrary `0 ≤ nA, nB ≤ 100`, arbitrary
`ValidAddressPair`, and ANY clean explanation `(g, tr_pre)` whose `gamma` agrees with `b` and
`tVec`. -/
private theorem initiateState_ok_aliceInitPendingKg
    {interp : ExternInterpretation} {ks : KeygenSetup} {accepted : List HwBytes}
    {stA : PqParty} {dA : DirectorySnapshot}
    {X : UnreachedPqxdhPrimitives} {b : PreKeyBundleFields}
    {tVec : List.Vector (BitVec 8) initiateTapeLen}
    {x : RecordExtras} {gSess : GhostState HwBytes}
    {g : Ghost} {tr_pre : ExecTrace}
    {spk pqpk : DY.Bytes} {opk : Option DY.Bytes}
    (hwf : KeygenSetupWF ks)
    (hcontracts : ExternContractsHoldKeygen interp)
    (hmatch : RealPrimsMatchKg interp)
    (hreach : tr_pre.Reachable reachability)
    (hA : PartyInvFor interp realPEParams ks accepted ks.alice stA dA)
    (hid_b : b.idPub.toList = pubBytes interp (keygenIkSec ks.coinsB))
    (hinit : initiateState X realPEParams stA.party stA.me b tVec = some (x, gSess))
    (hγ_ikA : gamma interp (realOpaqueSem interp) g (randTerm 0 32) = keygenIkSec ks.coinsA)
    (hγ_ikB : gamma interp (realOpaqueSem interp) g (DY.DiffieHellman.dhPk (randTerm 5 32)) =
      pubBytes interp (keygenIkSec ks.coinsB))
    (hγ_spk : gamma interp (realOpaqueSem interp) g spk = b.spkPub.toList)
    (hγ_pqpk : gamma interp (realOpaqueSem interp) g pqpk = b.kpkPub.toList)
    (hγ_opk : opk.map (gamma interp (realOpaqueSem interp) g) = b.opk.map (fun p => p.2.toList))
    (hγ_ek : gamma interp (realOpaqueSem interp) g (randTerm tr_pre.length 32) = tVec.toList.take 32)
    (hγ_e : gamma interp (realOpaqueSem interp) g (randTerm (tr_pre.length + 1) 32) =
      (initiateKemCoins tVec).toList)
    (hγ_dhs : gamma interp (realOpaqueSem interp) g (randTerm (tr_pre.length + 2) 32) =
      (tVec.toList.drop 160).take 32) :
    let o := Symbolic.Swarm.COMPOSED.CompTrace.aliceOut tr_pre (randTerm 0 32)
      (DY.DiffieHellman.dhPk (randTerm 5 32)) spk pqpk opk
    let tr' := Symbolic.Swarm.CREF.aliceStartTrOfOut tr_pre ks.alice ks.bob o
    let recState := encodeRecordUnderExtras (fun _ => x) gSess
    AliceInitPendingKg interp ks (realOpaqueSem interp) g tr'
      (some (bundlePreKeyIdsKg (DY.Libsignal.Composed.Refinement.Cli.bundleBlob (publicBundleOf b))))
      recState ∧
    RecordEntryInvKg interp (realOpaqueSem interp) g tr' ks.alice recState := by
  intro o tr' recState
  let S := realOpaqueSem interp
  have hEq : ExternCryptoLawsHold interp := hcontracts.1
  obtain ⟨hcanon, hinScope, hscope, hrecBytes, _⟩ :=
    canonical_and_ooo_of_initiateState (ks := ks) hmatch hinit
  have hme_A : stA.me = ⟨CryptoGames.MLKEM.toByteVec 32 (keygenIkSec ks.coinsA), keygenRegId ks.coinsA⟩ := by
    have hme := hA.me_eq
    dsimp only [coinsOfParty] at hme
    simp only [↓reduceIte] at hme
    exact hme
  have hikA_len : (keygenIkSec ks.coinsA).length = 32 := by
    unfold keygenIkSec clamp DY.Libsignal.Refinement.slice
    have hc := hwf.2.2.2.2.1
    unfold DY.Libsignal.Composed.Refinement.Keygen.keygenCoinsLen at hc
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
  rcases hik : SignalPqxdh.Model.initiateKeys (modelPrims X realPEParams)
      (initiateInput realPEParams stA.me b tVec) with _ | ⟨dk, hdr⟩
  · simp [hik] at hinit
  · rw [hik] at hinit; dsimp only at hinit
    unfold CryptoGames.LibsignalSession.initializeInitiatorSession at hinit
    dsimp only [bind, Except.bind, pure, Except.pure] at hinit
    rcases hrc : rootCreateChain realPEParams.C (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.rootKey))
        ⟨b.spkPub⟩
        (KeyPair.generate realPEParams.C
          (CryptoGames.HKDF.bytesToKey32 ((tVec.toList.drop 160).take 32))).privateKey with
      _ | ⟨rk1, ck1⟩
    · simp [hrc] at hinit
    · rw [hrc] at hinit
      simp only [Option.some.injEq, Prod.mk.injEq] at hinit
      rcases hinit with ⟨hx_eq, hg_eq⟩
      -- Unpack `initiateKeys`
      have hik' := hik
      unfold SignalPqxdh.Model.initiateKeys at hik'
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
        dsimp only [o, Symbolic.Swarm.COMPOSED.CompTrace.aliceOut, DY.Libsignal.PQXDH.aliceAgreement]
        rw [Symbolic.Swarm.CREF.TR.gamma_kemEncap_fst, hmkRand, hγ_pqpk, hγ_e]
        simp only [hent_len, ↓reduceIte]
        rw [henc_ag, Option.getD_some,
            List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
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
        have hcl_ek : (clampScalar (u8Vec 32 (toU8 (tVec.toList.take 32)))).toList =
            clamp (tVec.toList.take 32) := by
          rw [clampScalar_toList_eq_composedClamp, hu8_ek]
        have hpub := hmatch.2.2.2.2.1 (clampScalar (u8Vec 32 (toU8 (tVec.toList.take 32))))
        rw [hcl_ek] at hpub
        dsimp only [o, Symbolic.Swarm.COMPOSED.CompTrace.aliceOut]
        rw [hmkRand, gamma_dhPk_kg, hγ_ek]; unfold pubBytes; rw [hpub, Option.getD_some]; rfl
      have hdh1 : ofU8 (M.x25519 inp.ikASk inp.bundle.spkB) =
          gamma interp S g (DY.Libsignal.PQXDH.agree spk (randTerm 0 32)) := by
        have hcl_ikA : clamp (keygenIkSec ks.coinsA) = keygenIkSec ks.coinsA := by
          have hs_len : (DY.Libsignal.Refinement.slice ks.coinsA 0 32).length = 32 := by
            unfold DY.Libsignal.Refinement.slice
            have hc := hwf.2.2.2.2.1
            unfold DY.Libsignal.Composed.Refinement.Keygen.keygenCoinsLen at hc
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
            ofU8_vecU8, ofU8_vecU8, Symbolic.Swarm.CREF.TR.gamma_agree interp hEq, hγ_ikA, hγ_spk]
        unfold keyPairOf
        dsimp only
        rw [clampScalar_toList_eq_composedClamp, hvec_ikA, hcl_ikA, hcl_ikA]
      have hdh2 : ofU8 (M.x25519 inp.ekASk inp.bundle.ikB) =
          gamma interp S g (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 5 32))
            (randTerm tr_pre.length 32)) := by
        dsimp only [inp, initiateInput]
        rw [ofU8_modelPrims_x25519_kg hmatch X (by simp [ht_len]) (by simp [vecU8]),
            ofU8_toU8, ofU8_vecU8, Symbolic.Swarm.CREF.TR.gamma_agree interp hEq, hγ_ek, hγ_ikB, hid_b]
      have hdh3 : ofU8 (M.x25519 inp.ekASk inp.bundle.spkB) =
          gamma interp S g (DY.Libsignal.PQXDH.agree spk (randTerm tr_pre.length 32)) := by
        dsimp only [inp, initiateInput]
        rw [ofU8_modelPrims_x25519_kg hmatch X (by simp [ht_len]) (by simp [vecU8]),
            ofU8_toU8, ofU8_vecU8, Symbolic.Swarm.CREF.TR.gamma_agree interp hEq, hγ_ek, hγ_spk]
      have hsec_eq : ofU8 (SignalPqxdh.buildSecrets
          (M.x25519 inp.ikASk inp.bundle.spkB)
          (M.x25519 inp.ekASk inp.bundle.ikB)
          (M.x25519 inp.ekASk inp.bundle.spkB)
          (inp.bundle.opkB?.map fun (_, opkPk) => M.x25519 inp.ekASk opkPk) ss) =
          gamma interp S g (DY.Libsignal.PQXDH.pqxdhIkm
            (DY.Libsignal.PQXDH.agree spk (randTerm 0 32))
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
                  ofU8_toU8, ofU8_vecU8, Symbolic.Swarm.CREF.TR.gamma_agree interp hEq, hγ_ek, hγ_opk]
            unfold SignalPqxdh.buildSecrets Symbolic.Swarm.CREF.TR.pqxdhIkmBytes
            simp [inp, initiateInput, hopk_b, ofU8_append, ofU8_f_x25519_eq, hdh4, List.append_assoc]
      obtain ⟨hkdf_eq, hrk_l, hck_l, hpqr_l⟩ := ofU8_hkdfDerive96_modelPrims X realPEParams _
      rw [hdk_eq] at hkdf_eq hrk_l hck_l hpqr_l
      have hF_eq : realPEParams.C.F = sha256CompressFunction interp := hmatch.1
      rw [hsec_eq, hF_eq] at hkdf_eq
      have hγ_kdf := Symbolic.Swarm.CREF.TR.gamma_pqxdhKdf interp S g
        (DY.Libsignal.PQXDH.pqxdhIkm
          (DY.Libsignal.PQXDH.agree spk (randTerm 0 32))
          (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 5 32)) (randTerm tr_pre.length 32))
          (DY.Libsignal.PQXDH.agree spk (randTerm tr_pre.length 32))
          (opk.map (DY.Libsignal.PQXDH.agree · (randTerm tr_pre.length 32)))
          (DY.PQKem.kemEncap pqpk (randTerm (tr_pre.length + 1) 32)).2)
      have hrk_bytes : ofU8 dk.rootKey = gamma interp S g o.keys.rk :=
        (congrArg Prod.fst hkdf_eq).trans hγ_kdf.1.symm
      have hck_bytes : ofU8 dk.chainKey = gamma interp S g o.keys.ck :=
        (congrArg (fun p => p.2.1) hkdf_eq).trans hγ_kdf.2.1.symm
      have hpqr_bytes : ofU8 dk.pqrKey = gamma interp S g o.keys.pqr :=
        (congrArg (fun p => p.2.2) hkdf_eq).trans hγ_kdf.2.2.symm
      have hdhs_len : ((tVec.toList.drop 160).take 32).length = 32 := by simp [ht_len]
      have hkp33_eq : KeyPair.generate realPEParams.C
            (CryptoGames.HKDF.bytesToKey32 ((tVec.toList.drop 160).take 32)) =
          keyPairOf realPEParams.C (vec32 ((tVec.toList.drop 160).take 32)) :=
        keyPair_generate_bytesToKey32_eq_keyPairOf realPEParams.C hdhs_len
      have hsend_priv : (keyPairOf realPEParams.C (vec32 ((tVec.toList.drop 160).take 32))).privateKey.bytes.toList =
          clamp ((tVec.toList.drop 160).take 32) := by
        unfold keyPairOf; dsimp only
        rw [clampScalar_toList_eq_composedClamp,
            Proofs.libsignal.Hooks2.vec32_toList_of_length_32' _ hdhs_len]
      have hsend_pub : (keyPairOf realPEParams.C (vec32 ((tVec.toList.drop 160).take 32))).publicKey.bytes.toList =
          pubBytes interp ((tVec.toList.drop 160).take 32) := by
        have hpub := hmatch.2.2.2.2.1 (clampScalar (vec32 ((tVec.toList.drop 160).take 32)))
        have hcl : (clampScalar (vec32 ((tVec.toList.drop 160).take 32))).toList =
            clamp ((tVec.toList.drop 160).take 32) := by
          rw [clampScalar_toList_eq_composedClamp,
              Proofs.libsignal.Hooks2.vec32_toList_of_length_32' _ hdhs_len]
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
      have hpqBytes_eq : (pqxdhSpqrSession realPEParams).init .a2b
            (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.pqrKey)) =
          gamma interp S g (DY.Spqr.spqrInit o.keys.pqr DY.Libsignal.TripleRatchet.spqrA2B) := by
        rw [spqrPq_init_a2b_eq_realOpaqueSem (interp := interp) hpqr_l,
            Symbolic.Swarm.CREF.gamma_spqrInit, hpqr_bytes,
            Symbolic.Swarm.CREF.TR.gamma_spqrParams_a2b]
      have hkyb_ser : CryptoVerification.E2E.kyberKey (u8Vec 1568 hdr.kemCt) =
          kyberKey (gamma interp S g o.ct) := by
        unfold CryptoVerification.E2E.kyberKey kyberKey; rw [hct_eq_γ]
      have hour_ser : (⟨(keyPairOf realPEParams.C stA.me.idPriv).publicKey⟩ : IdentityKey).serialize =
          gamma interp S g (DY.Libsignal.PQXDH.serializedIk o.ikA) := by
        rw [hme_A]
        have hpub := hmatch.2.2.2.2.1 (clampScalar (CryptoGames.MLKEM.toByteVec 32 (keygenIkSec ks.coinsA)))
        have hcl : (clampScalar (CryptoGames.MLKEM.toByteVec 32 (keygenIkSec ks.coinsA))).toList =
            clamp (keygenIkSec ks.coinsA) := by
          rw [clampScalar_toList_eq_composedClamp, hvec_ikA]
        rw [hcl] at hpub
        dsimp only [o, Symbolic.Swarm.COMPOSED.CompTrace.aliceOut]
        rw [Symbolic.Swarm.CREF.TR.gamma_serializedIk, gamma_dhPk_kg, hγ_ikA]
        unfold IdentityKey.serialize PublicKey.serialize keyPairOf ecKey pubBytes
        dsimp only
        rw [hpub, Option.getD_some]; rfl
      have htheir_ser : (⟨⟨b.idPub⟩⟩ : IdentityKey).serialize =
          gamma interp S g (DY.Libsignal.PQXDH.serializedIk o.ikB) := by
        dsimp only [o, Symbolic.Swarm.COMPOSED.CompTrace.aliceOut]
        rw [Symbolic.Swarm.CREF.TR.gamma_serializedIk, hγ_ikB]
        unfold IdentityKey.serialize PublicKey.serialize ecKey
        rw [hid_b]; rfl
      have hbase_ser : (⟨u8Vec 32 hdr.ekAPk⟩ : PublicKey).serialize = ecKey (gamma interp S g o.ek) := by
        unfold PublicKey.serialize ecKey; rw [hek_eq_γ]; rfl
      have hspk_ser : (⟨b.spkPub⟩ : PublicKey).serialize =
          Symbolic.Swarm.CREF.TR.serializedKey (gamma interp S g o.spk) := by
        unfold PublicKey.serialize Symbolic.Swarm.CREF.TR.serializedKey ecKey
        dsimp only [o, Symbolic.Swarm.COMPOSED.CompTrace.aliceOut]; rw [hγ_spk]; rfl
      have hck0_γ : keyToBytes32 (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.chainKey)) =
          gamma interp S g o.keys.ck := by
        rw [Proofs.libsignal.RngG.CliPure.DecCrypto.keyToBytes32_bytesToKey32_of_length_eq_32 _ hck_l,
            hck_bytes]
      have hsend_pub_γ : (keyPairOf realPEParams.C (vec32 ((tVec.toList.drop 160).take 32))).publicKey.bytes.toList =
          gamma interp S g (DY.DiffieHellman.dhPk (randTerm (tr_pre.length + 2) 32)) := by
        rw [hsend_pub, gamma_dhPk_kg, hγ_dhs]
      have hsend_priv_γ : (keyPairOf realPEParams.C (vec32 ((tVec.toList.drop 160).take 32))).privateKey.bytes.toList =
          clamp (gamma interp S g (randTerm (tr_pre.length + 2) 32)) := by
        rw [hsend_priv, hγ_dhs]
      have hsess_eq : pqSession x gSess =
          aliceInitiatedSessionV1
            ⟨(keyPairOf realPEParams.C stA.me.idPriv).publicKey⟩ ⟨⟨b.idPub⟩⟩ ⟨b.spkPub⟩
            ⟨u8Vec 32 hdr.ekAPk⟩ rk1 (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.chainKey))
            (keyPairOf realPEParams.C (vec32 ((tVec.toList.drop 160).take 32))) ck1
            (b.opk.map Prod.fst) b.spkId b.kpkId b.regId (keygenRegId ks.coinsA)
            (kyberKey (gamma interp S g o.ct))
            (gamma interp S g (DY.Spqr.spqrInit o.keys.pqr DY.Libsignal.TripleRatchet.spqrA2B)) := by
        subst hx_eq hg_eq
        rw [hkp33_eq, hpqBytes_eq]
        have hregA : stA.me.regId = keygenRegId ks.coinsA := by rw [hme_A]
        unfold pqSession aliceInitiatedSessionV1 aliceInitiatedStateV1 initiatorRecordExtras
        simp [SessionState.new, SessionState.addReceiverChain, SessionState.setSenderChain,
          SessionState.setUnacknowledgedPreKeyMessage, CryptoGames.LibsignalSession.currentVersion,
          CryptoGames.LibsignalSession.maxReceiverChains, hregA, hkyb_ser]
      have hstRel : StateRel interp S g (Symbolic.Swarm.CREF.aliceStartState tr_pre ks.bob o)
          (sessionToRecordRecPending (pqSession x gSess)) := by
        rw [hsess_eq]
        exact aliceStart_stateRel_pending_kg
          ⟨(keyPairOf realPEParams.C stA.me.idPriv).publicKey⟩ ⟨⟨b.idPub⟩⟩ ⟨b.spkPub⟩
          ⟨u8Vec 32 hdr.ekAPk⟩ rk1 (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.chainKey))
          (keyPairOf realPEParams.C (vec32 ((tVec.toList.drop 160).take 32))) ck1
          (b.opk.map Prod.fst) b.spkId b.kpkId b.regId (keygenRegId ks.coinsA)
          (kyberKey (gamma interp S g o.ct))
          (gamma interp S g (DY.Spqr.spqrInit o.keys.pqr DY.Libsignal.TripleRatchet.spqrA2B))
          hour_ser htheir_ser hrk1_γ hsend_pub_γ hsend_priv_γ hck1_idx hck1_γ hspk_ser hck0_γ rfl
      have hks_tr : TRKeyShape interp S g (Symbolic.Swarm.CREF.aliceStartState tr_pre ks.bob o) := by
        have hcc := Symbolic.Swarm.CREF.length_gamma_createChain interp S g o.keys.rk o.spk
          (randTerm (tr_pre.length + 2) 32)
        refine ⟨?_, hcc.2, ?_, ?_⟩
        · dsimp only [Symbolic.Swarm.CREF.aliceStartState]; rw [hγ_dhs, hdhs_len]
        · dsimp only [Symbolic.Swarm.CREF.aliceStartState]; rw [Symbolic.Swarm.CREF.TR.gamma_serializedIk]; rfl
        · dsimp only [Symbolic.Swarm.CREF.aliceStartState]; rw [Symbolic.Swarm.CREF.TR.gamma_serializedIk]; rfl
      have hmk_nil : ∀ c ∈ (sessionToRecordRecPending (pqSession x gSess)).current.receiverChains,
          c.messageKeys = [] := by
        intro c hc
        rw [hsess_eq] at hc
        dsimp only [sessionToRecordRecPending, aliceInitiatedSessionV1, aliceInitiatedStateV1,
          Swarm.Phase0WholeFunctionBridge.sessionToSessionRec,
          Swarm.Phase0WholeFunctionBridge.receiverChainToChainRec] at hc
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hc
        subst hc; rfl
      have hrc_nd : ((sessionToRecordRecPending (pqSession x gSess)).current.receiverChains.map
          ChainRec.senderRatchetKey).Nodup := by
        rw [hsess_eq]
        dsimp only [sessionToRecordRecPending, aliceInitiatedSessionV1, aliceInitiatedStateV1,
          Swarm.Phase0WholeFunctionBridge.sessionToSessionRec,
          Swarm.Phase0WholeFunctionBridge.receiverChainToChainRec]
        simp
      have hgetSt := Symbolic.Swarm.CREF.getLocalState_aliceStartTrOfOut tr_pre ks.alice ks.bob o
      have hcurSt := Symbolic.Swarm.CREF.isCurrentSnapshot_aliceStartTrOfOut tr_pre ks.alice ks.bob o
      have hgetEk := Symbolic.Swarm.CREF.getMessageSentAt_ek_aliceStartTrOfOut tr_pre ks.alice ks.bob o
      have hgetCt := Symbolic.Swarm.CREF.getMessageSentAt_ct_aliceStartTrOfOut tr_pre ks.alice ks.bob o
      have hppk : DY.Libsignal.Composed.Refinement.pendingPreKey tr' (tr_pre.length + 8) =
          some (o.ek, o.ct) :=
        Symbolic.Proofs.Swarm.UA.PendingPreKey.pendingPreKey_iniAliceStartTr
          (Symbolic.Proofs.Swarm.UA.PendingPreKey.handshakeSessionValid_reachable hreach)
          ks.alice ks.bob o
      have hpending : AliceInitPendingKg interp ks S g tr'
          (some (bundlePreKeyIdsKg (DY.Libsignal.Composed.Refinement.Cli.bundleBlob (publicBundleOf b))))
          recState := by
        refine ⟨pqSession x gSess,
          ⟨keyPairOf realPEParams.C (vec32 ((tVec.toList.drop 160).take 32)), ck1⟩,
          ⟨⟨b.idPub⟩⟩,
          { preKeyId := b.opk.map Prod.fst, signedPreKeyId := b.spkId,
            baseKey := ⟨u8Vec 32 hdr.ekAPk⟩, timestamp := 0#64 },
          { preKeyId := b.kpkId, ciphertext := kyberKey (gamma interp S g o.ct) },
          Symbolic.Swarm.CREF.aliceStartState tr_pre ks.bob o,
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
        ⟨sessionToRecordRecPending (pqSession x gSess),
          Symbolic.Swarm.CREF.aliceStartState tr_pre ks.bob o,
          tr_pre.length + 8,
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
    ((tr.append e).at? tr.length : Option E₁) =
      TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) := by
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
    (hst : ∀ st, (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
        Option PQStEntryKg) = some ⟨⟨a, st⟩⟩ → st.kind = .identity → tr.length = 4)
    (hev : ∀ pk vk hh, (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
        Option PQEvEntryKg) = some (EvE (.IdentityRegistered b pk vk hh)) → tr.length = 6) :
    SetupIniN a b (tr.append e) := by
  refine ⟨fun i st hat hkind => ?_, fun i pk vk hh hat => ?_⟩
  · by_cases hlt : i < tr.length
    · rw [Symbolic.Swarm.CREF.TR.at?_append_of_lt tr e hlt] at hat
      exact h.1 i st hat hkind
    · have hle : i < (tr.append e).length := Symbolic.Proofs.Keygen.SlotEnv.lt_length_of_at?_some hat
      have hlen : (tr.append e).length = tr.length + 1 := by
        simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
      have hieq : i = tr.length := by omega
      subst hieq
      rw [at?_append_self_kg] at hat
      exact hst st hat hkind
  · by_cases hlt : i < tr.length
    · rw [Symbolic.Swarm.CREF.TR.at?_append_of_lt tr e hlt] at hat
      exact h.2 i pk vk hh hat
    · have hle : i < (tr.append e).length := Symbolic.Proofs.Keygen.SlotEnv.lt_length_of_at?_some hat
      have hlen : (tr.append e).length = tr.length + 1 := by
        simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
      have hieq : i = tr.length := by omega
      subst hieq
      rw [at?_append_self_kg] at hat
      exact hev pk vk hh hat

private theorem setupIniN_append_none {E : Type} [ExecTraceTypes.Has E] {a b : Participant}
    {tr : ExecTrace} {e : E} (h : SetupIniN a b tr)
    (hp1 : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option PQStEntryKg) = none)
    (hp2 : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option PQEvEntryKg) = none) :
    SetupIniN a b (tr.append e) :=
  setupIniN_append h (fun _ hst _ => by rw [hp1] at hst; cases hst)
    (fun _ _ _ hev => by rw [hp2] at hev; cases hev)

private theorem setupIniN_append_pqSt {a b : Participant} {tr : ExecTrace} {e : PQStEntryKg}
    (h : SetupIniN a b tr)
    (hst : ∀ st, e = ⟨⟨a, st⟩⟩ → st.kind = .identity → tr.length = 4) :
    SetupIniN a b (tr.append e) :=
  setupIniN_append h
    (fun st h1 hk => by
      rw [Symbolic.Swarm.COMPOSED.CompTrace.proj_inj_eq] at h1
      exact hst st (Option.some.inj h1) hk)
    (fun _ _ _ hev => by
      rw [show (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option PQEvEntryKg) = none from rfl] at hev
      cases hev)

private theorem setupIniN_append_pqEv {a b : Participant} {tr : ExecTrace} {e : PQEvEntryKg}
    (h : SetupIniN a b tr)
    (hev : ∀ pk vk hh, e = EvE (.IdentityRegistered b pk vk hh) → tr.length = 6) :
    SetupIniN a b (tr.append e) :=
  setupIniN_append h
    (fun _ hst _ => by
      rw [show (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option PQStEntryKg) = none from rfl] at hst
      cases hst)
    (fun pk vk hh h1 => by
      rw [Symbolic.Swarm.COMPOSED.CompTrace.proj_inj_eq] at h1
      exact hev pk vk hh (Option.some.inj h1))

private theorem x25519LowOrder_dhPk_kg (sk : DY.Bytes) :
    x25519LowOrder (DY.DiffieHellman.dhPk sk) = false := by
  have hv1 : (DY.DiffieHellman.dhPk sk).view? DY.X25519.Variant.SubF = none :=
    DY.BytesView.view?_pack_eq_none DY.X25519.Variant.SubF
      ({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes)
  have hv2 : (DY.DiffieHellman.dhPk sk).view? DY.Literal.Literal.SubF = none :=
    DY.BytesView.view?_pack_eq_none DY.Literal.Literal.SubF
      ({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes)
  unfold x25519LowOrder DY.X25519.normalizeX25519Key
  rw [hv1]
  dsimp only [DY.Literal.bytesToLiteral, DY.Literal.CanMkLiteral.bytesToLiteral]
  rw [hv2]

private theorem preserves_setupIniN_genRand (a b : Participant) (n : Nat) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves (SetupIniN a b) (DY.Random.genRand n) := fun _ h => by
  simp only [DY.Random.genRand_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind,
    DY.Traceful.run_mk, DY.Traceful.run_pure]
  exact setupIniN_append_none h rfl rfl

private theorem preserves_setupIniN_sendMessage (a b : Participant) (m : DY.Bytes) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves (SetupIniN a b) (DY.Network.sendMessage m) := fun _ h => by
  simp only [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]
  exact setupIniN_append_none h rfl rfl

private theorem preserves_setupIniN_storeTR (a b p : Participant) (st : TRState) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves (SetupIniN a b)
      (DY.PersistentLocalState.storeLocalState p st) := fun _ h => by
  simp only [DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]
  exact setupIniN_append_none h rfl rfl

private theorem preserves_setupIniN_storePQ (a b p : Participant) (st : PQXDHState)
    (hnot : st.kind ≠ .identity) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves (SetupIniN a b)
      (DY.PersistentLocalState.storeLocalState p st) := fun _ h => by
  simp only [DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]
  exact setupIniN_append_pqSt h (fun _ hst hk => by
    injection hst with h1; injection h1 with _ hst'; subst hst'; exact absurd hk hnot)

private theorem preserves_setupIniN_logTR (a b : Participant) (ev : TREvent) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves (SetupIniN a b)
      (DY.ProtocolEvent.logEvent ev) := fun _ h => by
  simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind,
    DY.Traceful.run_mk, DY.Traceful.run_pure]
  exact setupIniN_append_none h rfl rfl

private theorem preserves_setupIniN_logC (a b : Participant) (ev : ComposedEvent) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves (SetupIniN a b)
      (DY.ProtocolEvent.logEvent ev) := fun _ h => by
  simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind,
    DY.Traceful.run_mk, DY.Traceful.run_pure]
  exact setupIniN_append_none h rfl rfl

private theorem preserves_setupIniN_logPQ (a b : Participant) (ev : PQXDHEvent)
    (hnot : ∀ pk vk hh, ev ≠ .IdentityRegistered b pk vk hh) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves (SetupIniN a b)
      (DY.ProtocolEvent.logEvent ev) := fun _ h => by
  simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind,
    DY.Traceful.run_mk, DY.Traceful.run_pure]
  exact setupIniN_append_pqEv h (fun pk vk hh hev => by
    injection hev with h1
    exact absurd h1 (hnot pk vk hh))

private theorem preserves_setupIniN_getKey (a b p : Participant) (i : Nat)
    (k : DY.Libsignal.PQXDH.KeyKind) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves (SetupIniN a b)
      (DY.Libsignal.PQXDH.getKey p i k) := by
  unfold DY.Libsignal.PQXDH.getKey
  refine Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
    (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.getLocalState_pq p i) fun _ => ?_
  refine Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
    (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.guardP _) fun _ => ?_
  exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _

private theorem preserves_setupIniN_lookupIdentity (a b p : Participant) (i : Nat) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves (SetupIniN a b)
      (DY.Libsignal.PQXDH.lookupIdentity p i) := by
  unfold DY.Libsignal.PQXDH.lookupIdentity
  refine Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
    (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.getEntry i) fun e => ?_
  cases e.ev with
  | IdentityRegistered q _ _ _ =>
    refine Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
      (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.guardP _) fun _ =>
      Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _
  | _ => exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.failure

private theorem preserves_setupIniN_logSkippedKeys (a b : Participant)
    (s : DY.Libsignal.TripleRatchet.SessionInfo) (pk : DY.Bytes) (rIdx src : Nat) :
    ∀ (k : Nat) (ck : DY.Bytes) (n : UInt32),
      Symbolic.Swarm.COMPOSED.CompTrace.Preserves (SetupIniN a b)
        (DY.Libsignal.TripleRatchet.logSkippedKeys s pk rIdx src ck n k)
  | 0, _, _ => Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _
  | k + 1, _, _ =>
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_setupIniN_logTR a b _) fun _ =>
      preserves_setupIniN_logSkippedKeys a b s pk rIdx src k _ _

private theorem preserves_setupIniN_logMessageKeyAndStore (a b p : Participant)
    (s : DY.Libsignal.TripleRatchet.SessionInfo) (role : DY.Libsignal.TripleRatchet.KeyDir)
    (seed pqSalt : DY.Bytes) (n : UInt32) (rIdx childIdx : Nat) (st : TRState) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves (SetupIniN a b)
      (DY.Libsignal.TripleRatchet.logMessageKeyAndStore p s role seed pqSalt n rIdx childIdx st) := by
  unfold DY.Libsignal.TripleRatchet.logMessageKeyAndStore
  exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_setupIniN_logTR a b _) fun _ =>
    preserves_setupIniN_storeTR a b p st

private theorem preserves_setupIniN_ensureReceiverChain (a b : Participant)
    (st : TRState) (pk : DY.Bytes) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves (SetupIniN a b)
      (DY.Libsignal.TripleRatchet.ensureReceiverChain st pk) := by
  unfold DY.Libsignal.TripleRatchet.ensureReceiverChain
  cases DY.Libsignal.TripleRatchet.findRecvChain st.recv pk with
  | some c => exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _
  | none =>
    refine Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind ?_ fun _ =>
      Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _
    unfold DY.Libsignal.TripleRatchet.dhRatchetStep
    cases DY.Libsignal.TripleRatchet.recvHalfStep st.toDRState pk with
    | none => exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.failure
    | some _ =>
      exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_setupIniN_genRand a b 32)
        fun _ => Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _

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
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves (SetupIniN a b)
      (DY.Libsignal.PQXDH.genSignedPrekey p i) := by
  unfold DY.Libsignal.PQXDH.genSignedPrekey; setupIni_tac

private theorem preserves_setupIniN_genPQPrekey (a b p : Participant) (i : Nat) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves (SetupIniN a b)
      (DY.Libsignal.PQXDH.genPQPrekey p i) := by
  unfold DY.Libsignal.PQXDH.genPQPrekey; setupIni_tac

private theorem preserves_setupIniN_genOneTimePrekey (a b p : Participant) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves (SetupIniN a b)
      (DY.Libsignal.PQXDH.genOneTimePrekey p) := by
  unfold DY.Libsignal.PQXDH.genOneTimePrekey; setupIni_tac

private theorem preserves_setupIniN_genPrekeyPairs (a b p : Participant) (i : Nat) :
    ∀ n : Nat, Symbolic.Swarm.COMPOSED.CompTrace.Preserves (SetupIniN a b)
      (DY.Libsignal.Composed.Refinement.Keygen.genPrekeyPairs p i n)
  | 0 => by
    unfold DY.Libsignal.Composed.Refinement.Keygen.genPrekeyPairs
    exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _
  | n + 1 => by
    unfold DY.Libsignal.Composed.Refinement.Keygen.genPrekeyPairs
    refine Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
      (preserves_setupIniN_genPrekeyPairs a b p i n) fun _ =>
      Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
        (preserves_setupIniN_genOneTimePrekey a b p) fun _ =>
        Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
          (preserves_setupIniN_genPQPrekey a b p i) fun _ =>
          Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _

private theorem setupIniN_setupTraceN (ks : KeygenSetup) (hwf : KeygenSetupWF ks) :
    SetupIniN ks.alice ks.bob (setupTraceN ks) := by
  have hne : ks.alice ≠ ks.bob := hwf.1
  have htr2 : SetupIniN ks.alice ks.bob (Symbolic.Swarm.CREF.TR.setupTr2 ks.alice ks.bob) := by
    have hnil : SetupIniN ks.alice ks.bob Trace.nil :=
      ⟨fun i _ h _ => by simp [Trace.at?, DY.Trace.length_eq_1] at h,
       fun i _ _ _ h => by simp [Trace.at?, DY.Trace.length_eq_1] at h⟩
    have htr1 : SetupIniN ks.alice ks.bob (Symbolic.Swarm.CREF.TR.setupTr1 ks.alice) := by
      unfold Symbolic.Swarm.CREF.TR.setupTr1
      refine setupIniN_append_pqSt ?_ (fun _ _ _ => by
        simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2, DY.Trace.length_eq_1])
      refine setupIniN_append_none ?_ rfl rfl
      refine setupIniN_append_none ?_ rfl rfl
      refine setupIniN_append_pqEv ?_ (fun _ _ _ h => by
        injection h with h1; injection h1 with h2; exact absurd h2 hne)
      exact setupIniN_append_none hnil rfl rfl
    unfold Symbolic.Swarm.CREF.TR.setupTr2
    refine setupIniN_append_pqSt ?_ (fun _ h _ => by
      injection h with h1; injection h1 with h2; exact absurd h2 hne.symm)
    refine setupIniN_append_none ?_ rfl rfl
    refine setupIniN_append_none ?_ rfl rfl
    refine setupIniN_append_pqEv ?_ (fun _ _ _ _ => by
      simp [Symbolic.Swarm.CREF.TR.setupTr1, DY.Trace.append_eq_1, DY.Trace.length_eq_2,
        DY.Trace.length_eq_1])
    exact setupIniN_append_none htr1 rfl rfl
  have hsetup : setupTraceN ks =
      ((do
        let _ ← DY.Libsignal.PQXDH.genSignedPrekey ks.bob 9
        let _ ← DY.Libsignal.PQXDH.genPQPrekey ks.bob 9
        DY.Libsignal.Composed.Refinement.Keygen.genPrekeyPairs ks.bob 9 ks.nB
        let _ ← DY.Libsignal.PQXDH.genSignedPrekey ks.alice 4
        let _ ← DY.Libsignal.PQXDH.genPQPrekey ks.alice 4
        DY.Libsignal.Composed.Refinement.Keygen.genPrekeyPairs ks.alice 4 ks.nA).run
        (Symbolic.Swarm.CREF.TR.setupTr2 ks.alice ks.bob)).2.val := by
    unfold setupTraceN DY.Libsignal.Composed.Refinement.Keygen.setupActN
    have hbind : ∀ {α β : Type} (x : Traceful α) (f : α → Traceful β) {t0 t1 : ExecTrace} {v : α},
        Runs x t0 v t1 → ((x >>= f).run t0).2.val = ((f v).run t1).2.val := by
      intro α β x f t0 t1 v hr
      rw [DY.Traceful.run_bind]
      rcases hrun : x.run t0 with ⟨o, ⟨t', _⟩⟩
      have h1 := hr.1; have h2 := hr.2
      rw [hrun] at h1 h2; dsimp only at h1 h2; subst h1; subst h2; rfl
    rw [hbind _ _ (Symbolic.Swarm.CREF.TR.runs_registerIdentity_a ks.alice),
        hbind _ _ (Symbolic.Swarm.CREF.TR.runs_registerIdentity_b hne)]
  rw [hsetup]
  refine (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
    (preserves_setupIniN_genSignedPrekey ks.alice ks.bob ks.bob 9) fun _ =>
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
      (preserves_setupIniN_genPQPrekey ks.alice ks.bob ks.bob 9) fun _ =>
      Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
        (preserves_setupIniN_genPrekeyPairs ks.alice ks.bob ks.bob 9 ks.nB) fun _ =>
        Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
          (preserves_setupIniN_genSignedPrekey ks.alice ks.bob ks.alice 4) fun _ =>
          Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
            (preserves_setupIniN_genPQPrekey ks.alice ks.bob ks.alice 4) fun _ =>
            preserves_setupIniN_genPrekeyPairs ks.alice ks.bob ks.alice 4 ks.nA) _ htr2

private theorem setupIniN_step_nonSetup {a b : Participant} {tr : ExecTrace} (s : Step)
    (hns : s.cls = .invisible ∨ s.cls = .party ∨
      (s.cls = .env ∧ ∀ p idx, s ≠ .registerCorruptIdentity p idx))
    (hs : SetupIniN a b tr) :
    SetupIniN a b (s.next tr) := by
  cases s with
  | network msg =>
    unfold Step.next Step.toInput; dsimp only
    rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Network.reachability msg tr]
    exact preserves_setupIniN_sendMessage a b msg tr hs
  | aliceStart a' b' idS regB bh =>
    unfold Step.next Step.toInput; dsimp only
    rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.Composed.aliceStart.reachability
      (a', b', idS, regB, bh) tr]
    refine (?_ : Symbolic.Swarm.COMPOSED.CompTrace.Preserves (SetupIniN a b) _) tr hs
    dsimp only [DY.Libsignal.Composed.aliceStart.reachability, DY.ReachabilityConfig.make]
    sym_zeta_simp [DY.Libsignal.Composed.aliceStart_eq_inline]
    unfold DY.Libsignal.PQXDH.aliceHandshake
    setupIni_tac
  | bobStart b' a' kh regA mh pq sp =>
    unfold Step.next Step.toInput; dsimp only
    rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.Composed.bobStart.reachability
      (b', a', kh, regA, mh, pq, sp) tr]
    refine (?_ : Symbolic.Swarm.COMPOSED.CompTrace.Preserves (SetupIniN a b) _) tr hs
    dsimp only [DY.Libsignal.Composed.bobStart.reachability, DY.ReachabilityConfig.make]
    sym_zeta_simp [DY.Libsignal.Composed.bobStart_eq_inline]
    unfold DY.Libsignal.PQXDH.bobHandshake
    setupIni_tac
  | messageEncrypt me si cl pq =>
    unfold Step.next Step.toInput; dsimp only
    rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.TripleRatchet.messageEncrypt.reachability
      (me, si, cl, pq) tr]
    refine (?_ : Symbolic.Swarm.COMPOSED.CompTrace.Preserves (SetupIniN a b) _) tr hs
    dsimp only [DY.Libsignal.TripleRatchet.messageEncrypt.reachability, DY.ReachabilityConfig.make]
    unfold DY.Libsignal.TripleRatchet.messageEncrypt
    setupIni_tac
  | messageEncryptAbort me si =>
    unfold Step.next Step.toInput; dsimp only
    rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability
      (me, si) tr]
    refine (?_ : Symbolic.Swarm.COMPOSED.CompTrace.Preserves (SetupIniN a b) _) tr hs
    dsimp only [DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability, DY.ReachabilityConfig.make]
    unfold DY.Libsignal.TripleRatchet.messageEncryptAbort
    setupIni_tac
  | messageDecrypt me si mi pq sp =>
    unfold Step.next Step.toInput; dsimp only
    rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.TripleRatchet.messageDecrypt.reachability
      (me, si, mi, pq, sp) tr]
    refine (?_ : Symbolic.Swarm.COMPOSED.CompTrace.Preserves (SetupIniN a b) _) tr hs
    dsimp only [DY.Libsignal.TripleRatchet.messageDecrypt.reachability, DY.ReachabilityConfig.make]
    sym_zeta_simp [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline]
    setupIni_tac
  | messageDecryptSkipped me si mi sk pq sp =>
    unfold Step.next Step.toInput; dsimp only
    rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
      (me, si, mi, sk, pq, sp) tr]
    refine (?_ : Symbolic.Swarm.COMPOSED.CompTrace.Preserves (SetupIniN a b) _) tr hs
    dsimp only [DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability, DY.ReachabilityConfig.make]
    unfold DY.Libsignal.TripleRatchet.messageDecryptSkipped
    setupIni_tac
  | exposeKey me si k =>
    unfold Step.next Step.toInput; dsimp only
    rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.TripleRatchet.exposeKey.reachability
      (me, si, k) tr]
    refine (?_ : Symbolic.Swarm.COMPOSED.CompTrace.Preserves (SetupIniN a b) _) tr hs
    dsimp only [DY.Libsignal.TripleRatchet.exposeKey.reachability, DY.ReachabilityConfig.make]
    unfold DY.Libsignal.TripleRatchet.exposeKey
    setupIni_tac
  | exposeSpqr me si =>
    unfold Step.next Step.toInput; dsimp only
    rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.TripleRatchet.exposeSpqr.reachability
      (me, si) tr]
    refine (?_ : Symbolic.Swarm.COMPOSED.CompTrace.Preserves (SetupIniN a b) _) tr hs
    dsimp only [DY.Libsignal.TripleRatchet.exposeSpqr.reachability, DY.ReachabilityConfig.make]
    unfold DY.Libsignal.TripleRatchet.exposeSpqr
    setupIni_tac
  | exposeSkipped sk =>
    unfold Step.next Step.toInput; dsimp only
    rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.TripleRatchet.exposeSkipped.reachability
      sk tr]
    refine (?_ : Symbolic.Swarm.COMPOSED.CompTrace.Preserves (SetupIniN a b) _) tr hs
    dsimp only [DY.Libsignal.TripleRatchet.exposeSkipped.reachability, DY.ReachabilityConfig.make]
    unfold DY.Libsignal.TripleRatchet.exposeSkipped
    setupIni_tac
  | compromiseIK p si =>
    unfold Step.next Step.toInput; dsimp only
    rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.PQXDH.compromiseIK.reachability
      (p, si) tr]
    refine (?_ : Symbolic.Swarm.COMPOSED.CompTrace.Preserves (SetupIniN a b) _) tr hs
    dsimp only [DY.Libsignal.PQXDH.compromiseIK.reachability, DY.ReachabilityConfig.make]
    unfold DY.Libsignal.PQXDH.compromiseIK
    setupIni_tac
  | compromiseSPK b' si =>
    unfold Step.next Step.toInput; dsimp only
    rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.PQXDH.compromiseSPK.reachability
      (b', si) tr]
    refine (?_ : Symbolic.Swarm.COMPOSED.CompTrace.Preserves (SetupIniN a b) _) tr hs
    dsimp only [DY.Libsignal.PQXDH.compromiseSPK.reachability, DY.ReachabilityConfig.make]
    unfold DY.Libsignal.PQXDH.compromiseSPK
    setupIni_tac
  | compromisePQSPK b' si =>
    unfold Step.next Step.toInput; dsimp only
    rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.PQXDH.compromisePQSPK.reachability
      (b', si) tr]
    refine (?_ : Symbolic.Swarm.COMPOSED.CompTrace.Preserves (SetupIniN a b) _) tr hs
    dsimp only [DY.Libsignal.PQXDH.compromisePQSPK.reachability, DY.ReachabilityConfig.make]
    unfold DY.Libsignal.PQXDH.compromisePQSPK
    setupIni_tac
  | compromiseOPK b' si =>
    unfold Step.next Step.toInput; dsimp only
    rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.PQXDH.compromiseOPK.reachability
      (b', si) tr]
    refine (?_ : Symbolic.Swarm.COMPOSED.CompTrace.Preserves (SetupIniN a b) _) tr hs
    dsimp only [DY.Libsignal.PQXDH.compromiseOPK.reachability, DY.ReachabilityConfig.make]
    unfold DY.Libsignal.PQXDH.compromiseOPK
    setupIni_tac
  | breakDH =>
    unfold Step.next Step.toInput; dsimp only
    rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.PQXDH.breakDH.reachability () tr]
    exact preserves_setupIniN_logPQ a b .BrokenDH (by intro _ _ _ h; cases h) tr hs
  | breakKEM =>
    unfold Step.next Step.toInput; dsimp only
    rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.PQXDH.breakKEM.reachability () tr]
    exact preserves_setupIniN_logPQ a b .BrokenKEM (by intro _ _ _ h; cases h) tr hs
  | invertDH pkIdx =>
    unfold Step.next Step.toInput; dsimp only
    rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.PQXDH.invertDH.reachability pkIdx tr]
    refine (?_ : Symbolic.Swarm.COMPOSED.CompTrace.Preserves (SetupIniN a b) _) tr hs
    dsimp only [DY.Libsignal.PQXDH.invertDH.reachability, DY.ReachabilityConfig.make]
    unfold DY.Libsignal.PQXDH.invertDH
    setupIni_tac
  | invertKEM pkIdx =>
    unfold Step.next Step.toInput; dsimp only
    rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.PQXDH.invertKEM.reachability pkIdx tr]
    refine (?_ : Symbolic.Swarm.COMPOSED.CompTrace.Preserves (SetupIniN a b) _) tr hs
    dsimp only [DY.Libsignal.PQXDH.invertKEM.reachability, DY.ReachabilityConfig.make]
    unfold DY.Libsignal.PQXDH.invertKEM
    setupIni_tac
  | registerCorruptIdentity p idx =>
    rcases hns with h | h | ⟨_, hne⟩
    · cases h
    · cases h
    · exact absurd rfl (hne p idx)
  | registerIdentity _ | genSignedPrekey _ _ | genPQPrekey _ _ | genOneTimePrekey _ =>
    rcases hns with h | h | ⟨h, _⟩ <;> cases h

private theorem setupIniN_runSteps_invisible {a b : Participant} :
    ∀ (pre : List Step) {tr : ExecTrace}, (∀ x ∈ pre, x.cls = .invisible) →
      SetupIniN a b tr → SetupIniN a b (runSteps pre tr)
  | [], _, _, h => h
  | x :: pre, _, hinv, h =>
    setupIniN_runSteps_invisible pre (fun y hy => hinv y (List.mem_cons_of_mem _ hy))
      (setupIniN_step_nonSetup x (Or.inl (hinv x (List.mem_cons_self ..))) h)

private theorem step_le_next_kg (s : Step) (tr : ExecTrace) : tr ≤ s.next tr :=
  ((reachability.step s.toInput).2.run tr).2.property

private theorem runSteps_append_kg : ∀ (xs ys : List Step) (tr : ExecTrace),
    runSteps (xs ++ ys) tr = runSteps ys (runSteps xs tr)
  | [], _, _ => rfl
  | s :: xs, ys, tr => runSteps_append_kg xs ys (s.next tr)

private theorem runSteps_le_kg : ∀ (ss : List Step) (tr : ExecTrace), tr ≤ runSteps ss tr
  | [], tr => Trace.le_refl tr
  | s :: ss, tr => Trace.le_trans _ _ _ (step_le_next_kg s tr) (runSteps_le_kg ss (s.next tr))

private theorem at?_append_eq_of_proj_kg {E F : Type} [ExecTraceTypes.Has E] [ExecTraceTypes.Has F]
    (tr : ExecTrace) (x : E) {k : Nat} (hk : k = tr.length)
    (hproj : (TraceEntryHas.proj (TraceEntryHas.inj x : ExecTrace.Entry) : Option F) = none) :
    (tr.append x |>.at? k : Option F) = none := by
  subst hk
  rw [at?_append_self_kg]
  exact hproj

private theorem isCurrentSnapshot_of_le_kg {tr tr' : ExecTrace} (hle : tr ≤ tr') {stateIdx : Nat}
    (hlt : stateIdx < tr.length) (hcur : isCurrentSnapshot tr' stateIdx = true) :
    isCurrentSnapshot tr stateIdx = true := by
  have hat_eq : ∀ j, j < tr.length →
      DY.Libsignal.TripleRatchet.getStoredLocalStateAt? TRState tr' j =
      DY.Libsignal.TripleRatchet.getStoredLocalStateAt? TRState tr j := fun j hj => by
    unfold DY.Libsignal.TripleRatchet.getStoredLocalStateAt?
    rw [at?_eq_of_lt_length_kg (E := Symbolic.Proofs.Keygen.SlotEnv.TrStE) hle hj]
  unfold isCurrentSnapshot at hcur ⊢
  rw [hat_eq stateIdx hlt] at hcur
  cases hst : DY.Libsignal.TripleRatchet.getStoredLocalStateAt? TRState tr stateIdx with
  | none => rw [hst] at hcur; cases hcur
  | some st =>
    rw [hst] at hcur
    rw [List.all_eq_true] at hcur ⊢
    intro j hj
    rw [List.mem_range'_1] at hj
    have hj_lt : j < tr.length := by omega
    have hj_in' : j ∈ List.range' (stateIdx + 1) (tr'.length - (stateIdx + 1)) := by
      rw [List.mem_range'_1]; have := DY.Trace.length_le _ _ hle; omega
    have h := hcur j hj_in'
    rwa [hat_eq j hj_lt] at h

private theorem setupIniN_of_matchesEventsAtKeygen {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} :
    ∀ {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes} {tr : ExecTrace} {ss : List Step}
      {evs : List CliEventKg} {vis : List VisEntry},
      SetupIniN ks.alice ks.bob tr →
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis →
      SetupIniN ks.alice ks.bob (runSteps ss tr)
  | _, _, _, _, _, _, h, .nil hinv => setupIniN_runSteps_invisible _ hinv h
  | _, _, _, _, _, _, h, .run1 hpre hrm hrest => by
    rw [runSteps_append_kg, runSteps]
    exact setupIniN_of_matchesEventsAtKeygen
      (setupIniN_step_nonSetup _ (Or.inr (Or.inl hrm.1)) (setupIniN_runSteps_invisible _ hpre h)) hrest
  | _, _, _, _, _, _, h, .run0 hpre _ hrest => by
    rw [runSteps_append_kg]
    exact setupIniN_of_matchesEventsAtKeygen (setupIniN_runSteps_invisible _ hpre h) hrest
  | _, _, _, _, _, _, h, .env (ev := ev) hpre hem hrest => by
    rw [runSteps_append_kg, runSteps]
    have hns : ∀ s' tr' v', EnvMatchesKeygen interp kemKeyGen ks S g tr' s' ev v' →
        s'.cls = .env ∧ ∀ p idx, s' ≠ .registerCorruptIdentity p idx := by
      intro s' _ _ hm
      cases ev with
      | leak _ _ => exact ⟨hm.1, fun p idx h' => by rw [h'] at hm; exact hm.2.1⟩
      | breakDH => exact ⟨by rw [hm.1]; rfl, fun _ _ h' => by rw [hm.1] at h'; cases h'⟩
      | breakKEM => exact ⟨by rw [hm.1]; rfl, fun _ _ h' => by rw [hm.1] at h'; cases h'⟩
      | invertDH _ _ =>
        obtain ⟨_, rfl, _⟩ := hm; exact ⟨rfl, fun _ _ h' => by cases h'⟩
      | invertKEM _ _ =>
        obtain ⟨_, rfl, _⟩ := hm; exact ⟨rfl, fun _ _ h' => by cases h'⟩
      | registerCorrupt _ _ => cases hm
    exact setupIniN_of_matchesEventsAtKeygen
      (setupIniN_step_nonSetup _ (Or.inr (Or.inr (hns _ _ _ hem)))
        (setupIniN_runSteps_invisible _ hpre h)) hrest
  | _, _, _, _, _, _, h, .clear hrest => setupIniN_of_matchesEventsAtKeygen h hrest

/-! ### `Step.aliceStart` trace evaluation, `ok`, and `stepView` -/

private theorem step_aliceStart_next_eq_move (a b : Participant) (idS regB : Nat)
    (bh : BundleHandles) (tr : ExecTrace) :
    (Step.aliceStart a b idS regB bh).next tr =
      (DY.Libsignal.Composed.Refinement.Move.aliceStart a b idS regB bh 35).next tr := by
  unfold Step.next Step.toInput DY.Libsignal.Composed.Refinement.Move.next DY.Libsignal.Composed.Refinement.Move.act
  dsimp only
  rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.Composed.aliceStart.reachability
      (a, b, idS, regB, bh) tr, DY.Traceful.run_bind]
  dsimp only [DY.Libsignal.Composed.aliceStart.reachability, DY.ReachabilityConfig.make]
  cases h : ((DY.Libsignal.Composed.aliceStart a b idS regB bh).run tr).1 <;>
    simp [DY.Traceful.run_pure]

private theorem step_aliceStart_ok_inv {tr : ExecTrace} {a b : Participant}
    {idS regB : Nat} {bh : BundleHandles}
    (hok : (Step.aliceStart a b idS regB bh).ok tr = true) :
    ∃ (ikA ikB vkB spk spkSig pqpk pqpkSig : DY.Bytes) (opk : Option DY.Bytes) (honest : Bool),
      Symbolic.Swarm.COMPOSED.CompTrace.PQXDHStoredAt tr a { kind := .identity, sk := ikA } idS ∧
      tr.EventLoggedAt (PQXDHEvent.IdentityRegistered b ikB vkB honest) regB ∧
      Symbolic.Swarm.COMPOSED.CompTrace.NetMsgAt spk bh.spk tr ∧
      Symbolic.Swarm.COMPOSED.CompTrace.NetMsgAt spkSig bh.spkSig tr ∧
      Symbolic.Swarm.COMPOSED.CompTrace.NetMsgAt pqpk bh.pqpk tr ∧
      Symbolic.Swarm.COMPOSED.CompTrace.NetMsgAt pqpkSig bh.pqpkSig tr ∧
      ((bh.opk = none ∧ opk = none) ∨
        (∃ idx u, bh.opk = some idx ∧ opk = some u ∧
          Symbolic.Swarm.COMPOSED.CompTrace.NetMsgAt u idx tr)) ∧
      (Step.aliceStart a b idS regB bh).next tr =
        Symbolic.Swarm.CREF.aliceStartTrOfOut tr a b
          (Symbolic.Swarm.COMPOSED.CompTrace.aliceOut tr ikA ikB spk pqpk opk) := by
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
    rcases h1 : ((DY.Libsignal.PQXDH.aliceHandshake a b idS regB bh).run tr).1 with _ | o
    · simp [h1] at hok'
    · have hle : tr.length ≤
          ((DY.Libsignal.PQXDH.aliceHandshake a b idS regB bh).run tr).2.val.length :=
        DY.Trace.length_le _ _
          ((DY.Libsignal.PQXDH.aliceHandshake a b idS regB bh).run tr).2.property
      dsimp only
      simp only [DY.Libsignal.TripleRatchet.traceLength, DY.Random.genRand_eq_1,
        DY.Network.sendMessage_eq_1, DY.ProtocolEvent.logEvent_eq_1,
        DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1,
        DY.appendEntry_eq_1, DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure,
        DY.Trace.append_eq_1, DY.Trace.length_eq_2, Nat.add_assoc]
      omega
  have hcases := Symbolic.Swarm.CREF.aliceStart_next_cases a b idS regB bh 35 tr
  rw [← step_aliceStart_next_eq_move] at hcases
  rcases hcases with h_id | h_rnd |
    ⟨ikA, ikB, vkB, spk, spkSig, pqpk, pqpkSig, opk, honest,
      hstA, hregB, hspk, hspkSig, hpq, hpqSig, hopk, hnext⟩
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
    (hspk : tr.at? bh.spk = some (Symbolic.Swarm.CREF.ini_NetE spkPk))
    (hspkSig : tr.at? bh.spkSig = some (Symbolic.Swarm.CREF.ini_NetE spkSig))
    (hpq : tr.at? bh.pqpk = some (Symbolic.Swarm.CREF.ini_NetE pqPk))
    (hpqSig : tr.at? bh.pqpkSig = some (Symbolic.Swarm.CREF.ini_NetE pqSig))
    (hv1 : DY.Signature.verify vkB (DY.Libsignal.PQXDH.encodeEC spkPk) spkSig = true)
    (hv2 : DY.Signature.verify vkB (DY.Libsignal.PQXDH.encodeKEM pqPk) pqSig = true)
    (hopk : Symbolic.Swarm.CREF.NetOpt tr bh.opk opk)
    (hlow : x25519LowOrder spkPk = false)
    (hlowO : (opk.all fun o => !x25519LowOrder o) = true) :
    let o := Symbolic.Swarm.COMPOSED.CompTrace.aliceOut tr ikA ikBPk spkPk pqPk opk
    (Step.aliceStart a b idH regB bh).ok tr = true ∧
    (Step.aliceStart a b idH regB bh).next tr =
      Symbolic.Swarm.CREF.aliceStartTrOfOut tr a b o := by
  intro o
  have hruns := Symbolic.Swarm.CREF.Runs.aliceStart hid hreg hspk hspkSig hpq hpqSig
    hv1 hv2 hopk hlow hlowO
  have hok : (Step.aliceStart a b idH regB bh).ok tr = true := by
    unfold Step.ok Step.toInput; dsimp only
    rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_ok DY.Libsignal.Composed.aliceStart.reachability
      (a, b, idH, regB, bh) tr]
    dsimp only [DY.Libsignal.Composed.aliceStart.reachability, DY.ReachabilityConfig.make]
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
    unfold Symbolic.Swarm.COMPOSED.CompTrace.NetMsgAt at hspk'
    rw [hspk] at hspk'
    cases hspk'; rfl
  have hpq_eq : pqpk' = pqPk := by
    unfold Symbolic.Swarm.COMPOSED.CompTrace.NetMsgAt at hpq'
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
        unfold Symbolic.Swarm.COMPOSED.CompTrace.NetMsgAt at hnet
        dsimp only [Symbolic.Swarm.CREF.NetOpt] at hopk
        rw [hopk] at hnet
        cases hnet; exact hos
  subst hikA; subst hikB; subst hspk_eq; subst hpq_eq; subst hopk_eq
  exact hnext

private theorem stepView_aliceStart_of_next {tr : ExecTrace} {a b : Participant}
    {idS regB : Nat} {bh : BundleHandles} {o : AliceHandshakeOut} {wrapped : Bool}
    (hok : (Step.aliceStart a b idS regB bh).ok tr = true)
    (hnext : (Step.aliceStart a b idS regB bh).next tr =
      Symbolic.Swarm.CREF.aliceStartTrOfOut tr a b o) :
    stepView (Step.aliceStart a b idS regB bh) tr wrapped =
      ⟨.recv, received tr ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList), .bundle, none⟩ ::
        (rngEntry (randTerm tr.length 32) :: kyberCoinEntries (randTerm (tr.length + 1) 32) ++
          [{ rngEntry (randTerm (tr.length + 2) 32) with anchor := some (tr.length + 5) }]) := by
  unfold stepView
  rw [hok, hnext]
  simp only [↓reduceIte, Symbolic.Swarm.CREF.exposures_aliceStartTrOfOut, List.append_nil]
  unfold aliceVis
  rw [Symbolic.Swarm.CREF.newRandoms_aliceStartTrOfOut,
      Symbolic.Swarm.CREF.eventIdx_isAliceDone_aliceStartTrOfOut]
  rfl

/-! ### Deterministic `DrawsMatchKeygen` + `GhostWFKeygen` coin pinning for `aliceStart` -/

private theorem aliceStart_draws_pin
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ts : Nat} {tVec : List.Vector (BitVec 8) initiateTapeLen}
    (hdraws : DrawsMatchKeygen interp kemKeyGen ks S g
      (rngEntry (randTerm ts 32) :: kyberCoinEntries (randTerm (ts + 1) 32) ++
        [{ rngEntry (randTerm (ts + 2) 32) with anchor := some (ts + 5) }])
      tVec.toList)
    (hlen0 : (g.σ ts 32).length = 32)
    (hlen2 : (g.σ (ts + 2) 32).length = 32) :
    gamma interp S g (randTerm ts 32) = tVec.toList.take 32 ∧
    gamma interp S g (randTerm (ts + 1) 32) = (initiateKemCoins tVec).toList ∧
    gamma interp S g (randTerm (ts + 2) 32) = (tVec.toList.drop 160).take 32 := by
  obtain ⟨pieces, _, hpref, hF⟩ := hdraws
  have hlen_drs : (rngEntry (randTerm ts 32) :: kyberCoinEntries (randTerm (ts + 1) 32) ++
      [{ rngEntry (randTerm (ts + 2) 32) with anchor := some (ts + 5) }]).length = 34 := by
    simp [kyberCoinEntries]
  have hlen_p : pieces.length = 34 := hF.length_eq.trans hlen_drs
  have hget : ∀ i (hi : i < 34),
      BytesMatchEntryKeygen interp kemKeyGen ks S g .rng pieces[i]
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
  have hp_mid : ∀ j (hj : j < 32),
      pieces[j + 1].length = 4 ∧
      (gamma interp S g (randTerm (ts + 1) 32)).length = 32 ∧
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
  have hsum : ∀ (k : Nat) (hk : k ≤ 32),
      ((pieces.drop 1).take k).flatten.length = 4 * k := by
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
    rw [hsplit_flat, List.append_assoc, List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)]
  have h33_eq : pieces[33] = (tVec.toList.drop 160).take 32 := by
    rw [hsplit_flat, List.append_assoc, List.drop_append, hp0_len,
      List.drop_eq_nil_of_le (by omega), List.nil_append,
      show 160 - 32 = 128 from rfl, List.drop_append, hmid_len,
      List.drop_eq_nil_of_le (by omega), List.nil_append,
      Nat.sub_self, List.drop_zero, List.take_of_length_le (by omega)]
  have he_eq : gamma interp S g (randTerm (ts + 1) 32) = (initiateKemCoins tVec).toList := by
    have hlen_e := (hp_mid 0 (by decide)).2.1
    apply List.ext_getElem?
    intro j
    by_cases hj : j < 32
    · rw [← (hp_mid j hj).2.2, List.head?_eq_getElem?]
      have hmid_slice : ∀ k (hk : k < 32),
          ((pieces.drop 1).take 32).flatten[4 * k]? = pieces[k + 1][0]? := by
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

private theorem aliceStartTrOfOut_eq_next {tr : ExecTrace} {a b : Participant}
    {idS regB : Nat} {bh : BundleHandles} {o : AliceHandshakeOut}
    (hnext : (Step.aliceStart a b idS regB bh).next tr =
      Symbolic.Swarm.CREF.aliceStartTrOfOut tr a b o) :
    (Step.aliceStart a b idS regB bh).next tr =
      Symbolic.Swarm.CREF.aliceStartTrOfOut tr a b o := hnext

private theorem trRecordStateInvKg_bob_of_aliceStart
    {interp : ExternInterpretation} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {tr : ExecTrace} {o : AliceHandshakeOut} {b_rec : HwBytes}
    (hNe : ks.alice ≠ ks.bob)
    (hB : RecordEntryInvKg interp S g tr ks.bob b_rec) :
    RecordEntryInvKg interp S g (Symbolic.Swarm.CREF.aliceStartTrOfOut tr ks.alice ks.bob o)
      ks.bob b_rec := by
  have hfr := Symbolic.Swarm.CREF.CliPure.IniPure.b2Frame_aliceStartTrOfOut tr ks.alice ks.bob o
  obtain ⟨rec, st, stateIdx, hrb, hget, hcur, hsr, hsk, hks, hnd1, hnd2, hlt⟩ := hB
  refine ⟨rec, st, stateIdx, hrb, ?_, ?_, hsr, ?_, hks, hnd1, hnd2, hlt⟩
  · exact Symbolic.Swarm.CREF.CliPure.IniPure.b2Frame_getLocalState hfr hget
  · exact Symbolic.Swarm.CREF.CliPure.IniPure.b2Frame_isCurrentSnapshot hfr hNe.symm hget hcur
  · intro c hc k hk
    obtain ⟨pk, rIdx, src, i_ev, seed, hev, hnotSk, hnotRc, hseed, hpk, hfind⟩ := hsk c hc k hk
    refine ⟨pk, rIdx, src, i_ev, seed, ?_, ?_, ?_, hseed, hpk, hfind⟩
    · exact Symbolic.Swarm.CREF.CliPure.IniPure.b2Frame_eventLoggedAt hfr hev
    · exact Symbolic.Swarm.CREF.CliPure.IniPure.b2Frame_skippedKeyUsedB hfr hnotSk
    · exact Symbolic.Swarm.CREF.CliPure.IniPure.b2Frame_receiverKeyUsedB hfr hNe.symm hnotRc

private theorem bobDone_aliceStartTrOfOut (tr : ExecTrace) (a b : Participant)
    (o : AliceHandshakeOut) :
    bobDoneLrBaseKeysKg (Symbolic.Swarm.CREF.aliceStartTrOfOut tr a b o) =
      bobDoneLrBaseKeysKg tr ∧
    bobDonePqPksKg (Symbolic.Swarm.CREF.aliceStartTrOfOut tr a b o) =
      bobDonePqPksKg tr := by
  have happ_other : ∀ {E : Type} [ExecTraceTypes.Has E] (t : ExecTrace) (x : E)
      (h : ∀ ev : PQEvEntryKg,
        (TraceEntryHas.proj (TraceEntryHas.inj x : ExecTrace.Entry) : Option PQEvEntryKg) = some ev →
        ∀ b' a' ikB ikA spk pqpk opk ek ct keys,
          ev.ev ≠ .BobDone b' a' ikB ikA spk pqpk opk ek ct keys),
      bobDoneLrBaseKeysKg (t.append x) = bobDoneLrBaseKeysKg t ∧
      bobDonePqPksKg (t.append x) = bobDonePqPksKg t := by
    intro E _ t x hx
    have hlen : (t.append x).length = t.length + 1 := by
      simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    have hlt_eq : ∀ j, j < t.length →
        (t.append x).getEventAt PQXDHEvent j = t.getEventAt PQXDHEvent j := by
      intro j hj
      simp only [DY.Trace.getEventAt_eq_1]
      rw [Symbolic.Swarm.CREF.TR.at?_append_of_lt t x hj]
    have hhere : ∀ b' a' ikB ikA spk pqpk opk ek ct keys,
        (t.append x).getEventAt PQXDHEvent t.length ≠
          some (.BobDone b' a' ikB ikA spk pqpk opk ek ct keys) := by
      intro b' a' ikB ikA spk pqpk opk ek ct keys hge
      simp only [DY.Trace.getEventAt_eq_1, at?_append_self_kg] at hge
      cases hp : (TraceEntryHas.proj (TraceEntryHas.inj x : ExecTrace.Entry) : Option PQEvEntryKg) with
      | none => rw [hp] at hge; cases hge
      | some e =>
        rw [hp] at hge; injection hge with he
        exact hx e hp b' a' ikB ikA spk pqpk opk ek ct keys he
    constructor
    · unfold bobDoneLrBaseKeysKg
      rw [hlen, List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
      cases hlast : (t.append x).getEventAt PQXDHEvent t.length with
      | none =>
        simp only [List.append_nil]
        exact List.filterMap_congr fun j hj => by rw [hlt_eq j (List.mem_range.mp hj)]
      | some ev =>
        cases ev with
        | BobDone b' a' ikB ikA spk pqpk opk ek ct keys =>
          exact absurd hlast (hhere b' a' ikB ikA spk pqpk opk ek ct keys)
        | _ =>
          simp only [List.append_nil]
          exact List.filterMap_congr fun j hj => by rw [hlt_eq j (List.mem_range.mp hj)]
    · unfold bobDonePqPksKg
      rw [hlen, List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
      cases hlast : (t.append x).getEventAt PQXDHEvent t.length with
      | none =>
        simp only [List.append_nil]
        exact List.filterMap_congr fun j hj => by rw [hlt_eq j (List.mem_range.mp hj)]
      | some ev =>
        cases ev with
        | BobDone b' a' ikB ikA spk pqpk opk ek ct keys =>
          exact absurd hlast (hhere b' a' ikB ikA spk pqpk opk ek ct keys)
        | _ =>
          simp only [List.append_nil]
          exact List.filterMap_congr fun j hj => by rw [hlt_eq j (List.mem_range.mp hj)]
  have happ_none : ∀ {E : Type} [ExecTraceTypes.Has E] (t : ExecTrace) (x : E),
      (TraceEntryHas.proj (TraceEntryHas.inj x : ExecTrace.Entry) : Option PQEvEntryKg) = none →
      bobDoneLrBaseKeysKg (t.append x) = bobDoneLrBaseKeysKg t ∧
      bobDonePqPksKg (t.append x) = bobDonePqPksKg t :=
    fun t x hp => happ_other t x (fun _ h => by rw [hp] at h; cases h)
  have h1 : ∀ {E : Type} [ExecTraceTypes.Has E] (t : ExecTrace) (x : E),
      (TraceEntryHas.proj (TraceEntryHas.inj x : ExecTrace.Entry) : Option PQEvEntryKg) = none →
      bobDoneLrBaseKeysKg (t.append x) = bobDoneLrBaseKeysKg t := fun t x hp => (happ_none t x hp).1
  have h2 : ∀ {E : Type} [ExecTraceTypes.Has E] (t : ExecTrace) (x : E),
      (TraceEntryHas.proj (TraceEntryHas.inj x : ExecTrace.Entry) : Option PQEvEntryKg) = none →
      bobDonePqPksKg (t.append x) = bobDonePqPksKg t := fun t x hp => (happ_none t x hp).2
  unfold Symbolic.Swarm.CREF.aliceStartTrOfOut
  dsimp only
  constructor
  · rw [h1 _ _ rfl, h1 _ _ rfl, h1 _ _ rfl,
      (happ_other _ _ (fun _ h => by
        rw [Symbolic.Swarm.COMPOSED.CompTrace.proj_inj_eq] at h
        injection h with h'; subst h'; intro _ _ _ _ _ _ _ _ _ _ hc; cases hc)).1,
      h1 _ _ rfl, h1 _ _ rfl, h1 _ _ rfl, h1 _ _ rfl, h1 _ _ rfl]
  · rw [h2 _ _ rfl, h2 _ _ rfl, h2 _ _ rfl,
      (happ_other _ _ (fun _ h => by
        rw [Symbolic.Swarm.COMPOSED.CompTrace.proj_inj_eq] at h
        injection h with h'; subst h'; intro _ _ _ _ _ _ _ _ _ _ hc; cases hc)).2,
      h2 _ _ rfl, h2 _ _ rfl, h2 _ _ rfl, h2 _ _ rfl, h2 _ _ rfl]

private theorem opkUsedB_aliceStartTrOfOut (tr : ExecTrace) (a b : Participant)
    (o : AliceHandshakeOut) (p : Participant) (pk : DY.Bytes) :
    opkUsedB (Symbolic.Swarm.CREF.aliceStartTrOfOut tr a b o) p pk = opkUsedB tr p pk := by
  have happ : ∀ {E : Type} [ExecTraceTypes.Has E] (t : ExecTrace) (x : E)
      (h : ∀ ev : PQEvEntryKg,
        (TraceEntryHas.proj (TraceEntryHas.inj x : ExecTrace.Entry) : Option PQEvEntryKg) = some ev →
        ∀ p' pk', ev.ev ≠ .OPKUsed p' pk'),
      opkUsedB (t.append x) p pk = opkUsedB t p pk := by
    intro E _ t x hx
    unfold opkUsedB DY.Libsignal.PQXDH.anyEventOnTrace
    have hlen : (t.append x).length = t.length + 1 := by
      simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    rw [hlen, List.range_succ, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
    have hlast : (t.append x).getEventAt PQXDHEvent t.length = none ∨
        ∃ ev, (t.append x).getEventAt PQXDHEvent t.length = some ev ∧
          ∀ b' pk', ev ≠ .OPKUsed b' pk' := by
      simp only [DY.Trace.getEventAt_eq_1, at?_append_self_kg]
      cases hp : (TraceEntryHas.proj (TraceEntryHas.inj x : ExecTrace.Entry) : Option PQEvEntryKg) with
      | none => exact Or.inl rfl
      | some e => exact Or.inr ⟨e.ev, rfl, hx e hp⟩
    rcases hlast with hnone | ⟨ev, hsome, hne⟩
    · simp only [hnone, Bool.or_false]
      exact Bool.eq_iff_iff.mpr (by
        simp only [List.any_eq_true, List.mem_range]
        constructor <;> rintro ⟨j, hj, h⟩ <;>
          exact ⟨j, hj, by simpa only [DY.Trace.getEventAt_eq_1,
            Symbolic.Swarm.CREF.TR.at?_append_of_lt t x hj] using h⟩)
    · simp only [hsome]
      cases ev with
      | OPKUsed b' pk' => exact absurd rfl (hne b' pk')
      | _ =>
        simp only [Bool.or_false]
        exact Bool.eq_iff_iff.mpr (by
          simp only [List.any_eq_true, List.mem_range]
          constructor <;> rintro ⟨j, hj, h⟩ <;>
            exact ⟨j, hj, by simpa only [DY.Trace.getEventAt_eq_1,
              Symbolic.Swarm.CREF.TR.at?_append_of_lt t x hj] using h⟩)
  have happ_none : ∀ {E : Type} [ExecTraceTypes.Has E] (t : ExecTrace) (x : E),
      (TraceEntryHas.proj (TraceEntryHas.inj x : ExecTrace.Entry) : Option PQEvEntryKg) = none →
      opkUsedB (t.append x) p pk = opkUsedB t p pk :=
    fun t x hp => happ t x (fun _ h => by rw [hp] at h; cases h)
  unfold Symbolic.Swarm.CREF.aliceStartTrOfOut
  dsimp only
  rw [happ_none _ _ rfl, happ_none _ _ rfl, happ_none _ _ rfl,
      happ _ _ (fun _ h => by
        rw [Symbolic.Swarm.COMPOSED.CompTrace.proj_inj_eq] at h
        injection h with h'; subst h'; intro _ _ hc; cases hc),
      happ_none _ _ rfl, happ_none _ _ rfl, happ_none _ _ rfl,
      happ_none _ _ rfl, happ_none _ _ rfl]

private theorem sessionBaseKeys_mono_of_le {tr tr' : ExecTrace} (hle : tr ≤ tr')
    {stateIdx : Nat} {ls : DY.PersistentLocalState.LocalState TRState}
    (hls : (tr.at? stateIdx : Option Symbolic.Proofs.Keygen.SlotEnv.TrStE) = some ⟨ls⟩)
    {ek : DY.Bytes} (hek : ek ∈ sessionBaseKeys tr stateIdx) :
    ek ∈ sessionBaseKeys tr' stateIdx := by
  have hls' : (tr'.at? stateIdx : Option Symbolic.Proofs.Keygen.SlotEnv.TrStE) = some ⟨ls⟩ :=
    Symbolic.Proofs.Keygen.SlotEnv.at?_some_of_le hle hls
  unfold sessionBaseKeys DY.ExecTrace.getLocalStateAt DY.Libsignal.Composed.Refinement.sessionHandshakeEvents at hek ⊢
  rw [hls] at hek; rw [hls']
  simp only [Option.map_some] at hek ⊢
  obtain ⟨ev, hev_mem, hfind⟩ := List.mem_filterMap.mp hek
  obtain ⟨idx, hidx_r, hget⟩ := List.mem_filterMap.mp hev_mem
  have hidx_lt : idx < tr.length := List.mem_range.mp hidx_r
  have hidx_lt' : idx < tr'.length := Nat.lt_of_lt_of_le hidx_lt (DY.Trace.length_le _ _ hle)
  refine List.mem_filterMap.mpr ⟨ev, List.mem_filterMap.mpr ⟨idx, List.mem_range.mpr hidx_lt', ?_⟩, hfind⟩
  have hce : tr'.getEventAt ComposedEvent idx = tr.getEventAt ComposedEvent idx := by
    simp only [DY.Trace.getEventAt_eq_1]
    rw [at?_eq_of_lt_length_kg (E := DY.ProtocolEvent.ExecEntryT ComposedEvent) hle hidx_lt]
  rw [hce]
  cases h1 : tr.getEventAt ComposedEvent idx with
  | none => rw [h1] at hget; cases hget
  | some cev =>
    rw [h1] at hget
    cases cev with
    | HandshakeSession s d =>
      dsimp only at hget ⊢
      split at hget
      · rename_i hs_eq
        simp only [hs_eq, ↓reduceIte]
        have hpq : tr'.getEventAt PQXDHEvent d = tr.getEventAt PQXDHEvent d := by
          simp only [DY.Trace.getEventAt_eq_1] at hget ⊢
          cases hatd : (tr.at? d : Option PQEvEntryKg) with
          | none => rw [hatd] at hget; cases hget
          | some e => rw [Symbolic.Proofs.Keygen.SlotEnv.at?_some_of_le hle hatd]
        rw [hpq]; exact hget
      · cases hget

private theorem traceful_bind_pure_snd_kg {α : Type} (x : Traceful α) (tr : ExecTrace) :
    ((x >>= fun _ => (pure () : Traceful Unit)).run tr).2.val = (x.run tr).2.val := by
  rw [DY.Traceful.run_bind]
  cases h : (x.run tr).1 <;> simp [h, DY.Traceful.run_pure]

private theorem skippedKeySrcLt_of_noNewSk {α : Type} {x : Traceful α}
    (hx : Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk x) {tr : ExecTrace}
    (h : Symbolic.Swarm.CREF.CliPure.TR.SkippedKeySrcLt tr) :
    Symbolic.Swarm.CREF.CliPure.TR.SkippedKeySrcLt (x.run tr).2.val :=
  fun s pk n seed rIdx src i hev =>
    Nat.lt_of_lt_of_le (h s pk n seed rIdx src i (hx tr s pk n seed rIdx src i hev))
      (DY.Trace.length_le tr (x.run tr).2.val (x.run tr).2.property)

private theorem skippedKeySrcLt_of_appendsOnlyEnv {tr tr' : ExecTrace}
    (happ : AppendsOnlyEnv tr tr')
    (h : Symbolic.Swarm.CREF.CliPure.TR.SkippedKeySrcLt tr) :
    Symbolic.Swarm.CREF.CliPure.TR.SkippedKeySrcLt tr' := by
  intro s pk n seed rIdx src i hev
  have hlt' : i < tr'.length := by
    simp only [DY.Trace.EventLoggedAt_eq_1] at hev
    exact Symbolic.Proofs.Keygen.SlotEnv.lt_length_of_at?_some hev
  by_cases hlt : i < tr.length
  · have hev₀ : tr.EventLoggedAt (TREvent.SkippedKeyStored s pk n seed rIdx src) i := by
      simp only [DY.Trace.EventLoggedAt_eq_1] at hev ⊢
      rwa [← at?_eq_of_lt_length_kg (E := DY.ProtocolEvent.ExecEntryT TREvent) happ.1 hlt]
    exact Nat.lt_of_lt_of_le (h s pk n seed rIdx src i hev₀) (DY.Trace.length_le _ _ happ.1)
  · exfalso
    have hge : tr.length ≤ i := Nat.le_of_not_lt hlt
    have hproj : (TraceEntryHas.proj (tr'.at i hlt') :
        Option (DY.ProtocolEvent.ExecEntryT TREvent)) =
        some ⟨TREvent.SkippedKeyStored s pk n seed rIdx src⟩ := by
      simp only [DY.Trace.EventLoggedAt_eq_1, DY.Trace.at?, hlt', ↓reduceDIte] at hev
      exact hev
    have hexp := (happ.2 i hlt' hge).2.1 ⟨TREvent.SkippedKeyStored s pk n seed rIdx src⟩ hproj
    cases hexp

private theorem noNewSk_genPrekeyPairs (p : Participant) (hId : Nat) :
    ∀ n, Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk
      (DY.Libsignal.Composed.Refinement.Keygen.genPrekeyPairs p hId n)
  | 0 => Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.pure ()
  | n + 1 =>
    Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.bind (noNewSk_genPrekeyPairs p hId n) fun _ =>
      Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.bind
        (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.genOneTimePrekey p) fun _ =>
        Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.bind
          (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.genPQPrekey p hId) fun _ =>
          Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.pure ()

private theorem skippedKeySrcLt_setupTraceN (ks : KeygenSetup) :
    Symbolic.Swarm.CREF.CliPure.TR.SkippedKeySrcLt (setupTraceN ks) := by
  unfold setupTraceN DY.Libsignal.Composed.Refinement.Keygen.setupActN
  refine skippedKeySrcLt_of_noNewSk ?_ fun _ _ _ _ _ _ i hev => by
    simp only [DY.Trace.EventLoggedAt_eq_1] at hev
    have hlt := Symbolic.Proofs.Keygen.SlotEnv.lt_length_of_at?_some hev
    rw [DY.Trace.length_eq_1] at hlt
    omega
  exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.bind
    (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.registerIdentity ks.alice) fun hA =>
    Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.bind
      (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.registerIdentity ks.bob) fun hB =>
      Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.bind
        (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.genSignedPrekey ks.bob hB) fun _ =>
        Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.bind
          (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.genPQPrekey ks.bob hB) fun _ =>
          Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.bind
            (noNewSk_genPrekeyPairs ks.bob hB ks.nB) fun _ =>
            Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.bind
              (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.genSignedPrekey ks.alice hA) fun _ =>
              Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.bind
                (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.genPQPrekey ks.alice hA) fun _ =>
                noNewSk_genPrekeyPairs ks.alice hA ks.nA

private theorem skippedKeySrcLt_step_next (s : Step) {tr : ExecTrace}
    (h : Symbolic.Swarm.CREF.CliPure.TR.SkippedKeySrcLt tr) :
    Symbolic.Swarm.CREF.CliPure.TR.SkippedKeySrcLt (s.next tr) := by
  cases s with
  | network msg =>
    have heq : (Step.network msg).next tr = (DY.Libsignal.Composed.Refinement.Move.attackerSend msg).next tr := by
      unfold Step.next Step.toInput DY.Libsignal.Composed.Refinement.Move.next DY.Libsignal.Composed.Refinement.Move.act
      dsimp only
      rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Network.reachability msg tr, traceful_bind_pure_snd_kg]
    rw [heq]; exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.skippedKeySrcLt_move_next _ h
  | registerIdentity p =>
    unfold Step.next Step.toInput; dsimp only
    rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.PQXDH.registerIdentity.reachability p tr]
    exact skippedKeySrcLt_of_noNewSk
      (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.registerIdentity p) h
  | registerCorruptIdentity p skIdx =>
    unfold Step.next Step.toInput; dsimp only
    rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.PQXDH.registerCorruptIdentity.reachability (p, skIdx) tr]
    dsimp only [DY.Libsignal.PQXDH.registerCorruptIdentity.reachability, DY.ReachabilityConfig.make]
    exact skippedKeySrcLt_of_noNewSk (by
      unfold DY.Libsignal.PQXDH.registerCorruptIdentity
      exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.bind
        (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.requireTracePredicate _) fun _ =>
        Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.bind
          (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.receiveMessage _) fun _ =>
          Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.bind
            (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.logEventPQ _) fun _ =>
            Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.logEventPQ _) h
  | genSignedPrekey b i =>
    unfold Step.next Step.toInput; dsimp only
    rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.PQXDH.genSignedPrekey.reachability (b, i) tr]
    exact skippedKeySrcLt_of_noNewSk
      (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.genSignedPrekey b i) h
  | genPQPrekey b i =>
    unfold Step.next Step.toInput; dsimp only
    rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.PQXDH.genPQPrekey.reachability (b, i) tr]
    exact skippedKeySrcLt_of_noNewSk
      (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.genPQPrekey b i) h
  | genOneTimePrekey b =>
    unfold Step.next Step.toInput; dsimp only
    rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.PQXDH.genOneTimePrekey.reachability b tr]
    exact skippedKeySrcLt_of_noNewSk
      (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.genOneTimePrekey b) h
  | aliceStart a b idS regB bh =>
    rw [step_aliceStart_next_eq_move]
    exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.skippedKeySrcLt_move_next _ h
  | bobStart b a kh regA mh pq spqr =>
    have heq : (Step.bobStart b a kh regA mh pq spqr).next tr =
        (DY.Libsignal.Composed.Refinement.Move.bobStart b a kh regA mh pq spqr 0).next tr := by
      unfold Step.next Step.toInput DY.Libsignal.Composed.Refinement.Move.next DY.Libsignal.Composed.Refinement.Move.act
      dsimp only
      rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.Composed.bobStart.reachability
        (b, a, kh, regA, mh, pq, spqr) tr, traceful_bind_pure_snd_kg]
      rfl
    rw [heq]; exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.skippedKeySrcLt_move_next _ h
  | messageEncrypt me stH cl pq =>
    have heq : (Step.messageEncrypt me stH cl pq).next tr =
        (DY.Libsignal.Composed.Refinement.Move.encrypt me stH cl pq none).next tr := by
      unfold Step.next Step.toInput DY.Libsignal.Composed.Refinement.Move.next DY.Libsignal.Composed.Refinement.Move.act
      dsimp only
      rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.TripleRatchet.messageEncrypt.reachability
        (me, stH, cl, pq) tr, traceful_bind_pure_snd_kg]
      rfl
    rw [heq]; exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.skippedKeySrcLt_move_next _ h
  | messageEncryptAbort me stH =>
    have heq : (Step.messageEncryptAbort me stH).next tr =
        (DY.Libsignal.Composed.Refinement.Move.encryptAbort me stH).next tr := by
      unfold Step.next Step.toInput DY.Libsignal.Composed.Refinement.Move.next DY.Libsignal.Composed.Refinement.Move.act
      dsimp only
      rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability
        (me, stH) tr, traceful_bind_pure_snd_kg]
      rfl
    rw [heq]; exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.skippedKeySrcLt_move_next _ h
  | messageDecrypt me stH msgIdx pq spqr =>
    have heq : (Step.messageDecrypt me stH msgIdx pq spqr).next tr =
        (DY.Libsignal.Composed.Refinement.Move.decrypt me stH msgIdx pq spqr false).next tr := by
      unfold Step.next Step.toInput DY.Libsignal.Composed.Refinement.Move.next DY.Libsignal.Composed.Refinement.Move.act
      dsimp only
      rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.TripleRatchet.messageDecrypt.reachability
        (me, stH, msgIdx, pq, spqr) tr, traceful_bind_pure_snd_kg]
      rfl
    rw [heq]; exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.skippedKeySrcLt_move_next _ h
  | messageDecryptSkipped me stH msgIdx skIdx pq spqr =>
    have heq : (Step.messageDecryptSkipped me stH msgIdx skIdx pq spqr).next tr =
        (DY.Libsignal.Composed.Refinement.Move.decryptSkipped me stH msgIdx skIdx pq spqr false).next tr := by
      unfold Step.next Step.toInput DY.Libsignal.Composed.Refinement.Move.next DY.Libsignal.Composed.Refinement.Move.act
      dsimp only
      rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
        (me, stH, msgIdx, skIdx, pq, spqr) tr, traceful_bind_pure_snd_kg]
      rfl
    rw [heq]; exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.skippedKeySrcLt_move_next _ h
  | exposeKey me stH k =>
    have heq : (Step.exposeKey me stH k).next tr =
        (DY.Libsignal.Composed.Refinement.Move.exposeKey me stH k).next tr := by
      unfold Step.next Step.toInput DY.Libsignal.Composed.Refinement.Move.next DY.Libsignal.Composed.Refinement.Move.act
      dsimp only
      rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.TripleRatchet.exposeKey.reachability
        (me, stH, k) tr, traceful_bind_pure_snd_kg]
      rfl
    rw [heq]; exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.skippedKeySrcLt_move_next _ h
  | exposeSpqr me stH =>
    have heq : (Step.exposeSpqr me stH).next tr =
        (DY.Libsignal.Composed.Refinement.Move.exposeSpqr me stH).next tr := by
      unfold Step.next Step.toInput DY.Libsignal.Composed.Refinement.Move.next DY.Libsignal.Composed.Refinement.Move.act
      dsimp only
      rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.TripleRatchet.exposeSpqr.reachability
        (me, stH) tr, traceful_bind_pure_snd_kg]
      rfl
    rw [heq]; exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.skippedKeySrcLt_move_next _ h
  | exposeSkipped skIdx =>
    have heq : (Step.exposeSkipped skIdx).next tr =
        (DY.Libsignal.Composed.Refinement.Move.exposeSkipped skIdx).next tr := by
      unfold Step.next Step.toInput DY.Libsignal.Composed.Refinement.Move.next DY.Libsignal.Composed.Refinement.Move.act
      dsimp only
      rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.TripleRatchet.exposeSkipped.reachability
        skIdx tr, traceful_bind_pure_snd_kg]
      rfl
    rw [heq]; exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.skippedKeySrcLt_move_next _ h
  | compromiseIK p stH =>
    have heq : (Step.compromiseIK p stH).next tr =
        (DY.Libsignal.Composed.Refinement.Move.compromiseIK p stH).next tr := by
      unfold Step.next Step.toInput DY.Libsignal.Composed.Refinement.Move.next DY.Libsignal.Composed.Refinement.Move.act
      dsimp only
      rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.PQXDH.compromiseIK.reachability
        (p, stH) tr, traceful_bind_pure_snd_kg]
      rfl
    rw [heq]; exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.skippedKeySrcLt_move_next _ h
  | compromiseSPK b stH =>
    have heq : (Step.compromiseSPK b stH).next tr =
        (DY.Libsignal.Composed.Refinement.Move.compromiseSPK b stH).next tr := by
      unfold Step.next Step.toInput DY.Libsignal.Composed.Refinement.Move.next DY.Libsignal.Composed.Refinement.Move.act
      dsimp only
      rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.PQXDH.compromiseSPK.reachability
        (b, stH) tr, traceful_bind_pure_snd_kg]
      rfl
    rw [heq]; exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.skippedKeySrcLt_move_next _ h
  | compromisePQSPK b stH =>
    have heq : (Step.compromisePQSPK b stH).next tr =
        (DY.Libsignal.Composed.Refinement.Move.compromisePQSPK b stH).next tr := by
      unfold Step.next Step.toInput DY.Libsignal.Composed.Refinement.Move.next DY.Libsignal.Composed.Refinement.Move.act
      dsimp only
      rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.PQXDH.compromisePQSPK.reachability
        (b, stH) tr, traceful_bind_pure_snd_kg]
      rfl
    rw [heq]; exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.skippedKeySrcLt_move_next _ h
  | compromiseOPK b stH =>
    have heq : (Step.compromiseOPK b stH).next tr =
        (DY.Libsignal.Composed.Refinement.Move.compromiseOPK b stH).next tr := by
      unfold Step.next Step.toInput DY.Libsignal.Composed.Refinement.Move.next DY.Libsignal.Composed.Refinement.Move.act
      dsimp only
      rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.PQXDH.compromiseOPK.reachability
        (b, stH) tr, traceful_bind_pure_snd_kg]
      rfl
    rw [heq]; exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.skippedKeySrcLt_move_next _ h
  | breakDH =>
    have heq : Step.breakDH.next tr = DY.Libsignal.Composed.Refinement.Move.brkDH.next tr := by
      unfold Step.next Step.toInput DY.Libsignal.Composed.Refinement.Move.next DY.Libsignal.Composed.Refinement.Move.act
      dsimp only
      rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.PQXDH.breakDH.reachability () tr]
      rfl
    rw [heq]; exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.skippedKeySrcLt_move_next _ h
  | breakKEM =>
    have heq : Step.breakKEM.next tr = DY.Libsignal.Composed.Refinement.Move.brkKEM.next tr := by
      unfold Step.next Step.toInput DY.Libsignal.Composed.Refinement.Move.next DY.Libsignal.Composed.Refinement.Move.act
      dsimp only
      rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.PQXDH.breakKEM.reachability () tr]
      rfl
    rw [heq]; exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.skippedKeySrcLt_move_next _ h
  | invertDH pkIdx =>
    unfold Step.next Step.toInput; dsimp only
    rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.PQXDH.invertDH.reachability pkIdx tr]
    dsimp only [DY.Libsignal.PQXDH.invertDH.reachability, DY.ReachabilityConfig.make]
    exact skippedKeySrcLt_of_noNewSk (by
      unfold DY.Libsignal.PQXDH.invertDH
      exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.bind
        (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.guardTrace _) fun _ =>
        Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.bind
          (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.receiveMessage _) fun pk => by
          cases DY.Libsignal.PQXDH.extractDhSecretKey (DY.X25519.normalizeX25519Key pk) with
          | none => exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.failure
          | some sk => exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.sendMessage sk) h
  | invertKEM pkIdx =>
    unfold Step.next Step.toInput; dsimp only
    rw [Symbolic.Proofs.Keygen.SlotEnv.stepIn_next DY.Libsignal.PQXDH.invertKEM.reachability pkIdx tr]
    dsimp only [DY.Libsignal.PQXDH.invertKEM.reachability, DY.ReachabilityConfig.make]
    exact skippedKeySrcLt_of_noNewSk (by
      unfold DY.Libsignal.PQXDH.invertKEM
      exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.bind
        (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.guardTrace _) fun _ =>
        Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.bind
          (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.receiveMessage _) fun _ =>
          Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.bind
            (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.monadLiftErr _) fun _ =>
            Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.sendMessage _) h

private theorem skippedKeySrcLt_runSteps : ∀ (ss : List Step) {tr : ExecTrace},
    Symbolic.Swarm.CREF.CliPure.TR.SkippedKeySrcLt tr →
    Symbolic.Swarm.CREF.CliPure.TR.SkippedKeySrcLt (runSteps ss tr)
  | [], _, h => h
  | s :: ss, _, h => skippedKeySrcLt_runSteps ss (skippedKeySrcLt_step_next s h)

private theorem skippedKeySrcLt_runTraceN (ks : KeygenSetup) (ss : List Step) :
    Symbolic.Swarm.CREF.CliPure.TR.SkippedKeySrcLt (runTraceN ks ss) :=
  skippedKeySrcLt_runSteps ss (skippedKeySrcLt_setupTraceN ks)

private theorem stepInvAtKg_snoc_aliceStart
    {interp : ExternInterpretation} {ks : KeygenSetup} {t t' : CliTurnKg}
    {evs : List CliEventKg} {accepted : List HwBytes}
    {g : Ghost} {ss_pre : List Step} {idS regB : Nat} {bh : BundleHandles}
    {ev : RunEvent} {peer : Address} {dir : String}
    {stA : PqParty} {dA : DirectorySnapshot}
    {X : UnreachedPqxdhPrimitives} {b : PreKeyBundleFields}
    {tVec : List.Vector (BitVec 8) initiateTapeLen}
    {x : RecordExtras} {gSess : GhostState HwBytes}
    {spk pqpk : DY.Bytes} {opk : Option DY.Bytes}
    (hwf : KeygenSetupWF ks)
    (hcontracts : ExternContractsHoldKeygen interp)
    (hmatch : RealPrimsMatchKg interp)
    (hreach : (runTraceN ks ss_pre).Reachable reachability)
    (hA : PartyInvFor interp realPEParams ks accepted ks.alice stA dA)
    (hid_b : b.idPub.toList = pubBytes interp (keygenIkSec ks.coinsB))
    (hspk_b : b.spkPub.toList = pubBytes interp (keygenSpkSec ks.coinsB))
    (hinit : initiateState X realPEParams stA.party stA.me b tVec = some (x, gSess))
    (hcmd : ev.cmd = .init peer dir)
    (hexit : ev.exit = some (0, []))
    (hinp : ev.input = DY.Libsignal.Composed.Refinement.Cli.bundleBlob (publicBundleOf b))
    (hrec_A : t'.records ks ks.alice = some (encodeRecordUnderExtras (fun _ => x) gSess))
    (hrec_other : ∀ p, p ≠ ks.alice → t'.records ks p = t.records ks p)
    (hdir_bob : t'.dirs ks.bob = t.dirs ks.bob)
    (hbobOff : t'.bobOff = t.bobOff)
    (hsent : t'.sent = t.sent)
    (hnext : (Step.aliceStart ks.alice ks.bob idS regB bh).next (runTraceN ks ss_pre) =
      Symbolic.Swarm.CREF.aliceStartTrOfOut (runTraceN ks ss_pre) ks.alice ks.bob
        (Symbolic.Swarm.COMPOSED.CompTrace.aliceOut (runTraceN ks ss_pre) (randTerm 0 32)
          (DY.DiffieHellman.dhPk (randTerm 5 32)) spk pqpk opk))
    (hγ_ikA : gamma interp (realOpaqueSem interp) g (randTerm 0 32) = keygenIkSec ks.coinsA)
    (hγ_ikB : gamma interp (realOpaqueSem interp) g (DY.DiffieHellman.dhPk (randTerm 5 32)) =
      pubBytes interp (keygenIkSec ks.coinsB))
    (hγ_spk : gamma interp (realOpaqueSem interp) g spk = b.spkPub.toList)
    (hγ_pqpk : gamma interp (realOpaqueSem interp) g pqpk = b.kpkPub.toList)
    (hγ_opk : opk.map (gamma interp (realOpaqueSem interp) g) = b.opk.map (fun p => p.2.toList))
    (hγ_ek : gamma interp (realOpaqueSem interp) g (randTerm (runTraceN ks ss_pre).length 32) =
      tVec.toList.take 32)
    (hγ_e : gamma interp (realOpaqueSem interp) g (randTerm ((runTraceN ks ss_pre).length + 1) 32) =
      (initiateKemCoins tVec).toList)
    (hγ_dhs : gamma interp (realOpaqueSem interp) g (randTerm ((runTraceN ks ss_pre).length + 2) 32) =
      (tVec.toList.drop 160).take 32)
    (hi : StepInvAtKg interp ks (realOpaqueSem interp) g ss_pre t evs accepted) :
    StepInvAtKg interp ks (realOpaqueSem interp) g
      (ss_pre ++ [.aliceStart ks.alice ks.bob idS regB bh]) t' (evs ++ [.run ev]) accepted := by
  let tr := runTraceN ks ss_pre
  let o := Symbolic.Swarm.COMPOSED.CompTrace.aliceOut tr (randTerm 0 32)
    (DY.DiffieHellman.dhPk (randTerm 5 32)) spk pqpk opk
  let tr' := Symbolic.Swarm.CREF.aliceStartTrOfOut tr ks.alice ks.bob o
  have htr'_eq : runTraceN ks (ss_pre ++ [.aliceStart ks.alice ks.bob idS regB bh]) = tr' := by
    unfold runTraceN; rw [runSteps_append_kg, runSteps, runSteps]
    exact hnext
  have hle_tr : tr ≤ tr' := by
    rw [← htr'_eq]
    unfold runTraceN
    rw [runSteps_append_kg]
    exact runSteps_le_kg _ _
  have hids : finalInitIdsKg (evs ++ [.run ev]) =
      some (bundlePreKeyIdsKg (DY.Libsignal.Composed.Refinement.Cli.bundleBlob (publicBundleOf b))) := by
    rw [finalInitIdsKg_snoc_run, nextBundleIdsOfEventKg_of_exit0 _ hexit]
    unfold nextBundleIdsKg; rw [hcmd, hinp]
  obtain ⟨hpending, hrecInv_A⟩ :=
    initiateState_ok_aliceInitPendingKg hwf hcontracts hmatch hreach hA hid_b hinit
      hγ_ikA hγ_ikB hγ_spk hγ_pqpk hγ_opk hγ_ek hγ_e hγ_dhs
  have hreach' : tr'.Reachable reachability := by
    have hnext' : tr' = (Step.aliceStart ks.alice ks.bob idS regB bh).next tr := hnext.symm
    rw [hnext']
    exact Trace.Reachable.Step (Step.aliceStart ks.alice ks.bob idS regB bh).toInput
      (Symbolic.Proofs.Keygen.SlotEnv.stepIn_preCond_of
        DY.Libsignal.Composed.aliceStart.reachability (ks.alice, ks.bob, idS, regB, bh) tr trivial)
      hreach
  have hat_of_getLocal : ∀ {p : Participant} {idx : Nat} {st : TRState},
      ((DY.PersistentLocalState.getLocalState p idx : Traceful TRState).run tr').1 = some st →
      (tr'.at? idx : Option Symbolic.Proofs.Keygen.SlotEnv.TrStE) = some ⟨⟨p, st⟩⟩ := by
    intro p idx st hget
    rw [Symbolic.Swarm.COMPOSED.CompTrace.getLocalState_tr_fst] at hget
    cases hat : (tr'.at? idx : Option Symbolic.Proofs.Keygen.SlotEnv.TrStE) with
    | none => rw [hat] at hget; cases hget
    | some e =>
      rw [hat] at hget
      cases e with
      | mk ls =>
        cases ls with
        | mk q st' =>
          dsimp only at hget
          by_cases hqp : q = p
          · subst hqp; simp only [↓reduceIte, Option.some.injEq] at hget; subst hget; rfl
          · simp [hqp] at hget
  have h8 : (tr'.at? (tr.length + 8) : Option Symbolic.Proofs.Keygen.SlotEnv.TrStE) =
      some ⟨⟨ks.alice, Symbolic.Swarm.CREF.aliceStartState tr ks.bob o⟩⟩ :=
    hat_of_getLocal (Symbolic.Swarm.CREF.getLocalState_aliceStartTrOfOut tr ks.alice ks.bob o)
  have hnone_lt8 : ∀ k, tr.length ≤ k → k < tr.length + 8 →
      (tr'.at? k : Option Symbolic.Proofs.Keygen.SlotEnv.TrStE) = none := by
    intro k hk1 hk2
    have hlen_eq : ∀ {E : Type} [ExecTraceTypes.Has E] (t : ExecTrace) (x : E),
        (t.append x).length = t.length + 1 := fun _ _ => by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    have hpeel : ∀ {E : Type} [ExecTraceTypes.Has E] (t : ExecTrace) (x : E) {j : Nat},
        j < t.length → ((t.append x).at? j : Option Symbolic.Proofs.Keygen.SlotEnv.TrStE) =
          (t.at? j : Option Symbolic.Proofs.Keygen.SlotEnv.TrStE) :=
      fun t x _ hj => Symbolic.Swarm.CREF.TR.at?_append_of_lt t x hj
    unfold tr' Symbolic.Swarm.CREF.aliceStartTrOfOut; dsimp only
    rw [hpeel _ _ (by simp [hlen_eq]; omega)]
    rcases (show k = tr.length ∨ k = tr.length + 1 ∨ k = tr.length + 2 ∨ k = tr.length + 3 ∨
        k = tr.length + 4 ∨ k = tr.length + 5 ∨ k = tr.length + 6 ∨ k = tr.length + 7 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hpeel _ _ (by simp only [hlen_eq]; omega), hpeel _ _ (by simp only [hlen_eq]; omega),
          hpeel _ _ (by simp only [hlen_eq]; omega), hpeel _ _ (by simp only [hlen_eq]; omega),
          hpeel _ _ (by simp only [hlen_eq]; omega), hpeel _ _ (by simp only [hlen_eq]; omega),
          hpeel _ _ (by simp only [hlen_eq]; omega)]
      exact at?_append_eq_of_proj_kg _ _ rfl rfl
    · rw [hpeel _ _ (by simp only [hlen_eq]; omega), hpeel _ _ (by simp only [hlen_eq]; omega),
          hpeel _ _ (by simp only [hlen_eq]; omega), hpeel _ _ (by simp only [hlen_eq]; omega),
          hpeel _ _ (by simp only [hlen_eq]; omega), hpeel _ _ (by simp only [hlen_eq]; omega)]
      exact at?_append_eq_of_proj_kg _ _ (by simp [hlen_eq]) rfl
    · rw [hpeel _ _ (by simp only [hlen_eq]; omega), hpeel _ _ (by simp only [hlen_eq]; omega),
          hpeel _ _ (by simp only [hlen_eq]; omega), hpeel _ _ (by simp only [hlen_eq]; omega),
          hpeel _ _ (by simp only [hlen_eq]; omega)]
      exact at?_append_eq_of_proj_kg _ _ (by simp [hlen_eq]) rfl
    · rw [hpeel _ _ (by simp only [hlen_eq]; omega), hpeel _ _ (by simp only [hlen_eq]; omega),
          hpeel _ _ (by simp only [hlen_eq]; omega), hpeel _ _ (by simp only [hlen_eq]; omega)]
      exact at?_append_eq_of_proj_kg _ _ (by simp [hlen_eq]) rfl
    · rw [hpeel _ _ (by simp only [hlen_eq]; omega), hpeel _ _ (by simp only [hlen_eq]; omega),
          hpeel _ _ (by simp only [hlen_eq]; omega)]
      exact at?_append_eq_of_proj_kg _ _ (by simp [hlen_eq]) rfl
    · rw [hpeel _ _ (by simp only [hlen_eq]; omega), hpeel _ _ (by simp only [hlen_eq]; omega)]
      exact at?_append_eq_of_proj_kg _ _ (by simp [hlen_eq]) rfl
    · rw [hpeel _ _ (by simp only [hlen_eq]; omega)]
      exact at?_append_eq_of_proj_kg _ _ (by simp [hlen_eq]) rfl
    · exact at?_append_eq_of_proj_kg _ _ (by simp [hlen_eq]) rfl
  have hlen_tr' : tr'.length = tr.length + 9 :=
    Symbolic.Swarm.CREF.length_aliceStartTrOfOut tr ks.alice ks.bob o
  have hroles' : RoleSnapshotsKg ks tr' := by
    intro p st idx hat
    by_cases hlt : idx < tr.length
    · rw [at?_eq_of_lt_length_kg (E := Symbolic.Proofs.Keygen.SlotEnv.TrStE) hle_tr hlt] at hat
      exact hi.roles p st idx hat
    · have hlt' := Symbolic.Proofs.Keygen.SlotEnv.lt_length_of_at?_some hat
      by_cases h8_eq : idx = tr.length + 8
      · subst h8_eq
        rw [h8] at hat; injection hat with h1; injection h1 with h2
        rcases (by cases h2; exact ⟨rfl, rfl⟩ : p = ks.alice ∧
          st = Symbolic.Swarm.CREF.aliceStartState tr ks.bob o) with ⟨rfl, rfl⟩
        simp [Symbolic.Swarm.CREF.aliceStartState]
      · rw [hnone_lt8 idx (by omega) (by omega)] at hat; cases hat
  have hbobDone := bobDone_aliceStartTrOfOut tr ks.alice ks.bob o
  have hle0_tr : setupTraceN ks ≤ tr := runSteps_le_kg ss_pre (setupTraceN ks)
  have hrec_eq_tr' : ∀ st : TRState, st ∈ availableStatesKeygen ks tr' →
      st ∈ availableStatesKeygen ks tr ∨ st = Symbolic.Swarm.CREF.aliceStartState tr ks.bob o := by
    intro st hst
    unfold availableStatesKeygen DY.Libsignal.Composed.Refinement.Keygen.storedStatesN
      DY.ExecTrace.getLocalStateAt at hst ⊢
    obtain ⟨ls, hls, rfl⟩ := List.mem_map.mp hst
    obtain ⟨idx, hidx_r, hget⟩ := List.mem_filterMap.mp hls
    have hidx_bounds : (setupTraceN ks).length ≤ idx ∧ idx < tr'.length := by
      unfold newIndices at hidx_r
      rw [List.mem_range'_1] at hidx_r
      have hle' := DY.Trace.length_le _ _ (DY.Trace.le_trans _ _ _ hle0_tr hle_tr)
      exact ⟨hidx_r.1, by omega⟩
    by_cases hlt : idx < tr.length
    · left
      refine List.mem_map.mpr ⟨ls, List.mem_filterMap.mpr ⟨idx, ?_, ?_⟩, rfl⟩
      · unfold newIndices; rw [List.mem_range'_1]
        have hle0_len := DY.Trace.length_le _ _ hle0_tr
        exact ⟨hidx_bounds.1, by omega⟩
      · rw [at?_eq_of_lt_length_kg (E := Symbolic.Proofs.Keygen.SlotEnv.TrStE) hle_tr hlt] at hget
        exact hget
    · right
      by_cases h8_eq : idx = tr.length + 8
      · subst h8_eq
        rw [h8] at hget; simp at hget; rw [← hget]
      · rw [hnone_lt8 idx (by omega) (by omega)] at hget; cases hget
  refine
    { recInv := fun p rec_b hp => by
        rw [htr'_eq]
        by_cases hpa : p = ks.alice
        · subst hpa
          rw [hrec_A, Option.some.injEq] at hp; subst hp
          exact ⟨Or.inl rfl, hrecInv_A⟩
        · rw [hrec_other p hpa] at hp
          obtain ⟨hpab, hinv_p⟩ := hi.recInv p rec_b hp
          have hpb : p = ks.bob := hpab.resolve_left hpa
          subst hpb
          exact ⟨Or.inr rfl, trRecordStateInvKg_bob_of_aliceStart hwf.1 hinv_p⟩
      recCanon := fun p rec_b hp => by
        rw [htr'_eq, hids]
        by_cases hpa : p = ks.alice
        · subst hpa
          rw [hrec_A, Option.some.injEq] at hp; subst hp
          exact Or.inr (Or.inl ⟨rfl, hpending⟩)
        · rw [hrec_other p hpa] at hp
          rcases hi.recCanon p rec_b hp with h1 | ⟨hpa', _⟩ | h3
          · refine Or.inl ⟨h1.1, fun st stateIdx hget _ => ?_⟩
            have hat' : (tr'.at? stateIdx : Option Symbolic.Proofs.Keygen.SlotEnv.TrStE) = some ⟨⟨p, st⟩⟩ :=
              hat_of_getLocal hget
            have hinit_f : st.initiator = false := by
              have hr := hroles' p st stateIdx hat'
              simpa [hpa] using hr
            exact Symbolic.Proofs.Swarm.UA.PendingPreKey.pendingPreKey_eq_none_of_initiator_false
              (Symbolic.Proofs.Swarm.UA.PendingPreKey.handshakeSessionValid_reachable hreach')
              hat' hinit_f
          · exact absurd hpa' hpa
          · exact Or.inr (Or.inr h3)
      pkTrack := by
        rw [htr'_eq]
        exact
          { lr_baseKeys_iff := fun bk => by rw [hbobDone.1]; exact hi.pkTrack.lr_baseKeys_iff bk
            ot_kyber_fresh_of_unused := fun stB hB' kidx hk hmem => by
              rw [hbobDone.2]
              rw [hbobOff, hdir_bob] at hB'
              exact hi.pkTrack.ot_kyber_fresh_of_unused stB hB' kidx hk hmem
            bob_opk_unused_of_present := fun stB hB' oidx ho hmem => by
              rw [opkUsedB_aliceStartTrOfOut]
              rw [hbobOff, hdir_bob] at hB'
              exact hi.pkTrack.bob_opk_unused_of_present stB hB' oidx ho hmem
            alice_opk_unused := fun opk' => by
              rw [opkUsedB_aliceStartTrOfOut]; exact hi.pkTrack.alice_opk_unused opk' }
      bobBaseKey := fun rr hrr stateIdx st hget hcur => by
        rw [htr'_eq] at hget hcur ⊢
        rw [hrec_other ks.bob hwf.1.symm] at hrr
        have hat' : (tr'.at? stateIdx : Option Symbolic.Proofs.Keygen.SlotEnv.TrStE) = some ⟨⟨ks.bob, st⟩⟩ :=
          hat_of_getLocal hget
        have hlt_idx : stateIdx < tr.length := by
          by_contra hge
          have hlt' := Symbolic.Proofs.Keygen.SlotEnv.lt_length_of_at?_some hat'
          by_cases h8_eq : stateIdx = tr.length + 8
          · subst h8_eq
            rw [h8] at hat'; injection hat' with h1; injection h1 with h2
            injection h2 with hpa _; exact hwf.1 hpa
          · rw [hnone_lt8 stateIdx (by omega) (by omega)] at hat'; cases hat'
        have hat₀ : (tr.at? stateIdx : Option Symbolic.Proofs.Keygen.SlotEnv.TrStE) = some ⟨⟨ks.bob, st⟩⟩ := by
          rwa [← at?_eq_of_lt_length_kg (E := Symbolic.Proofs.Keygen.SlotEnv.TrStE) hle_tr hlt_idx]
        have hget₀ : ((DY.PersistentLocalState.getLocalState ks.bob stateIdx :
            Traceful TRState).run tr).1 = some st := by
          rw [Symbolic.Swarm.COMPOSED.CompTrace.getLocalState_tr_fst, hat₀]; simp
        have hcur₀ : isCurrentSnapshot tr stateIdx = true :=
          isCurrentSnapshot_of_le_kg hle_tr hlt_idx hcur
        obtain ⟨ek, hek, hbk⟩ := hi.bobBaseKey rr hrr stateIdx st hget₀ hcur₀
        exact ⟨ek, sessionBaseKeys_mono_of_le hle_tr hat₀ hek, hbk⟩
      nsBound := by
        rw [htr'_eq, hsent]
        have hns₀ : Symbolic.Swarm.CREF.CliPure.IniPure.b2NsInv t.sent.length tr := hi.nsBound
        exact Symbolic.Swarm.CREF.CliPure.IniPure.b2NsInv_aliceStartTrOfOut ks.alice ks.bob o hns₀
      chist := by
        rw [htr'_eq]
        obtain ⟨hlens, hlow, hbf, hhist⟩ := hi.chist
        have hspk_len_32 : (gamma interp (realOpaqueSem interp) g spk).length = 32 := by
          rw [hγ_spk, hspk_b]; exact hcontracts.1.x25519_public_key_length _
        have hspk_not_low : DY.X25519.isLowOrderKey
            ((gamma interp (realOpaqueSem interp) g spk).map BitVec.toNat) = false := by
          rw [hγ_spk, hspk_b]
          have hcl_len : (clamp (keygenSpkSec ks.coinsB)).length = 32 := by
            have h32 : (keygenSpkSec ks.coinsB).length = 32 := by
              unfold keygenSpkSec clamp DY.Libsignal.Refinement.slice
              have hc := hwf.2.2.2.2.2
              unfold DY.Libsignal.Composed.Refinement.Keygen.keygenCoinsLen at hc
              have hlen_sub : ((ks.coinsB.drop 36).take 32).length = 32 := by simp [hc]; omega
              simp [hlen_sub]
            unfold clamp; simp [h32]
          exact hcontracts.1.x25519_public_key_not_low_order _ hcl_len
        refine ⟨fun st hst c hc => ?_, fun st hst c hc => ?_, ?_, fun st hst => ?_⟩
        · rcases hrec_eq_tr' st hst with h0 | rfl
          · exact hlens st h0 c hc
          · dsimp only [Symbolic.Swarm.CREF.aliceStartState, o, Symbolic.Swarm.COMPOSED.CompTrace.aliceOut] at hc
            rw [List.mem_singleton.mp hc]; exact hspk_len_32
        · rcases hrec_eq_tr' st hst with h0 | rfl
          · exact hlow st h0 c hc
          · dsimp only [Symbolic.Swarm.CREF.aliceStartState, o, Symbolic.Swarm.COMPOSED.CompTrace.aliceOut] at hc
            rw [List.mem_singleton.mp hc]; exact hspk_not_low
        · intro s_info pk n seed rIdx src i_ev p₀ st₀ c₀ hev hsrc hrc c hc
          have hev_lt : i_ev < tr.length := by
            by_contra hge
            have hlt' : i_ev < tr'.length := by
              simp only [DY.Trace.EventLoggedAt_eq_1] at hev
              exact Symbolic.Proofs.Keygen.SlotEnv.lt_length_of_at?_some hev
            rcases Symbolic.Swarm.CREF.getEventAt_tr_aliceStartTrOfOut tr ks.alice ks.bob o
              with ⟨hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8⟩
            have hev_get : tr'.getEventAt TREvent i_ev = some (TREvent.SkippedKeyStored s_info pk n seed rIdx src) := by
              simp only [DY.Trace.EventLoggedAt_eq_1] at hev
              rw [DY.Trace.getEventAt_eq_1, hev]
            rcases (show i_ev = tr.length ∨ i_ev = tr.length + 1 ∨ i_ev = tr.length + 2 ∨
                i_ev = tr.length + 3 ∨ i_ev = tr.length + 4 ∨ i_ev = tr.length + 5 ∨
                i_ev = tr.length + 6 ∨ i_ev = tr.length + 7 ∨ i_ev = tr.length + 8 by omega)
              with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rw [hg0] at hev_get; cases hev_get
            · rw [hg1] at hev_get; cases hev_get
            · rw [hg2] at hev_get; cases hev_get
            · rw [hg3] at hev_get; cases hev_get
            · rw [hg4] at hev_get; cases hev_get
            · rw [hg5] at hev_get; cases hev_get
            · rw [hg6] at hev_get; cases hev_get
            · rw [hg7] at hev_get; cases hev_get
            · rw [hg8] at hev_get; cases hev_get
          have hev₀ : tr.EventLoggedAt (TREvent.SkippedKeyStored s_info pk n seed rIdx src) i_ev := by
            simp only [DY.Trace.EventLoggedAt_eq_1] at hev ⊢
            rwa [← at?_eq_of_lt_length_kg (E := DY.ProtocolEvent.ExecEntryT TREvent) hle_tr hev_lt]
          have hsrc_lt : src < tr.length :=
            skippedKeySrcLt_runTraceN ks ss_pre s_info pk n seed rIdx src i_ev hev₀
          have hsrc₀ : (tr.at? src : Option Symbolic.Proofs.Keygen.SlotEnv.TrStE) = some ⟨⟨p₀, st₀⟩⟩ := by
            rwa [← at?_eq_of_lt_length_kg (E := Symbolic.Proofs.Keygen.SlotEnv.TrStE) hle_tr hsrc_lt]
          exact hbf s_info pk n seed rIdx src i_ev p₀ st₀ c₀ hev₀ hsrc₀ hrc c hc
        · rcases hrec_eq_tr' st hst with h0 | rfl
          · exact hhist st h0
          · dsimp only [Symbolic.Swarm.CREF.aliceStartState, List.map_cons, List.map_nil]
            exact List.nodup_singleton _
      roles := by rw [htr'_eq]; exact hroles' }

/-! ## 5. `initGhostKg`, `GammaAgreeLt` Prefix Invariance, and Witness Extension -/

private def initGhostKg (g : Ghost) (ts : Nat) (tVec : List.Vector (BitVec 8) initiateTapeLen) :
    Ghost :=
  { g with
    σ := Symbolic.Swarm.CREF.TR.FreshSigma.updateFreshAt
      (Symbolic.Swarm.CREF.TR.FreshSigma.updateFreshAt
        (Symbolic.Swarm.CREF.TR.FreshSigma.updateFreshAt g.σ ts 32 (tVec.toList.take 32))
        (ts + 1) 32 (initiateKemCoins tVec).toList)
      (ts + 2) 32 ((tVec.toList.drop 160).take 32) }

private theorem gamma_initGhostKg_0 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ts : Nat) (tVec : List.Vector (BitVec 8) initiateTapeLen) :
    gamma interp S (initGhostKg g ts tVec) (randTerm ts 32) = tVec.toList.take 32 := by
  rw [gamma_randTerm_pos _ _ _ ts 32 (by decide)]
  simp [initGhostKg, Symbolic.Swarm.CREF.TR.FreshSigma.updateFreshAt]

private theorem gamma_initGhostKg_1 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ts : Nat) (tVec : List.Vector (BitVec 8) initiateTapeLen) :
    gamma interp S (initGhostKg g ts tVec) (randTerm (ts + 1) 32) = (initiateKemCoins tVec).toList := by
  rw [gamma_randTerm_pos _ _ _ (ts + 1) 32 (by decide)]
  simp [initGhostKg, Symbolic.Swarm.CREF.TR.FreshSigma.updateFreshAt]

private theorem gamma_initGhostKg_2 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ts : Nat) (tVec : List.Vector (BitVec 8) initiateTapeLen) :
    gamma interp S (initGhostKg g ts tVec) (randTerm (ts + 2) 32) =
      (tVec.toList.drop 160).take 32 := by
  rw [gamma_randTerm_pos _ _ _ (ts + 2) 32 (by decide)]
  simp [initGhostKg, Symbolic.Swarm.CREF.TR.FreshSigma.updateFreshAt]

private def GammaAgreeLt (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g g' : Ghost) (ts : Nat) : Prop :=
  ∀ t : DY.Bytes, Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts t →
    gamma' interp S g' t = gamma' interp S g t

private theorem gammaAgreeLt_gamma {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts) {t : DY.Bytes}
    (ht : Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts t) :
    gamma interp S g' t = gamma interp S g t :=
  congrArg _ (hga t ht)

private theorem gammaAgreeLt_initGhostKg (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ts : Nat)
    (tVec : List.Vector (BitVec 8) initiateTapeLen) :
    GammaAgreeLt interp S g (initGhostKg g ts tVec) ts := by
  intro b hb
  let g₁ : Ghost :=
    { g with σ := Symbolic.Swarm.CREF.TR.FreshSigma.updateFreshAt g.σ ts 32 (tVec.toList.take 32) }
  let g₂ : Ghost :=
    { g₁ with σ := Symbolic.Swarm.CREF.TR.FreshSigma.updateFreshAt g₁.σ (ts + 1) 32 (initiateKemCoins tVec).toList }
  have h1 : gamma' interp S g₁ b = gamma' interp S g b :=
    Symbolic.Swarm.CREF.TR.FreshSigma.gamma'_updateFreshAt_of_stampsLt interp S g ts 32 _ b hb
  have hst1 : Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g₁ (ts + 1) b := by
    intro sub sh v r hm hv
    have hlt := hb sub sh v r (h1 ▸ hm) hv
    omega
  have h2 : gamma' interp S g₂ b = gamma' interp S g₁ b :=
    Symbolic.Swarm.CREF.TR.FreshSigma.gamma'_updateFreshAt_of_stampsLt interp S g₁ (ts + 1) 32 _ b hst1
  have hst2 : Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g₂ (ts + 2) b := by
    intro sub sh v r hm hv
    have hlt := hb sub sh v r (h1 ▸ h2 ▸ hm) hv
    omega
  have h3 : gamma' interp S (initGhostKg g ts tVec) b = gamma' interp S g₂ b :=
    Symbolic.Swarm.CREF.TR.FreshSigma.gamma'_updateFreshAt_of_stampsLt interp S g₂ (ts + 2) 32 _ b hst2
  exact h3.trans (h2.trans h1)

private theorem gammaAgreeLt_initGhostKg_rev (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ts : Nat)
    (tVec : List.Vector (BitVec 8) initiateTapeLen) :
    GammaAgreeLt interp S (initGhostKg g ts tVec) g ts := by
  intro b hb
  let g' := initGhostKg g ts tVec
  let g₁ : Ghost :=
    { g' with σ := Symbolic.Swarm.CREF.TR.FreshSigma.updateFreshAt g'.σ (ts + 2) 32 (g.σ (ts + 2) 32) }
  let g₂ : Ghost :=
    { g₁ with σ := Symbolic.Swarm.CREF.TR.FreshSigma.updateFreshAt g₁.σ (ts + 1) 32 (g.σ (ts + 1) 32) }
  let g₃ : Ghost :=
    { g₂ with σ := Symbolic.Swarm.CREF.TR.FreshSigma.updateFreshAt g₂.σ ts 32 (g.σ ts 32) }
  have hg₃ : g₃ = g := by
    cases g with | mk σ addr =>
      dsimp only [g₃, g₂, g₁, g', initGhostKg]
      congr 1
      funext i k
      unfold Symbolic.Swarm.CREF.TR.FreshSigma.updateFreshAt
      by_cases h0 : i = ts ∧ k = 32
      · rcases h0 with ⟨rfl, rfl⟩; simp
      · by_cases h1 : i = ts + 1 ∧ k = 32
        · rcases h1 with ⟨rfl, rfl⟩; simp
        · by_cases h2 : i = ts + 2 ∧ k = 32
          · rcases h2 with ⟨rfl, rfl⟩; simp
          · simp [h0, h1, h2]
  have hst0 : Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g' (ts + 2) b :=
    Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_mono (by omega) hb
  have h1 : gamma' interp S g₁ b = gamma' interp S g' b :=
    Symbolic.Swarm.CREF.TR.FreshSigma.gamma'_updateFreshAt_of_stampsLt interp S g' (ts + 2) 32 _ b hst0
  have hst1 : Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g₁ (ts + 1) b := by
    intro sub sh v r hm hv
    have hlt := hb sub sh v r (h1 ▸ hm) hv
    omega
  have h2 : gamma' interp S g₂ b = gamma' interp S g₁ b :=
    Symbolic.Swarm.CREF.TR.FreshSigma.gamma'_updateFreshAt_of_stampsLt interp S g₁ (ts + 1) 32 _ b hst1
  have hst2 : Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g₂ ts b := by
    intro sub sh v r hm hv
    exact hb sub sh v r (h1 ▸ h2 ▸ hm) hv
  have h3 : gamma' interp S g₃ b = gamma' interp S g₂ b :=
    Symbolic.Swarm.CREF.TR.FreshSigma.gamma'_updateFreshAt_of_stampsLt interp S g₂ ts 32 _ b hst2
  exact (congrArg (fun x => gamma' interp S x b) hg₃.symm).trans (h3.trans (h2.trans h1))

/-! ### `VisStampsLt` for `MatchesEventsAtKeygen` -/

private theorem stepsWF_append_kg : ∀ (xs : List Step) {ys : List Step} {tr : ExecTrace},
    StepsWF (xs ++ ys) tr → StepsWF xs tr ∧ StepsWF ys (runSteps xs tr)
  | [], _, _, h => ⟨trivial, h⟩
  | _ :: xs, _, _, ⟨hpre, hloc, hrest⟩ =>
    let ⟨hxs, hys⟩ := stepsWF_append_kg xs hrest
    ⟨⟨hpre, hloc, hxs⟩, hys⟩

private theorem runSteps_reachable_kg : ∀ (ss : List Step) {tr : ExecTrace},
    tr.Reachable reachability → StepsWF ss tr → (runSteps ss tr).Reachable reachability
  | [], _, hReach, _ => hReach
  | s :: ss, _, hReach, ⟨hpre, _, hwf⟩ =>
    runSteps_reachable_kg ss (Trace.Reachable.Step s.toInput hpre hReach) hwf

private theorem opkNetOK_preserves_registerCorruptIdentity_kg (p : Participant) (skIdx : Nat) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves DY.Libsignal.Composed.Refinement.OpkNetOK
      (DY.Libsignal.PQXDH.registerCorruptIdentity p skIdx) := by
  unfold DY.Libsignal.PQXDH.registerCorruptIdentity
  refine Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
    (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.requireTracePredicate _) fun _ => ?_
  refine Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
    (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.receiveMessage skIdx) fun _ => ?_
  refine Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
    (DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_logEvent_pq _) fun _ => ?_
  exact DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_logEvent_pq _

private theorem opkNetOK_preserves_invertDH_kg (msgIdx : Nat) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves DY.Libsignal.Composed.Refinement.OpkNetOK
      (DY.Libsignal.PQXDH.invertDH msgIdx) := by
  unfold DY.Libsignal.PQXDH.invertDH
  refine Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
    (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.requireTracePredicate _) fun _ => ?_
  refine Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
    (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.receiveMessage msgIdx) fun _ => ?_
  split
  · exact DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_sendMessage _
  · exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.failure

private theorem opkNetOK_preserves_invertKEM_kg (msgIdx : Nat) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves DY.Libsignal.Composed.Refinement.OpkNetOK
      (DY.Libsignal.PQXDH.invertKEM msgIdx) := by
  unfold DY.Libsignal.PQXDH.invertKEM
  refine Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
    (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.requireTracePredicate _) fun _ => ?_
  refine Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
    (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.receiveMessage msgIdx) fun _ => ?_
  refine Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
    (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.monadLiftErr _) fun _ => ?_
  exact DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_sendMessage _

private theorem opkNetOK_of_reachable_kg {tr : ExecTrace} (hReach : tr.Reachable reachability) :
    DY.Libsignal.Composed.Refinement.OpkNetOK tr :=
  Symbolic.Swarm.COMPOSED.CompTrace.composed_reachable_induction
    DY.Libsignal.Composed.Refinement.opkNetOK_nil
    (fun msg _ _ hok =>
      DY.Libsignal.Composed.Refinement.opkNetOK_append_other hok (NetE msg) rfl)
    DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_registerIdentity
    opkNetOK_preserves_registerCorruptIdentity_kg
    DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_genSignedPrekey
    DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_genPQPrekey
    DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_genOneTimePrekey
    DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_aliceStart
    DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_bobStart
    DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_messageEncrypt
    DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_messageEncryptAbort
    DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_messageDecrypt
    DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_messageDecryptSkipped
    DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_exposeKey
    DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_exposeSpqr
    DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_exposeSkipped
    DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_compromiseIK
    DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_compromiseSPK
    DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_compromisePQSPK
    DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_compromiseOPK
    (DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_logEvent_pq _)
    (DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_logEvent_pq _)
    opkNetOK_preserves_invertDH_kg
    opkNetOK_preserves_invertKEM_kg
    hReach

private theorem aliceDone_ek_ct_known_kg {tr : ExecTrace} (hReach : tr.Reachable reachability)
    {a b : Participant} {ikA ikB spk pqpk : DY.Bytes} {opk : Option DY.Bytes} {ek ct : DY.Bytes}
    {keys : DY.Libsignal.PQXDH.HandshakeKeys} {d : Nat}
    (hEv : tr.getEventAt PQXDHEvent d = some (.AliceDone a b ikA ikB spk pqpk opk ek ct keys)) :
    ek.AttackerKnows tr ∧ ct.AttackerKnows tr := by
  have hLog : tr.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) d := by
    simp only [DY.Trace.getEventAt_eq_1] at hEv
    simp only [DY.Trace.EventLoggedAt_eq_1]
    rcases hat : (tr.at? d : Option PQEvEntryKg) with _ | ⟨⟨ev'⟩⟩
    · simp [hat] at hEv
    · simp [hat] at hEv; subst hEv; rfl
  obtain ⟨t, _, rfl, hSlot, _⟩ :=
    (Symbolic.Swarm.COMPOSED.CompInv.spqrInv_of_reachable tr hReach).aliceDone
      a b ikA ikB spk pqpk opk ek ct keys d hLog
  obtain ⟨_, _, _, a', b', ikA', ikB', spk', pqpk', opk', ek', ct', keys', hNetEk, hNetCt, hLog'⟩ :=
    hSlot
  rw [DY.Trace.EventLoggedAt_eq_1] at hLog hLog'
  have hEq : (some ⟨.AliceDone a' b' ikA' ikB' spk' pqpk' opk' ek' ct' keys'⟩ : Option PQEvEntryKg) =
      some ⟨.AliceDone a b ikA ikB spk pqpk opk ek ct keys⟩ := hLog'.symm.trans hLog
  injection hEq with hEntry
  injection hEntry with hEvEq
  injection hEvEq with _ _ _ _ _ _ _ hEk hCt _
  subst hEk; subst hCt
  exact ⟨Symbolic.Swarm.COMPOSED.CompTrace.NetMsgAt.attackerKnows hNetEk,
    Symbolic.Swarm.COMPOSED.CompTrace.NetMsgAt.attackerKnows hNetCt⟩

private theorem pendingPreKey_known_kg {tr : ExecTrace} (hReach : tr.Reachable reachability)
    {stateIdx : Nat} {ek ct : DY.Bytes}
    (h : DY.Libsignal.Composed.Refinement.pendingPreKey tr stateIdx = some (ek, ct)) :
    ek.AttackerKnows tr ∧ ct.AttackerKnows tr := by
  unfold DY.Libsignal.Composed.Refinement.pendingPreKey DY.ExecTrace.getLocalStateAt
    DY.Libsignal.Composed.Refinement.sessionHandshakeEvents at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · obtain ⟨pqev, hpq_mem, hi⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨i, _, hget⟩ := List.mem_filterMap.mp hpq_mem
      split at hi
      · cases hi
        split at hget
        · split at hget
          · exact aliceDone_ek_ct_known_kg hReach hget
          · cases hget
        · cases hget
      · cases hi
  · cases h

private theorem encSendEntry_known_kg {tr tr' : ExecTrace} (hReach : tr.Reachable reachability)
    (hle : tr ≤ tr') {stateIdx : Nat} {wrapped : Bool} {v : VisEntry}
    (hv : v ∈ DY.Libsignal.Composed.Refinement.encSendEntry tr tr' stateIdx wrapped) :
    DY.Libsignal.Composed.Refinement.VisKnown tr' v := by
  rcases hw : lastSent tr tr' with _ | w
  · simp [DY.Libsignal.Composed.Refinement.encSendEntry, hw] at hv
  · have hwKnown : w.AttackerKnows tr' := DY.Libsignal.Composed.Refinement.lastSent_known hw
    rcases hp : DY.Libsignal.Composed.Refinement.pendingPreKey tr stateIdx with _ | ⟨ek, ct⟩ <;>
      cases wrapped <;>
      simp only [DY.Libsignal.Composed.Refinement.encSendEntry, hw, hp] at hv
    · rcases List.mem_singleton.mp hv with rfl
      intro _ t ht; rcases List.mem_singleton.mp ht with rfl; exact hwKnown
    · cases hv
    · cases hv
    · rcases List.mem_singleton.mp hv with rfl
      obtain ⟨hEk, hCt⟩ := pendingPreKey_known_kg hReach hp
      intro _ t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact DY.Bytes.AttackerKnows_le _ _ _ hle hEk
      · exact DY.Bytes.AttackerKnows_le _ _ _ hle hCt
      · exact hwKnown

private theorem stepView_known_kg {s : Step} {tr : ExecTrace} {wrapped : Bool}
    (hReach : tr.Reachable reachability) {v : VisEntry} (hv : v ∈ stepView s tr wrapped) :
    DY.Libsignal.Composed.Refinement.VisKnown (s.next tr) v := by
  have hle : tr ≤ s.next tr := step_le_next_kg s tr
  have hopk := opkNetOK_of_reachable_kg hReach
  unfold stepView at hv
  rcases List.mem_append.mp hv with hown | hexp
  · have hown' : v ∈ (match s with
        | .aliceStart _ _ _ _ h => aliceVis tr (s.next tr) h
        | .bobStart b _ kh _ mh _ _ =>
          DY.Libsignal.Composed.Refinement.bobVis tr (s.next tr) mh
            (DY.Libsignal.Composed.Refinement.bobOpkPk b kh tr)
        | .messageEncrypt _ stateIdx .. =>
          DY.Libsignal.Composed.Refinement.encDraws (newRandoms tr (s.next tr)) ++
            DY.Libsignal.Composed.Refinement.encSendEntry tr (s.next tr) stateIdx wrapped
        | .messageEncryptAbort .. =>
          DY.Libsignal.Composed.Refinement.encDraws (newRandoms tr (s.next tr))
        | .messageDecrypt _ stateIdx msgIdx .. =>
          DY.Libsignal.Composed.Refinement.decVis tr (s.next tr) stateIdx msgIdx wrapped
        | .messageDecryptSkipped _ stateIdx msgIdx .. =>
          DY.Libsignal.Composed.Refinement.decVis tr (s.next tr) stateIdx msgIdx wrapped
        | _ => []) := by
      split at hown
      · exact hown
      · exact List.mem_of_mem_filter hown
    cases s with
    | aliceStart _ _ _ _ h => exact DY.Libsignal.Composed.Refinement.aliceVis_known hle hown'
    | bobStart b _ kh _ mh _ _ =>
      exact DY.Libsignal.Composed.Refinement.bobVis_known hle
        (fun t ht => DY.Bytes.AttackerKnows_le _ _ _ hle
          (DY.Libsignal.Composed.Refinement.bobOpkPk_known hopk ht)) hown'
    | messageEncrypt _ stateIdx _ _ =>
      rcases List.mem_append.mp hown' with hdr | hsend
      · exact DY.Libsignal.Composed.Refinement.visKnown_of_kind
          ((DY.Libsignal.Composed.Refinement.encDraws_kind _ hdr).elim Or.inl (Or.inr ∘ Or.inl))
      · exact encSendEntry_known_kg hReach hle hsend
    | messageEncryptAbort _ _ =>
      exact DY.Libsignal.Composed.Refinement.visKnown_of_kind
        ((DY.Libsignal.Composed.Refinement.encDraws_kind _ hown').elim Or.inl (Or.inr ∘ Or.inl))
    | messageDecrypt _ _ _ _ _ => exact DY.Libsignal.Composed.Refinement.decVis_known hle hown'
    | messageDecryptSkipped _ _ _ _ _ _ =>
      exact DY.Libsignal.Composed.Refinement.decVis_known hle hown'
    | network _ | registerIdentity _ | registerCorruptIdentity _ _ | genSignedPrekey _ _
    | genPQPrekey _ _ | genOneTimePrekey _ | exposeKey _ _ _ | exposeSpqr _ _ | exposeSkipped _
    | compromiseIK _ _ | compromiseSPK _ _ | compromisePQSPK _ _ | compromiseOPK _ _
    | breakDH | breakKEM | invertDH _ | invertKEM _ => cases hown'
  · exact DY.Libsignal.Composed.Refinement.exposures_known hexp

private theorem visStampsLt_of_stepView_kg {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat}
    {s : Step} {tr T : ExecTrace} {wrapped : Bool}
    (hReach : tr.Reachable reachability) (hle : s.next tr ≤ T)
    (hlen : T.length ≤ ts)
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts T)
    {v : VisEntry} (hv : v ∈ stepView s tr wrapped) :
    Symbolic.Swarm.CREF.TR.FreshSigma.VisStampsLt interp S g ts v := by
  have hlen' : (s.next tr).length ≤ ts := Nat.le_trans (DY.Trace.length_le _ _ hle) hlen
  have hvk : DY.Libsignal.Composed.Refinement.VisKnown T v := (stepView_known_kg hReach hv).mono hle
  have hobsT : (v.kind = .send ∨ v.kind = .recv ∨ v.kind = .leak) →
      ∀ t ∈ v.terms, Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts t :=
    fun hk t ht => Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_knows htr (hvk hk t ht)
  have hobs : (v.kind = .send ∨ v.kind = .recv ∨ v.kind = .leak) →
      Symbolic.Swarm.CREF.TR.FreshSigma.layoutKeys v.layout = [] →
      Symbolic.Swarm.CREF.TR.FreshSigma.VisStampsLt interp S g ts v :=
    fun hk hl => Symbolic.Swarm.CREF.TR.FreshSigma.visStampsLt_of_terms hl (hobsT hk)
  unfold stepView at hv
  rcases List.mem_append.mp hv with hown | hexp
  · have hown' : v ∈ (match s with
        | .aliceStart _ _ _ _ h => aliceVis tr (s.next tr) h
        | .bobStart b _ kh _ mh _ _ =>
          DY.Libsignal.Composed.Refinement.bobVis tr (s.next tr) mh
            (DY.Libsignal.Composed.Refinement.bobOpkPk b kh tr)
        | .messageEncrypt _ stateIdx .. =>
          DY.Libsignal.Composed.Refinement.encDraws (newRandoms tr (s.next tr)) ++
            DY.Libsignal.Composed.Refinement.encSendEntry tr (s.next tr) stateIdx wrapped
        | .messageEncryptAbort .. =>
          DY.Libsignal.Composed.Refinement.encDraws (newRandoms tr (s.next tr))
        | .messageDecrypt _ stateIdx msgIdx .. =>
          DY.Libsignal.Composed.Refinement.decVis tr (s.next tr) stateIdx msgIdx wrapped
        | .messageDecryptSkipped _ stateIdx msgIdx .. =>
          DY.Libsignal.Composed.Refinement.decVis tr (s.next tr) stateIdx msgIdx wrapped
        | _ => []) := by
      split at hown
      · exact hown
      · exact List.mem_of_mem_filter hown
    cases s with
    | aliceStart _ _ _ _ h =>
      unfold aliceVis at hown'
      rcases List.mem_cons.mp hown' with rfl | hown'
      · exact hobs (.inr (.inl rfl)) rfl
      · refine Symbolic.Swarm.CREF.TR.FreshSigma.visStampsLt_of_mem_aliceDraws _ _
          (fun t ht => ?_) hown'
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
        exact Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_of_mem_newRandoms hlen' hp
    | bobStart b _ kh _ mh _ _ =>
      unfold DY.Libsignal.Composed.Refinement.bobVis at hown'
      rcases List.mem_cons.mp hown' with rfl | hown'
      · exact hobs (.inr (.inl rfl)) rfl
      · rcases List.mem_append.mp hown' with hown' | hown'
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hown'
          refine Symbolic.Swarm.CREF.TR.FreshSigma.visStampsLt_of_terms rfl fun x hx => ?_
          rw [List.mem_singleton.mp hx]
          exact Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_of_mem_newRandoms hlen' hr
        · rcases hp : DY.Libsignal.Composed.Refinement.receivedPlaintext tr _ with _ | pt
          · rw [hp] at hown'; cases hown'
          · rw [hp] at hown'
            rcases List.mem_singleton.mp hown' with rfl
            refine Symbolic.Swarm.CREF.TR.FreshSigma.visStampsLt_of_terms rfl fun x hx => ?_
            rw [List.mem_singleton.mp hx]
            exact Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_of_receivedPlaintext hle htr hp
    | messageEncrypt me stateIdx cl pq =>
      rcases List.mem_append.mp hown' with hdr | hsend
      · exact Symbolic.Swarm.CREF.TR.FreshSigma.visStampsLt_of_mem_encDraws _
          (fun _ hp => Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_of_mem_newRandoms hlen' hp) hdr
      · unfold DY.Libsignal.Composed.Refinement.encSendEntry at hsend
        cases hw : lastSent tr ((Step.messageEncrypt me stateIdx cl pq).next tr) with
        | none => rw [hw] at hsend; cases hsend
        | some w =>
          rw [hw] at hsend
          cases hp : DY.Libsignal.Composed.Refinement.pendingPreKey tr stateIdx <;> cases wrapped <;>
            simp only [hp] at hsend
          · rcases List.mem_singleton.mp hsend with rfl; exact hobs (.inl rfl) rfl
          · cases hsend
          · cases hsend
          · rcases List.mem_singleton.mp hsend with rfl; exact hobs (.inl rfl) rfl
    | messageEncryptAbort _ _ =>
      exact Symbolic.Swarm.CREF.TR.FreshSigma.visStampsLt_of_mem_encDraws _
        (fun _ hp => Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_of_mem_newRandoms hlen' hp) hown'
    | messageDecrypt _ stateIdx msgIdx _ _ =>
      unfold DY.Libsignal.Composed.Refinement.decVis at hown'
      rcases List.mem_append.mp hown' with hown' | hown'
      · rcases List.mem_append.mp hown' with hown' | hown'
        · rcases hm : tr.getMessageSentAt msgIdx with _ | b
          · rw [hm] at hown'; cases hown'
          · rw [hm] at hown'; rcases List.mem_singleton.mp hown' with rfl
            refine ⟨hobsT (.inr (.inl rfl)), ?_⟩
            cases wrapped
            · intro _ ht; cases ht
            · exact fun ek hek => Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_of_mem_sessionBaseKeys
                (DY.Trace.le_trans _ _ _ (step_le_next_kg _ tr) hle) htr hek
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hown'
          refine Symbolic.Swarm.CREF.TR.FreshSigma.visStampsLt_of_terms rfl fun x hx => ?_
          rw [List.mem_singleton.mp hx]
          exact Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_of_mem_newRandoms hlen' hr
      · rcases hp : DY.Libsignal.Composed.Refinement.receivedPlaintext tr _ with _ | pt
        · rw [hp] at hown'; cases hown'
        · rw [hp] at hown'; rcases List.mem_singleton.mp hown' with rfl
          refine Symbolic.Swarm.CREF.TR.FreshSigma.visStampsLt_of_terms rfl fun x hx => ?_
          rw [List.mem_singleton.mp hx]
          exact Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_of_receivedPlaintext hle htr hp
    | messageDecryptSkipped _ stateIdx msgIdx _ _ _ =>
      unfold DY.Libsignal.Composed.Refinement.decVis at hown'
      rcases List.mem_append.mp hown' with hown' | hown'
      · rcases List.mem_append.mp hown' with hown' | hown'
        · rcases hm : tr.getMessageSentAt msgIdx with _ | b
          · rw [hm] at hown'; cases hown'
          · rw [hm] at hown'; rcases List.mem_singleton.mp hown' with rfl
            refine ⟨hobsT (.inr (.inl rfl)), ?_⟩
            cases wrapped
            · intro _ ht; cases ht
            · exact fun ek hek => Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_of_mem_sessionBaseKeys
                (DY.Trace.le_trans _ _ _ (step_le_next_kg _ tr) hle) htr hek
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hown'
          refine Symbolic.Swarm.CREF.TR.FreshSigma.visStampsLt_of_terms rfl fun x hx => ?_
          rw [List.mem_singleton.mp hx]
          exact Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_of_mem_newRandoms hlen' hr
      · rcases hp : DY.Libsignal.Composed.Refinement.receivedPlaintext tr _ with _ | pt
        · rw [hp] at hown'; cases hown'
        · rw [hp] at hown'; rcases List.mem_singleton.mp hown' with rfl
          refine Symbolic.Swarm.CREF.TR.FreshSigma.visStampsLt_of_terms rfl fun x hx => ?_
          rw [List.mem_singleton.mp hx]
          exact Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_of_receivedPlaintext hle htr hp
    | network _ | registerIdentity _ | registerCorruptIdentity _ _ | genSignedPrekey _ _
    | genPQPrekey _ _ | genOneTimePrekey _ | exposeKey _ _ _ | exposeSpqr _ _ | exposeSkipped _
    | compromiseIK _ _ | compromiseSPK _ _ | compromisePQSPK _ _ | compromiseOPK _ _
    | breakDH | breakKEM | invertDH _ | invertKEM _ => cases hown'
  · unfold exposures at hexp
    rcases List.mem_append.mp hexp with hexp | hexp
    · obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hexp
      unfold DY.Libsignal.Composed.Refinement.pqExposureAt at hj
      split at hj <;> (try cases hj) <;> exact hobs (.inr (.inr rfl)) rfl
    · obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hexp
      unfold DY.Libsignal.Composed.Refinement.trExposureAt at hj
      split at hj <;> (try cases hj) <;> exact hobs (.inr (.inr rfl)) rfl

private theorem visStampsLt_of_invertEntryKg {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat}
    {s : Step} {tr T : ExecTrace} {layout : VisByteLayout}
    (hle : s.next tr ≤ T)
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts T)
    (hl : Symbolic.Swarm.CREF.TR.FreshSigma.layoutKeys layout = [])
    {v : VisEntry} (hv : v ∈ DY.Libsignal.Composed.Refinement.Keygen.invertEntryKg s tr layout) :
    Symbolic.Swarm.CREF.TR.FreshSigma.VisStampsLt interp S g ts v := by
  unfold DY.Libsignal.Composed.Refinement.Keygen.invertEntryKg at hv
  cases hls : lastSent tr (s.next tr) with
  | none => rw [hls] at hv; cases hv
  | some w =>
    rw [hls] at hv
    simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hv
    subst hv
    refine Symbolic.Swarm.CREF.TR.FreshSigma.visStampsLt_of_terms hl fun t ht => ?_
    rw [List.mem_singleton.mp ht]
    exact Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_knows htr
      (DY.Bytes.AttackerKnows_le _ _ _ hle (DY.Libsignal.Composed.Refinement.lastSent_known hls))

private theorem visStampsLt_of_matchesEventsAtKeygen {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts : Nat} {T : ExecTrace}
    (hlen : T.length ≤ ts)
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts T)
    {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes} {tr : ExecTrace} {ss : List Step}
    {evs : List CliEventKg} {vis : List VisEntry}
    (hReach : tr.Reachable reachability)
    (hwf : StepsWF ss tr)
    (hle_T : runSteps ss tr ≤ T)
    (hm : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis) :
    ∀ v ∈ vis, Symbolic.Swarm.CREF.TR.FreshSigma.VisStampsLt interp S g ts v := by
  induction hm with
  | nil _ =>
    intro _ hv; exact nomatch hv
  | @run1 _ _ tr pre s ss' ev evs' v vs _ hrm _ ih =>
    intro u hu
    obtain ⟨hwf_pre, hpre_s, _, hwf_ss'⟩ := stepsWF_append_kg pre hwf
    have hReach_pre : (runSteps pre tr).Reachable reachability :=
      runSteps_reachable_kg pre hReach hwf_pre
    have hReach_next : (s.next (runSteps pre tr)).Reachable reachability :=
      Trace.Reachable.Step s.toInput hpre_s hReach_pre
    have hle_rest : runSteps ss' (s.next (runSteps pre tr)) ≤ T := by
      simpa only [runSteps_append_kg, runSteps] using hle_T
    rcases List.mem_append.mp hu with hu_v | hu_vs
    · have hle_s : s.next (runSteps pre tr) ≤ T :=
        Trace.le_trans _ _ _ (runSteps_le_kg ss' _) hle_rest
      rw [hrm.2.2.2.2.2.2.1] at hu_v
      exact visStampsLt_of_stepView_kg hReach_pre hle_s hlen htr hu_v
    · exact ih hReach_next hwf_ss' hle_rest u hu_vs
  | @run0 _ _ tr pre ss' _ _ _ _ _ _ ih =>
    intro u hu
    obtain ⟨hwf_pre, hwf_ss'⟩ := stepsWF_append_kg pre hwf
    have hReach_pre := runSteps_reachable_kg pre hReach hwf_pre
    have hle_rest : runSteps ss' (runSteps pre tr) ≤ T := by
      simpa only [runSteps_append_kg] using hle_T
    exact ih hReach_pre hwf_ss' hle_rest u hu
  | @env _ _ tr pre s ss' ev _ v vs _ hem _ ih =>
    intro u hu
    obtain ⟨hwf_pre, hpre_s, _, hwf_ss'⟩ := stepsWF_append_kg pre hwf
    have hReach_pre := runSteps_reachable_kg pre hReach hwf_pre
    have hReach_next : (s.next (runSteps pre tr)).Reachable reachability :=
      Trace.Reachable.Step s.toInput hpre_s hReach_pre
    have hle_rest : runSteps ss' (s.next (runSteps pre tr)) ≤ T := by
      simpa only [runSteps_append_kg, runSteps] using hle_T
    rcases List.mem_append.mp hu with hu_v | hu_vs
    · have hle_s : s.next (runSteps pre tr) ≤ T :=
        Trace.le_trans _ _ _ (runSteps_le_kg ss' _) hle_rest
      cases ev with
      | leak _ _ =>
        obtain ⟨_, _, _, hv_eq, _⟩ := hem
        rw [hv_eq] at hu_v
        exact visStampsLt_of_stepView_kg hReach_pre hle_s hlen htr hu_v
      | breakDH | breakKEM =>
        obtain ⟨_, hv_eq⟩ := hem
        rw [hv_eq] at hu_v; cases hu_v
      | invertDH _ _ =>
        obtain ⟨_, _, _, _, hv_eq, _⟩ := hem
        rw [hv_eq] at hu_v
        exact visStampsLt_of_invertEntryKg hle_s htr rfl hu_v
      | invertKEM _ _ =>
        obtain ⟨_, _, _, _, hv_eq, _⟩ := hem
        rw [hv_eq] at hu_v
        exact visStampsLt_of_invertEntryKg hle_s htr rfl hu_v
      | registerCorrupt _ _ => exact False.elim hem
    · exact ih hReach_next hwf_ss' hle_rest u hu_vs
  | clear _ ih =>
    exact ih hReach hwf hle_T

private theorem lt_of_stampsLt_randTerm {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts t n : Nat} (hn : n ≠ 0)
    (h : Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts (randTerm t n)) :
    t < ts := by
  unfold Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt gamma' randTerm at h
  rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeRandom g)
    (concretizeAll interp S g)] at h
  dsimp only [DY.Libsignal.Composed.Refinement.concretizeRandom,
    DY.Libsignal.Composed.Refinement.node, Symbolic.Swarm.CREF.TR.FreshSigma.MemoStampsLt] at h
  simp only [hn, ↓reduceIte] at h
  exact h _ _ _ ⟨t, n⟩ (List.mem_singleton.mpr rfl)
    (DY.BytesView.view_pack ({ timestamp := t, size := n } : DY.Random.Random DY.Bytes))

/-! ### `MatchesEventsAtKeygen` and `ReadCollisionKeygen` Ghost Congruence under `GammaAgreeLt` -/

private theorem preKeyBundleLayoutMatchesKg_congr {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {b : HwBytes} {terms : List DY.Bytes}
    (hv : ∀ t ∈ terms, Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts t) :
    PreKeyBundleLayoutMatchesKg interp S g' b terms ↔
      PreKeyBundleLayoutMatchesKg interp S g b terms := by
  match terms with
  | [spk, spkSig, pqpk, pqpkSig] =>
    simp only [PreKeyBundleLayoutMatchesKg, BundleSignedKeysMatchKg,
      gammaAgreeLt_gamma hga (hv spk (by simp)),
      gammaAgreeLt_gamma hga (hv spkSig (by simp)),
      gammaAgreeLt_gamma hga (hv pqpk (by simp)),
      gammaAgreeLt_gamma hga (hv pqpkSig (by simp))]
  | [spk, spkSig, pqpk, pqpkSig, opk] =>
    simp only [PreKeyBundleLayoutMatchesKg, BundleSignedKeysMatchKg,
      gammaAgreeLt_gamma hga (hv spk (by simp)),
      gammaAgreeLt_gamma hga (hv spkSig (by simp)),
      gammaAgreeLt_gamma hga (hv pqpk (by simp)),
      gammaAgreeLt_gamma hga (hv pqpkSig (by simp)),
      gammaAgreeLt_gamma hga (hv opk (by simp))]
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => rfl

private theorem sendMatchesKeygen_congr {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {initIds : Option BundlePreKeyIdsKg} {b : HwBytes} {terms : List DY.Bytes}
    (hv : ∀ t ∈ terms, Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts t) :
    DY.Libsignal.Composed.Refinement.Keygen.SendMatchesKeygen interp ks S g' initIds b terms ↔
      DY.Libsignal.Composed.Refinement.Keygen.SendMatchesKeygen interp ks S g initIds b terms := by
  match terms with
  | [ek, ct, msg] =>
    simp only [DY.Libsignal.Composed.Refinement.Keygen.SendMatchesKeygen,
      gammaAgreeLt_gamma hga (hv ek (by simp)),
      gammaAgreeLt_gamma hga (hv ct (by simp)),
      gammaAgreeLt_gamma hga (hv msg (by simp))]
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => rfl

private theorem preKeyRecvMatchesKeygen_congr {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {b : HwBytes} {terms : List DY.Bytes}
    (hv : ∀ t ∈ terms, Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts t) :
    DY.Libsignal.Composed.Refinement.Keygen.PreKeyRecvMatchesKeygen interp ks S g' b terms ↔
      DY.Libsignal.Composed.Refinement.Keygen.PreKeyRecvMatchesKeygen interp ks S g b terms := by
  match terms with
  | [ek, ct, msg] =>
    simp only [DY.Libsignal.Composed.Refinement.Keygen.PreKeyRecvMatchesKeygen,
      gammaAgreeLt_gamma hga (hv ek (by simp)),
      gammaAgreeLt_gamma hga (hv ct (by simp)),
      gammaAgreeLt_gamma hga (hv msg (by simp))]
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => rfl

private theorem preKeyRecvOpkMatchesKeygen_congr {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {b : HwBytes} {terms : List DY.Bytes}
    (hv : ∀ t ∈ terms, Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts t) :
    DY.Libsignal.Composed.Refinement.Keygen.PreKeyRecvOpkMatchesKeygen interp ks S g' b terms ↔
      DY.Libsignal.Composed.Refinement.Keygen.PreKeyRecvOpkMatchesKeygen interp ks S g b terms := by
  match terms with
  | [ek, ct, msg] =>
    exact and_congr_left fun _ => preKeyRecvMatchesKeygen_congr hga hv
  | [ek, ct, msg, opk] =>
    refine and_congr
      (preKeyRecvMatchesKeygen_congr hga fun t ht =>
        hv t (by simp at ht; rcases ht with rfl | rfl | rfl <;> simp)) ?_
    simp only [gammaAgreeLt_gamma hga (hv opk (by simp))]
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ :: _ => rfl

private theorem bytesMatchEntryKeygen_congr_of_visStampsLt {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {k : DY.Libsignal.Composed.Refinement.VisEventKind} {b : HwBytes} {v : VisEntry}
    {initIds : Option BundlePreKeyIdsKg}
    (hv : Symbolic.Swarm.CREF.TR.FreshSigma.VisStampsLt interp S g ts v) :
    BytesMatchEntryKeygen interp kemKeyGen ks S g' k b v initIds ↔
      BytesMatchEntryKeygen interp kemKeyGen ks S g k b v initIds := by
  have hmap : v.terms.map (gamma interp S g') = v.terms.map (gamma interp S g) :=
    List.map_congr_left fun t ht => gammaAgreeLt_gamma hga (hv.1 t ht)
  have hkeys := hv.2
  have hv1 := hv.1
  unfold BytesMatchEntryKeygen
  apply and_congr_right; intro _; dsimp only
  cases hl : v.layout with
  | single => rw [hmap]
  | whisper =>
    refine exists_congr fun t => and_congr_right fun ht => ?_
    rw [gammaAgreeLt_gamma hga (hv1 t (by simp [ht]))]
  | bundle => exact preKeyBundleLayoutMatchesKg_congr hga hv1
  | preKeySend => exact sendMatchesKeygen_congr hga hv1
  | preKeyRecv => exact preKeyRecvOpkMatchesKeygen_congr hga hv1
  | preKeyInner eks =>
    rw [hl] at hkeys
    refine exists_congr fun t => exists_congr fun p => and_congr_right fun ht =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [gammaAgreeLt_gamma hga (hv1 t (by simp [ht]))]
    refine and_congr_left fun _ => exists_congr fun ek => and_congr_right fun hek => ?_
    rw [gammaAgreeLt_gamma hga (hkeys ek hek)]
  | fresh _ => rfl
  | kyberCoin j =>
    apply and_congr_right; intro _
    refine exists_congr fun t => and_congr_right fun ht => ?_
    rw [gammaAgreeLt_gamma hga (hv1 t (by simp [ht]))]
  | unconstrained => rfl
  | leakPq pq =>
    cases pq with
    | true =>
      refine exists_congr fun t => and_congr_right fun ht => ?_
      rw [gammaAgreeLt_gamma hga (hv1 t (by simp [ht]))]
    | false =>
      refine exists_congr fun t => and_congr_right fun ht => ?_
      rw [gammaAgreeLt_gamma hga (hv1 t (by simp [ht]))]
  | leakRecord =>
    refine exists_congr fun t => and_congr_right fun ht => ?_
    rw [gammaAgreeLt_gamma hga (hv1 t (by simp [ht]))]

private theorem recvRepresentationsOnKg_congr_of_traceEntriesLt {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {tr : ExecTrace} (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts tr)
    {b : HwBytes} {t : DY.Bytes} :
    t ∈ recvRepresentationsOnKg interp S g' tr b ↔
      t ∈ recvRepresentationsOnKg interp S g tr b := by
  constructor <;> intro ht
  · have ht_lt := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_knows htr ht.1
    refine ⟨ht.1, by rw [← gammaAgreeLt_gamma hga ht_lt]; exact ht.2.1, ht.2.2.1, fun msg hparse => ?_⟩
    obtain ⟨hw_lt, hm_lt, hrk_lt, hct_lt, hpq_lt⟩ :=
      Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_parseTrSignalMsg ht_lt hparse
    have hmsg := ht.2.2.2 msg hparse
    refine ⟨by rw [← gammaAgreeLt_gamma hga hw_lt]; exact hmsg.1,
      by rw [← gammaAgreeLt_gamma hga hm_lt]; exact hmsg.2.1, hmsg.2.2.1, fun sm hsm => ?_⟩
    have hsm' := hmsg.2.2.2 sm hsm
    exact ⟨by rw [← gammaAgreeLt_gamma hga hct_lt]; exact hsm'.1,
      by rw [← gammaAgreeLt_gamma hga hrk_lt]; exact hsm'.2.1,
      by rw [← gammaAgreeLt_gamma hga hpq_lt]; exact hsm'.2.2.1, hsm'.2.2.2⟩
  · have ht_lt := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_knows htr ht.1
    refine ⟨ht.1, by rw [gammaAgreeLt_gamma hga ht_lt]; exact ht.2.1, ht.2.2.1, fun msg hparse => ?_⟩
    obtain ⟨hw_lt, hm_lt, hrk_lt, hct_lt, hpq_lt⟩ :=
      Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_parseTrSignalMsg ht_lt hparse
    have hmsg := ht.2.2.2 msg hparse
    refine ⟨by rw [gammaAgreeLt_gamma hga hw_lt]; exact hmsg.1,
      by rw [gammaAgreeLt_gamma hga hm_lt]; exact hmsg.2.1, hmsg.2.2.1, fun sm hsm => ?_⟩
    have hsm' := hmsg.2.2.2 sm hsm
    exact ⟨by rw [gammaAgreeLt_gamma hga hct_lt]; exact hsm'.1,
      by rw [gammaAgreeLt_gamma hga hrk_lt]; exact hsm'.2.1,
      by rw [gammaAgreeLt_gamma hga hpq_lt]; exact hsm'.2.2.1, hsm'.2.2.2⟩

private theorem preKeyRepresentationsOnKeygen_congr_of_traceEntriesLt {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat}
    (hga : GammaAgreeLt interp S g g' ts) {tr : ExecTrace}
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts tr)
    {b : HwBytes} {x : DY.Libsignal.Composed.Refinement.Keygen.PreKeyRepKg} :
    x ∈ preKeyRepresentationsOnKeygen interp ks S g' tr b ↔
      x ∈ preKeyRepresentationsOnKeygen interp ks S g tr b := by
  constructor <;> intro hx
  · have hek_lt := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_knows htr hx.1
    have hct_lt := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_knows htr hx.2.1
    have hmsg_lt := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_knows htr hx.2.2.1
    have hv_list : ∀ u ∈ [x.ek, x.ct, x.msg],
        Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts u := by
      intro u hu; simp at hu; rcases hu with rfl | rfl | rfl <;> assumption
    refine ⟨hx.1, hx.2.1, hx.2.2.1, (preKeyRecvMatchesKeygen_congr hga hv_list).mp hx.2.2.2.1, ?_⟩
    obtain ⟨p, hpw, msg, hparse, hw, hmac, hspqr, hct, hrk, hpq, hcnt, hver⟩ := hx.2.2.2.2
    obtain ⟨hw_lt, hm_lt, hrk_lt, hct_lt', hpq_lt⟩ :=
      Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_parseTrSignalMsg hmsg_lt hparse
    exact ⟨p, hpw, msg, hparse,
      by rwa [← gammaAgreeLt_gamma hga hw_lt],
      by rwa [← gammaAgreeLt_gamma hga hm_lt], hspqr,
      by rwa [← gammaAgreeLt_gamma hga hct_lt'],
      by rwa [← gammaAgreeLt_gamma hga hrk_lt],
      by rwa [← gammaAgreeLt_gamma hga hpq_lt], hcnt, hver⟩
  · have hek_lt := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_knows htr hx.1
    have hct_lt := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_knows htr hx.2.1
    have hmsg_lt := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_knows htr hx.2.2.1
    have hv_list : ∀ u ∈ [x.ek, x.ct, x.msg],
        Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts u := by
      intro u hu; simp at hu; rcases hu with rfl | rfl | rfl <;> assumption
    refine ⟨hx.1, hx.2.1, hx.2.2.1, (preKeyRecvMatchesKeygen_congr hga hv_list).mpr hx.2.2.2.1, ?_⟩
    obtain ⟨p, hpw, msg, hparse, hw, hmac, hspqr, hct, hrk, hpq, hcnt, hver⟩ := hx.2.2.2.2
    obtain ⟨hw_lt, hm_lt, hrk_lt, hct_lt', hpq_lt⟩ :=
      Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_parseTrSignalMsg hmsg_lt hparse
    exact ⟨p, hpw, msg, hparse,
      by rwa [gammaAgreeLt_gamma hga hw_lt],
      by rwa [gammaAgreeLt_gamma hga hm_lt], hspqr,
      by rwa [gammaAgreeLt_gamma hga hct_lt'],
      by rwa [gammaAgreeLt_gamma hga hrk_lt],
      by rwa [gammaAgreeLt_gamma hga hpq_lt], hcnt, hver⟩

private theorem stampsLt_bobDoneBaseKeysKg {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {tr : ExecTrace}
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts tr)
    {ek : DY.Bytes} (hek : ek ∈ bobDoneBaseKeysKg tr) :
    Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts ek := by
  unfold bobDoneBaseKeysKg at hek
  obtain ⟨j, _, hfm⟩ := List.mem_filterMap.mp hek
  simp only [DY.Trace.getEventAt_eq_1] at hfm
  rcases hat : (tr.at? j : Option Symbolic.Swarm.CREF.TR.FreshSigma.PQEvEntry) with _ | ⟨⟨ev⟩⟩
  · rw [hat] at hfm; cases hfm
  · rw [hat] at hfm
    cases ev <;> simp at hfm
    subst hfm
    exact Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_at?_pqev htr hat

private theorem stampsLt_bobDoneLrBaseKeysKg {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {tr : ExecTrace}
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts tr)
    {ek : DY.Bytes} (hek : ek ∈ bobDoneLrBaseKeysKg tr) :
    Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts ek := by
  unfold bobDoneLrBaseKeysKg at hek
  obtain ⟨j, _, hfm⟩ := List.mem_filterMap.mp hek
  simp only [DY.Trace.getEventAt_eq_1] at hfm
  rcases hat : (tr.at? j : Option Symbolic.Swarm.CREF.TR.FreshSigma.PQEvEntry) with _ | ⟨⟨ev⟩⟩
  · rw [hat] at hfm; cases hfm
  · rw [hat] at hfm
    cases ev <;> simp at hfm
    rcases hfm with ⟨_, rfl⟩
    exact Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_at?_pqev htr hat

private theorem readsFaithfullyKeygen_congr_of_traceEntriesLt {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat}
    (hga : GammaAgreeLt interp S g g' ts) {tr : ExecTrace}
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts tr)
    {v : VisEntry} {b : HwBytes} :
    ReadsFaithfullyKeygen interp ks S g' tr v b ↔ ReadsFaithfullyKeygen interp ks S g tr v b := by
  unfold ReadsFaithfullyKeygen
  cases v.layout with
  | whisper =>
    cases v.terms with
    | cons t ts' =>
      cases ts' with
      | nil =>
        cases b with
        | nil => exact Iff.rfl
        | cons _ _ => exact recvRepresentationsOnKg_congr_of_traceEntriesLt hga htr
      | cons _ _ => exact Iff.rfl
    | nil => exact Iff.rfl
  | preKeyInner _ =>
    cases v.terms with
    | cons t ts' =>
      cases ts' with
      | nil =>
        exact forall_congr' fun _ => imp_congr_right fun _ =>
          recvRepresentationsOnKg_congr_of_traceEntriesLt hga htr
      | cons _ _ => exact Iff.rfl
    | nil => exact Iff.rfl
  | preKeyRecv =>
    cases v.terms with
    | cons ek ts1 =>
      cases ts1 with
      | nil => exact Iff.rfl
      | cons ct ts2 =>
        cases ts2 with
        | nil => exact Iff.rfl
        | cons msg _ => exact preKeyRepresentationsOnKeygen_congr_of_traceEntriesLt hga htr
    | nil => exact Iff.rfl
  | _ => exact Iff.rfl

private theorem pathFaithfulAtKg_congr_of_traceEntriesLt {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat}
    (hga : GammaAgreeLt interp S g g' ts) {tr : ExecTrace}
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts tr)
    {bobBk : Option HwBytes} {s : Step} {b : HwBytes} :
    PathFaithfulAtKg interp ks S g' tr bobBk s b ↔ PathFaithfulAtKg interp ks S g tr bobBk s b := by
  unfold PathFaithfulAtKg
  refine forall_congr' fun p => imp_congr_right fun _ => ?_
  cases s <;> dsimp only <;> try exact Iff.rfl
  · refine and_congr_right fun _ => and_congr_left fun _ => ?_
    unfold DY.Libsignal.Composed.Refinement.Keygen.FreshKyberPreKeyOnKg
    cases p.kyberPreKeyId with
    | none => exact Iff.rfl
    | some kid =>
      dsimp only
      split_ifs
      · refine forall_congr' fun ek => imp_congr_right fun hek => ?_
        rw [gammaAgreeLt_gamma hga (stampsLt_bobDoneLrBaseKeysKg htr hek)]
      · exact Iff.rfl
  · refine and_congr_right fun _ => exists_congr fun ek => and_congr_right fun hek => ?_
    rw [gammaAgreeLt_gamma hga (stampsLt_bobDoneBaseKeysKg htr hek)]
  · refine and_congr_right fun _ => exists_congr fun ek => and_congr_right fun hek => ?_
    rw [gammaAgreeLt_gamma hga (stampsLt_bobDoneBaseKeysKg htr hek)]

private theorem drawsMatchKeygen_congr_of_visStampsLt {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {drs : List VisEntry} {coins : HwBytes}
    (hv : ∀ v ∈ drs, Symbolic.Swarm.CREF.TR.FreshSigma.VisStampsLt interp S g ts v) :
    DrawsMatchKeygen interp kemKeyGen ks S g' drs coins ↔
      DrawsMatchKeygen interp kemKeyGen ks S g drs coins := by
  unfold DrawsMatchKeygen
  refine exists_congr fun pieces => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [List.forall₂_iff_zip, List.forall₂_iff_zip]
  refine and_congr_right fun _ => forall_congr' fun a => forall_congr' fun b =>
    imp_congr_right fun hx => ?_
  exact bytesMatchEntryKeygen_congr_of_visStampsLt hga (hv b (List.of_mem_zip hx).2)

private theorem outputsMatchKeygen_congr_of_visStampsLt {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {ev : RunEvent} {outs : List VisEntry} {initIds : Option BundlePreKeyIdsKg}
    (hv : ∀ v ∈ outs, Symbolic.Swarm.CREF.TR.FreshSigma.VisStampsLt interp S g ts v) :
    OutputsMatchKeygen interp kemKeyGen ks S g' ev outs initIds ↔
      OutputsMatchKeygen interp kemKeyGen ks S g ev outs initIds := by
  unfold OutputsMatchKeygen
  cases ev.exit with
  | none => exact Iff.rfl
  | some p =>
    cases p with
    | mk code out =>
      cases code with
      | succ _ => exact Iff.rfl
      | zero =>
        cases ev.cmd <;> try exact Iff.rfl
        · refine exists_congr fun v => and_congr_right fun h => ?_
          exact bytesMatchEntryKeygen_congr_of_visStampsLt hga (hv v (by simp [h]))
        · refine exists_congr fun v => and_congr_right fun h => ?_
          exact bytesMatchEntryKeygen_congr_of_visStampsLt hga (hv v (by simp [h]))

private theorem runMatchesKeygen_congr_of_stampsLt {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {tr : ExecTrace} (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts tr)
    {s : Step} {ev : RunEvent} {vis : List VisEntry} {initIds : Option BundlePreKeyIdsKg}
    {bobBk : Option HwBytes}
    (hvis : ∀ v ∈ vis, Symbolic.Swarm.CREF.TR.FreshSigma.VisStampsLt interp S g ts v) :
    RunMatchesKeygen interp kemKeyGen ks S g' tr s ev vis initIds bobBk ↔
      RunMatchesKeygen interp kemKeyGen ks S g tr s ev vis initIds bobBk := by
  unfold RunMatchesKeygen
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ =>
    exists_congr fun inp => exists_congr fun drs => exists_congr fun outs =>
    and_congr_right fun hveq => ?_
  have hinp := hvis inp (by simp [hveq])
  have hdrs : ∀ v ∈ drs, Symbolic.Swarm.CREF.TR.FreshSigma.VisStampsLt interp S g ts v :=
    fun v hv => hvis v (by simp [hveq, hv])
  have houts : ∀ v ∈ outs, Symbolic.Swarm.CREF.TR.FreshSigma.VisStampsLt interp S g ts v :=
    fun v hv => hvis v (by simp [hveq, hv])
  exact and_congr (bytesMatchEntryKeygen_congr_of_visStampsLt hga hinp)
    (and_congr (drawsMatchKeygen_congr_of_visStampsLt hga hdrs)
      (and_congr (outputsMatchKeygen_congr_of_visStampsLt hga houts)
        (and_congr (readsFaithfullyKeygen_congr_of_traceEntriesLt hga htr)
          (pathFaithfulAtKg_congr_of_traceEntriesLt hga htr))))

private theorem envMatchesKeygen_congr_of_stampsLt {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {tr : ExecTrace} (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts tr)
    {s : Step} {ev : EnvEvent} {vis : List VisEntry}
    (hvis : ∀ v ∈ vis, Symbolic.Swarm.CREF.TR.FreshSigma.VisStampsLt interp S g ts v) :
    EnvMatchesKeygen interp kemKeyGen ks S g' tr s ev vis ↔
      EnvMatchesKeygen interp kemKeyGen ks S g tr s ev vis := by
  unfold EnvMatchesKeygen
  cases ev with
  | leak p k =>
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => exists_congr fun v => and_congr_right fun h => ?_
    exact bytesMatchEntryKeygen_congr_of_visStampsLt hga (hvis v (by simp [h]))
  | breakDH | breakKEM | registerCorrupt _ _ => exact Iff.rfl
  | invertDH pk sk =>
    refine exists_congr fun h => and_congr_right fun _ => and_congr_right fun _ => ?_
    have hmap : (tr.getMessageSentAt h).map (gamma interp S g') =
        (tr.getMessageSentAt h).map (gamma interp S g) := by
      cases hg_at : tr.getMessageSentAt h with
      | none => rfl
      | some u =>
        simp only [Option.map_some, Option.some.injEq]
        exact gammaAgreeLt_gamma hga
          (Symbolic.Swarm.CREF.cbadG2_stampsLt_getMessageSentAt_of_entries htr hg_at)
    rw [hmap]
    refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun v =>
      and_congr_right fun hv => ?_
    exact bytesMatchEntryKeygen_congr_of_visStampsLt hga (hvis v (by simp [hv]))
  | invertKEM pk sk =>
    refine exists_congr fun h => and_congr_right fun _ => and_congr_right fun _ => ?_
    have hmap : (tr.getMessageSentAt h).map (gamma interp S g') =
        (tr.getMessageSentAt h).map (gamma interp S g) := by
      cases hg_at : tr.getMessageSentAt h with
      | none => rfl
      | some u =>
        simp only [Option.map_some, Option.some.injEq]
        exact gammaAgreeLt_gamma hga
          (Symbolic.Swarm.CREF.cbadG2_stampsLt_getMessageSentAt_of_entries htr hg_at)
    rw [hmap]
    refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun v =>
      and_congr_right fun hv => ?_
    exact bytesMatchEntryKeygen_congr_of_visStampsLt hga (hvis v (by simp [hv]))

private theorem matchesEventsAtKeygen_congr_of_stampsLt {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes} {tr : ExecTrace} {ss : List Step}
    {evs : List CliEventKg} {vis : List VisEntry}
    (htr_end : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts (runSteps ss tr))
    (hvis : ∀ v ∈ vis, Symbolic.Swarm.CREF.TR.FreshSigma.VisStampsLt interp S g ts v)
    (hm : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis) :
    MatchesEventsAtKeygen interp kemKeyGen ks S g' initIds bobBk tr ss evs vis := by
  induction hm with
  | nil hinv => exact .nil hinv
  | @run1 _ _ tr pre s ss' _ _ _ _ hpre hrm _ ih =>
    have htr_pre : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts (runSteps pre tr) :=
      Symbolic.Swarm.CREF.g2s_tel_of_le (by
        rw [runSteps_append_kg]
        exact Trace.le_trans _ _ _ (step_le_next_kg s _) (runSteps_le_kg ss' _)) htr_end
    have htr_rest : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts
        (runSteps ss' (s.next (runSteps pre tr))) := by
      simpa only [runSteps_append_kg, runSteps] using htr_end
    exact .run1 hpre
      ((runMatchesKeygen_congr_of_stampsLt hga htr_pre fun x hx =>
        hvis x (List.mem_append_left _ hx)).mpr hrm)
      (ih htr_rest fun x hx => hvis x (List.mem_append_right _ hx))
  | @run0 _ _ tr pre ss' _ _ _ hpre hrej _ ih =>
    have htr_rest : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts
        (runSteps ss' (runSteps pre tr)) := by
      simpa only [runSteps_append_kg] using htr_end
    exact .run0 hpre hrej (ih htr_rest hvis)
  | @env _ _ tr pre s ss' _ _ _ _ hpre hem _ ih =>
    have htr_pre : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts (runSteps pre tr) :=
      Symbolic.Swarm.CREF.g2s_tel_of_le (by
        rw [runSteps_append_kg]
        exact Trace.le_trans _ _ _ (step_le_next_kg s _) (runSteps_le_kg ss' _)) htr_end
    have htr_rest : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts
        (runSteps ss' (s.next (runSteps pre tr))) := by
      simpa only [runSteps_append_kg, runSteps] using htr_end
    exact .env hpre
      ((envMatchesKeygen_congr_of_stampsLt hga htr_pre fun x hx =>
        hvis x (List.mem_append_left _ hx)).mpr hem)
      (ih htr_rest fun x hx => hvis x (List.mem_append_right _ hx))
  | clear _ ih =>
    exact .clear (ih htr_end hvis)

private theorem stampsLt_honestKeysOfKg : ∀ (ss : List Step) (tr : ExecTrace) (u : DY.Bytes),
    u ∈ honestKeysOfKg tr ss → ∃ k, (runSteps ss tr).getMessageSentAt k = some u
  | [], _, _, hu => by simp [honestKeysOfKg] at hu
  | s :: ss, tr, u, hu => by
    unfold honestKeysOfKg at hu
    rcases List.mem_append.mp hu with hu | hu
    · cases s with
      | messageEncrypt me si cl pq =>
        unfold Step.publishedSpqrKey? at hu
        dsimp only at hu
        split_ifs at hu
        · cases hu
        · exact ⟨DY.Libsignal.Composed.Refinement.encryptOwnSpqrKeyIdx tr,
            Symbolic.Swarm.CREF.cbadG2_getMessageSentAt_le (runSteps_le_kg ss _)
              (Option.mem_toList.mp hu)⟩
      | _ => simp [Step.publishedSpqrKey?] at hu
    · exact stampsLt_honestKeysOfKg ss (s.next tr) u hu

private theorem stampsLt_honestSaltsOfKeygen {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {ks : KeygenSetup} {ss : List Step}
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts (runTraceN ks ss)) :
    ∀ s ∈ honestSaltsOfKeygen ks ss,
      Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts s := by
  intro s hs
  unfold honestSaltsOfKeygen at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_zeroKey interp S g ts
  · obtain ⟨k, hk⟩ := stampsLt_honestKeysOfKg ss (setupTraceN ks) s hs
    exact Symbolic.Swarm.CREF.cbadG2_stampsLt_getMessageSentAt_of_entries htr hk

private theorem stateStampsLt_availableStatesKeygen {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {ks : KeygenSetup} {tr : ExecTrace}
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts tr) {st : TRState}
    (hst : st ∈ availableStatesKeygen ks tr) :
    Symbolic.Swarm.CREF.TR.FreshSigma.StateStampsLt interp S g ts st := by
  unfold availableStatesKeygen at hst
  obtain ⟨ls, hls, rfl⟩ := List.mem_map.mp hst
  unfold DY.Libsignal.Composed.Refinement.Keygen.storedStatesN DY.ExecTrace.getLocalStateAt at hls
  obtain ⟨j, _, he⟩ := List.mem_filterMap.mp hls
  simp only [Option.map_eq_some_iff] at he
  obtain ⟨e, hat, rfl⟩ := he
  exact Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_at?_st htr hat

private theorem stampsLt_ownKeysKeygen {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {ks : KeygenSetup} {tr : ExecTrace}
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts tr)
    (st : TRState) {msg : DY.Libsignal.TripleRatchet.TRSignalMsg}
    (hmsg : Symbolic.Swarm.CREF.TR.FreshSigma.TRSignalMsgStampsLt interp S g ts msg) :
    ∀ k ∈ DY.Libsignal.Composed.Refinement.Keygen.ownKeysKeygen ks tr st msg,
      Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts k := by
  intro k hk
  unfold DY.Libsignal.Composed.Refinement.Keygen.ownKeysKeygen at hk
  obtain ⟨st', hst', rfl⟩ := List.mem_map.mp hk
  have hst'' := stateStampsLt_availableStatesKeygen htr (List.mem_filter.mp hst').1
  exact (Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_spqrRecvKey_pack interp S g ts _).mpr
    ⟨hst''.2.2.2.2.2.1, hmsg.2.2.2.2⟩

private theorem stampsLt_whisperTrialsKeygen {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {tr : ExecTrace}
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts tr)
    {msg : DY.Libsignal.TripleRatchet.TRSignalMsg}
    (hmsg : Symbolic.Swarm.CREF.TR.FreshSigma.TRSignalMsgStampsLt interp S g ts msg) :
    ∀ ctx ∈ whisperTrialsKeygen interp ks S g tr msg,
      Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts ctx.peerIk ∧
      Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts ctx.myIk ∧
      (∀ u ∈ ctx.extra, Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts u) ∧
      (∀ k ∈ ctx.ownSalts, Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts k) ∧
      (∀ seed, ctx.seed? = some seed →
        Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts seed) := by
  intro ctx hctx
  unfold whisperTrialsKeygen at hctx
  split_ifs at hctx with hver
  · obtain ⟨st, hst_mem, hctx_st⟩ := List.mem_flatMap.mp hctx
    have hst := stateStampsLt_availableStatesKeygen htr hst_mem
    have hown := stampsLt_ownKeysKeygen (ks := ks) htr st hmsg
    rcases List.mem_append.mp hctx_st with hchain | hskip
    · obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp hchain
      have hc_lt : Symbolic.Swarm.CREF.TR.FreshSigma.ChainStampsLt interp S g ts c := by
        rcases List.mem_append.mp hc_mem with hc1 | hc2
        · exact hst.2.2.2.2.2.2 c (List.mem_filter.mp hc1).1
        · cases hfr : DY.Libsignal.TripleRatchet.findRecvChain st.recv msg.ratchetKey with
          | some _ => rw [hfr] at hc2; simp at hc2
          | none =>
            rw [hfr] at hc2
            cases hhs : DY.Libsignal.TripleRatchet.recvHalfStep st.toDRState msg.ratchetKey with
            | none => rw [hhs] at hc2; simp at hc2
            | some p =>
              rw [hhs] at hc2
              have rfl_c : c = p.2 := List.mem_singleton.mp hc2
              subst rfl_c
              unfold DY.Libsignal.TripleRatchet.recvHalfStep at hhs
              by_cases hlo : x25519LowOrder msg.ratchetKey = true
              · simp [hlo] at hhs
              · simp [hlo] at hhs
                subst hhs
                dsimp only
                exact ⟨hmsg.2.2.1,
                  (Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_createChain hst.2.2.1 hmsg.2.2.1
                    hst.2.2.2.1).2⟩
      cases hcm : DY.Libsignal.TripleRatchet.consumeMessageKey c msg.counter with
      | none =>
        dsimp only
        refine ⟨hst.2.1, hst.1, ?_, (fun _ h => by cases h), (fun _ h => by cases h)⟩
        intro u hu; simp at hu; subst hu; exact hc_lt.2
      | some sc =>
        rcases sc with ⟨seed, c'⟩
        dsimp only
        obtain ⟨hseed, hc'⟩ :=
          Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_consumeMessageKey hc_lt hcm
        refine ⟨hst.2.1, hst.1, ?_, hown, fun s hs => by injection hs with hs'; exact hs' ▸ hseed⟩
        intro u hu
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with (rfl | rfl) | hsk
        · exact hc_lt.2
        · exact hc'.2
        · exact Symbolic.Swarm.CREF.cbadG2_stampsLt_skippedSeeds hc_lt u hsk
    · obtain ⟨i, hi_mem, hfm⟩ := List.mem_filterMap.mp hskip
      cases hge : tr.getEventAt TREvent i with
      | none => rw [hge] at hfm; cases hfm
      | some ev =>
        rw [hge] at hfm
        cases ev with
        | SkippedKeyStored s pk n seed rIdx src =>
          dsimp only at hfm
          split_ifs at hfm with hcond hsess
          · injection hfm with hctx_eq; subst hctx_eq
            have hsk := Symbolic.Swarm.CREF.cbadG2_stampsLt_skippedLogged_of_entries htr i s pk n
              seed rIdx src (List.mem_range.mp hi_mem) hge
            exact ⟨hst.2.1, hst.1, (fun _ h => by cases h), hown,
              (fun s' hs' => by injection hs' with hs''; exact hs'' ▸ hsk.1)⟩
          · injection hfm with hctx_eq; subst hctx_eq
            have hsk := Symbolic.Swarm.CREF.cbadG2_stampsLt_skippedLogged_of_entries htr i s pk n
              seed rIdx src (List.mem_range.mp hi_mem) hge
            exact ⟨hst.2.1, hst.1, (fun _ h => by cases h), (fun _ h => by cases h),
              (fun s' hs' => by injection hs' with hs''; exact hs'' ▸ hsk.1)⟩
        | _ => cases hfm
  · cases hctx

private theorem whisperTrialsKeygen_eq_of_gammaAgree {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat}
    (hga : GammaAgreeLt interp S g g' ts) {tr : ExecTrace}
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts tr)
    {msg : DY.Libsignal.TripleRatchet.TRSignalMsg}
    (hmsg : Symbolic.Swarm.CREF.TR.FreshSigma.TRSignalMsgStampsLt interp S g ts msg) :
    whisperTrialsKeygen interp ks S g' tr msg = whisperTrialsKeygen interp ks S g tr msg := by
  unfold whisperTrialsKeygen
  split_ifs
  · refine List.flatMap_congr fun st hst_mem => ?_
    have hst := stateStampsLt_availableStatesKeygen htr hst_mem
    dsimp only
    congr 1
    · congr 1; congr 1
      refine List.filter_congr fun c hc => ?_
      have hcrk := (hst.2.2.2.2.2.2 c hc).1
      simp only [gammaAgreeLt_gamma hga hcrk, gammaAgreeLt_gamma hga hmsg.2.2.1]
    · refine List.filterMap_congr fun i hi => ?_
      cases hge : tr.getEventAt TREvent i with
      | none => rfl
      | some ev =>
        cases ev with
        | SkippedKeyStored s pk n seed rIdx src =>
          have hpk := (Symbolic.Swarm.CREF.cbadG2_stampsLt_skippedLogged_of_entries htr i s pk n
            seed rIdx src (List.mem_range.mp hi) hge).2
          simp only [gammaAgreeLt_gamma hga hpk, gammaAgreeLt_gamma hga hmsg.2.2.1]
        | _ => rfl
  · rfl

private theorem stampsLt_prefixTermsKeygen {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {tr : ExecTrace}
    {vis : List VisEntry}
    (hreach : tr.Reachable reachability) (hlen : tr.length ≤ ts)
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts tr)
    (hvis : ∀ v ∈ vis, Symbolic.Swarm.CREF.TR.FreshSigma.VisStampsLt interp S g ts v) :
    ∀ t ∈ DY.Libsignal.Composed.Refinement.Keygen.prefixTermsKeygen ks tr vis,
      Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts t := by
  have hhs := Symbolic.Swarm.CREF.g2s_inv_of_reachable interp S g hreach ts hlen htr
  have horig := Symbolic.Swarm.COMPOSED.CompRatchet.compSessionOriginInv_reachable hreach
  intro t ht
  unfold DY.Libsignal.Composed.Refinement.Keygen.prefixTermsKeygen
    DY.Libsignal.Composed.Refinement.Keygen.principalTermsKeygen
    DY.Libsignal.Composed.Refinement.Keygen.plaintextTermsKg at ht
  simp only [List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_map] at ht
  rcases ht with ((⟨v, ⟨hv, _⟩, ht⟩ | ⟨ls, hls, rfl⟩) | hsec) | ⟨v, ⟨hv, _⟩, ht⟩
  · exact (hvis v hv).1 t ht
  · unfold DY.Libsignal.Composed.Refinement.Keygen.storedStatesN DY.ExecTrace.getLocalStateAt at hls
    obtain ⟨j, _, hfm⟩ := List.mem_filterMap.mp hls
    simp only [Option.map_eq_some_iff] at hfm
    obtain ⟨e, hat, rfl⟩ := hfm
    have hst := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_at?_st htr hat
    rcases e with ⟨⟨p, st⟩⟩
    obtain ⟨_, _, ⟨doneIdx, _, hev, _⟩, _⟩ := horig.storedOK p st j hat
    exact Symbolic.Swarm.CREF.g2s_stampsLt_serialize_tr interp S g ⟨p, st⟩ hst (hhs _ doneIdx hev)
  · unfold DY.Libsignal.Composed.Refinement.Keygen.storedSecretsKg at hsec
    obtain ⟨j, _, hfm⟩ := List.mem_filterMap.mp hsec
    simp only [DY.ExecTrace.getLocalStateAt, Option.map_eq_some_iff] at hfm
    obtain ⟨ls, ⟨e, hat, rfl⟩, rfl⟩ := hfm
    exact Symbolic.Swarm.CREF.g2s_stampsLt_serialize_pq interp S g e.st
      (Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_at?_pqst htr hat)
  · exact (hvis v hv).1 t ht

private theorem memoCollisionOnKeygen_congr_of_gammaAgree {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat}
    (hga : GammaAgreeLt interp S g g' ts) {known : DY.Bytes → Prop}
    {tr : ExecTrace} {vis : List VisEntry} {newTerms newPts : List DY.Bytes}
    (hpre : ∀ t ∈ DY.Libsignal.Composed.Refinement.Keygen.prefixTermsKeygen ks tr vis,
      Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts t)
    (hnew : ∀ t ∈ newTerms, Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts t) :
    DY.Libsignal.Composed.Refinement.Keygen.MemoCollisionOnKeygen interp ks S g' known tr vis
        newTerms newPts ↔
      DY.Libsignal.Composed.Refinement.Keygen.MemoCollisionOnKeygen interp ks S g known tr vis
        newTerms newPts := by
  have hm : ∀ L : List DY.Bytes,
      (∀ t ∈ L, Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts t) →
      L.flatMap (fun t => (gamma' interp S g' t).memo) =
        L.flatMap (fun t => (gamma' interp S g t).memo) := by
    intro L hL
    induction L with
    | nil => rfl
    | cons a L ih =>
      simp only [List.flatMap_cons, hga a (hL a List.mem_cons_self),
        ih fun t ht => hL t (List.mem_cons_of_mem _ ht)]
  unfold DY.Libsignal.Composed.Refinement.Keygen.MemoCollisionOnKeygen
  simp only [hm _ hnew, hm _ hpre]

private theorem stampsLt_trialTermsKg {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {tr : ExecTrace}
    {salts : List DY.Bytes} {msg : DY.Libsignal.TripleRatchet.TRSignalMsg}
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts tr)
    (hsalts : ∀ s ∈ salts, Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts s)
    (hmsg : Symbolic.Swarm.CREF.TR.FreshSigma.TRSignalMsgStampsLt interp S g ts msg)
    {ctx : DY.Libsignal.Composed.Refinement.Keygen.TrialCtxKg}
    (hctx : ctx ∈ whisperTrialsKeygen interp ks S g tr msg) :
    ∀ u ∈ DY.Libsignal.Composed.Refinement.Keygen.trialTermsKg salts msg ctx,
      Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts u := by
  obtain ⟨hpeer, hmy, hextra, _, hseed⟩ := stampsLt_whisperTrialsKeygen htr hmsg ctx hctx
  intro u hu
  unfold DY.Libsignal.Composed.Refinement.Keygen.trialTermsKg at hu
  rcases List.mem_append.mp hu with he | hs
  · exact hextra u he
  · cases hsd : ctx.seed? with
    | none => rw [hsd] at hs; cases hs
    | some seed =>
      rw [hsd] at hs
      obtain ⟨salt, hsalt, hu_salt⟩ := List.mem_flatMap.mp hs
      exact Symbolic.Swarm.CREF.cbadG2_stampsLt_saltTerms hpeer hmy hmsg
        (hseed seed hsd) (hsalts salt hsalt) u hu_salt

private theorem macTagForgeryOrCollisionKg_congr_of_gammaAgree {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat}
    (hga : GammaAgreeLt interp S g g' ts) {tr : ExecTrace} {salts : List DY.Bytes}
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts tr)
    (hsalts : ∀ s ∈ salts, Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts s)
    {msg : DY.Libsignal.TripleRatchet.TRSignalMsg}
    (hmsg : Symbolic.Swarm.CREF.TR.FreshSigma.TRSignalMsgStampsLt interp S g ts msg) :
    DY.Libsignal.Composed.Refinement.Keygen.MacTagForgeryOrCollisionKg interp S g'
        (fun u => u.AttackerKnows tr) salts msg
        (whisperTrialsKeygen interp ks S g' tr msg) ↔
      DY.Libsignal.Composed.Refinement.Keygen.MacTagForgeryOrCollisionKg interp S g
        (fun u => u.AttackerKnows tr) salts msg
        (whisperTrialsKeygen interp ks S g tr msg) := by
  rw [whisperTrialsKeygen_eq_of_gammaAgree hga htr hmsg]
  have hwt := stampsLt_whisperTrialsKeygen (ks := ks) htr hmsg
  have hmac_eq := gammaAgreeLt_gamma hga hmsg.2.1
  have hwire_eq := gammaAgreeLt_gamma hga hmsg.1
  have hmk_eq : ∀ ctx ∈ whisperTrialsKeygen interp ks S g tr msg,
      ∀ seed, ctx.seed? = some seed → ∀ s ∈ ctx.ownSalts ++ salts,
        let mk := DY.Libsignal.TripleRatchet.trMsgKeys s seed
        gamma interp S g' mk.cipherKey = gamma interp S g mk.cipherKey ∧
        gamma interp S g' mk.macKey = gamma interp S g mk.macKey ∧
        gamma interp S g' mk.iv = gamma interp S g mk.iv ∧
        gamma interp S g' (DY.Libsignal.TripleRatchet.computeMac mk.macKey ctx.peerIk ctx.myIk msg.wire) =
          gamma interp S g (DY.Libsignal.TripleRatchet.computeMac mk.macKey ctx.peerIk ctx.myIk msg.wire) := by
    intro ctx hctx seed hseed s hs
    have htr_c := hwt ctx hctx
    have hs_lt : Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts s :=
      (List.mem_append.mp hs).elim (htr_c.2.2.2.1 s) (hsalts s)
    obtain ⟨hc, hm, hi⟩ := Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_trMsgKeys hs_lt
      (htr_c.2.2.2.2 seed hseed)
    exact ⟨gammaAgreeLt_gamma hga hc, gammaAgreeLt_gamma hga hm, gammaAgreeLt_gamma hga hi,
      gammaAgreeLt_gamma hga
        (Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_computeMac hm htr_c.1 htr_c.2.1 hmsg.1)⟩
  unfold DY.Libsignal.Composed.Refinement.Keygen.MacTagForgeryOrCollisionKg
    DY.Libsignal.Composed.Refinement.Keygen.UnknownSeedMacGuessKg
    DY.Libsignal.Composed.Refinement.Keygen.TruncatedMacSeedCollisionKg
  apply or_congr
  · refine exists_congr fun ctx => and_congr_right fun hctx => exists_congr fun seed =>
      and_congr_right fun hseed => exists_congr fun k => and_congr_right fun hk => ?_
    dsimp only
    have hk_eq := hmk_eq ctx hctx seed hseed k (List.mem_append_left _ hk)
    rw [hk_eq.2.2.2, hmac_eq, hk_eq.1, hk_eq.2.1, hk_eq.2.2.1]
    refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun salt =>
      imp_congr_right fun hsalt => ?_
    have hs_eq := hmk_eq ctx hctx seed hseed salt (List.mem_append_right _ hsalt)
    rw [hs_eq.1, hs_eq.2.1, hs_eq.2.2.1]
  · refine exists_congr fun ctx => and_congr_right fun hctx => exists_congr fun seed =>
      and_congr_right fun hseed => exists_congr fun k => and_congr_right fun hk => ?_
    dsimp only
    have hk_eq := hmk_eq ctx hctx seed hseed k (List.mem_append_left _ hk)
    rw [hk_eq.2.2.2, hmac_eq]
    refine and_congr_right fun _ => exists_congr fun ctx₀ => and_congr_right fun hctx₀ =>
      exists_congr fun seed₀ => and_congr_right fun hseed₀ => ?_
    rw [gammaAgreeLt_gamma hga ((hwt ctx hctx).2.2.2.2 seed hseed),
        gammaAgreeLt_gamma hga ((hwt ctx₀ hctx₀).2.2.2.2 seed₀ hseed₀)]
    refine and_congr_right fun _ => or_congr ?_ ?_
    · refine exists_congr fun salt₀ => and_congr_right fun hsalt₀ => ?_
      rw [(hmk_eq ctx₀ hctx₀ seed₀ hseed₀ salt₀ hsalt₀).2.2.2]
    · refine exists_congr fun peerIk₀ => exists_congr fun myIk₀ => exists_congr fun salt₀ =>
        exists_congr fun w => and_congr_right fun hterm => ?_
      have hw_lt : Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts w := by
        have hm_lt := hmsg.2.1
        rw [hterm] at hm_lt
        exact Symbolic.Swarm.CREF.stampsLt_wire_of_computeMac hm_lt
      rw [gammaAgreeLt_gamma hga hw_lt, hwire_eq]

private theorem kyberMismatchOnKeygen_congr_of_gammaAgree {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {p : PreKeyFields} {x : DY.Libsignal.Composed.Refinement.Keygen.PreKeyRepKg}
    (hct_lt : Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts x.ct) :
    DY.Libsignal.Composed.Refinement.Keygen.KyberMismatchOnKeygen interp kemKeyGen ks S g' p x ↔
      DY.Libsignal.Composed.Refinement.Keygen.KyberMismatchOnKeygen interp kemKeyGen ks S g p x := by
  unfold DY.Libsignal.Composed.Refinement.Keygen.KyberMismatchOnKeygen
  refine exists_congr fun kid => exists_congr fun pqskTerm => exists_congr fun seed =>
    exists_congr fun eTerm => exists_congr fun ct => exists_congr fun ss =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun hct_eq => ?_
  have he_lt : Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts eTerm :=
    ((Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_kemEncap_pack interp S g ts ⟨_, eTerm⟩).mp
      (hct_eq ▸ hct_lt)).2
  rw [gammaAgreeLt_gamma hga he_lt]

private theorem readCollisionKeygen_congr_of_gammaAgree {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    (hga_rev : GammaAgreeLt interp S g' g ts)
    {ss : List Step} {evs : List CliEventKg}
    (hmw : ModelRunWFN ks ss)
    (hlen : (runTraceN ks ss).length ≤ ts)
    (htr : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts (runTraceN ks ss))
    (hnrc : ¬ ReadCollisionKeygen interp kemKeyGen ks S g ss evs) :
    ¬ ReadCollisionKeygen interp kemKeyGen ks S g' ss evs := by
  rintro ⟨evs₁, ev, evs₂, ss₁, ss₂, m, vis₁, out, hevs, hss, hcmd, hexit, hm₁', hcol'⟩
  have hwf1 : StepsWF ss₁ (setupTraceN ks) := (stepsWF_append_kg ss₁ (hss ▸ hmw.2.2.1)).1
  have hle_tr1 : runTraceN ks ss₁ ≤ runTraceN ks ss := by
    rw [hss]; unfold runTraceN; rw [runSteps_append_kg]; exact runSteps_le_kg _ _
  have hlen1 : (runTraceN ks ss₁).length ≤ ts :=
    Nat.le_trans (DY.Trace.length_le _ _ hle_tr1) hlen
  have hreach1 : (runTraceN ks ss₁).Reachable reachability :=
    runSteps_reachable_kg ss₁ hmw.2.1 hwf1
  have htr1 : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g ts (runTraceN ks ss₁) :=
    Symbolic.Swarm.CREF.g2s_tel_of_le hle_tr1 htr
  have htr1' : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp S g' ts (runTraceN ks ss₁) :=
    Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_of_reachable interp S g' ts hreach1 hlen1
  have hvis1' : ∀ v ∈ vis₁, Symbolic.Swarm.CREF.TR.FreshSigma.VisStampsLt interp S g' ts v :=
    visStampsLt_of_matchesEventsAtKeygen hlen1 htr1' hmw.2.1 hwf1 (Trace.le_refl _) hm₁'
  have hvis1 : ∀ v ∈ vis₁, Symbolic.Swarm.CREF.TR.FreshSigma.VisStampsLt interp S g ts v := by
    intro v hv
    have hvg' := hvis1' v hv
    refine ⟨fun t ht sub sh val r hmem hview => ?_, fun t ht sub sh val r hmem hview => ?_⟩
    · rw [hga_rev t (hvg'.1 t ht)] at hmem
      exact hvg'.1 t ht sub sh val r hmem hview
    · rw [hga_rev t (hvg'.2 t ht)] at hmem
      exact hvg'.2 t ht sub sh val r hmem hview
  have hm₁ : MatchesEventsKeygen interp kemKeyGen ks S g (setupTraceN ks) ss₁ evs₁ vis₁ :=
    matchesEventsAtKeygen_congr_of_stampsLt hga_rev htr1' hvis1' hm₁'
  have hcol : StepReadsCollisionOnKeygen interp kemKeyGen ks S g (runTraceN ks ss₁) vis₁
      (honestSaltsOfKeygen ks ss₁) ev.input m := by
    cases m with
    | bobStart _ _ _ _ mh _ _ =>
      obtain ⟨p, ek, ct, msg, hpw, hek, hct, hmsg, hkm⟩ := hcol'
      have hct_lt := Symbolic.Swarm.CREF.cbadG2_stampsLt_getMessageSentAt_of_entries htr1 hct
      exact ⟨p, ek, ct, msg, hpw, hek, hct, hmsg,
        (kyberMismatchOnKeygen_congr_of_gammaAgree hga hct_lt).mp hkm⟩
    | messageDecrypt _ _ msgIdx _ _ =>
      obtain ⟨b, t, hrb, hsent, hrc'⟩ := hcol'
      have ht_lt := Symbolic.Swarm.CREF.cbadG2_stampsLt_getMessageSentAt_of_entries htr1 hsent
      have hpre_lt := stampsLt_prefixTermsKeygen (ks := ks) hreach1 hlen1 htr1 hvis1
      have hsalts_lt := stampsLt_honestSaltsOfKeygen htr1
      refine ⟨b, t, hrb, hsent, ?_⟩
      unfold DY.Libsignal.Composed.Refinement.Keygen.RecvCollisionOnKeygen at hrc' ⊢
      cases hp : parseTrSignalMsg t with
      | none =>
        rw [hp] at hrc'
        exact (memoCollisionOnKeygen_congr_of_gammaAgree hga hpre_lt
          (fun u hu => by simp at hu; subst hu; exact ht_lt)).mp hrc'
      | some msg =>
        rw [hp] at hrc'
        have hmsg_lt := Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_parseTrSignalMsg ht_lt hp
        rcases hrc' with hmemo | hmac
        · rw [whisperTrialsKeygen_eq_of_gammaAgree hga htr1 hmsg_lt] at hmemo
          refine Or.inl ((memoCollisionOnKeygen_congr_of_gammaAgree hga hpre_lt fun u hu => ?_).mp hmemo)
          rcases List.mem_cons.mp hu with rfl | hu_flat
          · exact ht_lt
          · obtain ⟨ctx, hctx, hu_ctx⟩ := List.mem_flatMap.mp hu_flat
            exact stampsLt_trialTermsKg htr1 hsalts_lt hmsg_lt hctx u hu_ctx
        · exact Or.inr ((macTagForgeryOrCollisionKg_congr_of_gammaAgree hga htr1 hsalts_lt hmsg_lt).mp hmac)
    | messageDecryptSkipped _ _ msgIdx _ _ _ =>
      obtain ⟨b, t, hrb, hsent, hrc'⟩ := hcol'
      have ht_lt := Symbolic.Swarm.CREF.cbadG2_stampsLt_getMessageSentAt_of_entries htr1 hsent
      have hpre_lt := stampsLt_prefixTermsKeygen (ks := ks) hreach1 hlen1 htr1 hvis1
      have hsalts_lt := stampsLt_honestSaltsOfKeygen htr1
      refine ⟨b, t, hrb, hsent, ?_⟩
      unfold DY.Libsignal.Composed.Refinement.Keygen.RecvCollisionOnKeygen at hrc' ⊢
      cases hp : parseTrSignalMsg t with
      | none =>
        rw [hp] at hrc'
        exact (memoCollisionOnKeygen_congr_of_gammaAgree hga hpre_lt
          (fun u hu => by simp at hu; subst hu; exact ht_lt)).mp hrc'
      | some msg =>
        rw [hp] at hrc'
        have hmsg_lt := Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_parseTrSignalMsg ht_lt hp
        rcases hrc' with hmemo | hmac
        · rw [whisperTrialsKeygen_eq_of_gammaAgree hga htr1 hmsg_lt] at hmemo
          refine Or.inl ((memoCollisionOnKeygen_congr_of_gammaAgree hga hpre_lt fun u hu => ?_).mp hmemo)
          rcases List.mem_cons.mp hu with rfl | hu_flat
          · exact ht_lt
          · obtain ⟨ctx, hctx, hu_ctx⟩ := List.mem_flatMap.mp hu_flat
            exact stampsLt_trialTermsKg htr1 hsalts_lt hmsg_lt hctx u hu_ctx
        · exact Or.inr ((macTagForgeryOrCollisionKg_congr_of_gammaAgree hga htr1 hsalts_lt hmsg_lt).mp hmac)
    | _ => exact False.elim hcol'
  exact hnrc ⟨evs₁, ev, evs₂, ss₁, ss₂, m, vis₁, out, hevs, hss, hcmd, hexit, hm₁, hcol⟩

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
    (h : GhostAndSemMatchKeygenSetup interp kemKeyGen ks S g)
    (hts : (setupTraceN ks).length ≤ ts) :
    GhostAndSemMatchKeygenSetup interp kemKeyGen ks S (initGhostKg g ts tVec) := by
  refine ⟨fun p hp => ?_, h.2⟩
  have hlt := Nat.lt_of_lt_of_le (setupRandomsAtN_fst_lt hp) hts
  have hne0 : p.1 ≠ ts := by omega
  have hne1 : p.1 ≠ ts + 1 := by omega
  have hne2 : p.1 ≠ ts + 2 := by omega
  simpa [initGhostKg, Symbolic.Swarm.CREF.TR.FreshSigma.updateFreshAt, hne0, hne1, hne2] using
    h.1 p hp

private theorem randTerm_inj_kg {t₁ n₁ t₂ n₂ : Nat} (h : randTerm t₁ n₁ = randTerm t₂ n₂) :
    t₁ = t₂ ∧ n₁ = n₂ := by
  unfold randTerm at h
  have hv := congrArg (fun b => b.view? DY.Random.Random) h
  rw [DY.BytesView.view_pack, DY.BytesView.view_pack] at hv
  injection hv with hv'
  exact ⟨congrArg DY.Random.Random.timestamp hv', congrArg DY.Random.Random.size hv'⟩

private theorem ghostWFKeygen_initGhostKg {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {vis : List VisEntry}
    {ts : Nat} {tVec : List.Vector (BitVec 8) initiateTapeLen}
    {recvTerms : List DY.Bytes}
    (hg : GhostWFKeygen ks g vis)
    (hvis : ∀ v ∈ vis, Symbolic.Swarm.CREF.TR.FreshSigma.VisStampsLt interp S g ts v) :
    let v_new : List VisEntry :=
      ⟨.recv, recvTerms, .bundle, none⟩ ::
        (rngEntry (randTerm ts 32) :: kyberCoinEntries (randTerm (ts + 1) 32) ++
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
      simpa [initGhostKg, Symbolic.Swarm.CREF.TR.FreshSigma.updateFreshAt, hne0, hne1, hne2] using
        hg.1 v hv_old hvk i n hn hmem
    · dsimp only [v_new] at hv_new
      rcases List.mem_cons.mp hv_new with rfl | hv_tail
      · cases hvk
      · rcases List.mem_append.mp hv_tail with hv_head_mid | hv_last
        · rcases List.mem_cons.mp hv_head_mid with rfl | hv_mid
          · simp only [rngEntry, List.mem_singleton] at hmem
            rcases randTerm_inj_kg hmem with ⟨rfl, rfl⟩
            simp [initGhostKg, Symbolic.Swarm.CREF.TR.FreshSigma.updateFreshAt, ht_len]
          · unfold kyberCoinEntries at hv_mid
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv_mid
            simp only [List.mem_singleton] at hmem
            rcases randTerm_inj_kg hmem with ⟨rfl, rfl⟩
            simp [initGhostKg, Symbolic.Swarm.CREF.TR.FreshSigma.updateFreshAt,
              List.Vector.toList_length]
        · rcases List.mem_singleton.mp hv_last with rfl
          simp only [rngEntry, List.mem_singleton] at hmem
          rcases randTerm_inj_kg hmem with ⟨rfl, rfl⟩
          simp [initGhostKg, Symbolic.Swarm.CREF.TR.FreshSigma.updateFreshAt, ht_len]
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
    ks.fresh 0 32 = keygenIkSec ks.coinsA ∧
    ks.fresh 5 32 = keygenIkSec ks.coinsB ∧
    ks.fresh 10 32 = keygenSpkSec ks.coinsB ∧
    ks.fresh 11 64 = keygenSpkNonce ks.coinsB ∧
    ks.fresh 16 64 = keygenLrKyberSeed ks.coinsB ∧
    ks.fresh 17 64 = keygenLrKyberNonce ks.coinsB ∧
    (∀ idx, idx < ks.nB →
      ks.fresh (22 + 10 * idx) 32 = keygenOpkSec ks.coinsB idx ∧
      ks.fresh (26 + 10 * idx) 64 = keygenOtKyberSeed ks.coinsB idx ∧
      ks.fresh (27 + 10 * idx) 64 = keygenOtKyberNonce ks.coinsB idx) := by
  refine ⟨by simp [KeygenSetup.fresh], by simp [KeygenSetup.fresh], by simp [KeygenSetup.fresh],
    by simp [KeygenSetup.fresh], by simp [KeygenSetup.fresh], by simp [KeygenSetup.fresh],
    fun idx hidx => ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold KeygenSetup.fresh
    have hlt : 22 + 10 * idx < 22 + 10 * ks.nB := by omega
    simp [hlt, show 22 + 10 * idx ≠ 5 by omega,
      show 22 + 10 * idx ≠ 10 by omega, show 22 + 10 * idx ≠ 11 by omega,
      show 22 + 10 * idx ≠ 16 by omega, show 22 + 10 * idx ≠ 17 by omega]
  · unfold KeygenSetup.fresh
    have hlt : 26 + 10 * idx < 22 + 10 * ks.nB := by omega
    have hdiv : (26 + 10 * idx - 22) / 10 = idx := by omega
    have hmod : (26 + 10 * idx - 22) % 10 = 4 := by omega
    simp [hlt, hdiv, hmod, show 26 + 10 * idx ≠ 5 by omega,
      show 26 + 10 * idx ≠ 10 by omega, show 26 + 10 * idx ≠ 11 by omega,
      show 26 + 10 * idx ≠ 16 by omega, show 26 + 10 * idx ≠ 17 by omega]
  · unfold KeygenSetup.fresh
    have hlt : 27 + 10 * idx < 22 + 10 * ks.nB := by omega
    have hdiv : (27 + 10 * idx - 22) / 10 = idx := by omega
    have hmod : (27 + 10 * idx - 22) % 10 = 5 := by omega
    simp [hlt, hdiv, hmod, show 27 + 10 * idx ≠ 5 by omega,
      show 27 + 10 * idx ≠ 10 by omega, show 27 + 10 * idx ≠ 11 by omega,
      show 27 + 10 * idx ≠ 16 by omega, show 27 + 10 * idx ≠ 17 by omega]

private theorem drawsMatchKeygen_aliceStart_initGhostKg {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts : Nat} (tVec : List.Vector (BitVec 8) initiateTapeLen) :
    DrawsMatchKeygen interp kemKeyGen ks S (initGhostKg g ts tVec)
      (rngEntry (randTerm ts 32) :: kyberCoinEntries (randTerm (ts + 1) 32) ++
        [{ rngEntry (randTerm (ts + 2) 32) with anchor := some (ts + 5) }])
      tVec.toList := by
  have ht_len : tVec.toList.length = 192 := tVec.toList_length
  refine ⟨initiateDrawsOfCoins tVec.toList,
    initiateDrawsOfCoins_nonempty ht_len,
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
  change List.Forall₂ _
    (tVec.toList.take 32 ::
      (((List.range 32).map fun j => (tVec.toList.drop (32 + 4 * j)).take 4) ++
        [(tVec.toList.drop 160).take 32]))
    (rngEntry (randTerm ts 32) ::
      (kyberCoinEntries (randTerm (ts + 1) 32) ++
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
      exact congrArg some
        (List.Vector.get_eq_get_toList tVec ⟨32 + 4 * j, by unfold initiateTapeLen; omega⟩).symm
  · refine ⟨rfl, ?_⟩
    simp only [rngEntry, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    exact gamma_initGhostKg_2 interp S g ts tVec

private theorem step_aliceStart_ok_and_next_of_choice {ks : KeygenSetup} {tr : ExecTrace}
    (hwf : KeygenSetupWF ks) (hle : setupTraceN ks ≤ tr)
    {kpkChoice : Sum Unit Nat} {opkChoice : Option Nat}
    (hchoice : ValidBundleChoice ks.nB kpkChoice opkChoice) :
    let bh := initBundleHandlesKg kpkChoice opkChoice
    let pqpk := match (generalizing := false) kpkChoice with
      | .inl () => DY.PQKem.kemPk (randTerm 16 64)
      | .inr kid => DY.PQKem.kemPk (randTerm (26 + 10 * (kid - 2)) 64)
    let pqpkSig := match (generalizing := false) kpkChoice with
      | .inl () => DY.Signature.sign (randTerm 5 32) (randTerm 17 64)
          (DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk (randTerm 16 64)))
      | .inr kid => DY.Signature.sign (randTerm 5 32) (randTerm (27 + 10 * (kid - 2)) 64)
          (DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk (randTerm (26 + 10 * (kid - 2)) 64)))
    let opk : Option DY.Bytes := opkChoice.map fun oid =>
      DY.DiffieHellman.dhPk (randTerm (22 + 10 * (oid - 1)) 32)
    let o := Symbolic.Swarm.COMPOSED.CompTrace.aliceOut tr (randTerm 0 32)
      (DY.DiffieHellman.dhPk (randTerm 5 32)) (DY.DiffieHellman.dhPk (randTerm 10 32)) pqpk opk
    (Step.aliceStart ks.alice ks.bob 4 6 bh).ok tr = true ∧
    (Step.aliceStart ks.alice ks.bob 4 6 bh).next tr =
      Symbolic.Swarm.CREF.aliceStartTrOfOut tr ks.alice ks.bob o ∧
    received tr ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList) =
      [DY.DiffieHellman.dhPk (randTerm 10 32),
       DY.Signature.sign (randTerm 5 32) (randTerm 11 64)
         (DY.Libsignal.PQXDH.encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32))),
       pqpk, pqpkSig] ++ opk.toList := by
  intro bh pqpk pqpkSig opk o
  have hlay := setupTraceN_full_layout ks hwf
  have hid := Symbolic.Proofs.Keygen.SlotEnv.at?_some_of_le hle hlay.st_ikA
  have hreg := Symbolic.Proofs.Keygen.SlotEnv.at?_some_of_le hle hlay.ev_ikB
  have hspk := Symbolic.Proofs.Keygen.SlotEnv.at?_some_of_le hle hlay.net_spkB
  have hspkSig := Symbolic.Proofs.Keygen.SlotEnv.at?_some_of_le hle hlay.sig_spkB
  have hpq_both : (tr.at? bh.pqpk : Option DY.Network.ExecEntryT) =
        some (Symbolic.Swarm.CREF.ini_NetE pqpk) ∧
      (tr.at? bh.pqpkSig : Option DY.Network.ExecEntryT) =
        some (Symbolic.Swarm.CREF.ini_NetE pqpkSig) ∧
      DY.Signature.verify (DY.Signature.vk (randTerm 5 32))
        (DY.Libsignal.PQXDH.encodeKEM pqpk) pqpkSig = true := by
    cases kpkChoice with
    | inl u =>
      cases u
      exact ⟨Symbolic.Proofs.Keygen.SlotEnv.at?_some_of_le hle hlay.net_lrB,
        Symbolic.Proofs.Keygen.SlotEnv.at?_some_of_le hle hlay.sig_lrB,
        DY.Signature.verify_sign _ _ _⟩
    | inr kid =>
      have hidx : kid - 2 < ks.nB := by obtain ⟨h1, h2⟩ := hchoice.1; omega
      have hbp := hlay.bob_pairs (kid - 2) hidx
      exact ⟨Symbolic.Proofs.Keygen.SlotEnv.at?_some_of_le hle hbp.2.2.2.2.2.2.1,
        Symbolic.Proofs.Keygen.SlotEnv.at?_some_of_le hle hbp.2.2.2.2.2.2.2,
        DY.Signature.verify_sign _ _ _⟩
  have hopk_both : Symbolic.Swarm.CREF.NetOpt tr bh.opk opk ∧
      (opk.all fun u => !x25519LowOrder u) = true ∧
      received tr bh.opk.toList = opk.toList := by
    cases opkChoice with
    | none =>
      exact ⟨trivial, rfl, rfl⟩
    | some oid =>
      have hidx : oid - 1 < ks.nB := by obtain ⟨h1, h2⟩ := hchoice.2; omega
      have hbp := hlay.bob_pairs (oid - 1) hidx
      have hnet := Symbolic.Proofs.Keygen.SlotEnv.at?_some_of_le hle hbp.2.2.1
      refine ⟨hnet, ?_, ?_⟩
      · simp only [opk, Option.map_some, Option.all_some,
          x25519LowOrder_dhPk_kg]; rfl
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
      some (Symbolic.Swarm.CREF.ini_NetE (DY.DiffieHellman.dhPk (randTerm 10 32))) := hspk
  have hspkSig' : (tr.at? bh.spkSig : Option DY.Network.ExecEntryT) =
      some (Symbolic.Swarm.CREF.ini_NetE (DY.Signature.sign (randTerm 5 32) (randTerm 11 64)
        (DY.Libsignal.PQXDH.encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32))))) := hspkSig
  rw [hspk', hspkSig', hpq_both.1, hpq_both.2.1]

private theorem not_readCollisionKeygen_snoc_aliceStart {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g' : Ghost} {ss : List Step} {evs : List CliEventKg}
    {a b : Participant} {idS regB : Nat} {bh : BundleHandles}
    {ev : RunEvent} {peer : Address} {dir : String}
    (hcmd_init : ev.cmd = .init peer dir)
    (hnrc : ¬ ReadCollisionKeygen interp kemKeyGen ks S g' ss evs) :
    ¬ ReadCollisionKeygen interp kemKeyGen ks S g'
      (ss ++ [.aliceStart a b idS regB bh]) (evs ++ [.run ev]) := by
  rintro ⟨evs₁, ev₀, evs₂, ss₁, ss₂, m, vis₁, out, hevs, hss, hcmd, hexit, hm₁, hcol⟩
  have hne_ev : ev₀ ≠ ev := by
    intro h; subst h; rcases hcmd with ⟨p', hp'⟩; rw [hcmd_init] at hp'; cases hp'
  cases hrev : evs₂.reverse with
  | nil =>
    have hnil : evs₂ = [] := List.reverse_eq_nil_iff.mp hrev
    subst hnil
    have hlast := List.append_inj_right' hevs rfl
    injection hlast with hr; injection hr with he
    exact hne_ev he.symm
  | cons last init_rev =>
    have hevs2_eq : evs₂ = init_rev.reverse ++ [last] := by
      have := congrArg List.reverse hrev; simpa using this
    rw [hevs2_eq] at hevs
    have hevs' : evs ++ [.run ev] = (evs₁ ++ .run ev₀ :: init_rev.reverse) ++ [last] := by
      simpa [List.append_assoc] using hevs
    have hevs_pre := List.append_inj_left' hevs' rfl
    have hne_m : m ≠ .aliceStart a b idS regB bh := by
      intro hm; subst hm; exact hcol
    cases hsrev : ss₂.reverse with
    | nil =>
      have hnil : ss₂ = [] := List.reverse_eq_nil_iff.mp hsrev
      subst hnil
      have hlast := List.append_inj_right' hss rfl
      injection hlast with hm
      exact hne_m hm.symm
    | cons slast sinit_rev =>
      have hss2_eq : ss₂ = sinit_rev.reverse ++ [slast] := by
        have := congrArg List.reverse hsrev; simpa using this
      rw [hss2_eq] at hss
      have hss' : ss ++ [.aliceStart a b idS regB bh] =
          (ss₁ ++ m :: sinit_rev.reverse) ++ [slast] := by
        simpa [List.append_assoc] using hss
      have hss_pre := List.append_inj_left' hss' rfl
      exact hnrc ⟨evs₁, ev₀, init_rev.reverse, ss₁, sinit_rev.reverse, m, vis₁, out,
        hevs_pre, hss_pre, hcmd, hexit, hm₁, hcol⟩

private theorem explainsKeygen_snoc_aliceStart {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs : List CliEventKg}
    {c : CliCallKg} {peer : Address} {dir : String}
    {kpkChoice : Sum Unit Nat} {opkChoice : Option Nat}
    {b : PreKeyBundleFields} {tVec : List.Vector (BitVec 8) initiateTapeLen}
    (hwf : KeygenSetupWF ks)
    (hchoice : ValidBundleChoice ks.nB kpkChoice opkChoice)
    (hc_party : c.party = ks.alice)
    (hcmd : c.cmd = .init peer dir)
    (hcoins : c.coins = tVec.toList)
    (hb_eq : filesOf c.bundle = filesOf ((publicBundleOf b).files bundleDir))
    (hspk_b : b.spkPub.toList = pubBytes interp (keygenSpkSec ks.coinsB))
    (hspkSig_b : b.spkSig.toList = (realOpaqueSem interp).sign (keygenIkSec ks.coinsB)
      (keygenSpkNonce ks.coinsB) (ecKey (pubBytes interp (keygenSpkSec ks.coinsB))))
    (hkpk_b : match (generalizing := false) kpkChoice with
      | .inl () =>
        b.kpkPub.toList = (realOpaqueSem interp).kemPk (keygenLrKyberSeed ks.coinsB) ∧
        b.kpkSig.toList = (realOpaqueSem interp).sign (keygenIkSec ks.coinsB)
          (keygenLrKyberNonce ks.coinsB)
          (kyberKey ((realOpaqueSem interp).kemPk (keygenLrKyberSeed ks.coinsB)))
      | .inr kid =>
        2 ≤ kid ∧ kid ≤ ks.nB + 1 ∧
        b.kpkPub.toList = (realOpaqueSem interp).kemPk (keygenOtKyberSeed ks.coinsB (kid - 2)) ∧
        b.kpkSig.toList = (realOpaqueSem interp).sign (keygenIkSec ks.coinsB)
          (keygenOtKyberNonce ks.coinsB (kid - 2))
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
    ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g'
      (ss ++ [s]) (evs ++ [.run ev]) := by
  intro tr bh s g' ev v_new
  have hle_setup : setupTraceN ks ≤ tr := runSteps_le_kg ss (setupTraceN ks)
  have hlen_setup : (setupTraceN ks).length ≤ tr.length := DY.Trace.length_le _ _ hle_setup
  have hreach : tr.Reachable reachability := modelRunWFN_reachable hE.2.2.2.1
  have htr_lt : Symbolic.Swarm.CREF.TR.FreshSigma.TraceEntriesLt interp (realOpaqueSem interp) g
      tr.length tr :=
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
  have hγ_spkSig : gamma interp (realOpaqueSem interp) g'
      (DY.Signature.sign (randTerm 5 32) (randTerm 11 64)
        (DY.Libsignal.PQXDH.encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32)))) =
      b.spkSig.toList := by
    rw [Symbolic.Swarm.CREF.ini_gamma_sign, Symbolic.Swarm.CREF.ini_gamma_encodeEC,
      hγ_5, hγ_11, hγ_spk, hspk_b, hspkSig_b]; rfl
  have hγ_pq :
      gamma interp (realOpaqueSem interp) g'
        (match (generalizing := false) kpkChoice with
         | .inl () => DY.PQKem.kemPk (randTerm 16 64)
         | .inr kid => DY.PQKem.kemPk (randTerm (26 + 10 * (kid - 2)) 64)) = b.kpkPub.toList ∧
      gamma interp (realOpaqueSem interp) g'
        (match (generalizing := false) kpkChoice with
         | .inl () => DY.Signature.sign (randTerm 5 32) (randTerm 17 64)
             (DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk (randTerm 16 64)))
         | .inr kid => DY.Signature.sign (randTerm 5 32) (randTerm (27 + 10 * (kid - 2)) 64)
             (DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk (randTerm (26 + 10 * (kid - 2)) 64)))) =
        b.kpkSig.toList := by
    cases kpkChoice with
    | inl u =>
      cases u
      have h16 : gamma interp (realOpaqueSem interp) g' (randTerm 16 64) =
          keygenLrKyberSeed ks.coinsB := by
        rw [gamma_randTerm_pos _ _ _ 16 64 (by decide), hσ_setup 16 64 hlay.rnd_lrB, hfresh.2.2.2.2.1]
      have h17 : gamma interp (realOpaqueSem interp) g' (randTerm 17 64) =
          keygenLrKyberNonce ks.coinsB := by
        rw [gamma_randTerm_pos _ _ _ 17 64 (by decide), hσ_setup 17 64 hlay.rnd_lrNB,
          hfresh.2.2.2.2.2.1]
      refine ⟨by rw [gamma_kemPk_kg, h16, hkpk_b.1], ?_⟩
      rw [Symbolic.Swarm.CREF.ini_gamma_sign, Symbolic.Swarm.CREF.ini_gamma_encodeKEM,
        gamma_kemPk_kg, hγ_5, h17, h16, hkpk_b.2]; rfl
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
      rw [Symbolic.Swarm.CREF.ini_gamma_sign, Symbolic.Swarm.CREF.ini_gamma_encodeKEM,
        gamma_kemPk_kg, hγ_5, h27, h26, hks]; rfl
  have hev_inp : ev.input = DY.Libsignal.Composed.Refinement.Cli.bundleBlob (publicBundleOf b) :=
    runInputKg_of_bundle_eq hcmd hb_eq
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
      have hcore : BundleSignedKeysMatchKg interp (realOpaqueSem interp) g'
          (DY.Libsignal.Composed.Refinement.Cli.bundleBlob (publicBundleOf b))
          (DY.DiffieHellman.dhPk (randTerm 10 32))
          (DY.Signature.sign (randTerm 5 32) (randTerm 11 64)
            (DY.Libsignal.PQXDH.encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32))))
          (match (generalizing := false) kpkChoice with
           | .inl () => DY.PQKem.kemPk (randTerm 16 64)
           | .inr kid => DY.PQKem.kemPk (randTerm (26 + 10 * (kid - 2)) 64))
          (match (generalizing := false) kpkChoice with
           | .inl () => DY.Signature.sign (randTerm 5 32) (randTerm 17 64)
               (DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk (randTerm 16 64)))
           | .inr kid => DY.Signature.sign (randTerm 5 32) (randTerm (27 + 10 * (kid - 2)) 64)
               (DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk (randTerm (26 + 10 * (kid - 2)) 64)))) := by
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
          rw [gamma_dhPk_kg, gamma_randTerm_pos _ _ _ _ 32 (by decide),
            hσ_setup _ 32 hbp.1, hfr.1, hok_list]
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
  have hev_cmd : ev.cmd = .init peer dir := by simp [ev, runEventOfKg, hcmd]
  refine ⟨⟨hE.1, hgs', hgwf', hmw', hm'⟩,
    not_readCollisionKeygen_snoc_aliceStart hev_cmd hnrc_pre'⟩

/-! ## 6. Top-Level `init` Slot Preservation Theorem (`stepInvKg_alice_init`) -/

private theorem matchesEventsAtKeygen_append_invisible {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {extra : List Step} (hextra : ∀ x ∈ extra, x.cls = .invisible) :
    ∀ {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes} {tr : ExecTrace} {ss : List Step}
      {evs : List CliEventKg} {vis : List VisEntry},
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis →
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr (ss ++ extra) evs vis
  | _, _, _, _, _, _, .nil hinv =>
    .nil fun x hx => (List.mem_append.mp hx).elim (hinv x) (hextra x)
  | _, _, _, _, _, _, .run1 hpre hrm hrest => by
    simpa only [List.append_assoc, List.cons_append] using
      MatchesEventsAtKeygen.run1 hpre hrm (matchesEventsAtKeygen_append_invisible hextra hrest)
  | _, _, _, _, _, _, .run0 hpre hrej hrest => by
    simpa only [List.append_assoc] using
      MatchesEventsAtKeygen.run0 hpre hrej (matchesEventsAtKeygen_append_invisible hextra hrest)
  | _, _, _, _, _, _, .env hpre hem hrest => by
    simpa only [List.append_assoc, List.cons_append] using
      MatchesEventsAtKeygen.env hpre hem (matchesEventsAtKeygen_append_invisible hextra hrest)
  | _, _, _, _, _, _, .clear hrest =>
    .clear (matchesEventsAtKeygen_append_invisible hextra hrest)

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
theorem stepInvKg_alice_init
    {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation}
    {ks : KeygenSetup}
    {kb : KeygenBoot Rel ks}
    {t : CliTurnKg}
    {evs : List CliEventKg}
    {accepted : List HwBytes}
    {c : CliCallKg}
    {peer : Address}
    {dir : String}
    {i : Inputs}
    {code : Nat}
    {out : HwBytes}
    {files : DirectorySnapshot}
    (hwf : KeygenSetupWF ks)
    (hcontracts : ExternContractsHoldKeygen interp)
    (hmatch : RealPrimsMatchKg interp)
    (hmod : KeygenRunMatchesModel Rel)
    (hpost : PostBootCliCorrectFor Rel)
    (hinv : StepInvKg interp ks kb t evs accepted)
    (hvc : ValidCallKeygen ks kb.rawDirB t c)
    (hcmd : c.cmd = .init peer dir)
    (hin : InputsForKg c (t.dirs c.party) i)
    (hrun : Rel i (some (.exited code out files))) :
    StepInvKg interp ks kb (t.after ks c code out files)
      (evs ++ [.run (runEventOfKg c (some (code, out)))])
      accepted := by
  obtain ⟨hcoins_len, _, hfiles_bnd, hbo, hvc_cmd⟩ := hvc
  rw [hcmd] at hcoins_len hvc_cmd
  obtain ⟨hc_party, hpeer_eq, hdir_eq, hstdin_eq, hrec_none, kpkChoice, opkChoice, hchoice, hbundle_eq⟩ :=
    hvc_cmd
  obtain ⟨stA, hA⟩ := hinv.dirInv.1
  have hstA_party : stA.party = .A := by simpa [partyTagOf] using hA.party_eq
  have hstA_none : stA.session = none := by
    have hrec := partyInvFor_records_eq hwf hA
    rw [hrec_none] at hrec
    cases hs : stA.session with
    | none => rfl
    | some _ => rw [hs] at hrec; cases hrec
  have hklr_A : ∃ k seen, stA.kyberLastResort = [(1#32, k, seen)] := by
    have hklr := hA.kyberLastResort_inv
    simp only [coinsOfParty, ↓reduceIte] at hklr
    obtain ⟨seen, hklr_eq, _, _⟩ := hklr
    exact ⟨_, seen, hklr_eq⟩
  obtain ⟨k_lrA, seen_lrA, hklr_eq⟩ := hklr_A
  obtain ⟨b, hb_eq, hid_b, hreg_b, hspkId_b, hspk_b, hspkSig_b, hkpk_b, hopk_b⟩ :=
    keygenBoot_bundleFromPublic_fields (kb := kb) hmod hcontracts hmatch hwf kpkChoice opkChoice
      hchoice
  have hc_bundle_eq : filesOf c.bundle = filesOf ((publicBundleOf b).files bundleDir) := by
    rw [hbundle_eq, hb_eq]
  have hreg_bundle : RegularFileList c.bundle := by
    rw [hbundle_eq]; exact regularFileList_bundleFromPublic kb.rawDirB kpkChoice opkChoice
  have hpub_bundle_none : ∀ p, isPublicPath p = true → filesOf c.bundle p = none := by
    rw [hbundle_eq]; exact bundleFromPublic_public_none kb.rawDirB kpkChoice opkChoice
  let tVec : List.Vector (BitVec 8) initiateTapeLen := ⟨c.coins, hcoins_len⟩
  have htVec_list : c.coins = tVec.toList := rfl
  have hwf_stA : PqxdhPartyInSpecDomainFor realPEParams ks.aliceAddr ks.bobAddr stA :=
    partyInvFor_wfPqFor_of_session_none hwf hA hstA_none (hc_party ▸ hfiles_bnd)
  have hdeq_A : DirReadEquiv (t.dirs ks.alice)
      (filesOf (encodeDirForAddrs realPEParams ks.aliceAddr ks.bobAddr stA)) := by
    simpa [addrOfPair, peerOfPair] using hA.dir_read_equiv
  have hdeq_in : DirReadEquiv
      (filesOf (pqInitInputsFor realPEParams ks.aliceAddr ks.bobAddr stA b tVec).files)
      (filesOf i.files) :=
    dirReadEquiv_filesOf_init_inputs hwf hstA_party hklr_eq hdeq_A hreg_bundle hc_bundle_eq
      htVec_list (hc_party ▸ hin.2.2.2.1)
  have hdirs_in : i.dirs = partyDirs ++ [bundleDir] := by
    have hd := hin.2.1; rw [hcmd, hdir_eq] at hd; exact hd
  have hfs_eq : FsReadEquiv
      (initFsState (cliProcessInputs (pqInitInputsFor realPEParams ks.aliceAddr ks.bobAddr stA b tVec)))
      (initFsState (cliProcessInputs i)) :=
    fsReadEquiv_of_dirReadEquiv_init hwf hdirs_in hin.2.2.2.2 hdeq_in
  have hargv_eq : i.argv = (pqInitInputsFor realPEParams ks.aliceAddr ks.bobAddr stA b tVec).argv := by
    rw [hin.1, hcmd, hpeer_eq, hdir_eq]
    simp [pqInitInputsFor, LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor,
      hstA_party, Party.other, addrOfParty, peerOfPair]
  have hstdin_eq' : i.stdin = (pqInitInputsFor realPEParams ks.aliceAddr ks.bobAddr stA b tVec).stdin := by
    rw [hin.2.2.1, hstdin_eq]
    rfl
  have hifs : InputsFsValid i := inputsFsValid_of_inputsForKg ⟨peer, dir, hcmd, hdir_eq⟩ hin
  have hodre := hpost.init ks.aliceAddr ks.bobAddr hwf.2.1 dummyUnreachedPrimsKg stA b tVec
    i code out files hwf_stA hstA_none hifs hargv_eq hstdin_eq' hfs_eq hrun
  cases hmod_res : pqInitModelFor dummyUnreachedPrimsKg realPEParams stA b tVec with
  | none =>
    rw [hmod_res] at hodre
    unfold pqxdhExpectedOutcomeFor at hodre
    exact False.elim hodre
  | some res =>
    cases res with
    | none =>
      rw [hmod_res] at hodre
      unfold pqxdhExpectedOutcomeFor at hodre
      obtain ⟨hcode_eq, _, hdeq_out, hpub_out⟩ := hodre
      have hcode_ne : code ≠ 0 := by omega
      have hdeq_rej : DirReadEquiv (scrubDir files) (t.dirs c.party) := by
        rw [hc_party]
        exact scrubDir_dirReadEquiv_after_reject hwf hstA_party hklr_eq hdeq_A hdeq_out
      have hpub_rej : ∀ p, isPublicPath p = true → scrubDir files p = t.dirs c.party p :=
        scrubDir_public_eq_after_init hreg_bundle hpub_bundle_none hin.2.2.2.1
          fun p hp => (hpub_out p hp).2
      exact stepInvKg_rejected_run hwf hcode_ne (Or.inl hc_party) hbo hdeq_rej hpub_rej hinv
    | some stOut =>
      rcases stOut with ⟨stA', out'⟩
      rw [hmod_res] at hodre
      unfold pqxdhExpectedOutcomeFor at hodre
      obtain ⟨hcode_eq, hout_eq, hdeq_out, hpub_out⟩ := hodre
      have hcode0 : code = 0 := hcode_eq.symm
      subst hcode0
      -- Extract `initiateState` result and `stA'` structure from `hmod_res`
      have hinit_extract : ∃ x gSess,
          initiateState dummyUnreachedPrimsKg realPEParams stA.party stA.me b tVec = some (x, gSess) ∧
          stA' = { stA with peerId := some ⟨⟨b.idPub⟩⟩, session := some (x, gSess) } ∧
          out' = [] := by
        unfold pqInitModelFor pqInitModel at hmod_res
        cases ht : stA.trusts ⟨⟨b.idPub⟩⟩
        · simp [ht] at hmod_res
        · simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmod_res
          cases hi : initiateState dummyUnreachedPrimsKg realPEParams stA.party stA.me b tVec with
          | none => rw [hi] at hmod_res; cases hmod_res
          | some xg =>
            rcases xg with ⟨x, gSess⟩
            rw [hi] at hmod_res
            rcases Option.some.inj (Option.some.inj hmod_res) with ⟨rfl, rfl⟩
            exact ⟨x, gSess, rfl, rfl, rfl⟩
      obtain ⟨x, gSess, hinit, hstA'_eq, hout'_nil⟩ := hinit_extract
      have hout0 : out = [] := hout_eq.symm.trans hout'_nil
      subst hout0
      have hstA'_party : stA'.party = .A := by rw [hstA'_eq]; exact hstA_party
      have hstA'_klr : stA'.kyberLastResort = [(1#32, k_lrA, seen_lrA)] := by
        rw [hstA'_eq]; exact hklr_eq
      have hdeq_scrub : DirReadEquiv (scrubDir files)
          (filesOf (encodeDirForAddrs realPEParams ks.aliceAddr ks.bobAddr stA')) :=
        scrubDir_dirReadEquiv_of_encodeDirFor hwf hstA'_party hstA'_klr hstA'_eq hdeq_out
      have hpub_scrub : ∀ p, isPublicPath p = true → scrubDir files p = t.dirs ks.alice p :=
        scrubDir_public_eq_after_init hreg_bundle hpub_bundle_none (hc_party ▸ hin.2.2.2.1)
          fun p hp => (hpub_out p hp).2
      have hA' : PartyInvFor interp realPEParams ks accepted ks.alice stA' (scrubDir files) :=
        (partyInvFor_of_pqInitModel hA hmod_res
          (by simpa [addrOfPair, peerOfPair] using hdeq_scrub) hpub_scrub).2
      let t' := t.after ks c 0 [] files
      let ev := runEventOfKg c (some (0, []))
      have ht'_dirs_A : t'.dirs ks.alice = scrubDir files := by
        simp [t', CliTurnKg.after, hc_party]
      have ht'_dirs_other : ∀ p, p ≠ ks.alice → t'.dirs p = t.dirs p := by
        intro p hpa; simp [t', CliTurnKg.after, hc_party, hpa]
      have ht'_dirs_B : t'.dirs ks.bob = t.dirs ks.bob := ht'_dirs_other ks.bob hwf.1.symm
      have ht'_bobOff : t'.bobOff = t.bobOff := by
        have hnp : ¬ PreKeyNoMatchKg ks t c := fun h => by
          rcases h.2.1 with ⟨_, hr⟩; rw [hcmd] at hr; cases hr
        simp [t', CliTurnKg.after, hnp]
      have ht'_sent : t'.sent = t.sent := by simp [t', CliTurnKg.after, hcmd]
      have hA'_t' : PartyInvFor interp realPEParams ks accepted ks.alice stA' (t'.dirs ks.alice) := by
        rwa [ht'_dirs_A]
      have hrec_A' : t'.records ks ks.alice = some (encodeRecordUnderExtras (fun _ => x) gSess) := by
        rw [partyInvFor_records_eq hwf hA'_t', hstA'_eq]; rfl
      have hrec_other : ∀ p, p ≠ ks.alice → t'.records ks p = t.records ks p := by
        intro p hpa; unfold CliTurnKg.records; rw [ht'_dirs_other p hpa]
      have hdirInv' : PqDirInvFor interp realPEParams ks t' accepted := by
        refine ⟨⟨stA', hA'_t'⟩, ?_, fun p hpa hpb => ?_⟩
        · rw [ht'_bobOff, ht'_dirs_B]; exact hinv.dirInv.2.1
        · rw [ht'_dirs_other p hpa]; exact hinv.dirInv.2.2 p hpa hpb
      have hcanon_ooo := canonical_and_ooo_of_initiateState (ks := ks) hmatch hinit
      have hooo' : COooAll (t'.records ks) := by
        intro p rec hr
        by_cases hpa : p = ks.alice
        · subst hpa
          rw [hrec_A', Option.some.injEq] at hr; subst hr
          exact hcanon_ooo.2.2.2.2
        · rw [hrec_other p hpa] at hr
          exact hinv.oooAll p rec hr
      have hbobKyber' : BobRecordKyberNoneKg ks t' := fun rr hr =>
        hinv.bobKyberNone rr (by rwa [hrec_other ks.bob hwf.1.symm] at hr)
      have hbobActiveBk' :
          (t'.records ks ks.bob = none → activeBobBaseKeyKg ks (evs ++ [.run ev]) = none) ∧
          (∀ rr : RecordRec, t'.records ks ks.bob = some (recordBytes rr) →
            activeBobBaseKeyKg ks (evs ++ [.run ev]) = some rr.current.aliceBaseKey) := by
        rw [hrec_other ks.bob hwf.1.symm, activeBobBaseKeyKg_snoc_run]
        have hnext_bk : nextBobBaseKeyKg ks (activeBobBaseKeyKg ks evs) (.run ev) =
            activeBobBaseKeyKg ks evs := by
          simp [nextBobBaseKeyKg, ev, runEventOfKg, hcmd]
        rw [hnext_bk]
        exact hinv.bobActiveBk
      have hev_cmd : ev.cmd = .init peer dir := by simp [ev, runEventOfKg, hcmd]
      have hsendsFit' := sendsFitKg_snoc_run_nonSend (ev := ev)
        (fun _ h => by rw [hev_cmd] at h; cases h)
        hinv.sendsFit
      have hsentMatch' : t'.sent = sentBodiesKg (evs ++ [.run ev]) := by
        rw [ht'_sent, sentBodiesKg_snoc_init evs hev_cmd]
        exact hinv.sentMatch
      have hkpk_b' :
          match (generalizing := false) kpkChoice with
          | .inl () =>
            b.kpkPub.toList = (realOpaqueSem interp).kemPk (keygenLrKyberSeed ks.coinsB) ∧
            b.kpkSig.toList = (realOpaqueSem interp).sign (keygenIkSec ks.coinsB)
              (keygenLrKyberNonce ks.coinsB)
              (kyberKey ((realOpaqueSem interp).kemPk (keygenLrKyberSeed ks.coinsB)))
          | .inr kid =>
            2 ≤ kid ∧ kid ≤ ks.nB + 1 ∧
            b.kpkPub.toList = (realOpaqueSem interp).kemPk (keygenOtKyberSeed ks.coinsB (kid - 2)) ∧
            b.kpkSig.toList = (realOpaqueSem interp).sign (keygenIkSec ks.coinsB)
              (keygenOtKyberNonce ks.coinsB (kid - 2))
              (kyberKey ((realOpaqueSem interp).kemPk (keygenOtKyberSeed ks.coinsB (kid - 2)))) := by
        cases kpkChoice with
        | inl u => cases u; exact ⟨hkpk_b.2.1, hkpk_b.2.2⟩
        | inr kid => exact ⟨hkpk_b.1, hkpk_b.2.1, hkpk_b.2.2.2.1, hkpk_b.2.2.2.2⟩
      have hwitness' : ∃ g ss vis,
          ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis
            (evs ++ [.run ev]) ∧
          ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g ss
            (evs ++ [.run ev]) := by
        obtain ⟨g, ss, vis, hE, hnrc⟩ := hinv.witness
        exact ⟨_, _, _, explainsKeygen_snoc_aliceStart hwf hchoice hc_party hcmd htVec_list
          hc_bundle_eq hspk_b hspkSig_b hkpk_b' hopk_b hE hnrc⟩
      refine ⟨hdirInv', hooo', hbobKyber', hbobActiveBk', hsendsFit', hsentMatch', hwitness', ?_⟩
      -- Clean-explanation step preservation (`StepInvAtKg`)
      intro g ss vis hE hnrc
      obtain ⟨ss₁, pre, s, tail, vis₁, vis₂, rfl, rfl, hE₁, hnrc₁, hpre, htail, hrm⟩ :=
        matchesEventsKeygen_snoc_run1_split (ev := ev) (out := []) rfl hE hnrc
      have hhi₁ := hinv.clean g ss₁ vis₁ hE₁ hnrc₁
      have happ_pre : AppendsOnlyEnv (runTraceN ks ss₁) (runTraceN ks (ss₁ ++ pre)) := by
        unfold runTraceN; rw [runSteps_append_kg]
        exact appendsOnlyEnv_of_all_invisible pre _ hpre
      have hi_pre := stepInvAtKg_of_appendsOnlyEnv happ_pre rfl hhi₁
      -- Invert `s` from `hrm : RunMatchesKeygen ... (runTraceN ks (ss₁ ++ pre)) s ev vis₂ _`
      have hfits : FitsCmdKg s (.init peer dir) := by
        simpa [ev, runEventOfKg, hcmd] using hrm.2.2.1
      cases s with
      | aliceStart a b' idS regB bh =>
        have ha_eq : a = ks.alice := by
          have hp := hrm.2.1
          simp only [Step.party?, ev, runEventOfKg, hc_party, Option.some.injEq] at hp
          exact hp
        have hb'_eq : b' = ks.bob := hrm.2.2.2.1
        subst ha_eq; subst hb'_eq
        let tr_pre := runTraceN ks (ss₁ ++ pre)
        have hs_ok : (Step.aliceStart ks.alice ks.bob idS regB bh).ok tr_pre = true :=
          hrm.2.2.2.2.1
        obtain ⟨ikA, ikB, vkB, spk, spkSig, pqpk, pqpkSig, opk, honest,
            hstA_tr, hregB_tr, hspk_tr, hspkSig_tr, hpq_tr, hpqSig_tr, hopk_tr, hnext_tr⟩ :=
          step_aliceStart_ok_inv hs_ok
        -- Pin `idS = 4`, `ikA = randTerm 0 32`, `regB = 6`, `ikB = dhPk (randTerm 5 32)` via `SetupIniN`
        have hm_pre : MatchesEventsKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g
            (setupTraceN ks) (ss₁ ++ pre) evs vis₁ :=
          matchesEventsAtKeygen_append_invisible hpre hE₁.2.2.2.2
        have hiniN := setupIniN_of_matchesEventsAtKeygen (setupIniN_setupTraceN ks hwf) hm_pre
        have hlay := setupTraceN_full_layout ks hwf
        have hle_pre : setupTraceN ks ≤ tr_pre := runSteps_le_kg (ss₁ ++ pre) (setupTraceN ks)
        have hid4 : idS = 4 := hiniN.1 idS { kind := .identity, sk := ikA } hstA_tr rfl
        subst hid4
        have hikA_eq : ikA = randTerm 0 32 := by
          have h4 := Symbolic.Proofs.Keygen.SlotEnv.at?_some_of_le hle_pre hlay.st_ikA
          have hcmp := hstA_tr.symm.trans h4
          injection hcmp with h1; injection h1 with h2
          cases h2; rfl
        have hreg6 : regB = 6 := hiniN.2 regB ikB vkB honest
          ((DY.Trace.EventLoggedAt_eq_1 _ _ _).mp hregB_tr)
        subst hreg6
        have hikB_eq : ikB = DY.DiffieHellman.dhPk (randTerm 5 32) := by
          have h6 := Symbolic.Proofs.Keygen.SlotEnv.at?_some_of_le hle_pre hlay.ev_ikB
          have hcmp := ((DY.Trace.EventLoggedAt_eq_1 _ _ _).mp hregB_tr).symm.trans h6
          injection hcmp with h1; injection h1 with h2
          cases h2; rfl
        subst hikA_eq; subst hikB_eq
        have hreach_pre : tr_pre.Reachable reachability := by
          have hwf_all := hE.2.2.2.1.2.2.1
          have hss_eq : ss₁ ++ pre ++ Step.aliceStart ks.alice ks.bob 4 6 bh :: tail =
              (ss₁ ++ pre) ++ (Step.aliceStart ks.alice ks.bob 4 6 bh :: tail) := by
            simp [List.append_assoc]
          rw [hss_eq] at hwf_all
          exact runSteps_reachable_kg (ss₁ ++ pre) hE.2.2.2.1.2.1 (stepsWF_append_kg (ss₁ ++ pre) hwf_all).1
        -- Pin `gamma` on `randTerm 0 32`, `dhPk (randTerm 5 32)`, `spk`, `pqpk`, `opk`, and the 3 fresh draws
        have hfresh := ks_fresh_bob_bundle ks
        have hγ_ikA : gamma interp (realOpaqueSem interp) g (randTerm 0 32) = keygenIkSec ks.coinsA := by
          rw [gamma_randTerm_pos _ _ _ 0 32 (by decide), ghost_sigma_of_setup_rnd hE hlay.rnd_ikA,
            hfresh.1]
        have hγ_ikB : gamma interp (realOpaqueSem interp) g (DY.DiffieHellman.dhPk (randTerm 5 32)) =
            pubBytes interp (keygenIkSec ks.coinsB) := by
          rw [gamma_dhPk_kg, gamma_randTerm_pos _ _ _ 5 32 (by decide),
            ghost_sigma_of_setup_rnd hE hlay.rnd_ikB, hfresh.2.1]
        -- Unpack `vis₂ = stepView s tr_pre _` and match `inp` + `drs`
        have hvis₂_eq : vis₂ =
            ⟨.recv, received tr_pre ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList),
              .bundle, none⟩ ::
            (rngEntry (randTerm tr_pre.length 32) :: kyberCoinEntries (randTerm (tr_pre.length + 1) 32) ++
              [{ rngEntry (randTerm (tr_pre.length + 2) 32) with anchor := some (tr_pre.length + 5) }]) :=
          hrm.2.2.2.2.2.2.1.trans (stepView_aliceStart_of_next hs_ok hnext_tr)
        obtain ⟨inp, drs, outs, hvis_split, hinp_m, hdrs_m, houts_m, _, _⟩ := hrm.2.2.2.2.2.2.2
        have houts_nil : outs = [] := by
          unfold OutputsMatchKeygen at houts_m
          simpa [ev, runEventOfKg, hcmd] using houts_m
        subst houts_nil
        rw [List.append_nil, hvis₂_eq] at hvis_split
        rcases List.cons.inj hvis_split with ⟨hinp_eq, hdrs_eq⟩
        subst hinp_eq; subst hdrs_eq
        -- Pin `received tr_pre [...]` from `hspk_tr`, `hspkSig_tr`, `hpq_tr`, `hpqSig_tr`, `hopk_tr`
        have hrecv_list : received tr_pre ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList) =
            [spk, spkSig, pqpk, pqpkSig] ++ opk.toList := by
          have hnet_at : ∀ {u idx}, Symbolic.Swarm.COMPOSED.CompTrace.NetMsgAt u idx tr_pre →
              tr_pre.getMessageSentAt idx = some u := fun h =>
            Symbolic.Swarm.CREF.getMessageSentAt_of_netMsgAt h
          unfold received
          rw [List.filterMap_append]
          have h1 : ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig].filterMap tr_pre.getMessageSentAt) =
              [spk, spkSig, pqpk, pqpkSig] := by
            simp [hnet_at hspk_tr, hnet_at hspkSig_tr, hnet_at hpq_tr, hnet_at hpqSig_tr]
          have h2 : (bh.opk.toList.filterMap tr_pre.getMessageSentAt) = opk.toList := by
            rcases hopk_tr with ⟨hbh_n, hopk_n⟩ | ⟨idx, u, hbh_s, hopk_s, hnet_u⟩
            · rw [hbh_n, hopk_n]; rfl
            · rw [hbh_s, hopk_s]; simp [hnet_at hnet_u]
          rw [h1, h2]
        have hev_inp : ev.input = DY.Libsignal.Composed.Refinement.Cli.bundleBlob (publicBundleOf b) :=
          runInputKg_of_bundle_eq hcmd hc_bundle_eq
        have hbundle_m : PreKeyBundleLayoutMatchesKg interp (realOpaqueSem interp) g
            (DY.Libsignal.Composed.Refinement.Cli.bundleBlob (publicBundleOf b))
            ([spk, spkSig, pqpk, pqpkSig] ++ opk.toList) := by
          have hm := hinp_m.2
          dsimp only at hm
          rwa [hev_inp, hrecv_list] at hm
        obtain ⟨hsp_sl, _, hkp_sl, _, hopk_sl⟩ := bundleBlob_publicBundleOf_slices b
        have hγ_bundle :
            gamma interp (realOpaqueSem interp) g spk = b.spkPub.toList ∧
            gamma interp (realOpaqueSem interp) g pqpk = b.kpkPub.toList ∧
            opk.map (gamma interp (realOpaqueSem interp) g) = b.opk.map (fun p => p.2.toList) := by
          cases hopk_eq : opk with
          | none =>
            rw [hopk_eq] at hbundle_m
            simp only [Option.toList_none, List.append_nil] at hbundle_m
            obtain ⟨⟨_, hspk_m, _, hpq_m, _⟩, hhas0⟩ := hbundle_m
            have hspk_eq : gamma interp (realOpaqueSem interp) g spk = b.spkPub.toList := by
              rw [hsp_sl] at hspk_m
              exact (List.cons.inj hspk_m).2.symm
            have hpq_eq : gamma interp (realOpaqueSem interp) g pqpk = b.kpkPub.toList := by
              rw [hkp_sl] at hpq_m
              exact (List.cons.inj hpq_m).2.symm
            refine ⟨hspk_eq, hpq_eq, ?_⟩
            cases hb_o : b.opk with
            | none => rfl
            | some ik =>
              rw [hb_o] at hopk_sl
              rw [hopk_sl.1] at hhas0
              cases hhas0
          | some u =>
            rw [hopk_eq] at hbundle_m
            simp only [Option.toList_some] at hbundle_m
            obtain ⟨⟨_, hspk_m, _, hpq_m, _⟩, hhas1, hopk_m⟩ := hbundle_m
            have hspk_eq : gamma interp (realOpaqueSem interp) g spk = b.spkPub.toList := by
              rw [hsp_sl] at hspk_m
              exact (List.cons.inj hspk_m).2.symm
            have hpq_eq : gamma interp (realOpaqueSem interp) g pqpk = b.kpkPub.toList := by
              rw [hkp_sl] at hpq_m
              exact (List.cons.inj hpq_m).2.symm
            refine ⟨hspk_eq, hpq_eq, ?_⟩
            cases hb_o : b.opk with
            | none =>
              rw [hb_o] at hopk_sl
              rw [hopk_sl] at hhas1
              cases hhas1
            | some ik =>
              rcases ik with ⟨_, ok⟩
              rw [hb_o] at hopk_sl
              rw [hopk_sl.2] at hopk_m
              simp only [Option.map_some, Option.some.injEq]
              exact (List.cons.inj hopk_m).2.symm
        -- Pin the 3 fresh random draws via `GhostWFKeygen` + `aliceStart_draws_pin`
        have hlen0 : (g.σ tr_pre.length 32).length = 32 := by
          have hv_mem : rngEntry (randTerm tr_pre.length 32) ∈ vis₁ ++ vis₂ := by
            refine List.mem_append_right _ ?_
            rw [hvis₂_eq]; simp
          exact hE.2.2.1.1 _ hv_mem rfl tr_pre.length 32 (by decide) (by simp [rngEntry])
        have hlen2 : (g.σ (tr_pre.length + 2) 32).length = 32 := by
          have hv_mem : { rngEntry (randTerm (tr_pre.length + 2) 32) with
              anchor := some (tr_pre.length + 5) } ∈ vis₁ ++ vis₂ := by
            refine List.mem_append_right _ ?_
            rw [hvis₂_eq]; simp
          exact hE.2.2.1.1 _ hv_mem rfl (tr_pre.length + 2) 32 (by decide) (by simp [rngEntry])
        have hdraws_pin := aliceStart_draws_pin (tVec := tVec)
          (by simpa [ev, runEventOfKg, htVec_list] using hdrs_m) hlen0 hlen2
        -- Step `StepInvAtKg` across `s`
        have hi_mid := stepInvAtKg_snoc_aliceStart (evs := evs) (ev := ev) (t := t) (t' := t')
          (ss_pre := ss₁ ++ pre) (idS := 4) (regB := 6) (bh := bh)
          (stA := stA) (dA := t.dirs ks.alice) (X := dummyUnreachedPrimsKg) (b := b) (tVec := tVec)
          (x := x) (gSess := gSess) (spk := spk) (pqpk := pqpk) (opk := opk)
          hwf hcontracts hmatch hreach_pre hA hid_b hspk_b hinit
          hev_cmd rfl hev_inp hrec_A' hrec_other ht'_dirs_B ht'_bobOff
          ht'_sent hnext_tr hγ_ikA hγ_ikB hγ_bundle.1 hγ_bundle.2.1 hγ_bundle.2.2
          hdraws_pin.1 hdraws_pin.2.1 hdraws_pin.2.2 hi_pre
        -- Lift `hi_mid` across invisible `tail`
        have happ_tail : AppendsOnlyEnv
            (runTraceN ks ((ss₁ ++ pre) ++ [Step.aliceStart ks.alice ks.bob 4 6 bh]))
            (runTraceN ks (ss₁ ++ pre ++ Step.aliceStart ks.alice ks.bob 4 6 bh :: tail)) := by
          have hss_eq : ss₁ ++ pre ++ Step.aliceStart ks.alice ks.bob 4 6 bh :: tail =
              ((ss₁ ++ pre) ++ [Step.aliceStart ks.alice ks.bob 4 6 bh]) ++ tail := by
            simp [List.append_assoc]
          rw [hss_eq]
          conv_rhs => unfold runTraceN; rw [runSteps_append_kg]
          exact appendsOnlyEnv_of_all_invisible tail _ htail
        exact stepInvAtKg_of_appendsOnlyEnv happ_tail rfl hi_mid
      | _ => exact False.elim hfits

end Symbolic.Proofs.Keygen.SlotInit
